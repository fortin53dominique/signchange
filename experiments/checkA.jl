# checkA.jl — piste A : comptage de changements de signe « transparent » aux zéros
#
# Vérifie par énumération exhaustive sur {-1,0,1}^n, en circulaire et en linéaire :
#   1. τ0(x) ≤ τ(x)
#   2. τ0(x) = min τ(y) sur les complétions y ∈ {±1}^n de x       (missing entries)
#   3. τ0(x) = min ½‖D y‖₁ sur y ∈ [-1,1]^n, y = x sur supp(x)    (relaxation TV exacte, PL)
#   4. la relaxation quadratique ¼‖D y‖² n'est pas exacte           (contre-exemple)
#   5. τ° n'est pas une forme quadratique en (x, s = x∘x)           (moindres carrés)
#
# Dépendances : JuMP, HiGHS   (] add JuMP HiGHS)
# Usage       : julia checkA.jl

using LinearAlgebra
using JuMP, HiGHS

const SignVec = Vector{Int8}

"Matrice de différence D = I - S (décalage circulaire, ou standard sans la ligne de bouclage)."
function diffmat(n::Int, circ::Bool)::Matrix{Int}
    M = zeros(Int, n, n)
    for i in 1:n
        M[i, i] = 1
        M[i, mod1(i + 1, n)] -= 1
    end
    return circ ? M : M[1:n-1, :]
end

"τ : nombre de transitions entre composantes contiguës (0 compte comme un signe)."
τ(x::AbstractVector{<:Real}, circ::Bool)::Int = count(!iszero, diffmat(length(x), circ) * x)

"τ0 = τ° : nombre d'alternances ± une fois les zéros retirés (zéros transparents)."
function τ0(x::SignVec, circ::Bool)::Int
    c = filter(!iszero, x)
    length(c) < 2 && return 0
    a = count(i -> c[i] != c[i+1], 1:length(c)-1)
    return circ ? a + (c[end] != c[1]) : a
end

"min τ(y) sur les complétions y ∈ {±1}^n de x."
function completion_min(x::SignVec, circ::Bool)::Int
    Z = findall(iszero, x)
    isempty(Z) && return τ(x, circ)
    best = typemax(Int)
    for z in Iterators.product(ntuple(_ -> Int8[-1, 1], length(Z))...)
        y = copy(x)
        y[Z] .= z
        best = min(best, τ(y, circ))
    end
    return best
end

"Relaxation TV : min ½‖D y‖₁ sur la boîte, y fixé sur le support de x (programme linéaire)."
function tv_lp(x::SignVec, circ::Bool)::Float64
    n = length(x)
    M = diffmat(n, circ)
    r = size(M, 1)
    m = Model(HiGHS.Optimizer)
    set_silent(m)
    @variable(m, -1 <= y[1:n] <= 1)
    @variable(m, u[1:r] >= 0)
    for i in 1:n
        iszero(x[i]) || fix(y[i], x[i]; force = true)
    end
    @constraint(m, M * y .<= u)
    @constraint(m, -M * y .<= u)
    @objective(m, Min, 0.5 * sum(u))
    optimize!(m)
    return objective_value(m)
end

"Relaxation quadratique : min ¼‖D y‖² sur la même boîte (gradient projeté, problème convexe)."
function quad_relax(x::SignVec, circ::Bool; iters::Int = 20_000, step::Float64 = 0.1)::Float64
    M = Float64.(diffmat(length(x), circ))
    free = iszero.(x)
    y = Float64.(x)
    for _ in 1:iters
        g = 0.5 .* (M' * (M * y))
        y[free] .= clamp.(y[free] .- step .* g[free], -1.0, 1.0)
    end
    return 0.25 * sum(abs2, M * y)
end

allsigns(n::Int) = (Int8.(collect(t)) for t in Iterators.product(ntuple(_ -> Int8[-1, 0, 1], n)...))

function check_identities(circ::Bool; nmax::Int = 7, nmax_lp::Int = 6)
    ok = Dict(:le_tau => true, :completion => true, :tv_exact => true)
    for n in 2:nmax, x in allsigns(n)
        t0 = τ0(x, circ)
        ok[:le_tau] &= t0 <= τ(x, circ)
        ok[:completion] &= t0 == completion_min(x, circ)
        n <= nmax_lp && (ok[:tv_exact] &= abs(tv_lp(x, circ) - t0) < 1e-7)
    end
    return ok
end

"Écart maximal du meilleur ajustement de τ° par une fonction quadratique en (x, s = x∘x)."
function quadratic_fit_residual(n::Int, circ::Bool)::Float64
    X = vec(collect(allsigns(n)))   # Iterators.product → tableau à n dimensions : on l'aplatit
    cols = Vector{Vector{Float64}}()
    push!(cols, ones(length(X)))
    for i in 1:n
        push!(cols, [x[i] for x in X]); push!(cols, [x[i]^2 for x in X])
    end
    for i in 1:n, j in 1:n
        push!(cols, [x[i] * x[j] for x in X])
        push!(cols, [x[i] * x[j]^2 for x in X])
        i <= j && push!(cols, [x[i]^2 * x[j]^2 for x in X])
    end
    F = reduce(hcat, cols)
    t = Float64[τ0(x, circ) for x in X]
    coef = F \ t                      # moindres carrés
    return maximum(abs.(F * coef .- t))
end

function main()
    ex = Int8[1, 0, 0, 0, -1, -1]
    for circ in (true, false)
        lab = circ ? "circulaire" : "linéaire"
        println("== ", lab, " ==")
        println("  identités 1–3 : ", check_identities(circ))
        println("  contre-exemple x = ", ex, " : τ° = ", τ0(ex, circ),
                ", relaxation quadratique = ", round(quad_relax(ex, circ); digits = 4))
        for n in 4:6
            println("  n = $n, écart max de l'ajustement quadratique : ",
                    round(quadratic_fit_residual(n, circ); digits = 3))
        end
    end
end

main()
