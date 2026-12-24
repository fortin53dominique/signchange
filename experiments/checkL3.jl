# checkL3.jl : gain de la recherche lampe de poche de checkB5.jl quand elle démarre avec l'ordre
# relevé de checkL2.jl (vecteur de Fiedler puis réparation locale par transpositions adjacentes).
#
# L'ordre σ0 n'est pas une entrée de checkB5 : on l'utilise de deux façons.
#   (1) Valeurs essayées d'abord selon d̂_{σ0} (plus petite complétion compatible avec σ0) : si σ0
#       vérifie (n), la première feuille est d̂_{σ0}.
#   (2) σ0 comme premier témoin d'un cache d'ordres : avant d'appeler l'oracle PSTree sur une
#       prescription partielle, on teste les ordres du cache (critère (n) sur D′ et témoins, O(n^4)) ;
#       tout ordre renvoyé par l'oracle est ajouté au cache.
# Pour séparer les effets, trois variantes :
#   A  checkB5 tel quel ;
#   B  cache seul (rempli par les ordres que l'oracle trouve), sans σ0 ;
#   C  σ0 + valeurs selon d̂_{σ0} + cache.
# Mesures : reconnaissance (arrêt à la première feuille) et énumération complète de toutes les d̂
# (feuilles identiques contrôlées), en appels à l'oracle PSTree et en temps (σ0 compris pour C).
#
# Usage : cd experiments && julia --project=. checkL3.jl > checkL3.out
# (le prototype PSTree vient de deps/robinson/experiments/pstree.jl, comme pour checkB5)

using Antimatroid, Random, LinearAlgebra, Printf, Statistics
include(joinpath(@__DIR__, "..", "deps", "robinson", "experiments", "pstree.jl"))

# --- fonctions de checkB5.jl (sans ses appels finaux) ---
let src = read(joinpath(@__DIR__, "checkB5.jl"), String)
    a = findfirst("const Diss", src)[1]; b = findlast("validate(; ns", src)[1]
    include_string(Main, src[a:b-1])
end

# --- ordre relevé (checkL2.jl) ---
function laplacian(D)
    n = size(D, 1)
    dmax = maximum(D[i, j] for i in 1:n for j in 1:n if i != j && !ismissing(D[i, j]))
    S = [i != j && !ismissing(D[i, j]) ? Float64(dmax + 1 - D[i, j]) : 0.0 for i in 1:n, j in 1:n]
    return Diagonal(vec(sum(S, dims = 2))) - S
end
fiedler_order(D) = sortperm(eigen(Symmetric(laplacian(D))).vectors[:, 2])
function nviol(σ, D)
    n = length(σ); v = 0
    for i in 1:n, j in i+1:n
        dij = D[σ[i], σ[j]]; ismissing(dij) && continue
        for k in i:j, l in k+1:j
            (k, l) == (i, j) && continue
            w = D[σ[k], σ[l]]; !ismissing(w) && w > dij && (v += 1)
        end
    end
    return v
end
function repair(σ, D; maxrounds = 50)
    σ = copy(σ); v = nviol(σ, D)
    for _ in 1:maxrounds
        v == 0 && break
        best = v; bi = 0
        for i in 1:length(σ)-1
            σ[i], σ[i+1] = σ[i+1], σ[i]; w = nviol(σ, D)
            w < best && (best = w; bi = i)
            σ[i], σ[i+1] = σ[i+1], σ[i]
        end
        bi == 0 && break
        σ[bi], σ[bi+1] = σ[bi+1], σ[bi]; v = best
    end
    return σ, v
end
lifted_order(D) = repair(fiedler_order(D), D)

# --- oracle PSTree qui renvoie aussi l'ordre trouvé ---
function realizable_pstree_order(D, pres, m, p)
    Dp = prescribed(D, pres); n = size(D, 1)
    T = PSTree(p, n)
    for q in 1:n; insert_row!(T, q, Dp); end
    T.contradiction && return false, nothing
    infer_local!(T, Dp; incomplete = true)
    T.contradiction && return false, nothing
    F, _, _ = frontier(T, Dp)
    for σ in F
        ok_order(σ, D, Dp, pres, m) && return true, collect(σ)
    end
    return false, nothing
end

"""Lampe de poche, variante `:A`, `:B` ou `:C`. Renvoie (feuilles, appels oracle, succès du cache)."""
function flashlight2(D; variant::Symbol, first_only::Bool, σ0 = nothing)
    n = size(D, 1)
    Z = [(i, j) for i in 1:n for j in i+1:n if ismissing(D[i, j])]
    W = sort(unique(D[i, j] for i in 1:n for j in i+1:n if !ismissing(D[i, j])))
    m = W[1]
    holes_of(q) = count(((i, j),) -> i == q || j == q, Z)
    p = argmin(holes_of, 1:n)
    sort!(Z; by = e -> (p in e ? 0 : 1))
    hp = holes_of(p)
    cache = Vector{Vector{Int}}()
    pref = Dict{Tuple{Int, Int}, Int}()              # valeur à essayer d'abord, selon d̂_{σ0}
    if variant == :C && σ0 !== nothing
        push!(cache, σ0)
        H = least_completion(σ0, D)
        for (i, j) in Z; pref[(i, j)] = H[i, j]; end
    end
    calls = hits = 0
    leaves = Vector{Dict{Tuple{Int, Int}, Int}}()
    pres = Dict{Tuple{Int, Int}, Int}()
    done = Ref(false)
    function check(k)
        k < hp && return true                         # comme checkB5 : ligne pivot incomplète
        if variant != :A
            Dp = prescribed(D, pres)
            for σ in cache
                if ok_order(σ, D, Dp, pres, m); hits += 1; return true; end
            end
        end
        calls += 1
        r, σ = realizable_pstree_order(D, pres, m, p)
        r && variant != :A && push!(cache, σ)
        return r
    end
    function dfs(k)
        done[] && return
        if k > length(Z)
            push!(leaves, copy(pres)); first_only && (done[] = true); return
        end
        vals = haskey(pref, Z[k]) ? vcat(pref[Z[k]], filter(!=(pref[Z[k]]), W)) : W
        for v in vals
            pres[Z[k]] = v
            check(k) && dfs(k + 1)
            delete!(pres, Z[k])
            done[] && return
        end
    end
    check(0) && dfs(1)
    return leaves, calls, hits
end

function bench(; ns, holes, trials, seed, make = incomplete_robinson, label = "Robinson à trous")
    rng = MersenneTwister(seed)
    println("\n== ", label, " (étiquettes mélangées) ==")
    println(" n  trous inst. | σ0 ok | reconnaissance : appels A  B  C   temps A  C (ms) | énumération : appels A  B  C   temps A  B  C (ms) | feuilles =")
    for n in ns, h in holes
        okσ = 0; same = true
        cf = zeros(3); tf = zeros(3); ce = zeros(3); te = zeros(3)
        for _ in 1:trials
            D0 = make(n, h, rng); P = randperm(rng, n); D = D0[P, P]
            tσ = @elapsed ((σ0, v) = lifted_order(D))
            σ0 = v == 0 ? σ0 : nothing; okσ += v == 0
            leavesA = Set{Matrix{Int}}()
            for (r, var) in enumerate((:A, :B, :C))
                t1 = @elapsed (_, c1, _) = flashlight2(D; variant = var, first_only = true, σ0 = σ0)
                t2 = @elapsed (L, c2, _) = flashlight2(D; variant = var, first_only = false, σ0 = σ0)
                extra = var == :C ? tσ : 0.0
                cf[r] += c1; tf[r] += t1 + extra; ce[r] += c2; te[r] += t2 + extra
                r == 1 && (leavesA = Set(to_matrix(D, x) for x in L))
                r > 1 && (same &= Set(to_matrix(D, x) for x in L) == leavesA)
            end
        end
        k = trials
        @printf("%2d  %5d %5d | %5d | %20.1f %5.1f %5.1f   %7.1f %6.1f | %15.1f %6.1f %6.1f   %7.1f %6.1f %6.1f | %s\n",
                n, h, k, okσ, cf[1]/k, cf[2]/k, cf[3]/k, 1000tf[1]/k, 1000tf[3]/k,
                ce[1]/k, ce[2]/k, ce[3]/k, 1000te[1]/k, 1000te[2]/k, 1000te[3]/k, same ? "oui" : "NON")
    end
end

# préchauffage (compilation)
bench(; ns = [6], holes = [2], trials = 2, seed = 99, label = "préchauffage")
bench(; ns = [8, 10, 12], holes = [2, 4, 6], trials = 20, seed = 6)
bench(; ns = [20, 30], holes = [10, 20], trials = 10, seed = 7)
bench(; ns = [8], holes = [4, 8], trials = 5, seed = 8, make = incomplete_ultra, label = "ultramétriques à trous, beaucoup d'égalités")
