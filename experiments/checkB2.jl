# checkB2.jl — piste B, étape 2 : les écarts (b) ∖ (c) de checkB1.jl viennent-ils
# tous de remplissages forcés contradictoires sur une entrée partagée ?
#
# Pour un ordre σ et un seuil t parmi les valeurs connues de D, la matrice de
# signes S_t est symétrique : S_t[x,y] = +1 si d(x,y) ≤ t (et S_t[x,x] = +1),
# -1 si d(x,y) > t, 0 si d(x,y) manque. Dans la ligne x lue selon σ, un zéro en y
#   - est forcé à +1 s'il y a un +1 au-delà de y (plus loin de x, du même côté),
#   - est forcé à -1 s'il y a un -1 entre x et y.
# La ligne x et la ligne y forcent la même entrée d(x,y) = d(y,x).
#
# Critères comparés :
#   (a)  signes par ligne (checkB1.jl), seuils = valeurs connues de D ;
#   (a2) (a) et aucun conflit direct : pour aucun t, aucune entrée manquante n'est
#        forcée à +1 par une de ses deux lignes et à -1 par l'autre ;
#   (a3) (a) et propagation : on remplit les zéros forcés de S_t jusqu'au point
#        fixe, sans rencontrer de conflit (seuil par seuil) ;
#   (n)  emboîtement : pour deux paires connues {c,d} ⊆ [a,b] dans σ (intervalle
#        de σ), d(c,d) ≤ d(a,b) ;
#   (c)  completable (recopié de checkB1.jl).
#
# Conjecture : (a2) ⇔ (a3) ⇔ (n) ⇔ (c). Argument : les inégalités de Robinson
# d(x,z) ≥ d(x,y), d(x,z) ≥ d(y,z) engendrent par transitivité exactement
# l'emboîtement des intervalles. Si [c,d] ⊆ [a,b] avec d(c,d) > d(a,b), les
# deux paires intermédiaires {a,d} et {c,b} sont soit connues (et (b) échoue),
# soit manquantes ; au seuil t = d(a,b), l'entrée d(a,d) est alors forcée à +1
# par la ligne a (+1 en b, au-delà de d) et à -1 par la ligne d (-1 en c, entre
# d et a) : un conflit direct, sans chaîne plus longue.
#
# Deux familles d'instances : Robinson à trous (même générateur que checkB1.jl)
# et matrices quelconques à trous (entiers 1…4), restreintes aux ordres (b).
#
# Usage : cd experiments && julia --project=. checkB2.jl

using Antimatroid, Random

const Diss = Matrix{Union{Int, Missing}}

"Dissimilarité de Robinson aléatoire (compatible avec 1 < … < n), avec `holes` paires manquantes."
function incomplete_robinson(n::Int, holes::Int, rng::AbstractRNG; maxinc::Int = 2)::Diss
    return punch(Diss(random_robinson(n, maxinc, rng)), holes, rng)
end

"Dissimilarité symétrique quelconque (entiers 1…vmax), avec `holes` paires manquantes."
function incomplete_any(n::Int, holes::Int, rng::AbstractRNG; vmax::Int = 4)::Diss
    D = Diss(zeros(Int, n, n))
    for i in 1:n, j in i+1:n
        D[i, j] = D[j, i] = rand(rng, 1:vmax)
    end
    return punch(D, holes, rng)
end

function punch(D::Diss, holes::Int, rng::AbstractRNG)::Diss
    n = size(D, 1)
    pairs = shuffle(rng, [(i, j) for i in 1:n for j in i+1:n])
    for (i, j) in pairs[1:min(holes, length(pairs))]
        D[i, j] = missing
        D[j, i] = missing
    end
    return D
end

"Valeurs connues hors diagonale, triées : les seuils."
thresholds(D::Diss)::Vector{Int} =
    sort(unique(D[i, j] for i in 1:size(D, 1) for j in i+1:size(D, 1) if !ismissing(D[i, j])))

"Paires manquantes {x,y}, x < y."
missing_pairs(D::Diss) = [(i, j) for i in 1:size(D, 1) for j in i+1:size(D, 1) if ismissing(D[i, j])]

"Matrice de signes S_t, indexée par les éléments (pas par les positions)."
function sign_matrix(D::Diss, t::Int)::Matrix{Int8}
    n = size(D, 1)
    return Int8[x == y ? 1 : ismissing(D[x, y]) ? 0 : (D[x, y] <= t ? 1 : -1) for x in 1:n, y in 1:n]
end

"""
Signe forcé sur l'entrée (x,y) par la ligne x, lue selon σ (`pos` = positions) :
+1, -1, 0 (rien de forcé) ou 2 (forcé dans les deux sens : la ligne x viole (a)).
"""
function forced(S::Matrix{Int8}, σ::Vector{Int}, pos::Vector{Int}, x::Int, y::Int)::Int
    p, q = pos[x], pos[y]
    n = length(σ)
    beyond = q > p ? (q+1:n) : (1:q-1)
    between = q > p ? (p+1:q-1) : (q+1:p-1)
    fp = any(r -> S[x, σ[r]] == 1, beyond)
    fm = any(r -> S[x, σ[r]] == -1, between)
    return fp && fm ? 2 : fp ? 1 : fm ? -1 : 0
end

"Ligne x de S_t : en s'éloignant de x de chaque côté, pas de +1 après un -1."
function row_ok(S::Matrix{Int8}, σ::Vector{Int}, pos::Vector{Int}, x::Int)::Bool
    p = pos[x]
    for side in (p+1:length(σ), p-1:-1:1)
        seen_minus = false
        for r in side
            v = S[x, σ[r]]
            v == -1 && (seen_minus = true)
            v == 1 && seen_minus && return false
        end
    end
    return true
end

"Critère (a)."
crit_a(σ, Ss, pos) = all(row_ok(S, σ, pos, x) for S in Ss for x in σ)

"Critère (a2) : (a) et aucun conflit direct entre les deux lignes d'une entrée manquante."
function crit_a2(σ, Ss, pos, Z)::Bool
    crit_a(σ, Ss, pos) || return false
    for S in Ss, (x, y) in Z
        f1, f2 = forced(S, σ, pos, x, y), forced(S, σ, pos, y, x)
        (f1 == 1 && f2 == -1 || f1 == -1 && f2 == 1) && return false
    end
    return true
end

"Critère (a3) : (a) et propagation des remplissages forcés jusqu'au point fixe, seuil par seuil."
function crit_a3(σ, Ss, pos, Z)::Bool
    crit_a(σ, Ss, pos) || return false
    for S0 in Ss
        S = copy(S0)
        changed = true
        while changed
            changed = false
            for (x, y) in Z
                S[x, y] == 0 || continue
                f1, f2 = forced(S, σ, pos, x, y), forced(S, σ, pos, y, x)
                (f1 == 2 || f2 == 2) && return false
                (f1 * f2 == -1) && return false
                v = f1 != 0 ? f1 : f2
                if v != 0
                    S[x, y] = S[y, x] = Int8(v)
                    changed = true
                end
            end
        end
    end
    return true
end

"Critère (n) : deux paires connues emboîtées dans σ ont des valeurs dans le même ordre."
function crit_n(σ::Vector{Int}, D::Diss)::Bool
    n = length(σ)
    for i in 1:n, j in i+1:n
        ismissing(D[σ[i], σ[j]]) && continue
        for k in i:j, l in k+1:j
            (k, l) == (i, j) && continue
            v = D[σ[k], σ[l]]
            !ismissing(v) && v > D[σ[i], σ[j]] && return false
        end
    end
    return true
end

"""
Critère (c), recopié de checkB1.jl (cas symétrique de `completable` dans
deps/robinson/experiments/pqtree/pqtrees.jl).
"""
function completable(σ::Vector{Int}, D::Diss)::Bool
    n = length(σ)
    id(i::Int, j::Int) = i < j ? (i, j) : (j, i)
    geq = Dict{Tuple{Int, Int}, Vector{Tuple{Int, Int}}}()
    add!(u, w) = push!(get!(geq, u, Tuple{Int, Int}[]), w)
    for a in 1:n, b in a+1:n, c in b+1:n
        x, y, z = σ[a], σ[b], σ[c]
        add!(id(x, z), id(x, y))
        add!(id(x, z), id(y, z))
    end
    val(p::Tuple{Int, Int}) = D[p[1], p[2]]
    for s in keys(geq)
        ismissing(val(s)) && continue
        seen = Set([s])
        stack = [s]
        while !isempty(stack)
            u = pop!(stack)
            for w in get(geq, u, Tuple{Int, Int}[])
                w in seen && continue
                push!(seen, w)
                push!(stack, w)
                !ismissing(val(w)) && val(w) > val(s) && return false
            end
        end
    end
    return true
end

mutable struct Tally
    instances::Int
    orders::Int     # ordres (b), compatibles par paires
    a::Int
    a2::Int
    a3::Int
    nest::Int
    c::Int
    a_ne_b::Int     # (a) ≠ (b) sur tous les ordres (attendu : 0)
    a2_ne_c::Int
    a3_ne_c::Int
    n_ne_c::Int
    gap::Int        # (b) ∖ (c) : les écarts de checkB1.jl
end
Tally() = Tally(0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)

function run(make; ns, holes, trials, seed, label)
    rng = MersenneTwister(seed)
    println("\n== ", label, " ==")
    println("n  trous | instances  ordres(b) |    (a)   (a2)   (a3)    (n)    (c) | (b)∖(c) | (a)≠(b) (a2)≠(c) (a3)≠(c) (n)≠(c)")
    for n in ns, h in holes
        h > n * (n - 1) ÷ 2 - 1 && continue
        T = Tally()
        orders = allperms(collect(1:n))
        for _ in 1:trials
            D = make(n, h, rng)
            T.instances += 1
            ts = thresholds(D)
            Ss = [sign_matrix(D, t) for t in ts]
            Z = missing_pairs(D)
            for σ in orders
                pos = invperm(σ)
                a = crit_a(σ, Ss, pos)
                b = is_compatible(σ, D)
                T.a_ne_b += a != b
                b || continue
                a2, a3 = crit_a2(σ, Ss, pos, Z), crit_a3(σ, Ss, pos, Z)
                nn, c = crit_n(σ, D), completable(σ, D)
                T.orders += 1
                T.a += a; T.a2 += a2; T.a3 += a3; T.nest += nn; T.c += c
                T.gap += !c
                T.a2_ne_c += a2 != c
                T.a3_ne_c += a3 != c
                T.n_ne_c += nn != c
            end
        end
        println(lpad(n, 1), "  ", lpad(h, 5), " | ", lpad(T.instances, 9), " ", lpad(T.orders, 10), " | ",
                lpad(T.a, 6), " ", lpad(T.a2, 6), " ", lpad(T.a3, 6), " ", lpad(T.nest, 6), " ", lpad(T.c, 6), " | ",
                lpad(T.gap, 7), " | ", lpad(T.a_ne_b, 7), " ", lpad(T.a2_ne_c, 8), " ", lpad(T.a3_ne_c, 8), " ", lpad(T.n_ne_c, 7))
    end
end

"Un écart (b) ∖ (c) pour n = 4 et σ = 1 2 4 3, avec ses conflits directs."
function smallest_gap()
    σ = [1, 2, 4, 3]
    pos = invperm(σ)
    rng = MersenneTwister(1)
    for _ in 1:100_000
        D = incomplete_robinson(4, rand(rng, 1:3), rng)
        is_compatible(σ, D) && !completable(σ, D) || continue
        println("\n== exemple d'écart : n = 4, σ = 1 2 4 3 (missing = entrée manquante) ==")
        show(stdout, "text/plain", D)
        println()
        report_conflicts(σ, pos, D)
        return
    end
    println("\n(aucun écart trouvé pour σ = 1 2 4 3)")
end

function report_conflicts(σ, pos, D)
    for t in thresholds(D), (x, y) in missing_pairs(D)
        S = sign_matrix(D, t)
        f1, f2 = forced(S, σ, pos, x, y), forced(S, σ, pos, y, x)
        f1 * f2 == -1 && println("  seuil $t : d($x,$y) forcé à ", f1 > 0 ? "+1" : "-1",
                                 " par la ligne $x et à ", f2 > 0 ? "+1" : "-1", " par la ligne $y")
    end
end

run(incomplete_robinson; ns = 4:7, holes = 1:5, trials = 50, seed = 1, label = "Robinson à trous")
run(incomplete_any; ns = 4:6, holes = 1:12, trials = 300, seed = 2, label = "matrices quelconques à trous, ordres (b)")
smallest_gap()
