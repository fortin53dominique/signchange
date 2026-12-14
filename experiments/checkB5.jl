# checkB5.jl — piste B, étape 6 : l'oracle de réalisabilité de la recherche lampe de
# poche (checkB4.jl) calculé avec le prototype PSTree de deps/robinson
# (experiments/pstree.jl) au lieu de la force brute sur les n! ordres.
#
# Oracle : une prescription partielle (trou => valeur) est réalisable s'il existe
# un ordre σ avec (n) pour la matrice D′ complétée sur les trous prescrits et un
# témoin (paire connue de D de même valeur emboîtée) pour chaque trou prescrit
# de valeur > m.
#
# Avec un PSTree : on choisit un pivot p dont la ligne est complète dans D′, on
# insère toutes les lignes (secteurs = relations de côté décidées, union-find
# à parité), on fusionne les secteurs par les gabarits locaux (N4 local,
# `infer_local!`), puis on parcourt la frontière (orientations des secteurs,
# fusion par rang, groupes d'égalité libres, boules des lignes complètes) en
# testant (n) et les témoins sur chaque ordre. La frontière contient tous les
# ordres compatibles par paires de D′, donc tous les ordres (n) : l'oracle est
# exact (contrôlé contre la force brute pour n ≤ 7).
#
# Pivot : la ligne de D ayant le moins de trous ; ses trous sont prescrits en
# premier, sans oracle tant que la ligne n'est pas complète (branchement
# aveugle sur |W|^(trous de la ligne p) au plus), puis avec l'oracle PSTree.
#
# Limite du prototype : `frontier` énumère les permutations des groupes
# d'égalité de d(p,·) ; sur les ultramétriques (beaucoup d'égalités) le coût
# explose dès n = 10–12. Il faudrait tester (n) et les témoins sur l'arbre
# normalisé (P-nœuds factorisés) ou sur le PSTree C++ de deps/pc-tree.
#
# Usage : cd experiments && julia --project=. checkB5.jl

using Antimatroid, Random
include(joinpath(@__DIR__, "..", "deps", "robinson", "experiments", "pstree.jl"))

const Diss = Matrix{Union{Int, Missing}}

function punch(D::Diss, holes::Int, rng::AbstractRNG)::Diss
    n = size(D, 1)
    pairs = shuffle(rng, [(i, j) for i in 1:n for j in i+1:n])
    for (i, j) in pairs[1:min(holes, length(pairs))]
        D[i, j] = missing
        D[j, i] = missing
    end
    return D
end

incomplete_robinson(n, holes, rng; maxinc = 2) = punch(Diss(random_robinson(n, maxinc, rng)), holes, rng)

"Critère (n)."
function crit_n(σ, D)::Bool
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

"Plus petite complétion compatible avec σ."
function least_completion(σ, D)::Matrix{Int}
    n = length(σ)
    m = minimum(D[i, j] for i in 1:n for j in i+1:n if !ismissing(D[i, j]))
    H = zeros(Int, n, n)
    for i in 1:n, j in i+1:n
        v = m
        for k in i:j, l in k+1:j
            w = D[σ[k], σ[l]]
            ismissing(w) || (v = max(v, w))
        end
        H[σ[i], σ[j]] = H[σ[j], σ[i]] = v
    end
    return H
end

function has_witness(σ, pos, D, x, y, v)::Bool
    a, b = minmax(pos[x], pos[y])
    for k in a:b, l in k+1:b
        w = D[σ[k], σ[l]]
        !ismissing(w) && w == v && return true
    end
    return false
end

prescribed(D, pres) = (Dp = copy(D); for ((x, y), v) in pres; Dp[x, y] = Dp[y, x] = v; end; Dp)

ok_order(σ, D, Dp, pres, m) = crit_n(σ, Dp) &&
    (pos = invperm(σ); all(kv -> kv[2] == m || has_witness(σ, pos, D, kv[1][1], kv[1][2], kv[2]), pres))

"Oracle force brute (référence)."
realizable_brute(D, pres, m, orders) = (Dp = prescribed(D, pres); any(σ -> ok_order(σ, D, Dp, pres, m), orders))

"""Oracle PSTree, pivot p à ligne complète dans D′. Renvoie (réalisable, taille de
la frontière parcourue)."""
function realizable_pstree(D, pres, m, p)
    Dp = prescribed(D, pres)
    n = size(D, 1)
    T = PSTree(p, n)
    for q in 1:n
        insert_row!(T, q, Dp)
    end
    T.contradiction && return false, 0
    infer_local!(T, Dp; incomplete = true)
    T.contradiction && return false, 0
    F, _, _ = frontier(T, Dp)
    for σ in F
        ok_order(σ, D, Dp, pres, m) && return true, length(F)
    end
    return false, length(F)
end

"""Recherche lampe de poche. `oracle = :brute` ou `:pstree`. Renvoie les feuilles,
le nombre d'appels à l'oracle, le nombre d'appels sautés (ligne p incomplète)
et la somme des tailles de frontière parcourues."""
function flashlight(D; oracle::Symbol, orders = nothing)
    n = size(D, 1)
    Z = [(i, j) for i in 1:n for j in i+1:n if ismissing(D[i, j])]
    W = sort(unique(D[i, j] for i in 1:n for j in i+1:n if !ismissing(D[i, j])))
    m = W[1]
    holes_of(q) = count(((i, j),) -> i == q || j == q, Z)
    p = argmin(holes_of, 1:n)
    sort!(Z; by = e -> (p in e ? 0 : 1))      # trous de la ligne p d'abord
    hp = holes_of(p)
    calls = skipped = fsize = 0
    leaves = Vector{Dict{Tuple{Int, Int}, Int}}()
    pres = Dict{Tuple{Int, Int}, Int}()
    function check(k)            # k trous prescrits
        if oracle == :brute
            calls += 1
            return realizable_brute(D, pres, m, orders)
        elseif k < hp
            skipped += 1
            return true
        else
            calls += 1
            r, f = realizable_pstree(D, pres, m, p)
            fsize += f
            return r
        end
    end
    function dfs(k)
        if k > length(Z)
            push!(leaves, copy(pres))
            return
        end
        for v in W
            pres[Z[k]] = v
            check(k) && dfs(k + 1)
            delete!(pres, Z[k])
        end
    end
    check(0) && dfs(1)
    return leaves, calls, skipped, fsize
end

function to_matrix(D, pres)
    n = size(D, 1)
    H = zeros(Int, n, n)
    for i in 1:n, j in 1:n
        i == j && continue
        H[i, j] = ismissing(D[i, j]) ? pres[minmax(i, j)] : D[i, j]
    end
    return H
end

"Validation contre la force brute (n ≤ 7)."
function validate(; ns, holes, trials, seed)
    rng = MersenneTwister(seed)
    println("\n== validation : oracle PSTree contre force brute (Robinson à trous) ==")
    println("n  trous | inst. | d̂ identiques | appels brute  appels PSTree  sautés | frontière moy/appel  n!")
    for n in ns, h in holes
        orders = allperms(collect(1:n))
        same = 0; cb = cp = sk = 0; fs = 0; k = 0
        for _ in 1:trials
            D = incomplete_robinson(n, h, rng)
            k += 1
            lb, c1, _, _ = flashlight(D; oracle = :brute, orders = orders)
            lp, c2, s2, f2 = flashlight(D; oracle = :pstree)
            truth = Set(least_completion(σ, D) for σ in orders if crit_n(σ, D))
            same += (Set(to_matrix(D, x) for x in lp) == truth == Set(to_matrix(D, x) for x in lb)) &&
                    length(lp) == length(truth)
            cb += c1; cp += c2; sk += s2; fs += f2
        end
        println(n, "  ", lpad(h, 5), " | ", lpad(k, 5), " | ", lpad(same, 12), " | ", lpad(round(cb / k, digits = 1), 12), " ",
                lpad(round(cp / k, digits = 1), 13), " ", lpad(round(sk / k, digits = 1), 7), " | ",
                lpad(round(fs / max(cp, 1), digits = 1), 19), "  ", factorial(n))
    end
end

incomplete_ultra(n, holes, rng) = punch(Diss(random_ultrametric(n, rng)), holes, rng)

"Passage à l'échelle (sans force brute)."
function scaling(; ns, holes, trials, seed, make = incomplete_robinson, label = "Robinson à trous")
    rng = MersenneTwister(seed)
    println("\n== passage à l'échelle : oracle PSTree seul (", label, ") ==")
    println("n  trous | inst. | #d̂ moy max | appels moy  sautés moy | frontière moy/appel | temps moy (s)")
    for n in ns, h in holes
        nd = mx = c = s = f = 0; t = 0.0
        for _ in 1:trials
            D = make(n, h, rng)
            t += @elapsed (lp, c2, s2, f2) = flashlight(D; oracle = :pstree)
            nd += length(lp); mx = max(mx, length(lp)); c += c2; s += s2; f += f2
        end
        println(n, "  ", lpad(h, 5), " | ", lpad(trials, 5), " | ", lpad(round(nd / trials, digits = 2), 6), " ", lpad(mx, 3), " | ",
                lpad(round(c / trials, digits = 1), 10), " ", lpad(round(s / trials, digits = 1), 10), " | ",
                lpad(round(f / max(c, 1), digits = 1), 19), " | ", lpad(round(t / trials, digits = 3), 12))
    end
end

validate(; ns = 4:7, holes = 1:4, trials = 30, seed = 5)
scaling(; ns = [8, 10, 12], holes = [2, 4, 6], trials = 10, seed = 6)
scaling(; ns = [20, 30], holes = [10, 20], trials = 3, seed = 7)
# Limite : avec beaucoup d'égalités, `frontier` énumère toutes les permutations
# des groupes d'égalité (P-nœuds non factorisés) ; n = 10 avec 8 trous prend
# déjà ~25 s par instance, n = 12 ne termine pas en quelques minutes.
scaling(; ns = [8], holes = [4, 8], trials = 3, seed = 8, make = incomplete_ultra, label = "ultramétriques à trous, beaucoup d'égalités")
