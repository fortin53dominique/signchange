# checkB4.jl — piste B, étape 5 : énumérer les complétions minimales d̂ par une
# recherche « lampe de poche » (flashlight) sur les trous, sans énumérer les ordres.
#
# Rappel (resultB.tex, checkB3.jl) : pour un ordre complétable σ,
#   d̂_σ(p) = max({m} ∪ {d(q) : q connue, [q] ⊆ [p] dans σ}),
# et les ordres complétables sont ∪_σ F(d̂_σ) (union de PQ-trees).
#
# Prescription partielle : une valeur v(p) ∈ W (W = valeurs connues, m comprise) pour
# certains trous p. Elle est *réalisable* s'il existe un ordre σ tel que
#   (i)  (n) vaut pour D complétée sur les trous prescrits (les autres restent
#        manquants) : aucune paire connue de valeur > v(p) n'est emboîtée dans p ;
#   (ii) pour chaque trou prescrit avec v(p) > m, une paire connue de D de valeur
#        v(p) est emboîtée dans p (le témoin).
# Alors d̂_σ(p) = v(p) pour les trous prescrits. Une prescription totale réalisable
# est exactement un d̂ : les feuilles de la recherche sont en bijection avec les d̂,
# sans doublon, et la recherche fait au plus 1 + b·|W|·#d̂ appels à l'oracle de
# réalisabilité (b = nombre de trous) : chaque nœud réalisable est un préfixe d'un
# d̂, et chacun teste |W| fils. À comparer aux |W|^b prescriptions totales.
#
# L'oracle est NP-difficile en général (reconnaissance des matrices de Robinson
# incomplètes, NP-complète) ; ici il est calculé par force brute sur les ordres,
# pour compter les appels. Dans un vrai algorithme, il serait fourni par les
# PQ-trees / PS-trees (même test que `completion_union`, plus les témoins).
#
# Usage : cd experiments && julia --project=. checkB4.jl

using Antimatroid, Random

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

function incomplete_any(n, holes, rng; vmax = 4)
    D = Diss(zeros(Int, n, n))
    for i in 1:n, j in i+1:n
        D[i, j] = D[j, i] = rand(rng, 1:vmax)
    end
    return punch(D, holes, rng)
end

"Critère (n) sur une matrice à trous."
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

"Une paire connue de D de valeur v est-elle emboîtée dans [x,y] dans σ ?"
function has_witness(σ, pos, D, x, y, v)::Bool
    a, b = minmax(pos[x], pos[y])
    for k in a:b, l in k+1:b
        w = D[σ[k], σ[l]]
        !ismissing(w) && w == v && return true
    end
    return false
end

"Oracle (force brute) : la prescription `pres` (trou => valeur) est-elle réalisable ?"
function realizable(D, pres::Dict{Tuple{Int, Int}, Int}, m, orders)::Bool
    Dp = copy(D)
    for ((x, y), v) in pres
        Dp[x, y] = Dp[y, x] = v
    end
    for σ in orders
        crit_n(σ, Dp) || continue
        pos = invperm(σ)
        all(kv -> kv[2] == m || has_witness(σ, pos, D, kv[1][1], kv[1][2], kv[2]), pres) && return true
    end
    return false
end

"Recherche lampe de poche : toutes les prescriptions totales réalisables, et le nombre d'appels à l'oracle."
function flashlight(D, orders)
    n = size(D, 1)
    Z = [(i, j) for i in 1:n for j in i+1:n if ismissing(D[i, j])]
    W = sort(unique(D[i, j] for i in 1:n for j in i+1:n if !ismissing(D[i, j])))
    m = W[1]
    calls = 0
    leaves = Vector{Dict{Tuple{Int, Int}, Int}}()
    pres = Dict{Tuple{Int, Int}, Int}()
    function dfs(k)
        if k > length(Z)
            push!(leaves, copy(pres))
            return
        end
        for v in W   # W contient m
            pres[Z[k]] = v
            calls += 1
            realizable(D, pres, m, orders) && dfs(k + 1)
            delete!(pres, Z[k])
        end
    end
    calls += 1
    realizable(D, pres, m, orders) && dfs(1)
    return leaves, calls, length(Z), length(W)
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

function run(make; ns, holes, trials, seed, label)
    rng = MersenneTwister(seed)
    println("\n== ", label, " ==")
    println("n  trous | inst. (c)≠∅ | #d̂ moy  feuilles = d̂ | appels moy  borne 1+b|W|#d̂ moy  |W|^b moy | appels max / borne")
    for n in ns, h in holes
        h > n * (n - 1) ÷ 2 - 2 && continue
        orders = allperms(collect(1:n))
        k = nd = ok = 0; calls = bound = full = 0.0; ratio = 0.0
        inst = 0
        for _ in 1:trials
            D = make(n, h, rng)
            inst += 1
            C = [σ for σ in orders if crit_n(σ, D)]
            isempty(C) && continue
            k += 1
            truth = Set(least_completion(σ, D) for σ in C)
            leaves, c, b, w = flashlight(D, orders)
            found = Set(to_matrix(D, p) for p in leaves)
            ok += (found == truth && length(leaves) == length(truth))
            nd += length(truth)
            calls += c
            bd = 1 + b * w * length(truth)       # w = |W| valeurs, m comprise
            bound += bd
            full += float(w)^b
            ratio = max(ratio, c / bd)
        end
        kk = max(k, 1)
        println(n, "  ", lpad(h, 5), " | ", lpad(inst, 5), " ", lpad(k, 4), " | ", lpad(round(nd / kk, digits = 2), 6), " ",
                lpad(ok, 12), " | ", lpad(round(calls / kk, digits = 1), 10), " ", lpad(round(bound / kk, digits = 1), 24), " ",
                lpad(round(full / kk, digits = 1), 14), " | ", lpad(round(ratio, digits = 2), 6))
    end
end

run(incomplete_robinson; ns = 4:7, holes = 1:5, trials = 50, seed = 1, label = "Robinson à trous")
run(incomplete_any; ns = 4:6, holes = 2:2:8, trials = 100, seed = 2, label = "matrices quelconques à trous")
