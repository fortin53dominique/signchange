# checkB3.jl — piste B, étape 4 : des ordres complétables (c) aux PQ-trees.
#
# Par le théorème de paper/resultB.tex, σ est complétable ssi (n), et la plus
# petite complétion compatible avec σ est
#     d̂_σ(p) = max({m} ∪ {d(q) : q connue, [q] ⊆ [p] dans σ}),   m = plus petite valeur connue.
# Chaque d̂_σ est une dissimilarité de Robinson complète : ses ordres compatibles
# F(d̂_σ) sont la frontière d'un PQ-tree (les boules sont des intervalles), et
# F(d̂_σ) ⊆ (c). Donc (c) = ∪_σ F(d̂_σ) : une union de PQ-trees indexée par les
# complétions minimales, sans brancher sur les valeurs des entrées manquantes.
#
# Questions :
#   (q1) partition : τ ∈ F(d̂_σ) ⇒ d̂_τ = d̂_σ ? (les classes « même d̂ » sont-elles
#        exactement des frontières de PQ-trees ?)
#   (q2) nombre de complétions minimales distinctes, nombre de F(d̂) maximaux pour
#        l'inclusion (PQ-trees nécessaires dans cette famille) ;
#   (q3) (c) est-il lui-même une frontière de PQ-tree ?
#   (m)  monotonie : τ ∈ F(d̂_σ) ⇒ d̂_τ ≤ d̂_σ (d̂_σ est une complétion compatible
#        avec τ, et d̂_τ est la plus petite) — contrôle ;
#   (q4) les F(d̂) maximaux sont-ils les classes de complétion maximales (PQ-trees
#        de `completion_union` dans deps/robinson), calculées ici par force brute
#        sur toutes les complétions à valeurs représentatives ?
#
# Usage : cd experiments && julia --project=. checkB3.jl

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

"Critère (n) (= (c) par le théorème de resultB.tex)."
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

"Plus petite complétion compatible avec σ (indexée par les éléments)."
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

"Ensembles consécutifs dans tous les ordres de F (taille 2 à n-1)."
function common_intervals(F, n)
    S = Vector{Vector{Int}}()
    for mask in 1:(2^n - 2)
        X = [x for x in 1:n if (mask >> (x - 1)) & 1 == 1]
        2 <= length(X) <= n - 1 || continue
        all(σ -> consecutive(σ, X), F) && push!(S, X)
    end
    return S
end

function consecutive(σ, X)
    p = sort([findfirst(==(x), σ) for x in X])
    return p[end] - p[1] == length(X) - 1
end

"F est-il la frontière d'un PQ-tree ? (F = ordres respectant ses intervalles communs)"
function is_pq_frontier(F::Set{Vector{Int}}, orders, n)::Bool
    isempty(F) && return true
    S = common_intervals(F, n)
    return count(σ -> all(X -> consecutive(σ, X), S), orders) == length(F)
end

mutable struct Tally
    instances::Int
    nonempty::Int
    orders_c::Int
    classes::Int        # complétions minimales distinctes (somme)
    maxclasses::Int     # F(d̂) maximaux (somme)
    worst::Int          # max de F(d̂) maximaux sur une instance
    q1_bad::Int         # instances où la partition échoue
    q3_pq::Int          # instances où (c) est une frontière de PQ-tree
    mono_bad::Int       # instances où (m) échoue (attendu : 0)
end
Tally() = Tally(0, 0, 0, 0, 0, 0, 0, 0, 0)

function run(make; ns, holes, trials, seed, label)
    rng = MersenneTwister(seed)
    println("\n== ", label, " ==")
    println("n  trous | instances (c)≠∅  ordres(c) | d̂ distincts  F(d̂) max.  max/inst | partition échoue | (c) PQ | (m) échoue")
    for n in ns, h in holes
        h > n * (n - 1) ÷ 2 - 2 && continue
        T = Tally()
        orders = allperms(collect(1:n))
        for _ in 1:trials
            D = make(n, h, rng)
            T.instances += 1
            C = [σ for σ in orders if crit_n(σ, D)]
            isempty(C) && continue
            T.nonempty += 1
            T.orders_c += length(C)
            cls = Dict{Matrix{Int}, Set{Vector{Int}}}()
            lc = Dict{Vector{Int}, Matrix{Int}}()
            for σ in C
                H = least_completion(σ, D)
                lc[σ] = H
                haskey(cls, H) || (cls[H] = Set(τ for τ in orders if is_compatible(τ, H)))
            end
            Fs = collect(values(cls))
            # contrôle : ∪ F(d̂) = (c)
            @assert union(Fs...) == Set(C)
            T.classes += length(Fs)
            nmax = count(F -> !any(G -> G !== F && F ⊊ G, Fs), Fs)
            T.maxclasses += nmax
            T.worst = max(T.worst, nmax)
            bad = any(H -> any(τ -> lc[τ] != H, cls[H]), keys(cls))
            T.q1_bad += bad
            T.q3_pq += is_pq_frontier(Set(C), orders, n)
            T.mono_bad += any(H -> any(τ -> !all(lc[τ] .<= H), cls[H]), keys(cls))
        end
        k = max(T.nonempty, 1)
        println(n, "  ", lpad(h, 5), " | ", lpad(T.instances, 9), " ", lpad(T.nonempty, 5), " ", lpad(T.orders_c, 10), " | ",
                lpad(round(T.classes / k, digits = 2), 11), " ", lpad(round(T.maxclasses / k, digits = 2), 10), " ",
                lpad(T.worst, 9), " | ", lpad(T.q1_bad, 16), " | ", lpad(T.q3_pq, 6), " | ", lpad(T.mono_bad, 10))
    end
end

using Base.Iterators: product

"Ensembles F maximaux des ordres compatibles des complétions (valeurs représentatives : 2v, 2v+1, 2·min-1)."
function completion_classes(D, orders)
    n = size(D, 1)
    vals = sort(unique(2 * D[i, j] for i in 1:n for j in i+1:n if !ismissing(D[i, j])))
    cand = sort(unique(vcat(vals, vals .+ 1, [vals[1] - 1])))
    Z = missing_pairs(D)
    E = Matrix{Int}(undef, n, n)
    Fs = Set{Set{Vector{Int}}}()
    for c in product(fill(cand, length(Z))...)
        for i in 1:n, j in 1:n
            E[i, j] = ismissing(D[i, j]) ? 0 : 2 * D[i, j]
        end
        for (k, (i, j)) in enumerate(Z)
            E[i, j] = E[j, i] = c[k]
        end
        F = Set(τ for τ in orders if is_compatible(τ, E))
        isempty(F) || push!(Fs, F)
    end
    return Set(F for F in Fs if !any(G -> F ⊊ G, Fs))
end

missing_pairs(D) = [(i, j) for i in 1:size(D, 1) for j in i+1:size(D, 1) if ismissing(D[i, j])]

function run_q4(make; ns, holes, trials, seed, label)
    rng = MersenneTwister(seed)
    println("\n== (q4) ", label, " ==")
    println("n  trous | inst. | F max. compl.  F(d̂) max. | familles égales | F(d̂) max. ⊆ compl. max.")
    for n in ns, h in holes
        orders = allperms(collect(1:n))
        k = a = b = eq = inc = 0
        for _ in 1:trials
            D = make(n, h, rng)
            C = [σ for σ in orders if crit_n(σ, D)]
            isempty(C) && continue
            k += 1
            cls = Dict{Matrix{Int}, Set{Vector{Int}}}()
            for σ in C
                H = least_completion(σ, D)
                haskey(cls, H) || (cls[H] = Set(τ for τ in orders if is_compatible(τ, H)))
            end
            Fd = collect(values(cls))
            Md = Set(F for F in Fd if !any(G -> F ⊊ G, Fd))
            Mc = completion_classes(D, orders)
            a += length(Mc); b += length(Md)
            eq += Mc == Md; inc += issubset(Md, Mc)
        end
        println(n, "  ", lpad(h, 5), " | ", lpad(k, 5), " | ", lpad(round(a / k, digits = 2), 13), " ",
                lpad(round(b / k, digits = 2), 10), " | ", lpad(eq, 15), " | ", lpad(inc, 22))
    end
end

run(incomplete_robinson; ns = 4:7, holes = 1:5, trials = 50, seed = 1, label = "Robinson à trous")
run(incomplete_any; ns = 4:6, holes = 2:2:10, trials = 300, seed = 2, label = "matrices quelconques à trous")
run_q4(incomplete_robinson; ns = 4:6, holes = 1:3, trials = 40, seed = 3, label = "Robinson à trous")
run_q4(incomplete_any; ns = 4:5, holes = 2:3, trials = 100, seed = 4, label = "matrices quelconques à trous")
