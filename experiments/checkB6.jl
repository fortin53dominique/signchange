# checkB6.jl — piste B, étape 11 : le relevé (lifted map) de la condition
# suffisante du Q-sous-différentiel, sur la relaxation par le comptage.
#
# Pour un ordre σ fixé et un seuil t, chaque entrée manquante {x,y} est dupliquée
# en deux copies y[x,{x,y}] (ligne de x) et y[y,{x,y}] (ligne de y) dans [-1,1] :
# application relevée ℝᵖ → ℝⁿ. Le système linéaire L_t(σ) demande que chaque
# demi-ligne de S_t, lue en s'éloignant de la diagonale (+1), soit non croissante
# (forme continue de τ° ≤ 1), avec les égalités de couplage y[x,p] = y[y,p] ;
# L°_t(σ) est le même système sans couplage.
#
# Ces systèmes ne contiennent que des contraintes de différence y_b ≤ y_a, des
# égalités et des bornes : leur réalisabilité se décide exactement, sans solveur
# de PL, par propagation des bornes (lo, hi) jusqu'au point fixe ; le système est
# réalisable ssi lo ≤ hi partout, et alors y = lo en est une solution.
#
# On vérifie sur toutes les paires (instance, ordre) :
#   1. L°_t(σ) réalisable pour tout t  ⇔ (b) ;
#   2. L_t(σ) réalisable pour tout t   ⇔ (c) = (n), avec une solution ±1
#      (l'arrondi y ↦ signe(y), 0 ↦ +1, garde les contraintes) ;
#   3. L_t(σ) irréalisable ⇒ une ligne seule, ou deux lignes x, y avec l'égalité
#      de leur entrée partagée, sont déjà irréalisables : certificat porté par une
#      violation de (b) ou par un conflit direct (thm:resultB) ;
#   4. les entrées où la propagation couplée se contredit (lo > hi) contiennent
#      un conflit direct.
#
# Usage : cd experiments && julia --project=. checkB6.jl   (Random seulement)

using Random

const MISSING_ = typemin(Int)
ismiss(v) = v == MISSING_

function punch(D::Matrix{Int}, holes::Int, rng::AbstractRNG)
    n = size(D, 1)
    pairs = [(i, j) for i in 1:n for j in i+1:n]
    shuffle!(rng, pairs)
    E = copy(D)
    for (i, j) in pairs[1:min(holes, length(pairs))]
        E[i, j] = E[j, i] = MISSING_
    end
    p = randperm(rng, n)
    return E[p, p]
end

function random_robinson(n, rng; maxinc = 2)
    D = zeros(Int, n, n)
    for k in 1:n-1, i in 1:n-k
        j = i + k
        base = k > 1 ? max(D[i, j-1], D[i+1, j]) : 0
        D[i, j] = D[j, i] = base + rand(rng, (k == 1 ? 1 : 0):maxinc)
    end
    return D
end

function random_any(n, rng; vmax = 4)
    D = zeros(Int, n, n)
    for i in 1:n, j in i+1:n
        D[i, j] = D[j, i] = rand(rng, 1:vmax)
    end
    return D
end

function crit_n(s, D)
    n = length(s)
    for a in 1:n, b in a+1:n
        dp = D[s[a], s[b]]
        ismiss(dp) && continue
        for c in a:b, d in c+1:b
            dq = D[s[c], s[d]]
            !ismiss(dq) && dq > dp && return false
        end
    end
    return true
end

function crit_b(s, D)
    n = length(s)
    for a in 1:n, b in a+1:n, c in b+1:n
        u, v, w = s[a], s[b], s[c]
        duw = D[u, w]
        ismiss(duw) && continue
        (!ismiss(D[u, v]) && D[u, v] > duw) && return false
        (!ismiss(D[v, w]) && D[v, w] > duw) && return false
    end
    return true
end

function half_rows(s, x)
    p = findfirst(==(x), s)
    return (reverse(s[1:p-1]), s[p+1:end])
end

"""Feasibility of the rows `rows` at threshold t, coupled or not, by bound
propagation. Returns (feasible, set of missing pairs whose copies contradict)."""
function feasible(s, D, t, rows, couple)
    n = size(D, 1)
    var = Dict{Tuple{Int, Int}, Int}()
    for x in rows, y in 1:n
        (y != x && ismiss(D[x, y])) && (var[(x, y)] = length(var) + 1)
    end
    lo = fill(-1, length(var)); hi = fill(1, length(var))
    # constraints "b ≤ a" between terms: (:c, ±1) constants or (:v, index)
    cons = Tuple{Tuple{Symbol, Int}, Tuple{Symbol, Int}}[]
    term(x, y) = ismiss(D[x, y]) ? (:v, var[(x, y)]) : (:c, D[x, y] <= t ? 1 : -1)
    for x in rows, h in half_rows(s, x)
        seq = vcat([(:c, 1)], [term(x, y) for y in h])
        for k in 1:length(seq)-1
            a, b = seq[k], seq[k+1]
            if a[1] == :c && b[1] == :c
                b[2] > a[2] && return false, Set{Tuple{Int, Int}}()
            else
                push!(cons, (a, b))
            end
        end
    end
    eqs = Tuple{Int, Int}[]
    if couple
        for ((x, y), i) in var
            (x < y && haskey(var, (y, x))) && push!(eqs, (i, var[(y, x)]))
        end
    end
    val(tm, arr) = tm[1] == :c ? tm[2] : arr[tm[2]]
    changed = true
    while changed
        changed = false
        for (a, b) in cons          # b ≤ a : hi[b] ≤ hi[a], lo[a] ≥ lo[b]
            if b[1] == :v
                u = val(a, hi)
                u < hi[b[2]] && (hi[b[2]] = u; changed = true)
            end
            if a[1] == :v
                l = val(b, lo)
                l > lo[a[2]] && (lo[a[2]] = l; changed = true)
            end
        end
        for (i, j) in eqs
            m = min(hi[i], hi[j]); M = max(lo[i], lo[j])
            (hi[i] != m || hi[j] != m) && (hi[i] = hi[j] = m; changed = true)
            (lo[i] != M || lo[j] != M) && (lo[i] = lo[j] = M; changed = true)
        end
        any(lo .> hi) && break
    end
    bad = Set{Tuple{Int, Int}}()
    for ((x, y), i) in var
        lo[i] > hi[i] && push!(bad, (min(x, y), max(x, y)))
    end
    return all(lo .<= hi), bad
end

"Missing pairs forced to +1 by one row and to -1 by the other at threshold t."
function direct_conflicts(s, D, t)
    n = size(D, 1)
    pos = invperm(s)
    out = Set{Tuple{Int, Int}}()
    between(a, w, b) = (pos[a] < pos[w] < pos[b]) || (pos[b] < pos[w] < pos[a])
    function force(a, b)
        plus = any(z -> z != a && !ismiss(D[a, z]) && between(a, b, z) && D[a, z] <= t, 1:n)
        minus = any(w -> w != a && !ismiss(D[a, w]) && between(a, w, b) && D[a, w] > t, 1:n)
        return plus, minus
    end
    for x in 1:n, y in x+1:n
        ismiss(D[x, y]) || continue
        px, mx = force(x, y); py, my = force(y, x)
        ((px && my) || (py && mx)) && push!(out, (x, y))
    end
    return out
end

function permutations_of(n)
    out = Vector{Vector{Int}}()
    function rec(p, rest)
        isempty(rest) && (push!(out, copy(p)); return)
        for (k, r) in enumerate(rest)
            push!(p, r); rec(p, deleteat!(copy(rest), k)); pop!(p)
        end
    end
    rec(Int[], collect(1:n))
    return out
end

function run(make, ns, holes, trials, seed, label)
    rng = MersenneTwister(seed)
    println("== ", label, " ==")
    println("n trous | inst | paires (σ) | (b)=relâché | (c)=couplé | ≤2 lignes | contradictions ∋ conflit")
    for n in ns
        perms = filter(s -> s[1] < s[end], permutations_of(n))
        for h in holes
            P = s1 = s2 = s3 = s4 = 0
            for _ in 1:trials
                D = punch(make(n, rng), h, rng)
                W = sort(unique(D[i, j] for i in 1:n for j in i+1:n if !ismiss(D[i, j])))
                for s in perms
                    P += 1
                    rel = all(t -> feasible(s, D, t, 1:n, false)[1], W)
                    s1 += rel == crit_b(s, D)
                    cpl = true; two_ok = true; bad_ok = true
                    for t in W
                        ok, bad = feasible(s, D, t, 1:n, true)
                        ok && continue
                        cpl = false
                        small = any(x -> !feasible(s, D, t, [x], false)[1], 1:n) ||
                                any(!feasible(s, D, t, [x, y], true)[1] for x in 1:n for y in x+1:n)
                        two_ok &= small
                        single = any(x -> !feasible(s, D, t, [x], false)[1], 1:n)
                        single || (bad_ok &= !isempty(intersect(bad, direct_conflicts(s, D, t))))
                    end
                    s2 += cpl == crit_n(s, D)
                    s3 += two_ok
                    s4 += bad_ok
                end
            end
            println(rpad(n, 2), lpad(h, 5), " | ", lpad(trials, 4), " | ", lpad(P, 10), " | ",
                    lpad(s1, 11), " | ", lpad(s2, 10), " | ", lpad(s3, 9), " | ", lpad(s4, 10))
            flush(stdout)
        end
    end
end

run(random_robinson, [4, 5, 6, 7], [2, 4, 6], 10, 1,
    "Robinson à trous (tous les ordres, à renversement près)")
run(random_any, [4, 5, 6], [2, 4, 6, 8], 10, 2, "dissimilarités quelconques à trous")
