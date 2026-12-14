# checkB7.jl — piste B, étape 14 : un comptage par paires de lignes pour la
# condition à quatre points R4 (sector_nodes.tex, sec:weaker) :
#   pour i < j < k < l dans l'ordre,  m(ij,kl) ≤ m(ik,jl) ≤ m(il,jk),
#   m(ab,ce) = max(d(a,b), d(c,e)).
#
# Lecture par seuils. Au seuil t, S_t[x,y] = +1 si d(x,y) ≤ t, -1 si > t, 0 si
# manquante. Pour deux lignes x < y de l'ordre et un côté extérieur (les colonnes
# après y, ou les colonnes avant x, lues dans l'ordre), soit u la ligne de x et v
# la ligne de y sur ces colonnes. Pour deux colonnes k < l de ce côté :
#   (W) v_k = + et u_l = +  ⇒  u_k = + et v_l = +   (fenêtre : u et v coïncident
#       entre le premier + de v et le dernier + de u) ;
#   (S) u_k = + et v_l = +  ⇒  S_t[x,y] = +          (entrée partagée).
# Chaque inégalité de R4 sur a < b < c < d est lue sur les lignes (a,b) avec les
# colonnes c < d, ou sur les lignes (c,d) avec les colonnes a < b : R4 équivaut à
# l'absence de violation de (W) et (S) pour tout t et toute paire de lignes. Le
# comptage par paires de lignes est le nombre de violations ; avec des entrées
# manquantes (zéros transparents), une violation exige des entrées connues.
#
# Vérifications :
#   1. matrices complètes : comptage nul ⇔ R4 (toutes les paires instance/ordre) ;
#   2. entrées manquantes : un ordre admettant une complétion R4 a un comptage nul
#      (relaxation), et l'écart (comptage nul sans complétion R4) est mesuré ;
#   3. élagage : recherche en profondeur des ordres (placement de gauche à droite),
#      (A) comptage sur les éléments placés seulement, contre (B) avec anticipation :
#      pour un préfixe P, les éléments restants sont tous après P, donc les
#      violations où une seule colonne (ou une seule ligne) est un élément restant,
#      placée en dernier, sont décidées par P (l'analogue du second seuil).
#
# Usage : cd experiments && julia --project=. checkB7.jl   (Random seulement)

using Random

const MISS = typemin(Int)
known(v) = v != MISS

sgn(D, x, y, t) = (v = D[x, y]; known(v) ? (v <= t ? 1 : -1) : 0)

function random_matrix(n, rng; vmax = 4)
    D = zeros(Int, n, n)
    for i in 1:n, j in i+1:n
        D[i, j] = D[j, i] = rand(rng, 1:vmax)
    end
    return D
end

function random_robinson(n, rng; maxinc = 2)
    D = zeros(Int, n, n)
    for k in 1:n-1, i in 1:n-k
        j = i + k
        base = k > 1 ? max(D[i, j-1], D[i+1, j]) : 0
        D[i, j] = D[j, i] = base + rand(rng, (k == 1 ? 1 : 0):maxinc)
    end
    p = randperm(rng, n)
    return D[p, p]
end

function punch(D, holes, rng)
    n = size(D, 1); E = copy(D)
    pairs = shuffle(rng, [(i, j) for i in 1:n for j in i+1:n])
    for (i, j) in pairs[1:min(holes, length(pairs))]
        E[i, j] = E[j, i] = MISS
    end
    return E
end

thresholds(D) = sort(unique(D[i, j] for i in axes(D, 1) for j in axes(D, 2) if i != j && known(D[i, j])))

# R4 directly on quadruples (inequalities with all entries known)
m2(D, a, b, c, e) = max(D[a, b], D[c, e])
kn(D, a, b, c, e) = known(D[a, b]) && known(D[c, e])
function r4_quad(D, a, b, c, d)
    s1 = kn(D, a, b, c, d); s2 = kn(D, a, c, b, d); s3 = kn(D, a, d, b, c)
    (s1 && s2 && m2(D, a, b, c, d) > m2(D, a, c, b, d)) && return false
    (s2 && s3 && m2(D, a, c, b, d) > m2(D, a, d, b, c)) && return false
    return true
end
function r4(σ, D)
    n = length(σ)
    for a in 1:n, b in a+1:n, c in b+1:n, d in c+1:n
        r4_quad(D, σ[a], σ[b], σ[c], σ[d]) || return false
    end
    return true
end

# violations of (W) and (S) for rows x < y on columns cols (in order), threshold t
function pair_viol(D, x, y, cols, t)
    c = 0; sxy = sgn(D, x, y, t)
    for a in 1:length(cols), b in a+1:length(cols)
        k, l = cols[a], cols[b]
        uk, ul, vk, vl = sgn(D, x, k, t), sgn(D, x, l, t), sgn(D, y, k, t), sgn(D, y, l, t)
        (vk == 1 && ul == 1 && (uk == -1 || vl == -1)) && (c += 1)
        (uk == 1 && vl == 1 && sxy == -1) && (c += 1)
    end
    return c
end

"Pair count of a complete order σ."
function pair_count(σ, D, W)
    n = length(σ); c = 0
    for t in W, p in 1:n, q in p+1:n
        x, y = σ[p], σ[q]
        c += pair_viol(D, x, y, σ[q+1:end], t)
        c += pair_viol(D, x, y, σ[1:p-1], t)
    end
    return c
end

function permutations_of(n)
    out = Vector{Vector{Int}}()
    rec(p, rest) = isempty(rest) ? push!(out, copy(p)) :
        for (k, r) in enumerate(rest); push!(p, r); rec(p, deleteat!(copy(rest), k)); pop!(p); end
    rec(Int[], collect(1:n))
    return out
end

# R4-completable by brute force over the candidate values of the missing entries
function candidates(D, b)
    W = thresholds(D)
    e = [W[1] - 1; W; W[end] + 1]
    gaps = [e[g] + (e[g+1] - e[g]) * s / (b + 1) for g in 1:length(e)-1 for s in 1:b]
    return sort(unique([W; gaps]))
end
function r4_completable(σ, D)
    n = size(D, 1)
    Z = [(i, j) for i in 1:n for j in i+1:n if !known(D[i, j])]
    isempty(Z) && return r4(σ, D)
    C = candidates(D, length(Z))
    E = Float64[known(D[i, j]) ? D[i, j] : 0.0 for i in 1:n, j in 1:n]
    function rec(k)
        if k > length(Z)
            for a in 1:n, b in a+1:n, c in b+1:n, d in c+1:n
                A, B, Cc, Dd = σ[a], σ[b], σ[c], σ[d]
                m1 = max(E[A, B], E[Cc, Dd]); m2_ = max(E[A, Cc], E[B, Dd]); m3 = max(E[A, Dd], E[B, Cc])
                (m1 <= m2_ <= m3) || return false
            end
            return true
        end
        (i, j) = Z[k]
        for v in C
            E[i, j] = E[j, i] = v
            rec(k + 1) && return true
        end
        return false
    end
    return rec(1)
end

# --- 3. depth-first search with or without look-ahead ---------------------------

"""Violations decided when `y` is appended to the prefix P (P already checked):
pairs of placed rows with the new element as a column or a row; with lookahead,
also the patterns with one remaining element as the last column or row."""
function new_viol(D, P, y, R, W; lookahead)
    Q = [P; y]; n = length(Q)
    for t in W
        # rows (x, y): columns before x
        for p in 1:n-1
            pair_viol(D, Q[p], y, Q[1:p-1], t) > 0 && return true
        end
        # rows (x, z) placed before y, y the last column after z
        for p in 1:n-1, q in p+1:n-1
            cols = [Q[q+1:n-1]; y]
            c = 0; x, z = Q[p], Q[q]
            sxz = sgn(D, x, z, t)
            for k in cols[1:end-1]
                uk, ul, vk, vl = sgn(D, x, k, t), sgn(D, x, y, t), sgn(D, z, k, t), sgn(D, z, y, t)
                (vk == 1 && ul == 1 && (uk == -1 || vl == -1)) && return true
                (uk == 1 && vl == 1 && sxz == -1) && return true
            end
        end
        lookahead || continue
        for r in R
            # rows (x, z) of Q, a remaining r as the last column (after every placed one)
            for p in 1:n, q in p+1:n
                x, z = Q[p], Q[q]; sxz = sgn(D, x, z, t)
                ul, vl = sgn(D, x, r, t), sgn(D, z, r, t)
                for k in Q[q+1:n]
                    uk, vk = sgn(D, x, k, t), sgn(D, z, k, t)
                    (vk == 1 && ul == 1 && (uk == -1 || vl == -1)) && return true
                    (uk == 1 && vl == 1 && sxz == -1) && return true
                end
            end
            # rows (x, r), x in Q and r remaining (after x): columns a < b of Q before x
            for p in 1:n
                pair_viol(D, Q[p], r, Q[1:p-1], t) > 0 && return true
            end
        end
    end
    return false
end

function search(D; lookahead)
    n = size(D, 1); W = thresholds(D)
    nodes = 0; found = 0
    function dfs(P, R)
        nodes += 1
        isempty(R) && (found += 1; return)
        for (k, y) in enumerate(R)
            R2 = deleteat!(copy(R), k)
            new_viol(D, P, y, R2, W; lookahead) && continue
            dfs([P; y], R2)
        end
    end
    dfs(Int[], collect(1:n))
    return nodes, found
end

# --- runs -----------------------------------------------------------------------

function part1(rng)
    println("== 1. matrices complètes : comptage par paires de lignes nul ⇔ R4 ==")
    println("famille     n | inst | ordres | R4 | comptage nul | accord")
    for (name, make) in (("quelconque", random_matrix), ("Robinson", random_robinson)), n in 5:7
        perms = permutations_of(n); inst = n == 7 ? 10 : 30
        tot = r = z = ag = 0
        for _ in 1:inst
            D = make(n, rng); W = thresholds(D)
            for σ in perms
                a = r4(σ, D); b = pair_count(σ, D, W) == 0
                tot += 1; r += a; z += b; ag += a == b
            end
        end
        println(rpad(name, 11), lpad(n, 2), " | ", lpad(inst, 4), " | ", lpad(tot, 6), " | ",
                lpad(r, 5), " | ", lpad(z, 12), " | ", lpad(ag, 6))
        flush(stdout)
    end
end

function part2(rng)
    println("\n== 2. entrées manquantes : complétion R4 ⇒ comptage nul (relaxation) et écart ==")
    println("famille     n trous | inst | ordres | complétion R4 | comptage nul | relaxation ok | écart")
    for (name, make) in (("quelconque", random_matrix), ("Robinson", random_robinson)), n in 5:6, h in 1:3
        perms = permutations_of(n); inst = 10
        tot = c = z = ok = gap = 0
        for _ in 1:inst
            D = punch(make(n, rng), h, rng); W = thresholds(D)
            for σ in perms
                a = r4_completable(σ, D); b = pair_count(σ, D, W) == 0
                tot += 1; c += a; z += b; ok += !a || b; gap += b && !a
            end
        end
        println(rpad(name, 11), lpad(n, 2), lpad(h, 6), " | ", lpad(inst, 4), " | ", lpad(tot, 6), " | ",
                lpad(c, 13), " | ", lpad(z, 12), " | ", lpad(ok, 13), " | ", lpad(gap, 5))
        flush(stdout)
    end
end

function part3(rng)
    println("\n== 3. élagage : recherche en profondeur, (A) préfixe seul, (B) avec anticipation ==")
    println("famille     n trous | inst | ordres R4 (A = B) | nœuds A | nœuds B | A/B | temps A (s) | temps B (s)")
    for (name, make) in (("quelconque", random_matrix), ("Robinson", random_robinson)), n in (7, 8, 9), h in (0, 3)
        inst = 5; nA = nB = fA = fB = 0; tA = tB = 0.0; same = true
        for _ in 1:inst
            D = h == 0 ? make(n, rng) : punch(make(n, rng), h, rng)
            tA += @elapsed (a = search(D; lookahead = false))
            tB += @elapsed (b = search(D; lookahead = true))
            nA += a[1]; nB += b[1]; fA += a[2]; fB += b[2]; same &= a[2] == b[2]
        end
        println(rpad(name, 11), lpad(n, 2), lpad(h, 6), " | ", lpad(inst, 4), " | ",
                lpad("$(fA ÷ inst) ($(same ? "=" : "≠"))", 17), " | ", lpad(nA ÷ inst, 7), " | ",
                lpad(nB ÷ inst, 7), " | ", lpad(round(nA / max(nB, 1), digits = 1), 4), " | ",
                lpad(round(tA / inst, digits = 3), 11), " | ", lpad(round(tB / inst, digits = 3), 11))
        flush(stdout)
    end
end

rng = MersenneTwister(14)
part1(rng)
part2(rng)
part3(rng)
