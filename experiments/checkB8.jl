# checkB8.jl — piste B, étape 17 : certifier un préfixe par un graphe de
# précédence sur les éléments restants (R3), et les motifs R4 à deux lignes
# réunis en précédences (extension « arborescente » de checkB7).
#
# Idée. prop:prefix : (n) sur P et (P1)–(P2) sont exactement les inégalités
# vraies dans tout ordre prolongeant le préfixe P. Pour couper plus tôt, il faut
# une disjonction : chaque ordre du reste R échoue, pour une raison qui dépend de
# l'ordre. Une précédence u → v (u avant v dans tout prolongement réalisable)
# est déduite de P sur une paire {u, v} ⊆ R ; un cycle du graphe des
# précédences certifie qu'aucun prolongement n'existe. Dans l'espace relevé par
# des positions p_u (u ∈ R), le système p_u + 1 ≤ p_v est infaisable ssi il y a
# un cycle, et le cycle (multiplicateurs 1) est son certificat de Farkas.
#
# R3 (Robinson, entrées manquantes, critère (n)). Pour i ≤ j ≤ k et u, v ∈ R,
# si {σ_i,u} et {σ_j,v} sont connues et d(σ_j,v) > d(σ_i,u), alors v ne peut
# pas précéder u (sinon {σ_j,v} ⊑ {σ_i,u}) : arc u → v.
#
# R4 (motifs (W), (S) de sec:r4). Pour deux lignes x < z de P et deux colonnes
# k, l ∈ R (après z), si l'ordre k < l crée un motif, arc l → k. Pour deux lignes
# r, r' ∈ R et les colonnes de P (toutes avant r et r'), si l'ordre r < r' crée
# un motif, arc r' → r. Un 2-cycle est un motif dans les deux ordres.
#
# Mesure : recherche en profondeur de gauche à droite, (A) anticipation actuelle
# (P1–P2 pour R3, look-ahead de checkB7 pour R4), (A+) A plus le test de cycle ;
# mêmes ordres trouvés, nœuds et temps ; part des coupes dues aux 2-cycles.
#
# Constat : aucun cycle long (sans 2-cycle) n'apparaît. Pour R3 sur données
# complètes, c'est un fait : après (P2) la ligne de v sur P est monotone, donc
# S[v,i] = d(σ_i,v) et u → v ssi d(σ_i,v) > d(σ_i,u) pour un i ; sans 2-cycle,
# les lignes de R sur P sont deux à deux comparables point par point et les arcs
# suivent la dominance stricte, un ordre partiel. Le certificat d'un préfixe est
# alors un motif 2×2 : deux lignes de P, deux éléments de R.
#
# Usage : cd experiments && julia --project=. checkB8.jl   (Random seulement)

using Random

const MISS = typemin(Int)
known(v) = v != MISS
sgn(D, x, y, t) = (v = D[x, y]; known(v) ? (v <= t ? 1 : -1) : 0)

function random_matrix(n, rng; vmax = 4)
    D = zeros(Int, n, n)
    for i in 1:n, j in i+1:n
        D[i, j] = D[j, i] = rand(rng, 1:vmax)
    end
    D
end

function random_robinson(n, rng; maxinc = 2)
    D = zeros(Int, n, n)
    for k in 1:n-1, i in 1:n-k
        j = i + k
        base = k > 1 ? max(D[i, j-1], D[i+1, j]) : 0
        D[i, j] = D[j, i] = base + rand(rng, (k == 1 ? 1 : 0):maxinc)
    end
    p = randperm(rng, n)
    D[p, p]
end

# Robinson bruitée : quelques entrées perturbées (peu d'ordres compatibles)
function noisy_robinson(n, rng; flips = 2)
    D = random_robinson(n, rng)
    for _ in 1:flips
        i, j = rand(rng, 1:n), rand(rng, 1:n)
        i == j && continue
        D[i, j] = D[j, i] = max(1, D[i, j] + rand(rng, (-2, -1, 1, 2)))
    end
    D
end

function punch(D, holes, rng)
    n = size(D, 1); E = copy(D)
    pairs = shuffle(rng, [(i, j) for i in 1:n for j in i+1:n])
    for (i, j) in pairs[1:min(holes, length(pairs))]
        E[i, j] = E[j, i] = MISS
    end
    E
end

thresholds(D) = sort(unique(D[i, j] for i in axes(D, 1) for j in axes(D, 2) if i != j && known(D[i, j])))

# ------------------------------------------------------------------ cycles
# graphe sur 1:m (matrice d'adjacence) ; renvoie 0 (acyclique), 2 (2-cycle), 3 (cycle plus long)
function cycle_kind(G)
    m = size(G, 1)
    for a in 1:m, b in a+1:m
        G[a, b] && G[b, a] && return 2
    end
    indeg = [count(G[:, v]) for v in 1:m]
    stack = [v for v in 1:m if indeg[v] == 0]; seen = 0
    while !isempty(stack)
        u = pop!(stack); seen += 1
        for v in 1:m
            if G[u, v]
                indeg[v] -= 1
                indeg[v] == 0 && push!(stack, v)
            end
        end
    end
    seen == m ? 0 : 3
end

# ------------------------------------------------------------------ R3
# (n) sur un ordre complet (contrôle)
function nesting_ok(σ, D)
    n = length(σ)
    for a in 1:n, b in a+1:n
        known(D[σ[a], σ[b]]) || continue
        for c in a:b, e in c+1:b
            (c, e) == (a, b) && continue
            known(D[σ[c], σ[e]]) && D[σ[c], σ[e]] > D[σ[a], σ[b]] && return false
        end
    end
    true
end

# anticipation (A) : (n) sur Q, (P1) et (P2) pour tout u ∈ R
function r3_prefix_ok(D, Q, R)
    k = length(Q)
    μ = fill(typemin(Int), k)              # μ_i = max des valeurs connues dans [σ_i, σ_k]
    for i in k-1:-1:1
        m = μ[i+1]
        for l in i+1:k
            v = D[Q[i], Q[l]]; known(v) && (m = max(m, v))
        end
        μ[i] = m
    end
    for u in R, i in 1:k
        v = D[Q[i], u]; known(v) || continue
        v < μ[i] && return false                                     # (P1)
        for j in i+1:k
            w = D[Q[j], u]; known(w) && w > v && return false        # (P2)
        end
    end
    true
end

# arcs u → v (u avant v) sur R
function r3_graph(D, Q, R)
    k = length(Q); m = length(R)
    # S[v, i] = max_{j ≥ i, {σ_j,v} connue} d(σ_j, v)
    S = fill(typemin(Int), m, k + 1)
    for (b, v) in enumerate(R), i in k:-1:1
        w = D[Q[i], v]
        S[b, i] = known(w) ? max(w, S[b, i+1]) : S[b, i+1]
    end
    G = falses(m, m)
    for (a, u) in enumerate(R), i in 1:k
        du = D[Q[i], u]; known(du) || continue
        for b in 1:m
            b != a && S[b, i] > du && (G[a, b] = true)
        end
    end
    G
end

function search_r3(D; prec, cap = typemax(Int))
    n = size(D, 1)
    nodes = 0; found = 0; cuts = [0, 0]
    function dfs(Q, R)
        nodes += 1
        nodes > cap && return
        isempty(R) && (found += 1; return)
        for (idx, y) in enumerate(R)
            R2 = deleteat!(copy(R), idx); Q2 = [Q; y]
            # (n) sur Q2 et anticipation : P1–P2 pour y (∈ Q2) et pour R2
            r3_prefix_ok(D, Q, [y]) || continue
            r3_prefix_ok(D, Q2, R2) || continue
            if prec && length(R2) >= 2
                c = cycle_kind(r3_graph(D, Q2, R2))
                c > 0 && (cuts[c-1] += 1; continue)
            end
            dfs(Q2, R2)
        end
    end
    dfs(Int[], collect(1:n))
    nodes, found, cuts
end

# ------------------------------------------------------------------ R4
function pair_viol(D, x, y, cols, t)
    c = 0; sxy = sgn(D, x, y, t)
    for a in 1:length(cols), b in a+1:length(cols)
        k, l = cols[a], cols[b]
        uk, ul, vk, vl = sgn(D, x, k, t), sgn(D, x, l, t), sgn(D, y, k, t), sgn(D, y, l, t)
        (vk == 1 && ul == 1 && (uk == -1 || vl == -1)) && (c += 1)
        (uk == 1 && vl == 1 && sxy == -1) && (c += 1)
    end
    c
end
# motif sur les lignes x < z et les colonnes k < l (toutes deux après z)
function pat(D, x, z, k, l, t)
    uk, ul, vk, vl = sgn(D, x, k, t), sgn(D, x, l, t), sgn(D, z, k, t), sgn(D, z, l, t)
    (vk == 1 && ul == 1 && (uk == -1 || vl == -1)) && return true
    (uk == 1 && vl == 1 && sgn(D, x, z, t) == -1) && return true
    false
end

# anticipation de checkB7 (look-ahead) au placement de y
function r4_new_viol(D, P, y, R, W)
    Q = [P; y]; n = length(Q)
    for t in W
        for p in 1:n-1
            pair_viol(D, Q[p], y, Q[1:p-1], t) > 0 && return true
        end
        for p in 1:n-1, q in p+1:n-1, k in Q[q+1:n-1]
            pat(D, Q[p], Q[q], k, y, t) && return true
        end
        for r in R
            for p in 1:n, q in p+1:n, k in Q[q+1:n]
                pat(D, Q[p], Q[q], k, r, t) && return true
            end
            for p in 1:n
                pair_viol(D, Q[p], r, Q[1:p-1], t) > 0 && return true
            end
        end
    end
    false
end

function r4_graph(D, Q, R, W)
    n = length(Q); m = length(R); G = falses(m, m)
    for t in W
        # lignes x < z de Q, colonnes k, l ∈ R
        for p in 1:n, q in p+1:n, a in 1:m, b in 1:m
            a != b && pat(D, Q[p], Q[q], R[a], R[b], t) && (G[b, a] = true)   # a < b interdit
        end
        # lignes r < r' de R, colonnes de Q (avant r)
        for a in 1:m, b in 1:m
            a != b && pair_viol(D, R[a], R[b], Q, t) > 0 && (G[b, a] = true)
        end
    end
    G
end

function search_r4(D; prec, cap = typemax(Int))
    n = size(D, 1); W = thresholds(D)
    nodes = 0; found = 0; cuts = [0, 0]
    function dfs(P, R)
        nodes += 1
        nodes > cap && return
        isempty(R) && (found += 1; return)
        for (idx, y) in enumerate(R)
            R2 = deleteat!(copy(R), idx)
            r4_new_viol(D, P, y, R2, W) && continue
            if prec && length(R2) >= 2
                c = cycle_kind(r4_graph(D, [P; y], R2, W))
                c > 0 && (cuts[c-1] += 1; continue)
            end
            dfs([P; y], R2)
        end
    end
    dfs(Int[], collect(1:n))
    nodes, found, cuts
end

# ------------------------------------------------------------------ runs
function permutations_of(n)
    out = Vector{Vector{Int}}()
    rec(p, rest) = isempty(rest) ? push!(out, copy(p)) :
        for (k, r) in enumerate(rest); push!(p, r); rec(p, deleteat!(copy(rest), k)); pop!(p); end
    rec(Int[], collect(1:n)); out
end

function check_r3(rng)
    println("== 0. contrôle R3 : la recherche (A) et (A+) trouve exactement les ordres (n), n = 6, 7 ==")
    bad = 0; tot = 0
    for n in 6:7, _ in 1:20, h in (0, 3, 6)
        D = punch(rand(rng) < 0.5 ? random_robinson(n, rng) : noisy_robinson(n, rng), h, rng)
        ref = count(σ -> nesting_ok(σ, D), permutations_of(n))
        a = search_r3(D; prec = false)[2]; b = search_r3(D; prec = true)[2]
        tot += 1; (a == ref && b == ref) || (bad += 1)
    end
    println("instances : $(tot), désaccords : $(bad)")
end

function run(name, search, fams, ns, holes, rng; inst = 6, cap = typemax(Int))
    println("\n== $(name) : (A) anticipation actuelle, (A+) avec cycles de précédences ==")
    cap < typemax(Int) && println("   arrêt à $(cap) nœuds ; « ≥ » : au moins une recherche A arrêtée (moyenne minorée)")
    println("famille            n trous | ordres (A = A+) | nœuds A | nœuds A+ | A/A+ | coupes 2-cycle / cycle long | temps A | temps A+ (s)")
    for (fname, make) in fams, n in ns, hf in holes
        h = hf isa Integer ? hf : round(Int, hf * n * (n - 1) / 2)
        nA = nB = fA = 0; c2 = cl = 0; tA = tB = 0.0; same = true; stopA = stopB = 0
        for _ in 1:inst
            D = punch(make(n, rng), h, rng)
            tA += @elapsed (a = search(D; prec = false, cap))
            tB += @elapsed (b = search(D; prec = true, cap))
            a[1] > cap && (stopA += 1); b[1] > cap && (stopB += 1)
            nA += a[1]; nB += b[1]; fA += a[2]; c2 += b[3][1]; cl += b[3][2]
            (a[1] <= cap && b[1] <= cap) && (same &= a[2] == b[2])
        end
        ge = stopA > 0 ? "≥" : ""
        println(rpad(fname, 18), lpad(n, 2), lpad(h, 6), " | ", lpad("$(fA ÷ inst) ($(same ? "=" : "≠"))", 15), " | ",
                lpad(ge * string(nA ÷ inst), 7), " | ", lpad((stopB > 0 ? "≥" : "") * string(nB ÷ inst), 8), " | ",
                lpad(ge * string(round(nA / max(nB, 1), digits = 2)), 4), " | ",
                lpad("$(c2 ÷ inst) / $(cl ÷ inst)", 27), " | ", lpad(round(tA / inst, digits = 3), 7), " | ",
                lpad(round(tB / inst, digits = 3), 7), stopA + stopB > 0 ? "   arrêts A/A+ : $(stopA)/$(stopB)" : "")
        flush(stdout)
    end
end

rng = MersenneTwister(17)
search_r3(random_robinson(5, rng); prec = true); search_r4(random_robinson(5, rng); prec = true)   # compilation
check_r3(rng)
run("R3 (critère (n))", search_r3,
    (("Robinson", random_robinson), ("Robinson bruitée", noisy_robinson), ("quelconque", random_matrix)),
    (9, 11), (0, 4, 10), rng)
run("R4 (motifs W, S)", search_r4,
    (("Robinson", random_robinson), ("quelconque", random_matrix)),
    (7, 8, 9), (0, 3), rng)

# grandes tailles (demandées par Dominique) : beaucoup d'ex æquo, jusqu'à 50 % de trous
tied(n, rng) = random_robinson(n, rng; maxinc = 1)
function noisytied(n, rng)
    D = tied(n, rng)
    for _ in 1:3
        i, j = rand(rng, 1:n), rand(rng, 1:n)
        i != j && (D[i, j] = D[j, i] = max(1, D[i, j] + rand(rng, (-1, 1))))
    end
    D
end
rng = MersenneTwister(171)
run("R3 grande taille, ex æquo nombreux", search_r3,
    (("Robinson ex aequo", tied), ("bruitée ex aequo", noisytied), ("quelconque", random_matrix)),
    (12, 20, 40, 60), (0.25, 0.5), rng; inst = 5, cap = 3_000_000)
run("R4 grande taille", search_r4,
    (("Robinson", random_robinson), ("bruitée ex aequo", noisytied), ("quelconque", random_matrix)),
    (16, 18, 20), (0, 0.1), rng; inst = 3, cap = 300_000)
