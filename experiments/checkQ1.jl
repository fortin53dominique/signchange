# checkQ1.jl — le QAP de qap_sign, l'ordre ternaire -1 < 0 < +1 et la fonction
# de comptage des changements de signe comme relaxation.
#
# Faisceau de coûts de transition sur {-1, 0, +1}, paramètre s = k² :
#   c_s(a, a) = 0,   c_s(0, ±1) = 1,   c_s(+1, -1) = 4s.
#   τ_s(x) = Σ_i c_s(x_i, x_{i+1}) = ‖l(x; k)‖²  (lem:changecomp de sign_diff, k² = s)
#          = s ‖Dx‖² + (1 - s) ‖D(x∘x)‖²       (vérifié en partie 1).
# Membres :
#   s = 0    : support seul, τ_0 = ‖D(x∘x)‖² (uns consécutifs du support) ;
#   s = 1/4  : comptage des changements de signe τ (prop:exactquad, nominal) ;
#   s = 1/2  : ordre ternaire -1 < 0 < +1, τ_{1/2} = ‖Dx‖₁ ;
#   s = 1    : QAP « brut » sur les valeurs, τ_1 = ‖Dx‖² (AA^t seul).
# Pour une matrice A (lignes permutées), Σ_colonnes τ_s(XA_j) =
#   QAP(X; T_n, s AA^t + (1-s)(A∘A)(A∘A)^t) à constante près : un QAP par s.
# Corollaire cor:changecomp : τ_s ≤ τ ≤ τ_{s'} pour s ≤ 1/4 ≤ s' ; le
# Q-sous-gradient q(x, y; k_x, k_y) = τ_{k_y²}(x+y) - τ_{k_x²}(x) est une
# différence de deux objectifs QAP du faisceau.
# τ° (zéros transparents, prop:transparent) : τ° ≤ τ, pas un QAP.
#
# Vérifications :
#   1. identité τ_s = ‖l(x;k)‖² = s‖Dx‖² + (1-s)‖D(x∘x)‖² sur {0,±1}^n ;
#   2. optima exacts (Held–Karp, chemin hamiltonien = QAP avec T_n) : la
#      permutation optimale de la relaxation (τ, τ°, τ_0) évaluée sur les QAP
#      cibles (ordre ternaire s = 1/2, brut s = 1) : écart relatif à l'optimum ;
#   3. complexité : séparation et évaluation sur les préfixes, borne de
#      Gilmore–Lawler (QAP générique, une affectation linéaire O(n³) par nœud)
#      contre borne par colonne (valeurs restantes, O(m) par nœud).
#
# Usage : cd experiments && julia --project=. checkQ1.jl   (Random seulement)

using Random

# ---------------------------------------------------------------- partie 1
cost(s, a, b) = a == b ? 0.0 : (a == 0 || b == 0) ? 1.0 : 4s

function l2(x, k, circ)
    n = length(x); t = 0.0
    for i in 1:(circ ? n : n - 1)
        a = x[i]; b = x[i == n ? 1 : i + 1]
        li = (a + b + k * a * b) * (a * b - 1)
        t += li^2
    end
    t
end

function quadform(x, s, circ)
    n = length(x); q1 = 0.0; q2 = 0.0
    for i in 1:(circ ? n : n - 1)
        a = x[i]; b = x[i == n ? 1 : i + 1]
        q1 += (a - b)^2; q2 += (a^2 - b^2)^2
    end
    s * q1 + (1 - s) * q2
end

function part1()
    println("== Partie 1 : identité τ_s = ‖l(x;k)‖² = s‖Dx‖² + (1-s)‖D(x∘x)‖², s = k²")
    for circ in (false, true), k in (0.0, 0.25, 0.5, sqrt(0.5), 1.0)
        s = k^2; bad = 0; tot = 0
        for n in 2:7, idx in 0:3^n-1
            x = [((idx ÷ 3^(i - 1)) % 3) - 1 for i in 1:n]
            ts = sum(cost(s, x[i], x[i == n ? 1 : i + 1]) for i in 1:(circ ? n : n - 1))
            tot += 1
            (abs(ts - l2(x, k, circ)) > 1e-9 || abs(ts - quadform(x, s, circ)) > 1e-9) && (bad += 1)
        end
        println("  circ=$(circ) k=$(round(k, digits=3)) : $(bad) écarts sur $(tot) vecteurs")
    end
    # ordre ternaire : τ_{1/2} = ‖Dx‖₁
    bad = 0
    for n in 2:7, idx in 0:3^n-1
        x = [((idx ÷ 3^(i - 1)) % 3) - 1 for i in 1:n]
        abs(sum(cost(0.5, x[i], x[i+1]) for i in 1:n-1) - sum(abs(x[i] - x[i+1]) for i in 1:n-1)) > 1e-9 && (bad += 1)
    end
    println("  τ_{1/2} = ‖Dx‖₁ (ordre -1 < 0 < +1) : $(bad) écarts")
end

# ---------------------------------------------------------------- instances
function random_ternary(n, m, rng; p0 = 1 / 3)
    [rand(rng) < p0 ? 0 : rand(rng, (-1, 1)) for _ in 1:n, _ in 1:m]
end

# sériation plantée : chaque colonne = un intervalle de +1 et (souvent) un
# intervalle disjoint de -1 dans l'ordre caché, 0 ailleurs ; bruit ε ; lignes mélangées
function planted(n, m, rng; ε = 0.05)
    A = zeros(Int, n, m)
    for j in 1:m
        a, b = minmax(rand(rng, 1:n), rand(rng, 1:n))
        A[a:b, j] .= 1
        if rand(rng) < 0.7
            free = [i for i in 1:n if A[i, j] == 0]
            if !isempty(free)
                # intervalle de -1 d'un seul côté de l'intervalle de +1
                side = a > 1 && (b == n || rand(rng) < 0.5) ? (1:a-1) : (b+1:n)
                if !isempty(side)
                    c, d = minmax(rand(rng, side), rand(rng, side)); A[c:d, j] .= -1
                end
            end
        end
        for i in 1:n
            rand(rng) < ε && (A[i, j] = rand(rng, setdiff((-1, 0, 1), A[i, j])))
        end
    end
    A[randperm(rng, n), :]
end

pairmat(A, s) = [sum(cost(s, A[r, j], A[q, j]) for j in axes(A, 2)) for r in axes(A, 1), q in axes(A, 1)]
pathcost(B, π) = sum(B[π[i], π[i+1]] for i in 1:length(π)-1)

function taucirc(A, π)  # τ° linéaire, zéros transparents
    t = 0
    for j in axes(A, 2)
        last = 0
        for r in π
            v = A[r, j]
            v == 0 && continue
            last != 0 && v != last && (t += 1)
            last = v
        end
    end
    t
end

# Held–Karp, chemin hamiltonien à extrémités libres ; objectif B + λ·B2 (λ pour
# départager les ex æquo de façon lexicographique)
function heldkarp(B)
    n = size(B, 1); N = 1 << n
    dp = fill(Inf, N, n); par = zeros(Int, N, n)
    for i in 1:n
        dp[1<<(i-1), i] = 0.0
    end
    for mask in 1:N-1, last in 1:n
        v = dp[mask, last]; v == Inf && continue
        for nx in 1:n
            mask & (1 << (nx - 1)) != 0 && continue
            m2 = mask | (1 << (nx - 1)); w = v + B[last, nx]
            if w < dp[m2, nx] - 1e-12
                dp[m2, nx] = w; par[m2, nx] = last
            end
        end
    end
    best, last = findmin(dp[N-1, :])
    π = Int[]; mask = N - 1
    while last != 0
        push!(π, last); p = par[mask, last]; mask &= ~(1 << (last - 1)); last = p
    end
    best, reverse(π)
end

# distance de Kendall entre ordres, au renversement près
function kendall(π, ρ)
    n = length(π); pos = zeros(Int, n); for (i, r) in enumerate(ρ); pos[r] = i; end
    d = 0
    for i in 1:n, j in i+1:n
        pos[π[i]] > pos[π[j]] && (d += 1)
    end
    min(d, n * (n - 1) ÷ 2 - d)
end

# ---------------------------------------------------------------- B&B sur préfixes
# borne par colonne : coût minimal d'une marche partant de a (ou de n'importe où
# si a = nothing) et visitant toutes les valeurs de V ⊆ {-1,0,1}
const VALS = (-1, 0, 1)
function walkbound(s)
    W = zeros(4, 8)   # a ∈ {-1,0,1, aucun} × masque de V
    for ai in 1:4, V in 0:7
        vs = [VALS[i] for i in 1:3 if V & (1 << (i - 1)) != 0]
        isempty(vs) && (W[ai, V+1] = 0.0; continue)
        # distances de plus court chemin parmi les valeurs disponibles (a ∪ V)
        has0 = 0 in vs || ai == 2
        dist(a, b) = (a == -b && a != 0) ? (has0 ? min(4s, 2.0) : 4s) : cost(s, a, b)
        best = Inf
        for perm in permsof(vs)
            c = 0.0; prev = ai == 4 ? perm[1] : VALS[ai]
            for v in perm
                c += dist(prev, v); prev = v
            end
            best = min(best, c)
        end
        W[ai, V+1] = best
    end
    W
end
permsof(v) = length(v) <= 1 ? [copy(v)] : [vcat([v[i]], p) for i in eachindex(v) for p in permsof(deleteat!(copy(v), i))]
vidx(v) = v + 2

mutable struct Stats
    nodes::Int
    ub::Float64
    best::Vector{Int}
end

# objectif par paires (τ_s) — borne par colonne
function bb_column(A, s; ub0 = Inf)
    n, m = size(A); B = pairmat(A, s); W = walkbound(s)
    cnt = zeros(Int, m, 3)
    for r in 1:n, j in 1:m
        cnt[j, vidx(A[r, j])] += 1
    end
    st = Stats(0, ub0, Int[]); π = Int[]; used = falses(n)
    function bound(last)
        b = 0.0
        for j in 1:m
            V = (cnt[j, 1] > 0) | ((cnt[j, 2] > 0) << 1) | ((cnt[j, 3] > 0) << 2)
            b += W[last == 0 ? 4 : vidx(A[last, j]), V+1]
        end
        b
    end
    function rec(cur)
        st.nodes += 1
        if length(π) == n
            cur < st.ub - 1e-9 && (st.ub = cur; st.best = copy(π)); return
        end
        last = isempty(π) ? 0 : π[end]
        cur + bound(last) >= st.ub - 1e-9 && return
        cand = [r for r in 1:n if !used[r]]
        last != 0 && sort!(cand, by = r -> B[last, r])
        for r in cand
            used[r] = true; push!(π, r)
            for j in 1:m; cnt[j, vidx(A[r, j])] -= 1; end
            rec(cur + (last == 0 ? 0.0 : B[last, r]))
            for j in 1:m; cnt[j, vidx(A[r, j])] += 1; end
            pop!(π); used[r] = false
        end
    end
    rec(0.0)
    st
end

# τ° — borne par colonne (signes restants différents du dernier signe placé)
function bb_transparent(A; ub0 = Inf)
    n, m = size(A)
    cnt = zeros(Int, m, 3)
    for r in 1:n, j in 1:m
        cnt[j, vidx(A[r, j])] += 1
    end
    lastsg = zeros(Int, m)
    st = Stats(0, ub0, Int[]); π = Int[]; used = falses(n)
    function bound()
        b = 0
        for j in 1:m
            k = (cnt[j, 1] > 0 && lastsg[j] != -1) + (cnt[j, 3] > 0 && lastsg[j] != 1)
            lastsg[j] == 0 && k > 0 && (k -= 1)
            b += k
        end
        b
    end
    function rec(cur)
        st.nodes += 1
        if length(π) == n
            cur < st.ub - 1e-9 && (st.ub = cur; st.best = copy(π)); return
        end
        cur + bound() >= st.ub - 1e-9 && return
        for r in 1:n
            used[r] && continue
            saved = copy(lastsg); inc = 0
            for j in 1:m
                v = A[r, j]; cnt[j, vidx(v)] -= 1
                v == 0 && continue
                lastsg[j] != 0 && v != lastsg[j] && (inc += 1)
                lastsg[j] = v
            end
            used[r] = true; push!(π, r)
            rec(cur + inc)
            pop!(π); used[r] = false
            for j in 1:m; cnt[j, vidx(A[r, j])] += 1; end
            lastsg .= saved
        end
    end
    rec(0)
    st
end

# affectation linéaire (hongrois, O(u³))
function hungarian(C)
    u = size(C, 1); INF = Inf
    U = zeros(u + 1); V = zeros(u + 1); p = zeros(Int, u + 1); way = zeros(Int, u + 1)
    for i in 1:u
        p[1] = i; j0 = 1; minv = fill(INF, u + 1); usedc = falses(u + 1)
        while true
            usedc[j0] = true; i0 = p[j0]; δ = INF; j1 = 0
            for j in 2:u+1
                usedc[j] && continue
                cur = C[i0, j-1] - U[i0+1] - V[j]
                cur < minv[j] && (minv[j] = cur; way[j] = j0)
                minv[j] < δ && (δ = minv[j]; j1 = j)
            end
            for j in 1:u+1
                if usedc[j]
                    U[p[j]+1] += δ; V[j] -= δ
                else
                    minv[j] -= δ
                end
            end
            j0 = j1
            p[j0] == 0 && break
        end
        while true
            j1 = way[j0]; p[j0] = p[j1]; j0 = j1
            j0 == 1 && break
        end
    end
    -V[1]
end

# QAP(X; T_n, B) — borne de Gilmore–Lawler, emplacements 1..n remplis dans l'ordre
function bb_gilmore(A, s; ub0 = Inf)
    n = size(A, 1); B = pairmat(A, s)
    st = Stats(0, ub0, Int[]); π = Int[]; used = falses(n)
    function bound(last)
        U = [r for r in 1:n if !used[r]]; u = length(U); p = length(π)
        u == 0 && return 0.0
        C = zeros(u, u)
        for (a, r) in enumerate(U)
            row = sort([B[r, q] for q in U if q != r])
            for (b, l) in enumerate(p+1:n)
                c = (l == p + 1 && last != 0) ? B[last, r] : 0.0
                nb = (l > p + 1) + (l < n)          # voisins libres de l
                c += 0.5 * sum(row[1:min(nb, length(row))]; init = 0.0)
                C[a, b] = c
            end
        end
        hungarian(C)
    end
    function rec(cur)
        st.nodes += 1
        if length(π) == n
            cur < st.ub - 1e-9 && (st.ub = cur; st.best = copy(π)); return
        end
        last = isempty(π) ? 0 : π[end]
        cur + bound(last) >= st.ub - 1e-9 && return
        cand = [r for r in 1:n if !used[r]]
        last != 0 && sort!(cand, by = r -> B[last, r])
        for r in cand
            used[r] = true; push!(π, r)
            rec(cur + (last == 0 ? 0.0 : B[last, r]))
            pop!(π); used[r] = false
        end
    end
    rec(0.0)
    st
end

# borne initiale : plus proche voisin depuis chaque ligne
function greedy(B)
    n = size(B, 1); best = Inf; bp = Int[]
    for s0 in 1:n
        π = [s0]; used = falses(n); used[s0] = true
        while length(π) < n
            r = argmin(q -> used[q] ? Inf : B[π[end], q], 1:n); push!(π, r); used[r] = true
        end
        c = pathcost(B, π); c < best && (best = c; bp = π)
    end
    best, bp
end

# ---------------------------------------------------------------- partie 2
function part2(; n = 10, m = 20, reps = 40, seed = 1)
    println("\n== Partie 2 : la relaxation trouve-t-elle une permutation quasi optimale du QAP ternaire ?")
    println("   n=$(n) lignes, m=$(m) colonnes, $(reps) instances par famille ; optima exacts (Held–Karp)")
    rng = MersenneTwister(seed)
    for (fam, gen) in (("aléatoire", (r) -> random_ternary(n, m, r)), ("sériation plantée ε=0.05", (r) -> planted(n, m, r)),
                       ("sériation plantée ε=0.15", (r) -> planted(n, m, r; ε = 0.15)))
        println("\n  -- famille : $(fam)")
        for (tname, st) in (("ordre ternaire s=1/2", 0.5), ("QAP brut s=1", 1.0))
            rows = Dict{String,Vector{NTuple{4,Float64}}}()
            for rep in 1:reps
                A = gen(rng)
                Bt = pairmat(A, st); Qstar, πQ = heldkarp(Bt)
                for (rname, rs) in (("τ (s=1/4)", 0.25), ("τ_0 support (s=0)", 0.0), ("τ_{1/8}", 0.125))
                    Br = pairmat(A, rs)
                    _, πr = heldkarp(Br)                          # ex æquo arbitraires
                    _, πl = heldkarp(Br .* 1e4 .+ Bt)             # ex æquo départagés par la cible
                    g = (pathcost(Bt, πr) - Qstar) / Qstar; gl = (pathcost(Bt, πl) - Qstar) / Qstar
                    push!(get!(rows, rname, NTuple{4,Float64}[]), (g, gl, kendall(πr, πQ), pathcost(Bt, πr) == Qstar))
                end
                _, π4 = heldkarp(pairmat(A, 0.25))
                st_ = bb_transparent(A; ub0 = taucirc(A, π4) + 0.5)
                isempty(st_.best) && (st_.best = π4)
                πo = st_.best
                push!(get!(rows, "τ° zéros transparents", NTuple{4,Float64}[]),
                      ((pathcost(Bt, πo) - Qstar) / Qstar, NaN, kendall(πo, πQ), pathcost(Bt, πo) == Qstar))
            end
            println("    cible $(tname) : écart relatif moyen / max [ex æquo départagés : moyen / max], Kendall moyen, % optimal")
            for rname in ("τ (s=1/4)", "τ_{1/8}", "τ_0 support (s=0)", "τ° zéros transparents")
                v = rows[rname]
                g = [t[1] for t in v]; gl = [t[2] for t in v]
                lex = isnan(gl[1]) ? "" : " [$(round(100 * sum(gl) / reps, digits = 2))% / $(round(100 * maximum(gl), digits = 2))%]"
                println("      $(rpad(rname, 24)) $(round(100 * sum(g) / reps, digits = 2))% / $(round(100 * maximum(g), digits = 2))%$(lex)" *
                        "   Kendall $(round(sum(t[3] for t in v) / reps, digits = 1))   optimal $(round(Int, 100 * sum(t[4] for t in v) / reps))%")
            end
        end
        # sandwich : min τ_{1/8} ≤ min τ ≤ min τ_{1/2} ; τ° ≤ τ
        lo = Float64[]; hi = Float64[]
        for rep in 1:reps
            A = gen(rng)
            m8, _ = heldkarp(pairmat(A, 0.125)); m4, π4 = heldkarp(pairmat(A, 0.25)); m2, _ = heldkarp(pairmat(A, 0.5))
            push!(lo, m8 / m4); push!(hi, m2 / m4)
        end
        println("    sandwich min τ_{1/8} / min τ = $(round(sum(lo) / reps, digits = 3)) ;  min τ_{1/2} / min τ = $(round(sum(hi) / reps, digits = 3))")
    end
end

# ---------------------------------------------------------------- partie 3
function part3(; ns = (8, 10, 11), m = 20, reps = 5, seed = 2)
    println("\n== Partie 3 : coût de la séparation-évaluation (nœuds, temps), même borne initiale (plus proche voisin)")
    rng = MersenneTwister(seed)
    for (fam, gen) in (("aléatoire", (n, r) -> random_ternary(n, m, r)), ("sériation plantée ε=0.05", (n, r) -> planted(n, m, r)))
        println("  -- famille : $(fam)")
        for n in ns
            agg = Dict{String,Vector{Float64}}()
            for rep in 1:reps
                A = gen(n, rng)
                for (name, f) in (("QAP s=1/2, Gilmore–Lawler", () -> bb_gilmore(A, 0.5; ub0 = greedy(pairmat(A, 0.5))[1] + 1e-6)),
                                  ("QAP s=1/2, borne colonne", () -> bb_column(A, 0.5; ub0 = greedy(pairmat(A, 0.5))[1] + 1e-6)),
                                  ("τ   s=1/4, Gilmore–Lawler", () -> bb_gilmore(A, 0.25; ub0 = greedy(pairmat(A, 0.25))[1] + 1e-6)),
                                  ("τ   s=1/4, borne colonne", () -> bb_column(A, 0.25; ub0 = greedy(pairmat(A, 0.25))[1] + 1e-6)),
                                  ("Held–Karp s=1/2 (DP O(n²2ⁿ))", () -> (h = heldkarp(pairmat(A, 0.5)); Stats(1 << n, h[1], h[2]))),
                                  ("τ°  borne colonne", () -> bb_transparent(A; ub0 = taucirc(A, greedy(pairmat(A, 0.25))[2]) + 0.5)))
                    t = @elapsed stt = f()
                    v = get!(agg, name, zeros(2)); v[1] += stt.nodes; v[2] += t
                end
                # contrôle : B&B = Held–Karp
                hk, _ = heldkarp(pairmat(A, 0.5)); s1 = bb_column(A, 0.5; ub0 = hk + 1e-6)
                @assert isempty(s1.best) || abs(s1.ub - hk) < 1e-6
            end
            println("    n=$(n) :")
            for name in ("QAP s=1/2, Gilmore–Lawler", "QAP s=1/2, borne colonne", "τ   s=1/4, Gilmore–Lawler", "τ   s=1/4, borne colonne", "Held–Karp s=1/2 (DP O(n²2ⁿ))", "τ°  borne colonne")
                v = agg[name]
                println("      $(rpad(name, 28)) nœuds moyens $(rpad(round(Int, v[1] / reps), 10)) temps moyen $(round(v[2] / reps, digits = 3)) s")
            end
        end
    end
end

part1()
heldkarp(pairmat(random_ternary(4, 3, MersenneTwister(0)), 0.25)); bb_gilmore(random_ternary(5, 3, MersenneTwister(0)), 0.5)  # compilation
part2()
part3()
