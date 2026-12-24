# checkL1.jl : relèvement du signe en phase (μ_N) et comptages relevés, pour la section
# sec:lift de paper/sign_diff.tex (def:liftsign, lem:characters, lem:crofton, prop:liftchain,
# prop:liftpencil, thm:winding, rem:sextic). Copie du script julia/sextic_sign_lift.jl du dépôt
# collatz_geometry (note notes/relevement_signe_sextique.md).
#
#   §1  signe relevé σ_N : restriction à R, équivariance, conventions, feuillet de x sur X = x^6
#   §2  comptages relevés : indicatrice t_N, Crofton V, enroulement W, forme en caractères,
#       produit fibré μ6 = μ2 × μ3, relaxation TV
#   §3  sous-gradients Q : pinceau V/π ≤ t_N ≤ ‖Du‖², et Θ = Re via l'enroulement (thm:winding)
#   §4  sextique de Fermat : ovale réel, monodromie autour de 0, 1, ∞, orbites du map N13
#
# Usage : cd experiments && julia --project=. checkL1.jl > checkL1.out   (≈ 2 min, bibliothèque standard)

using Printf, Random, Statistics

const Z = -1                                   # le symbole « zéro »
ζ(N, m) = m == Z ? 0.0im : cis(2π * m / N)

"""σ_N(z) : secteur centré, demi-ouvert (−π/N, π/N] + 2πm/N ; 0 ↦ Z."""
function sigma(N::Int, z::Number)
    z == 0 && return Z
    a = angle(complex(z))                       # (−π, π]
    return mod(ceil(Int, N * a / (2π) - 0.5), N)
end
"""Convention plancher [2πm/N, 2π(m+1)/N) (non centrée), pour comparaison."""
sigma_floor(N::Int, z::Number) = z == 0 ? Z : mod(floor(Int, N * mod(angle(complex(z)), 2π) / (2π)), N)

const RNG = MersenneTwister(20261224)
randc() = complex(randn(RNG), randn(RNG))
ok(b) = b ? "OK" : "ÉCHEC"

# ------------------------------------------------------------------------------------------
println("="^90)
println("§1  Signe relevé σ_N")
println("="^90)

# (a) restriction à R : σ_N(x) = 0 (x > 0), N/2 (x < 0) pour N pair
let good = true
    for N in (2, 4, 6, 12), x in (-3.7, -1.0, -1e-9, 1e-9, 1.0, 5.2)
        good &= sigma(N, x) == (x > 0 ? 0 : N ÷ 2)
    end
    println("(a) restriction à R = signe, N ∈ {2,4,6,12} : ", ok(good))
end

# (b) équivariance : σ_N(ζ_N^k z) = σ_N(z) + k ; conjugaison : σ_N(z̄) = −σ_N(z) (hors bords)
let bad_eq = 0, bad_cj = 0, n = 200_000
    for _ in 1:n, N in (4, 6)
        z = randc(); k = rand(RNG, 0:N-1)
        bad_eq += sigma(N, ζ(N, k) * z) != mod(sigma(N, z) + k, N)
        bad_cj += sigma(N, conj(z)) != mod(-sigma(N, z), N)
    end
    @printf("(b) équivariance μ_N : %d écarts / %d ; conjugaison : %d écarts\n", bad_eq, 2n, bad_cj)
end

# (c) i^m n'est pas μ6-équivariant : pour g fixé, σ4(ζ6 z) = σ4(z) + g échoue sur une part fixe
let n = 200_000, cnt = zeros(Int, 4)
    for _ in 1:n
        z = randc(); d = mod(sigma(4, ζ(6, 1) * z) - sigma(4, z), 4); cnt[d+1] += 1
    end
    @printf("(c) σ4(ζ6 z) − σ4(z) mod 4 : loi %s (aucun décalage constant : i^m non μ6-équivariant)\n",
            string(round.(cnt ./ n, digits = 3)))
end

# (d) emboîtement des conventions dans μ12 : σ4 = f(σ12) ? σ6 = f(σ12) ?
let n = 200_000
    function nests(sig, N, M)                  # existe-t-il f avec sig(N, z) = f(sig(M, z)) ?
        f = Dict{Int,Int}(); good = true
        for _ in 1:n
            z = randc(); a = sig(M, z); b = sig(N, z)
            haskey(f, a) ? (good &= f[a] == b) : (f[a] = b)
        end
        good
    end
    @printf("(d) centré : μ4 ⊂ μ12 %s, μ6 ⊂ μ12 %s ; plancher : μ4 ⊂ μ12 %s, μ6 ⊂ μ12 %s\n",
            nests(sigma, 4, 12) ? "emboîté" : "non", nests(sigma, 6, 12) ? "emboîté" : "non",
            nests(sigma_floor, 4, 12) ? "emboîté" : "non", nests(sigma_floor, 6, 12) ? "emboîté" : "non")
    println("    (centré : seuls les rapports impairs s'emboîtent ; plancher : tout s'emboîte mais le")
    println("     demi-axe réel positif est un bord, donc le signe réel n'est plus stable)")
end

# (e) feuillet : σ6(x) = indice m tel que x = ζ6^m · (x^6)^{1/6} (racine principale, coupure X < 0)
let bad = 0, n = 200_000
    for _ in 1:n
        x = randc(); X = x^6; r = X^(1 / 6)
        m = mod(round(Int, angle(x / r) * 6 / (2π)), 6)
        bad += m != sigma(6, x)
    end
    @printf("(e) σ6(x) = feuillet de x au-dessus de X = x^6 (racine principale) : %d écarts / %d\n", bad, n)
end

# ------------------------------------------------------------------------------------------
println()
println("="^90)
println("§2  Comptages relevés sur (μ_N ∪ {0})^n")
println("="^90)

"""Pas principal j ∈ (−N/2, N/2] de a vers b (phases non nulles)."""
pstep(a, b, N) = (j = mod(b - a, N); j > N ÷ 2 ? j - N : j)
cost_ind(a, b, N) = a == b ? 0.0 : 1.0
function cost_crofton(a, b, N)                 # mesure des droites séparant a et b, en demi-tours
    a == Z && b == Z && return 0.0
    (a == Z || b == Z) && return 1.0
    return 2abs(pstep(a, b, N)) / N
end
function cost_chord2(a, b, N)                  # |ζ^a − ζ^b|^2, le zéro au centre
    return abs2(ζ(N, a) - ζ(N, b))
end
"""Coût général T_κ : κ(j) pour un saut de phase j ≠ 0, 1 pour un saut d'amplitude."""
function cost_kappa(a, b, N, κ)
    a == Z && b == Z && return 0.0
    (a == Z || b == Z) && return 1.0
    j = mod(b - a, N); return j == 0 ? 0.0 : κ(j)
end
"""Même coût, sous forme polynomiale en (u, ū) via les caractères de μ_N."""
function cost_kappa_poly(a, b, N, κ)
    u = ζ(N, a); v = ζ(N, b); ρ = conj(u) * v
    κh = [sum((j == 0 ? 0.0 : κ(j)) * cis(-2π * j * s / N) for j in 0:N-1) / N for s in 0:N-1]
    pol = real(sum(κh[s+1] * ρ^s for s in 0:N-1))
    return abs2(u) * abs2(v) * pol + abs2(u) * (1 - abs2(v)) + abs2(v) * (1 - abs2(u))
end
total(cost, u, N; circ = true) = sum(cost(u[i], u[i+1], N) for i in 1:length(u)-1; init = 0.0) +
                                 (circ ? cost(u[end], u[1], N) : 0.0)

"""Enroulement (en tours) d'une suite circulaire de phases non nulles ; nothing si saut antipodal."""
function winding(u, N)
    s = 0
    for i in eachindex(u)
        a = u[i]; b = u[mod1(i + 1, length(u))]
        (a == Z || b == Z) && return nothing
        j = pstep(a, b, N); (iseven(N) && abs(j) == N ÷ 2) && return nothing
        s += j
    end
    return s // N
end
"""τ° : changements de phase une fois les zéros retirés (zéros transparents)."""
function tau0(u, N; circ = true)
    w = filter(!=(Z), u); length(w) <= 1 && return 0.0
    return total(cost_ind, w, N; circ = circ)
end

alltuples(N, n) = Iterators.product(ntuple(_ -> -1:N-1, n)...)

# (a) N = 2 : t_2 = ‖l(x; 1/2)‖² de lem:changecomp, et le pinceau en k : κ(1) = 4k²
let good = true
    sgn(m) = m == Z ? 0 : (m == 0 ? 1 : -1)
    li(s, r, k) = (s + r + k * s * r) * (s * r - 1)
    for k in (0.25, 0.5, 1.0), n in 2:7, u in alltuples(2, n)
        lsq = sum(li(sgn(u[i]), sgn(u[mod1(i + 1, n)]), k)^2 for i in 1:n)
        good &= isapprox(lsq, total((a, b, N) -> cost_kappa(a, b, N, _ -> 4k^2), collect(u), 2))
        k == 0.5 && (good &= isapprox(lsq, total(cost_ind, collect(u), 2)))
    end
    println("(a) N = 2 : T_κ = ‖l(x;k)‖² (k = 1/4, 1/2, 1) et t_2 = ‖l(x;1/2)‖², n ≤ 7 exhaustif : ", ok(good))
end

# (b) forme en caractères = définition directe (κ indicatrice, Crofton, corde²)
let good = true
    for N in (2, 3, 4, 6), κ in (j -> 1.0, j -> 2min(j, N - j) / N, j -> abs2(1 - cis(2π * j / N)))
        for a in -1:N-1, b in -1:N-1
            good &= isapprox(cost_kappa(a, b, N, κ), cost_kappa_poly(a, b, N, κ); atol = 1e-12)
        end
    end
    println("(b) T_κ polynomial en (u, ū) par les caractères de μ_N = définition, N ∈ {2,3,4,6} : ", ok(good))
end

# (c) Crofton : V/π = moyenne sur θ de t(sign Re(e^{−iθ} u)) (grille exacte de 4N milieux)
let good = true, cnt = 0
    for N in (2, 3, 4, 6), n in 2:(N <= 3 ? 6 : 5), u in alltuples(N, n)
        uu = collect(u); M = 4N
        avg = mean(total(cost_ind, [x == Z ? Z : sigma(2, real(cis(-2π * (k + 0.5) / M) * ζ(N, x))) for x in uu], 2)
                   for k in 0:M-1)
        good &= isapprox(avg, total(cost_crofton, uu, N)); cnt += 1
    end
    @printf("(c) Crofton exact sur %d suites (N ∈ {2,3,4,6}, circulaires, zéros compris) : %s\n", cnt, ok(good))
end

# (d) borne d'enroulement : t(sign Re(e^{−iθ} z)) ≥ 2|W(z)| pour tout θ (z continu, sans zéro)
let bad = 0, eq = 0, n_tests = 0
    for _ in 1:20_000
        n = rand(RNG, 3:12)
        φ = cumsum(randn(RNG, n) .* 1.3)        # angles d'une marche, pas souvent < π
        z = cis.(φ) .* (0.5 .+ rand(RNG, n))
        steps = [angle(z[mod1(i + 1, n)] / z[i]) for i in 1:n]
        W = round(Int, sum(steps) / 2π)
        tmin = minimum(total(cost_ind, [sigma(2, real(cis(-θ) * w)) for w in z], 2) for θ in range(0, π, length = 181)[1:end-1])
        bad += tmin < 2abs(W); eq += tmin == 2abs(W); n_tests += 1
    end
    @printf("(d) min_θ t(Re e^{−iθ}z) ≥ 2|W(z)| : %d échecs / %d ; égalité dans %.1f %% des cas\n",
            bad, n_tests, 100eq / n_tests)
end

# (e) produit fibré μ6 = μ2 × μ3 (feuillet m ↦ (m mod 2, m mod 3), cartes x ↦ x^3 et x ↦ x^2)
let good = true, nonadd = 0, tot = 0, wbad = 0, wtot = 0
    c2(m) = m == Z ? Z : mod(m, 2); c3(m) = m == Z ? Z : mod(m, 3)
    for n in 2:6, u in alltuples(6, n)
        uu = collect(u); u2 = c2.(uu); u3 = c3.(uu)
        t6 = total(cost_ind, uu, 6); t2 = total(cost_ind, u2, 2); t3 = total(cost_ind, u3, 3)
        both = sum((u2[i] != u2[mod1(i+1, n)]) && (u3[i] != u3[mod1(i+1, n)]) for i in 1:n)
        good &= t6 == t2 + t3 - both
        V6 = total(cost_crofton, uu, 6); V2 = total(cost_crofton, u2, 2); V3 = total(cost_crofton, u3, 3)
        nonadd += !isapprox(V6, V2 + V3) && !isapprox(3V6, V2 + V3); tot += 1
        W6 = winding(uu, 6); W2 = winding(u2, 2); W3 = winding(u3, 3)
        if W6 !== nothing && W3 !== nothing
            wtot += 1; wbad += W3 != 2W6
        end
    end
    println("(e) indicatrice : t6 = t2 + t3 − t(2 et 3) exhaustif n ≤ 6 : ", ok(good))
    @printf("    Crofton : V6 ∉ {V2+V3, (V2+V3)/3} sur %.1f %% des suites ; enroulement : W(x²) ≠ 2W(x) sur %.1f %%\n",
            100nonadd / tot, 100wbad / wtot)
end

# (f) relaxation TV (checkA, point 3) : τ° ∝ Σ |a − b| sur les trous ? (cordes de μ_N)
let
    for N in (2, 3, 4, 6)
        ratios = Set{Float64}()
        for n in 2:6, u in alltuples(N, n)
            w = filter(!=(Z), collect(u)); length(w) <= 1 && continue
            t0 = tau0(collect(u), N); t0 == 0 && continue
            push!(ratios, round(total((a, b, M) -> abs(ζ(M, a) - ζ(M, b)), w, N) / t0, digits = 9))
        end
        @printf("(f) N = %d : rapport TV des cordes / τ° ∈ [%.4f, %.4f] (%s)\n", N, minimum(ratios), maximum(ratios),
                length(ratios) == 1 ? "constant : relaxation exacte" : "non constant")
    end
    println("    (plongement simplexe de μ_N : arêtes toutes égales, rapport constant pour tout N)")
end

# ------------------------------------------------------------------------------------------
println()
println("="^90)
println("§3  Sous-gradients Q (déf. def:qdiff, Flores-Bazán–Tseveendorj)")
println("="^90)

# (a) pinceau relevé : V/π = T_{κ−} ≤ t_N ≤ T_{κ+} = ‖Du‖² ; κ+(1) = |1 − ζ_N|² ≥ 1 ssi N ≤ 6
let
    for N in 2:8
        @printf("    N = %d : |1 − ζ_N|² = %.4f %s\n", N, abs2(1 - cis(2π / N)), abs2(1 - cis(2π / N)) >= 1 - 1e-12 ? "≥ 1" : "< 1 : ‖Du‖² ne majore plus t_N")
    end
    good = true; ineq = true; eqfrac = 0; npairs = 0
    for N in (2, 3, 4, 6), n in 2:(N == 6 ? 4 : 5)
        U = [collect(u) for u in alltuples(N, n)]
        Tm = [total(cost_crofton, u, N) for u in U]; Tt = [total(cost_ind, u, N) for u in U]
        Tp = [total(cost_chord2, u, N) for u in U]
        good &= all(Tm .<= Tt .+ 1e-12) && all(Tt .<= Tp .+ 1e-12)
        for i in eachindex(U), j in eachindex(U)            # q(u, d) = T−(u+d) − T+(u), d = U[j] − U[i]
            q = i == j ? 0.0 : Tm[j] - Tp[i]
            ineq &= Tt[j] - Tt[i] >= q - 1e-12
            eqfrac += isapprox(Tt[j] - Tt[i], q); npairs += 1
        end
    end
    println("(a) V/π ≤ t_N ≤ ‖Du‖² exhaustif (N ∈ {2,3,4,6}) : ", ok(good),
            " ; inégalité FT t(u+d) ≥ t(u) + q(u,d) − q(u,0) : ", ok(ineq))
    @printf("    paires (u, u+d) : %d, égalité dans %.2f %% (directions où q est exact)\n", npairs, 100eqfrac / npairs)
end

# (b) Θ = Re : t(x + Re d) ≥ 2|W(x + d)| ; borne optimale sup_y 2|W(x + iy)| pour x ∈ {±1}^n
#     Calcul exact par contraintes de différences (Bellman–Ford) sur les angles relevés.
function max_winding(x::Vector{Int})            # x ∈ {±1}^n, circulaire ; renvoie sup 2|W|
    n = length(x); t = count(i -> x[i] != x[mod1(i + 1, n)], 1:n)
    t == 0 && return 0
    r = findfirst(i -> x[mod1(i - 1, n)] != x[i], 1:n)    # faire commencer une suite de même signe en 0
    x = circshift(x, -(r - 1))
    run = zeros(Int, n); k = 0
    for i in 2:n; x[i] != x[i-1] && (k += 1); run[i] = k; end
    best = 0; ε = 1e-7
    for δbits in 0:(2^t - 1)
        δ = [((δbits >> s) & 1) == 1 ? 1 : -1 for s in 0:t-1]
        S = sum(δ); abs(S) <= best && continue
        K = [0; cumsum(δ)]                      # indice de demi-plan déroulé de chaque suite
        lo(i) = (x[1] > 0 ? -π / 2 : π / 2) - K[run[i]+1] * π
        # variables φ_1..φ_n, source 0 ; arête (a → b, w) : φ_b − φ_a ≤ w
        E = Tuple{Int,Int,Float64}[]
        for i in 1:n
            push!(E, (0, i, lo(i) + π - ε)); push!(E, (i, 0, -lo(i) - ε))
        end
        for i in 1:n-1
            push!(E, (i + 1, i, π - ε)); push!(E, (i, i + 1, π - ε))
        end
        push!(E, (1, n, π * (1 - S) - ε)); push!(E, (n, 1, π * (1 + S) - ε))
        d = fill(Inf, n + 1); d[1] = 0.0; neg = false
        for it in 1:n+1
            ch = false
            for (a, b, w) in E
                if d[a+1] + w < d[b+1] - 1e-12; d[b+1] = d[a+1] + w; ch = true; end
            end
            !ch && break
            it == n + 1 && (neg = true)
        end
        !neg && (best = abs(S))
    end
    return best
end
let good = true, tot = 0, bad_rand = 0
    for n in 2:10, bits in 0:(2^n - 1)
        x = [((bits >> s) & 1) == 1 ? 1 : -1 for s in 0:n-1]
        t = count(i -> x[i] != x[mod1(i + 1, n)], 1:n)
        good &= max_winding(x) == (t == n ? max(t - 2, 0) : t); tot += 1
    end
    println("(b) sup_y 2|W(x+iy)| = t(x) − 2·[t(x) = n], x ∈ {±1}^n, n ≤ 10 (", tot, " suites) : ", ok(good))
    for _ in 1:50_000                            # contrôle direct de l'inégalité FT avec Θ = Re
        n = rand(RNG, 3:10); x = randn(RNG, n); d = complex.(randn(RNG, n), 3randn(RNG, n))
        z = x .+ d; any(iszero, z) && continue
        W = round(Int, sum(angle(z[mod1(i + 1, n)] / z[i]) for i in 1:n) / 2π)
        bad_rand += total(cost_ind, sigma.(2, real.(z)), 2) < 2abs(W)
    end
    println("    t(x + Re d) ≥ 2|W(x + d)| sur 50 000 tirages : ", bad_rand, " échec(s)")
end

# ------------------------------------------------------------------------------------------
println()
println("="^90)
println("§4  Sur la sextique de Fermat F6 : x^6 + y^6 = 1")
println("="^90)

"""Signe relevé d'un point de F6 : (σ6(x), σ6(y)) = feuillets au-dessus de X = x^6."""
sheet(P) = (sigma(6, P[1]), sigma(6, P[2]))

# (a) ovale réel |x|^6 + |y|^6 = 1 : le signe relevé est (sgn x, sgn y), zéros aux 4 points de ramification
let K = 4000, good = true
    ux = Int[]; uy = Int[]; pairs = Int[]
    for k in 0:K-1
        θ = 2π * k / K; c = cos(θ); s = sin(θ)
        abs(c) < 1e-12 && (c = 0.0); abs(s) < 1e-12 && (s = 0.0)      # θ multiple de π/2 : point de ramification
        x = sign(c) * abs(c)^(1 / 3); y = sign(s) * abs(s)^(1 / 3)   # x^6 + y^6 = c² + s² = 1
        good &= isapprox(x^6 + y^6, 1.0)
        mx, my = sheet((x, y))
        good &= mx == (x == 0 ? Z : (x > 0 ? 0 : 3)) && my == (y == 0 ? Z : (y > 0 ? 0 : 3))
        push!(ux, mx); push!(uy, my); push!(pairs, mx == Z || my == Z ? Z : 6mx + my)
    end
    @printf("(a) ovale réel : signe relevé = (sgn x, sgn y) %s ; t_x = %d, t_y = %d (zéros comptés), τ°_x = %d, τ°_y = %d,\n",
            ok(good), total(cost_ind, ux, 6), total(cost_ind, uy, 6), tau0(ux, 6), tau0(uy, 6))
    @printf("    paire (x, y) : τ° = %d changements de quadrant\n", tau0(pairs, 36))
end

# (b) monodromie : lacets de la base X, relèvement continu sur F6, comptage des feuillets
function lift_loop(c, r; K = 4000, s0 = 0.137)     # s0 : point de départ hors des coupures
    X(s) = c + r * cis(2π * (s + s0))
    X0 = X(0.0); x = X0^(1 / 6); y = (1 - X0)^(1 / 6)
    mx = [sigma(6, x)]; my = [sigma(6, y)]; wx = 0.0; wy = 0.0
    for k in 1:K
        Xk = X(k / K)
        rx = Xk^(1 / 6); ry = (1 - Xk)^(1 / 6)
        xn = rx * cis(2π * argmin([abs(rx * cis(2π * j / 6) - x) for j in 0:5]) / 6 - 2π / 6)
        yn = ry * cis(2π * argmin([abs(ry * cis(2π * j / 6) - y) for j in 0:5]) / 6 - 2π / 6)
        wx += angle(xn / x); wy += angle(yn / y); x, y = xn, yn
        push!(mx, sigma(6, x)); push!(my, sigma(6, y))
    end
    stepsum(m) = sum(pstep(m[i], m[i+1], 6) for i in 1:length(m)-1)
    tlin(m) = count(i -> m[i] != m[i+1], 1:length(m)-1)
    return (tx = tlin(mx), ty = tlin(my), Wx = stepsum(mx), Wy = stepsum(my), cx = wx / (2π / 6), cy = wy / (2π / 6))
end
let
    println("(b) lacets X = c + r e^{2iπs} relevés sur F6 ; t = changements de feuillet, W = somme des pas (en sixièmes de tour)")
    for (nom, c, r) in (("autour de 0", 0.0, 0.5), ("autour de 1", 1.0, 0.5), ("autour de 0 et 1 (= ∞⁻¹)", 0.5, 2.0),
                        ("trivial, coupe X<0 deux fois", -2.0 + 0.0im, 0.5), ("trivial, coupe X>1 deux fois", 3.0 + 0.0im, 0.5),
                        ("trivial, loin des coupures", 0.5 + 2.0im, 0.5))
        R = lift_loop(c, r)
        @printf("    %-30s  x : t = %d, W = %+d (continu %+.3f)   y : t = %d, W = %+d (continu %+.3f)\n",
                nom, R.tx, R.Wx, R.cx, R.ty, R.Wy, R.cy)
    end
end

# (c) orbites du map N13 (Z[ω], π = λ = 1 − ω, μ = 4 + ω) : feuillet σ6(z_t) le long de l'orbite
const EI = Tuple{BigInt,BigInt}                 # a + bω, ω² = −1 − ω
emul(x, y) = (x[1]*y[1] - x[2]*y[2], x[1]*y[2] + x[2]*y[1] - x[2]*y[2])
enrm(x) = x[1]^2 - x[1]*x[2] + x[2]^2
ecnj(x) = (x[1] - x[2], -x[2])
function ediv(x, p)
    n = enrm(p); y = emul(x, ecnj(p))
    (rem(y[1], n) != 0 || rem(y[2], n) != 0) && return nothing
    return (div(y[1], n), div(y[2], n))
end
"""Secteur exact (convention centrée demi-ouverte) d'un entier d'Eisenstein non nul."""
function esector(x)
    w = x
    for k in 0:5
        (w[1] >= 2w[2] && w[1] + w[2] > 0) && return k
        w = emul(w, (big(0), big(-1)))            # × (−ω) = × ζ6^{−1}
    end
    error("secteur introuvable")
end
ecplx(x) = Float64(x[1]) + Float64(x[2]) * cis(2π / 3)
const LAM = (big(1), big(-1)); const MU = (big(4), big(1)); const ZETA6 = (big(1), big(1))   # ζ6 = 1 + ω
const U6 = let u = EI[(big(1), big(0))]; for _ in 1:5; push!(u, emul(u[end], ZETA6)); end; u end
const LAM2 = emul(LAM, LAM)
"""Un pas de N13 : renvoie (T x, v)."""
function n13_step(x::EI)
    mx = emul(MU, x)
    c = U6[findfirst(u -> ediv((mx[1] + u[1], mx[2] + u[2]), LAM2) !== nothing, U6)]
    y = (mx[1] + c[1], mx[2] + c[2]); v = 0
    while true
        w = ediv(y, LAM); w === nothing && break
        y = w; v += 1
    end
    return y, v
end
function n13_orbit(x0::EI; nstop = big(10)^8, maxsteps = 20_000)   # arrêt au-dessus des cycles
    xs = [x0]; vs = Int[]; x = x0
    while enrm(x) > nstop && length(xs) < maxsteps
        x, v = n13_step(x); push!(xs, x); push!(vs, v)
    end
    return xs, vs
end
let norb = 2000, B = big(10)^15
    rng = MersenneTwister(13)
    inc = zeros(Int, 6); nchg = 0; nst = 0; eqv = true; t4diff = 0
    Ws = Float64[]; vs = Int[]; stuck = 0
    for _ in 1:norb
        x0 = (rand(rng, -B:B), rand(rng, -B:B))
        (enrm(x0) == 0 || ediv(x0, LAM) !== nothing) && continue
        xs, v_orb = n13_orbit(x0)
        length(xs) > 20_000 && (stuck += 1; continue)
        append!(vs, v_orb)
        m = esector.(xs)
        for i in 1:length(m)-1
            j = mod(m[i+1] - m[i], 6); inc[j+1] += 1; nchg += j != 0; nst += 1
        end
        push!(Ws, sum(pstep(m[i], m[i+1], 6) for i in 1:length(m)-1; init = 0))
        # équivariance : l'orbite de ζ6·x0 est ζ6·(orbite), donc feuillets décalés de +1, comptage identique
        ys, _ = n13_orbit(emul(ZETA6, x0)); my = esector.(ys)
        eqv &= length(ys) == length(xs) && all(mod.(my .- m, 6) .== 1)
        t4x = count(i -> sigma(4, ecplx(xs[i])) != sigma(4, ecplx(xs[i+1])), 1:length(xs)-1)
        t4y = count(i -> sigma(4, ecplx(ys[i])) != sigma(4, ecplx(ys[i+1])), 1:length(ys)-1)
        t4diff += t4x != t4y
    end
    # modèle : phase uniforme, tournée de α_v = arg μ − v arg λ à chaque pas, v i.i.d. de loi de Terras
    # P(v) = (2/3) 3^{−(v−2)} ; loi exacte de j : α_v/(π/3) = k + f ⇒ j = k (prob. 1 − f), k + 1 (prob. f)
    αμ = angle(ecplx(MU)); αλ = angle(ecplx(LAM))
    pj = zeros(6); Ej = 0.0
    for v in 2:60
        pv = (2 / 3) * 3.0^(-(v - 2)); a = (αμ - v * αλ) / (π / 3); k = floor(Int, a); f = a - k
        pj[mod(k, 6)+1] += pv * (1 - f); pj[mod(k + 1, 6)+1] += pv * f
        Ej += pv * ((1 - f) * pstep(0, mod(k, 6), 6) + f * pstep(0, mod(k + 1, 6), 6))
    end
    pvemp = [count(==(v), vs) / length(vs) for v in 2:5]
    chi2 = sum((inc .- nst .* pj) .^ 2 ./ (nst .* pj))
    @printf("(c) N13, %d orbites (|a|,|b| ≤ 1e15, arrêt à N ≤ 1e8, %d sans arrêt), %d pas : le feuillet change à %.4f des pas (i.i.d. uniforme : 5/6)\n",
            norb, stuck, nst, nchg / nst)
    @printf("    loi de v : %s (Terras : 0.6667 0.2222 0.0741 0.0247)\n", string(round.(pvemp, digits = 4)))
    @printf("    incréments j mod 6 : %s\n", string(round.(inc ./ nst, digits = 4)))
    @printf("    modèle rotation  : %s, χ²(5) = %.1f\n", string(round.(pj, digits = 4)), chi2)
    @printf("    enroulement (pas principaux, sixièmes de tour) : %.4f par pas sur l'ensemble des orbites ; modèle %.4f\n", sum(Ws) / nst, Ej)
    println("    équivariance μ6 (orbite de ζ6 x0 = feuillets +1) : ", ok(eqv),
            " ; avec i^m (σ4), t4 diffère entre x0 et ζ6 x0 sur ", t4diff, " orbites")
end
