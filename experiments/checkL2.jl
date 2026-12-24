# checkL2.jl : relever l'ordre sur le cercle (ordre spectral) comme ordre de départ pour les
# dissimilarités de Robinson à trous (instances de checkB5 : random_robinson à trous, plus des
# ultramétriques à trous), étiquettes mélangées.
#
# Idée (sec:lift de paper/sign_diff.tex) : au lieu de relever le signe, relever l'ORDRE, en plaçant
# les éléments sur une droite (vecteur de Fiedler) ou sur le cercle (angle du plongement par les
# vecteurs propres 2 et 3 du laplacien), puis lire σ. C'est polynomial (une décomposition propre).
# Un ordre qui vérifie le critère d'emboîtement (n) certifie « oui » (complétable, resultB.tex) :
# c'est une heuristique à un côté, elle ne décide jamais « non ».
#
# Mesures, par (n, trous) : part des instances où l'ordre proposé vérifie (n) directement, puis après
# une réparation locale (transpositions adjacentes qui font baisser le nombre de violations de (n)),
# et nombre moyen de violations au départ. Similarités : s = dmax + 1 − d sur les paires connues,
# 0 sur les trous (le trou est une arête absente du graphe).
#
# Usage : cd experiments && julia --project=. checkL2.jl > checkL2.out   (bibliothèque standard)

using LinearAlgebra, Random, Printf, Statistics

const Diss = Matrix{Union{Int, Missing}}

# --- instances (random_robinson recopié de deps/robinson/src/robinson.jl) ---
function random_robinson(n::Int, maxinc::Int, rng::AbstractRNG)
    D = zeros(Int, n, n)
    for k in 1:n-1, i in 1:n-k
        j = i + k
        base = k > 1 ? max(D[i, j-1], D[i+1, j]) : 0
        D[i, j] = D[j, i] = base + rand(rng, (k > 1 ? 0 : 1):maxinc)
    end
    return D
end
"Ultramétrique aléatoire (fusions successives de blocs consécutifs), compatible avec 1 < … < n."
function random_ultrametric(n::Int, rng::AbstractRNG)
    D = zeros(Int, n, n); blocks = [[i] for i in 1:n]; h = 0
    while length(blocks) > 1
        h += rand(rng, 0:1) == 0 ? 1 : 0; h = max(h, 1)
        k = rand(rng, 1:length(blocks)-1)
        for a in blocks[k], b in blocks[k+1]; D[a, b] = D[b, a] = h; end
        blocks[k] = vcat(blocks[k], blocks[k+1]); deleteat!(blocks, k + 1)
        h += 1
    end
    return D
end
function punch(D::Diss, holes::Int, rng)
    n = size(D, 1)
    pairs = shuffle(rng, [(i, j) for i in 1:n for j in i+1:n])
    for (i, j) in pairs[1:min(holes, length(pairs))]; D[i, j] = D[j, i] = missing; end
    return D
end
"Instance à étiquettes mélangées : D[p, p] avec p aléatoire."
function instance(make, n, holes, rng)
    D = punch(Diss(make(n, rng)), holes, rng)
    p = randperm(rng, n)
    return D[p, p]
end

# --- critère (n) et nombre de violations ---
"Nombre de couples (paire connue extérieure, paire connue emboîtée de valeur plus grande)."
function violations(σ, D; stop_at_first = false)
    n = length(σ); v = 0
    for i in 1:n, j in i+1:n
        dij = D[σ[i], σ[j]]; ismissing(dij) && continue
        for k in i:j, l in k+1:j
            (k, l) == (i, j) && continue
            w = D[σ[k], σ[l]]
            if !ismissing(w) && w > dij
                v += 1; stop_at_first && return v
            end
        end
    end
    return v
end
crit_n(σ, D) = violations(σ, D; stop_at_first = true) == 0

# --- ordres relevés ---
function laplacian(D)
    n = size(D, 1)
    dmax = maximum(D[i, j] for i in 1:n for j in 1:n if i != j && !ismissing(D[i, j]))
    S = [i != j && !ismissing(D[i, j]) ? Float64(dmax + 1 - D[i, j]) : 0.0 for i in 1:n, j in 1:n]
    return Diagonal(vec(sum(S, dims = 2))) - S
end
"Droite : tri par le vecteur de Fiedler (Atkins–Boman–Hendrickson)."
function fiedler_order(D)
    F = eigen(Symmetric(laplacian(D)))
    return sortperm(F.vectors[:, 2])
end
"Cercle : angle dans le plan des vecteurs propres 2 et 3, coupé au plus grand écart angulaire."
function circle_order(D)
    F = eigen(Symmetric(laplacian(D)))
    θ = atan.(F.vectors[:, 3], F.vectors[:, 2])
    p = sortperm(θ); t = θ[p]; n = length(t)
    gaps = [mod(t[mod1(i + 1, n)] - t[i], 2π) for i in 1:n]
    c = argmax(gaps)                                  # couper après le plus grand écart
    return circshift(p, -c)
end
"Réparation locale : transpositions adjacentes tant que le nombre de violations baisse."
function repair(σ, D; maxrounds = 50)
    σ = copy(σ); v = violations(σ, D)
    for _ in 1:maxrounds
        v == 0 && break
        best = v; bi = 0
        for i in 1:length(σ)-1
            σ[i], σ[i+1] = σ[i+1], σ[i]
            w = violations(σ, D)
            w < best && (best = w; bi = i)
            σ[i], σ[i+1] = σ[i+1], σ[i]
        end
        bi == 0 && break
        σ[bi], σ[bi+1] = σ[bi+1], σ[bi]; v = best
    end
    return σ, v
end

function run(make, label; ns, holesf, trials, seed)
    rng = MersenneTwister(seed)
    println("\n== ", label, " (étiquettes mélangées, ", trials, " instances par ligne) ==")
    println(" n  trous | (n) direct : Fiedler  cercle  aléatoire | après réparation : Fiedler  cercle | violations moy. Fiedler  cercle | t (ms)")
    for n in ns, h in holesf(n)
        okF = okC = okR = rF = rC = 0; vF = vC = 0.0; t = 0.0
        for _ in 1:trials
            D = instance(make, n, h, rng)
            t += @elapsed begin
                σF = fiedler_order(D); σC = circle_order(D)
            end
            a = violations(σF, D); b = violations(σC, D)
            okF += a == 0; okC += b == 0; vF += a; vC += b
            okR += crit_n(randperm(rng, n), D)
            rF += repair(σF, D)[2] == 0; rC += repair(σC, D)[2] == 0
        end
        pc(x) = @sprintf("%5.1f%%", 100x / trials)
        @printf("%2d  %5d |            %s  %s     %s |                  %s  %s |               %7.1f  %6.1f | %6.2f\n",
                n, h, pc(okF), pc(okC), pc(okR), pc(rF), pc(rC), vF / trials, vC / trials, 1000t / trials)
    end
end

run((n, r) -> random_robinson(n, 2, r), "Robinson à trous (random_robinson, maxinc = 2)";
    ns = [8, 12, 20, 30], holesf = n -> [0, 2, n ÷ 2, n, 2n], trials = 200, seed = 1)
run((n, r) -> random_robinson(n, 5, r), "Robinson à trous (random_robinson, maxinc = 5, moins d'égalités)";
    ns = [8, 12, 20, 30], holesf = n -> [0, 2, n ÷ 2, n, 2n], trials = 200, seed = 2)
run(random_ultrametric, "Ultramétriques à trous (beaucoup d'égalités)";
    ns = [8, 12, 16, 20], holesf = n -> [0, 2, n ÷ 2, n], trials = 200, seed = 3)
