# checkB1.jl — piste B, étape 1 : le comptage transparent τ° face aux missing entries de Robinson
#
# Pour une dissimilarité de Robinson symétrique D avec des entrées manquantes et
# un ordre σ, on compare trois critères :
#
#   (a) signes par ligne : pour toute ligne x et tout seuil t parmi les valeurs
#       connues de la ligne, le vecteur de signes s_y = +1 si d(x,y) ≤ t (et
#       s_x = +1), -1 si d(x,y) > t, 0 si d(x,y) manque, lu dans l'ordre σ, n'a
#       qu'un seul bloc de +1 une fois les zéros retirés ;
#   (b) is_compatible (Antimatroid) : compatibilité par paires, au sens
#       d'Aracena et Thraves Caro (chaque inégalité de Robinson dont les deux
#       entrées sont connues est vérifiée) ;
#   (c) completable : il existe une complétion de D compatible avec σ.
#
# Conjecture : (a) ⇔ (b), et (c) ⇒ (b) avec des écarts : τ° est un critère
# ligne par ligne, alors qu'une complétion doit être la même pour les lignes x
# et y (d(x,y) = d(y,x)) et pour tous les seuils.
#
# On vérifie aussi, sur chaque vecteur de signes rencontré, l'identité
#   nombre de blocs de +1 = (τ°_lin + [premier = +1] + [dernier = +1]) / 2,
# qui relie le critère (a) au comptage τ° de checkA.jl.
#
# Usage : cd experiments && julia --project=. checkB1.jl

using Antimatroid, Random

const Diss = Matrix{Union{Int, Missing}}

"Dissimilarité de Robinson aléatoire (compatible avec 1 < … < n), avec `holes` paires manquantes."
function incomplete_robinson(n::Int, holes::Int, rng::AbstractRNG; maxinc::Int = 2)::Diss
    D = Diss(random_robinson(n, maxinc, rng))
    pairs = shuffle(rng, [(i, j) for i in 1:n for j in i+1:n])
    for (i, j) in pairs[1:min(holes, length(pairs))]
        D[i, j] = missing
        D[j, i] = missing
    end
    return D
end

"Signes de la ligne x au seuil t, lus dans l'ordre σ."
function row_signs(σ::Vector{Int}, D::Diss, x::Int, t::Int)::Vector{Int8}
    return Int8[y == x ? 1 : ismissing(D[x, y]) ? 0 : (D[x, y] <= t ? 1 : -1) for y in σ]
end

"τ° linéaire : alternances de signe une fois les zéros retirés."
function τ0_lin(s::Vector{Int8})::Int
    c = filter(!iszero, s)
    return count(i -> c[i] != c[i+1], 1:length(c)-1)
end

"Nombre de blocs de +1 une fois les zéros retirés."
function plus_blocks(s::Vector{Int8})::Int
    c = filter(!iszero, s)
    return count(i -> c[i] == 1 && (i == 1 || c[i-1] != 1), eachindex(c))
end

"Identité blocs de +1 = (τ°_lin + [premier = +1] + [dernier = +1]) / 2."
function blocks_identity(s::Vector{Int8})::Bool
    c = filter(!iszero, s)
    isempty(c) && return plus_blocks(s) == 0
    return 2 * plus_blocks(s) == τ0_lin(s) + (c[1] == 1) + (c[end] == 1)
end

"Critère (a). Renvoie (critère, identité vérifiée sur tous les vecteurs)."
function signchange_ok(σ::Vector{Int}, D::Diss)::Tuple{Bool, Bool}
    ok, ident = true, true
    for x in σ
        for t in unique(skipmissing(D[x, y] for y in σ if y != x))
            s = row_signs(σ, D, x, t)
            ident &= blocks_identity(s)
            ok &= plus_blocks(s) <= 1
        end
    end
    return ok, ident
end

"""
Critère (c), recopié (cas symétrique) de `completable` dans
deps/robinson/experiments/pqtree/pqtrees.jl, pour ne pas dépendre de pq_tree :
les inégalités d(x,z) ≥ d(x,y), d(x,z) ≥ d(y,z) pour x < y < z dans σ ont une
solution ssi aucune chaîne d'inégalités n'impose à une valeur connue d'être au
moins une valeur connue plus grande.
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
    orders::Int
    a::Int          # critère (a)
    b::Int          # critère (b)
    c::Int          # critère (c)
    a_ne_b::Int     # ordres où (a) ≠ (b)
    c_not_b::Int    # ordres complétables mais pas compatibles par paires (attendu : 0)
    gap::Int        # ordres compatibles par paires mais non complétables
    gap_inst::Int   # instances ayant au moins un tel ordre
    ident_fail::Int # vecteurs de signes violant l'identité des blocs
end
Tally() = Tally(0, 0, 0, 0, 0, 0, 0, 0, 0, 0)

function run(; ns = 4:7, holes = 1:3, trials = 50, seed = 1)
    rng = MersenneTwister(seed)
    println("n  trous | instances   ordres |     (a)     (b)     (c) | (a)≠(b) (c)∖(b) | (b)∖(c) instances | identité")
    for n in ns, h in holes
        T = Tally()
        orders = allperms(collect(1:n))
        for _ in 1:trials
            D = incomplete_robinson(n, h, rng)
            T.instances += 1
            had_gap = false
            for σ in orders
                a, ident = signchange_ok(σ, D)
                b = is_compatible(σ, D)
                c = completable(σ, D)
                T.orders += 1
                T.a += a; T.b += b; T.c += c
                T.a_ne_b += a != b
                T.c_not_b += c && !b
                if b && !c
                    T.gap += 1
                    had_gap = true
                end
                T.ident_fail += !ident
            end
            T.gap_inst += had_gap
        end
        println(lpad(n, 1), "  ", lpad(h, 5), " | ", lpad(T.instances, 9), " ", lpad(T.orders, 8), " | ",
                lpad(T.a, 7), " ", lpad(T.b, 7), " ", lpad(T.c, 7), " | ",
                lpad(T.a_ne_b, 7), " ", lpad(T.c_not_b, 7), " | ",
                lpad(T.gap, 7), " ", lpad(T.gap_inst, 9), " | ", T.ident_fail == 0 ? "ok" : "ÉCHEC $(T.ident_fail)")
    end
end

run()
