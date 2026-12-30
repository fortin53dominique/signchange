# signchange

Sign change counting on {-1, 0, +1} vectors and matrices, and its use for
Robinson dissimilarities with missing entries (D. Fortin, I. Tseveendorj),
towards a review more general than the experiments of the published paper
"Minimizing sign changes rowwise: Consecutive ones Property and beyond"
(its source was set aside, see the git history).

| Folder | Content |
|---|---|
| `paper/` | `sign_diff.tex` (generalized subdifferentials of the sign change counting function) with its compiled PDF, bibliography and figures; `resultA.tex` (exact quadratic sign change count, missing entries as transparent zeros) |
| `experiments/` | Julia scripts (`Project.toml`) |
| `deps/robinson` | submodule: [robinson](https://github.com/fortin53dominique/robinson), Julia package `Antimatroid` (Robinson spaces, missing entries, PS-trees) |
| `deps/pc-tree` | submodule: [pc-tree](https://github.com/fortin53dominique/pc-tree), C++ PC-trees extended with S-nodes and ~X nodes |

## Clone

```bash
git clone --recurse-submodules https://github.com/fortin53dominique/signchange
```

## Experiments

```bash
cd experiments
julia --project=. -e 'using Pkg; Pkg.instantiate()'
julia --project=. checkA.jl
```

`Antimatroid` is taken from the `deps/robinson` submodule through the
`[sources]` section of `Project.toml` (Julia 1.11 or later).

### `checkA.jl`: transparent sign change count

With τ the number of transitions between contiguous signs and τ° the number
of ± alternations once the zeros are removed (zeros = missing entries),
exhaustive enumeration on {-1,0,1}^n, circular and linear, checks:

1. τ°(x) ≤ τ(x);
2. τ°(x) = min τ(y) over the completions y ∈ {±1}^n of x;
3. τ°(x) = min ½‖Dy‖₁ over y ∈ [-1,1]^n with y = x on supp(x)
   (the total variation relaxation is exact; a linear program);
4. the quadratic relaxation ¼‖Dy‖² is not exact;
5. τ° is not a quadratic function of (x, x∘x).

### `checkB1.jl`: τ° versus Robinson compatibility with missing entries

For random Robinson dissimilarities with 1 to 3 missing pairs (n = 4 to 7,
all orders), compares (a) the row sign criterion (one block of +1 once the
zeros are removed, for every row and threshold), (b) pairwise compatibility
`is_compatible` (Aracena and Thraves Caro) and (c) `completable` (a
compatible completion exists). Output in `checkB1.out`: (a) = (b) on every
order, (c) ⊆ (b), and gaps (b) ∖ (c) on a few instances (by pairs σ and its
reverse). Smallest gap (n = 4, order 1 2 4 3, d(1,4) missing): row 1 at
threshold 2 forces d(1,4) ≤ 2 (a zero inside the block of +1), row 4 at
threshold 2 forces d(4,1) > 2 (a leading zero before a −1): each row is
fine for τ°, but the forced fillings of the shared entry conflict.

### `checkB2.jl`: the gaps (b) ∖ (c) are direct conflicts on a shared entry

For each threshold t among the known values, the sign matrix S_t (+1 if
d ≤ t, −1 if d > t, 0 if missing) is symmetric. In row x read along σ, a zero
at y is forced to +1 by a +1 beyond y and to −1 by a −1 between x and y. The
script compares, on all orders (b): (a2) no missing entry forced to +1 by one
of its two rows and to −1 by the other; (a3) the same after propagating the
forced fillings to a fixed point; (n) nesting: known pairs {c,d} ⊆ [a,b] in σ
satisfy d(c,d) ≤ d(a,b); and (c) `completable`. Conjecture (a2) = (a3) = (n) =
(c): the Robinson inequalities generate exactly interval nesting, and an
inverted nested pair whose two intermediate pairs are missing yields a direct
conflict at t = d(a,b) (row a forces d(a,d) to +1, row d forces it to −1), so
no longer chain of forced fillings is ever needed. Instances: incomplete
Robinson dissimilarities (n = 4 to 7, 1 to 5 holes) and arbitrary incomplete
dissimilarities (n = 4 to 6, values 1 to 4). Output in `checkB2.out`.

### `checkB3.jl`: from completable orders to PQ-trees

By the theorem of `paper/resultB.tex`, the least completion compatible with a
completable order σ is d̂_σ(p) = max of the known values of the pairs nested
in p (at least the least known value). Each d̂_σ is complete, so its
compatible orders F(d̂_σ) form a PQ-tree frontier, and the completable orders
are exactly the union of the F(d̂_σ): a union of PQ-trees obtained without
branching on the values of the missing entries. The script checks the
monotonicity τ ∈ F(d̂_σ) ⇒ d̂_τ ≤ d̂_σ, counts the distinct least completions
and the maximal F(d̂), and compares them with the maximal completion classes
(`completion_union` in `deps/robinson`, here by brute force over
representative values). The classes "same d̂" are not PQ-tree frontiers, and
the maximal F(d̂) coincide with the maximal completion classes on 65 % to
100 % of the instances, with slightly more trees on average. Output in
`checkB3.out`.

### `checkB4.jl`: enumerating the least completions without enumerating orders

Recognizing incomplete Robinson matrices is NP-complete, so the least
completions d̂ cannot be enumerated in polynomial time in general. The script
runs a flashlight search over the missing pairs: each one receives a value
among the known values, and a partial prescription is kept if some order
satisfies the nesting criterion on the partially completed matrix and nests,
in every prescribed pair of value above the minimum, a known pair of that
value (a witness). The leaves are exactly the least completions, without
duplicates, and the number of calls to the realizability oracle is at most
1 + b·|W|·#d̂ (b missing pairs, |W| known values), against |W|^b
prescriptions. The oracle is brute force here. Output in `checkB4.out`.

### `checkB5.jl`: the realizability oracle with PSTrees

The flashlight search of `checkB4.jl`, with its oracle computed by the PSTree
prototype of `deps/robinson/experiments/pstree.jl` instead of brute force
over the n! orders: pivot on the row with fewest missing pairs, prescribe its
missing pairs first, then build the PSTree of the partially completed matrix
and test the nesting criterion and the witnesses on its frontier. Same least
completions as brute force on every instance (n = 4 to 7); n = 30 with 20
missing pairs in about one second on random Robinson instances. Limit: the
prototype's frontier enumerates the permutations of the tie groups, so
instances with many ties (ultrametrics) blow up from n = 10–12. Output in
`checkB5.out`. Needs the submodule `deps/robinson`.

### `cpp/flashlight_ps.cpp`: corner-first oracle in C++

The flashlight search again, in C++, with an exact "corner first" oracle: the
two ends of an order satisfying the nesting criterion carry the largest known
value (or a missing pair), and while elements are placed from left to right,
the largest known value inside each placed interval [σ_i, σ_k] must not exceed
d(σ_i, y) for any element y still to be placed (a second threshold, which
makes the rows of both ends monotone). Twins are ordered, and the C++ PSTree
of `deps/pc-tree` rejects prescriptions whose sectors contradict. Same least
completions as brute force on every instance (n = 4 to 7); ultrametrics with
holes now finish (n = 16 with 8 missing pairs in about 8 s, n = 20 in about
2 min). An ablation shows that the second threshold does almost all the
pruning. Build and run instructions are in the file header; output in
`cpp/flashlight_ps.out`.

#### Lifted patterns (`cpp/lifted_patterns.h`, mode `lift`)

The order is lifted to its patterns on quadruples (12 orders up to reversal). A violation of the nesting criterion involves at most four elements, so forbidden patterns, propagated through the shared triples together with the witnesses, refute a prescription for all orders at once (`prop:patterns` of `paper/pruning_threshold.tex`). `flashlight_ps lift` checks the search against brute force on 2500 instances (n = 4 to 7), then compares it with the previous search on the same instances: same least completions, enumeration time divided by about 45 to 2000 on Robinson instances with n ≥ 12. For recognition alone it is slower below about 40 % of missing pairs, and faster from 60 % on. Output in `cpp/flashlight_ps_lift.out`; the parts can be run separately and in parallel (`lift 9` validation, `lift 0` to `lift 4` one family, `lift 8 0` and `lift 8 4` recognition).

#### Spectral order versus local certificates (`cpp/fiedler_order.h`, mode `fiedler`)

Why is the search so fast with few missing pairs? The mode compares two ways to finish without a search: the Fiedler order, repaired and proved unique by n − 2 local certificates, and a certified sort, which uses no spectral information (each comparison is an intersection of quadruple certificates, O(n² log n)). It also measures where the decisions come from, with ultrametrics as a negative control. The certified sort concludes on nearly all Robinson instances up to 20 % of missing pairs and most at 30 %; the raw Fiedler order is exact only without missing pairs. Parts: `fiedler 0` validation, `1` origin of the decisions, `2` starting orders, `3` times. Output in `cpp/flashlight_ps_fiedler.out`.

#### Before and after the lifting (mode `versus`)

`flashlight_ps versus` compares, on the same incomplete instances, the search with thresholds, the lifted search and the certified sort, separately for the enumeration of the least completions and for the existence of an order. `flashlight_ps versus matrix.txt [sim]` does it on one matrix (`m`, `NA` or `?` for a missing entry, one line per row, Julia notation accepted; `sim` for similarities). It also prints the number of compatible orders, the smallest PQ-tree that contains them, whether they are exactly the orders of that tree, and (n ≤ 20) the spread of the gain over 100 random relabellings. Outputs in `cpp/flashlight_ps_versus.out` and, for the examples `data/s12.txt`, `data/u19.txt` and `data/r19.txt`, in `cpp/flashlight_ps_{s12,u19,r19}.out`.

#### Why quadruples are almost always enough (mode `certify`, `cpp/tree_certificate.h`)

`flashlight_ps certify [0-3]` counts what each search pays (0), compares the tree certified by local blocks with the enumeration of all orders (1), tests the sufficient condition on the missing pairs (2) and gives times (3). Output in `cpp/flashlight_ps_certify.out`. `flashlight_ps tree matrix.txt [sim]` prints the PQ-tree of all compatible orders of a matrix, without enumeration, and says whether it is certified. Statements and proofs, for R3 and R4: `paper/quadruples_note.tex`.

### `cpp/r4_lift.cpp`: lifted patterns for the four-point condition

The same lifting for R4. For a fixed order the greatest completion is computed exactly by a fixed point. The program checks it against brute force, measures the size of the smallest certificate, compares the rigidity of R3 and R4, and times the search of all completable orders against the search of `checkB8.jl` (rewritten in C++). Parts 4 to 7 (step 22) measure what escapes the quadruples for R3 and R4 on the same instances. It is standalone: `g++ -O2 -std=c++17 experiments/cpp/r4_lift.cpp -o build/r4_lift`. Output in `cpp/r4_lift.out`.

### experiments/checkB6.jl

Lifted linear system of a fixed order: every missing entry is duplicated, one copy per row, half rows of each sign matrix must be non-increasing, and the copies are tied by equalities. The system is decided exactly by bound propagation, so no LP solver is needed. The script checks three things:
- the uncoupled system is feasible iff (b);
- the coupled one is feasible iff the order is completable;
- an infeasible system always has an infeasible subsystem of one or two rows (a direct conflict).

Run `cd experiments && julia --project=. checkB6.jl > checkB6.out` (about 10 s).

### experiments/checkB7.jl

The four-point condition R4 read on pairs of rows of the sign matrices. For rows x < y and the columns on one outer side, it imposes a window rule (W) and a shared-entry rule (S). The script checks three things:
- the pair count is zero iff R4 holds (complete matrices, n ≤ 7);
- with missing entries, the count relaxes R4-completability;
- a look-ahead on the remaining elements prunes the depth-first search of orders.

Run `cd experiments && julia --project=. checkB7.jl > checkB7.out` (about 2 min).

### experiments/checkQ1.jl

The QAP of qap_sign, the ternary order -1 < 0 < +1 and the sign change count as a relaxation. The transition costs c_s(0,±1) = 1, c_s(+1,-1) = 4s form a pencil of QAPs, τ_s = s‖Dx‖² + (1-s)‖D(x∘x)‖², with s = 1/4 the sign change count and s = 1/2 the ternary order (‖Dx‖₁). The script checks three things:
- the identity τ_s = ‖l(x; √s)‖² on {0,±1}^n (lem:changecomp of sign_diff);
- how close the τ-optimal permutation is to the optimum of the ternary QAP (Held–Karp, exact);
- branch and bound on prefixes: Gilmore–Lawler bound versus a per-column bound.

Run `cd experiments && julia --project=. checkQ1.jl > checkQ1.out` (about 20 s).

### experiments/checkB8.jl

Certifying a prefix for a whole subtree with precedences between remaining elements. For R3, v cannot precede u when a known pair {σ_j, v} would be nested in {σ_i, u} with a larger value; for R4, the (W) and (S) patterns of two placed rows on two remaining columns (and of two remaining rows on the placed columns) give the precedences. A cycle cuts the prefix. The script checks that the searches find the same orders and compares the nodes with the current look-ahead (R3 up to n = 60, R4 up to n = 20).

Run `cd experiments && julia --project=. checkB8.jl > checkB8.out` (about 15 s).

### experiments/checkL1.jl

The sign lifted to a phase (section `sec:lift` of `sign_diff.tex`): σ_N(z) = ζ_N^m on centred sectors, with σ_2 = sgn and σ_6 = the sheet of z over z^6 (Fermat sextic). The script checks:
- the lifted counts are polynomials in (u, ū) through the characters of μ_N, and reduce to ‖l(x;k)‖² for N = 2 (lem:characters);
- Crofton: the total variation of the argument V/π is the mean of the real counts over all projections (lem:crofton);
- the chain 2|W| ≤ V/π ≤ τ_N ≤ ‖Du‖², the last inequality iff N ≤ 6, and the lifted pencil as a Q-subgradient (prop:liftchain, prop:liftpencil);
- with the lifted map Re : C^n → R^n, max_y 2|W(x + iy)| = τ(x) − 2·[τ(x) = n] for x ∈ {±1}^n, n ≤ 10 (thm:winding);
- on the Fermat sextic, the winding of the sheets is the monodromy around 0, 1, ∞, while the count of sheet changes depends on the branch cut.

Run `cd experiments && julia --project=. checkL1.jl > checkL1.out` (about 2 min, standard library only).

### experiments/checkL2.jl

Lifting the order instead of the sign: the elements are placed on a line (Fiedler vector of the Laplacian of the known similarities, missing entries as absent edges) or on the circle (angle in the plane of eigenvectors 2 and 3), then a local repair by adjacent transpositions lowers the number of violations of the nesting criterion (n). An order satisfying (n) certifies completability (one-sided). On shuffled random Robinson matrices with holes, Fiedler + repair certifies 88–100 % of the instances for n = 20–30 (up to 2n holes); the circle is worse on these linear instances, and ties (ultrametrics) degrade both. Output in `checkL2.out`.

Run `cd experiments && julia --project=. checkL2.jl > checkL2.out` (about 2 min, standard library only).

### experiments/checkL3.jl

The flashlight search of `checkB5.jl` started with the lifted order σ0 of `checkL2.jl`: values tried first along d̂_{σ0}, and σ0 as first witness of a cache of orders tested before each call to the PSTree oracle (variants A = checkB5, B = cache only, C = σ0 + cache). Recognition (first leaf): no oracle call as soon as σ0 satisfies (n), time divided by 25–30 for n = 20–30. Full enumeration: almost no gain from σ0 (the cost is in unrealizable prescriptions, which no order certifies); the cache alone saves a third of the calls on ultrametrics. Same least completions in all variants. Output in `checkL3.out`.

Run `cd experiments && julia --project=. checkL3.jl > checkL3.out` (about 1.5 min). Needs the submodule `deps/robinson`.
