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
