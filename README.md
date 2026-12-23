# Problems 1.5 and 1.6 on the supercritical percolation cluster

[![CI](https://github.com/nitromannitol/Percolation-Rigidity-Questions/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Percolation-Rigidity-Questions/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/Percolation-Rigidity-Questions/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Percolation-Rigidity-Questions/actions/workflows/comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee.

**The setting.** Open each edge of the lattice `ℤ^d` independently with probability `p`, where `d ≥ 3` and `p_c(d) < p < 1`.
Almost surely there is exactly one infinite cluster `C∞`. For `u : C∞ → ℝ` the Laplacian is `Δu(x) = Σ_y (u(y) − u(x))`,
the sum over the neighbours `y` of `x` along open edges. A function `u` is *harmonic* at `x` if `Δu(x) = 0`. Below `|x|` is
the Euclidean norm, and `o(·)` and `O(·)` refer to `|x| → ∞` in `C∞`.

**The questions.** Ahmed Bou-Rabee, William Cooperman and Paul Dario [BCD] proved rigidity theorems for harmonic functions
on `C∞`. Their Problems 1.5 and 1.6 ask for two such statements in dimensions `d > 2`. **As printed, both are false.
Corrected forms of both are true**, and both facts are proved here.

## Problem 1.5: rapidly decaying solutions

[BCD] proved the following for `d = 2` (their Theorem 1.3). Almost surely, let `f` be integer valued with finite support and
let `−Δu = f`. If `u = o(1/|x|)`, then `u` has finite support. Problem 1.5 reads: *Prove Theorem 1.3 in dimensions `d > 2`.*

**Theorem (the printed form is false).** Let `d ≥ 3` and `p_c(d) < p < 1`. Almost surely there are `f : ℤ^d → ℤ` with finite
support and `u : C∞ → ℝ` with `−Δu = f` on `C∞` and `u = o(1/|x|)`, such that `u` has infinite support.

The mechanism: put charges `+1` and `−1` at the two ends of a suitable edge. The solution which tends to zero is
`O(|x|^(1−d))`, and its support is infinite.

**Theorem (corrected form).** Let `d ≥ 3` and `p_c(d) < p < 1`. Almost surely, for every `f : ℤ^d → ℤ` with finite support and
every `u : C∞ → ℝ` with `−Δu = f` on `C∞` and `u = o(|x|^(1−d))`, `u` has finite support.

For `d = 2` this rate is the rate `o(1/|x|)` of [BCD].

**Theorem (the rate is sharp).** Let `d ≥ 3` and `p_c(d) < p < 1`. Almost surely there are `f : ℤ^d → ℤ` with finite support
and `u : C∞ → ℝ` with `−Δu = f` on `C∞` and `u = O(|x|^(1−d))`, such that `u` has infinite support.

## Problem 1.6: large sets of zero gradient

Problem 1.6 reads: *Consider the cluster in dimensions `d > 2` and let `u : C∞ → ℝ` be a function which is harmonic outside of
a finite set and which decays to zero at infinity, `lim_{|x|→∞} u(x) = 0`. Show that if the set of edges `e` such that
`∇u(e) = 0` has positive density, then `u` must vanish outside of a finite set.*

**Definitions.** An *edge* is an open edge `e = (x, x + e_i)` of `C∞`, and `∇u(e)` is the difference of `u` across it. For a
set `S` of edges let `N_S(R)` be the number of edges in `S` with `|x| < R`. The set `S` has *positive lower density* if
`liminf R^(−d) N_S(R) > 0`, and *positive upper density* if `limsup R^(−d) N_S(R) > 0`. The paper defines positive density
for sets of sites; for edges we ask for positive lower density in this sense.

**Theorem (the printed form is false).** Let `d ≥ 3` and `p_c(d) < p < 1`. Almost surely there is `u : C∞ → ℝ` such that
`Δu = 0` outside a finite set, `u → 0` at infinity, the edges with `∇u(e) = 0` have positive lower density, and `u` has
infinite support.

The mechanism: let `u` solve `−Δu = f` for `f` a single unit charge and tend to zero. The cluster has dead ends, sites with only
one open edge, with positive density. A function harmonic at a dead end has zero gradient on that edge.

The remedy is to leave out the edges whose gradient vanishes for a local reason. Call an edge `e` **forced** if there is a
finite set `K ⊂ C∞` containing both ends of `e` such that every `g : C∞ → ℝ` with `Δg = 0` on `K` has `∇g(e) = 0`.

**Theorem (corrected form).** Let `d ≥ 3` and `p_c(d) < p < 1`. Almost surely, for every `u : C∞ → ℝ` such that `Δu = 0`
outside a finite set and `u → 0` at infinity: if the edges which are not forced and have `∇u(e) = 0` have positive upper
density, then `u` has finite support.

For these edges upper density is all that is needed, which is weaker than the lower density in the problem.

## Further results

A **corrected plane** of slope `s ∈ ℝ^d` is a function `l` with `Δl = 0` on all of `C∞` and `l(x) = s·x + o(|x|)`. **Harmonic
coordinates** are corrected planes `Φ_1, …, Φ_d` of the slopes `e_1, …, e_d`. For `f : C∞ → ℝ` with finite support, the
**potential** of `f` is the solution of `−Δu = f` which tends to zero at infinity. Let `A_k` be the space of functions `q` with
`Δq = 0` on `C∞` whose root mean square over the ball of radius `R` is `o(R^(k+1))`.

**Theorem (forced edges).** Let `d ≥ 3` and `p_c(d) < p < 1`. Almost surely, harmonic coordinates exist, and for any choice
of them and every edge `e`: `e` is forced if and only if `∇Φ_i(e) = 0` for every `i`.

**Theorem (a criterion for finite support).** Let `d ≥ 3` and `p_c(d) < p < 1`. Almost surely, for every finite `D ⊂ C∞` and
every `f : C∞ → ℝ` vanishing outside `D`: if `Σ f q = 0` for every `q ∈ A_{|D|+1}`, then the potential of `f` exists and has
finite support.

**Theorem (sensitivity).** Let `d ≥ 3` and `p_c(d) < p < 1`. Almost surely, for every `f : C∞ → ℝ` with finite support and
`Σ f = 0`: the potential `u` of `f` exists, and if `u` has infinite support, then for every slope `s ≠ 0` and every corrected
plane `l` of slope `s` (there is one), the edges with `∇u(e) ≠ 0` and `∇l(e) ≠ 0` have positive lower density.

## The theorems in Lean

The statements are in [`RapidDecay/Statements.lean`](RapidDecay/Statements.lean). One theorem,
`rapidDecayResult_holds : RapidDecayResult` in [`RapidDecay/Final.lean`](RapidDecay/Final.lean), proves all of them for every
`d ≥ 3` and `p_c(d) < p < 1`.

| Result | Lean statement |
|---|---|
| Problem 1.5 as printed is false | `PrintedFastDecayProblemFalse` |
| Problem 1.5, corrected form | `FastDecayFiniteSupport` |
| The rate cannot be weakened | `RateIsSharp` |
| Problem 1.6 as printed is false | `PrintedLevelSetProblemFalse` |
| Problem 1.6, corrected form, and the description of forced edges | `LevelSets` |
| A criterion for finite support | `OrthogonalFiniteSupport` |
| Sensitivity | `Sensitivity` |

To read the statements:

- "Almost surely" is written as: there is exactly one infinite open cluster, and the claim holds on it.
- `o` and `O` are written out with their quantifiers.
- The two densities are written with a constant `c > 0` in place of `liminf` and `limsup`.
- The comments in the Lean files number the four theorems 1.1 to 1.4. These are not the theorem numbers of [BCD].

[`FINAL-STATEMENT.md`](FINAL-STATEMENT.md) lists every definition that the closing statement uses.

## Not covered

Problem 1.7 of [BCD] (unique continuation), including its planar case, and Problem 1.4 (integer valued harmonic functions of
any growth) are not treated here.

## Checking the proofs

Nothing from the literature is assumed. The theorems of Armstrong and Dario [AD] and of Dario and Gu [DG] which are used are
proved in Lean libraries that Lake fetches; [`CONTRIBUTING.md`](CONTRIBUTING.md) lists them. The proofs contain no `sorry`
and use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

[`RapidDecayAudit/`](RapidDecayAudit/) states the closing theorem again with nothing but Mathlib, for
[leanprover/comparator](https://github.com/leanprover/comparator). To check what is claimed, it is enough to read the two
files in `Vocabulary/` and `Challenge.lean` there.

## Building

Lean `v4.32.0`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`.

```bash
lake exe cache get                          # prebuilt Mathlib
lake build                                  # the library, with the modules of the other libraries that it uses
python3 -I scripts/forbidden.py RapidDecay  # no sorry, axiom, native_decide or unsafe
python3 -I scripts/check_axioms.py          # every theorem uses only the three standard axioms
```

## How this was made

The proof follows a manuscript that was generated by AI models and is not posted. One argument, the expansion of the Green
kernel at infinity, is not in that manuscript. The Lean code of this library was written with AI assistance, using models
from Anthropic (Claude). `RapidDecay/RectangleErgodic.lean` is ported from Lattice-Probability at commit `22677ece`, whose
README names its own models. No person has yet compared the Lean statements with the printed problems.

## References

- [BCD] Ahmed Bou-Rabee, William Cooperman and Paul Dario, *Rigidity of harmonic functions on the supercritical
  percolation cluster*, Transactions of the American Mathematical Society 378(6) (2025), 3823–3896,
  [arXiv:2303.04736](https://arxiv.org/abs/2303.04736), [doi:10.1090/tran/9264](https://doi.org/10.1090/tran/9264).
- [AD] Scott Armstrong and Paul Dario, *Elliptic regularity and quantitative homogenization on percolation clusters*,
  Communications on Pure and Applied Mathematics 71(9) (2018), 1717–1849,
  [arXiv:1609.09431](https://arxiv.org/abs/1609.09431), [doi:10.1002/cpa.21726](https://doi.org/10.1002/cpa.21726).
- [DG] Paul Dario and Chenlin Gu, *Quantitative homogenization of the parabolic and elliptic Green's functions on
  percolation clusters*, Annals of Probability 49(2) (2021), 556–636.

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
