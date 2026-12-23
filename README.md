# Problems 1.5 and 1.6 on the supercritical percolation cluster

[![CI](https://github.com/nitromannitol/Percolation-Rigidity-Questions/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Percolation-Rigidity-Questions/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/Percolation-Rigidity-Questions/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Percolation-Rigidity-Questions/actions/workflows/comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee.

Open each edge of the lattice `ℤᵈ` independently with probability `p`, where `d ≥ 3` and `p_c(d) < p < 1`. Almost surely
there is exactly one infinite cluster. Its Laplacian is `Δu(x) = Σ (u(y) − u(x))`, the sum over the open edges at `x`. A
*source* `f` is a function on the cluster with finite support, and its *potential* is the solution `u` of `−Δu = f` which
tends to zero at infinity.

**Theorem.** Almost surely the following hold on the cluster.

1. Let `f` take integer values. If a solution of `−Δu = f` satisfies `R^(d−1) |u(x)| → 0` for `R/2 ≤ |x| < R`, then `u` has
   finite support.
2. Let `f` be supported on `n` sites. If `Σ f q = 0` for every harmonic function `q` of growth order at most `n + 1`, then
   the potential of `f` has finite support.
3. Let `Σ f = 0` and let the potential `u` of `f` have infinite support. Then for every slope `s ≠ 0`, the edges on which
   both `u` and the corrected plane of slope `s` have nonzero gradient have positive lower density.
4. The harmonic coordinates are the corrected planes of the `d` unit slopes.
   - All of them have zero gradient on an edge exactly when some finite set `K` of sites, containing both ends, forces it:
     every function which is harmonic at the sites of `K` has zero gradient on that edge.
   - Let `u` be harmonic outside a finite set, tend to zero, and have zero gradient on a set of positive upper density
     among the other edges. Then `u` has finite support.

## What is proved

The statements are in [`RapidDecay/Statements.lean`](RapidDecay/Statements.lean), and the closing theorem is
`rapidDecayResult_holds : RapidDecayResult` in [`RapidDecay/Final.lean`](RapidDecay/Final.lean). Its only hypotheses are
`d ≥ 3` and `p_c(d) < p < 1`; nothing from the literature is assumed. It uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`. [`FINAL-STATEMENT.md`](FINAL-STATEMENT.md) lists every definition that the statement
uses.

| Statement | Content | Number in the comments of the Lean files |
|---|---|---|
| `FastDecayFiniteSupport` | part 1 | Theorem 1.1 |
| `OrthogonalFiniteSupport` | part 2 | Theorem 1.2 |
| `Sensitivity` | part 3 | Theorem 1.3 |
| `LevelSets` | part 4 | Theorem 1.4 |
| `RateIsSharp` | part 1 fails with `O` in place of `o` | |
| `PrintedFastDecayProblemFalse` | Problem 1.5 as printed is false | |
| `PrintedLevelSetProblemFalse` | Problem 1.6 as printed is false | |

The numbers 1.1 to 1.4 in the last column belong to this project; they are not the theorem numbers of the paper below.

## Problems 1.5 and 1.6

The problems are those of the paper of Bou-Rabee, Cooperman and Dario [BCD].

| Problem | As printed | Corrected |
|---|---|---|
| 1.5 | no: `PrintedFastDecayProblemFalse` | yes: `FastDecayFiniteSupport`, and the rate is sharp by `RateIsSharp` |
| 1.6 | no: `PrintedLevelSetProblemFalse` | yes: `LevelSets` |

- Problem 1.5 asks for the planar theorem of [BCD] on rapidly decaying solutions in dimensions `d > 2` with the same rate
  `o(1/|x|)`; the corrected rate is `o(|x|^(1−d))`.
- Problem 1.6 asks about all edges; the corrected form leaves out the edges on which every harmonic function has zero
  gradient because a finite piece of the cluster forces it.

**Not claimed.** Problem 1.7 of [BCD] (unique continuation), including its planar case, and Problem 1.4 (integer-valued
harmonic functions of any growth) are not treated.

## The libraries

The proof rests on three Lean libraries, which Lake fetches from GitHub.

| Library | Commit |
|---|---|
| [Percolation-Rigidity](https://github.com/nitromannitol/Percolation-Rigidity), a formalization of [BCD] | `bd2cb8821ce8e6b94c7efba1405c3bbc90e1822b` |
| [Percolation-Cluster-Homogenization](https://github.com/nitromannitol/Percolation-Cluster-Homogenization), a formalization of [AD] | `8ca9642993d5c973521dd67bd441cf3bbee00f1f` |
| [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability), percolation and probability on lattices | `7512f4fbbc3e3d3ecf3e1af8a450ca7f4f082069` |

They prove the theorems from the literature that are used here, among them those of Armstrong and Dario [AD] on
large-scale regularity on the cluster and those of Dario and Gu [DG] on the Green function and the corrector.

Percolation-Rigidity asks for an older commit of Percolation-Cluster-Homogenization. This project uses the commit above
for both. The modules of Percolation-Rigidity which are needed here build against it; the whole of Percolation-Rigidity
has not been built against it.

`RapidDecay/RectangleErgodic.lean` is a port of two files of a newer version of Lattice-Probability (commit `22677ece`).

## Checking the proofs

```bash
lake exe cache get                          # prebuilt Mathlib
lake build                                  # the library, with the modules of the three libraries that it uses
python3 -I scripts/forbidden.py RapidDecay  # no sorry, axiom, native_decide or unsafe
python3 -I scripts/check_axioms.py          # every theorem uses only the three standard axioms
```

[`RapidDecayAudit/`](RapidDecayAudit/) states the closing theorem again with nothing but Mathlib, for
[leanprover/comparator](https://github.com/leanprover/comparator). To check what is claimed, it is enough to read
the two files in `Vocabulary/` and `Challenge.lean` there.

Versions: Lean `v4.32.0`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`, and the three commits above.

## How this was made

The proof follows a manuscript that was generated by AI models and is not posted. One argument, the expansion of the
Green kernel at infinity, is not in that manuscript.
The Lean code of this library was written with AI assistance, using models from Anthropic (Claude).
`RapidDecay/RectangleErgodic.lean` is ported from Lattice-Probability at commit `22677ece`, whose README names its own
models.
No person has yet compared the Lean statements with the printed problems.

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
