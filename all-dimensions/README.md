# Problem 1.7 on the supercritical percolation cluster, in every dimension

[![CI](https://github.com/nitromannitol/Percolation-Rigidity-Questions/actions/workflows/all-dimensions.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Percolation-Rigidity-Questions/actions/workflows/all-dimensions.yml)
[![Comparator audit](https://github.com/nitromannitol/Percolation-Rigidity-Questions/actions/workflows/all-dimensions-comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Percolation-Rigidity-Questions/actions/workflows/all-dimensions-comparator.yml)

A formalization in Lean 4 with Mathlib of the main theorem of this text:

> **AI-generated text, unverified.** *Harmonic functions with small values on a positive fraction of the percolation cluster.*
> Produced with AI agents run by A. Bou-Rabee. Version of 13 December 2026. Not posted.

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this library.

Ahmed Bou-Rabee, William Cooperman and Paul Dario posed the following as Problem 1.7 of [BCD]: *Let `h` be a harmonic
function on `C∞`. Show that if the set of sites in the cluster where `h` is bounded has positive density, then `h` is a
constant.* Here `C∞` is the infinite percolation cluster, and the claim is meant almost surely. **The statement that Problem
1.7 asks to prove is false as printed, in every dimension `d ≥ 2` and for every `p` with `p_c(d) < p < 1`.**

On the full lattice, that is for `p = 1`, such counterexamples were known: Buhovsky, Logunov, Malinnikova and Sodin [BLMS]
give them for a low density in `d = 2` and for any density in `d ≥ 3`.

## Setting

Open each edge of the lattice `ℤᵈ`, `d ≥ 2`, independently with probability `p`. The critical value `p_c(d)` is the infimum of
the `p` for which the origin lies in an infinite cluster with positive probability. For `p_c(d) < p < 1` there is almost surely
exactly one infinite cluster `C∞`. A real function `h` on it is *harmonic* if `Δh(x) = Σ (h(y) − h(x))`, the sum over the open
edges `{x, y}` at `x`, vanishes at every site `x` of the cluster. A set `A` of sites of the cluster has *positive density* if
there is `c' > 0` with `|A ∩ B_N| ≥ c' |B_N|` for all large `N`, where `B_N` is the set of points of `ℤᵈ` within Euclidean
distance `N` of the origin.

## The counterexample

**Theorem.** Let `d ≥ 2`. There are `a > 0` and `c > 0`, depending on `d` only, such that the following holds for every `p` with
`p_c(d) < p < 1`. For almost every configuration there is exactly one infinite cluster `C∞`, and there are a harmonic
`h : C∞ → ℝ` which is not constant and a number `T₀` such that

* `|h(x)| ≤ exp(−c T^(1/8))` for every power of two `T ≥ T₀` and every `x ∈ C∞` with `|x − T e₁|₂ ≤ aT`;
* the set of all sites `x` of these balls, over all powers of two `T ≥ T₀`, has positive density.

Here `|·|₂` is the Euclidean norm and `e₁` is the first coordinate vector. The function `h` and the number `T₀` depend on the
configuration. The range of `p` is not empty: `p_c(d) < 1` for every `d ≥ 2`.

So `h` is bounded on a set of positive density, even tends to zero along it, and is not constant. The function is obtained as
`h = χ − u`, where `χ` is the indicator function of the part of a large ball about the origin that lies in the cluster, and `u`
solves `Δu = Δχ` and is very small on the far balls. At a site of the cluster near the origin `χ = 1` and `u` is at most `1/2`,
so `h` is at least `1/2` there, while it tends to zero on the far balls. Such a `u` exists by a weighted estimate on the cluster,
which comes from a Carleman estimate in `ℝᵈ` by way of the local limit theorem.

## The theorems in Lean

The statements are in [`RigidityAllD/Statements.lean`](RigidityAllD/Statements.lean). The theorem
`problem17Disproof_holds : Problem17Disproof` in [`RigidityAllD/Discharge.lean`](RigidityAllD/Discharge.lean) proves the two
results in the first two rows, for every `d ≥ 2` and every `p_c(d) < p < 1`.

| Result | Lean statement | Theorem |
|---|---|---|
| The counterexample | `SmallOnDenseSet` | `problem17Disproof_holds` |
| Problem 1.7 as printed fails | `¬ PrintedProblem` | `problem17Disproof_holds` |
| Such `p` exist | `criticalProbability d < 1` | `criticalProbability_lt_one`, in [`RigidityAllD/CriticalBelowOne.lean`](RigidityAllD/CriticalBelowOne.lean) |

To read the statements:

- "Bounded on a set of positive density" means that for some `M` the set `{|h| ≤ M}` has positive density.
- `¬ PrintedProblem` alone says that the property does not hold almost surely. `SmallOnDenseSet` says more: almost surely there
  is a counterexample.
- The balls `B_N` are closed Euclidean balls. In [BCD], `B_r` is the open Euclidean ball, while `|x|` is the sum of the absolute
  values of the coordinates. Positive lower density is the same for Euclidean balls, open or closed, and for the balls of `|x|`.
  This remark is not proved in Lean.

## Not covered

- **Sets of high density.** In the proof `a < 1/64`, so the set on which `h` is shown to be small has small density. Whether a
  harmonic function which is bounded on a set of sufficiently high density must be constant is not touched.
- **Exact zeros in `d ≥ 3`.** The function `h` is small on the set; it is not claimed to be zero there.
- **The random scale.** Nothing is claimed about the law of `T₀`, and the statement gives no values for `a` and `c`.

The theorem holds for every `d ≥ 2`. In dimension two this repository has another proof, in
[`RigidityZeroSets/`](../RigidityZeroSets/), with exact zeros: there `h` takes rational values and both `{h = 0}` and
`{h = 1}` have positive density.

## Checking the proofs

Nothing from the literature is assumed. The proof uses two results of Dario and Gu [DG], the quantitative local limit theorem
for the random walk on the cluster (Theorem 1, estimate (1.7)) and the concentration of the density of the cluster in cubes
(Proposition A.1), and the existence and uniqueness of the infinite cluster. Theorem 1 is needed for conductances 0 and 1
only. That case, Proposition A.1, and the existence and uniqueness of the infinite cluster are proved in
[Sandpile-Percolation-Ball](https://github.com/nitromannitol/Sandpile-Percolation-Ball), which Lake fetches at commit
`063c8c425cbda2ab2111b9f65f1a48d15362c72f`. This library contains no `sorry`, and its theorems use only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

[`RigidityAllDAudit/`](RigidityAllDAudit/) states `problem17Disproof_holds` and `criticalProbability_lt_one` again with nothing
but Mathlib, for [leanprover/comparator](https://github.com/leanprover/comparator). To check what these two theorems say, it is
enough to read `Vocabulary.lean` and `Challenge.lean` there.

## Building

Lean `v4.35.0-rc2`, Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`.

```bash
cd all-dimensions                           # this folder is a Lake project of its own
lake exe cache get                             # prebuilt Mathlib
lake build                                     # the library, with the modules of the other library that it uses
python3 -I scripts/forbidden.py RigidityAllD   # no sorry, axiom, native_decide or unsafe
python3 -I scripts/check_axioms.py             # the theorems use only the three standard axioms
```

## How this was made

The proof follows the text named at the top.
The Lean code of this library was written with AI assistance, using models from Anthropic (Claude).
No person has yet checked the proof or compared the Lean statements with the printed problem.

## References

- [BCD] Ahmed Bou-Rabee, William Cooperman and Paul Dario, *Rigidity of harmonic functions on the supercritical
  percolation cluster*, Transactions of the American Mathematical Society 378(6) (2025), 3823–3896,
  [arXiv:2303.04736](https://arxiv.org/abs/2303.04736), [doi:10.1090/tran/9264](https://doi.org/10.1090/tran/9264).
- [BLMS] Lev Buhovsky, Alexander Logunov, Eugenia Malinnikova and Mikhail Sodin, *A discrete harmonic function bounded on a
  large portion of ℤ² is constant*, Duke Mathematical Journal 171(6) (2022), 1349–1378,
  [arXiv:1712.07902](https://arxiv.org/abs/1712.07902),
  [doi:10.1215/00127094-2021-0037](https://doi.org/10.1215/00127094-2021-0037).
- [DG] Paul Dario and Chenlin Gu, *Quantitative homogenization of the parabolic and elliptic Green's functions on
  percolation clusters*, Annals of Probability 49(2) (2021), 556–636,
  [arXiv:1909.10439](https://arxiv.org/abs/1909.10439), [doi:10.1214/20-AOP1456](https://doi.org/10.1214/20-AOP1456).

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
