# Problems 1.4 to 1.7 on the supercritical percolation cluster

[![CI](https://github.com/nitromannitol/Percolation-Rigidity-Questions/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Percolation-Rigidity-Questions/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/Percolation-Rigidity-Questions/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Percolation-Rigidity-Questions/actions/workflows/comparator.yml)
[![CI, all dimensions](https://github.com/nitromannitol/Percolation-Rigidity-Questions/actions/workflows/all-dimensions.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Percolation-Rigidity-Questions/actions/workflows/all-dimensions.yml)
[![Comparator audit, all dimensions](https://github.com/nitromannitol/Percolation-Rigidity-Questions/actions/workflows/all-dimensions-comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Percolation-Rigidity-Questions/actions/workflows/all-dimensions-comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee.

Ahmed Bou-Rabee, William Cooperman and Paul Dario [BCD] proved rigidity theorems for harmonic functions on the infinite
cluster of supercritical percolation, and posed Problems 1.4 to 1.7 about what remains. This repository answers all four.

## Setting

Open each edge of the lattice `ℤᵈ`, `d ≥ 2`, independently with probability `p`. The critical value `p_c(d)` is the infimum of
the `p` for which the origin lies in an infinite cluster with positive probability, and `p_c(d) < 1`. Throughout, `p_c(d) < p < 1`,
and then almost surely there is exactly one infinite cluster `C∞`. For `u : C∞ → ℝ` the Laplacian is
`Δu(x) = Σ_y (u(y) − u(x))`, the sum over the neighbours `y` of `x` along open edges, and `u` is *harmonic* at `x` if
`Δu(x) = 0`. "Almost surely" refers to the percolation configuration. `|x|` is the Euclidean norm, and `o(·)` and `O(·)` refer
to `|x| → ∞` in `C∞`.

## The answers

| Problem | What it asks to show | As printed | What is proved |
|---|---|---|---|
| 1.4 | an integer-valued harmonic function of any growth is constant | true | it holds for every `d ≥ 2`, and the torsion groups at a fixed radius diverge |
| 1.5 | a rapid-decay rigidity theorem of dimension two holds for `d > 2` | false | it is true with the rate `o(\|x\|^(1−d))`, and this rate is sharp |
| 1.6 | a solution whose gradient vanishes on many edges has finite support | false | it is true if the forced edges are not counted |
| 1.7 | a harmonic function bounded on a set of positive density is constant | false in every `d ≥ 2` | counterexamples for every `d ≥ 2`; in `d = 2` one with the two values `0` and `1` on large sets |

## Problem 1.4: integer-valued harmonic functions of any growth

[BCD] proved that an integer-valued harmonic function on `C∞` of at most linear growth is constant (their Theorem 1.2).
Problem 1.4 reads: *Show that there are no non-constant integer-valued harmonic functions on the cluster (of any growth).*

**This is true.**

> **AI-generated text, unverified.** [*Integer-Valued Harmonic Functions on Supercritical Percolation Clusters Are
> Constant*](paper/integer-rigidity.pdf). Produced with AI agents run by A. Bou-Rabee. Version of 24 December 2026
> ([check by an AI model](paper/integer-rigidity-check.md)).

AI models wrote the text, and no person has verified its proofs. Of this text the main theorem is in Lean.

**Definitions.** `Q_R = {x ∈ ℤᵈ : |x|_∞ ≤ R}`, and its interior is `{x : |x|_∞ < R}`. For `1 ≤ r < R` let `V_r(R)` be the
set of restrictions to `Q_r ∩ C∞` of the functions `Q_R ∩ C∞ → ℤ` which are harmonic at every site of the cluster in the
interior of `Q_R`. Let `T(Q_r, Q_R)` be the torsion subgroup of the group `ℤ^(Q_r ∩ C∞) / V_r(R)`. *Harmonic coordinates*
`Φ_1, …, Φ_d` are harmonic functions on `C∞` with `Φ_i(x) = x_i + o(|x|)`.

**Theorem.** Let `d ≥ 2` and `p_c(d) < p < 1`. Almost surely:

1. every `u : C∞ → ℤ` with `Δu = 0` on `C∞` is constant;
2. harmonic coordinates exist, and for any choice of them and every large `r` the cube `Q_r` contains an open edge of `C∞`
   along which some `Φ_i` is not constant;
3. for any choice of them and every `r ≥ 1` such that `Q_r` contains such an edge, `|T(Q_r, Q_R)| → ∞` as `R → ∞`.

The reason: at every large scale `K` there are many translates of a cube in which a very large number `M_K` divides the
difference of every integer harmonic function across a marked edge. This comes from small networks, built from continued
fractions with partial quotients at most 5, which act on the rest of the cluster like a single path but force chosen primes
to divide that difference. Cramer's rule in a finite cube carries the divisibility to any fixed edge of the cluster, losing
only a factor which is far smaller than `M_K`.

## Problem 1.5: rapidly decaying solutions

[BCD] proved the following for `d = 2` (their Theorem 1.3). Almost surely, let `f` be integer valued with finite support and
let `−Δu = f`. If `u = o(1/|x|)`, then `u` has finite support. Problem 1.5 reads: *Prove Theorem 1.3 in dimensions `d > 2`.*

**As printed this is false.**

**Theorem (the printed form is false).** Let `d ≥ 3` and `p_c(d) < p < 1`. Almost surely there are `f : ℤᵈ → ℤ` with finite
support and `u : C∞ → ℝ` with `−Δu = f` on `C∞` and `u = o(1/|x|)`, such that `u` has infinite support.

The reason: put charges `+1` and `−1` at the two ends of a suitable edge. The solution which tends to zero is `O(|x|^(1−d))`,
and its support is infinite.

**Theorem (corrected form).** Let `d ≥ 3` and `p_c(d) < p < 1`. Almost surely, for every `f : ℤᵈ → ℤ` with finite support and
every `u : C∞ → ℝ` with `−Δu = f` on `C∞` and `u = o(|x|^(1−d))`, `u` has finite support.

For `d = 2` this rate is the rate `o(1/|x|)` of [BCD].

**Theorem (the rate is sharp).** Let `d ≥ 3` and `p_c(d) < p < 1`. Almost surely there are `f : ℤᵈ → ℤ` with finite support
and `u : C∞ → ℝ` with `−Δu = f` on `C∞` and `u = O(|x|^(1−d))`, such that `u` has infinite support.

## Problem 1.6: large sets of zero gradient

The question reads: *Consider the cluster in dimensions `d > 2` and let `u : C∞ → ℝ` be a function which is harmonic outside
of a finite set and which decays to zero at infinity, `lim_{|x|→∞} u(x) = 0`. Show that if the set of edges `e` such that
`∇u(e) = 0` has positive density, then `u` must vanish outside of a finite set.*

**As printed this is false.**

**Definitions.** An *edge* is an open edge `e = (x, x + e_i)` of `C∞`, and `∇u(e)` is the difference of `u` across it. For a
set `S` of edges let `N_S(R)` be the number of edges in `S` with `|x| < R`. The set `S` has *positive lower density* if
`liminf R^(−d) N_S(R) > 0`, and *positive upper density* if `limsup R^(−d) N_S(R) > 0`. The paper defines positive density
for sets of sites; for edges we ask for positive lower density in this sense.

**Theorem (the printed form is false).** Let `d ≥ 3` and `p_c(d) < p < 1`. Almost surely there is `u : C∞ → ℝ` such that
`Δu = 0` outside a finite set, `u → 0` at infinity, the edges with `∇u(e) = 0` have positive lower density, and `u` has
infinite support.

The reason: let `u` solve `−Δu = f` for `f` a single unit charge and tend to zero. The cluster has dead ends, sites with only
one open edge, with positive density. A function harmonic at a dead end has zero gradient on that edge.

The remedy is to leave out the edges whose gradient vanishes for a local reason. Call an edge `e` **forced** if there is a
finite set `K ⊂ C∞` containing both ends of `e` such that every `g : C∞ → ℝ` with `Δg = 0` on `K` has `∇g(e) = 0`.

**Theorem (corrected form).** Let `d ≥ 3` and `p_c(d) < p < 1`. Almost surely, for every `u : C∞ → ℝ` such that `Δu = 0`
outside a finite set and `u → 0` at infinity: if the edges which are not forced and have `∇u(e) = 0` have positive upper
density, then `u` has finite support.

For these edges upper density is all that is needed, which is weaker than the lower density in the problem.

### Further results for Problems 1.5 and 1.6

A corrected plane of slope `s ∈ ℝᵈ` is a function `l` with `Δl = 0` on all of `C∞` and `l(x) = s·x + o(|x|)`. *Harmonic
coordinates* are corrected planes `Φ_1, …, Φ_d` of the slopes `e_1, …, e_d`. For `f : C∞ → ℝ` with finite support, the
*potential* of `f` is the solution of `−Δu = f` which tends to zero at infinity. Let `A_k` be the space of functions `q` with
`Δq = 0` on `C∞` whose root mean square over the ball of radius `R` is `o(R^(k+1))`.

**Theorem (forced edges).** Let `d ≥ 3` and `p_c(d) < p < 1`. Almost surely, harmonic coordinates exist, and for any choice
of them and every edge `e`: `e` is forced if and only if `∇Φ_i(e) = 0` for every `i`.

**Theorem (a criterion for finite support).** Let `d ≥ 3` and `p_c(d) < p < 1`. Almost surely, for every finite `D ⊂ C∞` and
every `f : C∞ → ℝ` vanishing outside `D`: if `Σ f q = 0` for every `q ∈ A_{|D|+1}`, then the potential of `f` exists and has
finite support.

**Theorem (sensitivity).** Let `d ≥ 3` and `p_c(d) < p < 1`. Almost surely, for every `f : C∞ → ℝ` with finite support and
`Σ f = 0`: the potential `u` of `f` exists, and if `u` has infinite support, then for every slope `s ≠ 0` and every corrected
plane `l` of slope `s` (there is one), the edges with `∇u(e) ≠ 0` and `∇l(e) ≠ 0` have positive lower density.

## Problem 1.7: harmonic functions bounded on a large set

The question reads: *Let `h` be a harmonic function on `C∞`. Show that if the set of sites in the cluster where `h` is bounded
has positive density, then `h` is a constant.* A set `A` of sites of the cluster has *positive density* if there is `c > 0`
with `|A ∩ B_N| ≥ c |B_N|` for all large `N`, where `B_N` is the set of points of `ℤᵈ` within distance `N` of the origin.

**The statement that Problem 1.7 asks to prove is false as printed, in every dimension `d ≥ 2`, for every `p` with
`p_c(d) < p < 1`.**

On the full lattice, that is for `p = 1`, such counterexamples were known: Buhovsky, Logunov, Malinnikova and Sodin [BLMS]
give them for a low density in `d = 2` and for any density in `d ≥ 3`.

### Every dimension

> **AI-generated text, unverified.** [*Harmonic functions with small values on a positive fraction of the percolation
> cluster*](paper/small-values.pdf). Produced with AI agents run by A. Bou-Rabee. Version of 13 December 2026
> ([check by an AI model](paper/small-values-check.md)).

AI models wrote the text, and no person has verified its proofs. Of this text the main theorem is in Lean.

**Theorem.** Let `d ≥ 2`. There are `a > 0` and `c > 0`, depending on `d` only, such that the following holds for every `p` with
`p_c(d) < p < 1`. For almost every configuration there are a harmonic `h : C∞ → ℝ` which is not constant and a number `T₀`
such that

* `|h(x)| ≤ exp(−c T^(1/8))` for every power of two `T ≥ T₀` and every `x ∈ C∞` with `|x − T e_1| ≤ aT`;
* the set of all sites `x` of these balls, over all powers of two `T ≥ T₀`, has positive density.

So `h` is bounded on a set of positive density, even tends to zero along it, and is not constant.

The reason: take `h = χ − u`, where `χ` is the indicator function of the part of a large ball about the origin that lies in the
cluster, and `u` solves `Δu = Δχ` and is very small on the far balls. At a site of the cluster near the origin `χ = 1` and `|u|`
is at most `1/2`, so `h` is at least `1/2` there, while it tends to zero on the far balls. Such a `u` exists by a weighted estimate on
the cluster, which comes from a Carleman estimate in `ℝᵈ` by way of the local limit theorem.

### Dimension two: exact values

In the plane a second proof gives more.

**Theorem.** Let `d = 2` and `p_c(2) < p < 1`. Almost surely there is a harmonic `h : C∞ → ℚ` which is not constant, such that
both `{h = 0}` and `{h = 1}` have positive density.

The reason is that the values of a harmonic function can be chosen freely on a sequence of separated squares, far out and
large. Choosing `0` and `1` alternately gives both sets positive density.

For `a > 0` let `I_j = {x ∈ ℤ² : |x − (2^j, 0)|_∞ ≤ ⌊a 2^j⌋}`, the square of radius `⌊a 2^j⌋` about `(2^j, 0)`, and let `j₀`
be the least `j` with `⌊a 2^j⌋ ≥ 2`.

**Theorem (the values that can be prescribed).** Let `p_c(2) < p < 1`. There is `a ∈ (0, 1/32)`, depending only on `p`, such
that for almost every configuration there is `J ≥ j₀` with the following property. For every real sequence `(c_j)` there is a
harmonic `h : C∞ → ℝ` such that

* `h = 0` on `C∞ ∩ I_j` for every `j₀ ≤ j < J`,
* `h = c_j` on `C∞ ∩ I_j` for every `j ≥ J`,
* if `c_j` is rational for every `j ≥ J`, then `h` takes only rational values.

**Theorem (a limit to the counterexample).** Let `p_c(2) < p < 1`. There is `c > 0`, depending only on `p`, such that almost
surely, for every harmonic `h : C∞ → ℝ` which is not identically zero, `|{h ≠ 0} ∩ B_N| ≥ c |B_N|` for all large `N`.

## The theorems in Lean

| Problem | Library | Closing theorem | Every definition it uses |
|---|---|---|---|
| 1.4 | [`IntegerRigidity`](IntegerRigidity/Statements.lean) | `integerRigidity` in [`IntegerRigidity/Theorem.lean`](IntegerRigidity/Theorem.lean) | [`statements/Problem-1.4.md`](statements/Problem-1.4.md) |
| 1.5, 1.6 | [`RapidDecay`](RapidDecay/Statements.lean) | `rapidDecayResult_holds` in [`RapidDecay/Final.lean`](RapidDecay/Final.lean) | [`statements/Problems-1.5-1.6.md`](statements/Problems-1.5-1.6.md) |
| 1.7, `d = 2` | [`RigidityZeroSets`](RigidityZeroSets/Statements.lean) | `planarProblem17Result_holds` in [`RigidityZeroSets/Final.lean`](RigidityZeroSets/Final.lean) | [`statements/Problem-1.7-plane.md`](statements/Problem-1.7-plane.md) |
| 1.7, all `d` | [`RigidityAllD`](all-dimensions/RigidityAllD/Statements.lean) | `problem17Disproof_holds` in [`all-dimensions/RigidityAllD/Discharge.lean`](all-dimensions/RigidityAllD/Discharge.lean) | [`Vocabulary.lean`](all-dimensions/RigidityAllDAudit/Vocabulary.lean) |

| Result | Lean statement |
|---|---|
| Problem 1.4, with the divergence of the torsion groups | `IntegerRigidityTheorem` |
| Problem 1.5 as printed is false | `PrintedFastDecayProblemFalse` |
| Problem 1.5, corrected form | `FastDecayFiniteSupport` |
| The rate cannot be weakened | `RateIsSharp` |
| Problem 1.6 as printed is false | `PrintedLevelSetProblemFalse` |
| Problem 1.6, corrected form, and the description of forced edges | `LevelSets` |
| A criterion for finite support | `OrthogonalFiniteSupport` |
| Sensitivity | `Sensitivity` |
| Problem 1.7, the counterexample in every dimension | `SmallOnDenseSet`, `¬ PrintedProblem` |
| Problem 1.7, the two values in the plane | `TwoLevelSets`, `¬ PrintedProblemPlanar` |
| The values that can be prescribed | `Interpolation` |
| A limit to the counterexample | `NonzeroDensity` |
| Such `p` exist: `p_c(d) < 1` for every `d ≥ 2` | `criticalProbability_lt_one`, in [`all-dimensions/RigidityAllD/CriticalBelowOne.lean`](all-dimensions/RigidityAllD/CriticalBelowOne.lean) |

To read the statements:

- "Almost surely" is written as: there is exactly one infinite open cluster, and the claim holds on it.
- In Problem 1.4, `|T(Q_r, Q_R)|` is the number of torsion elements of `ℤ^(Q_r ∩ C∞) / V_r(R)`.
- `o` and `O` are written out with their quantifiers, and densities with a constant `c > 0` in place of `liminf` and `limsup`.
- In Lean a corrected plane is also asked to lie in the space of harmonic functions of growth at most linear.
- "Bounded on a set of positive density" means that for some `M` the set `{|h| ≤ M}` has positive density. The density is
  measured against all of `B_N`.
- `¬ PrintedProblem` and `¬ PrintedProblemPlanar` alone say that the property does not hold almost surely. `SmallOnDenseSet`
  and `TwoLevelSets` say more: almost surely there is a counterexample.
- In Problem 1.7 the balls `B_N` are Euclidean, as in [BCD]. Lean takes closed balls where [BCD] takes open ones, which does
  not change whether a set has positive lower density; this remark is not proved in Lean.
- Theorem and lemma numbers in the comments of the Lean files are not the theorem numbers of [BCD].

## Not covered

- **Bounded on a set of high density.** The sets in the counterexamples to Problem 1.7 are not claimed to have density near
  one. Apart from the limit for zero sets in the plane, nothing is claimed about whether a harmonic function which is bounded
  on a set of sufficiently high density must be constant.
- **Exact zeros in `d ≥ 3`.** There the function is small on the set; it is not claimed to be zero.
- **The random scale.** For Problem 1.7 in every dimension nothing is claimed about the law of `T₀`, and there are no values
  for `a` and `c`.

## Checking the proofs

Nothing from the literature is assumed. The theorems of Armstrong and Dario [AD] and
of Dario and Gu [DG] which are used are proved in Lean libraries that Lake fetches at fixed commits;
[`CONTRIBUTING.md`](CONTRIBUTING.md) lists them. The proofs contain no `sorry` and use only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

Problem 1.7 in every dimension uses two results of [DG]: the local limit theorem (Theorem 1), needed for conductances `0`
and `1` only, and the concentration of the density of the cluster in cubes (Proposition A.1). That case of Theorem 1,
Proposition A.1, and the existence and uniqueness of the infinite cluster are proved in
[Sandpile-Percolation-Ball](https://github.com/nitromannitol/Sandpile-Percolation-Ball), which Lake fetches at commit
`063c8c425cbda2ab2111b9f65f1a48d15362c72f`.

The folders [`RapidDecayAudit/`](RapidDecayAudit/),
[`IntegerRigidityAudit/`](IntegerRigidityAudit/),
[`RigidityZeroSetsAudit/`](RigidityZeroSetsAudit/) and [`all-dimensions/RigidityAllDAudit/`](all-dimensions/RigidityAllDAudit/)
state the closing theorems again with nothing but Mathlib, for
[leanprover/comparator](https://github.com/leanprover/comparator). To check what is claimed, it is enough to read the
vocabulary and `Challenge.lean` there.

## Building

Problems 1.4 to 1.6 and the plane case of 1.7 are one Lake project at the root: Lean `v4.32.0`, Mathlib
`81a5d257c8e410db227a6665ed08f64fea08e997`.

```bash
lake exe cache get                          # prebuilt Mathlib
lake build                                  # the libraries, with the modules of other libraries that they use
python3 -I scripts/forbidden.py             # no sorry, axiom, native_decide or unsafe
python3 -I scripts/check_axioms.py          # every theorem uses only the three standard axioms
```

The proof of Problem 1.7 in every dimension is a Lake project of its own in [`all-dimensions/`](all-dimensions/): Lean
`v4.35.0-rc2`, Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`.

```bash
cd all-dimensions
lake exe cache get
lake build
python3 -I scripts/forbidden.py RigidityAllD
python3 -I scripts/check_axioms.py
```

## How this was made

**Problem 1.4.** The proof follows the text [*Integer-valued harmonic functions on supercritical percolation clusters are
constant*](paper/integer-rigidity.pdf), which was generated by AI models and which no person has verified
([check by an AI model](paper/integer-rigidity-check.md)).

**Problems 1.5 and 1.6.** The proof follows the text [*Rapidly decaying potentials on the supercritical percolation cluster have
finite support*](paper/rapid-decay.pdf), which was generated by AI models and which no person has verified
([check by an AI model](paper/rapid-decay-check.md)). One argument, the expansion of the Green kernel at infinity, is not in
that text.

**Problem 1.7 in dimension two.** The proof follows the text [*Harmonic functions on the planar percolation cluster can vanish
on a set of positive density*](paper/zero-sets.pdf), which was generated by AI models and which no person has verified
([check by an AI model](paper/zero-sets-check.md)).

**Problem 1.7 in every dimension.** The proof follows the text [*Harmonic functions with small values on a positive fraction
of the percolation cluster*](paper/small-values.pdf), which was generated by AI models and which no person has verified
([check by an AI model](paper/small-values-check.md)).

The Lean code was written with AI assistance, using models from Anthropic (Claude).
`RapidDecay/RectangleErgodic.lean` is ported from Lattice-Probability at commit `22677ece`, whose README names its own models.
No person has yet compared the Lean statements with the printed problems.

## References

- [BCD] Ahmed Bou-Rabee, William Cooperman and Paul Dario, *Rigidity of harmonic functions on the supercritical
  percolation cluster*, Transactions of the American Mathematical Society 378(6) (2025), 3823–3896,
  [arXiv:2303.04736](https://arxiv.org/abs/2303.04736), [doi:10.1090/tran/9264](https://doi.org/10.1090/tran/9264).
- [BLMS] Lev Buhovsky, Alexander Logunov, Eugenia Malinnikova and Mikhail Sodin, *A discrete harmonic function bounded on a
  large portion of ℤ² is constant*, Duke Mathematical Journal 171(6) (2022), 1349–1378,
  [arXiv:1712.07902](https://arxiv.org/abs/1712.07902),
  [doi:10.1215/00127094-2021-0037](https://doi.org/10.1215/00127094-2021-0037).
- [AD] Scott Armstrong and Paul Dario, *Elliptic regularity and quantitative homogenization on percolation clusters*,
  Communications on Pure and Applied Mathematics 71(9) (2018), 1717–1849,
  [arXiv:1609.09431](https://arxiv.org/abs/1609.09431), [doi:10.1002/cpa.21726](https://doi.org/10.1002/cpa.21726).
- [DG] Paul Dario and Chenlin Gu, *Quantitative homogenization of the parabolic and elliptic Green's functions on
  percolation clusters*, Annals of Probability 49(2) (2021), 556–636,
  [arXiv:1909.10439](https://arxiv.org/abs/1909.10439), [doi:10.1214/20-AOP1456](https://doi.org/10.1214/20-AOP1456).

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
