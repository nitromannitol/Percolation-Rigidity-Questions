/-
The parts of the measurability step of the radius piece (`Lemma52Measurable` of `CutR.lean`): the
events "the bound of Lemma 5.2 fails at scale `r`" are null measurable. Definitions and
`def ... : Prop` only; the parts are proved in `Rc3Proof.lean`.

Route. The only object in the event which is not known to be measurable is the dipole potential `w`.
Rc3a solves the dipole problem in finite boxes, for every configuration, with a bound which does not
depend on the box. Rc3b shows that the differences of these solutions converge to those of `w`.
Rc3c shows that each finite box solution is measurable. The root puts the limit into the two-scale
error, with `grad` for the differences of the correctors.

Edge cases.
* `s = t`: the right side of the equation is 0 and the solution is 0.
* `s` or `t` outside `Q_n`: the solution exists, but no uniform bound is claimed (in `d = 2` it
  grows with the box).
* A vertex not in an infinite component: the solution is 0 there.
* Several infinite components: Rc3a and Rc3c still hold; only Rc3b asks uniqueness.
* `d = 0`: no component is infinite. `K` and `p` do not enter Rc3a to Rc3c.
* A closed edge from `s` to `t`: the walk of Rc3a is any open walk.
-/
import IntegerRigidity.CutR

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology

namespace IntegerRigidity.CutRc3

open LatticeProb.Percolation IntegerRigidity.CutR

variable {d : ℕ}

/-- `u` solves the dipole problem from `s` to `t` in the box `Q_n`: the equation of `IsDipole` at
the points of `Q_n` which lie in an infinite component, and 0 at all other points. -/
def SolvesBox (ω : Configuration d) (s t : Vertex d) (n : ℕ) (u : Vertex d → ℝ) : Prop :=
  (∀ x ∈ cube (0 : Vertex d) n, ω ∈ infiniteComponentEvent x →
      openLaplacian ω u x = (if x = s then (1 : ℝ) else 0) - (if x = t then 1 else 0)) ∧
    ∀ x, ¬ (x ∈ cube (0 : Vertex d) n ∧ ω ∈ infiniteComponentEvent x) → u x = 0

open Classical in
/-- The solution in the box `Q_n`. -/
noncomputable def boxSol (ω : Configuration d) (s t : Vertex d) (n : ℕ) : Vertex d → ℝ :=
  if H : ∃ u, SolvesBox ω s t n u then H.choose else 0

/-- **Rc3a.** The box problem has exactly one solution, and if `s`, `t` lie in the box and in an
infinite component, joined by an open walk of length `L`, then the solution is at most `L`.

Existence and uniqueness: the set of unknowns is finite, every point of it reaches a point outside
(its component is infinite), so `LatticeProb.Network.interiorLaplacian_surjective` and `homogeneous_solution_eq_zero`, with `isCond_unitCond`
and `openLaplacian_eq_netLaplacian`.
Bound: summing by parts the energy of `u` is `u t - u s`; Cauchy-Schwarz
along a path inside the walk gives `(u t - u s)^2 ≤ L (u t - u s)`. Then `u s ≤ 0 ≤ u t`: if
`u s > 0`, the maximum principle gives `u ≥ 0`, the total flux out of the box is 0, and zero
values spread from the boundary to `s`; `t` likewise. Last, `u s ≤ u x ≤ u t` on all points by
the maximum principle. The same facts are the main step of `Potential` of `CutD.lean`. -/
def BoxSolutionsStatement : Prop :=
  ∀ (d : ℕ) (ω : Configuration d) (s t : Vertex d),
    (∀ n : ℕ, ∃! u, SolvesBox ω s t n u) ∧
    ∀ L : ℕ, (∃ p : (openGraph ω).Walk s t, p.length = L) → ω ∈ infiniteComponentEvent s →
      ∀ n : ℕ, s ∈ cube (0 : Vertex d) n → t ∈ cube (0 : Vertex d) n →
        ∀ x, |boxSol ω s t n x| ≤ (L : ℝ)

/-- **Rc3b.** The differences of the box solutions converge to the differences of every dipole
potential. On the cluster (countable) the solutions lie in a compact product, so every subsequence has a
further one which converges at all points. The limit is bounded and satisfies the equation at every
cluster point, since each has finitely many neighbours and lies in `Q_n` for large `n`
(`mem_uniqueInfiniteComponent_iff`). By the
uniqueness in `DipoleFacts` it is `w` plus a constant. Conclude by `tendsto_of_subseq_tendsto`. -/
def BoxLimitStatement : Prop :=
  ∀ (d : ℕ) (ω : Configuration d), SublinearConst ω →
    ∀ (h : HasUniqueInfiniteOpenComponent ω) (a b : uniqueInfiniteComponent h)
      (w : uniqueInfiniteComponent h → ℝ), IsDipole (uniqueInfiniteComponent h) a b w →
      ∀ x y : uniqueInfiniteComponent h,
        Tendsto (fun n : ℕ => boxSol ω a.val b.val n x.val - boxSol ω a.val b.val n y.val)
          atTop (𝓝 (w x - w y))

/-- The part Rc3b: what it may use, and its conclusion. -/
def BoxLimit : Prop := BoxSolutionsStatement → DipoleFacts → BoxLimitStatement

/-- **Rc3c.** Each box solution is a measurable function of the configuration. It depends only on
the states of the bonds with an end in `Q_n` and on which points of `Q_n` are in an infinite
component: equal data give the same box
problem, so by uniqueness the same solution. Hence it is a function on a finite set composed with a
measurable map into it. -/
def BoxMeasurableStatement : Prop :=
  ∀ (d : ℕ) (s t : Vertex d) (n : ℕ) (x : Vertex d),
    Measurable (fun ω : Configuration d => boxSol ω s t n x)

/-- The part Rc3c: what it may use, and its conclusion. -/
def BoxMeasurable : Prop := BoxSolutionsStatement → BoxMeasurableStatement

/-- **The root of the cut.** Let `δ ω x y` be the `limsup` over `n` of
`boxSol ω 0 e_j n y - boxSol ω 0 e_j n x`, measurable by Rc3c. Replace in `twoScaleError` the
differences of `w` by `δ`, those of `Φ` by `grad` (the second and third clause of `GradField`
and its first for measurability), and the sum over the cluster by the finite sum over the lattice
edges of the shell, each with the indicator that it is open and in an infinite component. This gives
a function `E` of `ω`. Almost surely (`ChangedBond` with `b = ω e`, a bond existing as `d ≥ 2`)
there are one infinite cluster, harmonic coordinates, `SublinearConst`, a dipole (`DipoleFacts`),
and by Rc3b `lemma52Failure` holds exactly when 0 and `e_j` are in infinite components and the
bound is smaller than `E`. So the event is almost everywhere equal to a measurable one. -/
def Assembly : Prop :=
  BoxSolutionsStatement → BoxLimit → BoxMeasurable → Lemma52Measurable

end IntegerRigidity.CutRc3
