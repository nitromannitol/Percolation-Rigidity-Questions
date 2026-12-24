/-
One statement on finite-box solutions with a general source, from which `Potential` of `CutD.lean`
and `BoxSolutionsStatement` of `CutRc3.lean` follow; the convergence of the box solutions follows
from it as well. Definitions and `def ... : Prop` only; the statement is proved in `BoxProof.lean`.

Edge cases.
* `T = ∅` or `ρ = 0`: the solutions are 0, and the bound is 0.
* `d = 0`, or `o` in a finite component: only existence and uniqueness are claimed.
* The box must contain `o` and `T` for the bound and the energy inequality.
* Several infinite components: the source sits in the component of `o`; the solutions vanish on
  the others.
-/
import IntegerRigidity.CutD
import IntegerRigidity.CutRc3

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology

namespace IntegerRigidity.CutBox

open LatticeProb.Percolation

variable {d : ℕ}

/-- `-Δ u = ρ` at the points of `Q_n` which lie in an infinite component, and `u = 0` at all
other points. -/
def SolvesSource (ω : Configuration d) (ρ : Vertex d → ℝ) (n : ℕ) (u : Vertex d → ℝ) : Prop :=
  (∀ x ∈ cube (0 : Vertex d) n, ω ∈ infiniteComponentEvent x →
      openLaplacian ω u x = -ρ x) ∧
    ∀ x, ¬ (x ∈ cube (0 : Vertex d) n ∧ ω ∈ infiniteComponentEvent x) → u x = 0

open Classical in
/-- The sum of `(u y - u x)^2` over the ordered open edges inside `S`. -/
noncomputable def finEnergy (ω : Configuration d) (u : Vertex d → ℝ)
    (S : Finset (Vertex d)) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, if (openGraph ω).Adj x y then (u y - u x) ^ 2 else 0

/-- **The shared statement.** The source `ρ` lives on the finite set `T`. The box problem has one
solution. If moreover `ρ` has total mass 0 and every point of `T` is joined to `o`, in an infinite
component, by an open walk of length `ℓ x`, then the solutions of large boxes are bounded by
`∑ |ρ x| ℓ x`, their energy is at most `2 ∑ ρ u`, and every sequence of them over growing boxes
has a subsequence which converges at all points to a bounded solution with the same bounds.

Existence: `LatticeProb.Network.interiorLaplacian_surjective` and
`homogeneous_solution_eq_zero`. Energy: summation by parts.
Bound: first for `ρ = δ_x - δ_o`, where it is `ℓ x`, by the argument written at Rc3a; then `ρ` is
`∑ ρ x (δ_x - δ_o)` and by uniqueness the solution is the same combination. Limit: the values lie
in a compact product; each
point has finitely many neighbours, so the equation and the two bounds pass to the limit. -/
def BoxSharedStatement : Prop :=
  ∀ (d : ℕ) (ω : Configuration d) (ρ : Vertex d → ℝ) (T : Finset (Vertex d)),
    (∀ x, x ∉ T → ρ x = 0) →
    (∀ n : ℕ, ∃! u, SolvesSource ω ρ n u) ∧
    ∀ (o : Vertex d) (ℓ : Vertex d → ℕ), ω ∈ infiniteComponentEvent o →
      (∀ x ∈ T, ∃ p : (openGraph ω).Walk o x, p.length = ℓ x) → ∑ x ∈ T, ρ x = 0 →
      (∀ (n : ℕ) (u : Vertex d → ℝ), o ∈ cube (0 : Vertex d) n →
        (∀ x ∈ T, x ∈ cube (0 : Vertex d) n) → SolvesSource ω ρ n u →
        (∀ x, |u x| ≤ ∑ y ∈ T, |ρ y| * (ℓ y : ℝ)) ∧
          ∀ S : Finset (Vertex d), finEnergy ω u S ≤ 2 * ∑ x ∈ T, ρ x * u x) ∧
      ∀ (φ : ℕ → ℕ) (u : ℕ → Vertex d → ℝ), Tendsto φ atTop atTop →
        (∀ k, SolvesSource ω ρ (φ k) (u k)) →
        ∃ (ψ : ℕ → ℕ) (v : Vertex d → ℝ), StrictMono ψ ∧
          (∀ x, Tendsto (fun k => u (ψ k) x) atTop (𝓝 (v x))) ∧
          (∀ x, ω ∈ infiniteComponentEvent x → openLaplacian ω v x = -ρ x) ∧
          (∀ x, |v x| ≤ ∑ y ∈ T, |ρ y| * (ℓ y : ℝ)) ∧
          ∀ S : Finset (Vertex d), finEnergy ω v S ≤ 2 * ∑ x ∈ T, ρ x * v x

/-- **Root for D4.** Extend `ρ` by 0 off `C`, take for `o` any point of `C` (its component is
infinite) and for `ℓ` the lengths of walks in `C`, solve in every box, and take the limit with
`φ = id`. On `C` the Laplacian of the component is the open Laplacian, since all neighbours of a
point of `C` are in `C`. -/
def PotentialRoot : Prop := BoxSharedStatement → IntegerRigidity.CutD.Potential

/-- **Root for Rc3a.** `ρ = δ_t - δ_s`, `T = {s, t}`, `o = s`, `ℓ s = 0` and `ℓ t = L`, so the
bound is `L` (and 0 if `s = t`). `SolvesBox` is `SolvesSource` for this `ρ`, and `boxSol` is the
unique solution. -/
def BoxSolutionsRoot : Prop :=
  BoxSharedStatement → IntegerRigidity.CutRc3.BoxSolutionsStatement

/-- **Root for Rc3b**. Apply the
limit clause along any subsequence; the limit is a dipole potential on the cluster, hence `w` plus
a constant by `DipoleFacts`; then `tendsto_of_subseq_tendsto`. -/
def BoxLimitRoot : Prop :=
  BoxSharedStatement → IntegerRigidity.CutR.DipoleFacts →
    IntegerRigidity.CutRc3.BoxLimitStatement

end IntegerRigidity.CutBox
