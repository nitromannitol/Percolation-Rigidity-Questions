/-
The statement, with Mathlib only. The definitions are those of `IntegerRigidity/Statements.lean`, under the
namespace `IntegerRigidityAudit`, over the definitions of `Percolation.lean`. `Solution.lean` checks that they are the
ones of the library.
-/
import IntegerRigidityAudit.Vocabulary.Percolation

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology

noncomputable section

namespace IntegerRigidityAudit

variable {d : ℕ} {ω : Configuration d}

/-! ### Cubes and harmonic functions -/

/-- `Q_R(x)`. -/
def cube (x : Vertex d) (R : ℕ) : Set (Vertex d) := {y | ∀ i, |y i - x i| ≤ (R : ℤ)}

/-- The interior `Q_R°(x)`. -/
def innerCube (x : Vertex d) (R : ℕ) : Set (Vertex d) := {y | ∀ i, |y i - x i| < (R : ℤ)}

/-- `u` is harmonic at every vertex of the component that lies in `S`. -/
def HarmonicOnSet (C : OpenComponent ω) (S : Set (Vertex d)) (u : C → ℝ) : Prop :=
  ∀ y : C, y.val ∈ S → componentLaplacian C u y = 0

/-- `V_r(R)`: the restrictions to `Q_r ∩ C` of the integer functions harmonic in the
interior of `Q_R`. -/
def restrictionLattice (C : OpenComponent ω) (r R : ℕ) :
    AddSubgroup ({y : C // y.val ∈ cube (0 : Vertex d) r} → ℤ) :=
  AddSubgroup.closure {v | ∃ u : C → ℤ,
    HarmonicOnSet C (innerCube 0 R) (fun y => (u y : ℝ)) ∧ ∀ y, v y = u y.val}

/-- `|T(Q_r, Q_R)|`. The quotient is a finitely generated group, so its torsion is finite and
`Nat.card` is its true order. -/
noncomputable def torsionOrder (C : OpenComponent ω) (r R : ℕ) : ℕ :=
  Nat.card (AddCommGroup.torsion
    (({y : C // y.val ∈ cube (0 : Vertex d) r} → ℤ) ⧸ restrictionLattice C r R))

/-- The corrected plane `Φ`: `Φ i` has slope the i-th unit vector. -/
def IsHarmonicCoordinates (C : OpenComponent ω) (Φ : Fin d → C → ℝ) : Prop :=
  ∀ i : Fin d, IsCorrectedPlane C (Pi.single i 1) (Φ i)

/-- `Q_r` contains an open edge of the component along which `Φ` is not constant. -/
def PlaneDrop (C : OpenComponent ω) (Φ : Fin d → C → ℝ) (r : ℕ) : Prop :=
  ∃ a b : C, a.val ∈ cube (0 : Vertex d) r ∧ b.val ∈ cube (0 : Vertex d) r ∧
    (openGraph ω).Adj a.val b.val ∧ ∃ i, Φ i a ≠ Φ i b

/-! ### The theorem -/

/-- The theorem at one `d` and `p`, together with the claim that from some
`r` onwards there is an edge as in part 2 (so that part 2 is not empty). -/
def IntegerRigidityAt (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∃ h : HasUniqueInfiniteOpenComponent ω,
    -- part 1
    (∀ u : uniqueInfiniteComponent h → ℤ,
      (∀ x, componentLaplacian (uniqueInfiniteComponent h) (fun y => (u y : ℝ)) x = 0) →
      ∀ x y, u x = u y) ∧
    (∃ Φ, IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ) ∧
    ∀ Φ, IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ →
      (∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → PlaneDrop (uniqueInfiniteComponent h) Φ r) ∧
      -- part 2
      ∀ r : ℕ, 1 ≤ r → PlaneDrop (uniqueInfiniteComponent h) Φ r →
        Tendsto (fun R : ℕ => torsionOrder (uniqueInfiniteComponent h) r R) atTop atTop

/-- The result: the theorem for every `d ≥ 2` and every supercritical `p < 1`. At `p = 1` part 1
is false (`x ↦ x_1`), so `p < 1` is needed. The range of `p` is not empty because `p_c(d) < 1` for
`d ≥ 2` (`Rigidity.Percolation.criticalProbability_lt_one` in the library
percolation-cluster-homogenization, which this file does not import). -/
def IntegerRigidityTheorem : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ p : unitInterval,
    criticalProbability d < (p : ℝ) → (p : ℝ) < 1 → IntegerRigidityAt d p

end IntegerRigidityAudit
