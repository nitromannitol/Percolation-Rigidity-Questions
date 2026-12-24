/-
Integer-valued harmonic functions on the supercritical percolation cluster: statement of
Theorem 1.1 of the paper, with no hypothesis from number theory. Numbers of sections and
statements in the comments of this library are those of the paper. Definitions only; nothing is
proved here.
Imports: Lattice-Probability 7512f4fbbc3e3d3ecf3e1af8a450ca7f4f082069 and Mathlib 81a5d257.

Conventions of the text and how Lean writes them.
* C_infty is `uniqueInfiniteComponent h`, where `h` says that there is exactly one infinite open
  component. The statement is "almost surely there is such an `h` and ...".
* `L_omega` of the text is minus `componentLaplacian`. Only harmonicity enters.
* `Q_R(x)` is `cube x R`, the interior is `innerCube x R`.
* A function of `Harm(Q_R; Z)` lives on `Q_R ∩ C_infty` in the text. Lean takes a function on all
  of the component that is harmonic at the vertices of the interior. Only the values on `Q_R`
  enter there, so the restrictions to `Q_r`, r < R, are the same.
* `T(Q_r, Q_R) = sat(V_r(R)) / V_r(R)` is the torsion subgroup of `Z^(Q_r ∩ C) / V_r(R)`.
-/
import LatticeProb.Prob.Percolation.LatticeBondCritical
import LatticeProb.Prob.Percolation.LatticeBondProbability
import LatticeProb.Prob.Percolation.LatticeUniqueCluster
import LatticeProb.Prob.Percolation.LatticeHarmonicGrowth
import LatticeProb.Prob.Percolation.CorrectedPlaneCharacterization

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology

namespace IntegerRigidity

open LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d}

/-! ### Continued fractions -/

/-- `[0; a_1, ..., a_k]`. -/
def continuedFractionValue : List ℕ → ℚ
  | [] => 0
  | a :: l => 1 / ((a : ℚ) + continuedFractionValue l)

/-- The denominators `n` of the set `D_A` (the set `D_5` of Section 3, for a general bound `A`):
for some `m` with `1 ≤ m < n`, coprime to `n`, the fraction `m / n` has some finite expansion with
all entries in `[1, A]`. The last entry may be 1: `D_A` comes from all words in the matrices with
entries in `A`. -/
def boundedQuotientDenominators (A : ℕ) : Set ℕ :=
  {n | ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ Nat.Coprime m n ∧
    ∃ l : List ℕ, (∀ a ∈ l, 1 ≤ a ∧ a ≤ A) ∧
      (m : ℚ) / n = continuedFractionValue l}

/-! ### Cubes and harmonic functions -/

/-- `Q_R(x)`. -/
def cube (x : Vertex d) (R : ℕ) : Set (Vertex d) := {y | ∀ i, |y i - x i| ≤ (R : ℤ)}

/-- The interior `Q_R°(x)`. -/
def innerCube (x : Vertex d) (R : ℕ) : Set (Vertex d) := {y | ∀ i, |y i - x i| < (R : ℤ)}

/-- `u` is harmonic at every vertex of the component that lies in `S`. -/
def HarmonicOnSet (C : OpenComponent ω) (S : Set (Vertex d)) (u : C → ℝ) : Prop :=
  ∀ y : C, y.val ∈ S → componentLaplacian C u y = 0

/-- `V_r(R)` (Section 1): the restrictions to `Q_r ∩ C` of the integer functions harmonic in the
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

/-- The corrected plane `Φ` (Section 1): `Φ i` has slope the i-th unit vector. -/
def IsHarmonicCoordinates (C : OpenComponent ω) (Φ : Fin d → C → ℝ) : Prop :=
  ∀ i : Fin d, IsCorrectedPlane C (Pi.single i 1) (Φ i)

/-- `Q_r` contains an open edge of the component along which `Φ` is not constant
(Theorem 1.1, part 2). -/
def PlaneDrop (C : OpenComponent ω) (Φ : Fin d → C → ℝ) (r : ℕ) : Prop :=
  ∃ a b : C, a.val ∈ cube (0 : Vertex d) r ∧ b.val ∈ cube (0 : Vertex d) r ∧
    (openGraph ω).Adj a.val b.val ∧ ∃ i, Φ i a ≠ Φ i b

/-! ### The theorem -/

/-- Theorem 1.1 at one `d` and `p`, together with the statement after it that, from some `r`
onwards, `Q_r` has an edge as in part 2 (so that part 2 is not empty). -/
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

/-- The result: Theorem 1.1 for every `d ≥ 2` and every supercritical `p < 1`. At `p = 1` part 1
is false (`x ↦ x_1`), so `p < 1` is needed. The range of `p` is not
empty because `p_c(d) < 1` for `d ≥ 2` (not proved in this file). -/
def IntegerRigidityTheorem : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ p : unitInterval,
    criticalProbability d < (p : ℝ) → (p : ℝ) < 1 → IntegerRigidityAt d p

end IntegerRigidity
