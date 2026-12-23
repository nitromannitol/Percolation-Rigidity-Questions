/-
The statement, with Mathlib only. The definitions are those of `RigidityZeroSets/Statements.lean` which the closing
theorem uses, under the namespace `RigidityZeroSetsAudit`, over the definitions of `Percolation.lean`.
`Solution.lean` checks that they are the ones of the library.

Everything here is in dimension two.
-/
import RigidityZeroSetsAudit.Vocabulary.Percolation

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology Classical

namespace RigidityZeroSetsAudit

variable {ω : Configuration 2}

/-- At each vertex of the cluster the Laplacian of `h` is zero. -/
def IsHarmonic (C : OpenComponent ω) (h : C → ℝ) : Prop :=
  ∀ x, componentLaplacian C h x = 0

/-- The lattice points within Euclidean distance `N` of the origin. -/
def latticeBall (N : ℕ) : Set (Vertex 2) :=
  {y | ‖latticeEuclideanEmbedding y‖ ≤ (N : ℝ)}

/-- The vertices of the cluster which lie in `A` and in the ball of radius `N`. -/
def sitesIn (C : OpenComponent ω) (A : Set C) (N : ℕ) : Set C :=
  {x | x ∈ A ∧ x.val ∈ latticeBall N}

/-- `A` has positive density: for all large `N` it takes at least a fixed share of the lattice ball. -/
def PositiveDensity (C : OpenComponent ω) (A : Set C) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    c * ((latticeBall N).ncard : ℝ) ≤ ((sitesIn C A N).ncard : ℝ)

/-- The maximum of the two coordinate distances. -/
def linf (x y : Vertex 2) : ℤ :=
  max |x 0 - y 0| |x 1 - y 1|

/-- The integer part of `a 2^j`, the radius of the `j`-th square. -/
noncomputable def squareRadius (a : ℝ) (j : ℕ) : ℤ :=
  ⌊a * 2 ^ j⌋

/-- The point `(2^j, 0)`, the centre of the `j`-th square. -/
def squareCentre (j : ℕ) : Vertex 2 :=
  ![2 ^ j, 0]

/-- Membership in the `j`-th square. -/
def InSquare (a : ℝ) (j : ℕ) (x : Vertex 2) : Prop :=
  linf x (squareCentre j) ≤ squareRadius a j

/-! ### The four parts of the theorem -/

/-- Harmonic functions with prescribed constants on a sequence of separated squares. There are a ratio `a` and a first
index `j₀` such that, almost surely, from some index `J` on the constants can be chosen at will, while the function is
zero on the squares with index from `j₀` to `J - 1`. Rational constants give rational functions. -/
def Interpolation (p : unitInterval) : Prop :=
  ∃ a : ℝ, 0 < a ∧ a < 1 / 32 ∧ ∃ j₀ : ℕ, IsLeast {j : ℕ | 2 ≤ squareRadius a j} j₀ ∧
    ∀ᵐ ω ∂latticeBondLaw 2 p, ∃ hu : HasUniqueInfiniteOpenComponent ω,
      ∃ J : ℕ, j₀ ≤ J ∧ ∀ c : ℕ → ℝ, ∃ h : uniqueInfiniteComponent hu → ℝ,
        IsHarmonic (uniqueInfiniteComponent hu) h ∧
        (∀ j, j₀ ≤ j → j < J → ∀ x : uniqueInfiniteComponent hu, InSquare a j x.val → h x = 0) ∧
        (∀ j, J ≤ j → ∀ x : uniqueInfiniteComponent hu, InSquare a j x.val → h x = c j) ∧
        ((∀ j, J ≤ j → ∃ q : ℚ, c j = q) → ∀ x, ∃ q : ℚ, h x = q)

/-- Almost surely some rational harmonic function is not constant and takes each of the values 0 and 1 on a set of
positive density. -/
def TwoLevelSets (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw 2 p, ∃ hu : HasUniqueInfiniteOpenComponent ω,
    ∃ h : uniqueInfiniteComponent hu → ℝ,
      IsHarmonic (uniqueInfiniteComponent hu) h ∧ (∀ x, ∃ q : ℚ, h x = q) ∧
      (∃ x y, h x ≠ h y) ∧
      PositiveDensity (uniqueInfiniteComponent hu) {x | h x = 0} ∧
      PositiveDensity (uniqueInfiniteComponent hu) {x | h x = 1}

/-- A harmonic function other than zero cannot vanish almost everywhere: with one constant `c` for all of them, it is
different from zero on at least the share `c` of each large ball. -/
def NonzeroDensity (p : unitInterval) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂latticeBondLaw 2 p, ∃ hu : HasUniqueInfiniteOpenComponent ω,
    ∀ h : uniqueInfiniteComponent hu → ℝ, IsHarmonic (uniqueInfiniteComponent hu) h →
      (∃ x, h x ≠ 0) → ∀ᶠ N : ℕ in atTop,
        c * ((latticeBall N).ncard : ℝ)
          ≤ ((sitesIn (uniqueInfiniteComponent hu) {x | h x ≠ 0} N).ncard : ℝ)

/-- The property which Problem 1.7 asks to prove, in dimension two: almost surely, boundedness on a set of positive
density forces a harmonic function to be constant. -/
def PrintedProblemPlanar (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw 2 p, ∃ hu : HasUniqueInfiniteOpenComponent ω,
    ∀ h : uniqueInfiniteComponent hu → ℝ, IsHarmonic (uniqueInfiniteComponent hu) h →
      (∃ M : ℝ, PositiveDensity (uniqueInfiniteComponent hu) {x | |h x| ≤ M}) → ∀ x y, h x = h y

/-- For each `p` above the critical probability and below one: the three statements about harmonic functions hold,
and the property of the printed problem fails. Dimension two only. -/
def PlanarProblem17Result : Prop :=
  ∀ p : unitInterval, criticalProbability 2 < (p : ℝ) → (p : ℝ) < 1 →
    Interpolation p ∧ TwoLevelSets p ∧ NonzeroDensity p ∧ ¬ PrintedProblemPlanar p

end RigidityZeroSetsAudit
