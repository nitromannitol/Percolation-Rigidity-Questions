/-
The planar case of Problem 1.7 of Bou-Rabee, Cooperman and Dario on the rigidity of harmonic
functions on the supercritical percolation cluster. Definitions and `def ... : Prop` only; nothing
is proved here.

Everything is in dimension two. The problem asks to show that a harmonic function on the cluster
which stays bounded on a set of positive density is constant. In dimension two the printed
statement is false. Nothing is said about d >= 3.

Conventions.
* The cluster is `uniqueInfiniteComponent hu`, where `hu` says that there is exactly one infinite
  open component. Every almost sure statement asserts that such an `hu` exists.
* `p_c(2)` is `criticalProbability 2`, the infimum of the `p` with `theta 2 p > 0`.
* The Laplacian is `componentLaplacian`: the sum over open neighbours of `u y - u x`.
* `B_N` is `latticeBall N`: the lattice points within Euclidean distance `N` of the origin.
* No statement here has a hypothesis from the literature.
-/
import LatticeProb.Prob.Percolation.LatticeBondCritical
import LatticeProb.Prob.Percolation.LatticeBondProbability
import LatticeProb.Prob.Percolation.LatticeUniqueCluster
import LatticeProb.Prob.Percolation.LatticeClusterBall

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology Classical

namespace RigidityZeroSets

open LatticeProb.Percolation

variable {ω : Configuration 2}

/-- `h` is harmonic at every vertex of the component. -/
def IsHarmonic (C : OpenComponent ω) (h : C → ℝ) : Prop :=
  ∀ x, componentLaplacian C h x = 0

/-- The lattice points within Euclidean distance `N` of the origin. -/
def latticeBall (N : ℕ) : Set (Vertex 2) :=
  {y | ‖latticeEuclideanEmbedding y‖ ≤ (N : ℝ)}

/-- `A ∩ B_N` for a set `A` of vertices of the component. -/
def sitesIn (C : OpenComponent ω) (A : Set C) (N : ℕ) : Set C :=
  {x | x ∈ A ∧ x.val ∈ latticeBall N}

/-- `A` has positive density: for all large `N` it takes at least a fixed share of the lattice ball. -/
def PositiveDensity (C : OpenComponent ω) (A : Set C) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    c * ((latticeBall N).ncard : ℝ) ≤ ((sitesIn C A N).ncard : ℝ)

/-- The l-infinity distance on Z^2. -/
def linf (x y : Vertex 2) : ℤ :=
  max |x 0 - y 0| |x 1 - y 1|

/-- `S` is connected when steps of length two in the maximum norm are allowed. -/
def ConnectedAtTwo (S : Set (Vertex 2)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (fun a b => b ∈ S ∧ linf a b ≤ 2) x y

/-- The radius `floor (a 2^j)` of the square `I_j`. -/
noncomputable def squareRadius (a : ℝ) (j : ℕ) : ℤ :=
  ⌊a * 2 ^ j⌋

/-- The centre `2^j e_1` of the square `I_j`. -/
def squareCentre (j : ℕ) : Vertex 2 :=
  ![2 ^ j, 0]

/-- Membership in the `j`-th square. -/
def InSquare (a : ℝ) (j : ℕ) (x : Vertex 2) : Prop :=
  linf x (squareCentre j) ≤ squareRadius a j

/-! ### The theorems -/

/-- **Theorem 1.1**: harmonic functions with prescribed constants on separated squares. There are a
ratio `a` and a first index `j₀` such that, almost surely, from some index `J` on the constants can be
chosen at will, while the function is zero on the squares with index from `j₀` to `J - 1`. Rational
constants give rational functions. The index `j₀` is at least 7, the squares are disjoint because
`a < 1/32`, and the constants `c j` with `j < J` play no role. That the squares meet the cluster is
not part of this statement; Theorem 1.2 gives it. -/
def Interpolation (p : unitInterval) : Prop :=
  ∃ a : ℝ, 0 < a ∧ a < 1 / 32 ∧ ∃ j₀ : ℕ, IsLeast {j : ℕ | 2 ≤ squareRadius a j} j₀ ∧
    ∀ᵐ ω ∂latticeBondLaw 2 p, ∃ hu : HasUniqueInfiniteOpenComponent ω,
      ∃ J : ℕ, j₀ ≤ J ∧ ∀ c : ℕ → ℝ, ∃ h : uniqueInfiniteComponent hu → ℝ,
        IsHarmonic (uniqueInfiniteComponent hu) h ∧
        (∀ j, j₀ ≤ j → j < J → ∀ x : uniqueInfiniteComponent hu, InSquare a j x.val → h x = 0) ∧
        (∀ j, J ≤ j → ∀ x : uniqueInfiniteComponent hu, InSquare a j x.val → h x = c j) ∧
        ((∀ j, J ≤ j → ∃ q : ℚ, c j = q) → ∀ x, ∃ q : ℚ, h x = q)

/-- **Theorem 1.2**: some rational harmonic function is not constant and takes each of the values 0 and 1
on a set of positive density. -/
def TwoLevelSets (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw 2 p, ∃ hu : HasUniqueInfiniteOpenComponent ω,
    ∃ h : uniqueInfiniteComponent hu → ℝ,
      IsHarmonic (uniqueInfiniteComponent hu) h ∧ (∀ x, ∃ q : ℚ, h x = q) ∧
      (∃ x y, h x ≠ h y) ∧
      PositiveDensity (uniqueInfiniteComponent hu) {x | h x = 0} ∧
      PositiveDensity (uniqueInfiniteComponent hu) {x | h x = 1}

/-- **Theorem 1.3**: with one constant `c` for all of them, every harmonic function other than zero is
different from zero on at least the share `c` of each large ball. -/
def NonzeroDensity (p : unitInterval) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂latticeBondLaw 2 p, ∃ hu : HasUniqueInfiniteOpenComponent ω,
    ∀ h : uniqueInfiniteComponent hu → ℝ, IsHarmonic (uniqueInfiniteComponent hu) h →
      (∃ x, h x ≠ 0) → ∀ᶠ N : ℕ in atTop,
        c * ((latticeBall N).ncard : ℝ)
          ≤ ((sitesIn (uniqueInfiniteComponent hu) {x | h x ≠ 0} N).ncard : ℝ)

/-- **Proposition 3.1**, the main estimate. A source of `v` is a point where its Laplacian is not zero.
`D` is the diameter of the support of `v` in the maximum norm and `X₀` a random scale. A support which
is connected with steps of length two, large and close enough to the origin carries at least a constant
times `D` sources. -/
def SourceBound (p : unitInterval) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂latticeBondLaw 2 p, ∃ hu : HasUniqueInfiniteOpenComponent ω,
    ∃ X₀ : ℕ, ∀ v : uniqueInfiniteComponent hu → ℝ, (Function.support v).Finite →
      ConnectedAtTwo (Subtype.val '' Function.support v) → ∀ D : ℕ,
      IsGreatest (Set.image2 linf (Subtype.val '' Function.support v)
        (Subtype.val '' Function.support v)) (D : ℤ) →
      X₀ ≤ D → (∃ x ∈ Subtype.val '' Function.support v, linf 0 x ≤ 10 * D) →
      (D : ℝ) ≤ C *
        ({x | componentLaplacian (uniqueInfiniteComponent hu) v x ≠ 0}.ncard : ℝ)

/-- The graph Laplacian with values in any field, for Lemma 4.1 over `ℝ` and over `ℚ`. -/
noncomputable def laplacianOver {F : Type*} [Field F] (C : OpenComponent ω) (u : C → F) (x : C) : F :=
  ∑ y ∈ (componentGraph C).neighborFinset x, (u y - u x)

/-- **Lemma 4.1**: a criterion for prescribing the values of a harmonic function on a set `A`. It holds
over any field. The set `{v ≠ 0}` is finite, so the `∑ᶠ` is a true sum. -/
def InterpolationCriterion : Prop :=
  ∀ (F : Type) [Field F] (ω : Configuration 2) (C : OpenComponent ω) (A : Set C) (g : C → F),
    (∀ v : C → F, (Function.support v).Finite → (∀ x, x ∉ A → laplacianOver C v x = 0) →
      ∑ᶠ y ∈ A, g y * laplacianOver C v y = 0) →
    ∃ h : C → F, (∀ x, laplacianOver C h x = 0) ∧ ∀ y ∈ A, h y = g y

/-! ### The answer to the printed problem -/

/-- The property which Problem 1.7 asks to prove, in dimension two: almost surely, boundedness on a set
of positive density forces a harmonic function to be constant. -/
def PrintedProblemPlanar (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw 2 p, ∃ hu : HasUniqueInfiniteOpenComponent ω,
    ∀ h : uniqueInfiniteComponent hu → ℝ, IsHarmonic (uniqueInfiniteComponent hu) h →
      (∃ M : ℝ, PositiveDensity (uniqueInfiniteComponent hu) {x | |h x| ≤ M}) → ∀ x y, h x = h y

/-- **The target.** For each `p` above the critical probability and below one: the three theorems hold,
and the property of the printed problem fails. Dimension two only. -/
def PlanarProblem17Result : Prop :=
  ∀ p : unitInterval, criticalProbability 2 < (p : ℝ) → (p : ℝ) < 1 →
    Interpolation p ∧ TwoLevelSets p ∧ NonzeroDensity p ∧ ¬ PrintedProblemPlanar p

end RigidityZeroSets
