/-
Statements for Problems 1.5 and 1.6 of Bou-Rabee, Cooperman and Dario on the rigidity of
harmonic functions on the supercritical percolation cluster. The theorems are numbered 1.1 to 1.4
in the comments. Definitions and `def ... : Prop` only; nothing is
proved here. Imports: Lattice-Probability 7512f4fbbc3e3d3ecf3e1af8a450ca7f4f082069 and
Mathlib 81a5d257.

Conventions and how Lean writes them.
* C_infty is `uniqueInfiniteComponent h`, where `h` says that there is exactly one infinite open
  component. Every statement is "almost surely there is such an `h` and ...".
* The norm of a point is the Euclidean norm (`latticeEuclideanEmbedding`).
* The Laplacian is `componentLaplacian`: the sum over open neighbours of `u y - u x`.
* `p_c(d)` is `criticalProbability d`, the infimum of the `p` with `theta d p > 0`.
* `A_k` is `harmonicGrowthSpace C k`: harmonic at every vertex, and
  `R^-(k+1)` times the normalized L^2 norm on the OPEN ball of radius R about 0 tends to 0.
  On an empty ball that norm is 0 by the convention 0/0 = 0; this affects small R only.
  The convention `A_(-1) = {0}` is not needed in any statement.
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

namespace RigidityDecay

open LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d}

/-- The Euclidean norm of a vertex of the component. -/
noncomputable def enorm' {C : OpenComponent ω} (x : C) : ℝ :=
  ‖latticeEuclideanEmbedding x.val‖

/-- `-Δu = f` at every vertex of the component. -/
def IsSolution (C : OpenComponent ω) (f u : C → ℝ) : Prop :=
  ∀ x, -componentLaplacian C u x = f x

/-- `u` tends to zero at infinity. Balls are finite, so "along the cofinite filter" is the
same as "as |x| → ∞". -/
def VanishesAtInfinity (C : OpenComponent ω) (u : C → ℝ) : Prop :=
  Tendsto u cofinite (𝓝 0)

/-- `u` is the potential `u_f` of `f`: it solves `-Δu = f` and vanishes at
infinity. It can also be defined by the Green function; it is the only solution which vanishes at
infinity, and Lean uses this characterization. Each statement below that speaks of `u_f` also
asserts that such a `u` exists, so that it is not true for lack of one. -/
def IsPotential (C : OpenComponent ω) (f u : C → ℝ) : Prop :=
  IsSolution C f u ∧ VanishesAtInfinity C u

/-- The decay rate: `R^(d-1) sup_{C ∩ (B_R \ B_{R/2})} |u| → 0`. Written without a supremum, so
that an empty or unbounded set gives no junk value. `d - 1` is natural subtraction; `d ≥ 3`
wherever this is used. -/
def DecaysFast (C : OpenComponent ω) (u : C → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ x : C,
    R / 2 ≤ enorm' x → enorm' x < R → R ^ (d - 1) * |u x| ≤ ε

/-- The open edges of the component, each once, oriented by the coordinate directions: the pair
`(x, x + e_i)`. The gradient of `u` on it is `u e.1 - u e.2`. -/
def orientedEdges (C : OpenComponent ω) : Set (C × C) :=
  {e | (openGraph ω).Adj e.1.val e.2.val ∧ ∃ i : Fin d, e.2.val = e.1.val + Pi.single i 1}

/-- The number of edges of `S` whose base point lies in the open ball of radius `R` about 0.
The set is finite when `S ⊆ orientedEdges C`, so `ncard` is the true count. The two densities
below do not depend on whether the balls are open or closed. -/
noncomputable def edgeCount (C : OpenComponent ω) (S : Set (C × C)) (R : ℝ) : ℕ :=
  {e | e ∈ S ∧ e.1 ∈ componentEuclideanBall C 0 R}.ncard

/-- `liminf R^-d #{e ∈ S : x_e ∈ B_R} > 0`, without `liminf`. -/
def PositiveLowerDensity (C : OpenComponent ω) (S : Set (C × C)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → c * R ^ d ≤ (edgeCount C S R : ℝ)

/-- `limsup R^-d #{e ∈ S : x_e ∈ B_R} > 0`, without `limsup`. -/
def PositiveUpperDensity (C : OpenComponent ω) (S : Set (C × C)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ R₀ : ℝ, ∃ R : ℝ, R₀ ≤ R ∧ c * R ^ d ≤ (edgeCount C S R : ℝ)

/-- Harmonic coordinates: `Φ i` is a corrected plane of slope the i-th unit vector. The additive
constants are not fixed; only gradients of `Φ` enter the statements. -/
def IsHarmonicCoordinates (C : OpenComponent ω) (Φ : Fin d → C → ℝ) : Prop :=
  ∀ i : Fin d, IsCorrectedPlane C (Pi.single i 1) (Φ i)

/-! ### The four theorems -/

/-- Theorem 1.1. Problem 1.5 with the rate `o(|x|^(1-d))`.
The source is an integer function on all of `ℤ^d` with finite support; only its
values on the component enter. -/
def FastDecayFiniteSupport (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∃ h : HasUniqueInfiniteOpenComponent ω,
    ∀ f : Vertex d → ℤ, (Function.support f).Finite →
    ∀ u : uniqueInfiniteComponent h → ℝ,
      IsSolution (uniqueInfiniteComponent h) (fun x => (f x.val : ℝ)) u →
      DecaysFast (uniqueInfiniteComponent h) u →
      (Function.support u).Finite

/-- Theorem 1.2. `n = D.card`. For `D = ∅` the source is 0 and the
conclusion holds trivially. -/
def OrthogonalFiniteSupport (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∃ h : HasUniqueInfiniteOpenComponent ω,
    ∀ D : Finset (uniqueInfiniteComponent h), ∀ f : uniqueInfiniteComponent h → ℝ,
      (∀ x, x ∉ D → f x = 0) →
      (∀ q ∈ harmonicGrowthSpace (uniqueInfiniteComponent h) (D.card + 1),
        ∑ x ∈ D, f x * q x = 0) →
      (∃ u, IsPotential (uniqueInfiniteComponent h) f u) ∧
      ∀ u, IsPotential (uniqueInfiniteComponent h) f u → (Function.support u).Finite

/-- Theorem 1.3. `∑ᶠ` is the true sum because `f` has finite support.
The corrected plane of slope `q` is asserted to exist, and the conclusion holds for every one
(they differ by constants, so their gradients agree). -/
def Sensitivity (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∃ h : HasUniqueInfiniteOpenComponent ω,
    ∀ f : uniqueInfiniteComponent h → ℝ, (Function.support f).Finite → (∑ᶠ x, f x) = 0 →
      (∃ u, IsPotential (uniqueInfiniteComponent h) f u) ∧
      ∀ u, IsPotential (uniqueInfiniteComponent h) f u → ¬ (Function.support u).Finite →
      ∀ q : Fin d → ℝ, q ≠ 0 →
        (∃ l, IsCorrectedPlane (uniqueInfiniteComponent h) q l) ∧
        ∀ l, IsCorrectedPlane (uniqueInfiniteComponent h) q l →
          PositiveLowerDensity (uniqueInfiniteComponent h)
            {e | e ∈ orientedEdges (uniqueInfiniteComponent h) ∧
              u e.1 ≠ u e.2 ∧ l e.1 ≠ l e.2}

/-- Theorem 1.4, parts (i) and (ii). Problem 1.6 with the edges of forced
zero gradient removed. Part (ii) assumes only positive UPPER density, which is weaker than the
positive density (a liminf) of the printed Problem 1.6, so it gives that too. -/
def LevelSets (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∃ h : HasUniqueInfiniteOpenComponent ω,
    (∃ Φ, IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ) ∧
    ∀ Φ, IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ →
      -- (i)
      (∀ e ∈ orientedEdges (uniqueInfiniteComponent h),
        (∀ i, Φ i e.1 = Φ i e.2) ↔
          ∃ K : Finset (uniqueInfiniteComponent h), e.1 ∈ K ∧ e.2 ∈ K ∧
            ∀ g : uniqueInfiniteComponent h → ℝ,
              (∀ x ∈ K, componentLaplacian (uniqueInfiniteComponent h) g x = 0) →
              g e.1 = g e.2) ∧
      -- (ii)
      (∀ u : uniqueInfiniteComponent h → ℝ,
        {x | componentLaplacian (uniqueInfiniteComponent h) u x ≠ 0}.Finite →
        VanishesAtInfinity (uniqueInfiniteComponent h) u →
        PositiveUpperDensity (uniqueInfiniteComponent h)
          {e | e ∈ orientedEdges (uniqueInfiniteComponent h) ∧
            (∃ i, Φ i e.1 ≠ Φ i e.2) ∧ u e.1 = u e.2} →
        (Function.support u).Finite)

/-! ### Why the answers are the right ones

Not among the four theorems. The first shows that the rate of Theorem 1.1 cannot be improved
from `o` to `O`. The second and third show that the printed Problems 1.5 and 1.6 are false. -/

/-- Some integer source has a solution of size `O(|x|^(1-d))` without finite support. -/
def RateIsSharp (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∃ h : HasUniqueInfiniteOpenComponent ω,
    ∃ f : Vertex d → ℤ, (Function.support f).Finite ∧
    ∃ u : uniqueInfiniteComponent h → ℝ,
      IsSolution (uniqueInfiniteComponent h) (fun x => (f x.val : ℝ)) u ∧
      (∃ M : ℝ, ∀ x : uniqueInfiniteComponent h, enorm' x ^ (d - 1) * |u x| ≤ M) ∧
      ¬ (Function.support u).Finite

/-- The printed Problem 1.5 fails. It asks for the planar theorem of Bou-Rabee, Cooperman and
Dario (their Theorem 1.3) in dimensions `d > 2`: an integer source with finite support and a solution with
`R sup_{B_R \ B_{R/2}} |u| → 0` has finite support. Here there are such a source and solution
with infinite support. The rate is written as in `DecaysFast`, with `R` in place of `R^(d-1)`;
it is the same as `|x| |u(x)| → 0`. -/
def PrintedFastDecayProblemFalse (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∃ h : HasUniqueInfiniteOpenComponent ω,
    ∃ f : Vertex d → ℤ, (Function.support f).Finite ∧
    ∃ u : uniqueInfiniteComponent h → ℝ,
      IsSolution (uniqueInfiniteComponent h) (fun x => (f x.val : ℝ)) u ∧
      (∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ x : uniqueInfiniteComponent h,
        R / 2 ≤ enorm' x → enorm' x < R → R * |u x| ≤ ε) ∧
      ¬ (Function.support u).Finite

/-- The printed Problem 1.6 fails. There is a `u`, harmonic outside a finite set and
vanishing at infinity, with zero gradient on a set of edges of positive lower density, whose
support is infinite. -/
def PrintedLevelSetProblemFalse (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∃ h : HasUniqueInfiniteOpenComponent ω,
    ∃ u : uniqueInfiniteComponent h → ℝ,
      {x | componentLaplacian (uniqueInfiniteComponent h) u x ≠ 0}.Finite ∧
      VanishesAtInfinity (uniqueInfiniteComponent h) u ∧
      PositiveLowerDensity (uniqueInfiniteComponent h)
        {e | e ∈ orientedEdges (uniqueInfiniteComponent h) ∧ u e.1 = u e.2} ∧
      ¬ (Function.support u).Finite

/-! ### The target -/

/-- Everything above, for every `d ≥ 3` and every supercritical `p < 1`. It has no hypothesis from the
literature. At `p = 1` Theorem 1.1 is false, so `p < 1` is needed. The range of `p` is
non-empty because `p_c(d) < 1` for `d ≥ 2` (not proved in this file). -/
def RapidDecayResult : Prop :=
  ∀ (d : ℕ) [NeZero d], 3 ≤ d → ∀ p : unitInterval,
    criticalProbability d < (p : ℝ) → (p : ℝ) < 1 →
      FastDecayFiniteSupport d p ∧ OrthogonalFiniteSupport d p ∧ Sensitivity d p ∧
      LevelSets d p ∧ RateIsSharp d p ∧ PrintedFastDecayProblemFalse d p ∧
      PrintedLevelSetProblemFalse d p

end RigidityDecay
