/-
From the Carleman estimate to the theorem: statements only (`def ... : Prop`). The constants of a
statement depend only on what is quantified before them.

Duality          abstract graph
SourceBound      the source of the equation
SmallSolutions   from the two above and the Carleman estimate
BallCount        the density bound gives many points in a ball
DensityFromCount positive lower density
CoreAssembly     the theorem on one graph
HeatAS           the first input gives the heat kernel bound almost surely
DensityAS        the second input gives the density bound almost surely
Assembly         the theorem and the printed problem
-/
import RigidityAllD.Statements

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Topology Classical

namespace RigidityAllD

/-- `Δ` on a locally finite graph. `componentLaplacian K` is `graphLap (componentGraph K)` by
definition. -/
def graphLap {V : Type} (G : SimpleGraph V) [G.LocallyFinite] (u : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ G.neighborFinset x, (u y - u x)

/-- An estimate `‖w v / ρ‖ ≤ C ‖w Δv‖` for finitely supported `v` solves `Δu = f` with
`‖u / w‖ ≤ C ‖ρ f / w‖`. It is used with `w = e^Φ` and `ρ` a power of the radius. -/
def Duality : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [G.LocallyFinite] (w ρ : V → ℝ),
    (∀ x, 0 < w x) → (∀ x, 0 < ρ x) → ∀ C : ℝ, 0 ≤ C →
    (∀ v : V → ℝ, (Function.support v).Finite →
      Real.sqrt (∑' x, (w x * v x / ρ x) ^ 2) ≤
        C * Real.sqrt (∑' x, (w x * graphLap G v x) ^ 2)) →
    ∀ f : V → ℝ, (Function.support f).Finite →
      ∃ u : V → ℝ, (∀ x, graphLap G u x = f x) ∧ Summable (fun x => (u x / w x) ^ 2) ∧
        Real.sqrt (∑' x, (u x / w x) ^ 2) ≤
          C * Real.sqrt (∑' x, (ρ x * f x / w x) ^ 2)

/-- `χ = 1_{B_L(0) ∩ K}`. -/
def ballIndicator {d : ℕ} {ω : Configuration d} (K : OpenComponent ω) (L : ℕ) : K → ℝ :=
  fun x => if ‖pos x‖ ≤ (L : ℝ) then 1 else 0

/-- The source `f = Δχ` lives near the sphere of radius `L`, where the weight is large. -/
def SourceBound : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ P : WeightParams, Geometry d P → ∃ (C : ℝ) (L₁ : ℕ), 0 < C ∧
    ∀ (ω : Configuration d) (K : OpenComponent ω) (L : ℕ), IsDyadic L → L₁ ≤ L →
      (Function.support (ballIndicator K L)).Finite ∧
      (Function.support (componentLaplacian K (ballIndicator K L))).Finite ∧
      Real.sqrt (∑' x : K, (radius L (pos x) ^ (2 - 3 / 16 : ℝ) *
          componentLaplacian K (ballIndicator K L) x / Real.exp (Phi P L (pos x))) ^ 2) ≤
        C * (L : ℝ) ^ (d + 2) * Real.exp (-(bHigh * (L : ℝ) ^ (1 / 8 : ℝ)))

/-- The conclusion of `SmallSolutions`: a harmonic function which is at least `1/2` near the origin
and small on the distant balls, on every component satisfying the two bounds. -/
def SmallSolutions (d : ℕ) (P : WeightParams) : Prop :=
  ∀ θ κ C₀ : ℝ, 0 < θ → 0 < κ → 0 < C₀ → ∃ L₁ : ℕ,
    ∀ (ω : Configuration d) (K : OpenComponent ω) (L : ℕ), IsDyadic L → L₁ ≤ L →
      (∀ R : ℕ, IsDyadic R → L ≤ R → HeatBound K θ κ C₀ R ∧ DensityBound K θ R) →
      ∃ h : K → ℝ, IsHarmonic K h ∧
        (∀ x : K, ‖pos x‖ ≤ (L : ℝ) / 4 → 1 / 2 ≤ h x) ∧
        (∀ T : ℕ, IsDyadic T → 16 * L ≤ T → ∀ x : K,
          ‖pos x - (T : ℝ) • basis d 0‖ ≤ P.ε / 2 * T →
            |h x| ≤ Real.exp (-(T : ℝ) ^ (1 / 8 : ℝ)))

/-- Small solutions, from duality, the source bound and the Carleman estimate. -/
def SmallSolutionsPiece : Prop :=
  Duality → SourceBound → ∀ d : ℕ, 2 ≤ d → ∀ P : WeightParams, P.Admissible → Geometry d P →
    CarlemanOnGraph d P → SmallSolutions d P

/-- By packing whole cubes of side about `R^{1/2}`, the density bound gives `≳ R^d` points of the
component in every ball of radius `a R` with centre in `B_{2R}`. -/
def BallCount : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ a θ : ℝ, 0 < a → a ≤ 1 → 0 < θ → ∃ (c : ℝ) (R₁ : ℕ), 0 < c ∧
    ∀ (ω : Configuration d) (K : OpenComponent ω) (R : ℕ), IsDyadic R → R₁ ≤ R →
      DensityBound K θ R → ∀ z : Rd d, ‖z‖ ≤ 2 * R →
        c * (R : ℝ) ^ d ≤
          ((K.supp ∩ {y : Vertex d | ‖latticeEuclideanEmbedding y - z‖ ≤ a * R}).ncard : ℝ)

/-- `≳ T^d` points in every distant ball give positive lower density. -/
def DensityFromCount : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ a c : ℝ, 0 < a → a < 1 → 0 < c →
    ∀ (ω : Configuration d) (K : OpenComponent ω) (T₀ : ℕ),
      (∀ T : ℕ, IsDyadic T → T₀ ≤ T →
        c * (T : ℝ) ^ d ≤ (({x : K | ‖pos x - (T : ℝ) • basis d 0‖ ≤ a * T}).ncard : ℝ)) →
      PositiveDensity K (farBalls K a T₀)

/-- The theorem for one graph, with `a = ε/2` and `c = 1`. -/
def DeterministicCore : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ P : WeightParams, P.Admissible → Geometry d P → CarlemanOnGraph d P →
    ∀ θ κ C₀ : ℝ, 0 < θ → 0 < κ → 0 < C₀ → ∃ L₁ : ℕ,
      ∀ (ω : Configuration d) (K : OpenComponent ω) (L : ℕ), IsDyadic L → L₁ ≤ L →
        (∀ R : ℕ, IsDyadic R → L ≤ R → HeatBound K θ κ C₀ R ∧ DensityBound K θ R) →
        ∃ h : K → ℝ, IsHarmonic K h ∧ (∃ x y, h x ≠ h y) ∧
          (∀ T : ℕ, IsDyadic T → 16 * L ≤ T → ∀ x : K,
            ‖pos x - (T : ℝ) • basis d 0‖ ≤ P.ε / 2 * T →
              |h x| ≤ Real.exp (-(T : ℝ) ^ (1 / 8 : ℝ))) ∧
          PositiveDensity K (farBalls K (P.ε / 2) (16 * L))

/-- Nonconstancy and density on one graph. -/
def CoreAssembly : Prop :=
  (∀ d : ℕ, 2 ≤ d → ∀ P : WeightParams, P.Admissible → Geometry d P → CarlemanOnGraph d P →
      SmallSolutions d P) →
    BallCount → DensityFromCount → DeterministicCore

/-- The first input gives the heat kernel bound almost surely, by a union bound over starting points
and dyadic scales. -/
def HeatAS : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → DarioGuHeatKernelD d → ∀ p : unitInterval,
    criticalProbability d < (p : ℝ) → (p : ℝ) < 1 → 0 < theta d p →
      ∃ κ C₀ : ℝ, 0 < κ ∧ 0 < C₀ ∧
        ∀ᵐ ω ∂latticeBondLaw d p, ∀ hu : HasUniqueInfiniteOpenComponent ω, ∃ R₁ : ℕ,
          ∀ R : ℕ, IsDyadic R → R₁ ≤ R →
            HeatBound (uniqueInfiniteComponent hu) (theta d p) κ C₀ R

/-- The second input gives the density bound almost surely, by Markov's inequality and a union
bound. -/
def DensityAS : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ClusterDensityConcentrationInput → ∀ p : unitInterval,
    criticalProbability d < (p : ℝ) → (p : ℝ) < 1 → 0 < theta d p →
      ∀ᵐ ω ∂latticeBondLaw d p, ∀ hu : HasUniqueInfiniteOpenComponent ω, ∃ R₁ : ℕ,
        ∀ R : ℕ, IsDyadic R → R₁ ≤ R →
          DensityBound (uniqueInfiniteComponent hu) (theta d p) R

/-- The theorem and the failure of the printed problem. -/
def Assembly : Prop :=
  CarlemanSide → DeterministicCore → HeatAS → DensityAS → MainTheorem

end RigidityAllD
