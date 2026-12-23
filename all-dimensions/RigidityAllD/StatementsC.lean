/-
From the continuum to the cluster: statements only (definitions and `def ... : Prop`). Nothing is
proved here. The common definitions are in `Statements.lean`.

Every statement has its constants behind `∃`, after `d`, the weight constant `Cw`, `θ`, `κ`, `C₀`,
and before `ω`, the component `K`, the scales `L`, `R` and the function `v`.
-/
import RigidityAllD.Statements

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Topology Classical Laplacian

namespace RigidityAllD

variable {d : ℕ}

/-! ## Objects -/

/-- What the estimates on the cluster use of the weight at one scale: the bounds of `WeightRegular`
at this `L`, `R`. Here `Cw` is one constant for the size and for the slope. -/
structure WeightAt (Φ : Rd d → ℝ) (Cw : ℝ) (L R : ℕ) : Prop where
  cont : Continuous Φ
  bound : ∀ x ∈ annulus d L R 4, |Φ x| ≤ Cw * tau R
  lip : ∀ x ∈ annulus d L R 4, ∀ y ∈ annulus d L R 4,
    |Φ x - Φ y| ≤ Cw * ‖x - y‖ / scale R

/-- `‖f‖_{ℓ²(A ∩ K)}`. For a bounded `A` this is a finite sum. -/
def normK {ω : Configuration d} {K : OpenComponent ω} (A : Set (Rd d)) (f : K → ℝ) : ℝ :=
  Real.sqrt (∑' x : K, Set.indicator {x : K | pos x ∈ A} (fun x => f x ^ 2) x)

/-- `1_A v`; `v_R` is `cut (annulus d L R 4) v`. -/
def cut {ω : Configuration d} {K : OpenComponent ω} (A : Set (Rd d)) (v : K → ℝ) : K → ℝ :=
  Set.indicator {x : K | pos x ∈ A} v

/-- `P_t f (x)`, written with the kernel. A finite sum if `f` has finite support. -/
def heatOp {ω : Configuration d} (K : OpenComponent ω) (t : ℝ) (f : K → ℝ) (x : K) : ℝ :=
  ∑' y : K, openHeatD ω t x.val y.val * f y

/-- `G_t f (z) = θ⁻¹ ∑_y g_t(z - y) f(y)`. -/
def gaussOp {ω : Configuration d} (K : OpenComponent ω) (θ κ t : ℝ) (f : K → ℝ) (z : Rd d) : ℝ :=
  θ⁻¹ * ∑' y : K, gaussianHeatD d (2 * κ) t (z - pos y) * f y

/-- `s⁻² ∫_{s²}^{2s²} g_t(w) dt`. -/
def avgKernel (d : ℕ) (κ s : ℝ) (w : Rd d) : ℝ :=
  (s ^ 2)⁻¹ * ∫ t in s ^ 2..2 * s ^ 2, gaussianHeatD d (2 * κ) t w

/-- The smoothed function `U`, written as a sum of translates of the averaged kernel. For `f` of
finite support this is the time average of `G_t f`. -/
def smoothU {ω : Configuration d} (K : OpenComponent ω) (θ κ s : ℝ) (f : K → ℝ) (z : Rd d) : ℝ :=
  θ⁻¹ * ∑' y : K, avgKernel d κ s (z - pos y) * f y

/-! ## Tools which do not see the scales -/

/-- `Δ` is a bounded operator on `ℓ²(K)`, and the series kernel of `Statements` is the kernel of its
exponential. -/
def SemigroupPiece : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (ω : Configuration d) (K : OpenComponent ω),
    ∃ A : lp (fun _ : K => ℝ) 2 →L[ℝ] lp (fun _ : K => ℝ) 2,
      (∀ (f : lp (fun _ : K => ℝ) 2) (x : K),
        (A f : K → ℝ) x = componentLaplacian K (f : K → ℝ) x) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ (f : lp (fun _ : K => ℝ) 2) (x : K),
        HasSum (fun y : K => openHeatD ω t x.val y.val * (f : K → ℝ) y)
          ((NormedSpace.exp (t • A) f : K → ℝ) x)

/-- Schur's test: finitely many columns, any measure on the rows. -/
def SchurPiece : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] (μ : Measure X) (S : Finset Y) (h : X → Y → ℝ)
    (B₁ B₂ : ℝ), 0 ≤ B₁ → 0 ≤ B₂ → (∀ x y, 0 ≤ h x y) →
    (∀ y ∈ S, Integrable (fun x => h x y) μ) →
    (∀ x, ∑ y ∈ S, h x y ≤ B₁) → (∀ y ∈ S, ∫ x, h x y ∂μ ≤ B₂) →
    ∀ f : Y → ℝ, Integrable (fun x => (∑ y ∈ S, h x y * f y) ^ 2) μ ∧
      ∫ x, (∑ y ∈ S, h x y * f y) ^ 2 ∂μ ≤ B₁ * B₂ * ∑ y ∈ S, f y ^ 2

/-- Row and column sums of the Gaussian, on the lattice and on `ℝ^d`. -/
def GaussSumsPiece : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ c : ℝ, 0 < c → ∃ B : ℝ, 0 < B ∧ ∀ s : ℝ, 1 ≤ s → ∀ z : Rd d,
    (Summable (fun y : Vertex d =>
        Real.exp (-(‖z - latticeEuclideanEmbedding y‖ ^ 2 / (c * s ^ 2)))) ∧
      ∑' y : Vertex d, Real.exp (-(‖z - latticeEuclideanEmbedding y‖ ^ 2 / (c * s ^ 2))) ≤
        B * s ^ d) ∧
    (Integrable (fun x : Rd d => Real.exp (-(‖x - z‖ ^ 2 / (c * s ^ 2)))) ∧
      ∫ x : Rd d, Real.exp (-(‖x - z‖ ^ 2 / (c * s ^ 2))) ≤ B * s ^ d)

/-- Derivatives up to order three of `exp(-a|z|²)`, and its Laplacian. -/
def GaussDerivPiece : Prop :=
  ∀ (d : ℕ), ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → ∀ w : Rd d,
    (∀ j : ℕ, j ≤ 3 →
      ‖iteratedFDeriv ℝ j (fun z : Rd d => Real.exp (-a * ‖z‖ ^ 2)) w‖ ≤
        C * a ^ ((j : ℝ) / 2) * Real.exp (-a * ‖w‖ ^ 2 / 2)) ∧
    Δ (fun z : Rd d => Real.exp (-a * ‖z‖ ^ 2)) w =
      (4 * a ^ 2 * ‖w‖ ^ 2 - 2 * a * d) * Real.exp (-a * ‖w‖ ^ 2)

/-- The averaged kernel: smooth, Gaussian bounds, and `κ Δ k = s⁻² (g_{2s²} - g_{s²})`. -/
def AvgKernelPiece : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ κ : ℝ, 0 < κ → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ s : ℝ, 0 < s →
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (avgKernel d κ s) ∧
    (∀ j : ℕ, j ≤ 3 → ∀ w : Rd d,
      ‖iteratedFDeriv ℝ j (avgKernel d κ s) w‖ ≤
        C * (s ^ (d + j))⁻¹ * Real.exp (-(‖w‖ ^ 2 / (c * s ^ 2)))) ∧
    (∀ w : Rd d, κ * Δ (avgKernel d κ s) w =
      (s ^ 2)⁻¹ * (gaussianHeatD d (2 * κ) (2 * s ^ 2) w - gaussianHeatD d (2 * κ) (s ^ 2) w))

/-- The Davies estimate for the conjugated heat semigroup, with constant `2 d t λ²` in the exponent
of the norm; here squared. -/
def DaviesPiece : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (ω : Configuration d) (K : OpenComponent ω) (q : K → ℝ) (lam M : ℝ),
    0 ≤ lam → lam ≤ 1 → (∀ x, |q x| ≤ M) →
    (∀ x y : K, (componentGraph K).Adj x y → |q x - q y| ≤ lam) →
    ∀ f : K → ℝ, (Function.support f).Finite → ∀ t : ℝ, 0 ≤ t →
      Summable (fun x : K => (Real.exp (q x) * heatOp K t (fun y => Real.exp (-q y) * f y) x) ^ 2) ∧
      ∑' x : K, (Real.exp (q x) * heatOp K t (fun y => Real.exp (-q y) * f y) x) ^ 2 ≤
        Real.exp (4 * d * lam ^ 2 * t) * ∑' x : K, f x ^ 2

/-! ## Estimates at one scale which use the heat kernel bound -/

/-- The Gaussian smoothing against the heat flow of the cluster. -/
def HeatErr : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Cw θ κ C₀ : ℝ, 0 < Cw → 0 < θ → 0 < κ → 0 < C₀ →
    ∃ (C : ℝ) (R₁ : ℕ), 0 < C ∧ ∀ (Φ : Rd d → ℝ) (L R : ℕ), L ≤ R → R₁ ≤ R →
      WeightAt Φ Cw L R → ∀ (ω : Configuration d) (K : OpenComponent ω), HeatBound K θ κ C₀ R →
      ∀ v : K → ℝ, ∀ t : ℝ, scale R ^ 2 ≤ t → t ≤ 2 * scale R ^ 2 →
        normK (annulus d L R 3) (fun x : K => Real.exp (Φ (pos x)) *
            (gaussOp K θ κ t (cut (annulus d L R 4) v) (pos x) -
              heatOp K t (cut (annulus d L R 4) v) x)) ≤
          C * scale R ^ (-(1 / 2) : ℝ) *
            normK (annulus d L R 4) (fun x : K => Real.exp (Φ (pos x)) * v x)

/-- Sampling: majorants for the derivatives of the smoothed function. The supremum over the ball of
radius `ρ ≤ s` around `x` is replaced by a majorant `N x`. The heat kernel bound is not used. -/
def Sampling : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Cw θ κ : ℝ, 0 < Cw → 0 < θ → 0 < κ →
    ∃ (C : ℝ) (R₁ : ℕ), 0 < C ∧ ∀ (Φ : Rd d → ℝ) (L R : ℕ), L ≤ R → R₁ ≤ R →
      WeightAt Φ Cw L R → ∀ (ω : Configuration d) (K : OpenComponent ω) (v : K → ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (smoothU K θ κ (scale R) (cut (annulus d L R 4) v)) ∧
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ scale R → ∀ j : ℕ, j ≤ 3 → ∃ N : Rd d → ℝ, (∀ x, 0 ≤ N x) ∧
        (∀ x ∈ annulus d L R 3, ∀ z : Rd d, ‖z - x‖ ≤ ρ →
          ‖iteratedFDeriv ℝ j (smoothU K θ κ (scale R) (cut (annulus d L R 4) v)) z‖ ≤ N x) ∧
        IntegrableOn (fun x => (Real.exp (Φ x) * N x) ^ 2) (annulus d L R 3) ∧
        normL2 (annulus d L R 3) (fun x => Real.exp (Φ x) * N x) ≤
          C * (scale R ^ j)⁻¹ *
            normK (annulus d L R 4) (fun x : K => Real.exp (Φ (pos x)) * v x)

/-- The weighted heat flow. No input on the cluster is used. -/
def Flow : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Cw : ℝ, 0 < Cw →
    ∃ (C c : ℝ) (R₁ : ℕ), 0 < C ∧ 0 < c ∧ ∀ (Φ : Rd d → ℝ) (L R : ℕ), L ≤ R → R₁ ≤ R →
      WeightAt Φ Cw L R → ∀ (ω : Configuration d) (K : OpenComponent ω) (v : K → ℝ),
      ∀ t : ℝ, 0 ≤ t → t ≤ 2 * scale R ^ 2 →
        normK (annulus d L R 3) (fun x : K => Real.exp (Φ (pos x)) *
            heatOp K t (componentLaplacian K (cut (annulus d L R 4) v)) x) ≤
          C * normK (annulus d L R 4)
              (fun x : K => Real.exp (Φ (pos x)) * componentLaplacian K v x) +
            C * Real.exp (-c * tau R ^ 2) *
              normK (annulus d L R 4) (fun x : K => Real.exp (Φ (pos x)) * v x)

/-- Comparison of values. -/
def Values : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Cw θ κ C₀ : ℝ, 0 < Cw → 0 < θ → 0 < κ → 0 < C₀ →
    ∃ (C : ℝ) (R₁ : ℕ), 0 < C ∧ ∀ (Φ : Rd d → ℝ) (L R : ℕ), L ≤ R → R₁ ≤ R →
      WeightAt Φ Cw L R → ∀ (ω : Configuration d) (K : OpenComponent ω), HeatBound K θ κ C₀ R →
      ∀ v : K → ℝ,
        normK (annulus d L R 3) (fun x : K => Real.exp (Φ (pos x)) *
            (smoothU K θ κ (scale R) (cut (annulus d L R 4) v) (pos x) - v x)) ≤
          C * scale R ^ 2 * normK (annulus d L R 4)
              (fun x : K => Real.exp (Φ (pos x)) * componentLaplacian K v x) +
            C * (tau R)⁻¹ * normK (annulus d L R 4) (fun x : K => Real.exp (Φ (pos x)) * v x)

/-- Comparison of Laplacians. `Δ` is the Laplacian of `ℝ^d`, taken at the lattice points. -/
def Samples : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Cw θ κ C₀ : ℝ, 0 < Cw → 0 < θ → 0 < κ → 0 < C₀ →
    ∃ (C : ℝ) (R₁ : ℕ), 0 < C ∧ ∀ (Φ : Rd d → ℝ) (L R : ℕ), L ≤ R → R₁ ≤ R →
      WeightAt Φ Cw L R → ∀ (ω : Configuration d) (K : OpenComponent ω), HeatBound K θ κ C₀ R →
      ∀ v : K → ℝ,
        normK (annulus d L R 3) (fun x : K => Real.exp (Φ (pos x)) *
            Δ (smoothU K θ κ (scale R) (cut (annulus d L R 4) v)) (pos x)) ≤
          C * normK (annulus d L R 4)
              (fun x : K => Real.exp (Φ (pos x)) * componentLaplacian K v x) +
            C * (scale R ^ 2)⁻¹ * (tau R)⁻¹ *
              normK (annulus d L R 4) (fun x : K => Real.exp (Φ (pos x)) * v x)

/-! ## From lattice points to cubes and back -/

/-- Unit cubes around the vertices in `A_0`. No input on the cluster. -/
def CubeValues : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Cw : ℝ, 0 < Cw →
    ∃ (C : ℝ) (R₁ : ℕ), 0 < C ∧ ∀ (Φ : Rd d → ℝ) (L R : ℕ), L ≤ R → R₁ ≤ R →
      WeightAt Φ Cw L R → ∀ (ω : Configuration d) (K : OpenComponent ω) (U N : Rd d → ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) U → (∀ x, 0 ≤ N x) →
      (∀ x ∈ annulus d L R 1, ∀ z : Rd d, ‖z - x‖ ≤ Real.sqrt d → ‖fderiv ℝ U z‖ ≤ N x) →
      IntegrableOn (fun x => (Real.exp (Φ x) * N x) ^ 2) (annulus d L R 1) →
        normK (annulus d L R 0) (fun x : K => Real.exp (Φ (pos x)) * U (pos x)) ≤
          C * (normL2 (annulus d L R 1) (fun x => Real.exp (Φ x) * U x) +
            normL2 (annulus d L R 1) (fun x => Real.exp (Φ x) * N x))

/-- Triadic cubes of side `b = 3^m` meeting `A_2`; uses the density bound. It is applied with
`f = ΔU`. -/
def CubeLaplace : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Cw θ : ℝ, 0 < Cw → 0 < θ →
    ∃ (C : ℝ) (R₁ : ℕ), 0 < C ∧ ∀ (Φ : Rd d → ℝ) (L R : ℕ), L ≤ R → R₁ ≤ R →
      WeightAt Φ Cw L R → ∀ (ω : Configuration d) (K : OpenComponent ω), DensityBound K θ R →
      ∀ m : ℕ, Real.sqrt R ≤ (3 : ℝ) ^ m → (3 : ℝ) ^ m < 3 * Real.sqrt R →
      ∀ f N : Rd d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → (∀ x, 0 ≤ N x) →
      (∀ x ∈ annulus d L R 3, ∀ z : Rd d, ‖z - x‖ ≤ 2 * Real.sqrt d * (3 : ℝ) ^ m →
        ‖fderiv ℝ f z‖ ≤ N x) →
      IntegrableOn (fun x => (Real.exp (Φ x) * N x) ^ 2) (annulus d L R 3) →
        normL2 (annulus d L R 2) (fun x => Real.exp (Φ x) * f x) ≤
          C * (normK (annulus d L R 3) (fun x : K => Real.exp (Φ (pos x)) * f (pos x)) +
            (3 : ℝ) ^ m * normL2 (annulus d L R 3) (fun x => Real.exp (Φ x) * N x))

/-! ## One scale, then all scales -/

/-- The estimate at one scale, at every dyadic `R ≥ L`. -/
def PerScale (d : ℕ) (P : WeightParams) : Prop :=
  ∀ θ κ C₀ : ℝ, 0 < θ → 0 < κ → 0 < C₀ → ∃ (C : ℝ) (L₁ : ℕ), 0 < C ∧
    ∀ (ω : Configuration d) (K : OpenComponent ω) (L R : ℕ), IsDyadic L → IsDyadic R →
      L₁ ≤ L → L ≤ R → HeatBound K θ κ C₀ R → DensityBound K θ R → ∀ v : K → ℝ,
        (R : ℝ) ^ (-2 + 3 / 16 : ℝ) *
            normK (annulus d L R 0) (fun x : K => Real.exp (Phi P L (pos x)) * v x) ≤
          C * normK (annulus d L R 4)
              (fun x : K => Real.exp (Phi P L (pos x)) * componentLaplacian K v x) +
            C * (Real.sqrt (tau R))⁻¹ * (R : ℝ) ^ (-2 + 3 / 16 : ℝ) *
              normK (annulus d L R 4) (fun x : K => Real.exp (Phi P L (pos x)) * v x)

/-- The estimate at one scale follows from the passage back to the lattice points,
`LocalContinuum`, the passage to the cubes and the derivative of the Laplacian. -/
def PerScalePiece : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ P : WeightParams, P.Admissible → WeightRegular d P →
    LocalContinuum d P → PerScale d P

/-- Square, sum over dyadic `R ≥ L`, absorb. -/
def SumPiece : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ P : WeightParams, PerScale d P → CarlemanOnGraph d P

end RigidityAllD
