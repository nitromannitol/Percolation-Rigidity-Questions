/-
The pieces of `OrthogonalNull` (Theorem 1.2 for a fixed finite set):
exact statements. Definitions and `def ... : Prop` only; nothing is proved in this file.

Every piece is to be proved for `3 ≤ d`, and for `criticalProbability d < p < 1` where `p`
occurs. A piece without a measure is deterministic: it holds for every configuration.

Three choices of form.
* The space `W ⊂ A_m^*` of gradient functionals is always the span of the evaluations at a finite set `D`
  . That the gradient functional of `e` lies in that span is written without the dual space:
  every `q ∈ A_m` which vanishes on `D` has the same value at the two ends of `e` (`Blocked`).
* The good event concerns one configuration. The configurations with one changed bond are
  treated in the root, by the bounded change of probability; so the probability of the bad event
  must tend to zero even after multiplication by `R^d` (`ScalesSmall`, from the same tail bound).
* The two counts are not shown to be measurable. Only the event that a closed bond is blocked
  and steep is measurable up to a null set (`BlockedMeasurable`); the root uses outer measure for
  the rest, and an inequality instead of an identity between the two counts.
-/
import RapidDecay.Pieces
import PercolationClusterHomogenization.Proofs.Regularity.ComponentPolynomialRegularity

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology Classical

namespace RigidityDecay

open LatticeProb.Percolation Rigidity.Proofs.Regularity

variable {d : ℕ} {ω : Configuration d}

/-! ### Definitions -/

/-- Euclidean distance of two vertices. -/
noncomputable def vdist (x y : Vertex d) : ℝ :=
  dist (latticeEuclideanEmbedding x) (latticeEuclideanEmbedding y)

/-- `T_R = (log (2 + R))^A`. -/
noncomputable def scaleT (A R : ℝ) : ℝ := Real.log (2 + R) ^ A

/-- What a bound `T` on the minimal scale at `z` gives: the estimates about the centre `z` at all
radii `r ≥ T`. `dense` is the lower bound for the number of vertices, `lift` is the approximation
of harmonic polynomials by harmonic functions in degree `m` (Armstrong and Dario), `const` is the
regularity of order zero for functions which are harmonic everywhere (Armstrong and Dario), and
`plane` bounds the oscillation of the corrector (Dario and Gu). -/
structure EstimatesAt (C : OpenComponent ω) (m : ℕ) (δ K κ : ℝ) (z : Vertex d) (T : ℝ) :
    Prop where
  dense : ∀ r : ℝ, T ≤ r → κ * r ^ d ≤ ((componentEuclideanBall C z r).card : ℝ)
  lift : ∀ P ∈ harmonicPolynomials d m, ∃ q ∈ harmonicGrowthSpace C m, ∀ r : ℝ, T ≤ r →
    componentBallL2 C z r (q - restrictContinuumPolynomial C P) ≤
      K * r ^ (-δ) * continuumBallSeminorm (latticeEuclideanEmbedding z) r (continuumPolynomial P)
  const : ∀ v : C → ℝ, (∀ x, componentLaplacian C v x = 0) → ∀ s : ℝ, 2 * T ≤ s →
    ∃ c : ℝ, ∀ r : ℝ, T ≤ r → r ≤ s / 2 →
      componentBallL2 C z r (fun x => v x - c) ≤ K * (r / s) * componentBallL2 C z s v
  plane : ∀ (q : Fin d → ℝ) (l : C → ℝ), IsCorrectedPlane C q l → ∀ r : ℝ, T ≤ r →
    ∀ x ∈ componentEuclideanBall C z r, ∀ y ∈ componentEuclideanBall C z r,
      |(l x - componentSlope C q x) - (l y - componentSlope C q y)| ≤
        K * (∑ i, |q i|) * r ^ (1 / 2 : ℝ)

/-- The good event for one configuration: the estimates hold about every vertex of
`B_(10R)` from the scale `T_R` on. -/
def GoodAt (m : ℕ) (A δ K κ R : ℝ) (ω : Configuration d) : Prop :=
  ∃ h : HasUniqueInfiniteOpenComponent ω, ∀ z : Vertex d, vdist z 0 < 10 * R →
    EstimatesAt (uniqueInfiniteComponent h) m δ K κ z (scaleT A R)

/-- `e` goes one step in a coordinate direction. The bond may be open or closed. -/
def IsStep {C : OpenComponent ω} (e : C × C) : Prop :=
  ∃ i : Fin d, e.2.val = e.1.val + Pi.single i 1

/-- Some harmonic coordinate changes by at least `t` across `e`. -/
def Steep {C : OpenComponent ω} (Φ : Fin d → C → ℝ) (t : ℝ) (e : C × C) : Prop :=
  ∃ i, t ≤ |Φ i e.1 - Φ i e.2|

/-- `e` is blocked by `D` at order `m`: each `q ∈ A_m` vanishing at the points of `D` in the cluster
takes equal values at the two ends of `e`. By linear algebra this means that `q ↦ q e.2 - q e.1` is
a combination of the maps `q ↦ q z` with `z ∈ D`. -/
def Blocked (C : OpenComponent ω) (m : ℕ) (D : Finset (Vertex d)) (e : C × C) : Prop :=
  ∀ q ∈ harmonicGrowthSpace C m, (∀ z : C, z.val ∈ D → q z = 0) → q e.1 = q e.2

/-- The directed bonds with base point in the open ball of radius `R` about 0, with both ends in
`C`, and with the property `Q`. -/
def bondsWith (C : OpenComponent ω) (R : ℝ) (Q : C × C → Prop) : Set (Vertex d × Fin d) :=
  {a | vdist a.1 0 < R ∧ ∃ e : C × C, e.1.val = a.1 ∧ e.2.val = a.1 + Pi.single a.2 1 ∧ Q e}

/-- The bond from `x` in direction `i` is closed, both ends are in the infinite component, the
harmonic coordinates change by at least `t` across it, and it is blocked by `D`. -/
def blockedEvent (m : ℕ) (t : ℝ) (D : Finset (Vertex d)) (a : Vertex d × Fin d) :
    Set (Configuration d) :=
  {ω | ω (dirBond a.1 a.2) = false ∧ ∃ h : HasUniqueInfiniteOpenComponent ω,
    ∃ e : uniqueInfiniteComponent h × uniqueInfiniteComponent h,
      e.1.val = a.1 ∧ e.2.val = a.1 + Pi.single a.2 1 ∧
      (∀ Φ, IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ → Steep Φ t e) ∧
      Blocked (uniqueInfiniteComponent h) m D e}

/-- Derivative of a polynomial at `x` in the direction `v`. -/
noncomputable def polyGrad (P : MvPolynomial (Fin d) ℝ) (x v : Fin d → ℝ) : ℝ :=
  ∑ k, MvPolynomial.eval x (MvPolynomial.pderiv k P) * v k

/-- The bounds on the polynomial on `B_(2s)(z₀)`: `|P| ≤ Ks`, `|∇P| ≤ K`, and the second-order Taylor
bound which follows from `|∇²P| ≤ K/s`. -/
def PolyBound (K s : ℝ) (z₀ : Vertex d) (P : MvPolynomial (Fin d) ℝ) : Prop :=
  ∀ y : EuclideanSpace ℝ (Fin d), ‖y - latticeEuclideanEmbedding z₀‖ < 2 * s →
    |MvPolynomial.eval (fun k => y k) P| ≤ K * s ∧
    (∀ k, |MvPolynomial.eval (fun k => y k) (MvPolynomial.pderiv k P)| ≤ K) ∧
    ∀ x : EuclideanSpace ℝ (Fin d), ‖x - latticeEuclideanEmbedding z₀‖ < 2 * s →
      |MvPolynomial.eval (fun k => y k) P - MvPolynomial.eval (fun k => x k) P -
          polyGrad P (fun k => x k) (fun k => y k - x k)| ≤ K * ‖y - x‖ ^ 2 / s

/-! ### The scales -/

/-- M1. The tail of the minimal scale at the origin. -/
def EstimatesTailOrigin (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ m : ℕ, ∃ δ K κ s θ : ℝ, 0 < δ ∧ 0 < K ∧ 0 < κ ∧ 0 < s ∧ 0 < θ ∧ ∀ T : ℝ, 1 ≤ T →
    latticeBondLaw d p {ω | ¬ ∃ h : HasUniqueInfiniteOpenComponent ω,
        EstimatesAt (uniqueInfiniteComponent h) m δ K κ 0 T} ≤
      ENNReal.ofReal (θ * Real.exp (-(T / θ) ^ s))

/-- M2. The estimates about `z` are the estimates about 0 for the translated configuration. -/
def EstimatesTranslate (d : ℕ) : Prop :=
  ∀ (ω : Configuration d) (z : Vertex d) (h : HasUniqueInfiniteOpenComponent ω)
    (h' : HasUniqueInfiniteOpenComponent (configurationTranslation (-z) ω))
    (m : ℕ) (δ K κ T : ℝ), 0 < κ → 0 < T →
    EstimatesAt (uniqueInfiniteComponent h') m δ K κ 0 T →
      EstimatesAt (uniqueInfiniteComponent h) m δ K κ z T

/-- M3. The lemma on the scales in the form used here. From M1 and M2 by the union bound. -/
def ScalesSmall (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ m : ℕ, ∃ A δ K κ : ℝ, 0 < A ∧ 0 < δ ∧ 0 < K ∧ 0 < κ ∧
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ) ^ d) *
      latticeBondLaw d p {ω | ¬ GoodAt m A δ K κ n ω}) atTop (𝓝 0)

/-! ### Interpolation with harmonic polynomials -/

/-- M4. Harmonic polynomials of degree `m` with prescribed gradients at `m` separated
points. Nothing random occurs. `‖V i‖` is the maximum norm. -/
def HarmonicInterpolation (d : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ (s η : ℝ) (z₀ : Vertex d) (z : Fin m → Vertex d) (V : Fin m → Fin d → ℝ),
      0 < s → 0 < η → (∀ j, vdist (z j) z₀ < s) →
      (∀ i j, i ≠ j → η * s ≤ vdist (z i) (z j)) →
      ∃ P : Fin m → MvPolynomial (Fin d) ℝ,
        (∀ i, P i ∈ harmonicPolynomials d m) ∧
        (∀ i, PolyBound K s z₀ (P i)) ∧
        (∀ i j, j ≠ i → ∀ v, polyGrad (P i) (fun k => (z j k : ℝ)) v = 0) ∧
        ∀ i, c * η ^ (m - 1) * ‖V i‖ ≤ |polyGrad (P i) (fun k => (z i k : ℝ)) (V i)|

/-- M5. A harmonic function close to a polynomial on a ball of radius `2s` has, across
an edge in that ball, nearly the increment which the polynomial predicts. -/
def LocalComparison (d : ℕ) : Prop :=
  ∀ (m : ℕ) (δ K κ K₁ : ℝ), 0 < δ → 0 < K → 0 < κ → 0 < K₁ →
    ∃ σ C₁ K₂ T₀ : ℝ, 0 < σ ∧ 0 < C₁ ∧ 0 < K₂ ∧ 2 ≤ T₀ ∧
      ∀ (ω : Configuration d) (C : OpenComponent ω) (Φ : Fin d → C → ℝ),
        IsHarmonicCoordinates C Φ → ∀ T s : ℝ, T₀ ≤ T → T ^ C₁ ≤ s →
        ∀ (z₀ : Vertex d) (e : C × C), IsStep e → vdist e.1.val z₀ < s →
          EstimatesAt C m δ K κ e.1.val T →
          ∀ P : MvPolynomial (Fin d) ℝ, PolyBound K₁ s z₀ P →
          ∀ q : C → ℝ, (∀ x, componentLaplacian C q x = 0) →
            componentBallL2 C z₀ (2 * s) (q - restrictContinuumPolynomial C P) ≤
              K₁ * s ^ (1 - δ) →
            |(q e.1 - q e.2) - polyGrad P (fun k => (e.1.val k : ℝ))
                (fun k => Φ k e.1 - Φ k e.2)| ≤ K₂ * T ^ (d + 1) * s ^ (-σ)

/-- M6. The gradient functionals of `m` steep edges at large mutual distances
are linearly independent on `A_m`. From M4 and M5. -/
def InterpIndependent (d : ℕ) : Prop :=
  ∀ (m b : ℕ) (δ K κ : ℝ), 1 ≤ m → 0 < δ → 0 < K → 0 < κ →
    ∃ ε C₁ T₀ : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < C₁ ∧ 1 ≤ T₀ ∧
      ∀ (ω : Configuration d) (C : OpenComponent ω) (Φ : Fin d → C → ℝ),
        IsHarmonicCoordinates C Φ → ∀ T s : ℝ, T₀ ≤ T → T ^ C₁ ≤ s →
        ∀ z₀ : Vertex d, (∀ z : Vertex d, vdist z z₀ ≤ s → EstimatesAt C m δ K κ z T) →
        ∀ e : Fin m → C × C, (∀ j, IsStep (e j)) → (∀ j, vdist (e j).1.val z₀ < s) →
          (∀ i j, i ≠ j → s ^ (1 - ε) ≤ vdist (e i).1.val (e j).1.val) →
          (∀ j, Steep Φ (T ^ b)⁻¹ (e j)) →
          ∃ q : Fin m → C → ℝ, (∀ i, q i ∈ harmonicGrowthSpace C m) ∧
            (Matrix.of fun i j => q i (e j).1 - q i (e j).2).det ≠ 0

/-- M7. A set of vertices of `B_(2R)` which at every scale between a power of
`log R` and `4R` has fewer than `m` points at relative distance `s^(-ε)` has at most a power of
`log R` elements. Nothing random occurs. -/
def CoverCount (d : ℕ) : Prop :=
  ∀ (m : ℕ) (ε A : ℝ), 1 ≤ m → 0 < ε → ε < 1 → 0 < A → ∃ B R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
    ∀ Z : Finset (Vertex d), (∀ z ∈ Z, vdist z 0 < 2 * R) →
      (∀ z₀ ∈ Z, ∀ s : ℝ, scaleT A R ≤ s → s ≤ 4 * R → ∀ Y ⊆ Z,
        (∀ y ∈ Y, vdist y z₀ < s) →
        (∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → s ^ (1 - ε) ≤ vdist y y') → Y.card < m) →
      (Z.card : ℝ) ≤ Real.log (2 + R) ^ B

/-- M8, the interpolation lemma. From M6 and M7. -/
def InterpCount (d : ℕ) : Prop :=
  ∀ (m b : ℕ) (A δ K κ : ℝ), 1 ≤ m → 0 < A → 0 < δ → 0 < K → 0 < κ →
    ∃ B R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
      ∀ (ω : Configuration d) (C : OpenComponent ω) (Φ : Fin d → C → ℝ),
        IsHarmonicCoordinates C Φ →
        (∀ z : Vertex d, vdist z 0 < 10 * R → EstimatesAt C m δ K κ z (scaleT A R)) →
        ∀ D : Finset (Vertex d), D.card < m →
          ((bondsWith C (2 * R) fun e =>
            Steep Φ (scaleT A R ^ b)⁻¹ e ∧ Blocked C m D e).ncard : ℝ) ≤
              Real.log (2 + R) ^ B

/-! ### Paths of nonzero gradient -/

/-- M9: a path of nonzero gradient to infinity. -/
def PathInfinite (d : ℕ) : Prop :=
  ∀ (ω : Configuration d) (C : OpenComponent ω) (f u : C → ℝ), (Function.support f).Finite →
    IsPotential C f u → ¬ (Function.support u).Finite →
      ∃ γ : ℕ → C, Function.Injective γ ∧ f (γ 0) ≠ 0 ∧
        ∀ n, (componentGraph C).Adj (γ n) (γ (n + 1)) ∧ u (γ n) ≠ u (γ (n + 1))

/-- M10: such a path has many steep bonds. `R₀` depends on the finite set `D` and on the constants, not on the
configuration and not on the source. From M9. -/
def PathCount (d : ℕ) : Prop :=
  ∀ (m : ℕ) (A δ K κ : ℝ), 0 < A → 0 < δ → 0 < K → 0 < κ →
    ∃ c : ℝ, 0 < c ∧ ∀ D : Finset (Vertex d), ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
      ∀ (ω : Configuration d) (C : OpenComponent ω) (Φ : Fin d → C → ℝ),
        IsHarmonicCoordinates C Φ →
        (∀ z : Vertex d, vdist z 0 < 10 * R → EstimatesAt C m δ K κ z (scaleT A R)) →
        ∀ f u : C → ℝ, (∀ x, f x ≠ 0 → x.val ∈ D) → IsPotential C f u →
          ¬ (Function.support u).Finite →
          c * R / scaleT A R ≤ ((bondsWith C R fun e =>
            (componentGraph C).Adj e.1 e.2 ∧ u e.1 ≠ u e.2 ∧
              Steep Φ (scaleT A R ^ d)⁻¹ e).ncard : ℝ)

/-! ### Closing one edge -/

/-- M11. If the potential of a source supported in `D` and orthogonal to `A_m`, and some harmonic
coordinate, are not constant across the open edge `e`, then after closing `e` the edge is blocked
by `D`, and the harmonic coordinates change across it at least as much as before. -/
def FlipBlocked (d : ℕ) : Prop :=
  ∀ (ω : Configuration d) (h : HasUniqueInfiniteOpenComponent ω)
    (e : uniqueInfiniteComponent h × uniqueInfiniteComponent h) (i : Fin d),
    (openGraph ω).Adj e.1.val e.2.val → e.2.val = e.1.val + Pi.single i 1 →
    ∀ h' : HasUniqueInfiniteOpenComponent (flipBond ω (dirBond e.1.val i)),
      PlanesAt (uniqueInfiniteComponent h) → PlanesAt (uniqueInfiniteComponent h') →
      (∀ g : uniqueInfiniteComponent h' → ℝ, (Function.support g).Finite →
        ∃ v, IsPotential (uniqueInfiniteComponent h') g v) →
      ∀ Φ, IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ → ∀ t : ℝ, 0 < t → Steep Φ t e →
      ∀ (m : ℕ) (D : Finset (Vertex d)) (f : Vertex d → ℝ) (u : uniqueInfiniteComponent h → ℝ),
        (∀ z ∈ D, z ∈ (uniqueInfiniteComponent h).supp) → (∀ x, x ∉ D → f x = 0) →
        (∀ q ∈ harmonicGrowthSpace (uniqueInfiniteComponent h) m,
          (∑ᶠ x : uniqueInfiniteComponent h, f x.val * q x) = 0) →
        IsPotential (uniqueInfiniteComponent h) (fun x => f x.val) u → u e.1 ≠ u e.2 →
        ∃ e' : uniqueInfiniteComponent h' × uniqueInfiniteComponent h',
          e'.1.val = e.1.val ∧ e'.2.val = e.2.val ∧
          (∀ Φ', IsHarmonicCoordinates (uniqueInfiniteComponent h') Φ' → Steep Φ' t e') ∧
          Blocked (uniqueInfiniteComponent h') m D e'

/-! ### Measurability -/

/-- M12. Membership in `A_m` through a bound on the sums of squares, with one constant for all
integer radii. For almost every configuration. -/
def GrowthSpaceBound (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
    ∀ (m : ℕ) (u : uniqueInfiniteComponent h → ℝ),
      u ∈ harmonicGrowthSpace (uniqueInfiniteComponent h) m ↔
        (∀ x, componentLaplacian (uniqueInfiniteComponent h) u x = 0) ∧
          ∃ M : ℝ, ∀ n : ℕ,
            ∑ x ∈ componentEuclideanBall (uniqueInfiniteComponent h) 0 (n + 1), u x ^ 2 ≤
              M * ((n : ℝ) + 1) ^ (2 * m + d)

/-- The pairs of a configuration and a set `S` of vertices for which there is a function which
vanishes off `S` and on `D`, is harmonic at the vertices of `S`, has the growth bound with the
constant `M`, and changes by 1 across the bond `a`. -/
def feasibleSet (m : ℕ) (M : ℝ) (D : Finset (Vertex d)) (a : Vertex d × Fin d) :
    Set (Configuration d × (Vertex d → Bool)) :=
  {w | ∃ q : Vertex d → ℝ,
    (∀ y, w.2 y = false → q y = 0) ∧ (∀ y ∈ D, q y = 0) ∧
    (∀ y, w.2 y = true → ∑ j : Fin d,
      ((if w.1 (dirBond y j) = true then q (y + Pi.single j 1) - q y else 0) +
        (if w.1 (dirBond (y - Pi.single j 1) j) = true then q (y - Pi.single j 1) - q y
          else 0)) = 0) ∧
    (∀ n : ℕ, ∑ y ∈ (finite_latticeEuclideanBall (0 : Vertex d) ((n : ℝ) + 1)).toFinset,
      q y ^ 2 ≤ M * ((n : ℝ) + 1) ^ (2 * m + d)) ∧
    q a.1 - q (a.1 + Pi.single a.2 1) = 1}

/-- M13. That set is closed, by compactness: it is the projection of a closed set along a compact
product of intervals. Nothing random occurs. -/
def FeasibleClosed (d : ℕ) : Prop :=
  ∀ (m : ℕ) (M : ℝ) (D : Finset (Vertex d)) (a : Vertex d × Fin d),
    IsClosed (feasibleSet m M D a)

/-- M14. From M12, M13, `PlaneInput` and the measurable increments of the corrected planes. -/
def BlockedMeasurable (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ (m : ℕ) (t : ℝ) (D : Finset (Vertex d)) (a : Vertex d × Fin d),
    NullMeasurableSet (blockedEvent m t D a) (latticeBondLaw d p)

/-- The pieces which the root uses; M1, M2, M4-M7, M9, M12 and M13 are used in the proofs of M3,
M8, M10 and M14. -/
structure MomentPieces (d : ℕ) [NeZero d] (p : unitInterval) : Prop where
  scales : ScalesSmall d p
  interp : InterpCount d
  path : PathCount d
  flipBlocked : FlipBlocked d
  measurable : BlockedMeasurable d p

end RigidityDecay
