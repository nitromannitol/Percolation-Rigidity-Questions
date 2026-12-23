/-
The pieces of the proposition that zero gradients are rare and of the lemma on moments and decay:
exact statements. Definitions and `def ... : Prop` only; nothing is proved in this file.

Every piece is to be proved for `3 ≤ d`, and for `criticalProbability d < p < 1` where `p`
occurs. A piece without a measure is deterministic: it holds for every configuration.

The argument uses an expansion of the potential at infinity:
the leading term is a homogeneous polynomial `Q` of degree `k` over `|x|^(d-2+2k)`, where `k` is
the least degree of a harmonic function to which the source is not orthogonal.
-/
import RapidDecay.Pieces
import PercolationClusterHomogenization.Proofs.Regularity.ComponentPolynomialRegularity
import PercolationClusterHomogenization.Proofs.Regularity.HigherRegularityInputsAt

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology Classical

namespace RigidityDecay

open LatticeProb.Percolation Rigidity.Proofs.Regularity

variable {d : ℕ} {ω : Configuration d}

/-! ### Definitions -/

/-- Large-scale regularity about the origin: sampling of polynomials and, in every degree,
comparison of harmonic functions with harmonic polynomials, above one common radius. -/
def RegularAtOrigin (C : OpenComponent ω) : Prop :=
  ∃ X δ κ κ₀ : ℝ, ∃ K : ℕ → ℝ, 1 ≤ X ∧ 0 < δ ∧ 0 < κ ∧ 0 < κ₀ ∧ (∀ k, 0 < K k) ∧
    PolynomialSamplingDensity C X κ κ₀ ∧ ∀ k, ComponentPolynomialRegularityAt C k X δ (K k)

/-- The Green function with a far pole `x`, seen from the half ball, is `c₀ |x - y|^(2-d)` up to
`o(|x|^(2-d))`. -/
def GreenAsymptoticAt (C : OpenComponent ω) (c₀ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, ∀ x y : C, R₀ ≤ enorm' x → enorm' y ≤ enorm' x / 2 →
    ∀ g : C → ℝ, IsPotential C (Pi.single x (1 : ℝ)) g →
      |g y - c₀ *
          (‖latticeEuclideanEmbedding x.val - latticeEuclideanEmbedding y.val‖ ^ (d - 2))⁻¹| ≤
        ε * (enorm' x ^ (d - 2))⁻¹

/-- `Q(y) / |y|^(d-2+2k)`, homogeneous of degree `-(d-2+k)` when `Q` is homogeneous of degree
`k`. -/
noncomputable def limitFunction (Q : MvPolynomial (Fin d) ℝ) (k : ℕ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  MvPolynomial.eval (fun i => y i) Q / ‖y‖ ^ (d - 2 + 2 * k)

/-- The `i`-th partial derivative of `limitFunction Q k`, homogeneous of degree `-(d+k-1)`. -/
noncomputable def limitField (Q : MvPolynomial (Fin d) ℝ) (k : ℕ) (i : Fin d)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (‖y‖ ^ 2 * MvPolynomial.eval (fun j => y j) (MvPolynomial.pderiv i Q) -
      ((d - 2 + 2 * k : ℕ) : ℝ) * y i * MvPolynomial.eval (fun j => y j) Q) /
    ‖y‖ ^ (d + 2 * k)

/-- The oriented edges with base point in the annulus `ρR ≤ |x| < R`. -/
def annulusEdges (C : OpenComponent ω) (ρ R : ℝ) : Set (C × C) :=
  {e | e ∈ orientedEdges C ∧ ρ * R ≤ enorm' e.1 ∧ enorm' e.1 < R}

/-- The jump of the harmonic coordinates across an edge. -/
def coordJump {C : OpenComponent ω} (Φ : Fin d → C → ℝ) (e : C × C) : Fin d → ℝ :=
  fun j => Φ j e.1 - Φ j e.2

/-- The edges in direction `i` with base point in the box `N [a, b)` and nonzero jump in `S`. -/
def cellEdges (C : OpenComponent ω) (Φ : Fin d → C → ℝ) (i : Fin d) (a b : Fin d → ℚ)
    (S : Set (Fin d → ℝ)) (N : ℕ) : Set (C × C) :=
  {e | e ∈ orientedEdges C ∧ e.2.val = e.1.val + Pi.single i 1 ∧
    (∀ j, (N : ℝ) * (a j : ℝ) ≤ (e.1.val j : ℝ) ∧ (e.1.val j : ℝ) < (N : ℝ) * (b j : ℝ)) ∧
    coordJump Φ e ∈ S ∧ coordJump Φ e ≠ 0}

/-- The whole space and the half-open boxes with rational corners. -/
def cells (d : ℕ) : Set (Set (Fin d → ℝ)) :=
  insert Set.univ
    {S | ∃ a b : Fin d → ℚ, S = Set.univ.pi fun j => Set.Ico (a j : ℝ) (b j : ℝ)}

/-- The positions and jumps of the edges in direction `i` are asymptotically distributed as
Lebesgue measure times `μ i`. -/
def HasCellDensity (C : OpenComponent ω) (Φ : Fin d → C → ℝ)
    (μ : Fin d → Measure (Fin d → ℝ)) : Prop :=
  ∀ (i : Fin d) (a b : Fin d → ℚ), a ≤ b → ∀ S ∈ cells d,
    Tendsto (fun N : ℕ => ((cellEdges C Φ i a b S N).ncard : ℝ) / (N : ℝ) ^ d) atTop
      (𝓝 ((∏ j, ((b j : ℝ) - (a j : ℝ))) * (μ i S).toReal))

/-! ### The expansion at infinity -/

/-- R1. The Green function at large distances, with one constant for almost every
configuration. -/
def GreenAtInfinity (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
    GreenAsymptoticAt (uniqueInfiniteComponent h) c₀

/-- R2. Large-scale regularity holds about the origin almost surely. -/
def RegularAll (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
    RegularAtOrigin (uniqueInfiniteComponent h)

/-- R3. The Taylor polynomial `T x` of `y ↦ |x - y|^(2-d)` at `0`, and the form of its
coefficients of top degree. -/
def TaylorKernel (d : ℕ) : Prop :=
  ∀ k : ℕ, ∃ K : ℝ, 0 < K ∧ ∃ T : EuclideanSpace ℝ (Fin d) → MvPolynomial (Fin d) ℝ,
    (∀ x, x ≠ 0 → (T x).totalDegree ≤ k ∧ ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ ‖x‖ / 4 →
      |(‖x - y‖ ^ (d - 2))⁻¹ - MvPolynomial.eval (fun i => y i) (T x)| ≤
        K * (‖y‖ / ‖x‖) ^ (k + 1) * (‖x‖ ^ (d - 2))⁻¹) ∧
    ∀ m : Fin d →₀ ℕ, (∑ i, m i) = k →
      ∃ Q : MvPolynomial (Fin d) ℝ, Q.IsHomogeneous k ∧ ∀ x, x ≠ 0 →
        MvPolynomial.coeff m (T x) =
          MvPolynomial.eval (fun i => x i) Q / ‖x‖ ^ (d - 2 + 2 * k)

/-- R4a. The Green function with a far pole is close, on every smaller ball, to a harmonic
function of growth order `k`. -/
def KernelApprox (d : ℕ) : Prop :=
  ∀ (ω : Configuration d) (h : HasUniqueInfiniteOpenComponent ω),
    RegularAtOrigin (uniqueInfiniteComponent h) →
    ∀ c₀ : ℝ, GreenAsymptoticAt (uniqueInfiniteComponent h) c₀ →
    ∀ k : ℕ, ∃ M X R₀ : ℝ, 1 ≤ X ∧
      ∀ x : uniqueInfiniteComponent h, R₀ ≤ enorm' x →
      ∀ g, IsPotential (uniqueInfiniteComponent h) (Pi.single x (1 : ℝ)) g →
        ∃ w ∈ harmonicGrowthSpace (uniqueInfiniteComponent h) k,
          ∀ r : ℝ, X ≤ r → r ≤ enorm' x / 4 →
            componentBallL2 (uniqueInfiniteComponent h) 0 r (g - w) ≤
              M * (r / enorm' x) ^ (k + 1) / enorm' x ^ (d - 2)

/-- R4b. On large balls the coefficients and the continuum norm of a polynomial are bounded by
its norm on the cluster. -/
def CoefficientBound (d : ℕ) : Prop :=
  ∀ (ω : Configuration d) (h : HasUniqueInfiniteOpenComponent ω),
    RegularAtOrigin (uniqueInfiniteComponent h) →
    ∀ k : ℕ, ∃ M X : ℝ, 1 ≤ X ∧
      ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ k → ∀ r : ℝ, X ≤ r →
        (∀ m : Fin d →₀ ℕ, |MvPolynomial.coeff m P| * r ^ (∑ i, m i) ≤
          M * componentBallL2 (uniqueInfiniteComponent h) 0 r
            (restrictContinuumPolynomial (uniqueInfiniteComponent h) P)) ∧
        continuumBallSeminorm 0 r (continuumPolynomial P) ≤
          M * componentBallL2 (uniqueInfiniteComponent h) 0 r
            (restrictContinuumPolynomial (uniqueInfiniteComponent h) P)

/-- R4c. If `f` is orthogonal to all growth orders below `k`, then its pairing with a harmonic
function of order `k` depends linearly on the top part of the approximating polynomial. -/
def TopPart (d : ℕ) : Prop :=
  ∀ (ω : Configuration d) (h : HasUniqueInfiniteOpenComponent ω),
    RegularAtOrigin (uniqueInfiniteComponent h) →
    ∀ (k : ℕ) (f : uniqueInfiniteComponent h → ℝ), (Function.support f).Finite →
      (∀ j < k, ∀ q ∈ harmonicGrowthSpace (uniqueInfiniteComponent h) j,
        (∑ᶠ x, f x * q x) = 0) →
      ∃ L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ,
        ∀ w ∈ harmonicGrowthSpace (uniqueInfiniteComponent h) k,
        ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ k →
          Tendsto (fun r : ℝ => componentBallL2 (uniqueInfiniteComponent h) 0 r
            (w - restrictContinuumPolynomial (uniqueInfiniteComponent h) P) / r ^ k)
            atTop (𝓝 0) →
          (∑ᶠ x, f x * w x) = L (MvPolynomial.homogeneousComponent k P)

/-- R4d. The expansion of a potential at infinity. -/
def Expansion (d : ℕ) : Prop :=
  ∀ (ω : Configuration d) (h : HasUniqueInfiniteOpenComponent ω),
    RegularAtOrigin (uniqueInfiniteComponent h) →
    ∀ c₀ : ℝ, GreenAsymptoticAt (uniqueInfiniteComponent h) c₀ →
    (∀ x : uniqueInfiniteComponent h,
      ∃ g, IsPotential (uniqueInfiniteComponent h) (Pi.single x (1 : ℝ)) g) →
    ∀ (k : ℕ) (f u : uniqueInfiniteComponent h → ℝ), (Function.support f).Finite →
      (∀ j < k, ∀ q ∈ harmonicGrowthSpace (uniqueInfiniteComponent h) j,
        (∑ᶠ x, f x * q x) = 0) →
      IsPotential (uniqueInfiniteComponent h) f u →
      ∃ Q : MvPolynomial (Fin d) ℝ, Q.IsHomogeneous k ∧
        Tendsto (fun x : uniqueInfiniteComponent h => enorm' x ^ (d - 2 + k) *
          (u x - limitFunction Q k (latticeEuclideanEmbedding x.val))) cofinite (𝓝 0)

/-! ### From the expansion to the gradient -/

/-- R5. On annuli the gradient of the potential is, in mean square, the gradient of the leading
term composed with the harmonic coordinates. -/
def GradientApprox (d : ℕ) : Prop :=
  ∀ (ω : Configuration d) (h : HasUniqueInfiniteOpenComponent ω)
    (Φ : Fin d → uniqueInfiniteComponent h → ℝ),
    IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ →
    ∀ f u : uniqueInfiniteComponent h → ℝ, (Function.support f).Finite →
      IsSolution (uniqueInfiniteComponent h) f u →
    ∀ (k : ℕ) (Q : MvPolynomial (Fin d) ℝ), Q.IsHomogeneous k →
      Tendsto (fun x : uniqueInfiniteComponent h => enorm' x ^ (d - 2 + k) *
        (u x - limitFunction Q k (latticeEuclideanEmbedding x.val))) cofinite (𝓝 0) →
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
      R ^ (2 * (d - 1 + k)) *
        (∑ᶠ e ∈ annulusEdges (uniqueInfiniteComponent h) ρ R,
          (u e.1 - u e.2 - ∑ i, limitField Q k i (latticeEuclideanEmbedding e.1.val) *
            coordJump Φ e i) ^ 2) ≤ ε * R ^ d

/-- R6a. The jumps of the harmonic coordinates have a density along boxes, with a limit measure
that does not depend on the configuration, and they avoid its null sets. -/
def CellDensity (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∃ μ : Fin d → Measure (Fin d → ℝ), (∀ i, IsFiniteMeasure (μ i)) ∧ (∀ i, μ i {0} = 0) ∧
    (∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
      ∀ Φ, IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ →
        HasCellDensity (uniqueInfiniteComponent h) Φ μ) ∧
    ∀ (i : Fin d) (B : Set (Fin d → ℝ)), MeasurableSet B → μ i B = 0 →
      ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
        ∀ Φ, IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ →
          ∀ e ∈ orientedEdges (uniqueInfiniteComponent h), e.2.val = e.1.val + Pi.single i 1 →
            coordJump Φ e ∈ B → coordJump Φ e = 0

/-- R6b. If `W` vanishes on the jumps only on null sets, then few edges with a nonzero jump have
a small pairing. -/
def JointDensity (d : ℕ) : Prop :=
  ∀ (ω : Configuration d) (C : OpenComponent ω) (Φ : Fin d → C → ℝ)
    (μ : Fin d → Measure (Fin d → ℝ)), (∀ i, IsFiniteMeasure (μ i)) → (∀ i, μ i {0} = 0) →
    HasCellDensity C Φ μ →
    ∀ W : Fin d → EuclideanSpace ℝ (Fin d) → ℝ, (∀ j, ContinuousOn (W j) {y | y ≠ 0}) →
      (∀ v : Fin d → ℝ, v ≠ 0 →
        volume {y : EuclideanSpace ℝ (Fin d) | y ≠ 0 ∧ (∑ j, W j y * v j) = 0} = 0) →
      ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
        ({e | e ∈ annulusEdges C ρ R ∧ coordJump Φ e ≠ 0 ∧
          |∑ j, W j (R⁻¹ • latticeEuclideanEmbedding e.1.val) * coordJump Φ e j| ≤ ε}.ncard : ℝ)
          ≤ η * R ^ d

/-- R7. The gradient of the leading term has no fixed direction on a set of positive volume.
For `3 ≤ d`; at `d = 2`, `k = 0` the field is zero. -/
def NullDirection (d : ℕ) : Prop :=
  ∀ (k : ℕ) (Q : MvPolynomial (Fin d) ℝ), Q.IsHomogeneous k → Q ≠ 0 →
    (∀ i, ContinuousOn (limitField Q k i) {y | y ≠ 0}) ∧
    ∀ v : Fin d → ℝ, v ≠ 0 →
      volume {y : EuclideanSpace ℝ (Fin d) | y ≠ 0 ∧ (∑ i, limitField Q k i y * v i) = 0} = 0

/-! ### Decay and orthogonality -/

/-- D1. A potential that decays faster than `|x|^(-(d-2+k))` has a source orthogonal to the
growth order `k`. -/
def OrthogonalOfSmall (d : ℕ) : Prop :=
  ∀ (ω : Configuration d) (h : HasUniqueInfiniteOpenComponent ω),
    RegularAtOrigin (uniqueInfiniteComponent h) →
    ∀ (k : ℕ) (f u : uniqueInfiniteComponent h → ℝ), (Function.support f).Finite →
      IsPotential (uniqueInfiniteComponent h) f u →
      Tendsto (fun x : uniqueInfiniteComponent h => enorm' x ^ (d - 2 + k) * u x)
        cofinite (𝓝 0) →
      ∀ q ∈ harmonicGrowthSpace (uniqueInfiniteComponent h) k, (∑ᶠ x, f x * q x) = 0

/-! ### All pieces for one `d` and `p` -/

/-- The pieces from which RootRare.lean derives `ZeroGradientRare`, `OrthogonalOfDecay`,
`DecayOfOrthogonal` and `PlaneEdgesDense`. `TaylorKernel`, `KernelApprox`, `CoefficientBound`
and `TopPart` are the parts of `Expansion`. -/
structure RarePieces (d : ℕ) [NeZero d] (p : unitInterval) : Prop where
  unique : UniqueCluster d p
  potential : PotentialExists d p
  planes : PlaneInput d p
  potentialUnique : PotentialUnique d
  moments : OrthogonalNull d p
  green : GreenAtInfinity d p
  regular : RegularAll d p
  expansion : Expansion d
  gradient : GradientApprox d
  cellDensity : CellDensity d p
  jointDensity : JointDensity d
  nullDirection : NullDirection d
  small : OrthogonalOfSmall d

end RigidityDecay
