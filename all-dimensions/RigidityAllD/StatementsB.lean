/-
Statements only: definitions and `def ... : Prop`. No proofs.

The continuum Carleman lemma, the weight and the localized estimate, for the exponent `α = 1/8`.
The result is `ContinuumSide` of `Statements.lean`. The files below carry it:
  Carleman lemma:  PLinAlg, PQBounds, PIdentity1, PIdentity2, PIntegrated, then CarlemanLemma;
  weight:          PWell, PWellHess, PRadius, PPhiLocal, PPhiBounds, PParams, PShifted,
                   PGeometry, PRegular;
  localization:    PCut, PLocal.
Constants: every `∃ C` stands before `∀ L`, `∀ R`, `∀ U`, `∀ ψ`.
-/
import RigidityAllD.Statements

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators Topology ContDiff Laplacian

namespace RigidityAllD

variable {d : ℕ}

/-! ## Notation for derivatives -/

/-- The partial derivative in direction `e_i`. -/
def pd (i : Fin d) (f : Rd d → ℝ) : Rd d → ℝ :=
  fun x => fderiv ℝ f x (EuclideanSpace.single i 1)

/-- The second derivative `D²f(x)(u, v)`. -/
def D2 (f : Rd d → ℝ) (x u v : Rd d) : ℝ := iteratedFDeriv ℝ 2 f x ![u, v]

/-- `u, v` is an orthonormal pair: the range of a rank-two orthogonal projection. -/
def OrthoPair (u v : Rd d) : Prop := ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = (0 : ℝ)

/-- `x_⊥ = x - x_1 e_1`. -/
def perp (x : Rd d) : Rd d := x - (inner ℝ (basis d 0) x : ℝ) • basis d 0

/-! ## The Carleman lemma -/

/-- The hypotheses on the weight in the continuum lemma. `‖fderiv ℝ ψ x‖` is `|∇ψ|`. -/
structure CarlemanWeight (U : Set (Rd d)) (ψ : Rd d → ℝ) (m M : ℝ) : Prop where
  smooth : ContDiffOn ℝ 4 ψ U
  grad : ∀ x ∈ U, m ≤ ‖fderiv ℝ ψ x‖
  bound : ∀ x ∈ U, ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j ψ x‖ ≤ M
  convex : ∀ x ∈ U, ∀ u v : Rd d, OrthoPair u v → 2 * m ≤ D2 ψ x u u + D2 ψ x v v

/-- The continuum Carleman lemma. Also true, and harmless, for `d < 2`. -/
def CarlemanLemma : Prop :=
  ∀ (d : ℕ) (m M : ℝ), 0 < m → 0 < M → ∃ C : ℝ, 0 < C ∧
    ∀ (U : Set (Rd d)) (ψ : Rd d → ℝ), IsOpen U → CarlemanWeight U ψ m M →
    ∀ τ : ℝ, C ≤ τ → ∀ w : Rd d → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ U →
      τ ^ (3 / 2 : ℝ) * Real.sqrt (∫ x, (Real.exp (τ * ψ x) * w x) ^ 2) ≤
        C * Real.sqrt (∫ x, (Real.exp (τ * ψ x) * Δ w x) ^ 2)

/-- `S g = Δg + τ² |∇ψ|² g`. -/
def opS (τ : ℝ) (ψ g : Rd d → ℝ) (x : Rd d) : ℝ :=
  Δ g x + τ ^ 2 * (∑ i, pd i ψ x ^ 2) * g x

/-- `A g = -2τ ∇ψ·∇g - τ (Δψ) g`. -/
def opA (τ : ℝ) (ψ g : Rd d → ℝ) (x : Rd d) : ℝ :=
  -2 * τ * (∑ i, pd i ψ x * pd i g x) - τ * Δ ψ x * g x

/-- The terms of the first identity which are not divergences. -/
def mainTerm (τ : ℝ) (ψ g : Rd d → ℝ) (x : Rd d) : ℝ :=
  4 * τ * (∑ i, ∑ j, pd i (pd j ψ) x * pd i g x * pd j g x)
    + 4 * τ ^ 3 * (∑ i, ∑ j, pd i (pd j ψ) x * pd i ψ x * pd j ψ x) * g x ^ 2
    - τ * Δ (Δ ψ) x * g x ^ 2

/-- Component `i` of the field whose divergence completes the first identity. -/
def flux1 (τ : ℝ) (ψ g : Rd d → ℝ) (i : Fin d) (x : Rd d) : ℝ :=
  -4 * τ * (∑ j, pd j ψ x * pd j g x) * pd i g x
    + 2 * τ * (∑ j, pd j g x ^ 2) * pd i ψ x
    - 2 * τ * g x * Δ ψ x * pd i g x
    + τ * g x ^ 2 * pd i (Δ ψ) x
    - 2 * τ ^ 3 * (∑ j, pd j ψ x ^ 2) * g x ^ 2 * pd i ψ x

/-- The algebraic bound `H + qI ≥ -C (v·ν)²`, with `q = H(ν,ν) - m`. -/
def PLinAlg : Prop :=
  ∀ (d : ℕ) (B : Rd d →L[ℝ] Rd d →L[ℝ] ℝ) (ν : Rd d) (m M : ℝ),
    (∀ u v : Rd d, B u v = B v u) → ‖ν‖ = 1 → 0 < m → ‖B‖ ≤ M →
    (∀ ξ : Rd d, OrthoPair ν ξ → 2 * m ≤ B ν ν + B ξ ξ) →
    ∀ v : Rd d,
      -(2 * M + m + M ^ 2 / m) * (inner ℝ ν v : ℝ) ^ 2 ≤ B v v + (B ν ν - m) * ‖v‖ ^ 2

/-- `q = D²ψ(ν,ν) - m`, `ν = ∇ψ/|∇ψ|`. -/
def qfun (m : ℝ) (ψ : Rd d → ℝ) (x : Rd d) : ℝ :=
  D2 ψ x (gradient ψ x) (gradient ψ x) / ‖gradient ψ x‖ ^ 2 - m

/-- `‖q‖_{C²} ≤ C`, in the form used. -/
def PQBounds : Prop :=
  ∀ (d : ℕ) (m M : ℝ), 0 < m → 0 < M → ∃ C : ℝ, 0 < C ∧
    ∀ (U : Set (Rd d)) (ψ : Rd d → ℝ), IsOpen U → CarlemanWeight U ψ m M →
      ContDiffOn ℝ 2 (qfun m ψ) U ∧ ∀ x ∈ U, |qfun m ψ x| ≤ C ∧ |Δ (qfun m ψ) x| ≤ C

/-- Pointwise: `2 (Sg)(Ag)` is the main term plus a divergence. -/
def PIdentity1 : Prop :=
  ∀ (d : ℕ) (U : Set (Rd d)) (ψ g : Rd d → ℝ) (τ : ℝ), IsOpen U → ContDiffOn ℝ 4 ψ U →
    ContDiffOn ℝ 2 g U → ∀ x ∈ U,
      2 * opS τ ψ g x * opA τ ψ g x = mainTerm τ ψ g x + ∑ i, pd i (flux1 τ ψ g i) x

/-- Pointwise: the term added and subtracted. -/
def PIdentity2 : Prop :=
  ∀ (d : ℕ) (U : Set (Rd d)) (q g : Rd d → ℝ), IsOpen U → ContDiffOn ℝ 2 q U →
    ContDiffOn ℝ 2 g U → ∀ x ∈ U,
      q x * (∑ i, pd i g x ^ 2) + q x * g x * Δ g x - 1 / 2 * Δ q x * g x ^ 2 =
        ∑ i, pd i (fun y => q y * g y * pd i g y - 1 / 2 * g y ^ 2 * pd i q y) x

/-- The first identity, integrated, for `g` with compact support in `U`. -/
def PIntegrated : Prop :=
  ∀ (d : ℕ) (U : Set (Rd d)) (ψ g : Rd d → ℝ) (τ : ℝ), IsOpen U → ContDiffOn ℝ 4 ψ U →
    ContDiff ℝ 2 g → HasCompactSupport g → tsupport g ⊆ U →
      ∫ x, (opS τ ψ g x + opA τ ψ g x) ^ 2 =
        (∫ x, opS τ ψ g x ^ 2) + (∫ x, opA τ ψ g x ^ 2) + ∫ x, mainTerm τ ψ g x

/-! ## The weight -/

/-- One well. The last two clauses say "radial nondecreasing" and "the core trace is
nonnegative". -/
def PWell : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ε < 1 / 32 →
    ContDiff ℝ ∞ (well (d := d) ε) ∧
    (∀ y : Rd d, well ε y ≤ 0) ∧
    (∀ y : Rd d, 1 / 8 ≤ ‖y‖ → well ε y = 0) ∧
    (∀ y z : Rd d, ‖y‖ ≤ ‖z‖ → well ε y ≤ well ε z) ∧
    (∀ y : Rd d, ‖y‖ ≤ 1 / 16 → ∀ u v : Rd d, OrthoPair u v →
      0 ≤ D2 (well ε) y u u + D2 (well ε) y v v)

/-- Outside the core the Hessian of a well is bounded independently of `ε`. -/
def PWellHess : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 32 →
    ∀ y : Rd d, 1 / 16 ≤ ‖y‖ → ‖iteratedFDeriv ℝ 2 (well ε) y‖ ≤ C

/-- `r^{1/8}`. -/
def radPow (L : ℕ) (x : Rd d) : ℝ := radius L x ^ (1 / 8 : ℝ)

/-- The derivative bounds and the trace bound for `r^α`, uniformly in `L ≥ 1`. -/
def PRadius : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
    ContDiff ℝ ∞ (radPow (d := d) L) ∧
    (∀ x : Rd d, ∀ j : ℕ, j ≤ 4 →
      ‖iteratedFDeriv ℝ j (radPow L) x‖ ≤ C * radius L x ^ ((1 / 8 : ℝ) - j)) ∧
    (∀ x u v : Rd d, OrthoPair u v →
      (1 / 64 : ℝ) * radius L x ^ ((1 / 8 : ℝ) - 2) ≤
        D2 (radPow L) x u u + D2 (radPow L) x v v)

/-- The dyadic well at scale `T`. -/
def wellAt (ε : ℝ) (T : ℕ) (x : Rd d) : ℝ :=
  (T : ℝ) ^ (1 / 8 : ℝ) * well ε ((T : ℝ)⁻¹ • (x - (T : ℝ) • basis d 0))

/-- The wells are disjoint, so near each point `φ` has at most one of them. `d ≥ 1` is needed: in
`d = 0` the vector `e_1` is zero. -/
def PPhiLocal : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (P : WeightParams) (L : ℕ), IsDyadic L → ∀ x : Rd d,
    (∀ᶠ y in 𝓝 x, phi P L y = radPow L y) ∨
    ∃ T : ℕ, IsDyadic T ∧ 16 * L ≤ T ∧
      3 / 4 * (T : ℝ) ≤ radius L x ∧ radius L x ≤ 3 / 2 * (T : ℝ) ∧
      ∀ᶠ y in 𝓝 x, phi P L y = radPow L y + P.μ * wellAt P.ε T y

/-- Derivative bounds of `φ`. `C` depends on `d` and on the weight constants. -/
def PPhiBounds : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ P : WeightParams, 0 < P.ε → P.ε < 1 / 32 → ∃ C : ℝ, 0 < C ∧
    ∀ L : ℕ, IsDyadic L → ContDiff ℝ ∞ (phi (d := d) P L) ∧
      ∀ x : Rd d, ∀ j : ℕ, j ≤ 4 →
        ‖iteratedFDeriv ℝ j (phi P L) x‖ ≤ C * radius L x ^ ((1 / 8 : ℝ) - j)

/-- The choice of `μ`, then `ε`, depending on `d` only: the trace bound on two-planes and strict
increase in `|x_⊥|`. `δ` plays no part in `φ`. -/
def PParams : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ μ ε : ℝ, 0 < μ ∧ 0 < ε ∧ ε < 1 / 32 ∧
    μ * Real.log (Real.sqrt 2 * ε) < -5 ∧
    ∀ (δ : ℝ) (L : ℕ), IsDyadic L →
      (∀ x u v : Rd d, OrthoPair u v →
        (1 / 128 : ℝ) * radius L x ^ ((1 / 8 : ℝ) - 2) ≤
          D2 (phi ⟨μ, ε, δ⟩ L) x u u + D2 (phi ⟨μ, ε, δ⟩ L) x v v) ∧
      (∀ x y : Rd d, (inner ℝ (basis d 0) x : ℝ) = inner ℝ (basis d 0) y →
        ‖perp x‖ < ‖perp y‖ → phi ⟨μ, ε, δ⟩ L x < phi ⟨μ, ε, δ⟩ L y) ∧
      (∀ x : Rd d, (1 / 8 : ℝ) * radius L x ^ ((1 / 8 : ℝ) - 2) * ‖perp x‖ ^ 2 ≤
        fderiv ℝ (phi ⟨μ, ε, δ⟩ L) x (perp x))

/-- `φ_i = φ ∘ Y_i`. -/
def phiShift (P : WeightParams) (L i : ℕ) (x : Rd d) : ℝ := phi P L (shifted P L i x)

/-- Everything the rest of the proof uses of `φ_0, φ_1`, including which of the two has the larger
transverse distance. -/
def ShiftedFacts (d : ℕ) (P : WeightParams) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℕ, IsDyadic L → ∀ i : ℕ, i < 2 →
    ContDiff ℝ ∞ (phiShift (d := d) P L i) ∧
    (∀ x : Rd d, ∀ j : ℕ, j ≤ 4 →
      ‖iteratedFDeriv ℝ j (phiShift P L i) x‖ ≤ C * radius L x ^ ((1 / 8 : ℝ) - j)) ∧
    (∀ x u v : Rd d, OrthoPair u v →
      c * radius L x ^ ((1 / 8 : ℝ) - 2) ≤
        D2 (phiShift P L i) x u u + D2 (phiShift P L i) x v v) ∧
    (∀ x : Rd d, P.δ / 4 * radius L x ≤ ‖perp (shifted P L i x)‖ →
      c * radius L x ^ ((1 / 8 : ℝ) - 1) ≤ ‖fderiv ℝ (phiShift P L i) x‖) ∧
    (∀ x : Rd d, phiShift P L i x = Phi P L x →
      P.δ / 2 * radius L x ≤ ‖perp (shifted P L i x)‖)

/-- The choice of the three constants: from `PParams` and `PPhiBounds` a `δ` is found. -/
def PShifted : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ P : WeightParams, P.Admissible ∧
    P.μ * Real.log (Real.sqrt 2 * P.ε) < -5 ∧ ShiftedFacts d P

/-- The three level facts of the weight. -/
def PGeometry : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ P : WeightParams, P.Admissible →
    P.μ * Real.log (Real.sqrt 2 * P.ε) < -5 → Geometry d P

/-- The size and the Lipschitz bound of the weight. -/
def PRegular : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ P : WeightParams, P.Admissible → ShiftedFacts d P → WeightRegular d P

/-! ## Localization -/

/-- The cut-offs of the localization, with derivative bounds `CR^{-1}` and `CR^{-2}`, uniformly in
`L ≤ R`. -/
def PCut : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ P : WeightParams, P.Admissible → ∃ C : ℝ, 0 < C ∧
    ∀ L R : ℕ, IsDyadic L → IsDyadic R → L ≤ R → ∀ i : ℕ, i < 2 →
      ∃ χ : Rd d → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ {x | (R : ℝ) / 4 < radius L x ∧ radius L x < 8 * R ∧
          P.δ / 4 * radius L x < ‖perp (shifted P L i x)‖} ∧
        (∀ x ∈ annulus d L R 1, P.δ / 2 * radius L x ≤ ‖perp (shifted P L i x)‖ → χ x = 1) ∧
        (∀ x, |χ x| ≤ 1 ∧ ‖fderiv ℝ χ x‖ ≤ C / R ∧ |Δ χ x| ≤ C / (R : ℝ) ^ 2)

/-- The localized estimate from the lemma, the facts on `φ_i` and the cut-offs. -/
def PLocal : Prop :=
  CarlemanLemma → PCut → ∀ d : ℕ, 2 ≤ d → ∀ P : WeightParams, P.Admissible →
    ShiftedFacts d P → LocalContinuum d P

/-- These statements give the continuum side. -/
def RootB : Prop :=
  CarlemanLemma → PShifted → PGeometry → PRegular → PCut → PLocal → ContinuumSide

end RigidityAllD
