/-
Statements only: definitions and `def ... : Prop`. No proofs beyond the fields of structures.

The statements concern Problem 1.7 of Bou-Rabee, Cooperman and Dario: as printed it is false in
every dimension `d ≥ 2`. The set on which the function is small has small density, so a version for
sufficiently high density is not touched. Exact zeros are not claimed. `README.md` says what is
claimed and what is not.

The definitions marked (L) are those of the public library Sandpile-Percolation-Ball (commit
063c8c4, with its vendored libraries), copied up to unfolding, so that this file needs Mathlib only.
-/
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Topology Classical Laplacian

namespace RigidityAllD

/-! ## The lattice and bond percolation -/

/-- `ℤ^d`. (L) -/
abbrev Vertex (d : ℕ) := Fin d → ℤ

variable {d : ℕ}

/-- The coordinate vector `e_i` of `ℤ^d`. (L) -/
def unit (i : Fin d) : Vertex d := Pi.single i 1

/-- The nearest-neighbour graph. (L) -/
def lattice (d : ℕ) : SimpleGraph (Vertex d) where
  Adj x y := ∃ i : Fin d, y = x + unit i ∨ x = y + unit i
  symm := ⟨fun _ _ h => h.imp fun _ hi => hi.symm⟩
  loopless := ⟨fun x h => by
    obtain ⟨i, hi | hi⟩ := h <;>
    · have h0 := congrFun hi i
      simp [unit] at h0⟩

/-- Unordered nearest-neighbour bonds. (L) -/
abbrev Bond (d : ℕ) :=
  {e : Sym2 (Vertex d) // ∃ x y : Vertex d, e = s(x, y) ∧ (∑ i, |x i - y i|) = 1}

/-- Open or closed for every bond. (L) -/
abbrev Configuration (d : ℕ) := Bond d → Bool

/-- The bond of two neighbours. (L) -/
def bondOfAdjacent {x y : Vertex d} (h : (lattice d).Adj x y) : Bond d :=
  ⟨s(x, y), x, y, rfl, by
    obtain ⟨i, rfl | rfl⟩ := h <;> simp [unit, Pi.single_apply, apply_ite abs]⟩

/-- The product Bernoulli law on the bonds. (L) -/
def latticeBondLaw (d : ℕ) (p : unitInterval) : Measure (Configuration d) :=
  Measure.infinitePi (fun _ : Bond d => bernoulliMeasure true false p)

/-- The graph of the open bonds. (L) -/
def openGraph (ω : Configuration d) : SimpleGraph (Vertex d) where
  Adj x y := ∃ h : (lattice d).Adj x y, ω (bondOfAdjacent h) = true
  symm := ⟨fun x y ⟨h, ho⟩ => ⟨h.symm, by
    have e : bondOfAdjacent h.symm = bondOfAdjacent h := Subtype.ext Sym2.eq_swap
    rw [e]; exact ho⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h.ne rfl⟩

instance openGraphLocallyFinite (ω : Configuration d) : (openGraph ω).LocallyFinite :=
  fun x => Set.Finite.fintype
    (((Finset.univ.biUnion fun i : Fin d => ({x + unit i, x - unit i} : Finset (Vertex d))
      ).finite_toSet).subset (fun y hy => by
        obtain ⟨⟨i, h | h⟩, -⟩ := hy
        · exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp [h]⟩
        · exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp [h]⟩))

/-- Connected components of the open graph. (L) -/
abbrev OpenComponent (ω : Configuration d) := (openGraph ω).ConnectedComponent

/-- There is exactly one infinite open component. (L) -/
def HasUniqueInfiniteOpenComponent (ω : Configuration d) : Prop :=
  ∃! C : OpenComponent ω, C.supp.Infinite

/-- That component, often written `C_∞`. (L) -/
def uniqueInfiniteComponent {ω : Configuration d} (h : HasUniqueInfiniteOpenComponent ω) :
    OpenComponent ω := h.exists.choose

/-- The graph on the vertices of a component. (L) -/
abbrev componentGraph {ω : Configuration d} (C : OpenComponent ω) := C.toSimpleGraph

instance componentGraphLocallyFinite {ω : Configuration d} (C : OpenComponent ω) :
    (componentGraph C).LocallyFinite := fun x =>
  Fintype.ofInjective
    (fun y : (componentGraph C).neighborSet x =>
      (⟨y.val.val, y.property⟩ : (openGraph ω).neighborSet x.val))
    (fun y z h => by
      have hv : y.val.val = z.val.val :=
        congrArg (fun t : (openGraph ω).neighborSet x.val => t.val) h
      exact Subtype.ext (Subtype.ext hv))

/-- `Δ u(x) = ∑_{y ~ x} (u y - u x)` on a component. (L) -/
def componentLaplacian {ω : Configuration d} (C : OpenComponent ω) (u : C → ℝ) (x : C) : ℝ :=
  ∑ y ∈ (componentGraph C).neighborFinset x, (u y - u x)

/-- The component of `x` is infinite. (L) -/
def infiniteComponentEvent (x : Vertex d) : Set (Configuration d) :=
  {ω | ((openGraph ω).connectedComponentMk x).supp.Infinite}

/-- `θ(p)`. (L) -/
def theta (d : ℕ) (p : unitInterval) : ℝ :=
  (latticeBondLaw d p).real (infiniteComponentEvent 0)

/-- `p_c(d)`. (L) -/
def criticalProbability (d : ℕ) [NeZero d] : ℝ :=
  sInf {q : ℝ | ∃ p : unitInterval, (p : ℝ) = q ∧ 0 < theta d p}

/-! ## Euclidean space -/

/-- `ℝ^d` with the Euclidean norm and Lebesgue measure. -/
abbrev Rd (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The inclusion of `ℤ^d` into `ℝ^d`. (L) -/
def latticeEuclideanEmbedding : Vertex d ↪ Rd d where
  toFun x := WithLp.toLp 2 (fun i => (x i : ℝ))
  inj' := by
    intro x y h
    funext i
    have hi := congrArg (fun v : Rd d => v i) h
    change (x i : ℝ) = (y i : ℝ) at hi
    exact_mod_cast hi

/-- The point of `ℝ^d` under a vertex of a component. -/
def pos {ω : Configuration d} {C : OpenComponent ω} (x : C) : Rd d :=
  latticeEuclideanEmbedding x.val

/-! ## The heat kernel and the Gaussian -/

section Heat

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (D : ℕ)

/-- Powers of the lazy kernel `1/D` on neighbours, `1 - deg/D` on the diagonal. (L) -/
def lazyPow : ℕ → V → V → ℝ
  | 0 => fun x y => if x = y then 1 else 0
  | n + 1 => fun x y => (1 - (G.degree x : ℝ) / D) * lazyPow n x y +
      (1 / (D : ℝ)) * ∑ z ∈ G.neighborFinset x, lazyPow n z y

/-- `e^{-Dt} (Dt)^n / n!`. (L) -/
def poissonWeight (t : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-D * t) * (D * t) ^ n / n.factorial

/-- The heat kernel of the walk which jumps at rate one along every edge. (L) -/
def vsrwHeat (t : ℝ) (x y : V) : ℝ :=
  ∑' n, poissonWeight D t n * lazyPow G D n x y

end Heat

/-- `p_t(x, y)` on the open graph. (L) -/
def openHeatD (ω : Configuration d) (t : ℝ) (x y : Vertex d) : ℝ :=
  vsrwHeat (openGraph ω) (2 * d) t x y

/-- `x - y` in `ℝ^d`. (L) -/
abbrev edzD (x y : Vertex d) : Rd d :=
  latticeEuclideanEmbedding x - latticeEuclideanEmbedding y

/-- `(2πσt)^{-d/2} exp(-|z|²/(2σt))`. The Gaussian kernel `g_t` of `∂_t - κΔ` is the case
`σ = 2κ`. (L) -/
def gaussianHeatD (d : ℕ) (σ t : ℝ) (z : Rd d) : ℝ :=
  (2 * Real.pi * σ * t) ^ (-((d : ℝ) / 2)) * Real.exp (-(‖z‖ ^ 2 / (2 * σ * t)))

/-! ## Triadic cubes and the two inputs from Dario and Gu -/

/-- `ℤ^d ∩ (3^m k + (-3^m/2, 3^m/2)^d)`. (L) -/
def triadicCube (d m : ℕ) (k : Vertex d) : Set (Vertex d) :=
  {y | ∀ i, |(y i : ℝ) - 3 ^ m * (k i : ℝ)| < 3 ^ m / 2}

/-- The number of vertices of `Q` whose open component is infinite. (L) -/
def infiniteClusterCount (Q : Set (Vertex d)) (ω : Configuration d) : ℕ :=
  {y ∈ Q | ω ∈ infiniteComponentEvent y}.ncard

/-- `X ≤ O_s(θ)`. (L) -/
def IsOsBond (d : ℕ) (p : unitInterval) (X : Configuration d → ℝ) (s θ : ℝ) : Prop :=
  Integrable (fun ω => Real.exp (Real.rpow (max (X ω / θ) 0) s)) (latticeBondLaw d p) ∧
  (∫ ω, Real.exp (Real.rpow (max (X ω / θ) 0) s) ∂latticeBondLaw d p) ≤ 2

/-- **Input 1.** Dario and Gu, arXiv:1909.10439v4, Theorem 1, eq. (1.7), with `t ≥ 1`. (L) -/
def DarioGuHeatKernelD (d : ℕ) [NeZero d] : Prop :=
  ∀ p : unitInterval, criticalProbability d < (p : ℝ) → (p : ℝ) < 1 →
    ∃ σ : ℝ, 0 < σ ∧ ∀ δ : ℝ, 0 < δ → ∃ C s : ℝ, 0 < C ∧ 0 < s ∧ ∀ y : Vertex d,
      ∃ T : Configuration d → ℝ, Measurable T ∧ (∀ ω, 0 ≤ T ω) ∧
        (∀ R : ℝ, 0 ≤ R →
          latticeBondLaw d p {ω | R ≤ T ω} ≤ ENNReal.ofReal (C * Real.exp (-Real.rpow R s / C))) ∧
        ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
          y ∈ (uniqueInfiniteComponent h).supp → ∀ x ∈ (uniqueInfiniteComponent h).supp,
          ∀ t : ℝ, 1 ≤ t → T ω ≤ t → ‖edzD x y‖ ≤ t →
            |openHeatD ω t x y - (theta d p)⁻¹ * gaussianHeatD d σ t (edzD x y)| ≤
              C * t ^ (-((d : ℝ) / 2) - (1 / 2 - δ)) * Real.exp (-(‖edzD x y‖ ^ 2 / (C * t)))

/-- **Input 2.** Dario and Gu, Proposition A.1, (A.1). (L) -/
def ClusterDensityConcentrationInput : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ p : unitInterval,
    criticalProbability d < (p : ℝ) → (p : ℝ) < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (k : Vertex d),
      IsOsBond d p
        (fun ω => |(infiniteClusterCount (triadicCube d m k) ω : ℝ) /
          ((triadicCube d m k).ncard : ℝ) - theta d p|)
        (2 * ((d : ℝ) - 1) / (3 * (d : ℝ) ^ 2 + 2 * (d : ℝ) - 1))
        (C * (3 : ℝ) ^ (-((d : ℝ) * (m : ℝ)) / 2))

/-! ## Scales and annuli -/

/-- A dyadic number: a power of two. Only scales at least one are used. -/
def IsDyadic (n : ℕ) : Prop := ∃ k : ℕ, n = 2 ^ k

/-- `τ = R^{1/8}`. -/
def tau (R : ℕ) : ℝ := (R : ℝ) ^ (1 / 8 : ℝ)

/-- `s = R / τ`. -/
def scale (R : ℕ) : ℝ := (R : ℝ) / tau R

/-- `r(x) = (L² + |x|²)^{1/2}`. -/
def radius (L : ℕ) (x : Rd d) : ℝ := Real.sqrt ((L : ℝ) ^ 2 + ‖x‖ ^ 2)

/-- `A_j = {2^{-j} R ≤ r ≤ 2^{j+1} R}`. -/
def annulus (d L R j : ℕ) : Set (Rd d) :=
  {x | (R : ℝ) / 2 ^ j ≤ radius L x ∧ radius L x ≤ 2 ^ (j + 1) * R}

/-! ## The weight -/

/-- The vector with `1` in coordinate `i` and `0` elsewhere (zero if `i ≥ d`). The first
coordinate vector `e_1` is `basis 0` and the second `e_2` is `basis 1`. -/
def basis (d i : ℕ) : Rd d := WithLp.toLp 2 (fun j => if (j : ℕ) = i then 1 else 0)

/-- The three constants of the weight; they depend on `d` only. -/
structure WeightParams where
  μ : ℝ
  ε : ℝ
  δ : ℝ

/-- `0 < μ`, `0 < ε < 1/32`, `0 < δ < ε/10`. -/
def WeightParams.Admissible (P : WeightParams) : Prop :=
  0 < P.μ ∧ 0 < P.ε ∧ P.ε < 1 / 32 ∧ 0 < P.δ ∧ P.δ < P.ε / 10

/-- The cut-off `η`: one choice of a smooth radial nonincreasing function which is `1` on
`|y| ≤ 1/16` and `0` for `|y| ≥ 1/8`. -/
def cutoffEta (y : Rd d) : ℝ := Real.smoothTransition ((1 / 8 - ‖y‖) * 16)

/-- `F(y) = ½ η(y) log(ε² + |y|²)`. -/
def well (ε : ℝ) (y : Rd d) : ℝ := 1 / 2 * cutoffEta y * Real.log (ε ^ 2 + ‖y‖ ^ 2)

/-- `φ`: the sum is over the dyadic `T = 16 L 2^k ≥ 16 L`, at most one term is not zero. -/
def phi (P : WeightParams) (L : ℕ) (x : Rd d) : ℝ :=
  radius L x ^ (1 / 8 : ℝ) +
    P.μ * ∑' k : ℕ, ((16 * L * 2 ^ k : ℕ) : ℝ) ^ (1 / 8 : ℝ) *
      well P.ε ((((16 * L * 2 ^ k : ℕ) : ℝ))⁻¹ • (x - ((16 * L * 2 ^ k : ℕ) : ℝ) • basis d 0))

/-- `Y_i(x) = x + i δ r(x) e_2`. -/
def shifted (P : WeightParams) (L i : ℕ) (x : Rd d) : Rd d :=
  x + ((i : ℝ) * P.δ * radius L x) • basis d 1

/-- `Φ = max(φ_0, φ_1)`. -/
def Phi (P : WeightParams) (L : ℕ) (x : Rd d) : ℝ :=
  max (phi P L (shifted P L 0 x)) (phi P L (shifted P L 1 x))

/-- `b_0 = (5/4)^{1/16}`. -/
def bLow : ℝ := (5 / 4 : ℝ) ^ (1 / 16 : ℝ)

/-- `b_1 = (25/16)^{1/16}`. -/
def bHigh : ℝ := (25 / 16 : ℝ) ^ (1 / 16 : ℝ)

/-- The three level facts of the weight, with `a = ε/2`, for dyadic `L ≥ 4`: low near the origin,
high on the sphere of radius `L`, very negative near the points `T e_1`. -/
def Geometry (d : ℕ) (P : WeightParams) : Prop :=
  ∀ L : ℕ, IsDyadic L → 4 ≤ L →
    (∀ x : Rd d, ‖x‖ ≤ (L : ℝ) / 4 → Phi P L x ≤ bLow * (L : ℝ) ^ (1 / 8 : ℝ)) ∧
    (∀ x : Rd d, (L : ℝ) - 1 ≤ ‖x‖ → ‖x‖ ≤ (L : ℝ) + 1 →
      bHigh * (L : ℝ) ^ (1 / 8 : ℝ) ≤ Phi P L x) ∧
    (∀ T : ℕ, IsDyadic T → 16 * L ≤ T → ∀ x : Rd d,
      ‖x - (T : ℝ) • basis d 0‖ ≤ P.ε / 2 * T → Phi P L x ≤ -(T : ℝ) ^ (1 / 8 : ℝ))

/-! ## Interface from the continuum part to the discrete part -/

/-- What the discrete part uses of the size of the weight: continuity, `|Φ| ≤ Cτ` on `A_4`, and
the Lipschitz bound `|Φ x - Φ y| ≤ C |x - y| / s` on `A_4`. -/
def WeightRegular (d : ℕ) (P : WeightParams) : Prop :=
  ∃ (C : ℝ) (L₁ : ℕ), 0 < C ∧ ∀ L : ℕ, IsDyadic L → L₁ ≤ L →
    Continuous (Phi (d := d) P L) ∧
    ∀ R : ℕ, IsDyadic R → L ≤ R →
      (∀ x ∈ annulus d L R 4, |Phi P L x| ≤ C * tau R) ∧
      (∀ x ∈ annulus d L R 4, ∀ y ∈ annulus d L R 4,
        |Phi P L x - Phi P L y| ≤ C * ‖x - y‖ / scale R)

/-- The `L²` norm over a set, for continuous integrands on bounded sets. -/
def normL2 (A : Set (Rd d)) (f : Rd d → ℝ) : ℝ := Real.sqrt (∫ x in A, f x ^ 2)

/-- The localized Carleman estimate on an annulus. `‖∇U‖` is the norm of the derivative. -/
def LocalContinuum (d : ℕ) (P : WeightParams) : Prop :=
  ∃ (C : ℝ) (L₁ : ℕ), 0 < C ∧ ∀ L R : ℕ, IsDyadic L → IsDyadic R → L₁ ≤ L → L ≤ R →
    ∀ U : Rd d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) U →
      (scale R ^ 2)⁻¹ * (Real.sqrt (tau R))⁻¹ *
          normL2 (annulus d L R 1) (fun x => Real.exp (Phi P L x) * U x) ≤
        C * (normL2 (annulus d L R 2) (fun x => Real.exp (Phi P L x) * Δ U x) +
          (R : ℝ)⁻¹ *
            normL2 (annulus d L R 2) (fun x => Real.exp (Phi P L x) * ‖fderiv ℝ U x‖) +
          ((R : ℝ) ^ 2)⁻¹ *
            normL2 (annulus d L R 2) (fun x => Real.exp (Phi P L x) * U x))

/-- **From the continuum to the cluster:** what the continuum part provides. -/
def ContinuumSide : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ P : WeightParams,
    P.Admissible ∧ Geometry d P ∧ WeightRegular d P ∧ LocalContinuum d P

/-! ## Interface from the discrete part to the assembly -/

/-- The heat kernel bound on a component `K` at scale `R`. -/
def HeatBound {ω : Configuration d} (K : OpenComponent ω) (θ κ C₀ : ℝ) (R : ℕ) : Prop :=
  ∀ x ∈ K.supp, ∀ y ∈ K.supp,
    ‖latticeEuclideanEmbedding x‖ ≤ 100 * R → ‖latticeEuclideanEmbedding y‖ ≤ 100 * R →
    ∀ t : ℝ, scale R ^ 2 ≤ t → t ≤ 2 * scale R ^ 2 →
      |openHeatD ω t x y - θ⁻¹ * gaussianHeatD d (2 * κ) t (edzD x y)| ≤
        C₀ * scale R ^ (-(d : ℝ) - 1 / 2) *
          Real.exp (-(‖edzD x y‖ ^ 2 / (C₀ * scale R ^ 2)))

/-- The density bound: every triadic cube of side `3^m ∈ [R^{1/2}, 3 R^{1/2})` with a lattice point
in `B_{100R}` has at least `θ 3^{dm} / 2` vertices of `K`. -/
def DensityBound {ω : Configuration d} (K : OpenComponent ω) (θ : ℝ) (R : ℕ) : Prop :=
  ∀ m : ℕ, Real.sqrt R ≤ (3 : ℝ) ^ m → (3 : ℝ) ^ m < 3 * Real.sqrt R →
    ∀ k : Vertex d, (∃ y ∈ triadicCube d m k, ‖latticeEuclideanEmbedding y‖ ≤ 100 * R) →
      θ * (3 : ℝ) ^ (d * m) / 2 ≤ ((K.supp ∩ triadicCube d m k).ncard : ℝ)

/-- The Carleman estimate on the cluster, on every component for which `HeatBound` and
`DensityBound` hold at all dyadic `R ≥ L`. `C` and `L₁` depend on `d`, `θ`, `κ`, `C₀` only. -/
def CarlemanOnGraph (d : ℕ) (P : WeightParams) : Prop :=
  ∀ θ κ C₀ : ℝ, 0 < θ → 0 < κ → 0 < C₀ → ∃ (C : ℝ) (L₁ : ℕ), 0 < C ∧
    ∀ (ω : Configuration d) (K : OpenComponent ω) (L : ℕ), IsDyadic L → L₁ ≤ L →
      (∀ R : ℕ, IsDyadic R → L ≤ R → HeatBound K θ κ C₀ R ∧ DensityBound K θ R) →
      ∀ v : K → ℝ, (Function.support v).Finite →
        Real.sqrt (∑' x : K,
            (radius L (pos x) ^ (-2 + 3 / 16 : ℝ) * Real.exp (Phi P L (pos x)) * v x) ^ 2) ≤
          C * Real.sqrt (∑' x : K,
            (Real.exp (Phi P L (pos x)) * componentLaplacian K v x) ^ 2)

/-- **From the cluster to the theorem:** what the estimate on the cluster provides. -/
def CarlemanSide : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ P : WeightParams, P.Admissible ∧ Geometry d P ∧ CarlemanOnGraph d P

/-- The discrete Carleman estimate follows from the continuum one, with the same weight. -/
def DiscreteFromContinuum : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ P : WeightParams, P.Admissible → Geometry d P → WeightRegular d P →
    LocalContinuum d P → CarlemanOnGraph d P

/-! ## The theorem and the printed problem -/

/-- `h` is harmonic at every vertex of the component. -/
def IsHarmonic {ω : Configuration d} (C : OpenComponent ω) (h : C → ℝ) : Prop :=
  ∀ x, componentLaplacian C h x = 0

/-- `B_N`, the lattice points of the closed ball of radius `N`. -/
def latticeBall (d N : ℕ) : Set (Vertex d) :=
  {y | ‖latticeEuclideanEmbedding y‖ ≤ (N : ℝ)}

/-- `A ∩ B_N` for a set `A` of vertices of the component. -/
def sitesIn {ω : Configuration d} (C : OpenComponent ω) (A : Set C) (N : ℕ) : Set C :=
  {x | x ∈ A ∧ x.val ∈ latticeBall d N}

/-- "Positive density": `liminf |A ∩ B_N| / |B_N| > 0`, written without `liminf`. -/
def PositiveDensity {ω : Configuration d} (C : OpenComponent ω) (A : Set C) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    c * ((latticeBall d N).ncard : ℝ) ≤ ((sitesIn C A N).ncard : ℝ)

/-- The vertices of the component in the balls `B_{aT}(T e_1)`, dyadic `T ≥ T₀`. -/
def farBalls {ω : Configuration d} (C : OpenComponent ω) (a : ℝ) (T₀ : ℕ) : Set C :=
  {x | ∃ T : ℕ, IsDyadic T ∧ T₀ ≤ T ∧ ‖pos x - (T : ℝ) • basis d 0‖ ≤ a * T}

/-- The conclusion of the theorem for one environment law. -/
def SmallOnDenseSet (d : ℕ) (p : unitInterval) (a c : ℝ) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∃ hu : HasUniqueInfiniteOpenComponent ω,
    ∃ h : uniqueInfiniteComponent hu → ℝ, IsHarmonic (uniqueInfiniteComponent hu) h ∧
      (∃ x y, h x ≠ h y) ∧ ∃ T₀ : ℕ,
        (∀ T : ℕ, IsDyadic T → T₀ ≤ T → ∀ x : uniqueInfiniteComponent hu,
          ‖pos x - (T : ℝ) • basis d 0‖ ≤ a * T →
            |h x| ≤ Real.exp (-c * (T : ℝ) ^ (1 / 8 : ℝ))) ∧
        PositiveDensity (uniqueInfiniteComponent hu)
          (farBalls (uniqueInfiniteComponent hu) a T₀)

/-- Problem 1.7 as printed: bounded on a set of positive density implies constant. -/
def PrintedProblem (d : ℕ) (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∃ hu : HasUniqueInfiniteOpenComponent ω,
    ∀ h : uniqueInfiniteComponent hu → ℝ, IsHarmonic (uniqueInfiniteComponent hu) h →
      (∃ M : ℝ, PositiveDensity (uniqueInfiniteComponent hu) {x | |h x| ≤ M}) → ∀ x y, h x = h y

/-- The theorem together with the failure of the printed problem. `a` and `c` depend on `d`
only. -/
def Problem17Disproof : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
    ∀ p : unitInterval, criticalProbability d < (p : ℝ) → (p : ℝ) < 1 →
      SmallOnDenseSet d p a c ∧ ¬ PrintedProblem d p

/-- **Input 3**, classical facts: `θ(p) > 0` above `p_c`, and almost surely there is exactly one
infinite open component. -/
def InfiniteClusterInput : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ p : unitInterval,
    criticalProbability d < (p : ℝ) → (p : ℝ) < 1 →
      0 < theta d p ∧ ∀ᵐ ω ∂latticeBondLaw d p, HasUniqueInfiniteOpenComponent ω

/-- **The target**, conditional on the three inputs from the literature. -/
def MainTheorem : Prop :=
  (∀ (d : ℕ) [NeZero d], 2 ≤ d → DarioGuHeatKernelD d) → ClusterDensityConcentrationInput →
    InfiniteClusterInput → Problem17Disproof

end RigidityAllD
