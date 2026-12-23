/-
The tail of the minimal scale at the origin (`EstimatesTailOrigin` of PiecesMoments.lean). The estimates about the origin come from three library statements, each with its own
random scale with a stretched exponential tail:

* `higherOrderRegularity_unitBond_holds`: the approximation of harmonic functions by harmonic
  polynomials and back (fields `lift` and `const`);
* `exists_higherRegularityInputs`: the lower bound for the number of vertices (field `dense`);
* `correctorQuantitativeInput_holds`: the oscillation of the corrector (field `plane`).

`armstrongDarioOrderZero_holds` gives that `A_0` consists of the constants. The bad event lies in
the union of the three events that a scale exceeds `T`, up to a null set.
-/
import RapidDecay.PiecesMoments
import PercolationClusterHomogenization.Proofs.Regularity.HigherOrderRegularityUnitBond
import PercolationClusterHomogenization.Proofs.Regularity.HigherRegularityInputs
import PercolationClusterHomogenization.Proofs.Regularity.GeneralOrderZeroHolds
import Rigidity.Proofs.Assembly.ProvedCorrectorQuantitative

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology Classical

namespace RigidityDecay

open LatticeProb.Percolation Rigidity.Proofs.Regularity Rigidity.External

variable {d : ℕ} {ω : Configuration d}

/-! ### The three inputs, at one configuration and above their scales -/

/-- From the regularity theorem: the fields `lift` and `const` about the origin in degree `m`. -/
theorem lift_const_of_regularity (C : OpenComponent ω) (m : ℕ) {X δ K : ℝ} {Kk : ℕ → ℝ}
    (hreg : ∀ k, ComponentPolynomialRegularityAt C k X δ (Kk k))
    (hzero : ∀ q ∈ harmonicGrowthSpace C 0, ∃ c : ℝ, ∀ x, q x = c)
    (hm : Kk m ≤ K) (h0 : Kk 0 ≤ K) {T : ℝ} (hXT : X ≤ T) (hT : 0 < T) :
    (∀ P ∈ harmonicPolynomials d m, ∃ q ∈ harmonicGrowthSpace C m, ∀ r : ℝ, T ≤ r →
      componentBallL2 C 0 r (q - restrictContinuumPolynomial C P) ≤
        K * r ^ (-δ) *
          continuumBallSeminorm (latticeEuclideanEmbedding (0 : Vertex d)) r
            (continuumPolynomial P)) ∧
    (∀ v : C → ℝ, (∀ x, componentLaplacian C v x = 0) → ∀ s : ℝ, 2 * T ≤ s →
      ∃ c : ℝ, ∀ r : ℝ, T ≤ r → r ≤ s / 2 →
        componentBallL2 C 0 r (fun x => v x - c) ≤ K * (r / s) * componentBallL2 C 0 s v) := by
  have h0emb : latticeEuclideanEmbedding (0 : Vertex d) = 0 := by
    ext i
    simp [latticeEuclideanEmbedding]
  constructor
  · intro P hP
    obtain ⟨-, hlift, -⟩ := hreg m
    obtain ⟨u, hu, hE⟩ := hlift ⟨P, hP⟩
    refine ⟨u, hu, fun r hr => ?_⟩
    have hr0 : (0 : ℝ) ≤ r := hT.le.trans hr
    rw [h0emb]
    refine (hE r (hXT.trans hr)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hr0 _)) (apply_nonneg _ _)
  · intro v hv s hs
    obtain ⟨-, -, hdec⟩ := hreg 0
    obtain ⟨w, hw, hE⟩ := hdec s (by linarith) v (fun x _ => by
      intro
      exact hv x)
    obtain ⟨c, hc⟩ := hzero w hw
    have hwc : w = fun _ => c := funext hc
    refine ⟨c, fun r hr hrs => ?_⟩
    have hr0 : (0 : ℝ) ≤ r := hT.le.trans hr
    have hs0 : (0 : ℝ) ≤ s := by linarith
    have h := hE r (hXT.trans hr) hrs
    rw [hwc, zero_add, pow_one] at h
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h0 (div_nonneg hr0 hs0)) (componentBallL2_nonneg C 0 s v)

/-- From the quantitative corrector estimate at exponent `1/2`: the field `plane` about the
origin. The estimate is used on the ball of radius `2r`, which contains a neighbour of each
vertex of the ball of radius `r`. -/
theorem plane_of_corrector (C : OpenComponent ω) (hC : C.supp.Infinite) {M C₀ K : ℝ}
    (hM : ∀ (q : Fin d → ℝ) (l : C → ℝ), IsCorrectedPlane C q l → ∀ r : ℝ, M ≤ r →
      ∀ a b a' b' : C,
        ‖latticeEuclideanEmbedding a.val - latticeEuclideanEmbedding (0 : Vertex d)‖ < r →
        ‖latticeEuclideanEmbedding b.val - latticeEuclideanEmbedding (0 : Vertex d)‖ < r →
        ‖latticeEuclideanEmbedding a'.val - latticeEuclideanEmbedding (0 : Vertex d)‖ < r →
        ‖latticeEuclideanEmbedding b'.val - latticeEuclideanEmbedding (0 : Vertex d)‖ < r →
        (componentGraph C).Adj a' b' →
        |(l a - ∑ i, q i * a.val i) - (l b - ∑ i, q i * b.val i)| +
            |(l a' - ∑ i, q i * a'.val i) - (l b' - ∑ i, q i * b'.val i)|
          ≤ C₀ * (∑ i, |q i|) * r ^ (1 / 2 : ℝ))
    (hK : C₀ * (2 : ℝ) ^ (1 / 2 : ℝ) ≤ K) {T : ℝ} (hMT : M ≤ T) (hT : 1 ≤ T) :
    ∀ (q : Fin d → ℝ) (l : C → ℝ), IsCorrectedPlane C q l → ∀ r : ℝ, T ≤ r →
      ∀ x ∈ componentEuclideanBall C 0 r, ∀ y ∈ componentEuclideanBall C 0 r,
        |(l x - componentSlope C q x) - (l y - componentSlope C q y)| ≤
          K * (∑ i, |q i|) * r ^ (1 / 2 : ℝ) := by
  intro q l hl r hr x hx y hy
  have hr1 : (1 : ℝ) ≤ r := hT.trans hr
  have hr0 : (0 : ℝ) ≤ r := zero_le_one.trans hr1
  have hxr := (mem_componentEuclideanBall C 0 r x).mp hx
  have hyr := (mem_componentEuclideanBall C 0 r y).mp hy
  have : Infinite C := hC.to_subtype
  obtain ⟨z, hz⟩ := exists_ne x
  obtain ⟨w⟩ := C.connected_toSimpleGraph.preconnected x z
  have hadj : (componentGraph C).Adj x w.snd :=
    w.adj_snd (SimpleGraph.Walk.not_nil_of_ne hz.symm)
  have h1 : dist (latticeEuclideanEmbedding w.snd.val) (latticeEuclideanEmbedding x.val) = 1 :=
    dist_embedding_adj hadj.symm
  have htri := dist_triangle (latticeEuclideanEmbedding w.snd.val)
    (latticeEuclideanEmbedding x.val) (latticeEuclideanEmbedding (0 : Vertex d))
  have hbound := hM q l hl (2 * r) (by linarith) x y x w.snd
    (by rw [← dist_eq_norm]; linarith) (by rw [← dist_eq_norm]; linarith)
    (by rw [← dist_eq_norm]; linarith) (by rw [← dist_eq_norm]; linarith) hadj
  have hq : (0 : ℝ) ≤ ∑ i, |q i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2r : (2 * r) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) :=
    Real.mul_rpow (by norm_num) hr0
  unfold componentSlope
  refine (le_add_of_nonneg_right (abs_nonneg _)).trans (hbound.trans ?_)
  rw [h2r]
  calc C₀ * (∑ i, |q i|) * ((2 : ℝ) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ))
      = C₀ * (2 : ℝ) ^ (1 / 2 : ℝ) * (∑ i, |q i|) * r ^ (1 / 2 : ℝ) := by ring
    _ ≤ K * (∑ i, |q i|) * r ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hq) (Real.rpow_nonneg hr0 _)

/-! ### The tails -/

/-- A scale which is `O_s(θ)` has a stretched exponential tail. -/
theorem scale_tail [NeZero d] {p : unitInterval} {X : Configuration d → ℝ} {s θ T : ℝ}
    (hO : IsOsBond d p X s θ) (hs : 0 ≤ s) (hθ : 0 < θ) (hT : 0 ≤ T) :
    latticeBondLaw d p {ω | T < X ω} ≤ ENNReal.ofReal (2 * Real.exp (-(T / θ) ^ s)) := by
  obtain ⟨hint, hle⟩ := hO
  set f : Configuration d → ℝ := fun ω => Real.exp (Real.rpow (max (X ω / θ) 0) s) with hf
  set a : ℝ := Real.exp ((T / θ) ^ s) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have hsub : {ω | T < X ω} ⊆ {ω | a ≤ f ω} := by
    intro ω hω
    have h1 : T / θ ≤ max (X ω / θ) 0 :=
      (div_le_div_of_nonneg_right (le_of_lt hω) hθ.le).trans (le_max_left _ _)
    exact Real.exp_le_exp.mpr (Real.rpow_le_rpow (div_nonneg hT hθ.le) h1 hs)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := latticeBondLaw d p)
    (Eventually.of_forall fun ω => (Real.exp_pos _).le) hint a
  have hreal : (latticeBondLaw d p).real {ω | a ≤ f ω} ≤ 2 * Real.exp (-(T / θ) ^ s) := by
    rw [Real.exp_neg, ← ha, ← div_eq_mul_inv, le_div_iff₀ ha0, mul_comm]
    exact hmarkov.trans hle
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hreal

/-- One tail bound against a weaker one with a smaller exponent and a larger scale. -/
theorem exp_tail_mono {s s₀ θ θ₀ T : ℝ} (hs : 0 ≤ s) (hss : s ≤ s₀) (hθ₀ : 0 < θ₀)
    (hθθ : θ₀ ≤ θ) (hT : 0 ≤ T) :
    Real.exp (-(T / θ₀) ^ s₀) ≤ Real.exp 1 * Real.exp (-(T / θ) ^ s) := by
  have hθ : 0 < θ := hθ₀.trans_le hθθ
  have key : (T / θ) ^ s ≤ (T / θ₀) ^ s₀ + 1 := by
    rcases le_total T θ₀ with h | h
    · have h1 : (T / θ) ^ s ≤ 1 :=
        Real.rpow_le_one (div_nonneg hT hθ.le) ((div_le_one hθ).mpr (h.trans hθθ)) hs
      have h2 : 0 ≤ (T / θ₀) ^ s₀ := Real.rpow_nonneg (div_nonneg hT hθ₀.le) _
      linarith
    · have h1 : (T / θ) ^ s ≤ (T / θ₀) ^ s :=
        Real.rpow_le_rpow (div_nonneg hT hθ.le) (div_le_div_of_nonneg_left hT hθ₀ hθθ) hs
      have h2 : (T / θ₀) ^ s ≤ (T / θ₀) ^ s₀ :=
        Real.rpow_le_rpow_of_exponent_le ((one_le_div hθ₀).mpr h) hss
      linarith
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Three stretched exponential tails add up to one. -/
theorem three_tails {s₁ s₂ s₃ θ₁ θ₂ θ₃ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs₃ : 0 < s₃)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hθ₃ : 0 < θ₃) :
    ∃ s θ : ℝ, 0 < s ∧ 0 < θ ∧ ∀ T : ℝ, 0 ≤ T →
      2 * Real.exp (-(T / θ₁) ^ s₁) + 2 * Real.exp (-(T / θ₂) ^ s₂) +
          2 * Real.exp (-(T / θ₃) ^ s₃) ≤ θ * Real.exp (-(T / θ) ^ s) := by
  set s : ℝ := min s₁ (min s₂ s₃) with hs
  set θ : ℝ := max (6 * Real.exp 1) (max θ₁ (max θ₂ θ₃)) with hθ
  have hs0 : 0 < s := lt_min hs₁ (lt_min hs₂ hs₃)
  have h6 : 6 * Real.exp 1 ≤ θ := le_max_left _ _
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) h6
  have hm : max θ₁ (max θ₂ θ₃) ≤ θ := le_max_right _ _
  refine ⟨s, θ, hs0, hθ0, fun T hT => ?_⟩
  have e1 := exp_tail_mono (T := T) hs0.le (min_le_left _ _ : s ≤ s₁) hθ₁
    ((le_max_left _ _).trans hm) hT
  have e2 := exp_tail_mono (T := T) hs0.le
    ((min_le_right _ _).trans (min_le_left _ _) : s ≤ s₂) hθ₂
    (((le_max_left _ _).trans (le_max_right _ _)).trans hm) hT
  have e3 := exp_tail_mono (T := T) hs0.le
    ((min_le_right _ _).trans (min_le_right _ _) : s ≤ s₃) hθ₃
    (((le_max_right _ _).trans (le_max_right _ _)).trans hm) hT
  have h := mul_le_mul_of_nonneg_right h6 (Real.exp_pos (-(T / θ) ^ s)).le
  linarith

/-! ### The piece -/

theorem estimatesTailOrigin_holds (d : ℕ) [NeZero d] (hd : 3 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    EstimatesTailOrigin d p := by
  have hd2 : 2 ≤ d := by omega
  intro m
  obtain ⟨s₁, δ, θ₁, hs₁, hδ, hθ₁, Kk, hKk, X₁, -, -, hO₁, hae₁⟩ :=
    higherOrderRegularity_unitBond_holds hd2 hpc
  obtain ⟨s₂, θ₂, _, _, _, κ₀, hs₂, hθ₂, -, -, -, -, hκ₀, _, _, -, -, X₂, -, -, hO₂, hae₂⟩ :=
    exists_higherRegularityInputs hd2 hpc hp1
  obtain ⟨s₃, C₀, hs₃, hC₀, hx⟩ :=
    Rigidity.Assembly.EveryDimension.correctorQuantitativeInput_holds d hd2 p hpc hp1
      (1 / 2) (by norm_num)
  obtain ⟨M, -, -, hO₃, hae₃⟩ := hx 0
  obtain ⟨_, _, _, -, -, -, X₀, -, -, -, -, hae₀⟩ := armstrongDarioOrderZero_holds d hd2 p hpc hp1
  obtain ⟨s, θ, hs, hθ, htail⟩ := three_tails hs₁ hs₂ hs₃ hθ₁ hθ₂ hC₀
  set K : ℝ := max (Kk m) (max (Kk 0) (C₀ * (2 : ℝ) ^ (1 / 2 : ℝ))) with hK
  have hKm : Kk m ≤ K := le_max_left _ _
  have hK0 : Kk 0 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKC : C₀ * (2 : ℝ) ^ (1 / 2 : ℝ) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨δ, K, κ₀, s, θ, hδ, lt_of_lt_of_le (hKk m) hKm, hκ₀, hs, hθ, fun T hT => ?_⟩
  have hT0 : (0 : ℝ) ≤ T := zero_le_one.trans hT
  have hsub : latticeBondLaw d p {ω | ¬ ∃ h : HasUniqueInfiniteOpenComponent ω,
        EstimatesAt (uniqueInfiniteComponent h) m δ K κ₀ 0 T} ≤
      latticeBondLaw d p (({ω | T < X₁ ω} ∪ {ω | T < X₂ ω}) ∪ {ω | T < M ω}) := by
    apply measure_mono_ae
    filter_upwards [hae₁, hae₂, hae₃, hae₀] with ω h1 h2 h3 h0 hbad
    by_contra hgood
    apply hbad
    have hX₁ : X₁ ω ≤ T := not_lt.mp fun h => hgood (Or.inl (Or.inl h))
    have hX₂ : X₂ ω ≤ T := not_lt.mp fun h => hgood (Or.inl (Or.inr h))
    have hMT : M ω ≤ T := not_lt.mp fun h => hgood (Or.inr h)
    obtain ⟨hU, hreg⟩ := h1
    have h : HasUniqueInfiniteOpenComponent ω := hU
    refine ⟨h, ?_⟩
    have hzero : ∀ q ∈ harmonicGrowthSpace (uniqueInfiniteComponent h) 0,
        ∃ c : ℝ, ∀ x, q x = c := by
      intro q hq
      obtain ⟨-, hL⟩ := h0
      obtain ⟨hfin, hrank, -⟩ := hL h
      obtain ⟨c, hc⟩ := harmonicGrowthSpace_zero_eq_const _ hfin hrank q hq
      exact ⟨c, fun x => congrFun hc x⟩
    have hlc := lift_const_of_regularity (uniqueInfiniteComponent h) m (hreg h).2 hzero
      hKm hK0 hX₁ (lt_of_lt_of_le zero_lt_one hT)
    exact
      { dense := fun r hr => (h2 h).1.1 r (hX₂.trans hr)
        lift := hlc.1
        const := hlc.2
        plane := plane_of_corrector (uniqueInfiniteComponent h)
          (uniqueInfiniteComponent_infinite h) (h3 h) hKC hMT hT }
  refine hsub.trans ((measure_union_le _ _).trans
    ((add_le_add (measure_union_le _ _) le_rfl).trans ?_))
  refine (add_le_add (add_le_add (scale_tail hO₁ hs₁.le hθ₁ hT0)
    (scale_tail hO₂ hs₂.le hθ₂ hT0)) (scale_tail hO₃ hs₃.le hC₀ hT0)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (htail T hT0)

end RigidityDecay

#print axioms RigidityDecay.estimatesTailOrigin_holds
