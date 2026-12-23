/- The estimate at one scale, from the passage back to the lattice points, `LocalContinuum`, the
passage to the cubes and the derivative of the Laplacian. -/
import RigidityAllD.WeightTools

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory
open scoped BigOperators Topology Classical Laplacian

namespace RigidityAllD

variable {d : ℕ}

/-! ## Annuli and `L²` norms -/

lemma measurableSet_annulus (L R j : ℕ) : MeasurableSet (annulus d L R j) := by
  have h : Continuous fun x : Rd d => radius L x := by
    unfold radius
    fun_prop
  exact ((isClosed_le continuous_const h).inter (isClosed_le h continuous_const)).measurableSet

lemma annulus_mono (L R : ℕ) {i j : ℕ} (h : i ≤ j) : annulus d L R i ⊆ annulus d L R j := by
  intro x hx
  constructor
  · refine le_trans ?_ hx.1
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_right₀ (by norm_num) h)
  · refine hx.2.trans ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right h 1)) (Nat.cast_nonneg _)

lemma normL2_nonneg' (A : Set (Rd d)) (f : Rd d → ℝ) : 0 ≤ normL2 A f := Real.sqrt_nonneg _

lemma normL2_le_of_abs_le {A B : Set (Rd d)} (hA : MeasurableSet A) (hAB : A ⊆ B)
    {f g : Rd d → ℝ} (hg : IntegrableOn (fun x => g x ^ 2) B) (h : ∀ x ∈ A, |f x| ≤ g x) :
    normL2 A f ≤ normL2 B g := by
  refine Real.sqrt_le_sqrt ?_
  calc ∫ x in A, f x ^ 2 ≤ ∫ x in A, g x ^ 2 := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hg.mono_set hAB) ?_
        filter_upwards [ae_restrict_mem hA] with x hx
        have := pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2
        rwa [sq_abs] at this
    _ ≤ ∫ x in B, g x ^ 2 :=
        setIntegral_mono_set hg (ae_of_all _ fun _ => sq_nonneg _)
          (LE.le.eventuallySubset hAB)

lemma normL2_const_mul (A : Set (Rd d)) (c : ℝ) (f : Rd d → ℝ) :
    normL2 A (fun x => c * f x) = |c| * normL2 A f := by
  unfold normL2
  simp only [mul_pow]
  rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-! ## The derivative of the Laplacian -/

lemma laplacian_eq_sum_apply (U : Rd d → ℝ) :
    Δ U = fun x => ∑ i, (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Rd d) ℝ
      ![EuclideanSpace.basisFun (Fin d) ℝ i, EuclideanSpace.basisFun (Fin d) ℝ i])
        (iteratedFDeriv ℝ 2 U x) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis U
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  rfl

lemma contDiff_laplacian {U : Rd d → ℝ} (hU : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) U) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Δ U) := by
  rw [laplacian_eq_sum_apply]
  refine ContDiff.sum fun i _ => ?_
  exact (ContinuousLinearMap.contDiff _).comp (hU.iteratedFDeriv_right (by norm_cast))

lemma norm_fderiv_laplacian_le {U : Rd d → ℝ} (hU : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) U)
    (z : Rd d) : ‖fderiv ℝ (Δ U) z‖ ≤ d * ‖iteratedFDeriv ℝ 3 U z‖ := by
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 U) z :=
    hU.differentiable_iteratedFDeriv (m := 2) (by norm_cast) z
  set D := fderiv ℝ (iteratedFDeriv ℝ 2 U) z with hD
  set b := EuclideanSpace.basisFun (Fin d) ℝ with hb
  set A : Fin d → (Rd d [×2]→L[ℝ] ℝ) →L[ℝ] ℝ := fun i =>
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Rd d) ℝ ![b i, b i] with hA
  have h : HasFDerivAt (Δ U) (∑ i, (A i).comp D) z := by
    rw [laplacian_eq_sum_apply]
    exact HasFDerivAt.fun_sum fun i _ => (A i).hasFDerivAt.comp z hdiff.hasFDerivAt
  rw [h.fderiv, ← norm_fderiv_iteratedFDeriv, ← hD]
  refine (norm_sum_le _ _).trans ?_
  have hi : ∀ i : Fin d, ‖(A i).comp D‖ ≤ ‖D‖ := by
    intro i
    refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg D) fun y => ?_
    change ‖(D y) ![b i, b i]‖ ≤ ‖D‖ * ‖y‖
    refine ((D y).le_opNorm _).trans ?_
    have h1 : ∏ j, ‖(![b i, b i] : Fin 2 → Rd d) j‖ = 1 := by
      simp [Fin.prod_univ_two, b.norm_eq_one]
    rw [h1, mul_one]
    exact D.le_opNorm y
  refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
  simp

/-! ## The triadic side -/

lemma exists_triadic_side {R : ℕ} (hR : 1 ≤ R) :
    ∃ m : ℕ, Real.sqrt R ≤ (3 : ℝ) ^ m ∧ (3 : ℝ) ^ m < 3 * Real.sqrt R := by
  have hex : ∃ m : ℕ, Real.sqrt R ≤ (3 : ℝ) ^ m :=
    (pow_unbounded_of_one_lt (Real.sqrt R) (by norm_num : (1 : ℝ) < 3)).imp fun _ h => h.le
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  have h1 : 1 ≤ Real.sqrt R := Real.one_le_sqrt.2 (by exact_mod_cast hR)
  rcases h : Nat.find hex with _ | k
  · rw [pow_zero]
    linarith
  · have h2 := Nat.find_min hex (show k < Nat.find hex by omega)
    rw [pow_succ']
    exact mul_lt_mul_of_pos_left (not_le.1 h2) (by norm_num)

/-- The estimate at one scale. -/
theorem perScale_of (hsampling : Sampling) (hvalues : Values) (hsamples : Samples)
    (hcubeV : CubeValues) (hcubeL : CubeLaplace) : PerScalePiece := by
  intro d hd P _ hreg hloc θ κ C₀ hθ hκ hC₀
  obtain ⟨Cw, Lw, hCw, hw⟩ := hreg
  obtain ⟨CL, Lc, hCL, hlc⟩ := hloc
  obtain ⟨C8, R8, h8C, h8⟩ := hsampling d hd Cw θ κ hCw hθ hκ
  obtain ⟨C10, R10, h10C, h10⟩ := hvalues d hd Cw θ κ C₀ hCw hθ hκ hC₀
  obtain ⟨C11, R11, h11C, h11⟩ := hsamples d hd Cw θ κ C₀ hCw hθ hκ hC₀
  obtain ⟨C12, R12, h12C, h12⟩ := hcubeV d hd Cw hCw
  obtain ⟨C13, R13, h13C, h13⟩ := hcubeL d hd Cw θ hCw hθ
  set T : ℝ := max 2 (6 * Real.sqrt d) with hT
  set K1 : ℝ := C13 * (C11 + d * C8) + 2 * C8 with hK1
  set K2 : ℝ := C12 * C8 + C10 with hK2
  set C : ℝ := max (C12 * CL * (C13 * C11) + C10) (C12 * CL * K1 + K2) with hC
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, max Lw (max Lc (max R8 (max R10 (max R11 (max R12 (max R13 ⌈T ^ 8⌉₊)))))),
    hCpos, ?_⟩
  intro ω K L R hL hR hL1 hLR hH hD v
  simp only [max_le_iff] at hL1
  obtain ⟨hLw, hLc, hL8, hL10, hL11, hL12, hL13, hLT⟩ := hL1
  -- the scales
  have hRT : T ^ 8 ≤ (R : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans hLT hLR)
  have hT2 : (2 : ℝ) ≤ T := le_max_left _ _
  have htauT : T ≤ tau R := le_tau (le_trans zero_le_two hT2) hRT
  set τ : ℝ := tau R with hτ
  set s : ℝ := scale R with hs
  have hτ2 : 2 ≤ τ := hT2.trans htauT
  have hτ1 : (1 : ℝ) ≤ τ := le_trans one_le_two hτ2
  have hτpos : 0 < τ := lt_of_lt_of_le one_pos hτ1
  have hτd : 6 * Real.sqrt d ≤ τ := le_trans (le_max_right _ _) htauT
  have hsτ : s * τ = R := scale_mul_tau hτpos
  have hτ8 : τ ^ 8 = R := tau_pow_eight R
  have hsτ7 : s = τ ^ 7 := by
    have : s * τ = τ ^ 7 * τ := by rw [hsτ, ← hτ8]; ring
    exact mul_right_cancel₀ hτpos.ne' this
  have hspos : 0 < s := hsτ7 ▸ pow_pos hτpos 7
  have hτs : τ ≤ s := hsτ7 ▸ le_self_pow₀ hτ1 (by norm_num)
  have hsd : Real.sqrt d ≤ s :=
    le_trans (le_trans (by linarith [Real.sqrt_nonneg (d : ℝ)]) hτd) hτs
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ (R : ℝ) := hτ8 ▸ one_le_pow₀ hτ1
    exact_mod_cast this
  -- the weight and the smoothed function
  set Φ : Rd d → ℝ := Phi P L with hΦ
  have hwat : WeightAt Φ Cw L R :=
    ⟨(hw L hL hLw).1, ((hw L hL hLw).2 R hR hLR).1, ((hw L hL hLw).2 R hR hLR).2⟩
  obtain ⟨hUc, hS⟩ := h8 Φ L R hLR (hL8.trans hLR) hwat ω K v
  set vR : K → ℝ := cut (annulus d L R 4) v with hvR
  set U : Rd d → ℝ := smoothU K θ κ s vR with hU
  set V : ℝ := normK (annulus d L R 4) (fun x : K => Real.exp (Φ (pos x)) * v x) with hV
  set F0 : ℝ := normK (annulus d L R 4)
    (fun x : K => Real.exp (Φ (pos x)) * componentLaplacian K v x) with hF0
  have hV0 : 0 ≤ V := normK_nonneg _ _
  have hF00 : 0 ≤ F0 := normK_nonneg _ _
  have h13s : annulus d L R 1 ⊆ annulus d L R 3 := annulus_mono L R (by norm_num)
  have h23s : annulus d L R 2 ⊆ annulus d L R 3 := annulus_mono L R (by norm_num)
  have habs : ∀ (x : Rd d) (a b : ℝ), |a| ≤ b → |Real.exp (Φ x) * a| ≤ Real.exp (Φ x) * b := by
    intro x a b hab
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hab (Real.exp_pos _).le
  -- the majorants of `U` and of its gradient
  obtain ⟨N0, hN0nn, hN0, hN0i, hN0b⟩ := hS 0 le_rfl hspos.le 0 (by norm_num)
  obtain ⟨N1, hN1nn, hN1, hN1i, hN1b⟩ := hS (Real.sqrt d) (Real.sqrt_nonneg _) hsd 1 (by norm_num)
  rw [pow_zero, inv_one, mul_one] at hN0b
  rw [pow_one] at hN1b
  have hgrad : ∀ x ∈ annulus d L R 3, ∀ z : Rd d, ‖z - x‖ ≤ Real.sqrt d →
      ‖fderiv ℝ U z‖ ≤ N1 x := by
    intro x hx z hz
    have := hN1 x hx z hz
    rwa [norm_iteratedFDeriv_one] at this
  -- the derivative of the Laplacian of the smoothed function
  have hder0 : normL2 (annulus d L R 2) (fun x => Real.exp (Φ x) * U x) ≤ C8 * V := by
    refine le_trans (normL2_le_of_abs_le (measurableSet_annulus L R 2) h23s hN0i
      fun x hx => ?_) hN0b
    refine habs x _ _ ?_
    have := hN0 x (h23s hx) x (by simp)
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have hder1 : normL2 (annulus d L R 2) (fun x => Real.exp (Φ x) * ‖fderiv ℝ U x‖) ≤
      C8 * s⁻¹ * V := by
    refine le_trans (normL2_le_of_abs_le (measurableSet_annulus L R 2) h23s hN1i
      fun x hx => ?_) hN1b
    refine habs x _ _ ?_
    rw [abs_norm]
    exact hgrad x (h23s hx) x (by simp)
  -- from the lattice points to the triadic cubes
  obtain ⟨m, hm1, hm2⟩ := exists_triadic_side hR1
  set b : ℝ := (3 : ℝ) ^ m with hb
  have hb0 : 0 ≤ b := by positivity
  have hsqrtR : Real.sqrt R = τ ^ 4 := by
    rw [← hτ8, show τ ^ 8 = (τ ^ 4) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [hsqrtR] at hm2
  have hbρ : 2 * Real.sqrt d * b ≤ s := by
    have h1 : 2 * Real.sqrt d * b ≤ 2 * Real.sqrt d * (3 * τ ^ 4) :=
      mul_le_mul_of_nonneg_left hm2.le (by positivity)
    have h2 : (6 * Real.sqrt d) * τ ^ 4 ≤ τ * τ ^ 4 :=
      mul_le_mul_of_nonneg_right hτd (by positivity)
    have h3 : τ ^ 5 ≤ τ ^ 7 := pow_le_pow_right₀ hτ1 (by norm_num)
    rw [hsτ7]
    have e1 : 2 * Real.sqrt d * (3 * τ ^ 4) = (6 * Real.sqrt d) * τ ^ 4 := by ring
    have e2 : τ * τ ^ 4 = τ ^ 5 := by ring
    linarith
  have hbτ : b * τ ≤ s := by
    have h1 : b * τ ≤ 3 * τ ^ 4 * τ := mul_le_mul_of_nonneg_right hm2.le hτpos.le
    have h2 : 3 * τ ^ 5 ≤ τ ^ 2 * τ ^ 5 := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith
    rw [hsτ7]
    have e1 : 3 * τ ^ 4 * τ = 3 * τ ^ 5 := by ring
    have e2 : τ ^ 2 * τ ^ 5 = τ ^ 7 := by ring
    linarith
  obtain ⟨N3, hN3nn, hN3, hN3i, hN3b⟩ := hS (2 * Real.sqrt d * b) (by positivity) hbρ 3 le_rfl
  set σ : ℝ := (s ^ 2)⁻¹ * τ⁻¹ with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hforth : normL2 (annulus d L R 2) (fun x => Real.exp (Φ x) * Δ U x) ≤
      C13 * C11 * F0 + C13 * (C11 + d * C8) * σ * V := by
    have hNi : IntegrableOn (fun x => (Real.exp (Φ x) * (d * N3 x)) ^ 2) (annulus d L R 3) := by
      refine IntegrableOn.congr_fun (Integrable.const_mul hN3i ((d : ℝ) ^ 2))
        (fun x _ => ?_) (measurableSet_annulus L R 3)
      ring
    have h := h13 Φ L R hLR (hL13.trans hLR) hwat ω K hD m hm1 (by rw [hsqrtR]; exact hm2)
      (Δ U) (fun x => d * N3 x) (contDiff_laplacian hUc)
      (fun x => mul_nonneg (Nat.cast_nonneg _) (hN3nn x))
      (fun x hx z hz => (norm_fderiv_laplacian_le hUc z).trans
        (mul_le_mul_of_nonneg_left (hN3 x hx z hz) (Nat.cast_nonneg _))) hNi
    have hsm := h11 Φ L R hLR (hL11.trans hLR) hwat ω K hH v
    have hNb : normL2 (annulus d L R 3) (fun x => Real.exp (Φ x) * (d * N3 x)) ≤
        d * (C8 * (s ^ 3)⁻¹ * V) := by
      have e : (fun x => Real.exp (Φ x) * (d * N3 x)) =
          fun x => (d : ℝ) * (Real.exp (Φ x) * N3 x) := by
        funext x
        ring
      rw [e, normL2_const_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left hN3b (Nat.cast_nonneg _)
    have hb3 : b * (s ^ 3)⁻¹ ≤ σ := by
      rw [hσ, ← mul_inv, ← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have := mul_le_mul_of_nonneg_right hbτ (sq_nonneg s)
      have e1 : b * τ * s ^ 2 = b * (s ^ 2 * τ) := by ring
      have e2 : s * s ^ 2 = s ^ 3 := by ring
      linarith
    refine h.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hNb hb0
    have h2 : b * (d * (C8 * (s ^ 3)⁻¹ * V)) ≤ d * C8 * σ * V := by
      have h3 := mul_le_mul_of_nonneg_left hb3 (show (0 : ℝ) ≤ d * C8 * V by positivity)
      have e1 : d * C8 * V * (b * (s ^ 3)⁻¹) = b * (d * (C8 * (s ^ 3)⁻¹ * V)) := by ring
      have e2 : d * C8 * V * σ = d * C8 * σ * V := by ring
      linarith
    have h4 : C11 * (s ^ 2)⁻¹ * τ⁻¹ * V = C11 * σ * V := by rw [hσ]; ring
    rw [h4] at hsm
    refine (mul_le_mul_of_nonneg_left (add_le_add hsm (h1.trans h2)) h13C.le).trans
      (le_of_eq ?_)
    ring
  -- from the continuum back to the lattice points
  have hback : normK (annulus d L R 0) (fun x : K => Real.exp (Φ (pos x)) * v x) ≤
      C12 * normL2 (annulus d L R 1) (fun x => Real.exp (Φ x) * U x) + C10 * s ^ 2 * F0 +
        K2 * τ⁻¹ * V := by
    have h1 := h12 Φ L R hLR (hL12.trans hLR) hwat ω K U N1 hUc hN1nn
      (fun x hx z hz => hgrad x (h13s hx) z hz) (IntegrableOn.mono_set hN1i h13s)
    have h2 : normL2 (annulus d L R 1) (fun x => Real.exp (Φ x) * N1 x) ≤ C8 * τ⁻¹ * V := by
      refine le_trans (normL2_le_of_abs_le (measurableSet_annulus L R 1) h13s hN1i
        fun x _ => ?_) (hN1b.trans ?_)
      · exact habs x _ _ (le_of_eq (abs_of_nonneg (hN1nn x)))
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (inv_anti₀ hτpos hτs) h8C.le) hV0
    have h3 := h10 Φ L R hLR (hL10.trans hLR) hwat ω K hH v
    have h4 : normK (annulus d L R 0) (fun x : K => Real.exp (Φ (pos x)) * (U (pos x) - v x)) ≤
        normK (annulus d L R 3) (fun x : K => Real.exp (Φ (pos x)) * (U (pos x) - v x)) := by
      rw [normK_annulus, normK_annulus]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
        fun _ _ _ => sq_nonneg _)
      exact mem_annulusSites.2 (annulus_mono L R (by norm_num) (mem_annulusSites.1 hx))
    have h5 : normK (annulus d L R 0) (fun x : K => Real.exp (Φ (pos x)) * v x) ≤
        normK (annulus d L R 0) (fun x : K => Real.exp (Φ (pos x)) * U (pos x)) +
          normK (annulus d L R 0) (fun x : K => Real.exp (Φ (pos x)) * (U (pos x) - v x)) := by
      rw [normK_annulus, normK_annulus, normK_annulus]
      have e : ∀ x : K, (Real.exp (Φ (pos x)) * v x) ^ 2 =
          (Real.exp (Φ (pos x)) * U (pos x) +
            -(Real.exp (Φ (pos x)) * (U (pos x) - v x))) ^ 2 := fun x => by ring
      simp only [e]
      refine (sqrt_sum_add_sq_le _ _ _).trans (le_of_eq ?_)
      simp only [neg_sq]
    have h6 := mul_le_mul_of_nonneg_left (add_le_add_left h2
      (normL2 (annulus d L R 1) (fun x => Real.exp (Φ x) * U x))) h12C.le
    have h7 : normL2 (annulus d L R 1) (fun x => Real.exp (Φ x) * N1 x) +
        normL2 (annulus d L R 1) (fun x => Real.exp (Φ x) * U x) =
        normL2 (annulus d L R 1) (fun x => Real.exp (Φ x) * U x) +
          normL2 (annulus d L R 1) (fun x => Real.exp (Φ x) * N1 x) := add_comm _ _
    have h8' := h1.trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl (normL2 (annulus d L R 1) (fun x => Real.exp (Φ x) * U x))) h2) h12C.le)
    have e : K2 * τ⁻¹ * V = C12 * (C8 * τ⁻¹ * V) + C10 * τ⁻¹ * V := by rw [hK2]; ring
    linarith [h4.trans h3]
  -- the continuum estimate and the sum of the parts
  set w : ℝ := Real.sqrt τ with hwdef
  have hw1 : 1 ≤ w := Real.one_le_sqrt.2 hτ1
  have hwpos : 0 < w := lt_of_lt_of_le one_pos hw1
  have hww : w * w = τ := Real.mul_self_sqrt hτpos.le
  have hrpow : (R : ℝ) ^ (-2 + 3 / 16 : ℝ) = (s ^ 2)⁻¹ * w⁻¹ := by
    set a : ℝ := (R : ℝ) ^ (1 / 16 : ℝ) with ha
    have ha0 : 0 < a := Real.rpow_pos_of_pos (by exact_mod_cast hR1) _
    have hτa : τ = a ^ 2 := by
      rw [ha, ← Real.rpow_mul_natCast (Nat.cast_nonneg _), hτ, tau]
      norm_num
    have hwa : w = a := by rw [hwdef, hτa, Real.sqrt_sq ha0.le]
    have hsa : s = a ^ 14 := by
      rw [hsτ7, hτa, ← pow_mul]
    have e : (-2 + 3 / 16 : ℝ) = (1 / 16 : ℝ) * (-((29 : ℕ) : ℝ)) := by norm_num
    rw [e, Real.rpow_mul (Nat.cast_nonneg _), ← ha, Real.rpow_neg ha0.le, Real.rpow_natCast,
      hwa, hsa, ← mul_inv]
    congr 1
    ring
  have hcont := hlc L R hL hR hLc hLR U hUc
  rw [← hs, ← hτ, ← hwdef, ← hΦ] at hcont
  have hcont' : (s ^ 2)⁻¹ * w⁻¹ * normL2 (annulus d L R 1) (fun x => Real.exp (Φ x) * U x) ≤
      CL * (C13 * C11 * F0 + K1 * σ * V) := by
    refine hcont.trans (mul_le_mul_of_nonneg_left ?_ hCL.le)
    have h1 : (R : ℝ)⁻¹ *
        normL2 (annulus d L R 2) (fun x => Real.exp (Φ x) * ‖fderiv ℝ U x‖) ≤ C8 * σ * V := by
      refine (mul_le_mul_of_nonneg_left hder1 (by positivity)).trans (le_of_eq ?_)
      rw [hσ, ← hsτ]
      field_simp
    have h2 : ((R : ℝ) ^ 2)⁻¹ *
        normL2 (annulus d L R 2) (fun x => Real.exp (Φ x) * U x) ≤ C8 * σ * V := by
      have h3 : ((R : ℝ) ^ 2)⁻¹ ≤ σ := by
        rw [hσ, ← mul_inv, ← hsτ, mul_pow]
        refine inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
        exact le_self_pow₀ hτ1 two_ne_zero
      refine (mul_le_mul h3 hder0 (normL2_nonneg' _ _) hσ0).trans (le_of_eq ?_)
      ring
    have e : K1 * σ * V = C13 * (C11 + d * C8) * σ * V + C8 * σ * V + C8 * σ * V := by
      rw [hK1]; ring
    linarith
  -- the conclusion
  rw [hrpow]
  have hw1' : w⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw1
  have hstep : (s ^ 2)⁻¹ * w⁻¹ *
      normK (annulus d L R 0) (fun x : K => Real.exp (Φ (pos x)) * v x) ≤
      (C12 * CL * (C13 * C11) + C10) * F0 + (C12 * CL * K1 + K2) * σ * V := by
    have h1 := mul_le_mul_of_nonneg_left hback
      (show 0 ≤ (s ^ 2)⁻¹ * w⁻¹ by positivity)
    have h2 := mul_le_mul_of_nonneg_left hcont' h12C.le
    have h3 : (s ^ 2)⁻¹ * w⁻¹ * (C10 * s ^ 2 * F0) ≤ C10 * F0 := by
      have e : (s ^ 2)⁻¹ * w⁻¹ * (C10 * s ^ 2 * F0) = w⁻¹ * (C10 * F0) := by
        field_simp
      rw [e]
      exact mul_le_of_le_one_left (by positivity) hw1'
    have h4 : (s ^ 2)⁻¹ * w⁻¹ * (K2 * τ⁻¹ * V) ≤ K2 * σ * V := by
      have e : (s ^ 2)⁻¹ * w⁻¹ * (K2 * τ⁻¹ * V) = w⁻¹ * (K2 * σ * V) := by
        rw [hσ]; ring
      rw [e]
      exact mul_le_of_le_one_left (by positivity) hw1'
    refine h1.trans ?_
    rw [mul_add, mul_add]
    have e1 : (s ^ 2)⁻¹ * w⁻¹ *
        (C12 * normL2 (annulus d L R 1) (fun x => Real.exp (Φ x) * U x)) =
        C12 * ((s ^ 2)⁻¹ * w⁻¹ *
          normL2 (annulus d L R 1) (fun x => Real.exp (Φ x) * U x)) := by ring
    have e2 : (C12 * CL * (C13 * C11) + C10) * F0 + (C12 * CL * K1 + K2) * σ * V =
        C12 * (CL * (C13 * C11 * F0 + K1 * σ * V)) + C10 * F0 + K2 * σ * V := by ring
    rw [e1, e2]
    exact add_le_add (add_le_add h2 h3) h4
  refine hstep.trans ?_
  have e : C * w⁻¹ * ((s ^ 2)⁻¹ * w⁻¹) * V = C * σ * V := by
    rw [hσ, ← hww, mul_inv w w]
    ring
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hF00)
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hσ0) hV0)

end RigidityAllD

#print axioms RigidityAllD.perScale_of
