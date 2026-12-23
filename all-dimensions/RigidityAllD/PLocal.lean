/- The localized estimate on an annulus, from the continuum lemma, the two shifted weights and the
cut-offs. -/
import RigidityAllD.StatementsB

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Metric
open scoped ContDiff Laplacian Topology

namespace RigidityAllD

variable {d : ℕ}

private lemma le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

private lemma laplacian_sum_pd {f : Rd d → ℝ} (hf : ContDiff ℝ ∞ f) (x : Rd d) :
    Δ f x = ∑ i, pd i (pd i f) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (le_infty 2)).differentiable
      one_ne_zero).differentiableAt
  rw [iteratedFDeriv_two_apply]
  unfold pd
  rw [fderiv_clm_apply hdf (differentiableAt_const _)]
  simp [EuclideanSpace.basisFun_apply]

private lemma contDiff_pd {f : Rd d → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (pd i f) :=
  (hf.fderiv_right (m := ∞) (by exact_mod_cast le_top)).clm_apply contDiff_const

private lemma continuous_laplacian {f : Rd d → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (Δ f) := by
  have e : Δ f = fun x => ∑ i, pd i (pd i f) x := funext (laplacian_sum_pd hf)
  rw [e]
  exact continuous_finsetSum _ fun i _ => (contDiff_pd (contDiff_pd hf i) i).continuous

private lemma pd_mul {f g : Rd d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin d)
    (x : Rd d) : pd i (fun y => f y * g y) x = f x * pd i g x + g x * pd i f x := by
  unfold pd
  rw [fderiv_fun_mul (hf.differentiable (by norm_num)).differentiableAt
    (hg.differentiable (by norm_num)).differentiableAt]
  simp

private lemma laplacian_mul {f g : Rd d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : Rd d) : Δ (fun y => f y * g y) x =
      f x * Δ g x + 2 * (∑ i, pd i f x * pd i g x) + g x * Δ f x := by
  rw [laplacian_sum_pd (hf.mul hg), laplacian_sum_pd hf, laplacian_sum_pd hg,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : pd i (fun y => f y * g y) = fun y => f y * pd i g y + g y * pd i f y :=
    funext (pd_mul hf hg i)
  have h1 : ContDiff ℝ ∞ (fun y => f y * pd i g y) := hf.mul (contDiff_pd hg i)
  have h2 : ContDiff ℝ ∞ (fun y => g y * pd i f y) := hg.mul (contDiff_pd hf i)
  have e2 : pd i (fun y => f y * pd i g y + g y * pd i f y) x =
      pd i (fun y => f y * pd i g y) x + pd i (fun y => g y * pd i f y) x := by
    have h := fderiv_fun_add (𝕜 := ℝ) (h1.differentiable (by norm_num) x)
      (h2.differentiable (by norm_num) x)
    exact congrArg (fun T => T (EuclideanSpace.single i 1)) h
  rw [e, e2, pd_mul hf (contDiff_pd hg i), pd_mul hg (contDiff_pd hf i)]
  ring

private lemma laplacian_comp_smul {f : Rd d → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) (x : Rd d) :
    Δ (fun y => f (a • y)) x = a ^ 2 * Δ f (a • x) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (fun y => f (a • y))
      (EuclideanSpace.basisFun (Fin d) ℝ),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (EuclideanSpace.basisFun (Fin d) ℝ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_comp_const_smul (i := 2) a (hf.of_le (le_infty 2))]
  simp

private lemma sqrt_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  nlinarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

set_option maxHeartbeats 1000000 in
-- one long chain of estimates
theorem localStep : PLocal := by
  intro hCarl hCut d hd P hP hF
  obtain ⟨-, -, -, hδ, -⟩ := id hP
  obtain ⟨C0, c, hC0, hc, hF⟩ := hF
  obtain ⟨Cc, hCc, hCar⟩ := hCarl d (c / 128) (256 * C0) (by positivity) (by positivity)
  obtain ⟨K, hK, hcut⟩ := hCut d hd P hP
  set M : ℝ := 1 + 2 * d * K + K with hMdef
  have hM : 0 < M := by positivity
  refine ⟨4 * Cc * M, ⌈Cc ^ 8⌉₊ + 1, by positivity, fun L R hL hR hL1 hLR U hU => ?_⟩
  have hLn : 1 ≤ L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hLn
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (hLn.trans hLR)
  set τ : ℝ := tau R with hτdef
  have hτ : 0 < τ := Real.rpow_pos_of_pos hRpos _
  have hτC : Cc ≤ τ := by
    have h1 : Cc ^ 8 ≤ (R : ℝ) := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast (show ⌈Cc ^ 8⌉₊ ≤ R by omega)
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 8 by norm_num)
    have h3 : (Cc ^ 8) ^ (1 / 8 : ℝ) = Cc := by
      have := Real.pow_rpow_inv_natCast hCc.le (show (8 : ℕ) ≠ 0 by norm_num)
      simpa [one_div] using this
    rw [h3] at h2
    exact h2
  have hRτ : ∀ j : ℕ, (R : ℝ) ^ ((1 / 8 : ℝ) - j) = τ / (R : ℝ) ^ j := by
    intro j
    rw [Real.rpow_sub hRpos, Real.rpow_natCast, hτdef]
    rfl
  have hr : ∀ x : Rd d, 0 < radius L x := fun x => Real.sqrt_pos.2 (by positivity)
  have hrc : Continuous (fun x : Rd d => radius L x) := by
    unfold radius
    fun_prop
  have hsm : ∀ i < 2, ContDiff ℝ ∞ (phiShift (d := d) P L i) := fun i hi => (hF L hL i hi).1
  have hPhi : ∀ x : Rd d, Phi P L x = max (phiShift P L 0 x) (phiShift P L 1 x) := fun _ => rfl
  have hPhic : Continuous (fun x : Rd d => Phi P L x) :=
    ((hsm 0 (by norm_num)).continuous.max (hsm 1 (by norm_num)).continuous).congr
      fun x => (hPhi x).symm
  have hle : ∀ i < 2, ∀ x : Rd d, phiShift P L i x ≤ Phi P L x := by
    intro i hi x
    rw [hPhi]
    interval_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hcpt : ∀ j : ℕ, IsCompact (annulus d L R j) := by
    intro j
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_const hrc).inter (isClosed_le hrc continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : Rd d))
        (r := 2 ^ (j + 1) * (R : ℝ))).subset fun x hx => ?_
      have : ‖x‖ ≤ radius L x := Real.le_sqrt_of_sq_le (by nlinarith)
      simpa using this.trans hx.2
  -- the three integrals on the right
  set A2 := annulus d L R 2 with hA2
  set a : Rd d → ℝ := fun x => Real.exp (Phi P L x) * Δ U x with ha
  set b : Rd d → ℝ := fun x => Real.exp (Phi P L x) * ‖fderiv ℝ U x‖ with hb
  set e : Rd d → ℝ := fun x => Real.exp (Phi P L x) * U x with he
  have hac : Continuous a := (Real.continuous_exp.comp hPhic).mul (continuous_laplacian hU)
  have hbc : Continuous b := (Real.continuous_exp.comp hPhic).mul
    (hU.continuous_fderiv (by norm_num)).norm
  have hec : Continuous e := (Real.continuous_exp.comp hPhic).mul hU.continuous
  set S : ℝ := normL2 A2 a + (R : ℝ)⁻¹ * normL2 A2 b + ((R : ℝ) ^ 2)⁻¹ * normL2 A2 e with hS
  -- one estimate for each of the two weights
  have key : ∀ i < 2, ∃ χ : Rd d → ℝ,
      (∀ x ∈ annulus d L R 1, P.δ / 2 * radius L x ≤ ‖perp (shifted P L i x)‖ → χ x = 1) ∧
      Continuous (fun x => (Real.exp (phiShift P L i x) * (χ x * U x)) ^ 2) ∧
      HasCompactSupport (fun x => (Real.exp (phiShift P L i x) * (χ x * U x)) ^ 2) ∧
      τ ^ (3 / 2 : ℝ) / (R : ℝ) ^ 2 *
          Real.sqrt (∫ x, (Real.exp (phiShift P L i x) * (χ x * U x)) ^ 2) ≤
        Cc * (2 * M * S) := by
    intro i hi
    obtain ⟨χ, hχs, hχc, hχt, hχ1, hχb⟩ := hcut L R hL hR hLR i hi
    set f : Rd d → ℝ := phiShift P L i with hfdef
    have hfs : ContDiff ℝ ∞ f := hsm i hi
    set v : Rd d → ℝ := fun x => χ x * U x with hv
    have hvs : ContDiff ℝ ∞ v := hχs.mul hU
    have hvc : HasCompactSupport v := hχc.mul_right
    have hvt : tsupport v ⊆ tsupport χ := tsupport_mul_subset_left
    have hgc : Continuous (fun x => (Real.exp (f x) * v x) ^ 2) :=
      ((Real.continuous_exp.comp hfs.continuous).mul hvs.continuous).pow 2
    have hgs : HasCompactSupport (fun x => (Real.exp (f x) * v x) ^ 2) := by
      refine HasCompactSupport.intro hvc fun x hx => ?_
      simp [image_eq_zero_of_notMem_tsupport hx]
    refine ⟨χ, hχ1, hgc, hgs, ?_⟩
    set Ω : Set (Rd d) := {x | (R : ℝ) / 4 < radius L x ∧ radius L x < 8 * R ∧
      P.δ / 4 * radius L x < ‖perp (shifted P L i x)‖} with hΩ
    have hΩo : IsOpen Ω := by
      have hsh : Continuous (fun x : Rd d => shifted P L i x) := by
        unfold shifted
        fun_prop
      have hp : Continuous (fun x : Rd d => ‖perp (shifted P L i x)‖) := by
        unfold perp
        fun_prop
      exact (isOpen_lt continuous_const hrc).inter
        ((isOpen_lt hrc continuous_const).inter (isOpen_lt (continuous_const.mul hrc) hp))
    set h : Rd d ≃ₜ Rd d := Homeomorph.smulOfNeZero (R : ℝ) hRpos.ne' with hh
    set V : Set (Rd d) := (fun y => (R : ℝ) • y) ⁻¹' Ω with hV
    have hVo : IsOpen V := hΩo.preimage (continuous_const_smul _)
    set ψ : Rd d → ℝ := fun y => τ⁻¹ * f ((R : ℝ) • y) with hψ
    have hfR : ContDiff ℝ ∞ (fun y : Rd d => f ((R : ℝ) • y)) :=
      hfs.comp (contDiff_id.const_smul _)
    have hψs : ContDiff ℝ ∞ ψ := contDiff_const.mul hfR
    have hDψ : ∀ j : ℕ, j ≤ 4 → ∀ y : Rd d, iteratedFDeriv ℝ j ψ y =
        (τ⁻¹ * (R : ℝ) ^ j) • iteratedFDeriv ℝ j f ((R : ℝ) • y) := by
      intro j _ y
      have h1 : iteratedFDeriv ℝ j ψ y =
          τ⁻¹ • iteratedFDeriv ℝ j (fun y => f ((R : ℝ) • y)) y :=
        iteratedFDeriv_const_smul_apply' (a := τ⁻¹)
          (hfR.of_le (by exact_mod_cast le_top)).contDiffAt
      rw [h1, iteratedFDeriv_comp_const_smul (i := j) (R : ℝ)
        (hfs.of_le (by exact_mod_cast le_top)), smul_smul]
    have hnorm : ∀ j : ℕ, j ≤ 4 → ∀ y : Rd d, ‖iteratedFDeriv ℝ j ψ y‖ =
        τ⁻¹ * (R : ℝ) ^ j * ‖iteratedFDeriv ℝ j f ((R : ℝ) • y)‖ := by
      intro j hj y
      rw [hDψ j hj, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hW : CarlemanWeight V ψ (c / 128) (256 * C0) := by
      refine ⟨(hψs.of_le (le_infty 4)).contDiffOn, fun y hy => ?_,
        fun y hy j hj1 hj4 => ?_, fun y hy u w huw => ?_⟩
      · obtain ⟨-, h8, hp⟩ := hy
        set x := (R : ℝ) • y with hx
        have hrx := hr x
        have h1 := (hF L hL i hi).2.2.2.1 x hp.le
        rw [← norm_iteratedFDeriv_one, hnorm 1 (by norm_num), pow_one, norm_iteratedFDeriv_one]
        have h2 : τ / R / 8 ≤ radius L x ^ ((1 / 8 : ℝ) - 1) := by
          have h3 : (8 * (R : ℝ)) ^ ((1 / 8 : ℝ) - 1) ≤ radius L x ^ ((1 / 8 : ℝ) - 1) :=
            Real.rpow_le_rpow_of_nonpos hrx h8.le (by norm_num)
          refine le_trans ?_ h3
          rw [Real.mul_rpow (by norm_num) hRpos.le]
          have h4 : (1 / 8 : ℝ) ≤ (8 : ℝ) ^ ((1 / 8 : ℝ) - 1) := by
            have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 8 by norm_num)
              (show (-1 : ℝ) ≤ (1 / 8 : ℝ) - 1 by norm_num)
            rw [Real.rpow_neg_one] at this
            simpa [one_div] using this
          have h5 : (R : ℝ) ^ ((1 / 8 : ℝ) - 1) = τ / R := by
            have := hRτ 1
            simpa using this
          rw [h5]
          have := mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ τ / R by positivity)
          linarith
        have h6 : c * (τ / R / 8) ≤ ‖fderiv ℝ f x‖ :=
          (mul_le_mul_of_nonneg_left h2 hc.le).trans h1
        have h7 := mul_le_mul_of_nonneg_left h6 (show (0 : ℝ) ≤ τ⁻¹ * R by positivity)
        have h8' : τ⁻¹ * R * (c * (τ / R / 8)) = c / 8 := by
          field_simp
        rw [h8'] at h7
        linarith
      · obtain ⟨h4', -, -⟩ := hy
        set x := (R : ℝ) • y with hx
        have hrx := hr x
        have h1 := (hF L hL i hi).2.1 x j hj4
        rw [hnorm j hj4]
        have hj : (1 : ℝ) ≤ j := by exact_mod_cast hj1
        have hj' : (j : ℝ) ≤ 4 := by exact_mod_cast hj4
        have h2 : radius L x ^ ((1 / 8 : ℝ) - j) ≤ 256 * (τ / (R : ℝ) ^ j) := by
          have h3 : radius L x ^ ((1 / 8 : ℝ) - j) ≤ ((R : ℝ) / 4) ^ ((1 / 8 : ℝ) - j) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h4'.le (by linarith)
          refine h3.trans ?_
          rw [Real.div_rpow hRpos.le (by norm_num), hRτ j,
            div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
          have h5 : (1 : ℝ) ≤ 256 * (4 : ℝ) ^ ((1 / 8 : ℝ) - j) := by
            have h6 : (4 : ℝ) ^ (-4 : ℝ) ≤ (4 : ℝ) ^ ((1 / 8 : ℝ) - j) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            have h7 : (4 : ℝ) ^ (-4 : ℝ) = 1 / 256 := by
              rw [Real.rpow_neg (by norm_num), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
                Real.rpow_natCast]
              norm_num
            rw [h7] at h6
            linarith
          have := mul_le_mul_of_nonneg_left h5
            (show (0 : ℝ) ≤ τ / (R : ℝ) ^ j by positivity)
          calc τ / (R : ℝ) ^ j = τ / (R : ℝ) ^ j * 1 := (mul_one _).symm
            _ ≤ τ / (R : ℝ) ^ j * (256 * (4 : ℝ) ^ ((1 / 8 : ℝ) - j)) := this
            _ = 256 * (τ / (R : ℝ) ^ j) * (4 : ℝ) ^ ((1 / 8 : ℝ) - j) := by ring
        calc τ⁻¹ * (R : ℝ) ^ j * ‖iteratedFDeriv ℝ j f x‖
            ≤ τ⁻¹ * (R : ℝ) ^ j * (C0 * (256 * (τ / (R : ℝ) ^ j))) :=
              mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hC0.le))
                (by positivity)
          _ = 256 * C0 := by
              field_simp
      · obtain ⟨-, h8, -⟩ := hy
        set x := (R : ℝ) • y with hx
        have hrx := hr x
        have h1 := (hF L hL i hi).2.2.1 x u w huw
        have hD : ∀ z : Rd d, D2 ψ y z z = τ⁻¹ * (R : ℝ) ^ 2 * D2 f x z z := by
          intro z
          unfold D2
          rw [hDψ 2 (by norm_num)]
          rfl
        rw [hD, hD, ← mul_add]
        have h2 : τ / (R : ℝ) ^ 2 / 64 ≤ radius L x ^ ((1 / 8 : ℝ) - 2) := by
          have h3 : (8 * (R : ℝ)) ^ ((1 / 8 : ℝ) - 2) ≤ radius L x ^ ((1 / 8 : ℝ) - 2) :=
            Real.rpow_le_rpow_of_nonpos hrx h8.le (by norm_num)
          refine le_trans ?_ h3
          rw [Real.mul_rpow (by norm_num) hRpos.le]
          have h4 : (1 / 64 : ℝ) ≤ (8 : ℝ) ^ ((1 / 8 : ℝ) - 2) := by
            have h5 := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 8 by norm_num)
              (show (-2 : ℝ) ≤ (1 / 8 : ℝ) - 2 by norm_num)
            have h6 : (8 : ℝ) ^ (-2 : ℝ) = 1 / 64 := by
              rw [Real.rpow_neg (by norm_num), Real.rpow_two]
              norm_num
            rwa [h6] at h5
          have h7 : (R : ℝ) ^ ((1 / 8 : ℝ) - 2) = τ / (R : ℝ) ^ 2 := by
            have := hRτ 2
            simpa using this
          rw [h7]
          have := mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ τ / (R : ℝ) ^ 2 by positivity)
          linarith
        have h9 : c * (τ / (R : ℝ) ^ 2 / 64) ≤ D2 f x u u + D2 f x w w :=
          (mul_le_mul_of_nonneg_left h2 hc.le).trans h1
        have h10 := mul_le_mul_of_nonneg_left h9
          (show (0 : ℝ) ≤ τ⁻¹ * (R : ℝ) ^ 2 by positivity)
        have h11 : τ⁻¹ * (R : ℝ) ^ 2 * (c * (τ / (R : ℝ) ^ 2 / 64)) = c / 64 := by
          field_simp
        rw [h11] at h10
        linarith
    set w : Rd d → ℝ := fun y => v ((R : ℝ) • y) with hw
    have hws : ContDiff ℝ ∞ w := hvs.comp (contDiff_id.const_smul _)
    have hwc : HasCompactSupport w := hvc.comp_homeomorph h
    have hwt : tsupport w ⊆ V := by
      have e1 : tsupport w = (fun y => (R : ℝ) • y) ⁻¹' tsupport v :=
        tsupport_comp_eq_preimage v h
      rw [e1]
      exact Set.preimage_mono (hvt.trans hχt)
    have hest := hCar V ψ hVo hW τ hτC w hws hwc hwt
    have hexp : ∀ y, τ * ψ y = f ((R : ℝ) • y) := by
      intro y
      simp only [hψ]
      rw [mul_inv_cancel_left₀ hτ.ne']
    set k : ℝ := |((R : ℝ) ^ Module.finrank ℝ (Rd d))⁻¹| with hk
    have hkpos : 0 < k := abs_pos.2 (inv_ne_zero (pow_ne_zero _ hRpos.ne'))
    set N1 : ℝ := ∫ x, (Real.exp (f x) * v x) ^ 2 with hN1
    set N2 : ℝ := ∫ x, (Real.exp (f x) * Δ v x) ^ 2 with hN2
    have hI1 : ∫ y, (Real.exp (τ * ψ y) * w y) ^ 2 = k * N1 := by
      simp only [hexp, hw]
      exact Measure.integral_comp_smul volume (fun x => (Real.exp (f x) * v x) ^ 2) (R : ℝ)
    have hI2 : ∫ y, (Real.exp (τ * ψ y) * Δ w y) ^ 2 = ((R : ℝ) ^ 2) ^ 2 * (k * N2) := by
      have e1 : ∀ y, (Real.exp (τ * ψ y) * Δ w y) ^ 2 =
          ((R : ℝ) ^ 2) ^ 2 * (Real.exp (f ((R : ℝ) • y)) * Δ v ((R : ℝ) • y)) ^ 2 := by
        intro y
        rw [hexp, hw, laplacian_comp_smul hvs]
        ring
      simp only [e1]
      rw [integral_const_mul]
      congr 1
      exact Measure.integral_comp_smul volume (fun x => (Real.exp (f x) * Δ v x) ^ 2) (R : ℝ)
    rw [hI1, hI2, Real.sqrt_mul hkpos.le, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity), Real.sqrt_mul hkpos.le] at hest
    have hest' : τ ^ (3 / 2 : ℝ) * Real.sqrt N1 ≤ Cc * ((R : ℝ) ^ 2 * Real.sqrt N2) := by
      refine le_of_mul_le_mul_left ?_ (Real.sqrt_pos.2 hkpos)
      calc Real.sqrt k * (τ ^ (3 / 2 : ℝ) * Real.sqrt N1)
          = τ ^ (3 / 2 : ℝ) * (Real.sqrt k * Real.sqrt N1) := by ring
        _ ≤ Cc * ((R : ℝ) ^ 2 * (Real.sqrt k * Real.sqrt N2)) := hest
        _ = Real.sqrt k * (Cc * ((R : ℝ) ^ 2 * Real.sqrt N2)) := by ring
    -- the Laplacian of the cut-off function
    have hpt : ∀ x, (Real.exp (f x) * Δ v x) ^ 2 ≤
        A2.indicator (fun x => 3 * M ^ 2 *
          (a x ^ 2 + ((R : ℝ)⁻¹ * b x) ^ 2 + (((R : ℝ) ^ 2)⁻¹ * e x) ^ 2)) x := by
      intro x
      by_cases hx : x ∈ tsupport χ
      · have hxA : x ∈ A2 := by
          obtain ⟨h1, h2, -⟩ := hχt hx
          rw [hA2]
          refine ⟨?_, ?_⟩
          · norm_num
            linarith
          · norm_num
            linarith
        rw [Set.indicator_of_mem hxA]
        obtain ⟨hb1, hb2, hb3⟩ := hχb x
        have hgrad : |∑ j, pd j χ x * pd j U x| ≤ d * (K / R * ‖fderiv ℝ U x‖) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have : ∀ j : Fin d, |pd j χ x * pd j U x| ≤ K / R * ‖fderiv ℝ U x‖ := by
            intro j
            have hn : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
            have h1 : ∀ g : Rd d → ℝ, |pd j g x| ≤ ‖fderiv ℝ g x‖ := by
              intro g
              unfold pd
              rw [← Real.norm_eq_abs]
              simpa [hn] using (fderiv ℝ g x).le_opNorm (EuclideanSpace.single j 1)
            rw [abs_mul]
            exact mul_le_mul ((h1 χ).trans hb2) (h1 U) (abs_nonneg _) (by positivity)
          refine (Finset.sum_le_sum fun j _ => this j).trans ?_
          simp
        set p : ℝ := |Δ U x| with hp
        set q : ℝ := (R : ℝ)⁻¹ * ‖fderiv ℝ U x‖ with hq
        set s : ℝ := ((R : ℝ) ^ 2)⁻¹ * |U x| with hs
        have hq0 : 0 ≤ q := by positivity
        have hs0 : 0 ≤ s := by positivity
        have hp0 : 0 ≤ p := abs_nonneg _
        have hΔ : |Δ v x| ≤ M * (p + q + s) := by
          have e1 : Δ v x = χ x * Δ U x + 2 * (∑ j, pd j χ x * pd j U x) + U x * Δ χ x :=
            laplacian_mul hχs hU x
          have t1 : |χ x * Δ U x| ≤ p := by
            rw [abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) hb1
          have t2 : |2 * ∑ j, pd j χ x * pd j U x| ≤ 2 * d * K * q := by
            rw [abs_mul, abs_two]
            refine (mul_le_mul_of_nonneg_left hgrad zero_le_two).trans_eq ?_
            rw [hq]
            ring
          have t3 : |U x * Δ χ x| ≤ K * s := by
            rw [abs_mul]
            refine (mul_le_mul_of_nonneg_left hb3 (abs_nonneg _)).trans_eq ?_
            rw [hs]
            ring
          have hsum : |Δ v x| ≤ p + 2 * d * K * q + K * s := by
            rw [e1]
            refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) t3)
            exact add_le_add t1 t2
          refine hsum.trans ?_
          have m1 : (1 : ℝ) ≤ M := by
            have : (0 : ℝ) ≤ 2 * d * K := by positivity
            rw [hMdef]; linarith
          have m2 : 2 * d * K ≤ M := by rw [hMdef]; linarith
          have m3 : K ≤ M := by
            have : (0 : ℝ) ≤ 2 * d * K := by positivity
            rw [hMdef]; linarith
          have u1 := le_mul_of_one_le_left hp0 m1
          have u2 := mul_le_mul_of_nonneg_right m2 hq0
          have u3 := mul_le_mul_of_nonneg_right m3 hs0
          rw [mul_add, mul_add]
          linarith
        have hexpf : Real.exp (f x) ≤ Real.exp (Phi P L x) := Real.exp_le_exp.2 (hle i hi x)
        have h1 : |Real.exp (f x) * Δ v x| ≤ Real.exp (Phi P L x) * (M * (p + q + s)) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul hexpf hΔ (abs_nonneg _) (Real.exp_pos _).le
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at h2
        refine h2.trans ?_
        have h3 : (p + q + s) ^ 2 ≤ 3 * (p ^ 2 + q ^ 2 + s ^ 2) := by
          nlinarith [sq_nonneg (p - q), sq_nonneg (q - s), sq_nonneg (p - s)]
        have h4 := mul_le_mul_of_nonneg_left h3
          (show (0 : ℝ) ≤ (Real.exp (Phi P L x) * M) ^ 2 by positivity)
        have e2 : a x ^ 2 = Real.exp (Phi P L x) ^ 2 * p ^ 2 := by
          rw [ha, hp, sq_abs]; ring
        have e3 : ((R : ℝ)⁻¹ * b x) ^ 2 = Real.exp (Phi P L x) ^ 2 * q ^ 2 := by
          rw [hb, hq]; ring
        have e4 : (((R : ℝ) ^ 2)⁻¹ * e x) ^ 2 = Real.exp (Phi P L x) ^ 2 * s ^ 2 := by
          rw [he, hs, mul_pow _ |U x|, sq_abs]; ring
        rw [e2, e3, e4]
        calc (Real.exp (Phi P L x) * (M * (p + q + s))) ^ 2
            = (Real.exp (Phi P L x) * M) ^ 2 * (p + q + s) ^ 2 := by ring
          _ ≤ (Real.exp (Phi P L x) * M) ^ 2 * (3 * (p ^ 2 + q ^ 2 + s ^ 2)) := h4
          _ = _ := by ring
      · have h0 : Δ v x = 0 := by
          have hz : v =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
            have hx' : x ∉ tsupport v := fun h => hx (hvt h)
            exact notMem_tsupport_iff_eventuallyEq.1 hx'
          rw [(InnerProductSpace.laplacian_congr_nhds hz).eq_of_nhds,
            laplacian_sum_pd contDiff_const]
          refine Finset.sum_eq_zero fun j _ => ?_
          have : pd j (fun _ : Rd d => (0 : ℝ)) = fun _ => 0 := by
            funext z
            simp [pd]
          rw [this]
          simp [pd]
        rw [h0, mul_zero, zero_pow two_ne_zero]
        exact Set.indicator_nonneg (fun _ _ => by positivity) x
    have hN2le : N2 ≤ 3 * M ^ 2 * ((∫ x in A2, a x ^ 2) + ((R : ℝ)⁻¹) ^ 2 * (∫ x in A2, b x ^ 2)
        + (((R : ℝ) ^ 2)⁻¹) ^ 2 * ∫ x in A2, e x ^ 2) := by
      have i1 : IntegrableOn (fun x => a x ^ 2) A2 :=
        (hac.pow 2).continuousOn.integrableOn_compact (hcpt 2)
      have i2 : IntegrableOn (fun x => ((R : ℝ)⁻¹ * b x) ^ 2) A2 :=
        ((continuous_const.mul hbc).pow 2).continuousOn.integrableOn_compact (hcpt 2)
      have i3 : IntegrableOn (fun x => (((R : ℝ) ^ 2)⁻¹ * e x) ^ 2) A2 :=
        ((continuous_const.mul hec).pow 2).continuousOn.integrableOn_compact (hcpt 2)
      have hint : IntegrableOn (fun x => 3 * M ^ 2 *
          (a x ^ 2 + ((R : ℝ)⁻¹ * b x) ^ 2 + (((R : ℝ) ^ 2)⁻¹ * e x) ^ 2)) A2 :=
        ((i1.add i2).add i3).const_mul _
      have i12 : Integrable (fun x => a x ^ 2 + ((R : ℝ)⁻¹ * b x) ^ 2) (volume.restrict A2) :=
        i1.add i2
      have hmono := integral_mono_of_nonneg (μ := volume)
        (Filter.Eventually.of_forall fun x => sq_nonneg (Real.exp (f x) * Δ v x))
        ((integrable_indicator_iff (hcpt 2).measurableSet).2 hint)
        (Filter.Eventually.of_forall hpt)
      rw [integral_indicator (hcpt 2).measurableSet, integral_const_mul,
        integral_add i12 i3, integral_add i1 i2] at hmono
      simp only [mul_pow ((R : ℝ)⁻¹), mul_pow (((R : ℝ) ^ 2)⁻¹), integral_const_mul] at hmono
      exact hmono
    have hsqrt : Real.sqrt N2 ≤ 2 * M * S := by
      set Ia := ∫ x in A2, a x ^ 2 with hIa
      set Ib := ∫ x in A2, b x ^ 2 with hIb
      set Ie := ∫ x in A2, e x ^ 2 with hIe
      have ha0 : 0 ≤ Ia := integral_nonneg fun x => sq_nonneg _
      have hb0 : 0 ≤ Ib := integral_nonneg fun x => sq_nonneg _
      have he0 : 0 ≤ Ie := integral_nonneg fun x => sq_nonneg _
      have hT : Real.sqrt (Ia + ((R : ℝ)⁻¹) ^ 2 * Ib + (((R : ℝ) ^ 2)⁻¹) ^ 2 * Ie) ≤ S := by
        refine (sqrt_add_le' (by positivity) (by positivity)).trans ?_
        refine (add_le_add (sqrt_add_le' ha0 (by positivity)) le_rfl).trans_eq ?_
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
        rfl
      refine (Real.sqrt_le_sqrt hN2le).trans ?_
      rw [Real.sqrt_mul (by positivity)]
      have h3 : Real.sqrt (3 * M ^ 2) ≤ 2 * M := by
        rw [Real.sqrt_le_iff]
        exact ⟨by positivity, by nlinarith⟩
      exact mul_le_mul h3 hT (Real.sqrt_nonneg _) (by positivity)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    refine hest'.trans ?_
    calc Cc * ((R : ℝ) ^ 2 * Real.sqrt N2) ≤ Cc * ((R : ℝ) ^ 2 * (2 * M * S)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsqrt (by positivity)) hCc.le
      _ = Cc * (2 * M * S) * (R : ℝ) ^ 2 := by ring
  obtain ⟨χ0, h01, h0c, h0s, h0⟩ := key 0 (by norm_num)
  obtain ⟨χ1, h11, h1c, h1s, h1⟩ := key 1 (by norm_num)
  set g0 : Rd d → ℝ := fun x => (Real.exp (phiShift P L 0 x) * (χ0 x * U x)) ^ 2 with hg0
  set g1 : Rd d → ℝ := fun x => (Real.exp (phiShift P L 1 x) * (χ1 x * U x)) ^ 2 with hg1
  have i0 : Integrable g0 := h0c.integrable_of_hasCompactSupport h0s
  have i1 : Integrable g1 := h1c.integrable_of_hasCompactSupport h1s
  have hleft : normL2 (annulus d L R 1) e ≤ Real.sqrt (∫ x, g0 x) + Real.sqrt (∫ x, g1 x) := by
    refine le_trans ?_ (sqrt_add_le' (integral_nonneg fun x => sq_nonneg _)
      (integral_nonneg fun x => sq_nonneg _))
    refine Real.sqrt_le_sqrt ?_
    rw [← integral_add i0 i1]
    refine le_trans (setIntegral_mono_on
      ((hec.pow 2).continuousOn.integrableOn_compact (hcpt 1))
      (i0.add i1).integrableOn (hcpt 1).measurableSet fun x hx => ?_)
      (setIntegral_le_integral (i0.add i1)
        (Filter.Eventually.of_forall fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)))
    have hmax : phiShift P L 0 x = Phi P L x ∨ phiShift P L 1 x = Phi P L x := by
      rw [hPhi]
      rcases max_choice (phiShift P L 0 x) (phiShift P L 1 x) with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    change e x ^ 2 ≤ g0 x + g1 x
    rcases hmax with h | h
    · have hχ := h01 x hx ((hF L hL 0 (by norm_num)).2.2.2.2 x h)
      have : g0 x = e x ^ 2 := by simp only [hg0, he, hχ, one_mul, h]
      rw [this]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · have hχ := h11 x hx ((hF L hL 1 (by norm_num)).2.2.2.2 x h)
      have : g1 x = e x ^ 2 := by simp only [hg1, he, hχ, one_mul, h]
      rw [this]
      exact le_add_of_nonneg_left (sq_nonneg _)
  have hcoef : (scale R ^ 2)⁻¹ * (Real.sqrt τ)⁻¹ = τ ^ (3 / 2 : ℝ) / (R : ℝ) ^ 2 := by
    have h32 : τ ^ (3 / 2 : ℝ) = τ * Real.sqrt τ := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hτ,
        Real.rpow_one]
    have hs : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
    have hs0 : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.2 hτ).ne'
    rw [h32, scale, ← hτdef]
    field_simp
    linear_combination -hs
  change (scale R ^ 2)⁻¹ * (Real.sqrt τ)⁻¹ * normL2 (annulus d L R 1) e ≤ 4 * Cc * M * S
  rw [hcoef]
  have hpos : 0 ≤ τ ^ (3 / 2 : ℝ) / (R : ℝ) ^ 2 := by positivity
  refine (mul_le_mul_of_nonneg_left hleft hpos).trans ?_
  rw [mul_add]
  refine (add_le_add h0 h1).trans_eq ?_
  ring

end RigidityAllD

#print axioms RigidityAllD.localStep
