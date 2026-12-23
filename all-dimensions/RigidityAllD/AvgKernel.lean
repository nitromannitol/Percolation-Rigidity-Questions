/-
The averaged kernel. With `t = s² τ` it is `s^{-d} K(w/s)`, and `K(w) = F(‖w‖²)` for an integral
`F` of exponentials over `τ ∈ [1, 2]`, which can be differentiated under the integral as often as
needed. The identity for the Laplacian is the heat equation `∂_τ g = κ Δ g`, integrated in `τ`.
-/
import RigidityAllD.GaussDeriv

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped Topology Laplacian Interval

namespace RigidityAllD

namespace AvgKernelProof

/-- The exponent `1 / (4 κ τ)`, made continuous for all `τ` by `max τ 1`. -/
def rate (κ τ : ℝ) : ℝ := (4 * κ * max τ 1)⁻¹

/-- The factor `(4 π κ τ)^{-d/2}`, made continuous in the same way. -/
def front (d : ℕ) (κ τ : ℝ) : ℝ := (2 * Real.pi * (2 * κ) * max τ 1) ^ (-((d : ℝ) / 2))

/-- `∫₁² φ(τ) exp(-r / (4 κ τ)) dτ`. -/
def mix (κ : ℝ) (φ : ℝ → ℝ) (r : ℝ) : ℝ := ∫ τ in (1 : ℝ)..2, φ τ * Real.exp (-(rate κ τ * r))

variable {κ : ℝ}

theorem continuous_rate (hκ : 0 < κ) : Continuous (rate κ) := by
  refine (continuous_const.mul (continuous_id.max continuous_const)).inv₀ fun τ => ?_
  have h1 : (0 : ℝ) < max τ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  exact (mul_pos (by positivity : (0 : ℝ) < 4 * κ) h1).ne'

theorem continuous_front (d : ℕ) (hκ : 0 < κ) : Continuous (front d κ) := by
  refine (continuous_const.mul (continuous_id.max continuous_const)).rpow_const fun τ => Or.inl ?_
  have h1 : (0 : ℝ) < max τ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have := Real.pi_pos
  exact (mul_pos (by positivity : (0 : ℝ) < 2 * Real.pi * (2 * κ)) h1).ne'

theorem continuous_integrand (hκ : 0 < κ) {φ : ℝ → ℝ} (hφ : Continuous φ) (r : ℝ) :
    Continuous fun τ => φ τ * Real.exp (-(rate κ τ * r)) :=
  hφ.mul (Real.continuous_exp.comp ((continuous_rate hκ).mul continuous_const).neg)

theorem hasDerivAt_mix (hκ : 0 < κ) {φ : ℝ → ℝ} (hφ : Continuous φ) (r : ℝ) :
    HasDerivAt (mix κ φ) (mix κ (fun τ => -rate κ τ * φ τ) r) r := by
  have hφ' : Continuous fun τ => -rate κ τ * φ τ := (continuous_rate hκ).neg.mul hφ
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x τ => φ τ * Real.exp (-(rate κ τ * x)))
    (F' := fun x τ => -rate κ τ * φ τ * Real.exp (-(rate κ τ * x)))
    (bound := fun τ => |-rate κ τ * φ τ| * Real.exp (|rate κ τ| * (|r| + 1)))
    (Metric.ball_mem_nhds r one_pos)
    (Filter.Eventually.of_forall fun x => (continuous_integrand hκ hφ x).aestronglyMeasurable)
    ((continuous_integrand hκ hφ r).intervalIntegrable _ _)
    (continuous_integrand hκ hφ' r).aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ _ x hx => ?_)
    ((hφ'.abs.mul (Real.continuous_exp.comp
      ((continuous_rate hκ).abs.mul continuous_const))).intervalIntegrable _ _)
    (Filter.Eventually.of_forall fun τ _ x _ => ?_)).2
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
    have hx' : |x| ≤ |r| + 1 := by
      have h1 : |x - r| < 1 := by simpa [Real.dist_eq] using hx
      have h2 := abs_sub_abs_le_abs_sub x r
      linarith
    calc -(rate κ τ * x) ≤ |rate κ τ * x| := neg_le_abs _
      _ = |rate κ τ| * |x| := abs_mul _ _
      _ ≤ |rate κ τ| * (|r| + 1) := mul_le_mul_of_nonneg_left hx' (abs_nonneg _)
  · have h1 := (((hasDerivAt_id x).const_mul (rate κ τ)).neg.exp).const_mul (φ τ)
    refine h1.congr_deriv ?_
    simp only [Pi.neg_apply, id_eq, mul_one]
    ring

theorem deriv_mix (hκ : 0 < κ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    deriv (mix κ φ) = mix κ (fun τ => -rate κ τ * φ τ) :=
  funext fun r => (hasDerivAt_mix hκ hφ r).deriv

theorem contDiff_mix (hκ : 0 < κ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mix κ φ) := by
  have h : ∀ (n : ℕ) (φ : ℝ → ℝ), Continuous φ → ContDiff ℝ n (mix κ φ) := by
    intro n
    induction n with
    | zero =>
      intro φ hφ
      exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun r =>
        (hasDerivAt_mix hκ hφ r).continuousAt)
    | succ n ih =>
      intro φ hφ
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun r => (hasDerivAt_mix hκ hφ r).differentiableAt, by simp, ?_⟩
      rw [deriv_mix hκ hφ]
      exact ih _ ((continuous_rate hκ).neg.mul hφ)
  exact contDiff_infty.2 fun n => h n φ hφ

theorem iteratedDeriv_mix (hκ : 0 < κ) (i : ℕ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    iteratedDeriv i (mix κ φ) = mix κ (fun τ => (-rate κ τ) ^ i * φ τ) := by
  induction i generalizing φ with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ', deriv_mix hκ hφ, ih (φ := fun τ => -rate κ τ * φ τ)
      ((continuous_rate hκ).neg.mul hφ)]
    congr 1
    funext τ
    ring

theorem norm_iteratedDeriv_mix_le (d : ℕ) (hκ : 0 < κ) (i : ℕ) (hi : i ≤ 3) {r : ℝ}
    (hr : 0 ≤ r) :
    ‖iteratedDeriv i (mix κ (front d κ)) r‖ ≤
      (1 + (4 * κ)⁻¹) ^ 3 * (2 * Real.pi * (2 * κ)) ^ (-((d : ℝ) / 2)) *
        Real.exp (-(r / (8 * κ))) := by
  have hpi := Real.pi_pos
  rw [iteratedDeriv_mix hκ i (continuous_front d hκ)]
  have h : ∀ τ ∈ Ι (1 : ℝ) 2,
      ‖(-rate κ τ) ^ i * front d κ τ * Real.exp (-(rate κ τ * r))‖ ≤
        (1 + (4 * κ)⁻¹) ^ 3 * (2 * Real.pi * (2 * κ)) ^ (-((d : ℝ) / 2)) *
          Real.exp (-(r / (8 * κ))) := by
    intro τ hτ
    rw [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hτ
    have hm : max τ 1 = τ := max_eq_left hτ.1.le
    have hτ0 : 0 < τ := lt_trans one_pos hτ.1
    have h1 : 0 ≤ rate κ τ := by
      rw [rate, hm]
      positivity
    have h2 : rate κ τ ≤ (4 * κ)⁻¹ := by
      rw [rate, hm]
      exact inv_anti₀ (by positivity) (le_mul_of_one_le_right (by positivity) hτ.1.le)
    have h3 : (8 * κ)⁻¹ ≤ rate κ τ := by
      rw [rate, hm]
      exact inv_anti₀ (by positivity) (by nlinarith [hτ.2])
    have h4 : 0 ≤ front d κ τ := by
      rw [front, hm]
      positivity
    have h5 : front d κ τ ≤ (2 * Real.pi * (2 * κ)) ^ (-((d : ℝ) / 2)) := by
      rw [front, hm]
      refine Real.rpow_le_rpow_of_nonpos (by positivity)
        (le_mul_of_one_le_right (by positivity) hτ.1.le) ?_
      have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
      linarith
    have h6 : rate κ τ ^ i ≤ (1 + (4 * κ)⁻¹) ^ 3 := by
      have h7 : (0 : ℝ) ≤ (4 * κ)⁻¹ := by positivity
      exact (pow_le_pow_left₀ h1 (by linarith : rate κ τ ≤ 1 + (4 * κ)⁻¹) i).trans
        (pow_le_pow_right₀ (by linarith) hi)
    have h8 : Real.exp (-(rate κ τ * r)) ≤ Real.exp (-(r / (8 * κ))) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right h3 hr
    rw [norm_mul, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg h1,
      Real.norm_of_nonneg h4, Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
  have := intervalIntegral.norm_integral_le_of_norm_le_const h
  norm_num at this ⊢
  exact this

/-- The kernel at `s = 1`. -/
def unitKernel (d : ℕ) (κ : ℝ) (w : Rd d) : ℝ := mix κ (front d κ) (‖w‖ ^ 2)

theorem contDiff_unitKernel (d : ℕ) (hκ : 0 < κ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (unitKernel d κ) :=
  (contDiff_mix hκ (continuous_front d hκ)).comp (contDiff_norm_sq ℝ)

theorem norm_iteratedFDeriv_unitKernel_le (d : ℕ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, j ≤ 3 → ∀ w : Rd d,
      ‖iteratedFDeriv ℝ j (unitKernel d κ) w‖ ≤ C * Real.exp (-(‖w‖ ^ 2 / (16 * κ))) := by
  have hpi := Real.pi_pos
  set C₀ : ℝ := (1 + (4 * κ)⁻¹) ^ 3 * (2 * Real.pi * (2 * κ)) ^ (-((d : ℝ) / 2)) with hC₀
  have hC₀0 : 0 < C₀ := by positivity
  refine ⟨6 * C₀ * (8 * Real.exp (36 * κ)), by positivity, fun j hj w => ?_⟩
  have h0 := norm_nonneg w
  have hM : ∀ i, i ≤ j → ‖iteratedFDeriv ℝ i (mix κ (front d κ)) (‖w‖ ^ 2)‖ ≤
      C₀ * Real.exp (-(‖w‖ ^ 2 / (8 * κ))) := fun i hi => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact norm_iteratedDeriv_mix_le d hκ i (hi.trans hj) (sq_nonneg _)
  have h := norm_iteratedFDeriv_radial_le (d := d) (contDiff_mix hκ (continuous_front d hκ)) w j _
    hM
  have h2 : (j.factorial : ℝ) ≤ 6 := by
    have h3 : j.factorial ≤ 6 := (Nat.factorial_le hj).trans (by decide)
    exact_mod_cast h3
  have h4 : (2 * ‖w‖ + 2) ^ j ≤ (2 * ‖w‖ + 2) ^ 3 := pow_le_pow_right₀ (by linarith) hj
  have h5 : (2 * ‖w‖ + 2) ^ 3 * Real.exp (-(‖w‖ ^ 2 / (8 * κ))) ≤
      8 * Real.exp (36 * κ) * Real.exp (-(‖w‖ ^ 2 / (16 * κ))) := by
    have h6 : (‖w‖ + 1) ^ 3 ≤ Real.exp (3 * ‖w‖) := by
      have h7 : Real.exp (3 * ‖w‖) = Real.exp ‖w‖ ^ 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h7]
      exact pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp _) 3
    have h8 : Real.exp (3 * ‖w‖) * Real.exp (-(‖w‖ ^ 2 / (8 * κ))) ≤
        Real.exp (36 * κ) * Real.exp (-(‖w‖ ^ 2 / (16 * κ))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h9 : 36 * κ + -(‖w‖ ^ 2 / (16 * κ)) - (3 * ‖w‖ + -(‖w‖ ^ 2 / (8 * κ))) =
          (‖w‖ - 24 * κ) ^ 2 / (16 * κ) := by
        field_simp
        ring
      have h10 : 0 ≤ (‖w‖ - 24 * κ) ^ 2 / (16 * κ) := by positivity
      linarith
    calc (2 * ‖w‖ + 2) ^ 3 * Real.exp (-(‖w‖ ^ 2 / (8 * κ)))
        = 8 * ((‖w‖ + 1) ^ 3 * Real.exp (-(‖w‖ ^ 2 / (8 * κ)))) := by ring
      _ ≤ 8 * (Real.exp (3 * ‖w‖) * Real.exp (-(‖w‖ ^ 2 / (8 * κ)))) := by
          have := mul_le_mul_of_nonneg_right h6 (Real.exp_pos (-(‖w‖ ^ 2 / (8 * κ)))).le
          linarith
      _ ≤ 8 * Real.exp (36 * κ) * Real.exp (-(‖w‖ ^ 2 / (16 * κ))) := by linarith
  refine h.trans ?_
  calc (j.factorial : ℝ) * (C₀ * Real.exp (-(‖w‖ ^ 2 / (8 * κ)))) * (2 * ‖w‖ + 2) ^ j
      ≤ 6 * (C₀ * Real.exp (-(‖w‖ ^ 2 / (8 * κ)))) * (2 * ‖w‖ + 2) ^ 3 := by
        gcongr
    _ = 6 * C₀ * ((2 * ‖w‖ + 2) ^ 3 * Real.exp (-(‖w‖ ^ 2 / (8 * κ)))) := by ring
    _ ≤ 6 * C₀ * (8 * Real.exp (36 * κ) * Real.exp (-(‖w‖ ^ 2 / (16 * κ)))) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = 6 * C₀ * (8 * Real.exp (36 * κ)) * Real.exp (-(‖w‖ ^ 2 / (16 * κ))) := by ring

/-- The Gaussian at time `s² τ`. -/
theorem gauss_scaled {d : ℕ} (hκ : 0 < κ) {s τ : ℝ} (hs : 0 < s) (hτ : 1 ≤ τ) (w : Rd d) :
    gaussianHeatD d (2 * κ) (s ^ 2 * τ) w =
      (s ^ d)⁻¹ * (front d κ τ * Real.exp (-(rate κ τ * (‖w‖ ^ 2 / s ^ 2)))) := by
  have hpi := Real.pi_pos
  have hτ0 : 0 < τ := lt_of_lt_of_le one_pos hτ
  have hm : max τ 1 = τ := max_eq_left hτ
  have h1 : (2 * Real.pi * (2 * κ) * (s ^ 2 * τ)) ^ (-((d : ℝ) / 2)) =
      (s ^ d)⁻¹ * (2 * Real.pi * (2 * κ) * τ) ^ (-((d : ℝ) / 2)) := by
    rw [show 2 * Real.pi * (2 * κ) * (s ^ 2 * τ) = s ^ 2 * (2 * Real.pi * (2 * κ) * τ) by ring,
      Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le, ← Real.rpow_natCast s d,
      ← Real.rpow_neg hs.le]
    congr 1
    push_cast
    ring
  have h2 : ‖w‖ ^ 2 / (2 * (2 * κ) * (s ^ 2 * τ)) = rate κ τ * (‖w‖ ^ 2 / s ^ 2) := by
    rw [rate, hm]
    field_simp
    ring
  unfold gaussianHeatD
  rw [h1, h2, front, hm, mul_assoc]

theorem avgKernel_eq (d : ℕ) (hκ : 0 < κ) {s : ℝ} (hs : 0 < s) (w : Rd d) :
    avgKernel d κ s w = (s ^ d)⁻¹ * mix κ (front d κ) (‖w‖ ^ 2 / s ^ 2) := by
  have h1 := intervalIntegral.mul_integral_comp_mul_left (a := (1 : ℝ)) (b := 2)
    (f := fun t => gaussianHeatD d (2 * κ) t w) (c := s ^ 2)
  rw [mul_one, mul_comm (s ^ 2) 2] at h1
  have h2 : ∫ τ in (1 : ℝ)..2, gaussianHeatD d (2 * κ) (s ^ 2 * τ) w =
      (s ^ d)⁻¹ * mix κ (front d κ) (‖w‖ ^ 2 / s ^ 2) := by
    rw [mix, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hτ
    exact gauss_scaled hκ hs hτ.1 w
  rw [avgKernel, ← h1, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul, h2]

/-- The heat equation at `s = 1`, integrated over `τ ∈ [1, 2]`. -/
theorem mix_identity (d : ℕ) (hκ : 0 < κ) (ρ : ℝ) :
    κ * (4 * ρ * mix κ (fun τ => -rate κ τ * (-rate κ τ * front d κ τ)) ρ +
        2 * d * mix κ (fun τ => -rate κ τ * front d κ τ) ρ) =
      front d κ 2 * Real.exp (-(rate κ 2 * ρ)) - front d κ 1 * Real.exp (-(rate κ 1 * ρ)) := by
  have hpi := Real.pi_pos
  have h1 : Continuous fun τ => -rate κ τ * front d κ τ :=
    (continuous_rate hκ).neg.mul (continuous_front d hκ)
  have h2 : Continuous fun τ => -rate κ τ * (-rate κ τ * front d κ τ) :=
    (continuous_rate hκ).neg.mul h1
  have hI1 : IntervalIntegrable (fun τ => 4 * ρ *
      (-rate κ τ * (-rate κ τ * front d κ τ) * Real.exp (-(rate κ τ * ρ)))) volume 1 2 :=
    ((continuous_integrand hκ h2 ρ).const_mul _).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun τ => 2 * d *
      (-rate κ τ * front d κ τ * Real.exp (-(rate κ τ * ρ)))) volume 1 2 :=
    ((continuous_integrand hκ h1 ρ).const_mul _).intervalIntegrable _ _
  set f : ℝ → ℝ := fun t => (2 * Real.pi * (2 * κ) * t) ^ (-((d : ℝ) / 2)) *
    Real.exp (-((4 * κ)⁻¹ * t⁻¹ * ρ)) with hf
  have hfront : ∀ t : ℝ, 1 ≤ t → front d κ t = (2 * Real.pi * (2 * κ) * t) ^ (-((d : ℝ) / 2)) :=
    fun t ht => by rw [front, max_eq_left ht]
  have hrate : ∀ t : ℝ, 1 ≤ t → rate κ t = (4 * κ)⁻¹ * t⁻¹ :=
    fun t ht => by rw [rate, max_eq_left ht, mul_inv]
  have hend : ∀ t : ℝ, 1 ≤ t → front d κ t * Real.exp (-(rate κ t * ρ)) = f t := fun t ht => by
    rw [hfront t ht, hrate t ht]
  unfold mix
  rw [← intervalIntegral.integral_const_mul (4 * ρ),
    ← intervalIntegral.integral_const_mul (2 * (d : ℝ)),
    ← intervalIntegral.integral_add hI1 hI2, ← intervalIntegral.integral_const_mul κ,
    hend 2 one_le_two, hend 1 le_rfl]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ => ?_)
    ((hI1.add hI2).const_mul κ)
  rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hτ
  have hτ0 : 0 < τ := lt_of_lt_of_le one_pos hτ.1
  have hb : 2 * Real.pi * (2 * κ) * τ ≠ 0 := by positivity
  have hd1 : HasDerivAt (fun t => (2 * Real.pi * (2 * κ) * t) ^ (-((d : ℝ) / 2)))
      (2 * Real.pi * (2 * κ) * 1 * (-((d : ℝ) / 2)) *
        (2 * Real.pi * (2 * κ) * τ) ^ (-((d : ℝ) / 2) - 1)) τ :=
    ((hasDerivAt_id τ).const_mul _).rpow_const (Or.inl hb)
  have hd2 : HasDerivAt (fun t : ℝ => Real.exp (-((4 * κ)⁻¹ * t⁻¹ * ρ)))
      (Real.exp (-((4 * κ)⁻¹ * τ⁻¹ * ρ)) * -((4 * κ)⁻¹ * -(τ ^ 2)⁻¹ * ρ)) τ :=
    ((((hasDerivAt_inv hτ0.ne').const_mul _).mul_const ρ).neg).exp
  refine (hd1.mul hd2).congr_deriv ?_
  rw [hfront τ hτ.1, hrate τ hτ.1, Real.rpow_sub_one hb]
  field_simp
  ring

end AvgKernelProof

open AvgKernelProof

theorem avgKernel_of (_ : GaussDerivPiece) : AvgKernelPiece := by
  intro d _ κ hκ
  obtain ⟨C, hC, hbound⟩ := norm_iteratedFDeriv_unitKernel_le d hκ
  refine ⟨C, 16 * κ, hC, by positivity, fun s hs => ?_⟩
  set T : Rd d →L[ℝ] Rd d := s⁻¹ • ContinuousLinearMap.id ℝ (Rd d) with hT
  have hsi : 0 ≤ s⁻¹ := (inv_pos.2 hs).le
  have hTn : ∀ w : Rd d, ‖T w‖ ^ 2 = ‖w‖ ^ 2 / s ^ 2 := fun w => by
    simp only [hT, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_of_nonneg hsi]
    ring
  have hfun : avgKernel d κ s = (s ^ d)⁻¹ • (unitKernel d κ ∘ T) := by
    funext w
    rw [Pi.smul_apply, Function.comp_apply, unitKernel, hTn, smul_eq_mul]
    exact avgKernel_eq d hκ hs w
  have hK := contDiff_unitKernel d hκ
  have hKT : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (unitKernel d κ ∘ T) := hK.comp T.contDiff
  refine ⟨?_, fun j hj w => ?_, fun w => ?_⟩
  · rw [hfun]
    exact hKT.const_smul ((s ^ d)⁻¹ : ℝ)
  · rw [hfun, iteratedFDeriv_const_smul_apply (hKT.of_le (by exact_mod_cast le_top)).contDiffAt,
      norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (s ^ d)⁻¹),
      T.iteratedFDeriv_comp_right hK w (i := j) (by exact_mod_cast le_top)]
    have hTle : ‖T‖ ≤ s⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ hsi fun z => ?_
      simp only [hT, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_of_nonneg hsi, le_refl]
    have h1 := hbound j hj (T w)
    rw [hTn] at h1
    have h2 : ‖(iteratedFDeriv ℝ j (unitKernel d κ) (T w)).compContinuousLinearMap fun _ => T‖ ≤
        C * Real.exp (-(‖w‖ ^ 2 / s ^ 2 / (16 * κ))) * s⁻¹ ^ j := by
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      gcongr
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    rw [show ‖w‖ ^ 2 / s ^ 2 / (16 * κ) = ‖w‖ ^ 2 / (16 * κ * s ^ 2) by
      rw [div_div, mul_comm (s ^ 2)], pow_add, inv_pow]
    ring
  · set G : ℝ → ℝ := fun r => (s ^ d)⁻¹ * mix κ (front d κ) (r / s ^ 2) with hG
    have hφ1 : Continuous fun τ => -rate κ τ * front d κ τ :=
      (continuous_rate hκ).neg.mul (continuous_front d hκ)
    have hGfun : avgKernel d κ s = fun z : Rd d => G (‖z‖ ^ 2) :=
      funext fun z => avgKernel_eq d hκ hs z
    have h1 : ∀ r, HasDerivAt G
        ((s ^ d)⁻¹ * (mix κ (fun τ => -rate κ τ * front d κ τ) (r / s ^ 2) * (s ^ 2)⁻¹)) r := by
      intro r
      have h := (hasDerivAt_mix hκ (continuous_front d hκ) (r / s ^ 2)).comp r
        ((hasDerivAt_id r).div_const (s ^ 2))
      rw [one_div] at h
      exact h.const_mul _
    have h2 : ∀ r, HasDerivAt
        (fun r => (s ^ d)⁻¹ * (mix κ (fun τ => -rate κ τ * front d κ τ) (r / s ^ 2) * (s ^ 2)⁻¹))
        ((s ^ d)⁻¹ * (mix κ (fun τ => -rate κ τ * (-rate κ τ * front d κ τ)) (r / s ^ 2) *
          (s ^ 2)⁻¹ * (s ^ 2)⁻¹)) r := by
      intro r
      have h := (hasDerivAt_mix hκ hφ1 (r / s ^ 2)).comp r ((hasDerivAt_id r).div_const (s ^ 2))
      rw [one_div] at h
      exact (h.mul_const _).const_mul _
    have hg1 := gauss_scaled (d := d) hκ hs (le_refl (1 : ℝ)) w
    have hg2 := gauss_scaled (d := d) hκ hs (one_le_two (α := ℝ)) w
    rw [mul_one] at hg1
    rw [mul_comm (s ^ 2) 2] at hg2
    have hid := mix_identity d hκ (‖w‖ ^ 2 / s ^ 2)
    rw [hg1, hg2, hGfun, laplacian_radial h1 h2 w, ← mul_sub, ← hid]
    ring

end RigidityAllD

#print axioms RigidityAllD.avgKernel_of
