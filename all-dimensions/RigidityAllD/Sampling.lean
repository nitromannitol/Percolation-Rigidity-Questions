import RigidityAllD.SmoothingTools

/-!
# The supremum of the derivatives of the smoothed function

On a ball of radius `ρ ≤ s` the Gaussian bounds of the averaged kernel stay Gaussian around the
centre. Schur's test with the counting measure in `y` and Lebesgue measure in `x` then applies.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Topology Classical Laplacian

namespace RigidityAllD

/-- The smoothed function is smooth, and its derivatives up to order three have majorants with a
weighted `L²` bound. -/
theorem sampling_of : SchurPiece → GaussSumsPiece → AvgKernelPiece → Sampling := by
  intro hSchur hG hK d hd Cw θ κ hCw hθ hκ
  obtain ⟨Ck, c, hCk, hc, hker⟩ := hK d hd κ hκ
  obtain ⟨B₁, hB₁, hrow⟩ := sum_gauss_le hG hd (c := 4 * c) (by positivity)
  obtain ⟨B₂, hB₂, hcol⟩ := hG d hd (4 * c) (by positivity)
  set K₂ : ℝ := θ⁻¹ * Ck * Real.exp (1 / c) * Real.exp (c * Cw ^ 2) with hK₂
  have hK₂0 : 0 < K₂ := by positivity
  set B : ℝ := max B₁ B₂ with hB
  have hB0 : 0 < B := lt_of_lt_of_le hB₁ (le_max_left _ _)
  refine ⟨K₂ * B, 1, by positivity, ?_⟩
  intro Φ L R _ hR hW ω K v
  have hs1 : 1 ≤ scale R := one_le_scale hR
  have hs : 0 < scale R := lt_of_lt_of_le one_pos hs1
  obtain ⟨hsm, hbd, -⟩ := hker (scale R) hs
  set S := annSet K L R 4 with hS
  set a : K → ℝ := fun y => θ⁻¹ * v y with ha
  have hU : smoothU K θ κ (scale R) (cut (annulus d L R 4) v)
      = fun z => ∑ y ∈ S, a y * avgKernel d κ (scale R) (z - pos y) := by
    funext z
    unfold smoothU
    rw [tsum_mul_cut, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [ha]; ring
  refine ⟨?_, fun ρ hρ hρs j hj => ?_⟩
  · rw [hU]
    exact ContDiff.sum fun y _ => contDiff_const.mul (hsm.comp (contDiff_id.sub contDiff_const))
  set M : ℝ := Ck * (scale R ^ (d + j))⁻¹ * Real.exp (1 / c) with hM
  have hM0 : 0 ≤ M := by positivity
  set N : Rd d → ℝ := fun x => ∑ y ∈ S, |a y| *
    (M * Real.exp (-(‖x - pos y‖ ^ 2 / (2 * c * scale R ^ 2)))) with hN
  have hN0 : ∀ x, 0 ≤ N x := fun x => Finset.sum_nonneg fun y _ => by positivity
  have hNcont : Continuous N := by
    refine continuous_finsetSum _ fun y _ => continuous_const.mul (continuous_const.mul ?_)
    exact Real.continuous_exp.comp
      (((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).div_const _).neg
  have hsup : ∀ x ∈ annulus d L R 3, ∀ z : Rd d, ‖z - x‖ ≤ ρ →
      ‖iteratedFDeriv ℝ j (smoothU K θ κ (scale R) (cut (annulus d L R 4) v)) z‖ ≤ N x := by
    intro x _ z hz
    rw [hU, iteratedFDeriv_sum_translate S a (fun y => pos y) _ hsm]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((hbd j hj _).trans ?_) (abs_nonneg _)
    rw [hM, mul_assoc _ (Real.exp (1 / c)), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h1 : ‖x - pos y‖ ≤ ‖z - pos y‖ + scale R := by
      have h2 := norm_sub_le_norm_sub_add_norm_sub x z (pos y)
      rw [norm_sub_rev x z] at h2
      linarith [hz.trans hρs]
    have h3 : ‖x - pos y‖ ^ 2 ≤ 2 * ‖z - pos y‖ ^ 2 + 2 * scale R ^ 2 := by
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖z - pos y‖ - scale R)]
    have h5 : 1 / c + -(‖x - pos y‖ ^ 2 / (2 * c * scale R ^ 2))
        - -(‖z - pos y‖ ^ 2 / (c * scale R ^ 2))
        = (2 * ‖z - pos y‖ ^ 2 + 2 * scale R ^ 2 - ‖x - pos y‖ ^ 2) / (2 * c * scale R ^ 2) := by
      field_simp
      ring
    have h6 : 0 ≤ (2 * ‖z - pos y‖ ^ 2 + 2 * scale R ^ 2 - ‖x - pos y‖ ^ 2)
        / (2 * c * scale R ^ 2) := div_nonneg (by linarith) (by positivity)
    linarith
  have hint : IntegrableOn (fun x => (Real.exp (Φ x) * N x) ^ 2) (annulus d L R 3) :=
    (((Real.continuous_exp.comp hW.cont).mul hNcont).pow 2).continuousOn.integrableOn_compact
      (isCompact_annulus L R 3)
  refine ⟨N, hN0, hsup, hint, ?_⟩
  -- the `L²` norm, by Schur's test
  set h : Rd d → K → ℝ := fun x y =>
    (scale R ^ d)⁻¹ * Real.exp (-(‖x - pos y‖ ^ 2 / (4 * c * scale R ^ 2))) with hh
  set f : K → ℝ := fun y => Real.exp (Φ (pos y)) * v y with hf
  set μ : Measure (Rd d) := volume.restrict (annulus d L R 3) with hμ
  have hhint : ∀ y ∈ S, Integrable (fun x => h x y) μ := fun y _ =>
    ((hcol (scale R) hs1 (pos y)).2.1.const_mul _).restrict
  have hrows : ∀ x, ∑ y ∈ S, h x y ≤ B := by
    intro x
    simp only [hh]
    rw [← Finset.mul_sum, inv_mul_le_iff₀ (pow_pos hs d), mul_comm (scale R ^ d)]
    exact (hrow ω K S (scale R) hs1 x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hcols : ∀ y ∈ S, ∫ x, h x y ∂μ ≤ B := by
    intro y _
    simp only [hh]
    rw [integral_const_mul, inv_mul_le_iff₀ (pow_pos hs d), mul_comm (scale R ^ d)]
    obtain ⟨hi, hle⟩ := (hcol (scale R) hs1 (pos y)).2
    refine (setIntegral_le_integral hi (Eventually.of_forall fun _ => Real.exp_nonneg _)).trans ?_
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨hsint, hsle⟩ := hSchur (Rd d) K μ S h B B hB0.le hB0.le
    (fun x y => by simp only [hh]; positivity) hhint hrows hcols (fun y => |f y|)
  have hpoint : ∀ x ∈ annulus d L R 3,
      (Real.exp (Φ x) * N x) ^ 2 ≤
        (K₂ * (scale R ^ j)⁻¹) ^ 2 * (∑ y ∈ S, h x y * |f y|) ^ 2 := by
    intro x hx
    rw [← mul_pow]
    refine pow_le_pow_left₀ (mul_nonneg (Real.exp_nonneg _) (hN0 x)) ?_ 2
    simp only [hN]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    have hy4 : pos y ∈ annulus d L R 4 := mem_annSet.1 hy
    have h1 := weight_gauss hW hR (c := 2 * c) (by positivity)
      (annulus_three_subset_four L R hx) hy4
    rw [show 2 * (2 * c) * scale R ^ 2 = 4 * c * scale R ^ 2 by ring,
      show 2 * c * Cw ^ 2 / 2 = c * Cw ^ 2 by ring] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg (a y)) hM0)
    refine le_trans (le_of_eq (by ring)) (h2.trans (le_of_eq ?_))
    have h3 : |a y| = θ⁻¹ * |v y| := by
      simp only [ha]
      rw [abs_mul, abs_of_pos (inv_pos.2 hθ)]
    have h4 : |f y| = Real.exp (Φ (pos y)) * |v y| := by
      simp only [hf]
      rw [abs_mul, Real.abs_exp]
    rw [h3, h4, hM, hK₂]
    simp only [hh]
    rw [pow_add, mul_inv]
    ring
  have hI : ∫ x in annulus d L R 3, (Real.exp (Φ x) * N x) ^ 2
      ≤ (K₂ * (scale R ^ j)⁻¹ * B) ^ 2 * ∑ y ∈ S, f y ^ 2 := by
    have h1 : ∫ x in annulus d L R 3, (Real.exp (Φ x) * N x) ^ 2
        ≤ ∫ x, (K₂ * (scale R ^ j)⁻¹) ^ 2 * (∑ y ∈ S, h x y * |f y|) ^ 2 ∂μ :=
      setIntegral_mono_on hint (hsint.const_mul _) (isCompact_annulus L R 3).measurableSet hpoint
    rw [integral_const_mul] at h1
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_left hsle (sq_nonneg (K₂ * (scale R ^ j)⁻¹))
    simp only [sq_abs] at h2 ⊢
    refine h2.trans (le_of_eq (by ring))
  rw [normK_eq]
  change Real.sqrt (∫ x in annulus d L R 3, (Real.exp (Φ x) * N x) ^ 2) ≤
    K₂ * B * (scale R ^ j)⁻¹ * Real.sqrt (∑ y ∈ S, f y ^ 2)
  refine (Real.sqrt_le_sqrt hI).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  ring

end RigidityAllD

#print axioms RigidityAllD.sampling_of
