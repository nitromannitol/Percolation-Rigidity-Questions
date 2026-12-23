import RigidityAllD.SmoothingTools

/-!
# Comparison of Laplacians

`κ Δ U = s^{-2} (G_{2s^2} - G_{s^2}) v_R`, and `G_{2s^2} - G_{s^2}` is two differences between the
Gaussian and the heat flow of the cluster and the time integral of that flow.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Topology Classical Laplacian

namespace RigidityAllD

/-- The weighted Laplacian of the smoothed function at the lattice points is bounded by the weighted
Laplacian of the function and a small multiple of the function. -/
theorem samples_of : SemigroupPiece → AvgKernelPiece → HeatErr → Flow → Samples := by
  intro hS hK hH hF d hd Cw θ κ C₀ hCw hθ hκ hC₀
  obtain ⟨Ck, ck, hCk, hck, hker⟩ := hK d hd κ hκ
  obtain ⟨Ch, Rh, hCh, hheat⟩ := hH d hd Cw θ κ C₀ hCw hθ hκ hC₀
  obtain ⟨Cf, c, Rf, hCf, hc, hflow⟩ := hF d hd Cw hCw
  obtain ⟨M, hM, hexp⟩ := scale_sq_exp_le hc
  refine ⟨(Cf + 2 * Ch + Cf * M) / κ, Rh + Rf + 1, by positivity, ?_⟩
  intro Φ L R hLR hR hW ω K hHB v
  have hR1 : 1 ≤ R := by omega
  have hs1 : 1 ≤ scale R := one_le_scale hR1
  have hs : 0 < scale R := lt_of_lt_of_le one_pos hs1
  have hs2 : 0 < scale R ^ 2 := by positivity
  have ht0 : 0 < tau R := lt_of_lt_of_le one_pos (one_le_tau hR1)
  set F0 : ℝ := normK (annulus d L R 4)
    (fun x : K => Real.exp (Φ (pos x)) * componentLaplacian K v x) with hF0
  set V : ℝ := normK (annulus d L R 4) (fun x : K => Real.exp (Φ (pos x)) * v x) with hV
  have hF00 : 0 ≤ F0 := Real.sqrt_nonneg _
  have hV0 : 0 ≤ V := Real.sqrt_nonneg _
  set T := annSet K L R 3 with hT
  set w : K → ℝ := fun x => Real.exp (Φ (pos x)) with hw
  set vR : K → ℝ := cut (annulus d L R 4) v with hvR
  have hfin : (Function.support vR).Finite := finite_support_cut L R 4 v
  have hnorm : ∀ f : K → ℝ, normK (annulus d L R 3) f = ‖finVec T f‖ := fun f => by
    rw [normK_eq, norm_finVec]
  set B : ℝ := Cf * F0 + Cf * Real.exp (-c * tau R ^ 2) * V with hB
  have hB0 : 0 ≤ B := by positivity
  set e : ℝ := Ch * scale R ^ (-(1 / 2) : ℝ) * V with he
  have he0 : 0 ≤ e := by
    have := Real.rpow_nonneg hs.le (-(1 / 2) : ℝ)
    positivity
  set a : ℝ := scale R ^ 2 with ha
  set b : ℝ := 2 * scale R ^ 2 with hb
  have hab : a ≤ b := by rw [ha, hb]; linarith
  set X : K → ℝ := fun x => w x * (gaussOp K θ κ b vR (pos x) - heatOp K b vR x) with hX
  set Y : K → ℝ := fun x => w x * (gaussOp K θ κ a vR (pos x) - heatOp K a vR x) with hY
  set Z : K → ℝ := fun x => w x * (heatOp K b vR x - heatOp K a vR x) with hZ
  have hXn : ‖finVec T X‖ ≤ e := by
    rw [← hnorm]
    exact hheat Φ L R hLR (by omega) hW ω K hHB v b hab le_rfl
  have hYn : ‖finVec T Y‖ ≤ e := by
    rw [← hnorm]
    exact hheat Φ L R hLR (by omega) hW ω K hHB v a le_rfl hab
  have hZn : ‖finVec T Z‖ ≤ B * (b - a) := by
    refine norm_heat_increment hS hd T w vR hfin hs2.le hab fun u hu => ?_
    rw [← hnorm]
    exact hflow Φ L R hLR (by omega) hW ω K v u (hs2.le.trans hu.1) hu.2
  -- the Laplacian of `U`
  have hΔ : ∀ z : Rd d, κ * Δ (smoothU K θ κ (scale R) vR) z
      = a⁻¹ * (gaussOp K θ κ b vR z - gaussOp K θ κ a vR z) := by
    intro z
    have hU : smoothU K θ κ (scale R) vR
        = fun z => ∑ y ∈ annSet K L R 4, (θ⁻¹ * v y) * avgKernel d κ (scale R) (z - pos y) := by
      funext z
      unfold smoothU
      rw [hvR, tsum_mul_cut, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    have hG : ∀ t, gaussOp K θ κ t vR z
        = θ⁻¹ * ∑ y ∈ annSet K L R 4, gaussianHeatD d (2 * κ) t (z - pos y) * v y := by
      intro t
      unfold gaussOp
      rw [hvR, tsum_mul_cut]
    obtain ⟨hsm, -, hlap⟩ := hker (scale R) hs
    rw [hU, laplacian_sum_translate _ _ _ _ hsm, hG, hG, ← mul_sub, ← Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 := hlap (z - pos y)
    rw [← ha, ← hb] at h1
    rw [mul_left_comm, h1]
    ring
  have hsplit : finVec T (fun x => w x * Δ (smoothU K θ κ (scale R) vR) (pos x))
      = (κ⁻¹ * a⁻¹) • (finVec T X - finVec T Y + finVec T Z) := by
    rw [← finVec_sub, ← finVec_add, ← finVec_smul]
    refine PiLp.ext fun x => ?_
    change w x.1 * Δ (smoothU K θ κ (scale R) vR) (pos x.1)
      = κ⁻¹ * a⁻¹ * (X x.1 - Y x.1 + Z x.1)
    have h1 : Δ (smoothU K θ κ (scale R) vR) (pos x.1)
        = κ⁻¹ * a⁻¹ * (gaussOp K θ κ b vR (pos x.1) - gaussOp K θ κ a vR (pos x.1)) := by
      rw [mul_assoc, ← hΔ, inv_mul_cancel_left₀ hκ.ne']
    rw [h1]
    simp only [hX, hY, hZ]
    ring
  rw [hnorm, hsplit, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsum : ‖finVec T X - finVec T Y + finVec T Z‖ ≤ 2 * e + B * (b - a) := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) hZn)
    linarith
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  have hba : b - a = a := by rw [ha, hb]; ring
  have h2 : e ≤ Ch * (tau R)⁻¹ * V :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (scale_rpow_neg_half_le hR1) hCh.le) hV0
  have h3 : a * Real.exp (-c * tau R ^ 2) * (Cf * V) ≤ M * (tau R)⁻¹ * (Cf * V) :=
    mul_le_mul_of_nonneg_right (hexp R hR1) (by positivity)
  have h4 : 2 * e + B * (b - a)
      ≤ a * (Cf * F0) + (2 * Ch + Cf * M) * (tau R)⁻¹ * V := by
    rw [hba, hB]
    nlinarith
  have h5 : κ⁻¹ * a⁻¹ * (a * (Cf * F0) + (2 * Ch + Cf * M) * (tau R)⁻¹ * V)
      = Cf / κ * F0 + (2 * Ch + Cf * M) / κ * a⁻¹ * (tau R)⁻¹ * V := by
    have : a ≠ 0 := hs2.ne'
    field_simp
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (h5.le.trans ?_)
  have h6 : Cf / κ ≤ (Cf + 2 * Ch + Cf * M) / κ := by
    refine div_le_div_of_nonneg_right ?_ hκ.le
    have : 0 ≤ Cf * M := by positivity
    linarith
  have h7 : (2 * Ch + Cf * M) / κ ≤ (Cf + 2 * Ch + Cf * M) / κ :=
    div_le_div_of_nonneg_right (by linarith) hκ.le
  refine add_le_add (mul_le_mul_of_nonneg_right h6 hF00) ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h7 (by positivity)) (by positivity)) hV0

end RigidityAllD

#print axioms RigidityAllD.samples_of
