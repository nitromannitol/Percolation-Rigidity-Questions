import RigidityAllD.SmoothingTools

/-!
# Comparison of values

`U - v` is the time average of `(G_t - P_t) v_R + (P_t v_R - v_R)`. The first term is the
difference between the Gaussian and the heat flow of the cluster, the second is the time integral of
that flow.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Topology Classical Laplacian

namespace RigidityAllD

/-- The smoothed function is close to the function at the lattice points, in the weighted norm. -/
theorem values_of : SemigroupPiece → AvgKernelPiece → HeatErr → Flow → Values := by
  intro hS _ hH hF d hd Cw θ κ C₀ hCw hθ hκ hC₀
  obtain ⟨Ch, Rh, hCh, hheat⟩ := hH d hd Cw θ κ C₀ hCw hθ hκ hC₀
  obtain ⟨Cf, c, Rf, hCf, hc, hflow⟩ := hF d hd Cw hCw
  obtain ⟨M, hM, hexp⟩ := scale_sq_exp_le hc
  refine ⟨2 * Cf + Ch + 2 * Cf * M, Rh + Rf + 1, by positivity, ?_⟩
  intro Φ L R hLR hR hW ω K hHB v
  have hR1 : 1 ≤ R := by omega
  have hs1 : 1 ≤ scale R := one_le_scale hR1
  have hs : 0 < scale R := lt_of_lt_of_le one_pos hs1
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
  -- the flow
  have hflowT : ∀ u ∈ Set.Icc 0 (2 * scale R ^ 2),
      ‖finVec T (fun x => w x * heatOp K u (componentLaplacian K vR) x)‖
        ≤ Cf * F0 + Cf * Real.exp (-c * tau R ^ 2) * V := by
    intro u hu
    rw [← hnorm]
    exact hflow Φ L R hLR (by omega) hW ω K v u hu.1 hu.2
  set B : ℝ := Cf * F0 + Cf * Real.exp (-c * tau R ^ 2) * V with hB
  have hB0 : 0 ≤ B := by positivity
  set E : ℝ := Ch * scale R ^ (-(1 / 2) : ℝ) * V + B * (2 * scale R ^ 2) with hE
  have hpoint : ∀ t ∈ Set.Icc (scale R ^ 2) (2 * scale R ^ 2),
      ‖finVec T (fun x => w x * (gaussOp K θ κ t vR (pos x) - v x))‖ ≤ E := by
    intro t ht
    have ht00 : 0 ≤ t := le_trans (by positivity) ht.1
    have h1 : finVec T (fun x => w x * (gaussOp K θ κ t vR (pos x) - v x))
        = finVec T (fun x => w x * (gaussOp K θ κ t vR (pos x) - heatOp K t vR x))
          + finVec T (fun x => w x * (heatOp K t vR x - heatOp K 0 vR x)) := by
      rw [← finVec_add]
      refine PiLp.ext fun x => ?_
      change w x.1 * (gaussOp K θ κ t vR (pos x.1) - v x.1)
        = w x.1 * (gaussOp K θ κ t vR (pos x.1) - heatOp K t vR x.1)
          + w x.1 * (heatOp K t vR x.1 - heatOp K 0 vR x.1)
      have h2 : heatOp K 0 vR x.1 = v x.1 := by
        rw [(heat_increment hS hd vR hfin x.1).2.1, hvR]
        exact cut_apply_of_mem (annulus_three_subset_four L R (mem_annSet.1 x.2)) v
      rw [h2]; ring
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [← hnorm]
      exact hheat Φ L R hLR (by omega) hW ω K hHB v t ht.1 ht.2
    · refine (norm_heat_increment hS hd T w vR hfin le_rfl ht00 (B := B) fun u hu => ?_).trans ?_
      · exact hflowT u ⟨hu.1, hu.2.trans ht.2⟩
      · rw [sub_zero]
        exact mul_le_mul_of_nonneg_left ht.2 hB0
  have havg : ‖finVec T (fun x => w x * (smoothU K θ κ (scale R) vR (pos x) - v x))‖
      ≤ (scale R ^ 2)⁻¹ * E * (2 * scale R ^ 2 - scale R ^ 2) := by
    have hs2 : 0 < scale R ^ 2 := by positivity
    have hcont : ∀ x : K, ContinuousOn (fun t => gaussOp K θ κ t vR (pos x))
        (Set.Icc (scale R ^ 2) (2 * scale R ^ 2)) := fun x =>
      (continuousOn_gaussOp θ hκ L R v (pos x)).mono fun t ht => lt_of_lt_of_le hs2 ht.1
    refine norm_finVec_integral_le T
      (fun t x => (scale R ^ 2)⁻¹ * (w x * (gaussOp K θ κ t vR (pos x) - v x))) _
      (by linarith) (fun x _ => ?_) (fun x _ => ?_) (fun t ht => ?_)
    · exact continuousOn_const.mul (continuousOn_const.mul ((hcont x).sub continuousOn_const))
    · have hi : IntervalIntegrable (fun t => gaussOp K θ κ t vR (pos x)) volume
          (scale R ^ 2) (2 * scale R ^ 2) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by linarith)]
        exact hcont x
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub hi intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, hvR,
        smoothU_eq_average θ hκ hs L R v (pos x)]
      field_simp
      ring
    · rw [finVec_smul T (scale R ^ 2)⁻¹ (fun x => w x * (gaussOp K θ κ t vR (pos x) - v x)),
        norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hpoint t ht) (by positivity)
  rw [hnorm]
  refine havg.trans ?_
  have h1 : (scale R ^ 2)⁻¹ * E * (2 * scale R ^ 2 - scale R ^ 2) = E := by
    have : scale R ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [h1, hE, hB]
  have h2 : Ch * scale R ^ (-(1 / 2) : ℝ) * V ≤ Ch * (tau R)⁻¹ * V :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (scale_rpow_neg_half_le hR1) hCh.le) hV0
  have h3 : scale R ^ 2 * Real.exp (-c * tau R ^ 2) * (2 * Cf * V)
      ≤ M * (tau R)⁻¹ * (2 * Cf * V) :=
    mul_le_mul_of_nonneg_right (hexp R hR1) (by positivity)
  have h4 : 0 ≤ (Ch + 2 * Cf * M) * scale R ^ 2 * F0 := by positivity
  have h5 : 0 ≤ 2 * Cf * (tau R)⁻¹ * V := by positivity
  nlinarith

end RigidityAllD

#print axioms RigidityAllD.values_of
