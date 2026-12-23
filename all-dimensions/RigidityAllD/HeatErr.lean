import RigidityAllD.SmoothingTools

/-!
# The Gaussian against the heat kernel

`HeatBound` bounds the difference of the kernels by a Gaussian times `s^{-d-1/2}`; the weight is
absorbed and Schur's test applies with the counting measure on both sides.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Topology Classical Laplacian

namespace RigidityAllD

/-- Schur's test for two finite sets with the same bound on rows and columns. -/
private lemma schur_finite (hSchur : SchurPiece) {Y : Type} (T S : Finset Y) (h : Y → Y → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (h0 : ∀ x y, 0 ≤ h x y) (hrow : ∀ x ∈ T, ∑ y ∈ S, h x y ≤ B)
    (hcol : ∀ y ∈ S, ∑ x ∈ T, h x y ≤ B) (f : Y → ℝ) :
    ∑ x ∈ T, (∑ y ∈ S, h x y * f y) ^ 2 ≤ B * B * ∑ y ∈ S, f y ^ 2 := by
  let _ : MeasurableSpace T := ⊤
  have hint : ∀ g : T → ℝ, ∫ x, g x ∂(Measure.count : Measure T) = ∑ x, g x := fun g =>
    integral_count g
  have hle := (hSchur T Y Measure.count S (fun x y => h x.1 y) B B hB hB (fun x y => h0 _ _)
    (fun _ _ => Integrable.of_finite) (fun x => hrow x.1 x.2)
    (fun y hy => by
      rw [hint, Finset.sum_coe_sort T (fun x => h x y)]
      exact hcol y hy) f).2
  rw [hint, Finset.sum_coe_sort T (fun x => (∑ y ∈ S, h x y * f y) ^ 2)] at hle
  exact hle

/-- The weighted difference between the Gaussian smoothing and the heat flow of the cluster is
smaller than the weighted function by a factor `s^{-1/2}`. -/
theorem heatErr_of : SchurPiece → GaussSumsPiece → HeatErr := by
  intro hSchur hG d hd Cw θ κ C₀ hCw hθ hκ hC₀
  obtain ⟨B, hB, hsum⟩ := sum_gauss_le hG hd (c := 2 * C₀) (by positivity)
  set K₁ : ℝ := C₀ * Real.exp (C₀ * Cw ^ 2 / 2) with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  refine ⟨K₁ * B, 1, by positivity, ?_⟩
  intro Φ L R _ hR hW ω K hH v t ht1 ht2
  have hs1 : 1 ≤ scale R := one_le_scale hR
  have hs : 0 < scale R := lt_of_lt_of_le one_pos hs1
  rw [normK_eq, normK_eq]
  set T := annSet K L R 3 with hT
  set S := annSet K L R 4 with hS
  set h : K → K → ℝ := fun x y =>
    (scale R ^ d)⁻¹ * Real.exp (-(‖pos x - pos y‖ ^ 2 / (2 * C₀ * scale R ^ 2))) with hh
  set f : K → ℝ := fun y => Real.exp (Φ (pos y)) * v y with hf
  set e : ℝ := scale R ^ (-(1 / 2) : ℝ) with he
  have he0 : 0 ≤ e := Real.rpow_nonneg hs.le _
  have hpow : scale R ^ (-(d : ℝ) - 1 / 2) = (scale R ^ d)⁻¹ * e := by
    rw [he, sub_eq_add_neg, Real.rpow_add hs, Real.rpow_neg hs.le, Real.rpow_natCast]
  have hpoint : ∀ x ∈ T,
      |Real.exp (Φ (pos x)) * (gaussOp K θ κ t (cut (annulus d L R 4) v) (pos x)
          - heatOp K t (cut (annulus d L R 4) v) x)| ≤ K₁ * e * ∑ y ∈ S, h x y * |f y| := by
    intro x hx
    have hx3 : pos x ∈ annulus d L R 3 := mem_annSet.1 hx
    have h1 : gaussOp K θ κ t (cut (annulus d L R 4) v) (pos x)
          - heatOp K t (cut (annulus d L R 4) v) x
        = ∑ y ∈ S, (θ⁻¹ * gaussianHeatD d (2 * κ) t (pos x - pos y)
            - openHeatD ω t x.val y.val) * v y := by
      unfold gaussOp heatOp
      rw [tsum_mul_cut, tsum_mul_cut, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [h1, abs_mul, Real.abs_exp]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Real.exp_nonneg _)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    have hy4 : pos y ∈ annulus d L R 4 := mem_annSet.1 hy
    have hxn : ‖latticeEuclideanEmbedding x.val‖ ≤ 100 * R := by
      refine (norm_le_of_mem_annulus hx3).trans ?_
      exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
    have hyn : ‖latticeEuclideanEmbedding y.val‖ ≤ 100 * R := by
      refine (norm_le_of_mem_annulus hy4).trans ?_
      exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
    have hk : |θ⁻¹ * gaussianHeatD d (2 * κ) t (pos x - pos y) - openHeatD ω t x.val y.val|
        ≤ C₀ * scale R ^ (-(d : ℝ) - 1 / 2) *
          Real.exp (-(‖pos x - pos y‖ ^ 2 / (C₀ * scale R ^ 2))) := by
      rw [abs_sub_comm]
      exact hH x.val x.property y.val y.property hxn hyn t ht1 ht2
    have hw := weight_gauss hW hR hC₀ (annulus_three_subset_four L R hx3) hy4
    have h2 := mul_le_mul_of_nonneg_left hk (Real.exp_nonneg (Φ (pos x)))
    have h3 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (v y))
    rw [abs_mul, ← mul_assoc]
    refine h3.trans ?_
    have h4 := mul_le_mul_of_nonneg_left hw
      (show 0 ≤ C₀ * ((scale R ^ d)⁻¹ * e) * |v y| by positivity)
    rw [hpow]
    refine le_trans (le_of_eq (by ring)) (h4.trans (le_of_eq ?_))
    have h5 : |f y| = Real.exp (Φ (pos y)) * |v y| := by
      simp only [hf]
      rw [abs_mul, Real.abs_exp]
    rw [h5, hK₁]
    simp only [hh]
    ring
  have hrows : ∀ x ∈ T, ∑ y ∈ S, h x y ≤ B := by
    intro x _
    simp only [hh]
    rw [← Finset.mul_sum, inv_mul_le_iff₀ (pow_pos hs d), mul_comm (scale R ^ d)]
    exact hsum ω K S (scale R) hs1 (pos x)
  have hcols : ∀ y ∈ S, ∑ x ∈ T, h x y ≤ B := by
    intro y _
    simp only [hh]
    rw [← Finset.mul_sum, inv_mul_le_iff₀ (pow_pos hs d), mul_comm (scale R ^ d)]
    simp only [norm_sub_rev _ (pos y)]
    exact hsum ω K T (scale R) hs1 (pos y)
  have hsch := schur_finite hSchur T S h hB.le (fun x y => by simp only [hh]; positivity)
    hrows hcols (fun y => |f y|)
  simp only [sq_abs] at hsch
  have hI : ∑ x ∈ T, (Real.exp (Φ (pos x)) *
        (gaussOp K θ κ t (cut (annulus d L R 4) v) (pos x)
          - heatOp K t (cut (annulus d L R 4) v) x)) ^ 2
      ≤ (K₁ * e * B) ^ 2 * ∑ y ∈ S, f y ^ 2 := by
    have h1 : ∀ x ∈ T, (Real.exp (Φ (pos x)) *
          (gaussOp K θ κ t (cut (annulus d L R 4) v) (pos x)
            - heatOp K t (cut (annulus d L R 4) v) x)) ^ 2
        ≤ (K₁ * e) ^ 2 * (∑ y ∈ S, h x y * |f y|) ^ 2 := by
      intro x hx
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hpoint x hx) 2
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hsch (sq_nonneg _)).trans (le_of_eq (by ring))
  refine (Real.sqrt_le_sqrt hI).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  ring

end RigidityAllD

#print axioms RigidityAllD.heatErr_of
