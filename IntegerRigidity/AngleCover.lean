/-
Rd1: finitely many sectors for the direction of the gradient, finitely many caps for the
position, and a lower bound for the derivative of the dipole profile there.
-/
import IntegerRigidity.CutR
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace

namespace IntegerRigidity.CutR

variable {d : ℕ}

/-- The angular factor of the derivative of the profile along `v` at the direction `w`. -/
noncomputable def acForm (a v w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪a, v⟫ - d * (⟪a, w⟫ * ⟪v, w⟫)

/-- Some direction sees a definite derivative. -/
lemma ac_direction (hd : 2 ≤ d) (a v : EuclideanSpace ℝ (Fin d)) (ha : ‖a‖ = 1) (hv : ‖v‖ = 1) :
    ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧ 1 / 2 ≤ |acForm a v u| := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set t := ⟪a, v⟫ with ht
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  rcases le_or_gt (1 / 2) |t| with h | h
  · refine ⟨v, hv, ?_⟩
    have h1 : acForm a v v = -((d - 1) * t) := by
      unfold acForm
      rw [hvv, ← ht]
      ring
    rw [h1, abs_neg, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ d - 1)]
    nlinarith [abs_nonneg t]
  · obtain ⟨h1, h2⟩ := abs_lt.mp h
    have hw2 : ‖a + v‖ ^ 2 = 2 + 2 * t := by
      rw [norm_add_sq_real, ha, hv, ← ht]
      ring
    have hw0 : 0 < ‖a + v‖ := by
      refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
      rw [← h0] at hw2
      nlinarith
    set u := ‖a + v‖⁻¹ • (a + v) with hu
    have hau : ⟪a, u⟫ = ‖a + v‖⁻¹ * (1 + t) := by
      rw [hu, real_inner_smul_right, inner_add_right, haa, ← ht]
    have hvu : ⟪v, u⟫ = ‖a + v‖⁻¹ * (1 + t) := by
      rw [hu, real_inner_smul_right, inner_add_right, hvv, real_inner_comm a v, ← ht, add_comm t 1]
    refine ⟨u, ?_, ?_⟩
    · rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']
    · have h3 : acForm a v u = t - d * (1 + t) / 2 := by
        unfold acForm
        rw [hau, hvu, ← ht]
        have h4 : ‖a + v‖⁻¹ * (1 + t) * (‖a + v‖⁻¹ * (1 + t)) = (1 + t) / 2 := by
          have h5 : ‖a + v‖⁻¹ * (1 + t) * (‖a + v‖⁻¹ * (1 + t))
              = (1 + t) ^ 2 / ‖a + v‖ ^ 2 := by
            field_simp
          have h6 : (0 : ℝ) < 1 + t := by linarith
          rw [h5, hw2]
          field_simp
        rw [h4]
        ring
      have h7 : t - d * (1 + t) / 2 ≤ -(1 / 2) := by nlinarith
      rw [h3, abs_of_nonpos (by linarith)]
      linarith

/-- The angular factor changes little when the two directions change little. -/
lemma ac_perturb (a v v0 w u : EuclideanSpace ℝ (Fin d)) (η θ : ℝ) (ha : ‖a‖ = 1)
    (hv0 : ‖v0‖ = 1) (hw : ‖w‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v - v0‖ ≤ 3 * η)
    (hwu : ‖w - u‖ ≤ 2 * θ) (_hη : η ≤ 1 / 24) :
    |acForm a v w - acForm a v0 u| ≤ 3 * η + d * (2 * θ + (3 * η + 2 * θ)) := by
  have hCS : ∀ (x y : EuclideanSpace ℝ (Fin d)) (A B : ℝ), ‖x‖ ≤ A → ‖y‖ ≤ B → |⟪x, y⟫| ≤ A * B :=
    fun x y A B hx hy => (abs_real_inner_le_norm x y).trans
      (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
  have h1 : |⟪a, v⟫ - ⟪a, v0⟫| ≤ 3 * η := by
    rw [← inner_sub_right]
    exact (hCS _ _ _ _ ha.le hv).trans_eq (one_mul _)
  have h2 : |⟪a, w⟫ - ⟪a, u⟫| ≤ 2 * θ := by
    rw [← inner_sub_right]
    exact (hCS _ _ _ _ ha.le hwu).trans_eq (one_mul _)
  have h4 : |⟪v, w⟫ - ⟪v0, u⟫| ≤ 3 * η + 2 * θ := by
    have h5 : ⟪v, w⟫ - ⟪v0, u⟫ = ⟪v - v0, w⟫ + ⟪v0, w - u⟫ := by
      rw [inner_sub_left, inner_sub_right]
      ring
    rw [h5]
    exact (abs_add_le _ _).trans (add_le_add ((hCS _ _ _ _ hv hw.le).trans_eq (mul_one _))
      ((hCS _ _ _ _ hv0.le hwu).trans_eq (one_mul _)))
  have h7 : |⟪a, w⟫| ≤ 1 := (hCS _ _ _ _ ha.le hw.le).trans_eq (one_mul _)
  have h8 : |⟪v0, u⟫| ≤ 1 := (hCS _ _ _ _ hv0.le hu.le).trans_eq (one_mul _)
  have h9 : |⟪a, w⟫ * ⟪v, w⟫ - ⟪a, u⟫ * ⟪v0, u⟫| ≤ 2 * θ + (3 * η + 2 * θ) := by
    have e : ⟪a, w⟫ * ⟪v, w⟫ - ⟪a, u⟫ * ⟪v0, u⟫
        = (⟪a, w⟫ - ⟪a, u⟫) * ⟪v0, u⟫ + ⟪a, w⟫ * (⟪v, w⟫ - ⟪v0, u⟫) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_mul h2 h8 (abs_nonneg _) ((abs_nonneg _).trans h2)).trans_eq (mul_one _)
    · rw [abs_mul]
      exact (mul_le_mul h7 h4 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have e : acForm a v w - acForm a v0 u
      = (⟪a, v⟫ - ⟪a, v0⟫) - d * (⟪a, w⟫ * ⟪v, w⟫ - ⟪a, u⟫ * ⟪v0, u⟫) := by
    unfold acForm
    ring
  rw [e]
  refine (abs_sub _ _).trans (add_le_add h1 ?_)
  rw [abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left h9 (Nat.cast_nonneg d)

lemma ac_norm2 (x : Fin d → ℝ) : norm2 x = ‖WithLp.toLp 2 x‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold norm2
  simp [Real.norm_eq_abs, sq_abs]

lemma ac_inner (x y : Fin d → ℝ) : ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫ = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

/-- A finite net of the unit sphere. -/
lemma ac_net (ε : ℝ) (hε : 0 < ε) :
    ∃ N : Finset (Fin d → ℝ), (∀ u ∈ N, norm2 u = 1) ∧
      ∀ v : Fin d → ℝ, norm2 v = 1 → ∃ u ∈ N, norm2 (v - u) < ε := by
  classical
  have hc : TotallyBounded (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (isCompact_sphere _ _).totallyBounded
  obtain ⟨t, hts, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded hc ε hε
  refine ⟨htf.toFinset.image WithLp.ofLp, fun u hu => ?_, fun v hv => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    have h := hts (htf.mem_toFinset.mp hx)
    rw [mem_sphere_zero_iff_norm] at h
    rw [ac_norm2, WithLp.toLp_ofLp]
    exact h
  · have hv' : WithLp.toLp 2 v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [mem_sphere_zero_iff_norm, ← ac_norm2]
      exact hv
    obtain ⟨y, hy, hvy⟩ := Set.mem_iUnion₂.mp (hcov hv')
    refine ⟨y.ofLp, Finset.mem_image_of_mem _ (htf.mem_toFinset.mpr hy), ?_⟩
    rw [ac_norm2, WithLp.toLp_sub, WithLp.toLp_ofLp, ← dist_eq_norm]
    exact hvy

theorem angleCover_holds : AngleCover := by
  intro d hd c hc
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set η : ℝ := 1 / (24 * (d + 1)) with hη
  set θ : ℝ := 1 / (40 * d) with hθ
  have hη0 : 0 < η := by
    rw [hη]
    positivity
  have hη1 : η ≤ 1 / 24 := by
    rw [hη]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hθ0 : 0 < θ := by
    rw [hθ]
    positivity
  obtain ⟨V, hV1, hVnet⟩ := ac_net (d := d) η hη0
  obtain ⟨U, hU1, hUnet⟩ := ac_net (d := d) θ hθ0
  have hVne : V.Nonempty := by
    set i0 : Fin d := ⟨0, by omega⟩
    have h1 : norm2 (Pi.single i0 (1 : ℝ)) = 1 := by
      unfold norm2
      rw [Finset.sum_eq_single i0 (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp)
        (fun h => absurd (Finset.mem_univ i0) h), Pi.single_eq_same, one_pow, Real.sqrt_one]
    obtain ⟨v0, h2, -⟩ := hVnet _ h1
    exact ⟨v0, h2⟩
  refine ⟨V, U, η, θ, c / 4, hVne, hη0, hη1, hθ0, by positivity, hU1, hV1,
    fun v hv => ?_, fun v0 hv0 a ha => ?_⟩
  · obtain ⟨v0, h1, h2⟩ := hVnet v hv
    exact ⟨v0, h1, h2.le⟩
  have hv0n : ‖WithLp.toLp 2 v0‖ = 1 := by rw [← ac_norm2]; exact hV1 v0 hv0
  have han : ‖WithLp.toLp 2 a‖ = 1 := by rw [← ac_norm2]; exact ha
  obtain ⟨us, hus, hbig⟩ := ac_direction hd _ _ han hv0n
  obtain ⟨u, huU, huu⟩ := hUnet us.ofLp (by rw [ac_norm2, WithLp.toLp_ofLp]; exact hus)
  refine ⟨u, huU, fun y hy hyu v hv => ?_⟩
  set w : Fin d → ℝ := (norm2 y)⁻¹ • y with hw
  have hwn : ‖WithLp.toLp 2 w‖ = 1 := by
    rw [hw, WithLp.toLp_smul, norm_smul, norm_inv, ← ac_norm2, Real.norm_of_nonneg hy.le,
      inv_mul_cancel₀ hy.ne']
  have hwu : ‖WithLp.toLp 2 w - us‖ ≤ 2 * θ := by
    have h1 : ‖WithLp.toLp 2 w - WithLp.toLp 2 u‖ < θ := by
      rw [← WithLp.toLp_sub, ← ac_norm2]
      exact hyu
    have h2 : ‖WithLp.toLp 2 u - us‖ < θ := by
      have h3 : ‖us - WithLp.toLp 2 u‖ < θ := by
        rw [ac_norm2, WithLp.toLp_sub, WithLp.toLp_ofLp] at huu
        exact huu
      rwa [norm_sub_rev] at h3
    have h4 := norm_sub_le_norm_sub_add_norm_sub (WithLp.toLp 2 w) (WithLp.toLp 2 u) us
    linarith
  have hvv : ‖WithLp.toLp 2 v - WithLp.toLp 2 v0‖ ≤ 3 * η := by
    rw [← WithLp.toLp_sub, ← ac_norm2]
    exact hv
  have hpert := ac_perturb _ _ _ _ _ η θ han hv0n hwn hus hvv hwu hη1
  have hsmall : 3 * η + d * (2 * θ + (3 * η + 2 * θ)) ≤ 1 / 4 := by
    have h1 : 3 * η * (d + 1) = 1 / 8 := by
      rw [hη]
      field_simp
      ring
    have h2 : d * θ = 1 / 40 := by
      rw [hθ]
      field_simp
    nlinarith
  have hform : 1 / 4 ≤ |acForm (WithLp.toLp 2 a) (WithLp.toLp 2 v) (WithLp.toLp 2 w)| := by
    have h1 := abs_sub_abs_le_abs_sub
      (acForm (WithLp.toLp 2 a) (WithLp.toLp 2 v0) us)
      (acForm (WithLp.toLp 2 a) (WithLp.toLp 2 v) (WithLp.toLp 2 w))
    rw [abs_sub_comm (acForm (WithLp.toLp 2 a) (WithLp.toLp 2 v0) us)] at h1
    linarith
  have hsum : ∑ k, v k * profileGrad c a y k
      = c / norm2 y ^ d * acForm (WithLp.toLp 2 a) (WithLp.toLp 2 v) (WithLp.toLp 2 w) := by
    have h1 : ∀ x : Fin d → ℝ, ∑ i, x i * w i = (norm2 y)⁻¹ * ∑ i, x i * y i := by
      intro x
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [hw, Pi.smul_apply, smul_eq_mul]
        ring
    unfold acForm
    rw [ac_inner, ac_inner, ac_inner, h1, h1]
    have h2 : ∑ k, v k * profileGrad c a y k
        = c / norm2 y ^ d * (∑ k, a k * v k)
          - c * d * (∑ i, a i * y i) / norm2 y ^ (d + 2) * ∑ k, v k * y k := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold profileGrad
      ring
    rw [h2, pow_add]
    have hy' : norm2 y ≠ 0 := hy.ne'
    field_simp
  rw [hsum, abs_mul, abs_of_pos (div_pos hc (pow_pos hy d))]
  have h1 := mul_le_mul_of_nonneg_left hform (div_pos hc (pow_pos hy d)).le
  refine le_trans (le_of_eq ?_) h1
  ring

end IntegerRigidity.CutR
