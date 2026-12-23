/- Derivative bounds of `φ` to order four, uniformly in `L`. -/
import RigidityAllD.BAux

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology Metric
open scoped BigOperators Topology ContDiff

namespace RigidityAllD

variable {d : ℕ}

lemma wellAt_deriv_bound (_hd : 1 ≤ d) {ε : ℝ} (hw : ContDiff ℝ ∞ (well (d := d) ε)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℕ, 0 < T → ∀ x : Rd d, ∀ j : ℕ, j ≤ 4 →
      ‖iteratedFDeriv ℝ j (wellAt ε T) x‖ ≤ M * (T : ℝ) ^ (1 / 8 : ℝ) * ((T : ℝ)⁻¹) ^ j := by
  have hsupp : HasCompactSupport (well (d := d) ε) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Rd d) (1 / 8)) (fun y hy => ?_)
    rw [mem_closedBall_zero_iff, not_le] at hy
    exact well_eq_zero ε hy.le
  have hbd : ∀ j : ℕ, ∃ C, ∀ y : Rd d, ‖iteratedFDeriv ℝ j (well ε) y‖ ≤ C := fun j =>
    (hsupp.iteratedFDeriv j).exists_bound_of_continuous
      (hw.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose C hC using hbd
  have hC0 : ∀ j, 0 ≤ C j := fun j => (norm_nonneg _).trans (hC j 0)
  refine ⟨∑ j ∈ Finset.range 5, C j, Finset.sum_nonneg (fun j _ => hC0 j), fun T hT x j hj => ?_⟩
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  set ι : Rd d →L[ℝ] Rd d := (T : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (Rd d) with hι
  have hιn : ‖ι‖ ≤ (T : ℝ)⁻¹ := by
    rw [hι, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hT0.le)]
    exact mul_le_of_le_one_right (inv_nonneg.2 hT0.le) ContinuousLinearMap.norm_id_le
  have e : wellAt (d := d) ε T =
      ((T : ℝ) ^ (1 / 8 : ℝ)) • fun z => well ε (-basis d 0 + ι z) := by
    funext z
    have h1 : (T : ℝ)⁻¹ • (z - (T : ℝ) • basis d 0) = -basis d 0 + ι z := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hT0.ne', one_smul, hι]
      simp only [smul_apply, ContinuousLinearMap.id_apply]
      abel
    simp only [wellAt, Pi.smul_apply, smul_eq_mul, h1]
  have hat : ContDiffAt ℝ j (fun z => well ε (-basis d 0 + ι z)) x :=
    ((hw.of_le (by exact_mod_cast le_top)).comp (contDiff_const.add ι.contDiff)).contDiffAt
  rw [e, iteratedFDeriv_const_smul_apply hat, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hT0.le _)]
  have h2 := norm_iteratedFDeriv_comp_affine isOpen_univ hw.contDiffOn ι (-basis d 0)
    (x := x) (Set.mem_univ _) j
  have h3 : C j ≤ ∑ i ∈ Finset.range 5, C i :=
    Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_range.2 (by omega))
  have h4 : ‖iteratedFDeriv ℝ j (fun z => well ε (-basis d 0 + ι z)) x‖ ≤
      (∑ i ∈ Finset.range 5, C i) * ((T : ℝ)⁻¹) ^ j :=
    h2.trans (mul_le_mul ((hC j _).trans h3) (pow_le_pow_left₀ (norm_nonneg _) hιn j)
      (pow_nonneg (norm_nonneg _) _) (Finset.sum_nonneg (fun i _ => hC0 i)))
  calc (T : ℝ) ^ (1 / 8 : ℝ) * ‖iteratedFDeriv ℝ j (fun z => well ε (-basis d 0 + ι z)) x‖
      ≤ (T : ℝ) ^ (1 / 8 : ℝ) * ((∑ i ∈ Finset.range 5, C i) * ((T : ℝ)⁻¹) ^ j) :=
        mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hT0.le _)
    _ = _ := by ring

/-- On the support of a well the scale `T` and the radius are comparable. -/
lemma scale_le_radius {T r : ℝ} {j : ℕ} (hT : 0 < T) (h1 : 3 / 4 * T ≤ r) (h2 : r ≤ 3 / 2 * T)
    (hj : j ≤ 4) : T ^ (1 / 8 : ℝ) * (T⁻¹) ^ j ≤ 6 * r ^ ((1 / 8 : ℝ) - j) := by
  have hr : 0 < r := lt_of_lt_of_le (by positivity) h1
  have e : T ^ (1 / 8 : ℝ) * (T⁻¹) ^ j = T ^ ((1 / 8 : ℝ) - j) := by
    rw [Real.rpow_sub hT, Real.rpow_natCast, inv_pow, ← div_eq_mul_inv]
  rw [e]
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simp only [Nat.cast_zero, sub_zero]
    have h3 : T ^ (1 / 8 : ℝ) ≤ (4 / 3 * r) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow hT.le (by linarith) (by norm_num)
    have h4 : (4 / 3 : ℝ) ^ (1 / 8 : ℝ) ≤ (4 / 3 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at h4
    rw [Real.mul_rpow (by norm_num) hr.le] at h3
    have := Real.rpow_nonneg hr.le (1 / 8 : ℝ)
    nlinarith
  · have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hj4' : (j : ℝ) ≤ 4 := by exact_mod_cast hj
    have hexp : (1 / 8 : ℝ) - j ≤ 0 := by linarith
    have h3 : T ^ ((1 / 8 : ℝ) - j) ≤ (2 / 3 * r) ^ ((1 / 8 : ℝ) - j) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hexp
    have h4 : (2 / 3 : ℝ) ^ ((1 / 8 : ℝ) - j) ≤ 6 := by
      have h5 : (2 / 3 : ℝ) ^ ((1 / 8 : ℝ) - j) ≤ (2 / 3 : ℝ) ^ (-4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      have h6 : (2 / 3 : ℝ) ^ (-4 : ℝ) = 81 / 16 := by
        rw [Real.rpow_neg (by norm_num)]
        norm_num
      rw [h6] at h5
      linarith
    rw [Real.mul_rpow (by norm_num) hr.le] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hr.le _))

theorem pPhiBounds_of : PWell → PRadius → PPhiLocal → PPhiBounds := by
  intro hW hR hL d hd P hε hε'
  obtain ⟨CR, hCR, hrad⟩ := hR d
  have hw : ContDiff ℝ ∞ (well (d := d) P.ε) := (hW d P.ε hε hε').1
  obtain ⟨M, hM, hwb⟩ := wellAt_deriv_bound hd hw
  refine ⟨CR + |P.μ| * M * 6, by positivity, fun L hLd => ?_⟩
  have hL1 := isDyadic_one_le hLd
  refine ⟨contDiff_phi_of hW hR hL hd P hε hε' hLd, fun x j hj => ?_⟩
  have hr0 : 0 < radius L x := radius_pos hL1 x
  have hrp := Real.rpow_nonneg hr0.le ((1 / 8 : ℝ) - j)
  have h1 := (hrad L hL1).2.1 x j hj
  have hextra : 0 ≤ |P.μ| * M * 6 * radius L x ^ ((1 / 8 : ℝ) - j) := by positivity
  rcases hL d hd P L hLd x with h | ⟨T, _, _, h3, h4, h⟩
  · have he : phi (d := d) P L =ᶠ[𝓝 x] radPow L := h
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he j).eq_of_nhds, add_mul]
    linarith
  · have hT : 0 < T := by
      have : (0 : ℝ) < T := by linarith
      exact_mod_cast this
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
    have hwa : ContDiff ℝ ∞ (wellAt (d := d) P.ε T) := by
      unfold wellAt
      exact contDiff_const.mul (hw.comp ((contDiff_id.sub contDiff_const).const_smul _))
    have ha : ContDiffAt ℝ j (radPow (d := d) L) x :=
      ((hrad L hL1).1.of_le (by exact_mod_cast le_top)).contDiffAt
    have hb : ContDiffAt ℝ j (wellAt (d := d) P.ε T) x :=
      (hwa.of_le (by exact_mod_cast le_top)).contDiffAt
    have e : (fun y => radPow L y + P.μ * wellAt P.ε T y) =
        radPow (d := d) L + P.μ • wellAt P.ε T := rfl
    have hb' : ContDiffAt ℝ j (P.μ • wellAt (d := d) P.ε T) x := hb.const_smul P.μ
    have he : phi (d := d) P L =ᶠ[𝓝 x] fun y => radPow L y + P.μ * wellAt P.ε T y := h
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he j).eq_of_nhds, e, iteratedFDeriv_add_apply ha hb',
      iteratedFDeriv_const_smul_apply hb]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, add_mul]
    refine add_le_add h1 ?_
    have h5 := hwb T hT x j hj
    have h6 := scale_le_radius hT0 h3 h4 hj
    calc |P.μ| * ‖iteratedFDeriv ℝ j (wellAt P.ε T) x‖
        ≤ |P.μ| * (M * (T : ℝ) ^ (1 / 8 : ℝ) * ((T : ℝ)⁻¹) ^ j) :=
          mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
      _ = |P.μ| * M * ((T : ℝ) ^ (1 / 8 : ℝ) * ((T : ℝ)⁻¹) ^ j) := by ring
      _ ≤ |P.μ| * M * (6 * radius L x ^ ((1 / 8 : ℝ) - j)) :=
          mul_le_mul_of_nonneg_left h6 (mul_nonneg (abs_nonneg _) hM)
      _ = |P.μ| * M * 6 * radius L x ^ ((1 / 8 : ℝ) - j) := by ring

end RigidityAllD

#print axioms RigidityAllD.pPhiBounds_of
