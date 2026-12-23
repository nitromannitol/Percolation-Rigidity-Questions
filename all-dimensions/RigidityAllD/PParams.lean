/- The choice of `μ` and then `ε`: trace of the Hessian of `φ` on two-planes, strict increase in
`|x_⊥|`, and the transverse bound for the derivative. -/
import RigidityAllD.PWell

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology Metric
open scoped BigOperators Topology ContDiff

namespace RigidityAllD

variable {d : ℕ}

lemma D2_wellAt {ε : ℝ} (hw : ContDiff ℝ ∞ (well (d := d) ε)) (T : ℕ) (x u : Rd d) :
    D2 (wellAt ε T) x u u = (T : ℝ) ^ (1 / 8 : ℝ) * (((T : ℝ)⁻¹) ^ 2 *
      D2 (well ε) ((T : ℝ)⁻¹ • (x - (T : ℝ) • basis d 0)) u u) := by
  set y : Rd d := (T : ℝ)⁻¹ • (x - (T : ℝ) • basis d 0) with hy
  set w : Rd d := (T : ℝ)⁻¹ • u with hwdef
  set c : ℝ := (T : ℝ) ^ (1 / 8 : ℝ) with hc
  have hw2 : ContDiff ℝ 2 (well (d := d) ε) := hw.of_le two_le_smooth
  have hcd : ContDiff ℝ 2 (wellAt (d := d) ε T) := by
    unfold wellAt
    exact contDiff_const.mul (hw2.comp ((contDiff_id.sub contDiff_const).const_smul _))
  have hline : ∀ t : ℝ, wellAt ε T (x + t • u) = c * well ε (y + t • w) := by
    intro t
    have h1 : (T : ℝ)⁻¹ • (x + t • u - (T : ℝ) • basis d 0) = y + t • w := by
      rw [hy, hwdef, smul_comm t, ← smul_add]
      congr 1
      abel
    rw [wellAt, h1]
  have hdw : Differentiable ℝ (well (d := d) ε) := hw2.differentiable (by norm_num)
  have hdd : Differentiable ℝ (fderiv ℝ (well (d := d) ε)) :=
    (hw2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h2 : HasDerivAt (fun t : ℝ => c * fderiv ℝ (well ε) (y + t • w) w)
      (c * D2 (well ε) y w w) 0 := by
    have h4 := (hdd (y + (0 : ℝ) • w)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (line_hasDerivAt y w 0)
    have h5 := (h4.clm_apply (hasDerivAt_const (0 : ℝ) w)).const_mul c
    rw [D2_eq_fderiv]
    simpa using h5
  have h6 := D2_of_line hcd x u (g := fun t => c * fderiv ℝ (well ε) (y + t • w) w) (fun t => by
    have e : (fun t : ℝ => wellAt ε T (x + t • u)) = fun t => c * well ε (y + t • w) :=
      funext hline
    rw [e]
    exact ((hdw _).hasFDerivAt.comp_hasDerivAt t (line_hasDerivAt y w t)).const_mul c) h2
  rw [h6, D2_eq_fderiv, D2_eq_fderiv, hwdef]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- The sum of the wells is nondecreasing in `|x_⊥|` at fixed first coordinate. -/
lemma tsum_wellAt_mono (hW : PWell) (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 32)
    {L : ℕ} (hL : 1 ≤ L) {x y : Rd d}
    (h1 : (inner ℝ (basis d 0) x : ℝ) = inner ℝ (basis d 0) y) (h2 : ‖perp x‖ ≤ ‖perp y‖) :
    (∑' k : ℕ, wellAt ε (16 * L * 2 ^ k) x) ≤ ∑' k : ℕ, wellAt ε (16 * L * 2 ^ k) y := by
  refine Summable.tsum_le_tsum (fun k => ?_) (summable_wellAt hd ε hL x)
    (summable_wellAt hd ε hL y)
  unfold wellAt
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine (hW d ε hε hε').2.2.2.1 _ _ ?_
  rw [norm_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_sub_basis_le hd h1 h2 _) (norm_nonneg _)

lemma deriv_nonneg_of_ge {h : ℝ → ℝ} {c : ℝ} (hd : HasDerivAt h c 0)
    (hm : ∀ t, 0 < t → h 0 ≤ h t) : 0 ≤ c := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {0}ᶜ) (fun t ht => ne_of_gt ht))
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) < t := ht
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 (hm t ht')) (by linarith)

theorem pParams_of : PWell → PWellHess → PRadius → PPhiLocal → PParams := by
  intro hW hWH hR hL d hd
  have hd1 : 1 ≤ d := by omega
  obtain ⟨CW, hCW, hwh⟩ := hWH d
  set μ : ℝ := min 1 (1 / (600 * CW)) with hμ
  have hμ0 : 0 < μ := lt_min one_pos (by positivity)
  have hμ1 : μ ≤ 1 := min_le_left _ _
  have hμC : μ * CW ≤ 1 / 600 := by
    have h1 : μ ≤ 1 / (600 * CW) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hCW.le
    have h3 : 1 / (600 * CW) * CW = 1 / 600 := by
      field_simp
    linarith
  set ε : ℝ := min (Real.exp (-6 / μ)) (1 / 64) with hε
  have hε0 : 0 < ε := lt_min (Real.exp_pos _) (by norm_num)
  have hε' : ε < 1 / 32 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hlog : μ * Real.log (Real.sqrt 2 * ε) < -5 := by
    have hs2 : 0 < Real.sqrt 2 := by positivity
    have h1 : Real.log ε ≤ -6 / μ := by
      have := Real.log_le_log hε0 (min_le_left (Real.exp (-6 / μ)) (1 / 64))
      rwa [Real.log_exp] at this
    have h2 : Real.log (Real.sqrt 2) < 1 := by
      have h3 : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' two_pos]
        norm_num
      have := Real.log_le_sub_one_of_pos hs2
      linarith
    have h4 : 0 ≤ Real.log (Real.sqrt 2) :=
      Real.log_nonneg (by
        rw [Real.one_le_sqrt]
        norm_num)
    rw [Real.log_mul hs2.ne' hε0.ne', mul_add]
    have h5 : μ * Real.log ε ≤ -6 := by
      have := mul_le_mul_of_nonneg_left h1 hμ0.le
      rwa [mul_div_cancel₀ _ hμ0.ne'] at this
    have h6 : μ * Real.log (Real.sqrt 2) < 1 := by
      have := mul_le_mul_of_nonneg_right hμ1 h4
      linarith
    linarith
  refine ⟨μ, ε, hμ0, hε0, hε', hlog, fun δ L hLd => ?_⟩
  set P : WeightParams := ⟨μ, ε, δ⟩ with hP
  have hL1 := isDyadic_one_le hLd
  have hw : ContDiff ℝ ∞ (well (d := d) ε) := (hW d ε hε0 hε').1
  obtain ⟨_, _, hrad⟩ := hR d
  have hrcd : ContDiff ℝ ∞ (radPow (d := d) L) := (hrad L hL1).1
  have hphi : ContDiff ℝ ∞ (phi (d := d) P L) := contDiff_phi_of hW hR hL hd1 P hε0 hε' hLd
  refine ⟨fun x u v huv => ?_, fun x y h1 h2 => ?_, fun x => ?_⟩
  · have hr0 : 0 < radius L x := radius_pos hL1 x
    set ρ : ℝ := radius L x ^ ((1 / 8 : ℝ) - 2) with hρ
    have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hr0.le _
    have htr : (1 / 64 : ℝ) * ρ ≤ D2 (radPow L) x u u + D2 (radPow L) x v v :=
      (hrad L hL1).2.2 x u v huv
    rcases hL d hd1 P L hLd x with h | ⟨T, _, _, h3, h4, h⟩
    · have hD : ∀ w : Rd d, D2 (phi P L) x w w = D2 (radPow L) x w w := by
        intro w
        unfold D2
        have he : phi (d := d) P L =ᶠ[𝓝 x] radPow L := h
        rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he 2).eq_of_nhds]
      rw [hD, hD]
      linarith
    · have hT0 : (0 : ℝ) < T := by linarith
      have hwa : ContDiff ℝ ∞ (wellAt (d := d) ε T) := by
        unfold wellAt
        exact contDiff_const.mul (hw.comp ((contDiff_id.sub contDiff_const).const_smul _))
      have ha : ContDiffAt ℝ 2 (radPow (d := d) L) x :=
        (hrcd.of_le two_le_smooth).contDiffAt
      have hb : ContDiffAt ℝ 2 (wellAt (d := d) ε T) x :=
        (hwa.of_le two_le_smooth).contDiffAt
      have hb' : ContDiffAt ℝ 2 (μ • wellAt (d := d) ε T) x := hb.const_smul μ
      have e : (fun y => radPow L y + P.μ * wellAt P.ε T y) =
          radPow (d := d) L + μ • wellAt ε T := rfl
      have hD : ∀ w : Rd d, D2 (phi P L) x w w =
          D2 (radPow L) x w w + μ * D2 (wellAt ε T) x w w := by
        intro w
        unfold D2
        have he : phi (d := d) P L =ᶠ[𝓝 x] fun y => radPow L y + P.μ * wellAt P.ε T y := h
        rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he 2).eq_of_nhds, e, iteratedFDeriv_add_apply ha hb',
          iteratedFDeriv_const_smul_apply hb]
        simp
      rw [hD, hD, D2_wellAt hw T x u, D2_wellAt hw T x v]
      set y : Rd d := (T : ℝ)⁻¹ • (x - (T : ℝ) • basis d 0) with hy
      set τ : ℝ := (T : ℝ) ^ (1 / 8 : ℝ) * ((T : ℝ)⁻¹) ^ 2 with hτ
      have hτ0 : 0 ≤ τ := mul_nonneg (Real.rpow_nonneg hT0.le _) (sq_nonneg _)
      have hτρ : τ ≤ 9 / 4 * ρ := by
        have e1 : τ = (T : ℝ) ^ ((1 / 8 : ℝ) - 2) := by
          rw [hτ, Real.rpow_sub hT0, Real.rpow_two, inv_pow, ← div_eq_mul_inv]
        have h5 : (T : ℝ) ^ ((1 / 8 : ℝ) - 2) ≤ (2 / 3 * radius L x) ^ ((1 / 8 : ℝ) - 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
        have h6 : (2 / 3 : ℝ) ^ ((1 / 8 : ℝ) - 2) ≤ 9 / 4 := by
          have h7 : (2 / 3 : ℝ) ^ ((1 / 8 : ℝ) - 2) ≤ (2 / 3 : ℝ) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
          have h8 : (2 / 3 : ℝ) ^ (-2 : ℝ) = 9 / 4 := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_two]
            norm_num
          linarith
        rw [Real.mul_rpow (by norm_num) hr0.le] at h5
        rw [e1]
        exact h5.trans (mul_le_mul_of_nonneg_right h6 hρ0)
      have key : -(2 * CW) ≤ D2 (well ε) y u u + D2 (well ε) y v v ∨
          0 ≤ D2 (well ε) y u u + D2 (well ε) y v v := by
        rcases le_or_gt ‖y‖ (1 / 16) with hy1 | hy1
        · exact Or.inr ((hW d ε hε0 hε').2.2.2.2 y hy1 u v huv)
        · refine Or.inl ?_
          have hb1 : ∀ w : Rd d, ‖w‖ = 1 → |D2 (well ε) y w w| ≤ CW := by
            intro w hw1
            have h9 := (iteratedFDeriv ℝ 2 (well ε) y).le_opNorm ![w, w]
            rw [Fin.prod_univ_two] at h9
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hw1,
              mul_one, Real.norm_eq_abs] at h9
            exact h9.trans (hwh ε hε0 hε' y hy1.le)
          have h10 := neg_le_of_abs_le (hb1 u huv.1)
          have h11 := neg_le_of_abs_le (hb1 v huv.2.1)
          linarith
      have hlow : -(2 * CW) ≤ D2 (well ε) y u u + D2 (well ε) y v v := by
        rcases key with k | k
        · exact k
        · linarith
      have h12 := mul_le_mul_of_nonneg_left hlow (mul_nonneg hμ0.le hτ0)
      have h13 : μ * CW * τ ≤ 1 / 600 * (9 / 4 * ρ) :=
        mul_le_mul hμC hτρ hτ0 (by norm_num)
      have e2 : ∀ a b : ℝ, μ * ((T : ℝ) ^ (1 / 8 : ℝ) * (((T : ℝ)⁻¹) ^ 2 * a)) +
          μ * ((T : ℝ) ^ (1 / 8 : ℝ) * (((T : ℝ)⁻¹) ^ 2 * b)) = μ * τ * (a + b) := by
        intro a b
        rw [hτ]
        ring
      have h14 := e2 (D2 (well ε) y u u) (D2 (well ε) y v v)
      nlinarith
  · have hn : ‖x‖ < ‖y‖ := by
      refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [norm_sq_eq_perp hd1 x, norm_sq_eq_perp hd1 y, h1]
      exact add_lt_add_of_le_of_lt le_rfl (pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero)
    have hr : radPow L x < radPow L y := by
      unfold radPow
      rw [radius_rpow, radius_rpow]
      refine Real.rpow_lt_rpow (sq_add_pos hL1 x).le ?_ (by norm_num)
      exact add_lt_add_of_le_of_lt le_rfl (pow_lt_pow_left₀ hn (norm_nonneg _) two_ne_zero)
    have hs := tsum_wellAt_mono hW hd1 hε0 hε' hL1 h1 h2.le
    rw [phi_eq, phi_eq]
    exact add_lt_add_of_lt_of_le hr (mul_le_mul_of_nonneg_left hs hμ0.le)
  · set v : Rd d := perp x with hv
    set a : ℝ := inner ℝ x v with ha
    have hav : a = ‖v‖ ^ 2 := by
      have h1 : x = v + (inner ℝ (basis d 0) x : ℝ) • basis d 0 := by
        rw [hv]
        unfold perp
        abel
      have h2 : (inner ℝ (basis d 0) v : ℝ) = 0 := inner_basis_perp hd1 x
      rw [ha]
      conv_lhs => rw [h1]
      rw [inner_add_left, real_inner_smul_left, h2, mul_zero, add_zero,
        real_inner_self_eq_norm_sq]
    set S : ℝ := (L : ℝ) ^ 2 + ‖x‖ ^ 2 with hS
    have hS0 : 0 < S := sq_add_pos hL1 x
    set q : ℝ → ℝ := fun t => S + 2 * t * a + t ^ 2 * ‖v‖ ^ 2 with hq
    have hqe : ∀ t : ℝ, (L : ℝ) ^ 2 + ‖x + t • v‖ ^ 2 = q t := by
      intro t
      rw [norm_add_smul_sq_line]
      simp only [hq, hS, ha]
      ring
    have h0 : q 0 = S := by simp [hq]
    have hq' : HasDerivAt q (2 * a) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => S + 2 * t * a + t ^ 2 * ‖v‖ ^ 2)
          (0 + 2 * 1 * a + 2 * (0 : ℝ) ^ 1 * 1 * ‖v‖ ^ 2) 0 :=
        ((hasDerivAt_const (0 : ℝ) S).add (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const a)).add
          (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const _)
      exact h1.congr_deriv (by ring)
    have hrline : HasDerivAt (fun t : ℝ => radPow L (x + t • v))
        ((1 / 8 : ℝ) * radius L x ^ ((1 / 8 : ℝ) - 2) * ‖v‖ ^ 2) 0 := by
      have e : (fun t : ℝ => radPow L (x + t • v)) = fun t => q t ^ (1 / 16 : ℝ) := by
        funext t
        rw [radPow, radius_rpow, hqe]
        norm_num
      rw [e]
      have h1 := hq'.rpow_const (p := (1 / 16 : ℝ)) (Or.inl (h0 ▸ hS0.ne'))
      refine h1.congr_deriv ?_
      rw [h0, radius_rpow, ← hS, ← hav]
      have e2 : ((1 : ℝ) / 8 - 2) / 2 = 1 / 16 - 1 := by norm_num
      rw [e2]
      ring
    have hfull : HasDerivAt (fun t : ℝ => phi P L (x + t • v)) (fderiv ℝ (phi P L) x v) 0 := by
      have h1 := ((hphi.differentiable (by simp)) (x + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) (line_hasDerivAt x v 0)
      rw [zero_smul, add_zero] at h1
      exact h1
    have hdiff := hfull.sub hrline
    have hnn : 0 ≤ fderiv ℝ (phi P L) x v -
        (1 / 8 : ℝ) * radius L x ^ ((1 / 8 : ℝ) - 2) * ‖v‖ ^ 2 := by
      refine deriv_nonneg_of_ge hdiff (fun t ht => ?_)
      have hi : (inner ℝ (basis d 0) x : ℝ) = inner ℝ (basis d 0) (x + t • v) := by
        rw [inner_add_right, real_inner_smul_right, hv, inner_basis_perp hd1, mul_zero, add_zero]
      have hp : perp (x + t • v) = (1 + t) • v := by
        have h1 : perp (x + t • v) = v + t • v := by
          unfold perp
          rw [← hi, hv]
          unfold perp
          abel
        rw [h1, add_smul, one_smul]
      have hle : ‖perp x‖ ≤ ‖perp (x + t • v)‖ := by
        rw [hp, norm_smul, Real.norm_of_nonneg (by linarith), ← hv]
        exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
      have hs := tsum_wellAt_mono hW hd1 hε0 hε' hL1 hi hle
      have h2 := mul_le_mul_of_nonneg_left hs hμ0.le
      simp only [Pi.sub_apply, zero_smul, add_zero, phi_eq, add_sub_cancel_left]
      exact h2
    linarith

end RigidityAllD

#print axioms RigidityAllD.pParams_of
