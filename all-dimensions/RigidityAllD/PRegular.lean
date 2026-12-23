/- The size and the Lipschitz bound of the weight on the outer annulus. -/
import RigidityAllD.StatementsB

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ContDiff

namespace RigidityAllD

variable {d : ℕ}

private lemma radius_nonneg' (L : ℕ) (x : Rd d) : 0 ≤ radius L x := Real.sqrt_nonneg _

private lemma radius_le_add (L : ℕ) (x z : Rd d) : radius L x ≤ radius L z + ‖x - z‖ := by
  unfold radius
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 : Real.sqrt ((L : ℝ) ^ 2 + ‖z‖ ^ 2) ^ 2 = (L : ℝ) ^ 2 + ‖z‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have h2 : ‖z‖ ≤ Real.sqrt ((L : ℝ) ^ 2 + ‖z‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have h3 : ‖x‖ ≤ ‖z‖ + ‖x - z‖ := by
    have := norm_le_norm_add_norm_sub' x z
    linarith
  have h4 : ‖x‖ ^ 2 ≤ (‖z‖ + ‖x - z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) h3 2
  nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (x - z))]

theorem regular : PRegular := by
  intro d _ P _ hF
  obtain ⟨C, c, hC, -, hF⟩ := hF
  refine ⟨2048 * C, 1, by positivity, fun L hL _ => ?_⟩
  have hPhi : ∀ x : Rd d, Phi P L x = max (phiShift P L 0 x) (phiShift P L 1 x) := fun _ => rfl
  have hsm : ∀ i < 2, ContDiff ℝ ∞ (phiShift (d := d) P L i) := fun i hi => (hF L hL i hi).1
  refine ⟨?_, fun R _ hLR => ?_⟩
  · exact ((hsm 0 (by norm_num)).continuous.max (hsm 1 (by norm_num)).continuous).congr
      fun x => (hPhi x).symm
  have hL1 : 1 ≤ L := by
    obtain ⟨k, rfl⟩ := hL
    exact Nat.one_le_two_pow
  have hR : (0 : ℝ) < R := by exact_mod_cast (hL1.trans hLR)
  have htau : 0 < tau R := Real.rpow_pos_of_pos hR _
  have hA : ∀ x ∈ annulus d L R 4, (R : ℝ) / 16 ≤ radius L x ∧ radius L x ≤ 32 * R := by
    intro x hx
    obtain ⟨h1, h2⟩ := hx
    norm_num at h1 h2
    exact ⟨h1, h2⟩
  have hsize : ∀ i < 2, ∀ x ∈ annulus d L R 4, |phiShift P L i x| ≤ 32 * C * tau R := by
    intro i hi x hx
    have h := (hF L hL i hi).2.1 x 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    norm_num only [Nat.cast_zero, sub_zero] at h
    have h32 : radius L x ^ (1 / 8 : ℝ) ≤ 32 * tau R := by
      calc radius L x ^ (1 / 8 : ℝ) ≤ (32 * (R : ℝ)) ^ (1 / 8 : ℝ) :=
            Real.rpow_le_rpow (radius_nonneg' L x) (hA x hx).2 (by norm_num)
        _ = (32 : ℝ) ^ (1 / 8 : ℝ) * tau R := Real.mul_rpow (by norm_num) hR.le
        _ ≤ 32 * tau R := by
            refine mul_le_mul_of_nonneg_right ?_ htau.le
            calc (32 : ℝ) ^ (1 / 8 : ℝ) ≤ (32 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 32 := Real.rpow_one _
    calc |phiShift P L i x| ≤ C * radius L x ^ (1 / 8 : ℝ) := h
      _ ≤ C * (32 * tau R) := mul_le_mul_of_nonneg_left h32 hC.le
      _ = 32 * C * tau R := by ring
  have hdiv : ∀ x y : Rd d, 2048 * C * ‖x - y‖ / scale R = 2048 * C * ‖x - y‖ * tau R / R := by
    intro x y
    unfold scale
    rw [div_div_eq_mul_div]
  have hlip : ∀ i < 2, ∀ x ∈ annulus d L R 4, ∀ y ∈ annulus d L R 4,
      |phiShift P L i x - phiShift P L i y| ≤ 2048 * C * ‖x - y‖ / scale R := by
    intro i hi x hx y hy
    rw [hdiv]
    have h0 : 0 ≤ C * ‖x - y‖ * tau R / R := by positivity
    by_cases hnear : ‖x - y‖ < (R : ℝ) / 32
    · have hseg : ∀ z ∈ segment ℝ x y, (R : ℝ) / 32 ≤ radius L z := by
        intro z hz
        have h1 : ‖x - z‖ ≤ ‖x - y‖ := by
          rw [norm_sub_rev x z, norm_sub_rev x y]
          exact norm_sub_le_of_mem_segment hz
        have h2 := radius_le_add L x z
        have h3 := (hA x hx).1
        linarith
      have hder : ∀ z ∈ segment ℝ x y,
          ‖fderiv ℝ (phiShift P L i) z‖ ≤ 32 * C * (tau R / R) := by
        intro z hz
        have h := (hF L hL i hi).2.1 z 1 (by norm_num)
        rw [norm_iteratedFDeriv_one] at h
        have hz' := hseg z hz
        have h32 : radius L z ^ ((1 / 8 : ℝ) - (1 : ℕ)) ≤ 32 * (tau R / R) := by
          have e : (1 / 8 : ℝ) - (1 : ℕ) = -(7 / 8) := by norm_num
          rw [e]
          calc radius L z ^ (-(7 / 8) : ℝ) ≤ ((R : ℝ) / 32) ^ (-(7 / 8) : ℝ) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hz' (by norm_num)
            _ = (R : ℝ) ^ (-(7 / 8) : ℝ) * (32 : ℝ) ^ (7 / 8 : ℝ) := by
                rw [Real.div_rpow hR.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 32),
                  div_inv_eq_mul]
            _ ≤ (R : ℝ) ^ (-(7 / 8) : ℝ) * 32 := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hR.le _)
                calc (32 : ℝ) ^ (7 / 8 : ℝ) ≤ (32 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = 32 := Real.rpow_one _
            _ = 32 * (tau R / R) := by
                have : (R : ℝ) ^ (-(7 / 8) : ℝ) = tau R / R := by
                  unfold tau
                  rw [← Real.rpow_sub_one hR.ne']
                  norm_num
                rw [this, mul_comm]
        calc ‖fderiv ℝ (phiShift P L i) z‖ ≤ C * radius L z ^ ((1 / 8 : ℝ) - (1 : ℕ)) := h
          _ ≤ C * (32 * (tau R / R)) := mul_le_mul_of_nonneg_left h32 hC.le
          _ = 32 * C * (tau R / R) := by ring
      have hmv := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
        (f := phiShift P L i) (𝕜 := ℝ)
        (fun z _ => ((hsm i hi).differentiable (by norm_num)).differentiableAt) hder
        (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)
      rw [Real.norm_eq_abs] at hmv
      refine hmv.trans ?_
      have e1 : 32 * C * (tau R / R) * ‖x - y‖ = 32 * (C * ‖x - y‖ * tau R / R) := by ring
      have e2 : 2048 * C * ‖x - y‖ * tau R / R = 2048 * (C * ‖x - y‖ * tau R / R) := by ring
      rw [e1, e2]
      linarith
    · have hfar : (R : ℝ) / 32 ≤ ‖x - y‖ := not_lt.1 hnear
      have h1 : |phiShift P L i x - phiShift P L i y| ≤ 64 * C * tau R := by
        have := abs_sub (phiShift P L i x) (phiShift P L i y)
        have h2 := hsize i hi x hx
        have h3 := hsize i hi y hy
        linarith
      refine h1.trans ?_
      rw [le_div_iff₀ hR]
      have h4 : (R : ℝ) ≤ 32 * ‖x - y‖ := by linarith
      have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 64 * C * tau R by positivity)
      calc 64 * C * tau R * R ≤ 64 * C * tau R * (32 * ‖x - y‖) := this
        _ = 2048 * C * ‖x - y‖ * tau R := by ring
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · rw [hPhi]
    have h0 := hsize 0 (by norm_num) x hx
    have h1 := hsize 1 (by norm_num) x hx
    have hle : 32 * C * tau R ≤ 2048 * C * tau R := by
      have : 0 ≤ C * tau R := by positivity
      linarith
    refine le_trans ?_ hle
    rcases max_choice (phiShift P L 0 x) (phiShift P L 1 x) with h | h <;> rw [h]
    · exact h0
    · exact h1
  · rw [hPhi, hPhi]
    exact (abs_max_sub_max_le_max _ _ _ _).trans
      (max_le (hlip 0 (by norm_num) x hx y hy) (hlip 1 (by norm_num) x hx y hy))

end RigidityAllD

#print axioms RigidityAllD.regular
