/- The power `r^{1/8}` of the radius: smoothness, derivative bounds, trace on two-planes. -/
import RigidityAllD.BAux

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology
open scoped BigOperators Topology ContDiff

namespace RigidityAllD

variable {d : ℕ}

lemma D2_radPow {L : ℕ} (hL : 1 ≤ L) (x u : Rd d) (hu : ‖u‖ = 1) :
    D2 (radPow L) x u u =
      (1 / 16 : ℝ) * (1 / 16 - 1) * ((L : ℝ) ^ 2 + ‖x‖ ^ 2) ^ (1 / 16 - 1 - 1 : ℝ)
          * (2 * inner ℝ x u) ^ 2
        + (1 / 16 : ℝ) * ((L : ℝ) ^ 2 + ‖x‖ ^ 2) ^ (1 / 16 - 1 : ℝ) * 2 := by
  set S : ℝ := (L : ℝ) ^ 2 + ‖x‖ ^ 2 with hS
  set a : ℝ := inner ℝ x u with ha
  set q : ℝ → ℝ := fun t => S + 2 * t * a + t ^ 2 with hq
  have hqe : ∀ t : ℝ, (L : ℝ) ^ 2 + ‖x + t • u‖ ^ 2 = q t := by
    intro t
    rw [norm_add_smul_sq_line, hu]
    simp only [hq, hS, ha]
    ring
  have hqpos : ∀ t, 0 < q t := fun t => hqe t ▸ sq_add_pos hL _
  have hq' : ∀ t, HasDerivAt q (2 * a + 2 * t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => S + 2 * t * a + t ^ 2)
        (0 + 2 * 1 * a + 2 * t ^ 1 * 1) t :=
      ((hasDerivAt_const t S).add (((hasDerivAt_id t).const_mul 2).mul_const a)).add
        ((hasDerivAt_id t).pow 2)
    exact h1.congr_deriv (by ring)
  have hf : (fun t : ℝ => radPow L (x + t • u)) = fun t => q t ^ (1 / 16 : ℝ) := by
    funext t
    rw [radPow, radius_rpow, hqe]
    norm_num
  have hcd : ContDiff ℝ 2 (radPow (d := d) L) :=
    (contDiff_radius_rpow hL _).of_le two_le_smooth
  refine D2_of_line hcd x u (g := fun t => (2 * a + 2 * t) * (1 / 16) * q t ^ (1 / 16 - 1 : ℝ))
    (fun t => ?_) ?_
  · rw [hf]
    exact (hq' t).rpow_const (Or.inl (hqpos t).ne')
  · have h1 : HasDerivAt (fun t : ℝ => (2 * a + 2 * t) * (1 / 16)) (2 * (1 / 16)) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * a)).mul_const (1 / 16 : ℝ)
      simpa using this
    have h2 := (hq' 0).rpow_const (p := (1 / 16 - 1 : ℝ)) (Or.inl (hqpos 0).ne')
    have h3 := h1.mul h2
    have h0 : q 0 = S := by simp [hq]
    refine h3.congr_deriv ?_
    rw [h0]
    ring

theorem pRadius : PRadius := by
  intro d
  obtain ⟨C, hC, hbd⟩ := radius_rpow_bound d (1 / 8)
  refine ⟨C, hC, fun L hL => ⟨contDiff_radius_rpow hL _, fun x j hj => hbd L hL x j hj,
    fun x u v huv => ?_⟩⟩
  rw [D2_radPow hL x u huv.1, D2_radPow hL x v huv.2.1, radius_rpow]
  have hb := bessel_two (x := x) huv
  set S : ℝ := (L : ℝ) ^ 2 + ‖x‖ ^ 2 with hS
  have hS0 : 0 < S := sq_add_pos hL x
  have hxS : ‖x‖ ^ 2 ≤ S := by rw [hS]; nlinarith [sq_nonneg (L : ℝ)]
  have e1 : S ^ (((1 : ℝ) / 8 - 2) / 2) = S ^ (1 / 16 - 1 - 1 : ℝ) * S := by
    rw [← Real.rpow_add_one hS0.ne']
    norm_num
  have e2 : S ^ (1 / 16 - 1 : ℝ) = S ^ (1 / 16 - 1 - 1 : ℝ) * S := by
    rw [← Real.rpow_add_one hS0.ne']
    norm_num
  rw [e1, e2]
  have hP : 0 ≤ S ^ (1 / 16 - 1 - 1 : ℝ) := Real.rpow_nonneg hS0.le _
  nlinarith [mul_le_mul_of_nonneg_left (hb.trans hxS) hP]

end RigidityAllD

#print axioms RigidityAllD.pRadius
