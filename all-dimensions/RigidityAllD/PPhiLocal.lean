/- The wells are disjoint: near each point `φ` has at most one of them. -/
import RigidityAllD.BAux

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology Metric
open scoped BigOperators Topology ContDiff

namespace RigidityAllD

theorem pPhiLocal_of : PWell → PPhiLocal := by
  intro _ d hd P L hL x
  have hL1 : 1 ≤ L := isDyadic_one_le hL
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  set T : ℕ → ℕ := fun k => 16 * L * 2 ^ k with hT
  have hT0 : ∀ k, 0 < T k := fun k => by
    simp only [hT]
    positivity
  have hT16 : ∀ k, (16 : ℝ) * L ≤ (T k : ℝ) := fun k => by
    have : 16 * L ≤ T k := Nat.le_mul_of_pos_right _ (by positivity)
    exact_mod_cast this
  have hmono : ∀ j k : ℕ, j < k → 2 * (T j : ℝ) ≤ (T k : ℝ) := by
    intro j k hjk
    have h1 : 2 * T j ≤ T k := by
      have h2 : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hjk
      have h3 : 2 * T j = 16 * L * 2 ^ (j + 1) := by
        simp only [hT, pow_succ]
        ring
      rw [h3]
      exact Nat.mul_le_mul le_rfl h2
    exact_mod_cast h1
  by_cases h : ∃ k, 13 / 16 * (T k : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 19 / 16 * (T k : ℝ)
  · obtain ⟨k, h1, h2⟩ := h
    have hTk : (0 : ℝ) < T k := by exact_mod_cast hT0 k
    refine Or.inr ⟨T k, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨m, hm⟩ := hL
      refine ⟨4 + m + k, ?_⟩
      simp only [hT, hm, pow_add]
      norm_num
    · exact Nat.le_mul_of_pos_right _ (by positivity)
    · linarith [weight_norm_le_radius L x]
    · have h3 : radius L x ^ 2 ≤ (3 / 2 * (T k : ℝ)) ^ 2 := by
        rw [radius_sq]
        have h4 : (L : ℝ) ≤ (T k : ℝ) / 16 := by linarith [hT16 k]
        have h5 : (L : ℝ) ^ 2 ≤ ((T k : ℝ) / 16) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
        have h6 : ‖x‖ ^ 2 ≤ (19 / 16 * (T k : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        nlinarith [sq_nonneg (T k : ℝ)]
      exact (sq_le_sq₀ (radius_nonneg' L x) (by positivity)).1 h3
    · have hnear : ∀ᶠ y : Rd d in 𝓝 x, y ∈ ball x ((T k : ℝ) / 32) :=
        ball_mem_nhds x (by positivity)
      filter_upwards [hnear] with y hy
      rw [mem_ball, dist_eq_norm] at hy
      have hy1 := norm_sub_norm_le x y
      have hy2 := norm_sub_norm_le y x
      rw [norm_sub_rev] at hy1
      rw [phi_eq]
      congr 2
      refine tsum_eq_single k (fun j hj => ?_)
      by_contra hne
      have hs := wellAt_support hd P.ε (hT0 j) hne
      rcases lt_or_gt_of_ne hj with hjk | hjk
      · have := hmono j k hjk
        linarith [hs.2]
      · have := hmono k j hjk
        linarith [hs.1]
  · refine Or.inl ?_
    have hnear : ∀ᶠ y : Rd d in 𝓝 x, y ∈ ball x 1 := ball_mem_nhds x one_pos
    filter_upwards [hnear] with y hy
    rw [mem_ball, dist_eq_norm] at hy
    have hz : ∀ k, wellAt P.ε (T k) y = 0 := by
      intro k
      by_contra hne
      have hs := wellAt_support hd P.ε (hT0 k) hne
      have hy1 := norm_sub_norm_le x y
      have hy2 := norm_sub_norm_le y x
      rw [norm_sub_rev] at hy1
      have h16 : (16 : ℝ) ≤ (T k : ℝ) := by linarith [hT16 k]
      exact h ⟨k, by linarith [hs.1], by linarith [hs.2]⟩
    rw [phi_eq]
    have : (∑' k : ℕ, wellAt P.ε (16 * L * 2 ^ k) y) = 0 := by
      rw [← tsum_zero (α := ℝ) (β := ℕ)]
      exact tsum_congr hz
    rw [this, mul_zero, add_zero]

end RigidityAllD

#print axioms RigidityAllD.pPhiLocal_of
