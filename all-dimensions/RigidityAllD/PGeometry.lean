/- The three level facts of the weight: low near the origin, high on the sphere of radius `L`,
very negative in the core of each well. -/
import RigidityAllD.BAux

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology Metric
open scoped BigOperators Topology ContDiff

namespace RigidityAllD

variable {d : ℕ}

lemma radPow_le_of_sq_le {L : ℕ} (x : Rd d) {b : ℝ} (hb : 0 ≤ b) (h : radius L x ^ 2 ≤ b ^ 2) :
    radPow L x ≤ b ^ (1 / 8 : ℝ) := by
  unfold radPow
  exact Real.rpow_le_rpow (radius_nonneg' L x)
    ((sq_le_sq₀ (radius_nonneg' L x) hb).1 h) (by norm_num)

theorem pGeometry_of : PPhiLocal → PWell → PGeometry := by
  intro _ hW d hd P hP hlog L hLd hL4
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hμ, hε, hε', hδ, hδε⟩ := hP
  have hL1 : 1 ≤ L := by omega
  have hL4' : (4 : ℝ) ≤ L := by exact_mod_cast hL4
  have hL0 : (0 : ℝ) < L := by linarith
  have hδ320 : P.δ ≤ 1 / 320 := by linarith
  have he2 : ‖basis d 1‖ = 1 := norm_basis (by omega)
  have hnp : ∀ y : Rd d, well P.ε y ≤ 0 := (hW d P.ε hε hε').2.1
  have hT0 : ∀ k : ℕ, 0 < 16 * L * 2 ^ k := fun k => by positivity
  have hwnp : ∀ (k : ℕ) (y : Rd d), wellAt P.ε (16 * L * 2 ^ k) y ≤ 0 := fun k y => by
    unfold wellAt
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hnp _)
  have hphile : ∀ y : Rd d, phi P L y ≤ radPow L y := by
    intro y
    rw [phi_eq]
    have h1 : (∑' k : ℕ, wellAt P.ε (16 * L * 2 ^ k) y) ≤ 0 :=
      tsum_nonpos (fun k => hwnp k y)
    have h2 := mul_nonpos_of_nonneg_of_nonpos hμ.le h1
    linarith
  have hY : ∀ (i : ℕ), i < 2 → ∀ x : Rd d, ‖shifted P L i x - x‖ ≤ P.δ * radius L x := by
    intro i hi x
    have h1 : (i : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ hi
    have h2 : (i : ℝ) * P.δ ≤ P.δ := by
      have := mul_le_mul_of_nonneg_right h1 hδ.le
      rwa [one_mul] at this
    have h3 : 0 ≤ (i : ℝ) * P.δ * radius L x :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ.le) (radius_nonneg' L x)
    unfold shifted
    rw [add_sub_cancel_left, norm_smul, he2, mul_one, Real.norm_of_nonneg h3]
    exact mul_le_mul_of_nonneg_right h2 (radius_nonneg' L x)
  have hY0 : ∀ x : Rd d, shifted P L 0 x = x := fun x => by simp [shifted]
  refine ⟨fun x hx => ?_, fun x hx1 hx2 => ?_, fun T hTd hTL x hx => ?_⟩
  · -- near the origin
    have hr : radius L x ≤ 33 / 32 * (L : ℝ) := by
      refine (sq_le_sq₀ (radius_nonneg' L x) (by positivity)).1 ?_
      rw [radius_sq]
      have h1 : ‖x‖ ^ 2 ≤ ((L : ℝ) / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
      nlinarith
    have hb : ∀ i : ℕ, i < 2 → phi P L (shifted P L i x) ≤ bLow * (L : ℝ) ^ (1 / 8 : ℝ) := by
      intro i hi
      refine (hphile _).trans ?_
      have h1 : ‖shifted P L i x‖ ≤ 51 / 200 * (L : ℝ) := by
        have h2 := norm_le_norm_add_norm_sub' (shifted P L i x) x
        have h3 : P.δ * radius L x ≤ 1 / 320 * (33 / 32 * (L : ℝ)) :=
          mul_le_mul hδ320 hr (radius_nonneg' L x) (by norm_num)
        have h4 := hY i hi x
        linarith
      have h5 : radius L (shifted P L i x) ^ 2 ≤ (Real.sqrt (5 / 4) * (L : ℝ)) ^ 2 := by
        rw [radius_sq, mul_pow, Real.sq_sqrt (by norm_num)]
        have h6 : ‖shifted P L i x‖ ^ 2 ≤ (51 / 200 * (L : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith
      have h7 := radPow_le_of_sq_le _ (by positivity) h5
      refine h7.trans_eq ?_
      rw [Real.mul_rpow (Real.sqrt_nonneg _) hL0.le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by norm_num), bLow]
      norm_num
    exact max_le (hb 0 (by norm_num)) (hb 1 (by norm_num))
  · -- on the sphere of radius `L`
    have hz : (∑' k : ℕ, wellAt P.ε (16 * L * 2 ^ k) x) = 0 := by
      rw [← tsum_zero (α := ℝ) (β := ℕ)]
      refine tsum_congr (fun k => ?_)
      by_contra h
      have h1 := (wellAt_support hd1 P.ε (hT0 k) h).1
      have h2 : 16 * L ≤ 16 * L * 2 ^ k := Nat.le_mul_of_pos_right _ (by positivity)
      have h3 : (16 : ℝ) * L ≤ ((16 * L * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast h2
      linarith
    have h1 : bHigh * (L : ℝ) ^ (1 / 8 : ℝ) ≤ phi P L x := by
      rw [phi_eq, hz, mul_zero, add_zero, radPow]
      have h2 : Real.sqrt (25 / 16) * (L : ℝ) ≤ radius L x := by
        refine (sq_le_sq₀ (by positivity) (radius_nonneg' L x)).1 ?_
        rw [radius_sq, mul_pow, Real.sq_sqrt (by norm_num)]
        have h3 : 3 / 4 * (L : ℝ) ≤ ‖x‖ := by linarith
        have h4 : (3 / 4 * (L : ℝ)) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
        nlinarith
      refine le_of_eq_of_le ?_
        (Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 8))
      rw [Real.mul_rpow (Real.sqrt_nonneg _) hL0.le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by norm_num), bHigh]
      norm_num
    refine h1.trans ?_
    unfold Phi
    rw [hY0]
    exact le_max_left _ _
  · -- in the core of a well
    have hT16 : (16 : ℝ) * L ≤ T := by exact_mod_cast hTL
    have hTpos : (0 : ℝ) < T := by linarith
    obtain ⟨k, hk⟩ : ∃ k : ℕ, T = 16 * L * 2 ^ k := by
      obtain ⟨m, hm⟩ := hLd
      obtain ⟨n, hn⟩ := hTd
      have h1 : 2 ^ (4 + m) ≤ 2 ^ n := by
        have e : 2 ^ (4 + m) = 16 * L := by
          rw [pow_add, hm]
          norm_num
        rw [e, ← hn]
        exact hTL
      have h2 : 4 + m ≤ n := (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
      refine ⟨n - (4 + m), ?_⟩
      have e : n = 4 + m + (n - (4 + m)) := by omega
      rw [hn, hm]
      conv_lhs => rw [e]
      rw [pow_add, pow_add]
      norm_num
    have he1 : ‖(T : ℝ) • basis d 0‖ = T := by
      rw [norm_smul, norm_basis (show 0 < d by omega), Real.norm_of_nonneg hTpos.le, mul_one]
    have hεT : P.ε / 2 * (T : ℝ) ≤ 1 / 64 * T :=
      mul_le_mul_of_nonneg_right (by linarith) hTpos.le
    have hx1 : ‖x‖ ≤ 65 / 64 * (T : ℝ) := by
      have h1 := norm_le_norm_add_norm_sub' x ((T : ℝ) • basis d 0)
      linarith
    have hrx : radius L x ≤ 11 / 10 * (T : ℝ) := by
      refine (sq_le_sq₀ (radius_nonneg' L x) (by positivity)).1 ?_
      rw [radius_sq]
      have h1 : ‖x‖ ^ 2 ≤ (65 / 64 * (T : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx1 2
      have h2 : (L : ℝ) ≤ (T : ℝ) / 16 := by linarith
      have h3 : (L : ℝ) ^ 2 ≤ ((T : ℝ) / 16) ^ 2 := pow_le_pow_left₀ hL0.le h2 2
      nlinarith [sq_nonneg (T : ℝ)]
    have hb : ∀ i : ℕ, i < 2 → phi P L (shifted P L i x) ≤ -(T : ℝ) ^ (1 / 8 : ℝ) := by
      intro i hi
      set Y : Rd d := shifted P L i x with hYd
      have hYx : ‖Y - x‖ ≤ 11 / 100 * P.ε * T := by
        refine (hY i hi x).trans ?_
        have h1 : P.δ * radius L x ≤ P.ε / 10 * (11 / 10 * (T : ℝ)) :=
          mul_le_mul hδε.le hrx (radius_nonneg' L x) (by positivity)
        linarith
      have hYT : ‖Y - (T : ℝ) • basis d 0‖ ≤ P.ε * T := by
        have h1 := norm_sub_le_norm_sub_add_norm_sub Y x ((T : ℝ) • basis d 0)
        have h2 : 0 ≤ P.ε * (T : ℝ) := by positivity
        linarith
      have hεT1 : P.ε * (T : ℝ) ≤ 1 / 32 * T := mul_le_mul_of_nonneg_right hε'.le hTpos.le
      have hYn : ‖Y‖ ≤ 33 / 32 * (T : ℝ) := by
        have h1 := norm_le_norm_add_norm_sub' Y ((T : ℝ) • basis d 0)
        linarith
      have hrY : radius L Y ≤ 2 * (T : ℝ) := by
        refine (sq_le_sq₀ (radius_nonneg' L Y) (by positivity)).1 ?_
        rw [radius_sq]
        have h1 : ‖Y‖ ^ 2 ≤ (33 / 32 * (T : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hYn 2
        have h2 : (L : ℝ) ≤ (T : ℝ) / 16 := by linarith
        have h3 : (L : ℝ) ^ 2 ≤ ((T : ℝ) / 16) ^ 2 := pow_le_pow_left₀ hL0.le h2 2
        nlinarith [sq_nonneg (T : ℝ)]
      set t : ℝ := (T : ℝ) ^ (1 / 8 : ℝ) with ht
      have ht0 : 0 ≤ t := Real.rpow_nonneg hTpos.le _
      have hrad : radPow L Y ≤ 2 * t := by
        have h1 : radPow L Y ≤ (2 * (T : ℝ)) ^ (1 / 8 : ℝ) :=
          Real.rpow_le_rpow (radius_nonneg' L Y) hrY (by norm_num)
        have h2 : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
        rw [Real.rpow_one] at h2
        rw [Real.mul_rpow (by norm_num) hTpos.le] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right h2 ht0)
      set z : Rd d := (T : ℝ)⁻¹ • (Y - (T : ℝ) • basis d 0) with hz
      have hzn : ‖z‖ ≤ P.ε := by
        rw [hz, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hTpos.le), inv_mul_le_iff₀ hTpos,
          mul_comm]
        exact hYT
      have hwell' : well P.ε z ≤ Real.log (Real.sqrt 2 * P.ε) := by
        have h1 : cutoffEta z = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        have h2 : Real.log (P.ε ^ 2 + ‖z‖ ^ 2) ≤ Real.log ((Real.sqrt 2 * P.ε) ^ 2) := by
          refine Real.log_le_log (by nlinarith [sq_nonneg ‖z‖, pow_pos hε 2]) ?_
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
          have := pow_le_pow_left₀ (norm_nonneg _) hzn 2
          linarith
        rw [Real.log_pow] at h2
        push_cast at h2
        unfold well
        rw [h1]
        linarith
      have hsum : (∑' j : ℕ, wellAt P.ε (16 * L * 2 ^ j) Y) ≤ wellAt P.ε T Y := by
        have hs := summable_wellAt hd1 P.ε hL1 Y
        have h1 := hs.neg.le_tsum k (fun j _ => neg_nonneg.2 (hwnp j Y))
        rw [tsum_neg] at h1
        rw [hk]
        linarith
      have hw : wellAt P.ε T Y ≤ t * Real.log (Real.sqrt 2 * P.ε) := by
        unfold wellAt
        rw [← hz, ← ht]
        exact mul_le_mul_of_nonneg_left hwell' ht0
      rw [phi_eq]
      have h1 := mul_le_mul_of_nonneg_left (hsum.trans hw) hμ.le
      have h2 := mul_le_mul_of_nonneg_left hlog.le ht0
      have e : P.μ * (t * Real.log (Real.sqrt 2 * P.ε)) =
          t * (P.μ * Real.log (Real.sqrt 2 * P.ε)) := by ring
      linarith
    exact max_le (hb 0 (by norm_num)) (hb 1 (by norm_num))

end RigidityAllD

#print axioms RigidityAllD.pGeometry_of
