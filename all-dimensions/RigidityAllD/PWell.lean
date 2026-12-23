/- One well: smooth, nonpositive, supported in the ball of radius 1/8, radially nondecreasing,
and with nonnegative trace on two-planes in the core. -/
import RigidityAllD.BAux

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology Metric
open scoped BigOperators Topology ContDiff

namespace RigidityAllD

variable {d : ℕ}

lemma contDiff_cutoffEta : ContDiff ℝ ∞ (cutoffEta (d := d)) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases h : ‖y‖ < 1 / 16
  · have h1 : cutoffEta =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
      have : ∀ᶠ z : Rd d in 𝓝 y, ‖z‖ < 1 / 16 :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds h
      filter_upwards [this] with z hz
      exact Real.smoothTransition.one_of_one_le (by linarith)
    exact contDiffAt_const.congr_of_eventuallyEq h1
  · have hy : y ≠ 0 := by
      intro h0
      apply h
      rw [h0, norm_zero]
      norm_num
    have h2 : ContDiffAt ℝ ∞ (fun z : Rd d => (1 / 8 - ‖z‖) * 16) y :=
      (contDiffAt_const.sub (contDiffAt_id.norm ℝ hy)).mul contDiffAt_const
    exact Real.smoothTransition.contDiff.contDiffAt.comp y h2

lemma D2_logWell {ε : ℝ} (hε : 0 < ε) (y u : Rd d) (hu : ‖u‖ = 1) :
    D2 (fun z : Rd d => 1 / 2 * Real.log (ε ^ 2 + ‖z‖ ^ 2)) y u u =
      (ε ^ 2 + ‖y‖ ^ 2 - 2 * (inner ℝ y u) ^ 2) / (ε ^ 2 + ‖y‖ ^ 2) ^ 2 := by
  set S : ℝ := ε ^ 2 + ‖y‖ ^ 2 with hS
  set a : ℝ := inner ℝ y u with ha
  set q : ℝ → ℝ := fun t => S + 2 * t * a + t ^ 2 with hq
  have hpos : ∀ z : Rd d, 0 < ε ^ 2 + ‖z‖ ^ 2 := fun z => by
    have := pow_pos hε 2
    nlinarith [sq_nonneg ‖z‖]
  have hqe : ∀ t : ℝ, ε ^ 2 + ‖y + t • u‖ ^ 2 = q t := by
    intro t
    rw [norm_add_smul_sq_line, hu]
    simp only [hq, hS, ha]
    ring
  have hqpos : ∀ t, 0 < q t := fun t => hqe t ▸ hpos _
  have hq' : ∀ t, HasDerivAt q (2 * a + 2 * t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => S + 2 * t * a + t ^ 2)
        (0 + 2 * 1 * a + 2 * t ^ 1 * 1) t :=
      ((hasDerivAt_const t S).add (((hasDerivAt_id t).const_mul 2).mul_const a)).add
        ((hasDerivAt_id t).pow 2)
    exact h1.congr_deriv (by ring)
  have hcd : ContDiff ℝ 2 (fun z : Rd d => 1 / 2 * Real.log (ε ^ 2 + ‖z‖ ^ 2)) :=
    contDiff_const.mul ((contDiff_const.add (contDiff_norm_sq ℝ)).log (fun z => (hpos z).ne'))
  refine D2_of_line hcd y u (g := fun t => (a + t) / q t) (fun t => ?_) ?_
  · have h1 := ((hq' t).log (hqpos t).ne').const_mul (1 / 2 : ℝ)
    have e : (fun t : ℝ => 1 / 2 * Real.log (ε ^ 2 + ‖y + t • u‖ ^ 2)) =
        fun t => 1 / 2 * Real.log (q t) := by
      funext s
      rw [hqe]
    rw [e]
    exact h1.congr_deriv (by ring)
  · have h0 : q 0 = S := by simp [hq]
    have h1 : HasDerivAt (fun t : ℝ => a + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add a
    have h2 := h1.div (hq' 0) (hqpos 0).ne'
    refine h2.congr_deriv ?_
    rw [h0]
    ring

theorem pWell : PWell := by
  intro d ε hε hε'
  have hpos : ∀ z : Rd d, 0 < ε ^ 2 + ‖z‖ ^ 2 := fun z => by
    have := pow_pos hε 2
    nlinarith [sq_nonneg ‖z‖]
  have hcd : ContDiff ℝ ∞ (well (d := d) ε) := by
    unfold well
    exact (contDiff_const.mul contDiff_cutoffEta).mul
      ((contDiff_const.add (contDiff_norm_sq ℝ)).log (fun z => (hpos z).ne'))
  have hlog : ∀ z : Rd d, ‖z‖ < 1 / 8 → Real.log (ε ^ 2 + ‖z‖ ^ 2) ≤ 0 := by
    intro z hz
    refine Real.log_nonpos (hpos z).le ?_
    have h1 : ε ^ 2 ≤ (1 / 32) ^ 2 := pow_le_pow_left₀ hε.le hε'.le 2
    have h2 : ‖z‖ ^ 2 ≤ (1 / 8) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz.le 2
    nlinarith
  have heta : ∀ z : Rd d, 0 ≤ cutoffEta z := fun z => Real.smoothTransition.nonneg _
  have hnp : ∀ y : Rd d, well ε y ≤ 0 := by
    intro y
    rcases lt_or_ge ‖y‖ (1 / 8) with h | h
    · unfold well
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (heta y)) (hlog y h)
    · rw [well_eq_zero ε h]
  refine ⟨hcd, hnp, fun y hy => well_eq_zero ε hy, fun y z hyz => ?_, fun y hy u v huv => ?_⟩
  · rcases lt_or_ge ‖z‖ (1 / 8) with hz | hz
    · have hm : cutoffEta z ≤ cutoffEta y :=
        Real.smoothTransition.monotone (by linarith)
      have hl : Real.log (ε ^ 2 + ‖y‖ ^ 2) ≤ Real.log (ε ^ 2 + ‖z‖ ^ 2) :=
        Real.log_le_log (hpos y)
          (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hyz 2))
      have h1 := mul_le_mul_of_nonneg_left hl (heta y)
      have h2 := mul_le_mul_of_nonpos_right hm (hlog z hz)
      unfold well
      nlinarith
    · rw [well_eq_zero ε hz]
      exact hnp y
  · set S : Set (Rd d) := {y | 0 ≤ D2 (well ε) y u u + D2 (well ε) y v v} with hSdef
    have hcont : ∀ w : Rd d, Continuous (fun y => D2 (well ε) y w w) := by
      intro w
      have h1 : Continuous (iteratedFDeriv ℝ 2 (well (d := d) ε)) :=
        hcd.continuous_iteratedFDeriv two_le_smooth
      exact (continuous_eval_const (F := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Rd d) ℝ)
        ![w, w]).comp h1
    have hclosed : IsClosed S := isClosed_le continuous_const ((hcont u).add (hcont v))
    have hball : ball (0 : Rd d) (1 / 16) ⊆ S := by
      intro z hz
      rw [mem_ball_zero_iff] at hz
      have he : well ε =ᶠ[𝓝 z] fun w : Rd d => 1 / 2 * Real.log (ε ^ 2 + ‖w‖ ^ 2) := by
        have : ∀ᶠ w : Rd d in 𝓝 z, ‖w‖ < 1 / 16 :=
          (isOpen_lt continuous_norm continuous_const).mem_nhds hz
        filter_upwards [this] with w hw
        have h1 : cutoffEta w = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        rw [well, h1, mul_one]
      have hD : ∀ w : Rd d, D2 (well ε) z w w =
          D2 (fun w : Rd d => 1 / 2 * Real.log (ε ^ 2 + ‖w‖ ^ 2)) z w w := by
        intro w
        unfold D2
        rw [(he.iteratedFDeriv ℝ 2).eq_of_nhds]
      change 0 ≤ D2 (well ε) z u u + D2 (well ε) z v v
      rw [hD, hD, D2_logWell hε z u huv.1, D2_logWell hε z v huv.2.1, ← add_div]
      refine div_nonneg ?_ (sq_nonneg _)
      have hb := bessel_two (x := z) huv
      nlinarith [sq_nonneg ε]
    have h1 : closedBall (0 : Rd d) (1 / 16) ⊆ S := by
      rw [← closure_ball (0 : Rd d) (by norm_num : (1 / 16 : ℝ) ≠ 0)]
      exact closure_minimal hball hclosed
    exact h1 (by rwa [mem_closedBall_zero_iff])

end RigidityAllD

#print axioms RigidityAllD.pWell
