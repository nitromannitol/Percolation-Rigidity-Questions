/- Outside the core the Hessian of a well is bounded independently of `ε`: compactness in
`(ε, y)`. -/
import RigidityAllD.PWell

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology Metric Set
open scoped BigOperators Topology ContDiff

namespace RigidityAllD

theorem pWellHess : PWellHess := by
  intro d
  set F : ℝ × Rd d → ℝ := fun p =>
    1 / 2 * cutoffEta p.2 * Real.log (p.1 ^ 2 + ‖p.2‖ ^ 2) with hF
  set s : Set (ℝ × Rd d) := {p | p.2 ≠ 0} with hs
  have hso : IsOpen s := isOpen_ne.preimage continuous_snd
  have hpos : ∀ p ∈ s, 0 < p.1 ^ 2 + ‖p.2‖ ^ 2 := by
    intro p hp
    have := pow_pos (norm_pos_iff.2 hp) 2
    nlinarith [sq_nonneg p.1]
  have hcd : ContDiffOn ℝ ∞ F s := by
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × Rd d => 1 / 2 * cutoffEta p.2) :=
      contDiff_const.mul (contDiff_cutoffEta.comp contDiff_snd)
    refine h1.contDiffOn.mul (ContDiffOn.log ?_ (fun p hp => (hpos p hp).ne'))
    exact (contDiff_fst.pow 2).contDiffOn.add
      (contDiff_snd.contDiffOn.norm_sq ℝ)
  set K : Set (ℝ × Rd d) :=
    Icc (0 : ℝ) (1 / 32) ×ˢ (closedBall (0 : Rd d) (1 / 8) ∩ {y | 1 / 16 ≤ ‖y‖}) with hK
  have hKc : IsCompact K := isCompact_Icc.prod
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm))
  have hKs : K ⊆ s := by
    rintro p ⟨_, _, h⟩ h0
    have h1 : (1 : ℝ) / 16 ≤ ‖p.2‖ := h
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hcont : ContinuousOn (iteratedFDeriv ℝ 2 F) K := by
    have h1 := hcd.continuousOn_iteratedFDerivWithin (m := 2) two_le_smooth
      hso.uniqueDiffOn
    exact (h1.congr (fun z hz => (iteratedFDerivWithin_of_isOpen 2 hso hz).symm)).mono hKs
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hcont
  refine ⟨max M 0 + 1, by positivity, fun ε hε hε' y hy => ?_⟩
  rcases le_or_gt ‖y‖ (1 / 8) with h8 | h8
  · set ι : Rd d →L[ℝ] ℝ × Rd d := ContinuousLinearMap.inr ℝ ℝ (Rd d) with hι
    have hιn : ‖ι‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => ?_)
      simp [hι, Prod.norm_def]
    have hc : ((ε, 0) : ℝ × Rd d) + ι y = (ε, y) := by
      simp [hι]
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hy
      norm_num at hy
    have e : well (d := d) ε = fun z => F ((ε, 0) + ι z) := by
      funext z
      simp [hF, hι, well]
    have hmem : ((ε, 0) : ℝ × Rd d) + ι y ∈ s := by
      rw [hc]
      exact hy0
    have h1 := norm_iteratedFDeriv_comp_affine hso hcd ι (ε, 0) hmem 2
    rw [← e, hc] at h1
    have h2 : ‖iteratedFDeriv ℝ 2 F (ε, y)‖ ≤ M :=
      hM (ε, y) ⟨⟨hε.le, hε'.le⟩, by rwa [mem_closedBall_zero_iff], hy⟩
    calc ‖iteratedFDeriv ℝ 2 (well ε) y‖
        ≤ ‖iteratedFDeriv ℝ 2 F (ε, y)‖ * ‖ι‖ ^ 2 := h1
      _ ≤ ‖iteratedFDeriv ℝ 2 F (ε, y)‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hιn) (norm_nonneg _)
      _ ≤ max M 0 + 1 := by
          rw [mul_one]
          linarith [le_max_left M 0]
  · have he : well (d := d) ε =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      have : ∀ᶠ z : Rd d in 𝓝 y, 1 / 8 < ‖z‖ :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds h8
      filter_upwards [this] with z hz
      exact well_eq_zero ε hz.le
    rw [(he.iteratedFDeriv ℝ 2).eq_of_nhds, iteratedFDeriv_const_of_ne (by norm_num)]
    simp only [Pi.zero_apply, norm_zero]
    positivity

end RigidityAllD

#print axioms RigidityAllD.pWellHess
