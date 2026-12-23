/-
The algebra behind the lower bound: the form `H + qI`, with `q = H(ν,ν) - m`, is bounded below by a
multiple of `-(v·ν)²`.
-/
import RigidityAllD.StatementsB

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators Topology ContDiff Laplacian

namespace RigidityAllD

/-- The scalar inequality behind `linAlg`: `h = H(ν,ν)`, `b = H(ν,ξ)`, `k = H(ξ,ξ)`. -/
private theorem linAlg_scalar (t s h b k m M : ℝ) (hm : 0 < m) (hh : |h| ≤ M) (hb : |b| ≤ M)
    (hk : 2 * m ≤ h + k) :
    -(2 * M + m + M ^ 2 / m) * t ^ 2 ≤
      t ^ 2 * h + 2 * t * s * b + s ^ 2 * k + (h - m) * (t ^ 2 + s ^ 2) := by
  have h1 : s ^ 2 * (2 * m - h) ≤ s ^ 2 * k :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg s)
  have h2 : 0 ≤ m * (s + t * b / m) ^ 2 := mul_nonneg hm.le (sq_nonneg _)
  have h3 : m * (s + t * b / m) ^ 2 = m * s ^ 2 + 2 * t * s * b + t ^ 2 * (b ^ 2 / m) := by
    field_simp
    ring
  have h4 : b ^ 2 / m ≤ M ^ 2 / m := by
    have : b ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2
    gcongr
  have h5 : t ^ 2 * (b ^ 2 / m) ≤ t ^ 2 * (M ^ 2 / m) :=
    mul_le_mul_of_nonneg_left h4 (sq_nonneg t)
  have h6 : t ^ 2 * (-M) ≤ t ^ 2 * h :=
    mul_le_mul_of_nonneg_left (abs_le.1 hh).1 (sq_nonneg t)
  nlinarith

theorem linAlg : PLinAlg := by
  intro d B ν m M hsym hν hm hM hpair v
  have hbound : ∀ u w : Rd d, ‖u‖ = 1 → ‖w‖ = 1 → |B u w| ≤ M := by
    intro u w hu hw
    have h := B.le_opNorm₂ u w
    rw [hu, hw, mul_one, mul_one, Real.norm_eq_abs] at h
    exact h.trans hM
  set t : ℝ := inner ℝ ν v with ht
  set w : Rd d := v - t • ν with hw
  have hv : v = t • ν + w := by rw [hw]; abel
  have horth : inner ℝ ν w = (0 : ℝ) := by
    rw [hw, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν, ← ht]
    ring
  have hnorm : ‖v‖ ^ 2 = t ^ 2 + ‖w‖ ^ 2 := by
    rw [hv, norm_add_sq_real, real_inner_smul_left, horth, norm_smul, hν, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  by_cases h0 : w = 0
  · have hv' : v = t • ν := by rw [hv, h0, add_zero]
    have hB : B v v = t ^ 2 * B ν ν := by
      rw [hv']
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    have hn : ‖v‖ ^ 2 = t ^ 2 := by rw [hnorm, h0, norm_zero]; ring
    have h6 : t ^ 2 * (-M) ≤ t ^ 2 * B ν ν :=
      mul_le_mul_of_nonneg_left (abs_le.1 (hbound ν ν hν hν)).1 (sq_nonneg t)
    have h7 : 0 ≤ t ^ 2 * (M ^ 2 / m) :=
      mul_nonneg (sq_nonneg t) (div_nonneg (sq_nonneg M) hm.le)
    rw [hB, hn]
    nlinarith
  · have hs : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 h0
    set ξ : Rd d := ‖w‖⁻¹ • w with hξ
    have hξ1 : ‖ξ‖ = 1 := by
      rw [hξ, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hs]
    have hξo : inner ℝ ν ξ = (0 : ℝ) := by rw [hξ, real_inner_smul_right, horth, mul_zero]
    have hwξ : w = ‖w‖ • ξ := by rw [hξ, smul_inv_smul₀ hs]
    have hB : B v v = t ^ 2 * B ν ν + 2 * t * ‖w‖ * B ν ξ + ‖w‖ ^ 2 * B ξ ξ := by
      have hv' : v = t • ν + ‖w‖ • ξ := by rw [← hwξ]; exact hv
      conv_lhs => rw [hv']
      simp only [map_add, map_smul, add_apply,
        smul_apply, smul_eq_mul]
      rw [hsym ξ ν]
      ring
    rw [hB, hnorm]
    exact linAlg_scalar t ‖w‖ (B ν ν) (B ν ξ) (B ξ ξ) m M hm (hbound ν ν hν hν)
      (hbound ν ξ hν hξ1) (hpair ξ ⟨hν, hξ1, hξo⟩)

end RigidityAllD

#print axioms RigidityAllD.linAlg
