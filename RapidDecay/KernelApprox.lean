/-
The piece `KernelApprox`: the two lemmas of `KernelApproxRoot` and the conclusion.
-/
import RapidDecay.KernelApproxRoot

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RigidityDecay

open LatticeProb.Percolation Rigidity.Proofs.Regularity

theorem poleHarmonic_holds (d : ℕ) : PoleHarmonic d := by
  intro ω C x g hg R hR y hy _
  have hne : y ≠ x := by
    rintro rfl
    have h0 : latticeEuclideanEmbedding (0 : Vertex d) = 0 := by
      ext i
      change (((0 : Vertex d) i : ℤ) : ℝ) = 0
      simp
    rw [mem_componentEuclideanBall, h0, dist_zero_right] at hy
    exact absurd hy (not_lt.2 hR)
  have h := hg.1 y
  rw [Pi.single_eq_of_ne hne] at h
  exact neg_eq_zero.1 h

theorem poleHalfBallBound_holds (d : ℕ) : PoleHalfBallBound d := by
  intro ω C c₀ hG
  obtain ⟨R₀, h⟩ := hG 1 one_pos
  refine ⟨|c₀| * 2 ^ (d - 2) + 1, R₀, by positivity, fun x hx g hg y hy => ?_⟩
  have h0 : latticeEuclideanEmbedding (0 : Vertex d) = 0 := by
    ext i
    change (((0 : Vertex d) i : ℤ) : ℝ) = 0
    simp
  rw [mem_componentEuclideanBall, h0, dist_zero_right] at hy
  change enorm' y < enorm' x / 2 at hy
  have hy0 : 0 ≤ enorm' y := norm_nonneg _
  have hxpos : 0 < enorm' x := by linarith
  have hfar : enorm' x / 2 ≤
      ‖latticeEuclideanEmbedding x.val - latticeEuclideanEmbedding y.val‖ := by
    have := norm_sub_norm_le (latticeEuclideanEmbedding x.val) (latticeEuclideanEmbedding y.val)
    change enorm' x - enorm' y ≤ _ at this
    linarith
  have hinv : (‖latticeEuclideanEmbedding x.val - latticeEuclideanEmbedding y.val‖ ^ (d - 2))⁻¹ ≤
      2 ^ (d - 2) * (enorm' x ^ (d - 2))⁻¹ := by
    refine (inv_anti₀ (pow_pos (half_pos hxpos) _)
      (pow_le_pow_left₀ (half_pos hxpos).le hfar _)).trans (le_of_eq ?_)
    rw [div_pow, inv_div, div_eq_mul_inv]
  have hq := h x y hx hy.le g hg
  rw [one_mul] at hq
  set I := (‖latticeEuclideanEmbedding x.val - latticeEuclideanEmbedding y.val‖ ^ (d - 2))⁻¹ with hI
  have hI0 : 0 ≤ I := inv_nonneg.2 (pow_nonneg (norm_nonneg _) _)
  have h1 : |c₀ * I| ≤ |c₀| * (2 ^ (d - 2) * (enorm' x ^ (d - 2))⁻¹) := by
    rw [abs_mul, abs_of_nonneg hI0]
    exact mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
  have h2 := abs_sub_abs_le_abs_sub (g y) (c₀ * I)
  rw [div_eq_mul_inv]
  linear_combination h2 + hq + h1

/-- **R4a.** The Green function with a far pole is close, on every smaller ball, to a harmonic
function of growth order `k`. -/
theorem KernelApprox_holds (d : ℕ) (_hd : 3 ≤ d) : KernelApprox d :=
  kernelApprox_of (poleHarmonic_holds d) (poleHalfBallBound_holds d)

end RigidityDecay
