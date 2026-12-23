/-
The piece `KernelApprox` from two lemmas, which appear here as hypotheses: the Green function with
pole `x` is harmonic on every ball about the origin of radius at most `|x|`, and it is bounded by a
constant times `|x|^(2-d)` on the half ball. The comparison clause of the large-scale regularity
then gives the approximating function.
-/
import RapidDecay.PiecesRare

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RigidityDecay

open LatticeProb.Percolation Rigidity.Proofs.Regularity

/-- The Green function with pole `x` is harmonic on the balls about the origin that do not
contain `x`. -/
def PoleHarmonic (d : ℕ) : Prop :=
  ∀ (ω : Configuration d) (C : OpenComponent ω) (x : C) (g : C → ℝ),
    IsPotential C (Pi.single x (1 : ℝ)) g →
    ∀ R : ℝ, R ≤ enorm' x → IsHarmonicInBall C R g

/-- The Green function with a far pole `x` is `O(|x|^(2-d))` on the half ball. -/
def PoleHalfBallBound (d : ℕ) : Prop :=
  ∀ (ω : Configuration d) (C : OpenComponent ω) (c₀ : ℝ), GreenAsymptoticAt C c₀ →
    ∃ B R₀ : ℝ, 0 ≤ B ∧ ∀ x : C, R₀ ≤ enorm' x →
      ∀ g, IsPotential C (Pi.single x (1 : ℝ)) g →
        ∀ y ∈ componentEuclideanBall C 0 (enorm' x / 2), |g y| ≤ B / enorm' x ^ (d - 2)

theorem kernelApprox_of {d : ℕ} (harm : PoleHarmonic d) (bound : PoleHalfBallBound d) :
    KernelApprox d := by
  intro ω h hreg c₀ hG k
  obtain ⟨X, δ, κ, κ₀, K, hX, _, _, _, hK, _, hR⟩ := hreg
  obtain ⟨B, R₀, hB, hbound⟩ := bound ω _ c₀ hG
  refine ⟨K k * 2 ^ (k + 1) * B, X, max R₀ (4 * X), hX, fun x hx g hg => ?_⟩
  have hx4 : 4 * X ≤ enorm' x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < enorm' x := by linarith
  obtain ⟨_, _, comparison⟩ := hR k
  obtain ⟨w, hw, hcomp⟩ := comparison (enorm' x / 2) (by linarith) g
    (harm ω _ x g hg _ (by linarith))
  refine ⟨w, hw, fun r hr1 hr2 => ?_⟩
  have hN : componentBallL2 (uniqueInfiniteComponent h) 0 (enorm' x / 2) g ≤
      B / enorm' x ^ (d - 2) :=
    componentBallL2_le_of_abs_le _ _ _ _ (div_nonneg hB (pow_nonneg hxpos.le _))
      (hbound x (le_trans (le_max_left _ _) hx) g hg)
  have hr0 : 0 ≤ r := by linarith
  refine (hcomp r hr1 (by linarith)).trans ?_
  refine (mul_le_mul_of_nonneg_left hN
    (mul_nonneg (hK k).le (pow_nonneg (div_nonneg hr0 (by linarith)) _))).trans (le_of_eq ?_)
  have e : r / (enorm' x / 2) = 2 * (r / enorm' x) := by
    rw [div_div_eq_mul_div]; ring
  rw [e, mul_pow]
  ring

end RigidityDecay
