/-
The pointwise identity for the term which is added and subtracted.
-/
import RigidityAllD.PIdentity1

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators Topology ContDiff Laplacian

namespace RigidityAllD

theorem identity2 : PIdentity2 := by
  intro d U q g hU hq hg x hx
  have dg : DifferentiableAt ℝ g x := differentiableAt_of_contDiffOn hU hx hg two_ne_zero
  have dq : DifferentiableAt ℝ q x := differentiableAt_of_contDiffOn hU hx hq two_ne_zero
  have da : ∀ i, DifferentiableAt ℝ (pd i g) x := fun i =>
    differentiableAt_of_contDiffOn hU hx
      (contDiffOn_pd (m := 1) hU i hg (by norm_num)) one_ne_zero
  have dr : ∀ i, DifferentiableAt ℝ (pd i q) x := fun i =>
    differentiableAt_of_contDiffOn hU hx
      (contDiffOn_pd (m := 1) hU i hq (by norm_num)) one_ne_zero
  have key : ∀ i, pd i (fun y => q y * g y * pd i g y - 1 / 2 * g y ^ 2 * pd i q y) x =
      q x * pd i g x ^ 2 + q x * g x * pd i (pd i g) x
        - 1 / 2 * pd i (pd i q) x * g x ^ 2 := by
    intro i
    simp (disch := fun_prop) only [pd_sub, pd_mul, pd_sq, pd_const]
    ring
  rw [Finset.sum_congr rfl fun i _ => key i, laplacian_eq_sum_pd hU hx hg,
    laplacian_eq_sum_pd hU hx hq, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]

end RigidityAllD

#print axioms RigidityAllD.identity2
