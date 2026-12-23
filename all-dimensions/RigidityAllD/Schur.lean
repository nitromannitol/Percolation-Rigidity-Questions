/-
Schur's test with finitely many columns. Cauchy-Schwarz in each row, then the integral over the
rows.
-/
import RigidityAllD.StatementsC

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace RigidityAllD

theorem schur : SchurPiece := by
  intro X Y _ μ S h B₁ B₂ hB1 _ hpos hint hrow hcol f
  have hpt : ∀ x, (∑ y ∈ S, h x y * f y) ^ 2 ≤ B₁ * ∑ y ∈ S, h x y * f y ^ 2 := by
    intro x
    have h1 : (∑ y ∈ S, h x y * f y) ^ 2 ≤
        (∑ y ∈ S, h x y) * ∑ y ∈ S, h x y * f y ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun y _ => hpos x y)
        (fun y _ => mul_nonneg (hpos x y) (sq_nonneg _)) (fun y _ => le_of_eq (by ring))
    exact h1.trans (mul_le_mul_of_nonneg_right (hrow x)
      (Finset.sum_nonneg fun y _ => mul_nonneg (hpos x y) (sq_nonneg _)))
  have hR : Integrable (fun x => B₁ * ∑ y ∈ S, h x y * f y ^ 2) μ :=
    (integrable_finsetSum S fun y hy => (hint y hy).mul_const _).const_mul _
  have hm : AEStronglyMeasurable (fun x => (∑ y ∈ S, h x y * f y) ^ 2) μ :=
    (integrable_finsetSum S fun y hy => (hint y hy).mul_const (f y)).aestronglyMeasurable.pow 2
  have hL : Integrable (fun x => (∑ y ∈ S, h x y * f y) ^ 2) μ :=
    hR.mono' hm (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt x)
  refine ⟨hL, (integral_mono hL hR hpt).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum S fun y hy => (hint y hy).mul_const _, mul_assoc,
    Finset.mul_sum S (fun y => f y ^ 2) B₂]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => ?_) hB1
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hcol y hy) (sq_nonneg _)

end RigidityAllD

#print axioms RigidityAllD.schur
