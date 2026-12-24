import IntegerRigidity.Translate

/-!
The probability of the bad event does not depend on the point. For Problem 1.4.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace IntegerRigidity.CutR

open LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Corrector.GeneralDim

theorem badTranslation_holds : BadTranslation := by
  intro d _ p K P x₀ j L
  refine le_antisymm (law_le_of_translate p (-x₀) _ _ (Filter.Eventually.of_forall fun ω h => ?_))
    (law_le_of_translate p x₀ _ _ (Filter.Eventually.of_forall fun ω h => ?_))
  · have h1 := bad_translate (-x₀) h
    rwa [add_neg_cancel] at h1
  · have h1 := bad_translate x₀ h
    rwa [zero_add] at h1

end IntegerRigidity.CutR
