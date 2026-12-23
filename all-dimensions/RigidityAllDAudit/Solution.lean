import RigidityAllD.CriticalBelowOne
import RigidityAllD.Discharge
import RigidityAllDAudit.Vocabulary

/-!
# The solution

The theorems of `Challenge.lean`, in the definitions of `Vocabulary.lean`, which repeat definitions of the
library in the namespace `RigidityAllDAudit`. Each proof is the library theorem: unfolding both sets of
definitions gives the same statement.
-/

namespace RigidityAllDAudit

theorem problem17Disproof_holds : RigidityAllDAudit.Problem17Disproof := by
  exact RigidityAllD.problem17Disproof_holds

theorem criticalProbability_lt_one (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    RigidityAllDAudit.criticalProbability d < 1 := by
  exact RigidityAllD.criticalProbability_lt_one d hd

end RigidityAllDAudit
