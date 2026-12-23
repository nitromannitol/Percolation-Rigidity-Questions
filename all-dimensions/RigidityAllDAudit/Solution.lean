import RigidityAllD.CriticalBelowOne
import RigidityAllD.Discharge

/-!
# The solution

The theorems of `Challenge.lean`, where the definitions are those of the library; each proof is the
library theorem.
-/

namespace RigidityAllDAudit

theorem problem17Disproof_holds : RigidityAllD.Problem17Disproof := by
  exact RigidityAllD.problem17Disproof_holds

theorem criticalProbability_lt_one (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    RigidityAllD.criticalProbability d < 1 := by
  exact RigidityAllD.criticalProbability_lt_one d hd

end RigidityAllDAudit
