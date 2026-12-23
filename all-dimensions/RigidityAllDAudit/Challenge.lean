import RigidityAllDAudit.Vocabulary

/-!
# The two theorems, with Mathlib only

`problem17Disproof_holds` is the theorem on harmonic functions on percolation clusters together with
the failure of the printed problem; `criticalProbability_lt_one` says that the range `p_c < p < 1` of
that theorem is not empty. The definitions are in `Vocabulary.lean`, which uses only Mathlib. Each
proof is the one intentional `sorry` of a challenge. `Solution.lean` proves the same theorems from the
library, and the comparator checks that the statements and all definitions below them are identical.
Permitted axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace RigidityAllDAudit

theorem problem17Disproof_holds : RigidityAllDAudit.Problem17Disproof := by
  sorry

theorem criticalProbability_lt_one (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    RigidityAllDAudit.criticalProbability d < 1 := by
  sorry

end RigidityAllDAudit
