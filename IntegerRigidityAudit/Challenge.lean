/-
The theorem, stated with Mathlib only. The `sorry` is intentional: the proof is in `Solution.lean`.
-/
import IntegerRigidityAudit.Vocabulary.Statements

namespace IntegerRigidityAudit

/-- Problem 1.4: `IntegerRigidityAt` of `Vocabulary/Statements.lean`. -/
theorem integerRigidity (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (p : unitInterval) (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    IntegerRigidityAt d p := by
  sorry

end IntegerRigidityAudit
