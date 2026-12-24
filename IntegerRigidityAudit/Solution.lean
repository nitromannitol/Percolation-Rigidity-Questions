/-
The theorem of `Challenge.lean`, proved by the library. The definitions of the vocabulary and those of the libraries
unfold to the same terms, so the theorem of the library applies.
-/
import IntegerRigidity.Theorem
import IntegerRigidityAudit.Vocabulary.Statements

namespace IntegerRigidityAudit

/-- Problem 1.4: `IntegerRigidityAt` of `Vocabulary/Statements.lean`. -/
theorem integerRigidity (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (p : unitInterval) (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    IntegerRigidityAt d p := by
  exact IntegerRigidity.integerRigidity d hd p hpc hp1

end IntegerRigidityAudit
