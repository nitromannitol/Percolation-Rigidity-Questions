/-
The theorem of `Challenge.lean`, proved by the library. The definitions of the vocabulary and those of the libraries
unfold to the same terms, so the theorem of the library has the type asked for.
-/
import RapidDecay.Final
import RapidDecayAudit.Vocabulary.Statements

namespace RapidDecayAudit

/-- For every `d ≥ 3` and every `p` strictly between the critical probability and `1`, all seven statements of
`Vocabulary/Statements.lean` hold. -/
theorem rapidDecay : RapidDecayResult := by
  exact RigidityDecay.rapidDecayResult_holds

end RapidDecayAudit
