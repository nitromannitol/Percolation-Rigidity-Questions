/-
The pigeonhole step of Theorem 3.A, modulo `N`. Statements only.
-/
import IntegerRigidity.MultipleDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntegerRigidity.Supply

open BridgeCut

/-- Among the `2 ^ (k - 1)` lists of length `k`, two have the same numerator and denominator
modulo `N`. For `k = 3` the range of `N` is empty. That the two fractions differ is not asked
here: it is part of the conclusion of `CrossPiece`. -/
def PigeonPiece : Prop :=
  ∀ k N : ℕ, 3 ≤ k → 2 ≤ N → N ≤ 2 ^ ((k - 2) / 2) →
    ∃ a b : List ℕ, OneTwo a ∧ OneTwo b ∧ a.length = k ∧ b.length = k ∧ a ≠ b ∧
      (bd_pair a).1 ≡ (bd_pair b).1 [MOD N] ∧ (bd_pair a).2 ≡ (bd_pair b).2 [MOD N]

end IntegerRigidity.Supply
