/-
The elementary supply of denominators: every modulus has a multiple in `D_5`. Statement only.
-/
import IntegerRigidity.Statements

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntegerRigidity

/-- Theorem 3.A (elementary divisibility). For `k ≥ 3` and
`2 ≤ N ≤ 2 ^ ⌊(k-2)/2⌋` there is a multiple `n` of `N`, `n ≤ 6 ^ (2k)`, that is the reduced
denominator of a fraction in `(0,1)` with all partial quotients in `{1, …, 5}`. The division
`(k - 2) / 2` is the floor. For `k = 3` the range of `N` is empty. -/
def MultiplePiece : Prop :=
  ∀ k N : ℕ, 3 ≤ k → 2 ≤ N → N ≤ 2 ^ ((k - 2) / 2) →
    ∃ n ∈ boundedQuotientDenominators 5, N ∣ n ∧ 0 < n ∧ n ≤ 6 ^ (2 * k)

end IntegerRigidity
