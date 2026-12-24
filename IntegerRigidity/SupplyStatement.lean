/-
The piece for Lemma 3.2: the multiples of `MultiplePiece` supply the primes.
Statement only.
-/
import IntegerRigidity.Pieces
import IntegerRigidity.MultipleStatement

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntegerRigidity

/-- Lemma 3.2. With `k = ⌊c₅ K^d / (4 log 6)⌋`, `Y_K = 2 ^ ⌊(k-2)/2⌋` and
`B_K = max(1000, 12 d K + 480)`, the set of primes in `(B_K, Y_K]` satisfies `PrimeProductPiece`
for all large `K`. The lower bound for the product of these primes is `Chebyshev.theta_ge` of
Mathlib (in place of the estimate by a central binomial coefficient in the proof of Lemma 3.2)
less `Chebyshev.theta_le_log4_mul_x` at `B_K` (the primes which are left out). -/
def SupplyPiece : Prop := MultiplePiece → ∀ d : ℕ, 2 ≤ d → PrimeProductPiece d

end IntegerRigidity
