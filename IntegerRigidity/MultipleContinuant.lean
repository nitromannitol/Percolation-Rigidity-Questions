/-
Matrices, continuants, reversal, merging of the zero, size: the facts used for Theorem 3.A and
Lemma 3.B. Statements only.
-/
import IntegerRigidity.MultipleDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntegerRigidity.Supply

open BridgeCut

/-- The product of the matrices `T(a)`, `a` in `w`, has first column `(K(w), K(w_+))`
(Theorem 3.A and Lemma 3.B). -/
def MatPiece : Prop := ∀ w : List ℕ, bd_pair w = (cfMat w 1 0, cfMat w 0 0)

/-- `K(rev w) = K(w)`, and `K((rev w)^-) = K(w_+)` for nonempty `w`. For `w = []` the second
equation is false (`1` and `0`). -/
def ReversalPiece : Prop :=
  (∀ w : List ℕ, (bd_pair w.reverse).2 = (bd_pair w).2) ∧
    ∀ w : List ℕ, w ≠ [] → (bd_pair w.reverse.dropLast).2 = (bd_pair w).1

/-- `K(U, 0, V) = K(U) K(V_+) + K(U^-) K(V)`. The paper takes both lists nonempty; only
`U ≠ []` is needed. For `U = []` it is false. -/
def ZeroPiece : Prop :=
  ∀ U V : List ℕ, U ≠ [] →
    (bd_pair (U ++ 0 :: V)).2 =
      (bd_pair U).2 * (bd_pair V).1 + (bd_pair U.dropLast).2 * (bd_pair V).2

/-- `T(a) T(0) T(b) = T(a + b)`: a single zero is removed by merging its neighbours. -/
def MergePiece : Prop :=
  ∀ (U V : List ℕ) (a b : ℕ), bd_pair (U ++ a :: 0 :: b :: V) = bd_pair (U ++ (a + b) :: V)

/-- `q_i ≤ 6 q_(i-1)`. -/
def SizePiece : Prop := ∀ w : List ℕ, (∀ x ∈ w, x ≤ 5) → (bd_pair w).2 ≤ 6 ^ w.length

/-- A continuant at least `2` is a denominator of the set `D_A`. The bound `2` is needed:
`K([1]) = 1`, and `D_A` asks for `1 ≤ m < n`. -/
def MemPiece : Prop :=
  ∀ (A : ℕ) (w : List ℕ), w ≠ [] → (∀ x ∈ w, 1 ≤ x ∧ x ≤ A) → 2 ≤ (bd_pair w).2 →
    (bd_pair w).2 ∈ boundedQuotientDenominators A

end IntegerRigidity.Supply
