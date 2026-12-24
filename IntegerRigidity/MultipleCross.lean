/-
The complement `1 - [0; A]` and the cross-determinant lemma (Lemma 3.B). Statements only.
-/
import IntegerRigidity.MultipleDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntegerRigidity.Supply

open BridgeCut

/-- Putting the same entry in front of both lists does not change the absolute cross-determinant
(Lemma 3.B). -/
def ShiftPiece : Prop := ∀ (c : ℕ) (a b : List ℕ), crossDet (c :: a) (c :: b) = crossDet a b

/-- A list `C` for `1 - [0; A]`: `K(C) = K(A)` and `K(C_+) = K(A) - K(A_+)`, with entries in
`{1, 2, 3}` and length at most `|A| + 1`. The subtraction is in `ℕ`; `K(A_+) ≤ K(A)` here. -/
def ComplementPiece : Prop :=
  ∀ A : List ℕ, OneTwo A →
    ∃ C : List ℕ, C ≠ [] ∧ C.length ≤ A.length + 1 ∧ (∀ x ∈ C, 1 ≤ x ∧ x ≤ 3) ∧
      (bd_pair C).2 = (bd_pair A).2 ∧ (bd_pair C).1 = (bd_pair A).2 - (bd_pair A).1

/-- The two lists after the common prefix is deleted: they start with `1` and with `2`. The
bound `|A| + |B|` is `2j - 2` of Lemma 3.B, where both lists have length `j`. -/
def HeadPiece : Prop :=
  ∀ A B : List ℕ, OneTwo A → OneTwo B →
    IsShortContinuant (A.length + B.length) (crossDet (1 :: A) (2 :: B))

/-- The cross-determinant lemma. A continuant of positive entries is positive
(`BridgeCut.bd_basic`), so the conclusion includes that the two fractions differ. -/
def CrossPiece : Prop :=
  ∀ a b : List ℕ, OneTwo a → OneTwo b → a.length = b.length → a ≠ b →
    IsShortContinuant (2 * a.length) (crossDet a b)

end IntegerRigidity.Supply
