/-
Definitions for Theorem 3.A and Lemma 3.B. Continued fractions are handled with
`BridgeCut.bd_pair`: `bd_pair w = (K(w_+), K(w))`, where `K` is the continuant of the list `w`,
`K([]) = 1`, and `w_+` is `w` without its first entry. So
`[0; w] = (bd_pair w).1 / (bd_pair w).2` (`BridgeCut.bd_basic`).
-/
import IntegerRigidity.BridgeDigits
import IntegerRigidity.MultipleStatement

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntegerRigidity.Supply

open BridgeCut

/-- `T(a)`. -/
def cfT (a : ℕ) : Matrix (Fin 2) (Fin 2) ℕ := !![a, 1; 1, 0]

/-- `T(w_1) ⋯ T(w_t)`. -/
def cfMat (w : List ℕ) : Matrix (Fin 2) (Fin 2) ℕ := (w.map cfT).prod

/-- A list with entries in `{1, 2}` that ends in `2`. In particular it is not empty. -/
def OneTwo (a : List ℕ) : Prop := (∀ x ∈ a, x = 1 ∨ x = 2) ∧ a.getLast? = some 2

/-- `|PS - QR|` for `[0; a] = P/Q` and `[0; b] = R/S`. -/
def crossDet (a b : List ℕ) : ℕ :=
  Nat.dist ((bd_pair a).1 * (bd_pair b).2) ((bd_pair a).2 * (bd_pair b).1)

/-- `n` is the continuant of a nonempty list of length at most `L` with entries in `{1, …, 5}`. -/
def IsShortContinuant (L n : ℕ) : Prop :=
  ∃ w : List ℕ, w ≠ [] ∧ w.length ≤ L ∧ (∀ x ∈ w, 1 ≤ x ∧ x ≤ 5) ∧ n = (bd_pair w).2

end IntegerRigidity.Supply
