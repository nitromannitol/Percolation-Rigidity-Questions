/-
The statements `ShiftPiece` and `ComplementPiece` of `MultipleCross` are proved.
-/
import IntegerRigidity.MultipleCross

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntegerRigidity.Supply

open BridgeCut

theorem shiftPiece_holds : ShiftPiece := by
  intro c a b
  change Nat.dist ((bd_pair a).2 * (c * (bd_pair b).2 + (bd_pair b).1))
    ((c * (bd_pair a).2 + (bd_pair a).1) * (bd_pair b).2) = _
  unfold crossDet
  rw [Nat.dist_comm ((bd_pair a).1 * _),
    show (bd_pair a).2 * (c * (bd_pair b).2 + (bd_pair b).1)
      = c * (bd_pair a).2 * (bd_pair b).2 + (bd_pair a).2 * (bd_pair b).1 by ring,
    add_mul, Nat.dist_add_add_left]

/-- `1 - 1/(2 + x) = 1/(1 + 1/(1 + x))` and `1 - 1/(1 + 1/(e + x)) = 1/(e + 1 + x)`. -/
theorem complementPiece_holds : ComplementPiece := by
  intro A hA
  obtain ⟨hA12, hlast⟩ := hA
  have h13 : ∀ x ∈ A, 1 ≤ x ∧ x ≤ 3 := fun x hx => by
    rcases hA12 x hx with h | h <;> omega
  cases A with
  | nil => simp at hlast
  | cons c A' =>
    have htail : ∀ x ∈ A', 1 ≤ x ∧ x ≤ 3 := fun x hx => h13 x (List.mem_cons_of_mem _ hx)
    rcases hA12 c List.mem_cons_self with rfl | rfl
    · cases A' with
      | nil => simp at hlast
      | cons e A'' =>
        have he : e = 1 ∨ e = 2 := hA12 e (List.mem_cons_of_mem _ List.mem_cons_self)
        refine ⟨(e + 1) :: A'', List.cons_ne_nil _ _, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_cons]
          omega
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · omega
          · exact htail x (List.mem_cons_of_mem _ hx)
        · simp only [bd_pair]
          ring
        · simp only [bd_pair]
          have : 1 * (e * (bd_pair A'').2 + (bd_pair A'').1) + (bd_pair A'').2
              = (bd_pair A'').2 + (e * (bd_pair A'').2 + (bd_pair A'').1) := by ring
          omega
    · refine ⟨1 :: 1 :: A', List.cons_ne_nil _ _, ?_, ?_, ?_, ?_⟩
      · simp
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact htail x hx
      · simp only [bd_pair]
        ring
      · simp only [bd_pair]
        omega

end IntegerRigidity.Supply
