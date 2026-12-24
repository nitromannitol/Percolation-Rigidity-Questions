/-
Theorem 3.A from its pieces: the statements of `MultipleContinuant`,
`MultipleCross` and `MultiplePigeon` imply `MultiplePiece`.
-/
import IntegerRigidity.MultipleContinuant
import IntegerRigidity.MultipleCross
import IntegerRigidity.MultiplePigeon

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntegerRigidity.Supply

open BridgeCut

/-- The last step of the cross-determinant lemma: take `C` for `1 - [0; A]`, set `U = rev C`,
and remove the zero in `(U, 0, B)`. -/
theorem headPiece_of_parts (hrev : ReversalPiece) (hzero : ZeroPiece) (hmerge : MergePiece)
    (hcomp : ComplementPiece) : HeadPiece := by
  intro A B hA hB
  obtain ⟨C, hC0, hClen, hC3, hCK, hCK'⟩ := hcomp A hA
  cases C with
  | nil => exact absurd rfl hC0
  | cons c C' =>
  cases B with
  | nil => simp [OneTwo] at hB
  | cons b B' =>
  have hc := hC3 c List.mem_cons_self
  have hb : b = 1 ∨ b = 2 := hB.1 b List.mem_cons_self
  refine ⟨C'.reverse ++ (c + b) :: B', by simp, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_reverse, List.length_cons] at hClen ⊢
    omega
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · have := hC3 x (List.mem_cons_of_mem _ (List.mem_reverse.1 hx))
      omega
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := hB.1 x (List.mem_cons_of_mem _ hx)
      omega
  · have hU0 : (c :: C').reverse ≠ [] := by simp
    have hm : (bd_pair ((c :: C').reverse ++ 0 :: b :: B'))
        = bd_pair (C'.reverse ++ (c + b) :: B') := by
      rw [List.reverse_cons, List.append_assoc]
      exact hmerge C'.reverse B' c b
    rw [← hm, hzero _ _ hU0, hrev.1, hrev.2 _ (List.cons_ne_nil _ _), hCK, hCK']
    have hle : (bd_pair A).1 ≤ (bd_pair A).2 := by
      cases A with
      | nil => exact Nat.zero_le _
      | cons z A' =>
        have hz : 1 ≤ z := by rcases hA.1 z List.mem_cons_self with h | h <;> omega
        change (bd_pair A').2 ≤ z * (bd_pair A').2 + (bd_pair A').1
        exact (Nat.le_mul_of_pos_left _ hz).trans (Nat.le_add_right _ _)
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle
    change Nat.dist ((bd_pair A).2 * (2 * (bd_pair (b :: B')).2 + (bd_pair (b :: B')).1))
      ((1 * (bd_pair A).2 + (bd_pair A).1) * (bd_pair (b :: B')).2) = _
    rw [he, Nat.add_sub_cancel_left,
      show ((bd_pair A).1 + e) * (2 * (bd_pair (b :: B')).2 + (bd_pair (b :: B')).1)
        = (1 * ((bd_pair A).1 + e) + (bd_pair A).1) * (bd_pair (b :: B')).2
          + (((bd_pair A).1 + e) * (bd_pair (b :: B')).1 + e * (bd_pair (b :: B')).2) by ring,
      Nat.dist_eq_sub_of_le_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- The cross-determinant lemma: delete the common prefix. -/
theorem crossPiece_of_parts (hshift : ShiftPiece) (hhead : HeadPiece) : CrossPiece := by
  have symm : ∀ a b : List ℕ, crossDet a b = crossDet b a := by
    intro a b
    unfold crossDet
    rw [Nat.dist_comm, mul_comm (bd_pair b).1, mul_comm (bd_pair b).2]
  intro a
  induction a with
  | nil => intro b ha; simp [OneTwo] at ha
  | cons x a ih =>
    intro b ha hb hlen hne
    cases b with
    | nil => simp at hlen
    | cons y b =>
    have hlen' : a.length = b.length := by simpa using hlen
    have hx : x = 1 ∨ x = 2 := ha.1 x List.mem_cons_self
    have hy : y = 1 ∨ y = 2 := hb.1 y List.mem_cons_self
    have tail : ∀ (z : ℕ) (l : List ℕ), OneTwo (z :: l) → l ≠ [] → OneTwo l := by
      intro z l h hl
      refine ⟨fun w hw => h.1 w (List.mem_cons_of_mem _ hw), ?_⟩
      cases l with
      | nil => exact absurd rfl hl
      | cons u l => simpa [OneTwo, List.getLast?_cons_cons] using h.2
    have ha0 : a ≠ [] := by
      rintro rfl
      have hb0 : b = [] := List.eq_nil_of_length_eq_zero hlen'.symm
      subst hb0
      have h1 : x = 2 := by simpa using ha.2
      have h2 : y = 2 := by simpa using hb.2
      exact hne (by rw [h1, h2])
    have hb0 : b ≠ [] := by
      rintro rfl
      exact ha0 (List.eq_nil_of_length_eq_zero hlen')
    have hA := tail x a ha ha0
    have hB := tail y b hb hb0
    by_cases hxy : x = y
    · subst hxy
      have hab : a ≠ b := fun h => hne (by rw [h])
      obtain ⟨w, hw0, hwl, hw5, hwn⟩ := ih b hA hB hlen' hab
      refine ⟨w, hw0, ?_, hw5, by rw [hshift]; exact hwn⟩
      rw [List.length_cons]
      omega
    have key : ∀ (A B : List ℕ), OneTwo A → OneTwo B → A.length = a.length →
        B.length = a.length →
        IsShortContinuant (2 * (x :: a).length) (crossDet (1 :: A) (2 :: B)) := by
      intro A B hA hB h1 h2
      obtain ⟨w, hw0, hwl, hw5, hwn⟩ := hhead A B hA hB
      refine ⟨w, hw0, ?_, hw5, hwn⟩
      rw [List.length_cons]
      omega
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact key a b hA hB rfl hlen'.symm
    · rw [symm]
      exact key b a hB hA hlen'.symm rfl
    · exact absurd rfl hxy

/-- Theorem 3.A: every modulus `N` in the range has a multiple in `D_5`. -/
theorem multiplePiece_of_parts (hpig : PigeonPiece) (hcross : CrossPiece) (hsize : SizePiece)
    (hmem : MemPiece) : MultiplePiece := by
  intro k N hk hN hNk
  obtain ⟨a, b, ha, hb, hak, hbk, hne, h1, h2⟩ := hpig k N hk hN hNk
  obtain ⟨w, hw0, hwl, hw5, hwn⟩ := hcross a b ha hb (hak.trans hbk.symm) hne
  have hdvd : N ∣ (bd_pair w).2 := by
    have h : (bd_pair a).1 * (bd_pair b).2 ≡ (bd_pair a).2 * (bd_pair b).1 [MOD N] := by
      rw [mul_comm (bd_pair a).2]
      exact (Nat.ModEq.mul_left _ h2.symm).trans (Nat.ModEq.mul_right _ h1)
    rw [← hwn]
    unfold crossDet
    rcases le_total ((bd_pair a).1 * (bd_pair b).2) ((bd_pair a).2 * (bd_pair b).1) with hle | hle
    · rw [Nat.dist_eq_sub_of_le hle]
      exact (Nat.modEq_iff_dvd' hle).1 h
    · rw [Nat.dist_eq_sub_of_le_right hle]
      exact (Nat.modEq_iff_dvd' hle).1 h.symm
  have hpos : 0 < (bd_pair w).2 := (bd_basic w fun x hx => (hw5 x hx).1).1
  have h2n : 2 ≤ (bd_pair w).2 := hN.trans (Nat.le_of_dvd hpos hdvd)
  refine ⟨(bd_pair w).2, hmem 5 w hw0 hw5 h2n, hdvd, hpos, ?_⟩
  refine (hsize w fun x hx => (hw5 x hx).2).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  omega

/-- Theorem 3.A from its eight elementary pieces. -/
theorem multiplePiece_of_elementary (hrev : ReversalPiece) (hzero : ZeroPiece)
    (hmerge : MergePiece) (hcomp : ComplementPiece) (hshift : ShiftPiece) (hpig : PigeonPiece)
    (hsize : SizePiece) (hmem : MemPiece) : MultiplePiece :=
  multiplePiece_of_parts hpig
    (crossPiece_of_parts hshift (headPiece_of_parts hrev hzero hmerge hcomp)) hsize hmem

end IntegerRigidity.Supply
