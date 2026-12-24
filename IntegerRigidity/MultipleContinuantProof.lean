/-
Continuants of lists: the statements of `MultipleContinuant` are proved. Reversal and the merging
of a zero are read off the product of the matrices `T(a)`.
-/
import IntegerRigidity.MultipleContinuant

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntegerRigidity.Supply

open BridgeCut Matrix

lemma cfMat_cons (a : ℕ) (w : List ℕ) : cfMat (a :: w) = cfT a * cfMat w := by
  simp [cfMat]

lemma cfMat_append (u v : List ℕ) : cfMat (u ++ v) = cfMat u * cfMat v := by
  simp [cfMat]

theorem matPiece_holds : MatPiece := by
  intro w
  induction w with
  | nil => simp [cfMat, bd_pair]
  | cons a l ih =>
    simp [bd_pair, cfMat_cons, cfT, Matrix.mul_apply, Fin.sum_univ_two, ih]

lemma bd_pair_fst (w : List ℕ) : (bd_pair w).1 = cfMat w 1 0 := by
  rw [matPiece_holds w]

lemma bd_pair_snd (w : List ℕ) : (bd_pair w).2 = cfMat w 0 0 := by
  rw [matPiece_holds w]

/-- The matrices `T(a)` are symmetric, so transposing the product reverses the list. -/
lemma cfMat_reverse (w : List ℕ) : cfMat w.reverse = (cfMat w)ᵀ := by
  have h : Matrix.transpose ∘ cfT = cfT := by
    funext a
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [cfMat, cfMat, Matrix.transpose_list_prod, List.map_map, h, List.map_reverse]

theorem reversalPiece_holds : ReversalPiece := by
  have key : ∀ w : List ℕ, (bd_pair w.reverse).2 = (bd_pair w).2 := by
    intro w
    rw [bd_pair_snd, bd_pair_snd, cfMat_reverse, Matrix.transpose_apply]
  refine ⟨key, fun w hw => ?_⟩
  cases w with
  | nil => exact absurd rfl hw
  | cons a l =>
    rw [List.dropLast_reverse, key]
    rfl

theorem zeroPiece_holds : ZeroPiece := by
  intro U V hU
  obtain rfl | ⟨U', a, rfl⟩ := U.eq_nil_or_concat
  · exact absurd rfl hU
  have hdrop : cfMat (U' ++ [a]) 0 1 = (bd_pair U').2 := by
    rw [bd_pair_snd, cfMat_append]
    simp [cfMat, cfT, Matrix.mul_apply, Fin.sum_univ_two]
  rw [List.concat_eq_append, List.dropLast_concat, ← hdrop, bd_pair_snd (U' ++ [a]),
    bd_pair_fst V, bd_pair_snd V, bd_pair_snd, cfMat_append, cfMat_cons]
  generalize cfMat (U' ++ [a]) = M
  generalize cfMat V = N
  have h0 : (cfT 0 * N) 0 0 = N 1 0 := by simp [cfT, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : (cfT 0 * N) 1 0 = N 0 0 := by simp [cfT, Matrix.mul_apply, Fin.sum_univ_two]
  rw [Matrix.mul_apply, Fin.sum_univ_two, h0, h1, add_comm]

lemma cfT_merge (a b : ℕ) : cfT a * (cfT 0 * cfT b) = cfT (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cfT, Matrix.mul_apply, Fin.sum_univ_two]

theorem mergePiece_holds : MergePiece := by
  intro U V a b
  have h : cfMat (U ++ a :: 0 :: b :: V) = cfMat (U ++ (a + b) :: V) := by
    simp only [cfMat_append, cfMat_cons, ← cfT_merge, Matrix.mul_assoc]
  rw [matPiece_holds (U ++ a :: 0 :: b :: V), matPiece_holds (U ++ (a + b) :: V), h]

lemma bd_max_le_pow (n : ℕ) : bd_max n ≤ 6 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [bd_max]
  | one => simp [bd_max]
  | more n ih1 ih2 =>
    have h1 : 6 ^ (n + 1) = 6 * 6 ^ n := by ring
    have h2 : 6 ^ (n + 2) = 36 * 6 ^ n := by ring
    simp only [bd_max]
    omega

theorem sizePiece_holds : SizePiece := fun w hw =>
  (bd_upper w hw).1.trans (bd_max_le_pow _)

theorem memPiece_holds : MemPiece := by
  intro A w hw0 hw h2
  obtain ⟨hpos, hcop, hval⟩ := bd_basic w fun x hx => (hw x hx).1
  have hm : 1 ≤ (bd_pair w).1 ∧ (bd_pair w).1 ≤ (bd_pair w).2 := by
    cases w with
    | nil => exact absurd rfl hw0
    | cons a l =>
      have hl := (bd_basic l fun x hx => (hw x (List.mem_cons_of_mem _ hx)).1).1
      have ha := (hw a List.mem_cons_self).1
      refine ⟨hl, ?_⟩
      change (bd_pair l).2 ≤ a * (bd_pair l).2 + (bd_pair l).1
      exact (Nat.le_mul_of_pos_left _ ha).trans (Nat.le_add_right _ _)
  have hlt : (bd_pair w).1 < (bd_pair w).2 := by
    refine lt_of_le_of_ne hm.2 fun h => ?_
    rw [h, Nat.coprime_self] at hcop
    omega
  exact ⟨(bd_pair w).1, hm.1, hlt, hcop, w, hw, hval.symm⟩

end IntegerRigidity.Supply
