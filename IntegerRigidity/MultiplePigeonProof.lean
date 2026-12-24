/-
The pigeonhole step of Theorem 3.A, modulo `N`. There are `2 ^ (k - 1)` lists of length `k`
with entries in `{1, 2}` that end in `2`, and at most `N ^ 2 ≤ 2 ^ (k - 2)` pairs of residues.
-/
import IntegerRigidity.MultiplePigeon

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntegerRigidity.Supply

open BridgeCut

theorem pigeonPiece_holds : PigeonPiece := by
  intro k N hk hN hNk
  -- `L f` has the digits chosen by `f`, followed by `2`.
  let L : (Fin (k - 1) → Bool) → List ℕ :=
    fun f => List.ofFn (fun i => if f i then 2 else 1) ++ [2]
  have hL : ∀ f, OneTwo (L f) := by
    intro f
    refine ⟨fun x hx => ?_, by simp [L]⟩
    rcases List.mem_append.1 hx with h | h
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
      cases f i <;> simp
    · exact Or.inr (List.mem_singleton.1 h)
  have hlen : ∀ f, (L f).length = k := by
    intro f
    simp [L]
    omega
  have hinj : Function.Injective L := by
    intro f g h
    have h' := List.ofFn_injective (List.append_cancel_right h)
    funext i
    have hi := congrFun h' i
    revert hi
    cases f i <;> cases g i <;> simp
  have hN0 : 0 < N := by omega
  let r : (Fin (k - 1) → Bool) → Fin N × Fin N := fun f =>
    (⟨(bd_pair (L f)).1 % N, Nat.mod_lt _ hN0⟩, ⟨(bd_pair (L f)).2 % N, Nat.mod_lt _ hN0⟩)
  have hcard : Fintype.card (Fin N × Fin N) < Fintype.card (Fin (k - 1) → Bool) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    calc N * N ≤ 2 ^ ((k - 2) / 2) * 2 ^ ((k - 2) / 2) := Nat.mul_le_mul hNk hNk
      _ = 2 ^ ((k - 2) / 2 + (k - 2) / 2) := (pow_add _ _ _).symm
      _ < 2 ^ (k - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨f, g, hfg, h⟩ := Fintype.exists_ne_map_eq_of_card_lt r hcard
  simp only [r, Prod.mk.injEq, Fin.mk.injEq] at h
  exact ⟨L f, L g, hL f, hL g, hlen f, hlen g, hinj.ne hfg, h.1, h.2⟩


end IntegerRigidity.Supply
