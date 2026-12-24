/-
The path of cubes in each of the four boxes of the folded bridge: through all cubes of side 120 of
a box, one step to a neighbouring cube at a time, from the cube next to the central square. The
result is about Problem 1.4.
-/
import IntegerRigidity.BridgeCubes

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BridgePaths

open IntegerRigidity BridgeCut LatticeProb.Percolation

theorem cubePathPart (d : ℕ) : CubePathPart d := by
  intro hd
  refine ⟨(1 / 240 : ℝ) ^ d, by positivity, 1000, fun K hK j => ?_⟩
  set n : Fin d → ℕ := fun i =>
    if i.val = 0 then (K - 10) / 120 else if i.val = 1 then (K - 10) / 120 - 1
      else (K + 50) / 120 with hndef
  have hn : ∀ i, 0 < n i := by
    intro i
    simp only [hndef]
    split_ifs <;> omega
  have hnK : ∀ i, K ≤ 240 * n i := by
    intro i
    simp only [hndef]
    split_ifs <;> omega
  obtain ⟨cells, hhead, hnd, hch, hlt, hlen⟩ := exists_cellPath d n hn
  set σ : Fin d → ℤ := fun i =>
    if i.val = 0 then sx j else if i.val = 1 then sy j else 1 with hσ
  have hsx : sx j = 1 ∨ sx j = -1 := by fin_cases j <;> simp [sx]
  have hsy : sy j = 1 ∨ sy j = -1 := by fin_cases j <;> simp [sy]
  have hσ1 : ∀ i, σ i = 1 ∨ σ i = -1 := by
    intro i
    simp only [hσ]
    split_ifs
    exacts [hsx, hsy, Or.inl rfl]
  set f : (Fin d → ℕ) → Vertex d := fun m i => firstCube d j i + 120 * σ i * (m i : ℤ) with hf
  have hinj : Function.Injective f := by
    intro a b h
    funext i
    have h' := congrFun h i
    simp only [hf] at h'
    rcases hσ1 i with e | e <;> rw [e] at h' <;> omega
  refine ⟨cells.map f, ?_, hnd.map hinj, ?_, ?_, ?_⟩
  · rw [List.head?_map, hhead]
    simp only [Option.map_some, Option.some.injEq, hf]
    funext i
    simp
  · rw [List.isChain_map]
    refine hch.imp fun a b h => ?_
    obtain ⟨k, hk, h⟩ := h
    have key : ∀ s : ℤ, (b k : ℤ) = a k + s → σ k * s = 1 ∨ σ k * s = -1 →
        f b = f a + (120 : ℤ) • eVec d k.val ∨ f b = f a - (120 : ℤ) • eVec d k.val := by
      intro s hs hσs
      have e : ∀ i, f b i = f a i + 120 * (σ k * s) * eVec d k.val i := by
        intro i
        by_cases hi : i = k
        · subst hi
          have : eVec d i.val i = 1 := by simp [eVec]
          simp only [hf, this, hs]
          ring
        · have : eVec d k.val i = 0 := by
            simp [eVec, Fin.val_inj, hi]
          simp only [hf, this, h i hi]
          ring
      rcases hσs with h1 | h1
      · left
        funext i
        rw [e i, h1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      · right
        funext i
        rw [e i, h1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
    refine ⟨k.val, k.isLt, ?_⟩
    rcases hk with hk | hk
    · exact key 1 (by omega) (by rcases hσ1 k with e | e <;> simp [e])
    · exact key (-1) (by omega) (by rcases hσ1 k with e | e <;> simp [e])
  · intro a ha x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ha
    have hm' := hlt m hm
    have hcx : ∀ (k : ℕ) (hk : k < d), coord x k = x ⟨k, hk⟩ := fun k hk => by
      simp [coord, hk]
    have h0 := hx ⟨0, by omega⟩
    have h1 := hx ⟨1, by omega⟩
    have m0 := hm' ⟨0, by omega⟩
    have m1 := hm' ⟨1, by omega⟩
    have e0 : n ⟨0, by omega⟩ = (K - 10) / 120 := by simp [hndef]
    have e1 : n ⟨1, by omega⟩ = (K - 10) / 120 - 1 := by simp [hndef]
    rw [e0] at m0
    rw [e1] at m1
    refine ⟨?_, ?_, ?_, ?_, fun i hi => ?_⟩
    · rw [hcx 0 (by omega)]
      simp only [hf, hσ, firstCube, pt, if_true] at h0
      rcases hsx with e | e <;> simp only [e, if_true] at h0 ⊢ <;> norm_num at h0 ⊢ <;> omega
    · rw [hcx 0 (by omega)]
      simp only [hf, hσ, firstCube, pt, if_true] at h0
      rcases hsx with e | e <;> simp only [e, if_true] at h0 ⊢ <;> norm_num at h0 ⊢ <;> omega
    · rw [hcx 1 (by omega)]
      simp only [hf, hσ, firstCube, pt, one_ne_zero, if_true, if_false] at h1
      rcases hsy with e | e <;> simp only [e, if_true] at h1 ⊢ <;> norm_num at h1 ⊢ <;> omega
    · rw [hcx 1 (by omega)]
      simp only [hf, hσ, firstCube, pt, one_ne_zero, if_true, if_false] at h1
      rcases hsy with e | e <;> simp only [e, if_true] at h1 ⊢ <;> norm_num at h1 ⊢ <;> omega
    · have h := hx i
      have mi := hm' i
      have h0' : i.val ≠ 0 := by omega
      have h1' : i.val ≠ 1 := by omega
      have ei : n i = (K + 50) / 120 := by simp [hndef, h0', h1']
      rw [ei] at mi
      have ec : firstCube d j i = -60 := by simp [firstCube, pt, h0', h1']
      have es : σ i = 1 := by simp [hσ, h0', h1']
      simp only [hf, ec, es] at h
      omega
  · rw [List.length_map, hlen, Nat.cast_prod]
    have e : (1 / 240 : ℝ) ^ d * (K : ℝ) ^ d = ∏ _i : Fin d, (K : ℝ) / 240 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow]
      ring
    rw [e]
    refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
    have h : (K : ℝ) ≤ 240 * (n i : ℝ) := by exact_mod_cast hnK i
    linarith

end BridgePaths
