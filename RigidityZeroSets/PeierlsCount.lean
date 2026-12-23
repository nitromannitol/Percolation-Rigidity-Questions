import RigidityZeroSets.PeierlsDefs
/-
A piece of the answer to the planar case of Problem 1.7 of Bou-Rabee, Cooperman and Dario:
in dimension two the printed statement is false.

The combinatorial parts of Step 1: residue classes of tiles, the number of bad tiles on a
contour on which the property fails, and the number of contours near the origin.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical

namespace RigidityZeroSets

open LatticeProb.Percolation Rigidity.External

/-! ## Tiles -/

/-- **B3d.** -/
theorem residueClass_holds : ResidueClass := by
  intro T
  set f : Vertex 2 → ℤ × ℤ := fun i => (i 0 % 25, i 1 % 25) with hf
  set t : Finset (ℤ × ℤ) := Finset.Ico (0 : ℤ) 25 ×ˢ Finset.Ico (0 : ℤ) 25 with ht
  have htcard : t.card = 625 := by
    rw [ht, Finset.card_product, Int.card_Ico]
    rfl
  have hmaps : ∀ i ∈ T, f i ∈ t := by
    intro i _
    simp only [hf, ht, Finset.mem_product, Finset.mem_Ico]
    omega
  obtain ⟨y, -, hmax⟩ := Finset.exists_max_image t (fun y => (T.filter fun i => f i = y).card)
    (Finset.card_pos.mp (by omega))
  refine ⟨T.filter fun i => f i = y, Finset.filter_subset _ _, ?_, ?_⟩
  · rw [Finset.card_eq_sum_card_fiberwise hmaps, ← htcard, ← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ hmax
  · intro i hi i' hi' hne
    have h := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hi').2.symm
    simp only [hf, Prod.mk.injEq] at h
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
    unfold linf
    rw [lt_max_iff, lt_abs, lt_abs]
    fin_cases k
    · change i 0 ≠ i' 0 at hk
      omega
    · change i 1 ≠ i' 1 at hk
      omega

/-- The four edges of the grid at a site. -/
private def edgesAt (i : Vertex 2) : Finset (Sym2 (Vertex 2)) :=
  (Finset.univ : Finset (Fin 2 × Bool)).image fun q =>
    s(i, if q.2 then i + LatticeProb.unit q.1 else i - LatticeProb.unit q.1)

private lemma card_edgesAt (i : Vertex 2) : (edgesAt i).card ≤ 4 :=
  Finset.card_image_le.trans (by simp)

private lemma mem_edgesAt {g : Sym2 (Vertex 2)} (hg : g ∈ grid.edgeSet) {i : Vertex 2}
    (hi : i ∈ g) : g ∈ edgesAt i := by
  obtain ⟨j, rfl⟩ := Sym2.mem_iff_exists.mp hi
  obtain ⟨⟨m, hm | hm⟩, -⟩ := (SimpleGraph.mem_edgeSet grid).mp hg
  · refine Finset.mem_image.mpr ⟨(m, true), Finset.mem_univ _, ?_⟩
    simp [hm]
  · refine Finset.mem_image.mpr ⟨(m, false), Finset.mem_univ _, ?_⟩
    simp [hm]

private lemma card_toFinset_le_two (g : Sym2 (Vertex 2)) : g.toFinset.card ≤ 2 := by
  induction g using Sym2.inductionOn with
  | hf a b =>
    rw [Sym2.toFinset_mk_eq]
    exact Finset.card_le_two

/-- **B3e.** -/
theorem manyBadTiles_holds : ManyBadTiles := by
  intro Γ good hΓ hfail
  refine ⟨?_, ?_⟩
  · refine Finset.card_biUnion_le.trans ?_
    rw [mul_comm, ← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun g _ => card_toFinset_le_two g
  set bad := (tilesOf Γ).filter fun i => ¬ good i with hbad
  set B := Γ.filter fun g => ¬ ∀ i ∈ g, good i with hB
  have hsplit : (Γ.filter fun g => ∀ i ∈ g, good i).card + B.card = Γ.card :=
    Finset.card_filter_add_card_filter_not _
  have hsub : B ⊆ bad.biUnion edgesAt := by
    intro g hg
    rw [hB, Finset.mem_filter] at hg
    obtain ⟨hg, hnot⟩ := hg
    push Not at hnot
    obtain ⟨i, hi, hi'⟩ := hnot
    refine Finset.mem_biUnion.mpr ⟨i, ?_, mem_edgesAt (hΓ hg) hi⟩
    rw [hbad, Finset.mem_filter]
    exact ⟨Finset.mem_biUnion.mpr ⟨g, hg, Sym2.mem_toFinset.mpr hi⟩, hi'⟩
  have h4 : B.card ≤ bad.card * 4 :=
    (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _ fun i _ =>
      card_edgesAt i)
  omega

/-! ## Contours -/

private lemma card_square (a : Vertex 2) (r : ℕ) :
    (Finset.Icc (fun k => a k - r) (fun k => a k + r)).card = (2 * r + 1) ^ 2 := by
  have h : ∀ k : Fin 2, (a k + r + 1 - (a k - r)).toNat = 2 * r + 1 := fun k => by omega
  simp only [Pi.card_Icc, Int.card_Icc, h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **B3g.** -/
theorem coarseGraphBounded_holds : CoarseGraphBounded := by
  refine ⟨(9 + 1).choose 2, fun g => ?_⟩
  set a := g.out.1 with ha
  set S := Finset.Icc (fun k => a k - (1 : ℕ)) (fun k => a k + (1 : ℕ)) with hS
  refine ⟨S.sym2, ?_, fun g' h => ?_⟩
  · rw [Finset.card_sym2, hS, card_square]
    norm_num
  · rw [Finset.mem_sym2_iff]
    intro b hb
    have h1 := h.2.2.2 a (Sym2.out_fst_mem g) b hb
    unfold linf at h1
    rw [max_le_iff, abs_le, abs_le] at h1
    rw [hS, Finset.mem_Icc]
    refine ⟨fun k => ?_, fun k => ?_⟩ <;> fin_cases k
    · show a 0 - ((1 : ℕ) : ℤ) ≤ b 0
      omega
    · show a 1 - ((1 : ℕ) : ℤ) ≤ b 1
      omega
    · show b 0 ≤ a 0 + ((1 : ℕ) : ℤ)
      omega
    · show b 1 ≤ a 1 + ((1 : ℕ) : ℤ)
      omega

/-- **B3h.** -/
theorem startEdgesCount_holds : StartEdgesCount := by
  intro s hs
  set S := Finset.Icc (fun k => (0 : Vertex 2) k - (30 * s : ℕ))
    (fun k => (0 : Vertex 2) k + (30 * s : ℕ)) with hS
  refine ⟨S.biUnion edgesAt, ?_, ?_⟩
  · have h1 : (S.biUnion edgesAt).card ≤ S.card * 4 :=
      Finset.card_biUnion_le_card_mul _ _ _ fun i _ => card_edgesAt i
    rw [hS, card_square] at h1
    have h2 : (2 * (30 * s) + 1) ^ 2 ≤ (61 * s) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : (61 * s) ^ 2 = 3721 * s ^ 2 := by ring
    rw [hS]
    omega
  · rintro g hg ⟨i, hi, hfar⟩
    refine Finset.mem_biUnion.mpr ⟨i, ?_, mem_edgesAt hg hi⟩
    unfold linf at hfar
    rw [max_le_iff, abs_le, abs_le] at hfar
    simp only [Pi.zero_apply] at hfar
    rw [hS, Finset.mem_Icc]
    refine ⟨fun k => ?_, fun k => ?_⟩ <;> fin_cases k
    · show (0 : ℤ) - ((30 * s : ℕ) : ℤ) ≤ i 0
      omega
    · show (0 : ℤ) - ((30 * s : ℕ) : ℤ) ≤ i 1
      omega
    · show i 0 ≤ (0 : ℤ) + ((30 * s : ℕ) : ℤ)
      omega
    · show i 1 ≤ (0 : ℤ) + ((30 * s : ℕ) : ℤ)
      omega

/-- **B3i.** -/
theorem contoursOfSize_holds : ContoursOfSize := by
  intro hb hstart hcount
  obtain ⟨Δ, hΔ⟩ := hb
  choose N hNcard hN using hΔ
  have hfin : ∀ g, (coarseGraph.neighborSet g).Finite := fun g =>
    (N g).finite_toSet.subset fun g' h => hN g g' h
  letI : coarseGraph.LocallyFinite := fun g => (hfin g).fintype
  have hdeg : ∀ g, coarseGraph.degree g ≤ Δ := fun g => by
    refine (Finset.card_le_card fun g' h => ?_).trans (hNcard g)
    exact hN g g' ((coarseGraph.mem_neighborFinset g g').mp h)
  obtain ⟨C₀, hC₀⟩ := hcount Δ
  refine ⟨20000, C₀, fun s hs => ?_⟩
  obtain ⟨E, hEcard, hE⟩ := hstart s hs
  have h := fun g => hC₀ (Sym2 (Vertex 2)) coarseGraph hdeg s g
  refine ⟨E.biUnion fun g => (h g).1.toFinset, ?_, ?_⟩
  · refine (Finset.card_biUnion_le_card_mul _ _ (C₀ ^ s) fun g _ => ?_).trans
      (Nat.mul_le_mul_right _ hEcard)
    rw [← Set.ncard_eq_toFinset_card _ (h g).1]
    exact (h g).2
  · rintro Γ hsize hsubset hconn ⟨g, hg, hnear⟩
    refine Finset.mem_biUnion.mpr ⟨g, hE g (hsubset hg) hnear, ?_⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨hg, hsize, hconn⟩

end RigidityZeroSets

#print axioms RigidityZeroSets.residueClass_holds
#print axioms RigidityZeroSets.manyBadTiles_holds
#print axioms RigidityZeroSets.coarseGraphBounded_holds
#print axioms RigidityZeroSets.startEdgesCount_holds
#print axioms RigidityZeroSets.contoursOfSize_holds
