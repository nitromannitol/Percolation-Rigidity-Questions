import RigidityZeroSets.Pieces
/-
A piece of the answer to the planar case of Problem 1.7 of Bou-Rabee, Cooperman and Dario:
in dimension two the printed statement is false.

The greedy choice of edges whose inside tiles are far apart: take a largest family of edges with
far apart inside tiles. Every edge is then close to one of the family, and only boundedly many
edges are close to a given one.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical

namespace RigidityZeroSets

open LatticeProb.Percolation Rigidity.External

/-- A finite set in which every element is close to at most `M` elements has a subfamily of
pairwise far elements with at least a proportion `1 / M` of the elements. -/
private lemma exists_far_subset {α : Type*} (I : Finset α) (R : α → α → Prop)
    (hrefl : ∀ a, R a a) (hsymm : ∀ a b, R a b → R b a) (M : ℕ)
    (hM : ∀ a ∈ I, (I.filter (R a)).card ≤ M) :
    ∃ J ⊆ I, I.card ≤ M * J.card ∧ ∀ a ∈ J, ∀ b ∈ J, a ≠ b → ¬ R a b := by
  set far : Finset α → Prop := fun J => ∀ a ∈ J, ∀ b ∈ J, a ≠ b → ¬ R a b with hfar
  obtain ⟨J, hJ, hmax⟩ := Finset.exists_max_image (I.powerset.filter far) Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset I, fun a ha => by simp at ha⟩⟩
  obtain ⟨hJI, hJfar⟩ := Finset.mem_filter.mp hJ
  rw [Finset.mem_powerset] at hJI
  have hcover : I ⊆ J.biUnion (fun a => I.filter (R a)) := by
    intro g hg
    rw [Finset.mem_biUnion]
    by_contra h
    push Not at h
    have hfarg : ∀ a ∈ J, ¬ R a g := fun a ha hR => h a ha (Finset.mem_filter.mpr ⟨hg, hR⟩)
    have hgJ : g ∉ J := fun hgJ => hfarg g hgJ (hrefl g)
    have hins : insert g J ∈ I.powerset.filter far := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hg hJI), ?_⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with h1 | h1 <;>
        rcases Finset.mem_insert.mp hb with h2 | h2
      · exact absurd (h1.trans h2.symm) hab
      · rw [h1]
        exact fun hR => hfarg b h2 (hsymm _ _ hR)
      · rw [h2]
        exact hfarg a h1
      · exact hJfar a h1 b h2 hab
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem hgJ] at this
    omega
  refine ⟨J, hJI, ?_, hJfar⟩
  calc I.card ≤ (J.biUnion (fun a => I.filter (R a))).card := Finset.card_le_card hcover
    _ ≤ J.card * M := Finset.card_biUnion_le_card_mul _ _ _ fun a ha => hM a (hJI ha)
    _ = M * J.card := mul_comm _ _

/-- At most four edges of the grid contain a given site. -/
private lemma card_edges_at (E : Finset (Sym2 (Vertex 2))) (v : Vertex 2)
    (hE : ∀ g ∈ E, g ∈ grid.edgeSet ∧ v ∈ g) : E.card ≤ 4 := by
  set N : Finset (Vertex 2) :=
    (Finset.univ : Finset (Fin 2)).image (fun k => v + LatticeProb.unit k)
      ∪ (Finset.univ : Finset (Fin 2)).image (fun k => v - LatticeProb.unit k) with hN
  have hcard : N.card ≤ 4 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 2)))
      (f := fun k => v + LatticeProb.unit k)
    have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 2)))
      (f := fun k => v - LatticeProb.unit k)
    simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
    omega
  have hsub : E ⊆ N.image (fun w => s(v, w)) := by
    intro g hg
    obtain ⟨hedge, hv⟩ := hE g hg
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
    rw [SimpleGraph.mem_edgeSet] at hedge
    obtain ⟨⟨k, hk⟩, -⟩ := hedge
    refine Finset.mem_image.mpr ⟨w, ?_, rfl⟩
    rw [hN, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases hk with hk | hk
    · exact Or.inl ⟨k, Finset.mem_univ _, hk.symm⟩
    · exact Or.inr ⟨k, Finset.mem_univ _, by rw [hk, add_sub_cancel_right]⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hcard)

theorem separatedSelection_holds : SeparatedSelection := by
  intro I i hI
  have hself : ∀ x : Vertex 2, linf x x = 0 := fun x => by simp [linf]
  have hcomm : ∀ x y : Vertex 2, linf x y = linf y x := fun x y => by
    simp [linf, abs_sub_comm]
  have hM : ∀ g ∈ I, (I.filter fun g' => linf (i g) (i g') ≤ 20).card ≤ 4 * 41 ^ 2 := by
    intro g _
    set B : Finset (Vertex 2) := Finset.Icc (fun k => i g k - 20) (fun k => i g k + 20) with hB
    have hBcard : B.card = 41 ^ 2 := by
      rw [hB, Pi.card_Icc, Fin.prod_univ_two, Int.card_Icc, Int.card_Icc]
      have h : ∀ a : ℤ, (a + 20 + 1 - (a - 20)).toNat = 41 := fun a => by omega
      rw [h, h, sq]
    have hmaps : ∀ g' ∈ I.filter (fun g' => linf (i g) (i g') ≤ 20), i g' ∈ B := by
      intro g' hg'
      have h := (Finset.mem_filter.mp hg').2
      rw [linf, max_le_iff, abs_le, abs_le] at h
      rw [hB, Finset.mem_Icc]
      refine ⟨fun k => ?_, fun k => ?_⟩ <;> fin_cases k <;> simp <;> omega
    rw [← hBcard]
    refine Finset.card_le_mul_card_image_of_maps_to hmaps 4 fun v _ => ?_
    refine card_edges_at _ v fun g' hg' => ?_
    obtain ⟨hg'I, hv⟩ := Finset.mem_filter.mp hg'
    obtain ⟨hg'I, -⟩ := Finset.mem_filter.mp hg'I
    exact ⟨(hI g' hg'I).1, hv ▸ (hI g' hg'I).2⟩
  obtain ⟨J, hJI, hcard, hfar⟩ := exists_far_subset I (fun g g' => linf (i g) (i g') ≤ 20)
    (fun g => by rw [hself]; norm_num) (fun g g' h => by rwa [hcomm]) (4 * 41 ^ 2)
    (fun g hg => by convert hM g hg)
  exact ⟨J, hJI, hcard, fun g hg g' hg' h => not_le.mp (hfar g hg g' hg' h)⟩

end RigidityZeroSets

#print axioms RigidityZeroSets.separatedSelection_holds
