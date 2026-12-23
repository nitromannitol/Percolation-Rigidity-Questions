import RigidityZeroSets.Pieces
/-
A piece of the answer to the planar case of Problem 1.7 of Bou-Rabee, Cooperman and Dario:
in dimension two the printed statement is false.

In a graph of bounded degree the number of connected sets of `s` sites through a given site grows
at most exponentially in `s`: such a set is the support of a walk from the site of length less
than `2 s`, and there are few such walks.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical

namespace RigidityZeroSets

variable {V : Type} (G : SimpleGraph V) [G.LocallyFinite]

/-- The lists of sites of all walks from `v` of length at most `n`, and possibly more. -/
private noncomputable def walkLists : ℕ → V → Finset (List V)
  | 0, v => {[v]}
  | n + 1, v =>
      insert [v] ((G.neighborFinset v).biUnion fun w => (walkLists n w).image (List.cons v))

private lemma card_walkLists (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) :
    ∀ (n : ℕ) (v : V), (walkLists G n v).card ≤ (Δ + 1) ^ n := by
  intro n
  induction n with
  | zero => intro v; simp [walkLists]
  | succ n ih =>
    intro v
    have h : ((G.neighborFinset v).biUnion
        fun w => (walkLists G n w).image (List.cons v)).card ≤ Δ * (Δ + 1) ^ n := by
      refine (Finset.card_biUnion_le_card_mul _ _ ((Δ + 1) ^ n) fun w _ => ?_).trans ?_
      · exact Finset.card_image_le.trans (ih w)
      · rw [G.card_neighborFinset_eq_degree]
        exact Nat.mul_le_mul_right _ (hΔ v)
    have h1 : 1 ≤ (Δ + 1) ^ n := Nat.one_le_pow _ _ (Nat.succ_pos _)
    rw [walkLists, pow_succ, mul_comm _ (Δ + 1), add_mul, one_mul]
    exact (Finset.card_insert_le _ _).trans (by omega)

private lemma support_mem_walkLists {u w : V} (p : G.Walk u w) :
    ∀ n : ℕ, p.length ≤ n → p.support ∈ walkLists G n u := by
  induction p with
  | nil =>
    intro n _
    cases n with
    | zero => simp [walkLists]
    | succ n => simp [walkLists]
  | @cons a b c h p ih =>
    intro n hn
    rw [SimpleGraph.Walk.length_cons] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [walkLists, SimpleGraph.Walk.support_cons]
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨b, ?_, ?_⟩)
    · rwa [SimpleGraph.mem_neighborFinset]
    · exact Finset.mem_image_of_mem _ (ih m (by omega))

omit [G.LocallyFinite] in
/-- In a connected set of sites, a proper nonempty part has a neighbour outside it. -/
private lemma exists_adj_leaving {Γ : Finset V} (hΓ : (G.induce (↑Γ : Set V)).Connected)
    (A : Set V) {a b : V} (ha : a ∈ Γ) (hb : b ∈ Γ) (haA : a ∈ A) (hbA : b ∉ A) :
    ∃ x y, G.Adj x y ∧ x ∈ A ∧ y ∈ Γ ∧ y ∉ A := by
  obtain ⟨p⟩ := hΓ.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {z | z.val ∈ A} haA hbA
  exact ⟨d.fst.val, d.snd.val, d.adj, h1, d.snd.property, h2⟩

omit [G.LocallyFinite] in
/-- A connected set of sites through `v` contains closed walks from `v` of length at most `2 k`
through more than `k` of its sites, as long as it has that many. -/
private lemma exists_closed_walk {Γ : Finset V} (hΓ : (G.induce (↑Γ : Set V)).Connected) {v : V}
    (hv : v ∈ Γ) :
    ∀ k : ℕ, k < Γ.card → ∃ p : G.Walk v v,
      p.length ≤ 2 * k ∧ p.support.toFinset ⊆ Γ ∧ k < p.support.toFinset.card := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨.nil, by simp, by simpa using hv, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨p, hlen, hsub, hcard⟩ := ih (by omega)
    by_cases hbig : k + 1 < p.support.toFinset.card
    · exact ⟨p, by omega, hsub, hbig⟩
    obtain ⟨b, hb, hbp⟩ : ∃ b ∈ Γ, b ∉ p.support := by
      by_contra h
      push Not at h
      have : Γ ⊆ p.support.toFinset := fun b hb => List.mem_toFinset.mpr (h b hb)
      have h1 := Finset.card_le_card this
      omega
    obtain ⟨x, y, hxy, hx, hy, hyp⟩ := exists_adj_leaving G hΓ {z | z ∈ p.support} hv hb
      p.start_mem_support hbp
    have hx' : x ∈ p.support := hx
    set q : G.Walk v v := (p.takeUntil x hx').append
      (.cons hxy (.cons hxy.symm (p.dropUntil x hx'))) with hq
    have hspec := p.take_spec hx'
    have hmem : ∀ z, z ∈ p.support → z ∈ q.support := by
      intro z hz
      rw [← hspec, SimpleGraph.Walk.mem_support_append_iff] at hz
      rw [hq, SimpleGraph.Walk.mem_support_append_iff]
      refine hz.imp id fun h => ?_
      rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    have hyq : y ∈ q.support := by
      rw [hq, SimpleGraph.Walk.mem_support_append_iff]
      right
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
    have hqsub : ∀ z ∈ q.support, z = y ∨ z ∈ p.support := by
      intro z hz
      rw [hq, SimpleGraph.Walk.mem_support_append_iff] at hz
      rcases hz with hz | hz
      · exact Or.inr (p.support_takeUntil_subset_support hx' hz)
      · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.mem_cons,
          List.mem_cons] at hz
        rcases hz with rfl | rfl | hz
        · exact Or.inr hx'
        · exact Or.inl rfl
        · exact Or.inr (p.support_dropUntil_subset_support hx' hz)
    refine ⟨q, ?_, ?_, ?_⟩
    · have h := congrArg SimpleGraph.Walk.length hspec
      rw [SimpleGraph.Walk.length_append] at h
      rw [hq, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_cons]
      omega
    · intro z hz
      rcases hqsub z (List.mem_toFinset.mp hz) with rfl | h
      · exact hy
      · exact hsub (List.mem_toFinset.mpr h)
    · have hins : insert y p.support.toFinset ⊆ q.support.toFinset := by
        refine Finset.insert_subset (List.mem_toFinset.mpr hyq) fun z hz => ?_
        exact List.mem_toFinset.mpr (hmem z (List.mem_toFinset.mp hz))
      have h := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem (by simpa using hyp)] at h
      omega

theorem connectedSetCount_holds : ConnectedSetCount := by
  intro Δ
  refine ⟨(Δ + 1) ^ 2, fun V G _ hΔ s v => ?_⟩
  have hsub : {Γ : Finset V | v ∈ Γ ∧ Γ.card = s ∧ (G.induce (↑Γ : Set V)).Connected}
      ⊆ ↑((walkLists G (2 * s) v).image List.toFinset) := by
    rintro Γ ⟨hv, hs, hΓ⟩
    have hpos : 0 < Γ.card := Finset.card_pos.mpr ⟨v, hv⟩
    obtain ⟨p, hlen, hpΓ, hcard⟩ := exists_closed_walk G hΓ hv (Γ.card - 1) (by omega)
    have heq : p.support.toFinset = Γ := Finset.eq_of_subset_of_card_le hpΓ (by omega)
    rw [Finset.coe_image]
    exact ⟨p.support, support_mem_walkLists G p (2 * s) (by omega), heq⟩
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, ← pow_mul]
  exact Finset.card_image_le.trans (card_walkLists G Δ hΔ _ v)

end RigidityZeroSets

#print axioms RigidityZeroSets.connectedSetCount_holds
