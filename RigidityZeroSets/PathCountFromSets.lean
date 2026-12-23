import RigidityZeroSets.PathCountDefs
/-
The count of Step 4 once the disjoint connected sets are given: there are at most three paths for
each point where the Laplacian is not zero.

A path ends next to the support at a point `z`. If the Laplacian is not zero at `z`, the path is
paid for by `z`. Otherwise `z` has neighbours of both signs, and the planar count applies.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical

namespace RigidityZeroSets

open LatticeProb.Percolation Rigidity.External

/-- Neighbours in an open component are neighbours in the square grid. -/
private lemma grid_adj_of_componentGraph {ω : Configuration 2} (C : OpenComponent ω) {a b : C}
    (h : (componentGraph C).Adj a b) : grid.Adj a.val b.val := by
  obtain ⟨hnn, -⟩ := h
  exact ⟨hnn, rfl⟩

theorem countFromSets_holds : CountFromSets := by
  intro hT ω C v n P σ hP hfin hn E hE hE0 r β z x hβ hEβ hββ hadj hβ0 hz hzx hx
  obtain ⟨hPc, hPd, hPne, hPpos, hPneg⟩ := hP
  have hzinj : Function.Injective z := by
    intro k l h
    by_contra hne
    exact Finset.disjoint_left.mp (hββ hne) (hz k) (h ▸ hz l)
  set K₁ : Finset (Fin r) := Finset.univ.filter (fun k => z k ∈ sources C v) with hK₁
  set K₂ : Finset (Fin r) := Finset.univ.filter (fun k => z k ∉ sources C v) with hK₂
  have hsum : K₁.card + K₂.card = r := by
    rw [hK₁, hK₂, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  -- paths ending at a source
  have h1 : K₁.card ≤ (sources C v).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    refine Finset.card_le_card_of_injOn z (fun k hk => ?_) hzinj.injOn
    exact hfin.mem_toFinset.mpr (Finset.mem_filter.mp hk).2
  -- the other paths
  have h2 : 1 ≤ K₂.card → K₂.card + 2 ≤ 2 * n := by
    intro ht
    set e := K₂.equivFin.symm with he
    have hsign : ∀ k : Fin r, z k ∉ sources C v →
        (∃ y, (componentGraph C).Adj (z k) y ∧ 0 < v y) ∧
        ∃ y, (componentGraph C).Adj (z k) y ∧ v y < 0 := by
      intro k hk
      have hlap : componentLaplacian C v (z k) = 0 := not_not.mp hk
      have hvz : v (z k) = 0 := hβ0 k (z k) (hz k)
      have h0 : ∑ y ∈ (componentGraph C).neighborFinset (z k), v y = 0 := by
        unfold componentLaplacian at hlap
        simpa only [hvz, sub_zero] using hlap
      have hxm : x k ∈ (componentGraph C).neighborFinset (z k) :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (hzx k)
      constructor
      · obtain ⟨y, hy, hpos⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero v h0
          ⟨x k, hxm, hx k⟩
        exact ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mp hy, hpos⟩
      · obtain ⟨y, hy, hpos⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero (fun y => -v y)
          (by rw [Finset.sum_neg_distrib, h0, neg_zero]) ⟨x k, hxm, neg_ne_zero.mpr (hx k)⟩
        exact ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mp hy, neg_pos.mp hpos⟩
    refine hT n K₂.card E P σ (fun k => β (e k).val) hE hPc (fun k => hβ _) ?_ (fun k => hEβ _)
      ?_ hPd ?_ (fun k => hadj _) ?_ ?_ ht
    · intro j
      refine Finset.disjoint_left.mpr fun s hsE hsP => ?_
      obtain ⟨a, ha, hva⟩ := hPne j s hsP
      exact hva (hE0 a (ha ▸ hsE))
    · intro j k
      refine Finset.disjoint_left.mpr fun s hsP hsβ => ?_
      obtain ⟨a, ha, hva⟩ := hPne j s hsP
      exact hva (hβ0 _ a (ha ▸ hsβ))
    · intro k l h
      exact hββ fun hh => h (e.injective (Subtype.ext hh))
    · intro k
      obtain ⟨y, hzy, hy⟩ := (hsign _ (Finset.mem_filter.mp (e k).2).2).1
      obtain ⟨j, hj, hyj⟩ := hPpos y hy
      exact ⟨j, hj, (z (e k).val).val, hz _, y.val, hyj, grid_adj_of_componentGraph C hzy⟩
    · intro k
      obtain ⟨y, hzy, hy⟩ := (hsign _ (Finset.mem_filter.mp (e k).2).2).2
      obtain ⟨j, hj, hyj⟩ := hPneg y hy
      exact ⟨j, hj, (z (e k).val).val, hz _, y.val, hyj, grid_adj_of_componentGraph C hzy⟩
  rcases Nat.eq_zero_or_pos K₂.card with h | h
  · omega
  · have := h2 h
    omega

end RigidityZeroSets

#print axioms RigidityZeroSets.countFromSets_holds
