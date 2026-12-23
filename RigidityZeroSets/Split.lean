import RigidityZeroSets.Pieces
/-
Part of the planar case of Problem 1.7 of Bou-Rabee, Cooperman and Dario: in dimension two the
printed statement is false.

Here: a finitely supported function is the sum of its restrictions to the components of its support
at distance two, and each restriction has its Laplacian supported among the points where the
Laplacian of the whole function is not zero.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical

namespace RigidityZeroSets

open LatticeProb.Percolation

private lemma linf_comm' (a b : Vertex 2) : linf a b = linf b a := by
  simp [linf, abs_sub_comm]

private lemma linf_triangle' (a b c : Vertex 2) : linf a c ≤ linf a b + linf b c :=
  max_le ((abs_sub_le (a 0) (b 0) (c 0)).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((abs_sub_le (a 1) (b 1) (c 1)).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

private lemma linf_le_of_adj {ω : Configuration 2} (C : OpenComponent ω) (x y : C)
    (h : (componentGraph C).Adj x y) : linf x.val y.val ≤ 1 := by
  have h' : (openGraph ω).Adj x.val y.val := h
  obtain ⟨hn, -⟩ := h'
  have h1 := lattice_adj_iff_l1Dist.mp hn
  rw [latticeL1Dist, Fin.sum_univ_two] at h1
  exact max_le (by linarith [abs_nonneg (x.val 1 - y.val 1)])
    (by linarith [abs_nonneg (x.val 0 - y.val 0)])

/-- The splitting, on any component. -/
private lemma split_component {ω : Configuration 2} (C : OpenComponent ω) (v : C → ℝ)
    (hfin : (Function.support v).Finite) :
    ∃ (k : ℕ) (w : Fin k → C → ℝ), (∀ x, v x = ∑ i, w i x) ∧
      ∀ i, (Function.support (w i)).Finite ∧ (Function.support (w i)).Nonempty ∧
        ConnectedAtTwo (Subtype.val '' Function.support (w i)) ∧
        (∀ x, w i x ≠ 0 → w i x = v x) ∧
        (∀ x y, w i x ≠ 0 → v y ≠ 0 → linf x.val y.val ≤ 2 → w i y ≠ 0) ∧
        ∀ x, componentLaplacian C (w i) x ≠ 0 → componentLaplacian C v x ≠ 0 := by
  have : Finite (Function.support v) := hfin.to_subtype
  let G : SimpleGraph (Function.support v) :=
    SimpleGraph.fromRel fun a b => linf a.val.val b.val.val ≤ 2
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let piece : G.ConnectedComponent → C → ℝ := fun c x =>
    if ∃ h : v x ≠ 0, G.connectedComponentMk ⟨x, h⟩ = c then v x else 0
  have hne : ∀ c x, piece c x ≠ 0 ↔ ∃ h : v x ≠ 0, G.connectedComponentMk ⟨x, h⟩ = c := by
    intro c x
    simp only [piece]
    split_ifs with h
    · exact iff_of_true h.1 h
    · exact iff_of_false (by simp) h
  have hval : ∀ c x, piece c x ≠ 0 → piece c x = v x := fun c x h => by
    simp only [piece]
    exact if_pos ((hne c x).mp h)
  have htot : ∀ x, ∑ c, piece c x = v x := by
    intro x
    by_cases hx : v x = 0
    · rw [hx]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_contra h
      exact ((hne c x).mp h).1 hx
    · have h1 : piece (G.connectedComponentMk ⟨x, hx⟩) x ≠ 0 := (hne _ _).mpr ⟨hx, rfl⟩
      rw [Finset.sum_eq_single (G.connectedComponentMk ⟨x, hx⟩), hval _ _ h1]
      · intro c _ hc
        by_contra h
        obtain ⟨_, h2⟩ := (hne c x).mp h
        exact hc h2.symm
      · exact fun h => absurd (Finset.mem_univ _) h
  have hclose : ∀ a b : Function.support v, linf a.val.val b.val.val ≤ 2 →
      G.connectedComponentMk a = G.connectedComponentMk b := by
    intro a b h
    by_cases hab : a = b
    · rw [hab]
    · exact SimpleGraph.ConnectedComponent.sound
        (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hab, Or.inl h⟩))
  have near : ∀ c x, componentLaplacian C (piece c) x ≠ 0 →
      ∃ z, piece c z ≠ 0 ∧ linf x.val z.val ≤ 1 := by
    intro c x h
    unfold componentLaplacian at h
    obtain ⟨y, hy, hxy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    by_cases hx : piece c x = 0
    · rw [hx, sub_zero] at hxy
      exact ⟨y, hxy, linf_le_of_adj C x y ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)⟩
    · exact ⟨x, hx, by simp [linf]⟩
  have huniq : ∀ c c' x, componentLaplacian C (piece c) x ≠ 0 →
      componentLaplacian C (piece c') x ≠ 0 → c = c' := by
    intro c c' x h h'
    obtain ⟨z, hz, hxz⟩ := near c x h
    obtain ⟨z', hz', hxz'⟩ := near c' x h'
    obtain ⟨hz0, hzc⟩ := (hne c z).mp hz
    obtain ⟨hz0', hzc'⟩ := (hne c' z').mp hz'
    rw [← hzc, ← hzc']
    refine hclose _ _ ?_
    have := linf_triangle' z.val x.val z'.val
    rw [linf_comm' z.val x.val] at this
    exact this.trans (by omega)
  have hsum : ∀ x, componentLaplacian C v x = ∑ c, componentLaplacian C (piece c) x := by
    intro x
    unfold componentLaplacian
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => by rw [Finset.sum_sub_distrib, htot, htot]
  have hprop : ∀ c, (Function.support (piece c)).Finite ∧ (Function.support (piece c)).Nonempty ∧
      ConnectedAtTwo (Subtype.val '' Function.support (piece c)) ∧
      (∀ x, piece c x ≠ 0 → piece c x = v x) ∧
      (∀ x y, piece c x ≠ 0 → v y ≠ 0 → linf x.val y.val ≤ 2 → piece c y ≠ 0) ∧
      ∀ x, componentLaplacian C (piece c) x ≠ 0 → componentLaplacian C v x ≠ 0 := by
    intro c
    refine ⟨hfin.subset fun x hx => ((hne c x).mp hx).1, ?_, ?_, hval c, ?_, ?_⟩
    · obtain ⟨a, ha⟩ := Quot.exists_rep c
      exact ⟨a.val, (hne _ _).mpr ⟨a.2, ha⟩⟩
    · have chain : ∀ p q : Function.support v, Relation.ReflTransGen G.Adj p q →
          G.connectedComponentMk p = c →
          Relation.ReflTransGen
            (fun a b => b ∈ Subtype.val '' Function.support (piece c) ∧ linf a b ≤ 2)
            p.val.val q.val.val := by
        intro p q h hp
        induction h with
        | refl => exact .refl
        | @tail m n hpm hmn ih =>
          refine ih.tail ⟨⟨n.val, (hne _ _).mpr ⟨n.2, ?_⟩, rfl⟩, ?_⟩
          · rw [← hp]
            exact (SimpleGraph.ConnectedComponent.sound
              ((SimpleGraph.reachable_iff_reflTransGen _ _).mpr (hpm.tail hmn))).symm
          · rcases (SimpleGraph.fromRel_adj _ _ _).mp hmn with ⟨-, h | h⟩
            · exact h
            · rw [linf_comm']
              exact h
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨ha0, hac⟩ := (hne c a).mp ha
      obtain ⟨hb0, hbc⟩ := (hne c b).mp hb
      exact chain ⟨a, ha0⟩ ⟨b, hb0⟩ ((SimpleGraph.reachable_iff_reflTransGen _ _).mp
        (SimpleGraph.ConnectedComponent.exact (hac.trans hbc.symm))) hac
    · intro x y hx hy hxy
      obtain ⟨hx0, hxc⟩ := (hne c x).mp hx
      exact (hne c y).mpr ⟨hy, (hclose ⟨x, hx0⟩ ⟨y, hy⟩ hxy).symm.trans hxc⟩
    · intro x h
      rw [hsum, Finset.sum_eq_single c]
      · exact h
      · intro c' _ hc'
        by_contra h'
        exact hc' (huniq c' c x h' h)
      · exact fun h => absurd (Finset.mem_univ _) h
  let e := (Fintype.equivFin G.ConnectedComponent).symm
  exact ⟨_, fun i => piece (e i), fun x => by rw [Equiv.sum_comp e (fun c => piece c x), htot],
    fun i => hprop (e i)⟩

/-- A finitely supported function splits along the components of its support at distance two, and
each part has its sources among those of the whole. -/
theorem splitAtTwo_holds : SplitAtTwo :=
  fun _ hu v hfin => split_component (uniqueInfiniteComponent hu) v hfin

end RigidityZeroSets
