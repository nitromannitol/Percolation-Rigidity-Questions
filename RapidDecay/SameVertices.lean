/-
Closing an open bond on which a corrected plane is not constant leaves the vertex set of the
infinite cluster unchanged (piece S5). If the ends of the
bond were no longer connected, the side of one end would be finite, and summing the Laplacian of
the plane over it leaves only the difference across the bond.
-/
import RapidDecay.PotentialUnique

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology Classical

namespace RigidityDecay

open LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d}

/-- Changing an open bond closes it: the open graph loses exactly that edge. -/
theorem openGraph_flipBond_of_adj (a : Vertex d) (i : Fin d)
    (hopen : (openGraph ω).Adj a (a + Pi.single i 1)) :
    openGraph (flipBond ω (dirBond a i)) =
      (openGraph ω).deleteEdges {s(a, a + Pi.single i 1)} := by
  have hb : ω (dirBond a i) = true := by
    obtain ⟨hlat, ht⟩ := hopen
    exact ht
  ext x y
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxy, ht⟩
    by_cases hc : bondOfAdjacent hxy = dirBond a i
    · rw [hc] at ht
      simp [flipBond, hb] at ht
    · refine ⟨⟨hxy, ?_⟩, fun hs => hc (Subtype.ext hs)⟩
      simpa [flipBond, hc] using ht
  · rintro ⟨⟨hxy, ht⟩, hs⟩
    have hc : bondOfAdjacent hxy ≠ dirBond a i := fun h => hs (congrArg Subtype.val h)
    exact ⟨hxy, by simpa [flipBond, hc] using ht⟩

/-- A walk of `G` starting in the set of vertices reachable from `a` or `b` after the edge
`s(a, b)` is deleted stays in that set. -/
theorem reachable_or_of_deleteEdges {V : Type*} (G : SimpleGraph V) (a b x : V)
    (hx : G.Reachable a x) :
    (G.deleteEdges {s(a, b)}).Reachable a x ∨ (G.deleteEdges {s(a, b)}).Reachable b x := by
  have hw : ∀ (u v : V) (_ : G.Walk u v),
      (G.deleteEdges {s(a, b)}).Reachable a u ∨ (G.deleteEdges {s(a, b)}).Reachable b u →
      (G.deleteEdges {s(a, b)}).Reachable a v ∨ (G.deleteEdges {s(a, b)}).Reachable b v := by
    intro u v w
    induction w with
    | nil => exact id
    | @cons u v w h _ ih =>
      intro hu
      apply ih
      by_cases hs : s(u, v) = s(a, b)
      · rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr (h2 ▸ SimpleGraph.Reachable.refl _)
        · exact Or.inl (h2 ▸ SimpleGraph.Reachable.refl _)
      · have hadj : (G.deleteEdges {s(a, b)}).Adj u v := by
          rw [SimpleGraph.deleteEdges_adj]
          exact ⟨h, by simpa using hs⟩
        exact hu.imp (fun r => r.trans hadj.reachable) (fun r => r.trans hadj.reachable)
  obtain ⟨w⟩ := hx
  exact hw a x w (Or.inl (SimpleGraph.Reachable.refl _))

/-- The differences along the edges inside a finite set add up to zero. -/
theorem sum_inner_differences (C : OpenComponent ω) (l : C → ℝ) (F : Finset C) :
    ∑ x ∈ F, ∑ y ∈ ((componentGraph C).neighborFinset x).filter (· ∈ F), (l y - l x) = 0 := by
  have hswap : ∑ x ∈ F, ∑ y ∈ ((componentGraph C).neighborFinset x).filter (· ∈ F), l y
      = ∑ x ∈ F, ∑ y ∈ ((componentGraph C).neighborFinset x).filter (· ∈ F), l x := by
    refine Finset.sum_comm' fun x y => ?_
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hx, hxy, hy⟩
      exact ⟨⟨hxy.symm, hx⟩, hy⟩
    · rintro ⟨⟨hyx, hx⟩, hy⟩
      exact ⟨hx, hyx.symm, hy⟩
  simp only [Finset.sum_sub_distrib]
  rw [hswap, sub_self]

/-- If `F` is a finite set which only the edge from `a` to `b` leaves, then a harmonic function
takes the same value at `a` and `b`. -/
theorem eq_of_single_exit (C : OpenComponent ω) (l : C → ℝ)
    (hl : ∀ x, componentLaplacian C l x = 0) (F : Finset C) (a b : C) (ha : a ∈ F) (hb : b ∉ F)
    (hab : (componentGraph C).Adj a b)
    (hexit : ∀ x ∈ F, ∀ y, (componentGraph C).Adj x y → y ∉ F → x = a ∧ y = b) : l a = l b := by
  have hsplit : ∀ x ∈ F, componentLaplacian C l x
      = ∑ y ∈ ((componentGraph C).neighborFinset x).filter (· ∈ F), (l y - l x)
        + (if x = a then l b - l a else 0) := by
    intro x hx
    unfold componentLaplacian
    rw [← Finset.sum_filter_add_sum_filter_not ((componentGraph C).neighborFinset x) (· ∈ F)]
    congr 1
    split_ifs with h
    · subst h
      have : ((componentGraph C).neighborFinset x).filter (fun y => y ∉ F) = {b} := by
        ext y
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨hxy, hy⟩
          exact (hexit x hx y hxy hy).2
        · rintro rfl
          exact ⟨hab, hb⟩
      rw [this, Finset.sum_singleton]
    · refine Finset.sum_eq_zero fun y hy => ?_
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy
      exact absurd (hexit x hx y hy.1 hy.2).1 h
  have htot : ∑ x ∈ F, componentLaplacian C l x = 0 := Finset.sum_eq_zero fun x _ => hl x
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, sum_inner_differences,
    Finset.sum_ite_eq' F a, if_pos ha, zero_add] at htot
  exact (sub_eq_zero.mp htot).symm

/-- If a harmonic function differs across an open edge `ab` of the component, and the side of `a`
after deleting the edge is finite, then `b` is on that side. -/
theorem reachable_of_finite_side (C : OpenComponent ω) (l : C → ℝ)
    (hl : ∀ x, componentLaplacian C l x = 0) (a b : C)
    (hab : (openGraph ω).Adj a.val b.val) (hne : l a ≠ l b)
    (hfin : {x : Vertex d |
      ((openGraph ω).deleteEdges {s(a.val, b.val)}).Reachable a.val x}.Finite) :
    ((openGraph ω).deleteEdges {s(a.val, b.val)}).Reachable a.val b.val := by
  by_contra hcon
  have hFfin : {x : C |
      ((openGraph ω).deleteEdges {s(a.val, b.val)}).Reachable a.val x.val}.Finite :=
    Set.Finite.preimage (f := fun x : C => x.val)
      (s := {x | ((openGraph ω).deleteEdges {s(a.val, b.val)}).Reachable a.val x})
      Subtype.val_injective.injOn hfin
  have hmem : ∀ x : C, x ∈ hFfin.toFinset ↔
      ((openGraph ω).deleteEdges {s(a.val, b.val)}).Reachable a.val x.val := fun x =>
    Set.Finite.mem_toFinset _
  refine hne (eq_of_single_exit C l hl hFfin.toFinset a b ((hmem a).mpr (.refl _))
    (fun h => hcon ((hmem b).mp h)) hab ?_)
  intro x hx y hxy hy
  have hx' := (hmem x).mp hx
  by_cases hs : s(x.val, y.val) = s(a.val, b.val)
  · rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact ⟨Subtype.ext h1, Subtype.ext h2⟩
    · exact absurd (h1 ▸ hx') hcon
  · refine absurd ((hmem y).mpr (hx'.trans (SimpleGraph.Adj.reachable ?_))) hy
    rw [SimpleGraph.deleteEdges_adj]
    exact ⟨hxy, by simpa using hs⟩

theorem harmonic_of_plane_aux {C : OpenComponent ω} {q : Fin d → ℝ} {l : C → ℝ}
    (hl : IsCorrectedPlane C q l) (x : C) : componentLaplacian C l x = 0 :=
  ((mem_harmonicGrowthSpace_iff C 1 l).mp hl.1).1 x

/-- The same, for any infinite component and any harmonic function that differs across an open
bond of it. -/
theorem supp_flipBond_eq (C : OpenComponent ω) (hinf : C.supp.Infinite) (l : C → ℝ)
    (hlap : ∀ x, componentLaplacian C l x = 0) (a b : C) (i : Fin d)
    (hadj : (openGraph ω).Adj a.val b.val) (he2 : b.val = a.val + Pi.single i 1) (hne : l a ≠ l b)
    (h' : HasUniqueInfiniteOpenComponent (flipBond ω (dirBond a.val i))) :
    (uniqueInfiniteComponent h').supp = C.supp := by
  have hG' : openGraph (flipBond ω (dirBond a.val i)) =
      (openGraph ω).deleteEdges {s(a.val, b.val)} := by
    rw [he2]
    exact openGraph_flipBond_of_adj _ _ (he2 ▸ hadj)
  have hsupp : ∀ x, x ∈ C.supp ↔ (openGraph ω).Reachable a.val x := by
    intro x
    have ha : (openGraph ω).connectedComponentMk a.val = C := a.property
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact ⟨fun hx => SimpleGraph.ConnectedComponent.exact (ha.trans hx.symm),
      fun r => (SimpleGraph.ConnectedComponent.sound r).symm.trans ha⟩
  -- the two ends stay connected
  have hreach : ((openGraph ω).deleteEdges {s(a.val, b.val)}).Reachable a.val b.val := by
    by_contra hcon
    have hor : C.supp ⊆
        {x | ((openGraph ω).deleteEdges {s(a.val, b.val)}).Reachable a.val x} ∪
        {x | ((openGraph ω).deleteEdges {s(a.val, b.val)}).Reachable b.val x} :=
      fun x hx => reachable_or_of_deleteEdges _ _ _ _ ((hsupp x).mp hx)
    have hfin : {x | ((openGraph ω).deleteEdges
          {s(a.val, b.val)}).Reachable a.val x}.Finite ∨
        {x | ((openGraph ω).deleteEdges
          {s(a.val, b.val)}).Reachable b.val x}.Finite := by
      by_contra hboth
      rw [not_or] at hboth
      have key : ∀ z, {x | ((openGraph ω).deleteEdges
            {s(a.val, b.val)}).Reachable z x}.Infinite →
          ((openGraph (flipBond ω (dirBond a.val i))).connectedComponentMk z).supp.Infinite := by
        intro z hz
        refine hz.mono fun x hx => ?_
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq, hG']
        exact hx.symm
      have heq := h'.unique (key a.val hboth.1) (key b.val hboth.2)
      rw [SimpleGraph.ConnectedComponent.eq, hG'] at heq
      exact hcon heq
    rcases hfin with hfin | hfin
    · exact hcon (reachable_of_finite_side C l hlap a b hadj hne hfin)
    · have hswap : s(b.val, a.val) = s(a.val, b.val) := Sym2.eq_swap
      have := reachable_of_finite_side C l hlap b a hadj.symm hne.symm (by rwa [hswap])
      rw [hswap] at this
      exact hcon this.symm
  -- hence the component of the first end is the same set in both configurations
  have hset : ((openGraph (flipBond ω (dirBond a.val i))).connectedComponentMk a.val).supp
      = C.supp := by
    ext x
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq, hG', hsupp]
    constructor
    · exact fun r => r.symm.mono (SimpleGraph.deleteEdges_le _)
    · intro r
      rcases reachable_or_of_deleteEdges _ a.val b.val x r with r1 | r1
      · exact r1.symm
      · exact (hreach.trans r1).symm
  have hC' : (openGraph (flipBond ω (dirBond a.val i))).connectedComponentMk a.val
      = uniqueInfiniteComponent h' :=
    (eq_uniqueInfiniteComponent_iff h' _).mpr (hset ▸ hinf)
  rw [← hC', hset]

/-- S5: closing an open bond on which a corrected plane is not constant leaves the vertices of the
infinite component the same. -/
theorem sameVertices_holds (d : ℕ) : SameVertices d := by
  intro ω h e i hadj he2 q l hl hne h'
  exact supp_flipBond_eq _ (uniqueInfiniteComponent_infinite h) l
    (harmonic_of_plane_aux hl) e.1 e.2 i hadj he2 hne h'

end RigidityDecay

#print axioms RigidityDecay.sameVertices_holds
