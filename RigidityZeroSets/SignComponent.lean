import RigidityZeroSets.Pieces
/-
A piece of the answer to the planar case of Problem 1.7 of Bou-Rabee, Cooperman and Dario:
in dimension two the printed statement is false.

A finite sign component contains a point where the Laplacian is not zero: the sum of the
Laplacian over the component, taken with its sign, is the flux through its boundary. Each
boundary edge contributes a negative amount, and there is at least one because the cluster is
infinite and connected.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical

namespace RigidityZeroSets

open LatticeProb.Percolation Rigidity.External

/-- The same for any infinite component. -/
private lemma exists_source_of_finite {ω : Configuration 2} (C : OpenComponent ω)
    (hinf : C.supp.Infinite) (v : C → ℝ) (x : C) (hx : v x ≠ 0)
    (hfin : {y | (signGraph C v).Reachable x y}.Finite) :
    ∃ y, (signGraph C v).Reachable x y ∧ componentLaplacian C v y ≠ 0 := by
  set P : Finset C := hfin.toFinset with hP
  have hmem : ∀ y, y ∈ P ↔ (signGraph C v).Reachable x y := fun y => by
    rw [hP, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  -- the sign `v x` is kept on the whole component
  have hstep : ∀ a b : C, (signGraph C v).Adj a b → 0 < v x * v a → 0 < v x * v b := by
    intro a b hab ha
    rcases hab.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mul_pos (pos_of_mul_pos_left ha h1.le) h2
    · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_left ha h1.le) h2
  have hpos : ∀ y ∈ P, 0 < v x * v y := by
    intro y hy
    rw [hmem, SimpleGraph.reachable_iff_reflTransGen] at hy
    induction hy with
    | refl => exact mul_self_pos.mpr hx
    | tail _ hab ih => exact hstep _ _ hab ih
  -- a neighbour outside the component does not have the sign of `v x`
  have hout : ∀ y ∈ P, ∀ z, (componentGraph C).Adj y z → z ∉ P → v x * v z ≤ 0 := by
    intro y hy z hyz hz
    by_contra h
    rw [not_le] at h
    refine hz ((hmem z).mpr (((hmem y).mp hy).trans (SimpleGraph.Adj.reachable ?_)))
    refine ⟨hyz, ?_⟩
    rcases lt_or_gt_of_ne hx with hneg | hpos'
    · exact Or.inr ⟨neg_of_mul_pos_right (hpos y hy) hneg.le, neg_of_mul_pos_right h hneg.le⟩
    · exact Or.inl ⟨pos_of_mul_pos_right (hpos y hy) hpos'.le, pos_of_mul_pos_right h hpos'.le⟩
  have hxP : x ∈ P := (hmem x).mpr (SimpleGraph.Reachable.refl _)
  -- an edge leaves the component
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, (componentGraph C).Adj a b ∧ a ∈ P ∧ b ∉ P := by
    obtain ⟨w, hwC, hwP⟩ : ∃ w, w ∈ C.supp ∧ w ∉ P.image Subtype.val :=
      (hinf.sdiff (P.image Subtype.val).finite_toSet).nonempty
    have hw : (⟨w, hwC⟩ : C) ∉ P := fun h => hwP (Finset.mem_image_of_mem Subtype.val h)
    obtain ⟨p⟩ := C.connected_toSimpleGraph.preconnected x ⟨w, hwC⟩
    obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {z | z ∈ P} hxP hw
    exact ⟨d.fst, d.snd, d.adj, h1, h2⟩
  set N := fun y : C => (componentGraph C).neighborFinset y with hN
  -- the edges inside the component cancel
  have hinner : ∑ y ∈ P, ∑ z ∈ (N y).filter (· ∈ P), v x * (v z - v y) = 0 := by
    have h1 : ∀ y : C, (N y).filter (· ∈ P) = P.filter (fun z => (componentGraph C).Adj y z) := by
      intro y
      ext z
      simp only [hN, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact and_comm
    simp only [h1, Finset.sum_filter]
    have h2 : ∑ y ∈ P, ∑ z ∈ P, (if (componentGraph C).Adj y z then v x * (v z - v y) else 0)
        = -∑ y ∈ P, ∑ z ∈ P,
            (if (componentGraph C).Adj y z then v x * (v z - v y) else 0) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h : (componentGraph C).Adj y z
      · rw [if_pos h, if_pos h.symm]
        ring
      · rw [if_neg h, if_neg (fun h' => h h'.symm), neg_zero]
    linarith
  -- the flux through the boundary is negative
  have houter : ∑ y ∈ P, ∑ z ∈ (N y).filter (fun z => z ∉ P), v x * (v z - v y) < 0 := by
    have hterm : ∀ y ∈ P, ∀ z ∈ (N y).filter (fun z => z ∉ P), v x * (v z - v y) < 0 := by
      intro y hy z hz
      rw [Finset.mem_filter, hN, SimpleGraph.mem_neighborFinset] at hz
      rw [mul_sub]
      linarith [hout y hy z hz.1 hz.2, hpos y hy]
    refine Finset.sum_neg' (fun y hy => Finset.sum_nonpos fun z hz => (hterm y hy z hz).le)
      ⟨a, ha, Finset.sum_neg (hterm a ha) ⟨b, ?_⟩⟩
    rw [Finset.mem_filter, hN, SimpleGraph.mem_neighborFinset]
    exact ⟨hab, hb⟩
  have htotal : ∑ y ∈ P, v x * componentLaplacian C v y < 0 := by
    have h : ∀ y : C, v x * componentLaplacian C v y
        = (∑ z ∈ (N y).filter (· ∈ P), v x * (v z - v y))
          + ∑ z ∈ (N y).filter (fun z => z ∉ P), v x * (v z - v y) := by
      intro y
      rw [Finset.sum_filter_add_sum_filter_not, ← Finset.mul_sum]
      rfl
    simp only [h]
    rw [Finset.sum_add_distrib, hinner, zero_add]
    exact houter
  obtain ⟨y, hy, hlt⟩ : ∃ y ∈ P, v x * componentLaplacian C v y < 0 := by
    by_contra h
    push Not at h
    exact absurd htotal (not_lt.mpr (Finset.sum_nonneg h))
  refine ⟨y, (hmem y).mp hy, fun h0 => ?_⟩
  rw [h0, mul_zero] at hlt
  exact lt_irrefl _ hlt

theorem finiteSignComponentHasSource_holds : FiniteSignComponentHasSource :=
  fun _ hu v x hx hfin =>
    exists_source_of_finite (uniqueInfiniteComponent hu) hu.exists.choose_spec v x hx hfin

end RigidityZeroSets

#print axioms RigidityZeroSets.finiteSignComponentHasSource_holds
