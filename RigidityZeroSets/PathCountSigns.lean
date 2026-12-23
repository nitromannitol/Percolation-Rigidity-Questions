import RigidityZeroSets.PathCountDefs
/-
The sign components of a finitely supported function, as finite connected sets of sites: there are
at most as many of them as points where the Laplacian is not zero.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical

namespace RigidityZeroSets

open LatticeProb.Percolation Rigidity.External

/-- Reachability in the sign graph keeps the strict sign. -/
private lemma sign_of_reachable {ω : Configuration 2} (C : OpenComponent ω) (v : C → ℝ) {a b : C}
    (h : (signGraph C v).Reachable a b) : (0 < v a → 0 < v b) ∧ (v a < 0 → v b < 0) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨id, id⟩
  | tail _ hbc ih =>
    obtain ⟨-, h | h⟩ := hbc
    · exact ⟨fun _ => h.2, fun ha => absurd (ih.2 ha) (not_lt.mpr h.1.le)⟩
    · exact ⟨fun ha => absurd (ih.1 ha) (not_lt.mpr h.1.le), fun _ => h.2⟩

private lemma ne_zero_of_reachable {ω : Configuration 2} (C : OpenComponent ω) (v : C → ℝ)
    {a b : C} (h : (signGraph C v).Reachable a b) (ha : v a ≠ 0) : v b ≠ 0 := by
  rcases lt_or_gt_of_ne ha with h' | h'
  · exact ((sign_of_reachable C v h).2 h').ne
  · exact ((sign_of_reachable C v h).1 h').ne'

/-- A set of sites that holds exactly one sign component is connected in the grid. -/
private lemma siteConnected_of_signComponent {ω : Configuration 2} (C : OpenComponent ω)
    (v : C → ℝ) (A : Finset (Vertex 2)) (a : C) (_ha : v a ≠ 0)
    (hA : ∀ s, s ∈ A ↔ ∃ b : C, b.val = s ∧ (signGraph C v).Reachable a b) :
    SiteConnected A := by
  have haA : a.val ∈ A := (hA _).mpr ⟨a, rfl, SimpleGraph.Reachable.refl _⟩
  have key : ∀ b : C, (signGraph C v).Reachable a b → ∃ hb : b.val ∈ A,
      (grid.induce (↑A : Set (Vertex 2))).Reachable ⟨a.val, haA⟩ ⟨b.val, hb⟩ := by
    intro b hb
    rw [SimpleGraph.reachable_iff_reflTransGen] at hb
    induction hb with
    | refl => exact ⟨haA, SimpleGraph.Reachable.refl _⟩
    | @tail c d hac hcd ih =>
      obtain ⟨hcA, hreach⟩ := ih
      have had : (signGraph C v).Reachable a d :=
        ((SimpleGraph.reachable_iff_reflTransGen _ _).mpr hac).trans hcd.reachable
      have hdA : d.val ∈ A := (hA _).mpr ⟨d, rfl, had⟩
      have hgrid : grid.Adj c.val d.val := by
        obtain ⟨hnn, -⟩ := hcd.1
        exact ⟨hnn, rfl⟩
      have hstep : (grid.induce (↑A : Set (Vertex 2))).Adj ⟨c.val, hcA⟩ ⟨d.val, hdA⟩ := hgrid
      exact ⟨hdA, hreach.trans hstep.reachable⟩
  have : Nonempty (↑A : Set (Vertex 2)) := ⟨⟨a.val, haA⟩⟩
  refine ⟨fun s t => ?_⟩
  have from_a : ∀ u : (↑A : Set (Vertex 2)),
      (grid.induce (↑A : Set (Vertex 2))).Reachable ⟨a.val, haA⟩ u := by
    intro u
    obtain ⟨b, hbu, hab⟩ := (hA _).mp u.2
    obtain ⟨hb, h⟩ := key b hab
    have e : (⟨b.val, hb⟩ : (↑A : Set (Vertex 2))) = u := Subtype.ext hbu
    rwa [e] at h
  exact (from_a s).symm.trans (from_a t)

/-- The sign family on one component, given that each finite sign component has a source. -/
private lemma signFamily_component {ω : Configuration 2} (C : OpenComponent ω) (v : C → ℝ)
    (hsupp : (Function.support v).Finite)
    (hC2 : ∀ x : C, v x ≠ 0 → {y | (signGraph C v).Reachable x y}.Finite →
      ∃ y, (signGraph C v).Reachable x y ∧ componentLaplacian C v y ≠ 0) :
    (sources C v).Finite ∧
    ∃ (n : ℕ) (P : Fin n → Finset (Vertex 2)) (σ : Finset (Fin n)),
      IsSignFamily C v P σ ∧ n ≤ (sources C v).ncard := by
  have hsources : (sources C v).Finite := by
    have h : (Function.support v ∪ ⋃ y ∈ Function.support v,
        ((componentGraph C).neighborFinset y : Set C)).Finite :=
      hsupp.union (hsupp.biUnion fun y _ => Finset.finite_toSet _)
    refine h.subset fun a ha => ?_
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    obtain ⟨h0, h1⟩ := hcon
    refine ha (Finset.sum_eq_zero fun y hy => ?_)
    have hva : v a = 0 := Function.notMem_support.mp h0
    have hvy : v y = 0 := by
      by_contra hvy
      refine h1 (Set.mem_iUnion₂.mpr ⟨y, hvy, ?_⟩)
      exact Finset.mem_coe.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hy).symm)
    rw [hva, hvy, sub_zero]
  refine ⟨hsources, ?_⟩
  set S : Finset C := hsupp.toFinset with hS
  have hmemS : ∀ a : C, a ∈ S ↔ v a ≠ 0 := fun a => hsupp.mem_toFinset
  set Q := S.image (signGraph C v).connectedComponentMk with hQ
  set e := Q.equivFin.symm with he
  -- a representative of each component
  have hrep : ∀ j : Fin Q.card, ∃ a : C, v a ≠ 0 ∧
      (signGraph C v).connectedComponentMk a = (e j).val := by
    intro j
    obtain ⟨a, ha, h⟩ := Finset.mem_image.mp (e j).2
    exact ⟨a, (hmemS a).mp ha, h⟩
  choose rep hrep0 hrepc using hrep
  set P : Fin Q.card → Finset (Vertex 2) := fun j =>
    (S.filter fun a => (signGraph C v).connectedComponentMk a = (e j).val).image Subtype.val with hP
  have hmemP : ∀ j s, s ∈ P j ↔ ∃ a : C, a.val = s ∧ v a ≠ 0 ∧
      (signGraph C v).connectedComponentMk a = (e j).val := by
    intro j s
    constructor
    · intro h
      obtain ⟨a, ha, has⟩ := Finset.mem_image.mp h
      obtain ⟨haS, hac⟩ := Finset.mem_filter.mp ha
      exact ⟨a, has, (hmemS a).mp haS, hac⟩
    · rintro ⟨a, has, ha0, hac⟩
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨(hmemS a).mpr ha0, hac⟩, has⟩
  have hindex : ∀ a : C, v a ≠ 0 → ∃ j : Fin Q.card,
      (signGraph C v).connectedComponentMk a = (e j).val ∧ a.val ∈ P j := by
    intro a ha
    have hm : (signGraph C v).connectedComponentMk a ∈ Q :=
      Finset.mem_image_of_mem _ ((hmemS a).mpr ha)
    refine ⟨e.symm ⟨_, hm⟩, by rw [e.apply_symm_apply], ?_⟩
    exact (hmemP _ _).mpr ⟨a, rfl, ha, by rw [e.apply_symm_apply]⟩
  set σ : Finset (Fin Q.card) := Finset.univ.filter fun j => 0 < v (rep j) with hσ
  refine ⟨Q.card, P, σ, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j
    refine siteConnected_of_signComponent C v (P j) (rep j) (hrep0 j) fun s => ?_
    rw [hmemP]
    constructor
    · rintro ⟨a, has, -, hac⟩
      exact ⟨a, has, SimpleGraph.ConnectedComponent.exact ((hrepc j).trans hac.symm)⟩
    · rintro ⟨a, has, hr⟩
      exact ⟨a, has, ne_zero_of_reachable C v hr (hrep0 j),
        (SimpleGraph.ConnectedComponent.sound hr).symm.trans (hrepc j)⟩
  · intro j j' hjj
    refine Finset.disjoint_left.mpr fun s hs hs' => hjj ?_
    obtain ⟨a, has, -, hac⟩ := (hmemP j s).mp hs
    obtain ⟨b, hbs, -, hbc⟩ := (hmemP j' s).mp hs'
    have hab : a = b := Subtype.ext (has.trans hbs.symm)
    subst hab
    exact e.injective (Subtype.ext (hac.symm.trans hbc))
  · intro j s hs
    obtain ⟨a, has, ha0, -⟩ := (hmemP j s).mp hs
    exact ⟨a, has, ha0⟩
  · intro a ha
    obtain ⟨j, hj, haP⟩ := hindex a ha.ne'
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, haP⟩
    exact (sign_of_reachable C v
      (SimpleGraph.ConnectedComponent.exact (hj.trans (hrepc j).symm))).1 ha
  · intro a ha
    obtain ⟨j, hj, haP⟩ := hindex a ha.ne
    refine ⟨j, fun hjσ => ?_, haP⟩
    have h1 : v (rep j) < 0 := (sign_of_reachable C v
      (SimpleGraph.ConnectedComponent.exact (hj.trans (hrepc j).symm))).2 ha
    exact lt_asymm h1 (Finset.mem_filter.mp hjσ).2
  · -- each component has a source of its own
    have hsrc : ∀ j : Fin Q.card, ∃ y, (signGraph C v).Reachable (rep j) y ∧
        componentLaplacian C v y ≠ 0 := fun j =>
      hC2 (rep j) (hrep0 j)
        (hsupp.subset fun y hy => ne_zero_of_reachable C v hy (hrep0 j))
    choose y hy hlap using hsrc
    have hinj : Function.Injective y := by
      intro j j' h
      refine e.injective (Subtype.ext ?_)
      rw [← hrepc j, ← hrepc j', SimpleGraph.ConnectedComponent.sound (hy j),
        SimpleGraph.ConnectedComponent.sound (hy j'), h]
    have h := Finset.card_le_card_of_injOn (s := Finset.univ) (t := hsources.toFinset) y
      (fun j _ => hsources.mem_toFinset.mpr (hlap j)) hinj.injOn
    rwa [Finset.card_univ, Fintype.card_fin, ← Set.ncard_eq_toFinset_card _ hsources] at h

theorem signFamily_holds : SignFamily := fun hC2 ω hu v hsupp =>
  signFamily_component (uniqueInfiniteComponent hu) v hsupp (hC2 ω hu v)

end RigidityZeroSets

#print axioms RigidityZeroSets.signFamily_holds
