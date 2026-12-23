/-
`PathInfinite`: if the potential of a finitely supported source does not have
finite support, there is an infinite simple path of nonzero gradient which starts in the support of
the source.
-/
import RapidDecay.PiecesMoments

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter
open scoped Classical Topology

namespace RigidityDecay

open LatticeProb.Percolation Rigidity.Proofs.Regularity

/-- The open bonds of the component across which `u` changes. -/
def gradGraph {d : ℕ} {ω : Configuration d} (C : OpenComponent ω) (u : C → ℝ) :
    SimpleGraph C where
  Adj x y := (componentGraph C).Adj x y ∧ u x ≠ u y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

/-- A function which vanishes at infinity exceeds a positive level only finitely often. -/
theorem finite_le_abs {d : ℕ} {ω : Configuration d} {C : OpenComponent ω} {u : C → ℝ}
    (hu : VanishesAtInfinity C u) {ε : ℝ} (hε : 0 < ε) : {y : C | ε ≤ |u y|}.Finite := by
  have h := Metric.tendsto_nhds.mp hu ε hε
  rw [Filter.eventually_cofinite] at h
  refine h.subset fun y hy => ?_
  simp only [Set.mem_setOf_eq, dist_zero_right, Real.norm_eq_abs, not_lt]
  exact hy

/-- Every component of `gradGraph` with a bond meets the support of the source (maximum
principle). -/
theorem gradGraph_meets_source {d : ℕ} {ω : Configuration d} (C : OpenComponent ω)
    (f u : C → ℝ) (hu : IsPotential C f u) (a b : C) (hab : (gradGraph C u).Adj a b) :
    ∃ x, (gradGraph C u).Reachable a x ∧ f x ≠ 0 := by
  obtain ⟨c, hac, hc⟩ : ∃ c, (gradGraph C u).Reachable a c ∧ u c ≠ 0 := by
    by_cases ha : u a = 0
    · exact ⟨b, hab.reachable, fun hb => hab.2 (ha.trans hb.symm)⟩
    · exact ⟨a, SimpleGraph.Reachable.refl a, ha⟩
  -- the maximum of `|u|` over the component
  have hfin : {y : C | (gradGraph C u).Reachable a y ∧ |u c| ≤ |u y|}.Finite :=
    (finite_le_abs hu.2 (abs_pos.mpr hc)).subset fun y hy => hy.2
  obtain ⟨x, hx, hmax⟩ := Set.exists_max_image _ (fun y => |u y|) hfin ⟨c, hac, le_rfl⟩
  have hmaxall : ∀ y, (gradGraph C u).Reachable a y → |u y| ≤ |u x| := by
    intro y hy
    rcases le_total (|u c|) (|u y|) with h | h
    · exact hmax y ⟨hy, h⟩
    · exact h.trans hx.2
  have hux : u x ≠ 0 := abs_pos.mp (lt_of_lt_of_le (abs_pos.mpr hc) hx.2)
  obtain ⟨w, hw⟩ : ∃ w, (gradGraph C u).Adj x w := by
    by_cases h : x = a
    · exact ⟨b, h ▸ hab⟩
    · obtain ⟨p⟩ := hx.1.symm
      cases p with
      | nil => exact absurd rfl h
      | cons hadj _ => exact ⟨_, hadj⟩
  refine ⟨x, hx.1, fun hf0 => ?_⟩
  have hsol := hu.1 x
  rw [hf0, neg_eq_zero] at hsol
  unfold componentLaplacian at hsol
  have hwmem : w ∈ (componentGraph C).neighborFinset x :=
    (SimpleGraph.mem_neighborFinset _ _ _).mpr hw.1
  have hcase : ∀ y ∈ (componentGraph C).neighborFinset x, u y ≠ u x → |u y| ≤ |u x| := by
    intro y hy hne
    have hadj : (gradGraph C u).Adj x y :=
      ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp hy, hne.symm⟩
    exact hmaxall y (hx.1.trans hadj.reachable)
  rcases hux.lt_or_gt with hneg | hpos
  · have hterm : ∀ y ∈ (componentGraph C).neighborFinset x, 0 ≤ u y - u x := by
      intro y hy
      by_cases hne : u y = u x
      · rw [hne, sub_self]
      · have h := hcase y hy hne
        rw [abs_of_neg hneg] at h
        linarith [(abs_le.mp h).1]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hsol w hwmem
    exact hw.2 (sub_eq_zero.mp h0).symm
  · have hterm : ∀ y ∈ (componentGraph C).neighborFinset x, 0 ≤ u x - u y := by
      intro y hy
      by_cases hne : u y = u x
      · rw [hne, sub_self]
      · have h := hcase y hy hne
        rw [abs_of_pos hpos] at h
        linarith [(abs_le.mp h).2]
    have hsum : ∑ y ∈ (componentGraph C).neighborFinset x, (u x - u y) = 0 := by
      have : ∑ y ∈ (componentGraph C).neighborFinset x, (u x - u y)
          = -∑ y ∈ (componentGraph C).neighborFinset x, (u y - u x) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun y _ => (neg_sub _ _).symm
      rw [this, hsol, neg_zero]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hsum w hwmem
    exact hw.2 (sub_eq_zero.mp h0)

/-- Some component of `gradGraph` which meets the support of the source is infinite. -/
theorem exists_infinite_gradComponent {d : ℕ} {ω : Configuration d} (C : OpenComponent ω)
    (f u : C → ℝ) (hf : (Function.support f).Finite) (hu : IsPotential C f u)
    (hinf : ¬ (Function.support u).Finite) :
    ∃ x₀, f x₀ ≠ 0 ∧ {y | (gradGraph C u).Reachable x₀ y}.Infinite := by
  by_contra! hcon
  set V : Set C := ⋃ x₀ ∈ Function.support f, {y | (gradGraph C u).Reachable x₀ y} with hV
  have hVfin : V.Finite := hf.biUnion fun x₀ hx₀ => hcon x₀ hx₀
  have hbond : ∀ y z : C, (gradGraph C u).Adj y z → y ∈ V := by
    intro y z h
    obtain ⟨x, hyx, hfx⟩ := gradGraph_meets_source C f u hu y z h
    rw [hV]
    exact Set.mem_biUnion (x := x) hfx hyx.symm
  have hlevel : ∀ t : ℝ, t ≠ 0 → {y : C | u y = t}.Finite := by
    intro t ht
    refine (finite_le_abs hu.2 (abs_pos.mpr ht)).subset fun y hy => ?_
    rw [Set.mem_setOf_eq, show u y = t from hy]
  have hsub : Function.support u ⊆
      V ∪ ⋃ v ∈ V ∩ Function.support u, {y : C | u y = u v} := by
    intro x hx
    by_cases hxV : x ∈ V
    · exact Or.inl hxV
    right
    by_cases hex : ∃ v ∈ V, u v = u x
    · obtain ⟨v, hv, hvx⟩ := hex
      have hv0 : v ∈ Function.support u := by
        rw [Function.mem_support, hvx]
        exact hx
      exact Set.mem_biUnion (x := v) ⟨hv, hv0⟩ hvx.symm
    · exfalso
      have hclosed : ∀ y z : C, (componentGraph C).Adj y z → u y = u x → u z = u x := by
        intro y z hyz hy
        by_contra hz
        exact hex ⟨y, hbond y z ⟨hyz, fun h => hz (h.symm.trans hy)⟩, hy⟩
      have hall : ∀ y : C, u y = u x := by
        intro y
        obtain ⟨p⟩ := (SimpleGraph.ConnectedComponent.connected_toSimpleGraph C).preconnected x y
        have hwalk : ∀ {a b : C} (_ : (componentGraph C).Walk a b), u a = u x → u b = u x := by
          intro a b q
          induction q with
          | nil => exact id
          | cons h _ ih => exact fun ha => ih (hclosed _ _ h ha)
        exact hwalk p rfl
      have huniv : (Set.univ : Set C).Finite :=
        (hlevel (u x) hx).subset fun y _ => hall y
      exact hinf (huniv.subset (Set.subset_univ _))
  refine hinf ((hVfin.union ?_).subset hsub)
  exact (hVfin.inter_of_left _).biUnion fun v hv => hlevel (u v) hv.2

/-- A locally finite graph has an infinite simple path from every vertex of an infinite
component. -/
theorem exists_ray_of_infinite_reachable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (x₀ : V) (h : {y | G.Reachable x₀ y}.Infinite) :
    ∃ γ : ℕ → V, Function.Injective γ ∧ γ 0 = x₀ ∧ ∀ n, G.Adj (γ n) (γ (n + 1)) := by
  -- the vertices which can be reached from `x` without meeting `F`
  set S : Finset V → V → Set V := fun F x =>
    {y | ∃ p : G.Walk x y, ∀ v ∈ p.support, v ∉ F} with hS
  have hnext : ∀ (F : Finset V) (x : V), (S F x).Infinite →
      ∃ z, G.Adj x z ∧ (S (insert x F) z).Infinite := by
    intro F x hx
    by_contra! hcon
    have hsub : S F x ⊆ {x} ∪ ⋃ z ∈ G.neighborSet x, S (insert x F) z := by
      rintro y ⟨p, hp⟩
      by_cases hxy : y = x
      · exact Or.inl hxy
      right
      have hpath := p.bypass_isPath
      have hsupp := p.support_bypass_subset_support
      cases hq : p.bypass with
      | nil => exact absurd rfl hxy
      | cons hadj q =>
        rw [hq, SimpleGraph.Walk.cons_isPath_iff] at hpath
        rw [hq] at hsupp
        refine Set.mem_biUnion (x := _) hadj ⟨q, fun v hv => ?_⟩
        rw [Finset.mem_insert, not_or]
        refine ⟨fun hvx => hpath.2 (hvx ▸ hv), hp v (hsupp ?_)⟩
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ hv
    have hfin : (⋃ z ∈ G.neighborSet x, S (insert x F) z).Finite :=
      (G.neighborSet x).toFinite.biUnion fun z hz => hcon z hz
    exact hx (((Set.finite_singleton x).union hfin).subset hsub)
  let State := {s : Finset V × V // (S s.1 s.2).Infinite}
  have h0 : (S ∅ x₀).Infinite := by
    refine h.mono fun y hy => ?_
    obtain ⟨p⟩ := hy
    exact ⟨p, fun v _ => Finset.notMem_empty v⟩
  let next : State → State := fun s =>
    ⟨(insert s.1.2 s.1.1, (hnext s.1.1 s.1.2 s.2).choose),
      (hnext s.1.1 s.1.2 s.2).choose_spec.2⟩
  let state : ℕ → State := fun n => next^[n] ⟨(∅, x₀), h0⟩
  have hsucc : ∀ n, state (n + 1) = next (state n) := fun n =>
    Function.iterate_succ_apply' next n _
  have hF : ∀ n, (state (n + 1)).1.1 = insert (state n).1.2 (state n).1.1 := fun n => by
    rw [hsucc]
  have hnotin : ∀ n, (state n).1.2 ∉ (state n).1.1 := by
    intro n hmem
    obtain ⟨y, p, hp⟩ := (state n).2.nonempty
    exact hp _ p.start_mem_support hmem
  have hold : ∀ n m, m < n → (state m).1.2 ∈ (state n).1.1 := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro m hm
      rw [hF, Finset.mem_insert]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | h
      · exact Or.inr (ih m h)
      · exact Or.inl (by rw [h])
  refine ⟨fun n => (state n).1.2, ?_, rfl, fun n => ?_⟩
  · intro m n hmn
    have hmn' : (state m).1.2 = (state n).1.2 := hmn
    rcases lt_trichotomy m n with h | h | h
    · exact absurd (hmn' ▸ hold n m h) (hnotin n)
    · exact h
    · exact absurd (hmn'.symm ▸ hold m n h) (hnotin m)
  · change G.Adj (state n).1.2 (state (n + 1)).1.2
    rw [hsucc]
    exact (hnext _ _ (state n).2).choose_spec.1

/-- `PathInfinite`. -/
theorem PathInfinite_holds (d : ℕ) (_hd : 3 ≤ d) : PathInfinite d := by
  intro ω C f u hf hu hinf
  obtain ⟨x₀, hx₀, hreach⟩ := exists_infinite_gradComponent C f u hf hu hinf
  haveI : (gradGraph C u).LocallyFinite := fun x =>
    (((componentGraph C).neighborSet x).toFinite.subset
      (fun y (h : (gradGraph C u).Adj x y) => h.1)).fintype
  obtain ⟨γ, hγ, h0, hadj⟩ := exists_ray_of_infinite_reachable (gradGraph C u) x₀ hreach
  exact ⟨γ, hγ, h0 ▸ hx₀, hadj⟩

end RigidityDecay

#print axioms RigidityDecay.PathInfinite_holds
