/-
The three consequences of the box statement. `BoxSharedStatement` is a hypothesis of each, and
`DipoleFacts` of the last one; they are proved in `BoxProof.lean` and `DipoleFacts.lean`. The result
is about Problem 1.4.
-/
import IntegerRigidity.CutBox

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology

namespace IntegerRigidity.CutBox

open LatticeProb.Percolation IntegerRigidity.CutRc3 IntegerRigidity.CutR

variable {d : ℕ}

/-! ## The Laplacian of a component -/

/-- On a component, the Laplacian of a restricted function is its open Laplacian. -/
lemma componentLaplacian_comp_val {ω : Configuration d} (C : OpenComponent ω)
    (v : Vertex d → ℝ) (x : C) :
    componentLaplacian C (fun z : C => v z.val) x = openLaplacian ω v x.val := by
  refine Finset.sum_bij (fun y _ => y.val) ?_ ?_ ?_ ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy ⊢
    exact hy
  · intro y₁ _ y₂ _ h
    exact Subtype.ext h
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    refine ⟨⟨y, (C.mem_supp_congr_adj hy).1 x.property⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hy
  · intro y _
    rfl

/-! ## Root for D4 -/

theorem potentialRoot : PotentialRoot := by
  intro H d ω C hC ρ T hρ hsum
  classical
  let ρ' : Vertex d → ℝ := fun x => if hx : x ∈ C then ρ ⟨x, hx⟩ else 0
  have hρ' : ∀ z : C, ρ' z.val = ρ z := fun z => dif_pos z.property
  let T' : Finset (Vertex d) := T.map ⟨Subtype.val, Subtype.val_injective⟩
  have hρ0 : ∀ x, x ∉ T' → ρ' x = 0 := by
    intro x hx
    by_cases hxC : x ∈ C
    · have hT : (⟨x, hxC⟩ : C) ∉ T := fun h => hx (Finset.mem_map.2 ⟨_, h, rfl⟩)
      exact (hρ' ⟨x, hxC⟩).trans (hρ _ hT)
    · exact dif_neg hxC
  have hsum' : ∑ x ∈ T', ρ' x = 0 := by
    rw [Finset.sum_map, ← hsum]
    exact Finset.sum_congr rfl fun z _ => hρ' z
  obtain ⟨o, ho⟩ := C.nonempty_supp
  have hmem : ∀ x ∈ C, ω ∈ infiniteComponentEvent x := by
    intro x hx
    change ((openGraph ω).connectedComponentMk x).supp.Infinite
    have hxC : (openGraph ω).connectedComponentMk x = C := (C.mem_supp_iff x).1 hx
    rw [hxC]
    exact hC
  let ℓ : Vertex d → ℕ := fun x =>
    if h : (openGraph ω).Reachable o x then h.some.length else 0
  have hwalk : ∀ x ∈ T', ∃ p : (openGraph ω).Walk o x, p.length = ℓ x := by
    intro x hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.1 hx
    have h : (openGraph ω).Reachable o z.val :=
      SimpleGraph.ConnectedComponent.exact
        (((C.mem_supp_iff o).1 ho).trans ((C.mem_supp_iff z.val).1 z.property).symm)
    refine ⟨h.some, ?_⟩
    change h.some.length
      = if h' : (openGraph ω).Reachable o z.val then h'.some.length else 0
    rw [dif_pos h]
  obtain ⟨hbox, hrest⟩ := H d ω ρ' T' hρ0
  choose u hu using fun n => (hbox n).exists
  obtain ⟨ψ, v, _, _, heq, hbd, hen⟩ :=
    (hrest o ℓ (hmem o ho) hwalk hsum').2 id u tendsto_id hu
  refine ⟨fun z : C => v z.val, fun x => ?_, ⟨_, fun z => hbd z.val⟩, fun S => ?_⟩
  · rw [componentLaplacian_comp_val, heq _ (hmem _ x.property), hρ']
  · have h := hen (S.map ⟨Subtype.val, Subtype.val_injective⟩)
    simp only [finEnergy, T', Finset.sum_map, Function.Embedding.coeFn_mk, hρ'] at h
    exact h

/-! ## The dipole source -/

/-- `δ_t - δ_s`. -/
noncomputable def dipoleSource (s t : Vertex d) : Vertex d → ℝ :=
  fun x => (if x = t then 1 else 0) - (if x = s then 1 else 0)

lemma neg_dipoleSource (s t x : Vertex d) :
    -dipoleSource s t x = (if x = s then (1 : ℝ) else 0) - (if x = t then 1 else 0) := by
  unfold dipoleSource
  rw [neg_sub]

lemma solvesBox_iff_solvesSource (ω : Configuration d) (s t : Vertex d) (n : ℕ)
    (u : Vertex d → ℝ) : SolvesBox ω s t n u ↔ SolvesSource ω (dipoleSource s t) n u := by
  simp only [SolvesBox, SolvesSource, neg_dipoleSource]

lemma dipoleSource_eq_zero (s t x : Vertex d) (hx : x ∉ ({s, t} : Finset (Vertex d))) :
    dipoleSource s t x = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  simp [dipoleSource, hx.1, hx.2]

lemma sum_dipoleSource (s t : Vertex d) :
    ∑ x ∈ ({s, t} : Finset (Vertex d)), dipoleSource s t x = 0 := by
  unfold dipoleSource
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

lemma existsUnique_solvesBox (H : BoxSharedStatement) (ω : Configuration d) (s t : Vertex d)
    (n : ℕ) : ∃! u, SolvesBox ω s t n u := by
  have h := (H d ω (dipoleSource s t) {s, t} (dipoleSource_eq_zero s t)).1 n
  simpa only [solvesBox_iff_solvesSource] using h

lemma solvesBox_boxSol (H : BoxSharedStatement) (ω : Configuration d) (s t : Vertex d)
    (n : ℕ) : SolvesBox ω s t n (boxSol ω s t n) := by
  have h : ∃ u, SolvesBox ω s t n u := (existsUnique_solvesBox H ω s t n).exists
  unfold boxSol
  rw [dif_pos h]
  exact h.choose_spec

/-! ## Root for Rc3a -/

theorem boxSolutionsRoot : BoxSolutionsRoot := by
  intro H d ω s t
  refine ⟨existsUnique_solvesBox H ω s t, ?_⟩
  rintro L ⟨p, hp⟩ hs n hsn htn x
  classical
  let ℓ : Vertex d → ℕ := fun y => if y = s then 0 else L
  have hwalk : ∀ y ∈ ({s, t} : Finset (Vertex d)),
      ∃ q : (openGraph ω).Walk s y, q.length = ℓ y := by
    intro y hy
    by_cases hys : y = s
    · rw [hys]
      exact ⟨SimpleGraph.Walk.nil, (if_pos rfl).symm⟩
    · have hyt : y = t := by
        rw [Finset.mem_insert, Finset.mem_singleton] at hy
        exact hy.resolve_left hys
      have hts : t ≠ s := fun h => hys (hyt.trans h)
      rw [hyt]
      exact ⟨p, hp.trans (if_neg hts).symm⟩
  have hbox : ∀ y ∈ ({s, t} : Finset (Vertex d)), y ∈ cube (0 : Vertex d) n := by
    intro y hy
    rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h | h
    · rw [h]; exact hsn
    · rw [h]; exact htn
  have h := (H d ω (dipoleSource s t) {s, t} (dipoleSource_eq_zero s t)).2 s ℓ hs hwalk
    (sum_dipoleSource s t)
  have hbound := (h.1 n (boxSol ω s t n) hsn hbox
    ((solvesBox_iff_solvesSource _ _ _ _ _).1 (solvesBox_boxSol H ω s t n))).1 x
  refine hbound.trans ?_
  by_cases hts : t = s
  · have h0 : ∀ y, dipoleSource s t y = 0 := fun y => by simp [dipoleSource, hts]
    simp [h0]
  · rw [Finset.sum_pair (Ne.symm hts)]
    simp [dipoleSource, ℓ, hts, Ne.symm hts]

/-! ## Root for Rc3b -/

theorem boxLimitRoot : BoxLimitRoot := by
  intro H hD d ω hsub h a b w hw x y
  classical
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hmem : ∀ z : uniqueInfiniteComponent h, ω ∈ infiniteComponentEvent z.val := fun z =>
    (mem_uniqueInfiniteComponent_iff h z.val).1 z.property
  obtain ⟨p⟩ : (openGraph ω).Reachable a.val b.val :=
    ((hasUniqueInfiniteOpenComponent_iff_vertices ω).1 h).2 _ _ (hmem a) (hmem b)
  let ℓ : Vertex d → ℕ := fun z => if z = a.val then 0 else p.length
  have hwalk : ∀ z ∈ ({a.val, b.val} : Finset (Vertex d)),
      ∃ q : (openGraph ω).Walk a.val z, q.length = ℓ z := by
    intro z hz
    by_cases hza : z = a.val
    · rw [hza]
      exact ⟨SimpleGraph.Walk.nil, (if_pos rfl).symm⟩
    · have hzb : z = b.val := by
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        exact hz.resolve_left hza
      have hba : b.val ≠ a.val := fun e => hza (hzb.trans e)
      rw [hzb]
      exact ⟨p, (if_neg hba).symm⟩
  have hsol : ∀ k, SolvesSource ω (dipoleSource a.val b.val) (ns k)
      (boxSol ω a.val b.val (ns k)) := fun k =>
    (solvesBox_iff_solvesSource _ _ _ _ _).1 (solvesBox_boxSol H ω _ _ _)
  obtain ⟨ψ, v, _, hlim, heq, hbd, _⟩ :=
    ((H d ω (dipoleSource a.val b.val) {a.val, b.val} (dipoleSource_eq_zero _ _)).2 a.val ℓ
      (hmem a) hwalk (sum_dipoleSource _ _)).2 ns _ hns hsol
  have hv : IsDipole (uniqueInfiniteComponent h) a b (fun z => v z.val) := by
    refine ⟨fun z => ?_, ⟨_, fun z => hbd z.val⟩⟩
    rw [componentLaplacian_comp_val, heq _ (hmem z), neg_dipoleSource]
    simp only [Subtype.ext_iff]
  obtain ⟨c, hc⟩ := ((hD d ω hsub h a b).2 w hw).1 _ hv
  refine ⟨ψ, ?_⟩
  have hxy : w x - w y = v x.val - v y.val := by linarith [hc x, hc y]
  rw [hxy]
  exact (hlim x.val).sub (hlim y.val)

end IntegerRigidity.CutBox
