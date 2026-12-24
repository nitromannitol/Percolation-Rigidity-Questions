import IntegerRigidity.CutR
import LatticeProb.Prob.Percolation.CorrectedPlaneGrowth
import LatticeProb.Prob.Percolation.CorrectedPlaneAlgebra

/-!
Closing an open bond across which a corrected plane has nonzero gradient keeps the infinite
cluster, and does not decrease the gradient on that bond. For Problem 1.4.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace IntegerRigidity.CutR

open LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Corrector.GeneralDim

variable {d : ℕ} {ω : Configuration d}

private lemma open_adj_iff (e : Bond d) (x y : Vertex d) (hxy : (nearestNeighborGraph d).Adj x y)
    (he : e.1 = s(x, y)) (u v : Vertex d) :
    (openGraph (setBond e true ω)).Adj u v ↔ (openGraph ω).Adj u v ∨ s(u, v) = s(x, y) := by
  constructor
  · rintro ⟨h, ho⟩
    by_cases hc : bondOfAdjacent h = e
    · exact Or.inr ((congrArg Subtype.val hc).trans he)
    · refine Or.inl ⟨h, ?_⟩
      unfold setBond at ho
      rwa [Function.update_of_ne hc] at ho
  · rintro (⟨h, ho⟩ | h)
    · refine ⟨h, ?_⟩
      unfold setBond
      by_cases hc : bondOfAdjacent h = e
      · rw [hc, Function.update_self]
      · rwa [Function.update_of_ne hc]
    · have hadj : (nearestNeighborGraph d).Adj u v := by
        rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hxy
        · rw [h1, h2]; exact hxy.symm
      refine ⟨hadj, ?_⟩
      have hc : bondOfAdjacent hadj = e := Subtype.ext (h.trans he.symm)
      unfold setBond
      rw [hc, Function.update_self]

private lemma open_reachable_iff (e : Bond d) (x y : Vertex d)
    (hxy : (nearestNeighborGraph d).Adj x y) (he : e.1 = s(x, y))
    (hr : (openGraph ω).Reachable x y) (u v : Vertex d) :
    (openGraph (setBond e true ω)).Reachable u v ↔ (openGraph ω).Reachable u v := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      rcases (open_adj_iff e x y hxy he _ _).1 h with h1 | h1
      · exact h1.reachable
      · rcases Sym2.eq_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · rw [h2, h3]; exact hr
        · rw [h2, h3]; exact hr.symm
  · exact fun h => h.mono fun a b hab => (open_adj_iff e x y hxy he a b).2 (Or.inl hab)

/-- On a good sample the gradient field is given by any harmonic coordinates. -/
private lemma grad_eq (hG : GoodSample ω) (h : HasUniqueInfiniteOpenComponent ω)
    (a b : uniqueInfiniteComponent h) (Φ : Fin d → uniqueInfiniteComponent h → ℝ)
    (hΦ : IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ) :
    grad ω a.val b.val = fun i => Φ i b - Φ i a := by
  have hex : ∃ v, IsGrad ω a.val b.val v := ⟨_, h, a, b, Φ, rfl, rfl, hΦ, rfl⟩
  unfold grad
  rw [dif_pos hex]
  obtain ⟨h2, a2, b2, Ψ, ha, hb, hΨ, hv⟩ := hex.choose_spec
  rw [hv]
  have haa : a2 = a := Subtype.ext ha
  have hbb : b2 = b := Subtype.ext hb
  rw [haa, hbb]
  funext i
  obtain ⟨_, huniq, -⟩ := hG
  let C : OpenComponent ω := uniqueInfiniteComponent h
  have hsub : ∀ f : C → ℝ, IsCorrectedPlane C (Pi.single i 1) f →
      IsCorrectedPlane C (Pi.single i 1) (f - fun _ => f a) ∧ (f - fun _ => f a : C → ℝ) a = 0 := by
    intro f hf
    have h1 := isCorrectedPlane_sub C hf (isCorrectedPlane_const C (f a))
    rw [sub_zero] at h1
    exact ⟨h1, sub_self _⟩
  have h1 := (huniq (Pi.single i 1) a).unique (hsub _ (hΨ i)) (hsub _ (hΦ i))
  have h2 := congrFun h1 b
  simp only [Pi.sub_apply] at h2
  exact h2

theorem toggleEdge_holds : ToggleEdge := by
  intro hDip d hd ω e s t he heω hG hG' hSL' ⟨h, hsC⟩ hne
  classical
  set ω' := setBond e false ω with hω'
  have hst : (nearestNeighborGraph d).Adj s t := by
    have h1 : e.1 ∈ (nearestNeighborGraph d).edgeSet := by
      obtain ⟨x, y, h2, h3⟩ := e.2
      rw [h2, SimpleGraph.mem_edgeSet]
      exact lattice_adj_iff_l1Dist.mpr h3
    rwa [he] at h1
  have hω : setBond e true ω' = ω := by
    rw [hω']
    unfold setBond
    rw [Function.update_idem, ← heω]
    exact Function.update_eq_self _ _
  have hstω : (openGraph ω).Adj s t := by
    rw [← hω, open_adj_iff e s t hst he]
    exact Or.inr rfl
  have hstω' : ¬ (openGraph ω').Adj s t := by
    rintro ⟨h1, h2⟩
    have h3 : bondOfAdjacent h1 = e := Subtype.ext he.symm
    rw [h3, hω'] at h2
    unfold setBond at h2
    rw [Function.update_self] at h2
    exact Bool.false_ne_true h2
  have hadj : ∀ u v : Vertex d,
      (openGraph ω).Adj u v ↔ (openGraph ω').Adj u v ∨ s(u, v) = s(s, t) := by
    intro u v
    rw [← open_adj_iff e s t hst he, hω]
  set C := uniqueInfiniteComponent h with hC
  have hinf : C.supp.Infinite := uniqueInfiniteComponent_infinite h
  have htC : t ∈ C.supp := (C.mem_supp_congr_adj hstω).1 hsC
  obtain ⟨h', -, -⟩ := id hG'
  set C' := uniqueInfiniteComponent h' with hC'
  -- the planes of the open configuration
  obtain ⟨_, huniq, -⟩ := id hG
  have hΦex : ∀ i : Fin d, ∃ f : C → ℝ, IsCorrectedPlane C (Pi.single i 1) f := by
    intro i
    obtain ⟨f, hf, -⟩ := (huniq (Pi.single i 1) ⟨s, hsC⟩).exists
    exact ⟨f, hf⟩
  choose Φ hΦ using hΦex
  set a : C := ⟨s, hsC⟩ with ha
  set b : C := ⟨t, htC⟩ with hb
  have hgrad : grad ω s t = fun i => Φ i b - Φ i a := grad_eq hG h a b Φ hΦ
  have hharm : ∀ (i : Fin d) (y : C), componentLaplacian C (Φ i) y = 0 := fun i y => (hΦ i).1.1 y
  -- the two ends stay connected
  have hsub : ∀ u : Vertex d, (openGraph ω').Reachable u u := fun u => SimpleGraph.Reachable.refl _
  have hle : ∀ u v : Vertex d, (openGraph ω').Reachable u v → (openGraph ω).Reachable u v :=
    fun u v hr => hr.mono fun x y hxy => (hadj x y).2 (Or.inl hxy)
  have hreach : (openGraph ω').Reachable s t := by
    by_contra hnr
    have hsplit : ∀ v ∈ C.supp, (openGraph ω').Reachable s v ∨ (openGraph ω').Reachable t v := by
      intro v hv
      have hr : (openGraph ω).Reachable s v := C.reachable_of_mem_supp hsC hv
      obtain ⟨p⟩ := hr
      have hwalk : ∀ (u w : Vertex d) (q : (openGraph ω).Walk u w),
          ((openGraph ω').Reachable s u ∨ (openGraph ω').Reachable t u) →
          (openGraph ω').Reachable s w ∨ (openGraph ω').Reachable t w := by
        intro u w q
        induction q with
        | nil => exact id
        | @cons u1 u2 _ h12 _ ih =>
          intro hu
          refine ih ?_
          rcases (hadj u1 u2).1 h12 with h1 | h1
          · exact hu.imp (fun hr => hr.trans h1.reachable) (fun hr => hr.trans h1.reachable)
          · rcases Sym2.eq_iff.1 h1 with ⟨-, h3⟩ | ⟨-, h3⟩
            · exact Or.inr (h3 ▸ hsub u2)
            · exact Or.inl (h3 ▸ hsub u2)
      exact hwalk s v p (Or.inl (hsub s))
    -- one of the two sides is finite
    have hfin : ∀ x y : Vertex d, x ∈ C.supp → (openGraph ω).Adj x y → s(x, y) = s(s, t) →
        ((openGraph ω').connectedComponentMk x).supp.Finite → ¬ (openGraph ω').Reachable x y →
        ∀ i : Fin d, ∀ hy : y ∈ C.supp, ∀ hx : x ∈ C.supp, Φ i ⟨y, hy⟩ = Φ i ⟨x, hx⟩ := by
      intro x y hxC hxy hxyst hXfin hnxy i hyC _
      set X := (openGraph ω').connectedComponentMk x with hX
      have hXmem : ∀ v : Vertex d, v ∈ X.supp ↔ (openGraph ω').Reachable x v := by
        intro v
        rw [hX, SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
        exact ⟨fun h => h.symm, fun h => h.symm⟩
      have hFfin : {q : C | q.val ∈ X.supp}.Finite :=
        Set.Finite.preimage Subtype.val_injective.injOn hXfin
      set F : Finset C := hFfin.toFinset with hF
      have hFmem : ∀ q : C, q ∈ F ↔ (openGraph ω').Reachable x q.val := by
        intro q
        rw [hF, Set.Finite.mem_toFinset]
        exact hXmem q.val
      set cx : C := ⟨x, hxC⟩ with hcx
      set cy : C := ⟨y, hyC⟩ with hcy
      have hcxF : cx ∈ F := (hFmem _).2 (hsub x)
      have h0 : ∑ q ∈ F, ∑ z ∈ (componentGraph C).neighborFinset q, (Φ i z - Φ i q) = 0 :=
        Finset.sum_eq_zero fun q _ => hharm i q
      have hsplit2 : ∀ q ∈ F, ∑ z ∈ (componentGraph C).neighborFinset q, (Φ i z - Φ i q)
          = (∑ z ∈ F, if (openGraph ω').Adj q.val z.val then Φ i z - Φ i q else 0)
            + (if q = cx then Φ i cy - Φ i cx else 0) := by
        intro q hq
        rw [← Finset.sum_filter]
        have hN : (componentGraph C).neighborFinset q
            = F.filter (fun z => (openGraph ω').Adj q.val z.val)
              ∪ (if q = cx then {cy} else ∅) := by
          ext z
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter]
          change (openGraph ω).Adj q.val z.val ↔ _
          constructor
          · intro hqz
            rcases (hadj _ _).1 hqz with h1 | h1
            · exact Or.inl ⟨(hFmem z).2 (((hFmem q).1 hq).trans h1.reachable), h1⟩
            · right
              have h2 : s(q.val, z.val) = s(x, y) := h1.trans hxyst.symm
              rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, -⟩
              · rw [if_pos (Subtype.ext h3 : q = cx), Finset.mem_singleton]
                exact Subtype.ext h4
              · exact absurd (h3 ▸ (hFmem q).1 hq) hnxy
          · rintro (⟨-, h1⟩ | h1)
            · exact (hadj _ _).2 (Or.inl h1)
            · split_ifs at h1 with hqx
              · rw [Finset.mem_singleton] at h1
                rw [hqx, h1]
                exact hxy
              · exact absurd h1 (Finset.notMem_empty _)
        have hdisj : Disjoint (F.filter fun z => (openGraph ω').Adj q.val z.val)
            (if q = cx then {cy} else ∅) := by
          split_ifs with hqx
          · rw [Finset.disjoint_singleton_right, Finset.mem_filter]
            rintro ⟨h1, -⟩
            exact hnxy ((hFmem cy).1 h1)
          · exact Finset.disjoint_empty_right _
        rw [hN, Finset.sum_union hdisj]
        congr 1
        split_ifs with hqx
        · rw [Finset.sum_singleton, hqx]
        · exact Finset.sum_empty
      rw [Finset.sum_congr rfl hsplit2, Finset.sum_add_distrib, Finset.sum_ite_eq' F cx,
        if_pos hcxF] at h0
      have hanti : ∑ q ∈ F, ∑ z ∈ F,
          (if (openGraph ω').Adj q.val z.val then Φ i z - Φ i q else 0) = 0 := by
        set T : C → C → ℝ := fun q z =>
          if (openGraph ω').Adj q.val z.val then Φ i z - Φ i q else 0 with hT
        have hTa : ∀ q z, T q z = - T z q := by
          intro q z
          simp only [hT]
          rw [show (openGraph ω').Adj z.val q.val = (openGraph ω').Adj q.val z.val from
            propext ((openGraph ω').adj_comm _ _)]
          split_ifs <;> ring
        have h1 : ∑ q ∈ F, ∑ z ∈ F, T q z = - ∑ q ∈ F, ∑ z ∈ F, T q z := by
          conv_lhs => rw [Finset.sum_comm]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun z _ => hTa z q
        linarith
      rw [hanti, zero_add] at h0
      exact sub_eq_zero.1 h0
    apply hne
    rw [hgrad]
    funext i
    change Φ i b - Φ i a = 0
    have hone : ((openGraph ω').connectedComponentMk s).supp.Finite
        ∨ ((openGraph ω').connectedComponentMk t).supp.Finite := by
      by_contra hc
      rw [not_or] at hc
      have h1 := (eq_uniqueInfiniteComponent_iff h' _).2 hc.1
      have h2 := (eq_uniqueInfiniteComponent_iff h' _).2 hc.2
      exact hnr (SimpleGraph.ConnectedComponent.exact (h1.trans h2.symm))
    rcases hone with hs | ht
    · rw [sub_eq_zero]
      exact hfin s t hsC hstω rfl hs hnr i htC hsC
    · rw [sub_eq_zero]
      exact (hfin t s htC hstω.symm Sym2.eq_swap ht (fun hr => hnr hr.symm) i hsC htC).symm
  -- hence the cluster is the same
  have hsupp : C'.supp = C.supp := by
    have hsame : ((openGraph ω').connectedComponentMk s).supp = C.supp := by
      ext v
      have h1 : (openGraph ω).connectedComponentMk s = C := hsC
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← h1,
        SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
        SimpleGraph.ConnectedComponent.eq, ← open_reachable_iff e s t hst he hreach, hω]
    have h2 : (openGraph ω').connectedComponentMk s = C' :=
      (eq_uniqueInfiniteComponent_iff h' _).2 (by rw [hsame]; exact hinf)
    rw [← h2, hsame]
  refine ⟨⟨h, h', hsupp⟩, fun i => ?_⟩
  have hmem : ∀ v : Vertex d, v ∈ C'.supp ↔ v ∈ C.supp := fun v => by rw [hsupp]
  set a' : C' := ⟨s, (hmem s).2 hsC⟩ with ha'
  set b' : C' := ⟨t, (hmem t).2 htC⟩ with hb'
  obtain ⟨_, huniq', -⟩ := id hG'
  have hΦex' : ∀ j : Fin d, ∃ f : C' → ℝ, IsCorrectedPlane C' (Pi.single j 1) f := by
    intro j
    obtain ⟨f, hf, -⟩ := (huniq' (Pi.single j 1) a').exists
    exact ⟨f, hf⟩
  choose Ψ hΨ using hΦex'
  have hgrad' : grad ω' s t = fun j => Ψ j b' - Ψ j a' := grad_eq hG' h' a' b' Ψ hΨ
  obtain ⟨w, hw⟩ := (hDip d ω' hSL' h' a' b').1
  have hR : 0 ≤ w b' - w a' := by
    have h1 := (((hDip d ω' hSL' h' a' b').2 w hw).2 ∅)
    rw [Finset.sum_empty] at h1
    linarith
  -- the old plane plus a multiple of the dipole is a plane of the closed configuration
  set f : C' → ℝ := fun q => Φ i ⟨q.val, (hmem _).1 q.2⟩ with hf
  set D : ℝ := Φ i b - Φ i a with hD
  set g : C' → ℝ := fun q => f q + D * w q with hg
  have hlapf : ∀ q : C', componentLaplacian C' f q
      = D * ((if q = b' then (1 : ℝ) else 0) - (if q = a' then 1 else 0)) := by
    intro q
    set q0 : C := ⟨q.val, (hmem _).1 q.2⟩ with hq0
    set S' := (componentGraph C').neighborFinset q with hS'
    have hmap : ∀ z ∈ (componentGraph C).neighborFinset q0, z.val ∈ C'.supp :=
      fun z _ => (hmem _).2 z.2
    -- the sum over the neighbours, written in the lattice
    set U : Vertex d → ℝ := fun v => if hv : v ∈ C.supp then Φ i ⟨v, hv⟩ else 0 with hU
    have hUu : ∀ r : C, U r.val = Φ i r := fun r => by
      rw [hU]
      exact dif_pos r.2
    have h1 : componentLaplacian C' f q
        = ∑ v ∈ (openGraph ω').neighborFinset q.val, (U v - U q.val) := by
      unfold componentLaplacian
      refine Finset.sum_bij (fun z _ => z.val) ?_ ?_ ?_ ?_
      · intro z hz
        rw [SimpleGraph.mem_neighborFinset] at hz ⊢
        exact hz
      · intro z _ z' _ h12
        exact Subtype.ext h12
      · intro v hv
        rw [SimpleGraph.mem_neighborFinset] at hv
        exact ⟨⟨v, (C'.mem_supp_congr_adj hv).1 q.2⟩,
          (SimpleGraph.mem_neighborFinset _ _ _).2 hv, rfl⟩
      · intro z _
        rw [hf]
        rw [show U z.val = Φ i ⟨z.val, (hmem _).1 z.2⟩ from hUu ⟨z.val, (hmem _).1 z.2⟩,
          show U q.val = Φ i q0 from hUu q0]
    have h2 : componentLaplacian C (Φ i) q0
        = ∑ v ∈ (openGraph ω).neighborFinset q.val, (U v - U q.val) := by
      unfold componentLaplacian
      refine Finset.sum_bij (fun z _ => z.val) ?_ ?_ ?_ ?_
      · intro z hz
        rw [SimpleGraph.mem_neighborFinset] at hz ⊢
        exact hz
      · intro z _ z' _ h12
        exact Subtype.ext h12
      · intro v hv
        rw [SimpleGraph.mem_neighborFinset] at hv
        exact ⟨⟨v, (C.mem_supp_congr_adj hv).1 q0.2⟩,
          (SimpleGraph.mem_neighborFinset _ _ _).2 hv, rfl⟩
      · intro z _
        rw [hUu, show U q.val = Φ i q0 from hUu q0]
    rw [hharm i q0] at h2
    have hins : ∀ x y : Vertex d, q.val = x → s(x, y) = s(s, t) → (openGraph ω).Adj x y →
        ¬ (openGraph ω').Adj x y → (∀ v, s(x, v) = s(s, t) → v = y) →
        componentLaplacian C' f q = - (U y - U x) := by
      intro x y hqx hxy hω1 hω2 huni
      have hN : (openGraph ω).neighborFinset q.val
          = insert y ((openGraph ω').neighborFinset q.val) := by
        ext v
        rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
          hadj, hqx, or_comm]
        refine or_congr ⟨huni v, fun hv => ?_⟩ Iff.rfl
        rw [hv]
        exact hxy
      rw [hN, Finset.sum_insert (by rw [SimpleGraph.mem_neighborFinset, hqx]; exact hω2),
        ← h1, hqx] at h2
      linarith
    have hUs : U s = Φ i a := hUu a
    have hUt : U t = Φ i b := hUu b
    by_cases hqs : q.val = s
    · have hqa : q = a' := Subtype.ext hqs
      have hqb : q ≠ b' := fun hc => hst.ne (hqs.symm.trans (congrArg Subtype.val hc))
      rw [hins s t hqs rfl hstω hstω' (fun v hv => Sym2.congr_right.1 hv), if_neg hqb,
        if_pos hqa, hUs, hUt, hD]
      ring
    by_cases hqt : q.val = t
    · have hqb : q = b' := Subtype.ext hqt
      have hqa : q ≠ a' := fun hc => hqs (congrArg Subtype.val hc)
      rw [hins t s hqt Sym2.eq_swap hstω.symm (fun hc => hstω' hc.symm)
        (fun v hv => Sym2.congr_right.1 (hv.trans Sym2.eq_swap)), if_pos hqb,
        if_neg hqa, hUs, hUt, hD]
      ring
    · have hN : (openGraph ω).neighborFinset q.val = (openGraph ω').neighborFinset q.val := by
        ext v
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, hadj]
        refine ⟨fun hc => hc.resolve_right fun hc => ?_, Or.inl⟩
        rcases Sym2.eq_iff.1 hc with ⟨h3, -⟩ | ⟨h3, -⟩
        · exact hqs h3
        · exact hqt h3
      rw [hN, ← h1] at h2
      rw [← h2, if_neg (fun hc => hqt (congrArg Subtype.val hc)),
        if_neg (fun hc => hqs (congrArg Subtype.val hc))]
      ring
  have hgplane : IsCorrectedPlane C' (Pi.single i 1) g := by
    rw [isCorrectedPlane_iff_harmonic_and_slope_asymptotics]
    refine ⟨fun q => ?_, fun ε hε => ?_⟩
    · have h1 : componentLaplacian C' g q
          = componentLaplacian C' f q + D * componentLaplacian C' w q := by
        unfold componentLaplacian
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hg]
        ring
      rw [h1, hlapf, hw.1]
      ring
    · obtain ⟨M, hM⟩ := hw.2
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a')
      obtain ⟨R₀, hR₀, has⟩ := (hΦ i).2 (ε / 2) (by positivity)
      refine ⟨max R₀ (2 * (|D| * M) / ε), lt_max_of_lt_left hR₀, fun R hR q hq => ?_⟩
      have h1 := has R ((le_max_left _ _).trans hR) ⟨q.val, (hmem _).1 q.2⟩ (by
        rw [mem_componentEuclideanBall] at hq ⊢
        exact hq)
      have h2 : |D * w q| ≤ ε / 2 * R := by
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_left (hM q) (abs_nonneg _)).trans ?_
        have h3 := (le_max_right _ _).trans hR
        rw [div_le_iff₀ hε] at h3
        linarith
      have h4 : componentSlope C' (Pi.single i 1) q
          = componentSlope C (Pi.single i 1) ⟨q.val, (hmem _).1 q.2⟩ := rfl
      rw [h4]
      have h5 := abs_add_le (f q - componentSlope C (Pi.single i 1) ⟨q.val, (hmem _).1 q.2⟩)
        (D * w q)
      have h6 : g q - componentSlope C (Pi.single i 1) ⟨q.val, (hmem _).1 q.2⟩
          = (f q - componentSlope C (Pi.single i 1) ⟨q.val, (hmem _).1 q.2⟩) + D * w q := by
        rw [hg]
        ring
      rw [h6]
      refine h5.trans ?_
      have h7 : |f q - componentSlope C (Pi.single i 1) ⟨q.val, (hmem _).1 q.2⟩| ≤ ε / 2 * R := h1
      linarith
  -- uniqueness identifies it with the plane of the closed configuration
  have hsubc : ∀ φ : C' → ℝ, IsCorrectedPlane C' (Pi.single i 1) φ →
      IsCorrectedPlane C' (Pi.single i 1) (φ - fun _ => φ a') ∧ (φ - fun _ => φ a' : C' → ℝ) a' = 0 := by
    intro φ hφ
    have h1 := isCorrectedPlane_sub C' hφ (isCorrectedPlane_const C' (φ a'))
    rw [sub_zero] at h1
    exact ⟨h1, sub_self _⟩
  have h1 := (huniq' (Pi.single i 1) a').unique (hsubc _ (hΨ i)) (hsubc _ hgplane)
  have h2 := congrFun h1 b'
  simp only [Pi.sub_apply] at h2
  have h3 : g b' - g a' = D * (1 + (w b' - w a')) := by
    have h4 : f b' = Φ i b := rfl
    have h5 : f a' = Φ i a := rfl
    rw [hg]
    change (f b' + D * w b') - (f a' + D * w a') = _
    rw [h4, h5, hD]
    ring
  rw [hgrad, hgrad']
  change |D| ≤ |Ψ i b' - Ψ i a'|
  rw [h2, h3, abs_mul]
  refine le_mul_of_one_le_right (abs_nonneg _) ?_
  rw [abs_of_nonneg (by linarith)]
  linarith

end IntegerRigidity.CutR
