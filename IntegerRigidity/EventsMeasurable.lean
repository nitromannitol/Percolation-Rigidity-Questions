import IntegerRigidity.Rc3Proof

/-!
Measurability of the two events which are averaged in the radius piece, for Problem 1.4. A witness
depends on the configuration only through finitely many adjacencies and finitely many cluster
memberships. The dipole potential is global, but its differences are limits
of solutions in finite boxes, which are measurable.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology
open scoped BigOperators

namespace IntegerRigidity.CutR

open LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Corrector.GeneralDim

variable {d : ℕ}

/-- `v` lies in the unique infinite cluster. -/
private def InCl (ω : Configuration d) (v : Vertex d) : Prop :=
  ∃ h : HasUniqueInfiniteOpenComponent ω, v ∈ (uniqueInfiniteComponent h).supp

private lemma measurableSet_inCl (v : Vertex d) :
    MeasurableSet {ω : Configuration d | InCl ω v} := by
  have h := MeasurableSet.subtype_image (measurableSet_uniqueInfiniteComponentEvent d)
    (measurableSet_mem_uniqueInfiniteComponent (d := d) v)
  convert h using 1
  ext ω
  constructor
  · rintro ⟨h, hv⟩
    exact ⟨⟨ω, h⟩, hv, rfl⟩
  · rintro ⟨⟨η, hη⟩, hv, rfl⟩
    exact ⟨hη, hv⟩

private lemma measurableSet_goodSet (K : ℕ) (P : List (Vertex d)) (z : Vertex d) :
    MeasurableSet {ω : Configuration d | InE1 K P ω z ∧ InCl ω (z + P.getD 0 0)} := by
  refine MeasurableSet.inter ?_ (measurableSet_inCl _)
  have h : ∀ x y : Vertex d, Measurable fun ω : Configuration d => (openGraph ω).Adj x y :=
    fun x y => measurableSet_setOf.1 (measurableSet_openGraph_adj x y)
  refine measurableSet_setOf.2 ?_
  refine Measurable.forall fun x => Measurable.forall fun y => ?_
  refine measurable_const.imp (measurable_const.imp (measurable_const.imp
    (measurable_const.imp ?_)))
  exact (measurable_const.imp (h x y)).and (measurable_const.imp (measurable_const.imp (h x y).not))

/-! ### The witness -/

private lemma measurableSet_witness (K : ℕ) (P : List (Vertex d)) (x : Vertex d) (L : ℕ)
    (s t : Vertex d) : MeasurableSet {ω : Configuration d | Witness ω K P x L s t} := by
  classical
  set Q : Finset (Vertex d) :=
    Fintype.piFinset fun i : Fin d => Finset.Icc (x i - (L : ℤ)) (x i + L) with hQ
  set V : Finset (Vertex d) := Q ∪ Q.biUnion (fun y => nbrFinset y)
    ∪ Q.image (fun z => z + P.getD 0 0) ∪ Q.image (fun z => z + P.getD 1 0) ∪ {s, t} with hV
  have hQmem : ∀ y : Vertex d, y ∈ innerCube x L → y ∈ Q := by
    intro y hy
    rw [hQ, Fintype.mem_piFinset]
    intro i
    have h := abs_le.1 (hy i).le
    rw [Finset.mem_Icc]
    omega
  have hQV : ∀ y ∈ Q, y ∈ V := by
    intro y hy
    simp only [hV, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl hy)))
  have hNV : ∀ y ∈ Q, ∀ z ∈ nbrFinset y, z ∈ V := by
    intro y hy z hz
    simp only [hV, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨y, hy, hz⟩)))
  have h0V : ∀ y ∈ Q, y + P.getD 0 0 ∈ V := by
    intro y hy
    simp only [hV, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem _ hy)))
  have h1V : ∀ y ∈ Q, y + P.getD 1 0 ∈ V := by
    intro y hy
    simp only [hV, Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_image_of_mem _ hy))
  have hsV : s ∈ V := by simp [hV]
  have htV : t ∈ V := by simp [hV]
  -- the finite data
  set F : Configuration d → (V × V → Prop) × (V → Prop) := fun ω =>
    (fun e => (openGraph ω).Adj e.1.val e.2.val, fun v => InCl ω v.val) with hF
  have hFm : Measurable F := by
    refine Measurable.prodMk (measurable_pi_lambda _ fun e => ?_)
      (measurable_pi_lambda _ fun v => ?_)
    · exact measurableSet_setOf.1 (measurableSet_openGraph_adj _ _)
    · exact measurableSet_setOf.1 (measurableSet_inCl _)
  have htransfer : ∀ ω ω' : Configuration d, F ω = F ω' → HasUniqueInfiniteOpenComponent ω' →
      Witness ω K P x L s t → Witness ω' K P x L s t := by
    rintro ω ω' hFF h' ⟨h, a, b, u, ha, hb, hharm, hflat, hone⟩
    let C : OpenComponent ω := uniqueInfiniteComponent h
    let C' : OpenComponent ω' := uniqueInfiniteComponent h'
    have hadj : ∀ p ∈ V, ∀ q ∈ V, ((openGraph ω).Adj p q ↔ (openGraph ω').Adj p q) :=
      fun p hp q hq => iff_of_eq (congrFun (congrArg Prod.fst hFF) (⟨p, hp⟩, ⟨q, hq⟩))
    have hmem : ∀ v ∈ V, (v ∈ C.supp ↔ v ∈ C'.supp) := by
      intro v hv
      have h1 : InCl ω v = InCl ω' v := congrFun (congrArg Prod.snd hFF) ⟨v, hv⟩
      have h2 : InCl ω v ↔ v ∈ C.supp := ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨h, hm⟩⟩
      have h3 : InCl ω' v ↔ v ∈ C'.supp := ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨h', hm⟩⟩
      rw [← h2, ← h3, h1]
    set U : Vertex d → ℝ := fun v => if hv : v ∈ C.supp then u ⟨v, hv⟩ else 0 with hU
    have hUu : ∀ q : C, U q.val = u q := fun q => by
      rw [hU]
      exact dif_pos q.2
    have haV : a.val ∈ V := by rw [ha]; exact hsV
    have hbV : b.val ∈ V := by rw [hb]; exact htV
    refine ⟨h', ⟨a.val, (hmem _ haV).1 a.2⟩, ⟨b.val, (hmem _ hbV).1 b.2⟩,
      fun q => U q.val, ha, hb, ?_, ?_, ?_⟩
    · intro y hy
      have hyQ := hQmem _ hy
      have hyC : y.val ∈ C.supp := (hmem _ (hQV _ hyQ)).2 y.2
      have hiff : ∀ v : Vertex d, (openGraph ω).Adj y.val v ↔ (openGraph ω').Adj y.val v := by
        intro v
        by_cases hv : v ∈ nbrFinset y.val
        · exact hadj _ (hQV _ hyQ) _ (hNV _ hyQ _ hv)
        · have hno : ∀ η : Configuration d, ¬ (openGraph η).Adj y.val v := fun η he =>
            hv (Graph.Zd.mem_nbrFinset.mpr (Graph.Zd.adj_iff.mp (openGraph_le η he)))
          exact iff_of_false (hno ω) (hno ω')
      have hsum : componentLaplacian C' (fun q => U q.val) y
          = componentLaplacian C u ⟨y.val, hyC⟩ := by
        unfold componentLaplacian
        refine Finset.sum_bij (fun z hz => (⟨z.val, ?_⟩ : C)) ?_ ?_ ?_ ?_
        · rw [SimpleGraph.mem_neighborFinset] at hz
          have h1 : (openGraph ω').Adj y.val z.val := hz
          exact (C.mem_supp_congr_adj ((hiff _).2 h1)).1 hyC
        · intro z hz
          rw [SimpleGraph.mem_neighborFinset] at hz ⊢
          exact (hiff z.val).2 hz
        · intro z1 _ z2 _ h12
          have h3 : z1.val = z2.val := congrArg (fun q : C => q.val) h12
          exact Subtype.ext h3
        · intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          have h1 : (openGraph ω').Adj y.val w.val := (hiff _).1 hw
          refine ⟨⟨w.val, (C'.mem_supp_congr_adj h1).1 y.2⟩,
            (SimpleGraph.mem_neighborFinset _ _ _).2 h1, rfl⟩
        · intro z hz
          rw [SimpleGraph.mem_neighborFinset] at hz
          have h1 : (openGraph ω').Adj y.val z.val := hz
          have h2 : z.val ∈ C.supp := (C.mem_supp_congr_adj ((hiff _).2 h1)).1 hyC
          rw [show u (⟨z.val, h2⟩ : C) = U z.val from (hUu ⟨z.val, h2⟩).symm,
            show u (⟨y.val, hyC⟩ : C) = U y.val from (hUu ⟨y.val, hyC⟩).symm]
      rw [hsum]
      exact hharm ⟨y.val, hyC⟩ hy
    · intro z hz hzL s' t' hs' ht'
      have hzz : z ∈ cube z K := fun i => by simp
      have hzQ := hQmem z (hzL hzz)
      have hs'C : s'.val ∈ C.supp := (hmem _ (hs' ▸ h0V _ hzQ)).2 s'.2
      have ht'C : t'.val ∈ C.supp := (hmem _ (ht' ▸ h1V _ hzQ)).2 t'.2
      have hzg : z ∈ goodSet C K P := by
        refine ⟨?_, (hmem _ (h0V _ hzQ)).2 hz.2⟩
        intro p1 p2 hnn hp1 hp2 hint
        have hVof : ∀ p : Vertex d, p ∈ cube z K → p ∈ V :=
          fun p hp => hQV _ (hQmem _ (hzL hp))
        have h12 := hadj p1 (hVof _ hp1) p2 (hVof _ hp2)
        have h9 := hz.1 p1 p2 hnn hp1 hp2 hint
        exact ⟨fun hp => h12.2 (h9.1 hp), fun hp hor hc => h9.2 hp hor (h12.1 hc)⟩
      have h4 := hflat z hzg hzL ⟨s'.val, hs'C⟩ ⟨t'.val, ht'C⟩ hs' ht'
      change U s'.val = U t'.val
      rw [hUu ⟨s'.val, hs'C⟩, hUu ⟨t'.val, ht'C⟩]
      exact h4
    · change U b.val - U a.val = 1
      rw [hUu, hUu]
      exact hone
  have hset : {ω : Configuration d | Witness ω K P x L s t}
      = uniqueInfiniteComponentEvent d
        ∩ F ⁻¹' (F '' {ω | Witness ω K P x L s t}) := by
    ext ω
    constructor
    · intro hω
      obtain ⟨h, -⟩ := id hω
      exact ⟨h, ω, hω, rfl⟩
    · rintro ⟨h, η, hη, hηω⟩
      exact htransfer η ω hηω h hη
  rw [hset]
  exact (measurableSet_uniqueInfiniteComponentEvent d).inter
    (hFm (Set.toFinite _).measurableSet)

/-! ### The two events -/

theorem eventsMeasurable_holds : EventsMeasurable := by
  intro hCB hDip hGrad d _ p hs K P κ j x L r R
  classical
  set μ := latticeBondLaw d p with hμ
  have hxy : (nearestNeighborGraph d).Adj x (x + Pi.single j 1) := ⟨j, Or.inl rfl⟩
  set y : Vertex d := x + Pi.single j 1 with hy
  constructor
  · set e : Bond d := bondOfAdjacent hxy with he
    have hset : toggledEvent K P κ j x L
        = {ω : Configuration d | ω e = false} ∩ {ω | InCl ω x} ∩ {ω | InCl ω y}
          ∩ {ω | κ ≤ norm2 (grad ω x y)}
          ∩ setBond e true ⁻¹' {ω | Witness ω K P x L x y} := by
      ext ω
      constructor
      · rintro ⟨e', he', hclosed, ⟨h, hxC, hyC⟩, hκ, hw⟩
        have hee : e' = e := Subtype.ext he'
        subst hee
        exact ⟨⟨⟨⟨hclosed, h, hxC⟩, h, hyC⟩, hκ⟩, hw⟩
      · rintro ⟨⟨⟨⟨hclosed, h, hxC⟩, _, hyC⟩, hκ⟩, hw⟩
        exact ⟨e, rfl, hclosed, ⟨h, hxC, hyC⟩, hκ, hw⟩
    rw [hset]
    have hg : AEMeasurable (fun ω : Configuration d => norm2 (grad ω x y)) μ := by
      unfold norm2
      refine Real.continuous_sqrt.measurable.comp_aemeasurable ?_
      refine Finset.aemeasurable_fun_sum _ fun i _ => ?_
      exact ((hGrad d p hs).1 x y i).pow_const 2
    refine NullMeasurableSet.inter (NullMeasurableSet.inter ?_ ?_) ?_
    · refine (MeasurableSet.inter (MeasurableSet.inter ?_ (measurableSet_inCl x))
        (measurableSet_inCl y)).nullMeasurableSet
      exact measurableSet_eq_fun (measurable_pi_apply e) measurable_const
    · exact nullMeasurableSet_le aemeasurable_const hg
    · exact (measurable_setBond e true (measurableSet_witness K P x L x y)).nullMeasurableSet
  · have hBL : IntegerRigidity.CutRc3.BoxLimitStatement :=
      IntegerRigidity.CutRc3.boxLimit_holds IntegerRigidity.CutRc3.boxSolutions_holds hDip
    set δ : Vertex d → Vertex d → Configuration d → ℝ := fun p1 p2 ω =>
      limsup (fun n : ℕ => IntegerRigidity.CutRc3.boxSol ω x y n p2
        - IntegerRigidity.CutRc3.boxSol ω x y n p1) atTop with hδ
    have hδm : ∀ p1 p2, Measurable (δ p1 p2) := by
      intro p1 p2
      exact Measurable.limsup fun n =>
        (IntegerRigidity.CutRc3.boxMeasurableStatement_holds d x y n p2).sub
          (IntegerRigidity.CutRc3.boxMeasurableStatement_holds d x y n p1)
    set G : Set (Configuration d) := {ω | InCl ω x} ∩ {ω | InCl ω y} ∩ {ω | δ x y ω ≤ R}
      ∩ ⋃ z : Vertex d, {ω | z ∈ cube x (2 * r - K) ∧ z ∉ cube x (r + K)}
        ∩ {ω | InE1 K P ω z ∧ InCl ω (z + P.getD 0 0)} ∩ {ω | InCl ω (z + P.getD 1 0)}
        ∩ {ω | R⁻¹ ≤ |δ (z + P.getD 0 0) (z + P.getD 1 0) ω|} with hG
    have hGm : MeasurableSet G := by
      refine MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter
        (measurableSet_inCl x) (measurableSet_inCl y))
        (measurableSet_le (hδm x y) measurable_const)) ?_
      refine MeasurableSet.iUnion fun z => ?_
      refine MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter
        (MeasurableSet.const _) (measurableSet_goodSet K P z)) (measurableSet_inCl _)) ?_
      exact measurableSet_le measurable_const (continuous_abs.measurable.comp (hδm _ _))
    refine hGm.nullMeasurableSet.congr ?_
    -- a bond exists, so almost every configuration has only constant sublinear functions
    have hsub : ∀ᵐ ω ∂μ, SublinearConst ω := by
      filter_upwards [hCB d p hs] with ω hω
      set e₀ : Bond d := bondOfAdjacent hxy
      have h := (hω e₀ (ω e₀)).2
      have h1 : setBond e₀ (ω e₀) ω = ω := by
        unfold setBond
        exact Function.update_eq_self _ _
      rwa [h1] at h
    filter_upwards [hsub] with ω hω
    refine propext ?_
    change ω ∈ G ↔ dipoleEvent ω K P x j r R
    have hlim : ∀ (h : HasUniqueInfiniteOpenComponent ω) (a b : uniqueInfiniteComponent h)
        (w : uniqueInfiniteComponent h → ℝ), a.val = x → b.val = y →
        IsDipole (uniqueInfiniteComponent h) a b w →
        ∀ s t : uniqueInfiniteComponent h, δ s.val t.val ω = w t - w s := by
      intro h a b w ha hb hw s t
      have h1 := hBL d ω hω h a b w hw t s
      rw [ha, hb] at h1
      exact h1.limsup_eq
    constructor
    · rintro ⟨⟨⟨⟨h, hxC⟩, ⟨_, hyC⟩⟩, hR⟩, hz⟩
      obtain ⟨z, ⟨⟨⟨hzc, hzg⟩, ⟨_, h1C⟩⟩, hbig⟩⟩ := Set.mem_iUnion.1 hz
      set a : uniqueInfiniteComponent h := ⟨x, hxC⟩ with ha
      set b : uniqueInfiniteComponent h := ⟨y, hyC⟩ with hb
      obtain ⟨w, hw⟩ := (hDip d ω hω h a b).1
      have h0C : z + P.getD 0 0 ∈ (uniqueInfiniteComponent h).supp := by
        obtain ⟨_, hm⟩ := hzg.2
        exact hm
      refine ⟨h, a, b, w, rfl, rfl, hw, ?_, z, ⟨hzg.1, h0C⟩, hzc.1, hzc.2,
        ⟨_, h0C⟩, ⟨_, h1C⟩, rfl, rfl, ?_⟩
      · rw [← hlim h a b w rfl rfl hw a b]
        exact hR
      · rw [← hlim h a b w rfl rfl hw ⟨_, h0C⟩ ⟨_, h1C⟩]
        exact hbig
    · rintro ⟨h, a, b, w, ha, hb, hw, hR, z, hzg, hz1, hz2, s, t, hs', ht', hbig⟩
      refine ⟨⟨⟨⟨h, ha ▸ a.2⟩, ⟨h, ?_⟩⟩, ?_⟩, Set.mem_iUnion.2 ⟨z, ⟨⟨⟨hz1, hz2⟩,
        hzg.1, h, hzg.2⟩, h, ht' ▸ t.2⟩, ?_⟩⟩
      · rw [hy, ← hb]
        exact b.2
      · change δ x y ω ≤ R
        have h1 := hlim h a b w ha hb hw a b
        rw [ha, hb] at h1
        rw [h1]
        exact hR
      · change R⁻¹ ≤ |δ (z + P.getD 0 0) (z + P.getD 1 0) ω|
        rw [← hs', ← ht', hlim h a b w ha hb hw s t]
        exact hbig

end IntegerRigidity.CutR
