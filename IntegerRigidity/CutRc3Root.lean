/-
The measurability step of the radius piece from its parts, which enter here as hypotheses and are
proved in `Rc3Proof.lean`. The result belongs to Problem 1.4.
-/
import IntegerRigidity.CutRc3

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology

namespace IntegerRigidity.CutRc3

open LatticeProb.Percolation IntegerRigidity.CutR Rigidity.Corrector.GeneralDim

theorem assembly_holds : Assembly := by
  classical
  intro hbox hlim hmeas hchanged hdip hgrad d _ p hs c C j r
  have hL : BoxLimitStatement := hlim hbox hdip
  have hM : BoxMeasurableStatement := hmeas hbox
  obtain ⟨hgm, -, hgae⟩ := hgrad d p hs
  set e1 : Vertex d := Pi.single j 1 with he1
  -- one bond, to read the good event of the unchanged configuration
  have hbond : (∑ i, |(0 : Vertex d) i - e1 i|) = 1 := by
    rw [Finset.sum_eq_single j]
    · simp [he1]
    · intro i _ hij
      simp [he1, Pi.single_eq_of_ne hij]
    · simp
  let e : Bond d := ⟨s((0 : Vertex d), e1), 0, e1, rfl, hbond⟩
  have hgood : ∀ᵐ ω ∂latticeBondLaw d p, GoodSample ω ∧ SublinearConst ω := by
    filter_upwards [hchanged d p hs] with ω hω
    have h := hω e (ω e)
    have hself : setBond e (ω e) ω = ω := Function.update_eq_self e ω
    rwa [hself] at h
  -- the differences of the dipole potential as a measurable function
  set δ : Configuration d → Vertex d → Vertex d → ℝ := fun ω x y =>
    limsup (fun n : ℕ => boxSol ω 0 e1 n y - boxSol ω 0 e1 n x) atTop with hδ
  have hδm : ∀ x y, Measurable (fun ω => δ ω x y) := fun x y =>
    Measurable.limsup fun n => (hM d 0 e1 n y).sub (hM d 0 e1 n x)
  have hcube : (cube (0 : Vertex d) (2 * r)).Finite := by
    refine (Set.Finite.pi fun _ : Fin d =>
      Set.finite_Icc (-((2 * r : ℕ) : ℤ)) ((2 * r : ℕ) : ℤ)).subset fun y hy i _ => ?_
    have := hy i
    rw [Pi.zero_apply, sub_zero] at this
    exact Set.mem_Icc.mpr (abs_le.mp this)
  set F : Finset (Vertex d × Vertex d) :=
    (hcube.toFinset ×ˢ hcube.toFinset).filter (fun v =>
      v.1 ∈ cube (0 : Vertex d) (2 * r) \ cube 0 r ∧
        v.2 ∈ cube (0 : Vertex d) (2 * r) \ cube 0 r) with hF
  set g : Configuration d → Vertex d × Vertex d → ℝ := fun ω v =>
    ((r : ℝ) ^ d * δ ω v.1 v.2 - (r : ℝ) ^ d *
      ∑ i, grad ω v.1 v.2 i *
        profileGrad c (grad ω 0 e1) (fun k => (re v.1 k + re v.2 k) / 2) i) ^ 2 with hg
  set E : Configuration d → ℝ := fun ω =>
    ∑ v ∈ F, if (openGraph ω).Adj v.1 v.2 ∧ ω ∈ infiniteComponentEvent v.1 then g ω v else 0
    with hE
  have hgm' : ∀ (s t : Vertex d) (i : Fin d),
      AEMeasurable (fun ω => grad ω s t i) (latticeBondLaw d p) := hgm
  have hEm : AEMeasurable E (latticeBondLaw d p) := by
    refine Finset.aemeasurable_fun_sum F fun v _ => ?_
    have hset : MeasurableSet {ω : Configuration d |
        (openGraph ω).Adj v.1 v.2 ∧ ω ∈ infiniteComponentEvent v.1} :=
      (measurableSet_openGraph_adj v.1 v.2).inter (measurableSet_infiniteComponentEvent v.1)
    have hgv : AEMeasurable (fun ω => g ω v) (latticeBondLaw d p) := by
      refine AEMeasurable.pow_const (AEMeasurable.sub ((hδm _ _).aemeasurable.const_mul _)
        (AEMeasurable.const_mul (Finset.aemeasurable_fun_sum _ fun i _ => ?_) _)) _
      refine (hgm' _ _ i).mul ?_
      unfold profileGrad
      refine AEMeasurable.const_mul (AEMeasurable.sub ((hgm' _ _ i).div_const _) ?_) _
      refine AEMeasurable.div_const (AEMeasurable.mul_const (AEMeasurable.const_mul
        (Finset.aemeasurable_fun_sum _ fun k _ => (hgm' _ _ k).mul_const _) _) _) _
    have heq : (fun ω => if (openGraph ω).Adj v.1 v.2 ∧ ω ∈ infiniteComponentEvent v.1
          then g ω v else 0) =
        {ω : Configuration d | (openGraph ω).Adj v.1 v.2 ∧
          ω ∈ infiniteComponentEvent v.1}.indicator (fun ω => g ω v) := by
      funext ω
      simp only [Set.indicator_apply, Set.mem_setOf_eq]
    rw [heq]
    exact hgv.indicator hset
  have hnm : AEMeasurable (fun ω => C * (1 + norm2 (grad ω 0 e1) ^ 2) *
      (r : ℝ) ^ ((d : ℝ) - 1 / 10)) (latticeBondLaw d p) := by
    refine AEMeasurable.mul_const (AEMeasurable.const_mul (AEMeasurable.const_add
      (AEMeasurable.pow_const ?_ _) _) _) _
    unfold norm2
    exact (Finset.aemeasurable_fun_sum _ fun i _ => (hgm' _ _ i).pow_const _).sqrt
  set T : Set (Configuration d) :=
    infiniteComponentEvent 0 ∩ infiniteComponentEvent e1 ∩
      {ω | C * (1 + norm2 (grad ω 0 e1) ^ 2) * (r : ℝ) ^ ((d : ℝ) - 1 / 10) < E ω} with hT
  have hTm : NullMeasurableSet T (latticeBondLaw d p) :=
    ((measurableSet_infiniteComponentEvent 0).inter
      (measurableSet_infiniteComponentEvent e1)).nullMeasurableSet.inter
        (nullMeasurableSet_lt hnm hEm)
  refine hTm.congr (Filter.eventuallyEq_set.mpr ?_)
  filter_upwards [hgood, hgae] with ω hω hgω
  obtain ⟨⟨h, hplane, -⟩, hsub⟩ := hω
  -- the value of the two-scale error on this configuration
  have key : ∀ (a b : uniqueInfiniteComponent h) (Φ : Fin d → uniqueInfiniteComponent h → ℝ)
      (w : uniqueInfiniteComponent h → ℝ), a.val = 0 → b.val = e1 →
      IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ →
      IsDipole (uniqueInfiniteComponent h) a b w →
      (fun i => Φ i b - Φ i a) = grad ω 0 e1 ∧
        twoScaleError (uniqueInfiniteComponent h) Φ w c (fun i => Φ i b - Φ i a) r = E ω := by
    intro a b Φ w ha hb hΦ hw
    have hgr := hgω h Φ hΦ
    have hα : (fun i => Φ i b - Φ i a) = grad ω 0 e1 := by
      rw [← ha, ← hb]
      exact (hgr a b).symm
    refine ⟨hα, ?_⟩
    have hδw : ∀ x y : uniqueInfiniteComponent h, δ ω x.val y.val = w y - w x := by
      intro x y
      have ht := hL d ω hsub h a b w hw y x
      rw [ha, hb] at ht
      exact ht.limsup_eq
    set S : Set (uniqueInfiniteComponent h × uniqueInfiniteComponent h) :=
      {e | (openGraph ω).Adj e.1.val e.2.val ∧
        e.1.val ∈ cube (0 : Vertex d) (2 * r) \ cube 0 r ∧
        e.2.val ∈ cube (0 : Vertex d) (2 * r) \ cube 0 r} with hS
    let ι : uniqueInfiniteComponent h × uniqueInfiniteComponent h → Vertex d × Vertex d :=
      fun e => (e.1.val, e.2.val)
    have hinj : Set.InjOn ι S := by
      intro x _ y _ hxy
      have h1 := congrArg Prod.fst hxy
      have h2 := congrArg Prod.snd hxy
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    have himage : ι '' S =
        ↑(F.filter fun v => (openGraph ω).Adj v.1 v.2 ∧ ω ∈ infiniteComponentEvent v.1) := by
      ext v
      rw [Finset.coe_filter]
      constructor
      · rintro ⟨x, ⟨hadj, h1, h2⟩, rfl⟩
        refine ⟨?_, hadj, (mem_uniqueInfiniteComponent_iff h _).mp x.1.property⟩
        rw [hF, Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
          Set.Finite.mem_toFinset]
        exact ⟨⟨h1.1, h2.1⟩, h1, h2⟩
      · rintro ⟨hvF, hadj, hinf⟩
        rw [hF, Finset.mem_filter] at hvF
        have hx : v.1 ∈ (uniqueInfiniteComponent h).supp :=
          (mem_uniqueInfiniteComponent_iff h _).mpr hinf
        have hy : v.2 ∈ (uniqueInfiniteComponent h).supp :=
          (SimpleGraph.ConnectedComponent.mem_supp_congr_adj _ hadj).mp hx
        exact ⟨(⟨v.1, hx⟩, ⟨v.2, hy⟩), ⟨hadj, hvF.2.1, hvF.2.2⟩, rfl⟩
    have hterm : twoScaleError (uniqueInfiniteComponent h) Φ w c (fun i => Φ i b - Φ i a) r
        = ∑ᶠ e ∈ S, g ω (ι e) := by
      unfold twoScaleError
      refine finsum_mem_congr rfl fun x _ => ?_
      have hd : δ ω x.1.val x.2.val = w x.2 - w x.1 := hδw x.1 x.2
      have hg1 : ∀ i, grad ω x.1.val x.2.val i = Φ i x.2 - Φ i x.1 :=
        fun i => congrFun (hgr x.1 x.2) i
      simp only [hg, ι, hd, hg1, hα]
    rw [hterm, ← finsum_mem_image (f := g ω) hinj, himage, finsum_mem_coe_finset,
      Finset.sum_filter]
  show ω ∈ T ↔ lemma52Failure ω c C j r
  constructor
  · rintro ⟨⟨h0, h1⟩, hlt⟩
    let a : uniqueInfiniteComponent h := ⟨0, (mem_uniqueInfiniteComponent_iff h _).mpr h0⟩
    let b : uniqueInfiniteComponent h := ⟨e1, (mem_uniqueInfiniteComponent_iff h _).mpr h1⟩
    choose Φ hΦ using fun i : Fin d => (hplane (Pi.single i 1) a).exists
    have hcoord : IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ := fun i => (hΦ i).1
    obtain ⟨w, hw⟩ := (hdip d ω hsub h a b).1
    obtain ⟨hα, herr⟩ := key a b Φ w rfl rfl hcoord hw
    refine ⟨h, a, b, Φ, w, rfl, rfl, hcoord, hw, ?_⟩
    rw [herr, hα]
    exact hlt
  · rintro ⟨h', a, b, Φ, w, ha, hb, hΦ, hw, hlt⟩
    have h0 : ω ∈ infiniteComponentEvent (0 : Vertex d) := by
      have := (mem_uniqueInfiniteComponent_iff h' _).mp a.property
      rwa [ha] at this
    have h1 : ω ∈ infiniteComponentEvent e1 := by
      have := (mem_uniqueInfiniteComponent_iff h' _).mp b.property
      rwa [hb] at this
    obtain ⟨hα, herr⟩ := key a b Φ w ha hb hΦ hw
    rw [herr, hα] at hlt
    exact ⟨⟨h0, h1⟩, hlt⟩

end IntegerRigidity.CutRc3
