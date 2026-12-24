import IntegerRigidity.CutT
import LatticeProb.Prob.Percolation.LatticeBondProbability

/-!
The facts of the transfer piece which do not use the bridge: the blocks of bonds of the disjoint
cubes, the dependence of the reduced space on the outer bonds, stationarity of the events, and the
limit of the counting bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology

namespace IntegerRigidity.CutT

open LatticeProb.Percolation

variable {d : ℕ}

private lemma nbr_cube' {x y z : Vertex d} {K : ℕ} (h : (nearestNeighborGraph d).Adj x y)
    (hx : x ∈ innerCube z K) : y ∈ cube z K := by
  intro i
  have h1 : |y i - x i| ≤ 1 := by
    obtain ⟨j, hj | hj⟩ := LatticeProb.Graph.Zd.adj_iff.mp h
    all_goals
      rw [hj]
      simp only [LatticeProb.unit, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
      split_ifs <;> norm_num
  have h1 := abs_le.1 h1
  have h2 : |x i - z i| < (K : ℤ) := hx i
  rw [abs_lt] at h2
  rw [abs_le]
  omega

private lemma cube_finite (z : Vertex d) (K : ℕ) : (cube z K).Finite := by
  refine (Fintype.piFinset fun i : Fin d =>
    Finset.Icc (z i - (K : ℤ)) (z i + K)).finite_toSet.subset fun y hy => ?_
  refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_)
  have h := abs_le.1 (hy i)
  omega

private lemma bonds_finite {S : Set (Vertex d)} (hS : S.Finite) :
    {e : Bond d | ∃ x y : Vertex d, e.val = s(x, y) ∧ x ∈ S ∧ y ∈ S}.Finite := by
  have h : ((fun q : Vertex d × Vertex d => s(q.1, q.2)) '' (S ×ˢ S)).Finite :=
    (hS.prod hS).image _
  refine (h.preimage (f := Subtype.val) Subtype.val_injective.injOn).subset ?_
  rintro e ⟨x, y, he, hx, hy⟩
  exact ⟨(x, y), ⟨hx, hy⟩, he.symm⟩

private lemma bond_adj {e : Bond d} {x y : Vertex d} (he : e.val = s(x, y)) :
    (nearestNeighborGraph d).Adj x y := by
  obtain ⟨a, b, hab, h1⟩ := e.property
  have h : (nearestNeighborGraph d).Adj a b := lattice_adj_iff_l1Dist.mpr h1
  rw [he, Sym2.eq_iff] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h, h.symm]

/-- A set which depends on finitely many bonds is measurable. -/
private lemma measurableSet_of_bonds {F : Set (Bond d)} (hF : F.Finite)
    {S : Set (Configuration d)} (hS : ∀ ω ω', (∀ e ∈ F, ω e = ω' e) → ω ∈ S → ω' ∈ S) :
    MeasurableSet S := by
  classical
  haveI := hF.to_subtype
  set r : Configuration d → (F → Bool) := fun ω e => ω e.1 with hr
  have hrm : Measurable r := measurable_pi_lambda _ fun e => measurable_pi_apply e.1
  have heq : S = r ⁻¹' (r '' S) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
    rintro ω ⟨ω', hω', h⟩
    exact hS ω' ω (fun e he => congrFun h ⟨e, he⟩) hω'
  rw [heq]
  exact hrm (Set.toFinite _).measurableSet

private lemma measurableSet_cyl {B : Set (Bond d)} (hB : B.Finite) (a : Configuration d) :
    MeasurableSet (cyl B a) :=
  measurableSet_of_bonds hB fun _ _ h hω e he => (h e he).symm.trans (hω e he)

private lemma intBonds_finite (K : ℕ) (z : Vertex d) : (intBonds K z).Finite := by
  refine (bonds_finite (cube_finite z K)).subset ?_
  rintro e ⟨x, y, he, h⟩
  exact ⟨x, y, he, h.1, h.2.1⟩

private lemma showsAt_eq_cyl (K : ℕ) (Y : SimpleGraph (Vertex d)) (z : Vertex d) :
    showsAt K Y z = cyl (intBonds K z) (pat Y z) := by
  classical
  have hpat : ∀ (e : Bond d) (x y : Vertex d), e.val = s(x, y) →
      (pat Y z e = true ↔ Y.Adj (x - z) (y - z)) := by
    intro e x y he
    unfold pat
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨x', y', he', h⟩
      rw [he, Sym2.eq_iff] at he'
      rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h, h.symm]
    · exact fun h => ⟨x, y, he, h⟩
  have hopen : ∀ (ω : Configuration d) (e : Bond d) (x y : Vertex d) (he : e.val = s(x, y)),
      ((openGraph ω).Adj x y ↔ ω e = true) := by
    intro ω e x y he
    have h := bond_adj he
    have e' : bondOfAdjacent h = e := Subtype.ext he.symm
    constructor
    · rintro ⟨_, ho⟩
      rwa [← e']
    · intro ho
      exact ⟨h, by rwa [e']⟩
  ext ω
  constructor
  · rintro hs e ⟨x, y, he, hp⟩
    rw [Bool.eq_iff_iff, hpat e x y he, ← hopen ω e x y he]
    exact hs x y (bond_adj he) hp
  · intro hc x y h hp
    have he : (bondOfAdjacent h).val = s(x, y) := rfl
    have := hc (bondOfAdjacent h) ⟨x, y, he, hp⟩
    rw [hopen ω _ x y he, this, hpat _ x y he]

/-! ### Translation of the configuration -/

private lemma open_translate (z : Vertex d) (ω : Configuration d) (x y : Vertex d) :
    (openGraph (configurationTranslation (-z) ω)).Adj x y ↔
      (openGraph ω).Adj (x + z) (y + z) := by
  have h := openGraph_adj_translation_iff (-z) ω (x + z) (y + z)
  rwa [add_neg_cancel_right, add_neg_cancel_right] at h

private lemma showsAt_translate (K : ℕ) (Y : SimpleGraph (Vertex d)) (z : Vertex d)
    (ω : Configuration d) :
    ω ∈ showsAt K Y z ↔ configurationTranslation (-z) ω ∈ showsAt K Y 0 := by
  have hpair : ∀ a b : Vertex d, IntPair K z (a + z) (b + z) ↔ IntPair K 0 a b := by
    intro a b
    simp [IntPair, cube, innerCube]
  have hnn : ∀ a b : Vertex d, (nearestNeighborGraph d).Adj (a + z) (b + z) ↔
      (nearestNeighborGraph d).Adj a b := fun a b => nearestNeighborGraph_adj_add_iff a b z
  constructor
  · intro h a b hab hp
    rw [open_translate, sub_zero, sub_zero]
    have := h _ _ ((hnn a b).2 hab) ((hpair a b).2 hp)
    rwa [add_sub_cancel_right, add_sub_cancel_right] at this
  · intro h x y hxy hp
    obtain ⟨a, rfl⟩ : ∃ a, x = a + z := ⟨x - z, (sub_add_cancel x z).symm⟩
    obtain ⟨b, rfl⟩ : ∃ b, y = b + z := ⟨y - z, (sub_add_cancel y z).symm⟩
    have := h a b ((hnn a b).1 hxy) ((hpair a b).1 hp)
    rw [open_translate, sub_zero, sub_zero] at this
    rwa [add_sub_cancel_right, add_sub_cancel_right]

private lemma law_translate (p : unitInterval) (z : Vertex d) {S T : Set (Configuration d)}
    (hT : MeasurableSet T) (h : ∀ ω, ω ∈ S ↔ configurationTranslation (-z) ω ∈ T) :
    latticeBondLaw d p S = latticeBondLaw d p T := by
  have heq : S = configurationTranslation (-z) ⁻¹' T := Set.ext h
  rw [heq]
  exact (measurePreserving_configurationTranslation p (-z)).measure_preimage
    hT.nullMeasurableSet

/-! ### The blocks -/

private lemma bond_ne_zero (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Bond d) (c : Bool) : (ProbabilityTheory.bernoulliMeasure true false p) {c} ≠ 0 := by
  have h : (ProbabilityTheory.bernoulliMeasure true false p) {c} = latticeBondLaw d p {ω | ω e = c} := by
    rw [← latticeBondLaw_map_eval p e,
      Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton c)]
    rfl
  rw [h]
  cases c with
  | true =>
    rw [latticeBondLaw_open, Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hp0
  | false =>
    have hm : MeasurableSet {ω : Configuration d | ω e = true} :=
      measurableSet_eq_fun (measurable_pi_apply e) measurable_const
    have hc : {ω : Configuration d | ω e = false} = {ω | ω e = true}ᶜ := by
      ext ω
      simp
    rw [hc, prob_compl_eq_one_sub hm, latticeBondLaw_open, Ne, tsub_eq_zero_iff_le, not_le,
      ENNReal.ofReal_lt_one]
    exact hp1

theorem block_holds : BlockStatement := by
  intro d K p hp0 hp1
  classical
  refine ⟨fun Y z => showsAt_eq_cyl K Y z, fun z => intBonds_finite K z, ?_, ?_, ?_⟩
  · intro R z hz z' hz' hne
    rw [Set.disjoint_left]
    rintro e ⟨x, y, he, hp⟩ ⟨x', y', he', hp'⟩
    have hx : x ∈ cube z' K := by
      rw [he, Sym2.eq_iff] at he'
      rcases he' with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [hp'.1, hp'.2.1]
    refine hne (funext fun i => ?_)
    have h1 := abs_le.1 (hp.1 i)
    have h2 := abs_le.1 (hx i)
    rw [centres, Finset.mem_filter] at hz hz'
    have h3 : z i - z' i = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd (dvd_sub (hz.2 i) (hz'.2 i)) ?_
      rw [abs_lt]
      push_cast
      omega
    omega
  · intro Y z
    refine ⟨?_, ?_⟩
    · refine law_translate p z ?_ (showsAt_translate K Y z)
      rw [showsAt_eq_cyl]
      exact measurableSet_cyl (intBonds_finite K 0) _
    · have hfin := intBonds_finite K z
      have hpi : cyl (intBonds K z) (pat Y z)
          = Set.pi (hfin.toFinset : Set (Bond d)) (fun e => {pat Y z e}) := by
        ext ω
        simp [cyl, Set.mem_pi]
      rw [showsAt_eq_cyl, hpi, latticeBondLaw,
        Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _), Finset.prod_ne_zero_iff]
      exact fun e _ => bond_ne_zero p hp0 hp1 e _
  · intro A C R₀ Y Y' z hY hY' hne
    have hdiff : ∀ G G' : SimpleGraph (Vertex d), IsGadget K A C R₀ G →
        ∀ a b, G.Adj a b → ¬ G'.Adj a b →
          ∃ e ∈ intBonds K z, pat G z e = true ∧ pat G' z e = false := by
      intro G G' hG a b hab hab'
      have hnn : (nearestNeighborGraph d).Adj (a + z) (b + z) :=
        (nearestNeighborGraph_adj_add_iff a b z).2 (hG.1 hab)
      have hpair : IntPair K z (a + z) (b + z) := by
        have h := hG.2.1 a b hab
        simpa [IntPair, cube, innerCube] using h
      refine ⟨bondOfAdjacent hnn, ⟨_, _, rfl, hpair⟩, ?_, ?_⟩
      · refine decide_eq_true ⟨a + z, b + z, rfl, ?_⟩
        rwa [add_sub_cancel_right, add_sub_cancel_right]
      · refine decide_eq_false ?_
        rintro ⟨x', y', he, h⟩
        change s(a + z, b + z) = s(x', y') at he
        rw [Sym2.eq_iff] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [add_sub_cancel_right, add_sub_cancel_right] at h
          exact hab' h
        · rw [add_sub_cancel_right, add_sub_cancel_right] at h
          exact hab' h.symm
    have hex : ∃ a b, ¬ (Y.Adj a b ↔ Y'.Adj a b) := by
      by_contra h
      push Not at h
      exact hne (SimpleGraph.ext (funext fun a => funext fun b => propext (h a b)))
    obtain ⟨a, b, hab⟩ := hex
    by_cases h : Y.Adj a b
    · obtain ⟨e, he, h1, h2⟩ := hdiff Y Y' hY a b h fun h' => hab (iff_of_true h h')
      exact ⟨e, he, by rw [h1, h2]; decide⟩
    · have h' : Y'.Adj a b := by
        by_contra h'
        exact hab (iff_of_false h h')
      obtain ⟨e, he, h1, h2⟩ := hdiff Y' Y hY' a b h' h
      exact ⟨e, he, by rw [h1, h2]; decide⟩

/-! ### The reduced space sees only the outer bonds -/

private lemma open_congr {ω ω' : Configuration d} {x y : Vertex d}
    (h : ∀ e : Bond d, e.val = s(x, y) → ω e = ω' e) :
    (openGraph ω).Adj x y ↔ (openGraph ω').Adj x y := by
  constructor
  · rintro ⟨hn, ho⟩
    exact ⟨hn, by rwa [← h _ rfl]⟩
  · rintro ⟨hn, ho⟩
    exact ⟨hn, by rwa [h _ rfl]⟩

theorem localSpace_holds : LocalSpaceStatement := by
  intro d q ω ω' K A C R₀ J R h
  have hout : ∀ x y : Vertex d, x ∈ cube 0 R → y ∈ cube 0 R →
      ((outGraph ω K J).Adj x y ↔ (outGraph ω' K J).Adj x y) := by
    have key : ∀ x y : Vertex d, x ∈ cube 0 R → y ∈ cube 0 R →
        (∀ z ∈ J, ¬ IntPair K z x y) → ((openGraph ω).Adj x y ↔ (openGraph ω').Adj x y) := by
      intro x y hx hy hn
      refine open_congr fun e he => h e ⟨x, y, he, hx, hy⟩ fun z hz ⟨a, b, hab, hp⟩ => ?_
      rw [he, Sym2.eq_iff] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hn z hz hp
      · exact hn z hz ⟨hp.2.1, hp.1, hp.2.2.symm⟩
    intro x y hx hy
    simp only [outGraph, SimpleGraph.fromRel_adj]
    refine and_congr_right fun _ => or_congr ?_ ?_
    · exact and_congr_left fun hn => key x y hx hy hn
    · exact and_congr_left fun hn => key y x hy hx hn
  have hred : redGraph ω K A C J R = redGraph ω' K A C J R := by
    have key : ∀ x y : Vertex d,
        ((outGraph ω K J).Adj x y ∧ x ∈ cube 0 R ∧ y ∈ cube 0 R) ↔
          ((outGraph ω' K J).Adj x y ∧ x ∈ cube 0 R ∧ y ∈ cube 0 R) :=
      fun x y => and_congr_left fun hm => hout x y hm.1 hm.2
    unfold redGraph
    congr 1
    funext x y
    exact propext (or_congr (key x y) Iff.rfl)
  have hconn : conn ω K A C J R = conn ω' K A C J R := by
    unfold conn
    rw [hred]
  have hflux : ∀ (u : Vertex d → ℝ) (x : Vertex d), x ∈ innerCube (0 : Vertex d) R →
      redFlux ω K A C R₀ J u x = redFlux ω' K A C R₀ J u x := by
    intro u x hx
    have hxc : x ∈ cube (0 : Vertex d) R := fun i => (hx i).le
    have hset : (outGraph ω K J).neighborSet x = (outGraph ω' K J).neighborSet x := by
      have hle : ∀ (ξ : Configuration d) (y : Vertex d), (outGraph ξ K J).Adj x y →
          y ∈ cube (0 : Vertex d) R := by
        intro ξ y hy
        rw [outGraph, SimpleGraph.fromRel_adj] at hy
        rcases hy.2 with h | h
        · exact nbr_cube' (openGraph_le ξ h.1) hx
        · exact nbr_cube' (openGraph_le ξ h.1).symm hx
      ext y
      exact ⟨fun hy => (hout x y hxc (hle ω y hy)).1 hy,
        fun hy => (hout x y hxc (hle ω' y hy)).2 hy⟩
    unfold redFlux flux
    rw [hset]
  have hset : redSet ω K A C R₀ J R = redSet ω' K A C R₀ J R := by
    ext u
    unfold redSet
    rw [Set.mem_setOf_eq, Set.mem_setOf_eq, hconn]
    refine and_congr_right fun _ => forall₂_congr fun x _ => forall_congr' fun hx => ?_
    rw [hflux _ x hx]
  unfold redSpace
  rw [hset]

/-! ### Measurability and stationarity -/

private lemma measurableSet_witness (q : ℕ) (A C z : Vertex d) (m : ℕ) :
    MeasurableSet {ω : Configuration d | HasWitness ω q A C z m} := by
  refine measurableSet_of_bonds (bonds_finite (cube_finite z m)) ?_
  rintro ω ω' h ⟨v, hv, hq⟩
  refine ⟨v, fun x hx => ?_, hq⟩
  have hset : (openGraph ω').neighborSet x = (openGraph ω).neighborSet x := by
    have key : ∀ y, (nearestNeighborGraph d).Adj x y →
        ((openGraph ω).Adj x y ↔ (openGraph ω').Adj x y) := by
      intro y hy
      exact open_congr fun e he =>
        h e ⟨x, y, he, fun i => (hx i).le, nbr_cube' hy hx⟩
    ext y
    exact ⟨fun hy => (key y (openGraph_le ω' hy)).2 hy,
      fun hy => (key y (openGraph_le ω hy)).1 hy⟩
  have h0 := hv x hx
  unfold flux at h0 ⊢
  rw [hset]
  exact h0

private lemma measurableSet_shows (K : ℕ) (Y : SimpleGraph (Vertex d)) (z : Vertex d) :
    MeasurableSet (showsAt K Y z) := by
  rw [showsAt_eq_cyl]
  exact measurableSet_cyl (intBonds_finite K z) _

private lemma measurableSet_witnessEvent (K q : ℕ) (A C : Vertex d)
    (Y : SimpleGraph (Vertex d)) (z : Vertex d) (m : ℕ) :
    MeasurableSet (witnessEvent K q A C Y z m) :=
  ((measurableSet_shows K Y z).inter (measurableSet_infiniteComponentEvent _)).inter
    (measurableSet_witness q A C z m)

private lemma measurableSet_badAt (K q : ℕ) (A C : Vertex d) (Y : SimpleGraph (Vertex d))
    (z : Vertex d) : MeasurableSet (badAt K q A C Y z) := by
  refine ((measurableSet_shows K Y z).inter (measurableSet_infiniteComponentEvent _)).inter ?_
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => measurableSet_witness q A C z m

private lemma infinite_translate (z A : Vertex d) (ω : Configuration d) :
    ω ∈ infiniteComponentEvent (z + A) ↔
      configurationTranslation (-z) ω ∈ infiniteComponentEvent (0 + A) := by
  classical
  let φ : openGraph (configurationTranslation (-z) ω) ≃g openGraph ω :=
    { toEquiv := Equiv.addRight z
      map_rel_iff' := fun {a b} => (open_translate z ω a b).symm }
  have hφ : ∀ a, φ a = a + z := fun _ => rfl
  have hr : ∀ a b : Vertex d, (openGraph (configurationTranslation (-z) ω)).Reachable a b ↔
      (openGraph ω).Reachable (a + z) (b + z) := by
    intro a b
    rw [← hφ a, ← hφ b]
    exact SimpleGraph.Iso.reachable_iff.symm
  rw [mem_infiniteComponentEvent_iff, mem_infiniteComponentEvent_iff, zero_add, add_comm z A]
  constructor
  · intro h s
    obtain ⟨y, hy, hreach⟩ := h (s.image fun a => a + z)
    refine ⟨y - z, fun hs => hy (Finset.mem_image.2 ⟨_, hs, sub_add_cancel y z⟩), ?_⟩
    rw [hr, sub_add_cancel]
    exact hreach
  · intro h s
    obtain ⟨y, hy, hreach⟩ := h (s.image fun a => a - z)
    refine ⟨y + z, fun hs => hy (Finset.mem_image.2 ⟨_, hs, add_sub_cancel_right y z⟩), ?_⟩
    exact (hr _ _).1 hreach

private lemma flux_translate (z : Vertex d) (ω : Configuration d) (v : Vertex d → ℤ)
    (x : Vertex d) :
    flux (openGraph (configurationTranslation (-z) ω)) (fun y => (v (y + z) : ℝ)) x
      = flux (openGraph ω) (fun y => (v y : ℝ)) (x + z) := by
  have hset : (openGraph ω).neighborSet (x + z)
      = (fun b => b + z) '' (openGraph (configurationTranslation (-z) ω)).neighborSet x := by
    ext y
    constructor
    · intro hy
      refine ⟨y - z, (open_translate z ω x (y - z)).2 ?_, sub_add_cancel y z⟩
      rwa [sub_add_cancel]
    · rintro ⟨b, hb, rfl⟩
      exact (open_translate z ω x b).1 hb
  unfold flux
  rw [hset, finsum_mem_image (add_left_injective z).injOn]

private lemma witness_translate (q : ℕ) (A C z : Vertex d) (m : ℕ) (ω : Configuration d) :
    HasWitness ω q A C z m ↔ HasWitness (configurationTranslation (-z) ω) q A C 0 m := by
  have hin : ∀ x : Vertex d, x + z ∈ innerCube z m ↔ x ∈ innerCube (0 : Vertex d) m := by
    intro x
    simp [innerCube]
  constructor
  · rintro ⟨v, hv, hq⟩
    refine ⟨fun y => v (y + z), fun x hx => ?_, ?_⟩
    · rw [flux_translate]
      exact hv _ ((hin x).2 hx)
    · simpa only [zero_add, add_comm _ z] using hq
  · rintro ⟨v, hv, hq⟩
    refine ⟨fun y => v (y - z), fun x hx => ?_, ?_⟩
    · obtain ⟨a, rfl⟩ : ∃ a, x = a + z := ⟨x - z, (sub_add_cancel x z).symm⟩
      rw [← flux_translate]
      simp only [add_sub_cancel_right]
      exact hv a ((hin a).1 hx)
    · simpa only [zero_add, add_sub_cancel_left] using hq

theorem stationary_holds : StationaryStatement := by
  intro d p K q A C Y z m
  refine ⟨measurableSet_witnessEvent K q A C Y z m, ?_, ?_⟩
  · refine law_translate p z (measurableSet_witnessEvent K q A C Y 0 m) fun ω => ?_
    exact and_congr (and_congr (showsAt_translate K Y z ω) (infinite_translate z A ω))
      (witness_translate q A C z m ω)
  · refine law_translate p z (measurableSet_badAt K q A C Y 0) fun ω => ?_
    exact and_congr (and_congr (showsAt_translate K Y z ω) (infinite_translate z A ω))
      (forall₂_congr fun n _ => witness_translate q A C z n ω)

/-! ### The limit -/

theorem limit_holds : LimitStatement := by
  intro d K hd θ hθ
  set s : ℕ := 2 * K + 1 with hs
  set L : ℝ := 2 / θ * (2 * d * (5 * s) ^ d) + (5 * s) ^ d + 4 with hL
  have hlim : Tendsto (fun R : ℕ => L / (R : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat L
  refine squeeze_zero' (Eventually.of_forall fun R => ?_) ?_ hlim
  · exact div_nonneg (add_nonneg (add_nonneg (div_nonneg (by positivity) hθ.le) zero_le_one)
      (by positivity)) (Nat.cast_nonneg _)
  refine eventually_atTop.2 ⟨8 * K + 8, fun R hR => ?_⟩
  set B : ℕ := (qbdry d R).card with hB
  set Cn : ℕ := (centres d K R).card with hCn
  set m : ℕ := (R - 2 * K - 2) / s with hm
  set N : ℝ := 2 * (R : ℝ) + 1 with hN
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hN1 : 1 ≤ N := by rw [hN]; linarith
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN1
  have hIcc : (Finset.Icc (-(R : ℤ)) (R : ℤ)).card = 2 * R + 1 := by
    rw [Int.card_Icc]
    omega
  -- the boundary
  have hface : ∀ i : Fin d, ∀ c : ℤ, |c| = (R : ℤ) →
      (Fintype.piFinset fun j : Fin d =>
        if j = i then ({c} : Finset ℤ) else Finset.Icc (-(R : ℤ)) (R : ℤ)).card
        = (2 * R + 1) ^ (d - 1) := by
    intro i c _
    rw [Fintype.card_piFinset, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    rw [if_pos rfl, Finset.card_singleton, mul_one]
    rw [Finset.prod_congr rfl (g := fun _ => 2 * R + 1)]
    · rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin]
    · intro j hj
      rw [if_neg (Finset.ne_of_mem_erase hj), hIcc]
  have hBle : B ≤ 2 * d * (2 * R + 1) ^ (d - 1) := by
    have hsub : qbdry d R ⊆ Finset.univ.biUnion fun i : Fin d =>
        (Fintype.piFinset fun j : Fin d =>
          if j = i then ({(R : ℤ)} : Finset ℤ) else Finset.Icc (-(R : ℤ)) (R : ℤ)) ∪
        (Fintype.piFinset fun j : Fin d =>
          if j = i then ({-(R : ℤ)} : Finset ℤ) else Finset.Icc (-(R : ℤ)) (R : ℤ)) := by
      intro x hx
      rw [qbdry, Finset.mem_filter, Fintype.mem_piFinset] at hx
      obtain ⟨hbox, i, hi⟩ := hx
      rw [Finset.mem_biUnion]
      refine ⟨i, Finset.mem_univ i, Finset.mem_union.2 ?_⟩
      have hmem : ∀ c : ℤ, x i = c → x ∈ Fintype.piFinset fun j : Fin d =>
          if j = i then ({c} : Finset ℤ) else Finset.Icc (-(R : ℤ)) (R : ℤ) := by
        intro c hc
        refine Fintype.mem_piFinset.2 fun j => ?_
        by_cases hj : j = i
        · rw [if_pos hj, hj, Finset.mem_singleton]
          exact hc
        · rw [if_neg hj]
          exact hbox j
      rcases (abs_eq (Nat.cast_nonneg R)).1 hi with h | h
      exacts [Or.inl (hmem _ h), Or.inr (hmem _ h)]
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_sum (g := fun _ => 2 * (2 * R + 1) ^ (d - 1)) fun i _ => ?_).trans ?_
    · refine (Finset.card_union_le _ _).trans (le_of_eq ?_)
      rw [hface i _ (by simp), hface i _ (by simp)]
      exact (two_mul _).symm
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact le_of_eq (by ring)
  have hBge : 2 * R + 1 ≤ B := by
    set i0 : Fin d := ⟨0, by omega⟩ with hi0
    have hsub : (Fintype.piFinset fun j : Fin d =>
        if j = i0 then ({(R : ℤ)} : Finset ℤ) else Finset.Icc (-(R : ℤ)) (R : ℤ)) ⊆ qbdry d R := by
      intro x hx
      rw [Fintype.mem_piFinset] at hx
      have h0 : x i0 = (R : ℤ) := by
        have := hx i0
        rwa [if_pos rfl, Finset.mem_singleton] at this
      rw [qbdry, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun j => ?_, i0, by rw [h0, Nat.abs_cast]⟩
      by_cases hj : j = i0
      · rw [hj, h0, Finset.mem_Icc]
        omega
      · have := hx j
        rwa [if_neg hj] at this
    have h := Finset.card_le_card hsub
    rw [hface i0 _ (by simp)] at h
    exact le_trans (Nat.le_self_pow (by omega) _) h
  -- the centres
  have hCge : (2 * m + 1) ^ d ≤ Cn := by
    have hs0 : (s : ℤ) ≠ 0 := by
      have : 0 < s := by omega
      exact_mod_cast this.ne'
    have hinj : Function.Injective (fun (k : Fin d → ℤ) (i : Fin d) => (s : ℤ) * k i) :=
      fun a b h => funext fun i => mul_left_cancel₀ hs0 (congrFun h i)
    have hsub : (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(m : ℤ)) (m : ℤ)).image
        (fun (k : Fin d → ℤ) (i : Fin d) => (s : ℤ) * k i) ⊆ centres d K R := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
      rw [Fintype.mem_piFinset] at hk
      rw [centres, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i => ?_, fun i => by rw [← hs]; exact dvd_mul_right _ _⟩
      have h1 := Finset.mem_Icc.1 (hk i)
      have h2 : (s : ℤ) * m ≤ ((R - 2 * K - 2 : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_div_le (R - 2 * K - 2) s
      have h3 := mul_le_mul_of_nonneg_left h1.1 (Int.natCast_nonneg s)
      have h4 := mul_le_mul_of_nonneg_left h1.2 (Int.natCast_nonneg s)
      rw [mul_neg] at h3
      rw [Finset.mem_Icc]
      exact ⟨by omega, h4.trans h2⟩
    have h := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Int.card_Icc] at h
    have e : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
    rwa [e] at h
  have hsm : N ≤ 5 * s * (2 * (m : ℝ) + 1) := by
    have h1 : R - 2 * K - 2 < s * (m + 1) := Nat.lt_mul_div_succ _ (by omega)
    have h2 : s * (m + 1) ≤ s * (2 * m + 1) := Nat.mul_le_mul_left _ (by omega)
    have h3 : 2 * R + 1 ≤ 5 * (s * (2 * m + 1)) := by omega
    have h4 : ((2 * R + 1 : ℕ) : ℝ) ≤ ((5 * (s * (2 * m + 1)) : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    rw [hN]
    linarith
  have hC : N ^ d ≤ (5 * s) ^ d * (Cn : ℝ) := by
    have h : ((2 * (m : ℝ) + 1)) ^ d ≤ (Cn : ℝ) := by exact_mod_cast hCge
    refine (pow_le_pow_left₀ hN0.le hsm d).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hC0 : (0 : ℝ) < Cn := by
    have : 0 < Cn := lt_of_lt_of_le (by positivity) hCge
    exact_mod_cast this
  have hBr : (B : ℝ) ≤ 2 * d * N ^ (d - 1) := by
    have : ((B : ℕ) : ℝ) ≤ ((2 * d * (2 * R + 1) ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast hBle
    push_cast at this
    exact this
  have hBN : N ≤ B := by
    have : ((2 * R + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBge
    push_cast at this
    exact this
  have hB0 : (0 : ℝ) < B := lt_of_lt_of_le hN0 hBN
  have h1 : (B : ℝ) / Cn ≤ 2 * d * (5 * s) ^ d / N := by
    rw [div_le_div_iff₀ hC0 hN0]
    have e : N ^ (d - 1) * N = N ^ d := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    calc (B : ℝ) * N ≤ 2 * d * N ^ (d - 1) * N := mul_le_mul_of_nonneg_right hBr hN0.le
      _ = 2 * d * N ^ d := by rw [mul_assoc, e]
      _ ≤ 2 * d * ((5 * s) ^ d * (Cn : ℝ)) := mul_le_mul_of_nonneg_left hC (by positivity)
      _ = 2 * d * (5 * s) ^ d * Cn := by ring
  have h2 : 1 / (Cn : ℝ) ≤ (5 * s) ^ d / N := by
    rw [div_le_div_iff₀ hC0 hN0, one_mul]
    exact (le_self_pow₀ hN1 (by omega)).trans hC
  have h3 : Real.exp (-(B : ℝ) / 4) ≤ 4 / N := by
    have h4 : (B : ℝ) / 4 ≤ Real.exp ((B : ℝ) / 4) := by
      linarith [Real.add_one_le_exp ((B : ℝ) / 4)]
    rw [neg_div, Real.exp_neg]
    calc (Real.exp ((B : ℝ) / 4))⁻¹ ≤ ((B : ℝ) / 4)⁻¹ := inv_anti₀ (by positivity) h4
      _ = 4 / B := inv_div _ _
      _ ≤ 4 / N := div_le_div_of_nonneg_left (by norm_num) hN0 hBN
  have hsplit : (2 * (B : ℝ) / θ + 1 + (Cn : ℝ) * Real.exp (-(B : ℝ) / 4)) / (Cn : ℝ)
      = 2 / θ * ((B : ℝ) / Cn) + 1 / (Cn : ℝ) + Real.exp (-(B : ℝ) / 4) := by
    have hC' : (Cn : ℝ) ≠ 0 := hC0.ne'
    have hθ' : θ ≠ 0 := hθ.ne'
    field_simp
  rw [hsplit]
  have hsum : 2 / θ * ((B : ℝ) / Cn) + 1 / (Cn : ℝ) + Real.exp (-(B : ℝ) / 4) ≤ L / N := by
    have h := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_two hθ.le)) h2) h3
    refine h.trans (le_of_eq ?_)
    rw [hL]
    ring
  refine hsum.trans (div_le_div_of_nonneg_left ?_ hR0 (by rw [hN]; linarith))
  rw [hL]
  have : 0 ≤ 2 / θ := div_nonneg zero_le_two hθ.le
  positivity

end IntegerRigidity.CutT
