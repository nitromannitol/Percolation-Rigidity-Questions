/-
The box statement, proved, and from it the piece `Potential`: on an infinite cluster a finite
source of total mass zero has a bounded potential.
The result is about Problem 1.4.

The box problem is a finite linear system with a maximum principle. For the bound the source is
written as a combination of dipoles. For one dipole the values have a sign at its two ends, by the
flux out of the box, and the drop between the ends is at most the length of any walk joining them,
by the energy identity along a path.
-/
import IntegerRigidity.BoxRoot

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology

namespace IntegerRigidity.CutBox

open LatticeProb.Percolation LatticeProb.Network

variable {d : ℕ} {ω : Configuration d} {ρ u v : Vertex d → ℝ} {n : ℕ}

/-! ## The unknowns of the box problem -/

/-- The points of `Q_n` which lie in an infinite component. -/
noncomputable def boxSet (ω : Configuration d) (n : ℕ) : Finset (Vertex d) :=
  open Classical in
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(n : ℤ)) n).filter
    fun x => ω ∈ infiniteComponentEvent x

lemma mem_boxSet {x : Vertex d} :
    x ∈ boxSet ω n ↔ x ∈ cube (0 : Vertex d) n ∧ ω ∈ infiniteComponentEvent x := by
  classical
  simp [boxSet, cube, Fintype.mem_piFinset, abs_le]

lemma boxSet_accessible (ω : Configuration d) (n : ℕ) :
    BoundaryAccessible (openGraph ω) (boxSet ω n) := fun v hv =>
  (mem_infiniteComponentEvent_iff ω v).1 (mem_boxSet.1 hv).2 (boxSet ω n)

lemma SolvesSource.off (hu : SolvesSource ω ρ n u) {x : Vertex d} (hx : x ∉ boxSet ω n) :
    u x = 0 :=
  hu.2 x fun h => hx (mem_boxSet.2 h)

lemma SolvesSource.lap (hu : SolvesSource ω ρ n u) {x : Vertex d} (hx : x ∈ boxSet ω n) :
    openLaplacian ω u x = -ρ x :=
  hu.1 x (mem_boxSet.1 hx).1 (mem_boxSet.1 hx).2

/-! ## Existence, uniqueness, linearity -/

lemma exists_solvesSource (ω : Configuration d) (ρ : Vertex d → ℝ) (n : ℕ) :
    ∃ u, SolvesSource ω ρ n u := by
  classical
  obtain ⟨w, hw⟩ := interiorLaplacian_surjective (isCond_unitCond (G := openGraph ω))
    (boxSet ω n) (boxSet_accessible ω n) (fun v => -ρ v.val)
  refine ⟨extendByZero (boxSet ω n) w, fun x hx hinf => ?_, fun x hx => ?_⟩
  · rw [openLaplacian_eq_netLaplacian]
    exact congrFun hw ⟨x, mem_boxSet.2 ⟨hx, hinf⟩⟩
  · exact extendByZero_apply_of_not_mem w fun h => hx (mem_boxSet.1 h)

lemma solvesSource_unique (hu : SolvesSource ω ρ n u) (hv : SolvesSource ω ρ n v) : u = v := by
  have h0 := homogeneous_solution_eq_zero (isCond_unitCond (G := openGraph ω)) (boxSet ω n)
    (boxSet_accessible ω n) (fun z => u z - v z)
    (fun z hz => by
      rw [netLaplacian_sub, ← openLaplacian_eq_netLaplacian, ← openLaplacian_eq_netLaplacian,
        hu.lap hz, hv.lap hz, sub_self])
    (fun z hz => by rw [hu.off hz, hv.off hz, sub_self])
  funext z
  exact sub_eq_zero.1 (congrFun h0 z)

lemma solvesSource_sum {ι : Type*} (I : Finset ι) (c : ι → ℝ) (σ w : ι → Vertex d → ℝ)
    (h : ∀ i ∈ I, SolvesSource ω (σ i) n (w i)) :
    SolvesSource ω (fun z => ∑ i ∈ I, c i * σ i z) n (fun z => ∑ i ∈ I, c i * w i z) := by
  refine ⟨fun x hx hinf => ?_, fun x hx => Finset.sum_eq_zero fun i hi => by
    rw [(h i hi).2 x hx, mul_zero]⟩
  have hlin : openLaplacian ω (fun z => ∑ i ∈ I, c i * w i z) x
      = ∑ i ∈ I, c i * openLaplacian ω (w i) x := by
    unfold openLaplacian
    simp only [Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_comm
  rw [hlin, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i hi => by rw [(h i hi).1 x hx hinf, mul_neg]

/-! ## The energy -/

lemma finEnergy_le (hu : SolvesSource ω ρ n u) (S : Finset (Vertex d)) :
    finEnergy ω u S ≤ 2 * ∑ x ∈ boxSet ω n, u x * ρ x := by
  classical
  let S' : Finset (Vertex d) :=
    S ∪ boxSet ω n ∪ (boxSet ω n).biUnion fun x => (openGraph ω).neighborFinset x
  have hid := energyOn_eq_neg_two_mul (isCond_unitCond (G := openGraph ω)) S' (boxSet ω n) u
    (fun x hx => hu.off hx)
    (fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    (fun x hx y hxy => Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨x, hx, (SimpleGraph.mem_neighborFinset _ _ _).2 hxy⟩))
  have hrhs : -2 * ∑ x ∈ boxSet ω n,
        u x * netLaplacian (openGraph ω) (unitCond (openGraph ω)) u x
      = 2 * ∑ x ∈ boxSet ω n, u x * ρ x := by
    rw [neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← openLaplacian_eq_netLaplacian, hu.lap hx]
    ring
  rw [← hrhs, ← hid, energyOn_eq_sum]
  unfold finEnergy
  have hSS : S ⊆ S' := fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  refine le_trans (Finset.sum_le_sum fun x _ => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg hSS fun x _ _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg ((isCond_unitCond (G := openGraph ω)).nonneg _ _) (sq_nonneg _))
  rw [← Finset.sum_filter]
  calc _ ≤ ∑ y ∈ (openGraph ω).neighborFinset x, (u y - u x) ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ => sq_nonneg _
        exact (SimpleGraph.mem_neighborFinset _ _ _).2 (Finset.mem_filter.1 hy).2
    _ = _ := Finset.sum_congr rfl fun y hy => by
        rw [unitCond, if_pos ((SimpleGraph.mem_neighborFinset _ _ _).1 hy), one_mul]
        ring

/-! ## One dipole -/

/-- The sum over the box of the flux along edges with both ends in the box vanishes. -/
lemma sum_inner_edges (A : Finset (Vertex d)) (u : Vertex d → ℝ)
    [DecidableRel (openGraph ω).Adj] :
    ∑ x ∈ A, ∑ y ∈ A.filter (fun y => (openGraph ω).Adj x y), (u y - u x) = 0 := by
  simp only [Finset.sum_filter]
  have h : (∑ x ∈ A, ∑ y ∈ A, if (openGraph ω).Adj x y then u y - u x else 0)
      = -(∑ x ∈ A, ∑ y ∈ A, if (openGraph ω).Adj x y then u y - u x else 0) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : (openGraph ω).Adj x y
    · rw [if_pos h, if_pos h.symm, neg_sub]
    · rw [if_neg h, if_neg (fun h' => h h'.symm), neg_zero]
  linarith

/-- At the positive end of a dipole the box solution is not negative. -/
lemma dipole_sign {s t : Vertex d} (hs : s ∈ boxSet ω n) (ht : t ∈ boxSet ω n)
    (hu : SolvesSource ω (dipoleSource s t) n u) : 0 ≤ u t := by
  classical
  by_contra hcon
  have htneg : u t < 0 := not_le.1 hcon
  have hlap : ∀ x ∈ boxSet ω n,
      openLaplacian ω u x = (if x = s then (1 : ℝ) else 0) - (if x = t then 1 else 0) :=
    fun x hx => by rw [hu.lap hx, neg_dipoleSource]
  have hle : ∀ x, u x ≤ 0 := by
    refine subharmonic_maximum_principle (isCond_unitCond (G := openGraph ω))
      ((boxSet ω n).erase t) (fun v hv => ?_) u 0 (fun v hv => ?_) (fun v hv => ?_)
    · obtain ⟨y, hy, hr⟩ := boxSet_accessible ω n v (Finset.mem_of_mem_erase hv)
      exact ⟨y, fun h => hy (Finset.mem_of_mem_erase h), hr⟩
    · rw [← openLaplacian_eq_netLaplacian, hlap v (Finset.mem_of_mem_erase hv),
        if_neg (Finset.ne_of_mem_erase hv), sub_zero]
      split_ifs <;> norm_num
    · by_cases hvt : v = t
      · rw [hvt]; exact htneg.le
      · exact (hu.off fun h => hv (Finset.mem_erase.2 ⟨hvt, h⟩)).le
  have hflux : ∑ x ∈ boxSet ω n, openLaplacian ω u x = 0 := by
    rw [Finset.sum_congr rfl hlap, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq', if_pos hs, if_pos ht, sub_self]
  have hsplit : ∑ x ∈ boxSet ω n, openLaplacian ω u x
      = ∑ x ∈ boxSet ω n, ∑ y ∈ ((openGraph ω).neighborFinset x).filter
          (fun y => y ∉ boxSet ω n), (u y - u x) := by
    have h : ∀ x, openLaplacian ω u x
        = ∑ y ∈ (boxSet ω n).filter (fun y => (openGraph ω).Adj x y), (u y - u x)
          + ∑ y ∈ ((openGraph ω).neighborFinset x).filter (fun y => y ∉ boxSet ω n),
              (u y - u x) := by
      intro x
      have hin : ((openGraph ω).neighborFinset x).filter (fun y => y ∈ boxSet ω n)
          = (boxSet ω n).filter (fun y => (openGraph ω).Adj x y) := by
        ext y
        rw [Finset.mem_filter, Finset.mem_filter, SimpleGraph.mem_neighborFinset, and_comm]
      rw [← hin]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_add_distrib, sum_inner_edges,
      zero_add]
  have hterm : ∀ x ∈ boxSet ω n, ∀ y ∈ ((openGraph ω).neighborFinset x).filter
      (fun y => y ∉ boxSet ω n), 0 ≤ u y - u x := by
    intro x _ y hy
    rw [hu.off (Finset.mem_filter.1 hy).2]
    linarith [hle x]
  have hbd : ∀ x ∈ boxSet ω n, ∀ y, (openGraph ω).Adj x y → y ∉ boxSet ω n → u x = 0 := by
    intro x hx y hxy hy
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x hx =>
      Finset.sum_nonneg (hterm x hx)).1 (hsplit.symm.trans hflux) x hx
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (hterm x hx)).1 h1 y
      (Finset.mem_filter.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 hxy, hy⟩)
    rw [hu.off hy] at h2
    linarith
  have hspread : ∀ x ∈ boxSet ω n, x ≠ t → u x = 0 →
      ∀ y, (openGraph ω).Adj x y → u y = 0 := by
    intro x hx hxt hx0 y hxy
    have h1 : 0 ≤ openLaplacian ω u x := by
      rw [hlap x hx, if_neg hxt, sub_zero]
      split_ifs <;> norm_num
    have h2 : ∀ z ∈ (openGraph ω).neighborFinset x, u z - u x ≤ 0 := fun z _ => by
      rw [hx0, sub_zero]
      exact hle z
    have h3 : ∑ z ∈ (openGraph ω).neighborFinset x, (u z - u x) = 0 :=
      le_antisymm (Finset.sum_nonpos h2) h1
    have h4 := (Finset.sum_eq_zero_iff_of_nonpos h2).1 h3 y
      ((SimpleGraph.mem_neighborFinset _ _ _).2 hxy)
    linarith
  have hwalk : ∀ (a w : Vertex d) (q : (openGraph ω).Walk a w), w ∉ boxSet ω n →
      t ∉ q.support → u a = 0 := by
    intro a w q
    induction q with
    | nil => exact fun hw _ => hu.off hw
    | @cons a b c hab q ih =>
      intro hw htq
      rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at htq
      have hub := ih hw htq.2
      by_cases ha : a ∈ boxSet ω n
      · by_cases hb : b ∈ boxSet ω n
        · have hbt : b ≠ t := fun h => htq.2 (h ▸ q.start_mem_support)
          exact hspread b hb hbt hub a hab.symm
        · exact hbd a ha b hab hb
      · exact hu.off ha
  obtain ⟨w, hw, ⟨p⟩⟩ := boxSet_accessible ω n t ht
  have key : ∀ q : (openGraph ω).Walk t w, q.IsPath → u t = 0 := by
    intro q hq
    cases q with
    | nil => exact absurd ht hw
    | @cons _ b _ hab q =>
      have htq := ((SimpleGraph.Walk.cons_isPath_iff hab q).1 hq).2
      have hub := hwalk b w q hw htq
      by_cases hb : b ∈ boxSet ω n
      · have hbt : b ≠ t := fun h => htq (h ▸ q.start_mem_support)
        exact hspread b hb hbt hub t hab.symm
      · exact hbd t ht b hab hb
  exact htneg.ne (key p.bypass p.bypass_isPath)

/-- The increments along a walk add up to the difference of the end values. -/
lemma sum_darts_sub (u : Vertex d → ℝ) {a b : Vertex d} (q : (openGraph ω).Walk a b) :
    (q.darts.map fun e => u e.snd - u e.fst).sum = u b - u a := by
  induction q with
  | nil => simp
  | @cons a b c hab q ih =>
    rw [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, ih]
    change u b - u a + (u c - u b) = u c - u a
    ring

/-- A path carries at most half of the energy in each direction. -/
lemma two_mul_sum_darts_le (u : Vertex d → ℝ) {a b : Vertex d} (q : (openGraph ω).Walk a b)
    (hq : q.IsPath) :
    2 * ∑ e ∈ q.darts.toFinset, (u e.snd - u e.fst) ^ 2
      ≤ finEnergy ω u q.support.toFinset := by
  classical
  have hsymm : ∀ e ∈ q.darts.toFinset, ∀ e' ∈ q.darts.toFinset, e.toProd ≠ e'.symm.toProd := by
    intro e he e' he' h
    have h' : e = e'.symm := SimpleGraph.Dart.toProd_injective h
    have hedge : (q.darts.map SimpleGraph.Dart.edge).Nodup := hq.isTrail.edges_nodup
    have hee : e = e' := List.inj_on_of_nodup_map hedge (List.mem_toFinset.1 he)
      (List.mem_toFinset.1 he') (by rw [h', SimpleGraph.Dart.edge_symm])
    exact SimpleGraph.Dart.symm_ne e' (hee.symm.trans h').symm
  set P := q.darts.toFinset.image (fun e => e.toProd) with hP
  set P' := q.darts.toFinset.image (fun e => e.symm.toProd) with hP'
  have h1 : ∑ z ∈ P, (u z.2 - u z.1) ^ 2
      = ∑ e ∈ q.darts.toFinset, (u e.snd - u e.fst) ^ 2 :=
    Finset.sum_image fun x _ y _ h => SimpleGraph.Dart.toProd_injective h
  have h2 : ∑ z ∈ P', (u z.2 - u z.1) ^ 2
      = ∑ e ∈ q.darts.toFinset, (u e.snd - u e.fst) ^ 2 := by
    rw [hP', Finset.sum_image fun x _ y _ h =>
      SimpleGraph.Dart.symm_involutive.injective (SimpleGraph.Dart.toProd_injective h)]
    refine Finset.sum_congr rfl fun e _ => ?_
    change (u e.fst - u e.snd) ^ 2 = (u e.snd - u e.fst) ^ 2
    ring
  have hdisj : Disjoint P P' := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨e', he', h⟩ := Finset.mem_image.1 hz'
    exact hsymm e he e' he' h.symm
  have hsub : P ∪ P' ⊆ (q.support.toFinset ×ˢ q.support.toFinset).filter
      (fun z => (openGraph ω).Adj z.1 z.2) := by
    intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hz
      have he' := List.mem_toFinset.1 he
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨List.mem_toFinset.2 (q.dart_fst_mem_support_of_mem_darts he'),
          List.mem_toFinset.2 (q.dart_snd_mem_support_of_mem_darts he')⟩, e.adj⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hz
      have he' := List.mem_toFinset.1 he
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨List.mem_toFinset.2 (q.dart_snd_mem_support_of_mem_darts he'),
          List.mem_toFinset.2 (q.dart_fst_mem_support_of_mem_darts he')⟩, e.adj.symm⟩
  have hfin : finEnergy ω u q.support.toFinset
      = ∑ z ∈ (q.support.toFinset ×ˢ q.support.toFinset).filter
          (fun z => (openGraph ω).Adj z.1 z.2), (u z.2 - u z.1) ^ 2 := by
    unfold finEnergy
    rw [Finset.sum_filter, Finset.sum_product]
  rw [hfin, two_mul]
  nth_rewrite 1 [← h1]
  rw [← h2, ← Finset.sum_union hdisj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _

/-- The box solution of a dipole is bounded by the length of a walk joining its ends. -/
lemma dipole_bound {s t : Vertex d} (p : (openGraph ω).Walk s t) (hs : s ∈ boxSet ω n)
    (ht : t ∈ boxSet ω n) (hu : SolvesSource ω (dipoleSource s t) n u) (x : Vertex d) :
    |u x| ≤ (p.length : ℝ) := by
  classical
  have htpos : 0 ≤ u t := dipole_sign hs ht hu
  have hneg : SolvesSource ω (dipoleSource t s) n (fun z => -u z) := by
    refine ⟨fun x hx hinf => ?_, fun x hx => by
      change -u x = 0
      rw [hu.2 x hx, neg_zero]⟩
    have h : openLaplacian ω (fun z => -u z) x = -openLaplacian ω u x := by
      unfold openLaplacian
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [h, hu.1 x hx hinf]
    unfold dipoleSource
    ring
  have hsneg : u s ≤ 0 := neg_nonneg.1 (dipole_sign ht hs hneg)
  have hlap : ∀ x ∈ boxSet ω n,
      openLaplacian ω u x = (if x = s then (1 : ℝ) else 0) - (if x = t then 1 else 0) :=
    fun x hx => by rw [hu.lap hx, neg_dipoleSource]
  have hacc : ∀ a : Vertex d, BoundaryAccessible (openGraph ω) ((boxSet ω n).erase a) := by
    intro a v hv
    obtain ⟨y, hy, hr⟩ := boxSet_accessible ω n v (Finset.mem_of_mem_erase hv)
    exact ⟨y, fun h => hy (Finset.mem_of_mem_erase h), hr⟩
  have hup : ∀ x, u x ≤ u t := by
    refine subharmonic_maximum_principle (isCond_unitCond (G := openGraph ω))
      ((boxSet ω n).erase t) (hacc t) u (u t) (fun v hv => ?_) (fun v hv => ?_)
    · rw [← openLaplacian_eq_netLaplacian, hlap v (Finset.mem_of_mem_erase hv),
        if_neg (Finset.ne_of_mem_erase hv), sub_zero]
      split_ifs <;> norm_num
    · by_cases hvt : v = t
      · rw [hvt]
      · rw [hu.off fun h => hv (Finset.mem_erase.2 ⟨hvt, h⟩)]
        exact htpos
  have hlo : ∀ x, u s ≤ u x := by
    refine superharmonic_minimum_principle (isCond_unitCond (G := openGraph ω))
      ((boxSet ω n).erase s) (hacc s) u (u s) (fun v hv => ?_) (fun v hv => ?_)
    · rw [← openLaplacian_eq_netLaplacian, hlap v (Finset.mem_of_mem_erase hv),
        if_neg (Finset.ne_of_mem_erase hv), zero_sub]
      split_ifs <;> norm_num
    · by_cases hvs : v = s
      · rw [hvs]
      · rw [hu.off fun h => hv (Finset.mem_erase.2 ⟨hvs, h⟩)]
        exact hsneg
  -- the drop between the two ends
  set q := p.bypass with hqdef
  have hq : q.IsPath := p.bypass_isPath
  have hnodup : q.darts.Nodup :=
    SimpleGraph.Walk.darts_nodup_of_support_nodup hq.support_nodup
  have hlen : q.darts.toFinset.card ≤ p.length := by
    rw [List.toFinset_card_of_nodup hnodup, SimpleGraph.Walk.length_darts]
    exact p.length_bypass_le_length
  have hdrop : ∑ e ∈ q.darts.toFinset, (u e.snd - u e.fst) = u t - u s := by
    rw [List.sum_toFinset _ hnodup, sum_darts_sub]
  have henergy : finEnergy ω u q.support.toFinset ≤ 2 * (u t - u s) := by
    refine (finEnergy_le hu _).trans (le_of_eq ?_)
    congr 1
    simp only [dipoleSource, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', if_pos hs, if_pos ht]
  have hF : ∑ e ∈ q.darts.toFinset, (u e.snd - u e.fst) ^ 2 ≤ u t - u s := by
    linarith [two_mul_sum_darts_le u q hq]
  have hsq : (u t - u s) * (u t - u s) ≤ (p.length : ℝ) * (u t - u s) := by
    have h := sq_sum_le_card_mul_sum_sq (s := q.darts.toFinset)
      (f := fun e => u e.snd - u e.fst)
    rw [hdrop, sq] at h
    refine h.trans (mul_le_mul (by exact_mod_cast hlen) hF
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  have hδ : u t - u s ≤ (p.length : ℝ) := by
    rcases (show 0 ≤ u t - u s by linarith).lt_or_eq with h | h
    · exact le_of_mul_le_mul_right hsq h
    · rw [← h]
      exact Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith [hup x, hlo x]

/-! ## A general source -/

lemma source_bound {T : Finset (Vertex d)} (hρ : ∀ x, x ∉ T → ρ x = 0) {o : Vertex d}
    {ℓ : Vertex d → ℕ} (ho : ω ∈ infiniteComponentEvent o)
    (hwalk : ∀ x ∈ T, ∃ p : (openGraph ω).Walk o x, p.length = ℓ x)
    (hinf : ∀ x ∈ T, ω ∈ infiniteComponentEvent x) (hsum : ∑ x ∈ T, ρ x = 0)
    (hon : o ∈ cube (0 : Vertex d) n) (hTn : ∀ x ∈ T, x ∈ cube (0 : Vertex d) n)
    (hu : SolvesSource ω ρ n u) (z : Vertex d) :
    |u z| ≤ ∑ y ∈ T, |ρ y| * (ℓ y : ℝ) := by
  classical
  choose w hw using fun x : Vertex d => exists_solvesSource ω (dipoleSource o x) n
  have hsrc : (fun z => ∑ x ∈ T, ρ x * dipoleSource o x z) = ρ := by
    funext z
    unfold dipoleSource
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hsum, zero_mul, sub_zero]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact (hρ z h).symm
  have hcomb := solvesSource_sum (ω := ω) (n := n) T ρ (fun x => dipoleSource o x) w
    (fun x _ => hw x)
  rw [hsrc] at hcomb
  rw [solvesSource_unique hu hcomb]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  obtain ⟨p, hp⟩ := hwalk x hx
  rw [← hp]
  exact dipole_bound p (mem_boxSet.2 ⟨hon, ho⟩) (mem_boxSet.2 ⟨hTn x hx, hinf x hx⟩) (hw x) z

/-! ## The limit of the boxes -/

lemma eventually_mem_cube (x : Vertex d) : ∀ᶠ n : ℕ in atTop, x ∈ cube (0 : Vertex d) n := by
  change ∀ᶠ n : ℕ in atTop, ∀ i, |x i - (0 : Vertex d) i| ≤ (n : ℤ)
  exact eventually_all.2 fun i => tendsto_natCast_atTop_atTop.eventually_ge_atTop _

lemma tendsto_openLaplacian {f : ℕ → Vertex d → ℝ}
    (h : ∀ x, Tendsto (fun k => f k x) atTop (𝓝 (v x))) (x : Vertex d) :
    Tendsto (fun k => openLaplacian ω (f k) x) atTop (𝓝 (openLaplacian ω v x)) :=
  tendsto_finsetSum _ fun y _ => (h y).sub (h x)

lemma tendsto_finEnergy {f : ℕ → Vertex d → ℝ}
    (h : ∀ x, Tendsto (fun k => f k x) atTop (𝓝 (v x))) (S : Finset (Vertex d)) :
    Tendsto (fun k => finEnergy ω (f k) S) atTop (𝓝 (finEnergy ω v S)) := by
  classical
  unfold finEnergy
  refine tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => ?_
  split_ifs
  · exact ((h y).sub (h x)).pow 2
  · exact tendsto_const_nhds

/-! ## The box statement and D4 -/

theorem boxShared_holds : BoxSharedStatement := by
  intro d ω ρ T hρ
  refine ⟨fun n => ?_, fun o ℓ ho hwalk hsum => ?_⟩
  · obtain ⟨u, hu⟩ := exists_solvesSource ω ρ n
    exact ⟨u, hu, fun v hv => solvesSource_unique hv hu⟩
  have hinf : ∀ x ∈ T, ω ∈ infiniteComponentEvent x := by
    intro x hx
    obtain ⟨p, _⟩ := hwalk x hx
    change ((openGraph ω).connectedComponentMk x).supp.Infinite
    rw [← SimpleGraph.ConnectedComponent.sound p.reachable]
    exact ho
  have hbd : ∀ (n : ℕ) (u : Vertex d → ℝ), o ∈ cube (0 : Vertex d) n →
      (∀ x ∈ T, x ∈ cube (0 : Vertex d) n) → SolvesSource ω ρ n u →
      ∀ z, |u z| ≤ ∑ y ∈ T, |ρ y| * (ℓ y : ℝ) :=
    fun n u hon hTn hu z => source_bound hρ ho hwalk hinf hsum hon hTn hu z
  have hen : ∀ (n : ℕ) (u : Vertex d → ℝ), (∀ x ∈ T, x ∈ cube (0 : Vertex d) n) →
      SolvesSource ω ρ n u →
      ∀ S : Finset (Vertex d), finEnergy ω u S ≤ 2 * ∑ x ∈ T, ρ x * u x := by
    intro n u hTn hu S
    refine (finEnergy_le hu S).trans (le_of_eq ?_)
    have hTA : T ⊆ boxSet ω n := fun x hx => mem_boxSet.2 ⟨hTn x hx, hinf x hx⟩
    rw [← Finset.sum_subset hTA fun x _ hx => by rw [hρ x hx, mul_zero]]
    congr 1
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  refine ⟨fun n u hon hTn hu => ⟨hbd n u hon hTn hu, hen n u hTn hu⟩, fun φ u hφ hu => ?_⟩
  set M : ℝ := ∑ y ∈ T, |ρ y| * (ℓ y : ℝ) with hM
  obtain ⟨K, hK⟩ : ∃ K, ∀ k ≥ K,
      o ∈ cube (0 : Vertex d) (φ k) ∧ ∀ x ∈ T, x ∈ cube (0 : Vertex d) (φ k) :=
    eventually_atTop.1 (hφ.eventually ((eventually_mem_cube o).and
      ((Finset.eventually_all T).2 fun x _ => eventually_mem_cube x)))
  have hmem : ∀ k, u (k + K) ∈ Set.pi Set.univ fun _ : Vertex d => Set.Icc (-M) M :=
    fun k x _ => abs_le.1 (hbd _ _ (hK _ (Nat.le_add_left K k)).1
      (hK _ (Nat.le_add_left K k)).2 (hu _) x)
  obtain ⟨v, hv, ψ, hψ, hlim⟩ :=
    (isCompact_univ_pi fun _ : Vertex d => isCompact_Icc (a := -M) (b := M)).tendsto_subseq hmem
  have hpt : ∀ x, Tendsto (fun k => u (ψ k + K) x) atTop (𝓝 (v x)) :=
    fun x => tendsto_pi_nhds.1 hlim x
  have hmono : StrictMono fun k => ψ k + K := hψ.add_const K
  refine ⟨fun k => ψ k + K, v, hmono, hpt, fun x hx => ?_, fun x => abs_le.2 (hv x trivial),
    fun S => ?_⟩
  · have hev : ∀ᶠ k in atTop, openLaplacian ω (u (ψ k + K)) x = -ρ x := by
      filter_upwards [(hφ.comp hmono.tendsto_atTop).eventually (eventually_mem_cube x)]
        with k hk
      exact (hu _).1 x hk hx
    exact tendsto_nhds_unique (tendsto_openLaplacian hpt x)
      (tendsto_const_nhds.congr' (hev.mono fun k h => h.symm))
  · exact le_of_tendsto_of_tendsto' (tendsto_finEnergy hpt S)
      ((tendsto_finsetSum _ fun x _ => (hpt x).const_mul (ρ x)).const_mul 2)
      fun k => hen _ _ (hK _ (Nat.le_add_left K (ψ k))).2 (hu _) S

/-- **D4.** -/
theorem potential_holds : IntegerRigidity.CutD.Potential :=
  potentialRoot boxShared_holds

end IntegerRigidity.CutBox
