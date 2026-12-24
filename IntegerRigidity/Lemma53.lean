/-
Rd5 (Lemma 5.3): with probability tending to one some good translate in a shell of exponential
size sees a dipole gradient which is not too small.
-/
import IntegerRigidity.CutR
import LatticeProb.Prob.Percolation.LatticeBondInfiniteEvent

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace IntegerRigidity.CutR

open LatticeProb.Percolation Rigidity.External Rigidity.Corrector.GeneralDim

variable {d : ℕ} {ω : Configuration d}

/-! ### The resistance is at most the length of an open path -/

lemma l53_telescope {V : Type*} {G : SimpleGraph V} (w : V → ℝ) {a b : V} (q : G.Walk a b) :
    (q.darts.map fun e => w e.snd - w e.fst).sum = w b - w a := by
  induction q with
  | nil => simp
  | cons h q ih =>
    rw [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, ih]
    dsimp only
    ring

lemma l53_resistance (C : OpenComponent ω) (a b : C) (w : C → ℝ)
    (hE : ∀ S : Finset C,
      open Classical in
      ∑ x ∈ S, ∑ y ∈ S, (if (openGraph ω).Adj x.val y.val then (w y - w x) ^ 2 else 0)
        ≤ 2 * (w b - w a))
    (q : (componentGraph C).Walk a b) : w b - w a ≤ q.length := by
  classical
  set p := q.bypass with hp
  have hpath : p.IsPath := q.bypass_isPath
  have hlen : p.length ≤ q.length := q.length_bypass_le_length
  set D := p.darts.toFinset with hD
  have hnd : p.darts.Nodup := SimpleGraph.Walk.darts_nodup_of_support_nodup hpath.support_nodup
  have htel : ∑ e ∈ D, (w e.snd - w e.fst) = w b - w a := by
    rw [hD, List.sum_toFinset _ hnd]
    exact l53_telescope w p
  have hcard : D.card = p.length := by
    rw [hD, List.toFinset_card_of_nodup hnd, SimpleGraph.Walk.length_darts]
  set S := p.support.toFinset with hS
  set F : C × C → ℝ := fun z =>
    if (openGraph ω).Adj z.1.val z.2.val then (w z.2 - w z.1) ^ 2 else 0 with hF
  have hF0 : ∀ z, 0 ≤ F z := fun z => by
    simp only [hF]
    split
    · exact sq_nonneg _
    · exact le_rfl
  set i₁ : (componentGraph C).Dart → C × C := fun e => (e.fst, e.snd) with hi₁
  set i₂ : (componentGraph C).Dart → C × C := fun e => (e.snd, e.fst) with hi₂
  have hinj₁ : Set.InjOn i₁ D := by
    intro x _ y _ h
    exact SimpleGraph.Dart.ext _ _ h
  have hinj₂ : Set.InjOn i₂ D := by
    intro x _ y _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact SimpleGraph.Dart.ext _ _ (Prod.ext h2 h1)
  have hed : (p.darts.map SimpleGraph.Dart.edge).Nodup := hpath.isTrail.edges_nodup
  have hdisj : Disjoint (D.image i₁) (D.image i₂) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hz2
    have h1 : y.snd = x.fst := congrArg Prod.fst hxy
    have h2 : y.fst = x.snd := congrArg Prod.snd hxy
    have hedge : y.edge = x.edge := by
      show s(y.fst, y.snd) = s(x.fst, x.snd)
      rw [h1, h2, Sym2.eq_swap]
    have hyx : y = x := List.inj_on_of_nodup_map hed (List.mem_toFinset.mp hy)
      (List.mem_toFinset.mp hx) hedge
    rw [hyx] at h2
    exact x.adj.ne h2
  have hsub : D.image i₁ ∪ D.image i₂ ⊆ S ×ˢ S := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h <;>
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h <;>
      rw [Finset.mem_product] <;>
      have hx' := List.mem_toFinset.mp hx
    · exact ⟨List.mem_toFinset.mpr (p.dart_fst_mem_support_of_mem_darts hx'),
        List.mem_toFinset.mpr (p.dart_snd_mem_support_of_mem_darts hx')⟩
    · exact ⟨List.mem_toFinset.mpr (p.dart_snd_mem_support_of_mem_darts hx'),
        List.mem_toFinset.mpr (p.dart_fst_mem_support_of_mem_darts hx')⟩
  have hsum : 2 * ∑ e ∈ D, (w e.snd - w e.fst) ^ 2 ≤ 2 * (w b - w a) := by
    refine le_trans ?_ (hE S)
    rw [← Finset.sum_product']
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun z _ _ => hF0 z)
    rw [Finset.sum_union hdisj, Finset.sum_image hinj₁, Finset.sum_image hinj₂, two_mul]
    congr 1
    · refine Finset.sum_congr rfl fun e _ => ?_
      have hadj : (openGraph ω).Adj e.fst.val e.snd.val := e.adj
      simp only [hi₁, if_pos hadj]
    · refine Finset.sum_congr rfl fun e _ => ?_
      have hadj : (openGraph ω).Adj e.snd.val e.fst.val := (openGraph ω).symm.symm _ _ e.adj
      simp only [hi₂, if_pos hadj]
      ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := D) (f := fun e => w e.snd - w e.fst)
  rw [htel, hcard] at hcs
  have hsq : (w b - w a) ^ 2 ≤ (p.length : ℝ) * (w b - w a) :=
    hcs.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have hle : (p.length : ℝ) ≤ (q.length : ℝ) := by exact_mod_cast hlen
  by_contra hcon
  have h0 : (0 : ℝ) ≤ (q.length : ℝ) := Nat.cast_nonneg _
  have h1 : (p.length : ℝ) < w b - w a := lt_of_le_of_lt hle (not_le.mp hcon)
  have h2 : 0 < w b - w a := lt_of_le_of_lt h0 (not_le.mp hcon)
  rw [sq] at hsq
  exact absurd hsq (not_le.mpr (mul_lt_mul_of_pos_right h1 h2))

lemma l53_lift (C : OpenComponent ω) {x y : Vertex d} (p : (openGraph ω).Walk x y)
    (hx : x ∈ C.supp) (hy : y ∈ C.supp) :
    ∃ q : (componentGraph C).Walk ⟨x, hx⟩ ⟨y, hy⟩, q.length = p.length := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | cons h p ih =>
    have hz := C.mem_supp_of_adj_mem_supp hx h
    obtain ⟨q, hq⟩ := ih hz hy
    exact ⟨.cons (show (componentGraph C).Adj ⟨_, hx⟩ ⟨_, hz⟩ from h) q, by simp [hq]⟩

/-! ### Events about open paths -/

/-- There is an open path from 0 to `v` of length at most `n`. -/
def l53_near (v : Vertex d) (n : ℕ) : Set (Configuration d) :=
  {ω | ∃ q : (openGraph ω).Walk 0 v, q.length ≤ n}

lemma l53_adj_measurable (u v : Vertex d) :
    MeasurableSet {ω : Configuration d | (openGraph ω).Adj u v} :=
  measurableSet_openGraph_adj u v

lemma l53_near_measurable (n : ℕ) : ∀ v : Vertex d, MeasurableSet (l53_near v n) := by
  induction n with
  | zero =>
    intro v
    have h : l53_near v 0 = {_ω : Configuration d | (0 : Vertex d) = v} := by
      ext ω
      constructor
      · rintro ⟨q, hq⟩
        exact q.eq_of_length_eq_zero (Nat.le_zero.mp hq)
      · rintro rfl
        exact ⟨.nil, le_rfl⟩
    rw [h]
    exact MeasurableSet.const _
  | succ n ih =>
    intro v
    have h : l53_near v (n + 1)
        = l53_near v n ∪ ⋃ u : Vertex d, (l53_near u n ∩ {ω | (openGraph ω).Adj u v}) := by
      ext ω
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · rintro ⟨q, hq⟩
        rcases Nat.lt_or_ge q.length (n + 1) with hlt | hge
        · exact Or.inl ⟨q, Nat.lt_succ_iff.mp hlt⟩
        · have hlen : q.length = n + 1 := le_antisymm hq hge
          have hnn : ¬ q.Nil := by
            rw [← SimpleGraph.Walk.length_eq_zero_iff]
            omega
          refine Or.inr ⟨q.penultimate, ⟨q.dropLast, ?_⟩, q.adj_penultimate hnn⟩
          rw [SimpleGraph.Walk.length_dropLast]
          omega
      · rintro (⟨q, hq⟩ | ⟨u, ⟨q, hq⟩, hadj⟩)
        · exact ⟨q, by omega⟩
        · exact ⟨q.concat hadj, by rw [SimpleGraph.Walk.length_concat]; omega⟩
    rw [h]
    exact (ih v).union (MeasurableSet.iUnion fun u => (ih u).inter (l53_adj_measurable u v))

/-- Connected, but only by paths longer than `n`. -/
def l53_far (v : Vertex d) (n : ℕ) : Set (Configuration d) :=
  (⋃ m, l53_near v m) \ l53_near v n

lemma l53_far_tendsto (μ : Measure (Configuration d)) [IsFiniteMeasure μ] (v : Vertex d) :
    Tendsto (fun n => μ (l53_far v n)) atTop (𝓝 0) := by
  have hmono : Antitone (fun n => l53_far v n) := by
    intro m n hmn ω hω
    refine ⟨hω.1, fun ⟨q, hq⟩ => hω.2 ⟨q, hq.trans hmn⟩⟩
  have hempty : ⋂ n, l53_far v n = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro ω hω
    rw [Set.mem_iInter] at hω
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hω 0).1
    exact (hω m).2 hm
  have h := tendsto_measure_iInter_atTop (μ := μ) (s := fun n => l53_far v n)
    (fun n => ((MeasurableSet.iUnion fun m => l53_near_measurable m v).diff
      (l53_near_measurable n v)).nullMeasurableSet) hmono ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at h
  exact h

lemma l53_tail_tendsto {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) (hf : AEMeasurable f μ) :
    Tendsto (fun n : ℕ => μ {x | (n : ℝ) < f x}) atTop (𝓝 0) := by
  set g := hf.mk f with hg
  have hmono : Antitone (fun n : ℕ => {x | (n : ℝ) < g x}) := by
    intro m n hmn x hx
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact lt_of_le_of_lt this hx
  have hempty : ⋂ n : ℕ, {x | (n : ℝ) < g x} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Set.mem_iInter] at hx
    obtain ⟨n, hn⟩ := exists_nat_gt (g x)
    exact absurd (hx n) (not_lt.mpr hn.le)
  have h := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ => {x | (n : ℝ) < g x})
    (fun n => (measurableSet_lt measurable_const hf.measurable_mk).nullMeasurableSet) hmono
    ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at h
  refine h.congr fun n => measure_congr ?_
  filter_upwards [hf.ae_eq_mk] with x hx
  show ((n : ℝ) < g x) = ((n : ℝ) < f x)
  rw [hx]

lemma l53_limsup_tendsto {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (S : ℕ → Set α) (hS : ∀ r, NullMeasurableSet (S r) μ)
    (hae : ∀ᵐ x ∂μ, ∀ᶠ r in atTop, x ∉ S r) :
    Tendsto (fun r => μ (S r)) atTop (𝓝 0) := by
  set T : ℕ → Set α := fun n => ⋃ r, ⋃ _ : n ≤ r, S r with hT
  have hmono : Antitone T := by
    intro m n hmn x hx
    simp only [hT, Set.mem_iUnion] at hx ⊢
    obtain ⟨r, hr, h⟩ := hx
    exact ⟨r, hmn.trans hr, h⟩
  have h := tendsto_measure_iInter_atTop (μ := μ) (s := T)
    (fun n => NullMeasurableSet.iUnion fun r => NullMeasurableSet.iUnion fun _ => hS r) hmono
    ⟨0, measure_ne_top _ _⟩
  have hzero : μ (⋂ n, T n) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [hae] with x hx hmem
    obtain ⟨n, hn⟩ := eventually_atTop.mp hx
    have := Set.mem_iInter.mp hmem n
    simp only [hT, Set.mem_iUnion] at this
    obtain ⟨r, hr, h⟩ := this
    exact hn r hr h
  rw [hzero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun r => measure_mono ?_
  intro x hx
  simp only [hT, Set.mem_iUnion]
  exact ⟨r, le_rfl, hx⟩

/-- Markov's inequality for the number of events which occur. -/
lemma l53_markov {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (F : Finset ι)
    (E : ι → Set α) (e : ℝ≥0∞) (hE : ∀ i ∈ F, μ (E i) ≤ e) (t : ℝ) (ht : 0 < t) :
    open Classical in
    μ {x | t ≤ ((F.filter fun i => x ∈ E i).card : ℝ)} ≤ F.card * e / ENNReal.ofReal t := by
  classical
  set f : α → ℝ≥0∞ := fun x => ∑ i ∈ F, (toMeasurable μ (E i)).indicator 1 x with hf
  have hfm : Measurable f := Finset.measurable_sum _ fun i _ =>
    measurable_const.indicator (measurableSet_toMeasurable _ _)
  have hsub : {x | t ≤ ((F.filter fun i => x ∈ E i).card : ℝ)} ⊆ {x | ENNReal.ofReal t ≤ f x} := by
    intro x hx
    refine le_trans (ENNReal.ofReal_le_ofReal hx) ?_
    rw [ENNReal.ofReal_natCast, Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · rename_i h
      rw [Set.indicator_of_mem (subset_toMeasurable μ (E i) h)]
      exact le_rfl
    · exact zero_le
  refine (measure_mono hsub).trans ?_
  refine (meas_ge_le_lintegral_div hfm.aemeasurable (by simpa using ht)
    ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right ?_ _)
  simp only [hf]
  rw [lintegral_finsetSum F (f := fun i => (toMeasurable μ (E i)).indicator (1 : α → ℝ≥0∞))
    (fun i _ => measurable_one.indicator (measurableSet_toMeasurable _ _))]
  refine (Finset.sum_le_sum fun i hi => ?_).trans (le_of_eq (by
    rw [Finset.sum_const, nsmul_eq_mul]))
  rw [lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]
  exact hE i hi

/-! ### Points of a sublattice in a cone -/

lemma l53_norm2_eq (v : Fin d → ℝ) :
    norm2 v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold norm2
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]

lemma l53_norm2_smul (t : ℝ) (v : Fin d → ℝ) : norm2 (t • v) = |t| * norm2 v := by
  rw [l53_norm2_eq, l53_norm2_eq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

lemma l53_abs_le_norm2 (v : Fin d → ℝ) (i : Fin d) : |v i| ≤ norm2 v :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun k => v k ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i))

lemma l53_norm2_le_sum (v : Fin d → ℝ) : norm2 v ≤ ∑ i, |v i| := by
  unfold norm2
  rw [Real.sqrt_le_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => (sq_abs _).symm)) ?_
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _

lemma l53_norm2_le_card (v : Fin d → ℝ) (B : ℝ) (h : ∀ i, |v i| ≤ B) : norm2 v ≤ d * B := by
  refine (l53_norm2_le_sum v).trans ((Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma l53_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (y c : E)
    (hy : y ≠ 0) (hc : c ≠ 0) : ‖‖y‖⁻¹ • y - ‖c‖⁻¹ • c‖ ≤ 2 * ‖y - c‖ / ‖c‖ := by
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have h : ‖y‖⁻¹ • y - ‖c‖⁻¹ • c = ‖c‖⁻¹ • (y - c) + (‖y‖⁻¹ - ‖c‖⁻¹) • y := by
    rw [smul_sub, sub_smul]
    abel
  have h2 : ‖(‖y‖⁻¹ - ‖c‖⁻¹) • y‖ ≤ ‖y - c‖ / ‖c‖ := by
    have he : ‖y‖⁻¹ - ‖c‖⁻¹ = (‖c‖ - ‖y‖) / (‖c‖ * ‖y‖) := by
      field_simp
    rw [norm_smul, he, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hc' hy'),
      div_mul_eq_mul_div, mul_div_mul_right _ _ hy'.ne']
    refine div_le_div_of_nonneg_right ?_ hc'.le
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le _ _
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_inv, norm_norm, two_mul, add_div, inv_mul_eq_div]
  exact add_le_add le_rfl h2

lemma l53_cone (hd : 1 ≤ d) (u : Fin d → ℝ) (hu : norm2 u = 1) (θ : ℝ) (hθ : 0 < θ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 8 ∧ ∀ r K N : ℕ, 0 < N → (K : ℝ) ≤ ρ * r → (N : ℝ) ≤ ρ * r →
      ∃ F : Finset (Vertex d), (ρ * r / (2 * N)) ^ d ≤ (F.card : ℝ) ∧ ∀ z ∈ F,
        (N : ℤ) • z ∈ cube (0 : Vertex d) (2 * r - K) ∧
        (N : ℤ) • z ∉ cube (0 : Vertex d) (r + K) ∧
        ∀ y : Fin d → ℝ, (∀ i, |y i - (N : ℝ) * (z i : ℝ)| ≤ K) →
          0 < norm2 y ∧ norm2 ((norm2 y)⁻¹ • y - u) < θ := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le one_pos hdR
  refine ⟨min 1 θ / (8 * d), div_pos (lt_min one_pos hθ) (by positivity), ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := min_le_left (1 : ℝ) θ
    nlinarith
  set ρ : ℝ := min 1 θ / (8 * d) with hρ
  have hρ0 : 0 < ρ := div_pos (lt_min one_pos hθ) (by positivity)
  have hρd : (d : ℝ) * ρ = min 1 θ / 8 := by
    rw [hρ]
    field_simp
  have hρ8 : ρ ≤ 1 / 8 := by
    have h1 : ρ ≤ (d : ℝ) * ρ := le_mul_of_one_le_left hρ0.le hdR
    have := min_le_left (1 : ℝ) θ
    linarith
  intro r K N hN hK hNr
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hr : (0 : ℝ) < r := by
    have : 0 < ρ * r := lt_of_lt_of_le hNR hNr
    exact pos_of_mul_pos_right this hρ0.le
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => |u i|)
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  set M : ℝ := |u i₀| with hM
  have hM0 : 0 < M := by
    by_contra hcon
    push Not at hcon
    have hz : ∀ i, u i = 0 := fun i =>
      abs_nonpos_iff.mp ((hi₀ i (Finset.mem_univ i)).trans hcon)
    have : norm2 u = 0 := by
      unfold norm2
      simp [hz]
    rw [hu] at this
    exact one_ne_zero this
  have hM1 : M ≤ 1 := hu ▸ l53_abs_le_norm2 u i₀
  set t : ℝ := 3 * r / 2 / M with ht
  have ht0 : 0 < t := div_pos (by positivity) hM0
  have ht1 : 3 * r / 2 ≤ t := by
    rw [ht, le_div_iff₀ hM0]
    exact mul_le_of_le_one_right (by positivity) hM1
  have htu : ∀ i, |t * u i| ≤ 3 * r / 2 := by
    intro i
    rw [abs_mul, abs_of_pos ht0]
    refine (mul_le_mul_of_nonneg_left (hi₀ i (Finset.mem_univ i)) ht0.le).trans (le_of_eq ?_)
    rw [ht, div_mul_cancel₀ _ hM0.ne']
  have htu0 : |t * u i₀| = 3 * r / 2 := by
    rw [abs_mul, abs_of_pos ht0, ← hM, ht, div_mul_cancel₀ _ hM0.ne']
  set m : ℕ := ⌊ρ * r / N⌋₊ with hm
  have hm1 : 1 ≤ m := Nat.le_floor (by rw [Nat.cast_one, one_le_div hNR]; exact hNr)
  have hmN : (N : ℝ) * m ≤ ρ * r := by
    have h := Nat.floor_le (show 0 ≤ ρ * r / N by positivity)
    rw [← hm, le_div_iff₀ hNR] at h
    linarith
  have hmlow : ρ * r / (2 * N) ≤ m := by
    have h := Nat.lt_floor_add_one (ρ * r / N)
    rw [← hm] at h
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have h2 : ρ * r / (2 * N) = ρ * r / N / 2 := by ring
    rw [h2]
    linarith
  set F : Finset (Vertex d) := Fintype.piFinset fun i =>
    Finset.Ico ⌈t * u i / N⌉ (⌈t * u i / N⌉ + m) with hF
  refine ⟨F, ?_, ?_⟩
  · have hcard : F.card = m ^ d := by
      rw [hF, Fintype.card_piFinset]
      simp
    rw [hcard, Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) hmlow d
  intro z hz
  have hzc : ∀ i, |(N : ℝ) * (z i : ℝ) - t * u i| ≤ ρ * r := by
    intro i
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hz i)
    have h1' : t * u i / N ≤ (z i : ℝ) := Int.ceil_le.mp h1
    have h2' : (z i : ℝ) + 1 ≤ (⌈t * u i / N⌉ : ℝ) + m := by exact_mod_cast h2
    have h3 : (⌈t * u i / N⌉ : ℝ) < t * u i / N + 1 := Int.ceil_lt_add_one _
    have h4 : t * u i ≤ (N : ℝ) * (z i : ℝ) := by
      rw [div_le_iff₀ hNR] at h1'
      linarith
    have h5 : (N : ℝ) * (z i : ℝ) ≤ t * u i + (N : ℝ) * m := by
      have h6 : (z i : ℝ) ≤ t * u i / N + m := by linarith
      have h7 := mul_le_mul_of_nonneg_left h6 hNR.le
      rw [mul_add, mul_div_cancel₀ _ hNR.ne'] at h7
      exact h7
    rw [abs_le]
    have : 0 ≤ ρ * r := by positivity
    constructor <;> linarith
  have hρr : ρ * r ≤ r / 8 := by
    have := mul_le_mul_of_nonneg_right hρ8 hr.le
    linarith
  have hKr : K ≤ r := by
    have : (K : ℝ) ≤ r := by linarith
    exact_mod_cast this
  have hcoord : ∀ i, (((N : ℤ) • z) i - (0 : Vertex d) i) = (N : ℤ) * z i := by
    intro i
    simp
  refine ⟨fun i => ?_, fun hin => ?_, fun y hy => ?_⟩
  · rw [hcoord]
    have h : |(N : ℝ) * (z i : ℝ)| ≤ 2 * r - K := by
      have h1 := abs_sub_abs_le_abs_sub ((N : ℝ) * (z i : ℝ)) (t * u i)
      have h2 := hzc i
      have h3 := htu i
      linarith
    have hc : ((2 * r - K : ℕ) : ℝ) = 2 * r - K := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [← hc] at h
    exact_mod_cast h
  · have h := hin i₀
    rw [hcoord] at h
    have h' : |(N : ℝ) * (z i₀ : ℝ)| ≤ r + K := by exact_mod_cast h
    have h1 := abs_sub_abs_le_abs_sub (t * u i₀) ((N : ℝ) * (z i₀ : ℝ))
    rw [abs_sub_comm (t * u i₀), htu0] at h1
    have h2 := hzc i₀
    linarith
  · have hyc : norm2 (y - t • u) ≤ d * (2 * (ρ * r)) := by
      refine l53_norm2_le_card _ _ fun i => ?_
      have h1 := abs_sub_le (y i) ((N : ℝ) * (z i : ℝ)) (t * u i)
      have h2 := hzc i
      have h3 := hy i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hdρr : (d : ℝ) * (2 * (ρ * r)) = min 1 θ * r / 4 := by
      linear_combination (2 * (r : ℝ)) * hρd
    have hntu : norm2 (t • u) = t := by
      rw [l53_norm2_smul, hu, mul_one, abs_of_pos ht0]
    have hmin1 := min_le_left (1 : ℝ) θ
    have hminθ := min_le_right (1 : ℝ) θ
    have hsmall : min 1 θ * r / 4 ≤ r / 4 := by
      have := mul_le_mul_of_nonneg_right hmin1 hr.le
      linarith
    have hsmallθ : min 1 θ * r / 4 ≤ θ * r / 4 := by
      have := mul_le_mul_of_nonneg_right hminθ hr.le
      linarith
    set Y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 y with hY
    set Cc : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (t • u) with hCc
    have hnC : ‖Cc‖ = t := by rw [hCc, ← l53_norm2_eq, hntu]
    have hdiff : ‖Y - Cc‖ ≤ min 1 θ * r / 4 := by
      rw [hY, hCc, ← WithLp.toLp_sub, ← l53_norm2_eq, ← hdρr]
      exact hyc
    have hC0 : Cc ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnC
      exact ht0.ne hnC
    have hY0 : Y ≠ 0 := by
      intro h0
      rw [h0, zero_sub, norm_neg, hnC] at hdiff
      linarith
    have hny : norm2 y = ‖Y‖ := l53_norm2_eq y
    refine ⟨by rw [hny]; exact norm_pos_iff.mpr hY0, ?_⟩
    have huC : (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) = ‖Cc‖⁻¹ • Cc := by
      rw [hnC, hCc, WithLp.toLp_smul, inv_smul_smul₀ ht0.ne']
    have heq : norm2 ((norm2 y)⁻¹ • y - u) = ‖‖Y‖⁻¹ • Y - ‖Cc‖⁻¹ • Cc‖ := by
      rw [l53_norm2_eq, WithLp.toLp_sub, WithLp.toLp_smul, hny, huC]
    rw [heq]
    refine lt_of_le_of_lt (l53_direction Y Cc hY0 hC0) ?_
    rw [hnC, div_lt_iff₀ ht0]
    have h1 := mul_le_mul_of_nonneg_left ht1 hθ.le
    have h2 : 0 < θ * r := mul_pos hθ hr
    linarith

/-! ### Elementary limits -/

lemma l53_pow_exp (A c : ℝ) (hc : 0 < c) (n : ℕ) :
    ∀ᶠ K : ℕ in atTop, A * (K : ℝ) ^ n < Real.exp (c * K) := by
  have h : Tendsto (fun x : ℝ => x ^ (n : ℝ) * Real.exp (-c * x)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ hc
  have h' := (h.comp tendsto_natCast_atTop_atTop).const_mul A
  rw [mul_zero] at h'
  filter_upwards [h'.eventually_lt_const one_pos] with K hK
  simp only [Function.comp_apply, Real.rpow_natCast, neg_mul, Real.exp_neg] at hK
  rw [← mul_assoc, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)] at hK
  exact hK

lemma l53_exp_tendsto (c B : ℝ) (hc : 0 < c) (X : ℕ → ℝ) (hX : Tendsto X atTop atTop) :
    Tendsto (fun K => ENNReal.ofReal (B * Real.exp (-(c * X K)))) atTop (𝓝 0) := by
  have h : Tendsto (fun K => Real.exp (-(c * X K))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hX.const_mul_atTop hc)
  have h' := ENNReal.tendsto_ofReal (h.const_mul B)
  rwa [mul_zero, ENNReal.ofReal_zero] at h'

/-! ### The part -/

lemma l53_twoScale_shift (C : OpenComponent ω) (Φ Φ' : Fin d → C → ℝ) (w w' : C → ℝ)
    (c : ℝ) (α : Fin d → ℝ) (r : ℕ) (k : Fin d → ℝ) (k' : ℝ) (hΦ : ∀ i x, Φ' i x = Φ i x + k i)
    (hw : ∀ x, w' x = w x + k') :
    twoScaleError C Φ' w' c α r = twoScaleError C Φ w c α r := by
  unfold twoScaleError
  refine finsum_mem_congr rfl fun e _ => ?_
  congr 3
  · rw [hw, hw]
    ring
  · exact Finset.sum_congr rfl fun i _ => by rw [hΦ, hΦ]; ring

lemma l53_profileGrad_smul (c t : ℝ) (a y : Fin d → ℝ) (k : Fin d) :
    profileGrad c (t • a) y k = t * profileGrad c a y k := by
  unfold profileGrad
  have h : ∑ i, (t • a) i * y i = t * ∑ i, a i * y i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
  rw [h]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 2000000 in
theorem lemma53_holds : Lemma53 := by
  intro h52 h52m hAC hLE hIC hDF hCB hGF d _ p hs A0 C0 P hbr hdens
  classical
  have hd : 2 ≤ d := hs.1
  obtain ⟨c, Cc, hc, h52'⟩ := h52 d p hs
  obtain ⟨V, U, η, θ, c6, hV, hη, hη24, hθ, hc6, hU1, _, hnet, hang⟩ := hAC d hd c hc
  obtain ⟨c₀, C₂, hc₀, hC₂, hloc⟩ := hLE d p hs A0 C0 P hbr hdens V η hV hη hη24 hnet
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set B₁ : ℝ := 100 * d * C₂ with hB₁
  have hB₁0 : 0 < B₁ := by positivity
  set B₂ : ℝ := 2 * d * B₁ with hB₂
  have hB₂0 : 0 < B₂ := by positivity
  refine ⟨B₁, B₂, hB₁0, hB₂0, fun j κ hκ => ?_⟩
  set μ := latticeBondLaw d p with hμ
  obtain ⟨hgm, _, hgae⟩ := hGF d p hs
  set X : ℕ → ℝ := fun K => (K : ℝ) ^ (d - 1) with hXdef
  have hXK : ∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ X K := by
    intro K hK
    exact le_self_pow₀ (by exact_mod_cast hK) (by omega)
  have hXtop : Tendsto X atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop 1).mono hXK) tendsto_natCast_atTop_atTop
  set r : ℕ → ℕ := fun K => ⌊Real.exp (B₁ * X K)⌋₊ with hrdef
  set R : ℕ → ℝ := fun K => Real.exp (B₂ * X K) with hRdef
  have hrtop : Tendsto r atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp (hXtop.const_mul_atTop hB₁0))
  have hRtop : Tendsto (fun K => ⌊R K⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp (hXtop.const_mul_atTop hB₂0))
  -- almost sure facts
  have hgood : ∀ᵐ ω ∂μ, GoodSample ω ∧ SublinearConst ω := by
    filter_upwards [hCB d p hs] with ω hch
    have hadj : (nearestNeighborGraph d).Adj 0 (LatticeProb.unit (0 : Fin d)) :=
      ⟨0, Or.inl (by simp)⟩
    have hself : setBond (bondOfAdjacent hadj) (ω (bondOfAdjacent hadj)) ω = ω := by
      funext b'
      simp [setBond]
    have := hch (bondOfAdjacent hadj) (ω (bondOfAdjacent hadj))
    rwa [hself] at this
  -- the failure of the two-scale bound
  set S : ℕ → Set (Configuration d) := fun n => {ω | lemma52Failure ω c Cc j n} with hSdef
  have hSae : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ S n := by
    filter_upwards [hgood, h52'] with ω hg h2
    obtain ⟨⟨h, hex, _⟩, hsub⟩ := hg
    by_cases h0 : (0 : Vertex d) ∈ (uniqueInfiniteComponent h).supp ∧
        (Pi.single j 1 : Vertex d) ∈ (uniqueInfiniteComponent h).supp
    swap
    · refine Eventually.of_forall fun n hn => h0 ?_
      obtain ⟨h', a, b, _, _, ha, hb, _⟩ := hn
      exact ⟨ha ▸ a.2, hb ▸ b.2⟩
    set a : uniqueInfiniteComponent h := ⟨0, h0.1⟩ with ha
    set b : uniqueInfiniteComponent h := ⟨Pi.single j 1, h0.2⟩ with hb
    choose Φ hΦ _ using fun i => hex (Pi.single i 1) a
    have hΦh : IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ := fun i => (hΦ i).1
    obtain ⟨w, hw, X0, hX0⟩ := h2 h Φ hΦh j a b rfl rfl
    refine eventually_atTop.mpr ⟨X0, fun n hn hfail => ?_⟩
    obtain ⟨_, a', b', Φ', w', ha', hb', hΦ', hw', hbig⟩ := hfail
    have haa : a' = a := Subtype.ext ha'
    have hbb : b' = b := Subtype.ext hb'
    subst haa hbb
    have hkΦ : ∀ i, ∀ x, Φ' i x = Φ i x + Φ' i a := by
      intro i x
      obtain ⟨u, _, huniq⟩ := hex (Pi.single i 1) a
      have h3 := isCorrectedPlane_sub _ (hΦ' i) (isCorrectedPlane_const _ (Φ' i a))
      rw [sub_zero] at h3
      have h1 : (fun x => Φ' i x - Φ' i a) = u := huniq _ ⟨h3, sub_self _⟩
      have h2 : Φ i = u := huniq _ (hΦ i)
      have := congrFun (h1.trans h2.symm) x
      linarith
    obtain ⟨k', hk'⟩ := ((hDF d ω hsub h a b).2 w hw).1 w' hw'
    have hkw : ∀ x, w' x = w x + (-k') := fun x => by
      have := hk' x
      linarith
    have hA : (fun i => Φ' i b - Φ' i a) = fun i => Φ i b - Φ i a := by
      funext i
      have h1 := hkΦ i b
      have h2 := (hΦ i).2
      linarith
    rw [hA, l53_twoScale_shift _ Φ Φ' w w' c _ n _ _ hkΦ hkw] at hbig
    exact absurd (hX0 n hn) (not_le.mpr hbig)
  have hT3 : Tendsto (fun K => μ (S (r K))) atTop (𝓝 0) :=
    (l53_limsup_tendsto μ S (fun n => h52m d p hs c Cc j n) hSae).comp hrtop
  -- large gradients and long paths
  have hnm : AEMeasurable (fun ω => norm2 (grad ω 0 (Pi.single j 1))) μ := by
    unfold norm2
    refine Real.continuous_sqrt.measurable.comp_aemeasurable ?_
    exact Finset.aemeasurable_fun_sum _ fun i _ => (hgm 0 (Pi.single j 1) i).pow_const 2
  have hT2 := l53_tail_tendsto μ _ hnm
  have hT1 := (l53_far_tendsto μ (Pi.single j 1 : Vertex d)).comp hRtop
  -- the cones
  have hcone : ∀ u ∈ U, _ := fun u hu => l53_cone (d := d) (by omega) u (hU1 u hu) θ hθ
  choose! ρ hρ0 hρ8 hF using hcone
  set Vc : ℝ := (V.card : ℝ) with hVc
  have hVc0 : 0 < Vc := by
    rw [hVc]
    exact_mod_cast hV.card_pos
  set bound : ℕ → ℝ≥0∞ := fun K =>
    μ (l53_far (Pi.single j 1) ⌊R K⌋₊) + μ {ω | (K : ℝ) < norm2 (grad ω 0 (Pi.single j 1))}
      + μ (S (r K))
      + (U.card : ℝ≥0∞) * ENNReal.ofReal (8 * Vc * Real.exp (-(C₂ * X K)))
      + (U.card : ℝ≥0∞) * ENNReal.ofReal (8 * Vc * Real.exp (-(4 * C₂ * X K))) with hbound
  have hbt : Tendsto bound atTop (𝓝 0) := by
    have h4 := ENNReal.Tendsto.const_mul (l53_exp_tendsto C₂ (8 * Vc) hC₂ X hXtop)
      (Or.inr (ENNReal.natCast_ne_top U.card))
    have h5 := ENNReal.Tendsto.const_mul
      (l53_exp_tendsto (4 * C₂) (8 * Vc) (by positivity) X hXtop)
      (Or.inr (ENNReal.natCast_ne_top U.card))
    rw [mul_zero] at h4 h5
    have := (((hT1.add hT2).add hT3).add h4).add h5
    rw [hbound]
    simpa only [add_zero, Function.comp_def] using this
  -- how large `K` has to be
  have hsmallρ : ∀ᶠ K : ℕ in atTop, ∀ u ∈ U,
      16 / ρ u < Real.exp (C₂ * X K) ∧ (K : ℝ) ≤ ρ u * (r K) := by
    rw [eventually_all_finset]
    intro u hu
    filter_upwards [(Real.tendsto_exp_atTop.comp (hXtop.const_mul_atTop hC₂)).eventually_gt_atTop
      (16 / ρ u), l53_pow_exp (2 / ρ u) B₁ hB₁0 1, eventually_ge_atTop 1] with K h1 h2 hK
    refine ⟨h1, ?_⟩
    have hρu := hρ0 u hu
    have h3 : Real.exp (B₁ * K) ≤ Real.exp (B₁ * X K) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hXK K hK) hB₁0.le)
    have h4 : Real.exp (B₁ * X K) / 2 ≤ (r K : ℝ) := by
      have h5 := Nat.lt_floor_add_one (Real.exp (B₁ * X K))
      have h6 : (1 : ℝ) ≤ Real.exp (B₁ * X K) := Real.one_le_exp (by positivity)
      have h7 : (1 : ℝ) ≤ (r K : ℝ) := by
        exact_mod_cast Nat.le_floor (by exact_mod_cast h6 : ((1 : ℕ) : ℝ) ≤ Real.exp (B₁ * X K))
      have h8 : Real.exp (B₁ * X K) < (r K : ℝ) + 1 := h5
      linarith
    rw [pow_one, div_mul_eq_mul_div, div_lt_iff₀ hρu] at h2
    have h9 := mul_le_mul_of_nonneg_left (h3.trans (by linarith : Real.exp (B₁ * X K)
      ≤ 2 * (r K : ℝ))) hρu.le
    linarith
  have hbadρ : ∀ᶠ K : ℕ in atTop, ∀ u ∈ U,
      (|Cc| + 1) * 2 * (K : ℝ) ^ 2 * (32 * Vc * (16 / ρ u) ^ d)
          * (4 * (K : ℝ) ^ d * (2 * d) ^ d / (c₀ * κ * c6)) ^ 2 < Real.exp (C₂ * K) := by
    rw [eventually_all_finset]
    intro u _
    refine (l53_pow_exp ((|Cc| + 1) * 2 * (32 * Vc * (16 / ρ u) ^ d)
      * (4 * (2 * d) ^ d / (c₀ * κ * c6)) ^ 2) C₂ hC₂ (2 + 2 * d)).mono fun K hK => ?_
    refine lt_of_eq_of_lt ?_ hK
    rw [pow_add, pow_mul']
    ring
  have hτbig : ∀ᶠ K : ℕ in atTop,
      4 * (2 * (d : ℝ)) ^ d / (c₀ * κ * c6) * (K : ℝ) ^ d ≤ Real.exp (d * B₁ * X K) := by
    filter_upwards [l53_pow_exp (4 * (2 * (d : ℝ)) ^ d / (c₀ * κ * c6)) (d * B₁)
      (by positivity) d, eventually_ge_atTop 1] with K h hK
    exact h.le.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hXK K hK) (by positivity)))
  have hle : ∀ᶠ K : ℕ in atTop, μ {ω | (∃ h : HasUniqueInfiniteOpenComponent ω,
              (0 : Vertex d) ∈ (uniqueInfiniteComponent h).supp ∧
              (Pi.single j 1 : Vertex d) ∈ (uniqueInfiniteComponent h).supp) ∧
            κ ≤ norm2 (grad ω 0 (Pi.single j 1)) ∧
            ¬ dipoleEvent ω K (P K) 0 j (r K) (R K)} ≤ bound K := by
    filter_upwards [hloc, hbr, hsmallρ, hbadρ, hτbig, eventually_ge_atTop 1]
      with K hK hbrK hsρ hbρ hτ hK1
    obtain ⟨v0, hv0, y0, hrest⟩ := hK
    dsimp only at hrest
    set R1 : ℕ := ⌊Real.exp (4 * C₂ * (K : ℝ) ^ (d - 1))⌋₊ with hR1
    obtain ⟨_, haeK, hfail, hprob, hmeas, hind⟩ := hrest
    have hX1 : (1 : ℝ) ≤ X K := le_trans (by exact_mod_cast hK1) (hXK K hK1)
    have hR1pos : (1 : ℝ) ≤ (R1 : ℝ) := by
      have h : ((1 : ℕ) : ℝ) ≤ Real.exp (4 * C₂ * X K) := by
        rw [Nat.cast_one]
        exact Real.one_le_exp (by positivity)
      exact_mod_cast Nat.le_floor h
    have hR1le : (R1 : ℝ) ≤ Real.exp (4 * C₂ * X K) := Nat.floor_le (Real.exp_pos _).le
    set N : ℕ := 4 * R1 with hN
    have hN0 : 0 < N := by
      have : 1 ≤ R1 := by exact_mod_cast hR1pos
      omega
    have hr2 : Real.exp (B₁ * X K) / 2 ≤ (r K : ℝ) := by
      have h5 := Nat.lt_floor_add_one (Real.exp (B₁ * X K))
      have h6 : ((1 : ℕ) : ℝ) ≤ Real.exp (B₁ * X K) := by
        rw [Nat.cast_one]
        exact Real.one_le_exp (by positivity)
      have h7 : (1 : ℝ) ≤ (r K : ℝ) := by exact_mod_cast Nat.le_floor h6
      have h8 : Real.exp (B₁ * X K) < (r K : ℝ) + 1 := h5
      linarith
    have hrle : (r K : ℝ) ≤ Real.exp (B₁ * X K) := Nat.floor_le (Real.exp_pos _).le
    have hr0 : (0 : ℝ) < r K := lt_of_lt_of_le (by positivity) hr2
    set q : ℝ := Real.exp (-(C₂ * X K)) / (2 * Vc) with hq
    have hq0 : 0 < q := div_pos (Real.exp_pos _) (by positivity)
    -- the number of points in a cone
    have hsize : ∀ u ∈ U, ∃ F : Finset (Vertex d),
        (ρ u * r K / (8 * R1)) ^ d ≤ (F.card : ℝ) ∧
        Real.exp (2 * C₂ * X K) ≤ ρ u * r K / (8 * R1) ∧
        ∀ z ∈ F, (N : ℤ) • z ∈ cube (0 : Vertex d) (2 * r K - K) ∧
          (N : ℤ) • z ∉ cube (0 : Vertex d) (r K + K) ∧
          ∀ y : Fin d → ℝ, (∀ i, |y i - (N : ℝ) * (z i : ℝ)| ≤ K) →
            0 < norm2 y ∧ norm2 ((norm2 y)⁻¹ • y - u) < θ := by
      intro u hu
      have hρu := hρ0 u hu
      have hlow : Real.exp (2 * C₂ * X K) ≤ ρ u * r K / (8 * R1) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 := (hsρ u hu).1
        rw [div_lt_iff₀ hρu] at h1
        have h2 : Real.exp (2 * C₂ * X K) * Real.exp (4 * C₂ * X K) * Real.exp (C₂ * X K)
            ≤ Real.exp (B₁ * X K) := by
          rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hB₁]
          have h7 : (7 : ℝ) ≤ 100 * d := by linarith
          have := mul_le_mul_of_nonneg_right h7 (show 0 ≤ C₂ * X K by positivity)
          linarith
        have h3 : Real.exp (2 * C₂ * X K) * (8 * R1)
            ≤ Real.exp (2 * C₂ * X K) * (8 * Real.exp (4 * C₂ * X K)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        have h4 := mul_le_mul_of_nonneg_left h1.le
          (show 0 ≤ Real.exp (2 * C₂ * X K) * Real.exp (4 * C₂ * X K) / 2 by positivity)
        have h5 := mul_le_mul_of_nonneg_left (h2) hρu.le
        have h6 := mul_le_mul_of_nonneg_left hr2 hρu.le
        nlinarith
      have hNr : (N : ℝ) ≤ ρ u * r K := by
        have h1 : (1 : ℝ) ≤ ρ u * r K / (8 * R1) :=
          (Real.one_le_exp (by positivity)).trans hlow
        rw [one_le_div (by positivity)] at h1
        have : (N : ℝ) = 4 * R1 := by
          rw [hN]
          push_cast
          ring
        linarith
      obtain ⟨F, hFc, hFp⟩ := hF u hu (r K) K N hN0 (hsρ u hu).2 hNr
      refine ⟨F, ?_, hlow, hFp⟩
      have : (N : ℝ) = 4 * R1 := by
        rw [hN]
        push_cast
        ring
      rw [this, show (2 : ℝ) * (4 * R1) = 8 * R1 by ring] at hFc
      exact hFc
    choose! F hFcard hFlow hFprop using hsize
    have hFpos : ∀ u ∈ U, Real.exp (2 * C₂ * X K) ≤ ((F u).card : ℝ) := by
      intro u hu
      have h1 : (1 : ℝ) ≤ ρ u * r K / (8 * R1) :=
        (Real.one_le_exp (by positivity)).trans (hFlow u hu)
      exact (hFlow u hu).trans ((le_self_pow₀ h1 (by omega)).trans (hFcard u hu))
    set Aev : Vertex d → Set (Configuration d) := fun z =>
      localEvent K (P K) y0 R1 c₀ η v0 ((N : ℤ) • z) with hAev
    set Eev : Vertex d → Set (Configuration d) := fun z =>
      approxFailure K (P K) y0 R1 c₀ η ((N : ℤ) • z) with hEev
    have hAind : iIndepSet Aev μ := by
      have : (N : ℤ) = 4 * (R1 : ℤ) := by
        rw [hN]
        push_cast
        ring
      simp only [hAev, this]
      exact hind
    set E4 : (Fin d → ℝ) → Set (Configuration d) := fun u =>
      {ω | (((F u).filter fun z => ω ∈ Aev z).card : ℝ) < q * (F u).card / 2} with hE4
    set E5 : (Fin d → ℝ) → Set (Configuration d) := fun u =>
      {ω | q * (F u).card / 4 ≤ (((F u).filter fun z => ω ∈ Eev z).card : ℝ)} with hE5
    have hcardpos : ∀ u ∈ U, (0 : ℝ) < (F u).card := fun u hu =>
      lt_of_lt_of_le (Real.exp_pos _) (hFpos u hu)
    have hμ4 : ∀ u ∈ U, μ (E4 u) ≤ ENNReal.ofReal (8 * Vc * Real.exp (-(C₂ * X K))) := by
      intro u hu
      have hne : (F u).Nonempty := by
        rw [← Finset.card_pos]
        exact_mod_cast hcardpos u hu
      have hic := hIC (Configuration d) (Vertex d) μ Aev (fun z => hmeas _) hAind (F u) q hne hq0
        (fun z _ => by
          have h := hprob ((N : ℤ) • z)
          have h' := ENNReal.toReal_mono (measure_ne_top μ _) h
          rwa [ENNReal.toReal_ofReal (by positivity)] at h')
      have hb : 4 / (q * (F u).card) ≤ 8 * Vc * Real.exp (-(C₂ * X K)) := by
        rw [div_le_iff₀ (mul_pos hq0 (hcardpos u hu))]
        have h1 : Real.exp (-(C₂ * X K)) * q * Real.exp (2 * C₂ * X K) = 1 / (2 * Vc) := by
          have h2 : Real.exp (-(C₂ * X K)) * Real.exp (-(C₂ * X K)) * Real.exp (2 * C₂ * X K)
              = 1 := by
            rw [← Real.exp_add, ← Real.exp_add, show -(C₂ * X K) + -(C₂ * X K) + 2 * C₂ * X K = 0
              by ring, Real.exp_zero]
          rw [hq]
          linear_combination (1 / (2 * Vc)) * h2
        have h3 := mul_le_mul_of_nonneg_left (hFpos u hu)
          (show 0 ≤ 8 * Vc * Real.exp (-(C₂ * X K)) * q by positivity)
        have h4 : 8 * Vc * Real.exp (-(C₂ * X K)) * q * Real.exp (2 * C₂ * X K) = 4 := by
          have h5 : 8 * Vc * (1 / (2 * Vc)) = 4 := by
            field_simp
            ring
          linear_combination (8 * Vc) * h1 + h5
        linarith
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E4 u))]
      exact ENNReal.ofReal_le_ofReal (hic.trans hb)
    have hμ5 : ∀ u ∈ U, μ (E5 u)
        ≤ ENNReal.ofReal (8 * Vc * Real.exp (-(4 * C₂ * X K))) := by
      intro u hu
      have ht : 0 < q * (F u).card / 4 := by
        have := mul_pos hq0 (hcardpos u hu)
        linarith
      have h := l53_markov μ (F u) Eev (ENNReal.ofReal (Real.exp (-(5 * C₂ * X K))))
        (fun z _ => hfail _) _ ht
      refine h.trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_div_of_pos ht]
      congr 1
      have h1 : Real.exp (-(5 * C₂ * X K)) = Real.exp (-(4 * C₂ * X K)) * (q * (2 * Vc)) := by
        rw [hq, div_mul_cancel₀ _ (by positivity : (2 * Vc) ≠ 0), ← Real.exp_add]
        congr 1
        ring
      rw [h1, div_eq_iff ht.ne']
      ring
    -- outside the exceptional events the dipole event holds
    have hincl : ({ω | (∃ h : HasUniqueInfiniteOpenComponent ω,
              (0 : Vertex d) ∈ (uniqueInfiniteComponent h).supp ∧
              (Pi.single j 1 : Vertex d) ∈ (uniqueInfiniteComponent h).supp) ∧
            κ ≤ norm2 (grad ω 0 (Pi.single j 1)) ∧
            ¬ dipoleEvent ω K (P K) 0 j (r K) (R K)} : Set (Configuration d))
        ≤ᵐ[μ] (l53_far (Pi.single j 1) ⌊R K⌋₊
            ∪ {ω | (K : ℝ) < norm2 (grad ω 0 (Pi.single j 1))} ∪ S (r K)
            ∪ (⋃ u ∈ U, E4 u) ∪ (⋃ u ∈ U, E5 u) : Set (Configuration d)) := by
      filter_upwards [hgood, hgae, haeK] with ω hg hgr hlocω
      intro hmem
      obtain ⟨⟨h, h0, hj⟩, hκA, hnot⟩ := hmem
      by_contra hcon
      change ω ∉ (l53_far (Pi.single j 1) ⌊R K⌋₊
            ∪ {ω | (K : ℝ) < norm2 (grad ω 0 (Pi.single j 1))} ∪ S (r K)
            ∪ (⋃ u ∈ U, E4 u) ∪ (⋃ u ∈ U, E5 u) : Set (Configuration d)) at hcon
      simp only [Set.mem_union, not_or, Set.mem_iUnion, not_exists] at hcon
      obtain ⟨⟨⟨⟨hfar, hAK⟩, hS⟩, h4⟩, h5⟩ := hcon
      apply hnot
      obtain ⟨⟨h', hex, _⟩, hsub⟩ := hg
      set Cl := uniqueInfiniteComponent h with hCl
      set a : Cl := ⟨0, h0⟩ with ha
      set b : Cl := ⟨Pi.single j 1, hj⟩ with hb
      choose Φ hΦ _ using fun i => hex (Pi.single i 1) a
      have hΦh : IsHarmonicCoordinates Cl Φ := fun i => (hΦ i).1
      have hgrad := hgr h Φ hΦh
      obtain ⟨⟨w, hw⟩, hDF2⟩ := hDF d ω hsub h a b
      have hE := (hDF2 w hw).2
      -- resistance
      have hres : w b - w a ≤ R K := by
        have hreach : (openGraph ω).Reachable 0 (Pi.single j 1) := by
          have := (uniqueInfiniteComponent_connected h).preconnected a b
          exact this.map (SimpleGraph.ConnectedComponent.toSimpleGraph_hom _)
        have hn : ω ∈ l53_near (Pi.single j 1) ⌊R K⌋₊ := by
          by_contra hn
          obtain ⟨p0⟩ := hreach
          exact hfar ⟨Set.mem_iUnion.mpr ⟨p0.length, p0, le_rfl⟩, hn⟩
        obtain ⟨p0, hp0⟩ := hn
        obtain ⟨p1, hp1⟩ := l53_lift Cl p0 h0 hj
        refine (l53_resistance Cl a b w hE p1).trans ?_
        rw [hp1]
        exact le_trans (by exact_mod_cast hp0) (Nat.floor_le (Real.exp_pos _).le)
      -- the direction of the gradient
      set Av : Fin d → ℝ := fun i => Φ i b - Φ i a with hAv
      have hAgrad : grad ω 0 (Pi.single j 1) = Av := hgrad a b
      rw [hAgrad] at hκA
      have hAK' : norm2 Av ≤ K := by
        have := not_lt.mp (show ¬ (K : ℝ) < norm2 (grad ω 0 (Pi.single j 1)) from hAK)
        rwa [hAgrad] at this
      have hA0 : 0 < norm2 Av := lt_of_lt_of_le hκ hκA
      set ahat : Fin d → ℝ := (norm2 Av)⁻¹ • Av with hahat
      have hahat1 : norm2 ahat = 1 := by
        rw [hahat, l53_norm2_smul, abs_of_pos (inv_pos.mpr hA0), inv_mul_cancel₀ hA0.ne']
      obtain ⟨u, huU, hcap⟩ := hang v0 hv0 ahat hahat1
      -- the good translates in the cone
      set G := (F u).filter fun z => ω ∈ Aev z ∧ ω ∉ Eev z with hG
      have hGcard : q * (F u).card / 4 ≤ (G.card : ℝ) := by
        have h1 := not_lt.mp (show ¬ (((F u).filter fun z => ω ∈ Aev z).card : ℝ)
          < q * (F u).card / 2 from h4 u huU)
        have h2 := not_le.mp (show ¬ q * (F u).card / 4
          ≤ (((F u).filter fun z => ω ∈ Eev z).card : ℝ) from h5 u huU)
        have h3 : ((F u).filter fun z => ω ∈ Aev z)
            ⊆ G ∪ ((F u).filter fun z => ω ∈ Eev z) := by
          intro z hz
          rw [Finset.mem_filter] at hz
          rw [Finset.mem_union, hG, Finset.mem_filter, Finset.mem_filter]
          by_cases hE : ω ∈ Eev z
          · exact Or.inr ⟨hz.1, hE⟩
          · exact Or.inl ⟨hz.1, hz.2, hE⟩
        have h6 : (((F u).filter fun z => ω ∈ Aev z).card : ℝ)
            ≤ (G.card : ℝ) + (((F u).filter fun z => ω ∈ Eev z).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
        linarith
      -- the two end points of the edge at a translate
      have hends : ∀ z ∈ G, ∃ s t : Cl, s.val = (N : ℤ) • z + (P K).getD 0 0 ∧
          t.val = (N : ℤ) • z + (P K).getD 1 0 ∧ (openGraph ω).Adj s.val t.val ∧
          (N : ℤ) • z ∈ goodSet Cl K (P K) ∧
          c₀ / (K : ℝ) ^ d / 2 ≤ norm2 (fun i => Φ i t - Φ i s) ∧
          HasDirection (fun i => Φ i t - Φ i s) v0 (3 * η) := by
        intro z hz
        obtain ⟨_, hzA, hzE⟩ := Finset.mem_filter.mp hz
        obtain ⟨h'', hzg, hnorm, hdir⟩ := hlocω _ hzA hzE
        have hadj : (openGraph ω).Adj ((N : ℤ) • z + (P K).getD 0 0)
            ((N : ℤ) • z + (P K).getD 1 0) := hzA.2.1
        have hs : (N : ℤ) • z + (P K).getD 0 0 ∈ Cl.supp := hzg.2
        have ht : (N : ℤ) • z + (P K).getD 1 0 ∈ Cl.supp := Cl.mem_supp_of_adj_mem_supp hs hadj
        refine ⟨⟨_, hs⟩, ⟨_, ht⟩, rfl, rfl, hadj, hzg, ?_, ?_⟩
        · rw [← hgrad ⟨_, hs⟩ ⟨_, ht⟩]
          exact hnorm
        · rw [← hgrad ⟨_, hs⟩ ⟨_, ht⟩]
          exact hdir
      haveI : Nonempty Cl := ⟨a⟩
      choose! sz tz hsz htz hadjz hgz hnz hdz using hends
      -- membership of the edges in the shell
      have hPmem : ∀ k : ℕ, k < 2 → (P K).getD k 0 ∈ cube (0 : Vertex d) K := by
        intro k hk
        have hlen : k < (P K).length := by
          have := hbrK.2.2.2.2.2.2.1
          omega
        rw [List.getD_eq_getElem _ _ hlen]
        exact hbrK.2.2.2.2.1 _ (List.getElem_mem hlen)
      have hshell : ∀ z ∈ G, ∀ k : ℕ, k < 2 →
          (N : ℤ) • z + (P K).getD k 0 ∈ cube (0 : Vertex d) (2 * r K) \ cube 0 (r K) := by
        intro z hz k hk
        obtain ⟨h1, h2, _⟩ := hFprop u huU z (Finset.mem_filter.mp hz).1
        have hp := hPmem k hk
        have hKr : K ≤ r K := by
          have hc := (hsρ u huU).2
          have : ρ u * r K ≤ r K :=
            mul_le_of_le_one_left hr0.le ((hρ8 u huU).trans (by norm_num))
          exact_mod_cast hc.trans this
        refine ⟨fun i => ?_, fun hin => h2 fun i => ?_⟩
        · have ha := h1 i
          have hb := hp i
          simp only [Pi.zero_apply, sub_zero, Pi.add_apply] at ha hb ⊢
          have := abs_add_le (((N : ℤ) • z) i) ((P K).getD k 0 i)
          omega
        · have ha := hin i
          have hb := hp i
          simp only [Pi.zero_apply, sub_zero, Pi.add_apply] at ha hb ⊢
          have := abs_sub_abs_le_abs_add (((N : ℤ) • z) i) ((P K).getD k 0 i)
          omega
      -- the error of the expansion on these edges
      set mid : Vertex d → Fin d → ℝ := fun z k => (re (sz z).val k + re (tz z).val k) / 2
        with hmid
      set term : Vertex d → ℝ := fun z =>
        ((r K : ℝ) ^ d * (w (tz z) - w (sz z)) - (r K : ℝ) ^ d *
          ∑ i, (Φ i (tz z) - Φ i (sz z)) * profileGrad c Av (mid z) i) ^ 2 with hterm
      have htot : ∑ z ∈ G, term z ≤ twoScaleError Cl Φ w c Av (r K) := by
        set Es : Set (Cl × Cl) := {e : Cl × Cl | (openGraph ω).Adj e.1.val e.2.val ∧
          e.1.val ∈ cube (0 : Vertex d) (2 * r K) \ cube 0 (r K) ∧
          e.2.val ∈ cube (0 : Vertex d) (2 * r K) \ cube 0 (r K)} with hEs
        have hfin : Es.Finite := by
          have hcube : {x : Cl | x.val ∈ cube (0 : Vertex d) (2 * r K)}.Finite := by
            refine Set.Finite.preimage Subtype.val_injective.injOn ?_
            refine Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin d =>
              Set.Icc (-((2 * r K : ℕ) : ℤ)) ((2 * r K : ℕ) : ℤ)) fun _ => Set.finite_Icc _ _) ?_
            intro x hx i _
            have := hx i
            rw [Pi.zero_apply, sub_zero, abs_le] at this
            exact ⟨this.1, this.2⟩
          refine (hcube.prod hcube).subset fun e he => ⟨he.2.1.1, he.2.2.1⟩
        have himg : (G.image fun z => (sz z, tz z)) ⊆ hfin.toFinset := by
          intro e he
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
          rw [hfin.mem_toFinset]
          refine ⟨hadjz z hz, ?_, ?_⟩
          · show (sz z).val ∈ _
            rw [hsz z hz]
            exact hshell z hz 0 (by omega)
          · show (tz z).val ∈ _
            rw [htz z hz]
            exact hshell z hz 1 (by omega)
        have hinj : Set.InjOn (fun z => (sz z, tz z)) G := by
          intro z₁ h₁ z₂ h₂ he
          have h := congrArg (fun e : Cl × Cl => e.1.val) he
          simp only [hsz z₁ h₁, hsz z₂ h₂] at h
          have h' := add_right_cancel h
          exact smul_right_injective (Vertex d) (r := (N : ℤ)) (by exact_mod_cast hN0.ne') h'
        unfold twoScaleError
        rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
        refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg himg
          fun e _ _ => sq_nonneg _)
        rw [Finset.sum_image hinj]
      have hbound52 : twoScaleError Cl Φ w c Av (r K)
          ≤ Cc * (1 + norm2 Av ^ 2) * (r K : ℝ) ^ ((d : ℝ) - 1 / 10) := by
        by_contra hbig
        exact hS ⟨h, a, b, Φ, w, rfl, rfl, hΦh, hw, not_le.mp hbig⟩
      set mK : ℝ := c₀ * κ * c6 / (2 * (K : ℝ) ^ d * (2 * d) ^ d) with hmK
      have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
      have hd0 : (0 : ℝ) < d := by linarith
      have hmK0 : 0 < mK := div_pos (mul_pos (mul_pos hc₀ hκ) hc6) (by positivity)
      -- at least one edge has a small error
      have hsmall : ∃ z ∈ G, term z < (mK / 2) ^ 2 := by
        by_contra hall
        push Not at hall
        have h1 : (G.card : ℝ) * (mK / 2) ^ 2 ≤ ∑ z ∈ G, term z := by
          have := Finset.card_nsmul_le_sum G term _ hall
          rwa [nsmul_eq_mul] at this
        have h2 : (G.card : ℝ) * (mK / 2) ^ 2
            ≤ Cc * (1 + norm2 Av ^ 2) * (r K : ℝ) ^ ((d : ℝ) - 1 / 10) :=
          h1.trans (htot.trans hbound52)
        have h3 : Cc * (1 + norm2 Av ^ 2) ≤ (|Cc| + 1) * 2 * (K : ℝ) ^ 2 := by
          have hK1' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
          have h4 : norm2 Av ^ 2 ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ hA0.le hAK' 2
          have h5 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := one_le_pow₀ hK1'
          have h6 : Cc ≤ |Cc| + 1 := (le_abs_self _).trans (by linarith)
          have h7 := mul_le_mul h6 (show 1 + norm2 Av ^ 2 ≤ 2 * (K : ℝ) ^ 2 by linarith)
            (by positivity) (by positivity)
          linarith
        set E : ℝ := (r K : ℝ) ^ (1 / 10 : ℝ) with hE
        have hE0 : 0 < E := Real.rpow_pos_of_pos hr0 _
        have hsplit : (r K : ℝ) ^ ((d : ℝ) - 1 / 10) * E = (r K : ℝ) ^ d := by
          rw [hE, ← Real.rpow_add hr0, sub_add_cancel, Real.rpow_natCast]
        have h8 : q * (ρ u * r K / (8 * R1)) ^ d / 4 ≤ (G.card : ℝ) := by
          refine le_trans ?_ hGcard
          have := mul_le_mul_of_nonneg_left (hFcard u huU) hq0.le
          linarith
        have h9 : q * (ρ u * r K / (8 * R1)) ^ d / 4 * (mK / 2) ^ 2 * E
            ≤ (|Cc| + 1) * 2 * (K : ℝ) ^ 2 * (r K : ℝ) ^ d := by
          have h10 := (mul_le_mul_of_nonneg_right h8 (sq_nonneg (mK / 2))).trans h2
          have h11 := h10.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hr0.le _))
          have h12 := mul_le_mul_of_nonneg_right h11 hE0.le
          rwa [mul_assoc ((|Cc| + 1) * 2 * (K : ℝ) ^ 2), hsplit] at h12
        -- the scale `E` beats everything else
        have hρu := hρ0 u huU
        have h13 : (ρ u * r K / (8 * R1)) ^ d
            = (r K : ℝ) ^ d * (ρ u / (8 * R1)) ^ d := by
          rw [← mul_pow]
          congr 1
          ring
        have h14 : q * (ρ u / (8 * R1)) ^ d / 4 * (mK / 2) ^ 2 * E
            ≤ (|Cc| + 1) * 2 * (K : ℝ) ^ 2 := by
          rw [h13] at h9
          have hrd : (0 : ℝ) < (r K : ℝ) ^ d := pow_pos hr0 d
          refine le_of_mul_le_mul_right ?_ hrd
          refine le_trans (le_of_eq ?_) h9
          ring
        have h15 : Real.exp (10 * d * C₂ * X K) / 2 ≤ E := by
          have h16 := Real.rpow_le_rpow (by positivity) hr2 (by norm_num : (0 : ℝ) ≤ 1 / 10)
          refine le_trans ?_ h16
          rw [Real.div_rpow (Real.exp_pos _).le (by norm_num), ← Real.exp_mul,
            show B₁ * X K * (1 / 10) = 10 * d * C₂ * X K by rw [hB₁]; ring]
          refine div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) ?_
          exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (1 / 10 : ℝ) ≤ 1)).trans (le_of_eq (Real.rpow_one 2))
        have h17 : (ρ u / (8 * Real.exp (4 * C₂ * X K))) ^ d ≤ (ρ u / (8 * R1)) ^ d := by
          refine pow_le_pow_left₀ (by positivity) ?_ d
          exact div_le_div_of_nonneg_left hρu.le (by positivity) (by linarith)
        have h18 : q * (ρ u / (8 * Real.exp (4 * C₂ * X K))) ^ d / 4 * (mK / 2) ^ 2
              * (Real.exp (10 * d * C₂ * X K) / 2)
            ≤ (|Cc| + 1) * 2 * (K : ℝ) ^ 2 := by
          refine le_trans ?_ h14
          refine mul_le_mul ?_ h15 (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h17 hq0.le) (by norm_num)
        -- collect the exponentials
        have h19 : Real.exp (C₂ * K) ≤ q * (ρ u / (8 * Real.exp (4 * C₂ * X K))) ^ d
              * Real.exp (10 * d * C₂ * X K) * (2 * Vc * (8 / ρ u) ^ d) := by
          have h20 : q * (ρ u / (8 * Real.exp (4 * C₂ * X K))) ^ d
                * Real.exp (10 * d * C₂ * X K) * (2 * Vc * (8 / ρ u) ^ d)
              = Real.exp (-(C₂ * X K)) * Real.exp (10 * d * C₂ * X K)
                / Real.exp (4 * C₂ * X K) ^ d := by
            rw [hq, div_pow, div_pow, mul_pow]
            have hρd : (ρ u) ^ d ≠ 0 := pow_ne_zero _ hρu.ne'
            field_simp
          rw [h20, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_sub, Real.exp_le_exp]
          have h21 : (K : ℝ) ≤ X K := hXK K hK1
          have h22 : (2 : ℝ) ≤ 10 * d - 1 - 4 * d := by linarith
          have h23 := mul_le_mul_of_nonneg_right h22 (show 0 ≤ C₂ * X K by positivity)
          have h24 := mul_le_mul_of_nonneg_left h21 hC₂.le
          have h25 : 0 ≤ C₂ * X K := by positivity
          linarith
        have h26 := hbρ u huU
        have h27 : (4 * (K : ℝ) ^ d * (2 * d) ^ d / (c₀ * κ * c6)) * (mK / 2) = 1 := by
          rw [hmK]
          have : c₀ * κ * c6 ≠ 0 := (mul_pos (mul_pos hc₀ hκ) hc6).ne'
          field_simp
          ring
        have h28 : (16 / ρ u) ^ d = (8 / ρ u) ^ d * 2 ^ d := by
          rw [← mul_pow]
          congr 1
          ring
        have h29 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
        refine absurd h26 (not_lt.mpr (h19.trans ?_))
        set Q := q * (ρ u / (8 * Real.exp (4 * C₂ * X K))) ^ d * Real.exp (10 * d * C₂ * X K)
          with hQ
        set L := 4 * (K : ℝ) ^ d * (2 * d) ^ d / (c₀ * κ * c6) with hL
        have h30 : Q * (mK / 2) ^ 2 ≤ (|Cc| + 1) * 2 * (K : ℝ) ^ 2 * 8 := by
          have : Q * (mK / 2) ^ 2 = 8 * (q * (ρ u / (8 * Real.exp (4 * C₂ * X K))) ^ d / 4
              * (mK / 2) ^ 2 * (Real.exp (10 * d * C₂ * X K) / 2)) := by
            rw [hQ]
            ring
          rw [this]
          linarith
        have h31 : Q ≤ (|Cc| + 1) * 2 * (K : ℝ) ^ 2 * 8 * L ^ 2 := by
          have h32 := mul_le_mul_of_nonneg_right h30 (sq_nonneg L)
          have h33 : Q * (mK / 2) ^ 2 * L ^ 2 = Q := by
            rw [mul_assoc, ← mul_pow, mul_comm (mK / 2), h27, one_pow, mul_one]
          rwa [h33] at h32
        have h34 := mul_le_mul_of_nonneg_right h31
          (show 0 ≤ 2 * Vc * (8 / ρ u) ^ d by positivity)
        refine h34.trans ?_
        rw [h28]
        have h35 : 0 ≤ (|Cc| + 1) * 2 * (K : ℝ) ^ 2 * (32 * Vc * (8 / ρ u) ^ d) * L ^ 2 := by
          positivity
        have h36 := le_mul_of_one_le_right h35 h29
        refine le_trans ?_ (le_trans h36 (le_of_eq (by ring)))
        have h37 : 0 ≤ (|Cc| + 1) * 2 * (K : ℝ) ^ 2 * (Vc * (8 / ρ u) ^ d) * L ^ 2 := by
          positivity
        nlinarith
      obtain ⟨z, hzG, hzs⟩ := hsmall
      obtain ⟨hz1, hz2, hz3⟩ := hFprop u huU z (Finset.mem_filter.mp hzG).1
      set z' : Vertex d := (N : ℤ) • z with hz'
      have hmidcoord : ∀ i, |mid z i - (N : ℝ) * (z i : ℝ)| ≤ K := by
        intro i
        have h0 := hPmem 0 (by omega) i
        have h1 := hPmem 1 (by omega) i
        simp only [Pi.zero_apply, sub_zero] at h0 h1
        have h0' : |(((P K).getD 0 0 i : ℤ) : ℝ)| ≤ K := by exact_mod_cast h0
        have h1' : |(((P K).getD 1 0 i : ℤ) : ℝ)| ≤ K := by exact_mod_cast h1
        rw [abs_le] at h0' h1' ⊢
        have e : mid z i - (N : ℝ) * (z i : ℝ)
            = ((((P K).getD 0 0 i : ℤ) : ℝ) + (((P K).getD 1 0 i : ℤ) : ℝ)) / 2 := by
          simp only [hmid, re, hsz z hzG, htz z hzG, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          push_cast
          ring
        rw [e]
        constructor <;> linarith [h0'.1, h0'.2, h1'.1, h1'.2]
      obtain ⟨hmid0, hmiddir⟩ := hz3 (mid z) hmidcoord
      have hmidle : norm2 (mid z) ≤ d * (2 * r K) := by
        refine l53_norm2_le_card _ _ fun i => ?_
        have hs' := (hshell z hzG 0 (by omega)).1 i
        have ht' := (hshell z hzG 1 (by omega)).1 i
        rw [← hsz z hzG] at hs'
        rw [← htz z hzG] at ht'
        simp only [Pi.zero_apply, sub_zero] at hs' ht'
        have h0' : |(((sz z).val i : ℤ) : ℝ)| ≤ 2 * r K := by exact_mod_cast hs'
        have h1' : |(((tz z).val i : ℤ) : ℝ)| ≤ 2 * r K := by exact_mod_cast ht'
        rw [abs_le] at h0' h1' ⊢
        simp only [hmid, re]
        constructor <;> linarith [h0'.1, h0'.2, h1'.1, h1'.2]
      set vz : Fin d → ℝ := fun i => Φ i (tz z) - Φ i (sz z) with hvz
      obtain ⟨hvz0, hvzdir⟩ := hdz z hzG
      have hvzn : c₀ / (K : ℝ) ^ d / 2 ≤ norm2 vz := hnz z hzG
      have hvzpos : 0 < norm2 vz := lt_of_lt_of_le (by positivity) hvzn
      have hcapz := hcap (mid z) hmid0 hmiddir ((norm2 vz)⁻¹ • vz) hvzdir
      have hsum : ∑ i, vz i * profileGrad c Av (mid z) i
          = norm2 vz * norm2 Av
            * ∑ i, ((norm2 vz)⁻¹ • vz) i * profileGrad c ahat (mid z) i := by
        have hAvsm : Av = norm2 Av • ahat := by
          rw [hahat, smul_inv_smul₀ hA0.ne']
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [hAvsm]
        rw [l53_profileGrad_smul, Pi.smul_apply, smul_eq_mul]
        field_simp
      have hmain : mK ≤ (r K : ℝ) ^ d * |∑ i, vz i * profileGrad c Av (mid z) i| := by
        rw [hsum, abs_mul, abs_of_pos (mul_pos hvzpos hA0)]
        have h1 : c₀ / (K : ℝ) ^ d / 2 * κ * (c6 / (d * (2 * r K)) ^ d)
            ≤ norm2 vz * norm2 Av
              * |∑ i, ((norm2 vz)⁻¹ • vz) i * profileGrad c ahat (mid z) i| := by
          refine mul_le_mul (mul_le_mul hvzn hκA hκ.le hvzpos.le) (le_trans ?_ hcapz)
            (by positivity) (mul_nonneg hvzpos.le hA0.le)
          exact div_le_div_of_nonneg_left hc6.le (pow_pos hmid0 d)
            (pow_le_pow_left₀ hmid0.le hmidle d)
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (pow_nonneg hr0.le d))
        rw [hmK, show (d : ℝ) * (2 * r K) = (2 * d) * r K by ring, mul_pow (2 * (d : ℝ))]
        have hrd : (r K : ℝ) ^ d ≠ 0 := pow_ne_zero _ hr0.ne'
        have hKd : (K : ℝ) ^ d ≠ 0 := pow_ne_zero _ hKpos.ne'
        have h2d : (2 * (d : ℝ)) ^ d ≠ 0 := pow_ne_zero _ (by positivity)
        field_simp
      have herr : |(r K : ℝ) ^ d * (w (tz z) - w (sz z))
          - (r K : ℝ) ^ d * ∑ i, vz i * profileGrad c Av (mid z) i| < mK / 2 :=
        abs_lt_of_sq_lt_sq hzs (by positivity)
      have hbig : mK / 2 ≤ (r K : ℝ) ^ d * |w (tz z) - w (sz z)| := by
        have h1 := abs_sub_abs_le_abs_sub
          ((r K : ℝ) ^ d * ∑ i, vz i * profileGrad c Av (mid z) i)
          ((r K : ℝ) ^ d * (w (tz z) - w (sz z)))
        rw [abs_sub_comm] at herr
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr0.le d)] at h1
        linarith
      have hfinal : (R K)⁻¹ ≤ |w (tz z) - w (sz z)| := by
        have hrd : (r K : ℝ) ^ d ≤ Real.exp (d * B₁ * X K) := by
          refine (pow_le_pow_left₀ hr0.le hrle d).trans (le_of_eq ?_)
          rw [← Real.exp_nat_mul]
          congr 1
          ring
        have h1 : (R K)⁻¹ = (Real.exp (d * B₁ * X K))⁻¹ * (Real.exp (d * B₁ * X K))⁻¹ := by
          rw [← mul_inv, ← Real.exp_add]
          show (Real.exp (B₂ * X K))⁻¹ = _
          congr 2
          rw [hB₂]
          ring
        have h2 : (Real.exp (d * B₁ * X K))⁻¹ ≤ mK / 2 := by
          rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
          have h3 := mul_le_mul_of_nonneg_left hτ (show 0 ≤ mK / 2 by positivity)
          have h4 : mK / 2 * (4 * (2 * (d : ℝ)) ^ d / (c₀ * κ * c6) * (K : ℝ) ^ d) = 1 := by
            rw [hmK]
            have : c₀ * κ * c6 ≠ 0 := (mul_pos (mul_pos hc₀ hκ) hc6).ne'
            have h2d : (2 * (d : ℝ)) ^ d ≠ 0 := pow_ne_zero _ (by positivity)
            have hKd : (K : ℝ) ^ d ≠ 0 := pow_ne_zero _ hKpos.ne'
            field_simp
            ring
          linarith
        rw [h1]
        have h5 := mul_le_mul_of_nonneg_right hrd (abs_nonneg (w (tz z) - w (sz z)))
        have h6 := h2.trans (hbig.trans h5)
        have h7 := mul_le_mul_of_nonneg_left h6
          (inv_nonneg.mpr (Real.exp_pos (d * B₁ * X K)).le)
        rwa [inv_mul_cancel_left₀ (Real.exp_pos _).ne'] at h7
      refine ⟨h, a, b, w, rfl, ?_, hw, hres, z', hgz z hzG, hz1, hz2, sz z, tz z,
        hsz z hzG, htz z hzG, hfinal⟩
      show (Pi.single j 1 : Vertex d) = 0 + Pi.single j 1
      rw [zero_add]
    refine (measure_mono_ae hincl).trans ?_
    rw [hbound]
    dsimp only
    refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) ?_)) ?_)
    · refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hμ4).trans (le_of_eq ?_))
      rw [Finset.sum_const, nsmul_eq_mul]
    · refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hμ5).trans (le_of_eq ?_))
      rw [Finset.sum_const, nsmul_eq_mul]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbt
    (Eventually.of_forall fun _ => zero_le) hle

end IntegerRigidity.CutR
