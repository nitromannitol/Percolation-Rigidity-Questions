/-
The statement `JointDensity` of `RapidDecay.PiecesRare`. The small pairings with bounded jumps lie
in a compact set of positions and jumps of small measure, which is covered by rational boxes. The
large jumps are counted by the whole space minus one cube.
-/
import RapidDecay.PiecesRare

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter LatticeProb.Percolation
open scoped BigOperators Topology Classical

namespace RigidityDecay

variable {d : ℕ} {ω : Configuration d}

/-- The half-open box with rational corners. -/
def rbox (a b : Fin d → ℚ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun j => Set.Ico (a j : ℝ) (b j : ℝ)

/-- The cube `[-M, M)^d`. -/
def cube (d M : ℕ) : Set (Fin d → ℝ) := rbox (fun _ => -(M : ℚ)) (fun _ => (M : ℚ))

/-- The positions between the radii `ρ / 2` and `2`. -/
def shell (d : ℕ) (ρ : ℝ) : Set (Fin d → ℝ) :=
  {z | ρ / 2 ≤ ‖WithLp.toLp 2 z‖ ∧ ‖WithLp.toLp 2 z‖ ≤ 2}

/-- The pairing of the field at the position `z` with the jump `v`. -/
noncomputable def pairing (W : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (z v : Fin d → ℝ) : ℝ :=
  ∑ j, W j (WithLp.toLp 2 z) * v j

/-- The position of the base point of an edge at scale `N`. -/
noncomputable def basePos {C : OpenComponent ω} (N : ℕ) (e : C × C) : Fin d → ℝ :=
  fun j => (e.1.val j : ℝ) / N

/-- Edges in direction `i` with a bounded jump and a small pairing. -/
def smallEdges (C : OpenComponent ω) (Φ : Fin d → C → ℝ)
    (W : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ) (i : Fin d) (M : ℕ) (ε : ℝ) (N : ℕ) :
    Set (C × C) :=
  {e | e ∈ orientedEdges C ∧ e.2.val = e.1.val + Pi.single i 1 ∧ basePos N e ∈ shell d ρ ∧
    coordJump Φ e ≠ 0 ∧ coordJump Φ e ∈ cube d M ∧
    |pairing W (basePos N e) (coordJump Φ e)| ≤ ε}

/-- Edges in direction `i` near the origin with a jump outside the cube. -/
def bigEdges (C : OpenComponent ω) (Φ : Fin d → C → ℝ) (i : Fin d) (M N : ℕ) : Set (C × C) :=
  cellEdges C Φ i (fun _ => -3) (fun _ => 3) Set.univ N \
    cellEdges C Φ i (fun _ => -3) (fun _ => 3) (cube d M) N

/-! ### The shell -/

theorem isCompact_shell (d : ℕ) (ρ : ℝ) : IsCompact (shell d ρ) := by
  have hc : Continuous fun z : Fin d → ℝ => ‖WithLp.toLp 2 z‖ :=
    (PiLp.continuous_toLp 2 _).norm
  refine (isCompact_univ_pi fun _ : Fin d => isCompact_Icc (a := (-2 : ℝ)) (b := 2)
    ).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  · intro z hz j _
    have h : ‖z j‖ ≤ ‖WithLp.toLp 2 z‖ := PiLp.norm_apply_le (WithLp.toLp 2 z) j
    exact Set.mem_Icc.2 (abs_le.1 (h.trans hz.2))

/-! ### The lemmas -/

/-- A box contains finitely many edges. -/
theorem cellEdges_finite (C : OpenComponent ω) (Φ : Fin d → C → ℝ) (i : Fin d)
    (a b : Fin d → ℚ) (S : Set (Fin d → ℝ)) (N : ℕ) : (cellEdges C Φ i a b S N).Finite := by
  refine Set.Finite.of_finite_image (f := fun e : C × C => e.1.val) ?_ ?_
  · refine (Set.Finite.pi fun j : Fin d =>
      Set.finite_Icc ⌊(N : ℝ) * (a j : ℝ)⌋ ⌈(N : ℝ) * (b j : ℝ)⌉).subset ?_
    rintro x ⟨e, he, rfl⟩ j -
    obtain ⟨h1, h2⟩ := he.2.2.1 j
    refine Set.mem_Icc.2 ⟨?_, ?_⟩
    · exact Int.floor_le_iff.2 (lt_of_le_of_lt h1 (lt_add_one _))
    · exact Int.le_ceil_iff.2 (lt_trans (sub_one_lt _) h2)
  · intro e he e' he' h
    have h1 : e.1 = e'.1 := Subtype.ext h
    have h2 : e.2 = e'.2 := Subtype.ext (by rw [he.2.1, he'.2.1, h1])
    exact Prod.ext h1 h2

/-- Small pairings with a nonzero jump have small measure. -/
theorem eventually_measure_pairing_le (W : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (hW : ∀ j, ContinuousOn (W j) {y | y ≠ 0})
    (hnull : ∀ v : Fin d → ℝ, v ≠ 0 →
      volume {y : EuclideanSpace ℝ (Fin d) | y ≠ 0 ∧ (∑ j, W j y * v j) = 0} = 0)
    (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] (ρ : ℝ) (hρ : 0 < ρ) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (volume.prod μ) {p : (Fin d → ℝ) × (Fin d → ℝ) |
        p.1 ∈ shell d ρ ∧ p.2 ≠ 0 ∧ |pairing W p.1 p.2| ≤ ε} ≤ ENNReal.ofReal η := by
  classical
  have hopen : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | y ≠ 0} :=
    isOpen_ne.measurableSet
  set W' : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun j =>
    {y : EuclideanSpace ℝ (Fin d) | y ≠ 0}.piecewise (W j) (fun _ => 0) with hW'
  have hW'm : ∀ j, Measurable (W' j) := fun j =>
    (hW j).measurable_piecewise continuousOn_const hopen
  have hne : ∀ z ∈ shell d ρ, WithLp.toLp 2 z ≠ 0 := by
    intro z hz h
    have h1 := hz.1
    rw [h, norm_zero] at h1
    linarith
  have hagree : ∀ z ∈ shell d ρ, ∀ v : Fin d → ℝ, pairing W' z v = pairing W z v := by
    intro z hz v
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hW']
    rw [Set.piecewise_eq_of_mem _ _ _ (show WithLp.toLp 2 z ∈ {y | y ≠ 0} from hne z hz)]
  have hpm : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) => pairing W' p.1 p.2 := by
    refine Finset.measurable_sum _ fun j _ => ?_
    exact ((hW'm j).comp ((PiLp.continuous_toLp 2 _).measurable.comp measurable_fst)).mul
      ((measurable_pi_apply j).comp measurable_snd)
  have hshell : MeasurableSet (shell d ρ) := (isCompact_shell d ρ).isClosed.measurableSet
  set A : ℕ → Set ((Fin d → ℝ) × (Fin d → ℝ)) := fun n =>
    {p | p.1 ∈ shell d ρ ∧ p.2 ≠ 0 ∧ |pairing W' p.1 p.2| ≤ 1 / ((n : ℝ) + 1)} with hA
  have hAm : ∀ n, MeasurableSet (A n) := by
    intro n
    refine (measurable_fst hshell).inter (MeasurableSet.inter ?_ ?_)
    · exact (measurable_snd (measurableSet_singleton (0 : Fin d → ℝ))).compl
    · exact measurableSet_le (continuous_abs.measurable.comp hpm) measurable_const
  have hanti : Antitone A := by
    intro m n hmn p hp
    refine ⟨hp.1, hp.2.1, hp.2.2.trans ?_⟩
    exact Nat.one_div_le_one_div hmn
  have hfinA : (volume.prod μ) (A 0) ≠ ⊤ := by
    have hsub : A 0 ⊆ shell d ρ ×ˢ Set.univ := fun p hp => ⟨hp.1, trivial⟩
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (isCompact_shell d ρ).measure_lt_top.ne (measure_ne_top _ _)
  have hinter : (volume.prod μ) (⋂ n, A n) = 0 := by
    have hm : MeasurableSet (⋂ n, A n) := MeasurableSet.iInter hAm
    rw [Measure.prod_apply_symm hm]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun v => ?_)
    by_cases hv : v = 0
    · have : ((fun z => (z, v)) ⁻¹' ⋂ n, A n) = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun z hz => ?_
        exact (Set.mem_iInter.1 hz 0).2.1 hv
      simp [this]
    · refine measure_mono_null (t := (WithLp.toLp 2) ⁻¹'
        {y : EuclideanSpace ℝ (Fin d) | y ≠ 0 ∧ (∑ j, W j y * v j) = 0}) (fun z hz => ?_)
        ((PiLp.volume_preserving_toLp (Fin d)).quasiMeasurePreserving.preimage_null (hnull v hv))
      have hz' : ∀ n, (z, v) ∈ A n := Set.mem_iInter.1 hz
      have hsh := (hz' 0).1
      refine ⟨hne z hsh, ?_⟩
      have h0 : |pairing W' z v| ≤ 0 :=
        ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n => (hz' n).2.2
      rw [abs_nonpos_iff, hagree z hsh] at h0
      exact h0
  have hlim := tendsto_measure_iInter_atTop (μ := volume.prod μ)
    (fun n => (hAm n).nullMeasurableSet) hanti ⟨0, hfinA⟩
  rw [hinter] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_le_const (ENNReal.ofReal_pos.2 hη)).exists
  have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hn0] with ε hε
  refine le_trans (measure_mono fun p hp => ?_) hn
  refine ⟨hp.1, hp.2.1, ?_⟩
  rw [hagree p.1 hp.1]
  exact hp.2.2.trans hε.2.le

/-- A finite measure has little mass outside a large cube. -/
theorem eventually_measure_compl_cube_le (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] (η : ℝ)
    (hη : 0 < η) : ∀ᶠ M : ℕ in atTop, (μ (cube d M)ᶜ).toReal ≤ η := by
  have hm : ∀ M : ℕ, MeasurableSet (cube d M) := fun M =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hanti : Antitone fun M : ℕ => (cube d M)ᶜ := by
    intro M M' h
    refine Set.compl_subset_compl.2 fun v hv j hj => ?_
    have h' : (M : ℝ) ≤ M' := by exact_mod_cast h
    have := hv j hj
    simp only [Rat.cast_neg, Rat.cast_natCast, Set.mem_Ico] at this ⊢
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hinter : (⋂ M : ℕ, (cube d M)ᶜ) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun v hv => ?_
    obtain ⟨M, hM⟩ := exists_nat_gt ‖v‖
    refine Set.mem_iInter.1 hv M fun j _ => ?_
    have h := abs_le.1 (show |v j| ≤ ‖v‖ from norm_le_pi_norm v j)
    simp only [Rat.cast_neg, Rat.cast_natCast, Set.mem_Ico]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (fun M => (hm M).compl.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at hlim
  filter_upwards [hlim.eventually_le_const (ENNReal.ofReal_pos.2 hη)] with M hM
  exact ENNReal.toReal_le_of_le_ofReal hη.le hM

/-- The index of the dyadic cell of mesh `2^-n` that contains a point. -/
noncomputable def cellIndex (n : ℕ) (p : (Fin d → ℝ) × (Fin d → ℝ)) :
    (Fin d → ℤ) × (Fin d → ℤ) :=
  (fun j => ⌊(2 : ℝ) ^ n * p.1 j⌋, fun j => ⌊(2 : ℝ) ^ n * p.2 j⌋)

/-- The lower corner of the dyadic box with index `k`. -/
def lowCorner (n : ℕ) (k : Fin d → ℤ) : Fin d → ℚ := fun j => (k j : ℚ) / 2 ^ n

/-- The upper corner of the dyadic box with index `k`. -/
def highCorner (n : ℕ) (k : Fin d → ℤ) : Fin d → ℚ := fun j => ((k j : ℚ) + 1) / 2 ^ n

theorem mem_rbox_dyadic (n : ℕ) (k : Fin d → ℤ) (z : Fin d → ℝ) :
    z ∈ rbox (lowCorner n k) (highCorner n k) ↔ (fun j => ⌊(2 : ℝ) ^ n * z j⌋) = k := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [funext_iff]
  simp only [rbox, Set.mem_univ_pi, lowCorner, highCorner, Set.mem_Ico]
  refine forall_congr' fun j => ?_
  rw [Int.floor_eq_iff]
  push_cast
  rw [div_le_iff₀ h2, lt_div_iff₀ h2, mul_comm (z j)]

theorem floor_two_pow_succ (n : ℕ) (x y : ℝ)
    (h : ⌊(2 : ℝ) ^ (n + 1) * x⌋ = ⌊(2 : ℝ) ^ (n + 1) * y⌋) :
    ⌊(2 : ℝ) ^ n * x⌋ = ⌊(2 : ℝ) ^ n * y⌋ := by
  have key : ∀ t : ℝ, ⌊(2 : ℝ) ^ n * t⌋ = ⌊(2 : ℝ) ^ (n + 1) * t⌋ / ((2 : ℕ) : ℤ) := by
    intro t
    rw [← Int.floor_div_natCast, pow_succ]
    congr 1
    push_cast
    ring
  rw [key, key, h]

/-- A compact set of positions and jumps is covered by rational boxes of nearly its
measure. -/
theorem exists_box_cover (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    (K : Set ((Fin d → ℝ) × (Fin d → ℝ))) (hK : IsCompact K) (η : ℝ) (hη : 0 < η) :
    ∃ s : Finset ((Fin d → ℚ) × (Fin d → ℚ) × (Fin d → ℚ) × (Fin d → ℚ)),
      (∀ q ∈ s, q.1 ≤ q.2.1 ∧ q.2.2.1 ≤ q.2.2.2) ∧
      K ⊆ ⋃ q ∈ s, rbox q.1 q.2.1 ×ˢ rbox q.2.2.1 q.2.2.2 ∧
      ∑ q ∈ s, (∏ j, ((q.2.1 j : ℝ) - (q.1 j : ℝ))) * (μ (rbox q.2.2.1 q.2.2.2)).toReal ≤
        ((volume.prod μ) K).toReal + η := by
  classical
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hfin : ∀ n, (cellIndex n '' K).Finite := by
    intro n
    have hI : (Set.univ.pi fun _ : Fin d =>
        Set.Icc ⌊(2 : ℝ) ^ n * -R⌋ ⌊(2 : ℝ) ^ n * R⌋).Finite :=
      Set.Finite.pi fun _ => Set.finite_Icc _ _
    refine (hI.prod hI).subset ?_
    rintro k ⟨p, hp, rfl⟩
    have hpR : ‖p‖ ≤ R := by simpa using hR hp
    have h1 : ∀ j, |p.1 j| ≤ R := fun j =>
      (norm_le_pi_norm p.1 j).trans ((norm_fst_le p).trans hpR)
    have h2 : ∀ j, |p.2 j| ≤ R := fun j =>
      (norm_le_pi_norm p.2 j).trans ((norm_snd_le p).trans hpR)
    have h20 : (0 : ℝ) ≤ 2 ^ n := by positivity
    refine ⟨fun j _ => Set.mem_Icc.2 ⟨?_, ?_⟩, fun j _ => Set.mem_Icc.2 ⟨?_, ?_⟩⟩
    · exact Int.floor_mono (mul_le_mul_of_nonneg_left (abs_le.1 (h1 j)).1 h20)
    · exact Int.floor_mono (mul_le_mul_of_nonneg_left (abs_le.1 (h1 j)).2 h20)
    · exact Int.floor_mono (mul_le_mul_of_nonneg_left (abs_le.1 (h2 j)).1 h20)
    · exact Int.floor_mono (mul_le_mul_of_nonneg_left (abs_le.1 (h2 j)).2 h20)
  set box : ℕ → (Fin d → ℤ) × (Fin d → ℤ) → Set ((Fin d → ℝ) × (Fin d → ℝ)) := fun n k =>
    rbox (lowCorner n k.1) (highCorner n k.1) ×ˢ rbox (lowCorner n k.2) (highCorner n k.2)
    with hbox
  have hmem : ∀ n k p, p ∈ box n k ↔ cellIndex n p = k := by
    intro n k p
    simp only [hbox, Set.mem_prod, mem_rbox_dyadic, cellIndex, Prod.ext_iff]
  have hrm : ∀ a b : Fin d → ℚ, MeasurableSet (rbox a b) := fun a b =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hbm : ∀ n k, MeasurableSet (box n k) := fun n k => (hrm _ _).prod (hrm _ _)
  set T : ℕ → Finset ((Fin d → ℤ) × (Fin d → ℤ)) := fun n => (hfin n).toFinset with hT
  set U : ℕ → Set ((Fin d → ℝ) × (Fin d → ℝ)) := fun n => ⋃ k ∈ T n, box n k with hU
  have hUmem : ∀ n p, p ∈ U n ↔ ∃ q ∈ K, cellIndex n q = cellIndex n p := by
    intro n p
    simp only [hU, hT, Set.mem_iUnion, Set.Finite.mem_toFinset, hmem, Set.mem_image,
      exists_prop]
    constructor
    · rintro ⟨k, ⟨q, hq, rfl⟩, h⟩
      exact ⟨q, hq, h.symm⟩
    · rintro ⟨q, hq, h⟩
      exact ⟨_, ⟨q, hq, rfl⟩, h.symm⟩
  have hUm : ∀ n, MeasurableSet (U n) := fun n =>
    (T n).measurableSet_biUnion fun k _ => hbm n k
  have hanti : Antitone U := by
    refine antitone_nat_of_succ_le fun n p hp => ?_
    obtain ⟨q, hq, h⟩ := (hUmem (n + 1) p).1 hp
    refine (hUmem n p).2 ⟨q, hq, Prod.ext (funext fun j => ?_) (funext fun j => ?_)⟩
    · exact floor_two_pow_succ n _ _ (congrFun (Prod.ext_iff.1 h).1 j)
    · exact floor_two_pow_succ n _ _ (congrFun (Prod.ext_iff.1 h).2 j)
  have hKU : ∀ n, K ⊆ U n := fun n p hp => (hUmem n p).2 ⟨p, hp, rfl⟩
  have hinter : (⋂ n, U n) = K := by
    refine Set.Subset.antisymm (fun p hp => ?_) (Set.subset_iInter hKU)
    have hq : ∀ n, ∃ q ∈ K, cellIndex n q = cellIndex n p := fun n =>
      (hUmem n p).1 (Set.mem_iInter.1 hp n)
    choose q hqK hq using hq
    have hclose : ∀ (n : ℕ) (x y : ℝ), ⌊(2 : ℝ) ^ n * x⌋ = ⌊(2 : ℝ) ^ n * y⌋ →
        dist x y ≤ (1 / 2 : ℝ) ^ n := by
      intro n x y h
      have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)] at h1
      rw [Real.dist_eq, div_pow, one_pow, le_div_iff₀ (by positivity), mul_comm]
      exact h1.le
    have hdist : ∀ n, dist (q n) p ≤ (1 / 2 : ℝ) ^ n := by
      intro n
      have h0 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
      rw [Prod.dist_eq]
      refine max_le ((dist_pi_le_iff h0).2 fun j => ?_) ((dist_pi_le_iff h0).2 fun j => ?_)
      · exact hclose n _ _ (congrFun (Prod.ext_iff.1 (hq n)).1 j)
      · exact hclose n _ _ (congrFun (Prod.ext_iff.1 (hq n)).2 j)
    have hlim : Tendsto q atTop (𝓝 p) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) hdist
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    exact hK.isClosed.mem_of_tendsto hlim (Eventually.of_forall hqK)
  have hboxfin : ∀ n k, (volume.prod μ) (box n k) ≠ ⊤ := by
    intro n k
    have hb : Bornology.IsBounded (rbox (lowCorner n k.1) (highCorner n k.1)) :=
      Bornology.IsBounded.pi fun _ => Metric.isBounded_Ico _ _
    rw [hbox, Measure.prod_prod]
    exact ENNReal.mul_ne_top hb.measure_lt_top.ne (measure_ne_top _ _)
  have hfinU : (volume.prod μ) (U 0) ≠ ⊤ :=
    ((measure_biUnion_finset_le _ _).trans_lt
      (ENNReal.sum_lt_top.2 fun k _ => (hboxfin 0 k).lt_top)).ne
  have hlim := tendsto_measure_iInter_atTop (μ := volume.prod μ)
    (fun n => (hUm n).nullMeasurableSet) hanti ⟨0, hfinU⟩
  rw [hinter] at hlim
  have hKfin : (volume.prod μ) K ≠ ⊤ := ne_top_of_le_ne_top hfinU (measure_mono (hKU 0))
  obtain ⟨n, hn⟩ := (hlim.eventually_le_const
    (ENNReal.lt_add_right hKfin (ENNReal.ofReal_pos.2 hη).ne')).exists
  have hsum : (volume.prod μ) (U n) = ∑ k ∈ T n, (volume.prod μ) (box n k) := by
    refine measure_biUnion_finset (fun k _ k' _ hkk' => ?_) fun k _ => hbm n k
    refine Set.disjoint_left.2 fun p hp hp' => hkk' ?_
    rw [← (hmem n k p).1 hp, ← (hmem n k' p).1 hp']
  set quad : (Fin d → ℤ) × (Fin d → ℤ) →
      (Fin d → ℚ) × (Fin d → ℚ) × (Fin d → ℚ) × (Fin d → ℚ) := fun k =>
    (lowCorner n k.1, highCorner n k.1, lowCorner n k.2, highCorner n k.2) with hquad
  have hle : ∀ k : Fin d → ℤ, lowCorner n k ≤ highCorner n k := by
    intro k j
    unfold lowCorner highCorner
    gcongr
    linarith
  refine ⟨(T n).image quad, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨hle k.1, hle k.2⟩
  · intro p hp
    obtain ⟨k, hk, hpk⟩ := Set.mem_iUnion₂.1 (hKU n hp)
    exact Set.mem_iUnion₂.2 ⟨quad k, Finset.mem_image_of_mem _ hk, hpk⟩
  · have hterm : ∀ k : (Fin d → ℤ) × (Fin d → ℤ),
        (∏ j, (((quad k).2.1 j : ℝ) - ((quad k).1 j : ℝ))) *
          (μ (rbox (quad k).2.2.1 (quad k).2.2.2)).toReal = ((volume.prod μ) (box n k)).toReal := by
      intro k
      have hv : (volume (rbox (lowCorner n k.1) (highCorner n k.1))).toReal =
          ∏ j, ((highCorner n k.1 j : ℝ) - (lowCorner n k.1 j : ℝ)) :=
        Real.volume_pi_Ico_toReal fun j => Rat.cast_le.2 (hle k.1 j)
      simp only [hquad, hbox]
      rw [Measure.prod_prod, ENNReal.toReal_mul, hv]
    refine (Finset.sum_image_le_of_nonneg fun q hq => ?_).trans ?_
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hq
      rw [hterm]
      exact ENNReal.toReal_nonneg
    · rw [Finset.sum_congr rfl fun k _ => hterm k,
        ← ENNReal.toReal_sum fun k _ => hboxfin n k, ← hsum]
      refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hKfin, ENNReal.ofReal_ne_top⟩) hn).trans ?_
      rw [ENNReal.toReal_add hKfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη.le]

/-- The edges of an annulus with a small pairing are counted by edges at the integer scale
`⌈R⌉`. -/
theorem annulus_ncard_le (C : OpenComponent ω) (Φ : Fin d → C → ℝ)
    (W : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (hW : ∀ j, ContinuousOn (W j) {y | y ≠ 0})
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (M : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
      ({e | e ∈ annulusEdges C ρ R ∧ coordJump Φ e ≠ 0 ∧
        |∑ j, W j (R⁻¹ • latticeEuclideanEmbedding e.1.val) * coordJump Φ e j| ≤ ε}.ncard : ℝ) ≤
      ∑ i, (((smallEdges C Φ W ρ i M (2 * ε) ⌈R⌉₊).ncard : ℝ) +
        ((bigEdges C Φ i M ⌈R⌉₊).ncard : ℝ)) := by
  classical
  set S : Set (EuclideanSpace ℝ (Fin d)) := {y | ρ / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2} with hS
  have hScomp : IsCompact S := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 2).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · intro y hy
      simpa using hy.2
  have hcont : ContinuousOn (fun y j => W j y) S := by
    refine continuousOn_pi.2 fun j => (hW j).mono fun y hy h => ?_
    have h1 := hy.1
    rw [h, norm_zero] at h1
    linarith
  set δ : ℝ := ε / (d * M + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨h, hh0, hh⟩ := Metric.uniformContinuousOn_iff.1
    (hScomp.uniformContinuousOn_of_continuous hcont) δ hδ0
  refine ⟨max (max 1 (3 / ρ)) (2 / h), fun R hR => ?_⟩
  have hR1 : (1 : ℝ) ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hRρ : 3 ≤ ρ * R := by
    have := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
    rwa [div_le_iff₀ hρ, mul_comm] at this
  have hRh : 2 ≤ R * h := by
    have := (le_max_right _ _).trans hR
    rwa [div_le_iff₀ hh0] at this
  have hR0 : 0 < R := by linarith
  set N := ⌈R⌉₊ with hN
  have hNR : R ≤ (N : ℝ) := Nat.le_ceil R
  have hN1 : (N : ℝ) < R + 1 := Nat.ceil_lt_add_one hR0.le
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le hR0 hNR
  set F : Fin d → Set (C × C) := fun i =>
    smallEdges C Φ W ρ i M (2 * ε) N ∪ bigEdges C Φ i M N with hF
  have hbigfin : ∀ i, (bigEdges C Φ i M N).Finite := fun i =>
    (cellEdges_finite _ _ _ _ _ _ _).subset Set.sdiff_subset
  have hsmallfin : ∀ i, (smallEdges C Φ W ρ i M (2 * ε) N).Finite := by
    intro i
    refine (cellEdges_finite C Φ i (fun _ => -3) (fun _ => 3) Set.univ N).subset ?_
    intro e he
    refine ⟨he.1, he.2.1, fun j => ?_, Set.mem_univ _, he.2.2.2.1⟩
    have h1 : ‖basePos N e j‖ ≤ 2 :=
      (PiLp.norm_apply_le (WithLp.toLp 2 (basePos N e)) j).trans he.2.2.1.2
    rw [Real.norm_eq_abs, abs_le] at h1
    simp only [basePos, le_div_iff₀ hN0, div_le_iff₀ hN0] at h1
    simp only [Rat.cast_neg, Rat.cast_ofNat]
    exact ⟨by nlinarith [h1.1], by nlinarith [h1.2]⟩
  have hsub : {e | e ∈ annulusEdges C ρ R ∧ coordJump Φ e ≠ 0 ∧
      |∑ j, W j (R⁻¹ • latticeEuclideanEmbedding e.1.val) * coordJump Φ e j| ≤ ε} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin d)), F i := by
    rintro e ⟨⟨heo, hlow, hup⟩, hne, hpair⟩
    obtain ⟨i, hi⟩ := heo.2
    refine Set.mem_iUnion₂.2 ⟨i, Finset.mem_univ _, ?_⟩
    set x : EuclideanSpace ℝ (Fin d) := latticeEuclideanEmbedding e.1.val with hx
    have hlow' : ρ * R ≤ ‖x‖ := hlow
    have hup' : ‖x‖ < R := hup
    have hbase : WithLp.toLp 2 (basePos N e) = (N : ℝ)⁻¹ • x := by
      ext j
      simp [basePos, hx, latticeEuclideanEmbedding, div_eq_inv_mul]
    have hcoord : ∀ j, |(e.1.val j : ℝ)| ≤ R := by
      intro j
      have h1 : ‖x j‖ ≤ ‖x‖ := PiLp.norm_apply_le x j
      have h2 : x j = (e.1.val j : ℝ) := rfl
      rw [h2, Real.norm_eq_abs] at h1
      exact h1.trans hup'.le
    have hnorm : ∀ c : ℝ, 0 < c → ‖c⁻¹ • x‖ = ‖x‖ / c := by
      intro c hc
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hc.le, inv_mul_eq_div]
    have hyS : R⁻¹ • x ∈ S := by
      refine ⟨?_, ?_⟩
      · rw [hnorm R hR0, le_div_iff₀ hR0]
        nlinarith
      · rw [hnorm R hR0, div_le_iff₀ hR0]
        linarith
    have hy'S : (N : ℝ)⁻¹ • x ∈ S := by
      refine ⟨?_, ?_⟩
      · rw [hnorm _ hN0, le_div_iff₀ hN0]
        have h1 : ρ * (N : ℝ) ≤ ρ * R + ρ := by
          nlinarith [mul_le_mul_of_nonneg_left hN1.le hρ.le]
        nlinarith
      · rw [hnorm _ hN0, div_le_iff₀ hN0]
        linarith
    by_cases hcube : coordJump Φ e ∈ cube d M
    · refine Or.inl ⟨heo, hi, ?_, hne, hcube, ?_⟩
      · show ρ / 2 ≤ ‖WithLp.toLp 2 (basePos N e)‖ ∧ ‖WithLp.toLp 2 (basePos N e)‖ ≤ 2
        rw [hbase]
        exact hy'S
      have hdist : dist (R⁻¹ • x) ((N : ℝ)⁻¹ • x) < h := by
        rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_of_nonneg
          (sub_nonneg.2 (inv_anti₀ hR0 hNR))]
        have h1 : (R⁻¹ - (N : ℝ)⁻¹) * ‖x‖ ≤ (R⁻¹ - (N : ℝ)⁻¹) * R :=
          mul_le_mul_of_nonneg_left hup'.le (sub_nonneg.2 (inv_anti₀ hR0 hNR))
        have h2 : (R⁻¹ - (N : ℝ)⁻¹) * R = ((N : ℝ) - R) / N := by
          field_simp
        have h3 : ((N : ℝ) - R) / N < h := by
          rw [div_lt_iff₀ hN0]
          have h4 : h * R ≤ h * N := mul_le_mul_of_nonneg_left hNR hh0.le
          nlinarith
        linarith
      have hW' := hh _ hyS _ hy'S hdist
      have hWj : ∀ j, |W j ((N : ℝ)⁻¹ • x) - W j (R⁻¹ • x)| ≤ δ := by
        intro j
        rw [abs_sub_comm, ← Real.dist_eq]
        exact (dist_le_pi_dist (fun j => W j (R⁻¹ • x)) (fun j => W j ((N : ℝ)⁻¹ • x)) j).trans
          hW'.le
      have hv : ∀ j, |coordJump Φ e j| ≤ M := by
        intro j
        have h1 := hcube j (Set.mem_univ j)
        simp only [Rat.cast_neg, Rat.cast_natCast, Set.mem_Ico] at h1
        exact abs_le.2 ⟨h1.1, h1.2.le⟩
      have hdiff : |∑ j, W j ((N : ℝ)⁻¹ • x) * coordJump Φ e j -
          ∑ j, W j (R⁻¹ • x) * coordJump Φ e j| ≤ ε := by
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have h1 : ∀ j : Fin d, |W j ((N : ℝ)⁻¹ • x) * coordJump Φ e j -
            W j (R⁻¹ • x) * coordJump Φ e j| ≤ δ * M := by
          intro j
          rw [← sub_mul, abs_mul]
          exact mul_le_mul (hWj j) (hv j) (abs_nonneg _) hδ0.le
        refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hδ]
        rw [show (d : ℝ) * (ε / (d * M + 1) * M) = (d * M) * ε / (d * M + 1) by ring,
          div_le_iff₀ (by positivity)]
        nlinarith
      show |pairing W (basePos N e) (coordJump Φ e)| ≤ 2 * ε
      rw [pairing, hbase]
      have h1 := abs_sub_abs_le_abs_sub (∑ j, W j ((N : ℝ)⁻¹ • x) * coordJump Φ e j)
        (∑ j, W j (R⁻¹ • x) * coordJump Φ e j)
      linarith
    · have hin : ∀ j, (N : ℝ) * (((-3 : ℚ)) : ℝ) ≤ (e.1.val j : ℝ) ∧
          (e.1.val j : ℝ) < (N : ℝ) * (((3 : ℚ)) : ℝ) := by
        intro j
        have h1 := abs_le.1 (hcoord j)
        simp only [Rat.cast_neg, Rat.cast_ofNat]
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      refine Or.inr ⟨⟨heo, hi, hin, Set.mem_univ _, hne⟩, fun h => hcube h.2.2.2.1⟩
  have hFfin : ∀ i, (F i).Finite := fun i => (hsmallfin i).union (hbigfin i)
  have hcount := le_trans (Set.ncard_le_ncard hsub
    ((Finset.univ : Finset (Fin d)).finite_toSet.biUnion fun i _ => hFfin i))
    ((Finset.univ : Finset (Fin d)).set_ncard_biUnion_le F)
  have hcount' := le_trans hcount
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Set.ncard_union_le (smallEdges C Φ W ρ i M (2 * ε) N) (bigEdges C Φ i M N))
  exact_mod_cast hcount'

/-! ### The statement -/

theorem JointDensity_holds (d : ℕ) (_hd : 3 ≤ d) : JointDensity d := by
  intro ω C Φ μ hfin h0 hden W hW hnull ρ hρ hρ1 η hη
  have : ∀ i, IsFiniteMeasure (μ i) := hfin
  set η' : ℝ := η / (5 * d * 2 ^ d + 1) with hη'
  have hη'0 : 0 < η' := by positivity
  have h6 : (0 : ℝ) < 6 ^ d := by positivity
  obtain ⟨M, hM⟩ := (eventually_all.2 fun i =>
    eventually_measure_compl_cube_le (μ i) (η' / 6 ^ d) (div_pos hη'0 h6)).exists
  obtain ⟨ε', hε', hε'0⟩ := ((eventually_all.2 fun i =>
    eventually_measure_pairing_le W hW hnull (μ i) ρ hρ η' hη'0).and
      self_mem_nhdsWithin).exists
  set ε : ℝ := ε' / 2 with hε
  have hε0 : 0 < ε := by positivity
  have h2ε : 2 * ε = ε' := by rw [hε]; ring
  obtain ⟨R₁, hR₁⟩ := annulus_ncard_le C Φ W hW ρ hρ hρ1 M ε hε0
  -- edges with a small pairing
  have hsmall : ∀ i, ∀ᶠ N : ℕ in atTop,
      ((smallEdges C Φ W ρ i M ε' N).ncard : ℝ) ≤ 3 * η' * (N : ℝ) ^ d := by
    intro i
    set K : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
      (shell d ρ ×ˢ Set.univ.pi fun _ : Fin d => Set.Icc (-(M : ℝ)) M) ∩
        {p | |pairing W p.1 p.2| ≤ ε'} with hKdef
    have hbox : IsCompact (shell d ρ ×ˢ Set.univ.pi fun _ : Fin d => Set.Icc (-(M : ℝ)) M) :=
      (isCompact_shell d ρ).prod (isCompact_univ_pi fun _ => isCompact_Icc)
    have hcont : ContinuousOn (fun p : (Fin d → ℝ) × (Fin d → ℝ) => |pairing W p.1 p.2|)
        (shell d ρ ×ˢ Set.univ.pi fun _ : Fin d => Set.Icc (-(M : ℝ)) M) := by
      refine ContinuousOn.abs (continuousOn_finsetSum _ fun j _ => ContinuousOn.mul ?_
        ((continuous_apply j).comp continuous_snd).continuousOn)
      refine (hW j).comp ((PiLp.continuous_toLp 2 _).comp continuous_fst).continuousOn ?_
      intro p hp h
      have h1 := hp.1.1
      have h2 : WithLp.toLp 2 p.1 = 0 := h
      rw [h2, norm_zero] at h1
      linarith
    have hK : IsCompact K := by
      refine hbox.of_isClosed_subset ?_ Set.inter_subset_left
      exact hcont.preimage_isClosed_of_isClosed hbox.isClosed (isClosed_Iic (a := ε'))
    have hνK : ((volume.prod (μ i)) K).toReal ≤ η' := by
      refine ENNReal.toReal_le_of_le_ofReal hη'0.le ?_
      have hsub : K ⊆ {p : (Fin d → ℝ) × (Fin d → ℝ) |
            p.1 ∈ shell d ρ ∧ p.2 ≠ 0 ∧ |pairing W p.1 p.2| ≤ ε'} ∪
          Set.univ ×ˢ {0} := by
        intro p hp
        by_cases h : p.2 = 0
        · exact Or.inr ⟨trivial, h⟩
        · exact Or.inl ⟨hp.1.1, h, hp.2⟩
      have hz : (volume.prod (μ i)) ((Set.univ : Set (Fin d → ℝ)) ×ˢ {(0 : Fin d → ℝ)}) = 0 := by
        rw [Measure.prod_prod, h0 i, mul_zero]
      refine le_trans (measure_mono hsub) (le_trans (measure_union_le _ _) ?_)
      rw [hz, add_zero]
      exact hε' i
    obtain ⟨s, hs, hcov, hsum⟩ := exists_box_cover (μ i) K hK η' hη'0
    set τ : ℝ := η' / (s.card + 1) with hτ
    have hτ0 : 0 < τ := by positivity
    have hcells : ∀ q ∈ s, ∀ᶠ N : ℕ in atTop,
        ((cellEdges C Φ i q.1 q.2.1 (rbox q.2.2.1 q.2.2.2) N).ncard : ℝ) / (N : ℝ) ^ d ≤
          (∏ j, ((q.2.1 j : ℝ) - (q.1 j : ℝ))) * (μ i (rbox q.2.2.1 q.2.2.2)).toReal + τ := by
      intro q hq
      have h := hden i q.1 q.2.1 (hs q hq).1 (rbox q.2.2.1 q.2.2.2)
        (Set.mem_insert_of_mem _ ⟨_, _, rfl⟩)
      exact h.eventually_le_const (lt_add_of_pos_right _ hτ0)
    filter_upwards [(s.eventually_all).2 hcells, eventually_gt_atTop 0] with N hN hN0
    have hNd : (0 : ℝ) < (N : ℝ) ^ d := by positivity
    have hsub : smallEdges C Φ W ρ i M ε' N ⊆
        ⋃ q ∈ s, cellEdges C Φ i q.1 q.2.1 (rbox q.2.2.1 q.2.2.2) N := by
      intro e he
      obtain ⟨he1, he2, hsh, hne, hcube, hpair⟩ := he
      have hp : (basePos N e, coordJump Φ e) ∈ K := by
        refine ⟨⟨hsh, fun j _ => ?_⟩, hpair⟩
        have h := hcube j (Set.mem_univ j)
        simp only [Rat.cast_neg, Rat.cast_natCast] at h
        exact ⟨h.1, h.2.le⟩
      obtain ⟨q, hq, hmem⟩ := Set.mem_iUnion₂.1 (hcov hp)
      refine Set.mem_iUnion₂.2 ⟨q, hq, he1, he2, fun j => ?_, hmem.2, hne⟩
      have h := hmem.1 j (Set.mem_univ j)
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
      simp only [basePos, Set.mem_Ico, le_div_iff₀ hNr, div_lt_iff₀ hNr] at h
      exact ⟨by rw [mul_comm]; exact h.1, by rw [mul_comm]; exact h.2⟩
    have hfinU : (⋃ q ∈ s, cellEdges C Φ i q.1 q.2.1 (rbox q.2.2.1 q.2.2.2) N).Finite :=
      s.finite_toSet.biUnion fun q _ => cellEdges_finite C Φ i _ _ _ N
    have hcount : (smallEdges C Φ W ρ i M ε' N).ncard ≤
        ∑ q ∈ s, (cellEdges C Φ i q.1 q.2.1 (rbox q.2.2.1 q.2.2.2) N).ncard :=
      le_trans (Set.ncard_le_ncard hsub hfinU) (s.set_ncard_biUnion_le _)
    have hτs : (s.card : ℝ) * τ ≤ η' := by
      rw [hτ, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    calc ((smallEdges C Φ W ρ i M ε' N).ncard : ℝ)
        ≤ ∑ q ∈ s, ((cellEdges C Φ i q.1 q.2.1 (rbox q.2.2.1 q.2.2.2) N).ncard : ℝ) := by
          exact_mod_cast hcount
      _ ≤ ∑ q ∈ s, ((∏ j, ((q.2.1 j : ℝ) - (q.1 j : ℝ))) *
            (μ i (rbox q.2.2.1 q.2.2.2)).toReal + τ) * (N : ℝ) ^ d :=
          Finset.sum_le_sum fun q hq => (div_le_iff₀ hNd).1 (hN q hq)
      _ = (∑ q ∈ s, (∏ j, ((q.2.1 j : ℝ) - (q.1 j : ℝ))) *
            (μ i (rbox q.2.2.1 q.2.2.2)).toReal + s.card * τ) * (N : ℝ) ^ d := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * η' * (N : ℝ) ^ d := by
          refine mul_le_mul_of_nonneg_right ?_ hNd.le
          linarith
  -- edges with a large jump
  have hbig : ∀ i, ∀ᶠ N : ℕ in atTop,
      ((bigEdges C Φ i M N).ncard : ℝ) ≤ 2 * η' * (N : ℝ) ^ d := by
    intro i
    have h3 : (fun _ : Fin d => (-3 : ℚ)) ≤ fun _ => 3 := fun _ => by norm_num
    have hA := hden i _ _ h3 Set.univ (Set.mem_insert _ _)
    have hB := hden i _ _ h3 (cube d M) (Set.mem_insert_of_mem _ ⟨_, _, rfl⟩)
    have hprod : (∏ _j : Fin d, (((3 : ℚ) : ℝ) - (((-3) : ℚ) : ℝ))) = 6 ^ d := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    rw [hprod] at hA hB
    have hmeas : MeasurableSet (cube d M) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ico
    have hlim : 6 ^ d * (μ i Set.univ).toReal - 6 ^ d * (μ i (cube d M)).toReal ≤ η' := by
      have h : (μ i (cube d M)ᶜ).toReal = (μ i Set.univ).toReal - (μ i (cube d M)).toReal := by
        rw [measure_compl hmeas (measure_ne_top _ _),
          ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ _)) (measure_ne_top _ _)]
      rw [← mul_sub, ← h, mul_comm]
      exact (le_div_iff₀ h6).1 (hM i)
    filter_upwards [(hA.sub hB).eventually_le_const
      (show _ < 2 * η' by linarith), eventually_gt_atTop 0] with N hN hN0
    have hNd : (0 : ℝ) < (N : ℝ) ^ d := by positivity
    have hsub : cellEdges C Φ i (fun _ => -3) (fun _ => 3) (cube d M) N ⊆
        cellEdges C Φ i (fun _ => -3) (fun _ => 3) Set.univ N :=
      fun e he => ⟨he.1, he.2.1, he.2.2.1, Set.mem_univ _, he.2.2.2.2⟩
    have hfin := cellEdges_finite C Φ i (fun _ => -3) (fun _ => 3) (cube d M) N
    rw [← sub_div, div_le_iff₀ hNd] at hN
    rw [bigEdges, Set.ncard_sdiff hsub hfin,
      Nat.cast_sub (Set.ncard_le_ncard hsub (cellEdges_finite _ _ _ _ _ _ _))]
    exact hN
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (eventually_all.2 fun i => (hsmall i).and (hbig i))
  refine ⟨ε, hε0, max (max R₁ 1) N₀, fun R hR => ?_⟩
  have hR1 : (1 : ℝ) ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
  have hNR : N₀ ≤ ⌈R⌉₊ := by
    exact_mod_cast ((le_max_right _ _).trans hR).trans (Nat.le_ceil R)
  have hN2 : (⌈R⌉₊ : ℝ) ≤ 2 * R := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ R by linarith)
    linarith
  have hmain := hR₁ R ((le_max_left _ _).trans ((le_max_left _ _).trans hR))
  rw [h2ε] at hmain
  refine hmain.trans ?_
  have hterm : ∀ i : Fin d, (((smallEdges C Φ W ρ i M ε' ⌈R⌉₊).ncard : ℝ) +
      ((bigEdges C Φ i M ⌈R⌉₊).ncard : ℝ)) ≤ 5 * η' * (2 * R) ^ d := by
    intro i
    obtain ⟨h1, h2⟩ := hN₀ _ hNR i
    have hp : (⌈R⌉₊ : ℝ) ^ d ≤ (2 * R) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hN2 _
    nlinarith [mul_le_mul_of_nonneg_left hp hη'0.le]
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
  have hkey : (5 * d * 2 ^ d : ℝ) * η' ≤ η := by
    rw [hη', mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  calc (d : ℝ) * (5 * η' * (2 ^ d * R ^ d)) = (5 * d * 2 ^ d * η') * R ^ d := by ring
    _ ≤ η * R ^ d := mul_le_mul_of_nonneg_right hkey (by positivity)

end RigidityDecay

#print axioms RigidityDecay.JointDensity_holds
