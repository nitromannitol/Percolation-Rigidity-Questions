import RigidityZeroSets.PeierlsDefs
/-
A piece of the answer to the planar case of Problem 1.7 of Bou-Rabee, Cooperman and Dario:
in dimension two the printed statement is false.

Step 1. A tile is bad with small probability, tiles far apart are bad independently, so a given
contour with many bad tiles is improbable. There are only exponentially many contours, and the
Borel-Cantelli lemma finishes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical Topology
open MeasureTheory ProbabilityTheory Filter

namespace RigidityZeroSets

open LatticeProb.Percolation Rigidity.External Rigidity.Percolation

/-! ## Independence of far tiles -/

private lemma cubeAt_finite (x : Vertex 2) (r : ℕ) : (cubeAt x r).Finite := by
  refine (Set.finite_Icc (fun k => x k - r) (fun k => x k + r)).subset fun y hy => ?_
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := (abs_le.mp (hy k)).1
    show x k - r ≤ y k
    omega
  · have := (abs_le.mp (hy k)).2
    show y k ≤ x k + r
    omega

private lemma tileBonds_finite (K : ℕ) (i : Vertex 2) : (tileBonds K i).Finite := by
  have h : (tileBonds K i) ⊆ Subtype.val ⁻¹'
      (↑(cubeAt_finite (tileCentre K i) (10 * K)).toFinset.sym2 : Set (Sym2 (Vertex 2))) := by
    intro b hb
    rw [Set.mem_preimage, Finset.mem_coe, Finset.mem_sym2_iff]
    intro a ha
    rw [Set.Finite.mem_toFinset]
    exact hb a ha
  exact (Set.Finite.preimage Subtype.val_injective.injOn (Finset.finite_toSet _)).subset h

/-- The open edges inside a part of the square `B_i` depend only on the bonds of `B_i`. -/
private lemma openIn_congr {ω ω' : Configuration 2} {K : ℕ} {i : Vertex 2} {B : Set (Vertex 2)}
    (hB : B ⊆ cubeAt (tileCentre K i) (10 * K)) (h : ∀ b ∈ tileBonds K i, ω b = ω' b) :
    openIn ω B = openIn ω' B := by
  ext y z
  have key : ∀ (hnn : (nearestNeighborGraph 2).Adj y z), y ∈ B → z ∈ B →
      ω (bondOfAdjacent hnn) = ω' (bondOfAdjacent hnn) := by
    intro hnn hy hz
    refine h _ fun a ha => ?_
    have ha' : a ∈ s(y, z) := ha
    rcases Sym2.mem_iff.mp ha' with rfl | rfl
    · exact hB hy
    · exact hB hz
  constructor
  · rintro ⟨⟨hnn, ho⟩, hy, hz⟩
    exact ⟨⟨hnn, (key hnn hy hz).symm.trans ho⟩, hy, hz⟩
  · rintro ⟨⟨hnn, ho⟩, hy, hz⟩
    exact ⟨⟨hnn, (key hnn hy hz).trans ho⟩, hy, hz⟩

private lemma abs_sub_le_one_of_grid {i j : Vertex 2} (h : grid.Adj i j) (k : Fin 2) :
    |j k - i k| ≤ 1 := by
  obtain ⟨⟨m, hm | hm⟩, -⟩ := h
  · rw [hm, Pi.add_apply, add_sub_cancel_left]
    unfold LatticeProb.unit
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  · rw [hm, Pi.add_apply, abs_sub_comm, add_sub_cancel_left]
    unfold LatticeProb.unit
    rw [Pi.single_apply]
    split_ifs <;> norm_num

private lemma centralSquare_subset {K : ℕ} {i j : Vertex 2} (h : grid.Adj i j) :
    cubeAt (tileCentre K j) (K / 4) ⊆ cubeAt (tileCentre K i) (10 * K) := by
  intro y hy k
  have h1 := hy k
  have h2 : |tileCentre K j k - tileCentre K i k| ≤ K := by
    have e : tileCentre K j k - tileCentre K i k = (K : ℤ) * (j k - i k) := by
      simp only [tileCentre]
      ring
    rw [e, abs_mul, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_left (abs_sub_le_one_of_grid h k) (Int.natCast_nonneg K)).trans
      (mul_one _).le
  have h3 := abs_sub_le (y k) (tileCentre K j k) (tileCentre K i k)
  push_cast
  omega

private lemma goodTile_congr {ω ω' : Configuration 2} {K : ℕ} {i : Vertex 2}
    (h : ∀ b ∈ tileBonds K i, ω b = ω' b) : GoodTile ω K i ↔ GoodTile ω' K i := by
  have h1 : ∀ j, grid.Adj i j → (CentreCrossed ω K j ↔ CentreCrossed ω' K j) := by
    intro j hj
    unfold CentreCrossed
    rw [openIn_congr (centralSquare_subset hj) h]
  have h2 : LocallyJoined ω K i ↔ LocallyJoined ω' K i := by
    unfold LocallyJoined
    rw [openIn_congr (Set.Subset.refl _) h]
  unfold GoodTile
  rw [h2]
  exact and_congr_left' (forall₂_congr h1)

/-- **B3b.** -/
theorem goodTileLocal_holds : GoodTileLocal := by
  intro K i
  have := (tileBonds_finite K i).fintype
  set r : Configuration 2 → (tileBonds K i → Bool) := fun ω b => ω b.val with hr
  have hmeas : @Measurable _ _ (bondSigma (tileBonds K i)) _ r := by
    refine @measurable_pi_lambda _ _ _ (bondSigma (tileBonds K i)) _ _ fun b => ?_
    refine Measurable.of_comap_le ?_
    exact le_iSup₂ (f := fun (e : Bond 2) (_ : e ∈ tileBonds K i) =>
      MeasurableSpace.comap (fun ω : Configuration 2 => ω e) inferInstance) b.val b.property
  have hsat : {ω : Configuration 2 | GoodTile ω K i} = r ⁻¹' (r '' {ω | GoodTile ω K i}) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
    rintro ω ⟨ω', hω', he⟩
    exact (goodTile_congr fun b hb => congrFun he ⟨b, hb⟩).mp hω'
  rw [hsat]
  exact hmeas (Set.toFinite _).measurableSet

private lemma bondSigma_mono {E F : Set (Bond 2)} (h : E ⊆ F) : bondSigma E ≤ bondSigma F :=
  iSup₂_le fun e he => le_iSup₂ (f := fun (e : Bond 2) (_ : e ∈ F) =>
    MeasurableSpace.comap (fun ω : Configuration 2 => ω e) inferInstance) e (h he)

/-- The squares of two tiles more than 20 apart have no bond in common. -/
private lemma disjoint_tileBonds {K : ℕ} (hK : 0 < K) {i i' : Vertex 2} (h : 20 < linf i i') :
    Disjoint (tileBonds K i) (tileBonds K i') := by
  rw [Set.disjoint_left]
  intro b hb hb'
  have hv : b.val.out.1 ∈ b.val := Sym2.out_fst_mem _
  have h1 := hb _ hv
  have h2 := hb' _ hv
  have key : ∀ k : Fin 2, ¬ (20 < |i k - i' k|) := by
    intro k hk
    have e : tileCentre K i k - tileCentre K i' k = (K : ℤ) * (i k - i' k) := by
      simp only [tileCentre]
      ring
    have h3 := abs_sub_le (tileCentre K i k) (b.val.out.1 k) (tileCentre K i' k)
    rw [e, abs_mul, Nat.abs_cast, abs_sub_comm (tileCentre K i k)] at h3
    have h4 := h1 k
    have h5 := h2 k
    have h6 : (K : ℤ) * 21 ≤ K * |i k - i' k| :=
      mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg K)
    push_cast at h4 h5
    omega
  rcases lt_max_iff.mp h with h | h
  · exact key 0 h
  · exact key 1 h

/-- **B3c.** -/
theorem badTilesProduct_holds : BadTilesProduct := by
  intro hloc p K hK T
  induction T using Finset.induction_on with
  | empty => intro _; simp
  | @insert a T ha ih =>
    intro hsep
    have hT := ih fun i hi i' hi' =>
      hsep i (Finset.mem_insert_of_mem hi) i' (Finset.mem_insert_of_mem hi')
    have hbad : ∀ i, MeasurableSet[bondSigma (tileBonds K i)]
        {ω : Configuration 2 | ¬ GoodTile ω K i} := fun i =>
      MeasurableSet.compl (hloc K i)
    have hdisj : Disjoint (tileBonds K a) (⋃ i ∈ T, tileBonds K i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact disjoint_tileBonds hK (hsep a (Finset.mem_insert_self _ _) i
        (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi)))
    have hrest : MeasurableSet[bondSigma (⋃ i ∈ T, tileBonds K i)]
        (⋂ i ∈ T, {ω : Configuration 2 | ¬ GoodTile ω K i}) := by
      refine Finset.measurableSet_biInter T fun i hi => ?_
      exact bondSigma_mono (Set.subset_biUnion_of_mem (u := tileBonds K) hi) _ (hbad i)
    rw [Finset.set_biInter_insert, Finset.prod_insert ha, ← hT]
    exact (Indep_iff _ _ _).mp (indep_bondSigma p hdisj) _ _ (hbad a) hrest

/-! ## The probability of a bad tile -/

/-- **B3a.** -/
theorem badTileSmall_holds : BadTileSmall := by
  intro hwc hg p hp1 hp2 ε hε K₀
  obtain ⟨c, C, s, hc, -, hs, hbound⟩ := hwc p hp1 hp2
  obtain ⟨K₁, hgood⟩ := hg
  have hlin : Tendsto (fun n : ℕ => ((500 * (4 * n) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => show n ≤ 500 * (4 * n) by omega) tendsto_id)
  have hlim : Tendsto (fun n : ℕ => C * Real.exp (-(c * ((500 * (4 * n) : ℕ) : ℝ) ^ s)))
      atTop (𝓝 (C * 0)) := by
    refine Tendsto.const_mul C (Real.tendsto_exp_atBot.comp ?_)
    exact tendsto_neg_atTop_atBot.comp (((tendsto_rpow_atTop hs).comp hlin).const_mul_atTop hc)
  rw [mul_zero] at hlim
  obtain ⟨n, hn, hsmall⟩ := ((eventually_ge_atTop (max (max K₀ K₁) 1)).and
    (hlim.eventually_le_const hε)).exists
  refine ⟨4 * n, by omega, by omega, dvd_mul_right 4 n, fun i => ?_⟩
  have hsub : {ω : Configuration 2 | ¬ GoodTile ω (4 * n) i}
      ⊆ {ω | ¬ IsWellConnected ω (tileCentre (4 * n) i) (500 * (4 * n))} :=
    fun ω hω hw => hω (hgood (4 * n) (by omega) (dvd_mul_right 4 n) ω i hw)
  exact (measure_mono hsub).trans
    ((hbound (tileCentre (4 * n) i) (500 * (4 * n))).trans (ENNReal.ofReal_le_ofReal hsmall))

/-! ## One contour -/

/-- **B3f.** -/
theorem oneContourBound_holds : OneContourBound := by
  intro hloc hprod hres hmany p K hK r hr0 hr1 hq Γ hΓ
  obtain ⟨𝒯, h𝒯⟩ : ∃ 𝒯 : Finset (Finset (Vertex 2)), ∀ T' : Finset (Vertex 2),
      T' ∈ 𝒯 ↔ T' ∈ (tilesOf Γ).powerset ∧ Γ.card ≤ 5000 * T'.card ∧
        ∀ i ∈ T', ∀ i' ∈ T', i ≠ i' → 20 < linf i i' :=
    ⟨(tilesOf Γ).powerset.filter fun T' => Γ.card ≤ 5000 * T'.card ∧
      ∀ i ∈ T', ∀ i' ∈ T', i ≠ i' → 20 < linf i i', fun _ => Finset.mem_filter⟩
  have hsub : {ω : Configuration 2 |
        2 * (Γ.filter fun g => ∀ i ∈ g, GoodTile ω K i).card < Γ.card}
      ⊆ ⋃ T' ∈ 𝒯, ⋂ i ∈ T', {ω | ¬ GoodTile ω K i} := by
    intro ω hω
    rw [Set.mem_setOf_eq] at hω
    have h := (hmany Γ (fun i => GoodTile ω K i) hΓ (by convert hω)).2
    obtain ⟨T', hT', hcard, hsep⟩ := hres ((tilesOf Γ).filter fun i => ¬ GoodTile ω K i)
    have h' : Γ.card ≤ 8 * ((tilesOf Γ).filter fun i => ¬ GoodTile ω K i).card := by
      convert h
    rw [Set.mem_iUnion₂]
    refine ⟨T', ?_, ?_⟩
    · rw [h𝒯, Finset.mem_powerset]
      exact ⟨hT'.trans (Finset.filter_subset _ _), by omega, hsep⟩
    · rw [Set.mem_iInter₂]
      intro i hi
      exact (Finset.mem_filter.mp (hT' hi)).2
  have hterm : ∀ T' ∈ 𝒯, latticeBondLaw 2 p (⋂ i ∈ T', {ω | ¬ GoodTile ω K i})
      ≤ ENNReal.ofReal (r ^ Γ.card) := by
    intro T' hT'
    rw [h𝒯] at hT'
    rw [hprod hloc p K hK T' hT'.2.2]
    refine (Finset.prod_le_prod' fun i _ => hq i).trans ?_
    rw [Finset.prod_const, ← ENNReal.ofReal_pow (pow_nonneg hr0 _), ← pow_mul]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hr0 hr1 hT'.2.1)
  have hnum : 𝒯.card ≤ 4 ^ Γ.card := by
    have h1 : (tilesOf Γ).card ≤ 2 * Γ.card := by
      refine Finset.card_biUnion_le.trans ?_
      rw [mul_comm, ← smul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun g _ => ?_
      induction g using Sym2.inductionOn with
      | hf a b =>
        rw [Sym2.toFinset_mk_eq]
        exact Finset.card_le_two
    calc 𝒯.card ≤ (tilesOf Γ).powerset.card :=
          Finset.card_le_card fun T' h => ((h𝒯 T').mp h).1
      _ = 2 ^ (tilesOf Γ).card := Finset.card_powerset _
      _ ≤ 2 ^ (2 * Γ.card) := Nat.pow_le_pow_right (by norm_num) h1
      _ = 4 ^ Γ.card := by rw [pow_mul]; norm_num
  calc latticeBondLaw 2 p _
      ≤ latticeBondLaw 2 p (⋃ T' ∈ 𝒯, ⋂ i ∈ T', {ω | ¬ GoodTile ω K i}) := measure_mono hsub
    _ ≤ ∑ T' ∈ 𝒯, latticeBondLaw 2 p (⋂ i ∈ T', {ω | ¬ GoodTile ω K i}) :=
        measure_biUnion_finset_le _ _
    _ ≤ 𝒯.card • ENNReal.ofReal (r ^ Γ.card) := Finset.sum_le_card_nsmul _ _ _ hterm
    _ ≤ (4 ^ Γ.card : ℕ) • ENNReal.ofReal (r ^ Γ.card) := by
        rw [nsmul_eq_mul, nsmul_eq_mul]
        exact mul_le_mul_left (Nat.cast_le.mpr hnum) _
    _ = ENNReal.ofReal ((4 * r) ^ Γ.card) := by
        rw [nsmul_eq_mul, mul_pow, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 ^ Γ.card),
          ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat, Nat.cast_pow,
          Nat.cast_ofNat]

/-! ## The end -/

/-- **B3j.** -/
theorem step1FromParts_holds : Step1FromParts := by
  intro hsmall hloc hprod hres hmany hone hbounded hstart hcont hwc hg hconn p hp1 hp2 K₀
  obtain ⟨C, C₀, hcount⟩ := hcont hbounded hstart hconn
  set r : ℝ := 1 / (8 * ((C₀ : ℝ) + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by
    rw [hr, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg _
    linarith
  have hratio : (C₀ : ℝ) * (4 * r) ≤ 1 / 2 := by
    have e : (C₀ : ℝ) * (4 * r) = (C₀ : ℝ) / (2 * ((C₀ : ℝ) + 1)) := by
      rw [hr]
      field_simp
      ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨K, hK0, hKpos, hK4, hq⟩ :=
    hsmall hwc hg p hp1 hp2 (r ^ 5000) (pow_pos hr0 _) K₀
  refine ⟨K, hK0, hKpos, hK4, ?_⟩
  have hF : ∀ s : ℕ, ∃ F : Finset (Finset (Sym2 (Vertex 2))), 1 ≤ s →
      F.card ≤ C * s ^ 2 * C₀ ^ s ∧
      (∀ Γ ∈ F, Γ.card = s ∧ (↑Γ : Set (Sym2 (Vertex 2))) ⊆ grid.edgeSet) ∧
      ∀ Γ : Finset (Sym2 (Vertex 2)), Γ.card = s →
        (↑Γ : Set (Sym2 (Vertex 2))) ⊆ grid.edgeSet →
        (coarseGraph.induce (↑Γ : Set (Sym2 (Vertex 2)))).Connected →
        (∃ g ∈ Γ, ∃ i ∈ g, linf 0 i ≤ 30 * (s : ℤ)) → Γ ∈ F := by
    intro s
    by_cases hs : 1 ≤ s
    · obtain ⟨𝒢, hcard, hmem⟩ := hcount s hs
      refine ⟨𝒢.filter fun Γ => Γ.card = s ∧ (↑Γ : Set (Sym2 (Vertex 2))) ⊆ grid.edgeSet,
        fun _ => ⟨(Finset.card_filter_le _ _).trans hcard,
          fun Γ h => (Finset.mem_filter.mp h).2, fun Γ h1 h2 h3 h4 => ?_⟩⟩
      exact Finset.mem_filter.mpr ⟨hmem Γ h1 h2 h3 h4, h1, h2⟩
    · exact ⟨∅, fun h => absurd h hs⟩
  choose F hF using hF
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Set (Configuration 2), ∀ s, A s = ⋃ Γ ∈ F s,
      {ω : Configuration 2 | 2 * (Finset.filter (fun g => ∀ i ∈ g, GoodTile ω K i) Γ).card
        < Finset.card Γ} :=
    ⟨_, fun _ => rfl⟩
  have hbound : ∀ s, 1 ≤ s → latticeBondLaw 2 p (A s)
      ≤ ENNReal.ofReal ((C : ℝ) * ((s : ℝ) ^ 2 * (1 / 2) ^ s)) := by
    intro s hs
    obtain ⟨hcard, hFmem, -⟩ := hF s hs
    have hterm : ∀ Γ ∈ F s, latticeBondLaw 2 p
        {ω | 2 * (Γ.filter fun g => ∀ i ∈ g, GoodTile ω K i).card < Γ.card}
        ≤ ENNReal.ofReal ((4 * r) ^ s) := by
      intro Γ hΓ
      have h := hone hloc hprod hres hmany p K hKpos r hr0.le hr1 hq Γ (hFmem Γ hΓ).2
      refine h.trans (le_of_eq ?_)
      rw [(hFmem Γ hΓ).1]
    rw [hA]
    calc latticeBondLaw 2 p _
        ≤ ∑ Γ ∈ F s, latticeBondLaw 2 p
            {ω | 2 * (Γ.filter fun g => ∀ i ∈ g, GoodTile ω K i).card < Γ.card} :=
          measure_biUnion_finset_le _ _
      _ ≤ (F s).card • ENNReal.ofReal ((4 * r) ^ s) := Finset.sum_le_card_nsmul _ _ _ hterm
      _ = ENNReal.ofReal (((F s).card : ℝ) * (4 * r) ^ s) := by
          rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((C : ℝ) * ((s : ℝ) ^ 2 * (1 / 2) ^ s)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : ((F s).card : ℝ) ≤ (C : ℝ) * (s : ℝ) ^ 2 * (C₀ : ℝ) ^ s := by
            exact_mod_cast hcard
          have h2 : ((C₀ : ℝ) * (4 * r)) ^ s ≤ (1 / 2) ^ s :=
            pow_le_pow_left₀ (by positivity) hratio s
          calc ((F s).card : ℝ) * (4 * r) ^ s
              ≤ (C : ℝ) * (s : ℝ) ^ 2 * (C₀ : ℝ) ^ s * (4 * r) ^ s :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (C : ℝ) * (s : ℝ) ^ 2 * ((C₀ : ℝ) * (4 * r)) ^ s := by
                rw [mul_pow (C₀ : ℝ)]
                ring
            _ ≤ (C : ℝ) * (s : ℝ) ^ 2 * (1 / 2) ^ s :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = (C : ℝ) * ((s : ℝ) ^ 2 * (1 / 2) ^ s) := by ring
  have hsum : (∑' s, latticeBondLaw 2 p (A (s + 1))) ≠ ⊤ := by
    have hS : Summable (fun s : ℕ => (C : ℝ) * ((s : ℝ) ^ 2 * (1 / 2) ^ s)) :=
      (summable_pow_mul_geometric_of_norm_lt_one 2
        (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)).mul_left _
    have hS' := (summable_nat_add_iff 1).mpr hS
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal
      (∑' s : ℕ, (C : ℝ) * (((s + 1 : ℕ) : ℝ) ^ 2 * (1 / 2) ^ (s + 1)))) ENNReal.ofReal_ne_top ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun s => by positivity) hS']
    exact ENNReal.tsum_le_tsum fun s => hbound (s + 1) (by omega)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.mp hω
  refine ⟨N + 1, fun Γ hsize hsubset hconnΓ hnear => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, Γ.card = s + 1 := ⟨Γ.card - 1, by omega⟩
  by_contra hfail
  refine hN s (by omega) ?_
  have hmem : Γ ∈ F (s + 1) :=
    (hF (s + 1) (by omega)).2.2 Γ hs hsubset hconnΓ (by rw [← hs]; exact hnear)
  rw [hA, Set.mem_iUnion₂]
  refine ⟨Γ, hmem, ?_⟩
  exact not_le.mp (by convert hfail)

end RigidityZeroSets

#print axioms RigidityZeroSets.goodTileLocal_holds
#print axioms RigidityZeroSets.badTilesProduct_holds
#print axioms RigidityZeroSets.badTileSmall_holds
#print axioms RigidityZeroSets.oneContourBound_holds
#print axioms RigidityZeroSets.step1FromParts_holds
