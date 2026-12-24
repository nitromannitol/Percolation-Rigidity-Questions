import IntegerRigidity.CutR

/-!
Step 1 of the radius piece, for Problem 1.4. Outside the event that the
corrected planes are not yet sublinear at scale `N`, the bad event is covered by the sets of
configurations from which closing one bond near the origin gives a toggled event. One bond costs a
factor `p / (1 - p)`, and the toggled events are moved to the origin by stationarity.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal

namespace IntegerRigidity.CutR

open LatticeProb.Percolation Rigidity.External Rigidity.Corrector.GeneralDim

variable {d : ℕ}

/-! ### One bond -/

private lemma setBond_self (e : Bond d) (ω : Configuration d) : setBond e (ω e) ω = ω :=
  Function.update_eq_self e ω

private lemma setBond_setBond (e : Bond d) (b c : Bool) (ω : Configuration d) :
    setBond e b (setBond e c ω) = setBond e b ω :=
  by simp [setBond]

private lemma setBond_apply (e : Bond d) (b : Bool) (ω : Configuration d) :
    setBond e b ω e = b :=
  by simp [setBond]

/-- Finite energy: a set of configurations obtained by opening the bond `e` in a configuration of
`F` has at most `p / (1 - p)` times the measure of `F`. -/
private lemma law_open_le (p : unitInterval) (hp1 : (p : ℝ) < 1) (e : Bond d)
    (F : Set (Configuration d)) :
    latticeBondLaw d p {ω | ω e = true ∧ setBond e false ω ∈ F}
      ≤ ENNReal.ofReal (p / (1 - p)) * latticeBondLaw d p F := by
  classical
  set μ := latticeBondLaw d p with hμ
  set G := toMeasurable μ F with hG
  have hGm : MeasurableSet G := measurableSet_toMeasurable _ _
  have hFG : F ⊆ G := subset_toMeasurable _ _
  set E : Set (Configuration d) := {ω | ω e = true} with hE
  have hEm : MeasurableSet E := measurableSet_eq_fun (measurable_pi_apply e) measurable_const
  set H := setBond e false ⁻¹' G with hH
  have hHm : MeasurableSet H := measurable_setBond e false hGm
  have h1 := lintegral_eq_setBond (p := p) (f := (E ∩ H).indicator (fun _ => (1 : ℝ≥0∞)))
    (measurable_const.indicator (hEm.inter hHm)) e
  have h2 := lintegral_eq_setBond (p := p) (f := (Eᶜ ∩ G).indicator (fun _ => (1 : ℝ≥0∞)))
    (measurable_const.indicator (hEm.compl.inter hGm)) e
  have a1 : (fun ω => (E ∩ H).indicator (fun _ => (1 : ℝ≥0∞)) (setBond e true ω))
      = H.indicator (fun _ => 1) := by
    funext ω
    have : setBond e true ω ∈ E ∩ H ↔ ω ∈ H := by
      simp only [hE, hH, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage,
        setBond_apply, setBond_setBond, true_and]
    by_cases h : ω ∈ H
    · rw [Set.indicator_of_mem (this.2 h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (mt this.1 h), Set.indicator_of_notMem h]
  have a2 : (fun ω => (E ∩ H).indicator (fun _ => (1 : ℝ≥0∞)) (setBond e false ω))
      = fun _ => 0 := by
    funext ω
    refine Set.indicator_of_notMem (fun h => ?_) _
    have := h.1
    simp [hE, setBond_apply] at this
  have a3 : (fun ω => (Eᶜ ∩ G).indicator (fun _ => (1 : ℝ≥0∞)) (setBond e true ω))
      = fun _ => 0 := by
    funext ω
    refine Set.indicator_of_notMem (fun h => ?_) _
    exact h.1 (by simp [hE, setBond_apply])
  have a4 : (fun ω => (Eᶜ ∩ G).indicator (fun _ => (1 : ℝ≥0∞)) (setBond e false ω))
      = H.indicator (fun _ => 1) := by
    funext ω
    have : setBond e false ω ∈ Eᶜ ∩ G ↔ ω ∈ H := by
      simp only [hE, hH, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_setOf_eq,
        Set.mem_preimage, setBond_apply, Bool.false_eq_true, not_false_eq_true, true_and]
    by_cases h : ω ∈ H
    · rw [Set.indicator_of_mem (this.2 h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (mt this.1 h), Set.indicator_of_notMem h]
  rw [a1, a2, lintegral_zero, mul_zero, add_zero,
    lintegral_indicator_const (hEm.inter hHm), lintegral_indicator_const hHm, one_mul,
    one_mul] at h1
  rw [a3, a4, lintegral_zero, mul_zero, zero_add,
    lintegral_indicator_const (hEm.compl.inter hGm), lintegral_indicator_const hHm, one_mul,
    one_mul] at h2
  have hsub : {ω | ω e = true ∧ setBond e false ω ∈ F} ⊆ E ∩ H :=
    fun ω h => ⟨h.1, hFG h.2⟩
  refine (measure_mono hsub).trans ?_
  have hHle : ENNReal.ofReal (1 - p) * μ H ≤ μ F := by
    rw [← h2, ← measure_toMeasurable (μ := μ) F]
    exact measure_mono Set.inter_subset_right
  have hq : (0 : ℝ) < 1 - p := by linarith
  have e1 : ENNReal.ofReal (p : ℝ)
      = ENNReal.ofReal (p / (1 - p)) * ENNReal.ofReal (1 - p) := by
    rw [← ENNReal.ofReal_mul (div_nonneg p.2.1 hq.le), div_mul_cancel₀ _ hq.ne']
  rw [h1, e1, mul_assoc]
  exact mul_le_mul' le_rfl hHle

/-! ### Unit steps -/

private lemma adj_single (x : Vertex d) (j : Fin d) :
    (nearestNeighborGraph d).Adj x (x + Pi.single j 1) := ⟨j, Or.inl rfl⟩

/-! ### Stationarity -/

private lemma bondTranslation_mk (z : Vertex d) (e : Bond d) (x y : Vertex d)
    (he : e.1 = s(x, y)) : (bondTranslation z e).1 = s(x + z, y + z) :=
  bondTranslation_endpoints z e x y he

private lemma translate_setBond (z : Vertex d) (e : Bond d) (b : Bool) (ω : Configuration d) :
    configurationTranslation z (setBond e b ω)
      = setBond (bondTranslation z e) b (configurationTranslation z ω) := by
  funext f
  by_cases h : f = bondTranslation z e
  · subst h
    rw [configurationTranslation_apply_translated, setBond_apply, setBond_apply]
  · have h' : bondTranslation (-z) f ≠ e := by
      intro hc
      refine h ?_
      rw [← hc, bondTranslation_add, add_neg_cancel, bondTranslation_zero]
    rw [configurationTranslation_apply]
    unfold setBond
    rw [Function.update_of_ne h', Function.update_of_ne h, configurationTranslation_apply]

/-- A witness at `x` is moved to a witness at `x + z`. -/
private lemma witness_translate {ω : Configuration d} {K : ℕ} {P : List (Vertex d)}
    {x s t : Vertex d} {L : ℕ} (z : Vertex d) (hW : Witness ω K P x L s t) :
    Witness (configurationTranslation z ω) K P (x + z) L (s + z) (t + z) := by
  obtain ⟨h, a, b, u, ha, hb, hu, hgood, hab⟩ := hW
  let C : OpenComponent ω := uniqueInfiniteComponent h
  set h' := (hasUniqueInfiniteOpenComponent_translation_iff z ω).mpr h with hh'
  have hC' : openComponentTranslation z ω C = uniqueInfiniteComponent h' :=
    openComponentTranslation_uniqueInfiniteComponent z h
  set e := openComponentTranslationIso z C with he
  have key : ∃ (a' b' : openComponentTranslation z ω C)
      (u' : openComponentTranslation z ω C → ℝ), a'.val = s + z ∧ b'.val = t + z ∧
      HarmonicOnSet (openComponentTranslation z ω C) (innerCube (x + z) L) u' ∧
      (∀ w ∈ goodSet (openComponentTranslation z ω C) K P,
        cube w K ⊆ innerCube (x + z) L →
        ∀ s' t' : openComponentTranslation z ω C, s'.val = w + P.getD 0 0 →
          t'.val = w + P.getD 1 0 → u' s' = u' t') ∧ u' b' - u' a' = 1 := by
    refine ⟨e a, e b, fun y => u (e.symm y), ?_, ?_, ?_, ?_, ?_⟩
    · rw [he, openComponentTranslationIso_val, ha]
    · rw [he, openComponentTranslationIso_val, hb]
    · intro y hy
      obtain ⟨y0, rfl⟩ := e.surjective y
      rw [componentLaplacian_translation z C u y0]
      refine hu y0 fun i => ?_
      have h1 := hy i
      rw [he, openComponentTranslationIso_val] at h1
      simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using h1
    · intro w hw hsub s' t' hs' ht'
      have hw0 : w - z ∈ goodSet C K P := by
        refine ⟨?_, ?_⟩
        · intro y1 y2 hadj hy1 hy2 hint
          have hm : ∀ v : Vertex d, v ∈ cube (w - z) K → v + z ∈ cube w K := by
            intro v hv i
            have := hv i
            simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
            rwa [show v i + z i - w i = v i - (w i - z i) by ring]
          have hm' : ∀ v : Vertex d, v ∈ innerCube (w - z) K ↔ v + z ∈ innerCube w K := by
            intro v
            refine forall_congr' fun i => ?_
            simp only [Pi.add_apply, Pi.sub_apply]
            rw [show v i + z i - w i = v i - (w i - z i) by ring]
          have hsh : ∀ v : Vertex d, v + z - w = v - (w - z) := fun v => by
            funext i
            simp only [Pi.add_apply, Pi.sub_apply]
            ring
          have := hw.1 (y1 + z) (y2 + z) ((nearestNeighborGraph_adj_add_iff y1 y2 z).mpr hadj)
            (hm y1 hy1) (hm y2 hy2) (hint.imp (hm' y1).1 (hm' y2).1)
          rw [openGraph_adj_translation_iff, hsh, hsh] at this
          refine ⟨this.1, fun hne hor => this.2 hne ?_⟩
          rcases hor with h1 | h1 | h1 | h1
          · exact Or.inl fun hc => h1 ((hm' y1).2 hc)
          · exact Or.inr (Or.inl fun hc => h1 ((hm' y2).2 hc))
          · exact Or.inr (Or.inr (Or.inl h1))
          · exact Or.inr (Or.inr (Or.inr h1))
        · have h1 := (mem_openComponentTranslation_supp z C _).1 hw.2
          rwa [show w + P.getD 0 0 - z = w - z + P.getD 0 0 by abel] at h1
      have hcube : cube (w - z) K ⊆ innerCube x L := by
        intro v hv i
        have h1 : v + z ∈ cube w K := by
          intro j
          have := hv j
          simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
          rwa [show v j + z j - w j = v j - (w j - z j) by ring]
        have h2 := hsub h1 i
        simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using h2
      refine hgood (w - z) hw0 hcube (e.symm s') (e.symm t') ?_ ?_
      · rw [he, openComponentTranslationIso_symm_val, hs']
        abel
      · rw [he, openComponentTranslationIso_symm_val, ht']
        abel
    · simpa only [e.symm_apply_apply] using hab
  rw [hC'] at key
  obtain ⟨a', b', u', h1, h2, h3, h4, h5⟩ := key
  exact ⟨h', a', b', u', h1, h2, h3, h4, h5⟩

/-- A toggled event at `x` is, in the translated configuration, a toggled event at `x + z`. -/
private lemma toggled_translate {ω : Configuration d} {K : ℕ} {P : List (Vertex d)} {κ : ℝ}
    {j : Fin d} {x : Vertex d} {L : ℕ} (z : Vertex d)
    (hg : ∀ s t : Vertex d, grad (configurationTranslation z ω) s t = grad ω (s - z) (t - z))
    (hT : ω ∈ toggledEvent K P κ j x L) :
    configurationTranslation z ω ∈ toggledEvent K P κ j (x + z) L := by
  obtain ⟨e, he, hω, ⟨h, hx, hy⟩, hκ, hW⟩ := hT
  have hxy : x + Pi.single j 1 + z = x + z + Pi.single j 1 := by abel
  refine ⟨bondTranslation z e, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hxy]
    exact bondTranslation_mk z e _ _ he
  · rw [configurationTranslation_apply_translated]
    exact hω
  · refine ⟨(hasUniqueInfiniteOpenComponent_translation_iff z ω).mpr h, ?_, ?_⟩
    · rw [← openComponentTranslation_uniqueInfiniteComponent z h]
      exact (add_mem_openComponentTranslation_supp z _ x).2 hx
    · rw [← openComponentTranslation_uniqueInfiniteComponent z h, ← hxy]
      exact (add_mem_openComponentTranslation_supp z _ _).2 hy
  · rw [hg, ← hxy, add_sub_cancel_right, add_sub_cancel_right]
    exact hκ
  · have h1 := witness_translate z hW
    rw [translate_setBond, hxy] at h1
    exact h1

private lemma law_toggled_le (p : unitInterval) {K : ℕ} {P : List (Vertex d)} {κ : ℝ}
    {j : Fin d} {x : Vertex d} {L : ℕ}
    (hg : ∀ᵐ ω ∂latticeBondLaw d p, ∀ s t : Vertex d,
      grad (configurationTranslation (-x) ω) s t = grad ω (s - -x) (t - -x)) :
    latticeBondLaw d p (toggledEvent K P κ j x L)
      ≤ latticeBondLaw d p (toggledEvent K P κ j 0 L) := by
  set μ := latticeBondLaw d p with hμ
  set G := toMeasurable μ (toggledEvent K P κ j 0 L) with hG
  have h1 : toggledEvent K P κ j x L ≤ᵐ[μ] configurationTranslation (-x) ⁻¹' G := by
    filter_upwards [hg] with ω hω hmem
    have h2 := toggled_translate (-x) hω hmem
    rw [add_neg_cancel] at h2
    exact subset_toMeasurable _ _ h2
  refine (measure_mono_ae h1).trans (le_of_eq ?_)
  rw [(measurePreserving_configurationTranslation p (-x)).measure_preimage
    (measurableSet_toMeasurable _ _).nullMeasurableSet, measure_toMeasurable]

/-! ### Sublinearity at some finite scale -/

/-- `0` and `b` lie in the infinite cluster and `grad` differs from the lattice vector `b` by more
than `n / 2` in some coordinate. -/
private def Far (n : ℕ) (b : Vertex d) : Set (Configuration d) :=
  {ω | (ω ∈ uniqueInfiniteComponentEvent d ∧
      (∃ h : HasUniqueInfiniteOpenComponent ω,
        (0 : Vertex d) ∈ (uniqueInfiniteComponent h).supp ∧
        b ∈ (uniqueInfiniteComponent h).supp)) ∧
    ∃ i, (n : ℝ) / 2 < |grad ω 0 b i - (b i : ℝ)|}

private lemma nullMeasurableSet_cluster (μ : Measure (Configuration d)) (b : Vertex d) :
    NullMeasurableSet {ω : Configuration d | ω ∈ uniqueInfiniteComponentEvent d ∧
      (∃ h : HasUniqueInfiniteOpenComponent ω,
        (0 : Vertex d) ∈ (uniqueInfiniteComponent h).supp ∧
        b ∈ (uniqueInfiniteComponent h).supp)} μ := by
  refine MeasurableSet.nullMeasurableSet ?_
  have h0 := measurableSet_mem_uniqueInfiniteComponent (d := d) (0 : Vertex d)
  have hb := measurableSet_mem_uniqueInfiniteComponent (d := d) b
  have h := MeasurableSet.subtype_image (measurableSet_uniqueInfiniteComponentEvent d)
    (h0.inter hb)
  convert h using 1
  ext ω
  constructor
  · rintro ⟨hω, h, h1, h2⟩
    exact ⟨⟨ω, hω⟩, ⟨h1, h2⟩, rfl⟩
  · rintro ⟨⟨ω', hω'⟩, ⟨h1, h2⟩, rfl⟩
    exact ⟨hω', hω', h1, h2⟩

theorem step1_holds : Step1 := by
  intro hChanged hGrad hSel hTog d _ p hs P j0 ε hε
  classical
  set μ := latticeBondLaw d p with hμ
  obtain ⟨hd, hpc, hp1⟩ := hs
  have hs : Supercritical d p := ⟨hd, hpc, hp1⟩
  have hp0 : (0 : ℝ) < p := lt_of_le_of_lt (criticalProbability_nonneg d) hpc
  obtain ⟨hgm, hgt, hgd⟩ := hGrad d p hs
  have e0 : Bond d := Classical.choice (by
    have i0 : Fin d := ⟨0, by omega⟩
    exact ⟨bondOfAdjacent (adj_single (0 : Vertex d) i0)⟩)
  -- good configurations
  have hgood : ∀ᵐ ω ∂μ, GoodSample ω ∧
      ∀ e : Bond d, GoodSample (setBond e false ω) ∧ SublinearConst (setBond e false ω) := by
    filter_upwards [hChanged d p hs] with ω hω
    refine ⟨?_, fun e => hω e false⟩
    have h := (hω e0 (ω e0)).1
    rwa [setBond_self] at h
  -- the planes are sublinear at some finite scale
  set E : ℕ → Set (Configuration d) := fun N =>
    ⋃ n : ℕ, ⋃ _ : N ≤ n, ⋃ b : Vertex d, ⋃ _ : b ∈ cube (0 : Vertex d) n ∧
      b ∉ innerCube (0 : Vertex d) n, Far n b with hE
  have hFar : ∀ n b, NullMeasurableSet (Far (d := d) n b) μ := by
    intro n b
    have h2 : NullMeasurableSet {ω : Configuration d |
        ∃ i, (n : ℝ) / 2 < |grad ω 0 b i - (b i : ℝ)|} μ := by
      rw [Set.setOf_exists]
      refine NullMeasurableSet.iUnion fun i => ?_
      exact nullMeasurableSet_lt aemeasurable_const
        (continuous_abs.measurable.comp_aemeasurable ((hgm 0 b i).sub_const _))
    exact (nullMeasurableSet_cluster μ b).inter h2
  have hEm : ∀ N, NullMeasurableSet (E N) μ := fun N =>
    NullMeasurableSet.iUnion fun n => NullMeasurableSet.iUnion fun _ =>
      NullMeasurableSet.iUnion fun b => NullMeasurableSet.iUnion fun _ => hFar n b
  have hEanti : Antitone E := by
    intro M N hMN ω hω
    simp only [hE, Set.mem_iUnion] at hω ⊢
    obtain ⟨n, hn, b, hb, h⟩ := hω
    exact ⟨n, hMN.trans hn, b, hb, h⟩
  have hEnull : μ (⋂ N, E N) = 0 := by
    have hae : ∀ᵐ ω ∂μ, ω ∉ ⋂ N, E N := by
      filter_upwards [hgood, hgd] with ω hω hg
      intro hmem
      rw [Set.mem_iInter] at hmem
      obtain ⟨h, hex, -⟩ := hω.1
      let C : OpenComponent ω := uniqueInfiniteComponent h
      by_cases h0 : (0 : Vertex d) ∈ C.supp
      swap
      · have h1 := hmem 0
        simp only [hE, Set.mem_iUnion] at h1
        obtain ⟨n, -, b, -, ⟨-, h', ho, -⟩, -⟩ := h1
        exact h0 ho
      set o : C := ⟨0, h0⟩ with ho
      choose Φ hΦ using fun i : Fin d => (hex (Pi.single i 1) o).exists
      have hΦc : IsHarmonicCoordinates C Φ := fun i => (hΦ i).1
      have hasym : ∀ i : Fin d, ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
          ∀ x ∈ componentEuclideanBall C 0 R,
            |Φ i x - componentSlope C (Pi.single i 1) x| ≤ 1 / (8 * d) * R :=
        fun i => (hΦc i).2 (1 / (8 * d)) (by
          have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
          positivity)
      choose R₀ hR₀ hR using hasym
      obtain ⟨M, hM⟩ := exists_nat_ge (∑ i, R₀ i + 1)
      have h1 := hmem M
      simp only [hE, Set.mem_iUnion] at h1
      obtain ⟨n, hn, b, ⟨hbc, hbi⟩, ⟨-, h', -, hbC⟩, i, hi⟩ := h1
      have hbC' : b ∈ C.supp := hbC
      set x : C := ⟨b, hbC'⟩ with hx
      have hdr : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      have hsum : ∀ k, R₀ k ≤ ∑ i, R₀ i := fun k =>
        Finset.single_le_sum (fun i _ => (hR₀ i).le) (Finset.mem_univ k)
      have hnR : (∑ i, R₀ i) + 1 ≤ (n : ℝ) := hM.trans (by exact_mod_cast hn)
      have hn1 : (1 : ℝ) ≤ n := by
        have := Finset.sum_nonneg (s := Finset.univ) fun i _ => (hR₀ i).le
        linarith
      have hRle : ∀ k, R₀ k ≤ (d : ℝ) * n + 1 := by
        intro k
        have h2 : (n : ℝ) ≤ d * n :=
          le_mul_of_one_le_left (Nat.cast_nonneg n) (by exact_mod_cast (show 1 ≤ d by omega))
        linarith [hsum k]
      have hball : x ∈ componentEuclideanBall C 0 (d * n + 1) ∧
          o ∈ componentEuclideanBall C 0 (d * n + 1) := by
        constructor
        · rw [mem_componentEuclideanBall]
          refine lt_of_le_of_lt ?_ (lt_add_one ((d : ℝ) * n))
          rw [EuclideanSpace.dist_eq]
          refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          have h3 : ∀ k : Fin d, dist ((latticeEuclideanEmbedding x.val) k)
              ((latticeEuclideanEmbedding (0 : Vertex d)) k) ^ 2 ≤ (n : ℝ) ^ 2 := by
            intro k
            have h4 := hbc k
            simp only [Pi.zero_apply, sub_zero] at h4
            have h5 : |(b k : ℝ)| ≤ n := by exact_mod_cast h4
            have h6 : dist ((latticeEuclideanEmbedding x.val) k)
                ((latticeEuclideanEmbedding (0 : Vertex d)) k) = |(b k : ℝ)| := by
              change dist ((b k : ℝ)) (((0 : ℤ)) : ℝ) = |(b k : ℝ)|
              rw [Real.dist_eq, Int.cast_zero, sub_zero]
            rw [h6]
            exact pow_le_pow_left₀ (abs_nonneg _) h5 2
          refine (Finset.sum_le_sum (g := fun _ => (n : ℝ) ^ 2) fun k _ => h3 k).trans ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact le_self_pow₀ (by exact_mod_cast (show 1 ≤ d by omega)) two_ne_zero
        · rw [mem_componentEuclideanBall, ho]
          change dist (latticeEuclideanEmbedding (0 : Vertex d))
            (latticeEuclideanEmbedding (0 : Vertex d)) < _
          rw [dist_self]
          positivity
      have hΦx := hR i _ (hRle i) x hball.1
      have hΦo := hR i _ (hRle i) o hball.2
      have hsx : componentSlope C (Pi.single i 1) x = (b i : ℝ) := by
        simp [componentSlope, hx, Pi.single_apply]
      have hso : componentSlope C (Pi.single i 1) o = 0 := by
        simp [componentSlope, ho]
      rw [hsx] at hΦx
      rw [hso, sub_zero] at hΦo
      have hgr : grad ω 0 b i = Φ i x - Φ i o := by
        have h2 := hg h Φ hΦc o x
        exact congrFun h2 i
      rw [hgr] at hi
      have h3 : |Φ i x - Φ i o - (b i : ℝ)| ≤ (n : ℝ) / 2 := by
        have h4 := abs_sub (Φ i x - (b i : ℝ)) (Φ i o)
        rw [show Φ i x - Φ i o - (b i : ℝ) = Φ i x - (b i : ℝ) - Φ i o by ring]
        have h7 : 1 / (8 * (d : ℝ)) * (d * n + 1) = n / 8 + 1 / (8 * d) := by
          field_simp
        have h8 : 1 / (8 * (d : ℝ)) ≤ 1 / 8 :=
          one_div_le_one_div_of_le (by norm_num)
            (by have : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
                linarith)
        linarith
      exact absurd (lt_of_lt_of_le hi h3) (lt_irrefl _)
    have h := ae_iff.1 hae
    simpa only [not_not, Set.setOf_mem_eq] using h
  have htend := tendsto_measure_iInter_atTop hEm hEanti ⟨0, measure_ne_top μ _⟩
  rw [hEnull] at htend
  obtain ⟨N0, hN0⟩ := ((htend.eventually_le_const
    (show (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) by
      rw [ENNReal.ofReal_pos]; positivity)).exists_forall_of_atTop)
  set N := max N0 2 with hN
  have hEN : μ (E N) ≤ ENNReal.ofReal (ε / 2) := hN0 N (le_max_left _ _)
  have hN2 : 2 ≤ N := le_max_right _ _
  -- the constants
  set κ : ℝ := ((N : ℝ) / 2) / (2 * d * (2 * (N : ℝ) + 1) ^ d) with hκ
  have hκ0 : 0 < κ := by
    have h1 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have h2 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [hκ]
    positivity
  set Λ : Finset (Vertex d) := Fintype.piFinset fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ)
    with hΛ
  set c : ℝ≥0∞ := ENNReal.ofReal (p / (1 - p)) with hc
  refine ⟨N, κ, (Λ.card : ℝ) * (p / (1 - p)) + 1, hκ0, ?_, fun K L hL => ?_⟩
  · have : (0 : ℝ) ≤ p / (1 - p) := div_nonneg p.2.1 (by linarith)
    positivity
  set F : Fin d → Vertex d → Set (Configuration d) := fun j x =>
    toggledEvent K (P K) κ j x (2 * L - N) with hF
  have hbdj : ∀ (x : Vertex d) (j : Fin d), ∃ e : Bond d, e.1 = s(x, x + Pi.single j 1) :=
    fun x j => ⟨bondOfAdjacent (adj_single x j), rfl⟩
  choose bd hbd using hbdj
  set T : Vertex d → Fin d → Set (Configuration d) := fun x j =>
    {ω | ω (bd x j) = true ∧ setBond (bd x j) false ω ∈ F j x} with hT
  have hcover : badEvent K (P K) 0 j0 (2 * L) ≤ᵐ[μ]
      (E N ∪ ⋃ x ∈ Λ, ⋃ j : Fin d, T x j : Set (Configuration d)) := by
    filter_upwards [hgood, hgd] with ω hω hg hbad
    obtain ⟨h, a, b, ha, hb, hab, hdet⟩ := hbad
    let C : OpenComponent ω := uniqueInfiniteComponent h
    change ω ∈ E N ∪ ⋃ x ∈ Λ, ⋃ j : Fin d, T x j
    by_cases hsub : SublinearAt ω N
    swap
    · refine Or.inl ?_
      unfold SublinearAt at hsub
      push Not at hsub
      obtain ⟨h1, Φ, hΦ, a1, b1, ha1, hb1, hb1i, i, hi⟩ := hsub
      simp only [hE, Set.mem_iUnion]
      refine ⟨N, le_rfl, b1.val, ⟨hb1, hb1i⟩, ⟨?_, h1, ?_, b1.2⟩, i, ?_⟩
      · exact h1
      · rw [← ha1]
        exact a1.2
      · have h2 := congrFun (hg h1 Φ hΦ a1 b1) i
        rw [ha1] at h2
        rw [h2]
        exact hi
    refine Or.inr ?_
    -- a witness
    unfold Determines at hdet
    push Not at hdet
    obtain ⟨u, hu, hgd0, hne⟩ := hdet
    obtain ⟨hGS, hclosed⟩ := hω
    have hGS' := hGS
    obtain ⟨h2, hex, -⟩ := hGS'
    have hex' : ∀ (q : Fin d → ℝ) (o : C), ∃! v : C → ℝ, IsCorrectedPlane C q v ∧ v o = 0 := hex
    choose Φ hΦ using fun i : Fin d => (hex' (Pi.single i 1) a).exists
    have hΦc : IsHarmonicCoordinates C Φ := fun i => (hΦ i).1
    set D : ℝ := u b - u a with hD
    have hD0 : D ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    set v : C → ℝ := fun y => D⁻¹ * u y with hv
    have hvh : HarmonicOnSet C (innerCube 0 (2 * L)) v := by
      intro y hy
      have h1 := hu y hy
      have h2 : componentLaplacian C v y = D⁻¹ * componentLaplacian C u y := by
        unfold componentLaplacian
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by rw [hv]; ring
      rw [h2, h1, mul_zero]
    have hvab : v b - v a = 1 := by
      rw [hv]
      change D⁻¹ * u b - D⁻¹ * u a = 1
      rw [← mul_sub, ← hD, inv_mul_cancel₀ hD0]
    obtain ⟨s0, t0, hst, hs0, ht0, hvne, i, hgi⟩ :=
      hSel d hd ω h N L hN2 (by omega) hsub Φ hΦc a b v ha hab hvh hvab
    -- the bond with its two ends ordered along a unit vector
    have horder : ∃ (s t : C) (j : Fin d), (openGraph ω).Adj s.val t.val ∧
        s.val ∈ cube (0 : Vertex d) N ∧ t.val = s.val + Pi.single j 1 ∧ v s ≠ v t ∧
        κ ≤ |Φ i t - Φ i s| := by
      obtain ⟨j, hj⟩ := openGraph_le ω hst
      rcases hj with hj | hj
      · exact ⟨s0, t0, j, hst, hs0, hj, hvne, hgi⟩
      · exact ⟨t0, s0, j, hst.symm, ht0, hj, hvne.symm, by rw [abs_sub_comm]; exact hgi⟩
    obtain ⟨s, t, j, hadj, hsN, htj, hvst, hgst⟩ := horder
    set x : Vertex d := s.val with hx
    have hxΛ : x ∈ Λ := by
      refine Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 ?_
      have h1 := hsN k
      simp only [Pi.zero_apply, sub_zero] at h1
      exact abs_le.1 h1
    set e := bd x j with he
    have hee : e.1 = s(x, x + Pi.single j 1) := hbd x j
    have hopen : ω e = true := by
      obtain ⟨h1, h2⟩ := hadj
      have h3 : e = bondOfAdjacent h1 := Subtype.ext (by
        rw [hee, ← htj]
        rfl)
      rw [h3]
      exact h2
    have hgs : grad ω x (x + Pi.single j 1) = fun k => Φ k t - Φ k s := by
      rw [← htj]
      exact hg h Φ hΦc s t
    have hgne : grad ω x (x + Pi.single j 1) ≠ 0 := by
      intro h0
      rw [hgs] at h0
      have h1 := congrFun h0 i
      simp only [Pi.zero_apply] at h1
      rw [h1, abs_zero] at hgst
      linarith
    have hxC : x ∈ C.supp := s.2
    obtain ⟨⟨h3, h', hsupp⟩, hmono⟩ := hTog d hd ω e x (x + Pi.single j 1) hee hopen
      hGS (hclosed e).1 (hclosed e).2 ⟨h, hxC⟩ hgne
    simp only [Set.mem_iUnion]
    refine ⟨x, hxΛ, j, hopen, e, hee, setBond_apply _ _ _, ?_, ?_, ?_⟩
    · have hsupp' : (uniqueInfiniteComponent h').supp = C.supp := hsupp
      refine ⟨h', ?_, ?_⟩
      · rw [hsupp']
        exact hxC
      · rw [hsupp', ← htj]
        exact t.2
    · refine le_trans ?_ (show |grad (setBond e false ω) x (x + Pi.single j 1) i|
          ≤ norm2 (grad (setBond e false ω) x (x + Pi.single j 1)) from ?_)
      · refine le_trans ?_ (hmono i)
        rw [hgs]
        exact hgst
      · unfold norm2
        refine Real.le_sqrt_of_sq_le ?_
        rw [sq_abs]
        exact Finset.single_le_sum
          (f := fun k => grad (setBond e false ω) x (x + Pi.single j 1) k ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    · have hback : setBond e true (setBond e false ω) = ω := by
        rw [setBond_setBond, ← hopen, setBond_self]
      rw [hback]
      have hball : ∀ y : Vertex d, y ∈ innerCube x (2 * L - N) →
          y ∈ innerCube (0 : Vertex d) (2 * L) := by
        intro y hy k
        have h1 := hy k
        have h4 := hsN k
        simp only [Pi.zero_apply, sub_zero] at h4 ⊢
        have h5 := abs_add_le (y k - x k) (x k)
        rw [sub_add_cancel] at h5
        have h6 : ((2 * L - N : ℕ) : ℤ) = 2 * L - N := by
          rw [Nat.cast_sub (by omega)]
          push_cast
          ring
        rw [h6] at h1
        push_cast
        omega
      set Dt : ℝ := v t - v s with hDt
      have hDt0 : Dt ≠ 0 := sub_ne_zero.2 (Ne.symm hvst)
      refine ⟨h, s, t, fun y => Dt⁻¹ * v y, rfl, htj, ?_, ?_, ?_⟩
      · intro y hy
        have h1 := hvh y (hball _ hy)
        have h4 : componentLaplacian C (fun y => Dt⁻¹ * v y) y
            = Dt⁻¹ * componentLaplacian C v y := by
          unfold componentLaplacian
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring
        rw [h4, h1, mul_zero]
      · intro z hz hsubz s' t' hs' ht'
        have h1 := hgd0 z hz (fun w hw => hball w (hsubz hw)) s' t' hs' ht'
        change Dt⁻¹ * (D⁻¹ * u s') = Dt⁻¹ * (D⁻¹ * u t')
        rw [h1]
      · change Dt⁻¹ * v t - Dt⁻¹ * v s = 1
        rw [← mul_sub, ← hDt, inv_mul_cancel₀ hDt0]
  have hT_le : ∀ x ∈ Λ, ∀ j : Fin d, μ (T x j) ≤ c * μ (F j 0) := by
    intro x _ j
    refine (law_open_le p hp1 (bd x j) (F j x)).trans (mul_le_mul' le_rfl ?_)
    exact law_toggled_le p (hgt (-x))
  refine (measure_mono_ae hcover).trans ((measure_union_le _ _).trans (add_le_add hEN ?_))
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => c * ∑ j : Fin d, μ (F j 0)) fun x hx => ?_).trans ?_
  · refine (measure_iUnion_fintype_le _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hT_le x hx j
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  rw [hc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end IntegerRigidity.CutR
