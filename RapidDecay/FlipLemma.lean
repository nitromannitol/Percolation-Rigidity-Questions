import RapidDecay.FlipStable
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent

/-!
# An event that almost every configuration leaves by many changes of one bond is null

The lemma on changing one bond: approximate the event by an event of finitely many bonds, then apply
Fatou's lemma along the integer radii.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology ENNReal symmDiff

namespace RigidityDecay

open LatticeProb.Percolation

variable {d : ℕ}

theorem dirBond_injective :
    Function.Injective fun a : Vertex d × Fin d => dirBond a.1 a.2 := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  have h' : s(x, x + Pi.single i 1) = s(y, y + Pi.single j 1) := congrArg Subtype.val h
  rcases Sym2.eq_iff.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1
    have h3 := congrFun (add_left_cancel h2) i
    by_cases hij : i = j
    · rw [hij]
    · simp [hij] at h3
  · have h3 := congrFun h2 i
    rw [h1] at h3
    by_cases hij : i = j
    · subst hij
      simp only [Pi.add_apply, Pi.single_eq_same] at h3
      omega
    · simp [hij] at h3

/-- The directed bonds with base point in the open ball of radius `n` about 0. -/
noncomputable def ballBonds (d n : ℕ) : Finset (Vertex d × Fin d) := by
  classical
  exact ((Fintype.piFinset fun _ : Fin d => Finset.Icc (-(n : ℤ)) n) ×ˢ Finset.univ).filter
    fun a => dist (latticeEuclideanEmbedding a.1) (latticeEuclideanEmbedding 0) < (n : ℝ)

theorem mem_ballBonds (n : ℕ) (a : Vertex d × Fin d) :
    a ∈ ballBonds d n ↔
      dist (latticeEuclideanEmbedding a.1) (latticeEuclideanEmbedding 0) < (n : ℝ) := by
  classical
  simp only [ballBonds, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_Icc, Finset.mem_univ, and_true, and_iff_right_iff_imp]
  intro h i
  have h0 : latticeEuclideanEmbedding (0 : Vertex d) = 0 := by
    ext j
    show (((0 : Vertex d) j : ℤ) : ℝ) = 0
    simp
  rw [h0, dist_zero_right] at h
  have hi : ‖(latticeEuclideanEmbedding a.1) i‖ ≤ ‖latticeEuclideanEmbedding a.1‖ :=
    PiLp.norm_apply_le _ i
  change ‖((a.1 i : ℤ) : ℝ)‖ ≤ _ at hi
  rw [Real.norm_eq_abs] at hi
  have := abs_le.mp (hi.trans h.le)
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

theorem card_ballBonds_le (n : ℕ) (hn : 1 ≤ n) : (ballBonds d n).card ≤ 3 ^ d * d * n ^ d := by
  classical
  calc (ballBonds d n).card
      ≤ ((Fintype.piFinset fun _ : Fin d => Finset.Icc (-(n : ℤ)) n) ×ˢ
          (Finset.univ : Finset (Fin d))).card := by
        unfold ballBonds
        exact Finset.card_filter_le _ _
    _ = (2 * n + 1) ^ d * d := by
        have h : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
        rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, h,
          Finset.card_univ, Fintype.card_fin]
    _ ≤ (3 * n) ^ d * d := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = 3 ^ d * d * n ^ d := by rw [mul_pow]; ring

/-- `leaveCount` at an integer radius as a sum of indicators. -/
theorem leaveCount_eq_sum (H : Set (Configuration d)) (ω : Configuration d) (n : ℕ) :
    (leaveCount H ω n : ℝ≥0∞) = ∑ a ∈ ballBonds d n,
      ((fun η => flipBond η (dirBond a.1 a.2)) ⁻¹' Hᶜ).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
  classical
  have hset : {a : Vertex d × Fin d |
      dist (latticeEuclideanEmbedding a.1) (latticeEuclideanEmbedding 0) < (n : ℝ) ∧
        flipBond ω (dirBond a.1 a.2) ∉ H}
      = ↑((ballBonds d n).filter fun a => flipBond ω (dirBond a.1 a.2) ∉ H) := by
    ext a
    simp only [Set.mem_setOf_eq, Finset.coe_filter, mem_ballBonds]
  unfold leaveCount
  rw [hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : flipBond ω (dirBond a.1 a.2) ∈ H <;> simp [Set.indicator, h]

/-- The lemma for a measurable event. -/
theorem measure_eq_zero_of_leaveCount (d : ℕ) [NeZero d] (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (H : Set (Configuration d)) (hH : MeasurableSet H)
    (hyp : ∀ᵐ ω ∂latticeBondLaw d p, ω ∈ H → ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
      c * R ^ d ≤ (leaveCount H ω R : ℝ)) :
    latticeBondLaw d p H = 0 := by
  classical
  set μ := latticeBondLaw d p with hμ
  obtain ⟨C, hC, hflip⟩ := exists_flipBond_measure_le d p hp0 hp1
  set B : Vertex d × Fin d → Set (Configuration d) :=
    fun a => H ∩ (fun η => flipBond η (dirBond a.1 a.2)) ⁻¹' Hᶜ with hB
  have hBm : ∀ a, MeasurableSet (B a) := fun a =>
    hH.inter (hH.compl.preimage (measurable_flipBond _))
  set g : ℕ → Configuration d → ℝ≥0∞ :=
    fun n ω => (∑ a ∈ ballBonds d n, (B a).indicator (fun _ => (1 : ℝ≥0∞)) ω) / (n : ℝ≥0∞) ^ d
    with hg
  have hgm : ∀ n, Measurable (g n) := fun n =>
    (Finset.measurable_sum _ fun a _ => measurable_const.indicator (hBm a)).div_const _
  set K : ℝ≥0∞ := ((3 ^ d * d : ℕ) : ℝ≥0∞) * (1 + C) with hK
  have hKtop : K ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hC⟩)
  have hbound : ∀ δ : ℝ≥0∞, 0 < δ → liminf (fun n => ∫⁻ ω, g n ω ∂μ) atTop ≤ K * δ := by
    intro δ hδ
    obtain ⟨t, ht, htH⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ)
      (C := measurableCylinders fun _ : Bond d => Bool) isSetRing_measurableCylinders
      ⟨{Set.univ}, Set.countable_singleton _, by
        rw [Set.singleton_subset_iff, mem_measurableCylinders]
        exact ⟨∅, Set.univ, MeasurableSet.univ, rfl⟩, by simp⟩
      generateFrom_measurableCylinders.symm hH hδ
    have htm : MeasurableSet t := MeasurableSet.of_mem_measurableCylinders ht
    obtain ⟨F, S, -, rfl⟩ := (mem_measurableCylinders _).mp ht
    have hfar : ∀ a : Vertex d × Fin d, dirBond a.1 a.2 ∉ F → μ (B a) ≤ (1 + C) * δ := by
      intro a ha
      have hinv : ∀ ω : Configuration d,
          flipBond ω (dirBond a.1 a.2) ∈ cylinder F S ↔ ω ∈ cylinder F S := by
        intro ω
        have : F.restrict (flipBond ω (dirBond a.1 a.2)) = F.restrict ω := by
          funext e
          have he : (e : Bond d) ≠ dirBond a.1 a.2 := fun h => ha (h ▸ e.2)
          simp [flipBond, he]
        rw [mem_cylinder, mem_cylinder]
        exact this ▸ Iff.rfl
      have hsub : B a ⊆ (H \ cylinder F S) ∪
          (fun η => flipBond η (dirBond a.1 a.2)) ⁻¹' (cylinder F S \ H) := by
        rintro ω ⟨h1, h2⟩
        by_cases h : ω ∈ cylinder F S
        · exact Or.inr ⟨(hinv ω).mpr h, h2⟩
        · exact Or.inl ⟨h1, h⟩
      have h1 : μ (H \ cylinder F S) ≤ δ :=
        (measure_mono fun ω hω => Set.mem_symmDiff.mpr (Or.inr hω)).trans htH.le
      have h2 : μ (cylinder F S \ H) ≤ δ :=
        (measure_mono fun ω hω => Set.mem_symmDiff.mpr (Or.inl hω)).trans htH.le
      calc μ (B a) ≤ μ (H \ cylinder F S) +
            μ ((fun η => flipBond η (dirBond a.1 a.2)) ⁻¹' (cylinder F S \ H)) :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ δ + C * δ :=
            add_le_add h1 ((hflip _ _ (htm.diff hH)).trans (mul_le_mul_right h2 _))
        _ = (1 + C) * δ := by rw [add_mul, one_mul]
    have hint : ∀ n : ℕ, 1 ≤ n →
        ∫⁻ ω, g n ω ∂μ ≤ K * δ + (F.card : ℝ≥0∞) / (n : ℝ≥0∞) ^ d := by
      intro n hn
      have hn0 : (n : ℝ≥0∞) ^ d ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : n ≠ 0))
      have hntop : (n : ℝ≥0∞) ^ d ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
      have heq : ∫⁻ ω, g n ω ∂μ = (∑ a ∈ ballBonds d n, μ (B a)) / (n : ℝ≥0∞) ^ d := by
        simp only [hg, div_eq_mul_inv]
        rw [lintegral_mul_const _
          (Finset.measurable_sum _ fun a _ => measurable_const.indicator (hBm a)),
          lintegral_finsetSum _ fun a _ => measurable_const.indicator (hBm a)]
        congr 1
        exact Finset.sum_congr rfl fun a _ => lintegral_indicator_one (hBm a)
      have hsum : ∑ a ∈ ballBonds d n, μ (B a)
          ≤ ((ballBonds d n).card : ℝ≥0∞) * ((1 + C) * δ) + (F.card : ℝ≥0∞) := by
        rw [← Finset.sum_filter_add_sum_filter_not (ballBonds d n)
          fun a => dirBond a.1 a.2 ∈ F, add_comm]
        refine add_le_add ?_ ?_
        · refine (Finset.sum_le_card_nsmul _ _ ((1 + C) * δ) fun a ha => ?_).trans ?_
          · exact hfar a (Finset.mem_filter.mp ha).2
          · rw [nsmul_eq_mul]
            exact mul_le_mul_left (Nat.cast_le.mpr (Finset.card_filter_le _ _)) _
        · refine (Finset.sum_le_card_nsmul _ _ 1 fun a _ => prob_le_one).trans ?_
          rw [nsmul_eq_mul, mul_one]
          exact Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun a => dirBond a.1 a.2)
            (fun a ha => (Finset.mem_filter.mp ha).2) dirBond_injective.injOn)
      have hcard : ((ballBonds d n).card : ℝ≥0∞)
          ≤ ((3 ^ d * d : ℕ) : ℝ≥0∞) * (n : ℝ≥0∞) ^ d := by
        exact_mod_cast card_ballBonds_le (d := d) n hn
      rw [heq]
      refine ENNReal.div_le_of_le_mul (hsum.trans ?_)
      rw [add_mul (K * δ), ENNReal.div_mul_cancel hn0 hntop]
      refine add_le_add ((mul_le_mul_left hcard _).trans_eq ?_) le_rfl
      rw [hK]
      ring
    have hlim : Tendsto (fun n : ℕ => K * δ + (F.card : ℝ≥0∞) / (n : ℝ≥0∞) ^ d) atTop
        (𝓝 (K * δ)) := by
      have hpow : Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ d) atTop (𝓝 ⊤) := by
        refine tendsto_nhds_top_mono ENNReal.tendsto_nat_nhds_top ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact le_self_pow (by exact_mod_cast hn) (NeZero.ne d)
      have h := ENNReal.Tendsto.const_div (a := (F.card : ℝ≥0∞)) hpow
        (Or.inr (ENNReal.natCast_ne_top _))
      rw [ENNReal.div_top] at h
      simpa using h.const_add (K * δ)
    refine (liminf_le_liminf ?_).trans_eq hlim.liminf_eq
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hint n hn
  have hzero : liminf (fun n => ∫⁻ ω, g n ω ∂μ) atTop = 0 := by
    have h : Tendsto (fun δ : ℝ≥0∞ => K * δ) (𝓝[>] 0) (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := K) (b := 0)
        (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ≥0∞)))) (Or.inr hKtop)
      simpa using this
    exact le_antisymm (ge_of_tendsto h (eventually_nhdsWithin_of_forall hbound)) zero_le
  have hfatou : ∫⁻ ω, liminf (fun n => g n ω) atTop ∂μ = 0 :=
    le_antisymm ((lintegral_liminf_le hgm).trans_eq hzero) zero_le
  rw [lintegral_eq_zero_iff (Measurable.liminf hgm)] at hfatou
  refine measure_eq_zero_iff_ae_notMem.mpr ?_
  filter_upwards [hfatou, hyp] with ω h0 h hωH
  obtain ⟨c, hc, R₀, hR⟩ := h hωH
  have hev : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal c ≤ g n ω := by
    filter_upwards [eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop R₀] with n hn hnR
    have hn0 : (n : ℝ≥0∞) ^ d ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : n ≠ 0))
    have hntop : (n : ℝ≥0∞) ^ d ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
    have hcount : ∑ a ∈ ballBonds d n, (B a).indicator (fun _ => (1 : ℝ≥0∞)) ω
        = (leaveCount H ω n : ℝ≥0∞) := by
      rw [leaveCount_eq_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [hB, Set.indicator, Set.mem_inter_iff, hωH, true_and]
    simp only [hg]
    rw [hcount, ENNReal.le_div_iff_mul_le (Or.inl hn0) (Or.inl hntop)]
    have := ENNReal.ofReal_le_ofReal (hR n hnR)
    rwa [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at this
  have := le_liminf_of_le (by isBoundedDefault) hev
  rw [h0] at this
  exact absurd (le_antisymm this zero_le) (ENNReal.ofReal_pos.mpr hc).ne'

theorem flipLemma_of_pos (d : ℕ) [NeZero d] (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) : FlipLemma d p := by
  intro H hH hyp
  set H' := toMeasurable (latticeBondLaw d p) H with hH'
  have hae : H' =ᵐ[latticeBondLaw d p] H := hH.toMeasurable_ae_eq
  have hstab := flipStable_of_pos d p hp0 hp1 {ω | ω ∈ H' ↔ ω ∈ H}
    (by filter_upwards [hae.mem_iff] with ω h using h)
  rw [← measure_congr hae]
  refine measure_eq_zero_of_leaveCount d p hp0 hp1 H' (measurableSet_toMeasurable _ _) ?_
  filter_upwards [hyp, hstab, hae.mem_iff] with ω h hs hm hω
  have hcount : ∀ R : ℝ, leaveCount H' ω R = leaveCount H ω R := by
    intro R
    unfold leaveCount
    congr 1
    ext a
    exact and_congr_right fun _ => not_congr (hs (dirBond a.1 a.2))
  simp only [hcount]
  exact h (hm.mp hω)

/-- Piece S7. -/
theorem flipLemma (d : ℕ) [NeZero d] (p : unitInterval) (hpc : criticalProbability d < (p : ℝ))
    (hp1 : (p : ℝ) < 1) : FlipLemma d p :=
  flipLemma_of_pos d p ((criticalProbability_nonneg d).trans_lt hpc) hp1

end RigidityDecay
