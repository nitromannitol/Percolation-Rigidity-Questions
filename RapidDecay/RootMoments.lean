/-
`OrthogonalNull` follows from the pieces of PiecesMoments.lean. Nothing is assumed here
except pieces, which appear as hypotheses.
-/
import RapidDecay.PiecesMoments
import RapidDecay.FlipLemma
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology Classical ENNReal

namespace RigidityDecay

open LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d}

/-! ### Counts of directed bonds -/

theorem bondsWith_subset (C : OpenComponent ω) (n : ℕ) (Q : C × C → Prop) :
    bondsWith C (n : ℝ) Q ⊆ ↑(ballBonds d n) := fun a ha =>
  Finset.mem_coe.2 ((mem_ballBonds n a).2 ha.1)

theorem bondsWith_finite (C : OpenComponent ω) (n : ℕ) (Q : C × C → Prop) :
    (bondsWith C (n : ℝ) Q).Finite :=
  (ballBonds d n).finite_toSet.subset (bondsWith_subset C n Q)

/-! ### One configuration -/

/-- What holds for almost every configuration, also after one bond has been changed. -/
def Regular (ω : Configuration d) : Prop :=
  HasUniqueInfiniteOpenComponent ω ∧ ∀ h : HasUniqueInfiniteOpenComponent ω,
    PlanesAt (uniqueInfiniteComponent h) ∧
    ∀ f : uniqueInfiniteComponent h → ℝ, (Function.support f).Finite →
      ∃ u, IsPotential (uniqueInfiniteComponent h) f u

theorem exists_coordinates (h : HasUniqueInfiniteOpenComponent ω)
    (hP : PlanesAt (uniqueInfiniteComponent h)) :
    ∃ Φ, IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ := by
  obtain ⟨o, ho⟩ := (uniqueInfiniteComponent h).nonempty_supp
  have h1 : ∀ i : Fin d, ∃ u, IsCorrectedPlane (uniqueInfiniteComponent h) (Pi.single i 1) u :=
    fun i => (hP.1 (Pi.single i 1) ⟨o, ho⟩).exists.imp fun u hu => hu.1
  choose Φ hΦ using h1
  exact ⟨Φ, hΦ⟩

/-- An open bond of the path becomes, when it is closed, a blocked and steep closed bond. -/
theorem flip_mem_blockedEvent (hF : FlipBlocked d) (h : HasUniqueInfiniteOpenComponent ω)
    (hreg : Regular ω) (hflip : ∀ b : Bond d, Regular (flipBond ω b))
    (Φ : Fin d → uniqueInfiniteComponent h → ℝ)
    (hΦ : IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ) {t : ℝ} (ht : 0 < t)
    (m : ℕ) (D : Finset (Vertex d)) (hD : ∀ z ∈ D, z ∈ (uniqueInfiniteComponent h).supp)
    (f : Vertex d → ℝ) (hf : ∀ x, x ∉ D → f x = 0)
    (horth : ∀ q ∈ harmonicGrowthSpace (uniqueInfiniteComponent h) m,
      (∑ᶠ x : uniqueInfiniteComponent h, f x.val * q x) = 0)
    (u : uniqueInfiniteComponent h → ℝ)
    (hu : IsPotential (uniqueInfiniteComponent h) (fun x => f x.val) u) (R : ℝ)
    (a : Vertex d × Fin d)
    (ha : a ∈ bondsWith (uniqueInfiniteComponent h) R fun e =>
      (componentGraph (uniqueInfiniteComponent h)).Adj e.1 e.2 ∧ u e.1 ≠ u e.2 ∧ Steep Φ t e) :
    flipBond ω (dirBond a.1 a.2) ∈ blockedEvent m t D a := by
  obtain ⟨x, i⟩ := a
  obtain ⟨-, e, he1, he2, hadj, hue, hst⟩ := ha
  dsimp only at he1 he2 ⊢
  subst he1
  have hadj' : (openGraph ω).Adj e.1.val e.2.val := hadj
  have hbond : ω (dirBond e.1.val i) = true := by
    have h1 := hadj'
    rw [he2] at h1
    obtain ⟨hlat, ho⟩ := h1
    exact ho
  obtain ⟨h', hr'⟩ := hflip (dirBond e.1.val i)
  obtain ⟨e', h1, h2, h3, h4⟩ := hF ω h e i hadj' he2 h' (hreg.2 h).1 (hr' h').1 (hr' h').2 Φ hΦ
    t ht hst m D f u hD hf horth hu hue
  refine ⟨by simp [flipBond, hbond], h', e', h1, ?_, h3, h4⟩
  rw [h2, he2]

/-! ### The measure estimate at one radius -/

theorem measure_momentEvent_le [NeZero d] (p : unitInterval) (D : Finset (Vertex d)) (m : ℕ)
    (t : ℝ) (Cf : ℝ≥0∞)
    (hCf : ∀ b : Bond d, ∀ S : Set (Configuration d), MeasurableSet S →
      latticeBondLaw d p ((fun ω => flipBond ω b) ⁻¹' S) ≤ Cf * latticeBondLaw d p S)
    (hmeas : ∀ a : Vertex d × Fin d,
      NullMeasurableSet (blockedEvent m t D a) (latticeBondLaw d p))
    (n : ℕ) (Bad H : Set (Configuration d)) (k L : ℝ) (hk : 0 < k)
    (hpath : ∀ᵐ ω ∂latticeBondLaw d p, ω ∈ H → ω ∉ Bad →
      k ≤ (((ballBonds d n).filter fun a =>
        flipBond ω (dirBond a.1 a.2) ∈ blockedEvent m t D a).card : ℝ))
    (hcount : ∀ᵐ ω ∂latticeBondLaw d p, ω ∉ Bad →
      (((ballBonds d n).filter fun a => ω ∈ blockedEvent m t D a).card : ℝ) ≤ L) :
    latticeBondLaw d p H ≤ (1 + Cf * (ballBonds d n).card) * latticeBondLaw d p Bad +
      Cf * (ENNReal.ofReal L / ENNReal.ofReal k) := by
  set μ := latticeBondLaw d p with hμ
  set B' := toMeasurable μ Bad with hB'
  have hB'm : MeasurableSet B' := measurableSet_toMeasurable _ _
  have hB'μ : μ B' = μ Bad := measure_toMeasurable _
  have hsub : Bad ⊆ B' := subset_toMeasurable _ _
  -- measurable versions of the blocked events
  set E : Vertex d × Fin d → Set (Configuration d) :=
    fun a => toMeasurable μ (blockedEvent m t D a) with hE
  have hEm : ∀ a, MeasurableSet (E a) := fun a => measurableSet_toMeasurable _ _
  have hEs : ∀ a, blockedEvent m t D a ⊆ E a := fun a => subset_toMeasurable _ _
  have hEae : ∀ᵐ ω ∂μ, ∀ a, ω ∈ E a ↔ ω ∈ blockedEvent m t D a := by
    rw [ae_all_iff]
    exact fun a => (hmeas a).toMeasurable_ae_eq.mem_iff
  have hS : ∀ a, MeasurableSet (E a \ B') := fun a => (hEm a).diff hB'm
  -- the mean number of blocked bonds
  have hsum : ∑ a ∈ ballBonds d n, μ (E a \ B') ≤ ENNReal.ofReal L := by
    calc ∑ a ∈ ballBonds d n, μ (E a \ B')
        = ∑ a ∈ ballBonds d n, ∫⁻ ω, (E a \ B').indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [lintegral_indicator_const (hS a), one_mul]
      _ = ∫⁻ ω, ∑ a ∈ ballBonds d n, (E a \ B').indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ := by
          rw [lintegral_finsetSum]
          exact fun a _ => measurable_const.indicator (hS a)
      _ ≤ ∫⁻ _, ENNReal.ofReal L ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hEae, hcount] with ω h1 h2
          by_cases hω : ω ∈ B'
          · refine le_trans (le_of_eq ?_) zero_le
            exact Finset.sum_eq_zero fun a _ => Set.indicator_of_notMem (fun h => h.2 hω) _
          · have h3 := h2 fun h => hω (hsub h)
            have h4 : ∑ a ∈ ballBonds d n, (E a \ B').indicator (fun _ => (1 : ℝ≥0∞)) ω
                = (((ballBonds d n).filter fun a => ω ∈ blockedEvent m t D a).card : ℝ≥0∞) := by
              rw [Finset.card_filter]
              push_cast
              refine Finset.sum_congr rfl fun a _ => ?_
              by_cases ha : ω ∈ blockedEvent m t D a
              · rw [if_pos ha, Set.indicator_of_mem]
                exact ⟨(h1 a).2 ha, hω⟩
              · rw [if_neg ha, Set.indicator_of_notMem]
                exact fun h => ha ((h1 a).1 h.1)
            rw [h4, ← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal h3
      _ = ENNReal.ofReal L := by rw [lintegral_const, measure_univ, mul_one]
  -- the number of bonds whose closing gives a blocked bond
  set N : Configuration d → ℝ≥0∞ := fun ω => ∑ a ∈ ballBonds d n,
    ((fun η => flipBond η (dirBond a.1 a.2)) ⁻¹' (E a \ B')).indicator (fun _ => (1 : ℝ≥0∞)) ω
    with hN
  have hpre : ∀ a : Vertex d × Fin d,
      MeasurableSet ((fun η => flipBond η (dirBond a.1 a.2)) ⁻¹' (E a \ B')) :=
    fun a => measurable_flipBond _ (hS a)
  have hNm : Measurable N :=
    Finset.measurable_sum _ fun a _ => measurable_const.indicator (hpre a)
  have hNint : ∫⁻ ω, N ω ∂μ ≤ Cf * ENNReal.ofReal L := by
    calc ∫⁻ ω, N ω ∂μ = ∑ a ∈ ballBonds d n,
          μ ((fun η => flipBond η (dirBond a.1 a.2)) ⁻¹' (E a \ B')) := by
          rw [hN, lintegral_finsetSum]
          · refine Finset.sum_congr rfl fun a _ => ?_
            rw [lintegral_indicator_const (hpre a), one_mul]
          · exact fun a _ => measurable_const.indicator (hpre a)
      _ ≤ ∑ a ∈ ballBonds d n, Cf * μ (E a \ B') :=
          Finset.sum_le_sum fun a _ => hCf _ _ (hS a)
      _ ≤ Cf * ENNReal.ofReal L := by
          rw [← Finset.mul_sum]
          gcongr
  have hk0 : ENNReal.ofReal k ≠ 0 := by simpa using hk
  have hmarkov : μ {ω | ENNReal.ofReal k ≤ N ω} ≤ Cf * (ENNReal.ofReal L / ENNReal.ofReal k) := by
    refine (meas_ge_le_lintegral_div hNm.aemeasurable hk0 ENNReal.ofReal_ne_top).trans ?_
    rw [← mul_div_assoc]
    exact ENNReal.div_le_div_right hNint _
  -- the covering
  set U : Set (Configuration d) :=
    ⋃ a ∈ ballBonds d n, (fun η => flipBond η (dirBond a.1 a.2)) ⁻¹' B' with hU
  have hUμ : μ U ≤ Cf * (ballBonds d n).card * μ Bad := by
    calc μ U ≤ ∑ a ∈ ballBonds d n, μ ((fun η => flipBond η (dirBond a.1 a.2)) ⁻¹' B') :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _a ∈ ballBonds d n, Cf * μ B' := Finset.sum_le_sum fun a _ => hCf _ _ hB'm
      _ = Cf * (ballBonds d n).card * μ Bad := by
          rw [Finset.sum_const, nsmul_eq_mul, hB'μ]
          ring
  have hcover : ∀ᵐ ω ∂μ, ω ∈ H → ω ∈ (B' ∪ U) ∪ {ω | ENNReal.ofReal k ≤ N ω} := by
    filter_upwards [hpath] with ω h1 hH
    by_cases hω : ω ∈ B' ∪ U
    · exact Or.inl hω
    · right
      have hB : ω ∉ B' := fun h => hω (Or.inl h)
      have hUn : ∀ a ∈ ballBonds d n, flipBond ω (dirBond a.1 a.2) ∉ B' := fun a ha h =>
        hω (Or.inr (Set.mem_iUnion₂.2 ⟨a, ha, h⟩))
      have h2 := h1 hH fun h => hB (hsub h)
      have h3 : (((ballBonds d n).filter fun a =>
          flipBond ω (dirBond a.1 a.2) ∈ blockedEvent m t D a).card : ℝ≥0∞) ≤ N ω := by
        rw [Finset.card_filter]
        push_cast
        refine Finset.sum_le_sum fun a ha => ?_
        by_cases hb : flipBond ω (dirBond a.1 a.2) ∈ blockedEvent m t D a
        · rw [if_pos hb, Set.indicator_of_mem]
          exact ⟨hEs a hb, hUn a ha⟩
        · rw [if_neg hb]
          exact zero_le
      refine le_trans ?_ h3
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal h2
  calc μ H ≤ μ ((B' ∪ U) ∪ {ω | ENNReal.ofReal k ≤ N ω}) := measure_mono_ae hcover
    _ ≤ (μ B' + μ U) + μ {ω | ENNReal.ofReal k ≤ N ω} :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ (μ Bad + Cf * (ballBonds d n).card * μ Bad) +
          Cf * (ENNReal.ofReal L / ENNReal.ofReal k) :=
        add_le_add (add_le_add hB'μ.le hUμ) hmarkov
    _ = _ := by ring

/-! ### The limit -/

theorem tendsto_log_ratio (A B c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (Real.log (2 + (n : ℝ)) ^ B) /
      ENNReal.ofReal (c * n / scaleT A n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ (B + A) / x) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (B + A) one_pos).tendsto_div_nhds_zero
    simpa using h
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) + n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have h3 := (h1.comp h2).const_mul (3 / c)
  rw [mul_zero] at h3
  have h4 := ENNReal.tendsto_ofReal h3
  rw [ENNReal.ofReal_zero] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log (2 + (n : ℝ)) := Real.log_pos (by linarith)
  have hT : 0 < scaleT A n := Real.rpow_pos_of_pos hlog _
  have hk : 0 < c * n / scaleT A n := by positivity
  rw [← ENNReal.ofReal_div_of_pos hk]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : Real.log (2 + (n : ℝ)) ^ B / (c * n / scaleT A n) =
      Real.log (2 + (n : ℝ)) ^ (B + A) / (c * n) := by
    rw [Real.rpow_add hlog]
    unfold scaleT
    field_simp
  have h6 : 0 ≤ Real.log (2 + (n : ℝ)) ^ (B + A) := (Real.rpow_pos_of_pos hlog _).le
  rw [h5]
  simp only [Function.comp]
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have h7 : c * (2 + (n : ℝ)) ≤ 3 * (c * n) := by nlinarith
  calc Real.log (2 + (n : ℝ)) ^ (B + A) * (c * (2 + n))
      ≤ Real.log (2 + (n : ℝ)) ^ (B + A) * (3 * (c * n)) := mul_le_mul_of_nonneg_left h7 h6
    _ = _ := by ring

/-! ### Theorem 1.2 for a fixed set -/

theorem orthogonalNull_of_pieces (d : ℕ) [NeZero d] (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (hUC : UniqueCluster d p) (hPE : PotentialExists d p)
    (hPI : PlaneInput d p) (P : MomentPieces d p) : OrthogonalNull d p := by
  intro D _
  set μ := latticeBondLaw d p with hμ
  set m := D.card + 1 with hm
  have hm1 : 1 ≤ m := by omega
  have hDm : D.card < m := by omega
  obtain ⟨A, δ, K, κ, hA, hδ, hK, hκ, hlim⟩ := P.scales m
  obtain ⟨B, R₁, hinterp⟩ := P.interp m d A δ K κ hm1 hA hδ hK hκ
  obtain ⟨c, hc, hpath⟩ := P.path m A δ K κ hA hδ hK hκ
  obtain ⟨R₂, hpath⟩ := hpath D
  obtain ⟨Cf, hCf, hflip⟩ := exists_flipBond_measure_le d p hp0 hp1
  have hreg : ∀ᵐ ω ∂μ, ω ∈ {ω : Configuration d | Regular ω} := by
    filter_upwards [hUC, hPE, hPI] with ω h1 h2 h3
    exact ⟨h1, fun h => ⟨h3 h, h2 h⟩⟩
  have hregf := flipStable_of_pos d p hp0 hp1 _ hreg
  set Bad : ℕ → Set (Configuration d) := fun n => {ω | ¬ GoodAt m A δ K κ n ω} with hBad
  -- the estimate at one radius
  have key : ∀ᶠ n : ℕ in atTop, μ (momentEvent D) ≤
      (1 + Cf * (3 ^ d * d : ℕ)) * (ENNReal.ofReal ((n : ℝ) ^ d) * μ (Bad n)) +
        Cf * (ENNReal.ofReal (Real.log (2 + (n : ℝ)) ^ B) /
          ENNReal.ofReal (c * n / scaleT A n)) := by
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈R₁⌉₊, eventually_ge_atTop ⌈R₂⌉₊]
      with n hn hn1 hn2
    have hR1 : R₁ ≤ n := Nat.ceil_le.1 hn1
    have hR2 : R₂ ≤ n := Nat.ceil_le.1 hn2
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog : 0 < Real.log (2 + (n : ℝ)) := Real.log_pos (by linarith)
    have hT : 0 < scaleT A n := Real.rpow_pos_of_pos hlog _
    have ht : 0 < (scaleT A n ^ d)⁻¹ := by positivity
    have hk : 0 < c * n / scaleT A n := by positivity
    have h1 := measure_momentEvent_le p D m (scaleT A n ^ d)⁻¹ Cf hflip (P.measurable m _ D) n
      (Bad n) (momentEvent D) (c * n / scaleT A n) (Real.log (2 + (n : ℝ)) ^ B) hk ?_ ?_
    · refine h1.trans (add_le_add_left ?_ _)
      have h2 : ((ballBonds d n).card : ℝ≥0∞) ≤ (3 ^ d * d : ℕ) * ENNReal.ofReal ((n : ℝ) ^ d) := by
        have h3 := card_ballBonds_le (d := d) n hn
        have h4 : ENNReal.ofReal ((n : ℝ) ^ d) = ((n ^ d : ℕ) : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_natCast]
          push_cast
          rfl
        rw [h4]
        exact_mod_cast h3
      have h5 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((n : ℝ) ^ d) := by
        rw [ENNReal.one_le_ofReal]
        exact one_le_pow₀ hnr
      calc (1 + Cf * (ballBonds d n).card) * μ (Bad n)
          ≤ (ENNReal.ofReal ((n : ℝ) ^ d) +
              Cf * ((3 ^ d * d : ℕ) * ENNReal.ofReal ((n : ℝ) ^ d))) * μ (Bad n) := by
            gcongr
        _ = _ := by ring
    · filter_upwards [hreg, hregf] with ω hω hωf hH hgood
      obtain ⟨h, hD, f, hf, horth, u, hu, hinf⟩ := hH
      obtain ⟨h', hest⟩ := not_not.1 hgood
      obtain ⟨Φ, hΦ⟩ := exists_coordinates h (hω.2 h).1
      have h2 := hpath n hR2 ω (uniqueInfiniteComponent h) Φ hΦ hest (fun x => f x.val) u
        (fun x hx => by by_contra hxD; exact hx (hf _ hxD)) hu hinf
      refine h2.trans ?_
      have h3 : bondsWith (uniqueInfiniteComponent h) (n : ℝ) (fun e =>
          (componentGraph (uniqueInfiniteComponent h)).Adj e.1 e.2 ∧ u e.1 ≠ u e.2 ∧
            Steep Φ (scaleT A n ^ d)⁻¹ e) ⊆
          ↑((ballBonds d n).filter fun a =>
            flipBond ω (dirBond a.1 a.2) ∈ blockedEvent m (scaleT A n ^ d)⁻¹ D a) := by
        intro a ha
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨bondsWith_subset _ n _ ha, flip_mem_blockedEvent P.flipBlocked h hω hωf Φ hΦ ht m D
          hD f hf horth u hu n a ha⟩
      have h4 := Set.ncard_le_ncard h3 (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset] at h4
      exact_mod_cast h4
    · filter_upwards [hreg] with ω hω hgood
      obtain ⟨h, hest⟩ := not_not.1 hgood
      obtain ⟨Φ, hΦ⟩ := exists_coordinates h (hω.2 h).1
      have h2 := hinterp n hR1 ω (uniqueInfiniteComponent h) Φ hΦ hest D hDm
      refine le_trans ?_ h2
      have h2n : (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) := by push_cast; rfl
      have hfin : (bondsWith (uniqueInfiniteComponent h) (2 * (n : ℝ)) fun e =>
          Steep Φ (scaleT A n ^ d)⁻¹ e ∧ Blocked (uniqueInfiniteComponent h) m D e).Finite := by
        rw [h2n]
        exact bondsWith_finite _ _ _
      have h3 : (↑((ballBonds d n).filter fun a => ω ∈ blockedEvent m (scaleT A n ^ d)⁻¹ D a) :
          Set (Vertex d × Fin d)) ⊆
          bondsWith (uniqueInfiniteComponent h) (2 * (n : ℝ)) fun e =>
            Steep Φ (scaleT A n ^ d)⁻¹ e ∧ Blocked (uniqueInfiniteComponent h) m D e := by
        intro a ha
        rw [Finset.mem_coe, Finset.mem_filter] at ha
        obtain ⟨ha1, -, h'', e, he1, he2, hst, hbl⟩ := ha
        have h5 : vdist a.1 0 < n := (mem_ballBonds n a).1 ha1
        exact ⟨by linarith, e, he1, he2, hst Φ hΦ, hbl⟩
      have h4 := Set.ncard_le_ncard h3 hfin
      rw [Set.ncard_coe_finset] at h4
      exact_mod_cast h4
  -- the limit
  have hc1 : (1 + Cf * (3 ^ d * d : ℕ) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top hCf (ENNReal.natCast_ne_top _)⟩
  have l1 := ENNReal.Tendsto.const_mul hlim (Or.inr hc1)
  have l2 := ENNReal.Tendsto.const_mul (tendsto_log_ratio A B c hc) (Or.inr hCf)
  have l3 := l1.add l2
  rw [mul_zero, mul_zero, add_zero] at l3
  have h0 : μ (momentEvent D) ≤ 0 := ge_of_tendsto l3 key
  have h1 : μ (momentEvent D) = 0 := le_antisymm h0 zero_le
  exact measure_eq_zero_iff_ae_notMem.1 h1

end RigidityDecay

#print axioms RigidityDecay.orthogonalNull_of_pieces
