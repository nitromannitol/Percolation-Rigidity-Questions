import RapidDecay.Pieces
import LatticeProb.Prob.BernoulliFiniteFlip

/-!
# Changing one bond

A change of one bond multiplies probabilities by at most a constant that does not depend on the
bond. Hence a property of almost every configuration survives every such change.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace RigidityDecay

open LatticeProb.Percolation LatticeProb

variable {d : ℕ}

theorem flipBond_eq_flip (ω : Configuration d) (b : Bond d) :
    flipBond ω b = BernoulliFiniteFlip.flip {b} ω := by
  classical
  funext b'
  by_cases h : b' = b <;> simp [flipBond, BernoulliFiniteFlip.flip_apply, h]

theorem measurable_flipBond (b : Bond d) : Measurable fun ω : Configuration d => flipBond ω b := by
  have h : (fun ω : Configuration d => flipBond ω b) = BernoulliFiniteFlip.flip {b} :=
    funext fun ω => flipBond_eq_flip ω b
  rw [h]
  exact BernoulliFiniteFlip.measurable_flip _

/-- The change of one bond increases the probability of an event at most by a constant factor,
the same for every bond. -/
theorem exists_flipBond_measure_le (d : ℕ) (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ b : Bond d, ∀ S : Set (Configuration d), MeasurableSet S →
      latticeBondLaw d p ((fun ω => flipBond ω b) ⁻¹' S) ≤ C * latticeBondLaw d p S := by
  classical
  set m : ℝ≥0∞ := ENNReal.ofReal (min (p : ℝ) (1 - p)) with hm
  have hm0 : m ≠ 0 := by
    rw [hm, Ne, ENNReal.ofReal_eq_zero, not_le]
    exact lt_min hp0 (sub_pos.mpr hp1)
  have hmtop : m ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨m⁻¹, ENNReal.inv_ne_top.mpr hm0, fun b S hS => ?_⟩
  set F : Finset (Bond d) := {b} with hF
  set ν := BernoulliFiniteFlip.patchLaw F p with hν
  set τ := BernoulliFiniteFlip.patchLaw {i // i ∉ F} p with hτ
  set e := BernoulliFiniteFlip.split F with he
  set f : (F → Bool) → (F → Bool) := BernoulliFiniteFlip.flip Finset.univ with hf
  set M := e.symm ⁻¹' S with hMdef
  have hM : MeasurableSet M := hS.preimage e.symm.measurable
  have hfm : Measurable f := BernoulliFiniteFlip.measurable_flip _
  have hsing : ∀ η : F → Bool, m ≤ ν {η} := by
    intro η
    have : Unique F :=
      { default := ⟨b, Finset.mem_singleton_self b⟩
        uniq := fun a => Subtype.ext (Finset.mem_singleton.mp a.2) }
    rw [hν, BernoulliFiniteFlip.patchLaw, Measure.infinitePi_singleton_of_fintype,
      Fintype.prod_unique, hm]
    cases η default
    · rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
      simp [bernoulliMeasure_apply p (measurableSet_singleton _)]
    · rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
      simp [bernoulliMeasure_apply p (measurableSet_singleton _)]
  have hle : ν.map f ≤ m⁻¹ • ν := by
    refine Measure.le_iff.mpr fun s _ => ?_
    have hs : s = ↑s.toFinite.toFinset := s.toFinite.coe_toFinset.symm
    rw [Measure.map_apply hfm s.toFinite.measurableSet, Measure.smul_apply, smul_eq_mul, hs,
      ← sum_measure_preimage_singleton _ fun _ _ => (Set.toFinite _).measurableSet,
      ← sum_measure_singleton, Finset.mul_sum]
    refine Finset.sum_le_sum fun η _ => ?_
    calc ν (f ⁻¹' {η}) ≤ 1 := prob_le_one
      _ = m⁻¹ * m := (ENNReal.inv_mul_cancel hm0 hmtop).symm
      _ ≤ m⁻¹ * ν {η} := mul_le_mul_right (hsing η) _
  have htransport : ∀ B, MeasurableSet B → latticeBondLaw d p (e ⁻¹' B) = (ν.prod τ) B := by
    intro B hB
    rw [← Measure.map_apply e.measurable hB, hν, hτ, he]
    exact congrArg (fun κ => κ B) (BernoulliFiniteFlip.split_law F p)
  have hpre : (fun ω => flipBond ω b) ⁻¹' S = e ⁻¹' (Prod.map f id ⁻¹' M) := by
    ext ω
    have hcomm : Prod.map f id (e ω) = e (flipBond ω b) := by
      rw [flipBond_eq_flip]
      exact (BernoulliFiniteFlip.split_flip F ω).symm
    simp only [Set.mem_preimage, hcomm, hMdef, MeasurableEquiv.symm_apply_apply]
  have hself : S = e ⁻¹' M := by
    ext ω
    simp only [hMdef, Set.mem_preimage, MeasurableEquiv.symm_apply_apply]
  have hT : Measurable (Prod.map f (id : ({i // i ∉ F} → Bool) → _)) := hfm.prodMap measurable_id
  calc latticeBondLaw d p ((fun ω => flipBond ω b) ⁻¹' S)
      = (ν.prod τ) (Prod.map f id ⁻¹' M) := by rw [hpre, htransport _ (hM.preimage hT)]
    _ = ((ν.map f).prod τ) M := by
        rw [← Measure.map_apply hT hM, ← Measure.map_prod_map ν τ hfm measurable_id,
          Measure.map_id]
    _ ≤ m⁻¹ * (ν.prod τ) M := by
        rw [Measure.prod_apply hM, Measure.prod_apply hM, ← smul_eq_mul,
          ← lintegral_smul_measure]
        exact lintegral_mono' hle le_rfl
    _ = m⁻¹ * latticeBondLaw d p S := by rw [← htransport M hM, ← hself]

theorem flipStable_of_pos (d : ℕ) [NeZero d] (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) : FlipStable d p := by
  intro A hA
  rw [ae_all_iff]
  intro b
  obtain ⟨C, -, hC⟩ := exists_flipBond_measure_le d p hp0 hp1
  rw [ae_iff] at hA ⊢
  set N := toMeasurable (latticeBondLaw d p) {ω | ω ∉ A} with hNdef
  have hN : latticeBondLaw d p N = 0 := by rw [hNdef, measure_toMeasurable]; exact hA
  have h0 : latticeBondLaw d p ((fun ω => flipBond ω b) ⁻¹' N) = 0 :=
    le_antisymm ((hC b N (measurableSet_toMeasurable _ _)).trans (by rw [hN, mul_zero])) zero_le
  refine measure_mono_null (fun ω hω => ?_) h0
  have hsub : {η : Configuration d | η ∉ A} ⊆ N := subset_toMeasurable _ _
  exact hsub (show flipBond ω b ∉ A from hω)

/-- Piece S1. -/
theorem flipStable (d : ℕ) [NeZero d] (p : unitInterval) (hpc : criticalProbability d < (p : ℝ))
    (hp1 : (p : ℝ) < 1) : FlipStable d p :=
  flipStable_of_pos d p ((criticalProbability_nonneg d).trans_lt hpc) hp1

end RigidityDecay
