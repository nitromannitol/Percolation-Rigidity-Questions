/-
`ScalesSmall` (the lemma on the scales): the estimates hold about every vertex of the large
ball with high probability. Derived from `EstimatesTailOrigin` by translation and the union bound.
-/
import RapidDecay.EstimatesTranslate

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory
open scoped Classical Topology ENNReal

namespace RigidityDecay

open LatticeProb.Percolation Rigidity.Proofs.Regularity

/-- A quadratic in the logarithm in the exponent beats every power. -/
theorem tendsto_pow_mul_exp_neg_log_sq (k : ℕ) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ k * Real.exp (-(c * Real.log (2 + n) ^ 2))) atTop (𝓝 0) := by
  have hL : Tendsto (fun n : ℕ => Real.log (2 + n)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left atTop 2 tendsto_natCast_atTop_atTop)
  have hexp : Tendsto (fun n : ℕ => (k : ℝ) * Real.log (2 + n) - c * Real.log (2 + n) ^ 2)
      atTop atBot := by
    refine tendsto_atBot_mono' atTop ?_ (tendsto_neg_atTop_atBot.comp hL)
    filter_upwards [hL.eventually_ge_atTop (((k : ℝ) + 1) / c),
      hL.eventually_ge_atTop 0] with n hn hn0
    rw [div_le_iff₀ hc] at hn
    have := mul_le_mul_of_nonneg_left hn hn0
    simp only [Function.comp_apply]
    nlinarith
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) (Real.tendsto_exp_atBot.comp hexp)
  have h2 : (0 : ℝ) < 2 + n := by positivity
  have hpow : (n : ℝ) ^ k ≤ Real.exp ((k : ℝ) * Real.log (2 + n)) := by
    rw [Real.exp_nat_mul, Real.exp_log h2]
    exact pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) k
  simp only [Function.comp_apply]
  rw [sub_eq_add_neg, Real.exp_add]
  exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le

/-- `ScalesSmall` from the tail at the origin. -/
theorem scalesSmall_of (d : ℕ) [NeZero d] (hd : 3 ≤ d) (p : unitInterval)
    (htail : EstimatesTailOrigin d p) : ScalesSmall d p := by
  intro m
  obtain ⟨δ, K, κ, s, θ, hδ, hK, hκ, hs, hθ, htl⟩ := htail m
  refine ⟨2 / s, δ, K, κ, div_pos two_pos hs, hδ, hK, hκ, ?_⟩
  set c : ℝ := (θ ^ s)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.mpr (Real.rpow_pos_of_pos hθ s)
  have hbound : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((n : ℝ) ^ d) * latticeBondLaw d p {ω | ¬ GoodAt m (2 / s) δ K κ n ω}
        ≤ ENNReal.ofReal (30 ^ d * θ *
            ((n : ℝ) ^ (2 * d) * Real.exp (-(c * Real.log (2 + n) ^ 2)))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hL1 : 1 ≤ Real.log (2 + n) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      exact Real.exp_one_lt_three.le.trans (by linarith)
    have hL0 : 0 < Real.log (2 + n) := by linarith
    set T := scaleT (2 / s) n with hT
    have hT1 : 1 ≤ T := Real.one_le_rpow hL1 (div_pos two_pos hs).le
    have hT0 : 0 < T := by linarith
    have hTs : (T / θ) ^ s = c * Real.log (2 + n) ^ 2 := by
      have h1 : T ^ s = Real.log (2 + n) ^ 2 := by
        rw [hT]
        unfold scaleT
        rw [← Real.rpow_mul hL0.le, div_mul_cancel₀ 2 hs.ne', Real.rpow_two]
      rw [Real.div_rpow hT0.le hθ.le, h1, hc, div_eq_inv_mul]
    set B : Set (Configuration d) := {ω | ¬ ∃ h : HasUniqueInfiniteOpenComponent ω,
      EstimatesAt (uniqueInfiniteComponent h) m δ K κ 0 T} with hB
    set Z : Finset (Vertex d) :=
      (finite_latticeEuclideanBall (0 : Vertex d) (10 * n)).toFinset with hZ
    have hmemZ : ∀ z : Vertex d, z ∈ Z ↔ vdist z 0 < 10 * n := fun z =>
      Set.Finite.mem_toFinset _
    have hsub : {ω | ¬ GoodAt m (2 / s) δ K κ n ω}
        ⊆ ⋃ z ∈ Z, configurationTranslation (-z) ⁻¹' B := by
      intro ω hω
      by_contra hcon
      have hgood : ∀ z ∈ Z, ∃ h : HasUniqueInfiniteOpenComponent (configurationTranslation (-z) ω),
          EstimatesAt (uniqueInfiniteComponent h) m δ K κ 0 T :=
        fun z hz => by_contra fun h => hcon (Set.mem_biUnion (x := z) hz h)
      have h0 : (0 : Vertex d) ∈ Z := by
        rw [hmemZ, vdist_self']
        linarith
      obtain ⟨h0', _⟩ := hgood 0 h0
      have h : HasUniqueInfiniteOpenComponent ω :=
        (hasUniqueInfiniteOpenComponent_translation_iff (-0) ω).mp h0'
      refine hω ⟨h, fun z hz => ?_⟩
      obtain ⟨h', hest⟩ := hgood z ((hmemZ z).mpr hz)
      exact EstimatesTranslate_holds d hd ω z h h' m δ K κ T hκ hT0 hest
    have hcard : (Z.card : ℝ) ≤ (30 * n) ^ d := by
      have h := cardLeOfVdistLt d 0 (10 * n) (by linarith) Z fun z hz => (hmemZ z).mp hz
      refine h.trans (le_of_eq ?_)
      ring
    have hmeas : latticeBondLaw d p {ω | ¬ GoodAt m (2 / s) δ K κ n ω}
        ≤ Z.card * ENNReal.ofReal (θ * Real.exp (-(T / θ) ^ s)) := by
      refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun z _ => ?_
      exact ((measurePreserving_configurationTranslation p (-z)).measure_preimage_le B).trans
        (htl T hT1)
    refine (mul_le_mul_right hmeas _).trans ?_
    rw [← ENNReal.ofReal_natCast Z.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hTs]
    have h1 : (n : ℝ) ^ d * Z.card ≤ 30 ^ d * (n : ℝ) ^ (2 * d) := by
      refine (mul_le_mul_of_nonneg_left hcard (by positivity)).trans (le_of_eq ?_)
      rw [two_mul, pow_add, mul_pow]
      ring
    have h2 := mul_le_mul_of_nonneg_right h1
      (mul_nonneg hθ.le (Real.exp_pos (-(c * Real.log (2 + n) ^ 2))).le)
    refine le_of_eq_of_le (mul_assoc _ _ _).symm (h2.trans_eq ?_)
    ring
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (30 ^ d * θ *
      ((n : ℝ) ^ (2 * d) * Real.exp (-(c * Real.log (2 + n) ^ 2))))) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal
      ((tendsto_pow_mul_exp_neg_log_sq (2 * d) c hc0).const_mul (30 ^ d * θ))
    rwa [mul_zero, ENNReal.ofReal_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) hbound

end RigidityDecay

#print axioms RigidityDecay.scalesSmall_of
