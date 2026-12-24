import IntegerRigidity.Translate

/-!
Averaging over the translates: the probability that the toggled event and the dipole event both
happen at a point is small. For Problem 1.4.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped BigOperators

namespace IntegerRigidity.CutR

open LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Corrector.GeneralDim

theorem averageBound_holds : AverageBound := by
  intro hEM hCB hGrad hCount d _ p hs
  classical
  have hd : 2 ≤ d := hs.1
  have hd0 : (0 : ℝ) < d := by
    have : 0 < d := by omega
    exact_mod_cast this
  refine ⟨5 ^ d * 48 * d * 3 ^ (d - 1), by positivity, ?_⟩
  intro K P A C hP κ j N L r R hr hR hL
  set μ := latticeBondLaw d p with hμ
  set t : ℝ := (2 * (K : ℝ) + 1) ^ d + R ^ 3 with ht
  set E : Vertex d → Set (Configuration d) := fun x =>
    toggledEvent K P κ j x (2 * L - N) ∩ {ω | dipoleEvent ω K P x j r R} with hE
  change μ (E 0) ≤ _
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le one_pos hR
  have ht0 : 0 < t := by positivity
  have hEm : ∀ x, NullMeasurableSet (E x) μ := fun x =>
    (hEM d p hs K P κ j x (2 * L - N) r R).1.inter (hEM d p hs K P κ j x (2 * L - N) r R).2
  -- every translate is at least as likely
  have htr : ∀ x, μ (E 0) ≤ μ (E x) := by
    intro x
    refine law_le_of_translate p x _ _ ?_
    filter_upwards [(hGrad d p hs).2.1 x] with ω hω hmem
    have h1 := toggled_translate x hω hmem.1
    have h2 := dipole_translate x hmem.2
    rw [zero_add] at h1 h2
    exact ⟨h1, h2⟩
  -- the constant functions are the only sublinear ones, almost surely
  have hsub : ∀ᵐ ω ∂μ, SublinearConst ω := by
    filter_upwards [hCB d p hs] with ω hω
    set e₀ : Bond d := bondOfAdjacent
      (show (nearestNeighborGraph d).Adj (0 : Vertex d) (0 + Pi.single j 1) from
        ⟨j, Or.inl rfl⟩)
    have h := (hω e₀ (ω e₀)).2
    have h1 : setBond e₀ (ω e₀) ω = ω := by
      unfold setBond
      exact Function.update_eq_self _ _
    rwa [h1] at h
  set Q : Finset (Vertex d) := Fintype.piFinset fun _ : Fin d =>
    Finset.Icc (-((L / 2 : ℕ) : ℤ)) ((L / 2 : ℕ) : ℤ) with hQ
  have hQmem : ∀ x : Vertex d, x ∈ Q ↔ x ∈ cube (0 : Vertex d) (L / 2) := by
    intro x
    rw [hQ, Fintype.mem_piFinset]
    refine forall_congr' fun k => ?_
    rw [Finset.mem_Icc, Pi.zero_apply, sub_zero, abs_le]
  have hQcard : Q.card = (2 * (L / 2) + 1) ^ d := by
    rw [hQ, Fintype.card_piFinset]
    have h1 : (Finset.Icc (-((L / 2 : ℕ) : ℤ)) ((L / 2 : ℕ) : ℤ)).card = 2 * (L / 2) + 1 := by
      rw [Int.card_Icc]
      omega
    rw [Finset.prod_const, h1, Finset.card_univ, Fintype.card_fin]
  set B : ℕ := (4 * r + 1) ^ d * ⌊48 * (d : ℝ) * (2 * (L : ℝ) + 1) ^ (d - 1) * t⌋₊ with hB
  -- the average
  have hsum : ∑ x ∈ Q, μ (E x) ≤ (B : ENNReal) := by
    have h1 : ∀ x, μ (E x) = ∫⁻ ω, (toMeasurable μ (E x)).indicator 1 ω ∂μ := by
      intro x
      rw [lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]
    rw [Finset.sum_congr rfl fun x _ => h1 x, ← lintegral_finsetSum _ fun x _ =>
      (measurable_one.indicator (measurableSet_toMeasurable _ _))]
    have h2 : ∀ᵐ ω ∂μ, ∑ x ∈ Q, (toMeasurable μ (E x)).indicator (1 : Configuration d → ENNReal) ω
        ≤ (B : ENNReal) := by
      have h3 : ∀ᵐ ω ∂μ, ∀ x ∈ Q, (ω ∈ toMeasurable μ (E x) ↔ ω ∈ E x) := by
        rw [Q.eventually_all]
        intro x _
        filter_upwards [(hEm x).toMeasurable_ae_eq] with ω hω
        exact iff_of_eq hω
      filter_upwards [h3, hsub] with ω hω hsl
      have h4 : ∑ x ∈ Q, (toMeasurable μ (E x)).indicator (1 : Configuration d → ENNReal) ω
          = ((Q.filter fun x => ω ∈ E x).card : ENNReal) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        by_cases hm : ω ∈ E x
        · rw [Set.indicator_of_mem ((hω x hx).2 hm), if_pos hm]
          simp
        · rw [Set.indicator_of_notMem (fun hc => hm ((hω x hx).1 hc)), if_neg hm]
          simp
      rw [h4]
      have h5 := hCount d hd ω hsl K P A C hP κ j N L r R hr hR hL
      have h6 : {x : Vertex d | x ∈ cube (0 : Vertex d) (L / 2) ∧
          ω ∈ toggledEvent K P κ j x (2 * L - N) ∧ dipoleEvent ω K P x j r R}
          = ((Q.filter fun x => ω ∈ E x : Finset (Vertex d)) : Set (Vertex d)) := by
        ext x
        rw [Finset.coe_filter]
        exact and_congr (hQmem x).symm Iff.rfl
      rw [h6, Set.ncard_coe_finset] at h5
      exact Nat.cast_le.2 h5
    refine (lintegral_mono_ae h2).trans (le_of_eq ?_)
    rw [lintegral_const, measure_univ, mul_one]
  have hmain : (Q.card : ENNReal) * μ (E 0) ≤ (B : ENNReal) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum fun x _ => htr x).trans hsum
  -- the arithmetic
  have hr1 : (1 : ℝ) ≤ r := by
    have : 1 ≤ r := by omega
    exact_mod_cast this
  have hL1 : (1 : ℝ) ≤ L := by
    have : 1 ≤ L := by omega
    exact_mod_cast this
  have hQL : (L : ℝ) ^ d ≤ (Q.card : ℝ) := by
    rw [hQcard]
    have h1 : L ≤ 2 * (L / 2) + 1 := by omega
    exact_mod_cast Nat.pow_le_pow_left h1 d
  have hBr : (B : ℝ) ≤ (5 * (r : ℝ)) ^ d * (48 * d * (3 * (L : ℝ)) ^ (d - 1) * t) := by
    rw [hB, Nat.cast_mul, Nat.cast_pow]
    refine mul_le_mul ?_ ?_ (Nat.cast_nonneg _) (by positivity)
    · refine pow_le_pow_left₀ (by positivity) ?_ d
      push_cast
      linarith
    · refine (Nat.floor_le (by positivity)).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) ht0.le
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hfinal : (B : ℝ) / Q.card
      ≤ 5 ^ d * 48 * d * 3 ^ (d - 1) * (r : ℝ) ^ d * t / L := by
    have hQ0 : (0 : ℝ) < Q.card := lt_of_lt_of_le (by positivity) hQL
    have hpow : (L : ℝ) ^ d = (L : ℝ) ^ (d - 1) * L := by
      rw [← pow_succ]
      congr 1
      omega
    rw [div_le_div_iff₀ hQ0 (by positivity)]
    refine (mul_le_mul_of_nonneg_right hBr (by positivity)).trans ?_
    have h1 : (5 * (r : ℝ)) ^ d * (48 * d * (3 * (L : ℝ)) ^ (d - 1) * t) * L
        = 5 ^ d * 48 * d * 3 ^ (d - 1) * (r : ℝ) ^ d * t * (L : ℝ) ^ d := by
      rw [mul_pow, mul_pow, hpow]
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left hQL (by positivity)
  have hQ0 : (Q.card : ENNReal) ≠ 0 := by
    rw [hQcard]
    exact_mod_cast (pow_pos (Nat.succ_pos _) d).ne'
  have h1 : μ (E 0) ≤ (B : ENNReal) / (Q.card : ENNReal) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hQ0) (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
    exact hmain
  refine h1.trans ?_
  have hQr : (0 : ℝ) < Q.card := lt_of_lt_of_le (by positivity) hQL
  rw [← ENNReal.ofReal_natCast B, ← ENNReal.ofReal_natCast Q.card,
    ← ENNReal.ofReal_div_of_pos hQr]
  exact ENNReal.ofReal_le_ofReal hfinal

end IntegerRigidity.CutR
