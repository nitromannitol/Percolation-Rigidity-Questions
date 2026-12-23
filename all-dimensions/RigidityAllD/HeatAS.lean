import RigidityAllD.StatementsA

/-!
# The heat kernel bound holds almost surely

The estimate of Dario and Gu gives for each point `y` a random time `T y` with a stretched
exponential tail. A union bound over the lattice points with coordinates at most `100 R`, followed
by the Borel-Cantelli lemma along `R = 2^k`, shows that almost surely `T y < s(R)^2` at all these
points for all large dyadic `R`. This gives `HeatBound`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Topology Classical

namespace RigidityAllD

/-- `s(R)^2 = R^{7/4}`. -/
private lemma scale_sq_eq {R : ℕ} (hR : 0 < R) : scale R ^ 2 = (R : ℝ) ^ (7 / 4 : ℝ) := by
  have h0 : (0 : ℝ) < R := by exact_mod_cast hR
  have h1 : scale R = (R : ℝ) ^ (7 / 8 : ℝ) := by
    unfold scale tau
    rw [show (7 / 8 : ℝ) = 1 - 1 / 8 by norm_num, Real.rpow_sub h0, Real.rpow_one]
  rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]
  norm_num

/-- The super-exponential decay beats the number of points. -/
private lemma summable_union (d : ℕ) {C s : ℝ} (hC : 0 < C) (hs : 0 < s) :
    Summable (fun k : ℕ => ((2 : ℝ) ^ d) ^ k *
      Real.exp (-(((2 : ℝ) ^ (7 * s / 4)) ^ k) / C)) := by
  set q : ℝ := (2 : ℝ) ^ (7 * s / 4) with hq
  have hq1 : 1 < q := Real.one_lt_rpow one_lt_two (by positivity)
  set a : ℝ := ((d : ℝ) + 1) / (7 * s / 4) with ha
  have hpow : ∀ k : ℕ, (q ^ k) ^ a = ((2 : ℝ) ^ (d + 1)) ^ k := by
    intro k
    rw [hq, ← Real.rpow_natCast ((2 : ℝ) ^ (7 * s / 4)) k, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_mul zero_le_two, ← pow_mul, ← Real.rpow_natCast (2 : ℝ) ((d + 1) * k)]
    congr 1
    rw [ha]
    push_cast
    field_simp
  have hlim : Tendsto (fun k : ℕ => (q ^ k) ^ a * Real.exp (-(1 / C) * q ^ k)) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a (1 / C) (by positivity)).comp
      (tendsto_pow_atTop_atTop_of_one_lt hq1)
  refine Summable.of_norm_bounded_eventually_nat (g := fun k : ℕ => (1 / 2 : ℝ) ^ k)
    summable_geometric_two ?_
  filter_upwards [hlim.eventually_le_const zero_lt_one] with k hk
  rw [Real.norm_of_nonneg (by positivity)]
  have he : -(q ^ k) / C = -(1 / C) * q ^ k := by ring
  rw [hpow k] at hk
  rw [he, one_div_pow, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) hk
  rw [pow_succ, mul_pow]
  ring

/-- Almost surely the heat kernel bound holds on the infinite cluster at all large dyadic scales. -/
theorem heatAS : HeatAS := by
  intro d _ _ hDG p hpc hp1 _
  obtain ⟨σ, hσ, h⟩ := hDG p hpc hp1
  obtain ⟨C, s, hC, hs, h⟩ := h (1 / 4) (by norm_num)
  choose T _ _ htail hae using h
  refine ⟨σ / 2, 2 * C, by positivity, by positivity, ?_⟩
  -- the bad events
  set box : ℕ → Finset (Vertex d) := fun R =>
    Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(100 * R : ℤ)) (100 * R)) with hbox
  set bad : ℕ → Set (Configuration d) := fun k =>
    ⋃ y ∈ box (2 ^ k), {ω | scale (2 ^ k) ^ 2 ≤ T y ω} with hbad
  have hcard : ∀ R : ℕ, (box R).card = (200 * R + 1) ^ d := by
    intro R
    have h1 : (Finset.Icc (-(100 * R : ℤ)) (100 * R)).card = 200 * R + 1 := by
      rw [Int.card_Icc]; omega
    simp only [hbox, Fintype.card_piFinset, h1, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  set g : ℕ → ℝ := fun k => (C * (201 : ℝ) ^ d) *
    (((2 : ℝ) ^ d) ^ k * Real.exp (-(((2 : ℝ) ^ (7 * s / 4)) ^ k) / C)) with hg
  have hgsum : Summable g := (summable_union d hC hs).mul_left _
  have hmeas : ∀ k : ℕ, latticeBondLaw d p (bad k) ≤ ENNReal.ofReal (g k) := by
    intro k
    have hR : 0 < 2 ^ k := by positivity
    have hrpow : Real.rpow (scale (2 ^ k) ^ 2) s = ((2 : ℝ) ^ (7 * s / 4)) ^ k := by
      change (scale (2 ^ k) ^ 2) ^ s = _
      rw [scale_sq_eq hR, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) k,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast ((2 : ℝ) ^ (7 * s / 4)) k, ← Real.rpow_mul zero_le_two]
      congr 1
      ring
    set e : ℝ := Real.exp (-(((2 : ℝ) ^ (7 * s / 4)) ^ k) / C) with he
    have hone : ∀ y : Vertex d, latticeBondLaw d p {ω | scale (2 ^ k) ^ 2 ≤ T y ω}
        ≤ ENNReal.ofReal (C * e) := by
      intro y
      have := htail y (scale (2 ^ k) ^ 2) (sq_nonneg _)
      rwa [hrpow] at this
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun y _ => hone y).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, hcard, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : (((200 * 2 ^ k + 1) ^ d : ℕ) : ℝ) ≤ (201 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ k := by
      have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
      rw [← pow_mul, mul_comm d k, pow_mul, ← mul_pow]
      push_cast
      exact pow_le_pow_left₀ (by positivity) (by linarith) d
    have hgk : g k = ((201 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ k) * (C * e) := by
      simp only [hg, ← he]; ring
    rw [hgk]
    exact mul_le_mul_of_nonneg_right hle (mul_nonneg hC.le (Real.exp_nonneg _))
  have hfin : ∑' k, latticeBondLaw d p (bad k) ≠ ⊤ :=
    ne_top_of_le_ne_top hgsum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hmeas)
  filter_upwards [ae_all_iff.2 hae, ae_eventually_notMem hfin] with ω hω hev hu
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hev
  refine ⟨max (2 ^ k₀) 40000, fun R hdy hR x hx y hy hxR hyR t ht1 ht2 => ?_⟩
  obtain ⟨k, rfl⟩ := hdy
  have hk : k₀ ≤ k :=
    (Nat.pow_le_pow_iff_right one_lt_two).1 ((le_max_left _ _).trans hR)
  have h4 : 40000 ≤ 2 ^ k := (le_max_right _ _).trans hR
  have hR0 : 0 < 2 ^ k := by positivity
  set R : ℕ := 2 ^ k with hRdef
  have hRr : (40000 : ℝ) ≤ R := by exact_mod_cast h4
  have hR1 : (1 : ℝ) ≤ R := le_trans (by norm_num) hRr
  have hRpos : (0 : ℝ) < R := lt_of_lt_of_le one_pos hR1
  have hsq := scale_sq_eq hR0
  have hsq1 : 1 ≤ scale R ^ 2 := by
    rw [hsq]; exact Real.one_le_rpow hR1 (by norm_num)
  -- `y` is in the box, so its random time is below `s^2`
  have hybox : y ∈ box R := by
    refine Fintype.mem_piFinset.2 fun i => ?_
    have hi : |(y i : ℝ)| ≤ 100 * R := by
      have h1 := (PiLp.norm_apply_le (latticeEuclideanEmbedding y) i).trans hyR
      rw [Real.norm_eq_abs] at h1
      exact h1
    have h2 := abs_le.1 hi
    exact Finset.mem_Icc.2 ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
  have hT : T y ω < scale R ^ 2 := by
    refine not_le.1 fun hle => hk₀ k hk ?_
    exact Set.mem_biUnion hybox hle
  have hdist : ‖edzD x y‖ ≤ scale R ^ 2 := by
    have h1 : ‖edzD x y‖ ≤ 200 * R := by
      refine (norm_sub_le _ _).trans ?_
      linarith
    have h2 : (200 : ℝ) ≤ (R : ℝ) ^ (3 / 4 : ℝ) := by
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hR1
        (show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num))
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (by norm_num) hRpos.le).2 (le_trans (by norm_num) hRr)
    refine h1.trans ?_
    rw [hsq, show (7 / 4 : ℝ) = 1 + 3 / 4 by norm_num, Real.rpow_add hRpos, Real.rpow_one,
      mul_comm (200 : ℝ)]
    exact mul_le_mul_of_nonneg_left h2 hRpos.le
  have hmain := hω y hu hy x hx t (hsq1.trans ht1) (hT.le.trans ht1) (hdist.trans ht1)
  rw [show 2 * (σ / 2) = σ by ring]
  refine hmain.trans ?_
  have hs0 : 0 < scale R := by
    unfold scale tau; positivity
  have ht0 : 0 < t := lt_of_lt_of_le one_pos (hsq1.trans ht1)
  have hpow : t ^ (-((d : ℝ) / 2) - (1 / 2 - 1 / 4)) ≤ scale R ^ (-(d : ℝ) - 1 / 2) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) ht1 ?_).trans (le_of_eq ?_)
    · have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      linarith
    · rw [← Real.rpow_natCast (scale R) 2, ← Real.rpow_mul hs0.le]
      congr 1
      push_cast
      ring
  have hexp : Real.exp (-(‖edzD x y‖ ^ 2 / (C * t))) ≤
      Real.exp (-(‖edzD x y‖ ^ 2 / (2 * C * scale R ^ 2))) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    refine div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hC ht0) ?_
    nlinarith
  exact mul_le_mul (mul_le_mul (by linarith) hpow (Real.rpow_nonneg ht0.le _) (by positivity))
    hexp (Real.exp_nonneg _) (mul_nonneg (by positivity) (Real.rpow_nonneg hs0.le _))

end RigidityAllD

#print axioms RigidityAllD.heatAS
