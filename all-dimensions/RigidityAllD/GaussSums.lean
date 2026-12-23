/-
Sums of a Gaussian of width `s ≥ 1`, over the lattice and over `ℝ^d`. The lattice sum factorizes
over the coordinates, and in one variable it is compared with a geometric series.
-/
import RigidityAllD.StatementsC

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace RigidityAllD

namespace GaussSumsProof

/-- A geometric series over `ℤ`, cut to a finite set. -/
theorem sum_int_geometric_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (T : Finset ℤ) :
    ∑ k ∈ T, q ^ k.natAbs ≤ 2 * (1 - q)⁻¹ := by
  have hhalf : ∀ U : Finset ℤ, Set.InjOn Int.natAbs (U : Set ℤ) →
      ∑ k ∈ U, q ^ k.natAbs ≤ (1 - q)⁻¹ := by
    intro U hU
    rw [← Finset.sum_image (f := fun n : ℕ => q ^ n) hU, ← tsum_geometric_of_lt_one hq0 hq1]
    exact (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ fun _ _ => pow_nonneg hq0 _
  have h1 := hhalf (T.filter fun k => 0 ≤ k) (fun a ha b hb h => by
    have ha' := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
    have hb' := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
    omega)
  have h2 := hhalf (T.filter fun k => ¬ 0 ≤ k) (fun a ha b hb h => by
    have ha' := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
    have hb' := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
    omega)
  rw [← Finset.sum_filter_add_sum_filter_not T (fun k => 0 ≤ k)]
  linarith

/-- One variable. -/
theorem sum_int_gauss_le {c s : ℝ} (hc : 0 < c) (hs : 1 ≤ s) (x : ℝ) (T : Finset ℤ) :
    ∑ n ∈ T, Real.exp (-((x - n) ^ 2 / (c * s ^ 2))) ≤
      Real.exp c⁻¹ * Real.exp (1 / 4) * (2 * (1 + Real.sqrt (2 * c))) * s := by
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  set w : ℝ := s * Real.sqrt (2 * c) with hw
  have hw0 : 0 < w := mul_pos hs0 (Real.sqrt_pos.2 (by positivity))
  have hw2 : w ^ 2 = 2 * c * s ^ 2 := by
    rw [hw, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  set q : ℝ := Real.exp (-w⁻¹) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    rw [hq, Real.exp_lt_one_iff, neg_lt_zero]
    exact inv_pos.2 hw0
  set m : ℤ := ⌊x⌋ with hm
  have hterm : ∀ n : ℤ, Real.exp (-((x - n) ^ 2 / (c * s ^ 2))) ≤
      Real.exp c⁻¹ * Real.exp (1 / 4) * q ^ (n - m).natAbs := by
    intro n
    set k : ℤ := n - m with hk
    set t : ℝ := x - m with ht
    have ht0 : 0 ≤ t := by
      rw [ht, hm]
      linarith [Int.floor_le x]
    have ht1 : t < 1 := by
      rw [ht, hm]
      linarith [Int.lt_floor_add_one x]
    have hxn : x - n = t - k := by
      rw [ht, hk]
      push_cast
      ring
    have habs : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hpow : q ^ k.natAbs = Real.exp (-(|(k : ℝ)| / w)) := by
      rw [hq, ← Real.exp_nat_mul, habs]
      ring_nf
    rw [hpow, ← Real.exp_add, ← Real.exp_add, hxn]
    refine Real.exp_le_exp.2 ?_
    have h1 : (k : ℝ) ^ 2 / 2 - 1 ≤ (t - k) ^ 2 := by
      nlinarith [sq_nonneg ((k : ℝ) - 2 * t)]
    have h2 : |(k : ℝ)| / w ≤ (k : ℝ) ^ 2 / w ^ 2 + 1 / 4 := by
      have h3 := sq_nonneg (|(k : ℝ)| / w - 1 / 2)
      have h4 : (|(k : ℝ)| / w) ^ 2 = (k : ℝ) ^ 2 / w ^ 2 := by rw [div_pow, sq_abs]
      nlinarith
    have h5 : (k : ℝ) ^ 2 / w ^ 2 - (c * s ^ 2)⁻¹ ≤ (t - k) ^ 2 / (c * s ^ 2) := by
      have h6 : (k : ℝ) ^ 2 / w ^ 2 - (c * s ^ 2)⁻¹ = ((k : ℝ) ^ 2 / 2 - 1) / (c * s ^ 2) := by
        rw [hw2]
        field_simp
      rw [h6]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    have h7 : (c * s ^ 2)⁻¹ ≤ c⁻¹ :=
      inv_anti₀ hc (le_mul_of_one_le_right hc.le (one_le_pow₀ hs))
    linarith
  have hgeo : ∑ n ∈ T, q ^ (n - m).natAbs ≤ 2 * (1 - q)⁻¹ := by
    have h1 := sum_int_geometric_le hq0 hq1 (T.image fun n => n - m)
    rwa [Finset.sum_image fun a _ b _ h => sub_left_injective h] at h1
  have hinv : (1 - q)⁻¹ ≤ (1 + Real.sqrt (2 * c)) * s := by
    have h1 : q ≤ (1 + w⁻¹)⁻¹ := by
      rw [hq, Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp w⁻¹])
    have h2 : (1 + w)⁻¹ ≤ 1 - q := by
      have h3 : 1 - (1 + w⁻¹)⁻¹ = (1 + w)⁻¹ := by
        have : w + 1 ≠ 0 := by positivity
        have : 1 + w ≠ 0 := by positivity
        field_simp
        ring
      linarith
    have h4 := inv_anti₀ (by positivity) h2
    rw [inv_inv] at h4
    refine h4.trans ?_
    rw [hw]
    nlinarith
  calc ∑ n ∈ T, Real.exp (-((x - n) ^ 2 / (c * s ^ 2)))
      ≤ ∑ n ∈ T, Real.exp c⁻¹ * Real.exp (1 / 4) * q ^ (n - m).natAbs :=
        Finset.sum_le_sum fun n _ => hterm n
    _ = Real.exp c⁻¹ * Real.exp (1 / 4) * ∑ n ∈ T, q ^ (n - m).natAbs := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp c⁻¹ * Real.exp (1 / 4) * (2 * ((1 + Real.sqrt (2 * c)) * s)) := by
        refine mul_le_mul_of_nonneg_left (hgeo.trans ?_) (by positivity)
        linarith
    _ = Real.exp c⁻¹ * Real.exp (1 / 4) * (2 * (1 + Real.sqrt (2 * c))) * s := by ring

/-- The lattice sum, over a finite set. -/
theorem sum_vertex_gauss_le {d : ℕ} {c s : ℝ} (hc : 0 < c) (hs : 1 ≤ s) (z : Rd d)
    (S : Finset (Vertex d)) :
    ∑ y ∈ S, Real.exp (-(‖z - latticeEuclideanEmbedding y‖ ^ 2 / (c * s ^ 2))) ≤
      (Real.exp c⁻¹ * Real.exp (1 / 4) * (2 * (1 + Real.sqrt (2 * c)))) ^ d * s ^ d := by
  set f : Fin d → ℤ → ℝ := fun i n => Real.exp (-((z i - n) ^ 2 / (c * s ^ 2))) with hf
  have hprod : ∀ y : Vertex d,
      Real.exp (-(‖z - latticeEuclideanEmbedding y‖ ^ 2 / (c * s ^ 2))) = ∏ i, f i (y i) := by
    intro y
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : (z - latticeEuclideanEmbedding y) i = z i - (y i : ℝ) := rfl
    rw [h1, Real.norm_eq_abs, sq_abs]
  set T : Fin d → Finset ℤ := fun i => S.image fun y => y i with hT
  have hsub : S ⊆ Fintype.piFinset T := fun y hy =>
    Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hy
  calc ∑ y ∈ S, Real.exp (-(‖z - latticeEuclideanEmbedding y‖ ^ 2 / (c * s ^ 2)))
      = ∑ y ∈ S, ∏ i, f i (y i) := Finset.sum_congr rfl fun y _ => hprod y
    _ ≤ ∑ y ∈ Fintype.piFinset T, ∏ i, f i (y i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ =>
          Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
    _ = ∏ i, ∑ n ∈ T i, f i n := (Finset.prod_univ_sum T f).symm
    _ ≤ ∏ _i : Fin d, Real.exp c⁻¹ * Real.exp (1 / 4) * (2 * (1 + Real.sqrt (2 * c))) * s :=
        Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun n _ => (Real.exp_pos _).le)
          fun i _ => sum_int_gauss_le hc hs (z i) (T i)
    _ = (Real.exp c⁻¹ * Real.exp (1 / 4) * (2 * (1 + Real.sqrt (2 * c)))) ^ d * s ^ d := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]

end GaussSumsProof

open GaussSumsProof

theorem gaussSums : GaussSumsPiece := by
  intro d _ c hc
  have hpi := Real.pi_pos
  set B₁ : ℝ := (Real.exp c⁻¹ * Real.exp (1 / 4) * (2 * (1 + Real.sqrt (2 * c)))) ^ d with hB₁
  set B₂ : ℝ := (Real.pi * c) ^ ((d : ℝ) / 2) with hB₂
  have hB₁0 : 0 < B₁ := by positivity
  have hB₂0 : 0 < B₂ := by positivity
  refine ⟨B₁ + B₂, by positivity, fun s hs z => ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  have hsd : 0 ≤ s ^ d := by positivity
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact summable_of_sum_le (fun _ => (Real.exp_pos _).le)
      fun S => sum_vertex_gauss_le hc hs z S
  · refine Real.tsum_le_of_sum_le (fun _ => (Real.exp_pos _).le) fun S => ?_
    exact (sum_vertex_gauss_le hc hs z S).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB₂0.le) hsd)
  · set b : ℝ := (c * s ^ 2)⁻¹ with hb
    have hb0 : 0 < b := by positivity
    have hfun : (fun x : Rd d => Real.exp (-(‖x - z‖ ^ 2 / (c * s ^ 2)))) =
        fun x => Real.exp (-b * ‖x - z‖ ^ 2) := by
      funext x
      rw [hb, neg_mul, inv_mul_eq_div]
    have hval : ∫ x : Rd d, Real.exp (-b * ‖x - z‖ ^ 2) = B₂ * s ^ d := by
      rw [integral_sub_right_eq_self (fun x : Rd d => Real.exp (-b * ‖x‖ ^ 2)) z,
        GaussianFourier.integral_rexp_neg_mul_sq_norm hb0, finrank_euclideanSpace_fin, hb,
        div_inv_eq_mul, ← mul_assoc, Real.mul_rpow (by positivity) (by positivity), ← hB₂]
      congr 1
      rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs0.le, ← Real.rpow_natCast s d]
      congr 1
      push_cast
      ring
    rw [hfun]
    refine ⟨Integrable.of_integral_ne_zero (by rw [hval]; positivity), ?_⟩
    rw [hval]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB₁0.le) hsd

end RigidityAllD

#print axioms RigidityAllD.gaussSums
