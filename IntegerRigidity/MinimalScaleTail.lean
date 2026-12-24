/-
R3: a family of minimal scales with a uniform stretched exponential tail is eventually below half
of the distance of the pole from the origin.
-/
import IntegerRigidity.CutR
import Mathlib.Analysis.PSeries

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped ENNReal

namespace IntegerRigidity.CutR

open LatticeProb.Percolation Rigidity.External

lemma ms_summable_int : Summable fun z : ℤ => ((1 + |(z : ℝ)|) ^ 2)⁻¹ := by
  have h1 : Summable fun z : ℤ => |(z : ℝ)| ^ (-(2 : ℝ)) :=
    Real.summable_abs_int_rpow one_lt_two
  have h2 : Summable fun z : ℤ => if z = 0 then (1 : ℝ) else 0 :=
    (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  refine Summable.of_nonneg_of_le (fun z => by positivity) (fun z => ?_) (h1.add h2)
  by_cases hz : z = 0
  · subst hz
    rw [if_pos rfl, Int.cast_zero, abs_zero, add_zero, one_pow, inv_one]
    exact le_add_of_nonneg_left (Real.rpow_nonneg le_rfl _)
  · rw [if_neg hz, add_zero]
    have h3 : (0 : ℝ) < |(z : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hz)
    rw [Real.rpow_neg h3.le, Real.rpow_two]
    exact inv_anti₀ (pow_pos h3 2) (pow_le_pow_left₀ h3.le (le_add_of_nonneg_left zero_le_one) 2)

lemma ms_summable_pi (f : ℤ → ℝ) (hf0 : ∀ z, 0 ≤ f z) (hf : Summable f) :
    ∀ d : ℕ, Summable fun y : Fin d → ℤ => ∏ i, f (y i) := by
  intro d
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
      rw [← (Fin.consEquiv fun _ : Fin (d + 1) => ℤ).summable_iff]
      refine (Summable.mul_of_nonneg hf ih hf0
        fun y => Finset.prod_nonneg fun i _ => hf0 _).congr fun q => ?_
      simp [Fin.prod_univ_succ, Fin.consEquiv]

theorem minimalScaleTail_holds : MinimalScaleTail := by
  classical
  intro d p s C hs hC M hM
  set μ := latticeBondLaw d p with hμ
  set L : Vertex d → ℝ := fun y => ∑ i, |(y i : ℝ)| with hL
  set n : ℕ := ⌈(2 * d : ℝ) / s⌉₊ with hn
  have hsn : (2 * d : ℝ) ≤ s * n := by
    have h := Nat.le_ceil ((2 * d : ℝ) / s)
    rw [← hn, div_le_iff₀ hs] at h
    linarith
  set K : ℝ := 2 * n.factorial * (4 * C) ^ (s * n) with hK
  have hK0 : 0 ≤ K := by
    rw [hK]
    positivity
  set b : Vertex d → ℝ := fun y =>
    K * (∏ i, ((1 + |(y i : ℝ)|) ^ 2)⁻¹) + (if y = 0 then 1 else 0) with hb
  have hb0 : ∀ y, 0 ≤ b y := by
    intro y
    refine add_nonneg (mul_nonneg hK0 (Finset.prod_nonneg fun i _ => by positivity)) ?_
    split
    · exact zero_le_one
    · exact le_rfl
  have hbs : Summable b := by
    refine Summable.add (Summable.mul_left K ?_) (hasSum_ite_eq (0 : Vertex d) (1 : ℝ)).summable
    exact ms_summable_pi (fun z => ((1 + |(z : ℝ)|) ^ 2)⁻¹) (fun z => by positivity)
      ms_summable_int d
  set E : Vertex d → Set (Configuration d) := fun y => {ω | L y / 2 ≤ M y ω} with hE
  have hbound : ∀ y, μ.real (E y) ≤ b y := by
    intro y
    by_cases hy : y = 0
    · have h1 : (1 : ℝ) ≤ b y := by
        rw [hb]
        dsimp only
        rw [if_pos hy]
        exact le_add_of_nonneg_left
          (mul_nonneg hK0 (Finset.prod_nonneg fun i _ => by positivity))
      exact measureReal_le_one.trans h1
    have hL1 : 1 ≤ L y := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
      have h1 : (1 : ℝ) ≤ |(y i : ℝ)| := by
        have h2 : (1 : ℤ) ≤ |y i| := Int.one_le_abs hi
        exact_mod_cast h2
      exact h1.trans (Finset.single_le_sum (f := fun j => |(y j : ℝ)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i))
    have hL0 : 0 < L y := lt_of_lt_of_le one_pos hL1
    set t : ℝ := (L y / 2 / C) ^ s with ht
    have ht0 : 0 < t := Real.rpow_pos_of_pos (div_pos (half_pos hL0) hC) _
    have hOs := (hM y).2.2
    set f : Configuration d → ℝ := fun ω => Real.exp (Real.rpow (max (M y ω / C) 0) s) with hf
    have hsub : E y ⊆ {ω | Real.exp t ≤ f ω} := by
      intro ω hω
      have hω' : L y / 2 ≤ M y ω := hω
      refine Real.exp_le_exp.mpr ?_
      exact Real.rpow_le_rpow (div_nonneg (half_pos hL0).le hC.le)
        ((div_le_div_of_nonneg_right hω' hC.le).trans (le_max_left _ _)) hs.le
    have hMk := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := f)
      (ae_of_all _ fun ω => (Real.exp_pos _).le) hOs.1 (Real.exp t)
    have h1 : μ.real (E y) ≤ 2 * (Real.exp t)⁻¹ := by
      have h2 := measureReal_mono (μ := μ) hsub
      have h3 := (mul_le_mul_of_nonneg_left h2 (Real.exp_pos t).le).trans (hMk.trans hOs.2)
      rw [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos t), mul_comm]
      exact h3
    have h4 : (Real.exp t)⁻¹ ≤ n.factorial * (4 * C) ^ (s * n) * ((1 + L y) ^ (2 * d))⁻¹ := by
      have h5 := Real.pow_div_factorial_le_exp t ht0.le n
      have h6 : t ^ n = (L y / 2 / C) ^ (s * n) := by
        rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (half_pos hL0).le hC.le)]
      have h7 : (1 + L y) ^ (2 * d) ≤ (4 * C) ^ (s * n) * t ^ n := by
        rw [h6, ← Real.mul_rpow (by positivity) (div_nonneg (half_pos hL0).le hC.le)]
        have h8 : 4 * C * (L y / 2 / C) = 2 * L y := by
          field_simp
          ring
        rw [h8, ← Real.rpow_natCast]
        refine (Real.rpow_le_rpow (by positivity) (show 1 + L y ≤ 2 * L y by linarith)
          (Nat.cast_nonneg _)).trans (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)
        push_cast
        exact hsn
      have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
      have h9 : (1 + L y) ^ (2 * d) ≤ n.factorial * (4 * C) ^ (s * n) * Real.exp t := by
        rw [div_le_iff₀ hfac] at h5
        refine h7.trans ((mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq ?_)
        ring
      have hp : (0 : ℝ) < (1 + L y) ^ (2 * d) := pow_pos (by linarith) _
      rw [← div_eq_mul_inv, le_div_iff₀ hp, inv_mul_le_iff₀ (Real.exp_pos t)]
      rw [mul_comm (Real.exp t)]
      exact h9
    have h10 : ((1 + L y) ^ (2 * d))⁻¹ ≤ ∏ i, ((1 + |(y i : ℝ)|) ^ 2)⁻¹ := by
      rw [Finset.prod_inv_distrib]
      refine inv_anti₀ (Finset.prod_pos fun i _ => by positivity) ?_
      rw [Finset.prod_pow, mul_comm 2 d, pow_mul]
      refine pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => by positivity) ?_ 2
      refine (Finset.prod_le_prod (g := fun _ => 1 + L y) (fun i _ => by positivity)
        fun i _ => ?_).trans_eq ?_
      · exact add_le_add le_rfl (Finset.single_le_sum (f := fun j => |(y j : ℝ)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
      · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine h1.trans ?_
    rw [hb]
    dsimp only
    rw [if_neg hy, add_zero, hK]
    refine (mul_le_mul_of_nonneg_left (h4.trans
      (mul_le_mul_of_nonneg_left h10 (by positivity))) zero_le_two).trans_eq ?_
    ring
  have hsum : ∑' y, μ (E y) ≠ ∞ := by
    have h1 : ∀ y, μ (E y) ≤ ENNReal.ofReal (b y) := fun y => by
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hbound y)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
    rw [← ENNReal.ofReal_tsum_of_nonneg hb0 hbs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_finite_setOf_mem hsum] with ω hω
  rw [eventually_cofinite]
  refine hω.subset fun y hy => ?_
  exact not_lt.mp hy

end IntegerRigidity.CutR
