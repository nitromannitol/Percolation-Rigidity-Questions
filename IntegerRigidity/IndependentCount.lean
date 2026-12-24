/-
Rd4: many of the independent events happen.  Chebyshev's inequality is enough.
-/
import IntegerRigidity.CutR
import Mathlib.Probability.Moments.Variance

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IntegerRigidity.CutR

theorem independentCount_holds : IndependentCount := by
  classical
  intro Ω ι _ μ _ A hA hind F q hF hq hle
  set X : ι → Ω → ℝ := fun i => (A i).indicator 1 with hX
  have hXm : ∀ i, MemLp (X i) 2 μ := fun i => (memLp_const (1 : ℝ)).indicator (hA i)
  have hXint : ∀ i, Integrable (X i) μ := fun i => (integrable_const (1 : ℝ)).indicator (hA i)
  have hfun : iIndepFun X μ := hind.iIndepFun_indicator
  set S : Ω → ℝ := ∑ i ∈ F, X i with hS
  have hSm : MemLp S 2 μ := memLp_finsetSum' F fun i _ => hXm i
  have hcount : ∀ ω, S ω = ((F.filter fun i => ω ∈ A i).card : ℝ) := by
    intro ω
    rw [hS, Finset.sum_apply, Finset.natCast_card_filter]
    exact Finset.sum_congr rfl fun i _ => by simp [hX, Set.indicator_apply]
  set m : ℝ := ∑ i ∈ F, μ.real (A i) with hm
  have hmean : μ[S] = m := by
    rw [hS]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => hXint i]
    exact Finset.sum_congr rfl fun i _ => integral_indicator_one (hA i)
  have hFc : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  have hqm : q * F.card ≤ m := by
    have h := Finset.card_nsmul_le_sum F (fun i => μ.real (A i)) q hle
    rwa [nsmul_eq_mul, mul_comm] at h
  have hm0 : 0 < m := lt_of_lt_of_le (mul_pos hq hFc) hqm
  have hvar : variance S μ ≤ m := by
    rw [hS, IndepFun.variance_sum (fun i _ => hXm i)
      (fun i _ j _ hij => hfun.indepFun hij)]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (variance_le_expectation_sq (hXm i).1).trans_eq ?_
    have h2 : X i ^ 2 = X i := by
      funext ω
      by_cases h : ω ∈ A i <;> simp [hX, h]
    rw [h2]
    exact integral_indicator_one (hA i)
  have hsub : {ω | ((F.filter fun i => ω ∈ A i).card : ℝ) < q * F.card / 2}
      ⊆ {ω | m / 2 ≤ |S ω - μ[S]|} := by
    intro ω hω
    have h1 : S ω < q * F.card / 2 := by
      rw [hcount]
      exact hω
    change m / 2 ≤ |S ω - μ[S]|
    rw [hmean, abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  have hcheb := meas_ge_le_variance_div_sq hSm (half_pos hm0)
  have h1 : μ.real {ω | m / 2 ≤ |S ω - μ[S]|} ≤ variance S μ / (m / 2) ^ 2 := by
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
  refine (measureReal_mono hsub).trans (h1.trans ?_)
  have h2 : variance S μ / (m / 2) ^ 2 ≤ 4 / m := by
    refine (div_le_div_of_nonneg_right hvar (sq_nonneg _)).trans_eq ?_
    field_simp
    ring
  exact h2.trans (div_le_div_of_nonneg_left zero_le_four (mul_pos hq hFc) hqm)

end IntegerRigidity.CutR
