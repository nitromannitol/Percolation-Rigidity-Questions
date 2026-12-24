/-
The piece for Lemma 3.2: the elementary supply of denominators gives the primes.

Every prime in `(B, Y]`, with `B = max(1000, 12 d K + 480)` and `Y` exponential in `K ^ d`, divides
an admissible denominator, and the product of these primes is at least `exp (Y / 4)` by
Chebyshev's bounds for `θ`.
-/
import IntegerRigidity.SupplyStatement
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Real
open scoped Topology

namespace IntegerRigidity

/-- The product of the primes in `(B, Y]` is at least `exp (Y / 4)` if `8 B ≤ Y` and `Y` is
large. -/
private lemma exp_le_prod_primes : ∀ᶠ Y : ℕ in atTop, ∀ B : ℕ, 8 * B ≤ Y →
    exp ((Y : ℝ) / 4) ≤ ((∏ q ∈ (Finset.Ioc B Y).filter Nat.Prime, q : ℕ) : ℝ) := by
  have hlog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).def
    (show (0 : ℝ) < 1 / 20 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog, eventually_ge_atTop 4]
    with Y hY hY4 B hB
  have hY4' : (4 : ℝ) ≤ Y := by exact_mod_cast hY4
  have hY0 : (0 : ℝ) < Y := by linarith
  have hly : 0 ≤ log Y := log_nonneg (by linarith)
  have hs2 : (2 : ℝ) ≤ √(Y : ℝ) := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt (by linarith)
  have hss : √(Y : ℝ) * √(Y : ℝ) = Y := mul_self_sqrt hY0.le
  rw [norm_of_nonneg hly, norm_of_nonneg (rpow_nonneg hY0.le _), ← sqrt_eq_rpow] at hY
  have hsl : √(Y : ℝ) * log Y ≤ (Y : ℝ) / 20 := by
    have h := mul_le_mul_of_nonneg_left hY (sqrt_nonneg (Y : ℝ))
    have e : √(Y : ℝ) * (1 / 20 * √(Y : ℝ)) = (Y : ℝ) / 20 := by
      linear_combination (1 / 20 : ℝ) * hss
    linarith
  have hlog1 : log ((Y : ℝ) + 1) ≤ √(Y : ℝ) * log Y := by
    have h1 : log ((Y : ℝ) + 1) ≤ log ((Y : ℝ) ^ 2) :=
      log_le_log (by positivity) (by nlinarith)
    rw [log_pow, Nat.cast_ofNat] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hs2 hly)
  -- the logarithm of the product is a difference of values of `θ`
  have hsub : Nat.primesLE B ⊆ Nat.primesLE Y := by
    intro q hq
    rw [Nat.mem_primesLE] at hq ⊢
    exact ⟨by omega, hq.2⟩
  have hsd : (Finset.Ioc B Y).filter Nat.Prime = Nat.primesLE Y \ Nat.primesLE B := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h2, h3⟩, fun h => by omega⟩
    · rintro ⟨⟨h2, h3⟩, h⟩
      exact ⟨⟨not_le.mp fun h1 => h ⟨h1, h3⟩, h2⟩, h3⟩
  have hpos : (0 : ℝ) < ((∏ q ∈ (Finset.Ioc B Y).filter Nat.Prime, q : ℕ) : ℝ) := by
    refine Nat.cast_pos.mpr (Finset.prod_pos fun q hq => ?_)
    exact (Finset.mem_filter.mp hq).2.pos
  have hsum : log ((∏ q ∈ (Finset.Ioc B Y).filter Nat.Prime, q : ℕ) : ℝ)
      = Chebyshev.theta (Y : ℝ) - Chebyshev.theta (B : ℝ) := by
    rw [Nat.cast_prod, log_prod fun q hq => by
        exact_mod_cast (Finset.mem_filter.mp hq).2.ne_zero,
      Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log, hsd,
      ← Finset.sum_sdiff (f := fun q : ℕ => log q) hsub]
    ring
  rw [← le_log_iff_exp_le hpos, hsum]
  have hlow := Chebyshev.theta_ge Y
  have hup := Chebyshev.theta_le_log4_mul_x (x := (B : ℝ)) (Nat.cast_nonneg B)
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat]
  have hBY : (8 : ℝ) * B ≤ Y := by exact_mod_cast hB
  have hl2 : (0 : ℝ) < log 2 := log_pos (by norm_num)
  have hup' : Chebyshev.theta (B : ℝ) ≤ (Y : ℝ) * log 2 / 4 := by
    have h := mul_le_mul_of_nonneg_right hBY hl2.le
    rw [h4] at hup
    linarith
  have h69 := mul_le_mul_of_nonneg_left (show (0.69 : ℝ) ≤ log 2 by
    linarith [log_two_gt_d9]) hY0.le
  linarith

/-- The multiples of `MultiplePiece` supply the primes of `PrimeProductPiece`. -/
theorem supplyPiece_holds : SupplyPiece := by
  intro hM d hd c₅ hc₅
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp exp_le_prod_primes
  have hl2 : (0 : ℝ) < log 2 := log_pos (by norm_num)
  have hl21 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  have hl6 : (0 : ℝ) < log 6 := log_pos (by norm_num)
  set c : ℝ := c₅ * log 2 / (16 * log 6) with hc
  have hc0 : 0 < c := by positivity
  have ht : Tendsto (fun K : ℕ => c * (K : ℝ) ^ d) atTop atTop :=
    ((tendsto_pow_atTop (show d ≠ 0 by omega)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hc0
  filter_upwards [ht.eventually_ge_atTop (max 16 (Y₀ : ℝ)), eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * (1500 + 12 * (d : ℝ)) / c)]
    with K htK hK1 hKc
  set t : ℝ := c * (K : ℝ) ^ d with htdef
  have ht16 : (16 : ℝ) ≤ t := (le_max_left _ _).trans htK
  have htY : (Y₀ : ℝ) ≤ t := (le_max_right _ _).trans htK
  set x : ℝ := c₅ * (K : ℝ) ^ d with hx
  set k : ℕ := ⌊x / (4 * log 6)⌋₊ with hk
  set Y : ℕ := 2 ^ ((k - 2) / 2) with hY
  set B : ℕ := max 1000 (12 * d * K + 480) with hB
  have hx0 : 0 ≤ x := by positivity
  have hxt : x / (4 * log 6) * log 2 = 4 * t := by
    rw [htdef, hc, hx]
    field_simp
    ring
  have hq0 : 0 ≤ x / (4 * log 6) := by positivity
  have hk_le : (k : ℝ) ≤ x / (4 * log 6) := Nat.floor_le hq0
  have hk_gt : x / (4 * log 6) < k + 1 := Nat.lt_floor_add_one _
  have hk3 : 3 ≤ k := by
    refine Nat.le_floor ?_
    have h := mul_le_mul_of_nonneg_left hl21 hq0
    push_cast
    linarith
  -- `6 ^ (2 k)` is at most `exp x`
  have h6 : ((6 ^ (2 * k) : ℕ) : ℝ) ≤ exp x := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← exp_log (show (0 : ℝ) < 6 ^ (2 * k) by positivity),
      exp_le_exp, log_pow]
    have h := mul_le_mul_of_nonneg_right hk_le (show 0 ≤ 4 * log 6 by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at h
    have h' : 0 ≤ (k : ℝ) * log 6 := mul_nonneg (Nat.cast_nonneg k) hl6.le
    push_cast
    linarith
  -- `Y` is exponential in `t`
  have hYlow : exp (2 * t) / 4 ≤ (Y : ℝ) := by
    have h1 : k ≤ 2 * ((k - 2) / 2) + 3 := by omega
    have h2 : (k : ℝ) ≤ 2 * (((k - 2) / 2 : ℕ) : ℝ) + 3 := by exact_mod_cast h1
    have h3 : x / (4 * log 6) - 4 ≤ 2 * (((k - 2) / 2 : ℕ) : ℝ) := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 hl2.le
    have h5 : 2 * t - log 4 ≤ (((k - 2) / 2 : ℕ) : ℝ) * log 2 := by
      have h4' : log 4 = 2 * log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat]
      rw [sub_mul, hxt] at h4
      linarith
    have h6' := exp_le_exp.mpr h5
    rwa [exp_sub, exp_log (show (0 : ℝ) < 4 by norm_num), exp_nat_mul,
      exp_log (show (0 : ℝ) < 2 by norm_num),
      show (2 : ℝ) ^ ((k - 2) / 2) = (Y : ℝ) by rw [hY, Nat.cast_pow, Nat.cast_ofNat]] at h6'
  have het : (16 : ℝ) ≤ exp t := by linarith [add_one_le_exp t]
  have hee : exp (2 * t) = exp t * exp t := by rw [two_mul, exp_add]
  have hYexp : exp t ≤ (Y : ℝ) / 4 := by
    have h := mul_le_mul_of_nonneg_right het (exp_pos t).le
    linarith
  have hY4t : 4 * t ≤ (Y : ℝ) := by
    have h := mul_le_mul het (show t ≤ exp t by linarith [add_one_le_exp t]) (by linarith)
      (exp_pos t).le
    linarith
  have hYY₀ : Y₀ ≤ Y := by
    have h : (Y₀ : ℝ) ≤ Y := by linarith
    exact_mod_cast h
  have h8B : 8 * B ≤ Y := by
    have hK1' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    have hBK : (B : ℝ) ≤ (1500 + 12 * (d : ℝ)) * K := by
      have h1 : B ≤ (1500 + 12 * d) * K := by
        have e : (1500 + 12 * d) * K = 1500 * K + 12 * d * K := by ring
        have h2 : 1500 ≤ 1500 * K := Nat.le_mul_of_pos_right _ hK1
        omega
      exact_mod_cast h1
    have htK2 : c * (K : ℝ) ^ 2 ≤ t :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK1' hd) hc0.le
    have hcK : 2 * (1500 + 12 * (d : ℝ)) ≤ c * K := by
      have := (div_le_iff₀ hc0).mp hKc
      linarith
    have h3 := mul_le_mul_of_nonneg_right hcK (show (0 : ℝ) ≤ K by positivity)
    have h : (8 : ℝ) * B ≤ Y := by
      have e : c * (K : ℝ) * K = c * (K : ℝ) ^ 2 := by ring
      linarith
    exact_mod_cast h
  refine ⟨(Finset.Ioc B Y).filter Nat.Prime, fun q hq => ?_, ?_⟩
  · obtain ⟨hqI, hqp⟩ := Finset.mem_filter.mp hq
    obtain ⟨hBq, hqY⟩ := Finset.mem_Ioc.mp hqI
    have h1000 : 1000 ≤ B := le_max_left _ _
    have hR : 12 * d * K + 480 ≤ B := le_max_right _ _
    obtain ⟨n, hn, hqn, hn0, hn6⟩ := hM k q hk3 hqp.two_le hqY
    have hqle : q ≤ n := Nat.le_of_dvd hn0 hqn
    refine ⟨hqp, by omega, n, hn, by omega, ?_, hqn⟩
    exact le_trans (by exact_mod_cast hn6) h6
  · exact (exp_le_exp.mpr hYexp).trans (hY₀ Y hYY₀ B h8B)

end IntegerRigidity
