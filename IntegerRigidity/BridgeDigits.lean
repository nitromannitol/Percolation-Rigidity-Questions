/-
B1.1: the digits of the two ladders.  The first partial quotient is dropped when it is 1 and
lowered by one otherwise.  Continuants bound the number of digits from below and above.
-/
import IntegerRigidity.BridgeCut

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntegerRigidity.BridgeCut

/-- Numerator and denominator of `[0; a_1, ..., a_k]`. -/
def bd_pair : List ℕ → ℕ × ℕ
  | [] => (0, 1)
  | a :: l => ((bd_pair l).2, a * (bd_pair l).2 + (bd_pair l).1)

/-- The largest denominator with a given number of digits at most 5. -/
def bd_max : ℕ → ℕ
  | 0 => 1
  | 1 => 5
  | n + 2 => 5 * bd_max (n + 1) + bd_max n

lemma bd_basic (l : List ℕ) (hl : ∀ a ∈ l, 1 ≤ a) :
    0 < (bd_pair l).2 ∧ Nat.Coprime (bd_pair l).1 (bd_pair l).2 ∧
      continuedFractionValue l = ((bd_pair l).1 : ℚ) / (bd_pair l).2 := by
  induction l with
  | nil => simp [bd_pair, continuedFractionValue]
  | cons a l ih =>
      obtain ⟨hk, hc, hv⟩ := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
      have ha : 1 ≤ a := hl a List.mem_cons_self
      refine ⟨?_, ?_, ?_⟩
      · change 0 < a * (bd_pair l).2 + (bd_pair l).1
        have := Nat.mul_pos ha hk
        omega
      · change Nat.Coprime (bd_pair l).2 (a * (bd_pair l).2 + (bd_pair l).1)
        rw [Nat.coprime_mul_right_add_right]
        exact hc.symm
      · change 1 / ((a : ℚ) + continuedFractionValue l)
          = ((bd_pair l).2 : ℚ) / ((a * (bd_pair l).2 + (bd_pair l).1 : ℕ) : ℚ)
        have hk' : (0 : ℚ) < (bd_pair l).2 := by exact_mod_cast hk
        have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
        have hden : (0 : ℚ) < (a : ℚ) * (bd_pair l).2 + (bd_pair l).1 := by positivity
        rw [hv]
        push_cast
        field_simp

lemma bd_upper (l : List ℕ) (hl : ∀ a ∈ l, a ≤ 5) :
    (bd_pair l).2 ≤ bd_max l.length ∧
      (bd_pair l).1 ≤ (match l.length with | 0 => 0 | j + 1 => bd_max j) := by
  induction l with
  | nil => simp [bd_pair, bd_max]
  | cons a l ih =>
      obtain ⟨h2, h1⟩ := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
      have ha : a ≤ 5 := hl a List.mem_cons_self
      refine ⟨?_, h2⟩
      change a * (bd_pair l).2 + (bd_pair l).1 ≤ bd_max (l.length + 1)
      have h3 := Nat.mul_le_mul ha h2
      cases hlen : l.length with
      | zero =>
          rw [hlen] at h1 h3
          simp only [bd_max] at h1 h3 ⊢
          omega
      | succ j =>
          rw [hlen] at h1 h3
          simp only at h1
          change _ ≤ 5 * bd_max (j + 1) + bd_max j
          omega

lemma bd_lower (l : List ℕ) (hl : ∀ a ∈ l, 1 ≤ a) :
    Nat.fib (l.length + 1) ≤ (bd_pair l).2 ∧ Nat.fib l.length ≤ (bd_pair l).1 := by
  induction l with
  | nil => simp [bd_pair]
  | cons a l ih =>
      obtain ⟨h2, h1⟩ := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
      have ha : 1 ≤ a := hl a List.mem_cons_self
      refine ⟨?_, h2⟩
      change Nat.fib (l.length + 2) ≤ a * (bd_pair l).2 + (bd_pair l).1
      rw [Nat.fib_add_two]
      have h3 : (bd_pair l).2 ≤ a * (bd_pair l).2 := Nat.le_mul_of_pos_left _ ha
      omega

lemma bd_pow_le_fib (j : ℕ) : (3 / 2 : ℝ) ^ j ≤ Nat.fib (j + 2) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [Nat.fib_add_two]
  | one =>
      norm_num [Nat.fib_add_two]
  | more j ih1 ih2 =>
      have h : Nat.fib (j + 2 + 2) = Nat.fib (j + 2) + Nat.fib (j + 1 + 2) := Nat.fib_add_two
      rw [h, Nat.cast_add]
      have h1 : (0 : ℝ) ≤ (3 / 2) ^ j := by positivity
      rw [pow_succ] at ih2
      rw [pow_add]
      nlinarith

lemma bd_length (L n : ℕ) (hL : 1 ≤ L) (hfib : Nat.fib (L + 1) ≤ n) (hn : 1000 ≤ n) :
    (L : ℝ) ≤ 3 * Real.log n := by
  have hn' : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hexp : Real.exp 2 ≤ 7.5 := by
    have h := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [h2]
    nlinarith
  have hlogn : 2 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    linarith
  have hlog : (2 : ℝ) / 5 ≤ Real.log (3 / 2) := by
    have h : (2 : ℝ) ≤ Real.log ((3 / 2) ^ 5) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      exact hexp.trans (by norm_num)
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  obtain ⟨j, rfl⟩ : ∃ j, L = j + 1 := ⟨L - 1, by omega⟩
  have h1 : (3 / 2 : ℝ) ^ j ≤ n := (bd_pow_le_fib j).trans (by exact_mod_cast hfib)
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) j)
  push_cast
  linarith

theorem digitsPart_holds : DigitsPart := by
  rintro n ⟨m, hm1, hmn, hcop, l₀, hl, hval⟩ hn
  have hm0 : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn0 : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  cases l₀ with
  | nil =>
      exact absurd hval (div_pos hm0 hn0).ne'
  | cons a l =>
  have hl1 : ∀ b ∈ a :: l, 1 ≤ b := fun b hb => (hl b hb).1
  have hl5 : ∀ b ∈ a :: l, b ≤ 5 := fun b hb => (hl b hb).2
  have hlt : ∀ b ∈ l, 1 ≤ b ∧ b ≤ 5 := fun b hb => hl b (List.mem_cons_of_mem _ hb)
  have ha := hl a List.mem_cons_self
  obtain ⟨hk, hc, hv⟩ := bd_basic (a :: l) hl1
  -- the denominator of the expansion is `n`
  have hnk : n = (bd_pair (a :: l)).2 := by
    have hk' : (0 : ℚ) < (bd_pair (a :: l)).2 := by exact_mod_cast hk
    rw [hv, div_eq_div_iff hn0.ne' hk'.ne'] at hval
    have h : m * (bd_pair (a :: l)).2 = (bd_pair (a :: l)).1 * n := by exact_mod_cast hval
    refine Nat.dvd_antisymm ?_ ?_
    · exact hcop.symm.dvd_of_dvd_mul_left (h ▸ Nat.dvd_mul_left n _)
    · exact hc.symm.dvd_of_dvd_mul_left (h ▸ Nat.dvd_mul_left _ m)
  have hlen : 4 ≤ l.length := by
    by_contra hcon
    have h1 := (bd_upper (a :: l) hl5).1
    have h2 : (a :: l).length ≤ 4 := by
      rw [List.length_cons]
      omega
    have h3 : bd_max (a :: l).length ≤ 701 := by
      generalize (a :: l).length = L at h2
      interval_cases L <;> simp [bd_max]
    omega
  have hlog : ((a :: l).length : ℝ) ≤ 3 * Real.log n := by
    refine bd_length _ n (by simp) ?_ hn
    rw [hnk]
    exact (bd_lower (a :: l) hl1).1
  -- the tail value
  set t := continuedFractionValue l with ht
  have ht0 : 0 ≤ t := by
    rw [ht, (bd_basic l fun b hb => (hlt b hb).1).2.2]
    positivity
  have hat : (a : ℚ) + t = n / m := by
    have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha.1
    have hpos : (0 : ℚ) < a + t := by linarith
    change (m : ℚ) / n = 1 / ((a : ℚ) + t) at hval
    rw [div_eq_div_iff hn0.ne' hpos.ne', one_mul] at hval
    rw [eq_div_iff hm0.ne', mul_comm]
    exact hval
  have hsub : ((n - m : ℕ) : ℚ) = n - m := Nat.cast_sub hmn.le
  have hnm : (0 : ℚ) < ((n - m : ℕ) : ℚ) := by exact_mod_cast (show 0 < n - m by omega)
  have hcop' : Nat.Coprime m (n - m) := (Nat.coprime_sub_self_right hmn.le).mpr hcop
  rcases eq_or_lt_of_le ha.1 with ha1 | ha2
  · refine ⟨m, n - m, l, by omega, hcop', by omega, by omega, hlt, hlen, ?_, ?_⟩
    · refine le_trans ?_ hlog
      exact_mod_cast (show l.length ≤ (a :: l).length by simp)
    · have htm : t = ((n - m : ℕ) : ℚ) / m := by
        rw [← ha1, Nat.cast_one] at hat
        rw [hsub, sub_div, div_self hm0.ne']
        linarith
      cases hl' : l with
      | nil =>
          rw [hl'] at hlen
          simp at hlen
      | cons b l' =>
          have hb : cfFull (b :: l') = t⁻¹ := by
            change (b : ℚ) + continuedFractionValue l' = t⁻¹
            rw [ht, hl']
            change _ = (1 / ((b : ℚ) + continuedFractionValue l'))⁻¹
            rw [one_div, inv_inv]
          rw [hb, htm, inv_div]
  · refine ⟨n - m, m, (a - 1) :: l, by omega, hcop'.symm, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with h | h
      · have := ha.2
        omega
      · exact hlt b h
    · rw [List.length_cons]
      omega
    · exact hlog
    · change ((n - m : ℕ) : ℚ) / m = ((a - 1 : ℕ) : ℚ) + t
      rw [Nat.cast_sub ha.1, Nat.cast_one, hsub, sub_div, div_self hm0.ne']
      linarith

end IntegerRigidity.BridgeCut
