/-
The Taylor polynomial of `y ↦ |x - y|^(2-d)` at the origin (statement `TaylorKernel` of
`RapidDecay.PiecesRare`), cut into lemmas.

Write `|x - y|^(2-d) = |x|^(2-d) (1 + t)^(-(d-2)/2)` with `t = (|y|² - 2 x·y) / |x|²`. Expand the
binomial series up to `t^k`, expand each power `t^j` into terms of degree `j + i` in `y`, and keep
those with `j + i ≤ k`.

The statement is first derived from seven lemmas taken as hypotheses (`TaylorKernel_of`); the
lemmas are then proved (`TaylorKernel_holds`).
-/
import RapidDecay.PiecesRare
import Mathlib.Analysis.Analytic.Binomial

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MvPolynomial
open scoped BigOperators

namespace RigidityDecay

variable {d : ℕ}

/-- The exponent `-(d-2)/2`. -/
noncomputable def kernelExp (d : ℕ) : ℝ := -(((d - 2 : ℕ)) : ℝ) / 2

/-- The variable `t = (|y|² - 2 x·y) / |x|²`. -/
noncomputable def kernelT (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i, y i ^ 2 - 2 * ∑ i, x i * y i) / ‖x‖ ^ 2

/-- `|y|²` as a polynomial. -/
noncomputable def sqPoly (d : ℕ) : MvPolynomial (Fin d) ℝ := ∑ i, X i ^ 2

/-- `y ↦ x·y` as a polynomial. -/
noncomputable def linPoly (x : EuclideanSpace ℝ (Fin d)) : MvPolynomial (Fin d) ℝ :=
  ∑ i, C (x i) * X i

/-- The term of `t^j` with `|y|^(2i)` and `(x·y)^(j-i)`, times the binomial coefficient. -/
noncomputable def taylorTerm (x : EuclideanSpace ℝ (Fin d)) (j i : ℕ) :
    MvPolynomial (Fin d) ℝ :=
  C (Ring.choose (kernelExp d) j * (j.choose i : ℝ) * ((‖x‖ ^ 2) ^ j)⁻¹) *
    (sqPoly d ^ i * (C (-2) * linPoly x) ^ (j - i))

/-- The Taylor polynomial of degree `k`. -/
noncomputable def taylorPoly (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) : MvPolynomial (Fin d) ℝ :=
  C ((‖x‖ ^ (d - 2))⁻¹) *
    ∑ j ∈ Finset.range (k + 1),
      ∑ i ∈ (Finset.range (j + 1)).filter (fun i => j + i ≤ k), taylorTerm x j i

/-! ### The lemmas

They are stated first, as the hypotheses of `TaylorKernel_of`, and proved below. -/

/-- L1. The truncated binomial series with a uniform remainder. -/
def BinomialRemainder : Prop :=
  ∀ (a : ℝ) (k : ℕ), ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |t| ≤ 9 / 16 →
    |(1 + t) ^ a - ∑ j ∈ Finset.range (k + 1), Ring.choose a j * t ^ j| ≤
      M * |t| ^ (k + 1)

/-- L2. The kernel in terms of `t`. -/
def KernelEqRpow (d : ℕ) : Prop :=
  3 ≤ d → ∀ x y : EuclideanSpace ℝ (Fin d), x ≠ 0 → ‖y‖ ≤ ‖x‖ / 4 →
    (‖x - y‖ ^ (d - 2))⁻¹ = (‖x‖ ^ (d - 2))⁻¹ * (1 + kernelT x y) ^ kernelExp d

/-- L3. The size of `t`. -/
def KernelTBound (d : ℕ) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin d), x ≠ 0 → ‖y‖ ≤ ‖x‖ / 4 →
    |kernelT x y| ≤ 9 / 4 * (‖y‖ / ‖x‖)

/-- L4. The terms of one power add up to it. -/
def SumTaylorTerm (d : ℕ) : Prop :=
  ∀ (x y : EuclideanSpace ℝ (Fin d)) (j : ℕ),
    ∑ i ∈ Finset.range (j + 1), eval (fun i => y i) (taylorTerm x j i) =
      Ring.choose (kernelExp d) j * kernelT x y ^ j

/-- L5. The degree of a term. -/
def TaylorTermHomogeneous (d : ℕ) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin d)) (j i : ℕ), i ≤ j → (taylorTerm x j i).IsHomogeneous (j + i)

/-- L6. The size of a term. -/
def TaylorTermBound (d : ℕ) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin d), x ≠ 0 → ∀ j i : ℕ, i ≤ j →
    |eval (fun i => y i) (taylorTerm x j i)| ≤
      |Ring.choose (kernelExp d) j| * (j.choose i : ℝ) * 2 ^ (j - i) *
        (‖y‖ / ‖x‖) ^ (j + i)

/-- L7. A coefficient of `|y|^(2i) (-2 x·y)^n` is a homogeneous polynomial of degree `n` in
`x`. -/
def CoeffPolynomial (d : ℕ) : Prop :=
  ∀ (n i : ℕ) (m : Fin d →₀ ℕ), ∃ Q : MvPolynomial (Fin d) ℝ, Q.IsHomogeneous n ∧
    ∀ x : EuclideanSpace ℝ (Fin d),
      coeff m (sqPoly d ^ i * (C (-2) * linPoly x) ^ n) = eval (fun i => x i) Q

/-! ### Proofs of the lemmas -/

theorem binomialRemainder_holds : BinomialRemainder := by
  intro a k
  have h := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)
  have h34 : (((3 / 4 : NNReal)) : ENNReal) < 1 := by
    rw [ENNReal.coe_lt_one_iff, div_lt_one (by norm_num)]
    norm_num
  obtain ⟨c, hc, K, hK, hb⟩ := h.uniform_geometric_approx' h34
  refine ⟨K * (4 / 3) ^ (k + 1), by positivity, fun t ht => ?_⟩
  have hmem : t ∈ Metric.ball (0 : ℝ) ((3 / 4 : NNReal) : ℝ) := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    refine lt_of_le_of_lt ht ?_
    norm_num
  have h' := hb t hmem (k + 1)
  have hps : (binomialSeries ℝ a).partialSum (k + 1) t =
      ∑ j ∈ Finset.range (k + 1), Ring.choose a j * t ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [zero_add, hps, Real.norm_eq_abs, Real.norm_eq_abs] at h'
  refine h'.trans ?_
  have hr : (((3 / 4 : NNReal)) : ℝ) = 3 / 4 := by norm_num
  rw [hr, mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ _) hK.le
  · have := hc.1.le
    positivity
  · calc c * (|t| / (3 / 4)) ≤ 1 * (|t| / (3 / 4)) :=
          mul_le_mul_of_nonneg_right hc.2.le (by positivity)
      _ = 4 / 3 * |t| := by ring

theorem sum_mul_eq_inner (x y : EuclideanSpace ℝ (Fin d)) :
    ∑ i, x i * y i = inner ℝ x y := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [RCLike.inner_apply, conj_trivial, mul_comm]

theorem kernelT_eq (x y : EuclideanSpace ℝ (Fin d)) :
    kernelT x y = (‖y‖ ^ 2 - 2 * inner ℝ x y) / ‖x‖ ^ 2 := by
  rw [kernelT, sum_mul_eq_inner, EuclideanSpace.real_norm_sq_eq y]

theorem kernelEqRpow_holds (d : ℕ) : KernelEqRpow d := by
  intro _ x y hx hy
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hxy : 0 < ‖x - y‖ := by
    have := norm_sub_norm_le x y
    linarith
  have h1t : 1 + kernelT x y = (‖x - y‖ / ‖x‖) ^ 2 := by
    rw [kernelT_eq, div_pow, norm_sub_sq_real]
    field_simp
    ring
  have hpow : (1 + kernelT x y) ^ kernelExp d = ((‖x - y‖ / ‖x‖) ^ (d - 2))⁻¹ := by
    have hq : (0 : ℝ) ≤ ‖x - y‖ / ‖x‖ := by positivity
    have he : ((2 : ℕ) : ℝ) * kernelExp d = -(((d - 2 : ℕ)) : ℝ) := by
      rw [kernelExp]
      push_cast
      ring
    rw [h1t, ← Real.rpow_natCast_mul hq, he, Real.rpow_neg hq, Real.rpow_natCast]
  rw [hpow, div_pow, inv_div]
  have h1 : ‖x‖ ^ (d - 2) ≠ 0 := pow_ne_zero _ hxn.ne'
  have h2 : ‖x - y‖ ^ (d - 2) ≠ 0 := pow_ne_zero _ hxy.ne'
  field_simp

theorem kernelTBound_holds (d : ℕ) : KernelTBound d := by
  intro x y hx hy
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hi := abs_real_inner_le_norm x y
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
  have hnum : |‖y‖ ^ 2 - 2 * inner ℝ x y| ≤ 9 / 4 * ‖y‖ * ‖x‖ := by
    have h1 : ‖y‖ ^ 2 ≤ ‖y‖ * ‖x‖ / 4 := by
      nlinarith [mul_le_mul_of_nonneg_left hy hy0]
    rw [abs_le] at hi ⊢
    constructor <;> nlinarith [hi.1, hi.2, sq_nonneg ‖y‖]
  rw [kernelT_eq, abs_div, abs_of_pos (pow_pos hxn 2), div_le_iff₀ (pow_pos hxn 2)]
  refine hnum.trans_eq ?_
  field_simp

theorem eval_taylorTerm (x y : EuclideanSpace ℝ (Fin d)) (j i : ℕ) :
    eval (fun i => y i) (taylorTerm x j i) =
      Ring.choose (kernelExp d) j * (j.choose i : ℝ) * ((‖x‖ ^ 2) ^ j)⁻¹ *
        ((‖y‖ ^ 2) ^ i * (-2 * inner ℝ x y) ^ (j - i)) := by
  have hsq : eval (fun i => y i) (sqPoly d) = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [sqPoly]
  have hlin : eval (fun i => y i) (linPoly x) = inner ℝ x y := by
    rw [← sum_mul_eq_inner]
    simp [linPoly]
  simp only [taylorTerm, map_mul, map_pow, eval_C, hsq, hlin]

theorem sumTaylorTerm_holds (d : ℕ) : SumTaylorTerm d := by
  intro x y j
  have ht : kernelT x y = (‖y‖ ^ 2 + -2 * inner ℝ x y) * (‖x‖ ^ 2)⁻¹ := by
    rw [kernelT_eq, div_eq_mul_inv]
    ring
  rw [ht, mul_pow, add_pow, inv_pow, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_taylorTerm]
  ring

theorem sqPoly_isHomogeneous (d : ℕ) : (sqPoly d).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun l _ => isHomogeneous_X_pow l 2

theorem linPoly_isHomogeneous (x : EuclideanSpace ℝ (Fin d)) : (linPoly x).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun l _ => (isHomogeneous_X ℝ l).C_mul _

theorem taylorTermHomogeneous_holds (d : ℕ) : TaylorTermHomogeneous d := by
  intro x j i hi
  have h := ((sqPoly_isHomogeneous d).pow i).mul
    (((linPoly_isHomogeneous x).C_mul (-2)).pow (j - i))
  have he : 2 * i + 1 * (j - i) = j + i := by omega
  rw [he] at h
  exact h.C_mul _

theorem taylorTermBound_holds (d : ℕ) : TaylorTermBound d := by
  intro x y hx j i hi
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [eval_taylorTerm, Nat.add_sub_cancel_left]
  have hin : 2 * |inner ℝ x y| ≤ 2 * (‖x‖ * ‖y‖) :=
    mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x y) zero_le_two
  simp only [abs_mul, abs_inv, abs_pow, abs_neg, Nat.abs_cast, Nat.abs_ofNat, abs_norm]
  have h1 : ‖x‖ ≠ 0 := hxn.ne'
  calc _ ≤ |Ring.choose (kernelExp d) (i + n)| * ((i + n).choose i : ℝ) *
          ((‖x‖ ^ 2) ^ (i + n))⁻¹ * ((‖y‖ ^ 2) ^ i * (2 * (‖x‖ * ‖y‖)) ^ n) := by
        gcongr
    _ = _ := by
        rw [div_pow]
        field_simp
        ring

theorem coeffPolynomial_holds (d : ℕ) : CoeffPolynomial d := by
  intro n i m
  set L : MvPolynomial (Fin d) (MvPolynomial (Fin d) ℝ) :=
    C (C (-2)) * ∑ l, C (X l) * X l with hL
  have hL1 : ∀ m, (coeff m L).IsHomogeneous 1 := by
    intro m
    rw [hL, coeff_C_mul, coeff_sum]
    refine IsHomogeneous.C_mul (IsHomogeneous.sum _ _ _ fun l _ => ?_) _
    rw [coeff_C_mul, coeff_X]
    split_ifs
    · rw [mul_one]
      exact isHomogeneous_X ℝ l
    · rw [mul_zero]
      exact isHomogeneous_zero _ _ _
  have hLn : ∀ (n : ℕ) m, (coeff m (L ^ n)).IsHomogeneous n := by
    intro n
    induction n with
    | zero =>
      intro m
      rw [pow_zero, coeff_one]
      split_ifs
      · exact isHomogeneous_one _ _
      · exact isHomogeneous_zero _ _ _
    | succ n ih =>
      intro m
      rw [pow_succ, coeff_mul]
      exact IsHomogeneous.sum _ _ _ fun q _ => (ih q.1).mul (hL1 q.2)
  set A : MvPolynomial (Fin d) (MvPolynomial (Fin d) ℝ) :=
    MvPolynomial.map C (sqPoly d ^ i) with hA
  refine ⟨coeff m (A * L ^ n), ?_, fun x => ?_⟩
  · rw [coeff_mul]
    refine IsHomogeneous.sum _ _ _ fun q _ => ?_
    have h0 : (coeff q.1 A).IsHomogeneous 0 := by
      rw [hA, coeff_map]
      exact isHomogeneous_C _ _
    have h := h0.mul (hLn n q.2)
    rwa [zero_add] at h
  · have hmap : MvPolynomial.map (eval fun i => x i) (A * L ^ n) =
        sqPoly d ^ i * (C (-2) * linPoly x) ^ n := by
      have hsq : MvPolynomial.map (eval fun i => x i) A = sqPoly d ^ i := by
        have hcomp : (eval fun i => x i).comp (C : ℝ →+* MvPolynomial (Fin d) ℝ) =
            RingHom.id ℝ := RingHom.ext fun r => eval_C r
        rw [hA, MvPolynomial.map_map, hcomp, MvPolynomial.map_id]
      have hlin : MvPolynomial.map (eval fun i => x i) L = C (-2) * linPoly x := by
        simp only [hL, linPoly, map_mul, map_sum, map_C, map_X, eval_C, eval_X]
      rw [map_mul, map_pow, hsq, hlin]
    rw [← hmap, coeff_map]

/-! ### The statement from the lemmas -/

theorem TaylorKernel_of (d : ℕ) (hd : 3 ≤ d) (hbin : BinomialRemainder)
    (hker : KernelEqRpow d) (ht_le : KernelTBound d) (hsum : SumTaylorTerm d)
    (hhom : TaylorTermHomogeneous d) (hterm : TaylorTermBound d)
    (hcoeff : CoeffPolynomial d) : TaylorKernel d := by
  intro k
  obtain ⟨M, hM0, hM⟩ := hbin (kernelExp d) k
  set S : ℝ := ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (j + 1),
    |Ring.choose (kernelExp d) j| * (j.choose i : ℝ) * 2 ^ (j - i) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => by positivity
  refine ⟨M * (9 / 4) ^ (k + 1) + S + 1, by positivity, fun x => taylorPoly k x, ?_, ?_⟩
  · intro x hx
    constructor
    · refine le_trans (totalDegree_mul _ _) ?_
      rw [totalDegree_C, zero_add]
      refine totalDegree_finsetSum_le fun j _ => totalDegree_finsetSum_le fun i hi => ?_
      obtain ⟨hij, hk⟩ := Finset.mem_filter.1 hi
      exact le_trans
        (hhom x j i (by rw [Finset.mem_range] at hij; omega)).totalDegree_le hk
    · intro y hy
      have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
      set s : ℝ := ‖y‖ / ‖x‖ with hs
      have hs0 : 0 ≤ s := by positivity
      have hs1 : s ≤ 1 / 4 := by
        rw [hs, div_le_iff₀ hxn]; linarith
      set N : ℝ := (‖x‖ ^ (d - 2))⁻¹ with hN
      have hN0 : 0 ≤ N := by positivity
      set t : ℝ := kernelT x y with ht
      have ht1 : |t| ≤ 9 / 4 * s := ht_le x y hx hy
      have ht2 : |t| ≤ 9 / 16 := by linarith
      set u : ℕ → ℕ → ℝ := fun j i => eval (fun i => y i) (taylorTerm x j i) with hu
      have hsplit : ∑ j ∈ Finset.range (k + 1), Ring.choose (kernelExp d) j * t ^ j =
          (∑ j ∈ Finset.range (k + 1),
              ∑ i ∈ (Finset.range (j + 1)).filter (fun i => j + i ≤ k), u j i) +
            ∑ j ∈ Finset.range (k + 1),
              ∑ i ∈ (Finset.range (j + 1)).filter (fun i => ¬ j + i ≤ k), u j i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_filter_add_sum_filter_not]
        exact (hsum x y j).symm
      have heval : eval (fun i => y i) (taylorPoly k x) =
          N * ∑ j ∈ Finset.range (k + 1),
            ∑ i ∈ (Finset.range (j + 1)).filter (fun i => j + i ≤ k), u j i := by
        simp only [taylorPoly, map_mul, eval_C, map_sum, hu, hN]
      have hdrop : |∑ j ∈ Finset.range (k + 1),
            ∑ i ∈ (Finset.range (j + 1)).filter (fun i => ¬ j + i ≤ k), u j i| ≤
          S * s ^ (k + 1) := by
        rw [hS, Finset.sum_mul]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
        rw [Finset.sum_mul]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        refine le_trans (Finset.sum_le_sum (g := fun i => |Ring.choose (kernelExp d) j| *
          (j.choose i : ℝ) * 2 ^ (j - i) * s ^ (k + 1)) fun i hi => ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ => by positivity)
        obtain ⟨hij, hk⟩ := Finset.mem_filter.1 hi
        refine le_trans (hterm x y hx j i
          (by rw [Finset.mem_range] at hij; omega)) ?_
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hs0 (by linarith) (by omega)) (by positivity)
      have hrem : |(1 + t) ^ kernelExp d -
            ∑ j ∈ Finset.range (k + 1), Ring.choose (kernelExp d) j * t ^ j| ≤
          M * (9 / 4) ^ (k + 1) * s ^ (k + 1) := by
        refine le_trans (hM t ht2) ?_
        rw [mul_assoc, ← mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht1 _) hM0
      rw [hker hd x y hx hy, heval, ← hN, ← ht, ← mul_sub, abs_mul,
        abs_of_nonneg hN0, mul_comm _ N]
      refine mul_le_mul_of_nonneg_left ?_ hN0
      have hsk : (0 : ℝ) ≤ s ^ (k + 1) := pow_nonneg hs0 _
      have hkey : (1 + t) ^ kernelExp d - ∑ j ∈ Finset.range (k + 1),
              ∑ i ∈ (Finset.range (j + 1)).filter (fun i => j + i ≤ k), u j i =
            ((1 + t) ^ kernelExp d -
                ∑ j ∈ Finset.range (k + 1), Ring.choose (kernelExp d) j * t ^ j) +
              ∑ j ∈ Finset.range (k + 1),
                ∑ i ∈ (Finset.range (j + 1)).filter (fun i => ¬ j + i ≤ k), u j i := by
        rw [hsplit]; ring
      rw [hkey]
      refine le_trans (abs_add_le _ _) ?_
      nlinarith [hrem, hdrop]
  · intro m hm
    choose Qm hQm hQmc using fun n i => hcoeff n i m
    refine ⟨∑ j ∈ Finset.range (k + 1),
      ∑ i ∈ (Finset.range (j + 1)).filter (fun i => j + i = k),
        C (Ring.choose (kernelExp d) j * (j.choose i : ℝ)) * (sqPoly d ^ i * Qm (j - i) i),
      ?_, ?_⟩
    · refine IsHomogeneous.sum _ _ _ fun j _ => IsHomogeneous.sum _ _ _ fun i hi => ?_
      obtain ⟨hij, hk⟩ := Finset.mem_filter.1 hi
      rw [Finset.mem_range] at hij
      have hsq : (sqPoly d).IsHomogeneous 2 :=
        IsHomogeneous.sum _ _ _ fun l _ => isHomogeneous_X_pow l 2
      have h := (hsq.pow i).mul (hQm (j - i) i)
      have he : 2 * i + (j - i) = k := by omega
      rw [he] at h
      exact h.C_mul _
    · intro x hx
      have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hsqx : eval (fun i => x i) (sqPoly d) = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [sqPoly]
      have hdeg : m.degree = k := by rw [Finsupp.degree_eq_sum]; exact hm
      simp only [taylorPoly, coeff_C_mul, coeff_sum, map_sum, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hz : ∀ i ∈ (Finset.range (j + 1)).filter (fun i => j + i ≤ k),
          i ∉ (Finset.range (j + 1)).filter (fun i => j + i = k) →
          (‖x‖ ^ (d - 2))⁻¹ * coeff m (taylorTerm x j i) = 0 := by
        intro i hi hni
        obtain ⟨hij, hk⟩ := Finset.mem_filter.1 hi
        have hne : j + i ≠ k := fun h => hni (Finset.mem_filter.2 ⟨hij, h⟩)
        rw [Finset.mem_range] at hij
        rw [(hhom x j i (by omega)).coeff_eq_zero (by omega), mul_zero]
      have hsub : (Finset.range (j + 1)).filter (fun i => j + i = k) ⊆
          (Finset.range (j + 1)).filter (fun i => j + i ≤ k) := by
        intro i hi
        obtain ⟨hij, hk⟩ := Finset.mem_filter.1 hi
        exact Finset.mem_filter.2 ⟨hij, hk.le⟩
      rw [← Finset.sum_subset hsub hz]
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hij, hk⟩ := Finset.mem_filter.1 hi
      rw [Finset.mem_range] at hij
      rw [taylorTerm, coeff_C_mul, hQmc (j - i) i x]
      simp only [map_mul, map_pow, eval_C, hsqx]
      have hpow : ‖x‖ ^ (d - 2 + 2 * k) = ‖x‖ ^ (d - 2) * (‖x‖ ^ 2) ^ j * (‖x‖ ^ 2) ^ i := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        omega
      rw [hpow]
      have h1 : ‖x‖ ^ (d - 2) ≠ 0 := pow_ne_zero _ hxn.ne'
      have h2 : (‖x‖ ^ 2) ^ j ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hxn.ne')
      have h3 : (‖x‖ ^ 2) ^ i ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hxn.ne')
      field_simp

theorem TaylorKernel_holds (d : ℕ) (hd : 3 ≤ d) : TaylorKernel d :=
  TaylorKernel_of d hd binomialRemainder_holds (kernelEqRpow_holds d) (kernelTBound_holds d)
    (sumTaylorTerm_holds d) (taylorTermHomogeneous_holds d) (taylorTermBound_holds d)
    (coeffPolynomial_holds d)

end RigidityDecay

#print axioms RigidityDecay.TaylorKernel_holds
