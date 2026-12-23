/-
The growth space `A_m` is the space of harmonic functions whose sums of squares over the balls of
integer radius `n + 1` are at most a constant times `(n + 1)^(2m + d)` (piece M12),
for almost every configuration and for `p_c < p < 1`. One direction
uses the comparison of the functions of `A_m` with harmonic polynomials of degree at most `m`,
the other the lower bound for the number of vertices of the cluster in a ball.
-/
import RapidDecay.PiecesMoments
import PercolationClusterHomogenization.Proofs.Regularity.HigherOrderRegularityUnitBond
import PercolationClusterHomogenization.Proofs.Regularity.HigherRegularityInputs

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology Classical

namespace RigidityDecay

open LatticeProb.Percolation Rigidity.Proofs.Regularity

namespace GrowthSpaceBoundProof

variable {d : ℕ} {ω : Configuration d}

/-- A polynomial of degree at most `m` is `O(r^m)` on the cube of side `r`. -/
theorem abs_eval_le (m : ℕ) (P : MvPolynomial (Fin d) ℝ) (hP : P.totalDegree ≤ m)
    (x : Fin d → ℝ) (r : ℝ) (hr : 1 ≤ r) (hx : ∀ i, |x i| ≤ r) :
    |MvPolynomial.eval x P| ≤ (∑ s ∈ P.support, |P.coeff s|) * r ^ m := by
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ∏ i ∈ s.support, |x i ^ s i| ≤ ∏ i ∈ s.support, r ^ s i := by
        refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
    _ = r ^ ∑ i ∈ s.support, s i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ r ^ m := pow_le_pow_right₀ hr ((MvPolynomial.le_totalDegree hs).trans hP)

/-- The sum of squares over a ball is the number of its points times the square of the
normalised norm. -/
theorem sum_sq_eq (C : OpenComponent ω) (r : ℝ) (u : C → ℝ) :
    ∑ x ∈ componentEuclideanBall C 0 r, u x ^ 2
      = ((componentEuclideanBall C 0 r).card : ℝ) * componentBallL2 C 0 r u ^ 2 := by
  unfold componentBallL2
  rw [Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))]
  rcases (componentEuclideanBall C 0 r).eq_empty_or_nonempty with h | h
  · simp [h]
  · have : ((componentEuclideanBall C 0 r).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr h).ne'
    field_simp

theorem coord_le_of_mem_ball (C : OpenComponent ω) (r : ℝ) (x : C)
    (hx : x ∈ componentEuclideanBall C 0 r) (i : Fin d) : |(x.val i : ℝ)| ≤ r := by
  rw [mem_componentEuclideanBall] at hx
  have h1 := PiLp.norm_apply_le
    (latticeEuclideanEmbedding x.val - latticeEuclideanEmbedding (0 : Vertex d)) i
  rw [← dist_eq_norm] at h1
  have h2 : (latticeEuclideanEmbedding x.val
      - latticeEuclideanEmbedding (0 : Vertex d)) i = (x.val i : ℝ) := by
    simp [latticeEuclideanEmbedding]
  rw [h2, Real.norm_eq_abs] at h1
  exact h1.trans hx.le

/-- Comparison with polynomials gives the bound for the sums of squares. -/
theorem sum_bound (C : OpenComponent ω) (m : ℕ) (X δ K : ℝ) (hX : 1 ≤ X) (hδ : 0 < δ)
    (hK : 0 < K) (hreg : ComponentPolynomialRegularityAt C m X δ K)
    (u : C → ℝ) (hu : u ∈ harmonicGrowthSpace C m) :
    ∃ M : ℝ, ∀ n : ℕ, ∑ x ∈ componentEuclideanBall C 0 (n + 1), u x ^ 2 ≤
      M * ((n : ℝ) + 1) ^ (2 * m + d) := by
  obtain ⟨P, hP⟩ := hreg.1 u hu
  have hPdeg : (P.val).totalDegree ≤ m := ((mem_harmonicPolynomials m P.val).mp P.property).1
  set c : ℝ := ∑ s ∈ P.val.support, |P.val.coeff s| with hc
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨2 * 5 ^ d * ((K * c) ^ 2 + c ^ 2) * X ^ (2 * m + d), fun n => ?_⟩
  set r : ℝ := max ((n : ℝ) + 1) X with hr
  have hr1 : 1 ≤ r := hX.trans (le_max_right _ _)
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hsub : componentEuclideanBall C 0 ((n : ℝ) + 1) ⊆ componentEuclideanBall C 0 r := by
    intro x hx
    rw [mem_componentEuclideanBall] at hx ⊢
    exact hx.trans_le (le_max_left _ _)
  have hpoly : ∀ x ∈ componentEuclideanBall C 0 r,
      |restrictContinuumPolynomial C P.val x| ≤ c * r ^ m := fun x hx =>
    abs_eval_le m P.val hPdeg _ r hr1 (coord_le_of_mem_ball C r x hx)
  have hnorm : continuumBallSeminorm 0 r (continuumPolynomial P.val) ≤ c * r ^ m := by
    refine continuumBallSeminorm_le_of_abs_le 0
      (mul_nonneg hc0 (pow_nonneg hr0.le _)) _ fun x hx => ?_
    rw [continuumPolynomial_apply]
    refine abs_eval_le m P.val hPdeg _ r hr1 fun i => ?_
    have h1 : ‖x‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    have h2 := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at h2
    exact h2.trans h1.le
  have herr : componentBallL2 C 0 r (u - restrictContinuumPolynomial C P.val)
      ≤ K * c * r ^ m := by
    refine (hP r (le_max_right _ _)).trans ?_
    have h1 : r ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith)
    have h2 : K * r ^ (-δ) ≤ K := mul_le_of_le_one_right hK.le h1
    rw [mul_assoc K c]
    exact mul_le_mul h2 hnorm (apply_nonneg _ _) hK.le
  have hcard : ((componentEuclideanBall C 0 r).card : ℝ) ≤ (5 * r) ^ d := by
    refine (componentEuclideanBall_card_le_box C 0 r).trans
      (pow_le_pow_left₀ (by positivity) ?_ d)
    have := (Nat.ceil_lt_add_one hr0.le).le
    linarith
  have hsplit : ∑ x ∈ componentEuclideanBall C 0 r, u x ^ 2
      ≤ 2 * ∑ x ∈ componentEuclideanBall C 0 r,
          (u - restrictContinuumPolynomial C P.val) x ^ 2
        + 2 * ∑ x ∈ componentEuclideanBall C 0 r, restrictContinuumPolynomial C P.val x ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Pi.sub_apply]
    nlinarith [sq_nonneg (u x - 2 * restrictContinuumPolynomial C P.val x)]
  have h1 : ∑ x ∈ componentEuclideanBall C 0 r,
        (u - restrictContinuumPolynomial C P.val) x ^ 2 ≤ (5 * r) ^ d * (K * c * r ^ m) ^ 2 := by
    rw [sum_sq_eq]
    exact mul_le_mul hcard (pow_le_pow_left₀ (componentBallL2_nonneg C 0 r _) herr 2)
      (sq_nonneg _) (by positivity)
  have h2 : ∑ x ∈ componentEuclideanBall C 0 r, restrictContinuumPolynomial C P.val x ^ 2
      ≤ (5 * r) ^ d * (c * r ^ m) ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ ((c * r ^ m) ^ 2) fun x hx => ?_).trans ?_
    · rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hpoly x hx) 2
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  have hrX : r ≤ X * ((n : ℝ) + 1) := by
    refine max_le ?_ ?_
    · exact le_mul_of_one_le_left (by positivity) hX
    · exact le_mul_of_one_le_right (by linarith) hn1
  calc ∑ x ∈ componentEuclideanBall C 0 (n + 1), u x ^ 2
      ≤ ∑ x ∈ componentEuclideanBall C 0 r, u x ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ ≤ 2 * ((5 * r) ^ d * (K * c * r ^ m) ^ 2) + 2 * ((5 * r) ^ d * (c * r ^ m) ^ 2) :=
        hsplit.trans (by linarith)
    _ = 2 * 5 ^ d * ((K * c) ^ 2 + c ^ 2) * r ^ (2 * m + d) := by ring
    _ ≤ 2 * 5 ^ d * ((K * c) ^ 2 + c ^ 2) * (X * ((n : ℝ) + 1)) ^ (2 * m + d) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hrX _) (by positivity)
    _ = 2 * 5 ^ d * ((K * c) ^ 2 + c ^ 2) * X ^ (2 * m + d) * ((n : ℝ) + 1) ^ (2 * m + d) := by
        rw [mul_pow X]; ring

/-- The bound for the sums of squares and the density of the cluster give the growth. -/
theorem subpolynomial_of_sum_bound (C : OpenComponent ω) (m : ℕ) (X κ : ℝ) (hκ : 0 < κ)
    (hdens : ∀ r : ℝ, X ≤ r → κ * r ^ d ≤ (componentEuclideanBall C 0 r).card)
    (u : C → ℝ) (M : ℝ) (hM : ∀ n : ℕ, ∑ x ∈ componentEuclideanBall C 0 (n + 1), u x ^ 2 ≤
      M * ((n : ℝ) + 1) ^ (2 * m + d)) :
    componentL2Subpolynomial C m u := by
  set M' : ℝ := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  set B : ℝ := Real.sqrt (M' * 2 ^ (2 * m + d) / κ) with hB
  have hlim : Tendsto (fun R : ℝ => R⁻¹ * B) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul_const B
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop 0] with R hR
    exact componentL2_scaled_nonneg C m _ hR
  · filter_upwards [eventually_ge_atTop (max X 1)] with R hR
    have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
    have hR0 : 0 < R := one_pos.trans_le hR1
    set n : ℕ := ⌊R⌋₊ with hn
    have hnR : (n : ℝ) ≤ R := Nat.floor_le hR0.le
    have hRn : R < (n : ℝ) + 1 := Nat.lt_floor_add_one R
    have hsum : ∑ x ∈ componentEuclideanBall C 0 R, u x ^ 2
        ≤ M' * (2 * R) ^ (2 * m + d) := by
      have hsub : componentEuclideanBall C 0 R ⊆ componentEuclideanBall C 0 ((n : ℝ) + 1) := by
        intro x hx
        rw [mem_componentEuclideanBall] at hx ⊢
        exact hx.trans hRn
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans ?_
      refine (hM n).trans (mul_le_mul (le_max_left _ _) ?_ (by positivity) hM'0)
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have hnorm : componentBallL2 C 0 R u ≤ B * R ^ m := by
      have hBm : 0 ≤ B * R ^ m := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hR0.le _)
      unfold componentBallL2
      rw [Real.sqrt_le_left hBm]
      have hcard := hdens R ((le_max_left _ _).trans hR)
      have hcard0 : (0 : ℝ) < (componentEuclideanBall C 0 R).card :=
        lt_of_lt_of_le (mul_pos hκ (pow_pos hR0 _)) hcard
      rw [div_le_iff₀ hcard0]
      refine hsum.trans ?_
      have hB2 : B ^ 2 = M' * 2 ^ (2 * m + d) / κ := by
        rw [hB, Real.sq_sqrt (by positivity)]
      have heq : M' * (2 * R) ^ (2 * m + d) = (B * R ^ m) ^ 2 * (κ * R ^ d) := by
        rw [mul_pow B, hB2]
        field_simp
        ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hcard (sq_nonneg _)
    calc (R ^ (m + 1))⁻¹ * componentBallL2 C 0 R u ≤ (R ^ (m + 1))⁻¹ * (B * R ^ m) :=
          mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (pow_nonneg hR0.le _))
      _ = R⁻¹ * B := by
          rw [pow_succ]
          field_simp

end GrowthSpaceBoundProof

open GrowthSpaceBoundProof

/-- M12: membership in `A_m` through a bound for the sums of squares, for `p_c < p < 1`. -/
theorem GrowthSpaceBound_holds (d : ℕ) [NeZero d] (hd : 3 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) : GrowthSpaceBound d p := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨_, δ, _, _, hδ, _, K, hK, X, _, hX1, _, hreg⟩ :=
    higherOrderRegularity_unitBond_holds (d := d) hd2 hpc
  obtain ⟨_, _, _, _, _, κ₀, _, _, _, _, _, _, hκ₀, _, _, _, _, Y, _, _, _, hinp⟩ :=
    exists_higherRegularityInputs (d := d) hd2 hpc hp1
  unfold GrowthSpaceBound
  filter_upwards [hreg, hinp] with ω h1 h2 h m u
  have hr := (h1.2 h).2 m
  have hdens := (h2 h).1.1
  refine ⟨fun hu => ?_, fun ⟨hharm, M, hM⟩ => ?_⟩
  · exact ⟨((mem_harmonicGrowthSpace_iff _ m u).mp hu).1,
      sum_bound _ m (X ω) δ (K m) (hX1 ω) hδ (hK m) hr u hu⟩
  · exact (mem_harmonicGrowthSpace_iff _ m u).mpr
      ⟨hharm, subpolynomial_of_sum_bound _ m (Y ω) κ₀ hκ₀ hdens u M hM⟩

end RigidityDecay

#print axioms RigidityDecay.GrowthSpaceBound_holds
