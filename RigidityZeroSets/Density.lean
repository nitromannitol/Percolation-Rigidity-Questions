import RigidityZeroSets.Pieces
import PercolationClusterHomogenization.Proofs.Percolation.SupercriticalUniqueness
import PercolationClusterHomogenization.Proofs.Regularity.ClusterCubeDensityOfConcentration
/-
Part of the planar case of Problem 1.7 of Bou-Rabee, Cooperman and Dario: in dimension two the
printed statement is false.

Here: the squares `I_j` carry a positive proportion of cluster points. The density estimate on
triadic cubes of the library, centred at the origin, is applied to a cube of side comparable to
the radius of `I_j` which lies inside `I_j`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Classical

namespace RigidityZeroSets

open LatticeProb.Percolation Rigidity.External Rigidity.Percolation Rigidity.Proofs.Regularity

/-- The density estimate gives the lower bound on the number of cluster points in `I_j`. -/
theorem densityStep_holds : DensityStep := by
  intro hDG p hp hp1 a ha
  have hθ : 0 < theta 2 p := theta_pos_of_criticalProbability_lt 2 p hp
  have hU : ∀ᵐ ω ∂latticeBondLaw 2 p, HasUniqueInfiniteOpenComponent ω :=
    (mem_ae_iff_prob_eq_one (measurableSet_uniqueInfiniteComponentEvent 2)).2
      (uniqueInfiniteComponentEvent_eq_one_of_criticalProbability_lt 2 p hp)
  obtain ⟨s, C, -, -, hz⟩ := exists_clusterCubeDensity_of_concentration (d := 2) le_rfl p
    (hDG 2 le_rfl p hp hp1) (12 * (1 + 2 * a) / a)
  obtain ⟨M, -, -, -, hae⟩ := hz 0
  refine ⟨theta 2 p / 2 * (a ^ 2 / 36), by positivity, ?_⟩
  filter_upwards [hae, hU] with ω hω hu
  refine ⟨hu, ?_⟩
  have hgrow : Tendsto (fun j : ℕ => a * 2 ^ j) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop ha
  filter_upwards [hgrow.eventually_ge_atTop (max 2 (6 * M ω))] with j hj
  have hj2 : (2 : ℝ) ≤ a * 2 ^ j := (le_max_left _ _).trans hj
  have hjM : 6 * M ω ≤ a * 2 ^ j := (le_max_right _ _).trans hj
  set R : ℤ := squareRadius a j with hR
  have hRup : (R : ℝ) ≤ a * 2 ^ j := Int.floor_le _
  have hRlow : a * 2 ^ j - 1 < (R : ℝ) := Int.sub_one_lt_floor _
  have hR1 : 1 ≤ R := Int.le_floor.mpr (by push_cast; linarith)
  set m : ℕ := Nat.log 3 R.toNat with hm
  have hR0 : R.toNat ≠ 0 := by omega
  have hmR : (3 : ℤ) ^ m ≤ R := by
    have : 3 ^ m ≤ R.toNat := Nat.pow_log_le_self 3 hR0
    have h' : ((3 ^ m : ℕ) : ℤ) ≤ (R.toNat : ℤ) := by exact_mod_cast this
    rw [Int.toNat_of_nonneg (by omega)] at h'
    exact_mod_cast h'
  have hRm : R < 3 * (3 : ℤ) ^ m := by
    have : R.toNat < 3 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h' : (R.toNat : ℤ) < ((3 ^ (m + 1) : ℕ) : ℤ) := by exact_mod_cast this
    rw [Int.toNat_of_nonneg (by omega)] at h'
    push_cast at h'
    rw [pow_succ'] at h'
    exact h'
  have hlow : a * 2 ^ j ≤ 6 * (3 : ℝ) ^ m := by
    have h1 : R + 1 ≤ 3 * (3 : ℤ) ^ m := by omega
    have h2 : (R : ℝ) + 1 ≤ 3 * (3 : ℝ) ^ m := by exact_mod_cast h1
    linarith
  set t : ℤ := (3 : ℤ) ^ m with ht
  have ht1 : 1 ≤ t := one_le_pow₀ (by norm_num)
  have htodd : t % 2 = 1 := Int.odd_iff.mp (Odd.pow (by decide : Odd (3 : ℤ)))
  set c : ℤ := (2 ^ j + t / 2) / t with hc
  have hcent : 2 * |t * c - 2 ^ j| < t := by
    have h1 : t * c + (2 ^ j + t / 2) % t = 2 ^ j + t / 2 := Int.mul_ediv_add_emod _ _
    have h2 := Int.emod_nonneg (2 ^ j + t / 2) (show t ≠ 0 by omega)
    have h3 := Int.emod_lt_of_pos (2 ^ j + t / 2) (show 0 < t by omega)
    have h4 : |t * c - 2 ^ j| ≤ t / 2 := abs_le.mpr ⟨by omega, by omega⟩
    omega
  set k : Vertex 2 := ![c, 0] with hk
  -- the triadic cube around `3^m k` lies in `I_j`
  have hcube : ∀ y : Vertex 2, (∀ i, |(y i : ℝ) - 3 ^ m * (k i : ℝ)| < 3 ^ m / 2) →
      InSquare a j y ∧ |y 0| ≤ 2 ^ j + R ∧ |y 1| ≤ R := by
    intro y hy
    have hyi : ∀ i, 2 * |y i - t * k i| < t := by
      intro i
      have h1 : 2 * |(y i : ℝ) - 3 ^ m * (k i : ℝ)| < 3 ^ m := by linarith [hy i]
      have h2 : ((2 * |y i - t * k i| : ℤ) : ℝ) < ((t : ℤ) : ℝ) := by
        simp only [ht]
        push_cast
        exact h1
      exact_mod_cast h2
    have h0 := hyi 0
    have h1 := hyi 1
    simp only [hk, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
      at h0 h1
    have h2 : |y 0 - 2 ^ j| ≤ R := by
      have := abs_sub_le (y 0) (t * c) (2 ^ j)
      omega
    have h3 : |y 1| ≤ R := by omega
    refine ⟨?_, ?_, h3⟩
    · show max |y 0 - squareCentre j 0| |y 1 - squareCentre j 1| ≤ squareRadius a j
      simp only [squareCentre, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
      exact max_le h2 h3
    · have h4 := abs_sub_le (y 0) (2 ^ j) 0
      simp only [sub_zero] at h4
      rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ j)] at h4
      omega
  have hinside : ∀ y ∈ Rigidity.External.triadicCube 2 m k,
      dist (latticeEuclideanEmbedding y) (latticeEuclideanEmbedding (0 : Vertex 2))
        < 12 * (1 + 2 * a) / a * 3 ^ m := by
    intro y hy
    obtain ⟨-, h0, h1⟩ := hcube y hy
    have h0' : |(y 0 : ℝ)| ≤ 2 ^ j + R := by exact_mod_cast h0
    have h1' : |(y 1 : ℝ)| ≤ R := by exact_mod_cast h1
    have hz0 : latticeEuclideanEmbedding (0 : Vertex 2) = 0 := by
      ext i
      show ((0 : ℤ) : ℝ) = 0
      exact Int.cast_zero
    have hnorm : ‖latticeEuclideanEmbedding y‖ ≤ |(y 0 : ℝ)| + |(y 1 : ℝ)| := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), Fin.sum_univ_two]
      change ‖(y 0 : ℝ)‖ ^ 2 + ‖(y 1 : ℝ)‖ ^ 2 ≤ (|(y 0 : ℝ)| + |(y 1 : ℝ)|) ^ 2
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [mul_nonneg (abs_nonneg (y 0 : ℝ)) (abs_nonneg (y 1 : ℝ))]
    have hbig : 2 * (2 ^ j * (1 + 2 * a)) ≤ 12 * (1 + 2 * a) / a * 3 ^ m := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      nlinarith [mul_le_mul_of_nonneg_left hlow (show (0 : ℝ) ≤ 2 * (1 + 2 * a) by positivity)]
    have hpos : (0 : ℝ) < 2 ^ j * (1 + 2 * a) := by positivity
    rw [hz0, dist_zero_right]
    nlinarith
  have hcount := hω hu m k (show M ω ≤ 3 ^ m by linarith) hinside
  -- the points of the cube are cluster points in `I_j`
  have hfin : {x : uniqueInfiniteComponent hu | InSquare a j x.val}.Finite := by
    have : {y : Vertex 2 | InSquare a j y}.Finite := by
      refine (Fintype.piFinset fun i : Fin 2 =>
        Finset.Icc (squareCentre j i - R) (squareCentre j i + R)).finite_toSet.subset fun y hy => ?_
      refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
      have hy' : max |y 0 - squareCentre j 0| |y 1 - squareCentre j 1| ≤ R := hy
      have hi : |y i - squareCentre j i| ≤ R := by
        fin_cases i
        · exact (le_max_left _ _).trans hy'
        · exact (le_max_right _ _).trans hy'
      have := abs_le.mp hi
      omega
    exact this.preimage (f := Subtype.val) Subtype.val_injective.injOn
  have hle : (clusterCubePoints (uniqueInfiniteComponent hu) 0
      (12 * (1 + 2 * a) / a * 3 ^ m) m k).card
      ≤ {x : uniqueInfiniteComponent hu | InSquare a j x.val}.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun x hx => ?_) hfin
    exact (hcube x.val (Finset.mem_filter.mp hx).2).1
  have hfour : a ^ 2 / 36 * 4 ^ j ≤ (3 : ℝ) ^ (2 * m) := by
    have h1 := pow_le_pow_left₀ (by positivity) hlow 2
    have h2 : ((2 : ℝ) ^ j) ^ 2 = 4 ^ j := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have h3 : ((3 : ℝ) ^ m) ^ 2 = 3 ^ (2 * m) := by rw [← pow_mul, mul_comm]
    rw [mul_pow, mul_pow, h2, h3] at h1
    linarith
  calc theta 2 p / 2 * (a ^ 2 / 36) * 4 ^ j
      = theta 2 p / 2 * (a ^ 2 / 36 * 4 ^ j) := by ring
    _ ≤ theta 2 p / 2 * (3 : ℝ) ^ (2 * m) := mul_le_mul_of_nonneg_left hfour (by positivity)
    _ ≤ _ := hcount
    _ ≤ _ := by exact_mod_cast hle

end RigidityZeroSets
