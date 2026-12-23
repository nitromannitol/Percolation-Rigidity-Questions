import RigidityZeroSets.Pieces
/-
Part of the planar case of Problem 1.7 of Bou-Rabee, Cooperman and Dario: in dimension two the
printed statement is false.

Here: from interpolation on the separated squares and the density of the cluster in them, a
harmonic function whose level sets at `0` and at `1` both have positive density. It takes the
value `0` on the squares of even index and `1` on those of odd index.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Classical

namespace RigidityZeroSets

open LatticeProb.Percolation

private lemma mem_latticeBall_of_coords {N : ℕ} {y : Vertex 2}
    (h : |(y 0 : ℝ)| + |(y 1 : ℝ)| ≤ N) : y ∈ latticeBall N := by
  show ‖latticeEuclideanEmbedding y‖ ≤ (N : ℝ)
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (Nat.cast_nonneg _), Fin.sum_univ_two]
  change ‖(y 0 : ℝ)‖ ^ 2 + ‖(y 1 : ℝ)‖ ^ 2 ≤ (N : ℝ) ^ 2
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [abs_nonneg (y 0 : ℝ), abs_nonneg (y 1 : ℝ),
    mul_nonneg (abs_nonneg (y 0 : ℝ)) (abs_nonneg (y 1 : ℝ)), pow_le_pow_left₀ (by positivity) h 2]

private lemma latticeBall_subset_box (N : ℕ) : latticeBall N ⊆
    ↑(Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(N : ℤ)) N) := by
  intro y hy
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have h : ‖(y i : ℝ)‖ ≤ (N : ℝ) := (PiLp.norm_apply_le (latticeEuclideanEmbedding y) i).trans hy
  rw [Real.norm_eq_abs, abs_le] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

private lemma ncard_latticeBall_le (N : ℕ) : (latticeBall N).ncard ≤ (2 * N + 1) ^ 2 := by
  have h := Set.ncard_le_ncard (latticeBall_subset_box N) (Finset.finite_toSet _)
  have hI : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by
    rw [Int.card_Icc]
    omega
  rwa [Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, hI, Finset.card_univ,
    Fintype.card_fin] at h

private lemma finite_sitesIn {ω : Configuration 2} (C : OpenComponent ω) (A : Set C) (N : ℕ) :
    (sitesIn C A N).Finite := by
  have h : (latticeBall N).Finite := (Finset.finite_toSet _).subset (latticeBall_subset_box N)
  exact (h.preimage (s := latticeBall N) Subtype.val_injective.injOn).subset fun x hx => hx.2

/-- The two level sets of an interpolating function have positive density. -/
theorem counterStep_holds : CounterStep := by
  intro p _ _ hint hdens
  obtain ⟨a, ha, ha32, j₀, -, hae⟩ := hint
  obtain ⟨c, hc, hae'⟩ := hdens a ha
  filter_upwards [hae, hae'] with ω hω hω'
  obtain ⟨hu, J, hJ, hfam⟩ := hω
  obtain ⟨hu', hev⟩ := hω'
  obtain ⟨J', hJ'⟩ := eventually_atTop.mp hev
  set val : ℕ → ℝ := fun j => if Even j then 0 else 1 with hval
  obtain ⟨h, hharm, -, hon, hrat⟩ := hfam val
  have hq : ∀ x, ∃ q : ℚ, h x = q := by
    refine hrat fun j _ => ?_
    by_cases he : Even j
    · exact ⟨0, by simp [hval, he]⟩
    · exact ⟨1, by simp [hval, he]⟩
  -- both level sets have positive density
  have hlevel : ∀ e : Prop, ∀ v : ℝ, (∀ j, (Even j ↔ e) → val j = v) →
      ∀ᶠ N : ℕ in atTop, c / 576 * ((latticeBall N).ncard : ℝ)
        ≤ ((sitesIn (uniqueInfiniteComponent hu) {x | h x = v} N).ncard : ℝ) := by
    intro e v hv
    refine eventually_atTop.mpr ⟨2 ^ (J + J' + 3), fun N hN => ?_⟩
    have hN0 : N ≠ 0 := by
      have := Nat.one_le_two_pow (n := J + J' + 3)
      omega
    set L : ℕ := Nat.log 2 N with hL
    have hLlow : J + J' + 3 ≤ L := Nat.le_log_of_pow_le one_lt_two hN
    have hpow : 2 ^ L ≤ N := Nat.pow_log_le_self 2 hN0
    have hpow' : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self one_lt_two _
    obtain ⟨j, hjL, hjlow, hje⟩ : ∃ j, j + 1 ≤ L ∧ L ≤ j + 2 ∧ (Even j ↔ e) := by
      by_cases h1 : Even (L - 1) ↔ e
      · exact ⟨L - 1, by omega, by omega, h1⟩
      · refine ⟨L - 2, by omega, by omega, ?_⟩
        have h2 : L - 1 = (L - 2) + 1 := by omega
        rw [h2, Nat.even_add_one] at h1
        tauto
    have hsub : {x : uniqueInfiniteComponent hu | InSquare a j x.val}
        ⊆ sitesIn (uniqueInfiniteComponent hu) {x | h x = v} N := by
      intro x hx
      refine ⟨(hon j (by omega) x hx).trans (hv j hje), mem_latticeBall_of_coords ?_⟩
      have hx' : max |x.val 0 - squareCentre j 0| |x.val 1 - squareCentre j 1|
          ≤ squareRadius a j := hx
      simp only [squareCentre, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at hx'
      have hR : ((squareRadius a j : ℤ) : ℝ) ≤ a * 2 ^ j := Int.floor_le _
      have h0 : |(x.val 0 : ℝ) - 2 ^ j| ≤ a * 2 ^ j := by
        refine le_trans ?_ hR
        exact_mod_cast (le_max_left _ _).trans hx'
      have h1 : |(x.val 1 : ℝ)| ≤ a * 2 ^ j := by
        refine le_trans ?_ hR
        exact_mod_cast (le_max_right _ _).trans hx'
      have h0' : |(x.val 0 : ℝ)| ≤ 2 ^ j + a * 2 ^ j := by
        have := abs_sub_le (x.val 0 : ℝ) (2 ^ j) 0
        simp only [sub_zero] at this
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ j)] at this
        linarith
      have h2 : (2 : ℝ) ^ (j + 1) ≤ N := by
        exact_mod_cast (Nat.pow_le_pow_right two_pos hjL).trans hpow
      rw [pow_succ] at h2
      nlinarith [pow_pos (two_pos (α := ℝ)) j]
    have h1 : c * 4 ^ j ≤ ((sitesIn (uniqueInfiniteComponent hu) {x | h x = v} N).ncard : ℝ) :=
      (hJ' j (by omega)).trans (by
        exact_mod_cast Set.ncard_le_ncard hsub (finite_sitesIn _ _ _))
    refine le_trans ?_ h1
    have h8 : (N : ℝ) ≤ 8 * 2 ^ j := by
      have : N ≤ 8 * 2 ^ j := by
        have h3 : 2 ^ (L + 1) ≤ 2 ^ (j + 3) := Nat.pow_le_pow_right two_pos (by omega)
        rw [pow_add 2 j 3] at h3
        omega
      exact_mod_cast this
    have hN1 : (1 : ℝ) ≤ N := by
      have : 1 ≤ N := by omega
      exact_mod_cast this
    have hball : ((latticeBall N).ncard : ℝ) ≤ 9 * (N : ℝ) ^ 2 := by
      have h2 : ((latticeBall N).ncard : ℝ) ≤ (2 * (N : ℝ) + 1) ^ 2 := by
        exact_mod_cast ncard_latticeBall_le N
      nlinarith
    have h4 : (4 : ℝ) ^ j = (2 ^ j) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have hsq : (N : ℝ) ^ 2 ≤ 64 * 4 ^ j := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg N) h8 2
      nlinarith
    calc c / 576 * ((latticeBall N).ncard : ℝ)
        ≤ c / 576 * (9 * (64 * 4 ^ j)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = c * 4 ^ j := by ring
  have h0 := hlevel True 0 fun j hj => by simp [hval, hj.mpr trivial]
  have h1 := hlevel False 1 fun j hj => by simp [hval, show ¬ Even j from fun he => hj.mp he]
  have hne : ∀ v : ℝ, (∀ᶠ N : ℕ in atTop, c / 576 * ((latticeBall N).ncard : ℝ)
      ≤ ((sitesIn (uniqueInfiniteComponent hu) {x | h x = v} N).ncard : ℝ)) → ∃ x, h x = v := by
    intro v hv
    obtain ⟨N, hN⟩ := hv.exists
    have hball : 0 < (latticeBall N).ncard := by
      refine (Set.ncard_pos ((Finset.finite_toSet _).subset (latticeBall_subset_box N))).mpr
        ⟨0, mem_latticeBall_of_coords ?_⟩
      simp
    have hpos : (0 : ℝ) < c / 576 * ((latticeBall N).ncard : ℝ) :=
      mul_pos (by positivity) (by exact_mod_cast hball)
    have h2 : 0 < (sitesIn (uniqueInfiniteComponent hu) {x | h x = v} N).ncard := by
      exact_mod_cast hpos.trans_le hN
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero h2.ne'
    exact ⟨x, hx.1⟩
  obtain ⟨x, hx⟩ := hne 0 h0
  obtain ⟨y, hy⟩ := hne 1 h1
  exact ⟨hu, h, hharm, hq, ⟨x, y, by rw [hx, hy]; exact zero_ne_one⟩,
    ⟨c / 576, by positivity, h0⟩, ⟨c / 576, by positivity, h1⟩⟩

end RigidityZeroSets
