import RigidityAllD.StatementsA

/-!
# Many cluster points in every ball of radius `a R`

Take `b = 3^m` with `b` of order `R^{1/2}`. The cubes of side `b` which lie in the box of half side
`a R / d` around `z` are disjoint, there are at least `(a R / (d b))^d` of them, and by
`DensityBound` each has at least `θ b^d / 2` points of the component.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Topology Classical

namespace RigidityAllD

/-- A point all of whose coordinates are within `ρ` of those of `z` is within `d ρ` of `z`. -/
private lemma norm_sub_le_of_coord {d : ℕ} (hd : 1 ≤ d) (y : Vertex d) (z : Rd d) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (h : ∀ i, |(y i : ℝ) - z i| ≤ ρ) :
    ‖latticeEuclideanEmbedding y - z‖ ≤ d * ρ := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  have h1 : ∀ i : Fin d, ‖(latticeEuclideanEmbedding y - z) i‖ ^ 2 ≤ ρ ^ 2 := by
    intro i
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    exact h i
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  nlinarith

/-- The density bound gives at least a constant times `R^d` points of the component in every ball of
radius `a R` with centre in `B_{2R}`. -/
theorem ballCount : BallCount := by
  intro d hd a θ ha ha1 hθ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨θ / 2 * (a / d) ^ d, ⌈(6 * (d : ℝ) / a) ^ 2⌉₊ + 1, by positivity, ?_⟩
  intro ω K R _ hR hdens z hz
  have hR1 : 1 ≤ R := le_trans (Nat.le_add_left 1 _) hR
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hRbig : (6 * (d : ℝ) / a) ^ 2 ≤ R := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast le_trans (Nat.le_succ _) hR
  have hsq : 6 * (d : ℝ) / a ≤ Real.sqrt R :=
    (Real.le_sqrt (by positivity) (by positivity)).2 hRbig
  have hsq1 : 1 ≤ Real.sqrt R := by
    rw [Real.le_sqrt zero_le_one (by positivity)]; simpa using hRr
  -- the side of the cubes
  have hex : ∃ m : ℕ, Real.sqrt R ≤ (3 : ℝ) ^ m := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (Real.sqrt R) (by norm_num : (1 : ℝ) < 3)
    exact ⟨m, hm.le⟩
  set m := Nat.find hex with hmdef
  have hm1 : Real.sqrt R ≤ (3 : ℝ) ^ m := Nat.find_spec hex
  have hm2 : (3 : ℝ) ^ m < 3 * Real.sqrt R := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, pow_zero]; linarith
    · have h1 : ¬ Real.sqrt R ≤ (3 : ℝ) ^ (m - 1) := Nat.find_min hex (by omega)
      have h2 : (3 : ℝ) ^ m = 3 ^ (m - 1) * 3 := by
        rw [← pow_succ]; congr 1; omega
      rw [h2]; linarith [not_le.1 h1]
  set b : ℝ := (3 : ℝ) ^ m with hbdef
  have hb0 : 0 < b := by positivity
  set ρ : ℝ := a * R / d with hρdef
  have hρ0 : 0 < ρ := by
    have : (0 : ℝ) < R := lt_of_lt_of_le one_pos hRr
    positivity
  have hρb : 2 * b ≤ ρ := by
    have h1 : 6 * Real.sqrt R ≤ ρ := by
      rw [hρdef, le_div_iff₀ hd0]
      have h2 : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt (by positivity)
      have h3 : 6 * (d : ℝ) ≤ a * Real.sqrt R := by
        rw [div_le_iff₀ ha] at hsq; linarith
      nlinarith [Real.sqrt_nonneg (R : ℝ)]
    linarith
  have hdρ : (d : ℝ) * ρ = a * R := by rw [hρdef]; field_simp
  -- the cubes
  set I : Fin d → Finset ℤ := fun i =>
    Finset.Icc ⌈(z i - ρ + b / 2) / b⌉ ⌊(z i + ρ - b / 2) / b⌋ with hIdef
  have hIcard : ∀ i, ρ / b ≤ ((I i).card : ℝ) := by
    intro i
    set A : ℝ := (z i - ρ + b / 2) / b with hA
    set B : ℝ := (z i + ρ - b / 2) / b with hB
    have hBA : B - A = 2 * (ρ / b) - 1 := by rw [hA, hB]; field_simp; ring
    have h2 : 2 ≤ ρ / b := (le_div_iff₀ hb0).2 hρb
    have h3 : B - 1 < (⌊B⌋ : ℝ) := Int.sub_one_lt_floor B
    have h4 : (⌈A⌉ : ℝ) < A + 1 := Int.ceil_lt_add_one A
    have h5 : ((⌊B⌋ + 1 - ⌈A⌉ : ℤ) : ℝ) ≤ ((I i).card : ℝ) := by
      have h6 : (⌊B⌋ + 1 - ⌈A⌉ : ℤ) ≤ ((I i).card : ℤ) := by
        simp only [hIdef, ← hA, ← hB, Int.card_Icc]; omega
      exact_mod_cast h6
    push_cast at h5
    linarith
  have hIz : ∀ k ∈ Fintype.piFinset I, ∀ i, |b * (k i : ℝ) - z i| ≤ ρ - b / 2 := by
    intro k hk i
    have h1 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hk i)
    have h2 : (z i - ρ + b / 2) / b ≤ (k i : ℝ) := Int.ceil_le.1 h1.1
    have h3 : (k i : ℝ) ≤ (z i + ρ - b / 2) / b := Int.le_floor.1 h1.2
    rw [div_le_iff₀ hb0] at h2
    rw [le_div_iff₀ hb0] at h3
    rw [abs_le]; constructor <;> linarith
  have hin : ∀ k ∈ Fintype.piFinset I, ∀ y ∈ triadicCube d m k,
      ‖latticeEuclideanEmbedding y - z‖ ≤ a * R := by
    intro k hk y hy
    rw [← hdρ]
    refine norm_sub_le_of_coord (by omega) y z hρ0.le fun i => ?_
    have h1 : |(y i : ℝ) - b * (k i : ℝ)| < b / 2 := hy i
    have h2 := hIz k hk i
    have h3 := abs_sub_le (y i : ℝ) (b * (k i : ℝ)) (z i)
    linarith
  -- the target set is finite
  set S : Set (Vertex d) := K.supp ∩ {y : Vertex d | ‖latticeEuclideanEmbedding y - z‖ ≤ a * R}
    with hSdef
  have haR : a * R ≤ R := by
    have := mul_le_mul_of_nonneg_right ha1 (show (0 : ℝ) ≤ R by positivity)
    linarith
  have hSfin : S.Finite := by
    refine Set.Finite.subset (Fintype.piFinset (fun _ : Fin d =>
      Finset.Icc (-(3 * R : ℤ)) (3 * R))).finite_toSet fun y hy => ?_
    refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => ?_)
    have h1 : ‖latticeEuclideanEmbedding y‖ ≤ 3 * R := by
      have h2 := norm_le_norm_sub_add (latticeEuclideanEmbedding y) z
      have h3 : ‖latticeEuclideanEmbedding y - z‖ ≤ a * R := hy.2
      linarith
    have h4 : |(y i : ℝ)| ≤ 3 * R := by
      have h5 := (PiLp.norm_apply_le (latticeEuclideanEmbedding y) i).trans h1
      rw [Real.norm_eq_abs] at h5
      exact h5
    have h6 := abs_le.1 h4
    exact Finset.mem_Icc.2 ⟨by exact_mod_cast h6.1, by exact_mod_cast h6.2⟩
  have hsub : ∀ k ∈ Fintype.piFinset I, K.supp ∩ triadicCube d m k ⊆ S := fun k hk y hy =>
    ⟨hy.1, hin k hk y hy.2⟩
  set F : Vertex d → Finset (Vertex d) := fun k =>
    hSfin.toFinset.filter (fun y => y ∈ triadicCube d m k) with hFdef
  have hF : ∀ k ∈ Fintype.piFinset I,
      θ * (3 : ℝ) ^ (d * m) / 2 ≤ ((F k).card : ℝ) := by
    intro k hk
    have hcentre : (fun i => (3 : ℤ) ^ m * k i) ∈ triadicCube d m k := by
      intro i
      have h1 : (((3 : ℤ) ^ m * k i : ℤ) : ℝ) - 3 ^ m * (k i : ℝ) = 0 := by push_cast; ring
      rw [h1, abs_zero]
      positivity
    have hfar : ‖latticeEuclideanEmbedding (fun i => (3 : ℤ) ^ m * k i)‖ ≤ 100 * R := by
      have h1 := hin k hk _ hcentre
      have h2 := norm_le_norm_sub_add
        (latticeEuclideanEmbedding (fun i => (3 : ℤ) ^ m * k i)) z
      linarith
    have h3 := hdens m hm1 hm2 k ⟨_, hcentre, hfar⟩
    have h4 : (K.supp ∩ triadicCube d m k).ncard = (F k).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext y
      simp only [hFdef, Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun hy => ⟨hsub k hk hy, hy.2⟩, fun hy => ⟨hy.1.1, hy.2⟩⟩
    rwa [h4] at h3
  have hdisj : (↑(Fintype.piFinset I) : Set (Vertex d)).PairwiseDisjoint F := by
    intro k _ k' _ hne
    refine Finset.disjoint_left.2 fun y hy hy' => hne ?_
    funext i
    have h1 : |(y i : ℝ) - b * (k i : ℝ)| < b / 2 := (Finset.mem_filter.1 hy).2 i
    have h2 : |(y i : ℝ) - b * (k' i : ℝ)| < b / 2 := (Finset.mem_filter.1 hy').2 i
    have h3 : |b * ((k i : ℝ) - (k' i : ℝ))| < b * 1 := by
      have h4 := abs_sub_le (b * (k i : ℝ)) (y i : ℝ) (b * (k' i : ℝ))
      rw [abs_sub_comm (b * (k i : ℝ)) (y i : ℝ)] at h4
      rw [mul_sub]
      linarith
    rw [abs_mul, abs_of_pos hb0] at h3
    have h5 : |(k i : ℝ) - (k' i : ℝ)| < 1 := lt_of_mul_lt_mul_left h3 hb0.le
    have h6 : |k i - k' i| < 1 := by exact_mod_cast h5
    have h7 := Int.abs_lt_one_iff.1 h6
    omega
  have hcount : ∑ k ∈ Fintype.piFinset I, (F k).card ≤ S.ncard := by
    rw [← Finset.card_biUnion hdisj, Set.ncard_eq_toFinset_card S hSfin]
    exact Finset.card_le_card (Finset.biUnion_subset.2 fun k _ => Finset.filter_subset _ _)
  have hN : (ρ / b) ^ d ≤ ((Fintype.piFinset I).card : ℝ) := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    refine le_trans (le_of_eq ?_) (Finset.prod_le_prod₀ (fun i _ => by positivity)
      (fun i _ => hIcard i))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have htot : ((Fintype.piFinset I).card : ℝ) * (θ * (3 : ℝ) ^ (d * m) / 2) ≤ (S.ncard : ℝ) := by
    have h1 := Finset.sum_le_sum hF
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    refine h1.trans ?_
    exact_mod_cast hcount
  refine le_trans ?_ htot
  have h1 : (3 : ℝ) ^ (d * m) = b ^ d := by rw [hbdef, ← pow_mul, mul_comm]
  have h2 : θ / 2 * (a / d) ^ d * (R : ℝ) ^ d = (ρ / b) ^ d * (θ * (3 : ℝ) ^ (d * m) / 2) := by
    have h3 : (a / d) ^ d * (R : ℝ) ^ d = (ρ / b) ^ d * b ^ d := by
      rw [← mul_pow, ← mul_pow, div_mul_cancel₀ _ hb0.ne', hρdef]
      congr 1
      ring
    rw [h1, mul_assoc, h3]
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right hN (by positivity)

end RigidityAllD

#print axioms RigidityAllD.ballCount
