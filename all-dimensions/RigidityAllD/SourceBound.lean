import RigidityAllD.StatementsA

/-!
# The source `Δχ`

`Δχ` vanishes away from the sphere of radius `L`, where the weight is at least
`exp(b_1 L^{1/8})`. There are at most `(5L)^d` such vertices and `|Δχ| ≤ 2d`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Topology Classical

namespace RigidityAllD

variable {d : ℕ} {ω : Configuration d} {K : OpenComponent ω}

/-- The vertices of a component in a ball, as a finite set of bounded size. -/
private lemma ball_card (K : OpenComponent ω) (N : ℕ) :
    ∃ S : Finset K, (∀ x : K, ‖pos x‖ ≤ (N : ℝ) → x ∈ S) ∧ S.card ≤ (2 * N + 1) ^ d := by
  set box : Finset (Vertex d) := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(N : ℤ)) N)
    with hbox
  refine ⟨box.preimage (fun x : K => x.val) (Set.injOn_of_injective Subtype.val_injective),
    fun x hx => ?_, ?_⟩
  · refine Finset.mem_preimage.2 (Fintype.mem_piFinset.2 fun i => ?_)
    have h1 : |(x.val i : ℝ)| ≤ N := by
      have h2 := (PiLp.norm_apply_le (pos x) i).trans hx
      rw [Real.norm_eq_abs] at h2
      exact h2
    have h3 := abs_le.1 h1
    exact Finset.mem_Icc.2 ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩
  · have h1 : (box.preimage (fun x : K => x.val)
        (Set.injOn_of_injective Subtype.val_injective)).card ≤ box.card :=
      Finset.card_le_card_of_injOn (fun x : K => x.val)
        (fun x hx => Finset.mem_preimage.1 hx) (Set.injOn_of_injective Subtype.val_injective)
    refine h1.trans (le_of_eq ?_)
    have h2 : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by
      rw [Int.card_Icc]; omega
    simp only [hbox, Fintype.card_piFinset, h2, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]

/-- Neighbours in the component are at distance one. -/
private lemma adj_dist {x y : K} (h : (componentGraph K).Adj x y) : ‖pos y - pos x‖ = 1 := by
  have h' : (openGraph ω).Adj x.val y.val := h
  obtain ⟨⟨i, hi⟩, -⟩ := h'
  have key : ∀ a b : Vertex d, b = a + unit i →
      latticeEuclideanEmbedding b - latticeEuclideanEmbedding a
        = EuclideanSpace.single i (1 : ℝ) := by
    intro a b hab
    ext j
    change ((b j : ℝ)) - (a j : ℝ) = (EuclideanSpace.single i (1 : ℝ)) j
    rw [hab, PiLp.single_apply]
    simp only [unit, Pi.add_apply, Int.cast_add]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  unfold pos
  rcases hi with hi | hi
  · rw [key _ _ hi, PiLp.norm_single, norm_one]
  · rw [norm_sub_rev, key _ _ hi, PiLp.norm_single, norm_one]

private lemma degree_le (x : K) : ((componentGraph K).neighborFinset x).card ≤ 2 * d := by
  set S : Finset (Vertex d) :=
    Finset.univ.biUnion (fun i : Fin d => ({x.val + unit i, x.val - unit i} : Finset (Vertex d)))
    with hS
  have h1 : ((componentGraph K).neighborFinset x).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (fun y : K => y.val) (fun y hy => ?_)
      (Set.injOn_of_injective Subtype.val_injective)
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy
    have h' : (openGraph ω).Adj x.val y.val := hy
    obtain ⟨⟨i, hi⟩, -⟩ := h'
    refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩)
    rcases hi with hi | hi
    · exact Finset.mem_insert.2 (Or.inl hi)
    · refine Finset.mem_insert_of_mem (Finset.mem_singleton.2 ?_)
      change y.val = x.val - unit i
      rw [hi, add_sub_cancel_right]
  refine h1.trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum (fun _ _ => Finset.card_le_two)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- The source `Δχ` has a small weighted norm. -/
theorem sourceBound : SourceBound := by
  intro d hd P hgeo
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨5 ^ d * (18 * d), 4, by positivity, ?_⟩
  intro ω K L hL hL4
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast le_trans (by norm_num) hL4
  -- where `χ` changes
  have hchange : ∀ x : K, componentLaplacian K (ballIndicator K L) x ≠ 0 →
      (L : ℝ) - 1 ≤ ‖pos x‖ ∧ ‖pos x‖ ≤ (L : ℝ) + 1 := by
    intro x hx
    obtain ⟨y, hy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    rw [SimpleGraph.mem_neighborFinset] at hy
    have h1 := adj_dist hy
    have h2 := abs_norm_sub_norm_le (pos y) (pos x)
    rw [h1, abs_le] at h2
    unfold ballIndicator at hne
    by_cases hyL : ‖pos y‖ ≤ (L : ℝ)
    · by_cases hxL : ‖pos x‖ ≤ (L : ℝ)
      · simp [hyL, hxL] at hne
      · rw [not_le] at hxL; constructor <;> linarith [h2.1, h2.2]
    · by_cases hxL : ‖pos x‖ ≤ (L : ℝ)
      · rw [not_le] at hyL; constructor <;> linarith [h2.1, h2.2]
      · simp [hyL, hxL] at hne
  obtain ⟨S, hS, hScard⟩ := ball_card K (L + 1)
  have hsupp : ∀ x : K, componentLaplacian K (ballIndicator K L) x ≠ 0 → x ∈ S := by
    intro x hx
    refine hS x ?_
    push_cast
    exact (hchange x hx).2
  refine ⟨?_, ?_, ?_⟩
  · refine S.finite_toSet.subset fun x hx => Finset.mem_coe.2 (hS x ?_)
    have h1 : ‖pos x‖ ≤ (L : ℝ) := by
      by_contra h
      exact hx (by simp [ballIndicator, h])
    push_cast
    linarith
  · exact S.finite_toSet.subset fun x hx => Finset.mem_coe.2 (hsupp x hx)
  · set E : ℝ := Real.exp (-(bHigh * (L : ℝ) ^ (1 / 8 : ℝ))) with hE
    set B : ℝ := 9 * (L : ℝ) ^ 2 * (2 * d) * E with hB
    have hB0 : 0 ≤ B := by positivity
    set g : K → ℝ := fun x => radius L (pos x) ^ (2 - 3 / 16 : ℝ) *
      componentLaplacian K (ballIndicator K L) x / Real.exp (Phi P L (pos x)) with hg
    have hg0 : ∀ x : K, componentLaplacian K (ballIndicator K L) x = 0 → g x = 0 := by
      intro x hx
      simp [hg, hx]
    have hgB : ∀ x : K, g x ^ 2 ≤ B ^ 2 := by
      intro x
      by_cases hx : componentLaplacian K (ballIndicator K L) x = 0
      · rw [hg0 x hx]; simpa using sq_nonneg B
      obtain ⟨h1, h2⟩ := hchange x hx
      have hr1 : 1 ≤ radius L (pos x) := by
        unfold radius
        rw [Real.one_le_sqrt]
        nlinarith [sq_nonneg ‖pos x‖]
      have hr3 : radius L (pos x) ≤ 3 * L := by
        unfold radius
        rw [Real.sqrt_le_left (by positivity)]
        have h3 : ‖pos x‖ ≤ 2 * L := by linarith
        have h4 := pow_le_pow_left₀ (norm_nonneg (pos x)) h3 2
        nlinarith
      have hrpow : radius L (pos x) ^ (2 - 3 / 16 : ℝ) ≤ 9 * (L : ℝ) ^ 2 := by
        refine (Real.rpow_le_rpow_of_exponent_le hr1
          (show (2 - 3 / 16 : ℝ) ≤ 2 by norm_num)).trans ?_
        rw [Real.rpow_two]
        have := pow_le_pow_left₀ (le_trans zero_le_one hr1) hr3 2
        nlinarith
      have hΔ : |componentLaplacian K (ballIndicator K L) x| ≤ 2 * d := by
        unfold componentLaplacian
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have h3 : ∀ y ∈ (componentGraph K).neighborFinset x,
            |ballIndicator K L y - ballIndicator K L x| ≤ 1 := by
          intro y _
          unfold ballIndicator
          split_ifs <;> norm_num
        refine (Finset.sum_le_sum h3).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast degree_le x
      have hPhi : bHigh * (L : ℝ) ^ (1 / 8 : ℝ) ≤ Phi P L (pos x) :=
        (hgeo L hL hL4).2.1 (pos x) h1 h2
      have habs : |g x| ≤ B := by
        have h3 : |g x| = radius L (pos x) ^ (2 - 3 / 16 : ℝ) *
            |componentLaplacian K (ballIndicator K L) x| * Real.exp (-(Phi P L (pos x))) := by
          simp only [hg]
          rw [abs_div, abs_mul, Real.abs_exp, abs_of_nonneg
            (Real.rpow_nonneg (le_trans zero_le_one hr1) _), Real.exp_neg, div_eq_mul_inv]
        rw [h3, hB]
        refine mul_le_mul (mul_le_mul hrpow hΔ (abs_nonneg _) (by positivity))
          (Real.exp_le_exp.2 (neg_le_neg hPhi)) (Real.exp_nonneg _) (by positivity)
      have := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs] at this
    have htsum : ∑' x : K, g x ^ 2 = ∑ x ∈ S, g x ^ 2 := by
      refine tsum_eq_sum fun x hx => ?_
      rw [hg0 x (by_contra fun h => hx (hsupp x h))]
      ring
    have hcard : (S.card : ℝ) ≤ ((5 : ℝ) ^ d * (L : ℝ) ^ d) ^ 2 := by
      have h1 : S.card ≤ (5 * L) ^ d :=
        hScard.trans (Nat.pow_le_pow_left (by omega) d)
      have h2 : (S.card : ℝ) ≤ (5 : ℝ) ^ d * (L : ℝ) ^ d := by
        rw [← mul_pow]; exact_mod_cast h1
      have h3 : (1 : ℝ) ≤ (5 : ℝ) ^ d * (L : ℝ) ^ d :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hL1)
      nlinarith
    have hsum : ∑' x : K, g x ^ 2 ≤ ((5 : ℝ) ^ d * (L : ℝ) ^ d * B) ^ 2 := by
      rw [htsum]
      refine (Finset.sum_le_sum fun x _ => hgB x).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_pow _ B]
      exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    have h4 : Real.sqrt (∑' x : K, g x ^ 2) ≤ (5 : ℝ) ^ d * (L : ℝ) ^ d * B :=
      (Real.sqrt_le_left (by positivity)).2 hsum
    refine h4.trans (le_of_eq ?_)
    rw [hB, pow_add]
    ring

end RigidityAllD

#print axioms RigidityAllD.sourceBound
