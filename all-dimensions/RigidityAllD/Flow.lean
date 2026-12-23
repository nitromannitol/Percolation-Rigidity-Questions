/- The heat flow of the cut-off function, weighted. -/
import RigidityAllD.WeightTools
import RigidityAllD.SemigroupPiece

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped BigOperators Topology Classical NNReal

namespace RigidityAllD

variable {d : ℕ} {ω : Configuration d} {K : OpenComponent ω}

/-- A kernel sum against a function of finite support. -/
lemma heatOp_add {f g : K → ℝ} (hf : (Function.support f).Finite)
    (hg : (Function.support g).Finite) (t : ℝ) (x : K) :
    heatOp K t (fun y => f y + g y) x = heatOp K t f x + heatOp K t g x := by
  have hs : ∀ h : K → ℝ, (Function.support h).Finite →
      Summable fun y : K => openHeatD ω t x.val y.val * h y := by
    intro h hh
    refine summable_of_hasFiniteSupport (hh.subset ?_)
    exact Function.support_mul_subset_right _ _
  unfold heatOp
  rw [← (hs f hf).tsum_add (hs g hg)]
  exact tsum_congr fun y => mul_add _ _ _

/-- The weighted heat flow of the Laplacian of the cut-off function is bounded by the weighted
Laplacian and an exponentially small multiple of the function. -/
theorem flow_of (_hsemi : SemigroupPiece) (hdav : DaviesPiece) : Flow := by
  intro d hd Cw hCw
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set c1 : ℝ := 1 / (256 * d) with hc1
  have hc1pos : 0 < c1 := by positivity
  have hc1le : c1 ≤ 1 := by
    rw [hc1, div_le_one (by positivity)]
    linarith
  set c : ℝ := c1 / 128 with hc
  have hcpos : 0 < c := by positivity
  set T : ℝ := max (max 1 Cw) (2 * Cw / (c1 / 64 - c)) with hT
  have hgap : c1 / 64 - c = c1 / 128 := by rw [hc]; ring
  have hT1 : (1 : ℝ) ≤ T := le_trans (le_max_left _ _) (le_max_left _ _)
  set C : ℝ := max (Real.exp (4 * d * Cw ^ 2)) (4 * d) with hC
  have hCpos : 0 < C := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  refine ⟨C, c, max 32 ⌈T ^ 8⌉₊, hCpos, hcpos, ?_⟩
  intro Φ L R _ hR hw ω K v t ht0 ht2
  -- the scales
  have hR32 : (32 : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hR
  have hRT : T ^ 8 ≤ (R : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hR)
  have htauT : T ≤ tau R := le_tau (le_trans zero_le_one hT1) hRT
  set τ : ℝ := tau R with hτ
  set s : ℝ := scale R with hs
  have hτ1 : 1 ≤ τ := hT1.trans htauT
  have hτpos : 0 < τ := lt_of_lt_of_le one_pos hτ1
  have hsτ : s * τ = R := scale_mul_tau hτpos
  have hτ8 : τ ^ 8 = R := tau_pow_eight R
  have hsτ7 : s = τ ^ 7 := by
    have : s * τ = τ ^ 7 * τ := by rw [hsτ, ← hτ8]; ring
    exact mul_right_cancel₀ hτpos.ne' this
  have hspos : 0 < s := hsτ7 ▸ pow_pos hτpos 7
  have hCwτ : Cw ≤ τ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) htauT
  have hCws : Cw ≤ s := by
    rw [hsτ7]
    exact hCwτ.trans (le_self_pow₀ hτ1 (by norm_num))
  have hbig : 2 * Cw ≤ (c1 / 64 - c) * τ := by
    have h1 : 2 * Cw / (c1 / 64 - c) ≤ τ := le_trans (le_max_right _ _) htauT
    have h2 : 0 < c1 / 64 - c := by rw [hgap]; positivity
    rw [div_le_iff₀ h2] at h1
    linarith
  -- the sites
  set T3 := annulusSites K L R 3 with hT3
  set T4 := annulusSites K L R 4 with hT4
  have h34 : ∀ x : K, pos x ∈ annulus d L R 3 → pos x ∈ annulus d L R 4 := by
    intro x hx
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    constructor
    · exact le_trans (by norm_num; linarith) hx.1
    · exact le_trans hx.2 (by norm_num; linarith)
  set vR : K → ℝ := cut (annulus d L R 4) v with hvR
  set DvR : K → ℝ := componentLaplacian K vR with hDvR
  set E : Set K := {x | ∀ z : Rd d, ‖z - pos x‖ ≤ 1 → z ∈ annulus d L R 4} with hE
  set f1 : K → ℝ := fun x => if x ∈ E then DvR x else 0 with hf1
  set f2 : K → ℝ := fun x => if x ∈ E then 0 else DvR x with hf2
  have hDsplit : DvR = fun x => f1 x + f2 x := by
    funext x
    simp only [hf1, hf2]
    split_ifs <;> simp
  -- finiteness of the supports
  have hvRsupp : ∀ x, x ∉ T4 → vR x = 0 := by
    intro x hx
    exact Set.indicator_of_notMem (s := {x : K | pos x ∈ annulus d L R 4})
      (fun h => hx (mem_annulusSites.2 h)) _
  have hDfin : (Function.support DvR).Finite := by
    refine Set.Finite.subset (T4 ∪ T4.biUnion fun x =>
      (componentGraph K).neighborFinset x).finite_toSet fun x hx => ?_
    rw [Finset.coe_union, Set.mem_union]
    by_contra h
    push Not at h
    refine hx ?_
    simp only [hDvR, componentLaplacian]
    refine Finset.sum_eq_zero fun y hy => ?_
    have h1 : vR x = 0 := hvRsupp x h.1
    have h2 : vR y = 0 := by
      refine hvRsupp y fun hy4 => h.2 ?_
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨y, hy4, ?_⟩
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      exact hy.symm
    rw [h1, h2, sub_zero]
  have hf1fin : (Function.support f1).Finite := by
    refine hDfin.subset fun x hx => ?_
    simp only [Function.mem_support, hf1] at hx ⊢
    split_ifs at hx with h
    · exact hx
    · exact absurd rfl hx
  have hf2fin : (Function.support f2).Finite := by
    refine hDfin.subset fun x hx => ?_
    simp only [Function.mem_support, hf2] at hx ⊢
    split_ifs at hx with h
    · exact absurd rfl hx
    · exact hx
  -- on `E` the two Laplacians agree
  have hEsub : ∀ x ∈ E, pos x ∈ annulus d L R 4 := fun x hx => hx _ (by simp)
  have hDE : ∀ x ∈ E, DvR x = componentLaplacian K v x := by
    intro x hx
    simp only [hDvR, componentLaplacian]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [SimpleGraph.mem_neighborFinset] at hy
    have h1 : vR x = v x :=
      Set.indicator_of_mem (s := {x : K | pos x ∈ annulus d L R 4}) (hEsub x hx) _
    have h2 : vR y = v y := by
      refine Set.indicator_of_mem (s := {x : K | pos x ∈ annulus d L R 4}) (hx _ ?_) _
      rw [norm_sub_rev]
      exact norm_pos_sub_le_of_adj hy
    rw [h1, h2]
  -- the first weight: a bounded Lipschitz extension of `Φ`
  have hlipon : LipschitzOnWith (Real.toNNReal (Cw / s)) Φ (annulus d L R 4) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    have := hw.lip x hx y hy
    rw [← hs] at this
    refine this.trans (le_of_eq ?_)
    ring
  obtain ⟨g, hg, hgeq⟩ := hlipon.extend_real
  set q : K → ℝ := fun x => max (-(Cw * τ)) (min (Cw * τ) (g (pos x))) with hq
  have hqbd : ∀ x, |q x| ≤ Cw * τ := by
    intro x
    have h0 : 0 ≤ Cw * τ := by positivity
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hqlip : ∀ x y : K, (componentGraph K).Adj x y → |q x - q y| ≤ Cw / s := by
    intro x y hxy
    have h1 : |g (pos x) - g (pos y)| ≤ Cw / s := by
      have := hg.dist_le_mul (pos x) (pos y)
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at this
      refine this.trans ?_
      exact mul_le_of_le_one_right (by positivity) (norm_pos_sub_le_of_adj hxy)
    simp only [hq]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [sub_self, abs_zero]
      positivity
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ h1)
    rw [sub_self, abs_zero]
    positivity
  have hqΦ : ∀ x : K, pos x ∈ annulus d L R 4 → q x = Φ (pos x) := by
    intro x hx
    have h1 := hw.bound _ hx
    rw [← hτ, abs_le] at h1
    simp only [hq, ← hgeq hx]
    rw [min_eq_right h1.2, max_eq_right h1.1]
  have hlam1 : Cw / s ≤ 1 := (div_le_one hspos).2 hCws
  -- the second weight: the distance to the annulus `A_3`, measured by the radius
  set lam' : ℝ := c1 * R / s ^ 2 with hlam'
  have hlam'0 : 0 ≤ lam' := by positivity
  have hlam'1 : lam' ≤ 1 := by
    have h1 : (R : ℝ) ≤ s ^ 2 := by
      rw [← hτ8, hsτ7, ← pow_mul]
      exact pow_le_pow_right₀ hτ1 (by norm_num)
    rw [hlam', div_le_one (by positivity)]
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hc1le).trans h1
  set h : ℝ → ℝ := fun r => min (max 0 (max ((R : ℝ) / 8 - r) (r - 16 * R))) (R / 32) with hh
  have hhlip : ∀ a b : ℝ, |h a - h b| ≤ |a - b| := by
    intro a b
    simp only [hh]
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by simp))
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [sub_sub_sub_cancel_left, abs_sub_comm]
    · rw [sub_sub_sub_cancel_right]
  have hh0 : ∀ r, 0 ≤ h r := fun r =>
    le_min (le_max_left _ _) (by positivity)
  set q' : K → ℝ := fun x => -(lam' * h (radius L (pos x))) with hq'
  have hq'bd : ∀ x, |q' x| ≤ lam' * (R / 32) := by
    intro x
    simp only [hq', abs_neg]
    rw [abs_of_nonneg (mul_nonneg hlam'0 (hh0 _))]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hlam'0
  have hq'lip : ∀ x y : K, (componentGraph K).Adj x y → |q' x - q' y| ≤ lam' := by
    intro x y hxy
    simp only [hq']
    rw [neg_sub_neg, ← mul_sub, abs_mul, abs_of_nonneg hlam'0]
    refine mul_le_of_le_one_right hlam'0 ?_
    refine (hhlip _ _).trans ?_
    refine (abs_radius_sub_le L _ _).trans ?_
    rw [norm_sub_rev]
    exact norm_pos_sub_le_of_adj hxy
  have hq'3 : ∀ x : K, pos x ∈ annulus d L R 3 → q' x = 0 := by
    intro x hx
    have h1 : (R : ℝ) / 8 ≤ radius L (pos x) := by
      have := hx.1
      norm_num at this
      exact this
    have h2 : radius L (pos x) ≤ 16 * R := by
      have := hx.2
      norm_num at this
      exact this
    have h3 : h (radius L (pos x)) = 0 := by
      simp only [hh]
      rw [max_eq_left (max_le (by linarith) (by linarith))]
      exact min_eq_left (by positivity)
    simp only [hq', h3, mul_zero, neg_zero]
  have hq'far : ∀ x : K, x ∉ E → q' x = -(lam' * (R / 32)) := by
    intro x hx
    simp only [hE, Set.mem_ofPred_eq, not_forall] at hx
    obtain ⟨z, hz1, hz4⟩ := hx
    have h1 := (abs_radius_sub_le L z (pos x)).trans hz1
    rw [abs_le] at h1
    have h2 : radius L z < R / 16 ∨ 32 * (R : ℝ) < radius L z := by
      by_contra hcon
      push Not at hcon
      refine hz4 ⟨?_, ?_⟩
      · norm_num
        exact hcon.1
      · norm_num
        exact hcon.2
    have h3 : h (radius L (pos x)) = R / 32 := by
      simp only [hh]
      refine min_eq_right (le_trans ?_ (le_max_right _ _))
      rcases h2 with h2 | h2
      · exact le_trans (by linarith [h1.1]) (le_max_left _ _)
      · exact le_trans (by linarith [h1.2]) (le_max_right _ _)
    simp only [hq', h3]
  -- the two norms on the right
  set F0 : ℝ := normK (annulus d L R 4)
    (fun x : K => Real.exp (Φ (pos x)) * componentLaplacian K v x) with hF0
  set V : ℝ := normK (annulus d L R 4) (fun x : K => Real.exp (Φ (pos x)) * v x) with hV
  have hF00 : 0 ≤ F0 := normK_nonneg _ _
  have hV0 : 0 ≤ V := normK_nonneg _ _
  -- the part of the source well inside `A_4`
  have hpart1 : Real.sqrt (∑ x ∈ T3, (Real.exp (Φ (pos x)) * heatOp K t f1 x) ^ 2) ≤
      Real.exp (4 * d * Cw ^ 2) * F0 := by
    set F : K → ℝ := fun y => Real.exp (q y) * f1 y with hF
    have hFfin : (Function.support F).Finite :=
      hf1fin.subset (Function.support_mul_subset_right _ _)
    have hback : (fun y => Real.exp (-q y) * F y) = f1 := by
      funext y
      simp only [hF, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    obtain ⟨hsum, hle⟩ := hdav d hd ω K q (Cw / s) (Cw * τ) (by positivity) hlam1 hqbd hqlip
      F hFfin t ht0
    rw [hback] at hsum hle
    have h1 : ∑ x ∈ T3, (Real.exp (Φ (pos x)) * heatOp K t f1 x) ^ 2 ≤
        ∑' x : K, (Real.exp (q x) * heatOp K t f1 x) ^ 2 := by
      refine le_trans (le_of_eq ?_) (hsum.sum_le_tsum T3 fun _ _ => sq_nonneg _)
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hqΦ x (h34 x (mem_annulusSites.1 hx))]
    have h2 : ∑' x : K, F x ^ 2 ≤
        ∑ x ∈ T4, (Real.exp (Φ (pos x)) * componentLaplacian K v x) ^ 2 := by
      have hz : ∀ x, x ∉ T4 → F x ^ 2 = 0 := by
        intro x hx
        have : x ∉ E := fun hxE => hx (mem_annulusSites.2 (hEsub x hxE))
        simp [hF, hf1, this]
      rw [tsum_eq_sum (s := T4) hz]
      refine Finset.sum_le_sum fun x hx => ?_
      by_cases hxE : x ∈ E
      · have e : F x = Real.exp (Φ (pos x)) * componentLaplacian K v x := by
          simp only [hF, hf1, ite_eq_left hxE]
          rw [hDE x hxE, hqΦ x (hEsub x hxE)]
        rw [e]
      · have e : F x = 0 := by simp [hF, hf1, hxE]
        rw [e, zero_pow two_ne_zero]
        exact sq_nonneg _
    have h3 : 4 * d * (Cw / s) ^ 2 * t ≤ 8 * d * Cw ^ 2 := by
      have : (Cw / s) ^ 2 * t ≤ 2 * Cw ^ 2 := by
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left ht2 (sq_nonneg Cw)
        linarith
      have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 4 * d by positivity)
      linarith
    have h4 : ∑ x ∈ T3, (Real.exp (Φ (pos x)) * heatOp K t f1 x) ^ 2 ≤
        (Real.exp (4 * d * Cw ^ 2)) ^ 2 *
          ∑ x ∈ T4, (Real.exp (Φ (pos x)) * componentLaplacian K v x) ^ 2 := by
      refine h1.trans (hle.trans ?_)
      refine mul_le_mul ?_ h2 (tsum_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 (h3.trans (le_of_eq ?_))
      push_cast
      ring
    refine (Real.sqrt_le_sqrt h4).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le, hF0, normK_annulus]
  -- the part of the source near the boundary of `A_4`
  have hvRmem : Memℓp vR 2 := by
    refine memℓp_gen (summable_of_ne_finset_zero (s := T4) fun x hx => ?_)
    rw [hvRsupp x hx]
    simp
  set vl : L2K K := ⟨vR, hvRmem⟩ with hvl
  have hnormvR : ‖vl‖ ≤ Real.exp (Cw * τ) * V := by
    have h1 : ‖vl‖ ^ 2 = ∑ x ∈ T4, v x ^ 2 := by
      rw [← (hasSum_sq vl).tsum_eq, tsum_eq_sum (s := T4)]
      · refine Finset.sum_congr rfl fun x hx => ?_
        change vR x ^ 2 = v x ^ 2
        rw [show vR x = v x from Set.indicator_of_mem
          (s := {x : K | pos x ∈ annulus d L R 4}) (mem_annulusSites.1 hx) _]
      · intro x hx
        change vR x ^ 2 = 0
        rw [hvRsupp x hx, zero_pow two_ne_zero]
    have h2 : ∑ x ∈ T4, v x ^ 2 ≤
        (Real.exp (Cw * τ)) ^ 2 * ∑ x ∈ T4, (Real.exp (Φ (pos x)) * v x) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      have h3 := hw.bound _ (mem_annulusSites.1 hx)
      rw [← hτ, abs_le] at h3
      have h4 : 1 ≤ Real.exp (Cw * τ) * Real.exp (Φ (pos x)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith [h3.1])
      rw [← mul_pow, ← mul_assoc, mul_pow (Real.exp (Cw * τ) * Real.exp (Φ (pos x)))]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h4)
    have h5 := Real.sqrt_le_sqrt (h1.le.trans h2)
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (Real.exp_pos _).le] at h5
    rw [hV, normK_annulus]
    exact h5
  have hpart2 : Real.sqrt (∑ x ∈ T3, (Real.exp (Φ (pos x)) * heatOp K t f2 x) ^ 2) ≤
      4 * d * Real.exp (-c * τ ^ 2) * V := by
    set F : K → ℝ := fun y => Real.exp (q' y) * f2 y with hF
    have hFfin : (Function.support F).Finite :=
      hf2fin.subset (Function.support_mul_subset_right _ _)
    have hback : (fun y => Real.exp (-q' y) * F y) = f2 := by
      funext y
      simp only [hF, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    obtain ⟨hsum, hle⟩ := hdav d hd ω K q' lam' (lam' * (R / 32)) hlam'0 hlam'1 hq'bd hq'lip
      F hFfin t ht0
    rw [hback] at hsum hle
    -- the source in the second weight
    set a : ℝ := Real.exp (-(lam' * (R / 32))) with ha
    have h1 : ∑' x : K, F x ^ 2 ≤ (a * (4 * d * ‖vl‖)) ^ 2 := by
      have hpt : ∀ x, F x ^ 2 ≤ a ^ 2 * DvR x ^ 2 := by
        intro x
        by_cases hxE : x ∈ E
        · have e : F x = 0 := by simp [hF, hf2, hxE]
          rw [e, zero_pow two_ne_zero]
          positivity
        · have e : F x = a * DvR x := by
            simp only [hF, hf2, ite_eq_right hxE, hq'far x hxE, ha]
          rw [e, mul_pow]
      have hDsum : ∀ u : Finset K, ∑ x ∈ u, DvR x ^ 2 ≤ (4 * d * ‖vl‖) ^ 2 := fun u =>
        sum_sq_laplacian_le vl u
      refine Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) fun u => ?_
      refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
      rw [← Finset.mul_sum, mul_pow a]
      exact mul_le_mul_of_nonneg_left (hDsum u) (sq_nonneg _)
    -- back to `A_3`
    have h2 : ∑ x ∈ T3, (Real.exp (Φ (pos x)) * heatOp K t f2 x) ^ 2 ≤
        (Real.exp (Cw * τ)) ^ 2 * ∑' x : K, (Real.exp (q' x) * heatOp K t f2 x) ^ 2 := by
      have h3 : ∑ x ∈ T3, (heatOp K t f2 x) ^ 2 ≤
          ∑' x : K, (Real.exp (q' x) * heatOp K t f2 x) ^ 2 := by
        refine le_trans (le_of_eq ?_) (hsum.sum_le_tsum T3 fun _ _ => sq_nonneg _)
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [hq'3 x (mem_annulusSites.1 hx), Real.exp_zero, one_mul]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      have h4 := hw.bound _ (h34 x (mem_annulusSites.1 hx))
      rw [← hτ, abs_le] at h4
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 h4.2) 2) (sq_nonneg _)
    set b : ℝ := Real.exp (2 * d * lam' ^ 2 * t) with hb
    have h5 : Real.exp (4 * d * lam' ^ 2 * t) = b ^ 2 := by
      rw [hb, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h6 : ∑ x ∈ T3, (Real.exp (Φ (pos x)) * heatOp K t f2 x) ^ 2 ≤
        (Real.exp (Cw * τ) * b * a * (4 * d * ‖vl‖)) ^ 2 := by
      refine h2.trans ?_
      have h7 := hle.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
      rw [h5] at h7
      refine (mul_le_mul_of_nonneg_left h7 (sq_nonneg _)).trans (le_of_eq ?_)
      ring
    have h8 : Real.sqrt (∑ x ∈ T3, (Real.exp (Φ (pos x)) * heatOp K t f2 x) ^ 2) ≤
        Real.exp (Cw * τ) * b * a * (4 * d * ‖vl‖) := by
      refine (Real.sqrt_le_sqrt h6).trans (le_of_eq (Real.sqrt_sq ?_))
      positivity
    have h9 : Real.exp (Cw * τ) * b * a * Real.exp (Cw * τ) ≤ Real.exp (-c * τ ^ 2) := by
      rw [hb, ha, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hRs : (R : ℝ) / s = τ := by
        rw [← hsτ]
        field_simp
      have e1 : lam' * (R / 32) = c1 / 32 * τ ^ 2 := by
        rw [hlam', ← hRs]
        field_simp
      have e2 : lam' ^ 2 * s ^ 2 = c1 ^ 2 * τ ^ 2 := by
        rw [hlam', ← hRs]
        field_simp
      have e3 : 2 * d * lam' ^ 2 * t ≤ c1 / 64 * τ ^ 2 := by
        have h10 := mul_le_mul_of_nonneg_left ht2
          (show (0 : ℝ) ≤ 2 * d * lam' ^ 2 by positivity)
        have h11 : 2 * d * lam' ^ 2 * (2 * s ^ 2) = c1 / 64 * τ ^ 2 := by
          have h12 : 4 * (d : ℝ) * c1 ^ 2 = c1 / 64 := by
            rw [hc1]
            field_simp
            ring
          calc 2 * d * lam' ^ 2 * (2 * s ^ 2) = 4 * d * (lam' ^ 2 * s ^ 2) := by ring
            _ = (4 * d * c1 ^ 2) * τ ^ 2 := by rw [e2]; ring
            _ = c1 / 64 * τ ^ 2 := by rw [h12]
        linarith
      have h13 := mul_le_mul_of_nonneg_right hbig hτpos.le
      rw [e1]
      have h14 : c1 / 32 = 2 * (c1 / 64) := by ring
      rw [h14]
      linear_combination e3 + h13
    refine h8.trans ?_
    calc Real.exp (Cw * τ) * b * a * (4 * d * ‖vl‖)
        ≤ Real.exp (Cw * τ) * b * a * (4 * d * (Real.exp (Cw * τ) * V)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnormvR (by positivity))
            (by positivity)
      _ = 4 * d * (Real.exp (Cw * τ) * b * a * Real.exp (Cw * τ)) * V := by ring
      _ ≤ 4 * d * Real.exp (-c * τ ^ 2) * V := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h9 (by positivity)) hV0
  -- together
  have hmain : normK (annulus d L R 3) (fun x : K => Real.exp (Φ (pos x)) *
      heatOp K t (componentLaplacian K (cut (annulus d L R 4) v)) x) ≤
      Real.exp (4 * d * Cw ^ 2) * F0 + 4 * d * Real.exp (-c * τ ^ 2) * V := by
    rw [normK_annulus, ← hvR, ← hDvR, ← hT3]
    have e : ∀ x : K, Real.exp (Φ (pos x)) * heatOp K t DvR x =
        Real.exp (Φ (pos x)) * heatOp K t f1 x + Real.exp (Φ (pos x)) * heatOp K t f2 x := by
      intro x
      rw [hDsplit, heatOp_add hf1fin hf2fin, mul_add]
    simp only [e]
    exact (sqrt_sum_add_sq_le _ _ _).trans (add_le_add hpart1 hpart2)
  refine hmain.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hF00
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) hV0

end RigidityAllD

#print axioms RigidityAllD.flow_of
