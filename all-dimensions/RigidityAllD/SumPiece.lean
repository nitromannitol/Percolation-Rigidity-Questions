/-
The estimate at one scale, squared and summed over the dyadic scales, and absorbed.
-/
import RigidityAllD.StatementsC

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators Topology Classical Laplacian

namespace RigidityAllD

namespace SumTools

variable {d : ℕ}

theorem normK_eq_sum_ite {ω : Configuration d} {K : OpenComponent ω} (A : Set (Rd d))
    (g : K → ℝ) (F : Finset K) (hg : ∀ x ∉ F, g x = 0) :
    normK A g = Real.sqrt (∑ x ∈ F, if pos x ∈ A then g x ^ 2 else 0) := by
  rw [normK]
  congr 1
  rw [tsum_eq_sum (s := F) fun x hx => by
    rw [Set.indicator_apply, hg x hx]
    simp]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : pos x ∈ A
  · rw [Set.indicator_of_mem (show x ∈ {x : K | pos x ∈ A} from h), ite_eq_left h]
  · rw [Set.indicator_of_notMem (show x ∉ {x : K | pos x ∈ A} from h), ite_eq_right h]

/-- A number lies between `R / 16` and `32 R` for at most ten of the `R = 2 ^ k L`. -/
theorem card_scales_le (L : ℕ) (hL : 0 < L) (r : ℝ) (n : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ k, P k → ((2 ^ k * L : ℕ) : ℝ) / 16 ≤ r ∧ r ≤ 32 * ((2 ^ k * L : ℕ) : ℝ)) :
    ((Finset.range n).filter P).card ≤ 10 := by
  rcases ((Finset.range n).filter P).eq_empty_or_nonempty with h | h
  · simp [h]
  set m := ((Finset.range n).filter P).min' h with hm
  have hmP : P m := (Finset.mem_filter.1 (Finset.min'_mem _ h)).2
  have hsub : (Finset.range n).filter P ⊆ Finset.Ico m (m + 10) := by
    intro k hk
    refine Finset.mem_Ico.2 ⟨Finset.min'_le _ k hk, ?_⟩
    have h1 := (hP k (Finset.mem_filter.1 hk).2).1
    have h2 := (hP m hmP).2
    have h3 : ((2 ^ k * L : ℕ) : ℝ) ≤ ((2 ^ (m + 9) * L : ℕ) : ℝ) := by
      have h4 : ((2 ^ (m + 9) * L : ℕ) : ℝ) = 512 * ((2 ^ m * L : ℕ) : ℝ) := by
        push_cast
        rw [pow_add]
        ring
      rw [h4]
      linarith
    have h5 : 2 ^ k * L ≤ 2 ^ (m + 9) * L := by exact_mod_cast h3
    have h6 := (Nat.pow_le_pow_iff_right one_lt_two).1 (Nat.le_of_mul_le_mul_right h5 hL)
    omega
  refine (Finset.card_le_card hsub).trans ?_
  simp

end SumTools

open SumTools

theorem sumPiece : SumPiece := by
  intro d _ P hper θ κ C₀ hθ hκ hC₀
  obtain ⟨C, L₁, hC, h⟩ := hper θ κ C₀ hθ hκ hC₀
  set K0 : ℝ := 10 * 32 ^ 4 with hK0
  set B : ℝ := 4 * C ^ 2 * K0 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨7 * C, max L₁ (max 1 ⌈B ^ 8⌉₊), by positivity, fun ω K L hLd hL hgood v hv => ?_⟩
  have hL1 : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hLpos : 0 < L := lt_of_lt_of_le one_pos
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL)
  have hLB : B ^ 8 ≤ (L : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL)
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLpos
  have htauL : B ≤ tau L := by
    have h1 := Real.rpow_le_rpow (by positivity) hLB (by norm_num : (0 : ℝ) ≤ 1 / 8)
    have h2 : (B ^ 8 : ℝ) ^ (1 / 8 : ℝ) = B := by
      rw [one_div]
      exact_mod_cast Real.pow_rpow_inv_natCast hB0.le (by norm_num : (8 : ℕ) ≠ 0)
    rwa [h2] at h1
  set β : ℝ := -2 + 3 / 16 with hβ
  have hβ0 : β ≤ 0 := by norm_num [hβ]
  -- the finite set which carries `v` and `Δv`
  set F : Finset K := hv.toFinset ∪
    hv.toFinset.biUnion (fun y => (componentGraph K).neighborFinset y) with hF
  set w : K → ℝ := fun x => Real.exp (Phi P L (pos x)) * v x with hw
  set g : K → ℝ := fun x => Real.exp (Phi P L (pos x)) * componentLaplacian K v x with hg
  have hvF : ∀ x ∉ F, v x = 0 := by
    intro x hx
    by_contra hne
    exact hx (Finset.mem_union_left _ (hv.mem_toFinset.2 hne))
  have hwF : ∀ x ∉ F, w x = 0 := fun x hx => by simp only [hw, hvF x hx, mul_zero]
  have hgF : ∀ x ∉ F, g x = 0 := by
    intro x hx
    have h0 : componentLaplacian K v x = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      have hvy : v y = 0 := by
        by_contra hne
        refine hx (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨y, hv.mem_toFinset.2 hne, ?_⟩))
        rw [SimpleGraph.mem_neighborFinset] at hy ⊢
        exact hy.symm
      rw [hvy, hvF x hx, sub_zero]
    simp only [hg, h0, mul_zero]
  set r : K → ℝ := fun x => radius L (pos x) with hr
  have hrL : ∀ x, (L : ℝ) ≤ r x := fun x =>
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hr0 : ∀ x, 0 < r x := fun x => lt_of_lt_of_le hLr (hrL x)
  set X : ℝ := ∑ x ∈ F, (r x ^ β * w x) ^ 2 with hX
  set G : ℝ := ∑ x ∈ F, g x ^ 2 with hG
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hLHS : (∑' x : K, (radius L (pos x) ^ β * Real.exp (Phi P L (pos x)) * v x) ^ 2) = X := by
    rw [tsum_eq_sum (s := F) fun x hx => by rw [hvF x hx]; simp]
    exact Finset.sum_congr rfl fun x _ => by simp only [hw, hr, mul_assoc]
  have hRHS : (∑' x : K, (Real.exp (Phi P L (pos x)) * componentLaplacian K v x) ^ 2) = G := by
    rw [tsum_eq_sum (s := F) fun x hx => by
      have := hgF x hx
      simp only [hg] at this
      rw [this]
      simp]
  rw [hLHS, hRHS]
  -- the scales
  set R : ℕ → ℕ := fun k => 2 ^ k * L with hR
  have hRpos : ∀ k, (0 : ℝ) < R k := fun k => by
    have : 0 < R k := Nat.mul_pos (pow_pos two_pos _) hLpos
    exact_mod_cast this
  have hLR : ∀ k, L ≤ R k := fun k => Nat.le_mul_of_pos_left L (pow_pos two_pos _)
  have hRd : ∀ k, IsDyadic (R k) := fun k => by
    obtain ⟨j, hj⟩ := hLd
    exact ⟨k + j, by simp only [hR, hj, pow_add]⟩
  have hcov : ∀ x : K, ∃ k : ℕ, pos x ∈ annulus d L (R k) 0 := by
    intro x
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (x := r x / L) (y := 2)
      (by rw [le_div_iff₀ hLr, one_mul]; exact hrL x) one_lt_two
    rw [le_div_iff₀ hLr] at hk1
    rw [div_lt_iff₀ hLr] at hk2
    have h1 : (R k : ℝ) = 2 ^ k * L := by simp [hR]
    refine ⟨k, ?_, ?_⟩
    · rw [pow_zero, div_one, h1]
      exact hk1
    · rw [zero_add, pow_one, h1]
      rw [pow_succ] at hk2
      change r x ≤ _
      linarith
  choose kx hkx using hcov
  set n : ℕ := F.sup kx + 1 with hn
  set a : ℕ → ℕ → ℝ := fun j k => ∑ x ∈ F, if pos x ∈ annulus d L (R k) j then w x ^ 2 else 0
    with ha
  set f : ℕ → ℝ := fun k => ∑ x ∈ F, if pos x ∈ annulus d L (R k) 4 then g x ^ 2 else 0 with hf
  have ha0 : ∀ j k, 0 ≤ a j k := fun j k => Finset.sum_nonneg fun x _ => by
    split_ifs
    exacts [sq_nonneg _, le_rfl]
  have hf0 : ∀ k, 0 ≤ f k := fun k => Finset.sum_nonneg fun x _ => by
    split_ifs
    exacts [sq_nonneg _, le_rfl]
  have hscale : ∀ k, (R k ^ β : ℝ) ^ 2 * a 0 k ≤
      2 * C ^ 2 * f k + 2 * C ^ 2 * ((tau (R k))⁻¹ * (R k ^ β : ℝ) ^ 2 * a 4 k) := by
    intro k
    have h1 := h ω K L (R k) hLd (hRd k) hL1 (hLR k) (hgood _ (hRd k) (hLR k)).1
      (hgood _ (hRd k) (hLR k)).2 v
    rw [normK_eq_sum_ite _ (fun x => Real.exp (Phi P L (pos x)) * v x) F hwF,
      normK_eq_sum_ite _ (fun x => Real.exp (Phi P L (pos x)) * componentLaplacian K v x) F hgF,
      normK_eq_sum_ite _ (fun x => Real.exp (Phi P L (pos x)) * v x) F hwF] at h1
    change (R k ^ β : ℝ) * Real.sqrt (a 0 k) ≤
      C * Real.sqrt (f k) + C * (Real.sqrt (tau (R k)))⁻¹ * (R k ^ β : ℝ) * Real.sqrt (a 4 k)
      at h1
    have htau : 0 < tau (R k) := Real.rpow_pos_of_pos (hRpos k) _
    have h2 := pow_le_pow_left₀
      (mul_nonneg (Real.rpow_nonneg (hRpos k).le _) (Real.sqrt_nonneg _)) h1 2
    rw [mul_pow, Real.sq_sqrt (ha0 0 k)] at h2
    refine h2.trans (add_sq_le.trans (le_of_eq ?_))
    rw [mul_pow C, mul_pow (C * (Real.sqrt (tau (R k)))⁻¹ * (R k ^ β : ℝ)),
      mul_pow (C * (Real.sqrt (tau (R k)))⁻¹), mul_pow C, inv_pow, Real.sq_sqrt (hf0 k),
      Real.sq_sqrt (ha0 4 k), Real.sq_sqrt htau.le]
    ring
  -- the sets `A_0` cover
  have hcover : X ≤ ∑ k ∈ Finset.range n, (R k ^ β : ℝ) ^ 2 * a 0 k := by
    simp only [ha, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x hx => ?_
    have hk : kx x ∈ Finset.range n :=
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hx))
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun k => (R k ^ β : ℝ) ^ 2 * if pos x ∈ annulus d L (R k) 0 then w x ^ 2 else 0)
      (fun k _ => mul_nonneg (sq_nonneg _) (by
        split_ifs
        exacts [sq_nonneg _, le_rfl])) hk)
    rw [ite_eq_left (hkx x), mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine pow_le_pow_left₀ (Real.rpow_nonneg (hr0 x).le _) ?_ 2
    refine Real.rpow_le_rpow_of_nonpos (hRpos _) ?_ hβ0
    have h1 := (hkx x).1
    rwa [pow_zero, div_one] at h1
  -- the sets `A_4` overlap at most ten times
  have hten : ∀ x : K,
      ((Finset.range n).filter (fun k => pos x ∈ annulus d L (R k) 4)).card ≤ 10 := by
    intro x
    refine card_scales_le L hLpos (r x) n _ fun k hk => ?_
    have h1 := hk.1
    have h2 := hk.2
    norm_num at h1 h2
    push_cast [hR] at h1 h2 ⊢
    exact ⟨h1, h2⟩
  have hsumf : ∑ k ∈ Finset.range n, f k ≤ 10 * G := by
    simp only [hf, hG, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hten x) (sq_nonneg _)
  have hsuma : ∑ k ∈ Finset.range n, (tau (R k))⁻¹ * (R k ^ β : ℝ) ^ 2 * a 4 k ≤
      K0 * (tau L)⁻¹ * X := by
    simp only [ha, hX, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    have htL : 0 < tau L := Real.rpow_pos_of_pos hLr _
    set T : ℝ := 32 ^ 4 * (tau L)⁻¹ * (r x ^ β * w x) ^ 2 with hT
    have hT0 : 0 ≤ T := by positivity
    have hterm : ∀ k ∈ Finset.range n,
        ((tau (R k))⁻¹ * (R k ^ β : ℝ) ^ 2 *
          if pos x ∈ annulus d L (R k) 4 then w x ^ 2 else 0) ≤
        if pos x ∈ annulus d L (R k) 4 then T else 0 := by
      intro k _
      split_ifs with hk
      · have h1 : (tau (R k))⁻¹ ≤ (tau L)⁻¹ := by
          refine inv_anti₀ htL (Real.rpow_le_rpow hLr.le ?_ (by norm_num))
          exact_mod_cast hLR k
        have h32 : r x / 32 ≤ R k := by
          have h2 := hk.2
          norm_num at h2
          change r x ≤ 32 * (R k : ℝ) at h2
          linarith
        have h2 : (R k ^ β : ℝ) ≤ 32 ^ 2 * r x ^ β := by
          have h3 := Real.rpow_le_rpow_of_nonpos (div_pos (hr0 x) (by norm_num)) h32 hβ0
          rw [Real.div_rpow (hr0 x).le (by norm_num)] at h3
          have h4 : ((32 : ℝ) ^ 2)⁻¹ ≤ (32 : ℝ) ^ β := by
            have h5 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 32)
              (show (-2 : ℝ) ≤ β by norm_num [hβ])
            rwa [Real.rpow_neg (by norm_num), Real.rpow_two] at h5
          refine h3.trans ?_
          rw [div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
          have h6 := mul_le_mul_of_nonneg_left h4
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32 ^ 2) (Real.rpow_nonneg (hr0 x).le β))
          refine le_trans (le_of_eq ?_) h6
          field_simp
        have h7 := pow_le_pow_left₀ (Real.rpow_nonneg (hRpos k).le β) h2 2
        refine (mul_le_mul_of_nonneg_right (mul_le_mul h1 h7 (sq_nonneg _)
          (inv_nonneg.2 htL.le)) (sq_nonneg _)).trans (le_of_eq ?_)
        simp only [hT]
        ring
      · rw [mul_zero]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right
      (show (((Finset.range n).filter (fun k => pos x ∈ annulus d L (R k) 4)).card : ℝ) ≤ 10 by
        exact_mod_cast hten x) hT0).trans (le_of_eq ?_)
    simp only [hT, hK0]
    ring
  have htotal : X ≤ 20 * C ^ 2 * G + 2 * C ^ 2 * K0 * (tau L)⁻¹ * X := by
    refine hcover.trans ((Finset.sum_le_sum fun k _ => hscale k).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hsumf (by positivity : (0 : ℝ) ≤ 2 * C ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hsuma (by positivity : (0 : ℝ) ≤ 2 * C ^ 2)
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    ring
  have habsorb : 2 * C ^ 2 * K0 * (tau L)⁻¹ ≤ 1 / 2 := by
    have htL : 0 < tau L := Real.rpow_pos_of_pos hLr _
    rw [← div_eq_mul_inv, div_le_iff₀ htL]
    rw [hB] at htauL
    linarith
  have hfinal : X ≤ (7 * C) ^ 2 * G := by
    have h1 := mul_le_mul_of_nonneg_right habsorb hX0
    have h2 : 0 ≤ C ^ 2 * G := mul_nonneg (sq_nonneg _) hG0
    nlinarith [htotal, h1, h2]
  calc Real.sqrt X ≤ Real.sqrt ((7 * C) ^ 2 * G) := Real.sqrt_le_sqrt hfinal
    _ = 7 * C * Real.sqrt G := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

end RigidityAllD

#print axioms RigidityAllD.sumPiece
