/- The Davies estimate: the heat semigroup conjugated by a bounded weight with small differences on
open edges. -/
import RigidityAllD.SemigroupPiece

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped BigOperators Topology Classical InnerProductSpace

namespace RigidityAllD

variable {d : ℕ} {ω : Configuration d} {K : OpenComponent ω}

/-! ## Multiplication by a bounded function -/

lemma sq_mul_le {m : K → ℝ} {C : ℝ} (hm : ∀ x, |m x| ≤ C) (f : L2K K) (x : K) :
    (m x * (f : K → ℝ) x) ^ 2 ≤ C ^ 2 * (f : K → ℝ) x ^ 2 := by
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hm x) 2

lemma sum_sq_mul_le {m : K → ℝ} {C : ℝ} (hm : ∀ x, |m x| ≤ C) (f : L2K K) (s : Finset K) :
    ∑ x ∈ s, (m x * (f : K → ℝ) x) ^ 2 ≤ (C * ‖f‖) ^ 2 := by
  refine (Finset.sum_le_sum fun x _ => sq_mul_le hm f x).trans ?_
  rw [← Finset.mul_sum, mul_pow]
  exact mul_le_mul_of_nonneg_left (sum_sq_le f s) (sq_nonneg _)

lemma memℓp_mul {m : K → ℝ} {C : ℝ} (hm : ∀ x, |m x| ≤ C) (f : L2K K) :
    Memℓp (fun x => m x * (f : K → ℝ) x) 2 := by
  refine memℓp_gen' (C := (C * ‖f‖) ^ 2) fun s => ?_
  simpa [Real.norm_eq_abs, sq_abs, abs_mul, mul_pow] using sum_sq_mul_le hm f s

/-- Multiplication by a bounded function, on `ℓ²(K)`. -/
def mulCLM (m : K → ℝ) (C : ℝ) (hC : 0 ≤ C) (hm : ∀ x, |m x| ≤ C) : L2K K →L[ℝ] L2K K :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun x => m x * (f : K → ℝ) x, memℓp_mul hm f⟩
      map_add' := fun f g => by
        refine lp.ext (funext fun x => ?_)
        change m x * (⇑(f + g)) x = m x * (f : K → ℝ) x + m x * (g : K → ℝ) x
        rw [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        refine lp.ext (funext fun x => ?_)
        change m x * (⇑(c • f)) x = c * (m x * (f : K → ℝ) x)
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        ring }
    C fun f => by
      refine lp.norm_le_of_forall_sum_le (p := 2) (by norm_num)
        (mul_nonneg hC (norm_nonneg _)) fun s => ?_
      have h := sum_sq_mul_le hm f s
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      exact h

lemma mulCLM_apply (m : K → ℝ) (C : ℝ) (hC : 0 ≤ C) (hm : ∀ x, |m x| ≤ C) (f : L2K K) (x : K) :
    (mulCLM m C hC hm f : K → ℝ) x = m x * (f : K → ℝ) x := rfl

/-! ## The quadratic form of the conjugated Laplacian -/

lemma cosh_sub_one_le {a l : ℝ} (ha : |a| ≤ l) (hl : l ≤ 1) : Real.cosh a - 1 ≤ l ^ 2 := by
  have h1 : a ^ 2 ≤ l ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have h2 : a ^ 2 ≤ 1 := h1.trans (pow_le_one₀ ((abs_nonneg _).trans ha) hl)
  have h3 : |a ^ 2 / 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  have h4 := (le_abs_self _).trans (Real.abs_exp_sub_one_le h3)
  rw [abs_of_nonneg (by positivity : 0 ≤ a ^ 2 / 2)] at h4
  have h5 := Real.cosh_le_exp_half_sq a
  linarith

/-- The two terms of one edge. -/
lemma edge_le {a l p r : ℝ} (ha : |a| ≤ l) (hl : l ≤ 1) :
    p * (Real.exp a * r - p) + r * (Real.exp (-a) * p - r) ≤ l ^ 2 * (p ^ 2 + r ^ 2) := by
  have h1 := cosh_sub_one_le ha hl
  have h0 : 0 ≤ Real.cosh a - 1 := by
    have := Real.one_le_cosh a
    linarith
  have h2 : p * (Real.exp a * r - p) + r * (Real.exp (-a) * p - r) =
      -(p - r) ^ 2 + (Real.cosh a - 1) * (2 * p * r) := by
    rw [Real.cosh_eq]
    ring
  have h3 : (Real.cosh a - 1) * (2 * p * r) ≤ (Real.cosh a - 1) * (p ^ 2 + r ^ 2) :=
    mul_le_mul_of_nonneg_left (two_mul_le_add_sq p r) h0
  have h4 : (Real.cosh a - 1) * (p ^ 2 + r ^ 2) ≤ l ^ 2 * (p ^ 2 + r ^ 2) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  nlinarith [sq_nonneg (p - r)]

lemma form_le (q : K → ℝ) (lam : ℝ) (hlam : lam ≤ 1)
    (hq : ∀ x y : K, (componentGraph K).Adj x y → |q x - q y| ≤ lam) (w : L2K K) :
    Summable (fun x => ∑ y ∈ (componentGraph K).neighborFinset x,
        (w : K → ℝ) x * (Real.exp (q x - q y) * (w : K → ℝ) y - (w : K → ℝ) x)) ∧
      ∑' x, ∑ y ∈ (componentGraph K).neighborFinset x,
        (w : K → ℝ) x * (Real.exp (q x - q y) * (w : K → ℝ) y - (w : K → ℝ) x) ≤
        2 * d * lam ^ 2 * ‖w‖ ^ 2 := by
  set v : K → ℝ := (w : K → ℝ) with hv
  set N : K → Finset K := fun x => (componentGraph K).neighborFinset x with hN
  set φ : K → K → ℝ := fun x y => v x * (Real.exp (q x - q y) * v y - v x) with hφ
  have hadj : ∀ x y, y ∈ N x ↔ (componentGraph K).Adj x y := fun x y => by
    simp only [hN, SimpleGraph.mem_neighborFinset]
  -- the two sums of squares over all adjacent pairs
  have hsq := hasSum_sq w
  have hsum1 : ∀ s : Finset K, ∑ x ∈ s, ∑ y ∈ N x, v x ^ 2 ≤ 2 * d * ‖w‖ ^ 2 := by
    intro s
    have h1 : ∀ x ∈ s, ∑ y ∈ N x, v x ^ 2 ≤ 2 * d * v x ^ 2 := by
      intro x _
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have := (SimpleGraph.card_neighborFinset_eq_degree _ _).le.trans (degree_component_le K x)
      exact_mod_cast this
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_sq_le w s) (by positivity)
  have hsum2 : ∀ s : Finset K, ∑ x ∈ s, ∑ y ∈ N x, v y ^ 2 ≤ 2 * d * ‖w‖ ^ 2 := by
    intro s
    have := sum_sum_neighbors_le K (fun y => v y ^ 2) (fun _ => sq_nonneg _) hsq.summable s
    rwa [hsq.tsum_eq] at this
  set S : K → ℝ := fun x => ∑ y ∈ N x, (v x ^ 2 + v y ^ 2) with hS
  have hS0 : ∀ x, 0 ≤ S x := fun x => Finset.sum_nonneg fun _ _ => by positivity
  have hSle : ∀ s : Finset K, ∑ x ∈ s, S x ≤ 4 * d * ‖w‖ ^ 2 := by
    intro s
    simp only [hS, Finset.sum_add_distrib]
    have h1 := hsum1 s
    have h2 := hsum2 s
    linarith
  have hSsum : Summable S := summable_of_sum_le hS0 hSle
  have hStsum : ∑' x, S x ≤ 4 * d * ‖w‖ ^ 2 := hSsum.tsum_le_of_sum_le hSle
  -- absolute summability over pairs
  set Φ : K × K → ℝ := fun p => if (componentGraph K).Adj p.1 p.2 then φ p.1 p.2 else 0 with hΦ
  set B : K × K → ℝ := fun p => if (componentGraph K).Adj p.1 p.2 then
    2 * Real.exp lam * (v p.1 ^ 2 + v p.2 ^ 2) else 0 with hB
  have hB0 : 0 ≤ B := fun p => by
    simp only [hB, Pi.zero_apply]
    split_ifs
    · positivity
    · exact le_rfl
  have hrow : ∀ (x : K) (g : K → ℝ),
      ∑' y, (if (componentGraph K).Adj x y then g y else 0) = ∑ y ∈ N x, g y := by
    intro x g
    rw [tsum_eq_sum (s := N x)]
    · exact Finset.sum_congr rfl fun y hy => ite_eq_left ((hadj x y).1 hy)
    · exact fun y hy => ite_eq_right fun h => hy ((hadj x y).2 h)
  have hBsum : Summable B := by
    refine (summable_prod_of_nonneg hB0).2 ⟨fun x => ?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := N x) fun y hy => ?_
      exact ite_eq_right fun h => hy ((hadj x y).2 h)
    · refine (hSsum.mul_left (2 * Real.exp lam)).congr fun x => ?_
      simp only [hB]
      rw [hrow x (fun y => 2 * Real.exp lam * (v x ^ 2 + v y ^ 2)), hS]
      exact Finset.mul_sum _ _ _
  have hΦsum : Summable Φ := by
    refine Summable.of_norm_bounded hBsum fun p => ?_
    simp only [hΦ, hB, Real.norm_eq_abs]
    split_ifs with h
    · have ha := hq _ _ h
      have he1 : Real.exp (q p.1 - q p.2) ≤ Real.exp lam :=
        Real.exp_le_exp.2 ((le_abs_self _).trans ha)
      have he2 : (1 : ℝ) ≤ Real.exp lam := Real.one_le_exp ((abs_nonneg _).trans ha)
      set a := v p.1
      set b := v p.2
      set E := Real.exp (q p.1 - q p.2) with hE
      have hE0 : 0 < E := Real.exp_pos _
      have h1 : |a * (E * b - a)| ≤ E * (|a| * |b|) + a ^ 2 := by
        have : a * (E * b - a) = E * (a * b) - a ^ 2 := by ring
        rw [this]
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_pos hE0, abs_of_nonneg (sq_nonneg a)]
      have h2 : |a| * |b| ≤ (a ^ 2 + b ^ 2) / 2 := by
        have := two_mul_le_add_sq |a| |b|
        rw [sq_abs, sq_abs] at this
        linarith
      have h3 : E * (|a| * |b|) ≤ Real.exp lam * ((a ^ 2 + b ^ 2) / 2) :=
        mul_le_mul he1 h2 (by positivity) (Real.exp_pos _).le
      have h4 : a ^ 2 ≤ Real.exp lam * a ^ 2 := le_mul_of_one_le_left (sq_nonneg _) he2
      have h5 : 0 ≤ Real.exp lam * b ^ 2 := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      have h6 : 0 ≤ Real.exp lam * a ^ 2 := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      change |a * (E * b - a)| ≤ _
      nlinarith [h1, h3, h4, h5, h6]
    · simp
  have hfib : ∀ x, ∑' y, Φ (x, y) = ∑ y ∈ N x, φ x y := fun x => hrow x (φ x)
  have hfib' : ∀ x, ∑' y, Φ (y, x) = ∑ y ∈ N x, φ y x := by
    intro x
    have : ∀ y, Φ (y, x) = if (componentGraph K).Adj x y then φ y x else 0 := by
      intro y
      simp only [hΦ]
      exact if_congr ((componentGraph K).adj_comm y x) rfl rfl
    rw [tsum_congr this]
    exact hrow x (fun y => φ y x)
  have hs1 : Summable fun x => ∑ y ∈ N x, φ x y :=
    (hΦsum.prod).congr hfib
  have hs2 : Summable fun x => ∑ y ∈ N x, φ y x :=
    (hΦsum.prod_symm.prod).congr hfib'
  have hcomm : ∑' x, ∑ y ∈ N x, φ x y = ∑' x, ∑ y ∈ N x, φ y x := by
    rw [← tsum_congr hfib, ← tsum_congr hfib']
    exact (Summable.tsum_comm (f := fun x y => Φ (x, y)) hΦsum).symm
  have hpair : ∀ x, (∑ y ∈ N x, φ x y) + (∑ y ∈ N x, φ y x) ≤ lam ^ 2 * S x := by
    intro x
    rw [← Finset.sum_add_distrib, hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    have ha := hq x y ((hadj x y).1 hy)
    have h := edge_le (p := v x) (r := v y) ha hlam
    rw [neg_sub] at h
    exact h
  have htot := Summable.tsum_le_tsum hpair (hs1.add hs2) (hSsum.mul_left (lam ^ 2))
  rw [hs1.tsum_add hs2, ← hcomm, tsum_mul_left] at htot
  refine ⟨hs1, ?_⟩
  have := mul_le_mul_of_nonneg_left hStsum (sq_nonneg lam)
  change ∑' x, ∑ y ∈ N x, φ x y ≤ _
  linarith

/-! ## The estimate -/

/-- The conjugated heat semigroup has norm at most `exp (2 d λ² t)` on `ℓ²` of the component. -/
theorem davies_of (hsemi : SemigroupPiece) : DaviesPiece := by
  intro d hd ω K q lam M _ hlam1 hM hq f hf t ht
  obtain ⟨A, hA, hker⟩ := hsemi d hd ω K
  let _ : NormedAlgebra ℚ (L2K K →L[ℝ] L2K K) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hM0 : ∀ _x : K, 0 ≤ M := fun x => (abs_nonneg _).trans (hM x)
  have hbd : ∀ x, |Real.exp (q x)| ≤ Real.exp |M| := fun x => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans ((hM x).trans (le_abs_self _)))
  set Mq : L2K K →L[ℝ] L2K K := mulCLM (fun x => Real.exp (q x)) (Real.exp |M|)
    (Real.exp_pos _).le hbd with hMq
  set g : K → ℝ := fun y => Real.exp (-q y) * f y with hg
  have hgsupp : ∀ y, y ∉ hf.toFinset → ‖g y‖ ^ (2 : ENNReal).toReal = 0 := by
    intro y hy
    have : f y = 0 := by simpa using hy
    simp [hg, this]
  have hgmem : Memℓp g 2 := memℓp_gen (summable_of_ne_finset_zero hgsupp)
  set G : L2K K := ⟨g, hgmem⟩ with hG
  set u : ℝ → L2K K := fun s => NormedSpace.exp (s • A) G with hu
  have hderu : ∀ s, HasDerivAt u (A (u s)) s := by
    intro s
    have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A s).clm_apply (hasDerivAt_const s G)
    simpa [hu] using h
  have hderw : ∀ s, HasDerivAt (fun s => Mq (u s)) (Mq (A (u s))) s := fun s =>
    Mq.hasFDerivAt.comp_hasDerivAt s (hderu s)
  set F : ℝ → ℝ := fun s => ‖Mq (u s)‖ ^ 2 with hF
  have hderF : ∀ s, HasDerivAt F (2 * ⟪Mq (u s), Mq (A (u s))⟫_ℝ) s := fun s => (hderw s).norm_sq
  have hform : ∀ s, ⟪Mq (u s), Mq (A (u s))⟫_ℝ ≤ 2 * d * lam ^ 2 * F s := by
    intro s
    set w := Mq (u s) with hw
    refine le_trans (le_of_eq ?_) (form_le q lam hlam1 hq w).2
    rw [lp.inner_eq_tsum]
    refine tsum_congr fun x => ?_
    have h1 : (Mq (A (u s)) : K → ℝ) x = Real.exp (q x) * componentLaplacian K (u s : K → ℝ) x := by
      rw [← hA]
      rfl
    have h2 : ∀ y, (u s : K → ℝ) y = Real.exp (-q y) * (w : K → ℝ) y := by
      intro y
      change _ = Real.exp (-q y) * (Real.exp (q y) * (u s : K → ℝ) y)
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have h3 : ∀ a b : ℝ, ⟪a, b⟫_ℝ = a * b := fun a b => by
      simp [mul_comm]
    rw [h3, h1, componentLaplacian, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h4 : Real.exp (q x) * ((u s : K → ℝ) y - (u s : K → ℝ) x) =
        Real.exp (q x - q y) * (w : K → ℝ) y - (w : K → ℝ) x := by
      rw [h2 x, h2 y, mul_sub, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_mul, ← sub_eq_add_neg]
    rw [h4]
  set c : ℝ := 4 * d * lam ^ 2 with hc
  set H : ℝ → ℝ := fun s => F s * Real.exp (-c * s) with hH
  have hderH : ∀ s, HasDerivAt H
      (2 * ⟪Mq (u s), Mq (A (u s))⟫_ℝ * Real.exp (-c * s) +
        F s * (Real.exp (-c * s) * -c)) s := by
    intro s
    have h1 : HasDerivAt (fun s => -c * s) (-c) s := by
      simpa using (hasDerivAt_id s).const_mul (-c)
    exact (hderF s).mul h1.exp
  have hanti : Antitone H := by
    refine antitone_of_deriv_nonpos (fun s => (hderH s).differentiableAt) fun s => ?_
    rw [(hderH s).deriv]
    have h := hform s
    have h' : 2 * ⟪Mq (u s), Mq (A (u s))⟫_ℝ - c * F s ≤ 0 := by
      rw [hc]
      linarith
    have := mul_nonpos_of_nonpos_of_nonneg h' (Real.exp_pos (-c * s)).le
    linarith
  have hFt : F t ≤ Real.exp (c * t) * F 0 := by
    have h := hanti ht
    simp only [hH, mul_zero, Real.exp_zero, mul_one] at h
    have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (c * t)).le
    have e : Real.exp (c * t) * (F t * Real.exp (-c * t)) = F t := by
      rw [mul_left_comm, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
    rwa [e] at h'
  have hF0 : F 0 = ∑' x : K, f x ^ 2 := by
    have h0 : u 0 = G := by
      have e0 : (0 : ℝ) • A = 0 := by
        ext f x
        simp
      change NormedSpace.exp ((0 : ℝ) • A) G = G
      erw [e0, NormedSpace.exp_zero]
      rfl
    rw [hF]
    change ‖Mq (u 0)‖ ^ 2 = _
    rw [h0, ← (hasSum_sq (Mq G)).tsum_eq]
    refine tsum_congr fun x => ?_
    change (Real.exp (q x) * (Real.exp (-q x) * f x)) ^ 2 = _
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hval : ∀ x : K, Real.exp (q x) * heatOp K t (fun y => Real.exp (-q y) * f y) x =
      (Mq (u t) : K → ℝ) x := by
    intro x
    change _ = Real.exp (q x) * (u t : K → ℝ) x
    congr 1
    exact (hker t ht G x).tsum_eq
  have hsq := hasSum_sq (Mq (u t))
  refine ⟨hsq.summable.congr fun x => by rw [hval x], ?_⟩
  rw [tsum_congr fun x => by rw [hval x], hsq.tsum_eq, ← hF0]
  exact hFt

end RigidityAllD

#print axioms RigidityAllD.davies_of
