/- The Laplacian of a component is a bounded operator on `ℓ²`, and the series kernel `openHeatD` is
the kernel of its exponential. -/
import RigidityAllD.StatementsC

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped BigOperators Topology Classical

namespace RigidityAllD

variable {d : ℕ} {ω : Configuration d} (K : OpenComponent ω)

/-! ## Degrees and neighbours -/

lemma degree_openGraph_le (x : Vertex d) : (openGraph ω).degree x ≤ 2 * d := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (openGraph ω).neighborFinset x ⊆
      Finset.univ.biUnion fun i : Fin d => ({x + unit i, x - unit i} : Finset (Vertex d)) := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    obtain ⟨⟨i, h | h⟩, -⟩ := hy
    · exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp [h]⟩
    · exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp [h]⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum (g := fun _ => 2) fun i _ => Finset.card_le_two).trans ?_
  simp [mul_comm]

/-- A sum over the neighbours in the component is the sum over the neighbours in the open graph. -/
lemma sum_neighbors (x : K) (g : Vertex d → ℝ) :
    ∑ y ∈ (componentGraph K).neighborFinset x, g y.val =
      ∑ z ∈ (openGraph ω).neighborFinset x.val, g z := by
  have h : ((componentGraph K).neighborFinset x).map (Function.Embedding.subtype _) =
      (openGraph ω).neighborFinset x.val := by
    ext z
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (K.toSimpleGraph_adj x.property y.property).1 hy
    · intro hz
      have hzK : z ∈ K.supp := K.mem_supp_of_adj_mem_supp x.property hz
      exact ⟨⟨z, hzK⟩, (K.toSimpleGraph_adj x.property hzK).2 hz, rfl⟩
  rw [← h, Finset.sum_map]
  rfl

lemma degree_component_le (x : K) : (componentGraph K).degree x ≤ 2 * d := by
  have h := sum_neighbors K x (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj,
    SimpleGraph.card_neighborFinset_eq_degree] at h
  exact h ▸ degree_openGraph_le x.val

/-- Every vertex is counted at most `2 d` times in the sum over all neighbours. -/
lemma sum_sum_neighbors_le (g : K → ℝ) (hg : ∀ y, 0 ≤ g y) (hs : Summable g) (s : Finset K) :
    ∑ x ∈ s, ∑ y ∈ (componentGraph K).neighborFinset x, g y ≤ 2 * d * ∑' y, g y := by
  set T := s.biUnion fun x => (componentGraph K).neighborFinset x with hT
  have hcomm : ∑ x ∈ s, ∑ y ∈ (componentGraph K).neighborFinset x, g y =
      ∑ y ∈ T, ∑ x ∈ s.filter (fun x => (componentGraph K).Adj x y), g y := by
    refine Finset.sum_comm' fun x y => ?_
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, hT, Finset.mem_biUnion]
    exact ⟨fun h => ⟨⟨h.1, h.2⟩, x, h.1, h.2⟩, fun h => ⟨h.1.1, h.1.2⟩⟩
  rw [hcomm]
  have hle : ∀ y ∈ T, ∑ x ∈ s.filter (fun x => (componentGraph K).Adj x y), g y ≤
      2 * d * g y := by
    intro y _
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hg y)
    have hsub : s.filter (fun x => (componentGraph K).Adj x y) ⊆
        (componentGraph K).neighborFinset y := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset]
      exact (Finset.mem_filter.1 hx).2.symm
    have := (Finset.card_le_card hsub).trans
      ((SimpleGraph.card_neighborFinset_eq_degree _ _).le.trans (degree_component_le K y))
    exact_mod_cast this
  refine (Finset.sum_le_sum hle).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum T fun y _ => hg y) (by positivity)

/-! ## `ℓ²` of the component -/

/-- `ℓ²(K)`. -/
abbrev L2K := lp (fun _ : K => ℝ) 2

variable {K}

lemma hasSum_sq (f : L2K K) : HasSum (fun x => (f : K → ℝ) x ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) f
  simpa [Real.norm_eq_abs, sq_abs] using h

lemma sum_sq_le (f : L2K K) (s : Finset K) : ∑ x ∈ s, (f : K → ℝ) x ^ 2 ≤ ‖f‖ ^ 2 :=
  sum_le_hasSum s (fun _ _ => sq_nonneg _) (hasSum_sq f)

lemma abs_apply_le (f : L2K K) (x : K) : |(f : K → ℝ) x| ≤ ‖f‖ := by
  have h := lp.norm_apply_le_norm (p := 2) (by norm_num) f x
  rwa [Real.norm_eq_abs] at h

lemma sq_laplacian_le (f : K → ℝ) (x : K) :
    componentLaplacian K f x ^ 2 ≤
      4 * d * ∑ y ∈ (componentGraph K).neighborFinset x, f y ^ 2 + 8 * d ^ 2 * f x ^ 2 := by
  set N := (componentGraph K).neighborFinset x with hN
  have hc : (N.card : ℝ) ≤ 2 * d := by
    have := degree_component_le K x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hN] at this
    exact_mod_cast this
  have h1 : componentLaplacian K f x ^ 2 ≤ (N.card : ℝ) * ∑ y ∈ N, (f y - f x) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h2 : ∑ y ∈ N, (f y - f x) ^ 2 ≤ 2 * ∑ y ∈ N, f y ^ 2 + 2 * ((N.card : ℝ) * f x ^ 2) := by
    have : ∀ y ∈ N, (f y - f x) ^ 2 ≤ 2 * f y ^ 2 + 2 * f x ^ 2 := by
      intro y _
      nlinarith [sq_nonneg (f y + f x)]
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  have h0 : 0 ≤ ∑ y ∈ N, f y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : (N.card : ℝ) * ∑ y ∈ N, (f y - f x) ^ 2 ≤
      2 * d * (2 * ∑ y ∈ N, f y ^ 2 + 2 * (2 * d * f x ^ 2)) := by
    refine mul_le_mul hc (h2.trans ?_) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have := mul_le_mul_of_nonneg_right hc (sq_nonneg (f x))
    linarith
  calc componentLaplacian K f x ^ 2 ≤ _ := h1.trans h3
    _ = _ := by ring

lemma sum_sq_laplacian_le (f : L2K K) (s : Finset K) :
    ∑ x ∈ s, componentLaplacian K (f : K → ℝ) x ^ 2 ≤ (4 * d * ‖f‖) ^ 2 := by
  refine (Finset.sum_le_sum fun x _ => sq_laplacian_le (f : K → ℝ) x).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := sum_sum_neighbors_le K (fun y => (f : K → ℝ) y ^ 2) (fun _ => sq_nonneg _)
    (hasSum_sq f).summable s
  rw [(hasSum_sq f).tsum_eq] at h1
  have h2 := sum_sq_le f s
  have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * d by positivity)
  have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 8 * d ^ 2 by positivity)
  nlinarith [h3, h4]

lemma memℓp_laplacian (f : L2K K) : Memℓp (componentLaplacian K (f : K → ℝ)) 2 := by
  refine memℓp_gen' (C := (4 * d * ‖f‖) ^ 2) fun s => ?_
  simpa [Real.norm_eq_abs, sq_abs] using sum_sq_laplacian_le f s

variable (K)

/-- The Laplacian as a linear map of `ℓ²(K)`. -/
def lapLin : L2K K →ₗ[ℝ] L2K K where
  toFun f := ⟨componentLaplacian K (f : K → ℝ), memℓp_laplacian f⟩
  map_add' f g := by
    refine lp.ext (funext fun x => ?_)
    change componentLaplacian K (⇑(f + g)) x =
      componentLaplacian K (⇑f) x + componentLaplacian K (⇑g) x
    simp only [componentLaplacian, lp.coeFn_add, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  map_smul' c f := by
    refine lp.ext (funext fun x => ?_)
    change componentLaplacian K (⇑(c • f)) x = c * componentLaplacian K (⇑f) x
    simp only [componentLaplacian, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring

/-- The Laplacian as a bounded operator of `ℓ²(K)`. -/
def lapCLM : L2K K →L[ℝ] L2K K :=
  (lapLin K).mkContinuous (4 * d) fun f => by
    refine lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (by positivity) fun s => ?_
    have e : ∀ x, ((lapLin K) f : K → ℝ) x = componentLaplacian K (f : K → ℝ) x := fun _ => rfl
    simpa [Real.norm_eq_abs, sq_abs, e] using sum_sq_laplacian_le f s

lemma lapCLM_apply (f : L2K K) (x : K) :
    (lapCLM K f : K → ℝ) x = componentLaplacian K (f : K → ℝ) x := rfl

/-! ## The lazy kernel -/

/-- `1 + D⁻¹ Δ` with `D = 2 d`. -/
def lazyOp : L2K K →L[ℝ] L2K K := 1 + ((2 * d : ℕ) : ℝ)⁻¹ • lapCLM K

lemma lazyOp_apply (f : L2K K) (x : K) :
    (lazyOp K f : K → ℝ) x =
      (1 - ((openGraph ω).degree x.val : ℝ) / ((2 * d : ℕ) : ℝ)) * (f : K → ℝ) x +
        (1 / ((2 * d : ℕ) : ℝ)) *
          ∑ y ∈ (componentGraph K).neighborFinset x, (f : K → ℝ) y := by
  change (f : K → ℝ) x + ((2 * d : ℕ) : ℝ)⁻¹ * componentLaplacian K (f : K → ℝ) x = _
  have hc : ((componentGraph K).neighborFinset x).card = (openGraph ω).degree x.val := by
    have h := sum_neighbors K x (fun _ => 1)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj] at h
    rw [h, SimpleGraph.card_neighborFinset_eq_degree]
  simp only [componentLaplacian, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc]
  ring

lemma hasSum_lazyPow (f : L2K K) (n : ℕ) (x : K) :
    HasSum (fun y : K => lazyPow (openGraph ω) (2 * d) n x.val y.val * (f : K → ℝ) y)
      (((lazyOp K ^ n) f : K → ℝ) x) := by
  induction n generalizing x with
  | zero =>
    have h : ∀ y : K, y ≠ x →
        lazyPow (openGraph ω) (2 * d) 0 x.val y.val * (f : K → ℝ) y = 0 := by
      intro y hy
      have : x.val ≠ y.val := fun h => hy (Subtype.ext h.symm)
      simp [lazyPow, this]
    have h' := hasSum_single (f := fun y : K =>
      lazyPow (openGraph ω) (2 * d) 0 x.val y.val * (f : K → ℝ) y) x h
    simpa [lazyPow] using h'
  | succ n ih =>
    rw [pow_succ']
    change HasSum _ ((lazyOp K ((lazyOp K ^ n) f) : K → ℝ) x)
    rw [lazyOp_apply]
    have h1 := (ih x).mul_left (1 - ((openGraph ω).degree x.val : ℝ) / ((2 * d : ℕ) : ℝ))
    have h2 := (hasSum_sum (s := (componentGraph K).neighborFinset x)
      fun z _ => ih z).mul_left (1 / ((2 * d : ℕ) : ℝ))
    refine (h1.add h2).congr_fun fun y => ?_
    have h3 := sum_neighbors K x
      (fun z => lazyPow (openGraph ω) (2 * d) n z y.val * (f : K → ℝ) y)
    rw [h3, lazyPow, ← Finset.sum_mul]
    ring

lemma lazyPow_nonneg' (hd : 0 < d) (n : ℕ) (x y : Vertex d) :
    0 ≤ lazyPow (openGraph ω) (2 * d) n x y := by
  have hD : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * d)
  induction n generalizing x with
  | zero => simp only [lazyPow]; split_ifs <;> norm_num
  | succ n ih =>
    have hdeg : ((openGraph ω).degree x : ℝ) / ((2 * d : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hD]
      exact_mod_cast degree_openGraph_le x
    rw [lazyPow]
    exact add_nonneg (mul_nonneg (by linarith) (ih x))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => ih z))

lemma sum_lazyPow_le (hd : 0 < d) (n : ℕ) (x : Vertex d) (s : Finset (Vertex d)) :
    ∑ y ∈ s, lazyPow (openGraph ω) (2 * d) n x y ≤ 1 := by
  have hD : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * d)
  induction n generalizing x with
  | zero =>
    have h : ∑ y ∈ s, lazyPow (openGraph ω) (2 * d) 0 x y ≤
        ∑ y ∈ insert x s, lazyPow (openGraph ω) (2 * d) 0 x y :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _)
        fun y _ _ => lazyPow_nonneg' hd 0 x y
    refine h.trans (le_of_eq ?_)
    rw [Finset.sum_eq_single x]
    · simp [lazyPow]
    · intro y _ hy
      simp [lazyPow, hy.symm]
    · simp
  | succ n ih =>
    have hdeg : ((openGraph ω).degree x : ℝ) / ((2 * d : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hD]
      exact_mod_cast degree_openGraph_le x
    simp only [lazyPow]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    have h1 := mul_le_mul_of_nonneg_left (ih x) (by linarith :
      (0 : ℝ) ≤ 1 - ((openGraph ω).degree x : ℝ) / ((2 * d : ℕ) : ℝ))
    have h2 : ∑ z ∈ (openGraph ω).neighborFinset x, ∑ y ∈ s,
        lazyPow (openGraph ω) (2 * d) n z y ≤ ((openGraph ω).degree x : ℝ) := by
      refine (Finset.sum_le_sum fun z _ => ih z).trans (le_of_eq ?_)
      simp
    have h3 := mul_le_mul_of_nonneg_left h2
      (by positivity : (0 : ℝ) ≤ 1 / ((2 * d : ℕ) : ℝ))
    refine (add_le_add h1 h3).trans (le_of_eq ?_)
    ring

/-! ## The exponential -/

lemma hasSum_exp_lap (hd : 0 < d) (t : ℝ) (f : L2K K) (x : K) :
    HasSum (fun n => poissonWeight (2 * d) t n * ((lazyOp K ^ n) f : K → ℝ) x)
      ((NormedSpace.exp (t • lapCLM K) f : K → ℝ) x) := by
  let _ : NormedAlgebra ℚ (L2K K →L[ℝ] L2K K) := NormedAlgebra.restrictScalars ℚ ℝ _
  set c : ℝ := ((2 * d : ℕ) : ℝ) * t with hc
  have hD : ((2 * d : ℕ) : ℝ) ≠ 0 := by
    have : 0 < 2 * d := by omega
    exact_mod_cast this.ne'
  have hsplit : t • lapCLM K = algebraMap ℝ (L2K K →L[ℝ] L2K K) (-c) + c • lazyOp K := by
    have : c • lazyOp K = c • (1 : L2K K →L[ℝ] L2K K) + t • lapCLM K := by
      rw [lazyOp, smul_add, smul_smul]
      congr 2
      rw [hc]
      field_simp
    rw [this, Algebra.algebraMap_eq_smul_one, neg_smul, neg_add_cancel_left]
  have hexp : NormedSpace.exp (t • lapCLM K) =
      Real.exp (-c) • NormedSpace.exp (c • lazyOp K) := by
    rw [hsplit, NormedSpace.exp_add_of_commute (Algebra.commutes _ _),
      ← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ, ← Algebra.smul_def]
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (c • lazyOp K)
  have h' := (h.mapL (ContinuousLinearMap.apply ℝ (L2K K) f)).mapL
    (lp.evalCLM ℝ (fun _ : K => ℝ) 2 x)
  have h'' := h'.mul_left (Real.exp (-c))
  have hval : (NormedSpace.exp (t • lapCLM K) f : K → ℝ) x =
      Real.exp (-c) * (NormedSpace.exp (c • lazyOp K) f : K → ℝ) x := by
    rw [hexp]
    rfl
  rw [hval]
  have hpow : ∀ n : ℕ, ((c • lazyOp K) ^ n) f = c ^ n • (lazyOp K ^ n) f := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ' (lazyOp K)]
      change (c • lazyOp K) (((c • lazyOp K) ^ n) f) =
        c ^ (n + 1) • lazyOp K ((lazyOp K ^ n) f)
      rw [ih, smul_apply, map_smul, smul_smul, ← pow_succ']
  refine h''.congr_fun fun n => ?_
  change _ = Real.exp (-c) * ((n.factorial : ℝ)⁻¹ * (((c • lazyOp K) ^ n) f : K → ℝ) x)
  rw [hpow n]
  change _ = Real.exp (-c) *
    ((n.factorial : ℝ)⁻¹ * (c ^ n * ((lazyOp K ^ n) f : K → ℝ) x))
  rw [poissonWeight, neg_mul, ← hc]
  ring

/-- The kernel of `exp (t Δ)` is `openHeatD`. -/
lemma hasSum_openHeat_exp (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t) (f : L2K K) (x : K) :
    HasSum (fun y : K => openHeatD ω t x.val y.val * (f : K → ℝ) y)
      ((NormedSpace.exp (t • lapCLM K) f : K → ℝ) x) := by
  set F : ℕ × K → ℝ := fun p => poissonWeight (2 * d) t p.1 *
    (lazyPow (openGraph ω) (2 * d) p.1 x.val p.2.val * (f : K → ℝ) p.2) with hF
  have hw : ∀ n, 0 ≤ poissonWeight (2 * d) t n := by
    intro n
    unfold poissonWeight
    positivity
  have hwsum : Summable (poissonWeight (2 * d) t) := by
    unfold poissonWeight
    refine ((Real.summable_pow_div_factorial (((2 * d : ℕ) : ℝ) * t)).mul_left
      (Real.exp (-((2 * d : ℕ) : ℝ) * t))).congr fun n => ?_
    ring
  set G : ℕ × K → ℝ := fun p => poissonWeight (2 * d) t p.1 *
    (lazyPow (openGraph ω) (2 * d) p.1 x.val p.2.val * ‖f‖) with hG
  have hG0 : 0 ≤ G := fun p =>
    mul_nonneg (hw _) (mul_nonneg (lazyPow_nonneg' hd _ _ _) (norm_nonneg _))
  have hrow : ∀ (n : ℕ) (s : Finset K), ∑ y ∈ s, G (n, y) ≤ poissonWeight (2 * d) t n * ‖f‖ := by
    intro n s
    simp only [hG]
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hw n)
    have h1 := sum_lazyPow_le (ω := ω) hd n x.val (s.map (Function.Embedding.subtype _))
    rw [Finset.sum_map] at h1
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg f)).trans (one_mul _).le
  have hrowsum : ∀ n, Summable fun y : K => G (n, y) := fun n =>
    summable_of_sum_le (fun y => hG0 (n, y)) (hrow n)
  have hGsum : Summable G := by
    refine (summable_prod_of_nonneg hG0).2 ⟨hrowsum, ?_⟩
    refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun y => hG0 (n, y))
      (fun n => ?_) (hwsum.mul_right ‖f‖)
    exact (hrowsum n).tsum_le_of_sum_le (hrow n)
  have hFsum : Summable F := by
    refine Summable.of_norm_bounded hGsum fun p => ?_
    simp only [hF, hG, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw _),
      abs_of_nonneg (lazyPow_nonneg' (ω := ω) hd _ _ _)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (abs_apply_le f _) (lazyPow_nonneg' hd _ _ _)) (hw _)
  have hn : HasSum (fun n => ∑' y : K, F (n, y))
      ((NormedSpace.exp (t • lapCLM K) f : K → ℝ) x) := by
    refine (hasSum_exp_lap K hd t f x).congr_fun fun n => ?_
    simp only [hF]
    rw [tsum_mul_left, (hasSum_lazyPow K f n x).tsum_eq]
  have htot : ∑' p, F p = (NormedSpace.exp (t • lapCLM K) f : K → ℝ) x :=
    (HasSum.prod_fiberwise hFsum.hasSum fun n => (hFsum.prod_factor n).hasSum).unique hn
  have hswap : Summable fun p : K × ℕ => F (p.2, p.1) := hFsum.prod_symm
  have hfib : ∀ y : K, HasSum (fun n => F (n, y))
      (openHeatD ω t x.val y.val * (f : K → ℝ) y) := by
    intro y
    have hs : Summable fun n => F (n, y) := hswap.prod_factor y
    have hval : ∑' n, F (n, y) = openHeatD ω t x.val y.val * (f : K → ℝ) y := by
      unfold openHeatD vsrwHeat
      rw [← tsum_mul_right]
      exact tsum_congr fun n => by simp only [hF]; ring
    exact hval ▸ hs.hasSum
  have hsw : HasSum (fun p : K × ℕ => F (p.2, p.1)) (∑' p, F p) :=
    (Equiv.prodComm K ℕ).hasSum_iff.2 hFsum.hasSum
  exact htot ▸ HasSum.prod_fiberwise hsw hfib

/-- The Laplacian is bounded on `ℓ²` of the component, and `openHeatD` is the kernel of its
exponential. -/
theorem semigroup : SemigroupPiece := by
  intro d hd ω K
  exact ⟨lapCLM K, fun f x => lapCLM_apply K f x,
    fun t ht f x => hasSum_openHeat_exp K (by omega) ht f x⟩

end RigidityAllD

#print axioms RigidityAllD.semigroup
