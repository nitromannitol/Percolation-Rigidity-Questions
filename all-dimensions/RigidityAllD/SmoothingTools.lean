import RigidityAllD.StatementsC

/-!
# Shared tools for the estimates at one scale

Finite sums over the vertices in an annulus, the arithmetic of the scales, the comparison of the
weight with a Gaussian, and the increment of the heat flow.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Topology Classical Laplacian InnerProductSpace

namespace RigidityAllD

variable {d : ℕ} {ω : Configuration d} {K : OpenComponent ω}

/-! ### Annuli -/

lemma norm_le_radius (L : ℕ) (x : Rd d) : ‖x‖ ≤ radius L x := by
  unfold radius
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (L : ℝ)]

lemma norm_le_of_mem_annulus {L R j : ℕ} {x : Rd d} (hx : x ∈ annulus d L R j) :
    ‖x‖ ≤ 2 ^ (j + 1) * R :=
  (norm_le_radius L x).trans hx.2

lemma continuous_radius (L : ℕ) : Continuous (fun x : Rd d => radius L x) :=
  Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))

lemma isCompact_annulus (L R j : ℕ) : IsCompact (annulus d L R j) := by
  refine (isCompact_closedBall (0 : Rd d) (2 ^ (j + 1) * R)).of_isClosed_subset ?_ fun x hx => ?_
  · exact (isClosed_le continuous_const (continuous_radius L)).inter
      (isClosed_le (continuous_radius L) continuous_const)
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_of_mem_annulus hx

lemma annulus_three_subset_four (L R : ℕ) : annulus d L R 3 ⊆ annulus d L R 4 := by
  intro x hx
  refine ⟨le_trans ?_ hx.1, le_trans hx.2 ?_⟩
  · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) (by norm_num)
  · exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)

lemma finite_pos_annulus (K : OpenComponent ω) (L R j : ℕ) :
    {x : K | pos x ∈ annulus d L R j}.Finite := by
  have h1 : {y : Vertex d | latticeEuclideanEmbedding y ∈ annulus d L R j}.Finite := by
    set N : ℕ := 2 ^ (j + 1) * R with hN
    refine (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(N : ℤ)) N)).finite_toSet.subset
      fun y hy => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => ?_)
    have h2 : |(y i : ℝ)| ≤ N := by
      have h3 := (PiLp.norm_apply_le (latticeEuclideanEmbedding y) i).trans
        (norm_le_of_mem_annulus hy)
      rw [Real.norm_eq_abs] at h3
      rw [hN]; push_cast; exact h3
    have h4 := abs_le.1 h2
    exact Finset.mem_Icc.2 ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩
  exact (h1.preimage (f := fun x : K => x.val)
    (Set.injOn_of_injective Subtype.val_injective)).subset fun x hx => hx

/-- The vertices of the component in an annulus. -/
def annSet (K : OpenComponent ω) (L R j : ℕ) : Finset K := (finite_pos_annulus K L R j).toFinset

lemma mem_annSet {L R j : ℕ} {x : K} : x ∈ annSet K L R j ↔ pos x ∈ annulus d L R j :=
  Set.Finite.mem_toFinset _

lemma normK_eq (L R j : ℕ) (f : K → ℝ) :
    normK (annulus d L R j) f = Real.sqrt (∑ x ∈ annSet K L R j, f x ^ 2) := by
  unfold normK
  congr 1
  rw [tsum_eq_sum (s := annSet K L R j)]
  · exact Finset.sum_congr rfl fun x hx =>
      Set.indicator_of_mem (s := {x : K | pos x ∈ annulus d L R j}) (mem_annSet.1 hx) _
  · intro x hx
    exact Set.indicator_of_notMem (s := {x : K | pos x ∈ annulus d L R j})
      (fun h => hx (mem_annSet.2 h)) _

lemma cut_apply_of_mem {L R j : ℕ} {x : K} (hx : pos x ∈ annulus d L R j) (v : K → ℝ) :
    cut (annulus d L R j) v x = v x :=
  Set.indicator_of_mem (s := {x : K | pos x ∈ annulus d L R j}) hx _

lemma cut_apply_of_notMem {L R j : ℕ} {x : K} (hx : x ∉ annSet K L R j) (v : K → ℝ) :
    cut (annulus d L R j) v x = 0 :=
  Set.indicator_of_notMem (s := {x : K | pos x ∈ annulus d L R j})
    (fun h => hx (mem_annSet.2 h)) _

lemma finite_support_cut (L R j : ℕ) (v : K → ℝ) :
    (Function.support (cut (annulus d L R j) v)).Finite := by
  refine (annSet K L R j).finite_toSet.subset fun x hx => ?_
  by_contra h
  exact hx (cut_apply_of_notMem h v)

lemma tsum_mul_cut (L R j : ℕ) (c v : K → ℝ) :
    ∑' y : K, c y * cut (annulus d L R j) v y = ∑ y ∈ annSet K L R j, c y * v y := by
  rw [tsum_eq_sum (s := annSet K L R j)]
  · exact Finset.sum_congr rfl fun y hy => by rw [cut_apply_of_mem (mem_annSet.1 hy)]
  · intro y hy
    rw [cut_apply_of_notMem hy, mul_zero]

/-! ### Scales -/

lemma one_le_tau {R : ℕ} (hR : 1 ≤ R) : 1 ≤ tau R :=
  Real.one_le_rpow (by exact_mod_cast hR) (by norm_num)

lemma scale_eq_tau_pow {R : ℕ} (hR : 1 ≤ R) : scale R = tau R ^ 7 := by
  have h8 : tau R ^ 8 = R := by
    unfold tau
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have h0 : tau R ≠ 0 := (lt_of_lt_of_le one_pos (one_le_tau hR)).ne'
  unfold scale
  rw [div_eq_iff h0, ← h8]
  ring

lemma one_le_scale {R : ℕ} (hR : 1 ≤ R) : 1 ≤ scale R := by
  rw [scale_eq_tau_pow hR]
  exact one_le_pow₀ (one_le_tau hR)

/-! ### Lattice sums and the weight -/

/-- The row sums of a Gaussian over any finite set of vertices of the component. -/
lemma sum_gauss_le (hG : GaussSumsPiece) (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ (ω : Configuration d) (K : OpenComponent ω) (S : Finset K) (s : ℝ),
      1 ≤ s → ∀ z : Rd d,
        ∑ y ∈ S, Real.exp (-(‖z - pos y‖ ^ 2 / (c * s ^ 2))) ≤ B * s ^ d := by
  obtain ⟨B, hB, h⟩ := hG d hd c hc
  refine ⟨B, hB, fun ω K S s hs z => ?_⟩
  obtain ⟨⟨hsum, hle⟩, -⟩ := h s hs z
  refine le_trans ?_ hle
  have h1 : ∑ y ∈ S, Real.exp (-(‖z - pos y‖ ^ 2 / (c * s ^ 2)))
      = ∑ y ∈ S.image (fun y : K => y.val),
          Real.exp (-(‖z - latticeEuclideanEmbedding y‖ ^ 2 / (c * s ^ 2))) := by
    rw [Finset.sum_image (fun a _ b _ h => Subtype.val_injective h)]
    rfl
  rw [h1]
  exact hsum.sum_le_tsum _ fun _ _ => Real.exp_nonneg _

/-- The ratio of the weight at two points is absorbed by a Gaussian. -/
lemma weight_gauss {Φ : Rd d → ℝ} {Cw : ℝ} {L R : ℕ} (hW : WeightAt Φ Cw L R) (hR : 1 ≤ R)
    {c : ℝ} (hc : 0 < c) {x y : Rd d} (hx : x ∈ annulus d L R 4) (hy : y ∈ annulus d L R 4) :
    Real.exp (Φ x) * Real.exp (-(‖x - y‖ ^ 2 / (c * scale R ^ 2))) ≤
      Real.exp (c * Cw ^ 2 / 2) *
        Real.exp (-(‖x - y‖ ^ 2 / (2 * c * scale R ^ 2))) * Real.exp (Φ y) := by
  have hs : 0 < scale R := lt_of_lt_of_le one_pos (one_le_scale hR)
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : Φ x - Φ y ≤ Cw * (‖x - y‖ / scale R) := by
    have := (le_abs_self _).trans (hW.lip x hx y hy)
    rwa [mul_div_assoc] at this
  set a : ℝ := ‖x - y‖ / scale R with ha
  have h2 : ‖x - y‖ ^ 2 / (c * scale R ^ 2) = a ^ 2 / c := by
    rw [ha]; field_simp
  have h3 : ‖x - y‖ ^ 2 / (2 * c * scale R ^ 2) = a ^ 2 / c / 2 := by
    rw [ha]; field_simp
  have h4 : Cw * a ≤ a ^ 2 / c / 2 + c * Cw ^ 2 / 2 := by
    have h5 : a ^ 2 / c / 2 + c * Cw ^ 2 / 2 - Cw * a = (a - c * Cw) ^ 2 / (2 * c) := by
      field_simp
      ring
    have h6 : 0 ≤ (a - c * Cw) ^ 2 / (2 * c) := by positivity
    linarith
  rw [h2, h3]
  linarith

/-! ### Finite `ℓ²` norms -/

/-- The restriction of `f` to a finite set, as a vector. -/
def finVec (T : Finset K) (f : K → ℝ) : EuclideanSpace ℝ T := WithLp.toLp 2 (fun x : T => f x.1)

lemma norm_finVec (T : Finset K) (f : K → ℝ) :
    ‖finVec T f‖ = Real.sqrt (∑ x ∈ T, f x ^ 2) := by
  rw [EuclideanSpace.norm_eq, ← Finset.sum_coe_sort T (fun x => f x ^ 2)]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  rfl

lemma finVec_add (T : Finset K) (f g : K → ℝ) :
    finVec T (fun x => f x + g x) = finVec T f + finVec T g := rfl

lemma finVec_sub (T : Finset K) (f g : K → ℝ) :
    finVec T (fun x => f x - g x) = finVec T f - finVec T g := rfl

lemma finVec_smul (T : Finset K) (r : ℝ) (f : K → ℝ) :
    finVec T (fun x => r * f x) = r • finVec T f := rfl

/-- An integral of functions, coordinate by coordinate, is bounded in norm. -/
lemma norm_finVec_integral_le (T : Finset K) (F : ℝ → K → ℝ) (G : K → ℝ) {a b B : ℝ}
    (hab : a ≤ b) (hF : ∀ x ∈ T, ContinuousOn (fun t => F t x) (Set.Icc a b))
    (hG : ∀ x ∈ T, G x = ∫ t in a..b, F t x)
    (hB : ∀ t ∈ Set.Icc a b, ‖finVec T (F t)‖ ≤ B) : ‖finVec T G‖ ≤ B * (b - a) := by
  have hcont : ContinuousOn (fun t => finVec T (F t)) (Set.Icc a b) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun x => hF x.1 x.2)
  have hint : IntervalIntegrable (fun t => finVec T (F t)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le hab]
  have h1 : finVec T G = ∫ t in a..b, finVec T (F t) := by
    refine PiLp.ext fun x => ?_
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) x).intervalIntegral_comp_comm hint
    exact (hG x.1 x.2).trans h2
  rw [h1]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) fun t ht => ?_).trans
    (le_of_eq ?_)
  · rw [Set.uIoc_of_le hab] at ht
    exact hB t (Set.Ioc_subset_Icc_self ht)
  · rw [abs_of_nonneg (by linarith)]

/-! ### The heat flow -/

/-- The increment of the heat flow is the time integral of the flow of `Δg`. -/
lemma heat_increment (hS : SemigroupPiece) (hd : 2 ≤ d) (g : K → ℝ)
    (hg : (Function.support g).Finite) (x : K) :
    ContinuousOn (fun u => heatOp K u (componentLaplacian K g) x) (Set.Ici 0) ∧
      heatOp K 0 g x = g x ∧
      ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        heatOp K b g x - heatOp K a g x = ∫ u in a..b, heatOp K u (componentLaplacian K g) x := by
  obtain ⟨A, hA, hexp⟩ := hS d hd ω K
  have hmem : Memℓp g 2 := memℓp_gen (summable_of_hasFiniteSupport
    (hg.subset fun y hy => by
      contrapose! hy
      have h0 : g y = 0 := by simpa using hy
      simp [h0]))
  set G : lp (fun _ : K => ℝ) 2 := ⟨g, hmem⟩ with hGdef
  have hAG : ((A G : lp (fun _ : K => ℝ) 2) : K → ℝ) = componentLaplacian K g :=
    funext fun y => hA G y
  set ev : lp (fun _ : K => ℝ) 2 →L[ℝ] ℝ := innerSL ℝ (lp.single 2 x (1 : ℝ)) with hev
  have hev_apply : ∀ f : lp (fun _ : K => ℝ) 2, ev f = (f : K → ℝ) x := by
    intro f
    rw [hev, innerSL_apply_apply, lp.inner_single_left, RCLike.inner_apply, conj_trivial, mul_one]
  have hop : ∀ t : ℝ, 0 ≤ t → ∀ f : lp (fun _ : K => ℝ) 2,
      heatOp K t (f : K → ℝ) x = ev (NormedSpace.exp (t • A) f) := by
    intro t ht f
    rw [hev_apply]
    exact (hexp t ht f x).tsum_eq
  have hderiv : ∀ (f : lp (fun _ : K => ℝ) 2) (u : ℝ),
      HasDerivAt (fun t => ev (NormedSpace.exp (t • A) f))
        (ev (NormedSpace.exp (u • A) (A f))) u := by
    intro f u
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) A u).clm_apply (hasDerivAt_const u f)
    rw [map_zero, add_zero] at h1
    exact ev.hasFDerivAt.comp_hasDerivAt u h1
  have hcont : Continuous (fun u : ℝ => ev (NormedSpace.exp (u • A) (A G))) :=
    continuous_iff_continuousAt.2 fun u => (hderiv (A G) u).continuousAt
  have hΔ : ∀ u : ℝ, 0 ≤ u →
      heatOp K u (componentLaplacian K g) x = ev (NormedSpace.exp (u • A) (A G)) := by
    intro u hu
    rw [← hAG]
    exact hop u hu (A G)
  refine ⟨hcont.continuousOn.congr fun u hu => hΔ u hu, ?_, fun a b ha hab => ?_⟩
  · have h1 := hop 0 le_rfl G
    have h2 : (0 : ℝ) • A = 0 := by
      ext f y
      simp
    have h3 : NormedSpace.exp ((0 : ℝ) • A) G = G := by
      rw [h2, NormedSpace.exp_zero]
      rfl
    rw [h3, hev_apply] at h1
    exact h1
  · have h1 : heatOp K b g x = ev (NormedSpace.exp (b • A) G) := hop b (ha.trans hab) G
    have h2 : heatOp K a g x = ev (NormedSpace.exp (a • A) G) := hop a ha G
    rw [h1, h2, ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv G u)
      (hcont.intervalIntegrable a b)]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hab] at hu
    exact (hΔ u (ha.trans hu.1)).symm

/-- The same increment, in the finite `ℓ²` norm with a weight. -/
lemma norm_heat_increment (hS : SemigroupPiece) (hd : 2 ≤ d) (T : Finset K) (w g : K → ℝ)
    (hg : (Function.support g).Finite) {a b B : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hB : ∀ u ∈ Set.Icc a b,
      ‖finVec T (fun x => w x * heatOp K u (componentLaplacian K g) x)‖ ≤ B) :
    ‖finVec T (fun x => w x * (heatOp K b g x - heatOp K a g x))‖ ≤ B * (b - a) := by
  refine norm_finVec_integral_le T
    (fun u x => w x * heatOp K u (componentLaplacian K g) x) _ hab (fun x _ => ?_)
    (fun x _ => ?_) hB
  · exact continuousOn_const.mul ((heat_increment hS hd g hg x).1.mono
      fun u hu => ha.trans hu.1)
  · rw [intervalIntegral.integral_const_mul, (heat_increment hS hd g hg x).2.2 a b ha hab]

/-! ### The Gaussian in time, and translates -/

lemma continuousOn_gauss (κ : ℝ) (hκ : 0 < κ) (w : Rd d) :
    ContinuousOn (fun t => gaussianHeatD d (2 * κ) t w) (Set.Ioi 0) := by
  unfold gaussianHeatD
  intro t ht
  have ht' : (0 : ℝ) < t := ht
  have h1 : 2 * Real.pi * (2 * κ) * t ≠ 0 := by
    have := Real.pi_pos
    positivity
  have h2 : 2 * (2 * κ) * t ≠ 0 := by positivity
  refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ ?_)
  · exact ContinuousAt.rpow_const (by fun_prop) (Or.inl h1)
  · exact Real.continuous_exp.continuousAt.comp
      ((continuousAt_const.div (by fun_prop) h2).neg)

/-- A finite combination of translates, and its derivatives. -/
lemma iteratedFDeriv_sum_translate {ι : Type*} (S : Finset ι) (c : ι → ℝ) (a : ι → Rd d)
    (k : Rd d → ℝ) (hk : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) k) (j : ℕ) (x : Rd d) :
    iteratedFDeriv ℝ j (fun z => ∑ y ∈ S, c y * k (z - a y)) x
      = ∑ y ∈ S, c y • iteratedFDeriv ℝ j k (x - a y) := by
  have hj : ((j : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.2 le_top
  have h1 : ∀ y, ContDiff ℝ j (fun z => k (z - a y)) := fun y =>
    (hk.comp (contDiff_id.sub contDiff_const)).of_le hj
  have h2 : ∀ y ∈ S, ContDiff ℝ j (fun z => c y * k (z - a y)) := fun y _ =>
    contDiff_const.mul (h1 y)
  rw [iteratedFDeriv_sum h2, Finset.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h3 : (fun z => c y * k (z - a y)) = fun z => c y • k (z - a y) := by
    funext z; rw [smul_eq_mul]
  rw [h3, iteratedFDeriv_const_smul_apply' (h1 y).contDiffAt, iteratedFDeriv_comp_sub]

lemma laplacian_sum_translate {ι : Type*} (S : Finset ι) (c : ι → ℝ) (a : ι → Rd d)
    (k : Rd d → ℝ) (hk : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) k) (x : Rd d) :
    Δ (fun z => ∑ y ∈ S, c y * k (z - a y)) x = ∑ y ∈ S, c y * Δ k (x - a y) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin d) ℝ),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis k
      (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [iteratedFDeriv_sum_translate S c a k hk, sum_apply,
    smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-! ### The smoothed function -/

/-- `t ↦ G_t v_R(z)` is continuous for positive times. -/
lemma continuousOn_gaussOp (θ : ℝ) {κ : ℝ} (hκ : 0 < κ) (L R : ℕ) (v : K → ℝ) (z : Rd d) :
    ContinuousOn (fun t => gaussOp K θ κ t (cut (annulus d L R 4) v) z) (Set.Ioi 0) := by
  have h : (fun t => gaussOp K θ κ t (cut (annulus d L R 4) v) z)
      = fun t => θ⁻¹ * ∑ y ∈ annSet K L R 4, gaussianHeatD d (2 * κ) t (z - pos y) * v y := by
    funext t
    unfold gaussOp
    rw [tsum_mul_cut]
  rw [h]
  exact continuousOn_const.mul (continuousOn_finsetSum _ fun y _ =>
    (continuousOn_gauss κ hκ _).mul continuousOn_const)

/-- `U` is the time average of `G_t v_R`. -/
lemma smoothU_eq_average (θ : ℝ) {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s) (L R : ℕ) (v : K → ℝ)
    (z : Rd d) :
    smoothU K θ κ s (cut (annulus d L R 4) v) z
      = (s ^ 2)⁻¹ * ∫ t in s ^ 2..2 * s ^ 2, gaussOp K θ κ t (cut (annulus d L R 4) v) z := by
  have hs2 : 0 < s ^ 2 := by positivity
  have hint : ∀ y : K, IntervalIntegrable
      (fun t => gaussianHeatD d (2 * κ) t (z - pos y) * v y) volume (s ^ 2) (2 * s ^ 2) := by
    intro y
    refine ContinuousOn.intervalIntegrable
      (((continuousOn_gauss κ hκ _).mul continuousOn_const).mono fun t ht => ?_)
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact lt_of_lt_of_le hs2 ht.1
  have h1 : (fun t => gaussOp K θ κ t (cut (annulus d L R 4) v) z)
      = fun t => θ⁻¹ * ∑ y ∈ annSet K L R 4, gaussianHeatD d (2 * κ) t (z - pos y) * v y := by
    funext t
    unfold gaussOp
    rw [tsum_mul_cut]
  rw [h1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun y _ => hint y)]
  unfold smoothU
  rw [tsum_mul_cut, ← mul_assoc, mul_comm (s ^ 2)⁻¹, mul_assoc,
    Finset.mul_sum (a := (s ^ 2)⁻¹)]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold avgKernel
  rw [intervalIntegral.integral_mul_const]
  ring

/-! ### The two error terms of the scales -/

/-- `s^{-1/2} ≤ τ^{-1}`. -/
lemma scale_rpow_neg_half_le {R : ℕ} (hR : 1 ≤ R) :
    scale R ^ (-(1 / 2) : ℝ) ≤ (tau R)⁻¹ := by
  have ht := one_le_tau hR
  have ht0 : 0 < tau R := lt_of_lt_of_le one_pos ht
  rw [scale_eq_tau_pow hR, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)

/-- `s² e^{-cτ²} ≤ M τ^{-1}`. -/
lemma scale_sq_exp_le {c : ℝ} (hc : 0 < c) :
    ∃ M : ℝ, 0 < M ∧ ∀ R : ℕ, 1 ≤ R →
      scale R ^ 2 * Real.exp (-c * tau R ^ 2) ≤ M * (tau R)⁻¹ := by
  refine ⟨(Nat.factorial 8 : ℝ) / c ^ 8, by positivity, fun R hR => ?_⟩
  have ht := one_le_tau hR
  have ht0 : 0 < tau R := lt_of_lt_of_le one_pos ht
  have h1 := Real.pow_div_factorial_le_exp (c * tau R ^ 2) (by positivity) 8
  rw [div_le_iff₀ (by positivity), mul_pow, ← pow_mul] at h1
  have h2 : tau R ^ 15 ≤ tau R ^ (2 * 8) := pow_le_pow_right₀ ht (by norm_num)
  have h3 : c ^ 8 * tau R ^ 15 ≤ Real.exp (c * tau R ^ 2) * (Nat.factorial 8 : ℝ) :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
  rw [scale_eq_tau_pow hR, ← pow_mul, neg_mul, Real.exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  refine le_trans (le_of_eq (by ring)) (h3.trans (le_of_eq (by ring)))

end RigidityAllD
