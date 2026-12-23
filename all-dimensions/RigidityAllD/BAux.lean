/- Shared lemmas for the weight: second derivatives along a line, derivatives after an affine map,
powers of the radius, and elementary facts on the wells. -/
import RigidityAllD.StatementsB

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Metric
open scoped BigOperators Topology ContDiff Laplacian

namespace RigidityAllD

variable {d : ℕ}

lemma two_le_smooth : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)

/-! ## Second derivatives along a line -/

lemma line_hasDerivAt (x u : Rd d) (t : ℝ) : HasDerivAt (fun t : ℝ => x + t • u) u t := by
  simpa using ((hasDerivAt_id t).smul_const u).const_add x

lemma D2_eq_fderiv (f : Rd d → ℝ) (y u v : Rd d) :
    D2 f y u v = fderiv ℝ (fderiv ℝ f) y u v := by
  unfold D2
  rw [iteratedFDeriv_two_apply]
  simp

lemma D2_of_line {f : Rd d → ℝ} (hf : ContDiff ℝ 2 f) (x u : Rd d) {g : ℝ → ℝ} {c : ℝ}
    (h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (x + t • u)) (g t) t) (h2 : HasDerivAt g c 0) :
    D2 f x u u = c := by
  have hg : g = fun t : ℝ => fderiv ℝ f (x + t • u) u := by
    funext t
    exact (h1 t).unique (((hf.differentiable (by norm_num)) (x + t • u)).hasFDerivAt.comp_hasDerivAt
      t (line_hasDerivAt x u t))
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h3 : HasDerivAt g (fderiv ℝ (fderiv ℝ f) x u u) 0 := by
    rw [hg]
    have h4 := (hd (x + (0 : ℝ) • u)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (line_hasDerivAt x u 0)
    have h5 := h4.clm_apply (hasDerivAt_const (0 : ℝ) u)
    simpa using h5
  rw [D2_eq_fderiv]
  exact h3.unique h2

lemma norm_add_smul_sq_line (x u : Rd d) (t : ℝ) :
    ‖x + t • u‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * inner ℝ x u + t ^ 2 * ‖u‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

lemma bessel_two {x u v : Rd d} (h : OrthoPair u v) :
    (inner ℝ x u : ℝ) ^ 2 + (inner ℝ x v : ℝ) ^ 2 ≤ ‖x‖ ^ 2 := by
  obtain ⟨hu, hv, huv⟩ := h
  have hvu : (inner ℝ v u : ℝ) = 0 := by rw [real_inner_comm]; exact huv
  have huu : (inner ℝ u u : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hvv : (inner ℝ v v : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  set a : ℝ := inner ℝ x u with ha
  set b : ℝ := inner ℝ x v with hb
  have key : (inner ℝ (x - a • u - b • v) (x - a • u - b • v) : ℝ) = ‖x‖ ^ 2 - a ^ 2 - b ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      huu, hvv, huv, hvu, real_inner_comm x u, real_inner_comm x v, ← ha, ← hb,
      real_inner_self_eq_norm_sq x]
    ring
  have := real_inner_self_nonneg (x := x - a • u - b • v)
  rw [key] at this
  linarith

/-! ## Derivatives after an affine map -/

lemma norm_iteratedFDeriv_comp_affine {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E → ℝ} {s : Set E} (hs : IsOpen s)
    (hg : ContDiffOn ℝ ∞ g s) (ι : G →L[ℝ] E) (c : E) {x : G} (hx : c + ι x ∈ s) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => g (c + ι y)) x‖ ≤
      ‖iteratedFDeriv ℝ j g (c + ι x)‖ * ‖ι‖ ^ j := by
  set h : E → ℝ := fun z => g (c + z) with hh
  set s' : Set E := (fun z => c + z) ⁻¹' s with hs'
  have hs'o : IsOpen s' := hs.preimage (by fun_prop)
  have hcd : ContDiffOn ℝ ∞ h s' :=
    hg.comp (contDiff_const.add contDiff_id).contDiffOn (fun z hz => hz)
  have hpre : IsOpen (ι ⁻¹' s') := hs'o.preimage ι.continuous
  have key := ι.iteratedFDerivWithin_comp_right hcd hs'o.uniqueDiffOn hpre.uniqueDiffOn
    (x := x) hx (i := j) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen j hpre hx,
    iteratedFDerivWithin_of_isOpen j hs'o (show ι x ∈ s' from hx)] at key
  have e : (fun y => g (c + ι y)) = h ∘ ι := rfl
  rw [e, key, hh, iteratedFDeriv_comp_add_left]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp

/-! ## The radius -/

lemma radius_sq (L : ℕ) (x : Rd d) : radius L x ^ 2 = (L : ℝ) ^ 2 + ‖x‖ ^ 2 := by
  unfold radius
  rw [Real.sq_sqrt]
  positivity

lemma radius_nonneg' (L : ℕ) (x : Rd d) : 0 ≤ radius L x := Real.sqrt_nonneg _

lemma natCast_le_radius (L : ℕ) (x : Rd d) : (L : ℝ) ≤ radius L x :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])

lemma weight_norm_le_radius (L : ℕ) (x : Rd d) : ‖x‖ ≤ radius L x :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (L : ℝ)])

lemma radius_pos {L : ℕ} (hL : 1 ≤ L) (x : Rd d) : 0 < radius L x := by
  have : (1 : ℝ) ≤ L := by exact_mod_cast hL
  linarith [natCast_le_radius L x]

lemma weight_radius_le_add (L : ℕ) (x y : Rd d) : radius L y ≤ radius L x + ‖y - x‖ := by
  have h1 : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
    have := norm_add_le x (y - x)
    simpa using this
  have h2 := weight_norm_le_radius L x
  refine (sq_le_sq₀ (radius_nonneg' L y)
    (add_nonneg (radius_nonneg' L x) (norm_nonneg _))).1 ?_
  rw [radius_sq, add_sq, radius_sq]
  have h3 : ‖y‖ ^ 2 ≤ (‖x‖ + ‖y - x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (y - x))]

lemma radius_rpow (L : ℕ) (β : ℝ) (x : Rd d) :
    radius L x ^ β = ((L : ℝ) ^ 2 + ‖x‖ ^ 2) ^ (β / 2) := by
  unfold radius
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  ring_nf

lemma sq_add_pos {L : ℕ} (hL : 1 ≤ L) (x : Rd d) : 0 < (L : ℝ) ^ 2 + ‖x‖ ^ 2 := by
  have : (0 : ℝ) < L := by exact_mod_cast hL
  have := pow_pos this 2
  nlinarith [sq_nonneg ‖x‖]

lemma contDiff_radius_rpow {L : ℕ} (hL : 1 ≤ L) (β : ℝ) :
    ContDiff ℝ ∞ (fun x : Rd d => radius L x ^ β) := by
  simp_rw [radius_rpow]
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne
    (fun x => (sq_add_pos hL x).ne')

lemma contDiff_radius {L : ℕ} (hL : 1 ≤ L) : ContDiff ℝ ∞ (fun x : Rd d => radius L x) := by
  have := contDiff_radius_rpow (d := d) hL 1
  simpa using this

/-- Derivative bounds for powers of the radius, by homogeneity in `(L, x)`. -/
lemma radius_rpow_bound (d : ℕ) (β : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ x : Rd d,
    ∀ j : ℕ, j ≤ 4 →
      ‖iteratedFDeriv ℝ j (fun x : Rd d => radius L x ^ β) x‖ ≤ C * radius L x ^ (β - j) := by
  set g : WithLp 2 (ℝ × Rd d) → ℝ := fun z => ‖z‖ ^ β with hg
  set s : Set (WithLp 2 (ℝ × Rd d)) := {z | z ≠ 0} with hs
  have hso : IsOpen s := isOpen_ne
  have hcd : ContDiffOn ℝ ∞ g s := by
    refine (contDiffOn_id.norm ℝ (fun z hz => hz)).rpow_const_of_ne (fun z hz => ?_)
    exact norm_ne_zero_iff.2 hz
  have hbd : ∀ j : ℕ, ∃ C, ∀ z ∈ sphere (0 : WithLp 2 (ℝ × Rd d)) 1,
      ‖iteratedFDeriv ℝ j g z‖ ≤ C := by
    intro j
    refine (isCompact_sphere _ _).exists_bound_of_continuousOn ?_
    have hsub : sphere (0 : WithLp 2 (ℝ × Rd d)) 1 ⊆ s := by
      intro z hz h0
      rw [h0] at hz
      simp at hz
    have h1 := hcd.continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top)
      hso.uniqueDiffOn
    exact (h1.congr (fun z hz => (iteratedFDerivWithin_of_isOpen j hso hz).symm)).mono hsub
  choose C hC using hbd
  refine ⟨∑ j ∈ Finset.range 5, max (C j) 0 + 1, ?_, ?_⟩
  · have : 0 ≤ ∑ j ∈ Finset.range 5, max (C j) 0 :=
      Finset.sum_nonneg (fun j _ => le_max_right _ _)
    linarith
  intro L hL x j hj
  set ι : Rd d →L[ℝ] WithLp 2 (ℝ × Rd d) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Rd d)).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.inr ℝ ℝ (Rd d)) with hι
  set c : WithLp 2 (ℝ × Rd d) := WithLp.toLp 2 ((L : ℝ), 0) with hc
  have hnorm : ∀ y : Rd d, ‖c + ι y‖ = radius L y := by
    intro y
    have h2 : ‖c + ι y‖ ^ 2 = radius L y ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, radius_sq]
      simp [hc, hι]
    exact (sq_eq_sq₀ (norm_nonneg _) (radius_nonneg' L y)).1 h2
  have hιn : ‖ι‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => ?_)
    have h2 : ‖ι y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [hι]
    rw [one_mul, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2]
  set R := radius L x with hR
  have hR0 : 0 < R := radius_pos hL x
  have hmem : c + ι x ∈ s := by
    intro h0
    have := hnorm x
    rw [h0, norm_zero] at this
    linarith
  have e : (fun y : Rd d => radius L y ^ β) = fun y => g (c + ι y) := by
    funext y
    simp only [hg, hnorm]
  rw [e]
  refine (norm_iteratedFDeriv_comp_affine hso hcd ι c hmem j).trans ?_
  have hsmall : ‖iteratedFDeriv ℝ j g (c + ι x)‖ * ‖ι‖ ^ j ≤ ‖iteratedFDeriv ℝ j g (c + ι x)‖ :=
    mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hιn)
  refine hsmall.trans ?_
  set w := c + ι x with hw
  have hwn : ‖w‖ = R := hnorm x
  set κ : WithLp 2 (ℝ × Rd d) →L[ℝ] WithLp 2 (ℝ × Rd d) :=
    R⁻¹ • ContinuousLinearMap.id ℝ _ with hκ
  have hκn : ‖κ‖ ≤ R⁻¹ := by
    rw [hκ, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR0.le)]
    exact mul_le_of_le_one_right (inv_nonneg.2 hR0.le) ContinuousLinearMap.norm_id_le
  have hu : ‖(0 : WithLp 2 (ℝ × Rd d)) + κ w‖ = 1 := by
    rw [zero_add, hκ]
    simp [norm_smul, hwn, abs_of_pos hR0, hR0.ne']
  have hus : (0 : WithLp 2 (ℝ × Rd d)) + κ w ∈ s := by
    intro h0
    rw [h0, norm_zero] at hu
    exact zero_ne_one hu
  have hhom : g =ᶠ[𝓝 w] (R ^ β) • (fun z => g (0 + κ z)) := by
    refine Eventually.of_forall (fun z => ?_)
    have h1 : ‖κ z‖ = R⁻¹ * ‖z‖ := by
      simp [hκ, norm_smul, abs_of_pos hR0]
    simp only [Pi.smul_apply, zero_add, smul_eq_mul, hg, h1]
    rw [Real.mul_rpow (inv_nonneg.2 hR0.le) (norm_nonneg _), Real.inv_rpow hR0.le,
      mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hR0 β).ne']
  have hat : ContDiffAt ℝ j (fun z => g (0 + κ z)) w := by
    have h1 : ContDiffAt ℝ j g (0 + κ w) :=
      (hcd.contDiffAt (hso.mem_nhds hus)).of_le (by exact_mod_cast le_top)
    exact h1.comp w (contDiff_const.add κ.contDiff).contDiffAt
  rw [(hhom.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_const_smul_apply hat, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hR0.le β)]
  have h2 := norm_iteratedFDeriv_comp_affine hso hcd κ 0 hus j
  have h3 : ‖iteratedFDeriv ℝ j g (0 + κ w)‖ ≤ C j := hC j _ (by simpa using hu)
  have h4 : C j ≤ ∑ i ∈ Finset.range 5, max (C i) 0 + 1 := by
    have h5 : max (C j) 0 ≤ ∑ i ∈ Finset.range 5, max (C i) 0 :=
      Finset.single_le_sum (f := fun i => max (C i) 0) (fun i _ => le_max_right _ _)
        (Finset.mem_range.2 (by omega))
    linarith [le_max_left (C j) 0]
  calc R ^ β * ‖iteratedFDeriv ℝ j (fun z => g (0 + κ z)) w‖
      ≤ R ^ β * ((∑ i ∈ Finset.range 5, max (C i) 0 + 1) * (R⁻¹) ^ j) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) (Real.rpow_nonneg hR0.le β)
        exact mul_le_mul (h3.trans h4) (pow_le_pow_left₀ (norm_nonneg _) hκn j)
          (pow_nonneg (norm_nonneg _) _) (le_trans (norm_nonneg _) (h3.trans h4))
    _ = (∑ i ∈ Finset.range 5, max (C i) 0 + 1) * R ^ (β - j) := by
        rw [Real.rpow_sub hR0, Real.rpow_natCast, inv_pow]
        ring

/-- Powers of two comparable radii. -/
lemma rpow_comparable {r s β : ℝ} (hr : 0 < r) (h1 : r / 2 ≤ s) (h2 : s ≤ 2 * r)
    (hβ : -4 ≤ β) (hβ1 : β ≤ 1) : s ^ β ≤ 16 * r ^ β := by
  have hs : 0 < s := lt_of_lt_of_le (by positivity) h1
  have hrβ := Real.rpow_nonneg hr.le β
  rcases le_or_gt 0 β with h | h
  · have h3 : s ^ β ≤ (2 * r) ^ β := Real.rpow_le_rpow hs.le h2 h
    have h4 : (2 : ℝ) ^ β ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1
    rw [Real.rpow_one] at h4
    rw [Real.mul_rpow (by norm_num) hr.le] at h3
    nlinarith
  · have h3 : s ^ β ≤ (r / 2) ^ β := Real.rpow_le_rpow_of_nonpos (by positivity) h1 h.le
    have h4 : (r / 2) ^ β = (2 : ℝ) ^ (-β) * r ^ β := by
      rw [Real.div_rpow hr.le (by norm_num), Real.rpow_neg (by norm_num)]
      ring
    have h5 : (2 : ℝ) ^ (-β) ≤ (2 : ℝ) ^ (4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h6 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
    rw [h6] at h5
    rw [h4] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right h5 hrβ)

/-! ## The two basis vectors and `x_⊥` -/

lemma norm_basis {i : ℕ} (h : i < d) : ‖basis d i‖ = 1 := by
  have e : basis d i = EuclideanSpace.single ⟨i, h⟩ (1 : ℝ) := by
    ext j
    simp [basis, Fin.ext_iff]
  rw [e]
  simp

lemma inner_basis_self {i : ℕ} (h : i < d) : (inner ℝ (basis d i) (basis d i) : ℝ) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_basis h]
  norm_num

lemma inner_basis_zero_one (hd : 2 ≤ d) : (inner ℝ (basis d 0) (basis d 1) : ℝ) = 0 := by
  have e : ∀ (i : ℕ) (h : i < d), basis d i = EuclideanSpace.single ⟨i, h⟩ (1 : ℝ) := by
    intro i h
    ext j
    simp [basis, Fin.ext_iff]
  rw [e 0 (by omega), e 1 (by omega), EuclideanSpace.inner_single_left]
  simp

lemma inner_basis_perp (hd : 1 ≤ d) (x : Rd d) : (inner ℝ (basis d 0) (perp x) : ℝ) = 0 := by
  unfold perp
  rw [inner_sub_right, real_inner_smul_right, inner_basis_self (by omega)]
  ring

lemma norm_sq_eq_perp (hd : 1 ≤ d) (x : Rd d) :
    ‖x‖ ^ 2 = (inner ℝ (basis d 0) x : ℝ) ^ 2 + ‖perp x‖ ^ 2 := by
  have h : x = perp x + (inner ℝ (basis d 0) x : ℝ) • basis d 0 := by
    unfold perp
    abel
  have h0 : (inner ℝ (perp x) ((inner ℝ (basis d 0) x : ℝ) • basis d 0) : ℝ) = 0 := by
    rw [real_inner_smul_right, real_inner_comm (basis d 0) (perp x), inner_basis_perp hd, mul_zero]
  have h2 := norm_add_sq_real (perp x) ((inner ℝ (basis d 0) x : ℝ) • basis d 0)
  rw [← h, h0, norm_smul, norm_basis (show 0 < d by omega), mul_one, Real.norm_eq_abs,
    sq_abs] at h2
  linarith

lemma perp_sub_basis (hd : 1 ≤ d) (x : Rd d) (t : ℝ) : perp (x - t • basis d 0) = perp x := by
  unfold perp
  rw [inner_sub_right, real_inner_smul_right, inner_basis_self (show 0 < d by omega), mul_one,
    sub_smul]
  abel

/-- Moving away from the axis at fixed first coordinate moves away from every point of the axis. -/
lemma norm_sub_basis_le (hd : 1 ≤ d) {x y : Rd d}
    (h1 : (inner ℝ (basis d 0) x : ℝ) = inner ℝ (basis d 0) y) (h2 : ‖perp x‖ ≤ ‖perp y‖)
    (t : ℝ) : ‖x - t • basis d 0‖ ≤ ‖y - t • basis d 0‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eq_perp hd (x - _), norm_sq_eq_perp hd (y - _), perp_sub_basis hd,
    perp_sub_basis hd, inner_sub_right, inner_sub_right, h1]
  exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) h2 2)

/-! ## The wells -/

lemma cutoffEta_eq_zero {y : Rd d} (h : 1 / 8 ≤ ‖y‖) : cutoffEta y = 0 := by
  unfold cutoffEta
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

lemma well_eq_zero (ε : ℝ) {y : Rd d} (h : 1 / 8 ≤ ‖y‖) : well ε y = 0 := by
  unfold well
  rw [cutoffEta_eq_zero h]
  ring

lemma wellAt_support (hd : 1 ≤ d) (ε : ℝ) {T : ℕ} (hT : 0 < T) {x : Rd d}
    (h : wellAt ε T x ≠ 0) : 7 / 8 * (T : ℝ) < ‖x‖ ∧ ‖x‖ < 9 / 8 * (T : ℝ) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have h1 : ‖(T : ℝ)⁻¹ • (x - (T : ℝ) • basis d 0)‖ < 1 / 8 := by
    by_contra h2
    exact h (by rw [wellAt, well_eq_zero ε (not_lt.1 h2), mul_zero])
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hT0.le), inv_mul_lt_iff₀ hT0] at h1
  have h3 : ‖(T : ℝ) • basis d 0‖ = T := by
    rw [norm_smul, norm_basis (show 0 < d by omega), Real.norm_of_nonneg hT0.le, mul_one]
  have h4 := norm_sub_norm_le x ((T : ℝ) • basis d 0)
  have h5 := norm_sub_norm_le ((T : ℝ) • basis d 0) x
  rw [norm_sub_rev] at h5
  rw [h3] at h4 h5
  constructor <;> linarith

lemma summable_wellAt (hd : 1 ≤ d) (ε : ℝ) {L : ℕ} (hL : 1 ≤ L) (x : Rd d) :
    Summable (fun k : ℕ => wellAt ε (16 * L * 2 ^ k) x) := by
  refine summable_of_ne_finset_zero (s := Finset.range (⌈‖x‖⌉₊ + 1)) (fun k hk => ?_)
  by_contra h
  have hT : 0 < 16 * L * 2 ^ k := by positivity
  have h1 := (wellAt_support hd ε hT h).1
  have h2 : ‖x‖ ≤ (k : ℝ) := by
    have h3 : ⌈‖x‖⌉₊ ≤ k := by
      rw [Finset.mem_range] at hk
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h3)
  have h4 : 16 * k ≤ 16 * L * 2 ^ k :=
    Nat.mul_le_mul (by omega) (Nat.lt_two_pow_self).le
  have h5 : (16 : ℝ) * k ≤ ((16 * L * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast h4
  have h6 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  linarith

lemma phi_eq (P : WeightParams) (L : ℕ) (x : Rd d) :
    phi P L x = radPow L x + P.μ * ∑' k : ℕ, wellAt P.ε (16 * L * 2 ^ k) x := rfl

lemma isDyadic_one_le {L : ℕ} (h : IsDyadic L) : 1 ≤ L := by
  obtain ⟨k, rfl⟩ := h
  exact Nat.one_le_two_pow

/-- `φ` is smooth, from its local form. -/
lemma contDiff_phi_of (hW : PWell) (hR : PRadius) (hL : PPhiLocal) (hd : 1 ≤ d)
    (P : WeightParams) (hε : 0 < P.ε) (hε' : P.ε < 1 / 32) {L : ℕ} (hLd : IsDyadic L) :
    ContDiff ℝ ∞ (phi (d := d) P L) := by
  obtain ⟨_, _, h⟩ := hR d
  have hrad : ContDiff ℝ ∞ (radPow (d := d) L) := (h L (isDyadic_one_le hLd)).1
  have hwell : ContDiff ℝ ∞ (well (d := d) P.ε) := (hW d P.ε hε hε').1
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases hL d hd P L hLd x with h1 | ⟨T, _, _, _, _, h1⟩
  · exact hrad.contDiffAt.congr_of_eventuallyEq h1
  · have h2 : ContDiff ℝ ∞ (wellAt (d := d) P.ε T) := by
      unfold wellAt
      exact contDiff_const.mul (hwell.comp ((contDiff_id.sub contDiff_const).const_smul _))
    exact (hrad.add (contDiff_const.mul h2)).contDiffAt.congr_of_eventuallyEq h1

end RigidityAllD
