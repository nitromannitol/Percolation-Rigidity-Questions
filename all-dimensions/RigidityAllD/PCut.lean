/- The cut-offs of the localization, with derivative bounds uniform in the two scales. -/
import RigidityAllD.StatementsB

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Metric
open scoped ContDiff Laplacian Topology

namespace RigidityAllD

variable {d : ℕ}

/-- A function of the squared radius: `1` on `[1/4, 16]`, supported in `[9/64, 36]`. -/
private def bumpR (t : ℝ) : ℝ :=
  Real.smoothTransition ((t - 9 / 64) / (7 / 64)) * Real.smoothTransition ((36 - t) / 20)

/-- A step in the squared relative distance from the axis. -/
private def stepQ (δ q : ℝ) : ℝ := Real.smoothTransition ((q - δ ^ 2 / 8) / (δ ^ 2 / 8))

/-- The cut-off in the variables `y = x / R`, with `l = L / R`. -/
private def Psi (d : ℕ) (δ : ℝ) (i : ℕ) (p : ℝ × Rd d) : ℝ :=
  bumpR (p.1 ^ 2 + ‖p.2‖ ^ 2) *
    stepQ δ (‖(Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2))⁻¹ • perp p.2 + ((i : ℝ) * δ) • basis d 1‖ ^ 2)

private lemma bumpR_low {t : ℝ} (h : t ≤ 9 / 64) : bumpR t = 0 := by
  unfold bumpR
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by norm_num)), zero_mul]

private lemma bumpR_high {t : ℝ} (h : 36 ≤ t) : bumpR t = 0 := by
  unfold bumpR
  rw [Real.smoothTransition.zero_of_nonpos (x := (36 - t) / 20)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)), mul_zero]

private lemma bumpR_one {t : ℝ} (h1 : 1 / 4 ≤ t) (h2 : t ≤ 16) : bumpR t = 1 := by
  unfold bumpR
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [le_div_iff₀ (by norm_num)]; linarith

private lemma contDiff_perp : ContDiff ℝ ∞ (perp (d := d)) :=
  contDiff_id.sub ((contDiff_const.inner ℝ contDiff_id).smul contDiff_const)

private lemma contDiff_bumpR : ContDiff ℝ ∞ bumpR :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

private lemma contDiff_Psi (δ : ℝ) (i : ℕ) : ContDiff ℝ ∞ (Psi d δ i) := by
  have hs : ContDiff ℝ ∞ (fun p : ℝ × Rd d => p.1 ^ 2 + ‖p.2‖ ^ 2) :=
    (contDiff_fst.pow 2).add (contDiff_snd.norm_sq ℝ)
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : p.1 ^ 2 + ‖p.2‖ ^ 2 < 9 / 64
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hs.continuous.continuousAt.eventually_lt_const hp] with q hq
    unfold Psi
    rw [bumpR_low hq.le, zero_mul]
  · have h0 : 0 < p.1 ^ 2 + ‖p.2‖ ^ 2 := lt_of_lt_of_le (by norm_num) (not_lt.1 hp)
    have hsq : ContDiffAt ℝ ∞ (fun p : ℝ × Rd d => Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2)) p :=
      hs.contDiffAt.sqrt h0.ne'
    have hv : ContDiffAt ℝ ∞ (fun p : ℝ × Rd d =>
        (Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2))⁻¹ • perp p.2 + ((i : ℝ) * δ) • basis d 1) p :=
      ((hsq.inv (Real.sqrt_pos.2 h0).ne').smul
        (contDiff_perp.comp contDiff_snd).contDiffAt).add contDiffAt_const
    have hstep : ContDiff ℝ ∞ (stepQ δ) :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    exact (contDiff_bumpR.comp hs).contDiffAt.mul (hstep.contDiffAt.comp p (hv.norm_sq ℝ))

/-- The derivatives of `Psi` are bounded, uniformly for `l` in `[0, 1]` and in all of space. -/
private lemma bound_Psi (δ : ℝ) (i j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ l ∈ Set.Icc (0 : ℝ) 1, ∀ y : Rd d, ‖iteratedFDeriv ℝ j (Psi d δ i) (l, y)‖ ≤ B := by
  have hc : Continuous (fun p : ℝ × Rd d => ‖iteratedFDeriv ℝ j (Psi d δ i) p‖) :=
    ((contDiff_Psi δ i).continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : Rd d) 6)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun l hl y => ?_⟩
  by_cases hy : ‖y‖ ≤ 6
  · have h := hB (l, y) ⟨hl, by simpa using hy⟩
    rw [norm_norm] at h
    exact h.trans (le_max_left _ _)
  · have h0 : Psi d δ i =ᶠ[𝓝 (l, y)] fun _ => (0 : ℝ) := by
      have : ∀ᶠ q in 𝓝 (l, y), (6 : ℝ) < ‖q.2‖ :=
        (continuous_norm.comp continuous_snd).continuousAt.eventually_const_lt (not_le.1 hy)
      filter_upwards [this] with q hq
      unfold Psi
      rw [bumpR_high, zero_mul]
      nlinarith [sq_nonneg q.1, norm_nonneg q.2]
    rw [(h0.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]
    simp

/-- Derivatives of the slice `y ↦ Psi (l, y)`. -/
private lemma slice_bound (δ : ℝ) (i j : ℕ) (l : ℝ) (y : Rd d) :
    ‖iteratedFDeriv ℝ j (fun y => Psi d δ i (l, y)) y‖ ≤
      ‖iteratedFDeriv ℝ j (Psi d δ i) (l, y)‖ := by
  set g : ℝ × Rd d → ℝ := fun p => Psi d δ i ((l, 0) + p) with hg
  have hgs : ContDiff ℝ ∞ g := (contDiff_Psi δ i).comp (contDiff_const.add contDiff_id)
  have e : (fun y => Psi d δ i (l, y)) = g ∘ (ContinuousLinearMap.inr ℝ ℝ (Rd d)) := by
    funext z
    simp [hg]
  rw [e, (ContinuousLinearMap.inr ℝ ℝ (Rd d)).iteratedFDeriv_comp_right hgs y
    (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have e2 : iteratedFDeriv ℝ j g ((ContinuousLinearMap.inr ℝ ℝ (Rd d)) y) =
      iteratedFDeriv ℝ j (Psi d δ i) (l, y) := by
    rw [hg, iteratedFDeriv_comp_add_left]
    simp
  rw [e2]
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun _ _ => ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  simp [Prod.norm_def]

private lemma inner_basis01 : (inner ℝ (basis d 0) (basis d 1) : ℝ) = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [basis]
  split_ifs with h0 h1 <;> first | omega | simp

private lemma inner_basis00 (hd : 1 ≤ d) : (inner ℝ (basis d 0) (basis d 0) : ℝ) = 1 := by
  rw [PiLp.inner_apply]
  rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
  · simp [basis]
  · intro j _ hj
    have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    simp [basis, this]
  · simp

private lemma perp_add_smul (x : Rd d) (a : ℝ) :
    perp (x + a • basis d 1) = perp x + a • basis d 1 := by
  unfold perp
  rw [inner_add_right, inner_smul_right, inner_basis01, mul_zero, add_zero]
  abel

private lemma perp_smul (x : Rd d) (a : ℝ) : perp (a • x) = a • perp x := by
  unfold perp
  rw [inner_smul_right, smul_sub, smul_smul]

theorem cutoffs : PCut := by
  intro d hd P hP
  obtain ⟨-, -, -, hδ, -⟩ := hP
  choose B1 hB1 hb1 using fun i => bound_Psi (d := d) P.δ i 1
  choose B2 hB2 hb2 using fun i => bound_Psi (d := d) P.δ i 2
  set C : ℝ := B1 0 + B1 1 + d * (B2 0 + B2 1) + 1 with hCdef
  have hC : 0 < C := by
    have := hB1 0; have := hB1 1; have := hB2 0; have := hB2 1
    have h : (0 : ℝ) ≤ d * (B2 0 + B2 1) := mul_nonneg (Nat.cast_nonneg d) (by linarith)
    rw [hCdef]; linarith
  refine ⟨C, hC, fun L R hL _ hLR i hi => ?_⟩
  have hL1 : 1 ≤ L := by
    obtain ⟨k, rfl⟩ := hL
    exact Nat.one_le_two_pow
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hR : (0 : ℝ) < R := by exact_mod_cast (hL1.trans hLR)
  set l : ℝ := (L : ℝ) / R with hldef
  have hl : l ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hR).2 (by exact_mod_cast hLR)⟩
  have hr : ∀ x : Rd d, 0 < radius L x := fun x =>
    Real.sqrt_pos.2 (by positivity)
  have hr2 : ∀ x : Rd d, radius L x ^ 2 = (L : ℝ) ^ 2 + ‖x‖ ^ 2 := fun x =>
    Real.sq_sqrt (by positivity)
  set χ : Rd d → ℝ := fun x => Psi d P.δ i (l, (R : ℝ)⁻¹ • x) with hχ
  set Y : Rd d → ℝ := fun x => ‖perp (shifted P L i x)‖ with hY
  -- the two arguments of `Psi` in the original variables
  have harg : ∀ x : Rd d, l ^ 2 + ‖(R : ℝ)⁻¹ • x‖ ^ 2 = (radius L x / R) ^ 2 := by
    intro x
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), div_pow (radius L x), hr2]
    change ((L : ℝ) / R) ^ 2 + ((R : ℝ)⁻¹ * ‖x‖) ^ 2 = _
    field_simp
  have hq : ∀ x : Rd d,
      ‖(Real.sqrt (l ^ 2 + ‖(R : ℝ)⁻¹ • x‖ ^ 2))⁻¹ • perp ((R : ℝ)⁻¹ • x)
        + ((i : ℝ) * P.δ) • basis d 1‖ ^ 2 = (Y x / radius L x) ^ 2 := by
    intro x
    have hrx := hr x
    rw [harg, Real.sqrt_sq (by positivity)]
    have e : (radius L x / R)⁻¹ • perp ((R : ℝ)⁻¹ • x) + ((i : ℝ) * P.δ) • basis d 1
        = (radius L x)⁻¹ • perp (shifted P L i x) := by
      unfold shifted
      rw [perp_add_smul, perp_smul, smul_smul, smul_add, smul_smul]
      congr 2
      · field_simp
      · field_simp
    rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hrx.le), hY, div_eq_inv_mul]
  have hχx : ∀ x : Rd d, χ x =
      bumpR ((radius L x / R) ^ 2) * stepQ P.δ ((Y x / radius L x) ^ 2) := by
    intro x
    simp only [hχ, Psi]
    rw [hq, harg]
  have hχs : ContDiff ℝ ∞ χ :=
    (contDiff_Psi P.δ i).comp (contDiff_const.prodMk (contDiff_id.const_smul _))
  -- the closed set which carries the support
  have hrc : Continuous (fun x : Rd d => radius L x) := by
    unfold radius
    fun_prop
  have hYc : Continuous Y := by
    have hsh : Continuous (fun x : Rd d => shifted P L i x) := by
      unfold shifted
      fun_prop
    exact (contDiff_perp.continuous.comp hsh).norm
  set K : Set (Rd d) := {x | 3 / 8 * (R : ℝ) ≤ radius L x ∧ radius L x ≤ 6 * R ∧
    P.δ ^ 2 / 8 * radius L x ^ 2 ≤ Y x ^ 2} with hK
  have hKc : IsClosed K :=
    (isClosed_le continuous_const hrc).inter
      ((isClosed_le hrc continuous_const).inter
        (isClosed_le (continuous_const.mul (hrc.pow 2)) (hYc.pow 2)))
  have hsupp : Function.support χ ⊆ K := by
    intro x hx
    rw [Function.mem_support, hχx] at hx
    have hrx := hr x
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hx
    have ha : 9 / 64 < (radius L x / R) ^ 2 := not_le.1 fun h => h1 (bumpR_low h)
    have hb : (radius L x / R) ^ 2 < 36 := not_le.1 fun h => h1 (bumpR_high h)
    have hc : P.δ ^ 2 / 8 < (Y x / radius L x) ^ 2 := by
      by_contra h
      refine h2 (Real.smoothTransition.zero_of_nonpos ?_)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 h]) (by positivity)
    have hρ : 0 ≤ radius L x / R := by positivity
    have ha' : 3 / 8 < radius L x / R := by nlinarith
    have hb' : radius L x / R < 6 := by nlinarith
    rw [lt_div_iff₀ hR] at ha'
    rw [div_lt_iff₀ hR] at hb'
    rw [div_pow, lt_div_iff₀ (by positivity)] at hc
    exact ⟨ha'.le, hb'.le, hc.le⟩
  have hts : tsupport χ ⊆ K := closure_minimal hsupp hKc
  have hcs : HasCompactSupport χ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Rd d) (6 * R)) fun x hx => ?_
    by_contra h
    have h6 := (hsupp h).2.1
    have : ‖x‖ ≤ radius L x := Real.le_sqrt_of_sq_le (by nlinarith)
    exact hx (by simpa using this.trans h6)
  refine ⟨χ, hχs, hcs, ?_, ?_, fun x => ?_⟩
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := hts hx
    have hrx := hr x
    refine ⟨by linarith, by linarith, ?_⟩
    have h4 : (P.δ / 4 * radius L x) ^ 2 < Y x ^ 2 := by
      have : 0 < (P.δ * radius L x) ^ 2 := pow_pos (mul_pos hδ hrx) 2
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h4
  · intro x hx hperp
    obtain ⟨h1, h2⟩ := hx
    norm_num at h1 h2
    have hrx := hr x
    have ha : 1 / 2 ≤ radius L x / R := by
      rw [le_div_iff₀ hR]; linarith
    have hb : radius L x / R ≤ 4 := by
      rw [div_le_iff₀ hR]; linarith
    have hc : P.δ / 2 ≤ Y x / radius L x := by
      rw [le_div_iff₀ hrx]; exact hperp
    rw [hχx, bumpR_one (by nlinarith) (by nlinarith), one_mul]
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_div_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by positivity) hc 2
    nlinarith
  · have hsl : ContDiff ℝ ∞ (fun y => Psi d P.δ i (l, y)) :=
      (contDiff_Psi P.δ i).comp (contDiff_const.prodMk contDiff_id)
    have hscale : ∀ j : ℕ, iteratedFDeriv ℝ j χ x =
        ((R : ℝ)⁻¹) ^ j • iteratedFDeriv ℝ j (fun y => Psi d P.δ i (l, y)) ((R : ℝ)⁻¹ • x) := by
      intro j
      exact congrFun (iteratedFDeriv_comp_const_smul (i := j) ((R : ℝ)⁻¹)
        (hsl.of_le (by exact_mod_cast le_top))) x
    have hn : ∀ j : ℕ, ∀ B : ℝ, (∀ y : Rd d, ‖iteratedFDeriv ℝ j (Psi d P.δ i) (l, y)‖ ≤ B) →
        ‖iteratedFDeriv ℝ j χ x‖ ≤ ((R : ℝ)⁻¹) ^ j * B := by
      intro j B hB
      rw [hscale, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((slice_bound P.δ i j l _).trans (hB _)) (by positivity)
    have hB1C : B1 i ≤ C := by
      have := hB1 0; have := hB1 1; have := hB2 0; have := hB2 1
      have h : (0 : ℝ) ≤ d * (B2 0 + B2 1) := mul_nonneg (Nat.cast_nonneg d) (by linarith)
      interval_cases i <;> (rw [hCdef]; linarith)
    have hB2C : (d : ℝ) * B2 i ≤ C := by
      have := hB1 0; have := hB1 1
      have h : B2 i ≤ B2 0 + B2 1 := by
        have := hB2 0; have := hB2 1
        interval_cases i <;> linarith
      have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
      rw [hCdef]; linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hχx, abs_mul]
      have h1 : |bumpR ((radius L x / R) ^ 2)| ≤ 1 := by
        unfold bumpR
        rw [abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
          (Real.smoothTransition.nonneg _))]
        exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
          (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)
      have h2 : |stepQ P.δ ((Y x / radius L x) ^ 2)| ≤ 1 := by
        unfold stepQ
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans h2
    · have h := hn 1 (B1 i) fun y => hb1 i l hl y
      rw [norm_iteratedFDeriv_one, pow_one] at h
      rw [div_eq_inv_mul]
      exact h.trans (mul_le_mul_of_nonneg_left hB1C (by positivity))
    · have h := hn 2 (B2 i) fun y => hb2 i l hl y
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis χ
        (EuclideanSpace.basisFun (Fin d) ℝ)]
      have hsum : |∑ j : Fin d, iteratedFDeriv ℝ 2 χ x
          ![EuclideanSpace.basisFun (Fin d) ℝ j, EuclideanSpace.basisFun (Fin d) ℝ j]|
          ≤ ∑ _j : Fin d, ((R : ℝ)⁻¹) ^ 2 * B2 i := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [← Real.norm_eq_abs]
        refine ((iteratedFDeriv ℝ 2 χ x).le_opNorm _).trans ?_
        rw [Fin.prod_univ_two]
        simpa [(EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 j] using h
      refine hsum.trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (d : ℝ) * (((R : ℝ)⁻¹) ^ 2 * B2 i) = ((d : ℝ) * B2 i) / (R : ℝ) ^ 2 := by
            rw [inv_pow]; ring
        _ ≤ C / (R : ℝ) ^ 2 := div_le_div_of_nonneg_right hB2C (by positivity)

end RigidityAllD

#print axioms RigidityAllD.cutoffs
