/-
Derivatives up to order three of `exp(-a|z|²)`, and its Laplacian.

Both this file and the one on the averaged kernel are about radial functions `z ↦ F (‖z‖²)`, so the
two facts on such functions come first: a bound for the derivatives by the chain rule, and the
Laplacian.
-/
import RigidityAllD.StatementsC

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped Topology Laplacian RealInnerProductSpace

namespace RigidityAllD

variable {d : ℕ}

/-! ## Radial functions -/

/-- `(x, y) ↦ 2⟨x, y⟩`, the second derivative of `‖z‖²`. -/
def twiceInner (d : ℕ) : Rd d →L[ℝ] Rd d →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ ((2 : ℝ) • innerₗ (Rd d)) 2 fun x y => by
    change ‖(2 : ℝ) * ⟪x, y⟫‖ ≤ 2 * ‖x‖ * ‖y‖
    rw [norm_mul, Real.norm_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm x y) (by norm_num)

theorem twiceInner_apply (x y : Rd d) : twiceInner d x y = 2 * ⟪x, y⟫ := rfl

theorem norm_twiceInner_le : ‖twiceInner d‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [twiceInner_apply, norm_mul, Real.norm_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm x y) (by norm_num)

theorem hasFDerivAt_sqNorm (z : Rd d) :
    HasFDerivAt (fun z : Rd d => ‖z‖ ^ 2) (twiceInner d z) z := by
  refine (hasStrictFDerivAt_norm_sq z).hasFDerivAt.congr_fderiv ?_
  ext y
  change (2 : ℕ) • ⟪z, y⟫ = 2 * ⟪z, y⟫
  rw [nsmul_eq_mul, Nat.cast_ofNat]

theorem hasFDerivAt_radial {F F1 : ℝ → ℝ} (hF : ∀ r, HasDerivAt F (F1 r) r) (z : Rd d) :
    HasFDerivAt (fun z : Rd d => F (‖z‖ ^ 2)) (F1 (‖z‖ ^ 2) • twiceInner d z) z :=
  (hF _).comp_hasFDerivAt z (hasFDerivAt_sqNorm z)

theorem norm_iteratedFDeriv_sq_le (w : Rd d) (i : ℕ) (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (fun z : Rd d => ‖z‖ ^ 2) w‖ ≤ (2 * ‖w‖ + 2) ^ i := by
  have h0 := norm_nonneg w
  set L : Rd d →L[ℝ] Rd d →L[ℝ] ℝ := twiceInner d with hL
  have hf : fderiv ℝ (fun z : Rd d => ‖z‖ ^ 2) = L :=
    funext fun z => (hasFDerivAt_sqNorm z).fderiv
  have hLn : ‖L‖ ≤ 2 := norm_twiceInner_le
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [← norm_iteratedFDeriv_fderiv, hf]
  match n with
  | 0 =>
    rw [norm_iteratedFDeriv_zero, zero_add, pow_one]
    have h1 := L.le_opNorm w
    have h2 := mul_le_mul_of_nonneg_right hLn h0
    linarith
  | 1 =>
    rw [norm_iteratedFDeriv_one, L.fderiv]
    exact hLn.trans ((by linarith : (2 : ℝ) ≤ 2 * ‖w‖ + 2).trans
      (le_self_pow₀ (by linarith) (by norm_num)))
  | k + 2 =>
    have h1 : iteratedFDeriv ℝ (k + 2) (L : Rd d → Rd d →L[ℝ] ℝ) w = 0 := by
      have h2 : fderiv ℝ (L : Rd d → Rd d →L[ℝ] ℝ) = fun _ => L := by
        funext z
        exact L.fderiv
      rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv, h2,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
      simp
    rw [h1, norm_zero]
    positivity

/-- The chain rule bound: if the derivatives of `F` up to order `j` are at most `M` at `‖w‖²`,
the derivative of order `j` of `F (‖z‖²)` at `w` is at most `j! M (2‖w‖ + 2)^j`. -/
theorem norm_iteratedFDeriv_radial_le {F : ℝ → ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (w : Rd d) (j : ℕ) (M : ℝ)
    (hM : ∀ i, i ≤ j → ‖iteratedFDeriv ℝ i F (‖w‖ ^ 2)‖ ≤ M) :
    ‖iteratedFDeriv ℝ j (fun z : Rd d => F (‖z‖ ^ 2)) w‖ ≤
      (j.factorial : ℝ) * M * (2 * ‖w‖ + 2) ^ j :=
  norm_iteratedFDeriv_comp_le (g := F) (f := fun z : Rd d => ‖z‖ ^ 2)
    (N := ((⊤ : ℕ∞) : WithTop ℕ∞)) hF (contDiff_norm_sq ℝ) (by exact_mod_cast le_top) w hM
    (fun i hi _ => norm_iteratedFDeriv_sq_le w i hi)

/-- The Laplacian of a radial function. -/
theorem laplacian_radial {F F1 F2 : ℝ → ℝ} (hF : ∀ r, HasDerivAt F (F1 r) r)
    (hF1 : ∀ r, HasDerivAt F1 (F2 r) r) (w : Rd d) :
    Δ (fun z : Rd d => F (‖z‖ ^ 2)) w =
      4 * ‖w‖ ^ 2 * F2 (‖w‖ ^ 2) + 2 * d * F1 (‖w‖ ^ 2) := by
  set b := EuclideanSpace.basisFun (Fin d) ℝ with hb
  set L : Rd d →L[ℝ] Rd d →L[ℝ] ℝ := twiceInner d with hL
  have hf : fderiv ℝ (fun z : Rd d => F (‖z‖ ^ 2)) = fun z => F1 (‖z‖ ^ 2) • L z :=
    funext fun z => (hasFDerivAt_radial hF z).fderiv
  have h2 : HasFDerivAt (fun z : Rd d => F1 (‖z‖ ^ 2) • L z)
      (F1 (‖w‖ ^ 2) • L +
        (F2 (‖w‖ ^ 2) • L w).smulRight (L w)) w :=
    (hasFDerivAt_radial hF1 w).smul L.hasFDerivAt
  have hLa : ∀ x y : Rd d, L x y = 2 * ⟪x, y⟫ := fun x y => rfl
  have h3 : ∀ i, iteratedFDeriv ℝ 2 (fun z : Rd d => F (‖z‖ ^ 2)) w ![b i, b i] =
      4 * F2 (‖w‖ ^ 2) * ⟪w, b i⟫ ^ 2 + 2 * F1 (‖w‖ ^ 2) := fun i => by
    rw [iteratedFDeriv_two_apply, hf, h2.fderiv]
    have h5 : ⟪b i, b i⟫ = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      hLa, h5]
    ring
  have h6 : ∑ i, ⟪w, b i⟫ ^ 2 = ‖w‖ ^ 2 := by
    have h7 := b.sum_sq_norm_inner_left w
    simpa only [Real.norm_eq_abs, sq_abs] using h7
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [h3, Finset.sum_add_distrib, ← Finset.mul_sum, h6, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ## The Gaussian -/

/-- A cubic factor costs half of the exponent. -/
theorem cube_mul_exp_neg_le {r : ℝ} (hr : 0 ≤ r) :
    (2 * r + 2) ^ 3 * Real.exp (-r ^ 2) ≤ 8 * Real.exp (9 / 2) * Real.exp (-r ^ 2 / 2) := by
  have h1 : (r + 1) ^ 3 ≤ Real.exp (3 * r) := by
    have h2 : Real.exp (3 * r) = Real.exp r ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h2]
    exact pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp r) 3
  have h3 : Real.exp (3 * r) * Real.exp (-r ^ 2) ≤
      Real.exp (9 / 2) * Real.exp (-r ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (r - 3)])
  calc (2 * r + 2) ^ 3 * Real.exp (-r ^ 2)
      = 8 * ((r + 1) ^ 3 * Real.exp (-r ^ 2)) := by ring
    _ ≤ 8 * (Real.exp (3 * r) * Real.exp (-r ^ 2)) := by
        have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-r ^ 2)).le
        linarith
    _ ≤ 8 * Real.exp (9 / 2) * Real.exp (-r ^ 2 / 2) := by linarith

theorem norm_iteratedFDeriv_stdGauss_le (w : Rd d) (j : ℕ) (hj : j ≤ 3) :
    ‖iteratedFDeriv ℝ j (fun z : Rd d => Real.exp (-‖z‖ ^ 2)) w‖ ≤
      48 * Real.exp (9 / 2) * Real.exp (-‖w‖ ^ 2 / 2) := by
  have hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun r : ℝ => Real.exp (-r)) :=
    Real.contDiff_exp.comp contDiff_neg
  have hM : ∀ i, i ≤ j →
      ‖iteratedFDeriv ℝ i (fun r : ℝ => Real.exp (-r)) (‖w‖ ^ 2)‖ ≤ Real.exp (-‖w‖ ^ 2) := by
    intro i _
    have h1 : (fun r : ℝ => Real.exp (-r)) = fun r => Real.exp (-1 * r) := by simp
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, h1, iteratedDeriv_exp_const_mul]
    simp
  have h := norm_iteratedFDeriv_radial_le (d := d) hF w j _ hM
  have h0 := norm_nonneg w
  have h2 : (j.factorial : ℝ) ≤ 6 := by
    have h3 : j.factorial ≤ 6 := (Nat.factorial_le hj).trans (by decide)
    exact_mod_cast h3
  have h4 : (2 * ‖w‖ + 2) ^ j ≤ (2 * ‖w‖ + 2) ^ 3 := pow_le_pow_right₀ (by linarith) hj
  refine h.trans ?_
  calc (j.factorial : ℝ) * Real.exp (-‖w‖ ^ 2) * (2 * ‖w‖ + 2) ^ j
      ≤ 6 * Real.exp (-‖w‖ ^ 2) * (2 * ‖w‖ + 2) ^ 3 := by
        gcongr
    _ = 6 * ((2 * ‖w‖ + 2) ^ 3 * Real.exp (-‖w‖ ^ 2)) := by ring
    _ ≤ 6 * (8 * Real.exp (9 / 2) * Real.exp (-‖w‖ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (cube_mul_exp_neg_le h0) (by norm_num)
    _ = 48 * Real.exp (9 / 2) * Real.exp (-‖w‖ ^ 2 / 2) := by ring

theorem gaussDeriv : GaussDerivPiece := by
  intro d
  refine ⟨48 * Real.exp (9 / 2), by positivity, fun a ha w => ⟨fun j hj => ?_, ?_⟩⟩
  · set g : Rd d → ℝ := fun z => Real.exp (-‖z‖ ^ 2) with hg
    set T : Rd d →L[ℝ] Rd d := Real.sqrt a • ContinuousLinearMap.id ℝ (Rd d) with hT
    have hsa : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
    have hTn : ∀ z : Rd d, ‖T z‖ ^ 2 = a * ‖z‖ ^ 2 := fun z => by
      simp only [hT, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_of_nonneg hsa, mul_pow, Real.sq_sqrt ha.le]
    have hfun : (fun z : Rd d => Real.exp (-a * ‖z‖ ^ 2)) = g ∘ T := by
      funext z
      simp only [hg, Function.comp_apply, hTn, neg_mul]
    have hgs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
      Real.contDiff_exp.comp (contDiff_norm_sq ℝ).neg
    have hTle : ‖T‖ ≤ Real.sqrt a := by
      refine ContinuousLinearMap.opNorm_le_bound _ hsa fun z => ?_
      simp only [hT, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_of_nonneg hsa, le_refl]
    have hpow : a ^ ((j : ℝ) / 2) = Real.sqrt a ^ j := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha.le]
      ring_nf
    rw [hfun, T.iteratedFDeriv_comp_right hgs w (i := j) (by exact_mod_cast le_top), hpow]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 := norm_iteratedFDeriv_stdGauss_le (T w) j hj
    rw [hTn, show -(a * ‖w‖ ^ 2) / 2 = -a * ‖w‖ ^ 2 / 2 by ring] at h1
    calc ‖iteratedFDeriv ℝ j g (T w)‖ * ‖T‖ ^ j
        ≤ (48 * Real.exp (9 / 2) * Real.exp (-a * ‖w‖ ^ 2 / 2)) * Real.sqrt a ^ j := by
          gcongr
      _ = 48 * Real.exp (9 / 2) * Real.sqrt a ^ j * Real.exp (-a * ‖w‖ ^ 2 / 2) := by ring
  · have h1 : ∀ r : ℝ, HasDerivAt (fun r => Real.exp (-a * r)) (-a * Real.exp (-a * r)) r := by
      intro r
      have := ((hasDerivAt_id r).const_mul (-a)).exp
      simpa [mul_comm] using this
    have h2 : ∀ r : ℝ, HasDerivAt (fun r => -a * Real.exp (-a * r))
        (a ^ 2 * Real.exp (-a * r)) r := by
      intro r
      refine ((h1 r).const_mul (-a)).congr_deriv ?_
      ring
    rw [laplacian_radial h1 h2 w]
    ring

end RigidityAllD

#print axioms RigidityAllD.gaussDeriv
