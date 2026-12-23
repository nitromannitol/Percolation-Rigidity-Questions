/-
`EstimatesTranslate`: the estimates about the vertex `z` are the estimates about 0 for the
translated configuration.
-/
import RapidDecay.CoverCount
import LatticeProb.Prob.Percolation.LatticeOrderZeroTranslation
import LatticeProb.Prob.Percolation.CorrectedPlaneTranslation

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory MvPolynomial Metric
open scoped Classical Topology

namespace RigidityDecay

open LatticeProb.Percolation Rigidity.Proofs.Regularity

/-! ### Translating polynomials -/

/-- `P (x + w)` as a polynomial. -/
noncomputable def shiftPoly {d : ℕ} (w : Fin d → ℝ) :
    MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ :=
  aeval fun i => X i + C (w i)

theorem eval_shiftPoly {d : ℕ} (w x : Fin d → ℝ) (P : MvPolynomial (Fin d) ℝ) :
    eval x (shiftPoly w P) = eval (fun i => x i + w i) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [shiftPoly]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, hp]
    simp [shiftPoly]

theorem pderiv_shiftPoly {d : ℕ} (w : Fin d → ℝ) (i : Fin d) (P : MvPolynomial (Fin d) ℝ) :
    pderiv i (shiftPoly w P) = shiftPoly w (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [shiftPoly]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    have hX : shiftPoly w (X j) = X j + C (w j) := by simp [shiftPoly]
    have hd : pderiv i (X j + C (w j) : MvPolynomial (Fin d) ℝ) = pderiv i (X j) := by
      rw [map_add, pderiv_C, add_zero]
    have h1 : shiftPoly w (pderiv i (X j : MvPolynomial (Fin d) ℝ)) = pderiv i (X j) := by
      by_cases h : j = i
      · subst h
        rw [pderiv_X_self, map_one]
      · rw [pderiv_X_of_ne h, map_zero]
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hp, hX, hd, h1]

theorem totalDegree_shiftPoly_le {d : ℕ} (w : Fin d → ℝ) (P : MvPolynomial (Fin d) ℝ) :
    (shiftPoly w P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun a ha => ?_
  have h : shiftPoly w (monomial a (coeff a P))
      = C (coeff a P) * ∏ i ∈ a.support, (X i + C (w i)) ^ a i := by
    unfold shiftPoly
    rw [aeval_monomial]
    rfl
  rw [h]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree ha))
  refine Finset.sum_le_sum fun i _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  have h1 : (X i + C (w i) : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]
    simp
  exact (Nat.mul_le_mul_left _ h1).trans_eq (mul_one _)

theorem shiftPoly_mem_harmonicPolynomials {d m : ℕ} (w : Fin d → ℝ)
    {P : MvPolynomial (Fin d) ℝ} (hP : P ∈ harmonicPolynomials d m) :
    shiftPoly w P ∈ harmonicPolynomials d m := by
  rw [mem_harmonicPolynomials] at hP ⊢
  refine ⟨(totalDegree_shiftPoly_le w P).trans hP.1, ?_⟩
  have h : polynomialLaplacianLinear d (shiftPoly w P)
      = shiftPoly w (polynomialLaplacianLinear d P) := by
    rw [polynomialLaplacianLinear_apply, polynomialLaplacianLinear_apply]
    unfold Rigidity.Proofs.Regularity.polynomialLaplacian
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [pderiv_shiftPoly, pderiv_shiftPoly]
  have h0 : polynomialLaplacianLinear d P = 0 := by
    rw [polynomialLaplacianLinear_apply]
    exact hP.2
  rw [h0, map_zero, polynomialLaplacianLinear_apply] at h
  exact h

/-- The normalized continuum norm of the translated polynomial on the ball about 0. -/
theorem continuumBallSeminorm_shiftPoly {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (P : MvPolynomial (Fin d) ℝ) :
    continuumBallSeminorm 0 r (continuumPolynomial (shiftPoly (fun i => w i) P))
      = continuumBallSeminorm w r (continuumPolynomial P) := by
  have hvol : ballVolume (0 : EuclideanSpace ℝ (Fin d)) r = ballVolume w r := by
    unfold ballVolume
    rw [Measure.addHaar_ball_center volume w r]
  have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) => y + w)
      (volume.restrict (ball 0 r)) (volume.restrict (ball w r)) := by
    have h := (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
      w).restrict_preimage (measurableSet_ball (x := w) (ε := r))
    rwa [preimage_add_right_ball, sub_self] at h
  have hfun : (continuumPolynomial (shiftPoly (fun i => w i) P)).val
      = (continuumPolynomial P).val ∘ fun y => y + w := by
    funext y
    simp only [continuumPolynomial_apply, Function.comp_apply, eval_shiftPoly]
    rfl
  rw [continuumBallSeminorm_apply, continuumBallSeminorm_apply, hvol]
  congr 1
  unfold ballL2
  rw [hfun, eLpNorm_comp_measurePreserving ((continuumPolynomial P).2 w r).1 hmp]

/-! ### Changing the centre of the growth condition -/

/-- With a density bound, subpolynomial growth about 0 gives the same growth about any vertex. -/
theorem tendsto_componentBallL2_center {d : ℕ} {ω : Configuration d} (C : OpenComponent ω)
    (k : ℕ) (u : C → ℝ) (a : Vertex d) (κ T : ℝ) (hκ : 0 < κ)
    (hdense : ∀ r : ℝ, T ≤ r → κ * r ^ d ≤ ((componentEuclideanBall C 0 r).card : ℝ))
    (h : componentL2Subpolynomial C k u) :
    Tendsto (fun R : ℝ => (R ^ (k + 1))⁻¹ * componentBallL2 C a R u) atTop (𝓝 0) := by
  set b := vdist a 0 with hb
  have hb0 : 0 ≤ b := dist_nonneg
  set M : ℝ := Real.sqrt (9 ^ d / κ) with hM
  have hlim : Tendsto (fun R : ℝ => (3 / 2) ^ (k + 1) * M *
      ((((R + b) ^ (k + 1))⁻¹) * componentBallL2 C 0 (R + b) u)) atTop (𝓝 0) := by
    have h' := (h.comp (tendsto_atTop_add_const_right atTop b tendsto_id)).const_mul
      ((3 / 2) ^ (k + 1) * M)
    rw [mul_zero] at h'
    exact h'
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hR _)) (componentBallL2_nonneg _ _ _ _)
  filter_upwards [eventually_ge_atTop (2 * b), eventually_ge_atTop (2 * T),
    eventually_ge_atTop (2 : ℝ)] with R h1 h2 h3
  have hR0 : 0 < R := by linarith
  have hsub : componentEuclideanBall C a R ⊆ componentEuclideanBall C 0 (R + b) := by
    intro x hx
    rw [mem_componentEuclideanBall] at hx ⊢
    have := dist_triangle (latticeEuclideanEmbedding x.val) (latticeEuclideanEmbedding a)
      (latticeEuclideanEmbedding 0)
    unfold vdist at hb
    linarith
  have hsub' : componentEuclideanBall C 0 (R - b) ⊆ componentEuclideanBall C a R := by
    intro x hx
    rw [mem_componentEuclideanBall] at hx ⊢
    have h4 := dist_triangle (latticeEuclideanEmbedding x.val) (latticeEuclideanEmbedding 0)
      (latticeEuclideanEmbedding a)
    unfold vdist at hb
    rw [dist_comm (latticeEuclideanEmbedding a)] at hb
    linarith
  have hlow : κ * (R / 2) ^ d ≤ ((componentEuclideanBall C a R).card : ℝ) := by
    refine le_trans ?_ (Nat.cast_le.mpr (Finset.card_le_card hsub'))
    refine le_trans ?_ (hdense (R - b) (by linarith))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) d) hκ.le
  have hup : ((componentEuclideanBall C 0 (R + b)).card : ℝ) ≤ (9 * (R / 2)) ^ d := by
    have h4 := cardLeOfVdistLt d 0 (R + b) (by linarith)
      ((componentEuclideanBall C 0 (R + b)).image Subtype.val) (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact (mem_componentEuclideanBall _ _ _ _).mp hx)
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at h4
    exact h4.trans (pow_le_pow_left₀ (by linarith) (by linarith) d)
  have hposa : (0 : ℝ) < (componentEuclideanBall C a R).card :=
    lt_of_lt_of_le (mul_pos hκ (pow_pos (by linarith) d)) hlow
  have hpos0 : (0 : ℝ) < (componentEuclideanBall C 0 (R + b)).card :=
    lt_of_lt_of_le hposa (Nat.cast_le.mpr (Finset.card_le_card hsub))
  have hnorm : componentBallL2 C a R u ≤ M * componentBallL2 C 0 (R + b) u := by
    unfold componentBallL2
    rw [hM, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    set S := ∑ x ∈ componentEuclideanBall C 0 (R + b), (u x) ^ 2 with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hle : ∑ x ∈ componentEuclideanBall C a R, (u x) ^ 2 ≤ S :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have hratio : ((componentEuclideanBall C 0 (R + b)).card : ℝ)
        ≤ 9 ^ d / κ * (componentEuclideanBall C a R).card := by
      refine hup.trans ?_
      rw [mul_pow, div_mul_eq_mul_div, le_div_iff₀ hκ]
      have := mul_le_mul_of_nonneg_left hlow (show (0 : ℝ) ≤ 9 ^ d by positivity)
      linarith
    refine (div_le_div_of_nonneg_right hle hposa.le).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ hposa hpos0]
    have := mul_le_mul_of_nonneg_left hratio hS0
    linarith
  have hpow : (R ^ (k + 1))⁻¹ ≤ (3 / 2) ^ (k + 1) * ((R + b) ^ (k + 1))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (by linarith) _), inv_mul_eq_div,
      div_le_iff₀ (pow_pos hR0 _), ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hfinal := mul_le_mul hpow hnorm (componentBallL2_nonneg _ _ _ _)
    (mul_nonneg (by positivity) (inv_nonneg.mpr (pow_nonneg (by linarith) _)))
  refine hfinal.trans_eq ?_
  ring

/-! ### The translation -/

/-- The estimates about 0 on the cluster moved by `-z` are the estimates about `z`. -/
theorem estimatesAt_of_translation {d : ℕ} {ω : Configuration d} (C : OpenComponent ω)
    (z : Vertex d) (m : ℕ) (δ K κ T : ℝ) (hκ : 0 < κ)
    (h : EstimatesAt (openComponentTranslation (-z) ω C) m δ K κ 0 T) :
    EstimatesAt C m δ K κ z T := by
  set e := openComponentTranslationIso (-z) C with he
  have hz : z + -z = 0 := add_neg_cancel z
  have hL2 : ∀ (a : Vertex d) (r : ℝ) (u : C → ℝ),
      componentBallL2 (openComponentTranslation (-z) ω C) (a + -z) r (fun y => u (e.symm y))
        = componentBallL2 C a r u := fun a r u => componentBallL2_translation (-z) a C r u
  have hlap : ∀ (u : C → ℝ) (x : C),
      componentLaplacian (openComponentTranslation (-z) ω C) (fun y => u (e.symm y)) (e x)
        = componentLaplacian C u x := fun u x => componentLaplacian_translation (-z) C u x
  refine ⟨fun r hr => ?_, fun P hP => ?_, fun v hv s hs => ?_, fun q l hl r hr x hx y hy => ?_⟩
  · have h1 := h.dense r hr
    have h2 := componentEuclideanBall_translation (-z) z C r
    rw [hz] at h2
    rwa [← h2, Finset.card_map] at h1
  · have hP' := shiftPoly_mem_harmonicPolynomials (fun i => latticeEuclideanEmbedding z i) hP
    obtain ⟨q', hq', happ⟩ := h.lift _ hP'
    set q : C → ℝ := fun x => q' (e x) with hq
    have hqq' : (fun y => q (e.symm y)) = q' := by
      funext y
      simp [hq]
    refine ⟨q, ⟨fun x => ?_, ?_⟩, fun r hr => ?_⟩
    · have h1 := hq'.1 (e x)
      rwa [← hqq', hlap] at h1
    · unfold componentL2Subpolynomial
      have h1 := tendsto_componentBallL2_center (openComponentTranslation (-z) ω C) m q'
        (0 + -z) κ T hκ h.dense hq'.2
      refine h1.congr fun R => ?_
      rw [← hqq', hL2]
    · have h1 := happ r hr
      have h0 : latticeEuclideanEmbedding (0 : Vertex d) = 0 := by
        ext i
        simp [latticeEuclideanEmbedding]
      rw [h0, continuumBallSeminorm_shiftPoly] at h1
      have hfun : (q' - restrictContinuumPolynomial (openComponentTranslation (-z) ω C)
          (shiftPoly (fun i => latticeEuclideanEmbedding z i) P))
          = fun y => (q - restrictContinuumPolynomial C P) (e.symm y) := by
        funext y
        obtain ⟨x, rfl⟩ := e.surjective y
        have hval : (e x).val = x.val + -z := openComponentTranslationIso_val (-z) C x
        simp only [Pi.sub_apply, RelIso.symm_apply_apply, hq, restrictContinuumPolynomial,
          eval_shiftPoly]
        congr 2
        have hc : (fun i => ((e x).val i : ℝ) + latticeEuclideanEmbedding z i)
            = fun i => (x.val i : ℝ) := by
          funext i
          rw [hval]
          simp [latticeEuclideanEmbedding]
        rw [hc]
      rw [hfun, ← hz, hL2] at h1
      exact h1
  · have hv' : ∀ y, componentLaplacian (openComponentTranslation (-z) ω C)
        (fun y => v (e.symm y)) y = 0 := by
      intro y
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [hlap]
      exact hv x
    obtain ⟨c, hc⟩ := h.const _ hv' s hs
    refine ⟨c, fun r hr hrs => ?_⟩
    have h1 := hc r hr hrs
    rwa [← hz, hL2 z r (fun x => v x - c), hL2 z s v] at h1
  · have hl' := (isCorrectedPlane_translation_iff (-z) C q l).mpr hl
    have hmem : ∀ w ∈ componentEuclideanBall C z r,
        e w ∈ componentEuclideanBall (openComponentTranslation (-z) ω C) 0 r := by
      intro w hw
      have h1 := (mem_componentEuclideanBall_translation (-z) z C r w).mpr hw
      rwa [hz] at h1
    have h1 := h.plane q _ hl' r hr (e x) (hmem x hx) (e y) (hmem y hy)
    have hslope : ∀ w : C, componentSlope (openComponentTranslation (-z) ω C) q (e w)
        = componentSlope C q w - ∑ i, q i * (z i : ℝ) := by
      intro w
      have hval : (e w).val = w.val + -z := openComponentTranslationIso_val (-z) C w
      unfold componentSlope
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hval]
      push_cast [Pi.add_apply, Pi.neg_apply]
      ring
    rw [hslope, hslope, ← he] at h1
    simp only [RelIso.symm_apply_apply] at h1
    refine le_of_eq_of_le (congrArg _ ?_) h1
    ring

/-- `EstimatesTranslate`. -/
theorem EstimatesTranslate_holds (d : ℕ) (_hd : 3 ≤ d) : EstimatesTranslate d := by
  intro ω z h h' m δ K κ T hκ _ hest
  refine estimatesAt_of_translation (uniqueInfiniteComponent h) z m δ K κ T hκ ?_
  rw [openComponentTranslation_uniqueInfiniteComponent (-z) h]
  exact hest

end RigidityDecay

#print axioms RigidityDecay.EstimatesTranslate_holds
