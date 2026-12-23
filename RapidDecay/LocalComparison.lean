/-
`LocalComparison` (piece M5): a harmonic function close to a polynomial on a large ball
has, across an edge, nearly the increment which the polynomial predicts.
-/
import RapidDecay.PiecesMoments
import LatticeProb.Prob.Percolation.CorrectedPlaneAlgebra
import LatticeProb.Prob.Percolation.LatticeClusterL2Triangle
import LatticeProb.Prob.Percolation.LatticeLocalGradient

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Topology Classical
open MvPolynomial

namespace RigidityDecay

open LatticeProb.Percolation Rigidity.Proofs.Regularity

/-! ### Counting and norms on lattice balls -/

/-- A ball of radius `r ≥ 1` has at most `C r^d` vertices of the component. -/
theorem exists_card_ball_le (d : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (ω : Configuration d) (C : OpenComponent ω) (z : Vertex d) (r : ℝ),
      1 ≤ r → ((componentEuclideanBall C z r).card : ℝ) ≤ A * r ^ d := by
  refine ⟨5 ^ d, by positivity, fun ω C z r hr => ?_⟩
  refine (componentEuclideanBall_card_le_box C z r).trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ d
  have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ r by linarith)
  linarith

/-- Passing to a smaller ball costs the square root of the ratio of the numbers of vertices. -/
theorem ballL2_le_of_subset {d : ℕ} {ω : Configuration d} (C : OpenComponent ω)
    (z w : Vertex d) (r R : ℝ) (v : C → ℝ)
    (hsub : componentEuclideanBall C z r ⊆ componentEuclideanBall C w R)
    (hpos : 0 < (componentEuclideanBall C z r).card) :
    componentBallL2 C z r v ≤
      Real.sqrt (((componentEuclideanBall C w R).card : ℝ) /
        ((componentEuclideanBall C z r).card : ℝ)) * componentBallL2 C w R v := by
  unfold componentBallL2
  have hn : (0 : ℝ) < ((componentEuclideanBall C z r).card : ℝ) := by exact_mod_cast hpos
  have hN : (0 : ℝ) < ((componentEuclideanBall C w R).card : ℝ) := by
    exact_mod_cast hpos.trans_le (Finset.card_le_card hsub)
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have e : ((componentEuclideanBall C w R).card : ℝ) / ((componentEuclideanBall C z r).card : ℝ) *
      ((∑ x ∈ componentEuclideanBall C w R, v x ^ 2) /
        ((componentEuclideanBall C w R).card : ℝ)) =
      (∑ x ∈ componentEuclideanBall C w R, v x ^ 2) /
        ((componentEuclideanBall C z r).card : ℝ) := by
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _) hn.le

/-- A value on a ball is at most the normalised norm times the square root of the number. -/
theorem abs_le_sqrt_card_mul_ballL2 {d : ℕ} {ω : Configuration d} (C : OpenComponent ω)
    (z : Vertex d) (r : ℝ) (v : C → ℝ) (x : C) (hx : x ∈ componentEuclideanBall C z r) :
    |v x| ≤ Real.sqrt ((componentEuclideanBall C z r).card : ℝ) * componentBallL2 C z r v := by
  unfold componentBallL2
  have hn : (0 : ℝ) < ((componentEuclideanBall C z r).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨x, hx⟩
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ hn.ne', ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun y => v y ^ 2)
    (fun _ _ => sq_nonneg _) hx)

/-! ### Corrected planes -/

/-- The combination `∑ q_k Φ_k` of harmonic coordinates is a corrected plane with slope `q`. -/
theorem isCorrectedPlane_sum {d : ℕ} {ω : Configuration d} (C : OpenComponent ω)
    (Φ : Fin d → C → ℝ) (hΦ : IsHarmonicCoordinates C Φ) (q : Fin d → ℝ) :
    IsCorrectedPlane C q (fun x => ∑ k, q k * Φ k x) := by
  have hsum : ∀ S : Finset (Fin d), IsCorrectedPlane C
      (∑ i ∈ S, q i • (Pi.single i 1 : Fin d → ℝ)) (∑ i ∈ S, q i • Φ i) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact isCorrectedPlane_const C 0
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact isCorrectedPlane_add C (isCorrectedPlane_smul C (hΦ i) (q i)) ih
  have h1 : ∑ i, q i • (Pi.single i 1 : Fin d → ℝ) = q := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h2 : ∑ i, q i • Φ i = fun x => ∑ k, q k * Φ k x := by
    funext x
    simp [Finset.sum_apply]
  have h := hsum Finset.univ
  rwa [h1, h2] at h

/-! ### The error on the ball of radius `r` -/

theorem ballL2_error_le {d : ℕ} {ω : Configuration d} (C : OpenComponent ω)
    (Φ : Fin d → C → ℝ) (hΦ : IsHarmonicCoordinates C Φ) (m : ℕ) (δ K κ K₁ : ℝ) (hK : 0 < K)
    (hκ : 0 < κ) (hK₁ : 0 < K₁) (z₀ : Vertex d) (z : C) (s r T : ℝ) (hr : 1 ≤ r) (hrs : r ≤ s)
    (hTr : T ≤ r) (hz : vdist z.val z₀ < s) (hE : EstimatesAt C m δ K κ z.val T)
    (P : MvPolynomial (Fin d) ℝ) (hP : PolyBound K₁ s z₀ P) (q : C → ℝ)
    (hq : componentBallL2 C z₀ (2 * s) (q - restrictContinuumPolynomial C P) ≤
      K₁ * s ^ (1 - δ)) :
    componentBallL2 C z.val r (fun y => q y -
        (eval (fun k => (z.val k : ℝ)) P +
          ∑ k, eval (fun k => (z.val k : ℝ)) (pderiv k P) * (Φ k y - Φ k z))) ≤
      Real.sqrt (((componentEuclideanBall C z₀ (2 * s)).card : ℝ) /
          ((componentEuclideanBall C z.val r).card : ℝ)) * (K₁ * s ^ (1 - δ)) +
        K₁ * r ^ 2 / s + K * (d * K₁) * r ^ (1 / 2 : ℝ) := by
  have hr0 : (0 : ℝ) < r := by linarith
  have hs0 : (0 : ℝ) < s := by linarith
  set g : Fin d → ℝ := fun k => eval (fun k => (z.val k : ℝ)) (pderiv k P) with hg
  set l : C → ℝ := fun y => ∑ k, g k * Φ k y with hl
  set t1 : C → ℝ := q - restrictContinuumPolynomial C P with ht1
  set t2 : C → ℝ := fun y => eval (fun k => (y.val k : ℝ)) P - eval (fun k => (z.val k : ℝ)) P -
    ∑ k, g k * ((y.val k : ℝ) - (z.val k : ℝ)) with ht2
  set t3 : C → ℝ := fun y => ∑ k, g k * (((y.val k : ℝ) - Φ k y) - ((z.val k : ℝ) - Φ k z))
    with ht3
  have hsplit : (fun y => q y - (eval (fun k => (z.val k : ℝ)) P +
      ∑ k, g k * (Φ k y - Φ k z))) = t1 + t2 + t3 := by
    funext y
    have e : ∑ k, g k * (((y.val k : ℝ) - Φ k y) - ((z.val k : ℝ) - Φ k z)) =
        (∑ k, g k * ((y.val k : ℝ) - (z.val k : ℝ))) - ∑ k, g k * (Φ k y - Φ k z) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [Pi.add_apply, ht1, ht2, ht3, Pi.sub_apply, restrictContinuumPolynomial]
    rw [e]
    ring
  -- the distances
  have hzz : dist (latticeEuclideanEmbedding z.val) (latticeEuclideanEmbedding z₀) < s := hz
  have hmem : ∀ x ∈ componentEuclideanBall C z.val r,
      dist (latticeEuclideanEmbedding x.val) (latticeEuclideanEmbedding z.val) < r :=
    fun x hx => (mem_componentEuclideanBall C _ _ _).1 hx
  have hsub : componentEuclideanBall C z.val r ⊆ componentEuclideanBall C z₀ (2 * s) := by
    intro x hx
    rw [mem_componentEuclideanBall]
    have := dist_triangle (latticeEuclideanEmbedding x.val) (latticeEuclideanEmbedding z.val)
      (latticeEuclideanEmbedding z₀)
    have := hmem x hx
    linarith
  have hpos : 0 < (componentEuclideanBall C z.val r).card := by
    have h := hE.dense r hTr
    have : (0 : ℝ) < ((componentEuclideanBall C z.val r).card : ℝ) :=
      lt_of_lt_of_le (by positivity) h
    exact_mod_cast this
  have hzmem : z ∈ componentEuclideanBall C z.val r := by
    rw [mem_componentEuclideanBall, dist_self]
    exact hr0
  have hz2 : ‖latticeEuclideanEmbedding z.val - latticeEuclideanEmbedding z₀‖ < 2 * s := by
    rw [← dist_eq_norm]
    linarith
  have hx2 : ∀ x ∈ componentEuclideanBall C z.val r,
      ‖latticeEuclideanEmbedding x.val - latticeEuclideanEmbedding z₀‖ < 2 * s := by
    intro x hx
    rw [← dist_eq_norm]
    exact (mem_componentEuclideanBall C _ _ _).1 (hsub hx)
  have hgb : ∀ k, |g k| ≤ K₁ := fun k => (hP _ hz2).2.1 k
  have h1 : componentBallL2 C z.val r t1 ≤
      Real.sqrt (((componentEuclideanBall C z₀ (2 * s)).card : ℝ) /
          ((componentEuclideanBall C z.val r).card : ℝ)) * (K₁ * s ^ (1 - δ)) :=
    (ballL2_le_of_subset C z.val z₀ r (2 * s) t1 hsub hpos).trans
      (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _))
  have h2 : componentBallL2 C z.val r t2 ≤ K₁ * r ^ 2 / s := by
    refine componentBallL2_le_of_abs_le C z.val r t2 (by positivity) fun x hx => ?_
    have h := (hP _ (hx2 x hx)).2.2 _ hz2
    have h' : |t2 x| ≤ K₁ * ‖latticeEuclideanEmbedding x.val -
        latticeEuclideanEmbedding z.val‖ ^ 2 / s := h
    refine h'.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK₁.le) hs0.le)
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (hmem x hx).le 2
  have h3 : componentBallL2 C z.val r t3 ≤ K * (d * K₁) * r ^ (1 / 2 : ℝ) := by
    refine componentBallL2_le_of_abs_le C z.val r t3 (by positivity) fun x hx => ?_
    have h := hE.plane g l (isCorrectedPlane_sum C Φ hΦ g) r hTr x hx z hzmem
    have e : (l x - componentSlope C g x) - (l z - componentSlope C g z) = -t3 x := by
      have e' : t3 x = (componentSlope C g x - componentSlope C g z) - (l x - l z) := by
        simp only [ht3, hl, componentSlope, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [e']
      ring
    rw [e, abs_neg] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK.le)
      (by positivity))
    refine (Finset.sum_le_card_nsmul _ _ K₁ fun k _ => hgb k).trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsplit]
  exact (componentBallL2_add_le C z.val r (t1 + t2) t3).trans
    (add_le_add ((componentBallL2_add_le C z.val r t1 t2).trans (add_le_add h1 h2)) h3)

/-! ### The exponents -/

theorem exists_exponents (d : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ τ σ : ℝ, 0 < τ ∧ τ ≤ 1 / 2 ∧ 0 < σ ∧ ∀ s : ℝ, 1 ≤ s →
      (s ^ (1 - τ))⁻¹ * ((s / s ^ (1 - τ)) ^ ((d : ℝ) / 2) * s ^ (1 - δ) +
        (s ^ (1 - τ)) ^ 2 / s + (s ^ (1 - τ)) ^ (1 / 2 : ℝ)) ≤ 3 * s ^ (-σ) := by
  have hd : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  set τ : ℝ := min (1 / 2) (δ / ((d : ℝ) + 2)) with hτ
  set σ : ℝ := min τ (min (δ / 2) (1 / 4)) with hσ
  have hτ0 : 0 < τ := lt_min (by norm_num) (div_pos hδ hd)
  have hτ2 : τ ≤ 1 / 2 := min_le_left _ _
  have hτd : τ * ((d : ℝ) + 2) ≤ δ := (le_div_iff₀ hd).1 (min_le_right _ _)
  have hσ0 : 0 < σ := lt_min hτ0 (lt_min (by linarith) (by norm_num))
  have hσ1 : σ ≤ τ := min_le_left _ _
  have hσ2 : σ ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hσ3 : σ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨τ, σ, hτ0, hτ2, hσ0, fun s hs => ?_⟩
  have hs0 : (0 : ℝ) < s := by linarith
  have e1 : s / s ^ (1 - τ) = s ^ τ := by
    rw [div_eq_iff (Real.rpow_pos_of_pos hs0 _).ne', ← Real.rpow_add hs0,
      show τ + (1 - τ) = 1 by ring, Real.rpow_one]
  have e2 : (s ^ τ) ^ ((d : ℝ) / 2) = s ^ (τ * ((d : ℝ) / 2)) := (Real.rpow_mul hs0.le _ _).symm
  have e3 : (s ^ (1 - τ)) ^ 2 = s ^ ((1 - τ) * 2) := by
    rw [Real.rpow_mul hs0.le, Real.rpow_two]
  have e4 : (s ^ (1 - τ)) ^ (1 / 2 : ℝ) = s ^ ((1 - τ) * (1 / 2)) :=
    (Real.rpow_mul hs0.le _ _).symm
  have e5 : (s ^ (1 - τ))⁻¹ = s ^ (-(1 - τ)) := (Real.rpow_neg hs0.le _).symm
  have e6 : s ^ ((1 - τ) * 2) / s = s ^ ((1 - τ) * 2 - 1) := by
    rw [Real.rpow_sub hs0, Real.rpow_one]
  rw [e1, e2, e3, e4, e5, e6, mul_add, mul_add, ← Real.rpow_add hs0, ← Real.rpow_add hs0,
    ← Real.rpow_add hs0, ← Real.rpow_add hs0]
  have h1 : s ^ (-(1 - τ) + (τ * ((d : ℝ) / 2) + (1 - δ))) ≤ s ^ (-σ) :=
    Real.rpow_le_rpow_of_exponent_le hs (by linarith)
  have h2 : s ^ (-(1 - τ) + ((1 - τ) * 2 - 1)) ≤ s ^ (-σ) :=
    Real.rpow_le_rpow_of_exponent_le hs (by linarith)
  have h3 : s ^ (-(1 - τ) + (1 - τ) * (1 / 2)) ≤ s ^ (-σ) :=
    Real.rpow_le_rpow_of_exponent_le hs (by linarith)
  linarith

/-! ### The piece -/

theorem localComparison_holds (d : ℕ) (_hd : 3 ≤ d) : LocalComparison d := by
  intro m δ K κ K₁ hδ hK hκ hK₁
  obtain ⟨A, hA, hcard⟩ := exists_card_ball_le d
  obtain ⟨τ, σ, hτ, hτ2, hσ, hexp⟩ := exists_exponents d δ hδ
  set M : ℝ := Real.sqrt (A * 2 ^ d / κ) * K₁ + K₁ + K * (d * K₁) with hM
  have hsq : 0 ≤ Real.sqrt (A * 2 ^ d / κ) * K₁ := mul_nonneg (Real.sqrt_nonneg _) hK₁.le
  have hdK : 0 ≤ K * (d * K₁) := mul_nonneg hK.le (mul_nonneg (Nat.cast_nonneg _) hK₁.le)
  have hMpos : 0 < M := by linarith
  refine ⟨σ, 4, 6 * Real.sqrt A * K * M, 2, hσ, by norm_num,
    by have := Real.sqrt_pos.2 hA; positivity, le_rfl, ?_⟩
  intro ω C Φ hΦ T s hT hs z₀ e he hz hE P hP q hqh hq
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hs4 : T ^ 4 ≤ s := by
    rw [← Real.rpow_natCast T 4]
    exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := le_trans (one_le_pow₀ hT1) hs4
  have hs0 : (0 : ℝ) < s := by linarith
  set r : ℝ := s ^ (1 - τ) with hr
  have h2T : 2 * T ≤ r := by
    have h1 : T ^ 2 ≤ r := by
      have h2 : (T ^ 4) ^ (1 / 2 : ℝ) = T ^ 2 := by
        rw [← Real.sqrt_eq_rpow, show T ^ 4 = (T ^ 2) ^ 2 by ring,
          Real.sqrt_sq (sq_nonneg T)]
      calc T ^ 2 = (T ^ 4) ^ (1 / 2 : ℝ) := h2.symm
        _ ≤ s ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hs4 (by norm_num)
        _ ≤ r := Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
    have h3 : 2 * T ≤ T ^ 2 := by nlinarith
    linarith
  have hr1 : (1 : ℝ) ≤ r := by linarith
  have hr0 : (0 : ℝ) < r := by linarith
  have hrs : r ≤ s := by
    calc r ≤ s ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
      _ = s := Real.rpow_one s
  have hTr : T ≤ r := by linarith
  set z : Vertex d := e.1.val with hzdef
  set g : Fin d → ℝ := fun k => eval (fun k => (z k : ℝ)) (pderiv k P) with hg
  set l : C → ℝ := fun y => ∑ k, g k * Φ k y with hl
  set v : C → ℝ := fun y => q y - (eval (fun k => (z k : ℝ)) P +
    ∑ k, g k * (Φ k y - Φ k e.1)) with hv
  -- `v` is harmonic on all of the component
  have hlh : ∀ x, componentLaplacian C l x = 0 :=
    (isCorrectedPlane_sum C Φ hΦ g).1.1
  have hvh : ∀ x, componentLaplacian C v x = 0 := by
    intro x
    have hdiff : ∀ y, v y - v x = (q y - q x) - (l y - l x) := by
      intro y
      simp only [hv, hl, mul_sub, Finset.sum_sub_distrib]
      ring
    have h1 := hqh x
    have h2 := hlh x
    unfold componentLaplacian at h1 h2 ⊢
    simp only [hdiff, Finset.sum_sub_distrib] at h1 h2 ⊢
    rw [h1, h2, sub_zero]
  -- the bound on the ball of radius `r`
  have hcr : κ * r ^ d ≤ ((componentEuclideanBall C z r).card : ℝ) := hE.dense r hTr
  have hcrpos : (0 : ℝ) < ((componentEuclideanBall C z r).card : ℝ) :=
    lt_of_lt_of_le (by positivity) hcr
  have hc2 : ((componentEuclideanBall C z₀ (2 * s)).card : ℝ) ≤ A * (2 * s) ^ d :=
    hcard ω C z₀ (2 * s) (by linarith)
  have hratio : ((componentEuclideanBall C z₀ (2 * s)).card : ℝ) /
      ((componentEuclideanBall C z r).card : ℝ) ≤ A * 2 ^ d / κ * (s / r) ^ d := by
    rw [div_le_iff₀ hcrpos]
    refine hc2.trans ?_
    have : A * (2 * s) ^ d = A * 2 ^ d / κ * (s / r) ^ d * (κ * r ^ d) := by
      rw [mul_pow, div_pow]
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hcr (by positivity)
  have hsqrt : Real.sqrt (((componentEuclideanBall C z₀ (2 * s)).card : ℝ) /
      ((componentEuclideanBall C z r).card : ℝ)) ≤
        Real.sqrt (A * 2 ^ d / κ) * (s / r) ^ ((d : ℝ) / 2) := by
    refine (Real.sqrt_le_sqrt hratio).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((s / r) ^ d), ← Real.rpow_natCast (s / r) d,
      ← Real.rpow_mul (by positivity)]
    ring_nf
  set E : ℝ := (s / r) ^ ((d : ℝ) / 2) * s ^ (1 - δ) + r ^ 2 / s + r ^ (1 / 2 : ℝ) with hEdef
  have hE0 : 0 ≤ E := by positivity
  have hvr : componentBallL2 C z r v ≤ M * E := by
    have h := ballL2_error_le C Φ hΦ m δ K κ K₁ hK hκ hK₁ z₀ e.1 s r T hr1 hrs hTr hz hE P hP q hq
    refine h.trans ?_
    have h1 : Real.sqrt (((componentEuclideanBall C z₀ (2 * s)).card : ℝ) /
        ((componentEuclideanBall C z r).card : ℝ)) * (K₁ * s ^ (1 - δ)) ≤
          Real.sqrt (A * 2 ^ d / κ) * K₁ * ((s / r) ^ ((d : ℝ) / 2) * s ^ (1 - δ)) := by
      refine (mul_le_mul_of_nonneg_right hsqrt (by positivity)).trans (le_of_eq ?_)
      ring
    have h2 : Real.sqrt (A * 2 ^ d / κ) * K₁ ≤ M := by linarith
    have h3 : K₁ ≤ M := by linarith
    have h4 : K * (d * K₁) ≤ M := by linarith
    have ha : 0 ≤ (s / r) ^ ((d : ℝ) / 2) * s ^ (1 - δ) := by positivity
    have hb : 0 ≤ r ^ 2 / s := by positivity
    have hc : 0 ≤ r ^ (1 / 2 : ℝ) := by positivity
    have e2 : K₁ * r ^ 2 / s = K₁ * (r ^ 2 / s) := by ring
    rw [e2, hEdef]
    nlinarith [h1, mul_le_mul_of_nonneg_right h2 ha, mul_le_mul_of_nonneg_right h3 hb,
      mul_le_mul_of_nonneg_right h4 hc]
  -- down to the radius `T`, and then to single vertices
  obtain ⟨c, hc⟩ := hE.const v hvh r h2T
  have hcT := hc T le_rfl (by linarith)
  have hpt : ∀ x ∈ componentEuclideanBall C z T,
      |v x - c| ≤ Real.sqrt A * T ^ ((d : ℝ) / 2) * (K * (T / r) * (M * E)) := by
    intro x hx
    refine (abs_le_sqrt_card_mul_ballL2 C z T (fun y => v y - c) x hx).trans ?_
    have h1 : Real.sqrt ((componentEuclideanBall C z T).card : ℝ) ≤
        Real.sqrt A * T ^ ((d : ℝ) / 2) := by
      refine (Real.sqrt_le_sqrt (hcard ω C z T hT1)).trans (le_of_eq ?_)
      rw [Real.sqrt_mul hA.le, Real.sqrt_eq_rpow (T ^ d), ← Real.rpow_natCast T d,
        ← Real.rpow_mul hT0.le]
      ring_nf
    have h2 : componentBallL2 C z T (fun y => v y - c) ≤ K * (T / r) * (M * E) :=
      hcT.trans (mul_le_mul_of_nonneg_left hvr (by positivity))
    exact mul_le_mul h1 h2 (componentBallL2_nonneg _ _ _ _) (by positivity)
  have h1m : e.1 ∈ componentEuclideanBall C z T := by
    rw [mem_componentEuclideanBall, dist_self]
    exact hT0
  have h2m : e.2 ∈ componentEuclideanBall C z T := by
    obtain ⟨i, hi⟩ := he
    have hdist : dist (latticeEuclideanEmbedding e.2.val) (latticeEuclideanEmbedding z) = 1 := by
      have : latticeEuclideanEmbedding e.2.val - latticeEuclideanEmbedding z =
          EuclideanSpace.single i (1 : ℝ) := by
        ext k
        change (e.2.val k : ℝ) - (z k : ℝ) = _
        rw [hi]
        by_cases h : k = i
        · subst h; simp [hzdef]
        · simp [hzdef, h]
      rw [dist_eq_norm, this, PiLp.norm_single, norm_one]
    rw [mem_componentEuclideanBall, hdist]
    linarith
  -- the increment of `v` is the error in the statement
  have hinc : (q e.1 - q e.2) - polyGrad P (fun k => (z k : ℝ)) (fun k => Φ k e.1 - Φ k e.2) =
      (v e.1 - c) - (v e.2 - c) := by
    have hpg : polyGrad P (fun k => (z k : ℝ)) (fun k => Φ k e.1 - Φ k e.2) =
        ∑ k, g k * (Φ k e.1 - Φ k e.2) := rfl
    rw [hpg]
    simp only [hv, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hinc]
  refine (abs_sub _ _).trans ((add_le_add (hpt _ h1m) (hpt _ h2m)).trans ?_)
  have hEs : r⁻¹ * E ≤ 3 * s ^ (-σ) := hexp s hs1
  have hTpow : T ^ ((d : ℝ) / 2) * T ≤ T ^ (d + 1) := by
    rw [pow_succ]
    refine mul_le_mul_of_nonneg_right ?_ hT0.le
    rw [← Real.rpow_natCast T d]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      linarith)
  have key : Real.sqrt A * T ^ ((d : ℝ) / 2) * (K * (T / r) * (M * E)) =
      (Real.sqrt A * K * M) * (T ^ ((d : ℝ) / 2) * T) * (r⁻¹ * E) := by
    ring
  have hle : (Real.sqrt A * K * M) * (T ^ ((d : ℝ) / 2) * T) * (r⁻¹ * E) ≤
      (Real.sqrt A * K * M) * T ^ (d + 1) * (3 * s ^ (-σ)) := by
    have h0 : 0 ≤ Real.sqrt A * K * M := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hTpow h0) hEs
      (mul_nonneg (inv_nonneg.2 hr0.le) hE0) (mul_nonneg h0 (by positivity))
  rw [key]
  calc _ ≤ (Real.sqrt A * K * M) * T ^ (d + 1) * (3 * s ^ (-σ)) +
        (Real.sqrt A * K * M) * T ^ (d + 1) * (3 * s ^ (-σ)) := add_le_add hle hle
    _ = 6 * Real.sqrt A * K * M * T ^ (d + 1) * s ^ (-σ) := by ring

end RigidityDecay

#print axioms RigidityDecay.localComparison_holds
