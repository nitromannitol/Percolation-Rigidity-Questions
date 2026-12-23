/-
`HarmonicInterpolation` (piece M4).  The piece is cut into lemmas, each stated as a
`def ... : Prop`; it is derived from them and then they are proved.
-/
import RapidDecay.PiecesMoments

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Topology Classical ComplexConjugate
open MvPolynomial

namespace RigidityDecay

open LatticeProb.Percolation Rigidity.Proofs.Regularity

/-- The complex coordinate `((a + i b) · (x - z₀)) / s`. -/
noncomputable def zetaCoord {d : ℕ} (a b z₀ : Fin d → ℝ) (s : ℝ) (x : Fin d → ℝ) : ℂ :=
  (∑ k, ((a k : ℂ) + Complex.I * (b k : ℂ)) * ((x k : ℂ) - (z₀ k : ℂ))) / (s : ℂ)

/-! ### Lemma A: one direction which is good for `N` vectors at once -/

def DirectionExists (d N : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ v : Fin N → (Fin d → ℝ), ∃ a : Fin d → ℝ,
    (∑ k, a k ^ 2 = 1) ∧ ∀ n, c * ‖v n‖ ≤ |∑ k, a k * v n k|

/-- A unit vector orthogonal to a given one. -/
def OrthogonalUnit (d : ℕ) : Prop :=
  ∀ a : Fin d → ℝ, ∑ k, a k ^ 2 = 1 →
    ∃ b : Fin d → ℝ, (∑ k, b k ^ 2 = 1) ∧ ∑ k, a k * b k = 0

/-! ### Lemma B: the real part of a complex polynomial in the complex coordinate -/

def HarmonicRealPart (d m : ℕ) : Prop :=
  ∀ F : Polynomial ℂ, F.natDegree ≤ m → ∀ a b z₀ : Fin d → ℝ, ∑ k, a k ^ 2 = 1 →
    ∑ k, b k ^ 2 = 1 → ∑ k, a k * b k = 0 → ∀ s : ℝ, 0 < s →
    ∃ P : MvPolynomial (Fin d) ℝ, P ∈ harmonicPolynomials d m ∧
      (∀ x : Fin d → ℝ, eval x P = s * (F.eval (zetaCoord a b z₀ s x)).re) ∧
      ∀ (x : Fin d → ℝ) (k : Fin d), eval x (pderiv k P) =
        (F.derivative.eval (zetaCoord a b z₀ s x) * ((a k : ℂ) + Complex.I * (b k : ℂ))).re

/-! ### Lemma C: the polynomial of one variable and its bounds on the disc of radius 2 -/

def PrimitiveBounds (m : ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ w : Fin m → ℂ, (∀ j, ‖w j‖ ≤ 1) → ∀ i : Fin m,
    ∃ F : Polynomial ℂ, F.natDegree ≤ m ∧
      F.derivative = ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (w j)) ∧
      ∀ t : ℂ, ‖t‖ ≤ 2 → ‖F.eval t‖ ≤ K ∧ ‖F.derivative.eval t‖ ≤ K ∧
        ∀ u : ℂ, ‖u‖ ≤ 2 →
          ‖F.eval u - F.eval t - F.derivative.eval t * (u - t)‖ ≤ K * ‖u - t‖ ^ 2

/-! ### Lemma D: the complex coordinate is a contraction, and the bounds on the polynomial -/

def ZetaContraction (d : ℕ) : Prop :=
  ∀ a b z₀ : Fin d → ℝ, ∑ k, a k ^ 2 = 1 → ∑ k, b k ^ 2 = 1 → ∑ k, a k * b k = 0 →
    ∀ s : ℝ, 0 < s → ∀ x y : EuclideanSpace ℝ (Fin d),
    ‖zetaCoord a b z₀ s (fun k => y k) - zetaCoord a b z₀ s (fun k => x k)‖ ≤ ‖y - x‖ / s

def PolyBoundOfRealPart (d : ℕ) : Prop :=
  ∀ (F : Polynomial ℂ) (K : ℝ), 0 < K → ∀ s : ℝ, 0 < s → ∀ (z₀ : Vertex d) (a b : Fin d → ℝ),
    ∑ k, a k ^ 2 = 1 → ∑ k, b k ^ 2 = 1 → ∑ k, a k * b k = 0 →
    (∀ t : ℂ, ‖t‖ ≤ 2 → ‖F.eval t‖ ≤ K ∧ ‖F.derivative.eval t‖ ≤ K ∧
      ∀ u : ℂ, ‖u‖ ≤ 2 →
        ‖F.eval u - F.eval t - F.derivative.eval t * (u - t)‖ ≤ K * ‖u - t‖ ^ 2) →
    ∀ P : MvPolynomial (Fin d) ℝ,
    (∀ x : Fin d → ℝ,
      eval x P = s * (F.eval (zetaCoord a b (fun k => (z₀ k : ℝ)) s x)).re) →
    (∀ (x : Fin d → ℝ) (k : Fin d), eval x (pderiv k P) =
      (F.derivative.eval (zetaCoord a b (fun k => (z₀ k : ℝ)) s x) *
        ((a k : ℂ) + Complex.I * (b k : ℂ))).re) →
    PolyBound K s z₀ P

/-- The Euclidean distance of two vertices is at most `√d` times the maximum norm. -/
def VdistLeSqrtNorm (d : ℕ) : Prop :=
  ∀ x y : Vertex d, vdist x y ≤ Real.sqrt d * ‖fun k => (x k : ℝ) - (y k : ℝ)‖

/-! ### The piece -/

/-- The gradient of the real part, in one direction. -/
theorem polyGrad_of_realPart {d : ℕ} (F : Polynomial ℂ) (a b z₀ : Fin d → ℝ) (s : ℝ)
    (P : MvPolynomial (Fin d) ℝ)
    (hgrad : ∀ (x : Fin d → ℝ) (k : Fin d), eval x (pderiv k P) =
      (F.derivative.eval (zetaCoord a b z₀ s x) * ((a k : ℂ) + Complex.I * (b k : ℂ))).re)
    (x v : Fin d → ℝ) :
    polyGrad P x v = (F.derivative.eval (zetaCoord a b z₀ s x) *
      ∑ k, ((a k : ℂ) + Complex.I * (b k : ℂ)) * (v k : ℂ)).re := by
  unfold polyGrad
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hgrad, ← mul_assoc, Complex.re_mul_ofReal]

/-! ### The lemmas -/

/-- The polynomial whose coefficients are the real parts of those of `Q`. -/
noncomputable def rePart {d : ℕ} (Q : MvPolynomial (Fin d) ℂ) : MvPolynomial (Fin d) ℝ :=
  ∑ m ∈ Q.support, monomial m (Q.coeff m).re

theorem coeff_rePart {d : ℕ} (Q : MvPolynomial (Fin d) ℂ) (m : Fin d →₀ ℕ) :
    (rePart Q).coeff m = (Q.coeff m).re := by
  unfold rePart
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, Complex.zero_re]

theorem rePart_add {d : ℕ} (P Q : MvPolynomial (Fin d) ℂ) :
    rePart (P + Q) = rePart P + rePart Q := by
  ext m
  simp [coeff_rePart]

theorem rePart_zero {d : ℕ} : rePart (0 : MvPolynomial (Fin d) ℂ) = 0 := by
  ext m
  simp [coeff_rePart]

theorem rePart_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin d) ℂ) :
    rePart (∑ i ∈ s, f i) = ∑ i ∈ s, rePart (f i) := by
  ext m
  simp [coeff_rePart, coeff_sum, Complex.re_sum]

theorem rePart_monomial {d : ℕ} (m : Fin d →₀ ℕ) (c : ℂ) :
    rePart (monomial m c) = monomial m c.re := by
  ext n
  rw [coeff_rePart, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

theorem pderiv_rePart {d : ℕ} (k : Fin d) (Q : MvPolynomial (Fin d) ℂ) :
    pderiv k (rePart Q) = rePart (pderiv k Q) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [rePart_monomial, pderiv_monomial, pderiv_monomial, rePart_monomial]
    congr 1
    simp [Complex.mul_re]
  | add P Q hP hQ => rw [rePart_add, map_add, map_add, rePart_add, hP, hQ]

theorem eval_rePart {d : ℕ} (x : Fin d → ℝ) (Q : MvPolynomial (Fin d) ℂ) :
    eval x (rePart Q) = (eval (fun k => (x k : ℂ)) Q).re := by
  induction Q using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [rePart_monomial, eval_monomial, eval_monomial]
    have : (m.prod fun n e => ((x n : ℂ)) ^ e) = ((m.prod fun n e => x n ^ e : ℝ) : ℂ) := by
      simp [Finsupp.prod]
    rw [this, Complex.re_mul_ofReal]
  | add P Q hP hQ => rw [rePart_add, map_add, map_add, Complex.add_re, hP, hQ]

theorem totalDegree_rePart_le {d : ℕ} (Q : MvPolynomial (Fin d) ℂ) :
    (rePart Q).totalDegree ≤ Q.totalDegree := by
  refine Finset.sup_mono fun m hm => ?_
  rw [mem_support_iff, coeff_rePart] at hm
  rw [mem_support_iff]
  intro h
  exact hm (by rw [h, Complex.zero_re])

theorem harmonicRealPart_holds (d m : ℕ) : HarmonicRealPart d m := by
  intro F hF a b z₀ ha hb hab s hs
  set w : Fin d → ℂ := fun k => ((a k : ℂ) + Complex.I * (b k : ℂ)) / (s : ℂ) with hw
  set L : MvPolynomial (Fin d) ℂ := ∑ k, C (w k) * (X k - C (z₀ k : ℂ)) with hL
  set Q : MvPolynomial (Fin d) ℂ := Polynomial.aeval L F with hQ
  have hevalL : ∀ x : Fin d → ℝ, eval (fun k => (x k : ℂ)) L = zetaCoord a b z₀ s x := by
    intro x
    rw [hL, map_sum, zetaCoord, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, map_sub, eval_C, eval_X, hw]
    ring
  have heval : ∀ (G : Polynomial ℂ) (x : Fin d → ℝ),
      eval (fun k => (x k : ℂ)) (Polynomial.aeval L G) = G.eval (zetaCoord a b z₀ s x) := by
    intro G x
    have h := Polynomial.aeval_algHom_apply
      (MvPolynomial.aeval (R := ℂ) (fun k => (x k : ℂ))) L G
    rw [MvPolynomial.aeval_eq_eval] at h
    exact h.symm.trans (by rw [hevalL, Polynomial.coe_aeval_eq_eval])
  have hpL : ∀ k, pderiv k L = C (w k) := by
    intro k
    rw [hL, map_sum, Finset.sum_eq_single k]
    · rw [pderiv_C_mul, map_sub, pderiv_X_self, pderiv_C, sub_zero, mul_one]
    · intro j _ hj
      rw [pderiv_C_mul, map_sub, pderiv_X_of_ne hj, pderiv_C, sub_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
  have hder : ∀ (G : Polynomial ℂ) (k : Fin d),
      pderiv k (Polynomial.aeval L G) = Polynomial.aeval L G.derivative * C (w k) := by
    intro G k
    rw [Derivation.map_aeval, hpL, smul_eq_mul]
  have hsq : ∑ k, w k ^ 2 = 0 := by
    have h1 : ∑ k, ((a k : ℂ) + Complex.I * (b k : ℂ)) ^ 2 = 0 := by
      have : ∀ k, ((a k : ℂ) + Complex.I * (b k : ℂ)) ^ 2 =
          ((a k ^ 2 : ℝ) : ℂ) - ((b k ^ 2 : ℝ) : ℂ) + 2 * Complex.I * ((a k * b k : ℝ) : ℂ) := by
        intro k
        push_cast
        linear_combination ((b k : ℂ) ^ 2) * Complex.I_sq
      simp only [this]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sum, ha, hb, hab]
      simp
    simp only [hw, div_pow]
    rw [← Finset.sum_div, h1, zero_div]
  have hQdeg : Q.totalDegree ≤ m := by
    have hLdeg : L.totalDegree ≤ 1 := by
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_sub_C_le _ _).trans (totalDegree_X k).le
    rw [hQ, Polynomial.aeval_eq_sum_range]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
    refine (totalDegree_smul_le _ _).trans ((totalDegree_pow _ _).trans ?_)
    have hi' : i ≤ m := (Nat.le_of_lt_succ (Finset.mem_range.1 hi)).trans hF
    exact (Nat.mul_le_mul hi' hLdeg).trans (by omega)
  have hlap : ∑ k, pderiv k (pderiv k Q) = 0 := by
    have : ∀ k, pderiv k (pderiv k Q) =
        Polynomial.aeval L F.derivative.derivative * C (w k ^ 2) := by
      intro k
      rw [hQ, hder, pderiv_mul, hder, pderiv_C, mul_zero, add_zero, C_pow, pow_two, mul_assoc]
    simp only [this]
    rw [← Finset.mul_sum, ← map_sum, hsq, map_zero, mul_zero]
  have hmem : rePart Q ∈ harmonicPolynomials d m := by
    rw [mem_harmonicPolynomials]
    refine ⟨(totalDegree_rePart_le Q).trans hQdeg, ?_⟩
    change ∑ k, pderiv k (pderiv k (rePart Q)) = 0
    simp only [pderiv_rePart]
    rw [← rePart_sum, hlap, rePart_zero]
  refine ⟨s • rePart Q, Submodule.smul_mem _ _ hmem, fun x => ?_, fun x k => ?_⟩
  · rw [smul_eval, eval_rePart, hQ, heval]
  · rw [Derivation.map_smul, smul_eval, pderiv_rePart, eval_rePart, hQ, hder, map_mul, eval_C,
      heval, ← Complex.re_ofReal_mul]
    congr 1
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    simp only [hw]
    field_simp

theorem zetaContraction_holds (d : ℕ) : ZetaContraction d := by
  intro a b z₀ ha hb hab s hs x y
  set v : Fin d → ℝ := fun k => y k - x k with hv
  set α : ℝ := ∑ k, a k * v k with hα
  set β : ℝ := ∑ k, b k * v k with hβ
  have hdiff : zetaCoord a b z₀ s (fun k => y k) - zetaCoord a b z₀ s (fun k => x k) =
      ((α : ℂ) + Complex.I * (β : ℂ)) / (s : ℂ) := by
    unfold zetaCoord
    rw [div_sub_div_same, ← Finset.sum_sub_distrib, hα, hβ]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hv]
    push_cast
    ring
  have hbessel : α ^ 2 + β ^ 2 ≤ ∑ k, v k ^ 2 := by
    have h0 : 0 ≤ ∑ k, (v k - α * a k - β * b k) ^ 2 :=
      Finset.sum_nonneg fun k _ => sq_nonneg _
    have h1 : ∑ k, (v k - α * a k - β * b k) ^ 2 =
        (∑ k, v k ^ 2) - 2 * α * (∑ k, a k * v k) - 2 * β * (∑ k, b k * v k)
          + α ^ 2 * (∑ k, a k ^ 2) + β ^ 2 * (∑ k, b k ^ 2) + 2 * α * β * (∑ k, a k * b k) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h1, ← hα, ← hβ, ha, hb, hab] at h0
    nlinarith
  have hnorm : ‖y - x‖ ^ 2 = ∑ k, v k ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [hdiff, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le]
  refine div_le_div_of_nonneg_right ?_ hs.le
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [Complex.sq_norm, hnorm, mul_comm Complex.I, Complex.normSq_add_mul_I]
  exact hbessel

theorem primitiveBounds_holds (m : ℕ) : PrimitiveBounds m := by
  refine ⟨((m : ℝ) + 2) * 3 ^ m, by positivity, fun w hw i => ?_⟩
  set G : Polynomial ℂ := ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (w j)) with hG
  set F : Polynomial ℂ := ∑ n ∈ Finset.range (G.natDegree + 1),
    Polynomial.C (G.coeff n / ((n : ℂ) + 1)) * Polynomial.X ^ (n + 1) with hF
  have hm : 1 ≤ m := by
    have := i.isLt
    omega
  have hcard : (Finset.univ.erase i : Finset (Fin m)).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hGdeg : G.natDegree ≤ m - 1 := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    simp [hcard]
  have hFder : F.derivative = G := by
    rw [hF, Polynomial.derivative_sum]
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow G]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Polynomial.derivative_C_mul_X_pow, Nat.add_sub_cancel]
    congr 2
    have : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast
    field_simp
  have hFdeg : F.natDegree ≤ m := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have := Finset.mem_range.1 hn
    omega
  have hF0 : F.eval 0 = 0 := by
    rw [hF, Polynomial.eval_finsetSum]
    exact Finset.sum_eq_zero fun n _ => by simp
  -- the factors are at most `3` on the disc
  have hprod : ∀ (S : Finset (Fin m)), S.card ≤ m → ∀ t : ℂ, ‖t‖ ≤ 2 →
      ‖(∏ j ∈ S, (Polynomial.X - Polynomial.C (w j))).eval t‖ ≤ 3 ^ m := by
    intro S hS t ht
    rw [Polynomial.eval_prod, norm_prod]
    refine le_trans (Finset.prod_le_prod (fun j _ => norm_nonneg _) (g := fun _ => (3 : ℝ))
      fun j _ => ?_) ?_
    · rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact (norm_sub_le _ _).trans (by linarith [hw j])
    · rw [Finset.prod_const]
      exact pow_le_pow_right₀ (by norm_num) hS
  have hSm : (Finset.univ.erase i : Finset (Fin m)).card ≤ m := by omega
  have hGb : ∀ t : ℂ, ‖t‖ ≤ 2 → ‖G.eval t‖ ≤ 3 ^ m := fun t ht => hprod _ hSm t ht
  have hG'b : ∀ t : ℂ, ‖t‖ ≤ 2 → ‖G.derivative.eval t‖ ≤ m * 3 ^ m := by
    intro t ht
    rw [hG, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_card_nsmul _ _ (3 ^ m : ℝ) fun j _ => ?_) ?_
    · rw [Polynomial.derivative_X_sub_C, mul_one]
      exact hprod _ (le_trans (Finset.card_le_card (Finset.erase_subset _ _)) hSm) t ht
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSm) (by positivity)
  have hconv : Convex ℝ (Metric.closedBall (0 : ℂ) 2) := convex_closedBall _ _
  have hmem : ∀ t : ℂ, t ∈ Metric.closedBall (0 : ℂ) 2 ↔ ‖t‖ ≤ 2 := fun t =>
    mem_closedBall_zero_iff
  have h3 : (0 : ℝ) ≤ 3 ^ m := by positivity
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨F, hFdeg, hFder, fun t ht => ⟨?_, ?_, fun u hu => ?_⟩⟩
  · have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => F.eval z) (f' := fun z => G.eval z) (C := 3 ^ m) (x := 0) (y := t)
      (fun z _ => by
        rw [← hFder]
        exact (F.hasDerivAt z).hasDerivWithinAt)
      (fun z hz => hGb z ((hmem z).1 hz)) ((hmem 0).2 (by simp)) ((hmem t).2 ht)
    rw [hF0, sub_zero, sub_zero] at h
    refine h.trans (le_trans (mul_le_mul_of_nonneg_left ht h3) ?_)
    nlinarith
  · rw [hFder]
    refine (hGb t ht).trans ?_
    nlinarith
  · rw [hFder]
    have hseg : segment ℝ t u ⊆ Metric.closedBall (0 : ℂ) 2 :=
      hconv.segment_subset ((hmem t).2 ht) ((hmem u).2 hu)
    have hGlip : ∀ v ∈ segment ℝ t u, ‖G.eval v - G.eval t‖ ≤ m * 3 ^ m * ‖u - t‖ := by
      intro v hv
      have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun z => G.eval z) (f' := fun z => G.derivative.eval z) (C := m * 3 ^ m)
        (x := t) (y := v) (fun z _ => (G.hasDerivAt z).hasDerivWithinAt)
        (fun z hz => hG'b z ((hmem z).1 hz)) ((hmem t).2 ht) (hseg hv)
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hv
      have : p • t + q • u - t = q • (u - t) := by
        rw [show p = 1 - q by linarith, sub_smul, one_smul, smul_sub]
        abel
      rw [this, norm_smul, Real.norm_of_nonneg hq]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    have h := (convex_segment t u).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => F.eval z - G.eval t * z) (f' := fun z => G.eval z - G.eval t)
      (C := m * 3 ^ m * ‖u - t‖) (x := t) (y := u)
      (fun z _ => by
        have h1 : HasDerivAt (fun z => F.eval z) (G.eval z) z := by
          rw [← hFder]
          exact F.hasDerivAt z
        have h2 : HasDerivAt (fun z => G.eval t * z) (G.eval t) z := by
          simpa using (hasDerivAt_id z).const_mul (G.eval t)
        exact (h1.sub h2).hasDerivWithinAt)
      hGlip (left_mem_segment ℝ t u) (right_mem_segment ℝ t u)
    have e : F.eval u - F.eval t - G.eval t * (u - t) =
        (F.eval u - G.eval t * u) - (F.eval t - G.eval t * t) := by ring
    rw [e]
    refine h.trans ?_
    rw [mul_assoc, ← pow_two]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith

theorem polyBoundOfRealPart_holds (d : ℕ) : PolyBoundOfRealPart d := by
  intro F K hK s hs z₀ a b ha hb hab hF P hval hgrad
  set z₀r : Fin d → ℝ := fun k => (z₀ k : ℝ) with hz₀r
  have h0 : zetaCoord a b z₀r s (fun k => latticeEuclideanEmbedding z₀ k) = 0 := by
    have : ∀ k, latticeEuclideanEmbedding z₀ k = z₀r k := fun _ => rfl
    simp [zetaCoord, this]
  have hζ : ∀ y : EuclideanSpace ℝ (Fin d), ‖y - latticeEuclideanEmbedding z₀‖ < 2 * s →
      ‖zetaCoord a b z₀r s (fun k => y k)‖ ≤ 2 := by
    intro y hy
    have h := zetaContraction_holds d a b z₀r ha hb hab s hs (latticeEuclideanEmbedding z₀) y
    rw [h0, sub_zero] at h
    refine h.trans ?_
    rw [div_le_iff₀ hs]
    exact hy.le
  -- the two components of one coordinate
  have hunit : ∀ k, ‖(a k : ℂ) + Complex.I * (b k : ℂ)‖ ≤ 1 := by
    intro k
    have h := zetaContraction_holds d a b 0 ha hb hab 1 one_pos 0 (EuclideanSpace.single k 1)
    have e1 : zetaCoord a b 0 1 (fun j => (0 : EuclideanSpace ℝ (Fin d)) j) = 0 := by
      simp [zetaCoord]
    have e2 : zetaCoord a b 0 1 (fun j => (EuclideanSpace.single k (1 : ℝ)) j) =
        (a k : ℂ) + Complex.I * (b k : ℂ) := by
      unfold zetaCoord
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        simp [hj]
      · intro h
        exact absurd (Finset.mem_univ k) h
    rw [e1, e2, sub_zero, sub_zero, div_one] at h
    simpa using h
  intro y hy
  have hy2 := hζ y hy
  obtain ⟨h1, h2, _⟩ := hF _ hy2
  refine ⟨?_, fun k => ?_, fun x hx => ?_⟩
  · rw [hval, abs_mul, abs_of_pos hs, mul_comm K]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans h1) hs.le
  · rw [hgrad]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hunit k)).trans h2
  · have hx2 := hζ x hx
    set ζx : ℂ := zetaCoord a b z₀r s (fun k => x k) with hζx
    set ζy : ℂ := zetaCoord a b z₀r s (fun k => y k) with hζy
    have hsum : ∑ k, ((a k : ℂ) + Complex.I * (b k : ℂ)) * (((y k - x k : ℝ)) : ℂ) =
        (s : ℂ) * (ζy - ζx) := by
      have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      rw [hζy, hζx]
      unfold zetaCoord
      rw [div_sub_div_same, mul_div_cancel₀ _ hs0, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      ring
    have hmain : eval (fun k => y k) P - eval (fun k => x k) P -
        polyGrad P (fun k => x k) (fun k => y k - x k) =
        s * (F.eval ζy - F.eval ζx - F.derivative.eval ζx * (ζy - ζx)).re := by
      rw [polyGrad_of_realPart F a b z₀r s P hgrad, hval, hval, ← hζx, ← hζy, hsum,
        mul_left_comm, Complex.re_ofReal_mul]
      simp only [Complex.sub_re]
      ring
    rw [hmain, abs_mul, abs_of_pos hs]
    have h3 := (hF ζx hx2).2.2 ζy hy2
    have h4 : ‖ζy - ζx‖ ≤ ‖y - x‖ / s := zetaContraction_holds d a b z₀r ha hb hab s hs x y
    have h5 : ‖ζy - ζx‖ ^ 2 ≤ (‖y - x‖ / s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    calc s * |(F.eval ζy - F.eval ζx - F.derivative.eval ζx * (ζy - ζx)).re|
        ≤ s * (K * (‖y - x‖ / s) ^ 2) :=
          mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
            (h3.trans (mul_le_mul_of_nonneg_left h5 hK.le))) hs.le
      _ = K * ‖y - x‖ ^ 2 / s := by
          field_simp

theorem directionExists_holds (d N : ℕ) (hd : 3 ≤ d) : DirectionExists d N := by
  set M : ℕ := N * (d - 1) + d with hM
  set u : Fin M → Fin d → ℝ := fun j i => ((j : ℕ) : ℝ) ^ (i : ℕ) with hu
  set r : Fin M → ℝ := fun j => Real.sqrt (∑ i, u j i ^ 2) with hr
  have hr0 : ∀ j, 0 < r j := by
    intro j
    refine Real.sqrt_pos.2 ?_
    refine Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
    simp [hu]
  set a : Fin M → Fin d → ℝ := fun j i => u j i / r j with ha
  have hunit : ∀ j, ∑ i, a j i ^ 2 = 1 := by
    intro j
    have h : r j ^ 2 = ∑ i, u j i ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
    simp only [ha, div_pow]
    rw [← Finset.sum_div, ← h, div_self (pow_ne_zero _ (hr0 j).ne')]
  set f : Fin M → (Fin d → ℝ) → ℝ := fun j v => ∑ i, a j i * v i with hf
  have hfsmul : ∀ j (t : ℝ) v, f j (t • v) = t * f j v := by
    intro j t v
    simp only [hf, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  set g : Finset (Fin M) → (Fin d → ℝ) → ℝ := fun S v => ∑ j ∈ S, |f j v| with hg
  have hgcont : ∀ S, Continuous (g S) := by
    intro S
    refine continuous_finsetSum _ fun j _ => Continuous.abs ?_
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  -- `d` of the directions have no common orthogonal vector
  have hgpos : ∀ S : Finset (Fin M), S.card = d → ∀ v : Fin d → ℝ, v ≠ 0 → 0 < g S v := by
    intro S hS v hv
    refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => abs_nonneg _) fun h => hv ?_
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => abs_nonneg _).1 h.symm
    let e : Fin d ≃ S := (S.equivFinOfCardEq hS).symm
    refine Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero
      (f := fun k => (((e k : Fin M) : ℕ) : ℝ)) ?_ ?_
    · intro k l hkl
      have : ((e k : Fin M) : ℕ) = ((e l : Fin M) : ℕ) := Nat.cast_injective (R := ℝ) hkl
      exact e.injective (Subtype.ext (Fin.ext this))
    · intro k
      have h0 : f (e k : Fin M) v = 0 := abs_eq_zero.1 (hz _ (e k).2)
      have h1 : f (e k : Fin M) v = (∑ i, u (e k : Fin M) i * v i) / r (e k : Fin M) := by
        simp only [hf, ha, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1, div_eq_zero_iff] at h0
      exact h0.resolve_right (hr0 _).ne'
  have hsphere : (Metric.sphere (0 : Fin d → ℝ) 1).Nonempty := by
    refine ⟨Pi.single (⟨0, by omega⟩ : Fin d) 1, ?_⟩
    rw [mem_sphere_zero_iff_norm, Pi.norm_single, norm_one]
  have hmin : ∀ S : Finset (Fin M), S.card = d → ∃ c : ℝ, 0 < c ∧
      ∀ v ∈ Metric.sphere (0 : Fin d → ℝ) 1, c ≤ g S v := by
    intro S hS
    obtain ⟨v, hv, hm⟩ :=
      (isCompact_sphere (0 : Fin d → ℝ) 1).exists_isMinOn hsphere (hgcont S).continuousOn
    refine ⟨g S v, hgpos S hS v ?_, fun w hw => hm hw⟩
    intro h
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at hv
    exact zero_ne_one hv
  choose cS hcS hcSle using fun S : {S : Finset (Fin M) // S.card = d} => hmin S.1 S.2
  have hne : Nonempty {S : Finset (Fin M) // S.card = d} := by
    obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin M)))
      (n := d) (by simp [hM])
    exact ⟨⟨S, hS⟩⟩
  obtain ⟨S₀, hS₀⟩ := Finite.exists_min cS
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set c : ℝ := cS S₀ / d with hc
  have hc0 : 0 < c := div_pos (hcS S₀) hd0
  refine ⟨c, hc0, fun v => ?_⟩
  set bad : Fin N → Finset (Fin M) := fun n =>
    Finset.univ.filter fun j => |f j (v n)| < c * ‖v n‖ with hbad
  have hbadcard : ∀ n, (bad n).card ≤ d - 1 := by
    intro n
    by_contra hcon
    obtain ⟨S, hSsub, hS⟩ := Finset.exists_subset_card_eq (s := bad n) (n := d) (by omega)
    have hlt : ∀ j ∈ S, |f j (v n)| < c * ‖v n‖ := fun j hj =>
      (Finset.mem_filter.1 (hSsub hj)).2
    have hv : v n ≠ 0 := by
      intro h
      obtain ⟨j, hj⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
      have := hlt j hj
      rw [h, norm_zero, mul_zero] at this
      exact absurd this (not_lt.2 (abs_nonneg _))
    have hn : 0 < ‖v n‖ := norm_pos_iff.2 hv
    have hw : ‖v n‖⁻¹ • v n ∈ Metric.sphere (0 : Fin d → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h1 : cS ⟨S, hS⟩ ≤ g S (‖v n‖⁻¹ • v n) := hcSle ⟨S, hS⟩ _ hw
    have h2 : g S (‖v n‖⁻¹ • v n) < ∑ _j ∈ S, c := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.1 (by omega)) fun j hj => ?_
      rw [hfsmul, abs_mul, abs_of_pos (inv_pos.2 hn), inv_mul_lt_iff₀ hn, mul_comm ‖v n‖]
      exact hlt j hj
    rw [Finset.sum_const, hS, nsmul_eq_mul] at h2
    have h3 : (d : ℝ) * c = cS S₀ := by
      rw [hc]
      field_simp
    linarith [hS₀ ⟨S, hS⟩]
  have hex : ∃ j : Fin M, ∀ n, j ∉ bad n := by
    by_contra hcon
    push Not at hcon
    have hcover : (Finset.univ : Finset (Fin M)) ⊆ Finset.univ.biUnion bad := by
      intro j _
      obtain ⟨n, hn⟩ := hcon j
      exact Finset.mem_biUnion.2 ⟨n, Finset.mem_univ _, hn⟩
    have h1 := (Finset.card_le_card hcover).trans
      (Finset.card_biUnion_le_card_mul _ _ _ fun n _ => hbadcard n)
    rw [Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at h1
    omega
  obtain ⟨j, hj⟩ := hex
  refine ⟨a j, hunit j, fun n => ?_⟩
  have := hj n
  simp only [hbad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
  exact this

theorem orthogonalUnit_holds (d : ℕ) (hd : 3 ≤ d) : OrthogonalUnit d := by
  intro a _
  set i : Fin d := ⟨0, by omega⟩ with hi
  set j : Fin d := ⟨1, by omega⟩ with hj
  have hij : i ≠ j := by
    simp [hi, hj, Fin.ext_iff]
  -- a nonzero pair orthogonal to `(a i, a j)`
  obtain ⟨p, q, hpq, horth⟩ : ∃ p q : ℝ, p ^ 2 + q ^ 2 = 1 ∧ a i * p + a j * q = 0 := by
    by_cases h : a i ^ 2 + a j ^ 2 = 0
    · have hai : a i = 0 := by
        have := sq_nonneg (a j)
        exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
      exact ⟨1, 0, by ring, by rw [hai]; ring⟩
    · have hpos : 0 < a i ^ 2 + a j ^ 2 :=
        lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm h)
      set t : ℝ := Real.sqrt (a i ^ 2 + a j ^ 2) with ht
      have ht0 : t ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      have ht2 : t ^ 2 = a i ^ 2 + a j ^ 2 := Real.sq_sqrt hpos.le
      refine ⟨-a j / t, a i / t, ?_, by field_simp; ring⟩
      rw [div_pow, div_pow, ← add_div, neg_sq, add_comm (a j ^ 2), ← ht2,
        div_self (pow_ne_zero _ ht0)]
  refine ⟨fun k => if k = i then p else if k = j then q else 0, ?_, ?_⟩
  · rw [← Finset.sum_subset (Finset.subset_univ {i, j}), Finset.sum_pair hij]
    · simpa [hij.symm] using hpq
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2]
  · rw [← Finset.sum_subset (Finset.subset_univ {i, j}), Finset.sum_pair hij]
    · simpa [hij.symm] using horth
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2]

theorem vdistLeSqrtNorm_holds (d : ℕ) : VdistLeSqrtNorm d := by
  intro x y
  set f : Fin d → ℝ := fun k => (x k : ℝ) - (y k : ℝ) with hf
  unfold vdist
  rw [EuclideanSpace.dist_eq]
  have h : ∑ k, dist (latticeEuclideanEmbedding x k) (latticeEuclideanEmbedding y k) ^ 2 ≤
      (d : ℝ) * ‖f‖ ^ 2 := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ (‖f‖ ^ 2) fun k _ => ?_) ?_
    · have : dist (latticeEuclideanEmbedding x k) (latticeEuclideanEmbedding y k) = ‖f k‖ := by
        rw [dist_eq_norm]
        rfl
      rw [this]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm f k) 2
    · simp
  refine (Real.sqrt_le_sqrt h).trans ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem harmonicInterpolation_of (d : ℕ) (_hd : 3 ≤ d)
    (hDir : ∀ N, DirectionExists d N) (hOrth : OrthogonalUnit d)
    (hReal : ∀ m, HarmonicRealPart d m) (hPrim : ∀ m, PrimitiveBounds m)
    (hZeta : ZetaContraction d) (hBound : PolyBoundOfRealPart d) (hDist : VdistLeSqrtNorm d) :
    HarmonicInterpolation d := by
  intro m _
  obtain ⟨c, hc, hdir⟩ := hDir (m + m * m)
  obtain ⟨K, hK, hprim⟩ := hPrim m
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < d))
  refine ⟨c * (c / Real.sqrt d) ^ (m - 1), K, mul_pos hc (pow_pos (div_pos hc hsd) _), hK, ?_⟩
  intro s η z₀ z V hs hη hz hsep
  -- the direction, good for every `V i` and every difference `z i - z j`
  obtain ⟨a, ha, hgood⟩ := hdir (Fin.append V (fun n : Fin (m * m) =>
    fun k => (z (finProdFinEquiv.symm n).1 k : ℝ) - (z (finProdFinEquiv.symm n).2 k : ℝ)))
  have hgoodV : ∀ i, c * ‖V i‖ ≤ |∑ k, a k * V i k| := by
    intro i
    simpa using hgood (Fin.castAdd (m * m) i)
  have hgoodz : ∀ i j, c * ‖fun k => (z i k : ℝ) - (z j k : ℝ)‖ ≤
      |∑ k, a k * ((z i k : ℝ) - (z j k : ℝ))| := by
    intro i j
    have h := hgood (Fin.natAdd m (finProdFinEquiv (i, j)))
    simp only [Fin.append_right, Equiv.symm_apply_apply] at h
    exact h
  obtain ⟨b, hb, hab⟩ := hOrth a ha
  set z₀r : Fin d → ℝ := fun k => (z₀ k : ℝ) with hz₀r
  set ζ : Fin m → ℂ := fun j => zetaCoord a b z₀r s (fun k => (z j k : ℝ)) with hζ
  have hζ1 : ∀ j, ‖ζ j‖ ≤ 1 := by
    intro j
    have h := hZeta a b z₀r ha hb hab s hs (latticeEuclideanEmbedding z₀)
      (latticeEuclideanEmbedding (z j))
    have h0 : zetaCoord a b z₀r s (fun k => latticeEuclideanEmbedding z₀ k) = 0 := by
      have : ∀ k, latticeEuclideanEmbedding z₀ k = (z₀ k : ℝ) := fun _ => rfl
      simp [zetaCoord, hz₀r, this]
    have h1 : (fun k => latticeEuclideanEmbedding (z j) k) = fun k => (z j k : ℝ) := rfl
    rw [h0, sub_zero, h1, ← dist_eq_norm] at h
    refine h.trans ?_
    rw [div_le_one hs]
    exact (hz j).le
  choose F hFdeg hFder hFb using fun i => hprim ζ hζ1 i
  -- the complex number which the gradient at `z i` in the direction `V i` is the real part of
  set L : Fin m → ℂ := fun i => ∑ k, ((a k : ℂ) + Complex.I * (b k : ℂ)) * (V i k : ℂ) with hL
  set A : Fin m → ℂ := fun i => (F i).derivative.eval (ζ i) * L i with hA
  -- the rotation `θ i`
  have hrot : ∀ i, ∃ u : ℂ, ‖u‖ ≤ 1 ∧ (u * A i).re = ‖A i‖ := by
    intro i
    by_cases h0 : A i = 0
    · exact ⟨0, by simp, by simp [h0]⟩
    refine ⟨conj (A i) / (‖A i‖ : ℂ), ?_, ?_⟩
    · rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.2 h0)]
    · have hn : (‖A i‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
      have : conj (A i) / (‖A i‖ : ℂ) * A i = (‖A i‖ : ℂ) := by
        rw [div_mul_eq_mul_div, Complex.conj_mul', pow_two, mul_div_assoc, div_self hn, mul_one]
      rw [this, Complex.ofReal_re]
  choose u hu huA using hrot
  set G : Fin m → Polynomial ℂ := fun i => Polynomial.C (u i) * F i with hG
  have hGder : ∀ i t, (G i).derivative.eval t = u i * (F i).derivative.eval t := by
    intro i t
    simp [hG]
  have hGb : ∀ i, ∀ t : ℂ, ‖t‖ ≤ 2 → ‖(G i).eval t‖ ≤ K ∧ ‖(G i).derivative.eval t‖ ≤ K ∧
      ∀ w : ℂ, ‖w‖ ≤ 2 →
        ‖(G i).eval w - (G i).eval t - (G i).derivative.eval t * (w - t)‖ ≤ K * ‖w - t‖ ^ 2 := by
    intro i t ht
    have hmul : ∀ (x : ℂ) (y : ℝ), ‖x‖ ≤ y → ‖u i * x‖ ≤ y := fun x y hx => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hu i)).trans hx
    obtain ⟨h1, h2, h3⟩ := hFb i t ht
    refine ⟨by simpa [hG] using hmul _ _ h1, by rw [hGder]; exact hmul _ _ h2, fun w hw => ?_⟩
    have : (G i).eval w - (G i).eval t - (G i).derivative.eval t * (w - t) =
        u i * ((F i).eval w - (F i).eval t - (F i).derivative.eval t * (w - t)) := by
      rw [hGder]
      simp only [hG, Polynomial.eval_mul, Polynomial.eval_C]
      ring
    rw [this]
    exact hmul _ _ (h3 w hw)
  have hGdeg : ∀ i, (G i).natDegree ≤ m := fun i =>
    (Polynomial.natDegree_C_mul_le _ _).trans (hFdeg i)
  choose P hPmem hPeval hPgrad using fun i =>
    hReal m (G i) (hGdeg i) a b z₀r ha hb hab s hs
  refine ⟨P, hPmem, fun i => ?_, fun i j hij v => ?_, fun i => ?_⟩
  · exact hBound (G i) K hK s hs z₀ a b ha hb hab (hGb i) (P i) (hPeval i)
      (hPgrad i)
  · rw [polyGrad_of_realPart (G i) a b z₀r s (P i) (hPgrad i), hGder]
    have : (F i).derivative.eval (ζ j) = 0 := by
      rw [hFder, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩) (by simp)
    change (u i * (F i).derivative.eval (ζ j) * _).re = 0
    rw [this, mul_zero, zero_mul, Complex.zero_re]
  · have hval : polyGrad (P i) (fun k => (z i k : ℝ)) (V i) = ‖A i‖ := by
      rw [polyGrad_of_realPart (G i) a b z₀r s (P i) (hPgrad i), hGder, ← huA i]
      change (u i * (F i).derivative.eval (ζ i) * L i).re = (u i * A i).re
      rw [mul_assoc]
    rw [hval, abs_of_nonneg (norm_nonneg _)]
    have hLn : c * ‖V i‖ ≤ ‖L i‖ := by
      have hre : (L i).re = ∑ k, a k * V i k := by
        simp [hL, Complex.re_sum, Complex.mul_re]
      exact (hgoodV i).trans (hre ▸ Complex.abs_re_le_norm _)
    have hfac : ∀ j ∈ Finset.univ.erase i, c / Real.sqrt d * η ≤ ‖ζ i - ζ j‖ := by
      intro j hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hre : (ζ i - ζ j).re = (∑ k, a k * ((z i k : ℝ) - (z j k : ℝ))) / s := by
        have hsum : ζ i - ζ j = (∑ k, ((a k : ℂ) + Complex.I * (b k : ℂ)) *
            (((z i k : ℝ) - (z j k : ℝ) : ℝ) : ℂ)) / (s : ℂ) := by
          simp only [hζ, zetaCoord]
          rw [div_sub_div_same, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          push_cast
          ring
        rw [hsum, Complex.div_ofReal_re, Complex.re_sum]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by simp [Complex.mul_re]
      have h1 : η * s ≤ Real.sqrt d * ‖fun k => (z i k : ℝ) - (z j k : ℝ)‖ :=
        (hsep i j hij).trans (hDist _ _)
      have h2 : c / Real.sqrt d * η * s ≤ |∑ k, a k * ((z i k : ℝ) - (z j k : ℝ))| := by
        refine le_trans ?_ (hgoodz i j)
        rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ hsd]
        calc c * (η * s) ≤ c * (Real.sqrt d * ‖fun k => (z i k : ℝ) - (z j k : ℝ)‖) :=
              mul_le_mul_of_nonneg_left h1 hc.le
          _ = c * ‖fun k => (z i k : ℝ) - (z j k : ℝ)‖ * Real.sqrt d := by ring
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      rw [hre, abs_div, abs_of_pos hs, le_div_iff₀ hs]
      exact h2
    have hprod : (c / Real.sqrt d * η) ^ (m - 1) ≤ ‖(F i).derivative.eval (ζ i)‖ := by
      rw [hFder, Polynomial.eval_prod, norm_prod]
      have hcard : (Finset.univ.erase i : Finset (Fin m)).card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [← hcard, ← Finset.prod_const]
      refine Finset.prod_le_prod (fun j _ => by positivity) fun j hj => ?_
      simpa using hfac j hj
    calc c * (c / Real.sqrt d) ^ (m - 1) * η ^ (m - 1) * ‖V i‖
        = (c / Real.sqrt d * η) ^ (m - 1) * (c * ‖V i‖) := by rw [mul_pow]; ring
      _ ≤ ‖(F i).derivative.eval (ζ i)‖ * ‖L i‖ :=
          mul_le_mul hprod hLn (mul_nonneg hc.le (norm_nonneg _)) (norm_nonneg _)
      _ = ‖A i‖ := (norm_mul _ _).symm

/-- M4: the harmonic polynomials which separate `m` points. -/
theorem harmonicInterpolation_holds (d : ℕ) (hd : 3 ≤ d) : HarmonicInterpolation d :=
  harmonicInterpolation_of d hd (fun N => directionExists_holds d N hd)
    (orthogonalUnit_holds d hd) (harmonicRealPart_holds d) primitiveBounds_holds
    (zetaContraction_holds d) (polyBoundOfRealPart_holds d) (vdistLeSqrtNorm_holds d)

end RigidityDecay

#print axioms RigidityDecay.harmonicInterpolation_holds
