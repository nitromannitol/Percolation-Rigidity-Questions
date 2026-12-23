/-
`InterpIndependent` (piece M6), from M4 and M5: the gradient functionals of `m` steep
edges at large mutual distances are linearly independent.
-/
import RapidDecay.HarmonicInterpolation
import RapidDecay.LocalComparison

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Topology Classical
open MvPolynomial

namespace RigidityDecay

open LatticeProb.Percolation Rigidity.Proofs.Regularity

/-- The norm of a polynomial with `PolyBound` on the continuum ball of radius `2 s`. -/
theorem seminorm_le_of_polyBound {d : ℕ} (K s : ℝ) (hK : 0 < K) (hs : 0 < s) (z₀ : Vertex d)
    (P : MvPolynomial (Fin d) ℝ) (hP : PolyBound K s z₀ P) :
    continuumBallSeminorm (latticeEuclideanEmbedding z₀) (2 * s) (continuumPolynomial P) ≤
      K * s := by
  refine continuumBallSeminorm_le_of_abs_le _ (mul_pos hK hs).le _ fun x hx => ?_
  rw [Metric.mem_ball, dist_eq_norm] at hx
  exact (hP x hx).1

/-- The choice of `ε` and `C₁`: the error is smaller than the diagonal term. -/
theorem exists_dominance_exponents (d m b : ℕ) (σ C₅ T₅ c K₂ : ℝ) (hm : 1 ≤ m) (hσ : 0 < σ)
    (hc : 0 < c) (hK₂ : 0 < K₂) :
    ∃ ε C₁ T₀ : ℝ, 0 < ε ∧ ε < 1 ∧ 1 ≤ C₁ ∧ 1 ≤ T₀ ∧ T₅ ≤ T₀ ∧ C₅ ≤ C₁ ∧
      ∀ T s : ℝ, T₀ ≤ T → T ^ C₁ ≤ s →
        (m : ℝ) * (K₂ * T ^ (d + 1) * s ^ (-σ)) < c * (s ^ (-ε)) ^ (m - 1) * (T ^ b)⁻¹ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set ε : ℝ := min (1 / 2) (σ / (2 * (m : ℝ))) with hε
  set C₁ : ℝ := max 1 (max C₅ (2 * ((d : ℝ) + b + 2) / σ)) with hC₁
  set T₀ : ℝ := max 1 (max T₅ ((m : ℝ) * K₂ / c + 1)) with hT₀
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hσ (by positivity))
  have hεm : ε * (2 * (m : ℝ)) ≤ σ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine ⟨ε, C₁, T₀, hε0, lt_of_le_of_lt (min_le_left _ _) (by norm_num), le_max_left _ _,
    le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans (le_max_right _ _), fun T s hT hs => ?_⟩
  have hT1 : (1 : ℝ) ≤ T := le_trans (le_max_left _ _) hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hTm : (m : ℝ) * K₂ / c + 1 ≤ T :=
    le_trans ((le_max_right _ _).trans (le_max_right _ _)) hT
  have hC0 : (0 : ℝ) ≤ C₁ := le_trans zero_le_one (le_max_left _ _)
  have hs1 : (1 : ℝ) ≤ s := le_trans (Real.one_le_rpow hT1 hC0) hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hC2 : (d : ℝ) + b + 2 ≤ C₁ * (σ / 2) := by
    have h : 2 * ((d : ℝ) + b + 2) / σ ≤ C₁ := (le_max_right _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hσ] at h
    linarith
  have hsT : T ^ (d + b + 2) ≤ s ^ (σ / 2) := by
    rw [← Real.rpow_natCast T (d + b + 2)]
    push_cast
    refine (Real.rpow_le_rpow_of_exponent_le hT1 hC2).trans ?_
    rw [Real.rpow_mul hT0.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hT0.le _) hs (by linarith)
  set Q : ℝ := (s ^ (-ε)) ^ (m - 1) with hQ
  have hQ0 : 0 < Q := pow_pos (Real.rpow_pos_of_pos hs0 _) _
  have hQe : Q = s ^ (-ε * ((m : ℝ) - 1)) := by
    rw [hQ, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le, Nat.cast_sub hm, Nat.cast_one]
  have hsσ : s ^ (-σ) ≤ Q * (T ^ (d + b + 2))⁻¹ := by
    have h1 : s ^ (-σ) ≤ Q * (s ^ (σ / 2))⁻¹ := by
      rw [hQe, ← Real.rpow_neg hs0.le, ← Real.rpow_add hs0]
      refine Real.rpow_le_rpow_of_exponent_le hs1 ?_
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos hT0 _) hsT) hQ0.le)
  have hlt : (m : ℝ) * K₂ / T < c := by
    have h : (m : ℝ) * K₂ / c < T := by linarith
    rw [div_lt_iff₀ hc] at h
    rw [div_lt_iff₀ hT0]
    linarith
  calc (m : ℝ) * (K₂ * T ^ (d + 1) * s ^ (-σ))
      ≤ (m : ℝ) * (K₂ * T ^ (d + 1) * (Q * (T ^ (d + b + 2))⁻¹)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsσ (by positivity)) hm0.le
    _ = ((m : ℝ) * K₂ / T) * Q * (T ^ b)⁻¹ := by
        have e : T ^ (d + b + 2) = T ^ (d + 1) * T ^ b * T := by
          rw [← pow_add, ← pow_succ]
          congr 1
          omega
        have hT' : T ≠ 0 := hT0.ne'
        rw [e]
        field_simp
    _ < c * Q * (T ^ b)⁻¹ :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt hQ0) (inv_pos.2 (pow_pos hT0 _))

theorem interpIndependent_of (d : ℕ) (h4 : HarmonicInterpolation d) (h5 : LocalComparison d) :
    InterpIndependent d := by
  intro m b δ K κ hm hδ hK hκ
  obtain ⟨c₄, K₄, hc₄, hK₄, h4'⟩ := h4 m hm
  set K₁ : ℝ := max K₄ (K * K₄) with hK₁
  have hK₁pos : 0 < K₁ := lt_max_of_lt_left hK₄
  obtain ⟨σ, C₅, K₂, T₅, hσ, hC₅, hK₂, hT₅, h5'⟩ := h5 m δ K κ K₁ hδ hK hκ hK₁pos
  obtain ⟨ε, C₁, T₀, hε, hε1, hC₁, hT₀, hTT, hCC, hdom⟩ :=
    exists_dominance_exponents d m b σ C₅ T₅ c₄ K₂ hm hσ hc₄ hK₂
  refine ⟨ε, C₁, T₀, hε, hε1, lt_of_lt_of_le one_pos hC₁, hT₀, ?_⟩
  intro ω C Φ hΦ T s hT hs z₀ hE e he hz hsep hsteep
  have hT1 : (1 : ℝ) ≤ T := le_trans hT₀ hT
  have hs1 : (1 : ℝ) ≤ s := le_trans (Real.one_le_rpow hT1 (zero_le_one.trans hC₁)) hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hT5 : T₅ ≤ T := le_trans hTT hT
  have hs5 : T ^ C₅ ≤ s := le_trans (Real.rpow_le_rpow_of_exponent_le hT1 hCC) hs
  set η : ℝ := s ^ (-ε) with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos hs0 _
  set V : Fin m → Fin d → ℝ := fun j k => Φ k (e j).1 - Φ k (e j).2 with hV
  have hηs : η * s = s ^ (1 - ε) := by
    rw [hη, show (1 : ℝ) - ε = -ε + 1 by ring, Real.rpow_add_one hs0.ne']
  obtain ⟨P, hPmem, hPb, hPzero, hPlow⟩ := h4' s η z₀ (fun j => (e j).1.val) V hs0 hη0 hz
    (fun i j hij => hηs ▸ hsep i j hij)
  have hz₀ : vdist z₀ z₀ ≤ s := by
    unfold vdist
    rw [dist_self]
    exact hs0.le
  -- the lifts of the polynomials
  have hlift : ∀ i, ∃ q ∈ harmonicGrowthSpace C m,
      componentBallL2 C z₀ (2 * s) (q - restrictContinuumPolynomial C (P i)) ≤
        K₁ * s ^ (1 - δ) := by
    intro i
    obtain ⟨q, hq, hb⟩ := (hE z₀ hz₀).lift (P i) (hPmem i)
    have hTs : T ≤ 2 * s := by
      have : T ≤ T ^ C₁ := by
        conv_lhs => rw [← Real.rpow_one T]
        exact Real.rpow_le_rpow_of_exponent_le hT1 hC₁
      linarith
    refine ⟨q, hq, (hb (2 * s) hTs).trans ?_⟩
    have h1 := seminorm_le_of_polyBound K₄ s hK₄ hs0 z₀ (P i) (hPb i)
    have h2 : (2 * s) ^ (-δ) ≤ s ^ (-δ) :=
      Real.rpow_le_rpow_of_nonpos hs0 (by linarith) (by linarith)
    calc K * (2 * s) ^ (-δ) *
          continuumBallSeminorm (latticeEuclideanEmbedding z₀) (2 * s) (continuumPolynomial (P i))
        ≤ K * s ^ (-δ) * (K₄ * s) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 hK.le) h1 (apply_nonneg _ _) (by positivity)
      _ = K * K₄ * s ^ (1 - δ) := by
          rw [show (1 : ℝ) - δ = -δ + 1 by ring, Real.rpow_add_one hs0.ne']
          ring
      _ ≤ K₁ * s ^ (1 - δ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hs0.le _)
  choose q hqA hqb using hlift
  refine ⟨q, hqA, ?_⟩
  set err : ℝ := K₂ * T ^ (d + 1) * s ^ (-σ) with herr
  have hcomp : ∀ i j, |(q i (e j).1 - q i (e j).2) -
      polyGrad (P i) (fun k => ((e j).1.val k : ℝ)) (V j)| ≤ err := by
    intro i j
    have hPb' : PolyBound K₁ s z₀ (P i) := by
      intro y hy
      obtain ⟨a1, a2, a3⟩ := hPb i y hy
      have hle : K₄ ≤ K₁ := le_max_left _ _
      refine ⟨a1.trans (mul_le_mul_of_nonneg_right hle hs0.le), fun k => (a2 k).trans hle,
        fun x hx => (a3 x hx).trans ?_⟩
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) hs0.le
    have hej : vdist (e j).1.val z₀ ≤ s := (hz j).le
    exact h5' ω C Φ hΦ T s hT5 hs5 z₀ (e j) (he j) (hz j) (hE _ hej) (P i) hPb' (q i)
      (hqA i).1 (hqb i)
  -- strict diagonal dominance
  refine det_ne_zero_of_sum_row_lt_diag (fun i => ?_)
  simp only [Matrix.of_apply, Real.norm_eq_abs]
  have hoff : ∀ j ∈ Finset.univ.erase i, |q i (e j).1 - q i (e j).2| ≤ err := by
    intro j hj
    have h := hcomp i j
    rwa [hPzero i j (Finset.ne_of_mem_erase hj), sub_zero] at h
  have hVi : (T ^ b)⁻¹ ≤ ‖V i‖ := by
    obtain ⟨k, hk⟩ := hsteep i
    exact hk.trans (by simpa [Real.norm_eq_abs, hV] using norm_le_pi_norm (V i) k)
  have hdiag : c₄ * η ^ (m - 1) * (T ^ b)⁻¹ - err ≤ |q i (e i).1 - q i (e i).2| := by
    have h1 : c₄ * η ^ (m - 1) * (T ^ b)⁻¹ ≤
        |polyGrad (P i) (fun k => ((e i).1.val k : ℝ)) (V i)| :=
      (mul_le_mul_of_nonneg_left hVi (by positivity)).trans (hPlow i)
    have h2 := abs_sub_abs_le_abs_sub
      (polyGrad (P i) (fun k => ((e i).1.val k : ℝ)) (V i)) (q i (e i).1 - q i (e i).2)
    rw [abs_sub_comm (polyGrad (P i) (fun k => ((e i).1.val k : ℝ)) (V i))
      (q i (e i).1 - q i (e i).2)] at h2
    have h3 := hcomp i i
    linarith
  have hsum : ∑ j ∈ Finset.univ.erase i, |q i (e j).1 - q i (e j).2| ≤ ((m : ℝ) - 1) * err := by
    refine (Finset.sum_le_card_nsmul _ _ _ hoff).trans (le_of_eq ?_)
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]
  have hlt := hdom T s hT hs
  rw [← herr, ← hη] at hlt
  linarith

/-- M6. -/
theorem interpIndependent_holds (d : ℕ) (hd : 3 ≤ d) : InterpIndependent d :=
  interpIndependent_of d (harmonicInterpolation_holds d hd) (localComparison_holds d hd)

end RigidityDecay

#print axioms RigidityDecay.interpIndependent_holds
