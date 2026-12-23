/-
The statement `NullDirection` of `RapidDecay.PiecesRare`, cut into lemmas. Off the origin the
pairing of the field with a fixed vector `v` is a polynomial over a power of `|y|`. It suffices that
this polynomial is nonzero. If it were zero, then on each line `t ↦ a + t v` avoiding `0` the
quotient `Q / |y|^(d-2+2k)` would have derivative zero. As `d ≥ 3` and `Q` is homogeneous of degree
`k`, the quotient decays when `t → ∞`, so `Q a = 0` for all such `a`, which forces `Q = 0`.
-/
import RapidDecay.PiecesRare

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory MvPolynomial Filter
open scoped BigOperators Topology

namespace RigidityDecay

variable {d : ℕ}

/-- The numerator of the pairing of `limitField Q k` with `v`. -/
noncomputable def nullPoly (k : ℕ) (Q : MvPolynomial (Fin d) ℝ) (v : Fin d → ℝ) :
    MvPolynomial (Fin d) ℝ :=
  (∑ i, X i ^ 2) * (∑ i, C (v i) * pderiv i Q) -
    C ((d - 2 + 2 * k : ℕ) : ℝ) * (∑ i, C (v i) * X i) * Q

/-! ### Continuity of the field -/

theorem continuousOn_limitField (k : ℕ) (Q : MvPolynomial (Fin d) ℝ) (i : Fin d) :
    ContinuousOn (limitField Q k i) {y | y ≠ 0} := by
  have hof : Continuous fun y : EuclideanSpace ℝ (Fin d) => fun j => y j :=
    PiLp.continuous_ofLp 2 _
  have heval : ∀ P : MvPolynomial (Fin d) ℝ,
      Continuous fun y : EuclideanSpace ℝ (Fin d) => eval (fun j => y j) P :=
    fun P => (MvPolynomial.continuous_eval P).comp hof
  unfold limitField
  refine ContinuousOn.div ?_ (continuous_norm.pow _).continuousOn fun y hy => ?_
  · exact (((continuous_norm.pow 2).mul (heval _)).sub
      ((continuous_const.mul ((continuous_apply i).comp hof)).mul (heval _))).continuousOn
  · exact pow_ne_zero _ (norm_ne_zero_iff.2 hy)

/-! ### The zero set of a polynomial -/

/-- The zero set of a nonzero polynomial has volume zero. -/
theorem volume_eval_eq_zero : ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℝ), P ≠ 0 →
    volume {y : Fin n → ℝ | eval y P = 0} = 0 := by
  intro n
  induction n with
  | zero =>
    intro P hP
    have h : {y : Fin 0 → ℝ | eval y P = 0} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy => hP ?_
      have hC := MvPolynomial.eq_C_of_isEmpty P
      rw [Set.mem_setOf_eq, hC, eval_C] at hy
      rw [hC, hy, map_zero]
    rw [h, measure_empty]
  | succ n ih =>
    intro P hP
    set q := finSuccEquiv ℝ n P with hq
    have hq0 : q ≠ 0 := fun h => hP ((finSuccEquiv ℝ n).injective (by rw [← hq, h, map_zero]))
    have hlead : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hq0
    set S : Set (ℝ × (Fin n → ℝ)) := {p | eval (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ) P = 0} with hS
    have hSm : MeasurableSet S := by
      have hc : Continuous fun p : ℝ × (Fin n → ℝ) =>
          eval (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ) P := by
        refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun i => ?_)
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cons_zero] using continuous_fst
        · simp only [Fin.cons_succ]
          exact (continuous_apply j).comp continuous_snd
      exact (isClosed_eq hc continuous_const).measurableSet
    have hS0 : (volume.prod volume) S = 0 := by
      rw [Measure.prod_apply_symm hSm]
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      have hae : ∀ᵐ s : Fin n → ℝ, eval s q.leadingCoeff ≠ 0 := by
        rw [ae_iff]
        simpa only [ne_eq, not_not] using ih _ hlead
      filter_upwards [hae] with s hs
      have hmap : Polynomial.map (eval s) q ≠ 0 := by
        intro h
        apply hs
        have := congrArg (fun r : Polynomial ℝ => r.coeff q.natDegree) h
        simpa [Polynomial.coeff_map] using this
      have hfin : ((fun t : ℝ => (t, s)) ⁻¹' S).Finite := by
        refine Set.Finite.subset (Polynomial.finite_setOf_isRoot hmap) fun t ht => ?_
        have h : eval (Fin.cons t s : Fin (n + 1) → ℝ) P = 0 := ht
        rw [eval_eq_eval_mv_eval'] at h
        exact h
      exact hfin.measure_zero _
    have hpre := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).measure_preimage
      (s := S) hSm.nullMeasurableSet
    rw [← Measure.volume_eq_prod] at hS0
    rw [hS0] at hpre
    refine measure_mono_null (fun y hy => ?_) hpre
    change eval (Fin.cons (y 0) (Fin.removeNth 0 y) : Fin (n + 1) → ℝ) P = 0
    rw [Fin.removeNth_zero, Fin.cons_self_tail]
    exact hy

/-! ### The numerator is not zero -/

theorem hasDerivAt_eval_line (a b : Fin d → ℝ) (P : MvPolynomial (Fin d) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => eval (fun j => a j + s * b j) P)
      (∑ i, b i * eval (fun j => a j + t * b j) (pderiv i P)) t := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]
    exact hasDerivAt_const t c
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p l hp =>
    have hl : HasDerivAt (fun s : ℝ => a l + s * b l) (b l) t := by
      simpa using ((hasDerivAt_id t).mul_const (b l)).const_add (a l)
    simp only [map_mul, eval_X]
    refine (hp.mul hl).congr_deriv ?_
    have hX : ∑ i, b i * eval (fun j => a j + t * b j) (p * pderiv i (X l)) =
        eval (fun j => a j + t * b j) p * b l := by
      rw [Finset.sum_eq_single l]
      · rw [pderiv_X_self, mul_one, mul_comm]
      · intro i _ hi
        rw [pderiv_X_of_ne (Ne.symm hi), mul_zero, map_zero, mul_zero]
      · simp
    simp only [pderiv_mul, map_add, mul_add, Finset.sum_add_distrib]
    rw [hX]
    congr 1
    rw [← mul_add, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_mul, eval_X]
      ring

theorem abs_eval_le_sum_coeff (k : ℕ) (Q : MvPolynomial (Fin d) ℝ)
    (hQ : Q.IsHomogeneous k) (z : EuclideanSpace ℝ (Fin d)) :
    |eval (fun j => z j) Q| ≤ (∑ m ∈ Q.support, |coeff m Q|) * ‖z‖ ^ k := by
  rw [eval_eq', Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hdeg : ∑ i, m i = k := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hQ (mem_support_iff.1 hm)
  rw [← hdeg, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le z i) _

theorem hasDerivAt_limitFunction_line (hd : 3 ≤ d) (k : ℕ) (Q : MvPolynomial (Fin d) ℝ)
    (v a : Fin d → ℝ) (t : ℝ) (ht : WithLp.toLp 2 (fun j => a j + t * v j) ≠ 0) :
    HasDerivAt (fun s : ℝ => limitFunction Q k (WithLp.toLp 2 fun j => a j + s * v j))
      (eval (fun j => a j + t * v j) (nullPoly k Q v) /
        ‖WithLp.toLp 2 (fun j => a j + t * v j)‖ ^ (d + 2 * k)) t := by
  set c : ℕ := d - 2 + 2 * k with hc
  have hsq : ∀ s : ℝ, ‖WithLp.toLp 2 (fun j => a j + s * v j)‖ ^ 2 =
      ∑ j, (a j + s * v j) ^ 2 := fun s => EuclideanSpace.real_norm_sq_eq _
  set r : ℝ := ‖WithLp.toLp 2 (fun j => a j + t * v j)‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 ht
  have hS : HasDerivAt (fun s : ℝ => ∑ j, (a j + s * v j) ^ 2)
      (∑ j, 2 * (a j + t * v j) * v j) t := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have h : HasDerivAt (fun s : ℝ => a j + s * v j) (v j) t := by
      simpa using ((hasDerivAt_id t).mul_const (v j)).const_add (a j)
    simpa using h.fun_pow 2
  have hn : HasDerivAt (fun s : ℝ => ‖WithLp.toLp 2 (fun j => a j + s * v j)‖)
      ((∑ j, (a j + t * v j) * v j) / r) t := by
    have h0 : ∑ j, (a j + t * v j) ^ 2 ≠ 0 := by
      rw [← hsq t]
      exact pow_ne_zero _ hr0.ne'
    have h := hS.sqrt h0
    have hfun : (fun s : ℝ => ‖WithLp.toLp 2 (fun j => a j + s * v j)‖) =
        fun s => Real.sqrt (∑ j, (a j + s * v j) ^ 2) := by
      funext s
      rw [← hsq s, Real.sqrt_sq (norm_nonneg _)]
    rw [hfun]
    refine h.congr_deriv ?_
    rw [← hsq t, Real.sqrt_sq (norm_nonneg _), ← hr]
    simp only [mul_assoc, ← Finset.mul_sum]
    field_simp
  have h := (hasDerivAt_eval_line a v Q t).fun_div (hn.fun_pow c) (pow_ne_zero _ hr0.ne')
  unfold limitFunction
  refine h.congr_deriv ?_
  have hnull : eval (fun j => a j + t * v j) (nullPoly k Q v) =
      r ^ 2 * (∑ i, v i * eval (fun j => a j + t * v j) (pderiv i Q)) -
        (c : ℝ) * (∑ j, (a j + t * v j) * v j) * eval (fun j => a j + t * v j) Q := by
    have hcomm : ∑ j, (a j + t * v j) * v j = ∑ j, v j * (a j + t * v j) :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hr, hsq t, hcomm, hc]
    simp only [nullPoly, map_sub, map_mul, map_sum, map_pow, eval_X, eval_C]
  have hc1 : 1 ≤ c := by omega
  have hdk : d + 2 * k = c + 2 := by omega
  rw [hnull, hdk]
  obtain ⟨c', hc'⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have h1 : r ≠ 0 := hr0.ne'
  rw [hc', Nat.add_sub_cancel]
  field_simp
  ring

theorem nullPoly_ne_zero (hd : 3 ≤ d) (k : ℕ) (Q : MvPolynomial (Fin d) ℝ)
    (hQ : Q.IsHomogeneous k) (hQ0 : Q ≠ 0) (v : Fin d → ℝ) (hv : v ≠ 0) :
    nullPoly k Q v ≠ 0 := by
  intro hnull
  apply hQ0
  -- `Q` vanishes at every point off the line through `v`
  have hoff : ∀ a : Fin d → ℝ, (∀ t : ℝ, (fun j => a j + t * v j) ≠ 0) → eval a Q = 0 := by
    intro a ha
    have hne : ∀ t : ℝ, WithLp.toLp 2 (fun j => a j + t * v j) ≠ 0 := by
      intro t h
      exact ha t (by simpa using congrArg WithLp.ofLp h)
    set F : ℝ → ℝ := fun s => limitFunction Q k (WithLp.toLp 2 fun j => a j + s * v j) with hF
    have hder : ∀ t, HasDerivAt F 0 t := by
      intro t
      have h := hasDerivAt_limitFunction_line hd k Q v a t (hne t)
      rwa [hnull, map_zero, zero_div] at h
    have hconst : ∀ t, F t = F 0 := fun t =>
      is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt) (fun s => (hder s).deriv) t 0
    set M : ℝ := ∑ m ∈ Q.support, |coeff m Q| with hM
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hgrow : Tendsto (fun t : ℝ => ‖WithLp.toLp 2 (fun j => a j + t * v j)‖) atTop atTop := by
      have hv' : 0 < ‖WithLp.toLp 2 v‖ := by
        refine norm_pos_iff.2 fun h => hv ?_
        simpa using congrArg WithLp.ofLp h
      refine tendsto_atTop_mono' atTop ?_
        (tendsto_atTop_add_const_right atTop (-‖WithLp.toLp 2 a‖)
          (tendsto_id.atTop_mul_const hv'))
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hsplit : WithLp.toLp 2 (fun j => a j + t * v j) =
          t • WithLp.toLp 2 v - -WithLp.toLp 2 a := by
        ext j
        simp [add_comm]
      have h := norm_sub_norm_le (t • WithLp.toLp 2 v) (-WithLp.toLp 2 a)
      rw [norm_neg, norm_smul, Real.norm_of_nonneg ht, ← hsplit] at h
      simpa [sub_eq_add_neg] using h
    have hbound : ∀ᶠ t in atTop, ‖F t‖ ≤ M / ‖WithLp.toLp 2 (fun j => a j + t * v j)‖ := by
      filter_upwards [hgrow.eventually_ge_atTop 1] with t ht
      set z := WithLp.toLp 2 (fun j => a j + t * v j) with hz
      have hz0 : 0 < ‖z‖ := by linarith
      have hQz := abs_eval_le_sum_coeff k Q hQ z
      rw [← hM] at hQz
      simp only [hF, limitFunction, ← hz, Real.norm_eq_abs]
      rw [abs_div, abs_of_pos (pow_pos hz0 _), div_le_div_iff₀ (pow_pos hz0 _) hz0]
      calc |eval (fun i => z i) Q| * ‖z‖ ≤ M * ‖z‖ ^ k * ‖z‖ :=
            mul_le_mul_of_nonneg_right hQz hz0.le
        _ = M * ‖z‖ ^ (k + 1) := by ring
        _ ≤ M * ‖z‖ ^ (d - 2 + 2 * k) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) hM0
    have hlim : Tendsto F atTop (𝓝 0) :=
      squeeze_zero_norm' hbound (hgrow.const_div_atTop M)
    have hF0 : F 0 = 0 := by
      have hc : F = fun _ => F 0 := funext hconst
      rw [hc] at hlim
      exact tendsto_nhds_unique tendsto_const_nhds hlim
    have h0 : (fun j => a j + 0 * v j) = a := by
      funext j
      ring
    simp only [hF, limitFunction, h0] at hF0
    have ha0 : WithLp.toLp 2 a ≠ 0 := by
      have h := hne 0
      rwa [h0] at h
    exact (div_eq_zero_iff.1 hF0).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.2 ha0))
  -- hence everywhere, by continuity
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.1 hv
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨j, hj⟩ := exists_ne i
  set w : Fin d → ℝ := Pi.single j 1 with hw
  have hall : ∀ a : Fin d → ℝ, eval a Q = 0 := by
    intro a
    set B : Set ℝ := {s | ∃ t : ℝ, (fun l => (a l + s * w l) + t * v l) = 0} with hB
    have hsub : B.Subsingleton := by
      rintro s ⟨t, ht⟩ s' ⟨t', ht'⟩
      have hti := congrFun ht i
      have hti' := congrFun ht' i
      have htj := congrFun ht j
      have htj' := congrFun ht' j
      simp only [hw, Pi.single_eq_of_ne hj.symm, Pi.single_eq_same, mul_zero, add_zero, mul_one,
        Pi.zero_apply] at hti hti' htj htj'
      have htt : t = t' := mul_right_cancel₀ hi (by linarith)
      rw [htt] at htj
      linarith
    have hev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), eval (fun l => a l + s * w l) Q = 0 := by
      have hBc : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s ∉ B := by
        have h := hsub.finite.isClosed
        rcases Set.eq_empty_or_nonempty B with hE | ⟨s₀, hs₀⟩
        · simp [hE]
        · rcases eq_or_ne s₀ 0 with rfl | hs0
          · filter_upwards [self_mem_nhdsWithin] with s hs hsB
            exact hs (hsub hsB hs₀)
          · filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hs0.symm)] with s hs hsB
            exact hs (hsub hsB hs₀)
      filter_upwards [hBc] with s hs
      exact hoff _ fun t ht => hs ⟨t, ht⟩
    have hcont : Continuous fun s : ℝ => eval (fun l => a l + s * w l) Q :=
      (MvPolynomial.continuous_eval Q).comp
        (continuous_pi fun l => continuous_const.add (continuous_id.mul continuous_const))
    have h1 : Tendsto (fun s : ℝ => eval (fun l => a l + s * w l) Q) (𝓝[≠] 0)
        (𝓝 (eval (fun l => a l + 0 * w l) Q)) :=
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s : ℝ => eval (fun l => a l + s * w l) Q) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (hev.mono fun s hs => hs.symm)
    have h := tendsto_nhds_unique h1 h2
    simpa using h
  exact MvPolynomial.funext fun a => by rw [hall a, map_zero]

/-! ### The statement -/

theorem sum_limitField_mul (k : ℕ) (Q : MvPolynomial (Fin d) ℝ) (v : Fin d → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∑ i, limitField Q k i y * v i =
      eval (fun j => y j) (nullPoly k Q v) / ‖y‖ ^ (d + 2 * k) := by
  have hnull : eval (fun j => y j) (nullPoly k Q v) =
      ‖y‖ ^ 2 * (∑ i, v i * eval (fun j => y j) (pderiv i Q)) -
        ((d - 2 + 2 * k : ℕ) : ℝ) * (∑ i, v i * y i) * eval (fun j => y j) Q := by
    rw [EuclideanSpace.real_norm_sq_eq y]
    simp only [nullPoly, map_sub, map_mul, map_sum, map_pow, eval_X, eval_C]
  rw [hnull, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [limitField]
  ring

theorem NullDirection_holds (d : ℕ) (hd : 3 ≤ d) : NullDirection d := by
  intro k Q hQ hQ0
  refine ⟨continuousOn_limitField k Q, fun v hv => ?_⟩
  refine measure_mono_null (t := (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
    {y : Fin d → ℝ | eval y (nullPoly k Q v) = 0}) ?_ ?_
  · rintro y ⟨hy, h⟩
    rw [sum_limitField_mul, div_eq_zero_iff] at h
    exact h.resolve_right (pow_ne_zero _ (norm_ne_zero_iff.2 hy))
  · rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage]
    · exact volume_eval_eq_zero d _ (nullPoly_ne_zero hd k Q hQ hQ0 v hv)
    · exact (isClosed_eq (MvPolynomial.continuous_eval _)
        continuous_const).measurableSet.nullMeasurableSet

end RigidityDecay

#print axioms RigidityDecay.NullDirection_holds
