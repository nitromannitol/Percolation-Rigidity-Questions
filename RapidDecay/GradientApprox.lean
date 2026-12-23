/-
The piece `GradientApprox`. On a cube of side `σR` the potential minus the first order Taylor
polynomial of the leading term, read in the harmonic coordinates, is harmonic and small; the
Caccioppoli inequality bounds its gradient, and the cubes are summed over the annulus.
-/
import RapidDecay.PiecesRare
import PercolationClusterHomogenization.Proofs.Cluster.Caccioppoli

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RigidityDecay

open LatticeProb.Percolation Rigidity.Proofs.Cluster MeasureTheory Filter
open scoped BigOperators Topology Classical

namespace GradientApproxProof

variable {d : ℕ} {ω : Configuration d}

/-! ### The Caccioppoli inequality on lattice cubes -/

/-- The lattice cube of radius `m` about `z`. -/
noncomputable def supBox (z : Vertex d) (m : ℕ) : Finset (Vertex d) :=
  Fintype.piFinset fun i => Finset.Icc (z i - m) (z i + m)

theorem mem_supBox {z x : Vertex d} {m : ℕ} : x ∈ supBox z m ↔ ∀ i, |x i - z i| ≤ (m : ℤ) := by
  simp only [supBox, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  refine forall_congr' fun i => ?_
  omega

theorem card_supBox (z : Vertex d) (m : ℕ) : (supBox z m).card = (2 * m + 1) ^ d := by
  have h : ∀ i : Fin d, (z i + m + 1 - (z i - m)).toNat = 2 * m + 1 := fun i => by omega
  simp only [supBox, Fintype.card_piFinset, Int.card_Icc, h, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- A function harmonic and at most `M` on the cube of radius `2m` has, over the edges based in
the cube of radius `m`, energy at most a constant times `m^(d-2) M^2`. -/
theorem cube_caccioppoli (C : OpenComponent ω) (w : C → ℝ) (z : Vertex d) (m : ℕ) (hm : 1 ≤ m)
    (M : ℝ) (hharm : ∀ v : C, v.val ∈ supBox z (2 * m) → componentLaplacian C w v = 0)
    (hM : ∀ v : C, v.val ∈ supBox z (2 * m) → |w v| ≤ M) (E : Finset (C × C))
    (hE : ∀ e ∈ E, e ∈ orientedEdges C ∧ e.1.val ∈ supBox z m) :
    ∑ e ∈ E, (w e.1 - w e.2) ^ 2 ≤ 16 * d * ((4 * m + 1 : ℕ) : ℝ) ^ d * M ^ 2 / (m : ℝ) ^ 2 := by
  set U := supBox z (2 * m) with hU
  set V := supBox z m with hV
  set u : Vertex d → ℝ := fun v => if h : v ∈ C.supp then w ⟨v, h⟩ else 0 with hu
  have huw : ∀ v : C, u v.val = w v := fun v => dif_pos v.2
  have hVU : V ⊆ U := by
    intro x hx
    rw [hU, mem_supBox]
    intro i
    have := mem_supBox.1 hx i
    push_cast
    omega
  have hdist : ∀ x ∈ V, ∀ z' ∈ U, (∃ y, (openGraph ω).Adj z' y ∧ y ∉ U) →
      (m : ℝ) ≤ supDist x z' := by
    rintro x hx z' _ ⟨y, hadj, hy⟩
    rw [hU, mem_supBox] at hy
    push Not at hy
    obtain ⟨i, hi⟩ := hy
    have h1 := abs_sub_le_one_of_openGraph_adj hadj i
    have h2 := mem_supBox.1 hx i
    have h3 := natAbs_le_supDist x z' i
    have h4 : m ≤ (x i - z' i).natAbs := by
      push_cast at hi
      rw [abs_le] at h1 h2
      rw [lt_abs] at hi
      omega
    exact_mod_cast h4.trans h3
  have hlap : ∀ x ∈ U, (∀ y, (openGraph ω).Adj x y → y ∈ U) → openLaplacian ω u x = 0 := by
    intro x hxU _
    by_cases hx : x ∈ C.supp
    · have e : openLaplacian ω u x = componentLaplacian C w ⟨x, hx⟩ := by
        symm
        refine Finset.sum_bij (fun y _ => y.val) (fun y hy => ?_) (fun a _ b _ h => Subtype.ext h)
          (fun y hy => ?_) (fun y _ => ?_)
        · rw [SimpleGraph.mem_neighborFinset] at hy ⊢
          exact hy
        · rw [SimpleGraph.mem_neighborFinset] at hy
          refine ⟨⟨y, (C.mem_supp_congr_adj hy).1 hx⟩, ?_, rfl⟩
          rw [SimpleGraph.mem_neighborFinset]
          exact hy
        · rw [huw y, huw ⟨x, hx⟩]
      rw [e]
      exact hharm _ hxU
    · refine Finset.sum_eq_zero fun y hy => ?_
      rw [SimpleGraph.mem_neighborFinset] at hy
      have hy' : y ∉ C.supp := fun h => hx ((C.mem_supp_congr_adj hy).2 h)
      simp only [hu, dif_neg hy', dif_neg hx, sub_self]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h := caccioppoli_cluster ω U V hVU hm0 hdist u hlap
  have hR : ∑ x ∈ U.filter (fun x => ¬ (x ∈ V ∧ ∀ y, (nearestNeighborGraph d).Adj x y → y ∈ V)),
      u x ^ 2 ≤ ((4 * m + 1 : ℕ) : ℝ) ^ d * M ^ 2 := by
    have hb : ∀ x ∈ U, u x ^ 2 ≤ M ^ 2 := by
      intro x hx
      by_cases hxC : x ∈ C.supp
      · have := pow_le_pow_left₀ (abs_nonneg _) (hM ⟨x, hxC⟩ hx) 2
        rw [sq_abs] at this
        rwa [huw ⟨x, hxC⟩]
      · simp only [hu, dif_neg hxC]
        rw [zero_pow two_ne_zero]
        positivity
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun x _ _ => sq_nonneg _).trans ((Finset.sum_le_sum hb).trans (le_of_eq ?_))
    rw [Finset.sum_const, nsmul_eq_mul, hU, card_supBox, show 2 * (2 * m) + 1 = 4 * m + 1 by ring,
      Nat.cast_pow]
  have hL : ∑ e ∈ E, (w e.1 - w e.2) ^ 2 ≤ 2 * ∑ x ∈ V, clusterGradSq ω U u x := by
    set g : C × C → Σ _ : Vertex d, Vertex d := fun e => ⟨e.1.val, e.2.val⟩ with hg
    have hinj : Set.InjOn g E := by
      rintro a _ b _ hab
      simp only [hg, Sigma.mk.injEq, heq_eq_eq] at hab
      exact Prod.ext (Subtype.ext hab.1) (Subtype.ext hab.2)
    have e1 : ∑ e ∈ E, (w e.1 - w e.2) ^ 2 = ∑ p ∈ E.image g, (u p.1 - u p.2) ^ 2 := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun e _ => by rw [hg]; simp only [huw]
    have hsub : E.image g ⊆ V.sigma fun x => ((openGraph ω).neighborFinset x).filter (· ∈ U) := by
      intro p hp
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨⟨hadj, i, hi⟩, hb⟩ := hE e he
      rw [Finset.mem_sigma, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      refine ⟨hb, hadj, ?_⟩
      rw [hU, mem_supBox]
      intro j
      have h1 := abs_sub_le_one_of_openGraph_adj hadj j
      have h2 := mem_supBox.1 hb j
      simp only [hg]
      rw [abs_le] at h1 h2 ⊢
      push_cast
      omega
    rw [e1]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => sq_nonneg _).trans
      (le_of_eq ?_)
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold clusterGradSq
    ring
  refine hL.trans ((mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hR
    (by positivity))) zero_le_two).trans (le_of_eq ?_))
  ring

/-! ### The leading term -/

theorem hasDerivAt_eval (Q : MvPolynomial (Fin d) ℝ) (a v : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s => MvPolynomial.eval (fun i => a i + s * v i) Q)
      (∑ i, MvPolynomial.eval (fun i => a i + t * v i) (MvPolynomial.pderiv i Q) * v i) t := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [hasDerivAt_const]
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_mul, map_add, add_mul,
      Finset.sum_add_distrib]
    have h1 : HasDerivAt (fun s => a n + s * v n) (v n) t := by
      simpa using ((hasDerivAt_id t).mul_const (v n)).const_add (a n)
    refine (hp.mul h1).congr_deriv ?_
    congr 1
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.sum_eq_single n]
      · simp
      · intro i _ hi
        simp [MvPolynomial.pderiv_X_of_ne hi.symm]
      · simp

theorem hasDerivAt_limitFunction (hd : 3 ≤ d) (Q : MvPolynomial (Fin d) ℝ) (k : ℕ)
    (a v : EuclideanSpace ℝ (Fin d)) (t : ℝ) (h0 : a + t • v ≠ 0) :
    HasDerivAt (fun s : ℝ => limitFunction Q k (a + s • v))
      (∑ i, limitField Q k i (a + t • v) * v i) t := by
  have hr : 0 < ‖a + t • v‖ := norm_pos_iff.2 h0
  have h1 : HasDerivAt (fun s : ℝ => a + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add a
  have h2 : HasDerivAt (fun s : ℝ => ‖a + s • v‖)
      (inner ℝ (a + t • v) v / ‖a + t • v‖) t := by
    have := h1.norm_sq.sqrt (pow_ne_zero 2 hr.ne')
    simp only [Real.sqrt_sq (norm_nonneg _)] at this
    exact this.congr_deriv (mul_div_mul_left _ _ two_ne_zero)
  obtain ⟨m, hm⟩ : ∃ m, d - 2 + 2 * k = m + 1 := ⟨d - 3 + 2 * k, by omega⟩
  have hN := hasDerivAt_eval Q (fun i => a i) (fun i => v i) t
  have hD := h2.pow (m + 1)
  have h := hN.div hD (pow_ne_zero _ hr.ne')
  have e : (fun s : ℝ => limitFunction Q k (a + s • v)) =
      fun s => MvPolynomial.eval (fun i => a i + s * v i) Q / ‖a + s • v‖ ^ (m + 1) := by
    funext s
    rw [limitFunction, hm]
    rfl
  rw [e]
  refine h.congr_deriv ?_
  have ey : (fun i => (a + t • v) i) = fun i => a i + t * v i := rfl
  have hin : inner ℝ (a + t • v) v = ∑ i, (a + t • v) i * v i := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [RCLike.inner_apply, conj_trivial]
      ring
  have hsum : ∑ i, limitField Q k i (a + t • v) * v i =
      (‖a + t • v‖ ^ 2 *
          (∑ i, MvPolynomial.eval (fun j => a j + t * v j) (MvPolynomial.pderiv i Q) * v i) -
        ((m + 1 : ℕ) : ℝ) * MvPolynomial.eval (fun j => a j + t * v j) Q *
          (∑ i, (a + t • v) i * v i)) / ‖a + t • v‖ ^ (m + 3) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [limitField, hm, show d + 2 * k = m + 3 by omega, ey]
    ring
  rw [hsum, hin]
  simp only [Pi.pow_apply, Nat.add_sub_cancel]
  generalize ‖a + t • v‖ = r at hr ⊢
  field_simp
  ring

theorem continuousOn_limitField (Q : MvPolynomial (Fin d) ℝ) (k : ℕ) (i : Fin d) {a : ℝ}
    (ha : 0 < a) (s : Set (EuclideanSpace ℝ (Fin d))) (hs : ∀ y ∈ s, a ≤ ‖y‖) :
    ContinuousOn (limitField Q k i) s := by
  have hc : ∀ i : Fin d, Continuous fun y : EuclideanSpace ℝ (Fin d) => y i := fun i =>
    PiLp.continuous_apply 2 _ i
  have hQ : ∀ P : MvPolynomial (Fin d) ℝ,
      Continuous fun y : EuclideanSpace ℝ (Fin d) => MvPolynomial.eval (fun j => y j) P := fun P =>
    (MvPolynomial.continuous_eval P).comp (continuous_pi hc)
  refine ContinuousOn.div (Continuous.continuousOn ?_) (Continuous.continuousOn ?_)
    fun y hy => pow_ne_zero _ (ha.trans_le (hs y hy)).ne'
  · exact ((continuous_norm.pow 2).mul (hQ _)).sub ((continuous_const.mul (hc i)).mul (hQ _))
  · exact continuous_norm.pow _

/-- Uniform bound and uniform continuity of the gradient of the leading term on an annulus. -/
theorem limitField_uniform (Q : MvPolynomial (Fin d) ℝ) (k : ℕ) {a b : ℝ} (ha : 0 < a) :
    (∃ F : ℝ, 0 ≤ F ∧ ∀ y : EuclideanSpace ℝ (Fin d), a ≤ ‖y‖ → ‖y‖ ≤ b →
      ∀ i, |limitField Q k i y| ≤ F) ∧
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ y y' : EuclideanSpace ℝ (Fin d), a ≤ ‖y‖ → ‖y‖ ≤ b →
      a ≤ ‖y'‖ → ‖y'‖ ≤ b → ‖y - y'‖ ≤ δ → ∀ i, |limitField Q k i y - limitField Q k i y'| ≤ η := by
  set A : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 b \ Metric.ball 0 a with hA
  have hmem : ∀ y, a ≤ ‖y‖ → ‖y‖ ≤ b → y ∈ A := by
    intro y h1 h2
    refine ⟨mem_closedBall_zero_iff.2 h2, fun h => ?_⟩
    rw [mem_ball_zero_iff] at h
    linarith
  have hAc : IsCompact A := (isCompact_closedBall _ _).diff Metric.isOpen_ball
  have hcont : ContinuousOn (fun y i => limitField Q k i y) A := by
    refine continuousOn_pi.2 fun i => continuousOn_limitField Q k i ha _ fun y hy => ?_
    have := hy.2
    rw [mem_ball_zero_iff, not_lt] at this
    exact this
  constructor
  · obtain ⟨F, hF⟩ := hAc.exists_bound_of_continuousOn hcont
    refine ⟨max F 0, le_max_right _ _, fun y h1 h2 i => ?_⟩
    have := (norm_le_pi_norm (fun i => limitField Q k i y) i).trans (hF y (hmem y h1 h2))
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · intro η hη
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff_le.1
      (hAc.uniformContinuousOn_of_continuous hcont) η hη
    refine ⟨δ, hδ, fun y y' h1 h2 h3 h4 h5 i => ?_⟩
    have := (dist_le_pi_dist _ _ i).trans
      (h y (hmem y h1 h2) y' (hmem y' h3 h4) (by rwa [dist_eq_norm]))
    rwa [Real.dist_eq] at this

/-- First order Taylor estimate for the leading term. -/
theorem taylor (hd : 3 ≤ d) (Q : MvPolynomial (Fin d) ℝ) (k : ℕ)
    (y y' : EuclideanSpace ℝ (Fin d)) (η : ℝ) (hη : 0 ≤ η)
    (h : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → y' + s • (y - y') ≠ 0 ∧
      ∀ i, |limitField Q k i (y' + s • (y - y')) - limitField Q k i y'| ≤ η) :
    |limitFunction Q k y - limitFunction Q k y' - ∑ i, limitField Q k i y' * (y - y') i| ≤
      d * η * ‖y - y'‖ := by
  set v := y - y' with hv
  set L := ∑ i, limitField Q k i y' * v i with hL
  set φ : ℝ → ℝ := fun s => limitFunction Q k (y' + s • v) - s * L with hφ
  have hder : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt φ
      ((∑ i, limitField Q k i (y' + s • v) * v i) - L) (Set.Icc 0 1) s := by
    intro s hs
    have h1 := hasDerivAt_limitFunction hd Q k y' v s (h s hs.1 hs.2).1
    have h2 : HasDerivAt (fun s : ℝ => s * L) L s := by
      simpa using (hasDerivAt_id s).mul_const L
    exact (h1.sub h2).hasDerivWithinAt
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖(∑ i, limitField Q k i (y' + s • v) * v i) - L‖ ≤ d * η * ‖v‖ := by
    intro s hs
    rw [hL, ← Finset.sum_sub_distrib, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ Finset.univ, |limitField Q k i (y' + s • v) * v i - limitField Q k i y' * v i| ≤
        η * ‖v‖ := by
      intro i _
      rw [← sub_mul, abs_mul]
      refine mul_le_mul ((h s hs.1 hs.2).2 i) ?_ (abs_nonneg _) hη
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le v i
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  have e1 : y' + v = y := by rw [hv]; abel
  simp only [hφ, one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero, norm_one, mul_one,
    e1, Real.norm_eq_abs] at this
  rwa [sub_right_comm] at this

theorem eval_smul {Q : MvPolynomial (Fin d) ℝ} {k : ℕ} (hQ : Q.IsHomogeneous k) (t : ℝ)
    (y : Fin d → ℝ) :
    MvPolynomial.eval (fun i => t * y i) Q = t ^ k * MvPolynomial.eval y Q := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h : ∑ i, m i = k := by
    have := hQ (MvPolynomial.mem_support_iff.1 hm)
    rw [Finsupp.weight_apply,
      Finsupp.sum_fintype m (fun i c => c • (1 : Fin d → ℕ) i) (fun i => zero_smul ℕ _)] at this
    simpa using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h]
  ring

theorem limitFunction_smul (_hd : 3 ≤ d) {Q : MvPolynomial (Fin d) ℝ} {k : ℕ}
    (hQ : Q.IsHomogeneous k) {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin d)) :
    limitFunction Q k (t • y) = (t ^ (d - 2 + k))⁻¹ * limitFunction Q k y := by
  have e : (fun i => (t • y) i) = fun i => t * y i := rfl
  have hp : t ^ (d - 2 + 2 * k) = t ^ (d - 2 + k) * t ^ k := by
    rw [← pow_add]; congr 1; omega
  rw [limitFunction, limitFunction, e, eval_smul hQ, norm_smul, Real.norm_of_nonneg ht.le,
    mul_pow, hp]
  have h1 : t ^ k ≠ 0 := pow_ne_zero _ ht.ne'
  field_simp

theorem limitField_smul (hd : 3 ≤ d) {Q : MvPolynomial (Fin d) ℝ} {k : ℕ}
    (hQ : Q.IsHomogeneous k) {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    limitField Q k i (t • y) = (t ^ (d - 2 + k + 1))⁻¹ * limitField Q k i y := by
  have e : (fun i => (t • y) i) = fun i => t * y i := rfl
  have hd1 : t ^ 2 * MvPolynomial.eval (fun i => t * y i) (MvPolynomial.pderiv i Q) =
      t ^ (k + 1) * MvPolynomial.eval (fun i => y i) (MvPolynomial.pderiv i Q) := by
    cases k with
    | zero =>
      have h0 : Q.totalDegree = 0 := Nat.le_zero.1 hQ.totalDegree_le
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 h0]
      simp
    | succ j =>
      have := eval_smul (hQ.pderiv (i := i)) t (fun i => y i)
      rw [this, Nat.add_sub_cancel, ← mul_assoc, ← pow_add, show 2 + j = j + 1 + 1 by ring]
  have hp : t ^ (d + 2 * k) = t ^ (d - 2 + k + 1) * t ^ (k + 1) := by
    rw [← pow_add]; congr 1; omega
  have hnum : ‖t • y‖ ^ 2 * MvPolynomial.eval (fun j => (t • y) j) (MvPolynomial.pderiv i Q) -
        ((d - 2 + 2 * k : ℕ) : ℝ) * (t • y) i * MvPolynomial.eval (fun j => (t • y) j) Q =
      t ^ (k + 1) * (‖y‖ ^ 2 * MvPolynomial.eval (fun j => y j) (MvPolynomial.pderiv i Q) -
        ((d - 2 + 2 * k : ℕ) : ℝ) * y i * MvPolynomial.eval (fun j => y j) Q) := by
    have ei : (t • y) i = t * y i := rfl
    rw [e, ei, eval_smul hQ, norm_smul, Real.norm_of_nonneg ht.le]
    linear_combination (‖y‖ ^ 2) * hd1
  rw [limitField, limitField, hnum, norm_smul, Real.norm_of_nonneg ht.le, mul_pow, hp]
  have h1 : t ^ (k + 1) ≠ 0 := pow_ne_zero _ ht.ne'
  field_simp

/-! ### Lattice points -/

theorem emb_apply (x : Vertex d) (i : Fin d) : latticeEuclideanEmbedding x i = (x i : ℝ) := rfl

theorem norm_le_sum_abs (x : EuclideanSpace ℝ (Fin d)) : ‖x‖ ≤ ∑ i, |x i| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (Finset.sum_nonneg fun i _ => abs_nonneg _)]
  refine le_trans (le_of_eq ?_)
    (Finset.sum_sq_le_sq_sum_of_nonneg fun (i : Fin d) _ => abs_nonneg (x i))
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs]

theorem norm_sub_le_of_cube {x z : Vertex d} {m : ℕ} (h : x ∈ supBox z m) :
    ‖latticeEuclideanEmbedding x - latticeEuclideanEmbedding z‖ ≤ d * m := by
  refine (norm_le_sum_abs _).trans ?_
  have : ∀ i ∈ Finset.univ,
      |(latticeEuclideanEmbedding x - latticeEuclideanEmbedding z) i| ≤ (m : ℝ) := by
    intro i _
    change |(x i : ℝ) - (z i : ℝ)| ≤ m
    exact_mod_cast mem_supBox.1 h i
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem abs_coord_le (x : Vertex d) (i : Fin d) : |(x i : ℝ)| ≤ ‖latticeEuclideanEmbedding x‖ := by
  rw [← Real.norm_eq_abs, ← emb_apply]
  exact PiLp.norm_apply_le _ i

theorem componentSlope_single (C : OpenComponent ω) (i : Fin d) (x : C) :
    componentSlope C (Pi.single i 1) x = (x.val i : ℝ) := by
  simp only [componentSlope, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem laplacian_sub_affine (C : OpenComponent ω) (u : C → ℝ) (Φ : Fin d → C → ℝ) (c : ℝ)
    (a b : Fin d → ℝ) (x : C) :
    componentLaplacian C (fun v => u v - (c + ∑ i, a i * (Φ i v - b i))) x =
      componentLaplacian C u x - ∑ i, a i * componentLaplacian C (Φ i) x := by
  unfold componentLaplacian
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e : ∑ i, a i * (Φ i y - Φ i x) =
      ∑ i, a i * (Φ i y - b i) - ∑ i, a i * (Φ i x - b i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  ring

theorem finite_annulusEdges (C : OpenComponent ω) (ρ R : ℝ) : (annulusEdges C ρ R).Finite := by
  refine Set.Finite.subset ((componentEuclideanBall C 0 R) ×ˢ
    (componentEuclideanBall C 0 (R + d + 1))).finite_toSet ?_
  rintro e ⟨⟨hadj, i, hi⟩, _, h2⟩
  have h0 : latticeEuclideanEmbedding (0 : Vertex d) = 0 := by
    ext j
    change (((0 : Vertex d) j : ℤ) : ℝ) = 0
    simp
  have hc : e.2.val ∈ supBox e.1.val 1 := by
    rw [mem_supBox]
    intro j
    rw [abs_sub_comm]
    exact_mod_cast abs_sub_le_one_of_openGraph_adj hadj j
  have h3 := norm_sub_le_of_cube hc
  have h4 := norm_le_norm_add_norm_sub' (latticeEuclideanEmbedding e.2.val)
    (latticeEuclideanEmbedding e.1.val)
  rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe,
    mem_componentEuclideanBall, mem_componentEuclideanBall, h0, dist_zero_right, dist_zero_right]
  change ‖latticeEuclideanEmbedding e.1.val‖ < R at h2
  push_cast at h3
  exact ⟨h2, by linarith⟩

end GradientApproxProof

open GradientApproxProof in
set_option maxHeartbeats 2000000 in
/-- **R5.** On annuli the gradient of the potential is, in mean square, the gradient of the
leading term composed with the harmonic coordinates. -/
theorem GradientApprox_holds (d : ℕ) (hd : 3 ≤ d) : GradientApprox d := by
  intro ω h
  generalize uniqueInfiniteComponent h = C
  intro Φ hΦ f u hf hu k Q hQ hexp ρ hρ hρ1 ε hε
  set n := d - 2 + k with hn
  have hexp2 : 2 * (d - 1 + k) = 2 * (n + 1) := by omega
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 : (0 : ℝ) < d := by linarith
  set K : ℝ := 32 * d * 45 ^ d * (4 * (d : ℝ) ^ 2 + 1) ^ 2 + 3200 * (d : ℝ) ^ 5 * 9 ^ d with hK
  have hK0 : 0 < K := by positivity
  set η : ℝ := min 1 (ε / K) with hη
  have hη0 : 0 < η := lt_min one_pos (div_pos hε hK0)
  have hηK : η ^ 2 * K ≤ ε := by
    have h1 : η ^ 2 ≤ η := by
      rw [sq]; exact mul_le_of_le_one_left hη0.le (min_le_left _ _)
    have h2 : η * K ≤ ε := (le_div_iff₀ hK0).1 (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_right h1 hK0.le).trans h2
  obtain ⟨⟨F, hF0, hF⟩, huc⟩ := limitField_uniform Q k (a := ρ / 2) (b := 2) (half_pos hρ)
  obtain ⟨δ, hδ, hδF⟩ := huc η hη0
  set σ : ℝ := min δ (ρ / 4) with hσ
  have hσ0 : 0 < σ := lt_min hδ (by linarith)
  have hσδ : σ ≤ δ := min_le_left _ _
  have hσρ : σ ≤ ρ / 4 := min_le_right _ _
  set s : ℝ := σ / (4 * d) with hs
  have hs0 : 0 < s := div_pos hσ0 (by positivity)
  have hσs : σ = 4 * d * s := by rw [hs]; field_simp
  have hs1 : s ≤ 1 := by
    have : σ ≤ 4 * d := by linarith
    rw [hs, div_le_one (by positivity)]; exact this
  set D : ℝ := (2 / ρ) ^ n + 3 * d * F + 1 with hD
  have hD0 : 0 < D := by positivity
  set τ : ℝ := η * s / D with hτ
  have hτ0 : 0 < τ := div_pos (mul_pos hη0 hs0) hD0
  -- the potential is close to the leading term far away
  have hfar : ∃ B : ℝ, ∀ v : C, B ≤ enorm' v →
      enorm' v ^ n * |u v - limitFunction Q k (latticeEuclideanEmbedding v.val)| ≤ τ ∧ f v = 0 := by
    have h1 : ∀ᶠ v : C in cofinite, |enorm' v ^ n *
        (u v - limitFunction Q k (latticeEuclideanEmbedding v.val))| < τ := by
      have := (Metric.tendsto_nhds.1 hexp) τ hτ0
      simpa only [Real.dist_eq, sub_zero] using this
    have hS : ({v : C | ¬ |enorm' v ^ n *
        (u v - limitFunction Q k (latticeEuclideanEmbedding v.val))| < τ} ∪
        Function.support f).Finite := (eventually_cofinite.1 h1).union hf
    obtain ⟨B, hB⟩ := (hS.image fun v : C => enorm' v).bddAbove
    refine ⟨B + 1, fun v hv => ?_⟩
    have hv' : v ∉ {v : C | ¬ |enorm' v ^ n *
        (u v - limitFunction Q k (latticeEuclideanEmbedding v.val))| < τ} ∪ Function.support f := by
      intro hmem
      have := hB (Set.mem_image_of_mem _ hmem)
      linarith
    rw [Set.mem_union, not_or] at hv'
    refine ⟨?_, by simpa [Function.mem_support] using hv'.2⟩
    have := not_not.1 hv'.1
    have hpos : (0 : ℝ) ≤ enorm' v ^ n := pow_nonneg (norm_nonneg _) _
    rw [abs_mul, abs_of_nonneg hpos] at this
    exact this.le
  obtain ⟨B, hB⟩ := hfar
  -- the harmonic coordinates are close to the coordinates
  have hcoord : ∀ t : ℝ, 0 < t → ∃ R₁ : ℝ, ∀ R : ℝ, R₁ ≤ R → ∀ i, ∀ v : C,
      enorm' v < R → |Φ i v - (v.val i : ℝ)| ≤ t * R := by
    intro t ht
    choose R₁ _ hR₁ using fun i => (hΦ i).2 t ht
    obtain ⟨M, hM⟩ := (Set.finite_range R₁).bddAbove
    refine ⟨M, fun R hR i v hv => ?_⟩
    have h0 : latticeEuclideanEmbedding (0 : Vertex d) = 0 := by
      ext j
      change (((0 : Vertex d) j : ℤ) : ℝ) = 0
      simp
    have := hR₁ i R ((hM (Set.mem_range_self i)).trans hR) v (by
      rw [mem_componentEuclideanBall, h0, dist_zero_right]; exact hv)
    rwa [componentSlope_single] at this
  obtain ⟨R₁, hR₁⟩ := hcoord τ hτ0
  obtain ⟨R₂, hR₂⟩ := hcoord 1 one_pos
  refine ⟨max 1 (max (1 / s) (max (2 * B / ρ) (max R₁ R₂))), fun R hR => ?_⟩
  simp only [max_le_iff] at hR
  obtain ⟨hR1, hRs, hRB, hRR₁, hRR₂⟩ := hR
  have hR0 : 0 < R := by linarith
  have hsR : 1 ≤ s * R := by
    rw [div_le_iff₀ hs0] at hRs; linarith
  have hBR : B ≤ ρ / 2 * R := by
    rw [div_le_iff₀ hρ] at hRB; linarith
  set m : ℕ := ⌈s * R⌉₊ with hm
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (by
    rw [hm, Ne, Nat.ceil_eq_zero, not_le]; linarith)
  have hmlo : s * R ≤ m := Nat.le_ceil _
  have hmhi : (m : ℝ) ≤ 2 * (s * R) := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ s * R)
    rw [← hm] at this
    linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hfin := finite_annulusEdges C ρ R
  rw [hexp2, finsum_mem_eq_finite_toFinset_sum _ hfin]
  set A := hfin.toFinset with hA
  have hAmem : ∀ e ∈ A, e ∈ orientedEdges C ∧ ρ * R ≤ enorm' e.1 ∧ enorm' e.1 < R := by
    intro e he
    exact hfin.mem_toFinset.1 he
  set P : ℝ := (R ^ (n + 1))⁻¹ with hP
  have hP0 : 0 < P := inv_pos.2 (pow_pos hR0 _)
  -- centres of the cubes
  set cen : C × C → Vertex d := fun e i => (2 * m + 1 : ℤ) * ((e.1.val i + m) / (2 * m + 1 : ℤ))
    with hcen
  have hbase : ∀ e : C × C, e.1.val ∈ supBox (cen e) m := by
    intro e
    rw [mem_supBox]
    intro i
    have h1 := Int.mul_ediv_add_emod (e.1.val i + m) (2 * m + 1 : ℤ)
    have h2 := Int.emod_nonneg (e.1.val i + m) (by omega : (2 * m + 1 : ℤ) ≠ 0)
    have h3 := Int.emod_lt_of_pos (e.1.val i + m) (by omega : (0 : ℤ) < 2 * m + 1)
    simp only [hcen]
    rw [abs_le]
    constructor <;> omega
  -- one cube
  have hone : ∀ z ∈ A.image cen, ∑ e ∈ A.filter (fun e => cen e = z),
      (u e.1 - u e.2 - ∑ i, limitField Q k i (latticeEuclideanEmbedding e.1.val) *
          coordJump Φ e i) ^ 2 ≤
        32 * d * (9 * (s * R)) ^ d * ((4 * (d : ℝ) ^ 2 + 1) * η) ^ 2 * P ^ 2 +
          2 * d * η ^ 2 * P ^ 2 *
            ∑ e ∈ A.filter (fun e => cen e = z), ∑ i, coordJump Φ e i ^ 2 := by
    intro z hz
    obtain ⟨e₀, he₀, hze⟩ := Finset.mem_image.1 hz
    set E := A.filter (fun e => cen e = z) with hE
    have hEmem : ∀ e ∈ E, e ∈ orientedEdges C ∧ e.1.val ∈ supBox z m ∧
        ρ * R ≤ enorm' e.1 ∧ enorm' e.1 < R := by
      intro e he
      rw [hE, Finset.mem_filter] at he
      have := hAmem e he.1
      exact ⟨this.1, he.2 ▸ hbase e, this.2⟩
    set y' : EuclideanSpace ℝ (Fin d) := R⁻¹ • latticeEuclideanEmbedding z with hy'
    have hzy : latticeEuclideanEmbedding z = R • y' := by rw [hy', smul_inv_smul₀ hR0.ne']
    -- distances from the centre
    have hsmall : ∀ x : Vertex d, x ∈ supBox z (2 * m) →
        ‖R⁻¹ • latticeEuclideanEmbedding x - y'‖ ≤ σ := by
      intro x hx
      have h1 := norm_sub_le_of_cube hx
      rw [hy', ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR0.le),
        inv_mul_le_iff₀ hR0]
      refine h1.trans ?_
      push_cast
      have : (d : ℝ) * (2 * m) ≤ d * (4 * (s * R)) :=
        mul_le_mul_of_nonneg_left (by linarith) hd0.le
      refine this.trans (le_of_eq ?_)
      rw [hσs]; ring
    have hynorm : ∀ x : Vertex d, ‖R⁻¹ • latticeEuclideanEmbedding x‖ =
        ‖latticeEuclideanEmbedding x‖ / R := by
      intro x
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR0.le), inv_mul_eq_div]
    have hcube2 : e₀.1.val ∈ supBox z (2 * m) := by
      rw [mem_supBox]
      intro i
      have := mem_supBox.1 (hze ▸ hbase e₀) i
      push_cast
      omega
    have he₀' := hAmem e₀ he₀
    have hy'lo : ρ - σ ≤ ‖y'‖ := by
      have h1 := hsmall _ hcube2
      have h2 : ρ ≤ ‖R⁻¹ • latticeEuclideanEmbedding e₀.1.val‖ := by
        rw [hynorm, le_div_iff₀ hR0]; exact he₀'.2.1
      have h3 := norm_le_norm_add_norm_sub' (R⁻¹ • latticeEuclideanEmbedding e₀.1.val) y'
      linarith
    have hy'hi : ‖y'‖ ≤ 1 + σ := by
      have h1 := hsmall _ hcube2
      have h2 : ‖R⁻¹ • latticeEuclideanEmbedding e₀.1.val‖ ≤ 1 := by
        rw [hynorm, div_le_one hR0]; exact he₀'.2.2.le
      have h3 := norm_le_norm_add_norm_sub
        (R⁻¹ • latticeEuclideanEmbedding e₀.1.val) y'
      linarith
    have hy'A : ρ / 2 ≤ ‖y'‖ ∧ ‖y'‖ ≤ 2 := ⟨by linarith, by linarith⟩
    have hnear : ∀ y : EuclideanSpace ℝ (Fin d), ‖y - y'‖ ≤ σ →
        ρ / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 := by
      intro y hy
      have h1 := norm_le_norm_add_norm_sub' y y'
      have h2 := norm_le_norm_add_norm_sub y y'
      exact ⟨by linarith, by linarith⟩
    set a : Fin d → ℝ := fun i => limitField Q k i (latticeEuclideanEmbedding z) with ha
    set w : C → ℝ := fun v => u v -
      (limitFunction Q k (latticeEuclideanEmbedding z) + ∑ i, a i * (Φ i v - (z i : ℝ))) with hw
    have haP : ∀ i, a i = P * limitField Q k i y' := by
      intro i
      simp only [ha]
      rw [hzy, limitField_smul hd hQ hR0]
    have hvfar : ∀ v : C, v.val ∈ supBox z (2 * m) → ρ / 2 * R ≤ enorm' v ∧ enorm' v < 3 * R := by
      intro v hv
      have h1 := hnear _ (hsmall _ hv)
      rw [hynorm, le_div_iff₀ hR0, div_le_iff₀ hR0] at h1
      change ρ / 2 * R ≤ enorm' v ∧ enorm' v ≤ 2 * R at h1
      exact ⟨h1.1, by linarith [h1.2]⟩
    have hharm : ∀ v : C, v.val ∈ supBox z (2 * m) → componentLaplacian C w v = 0 := by
      intro v hv
      have hf0 := (hB v (hBR.trans (hvfar v hv).1)).2
      have h1 : componentLaplacian C u v = 0 := by
        have := hu v
        rw [hf0, neg_eq_zero] at this
        exact this
      simp only [hw]
      rw [laplacian_sub_affine, h1, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun i _ => by rw [(hΦ i).1.1 v, mul_zero]
    set M : ℝ := (R ^ n)⁻¹ * ((4 * (d : ℝ) ^ 2 + 1) * η * s) with hM
    have hbound : ∀ v : C, v.val ∈ supBox z (2 * m) → |w v| ≤ M := by
      intro v hv
      have hvf := hvfar v hv
      set y := R⁻¹ • latticeEuclideanEmbedding v.val with hy
      have hvy : latticeEuclideanEmbedding v.val = R • y := by rw [hy, smul_inv_smul₀ hR0.ne']
      have hQn : (0 : ℝ) ≤ (R ^ n)⁻¹ := inv_nonneg.2 (pow_nonneg hR0.le _)
      -- the potential against the leading term
      have h1 : |u v - limitFunction Q k (latticeEuclideanEmbedding v.val)| ≤
          (R ^ n)⁻¹ * (τ * (2 / ρ) ^ n) := by
        have h2 := (hB v (hBR.trans hvf.1)).1
        have h3 : 0 < ρ / 2 * R := mul_pos (half_pos hρ) hR0
        have h4 : (ρ / 2 * R) ^ n ≤ enorm' v ^ n := pow_le_pow_left₀ h3.le hvf.1 _
        have h5 := (mul_le_mul_of_nonneg_right h4 (abs_nonneg _)).trans h2
        have h6 : |u v - limitFunction Q k (latticeEuclideanEmbedding v.val)| ≤
            τ / (ρ / 2 * R) ^ n := by
          rw [le_div_iff₀ (pow_pos h3 _), mul_comm]; exact h5
        refine h6.trans (le_of_eq ?_)
        rw [mul_pow, div_pow, div_pow]
        field_simp
      -- Taylor
      have h2 : |limitFunction Q k (latticeEuclideanEmbedding v.val) -
          limitFunction Q k (latticeEuclideanEmbedding z) -
          ∑ i, a i * ((v.val i : ℝ) - (z i : ℝ))| ≤ (R ^ n)⁻¹ * (d * η * σ) := by
        have hyy : ‖y - y'‖ ≤ σ := hsmall _ hv
        have ht := taylor hd Q k y y' η hη0.le (fun t ht0 ht1 => by
          have h3 : ‖y' + t • (y - y') - y'‖ ≤ σ := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
            exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans hyy
          have h4 := hnear _ h3
          refine ⟨?_, hδF _ _ h4.1 h4.2 hy'A.1 hy'A.2 (h3.trans hσδ)⟩
          rw [← norm_pos_iff]
          exact lt_of_lt_of_le (half_pos hρ) h4.1)
        have e : limitFunction Q k (latticeEuclideanEmbedding v.val) -
            limitFunction Q k (latticeEuclideanEmbedding z) -
            ∑ i, a i * ((v.val i : ℝ) - (z i : ℝ)) =
            (R ^ n)⁻¹ * (limitFunction Q k y - limitFunction Q k y' -
              ∑ i, limitField Q k i y' * (y - y') i) := by
          rw [mul_sub, mul_sub, ← limitFunction_smul hd hQ hR0, ← limitFunction_smul hd hQ hR0,
            ← hvy, ← hzy, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          have ei : (y - y') i = R⁻¹ * ((v.val i : ℝ) - (z i : ℝ)) := by
            change R⁻¹ * (v.val i : ℝ) - R⁻¹ * (z i : ℝ) = _
            ring
          have eP : P = (R ^ n)⁻¹ * R⁻¹ := by rw [hP, pow_succ, mul_inv]
          rw [haP, ei, eP]; ring
        rw [e, abs_mul, abs_of_nonneg hQn]
        refine mul_le_mul_of_nonneg_left (ht.trans ?_) hQn
        exact mul_le_mul_of_nonneg_left hyy (mul_nonneg hd0.le hη0.le)
      -- the coordinates
      have h3 : |∑ i, a i * (Φ i v - (v.val i : ℝ))| ≤ (R ^ n)⁻¹ * (τ * (3 * d * F)) := by
        have h4 : ∀ i ∈ Finset.univ, |a i * (Φ i v - (v.val i : ℝ))| ≤ P * F * (τ * (3 * R)) := by
          intro i _
          rw [abs_mul, haP, abs_mul, abs_of_pos hP0]
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hF y' hy'A.1 hy'A.2 i) hP0.le)
            (hR₁ (3 * R) (by linarith) i v hvf.2) (abs_nonneg _) (mul_nonneg hP0.le hF0)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h4).trans (le_of_eq ?_))
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hP, pow_succ,
          mul_inv]
        field_simp
      have e : w v = (u v - limitFunction Q k (latticeEuclideanEmbedding v.val)) +
          (limitFunction Q k (latticeEuclideanEmbedding v.val) -
            limitFunction Q k (latticeEuclideanEmbedding z) -
            ∑ i, a i * ((v.val i : ℝ) - (z i : ℝ))) -
          ∑ i, a i * (Φ i v - (v.val i : ℝ)) := by
        have e2 : ∑ i, a i * (Φ i v - (z i : ℝ)) =
            ∑ i, a i * ((v.val i : ℝ) - (z i : ℝ)) + ∑ i, a i * (Φ i v - (v.val i : ℝ)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        simp only [hw]
        rw [e2]; ring
      have hτD : τ * D = η * s := by rw [hτ]; field_simp
      have hsum : τ * (2 / ρ) ^ n + d * η * σ + τ * (3 * d * F) ≤
          (4 * (d : ℝ) ^ 2 + 1) * η * s := by
        have h5 : τ * (2 / ρ) ^ n + τ * (3 * d * F) ≤ η * s := by
          rw [← hτD, hD]
          have := hτ0.le
          nlinarith
        have h6 : (d : ℝ) * η * σ = 4 * (d : ℝ) ^ 2 * η * s := by rw [hσs]; ring
        nlinarith
      rw [e, hM]
      refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
      refine (add_le_add (add_le_add h1 h2) h3).trans ?_
      rw [← mul_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left hsum hQn
    have hcac := cube_caccioppoli C w z m hm1 M hharm hbound E
      (fun e he => ⟨(hEmem e he).1, (hEmem e he).2.1⟩)
    have hcac' : ∑ e ∈ E, (w e.1 - w e.2) ^ 2 ≤
        16 * d * (9 * (s * R)) ^ d * ((4 * (d : ℝ) ^ 2 + 1) * η) ^ 2 * P ^ 2 := by
      refine hcac.trans ?_
      have h1 : ((4 * m + 1 : ℕ) : ℝ) ≤ 9 * (s * R) := by
        push_cast; linarith
      have h2 : M ^ 2 / (m : ℝ) ^ 2 ≤ ((4 * (d : ℝ) ^ 2 + 1) * η) ^ 2 * P ^ 2 := by
        rw [div_le_iff₀ (pow_pos hm0 2), ← mul_pow, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        have h3 : M = (4 * (d : ℝ) ^ 2 + 1) * η * P * (s * R) := by
          rw [hM, hP, pow_succ R n, mul_inv]; field_simp
        rw [h3]
        exact mul_le_mul_of_nonneg_left hmlo (by positivity)
      have h4 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 d
      calc 16 * d * ((4 * m + 1 : ℕ) : ℝ) ^ d * M ^ 2 / (m : ℝ) ^ 2
          = 16 * d * ((4 * m + 1 : ℕ) : ℝ) ^ d * (M ^ 2 / (m : ℝ) ^ 2) := by ring
        _ ≤ 16 * d * (9 * (s * R)) ^ d * (((4 * (d : ℝ) ^ 2 + 1) * η) ^ 2 * P ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity)) h2 (by positivity)
            (by positivity)
        _ = _ := by ring
    have hedge : ∀ e ∈ E, (u e.1 - u e.2 -
          ∑ i, limitField Q k i (latticeEuclideanEmbedding e.1.val) * coordJump Φ e i) ^ 2 ≤
        2 * (w e.1 - w e.2) ^ 2 + 2 * d * η ^ 2 * P ^ 2 * ∑ i, coordJump Φ e i ^ 2 := by
      intro e he
      set b : Fin d → ℝ := fun i => limitField Q k i (latticeEuclideanEmbedding e.1.val) with hb
      have e1 : u e.1 - u e.2 - ∑ i, b i * coordJump Φ e i =
          (w e.1 - w e.2) + ∑ i, (a i - b i) * coordJump Φ e i := by
        have e2 : ∑ i, (a i - b i) * coordJump Φ e i =
            ∑ i, a i * (Φ i e.1 - (z i : ℝ)) - ∑ i, a i * (Φ i e.2 - (z i : ℝ)) -
              ∑ i, b i * coordJump Φ e i := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by simp only [coordJump]; ring
        rw [e2]
        simp only [hw]
        ring
      have hab : ∀ i, (a i - b i) ^ 2 ≤ (η * P) ^ 2 := by
        intro i
        set x := R⁻¹ • latticeEuclideanEmbedding e.1.val with hx
        have hxy : latticeEuclideanEmbedding e.1.val = R • x := by rw [hx, smul_inv_smul₀ hR0.ne']
        have hxc : e.1.val ∈ supBox z (2 * m) := by
          rw [mem_supBox]
          intro j
          have := mem_supBox.1 (hEmem e he).2.1 j
          push_cast
          omega
        have h1 := hsmall _ hxc
        have h2 := hnear _ h1
        have h3 := hδF _ _ hy'A.1 hy'A.2 h2.1 h2.2 ((norm_sub_rev _ _).le.trans (h1.trans hσδ)) i
        have h4 : |a i - b i| ≤ η * P := by
          have e3 : b i = P * limitField Q k i x := by
            simp only [hb]
            rw [hxy, limitField_smul hd hQ hR0]
          rw [haP, e3, ← mul_sub, abs_mul, abs_of_pos hP0, mul_comm η]
          exact mul_le_mul_of_nonneg_left h3 hP0.le
        have := pow_le_pow_left₀ (abs_nonneg _) h4 2
        rwa [sq_abs] at this
      have hcs : (∑ i, (a i - b i) * coordJump Φ e i) ^ 2 ≤
          d * (η * P) ^ 2 * ∑ i, coordJump Φ e i ^ 2 := by
        refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => sq_nonneg _)
        refine (Finset.sum_le_sum fun i _ => hab i).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [e1]
      have h5 := add_sq_le (a := w e.1 - w e.2) (b := ∑ i, (a i - b i) * coordJump Φ e i)
      nlinarith
    refine (Finset.sum_le_sum hedge).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine add_le_add ((mul_le_mul_of_nonneg_left hcac' zero_le_two).trans (le_of_eq ?_)) le_rfl
    ring
  -- number of cubes
  have hcard : ((A.image cen).card : ℝ) ≤ (5 / s) ^ d := by
    set N : ℕ := ⌈1 / s⌉₊ with hN
    have hsub : A.image cen ⊆ (supBox (0 : Vertex d) N).image fun q i => (2 * m + 1 : ℤ) * q i := by
      intro z hz
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hz
      refine Finset.mem_image.2 ⟨fun i => (e.1.val i + m) / (2 * m + 1 : ℤ), ?_, rfl⟩
      rw [mem_supBox]
      intro i
      rw [Pi.zero_apply, sub_zero]
      set q := (e.1.val i + m) / (2 * m + 1 : ℤ) with hq
      have h1 := mem_supBox.1 (hbase e) i
      have h2 : |(e.1.val i : ℝ)| ≤ R :=
        (abs_coord_le _ i).trans (hAmem e he).2.2.le
      have h3 : |(e.1.val i : ℝ) - ((2 * m + 1 : ℝ) * q)| ≤ m := by
        have := (Int.cast_le (R := ℝ)).2 h1
        simpa only [hcen, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat,
          Int.cast_one, Int.cast_natCast] using this
      have h4 : (2 * m + 1 : ℝ) * |(q : ℝ)| ≤ R + m := by
        have := abs_sub_abs_le_abs_sub ((2 * m + 1 : ℝ) * q) (e.1.val i : ℝ)
        rw [abs_sub_comm ((2 * m + 1 : ℝ) * q), abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * m + 1)] at this
        linarith
      have h5 : |(q : ℝ)| ≤ 1 / s := by
        rw [le_div_iff₀ hs0]
        have h6 : (2 * m + 1 : ℝ) * (|(q : ℝ)| * s) ≤ (2 * m + 1) * 1 := by
          have h7 := mul_le_mul_of_nonneg_right h4 hs0.le
          have h8 : (m : ℝ) * s ≤ m := mul_le_of_le_one_right hm0.le hs1
          have h9 : R * s ≤ m := by rw [mul_comm]; exact hmlo
          nlinarith
        exact le_of_mul_le_mul_left h6 (by positivity)
      have h10 : |(q : ℝ)| ≤ (N : ℝ) := h5.trans (Nat.le_ceil _)
      exact_mod_cast h10
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [card_supBox] at h1
    have h2 : ((2 * N + 1 : ℕ) : ℝ) ≤ 5 / s := by
      have h3 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 / s)
      rw [← hN] at h3
      have h4 : (1 : ℝ) ≤ 1 / s := by rw [le_div_iff₀ hs0]; linarith
      have h5 : 5 / s = 5 * (1 / s) := by ring
      push_cast
      linarith
    refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 d)
    exact_mod_cast h1
  -- the energy of the coordinates
  have henergy : ∑ e ∈ A, ∑ i, coordJump Φ e i ^ 2 ≤ 1600 * (d : ℝ) ^ 4 * 9 ^ d * R ^ d := by
    set M : ℕ := ⌈R⌉₊ with hM
    have hMlo : R ≤ M := Nat.le_ceil _
    have hMhi : (M : ℝ) ≤ 2 * R := by
      have := Nat.ceil_lt_add_one hR0.le
      rw [← hM] at this
      linarith
    have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (by
      rw [hM, Ne, Nat.ceil_eq_zero, not_le]; exact hR0)
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
    have h0 : latticeEuclideanEmbedding (0 : Vertex d) = 0 := by
      ext j
      change (((0 : Vertex d) j : ℤ) : ℝ) = 0
      simp
    have hi : ∀ i, ∑ e ∈ A, coordJump Φ e i ^ 2 ≤ 1600 * (d : ℝ) ^ 3 * 9 ^ d * R ^ d := by
      intro i
      have hbd : ∀ v : C, v.val ∈ supBox 0 (2 * M) → |Φ i v| ≤ 10 * d * R := by
        intro v hv
        have h1 := norm_sub_le_of_cube hv
        rw [h0, sub_zero] at h1
        push_cast at h1
        have h2 : enorm' v ≤ 4 * d * R := by
          refine h1.trans ?_
          have := mul_le_mul_of_nonneg_left hMhi (by positivity : (0 : ℝ) ≤ 2 * d)
          nlinarith
        have h3 : 4 * (d : ℝ) * R < 5 * d * R := by
          have := mul_pos hd0 hR0
          nlinarith
        have h4 : R ≤ 5 * d * R := le_mul_of_one_le_left hR0.le (by linarith)
        have h5 := hR₂ (5 * d * R) (hRR₂.trans h4) i v (h2.trans_lt h3)
        have h6 : |(v.val i : ℝ)| ≤ 4 * d * R := (abs_coord_le _ i).trans h2
        have h7 := abs_sub_abs_le_abs_sub (Φ i v) (v.val i : ℝ)
        have := mul_pos hd0 hR0
        nlinarith
      have h1 := cube_caccioppoli C (Φ i) 0 M hM1 (10 * d * R) (fun v _ => (hΦ i).1.1 v) hbd A
        (fun e he => by
          refine ⟨(hAmem e he).1, ?_⟩
          rw [mem_supBox]
          intro j
          rw [Pi.zero_apply, sub_zero]
          have h2 : |(e.1.val j : ℝ)| ≤ (M : ℝ) :=
            (abs_coord_le _ j).trans ((hAmem e he).2.2.le.trans hMlo)
          exact_mod_cast h2)
      refine h1.trans ?_
      have h2 : ((4 * M + 1 : ℕ) : ℝ) ≤ 9 * R := by
        push_cast; linarith
      have h3 : (10 * d * R) ^ 2 / (M : ℝ) ^ 2 ≤ 100 * (d : ℝ) ^ 2 := by
        rw [div_le_iff₀ (pow_pos hM0 2)]
        have h4 := pow_le_pow_left₀ hR0.le hMlo 2
        have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 100 * (d : ℝ) ^ 2)
        nlinarith
      have h5 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 d
      calc 16 * d * ((4 * M + 1 : ℕ) : ℝ) ^ d * (10 * d * R) ^ 2 / (M : ℝ) ^ 2
          = 16 * d * ((4 * M + 1 : ℕ) : ℝ) ^ d * ((10 * d * R) ^ 2 / (M : ℝ) ^ 2) := by ring
        _ ≤ 16 * d * (9 * R) ^ d * (100 * (d : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h5 (by positivity)) h3 (by positivity)
            (by positivity)
        _ = _ := by rw [mul_pow]; ring
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- assembly
  have hmain := Finset.sum_le_sum hone
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_fiberwise_of_maps_to (g := cen) (t := A.image cen)
      (fun e he => Finset.mem_image_of_mem _ he),
    Finset.sum_fiberwise_of_maps_to (g := cen) (t := A.image cen)
      (fun e he => Finset.mem_image_of_mem _ he)] at hmain
  have h1 : ((A.image cen).card : ℝ) *
      (32 * d * (9 * (s * R)) ^ d * ((4 * (d : ℝ) ^ 2 + 1) * η) ^ 2 * P ^ 2) ≤
      (32 * d * 45 ^ d * (4 * (d : ℝ) ^ 2 + 1) ^ 2) * (η ^ 2 * R ^ d * P ^ 2) := by
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (le_of_eq ?_)
    have e : (5 / s) ^ d * (9 * (s * R)) ^ d = 45 ^ d * R ^ d := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      field_simp
      ring
    linear_combination (32 * d * ((4 * (d : ℝ) ^ 2 + 1) * η) ^ 2 * P ^ 2) * e
  have h2 : 2 * d * η ^ 2 * P ^ 2 * (∑ e ∈ A, ∑ i, coordJump Φ e i ^ 2) ≤
      (3200 * (d : ℝ) ^ 5 * 9 ^ d) * (η ^ 2 * R ^ d * P ^ 2) := by
    refine (mul_le_mul_of_nonneg_left henergy (by positivity)).trans (le_of_eq ?_)
    ring
  have h3 := hmain.trans (add_le_add h1 h2)
  rw [← add_mul, ← hK] at h3
  have hPR : R ^ (2 * (n + 1)) * P ^ 2 = 1 := by
    rw [hP, inv_pow, ← pow_mul, mul_comm (n + 1) 2]
    exact mul_inv_cancel₀ (pow_ne_zero _ hR0.ne')
  refine (mul_le_mul_of_nonneg_left h3 (pow_nonneg hR0.le _)).trans ?_
  have e : R ^ (2 * (n + 1)) * (K * (η ^ 2 * R ^ d * P ^ 2)) = (η ^ 2 * K) * R ^ d := by
    linear_combination (K * η ^ 2 * R ^ d) * hPR
  rw [e]
  exact mul_le_mul_of_nonneg_right hηK (pow_nonneg hR0.le _)

end RigidityDecay
