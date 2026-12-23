/-
`TopPart`: the pairing of an orthogonal source with a harmonic function of order `k` is a linear
function of the top homogeneous part of the approximating polynomial.

The statement is derived from four parts, which are then proved.
-/
import RapidDecay.PiecesRare
import PercolationClusterHomogenization.Proofs.Regularity.PlanarMesoscopicRegularity

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology Classical

namespace RigidityDecay.TopAux

open LatticeProb.Percolation Rigidity.Proofs.Regularity

variable {d : ℕ} {ω : Configuration d}

/-- `P` approximates `w` to order `o(r^k)` in mean square on the balls about the origin. -/
def Approx (C : OpenComponent ω) (k : ℕ) (w : C → ℝ) (P : MvPolynomial (Fin d) ℝ) : Prop :=
  Tendsto (fun r : ℝ => componentBallL2 C 0 r (w - restrictContinuumPolynomial C P) / r ^ k)
    atTop (𝓝 0)

/-- Part 1. If `P` has no term of degree `k > 0`, then `w` has order `k - 1`. -/
def LowerOrder (d : ℕ) : Prop :=
  ∀ (ω : Configuration d) (C : OpenComponent ω) (k : ℕ), 0 < k →
    ∀ w ∈ harmonicGrowthSpace C k, ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ k →
      MvPolynomial.homogeneousComponent k P = 0 → Approx C k w P →
        w ∈ harmonicGrowthSpace C (k - 1)

/-- Part 2. A harmonic function of order zero whose ball norms tend to zero vanishes. -/
def OrderZeroSmall (d : ℕ) : Prop :=
  ∀ (ω : Configuration d) (h : HasUniqueInfiniteOpenComponent ω),
    RegularAtOrigin (uniqueInfiniteComponent h) →
    ∀ w ∈ harmonicGrowthSpace (uniqueInfiniteComponent h) 0,
      Tendsto (fun r : ℝ => componentBallL2 (uniqueInfiniteComponent h) 0 r w) atTop (𝓝 0) →
        w = 0

/-- Part 3. The approximating pairs form a linear space. -/
def ApproxLinear (d : ℕ) : Prop :=
  ∀ (ω : Configuration d) (C : OpenComponent ω) (k : ℕ),
    Approx C k 0 0 ∧
    (∀ w₁ P₁ w₂ P₂, Approx C k w₁ P₁ → Approx C k w₂ P₂ → Approx C k (w₁ + w₂) (P₁ + P₂)) ∧
    ∀ (a : ℝ) w P, Approx C k w P → Approx C k (a • w) (a • P)

/-- Part 4. A functional that vanishes on the kernel of a linear map factors through it. -/
def Factor : Prop :=
  ∀ (S W : Type) [AddCommGroup S] [Module ℝ S] [AddCommGroup W] [Module ℝ W]
    (T : S →ₗ[ℝ] W) (F : S →ₗ[ℝ] ℝ), LinearMap.ker T ≤ LinearMap.ker F →
      ∃ L : W →ₗ[ℝ] ℝ, ∀ s, F s = L (T s)

/-! ### The four parts -/

lemma ball_le (C : OpenComponent ω) (r B : ℝ) (u : C → ℝ) (hB : 0 ≤ B)
    (h : ∀ x ∈ componentEuclideanBall C 0 r, |u x| ≤ B) : componentBallL2 C 0 r u ≤ B := by
  unfold componentBallL2
  refine (Real.sqrt_le_sqrt (div_le_of_le_mul₀ (Nat.cast_nonneg _) (sq_nonneg B) ?_)).trans_eq
    (Real.sqrt_sq hB)
  rw [mul_comm, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2

lemma coord_le (C : OpenComponent ω) (r : ℝ) (x : C) (hx : x ∈ componentEuclideanBall C 0 r)
    (i : Fin d) : |(x.val i : ℝ)| ≤ r := by
  rw [mem_componentEuclideanBall, dist_eq_norm] at hx
  refine le_trans (le_of_eq ?_) ((PiLp.norm_apply_le _ i).trans hx.le)
  simp [latticeEuclideanEmbedding]

lemma poly_le (C : OpenComponent ω) (P : MvPolynomial (Fin d) ℝ) (n : ℕ)
    (hP : ∀ e ∈ P.support, ∑ i, e i ≤ n) (r : ℝ) (hr : 1 ≤ r) (x : C)
    (hx : x ∈ componentEuclideanBall C 0 r) :
    |restrictContinuumPolynomial C P x| ≤ (∑ e ∈ P.support, |MvPolynomial.coeff e P|) * r ^ n := by
  unfold restrictContinuumPolynomial
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine le_trans ?_ (pow_le_pow_right₀ hr (hP e he))
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (coord_le C r x hx i) _

theorem lowerOrder (d : ℕ) : LowerOrder d := by
  intro ω C k hk w hw P hdeg htop happ
  refine ⟨hw.1, ?_⟩
  have low : ∀ e ∈ P.support, ∑ i, e i ≤ k - 1 := by
    intro e he
    have h1 : e.degree ≤ k := by
      rw [Finsupp.degree_apply]
      exact (MvPolynomial.le_totalDegree he).trans hdeg
    have h2 : e.degree ≠ k := by
      intro h
      have := congrArg (MvPolynomial.coeff e) htop
      rw [MvPolynomial.coeff_homogeneousComponent, if_pos h, MvPolynomial.coeff_zero] at this
      exact MvPolynomial.mem_support_iff.1 he this
    have h3 : ∑ i, e i = e.degree := (Finsupp.degree_eq_sum e).symm
    omega
  set M := ∑ e ∈ P.support, |MvPolynomial.coeff e P| with hM
  have M0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  change Tendsto (fun R : ℝ => (R ^ (k - 1 + 1))⁻¹ * componentBallL2 C 0 R w) atTop (𝓝 0)
  rw [Nat.sub_add_cancel (show 1 ≤ k from hk)]
  have bound : Tendsto (fun R : ℝ => componentBallL2 C 0 R (w - restrictContinuumPolynomial C P) / R ^ k
      + M * R⁻¹) atTop (𝓝 0) := by
    have := happ.add (tendsto_inv_atTop_zero.const_mul M)
    rwa [mul_zero, add_zero] at this
  refine squeeze_zero' ?_ ?_ bound
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact mul_nonneg (inv_nonneg.2 (pow_nonneg hR _)) (componentBallL2_nonneg _ _ _ _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have R0 : 0 < R := zero_lt_one.trans_le hR
    have tri : componentBallL2 C 0 R w ≤ componentBallL2 C 0 R (w - restrictContinuumPolynomial C P)
        + componentBallL2 C 0 R (restrictContinuumPolynomial C P) := by
      have := componentBallL2_add_le C 0 R (w - restrictContinuumPolynomial C P)
        (restrictContinuumPolynomial C P)
      rwa [sub_add_cancel] at this
    have poly : componentBallL2 C 0 R (restrictContinuumPolynomial C P) ≤ M * R ^ (k - 1) :=
      ball_le C R _ _ (mul_nonneg M0 (pow_nonneg R0.le _)) fun x hx => poly_le C P _ low R hR x hx
    refine (mul_le_mul_of_nonneg_left (tri.trans (add_le_add le_rfl poly))
      (inv_nonneg.2 (pow_nonneg R0.le _))).trans_eq ?_
    have e : R ^ k = R ^ (k - 1) * R := by rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ k from hk)]
    rw [e]
    field_simp

lemma eq_zero_of_order_zero [NeZero d] (C : OpenComponent ω) (hreg : RegularAtOrigin C)
    (w : C → ℝ) (hw : w ∈ harmonicGrowthSpace C 0)
    (hsmall : Tendsto (fun r : ℝ => componentBallL2 C 0 r w) atTop (𝓝 0)) : w = 0 := by
  obtain ⟨X, δ, κ, κ₀, K, hX, hδ, hκ, hκ₀, hK, hsamp, hr⟩ := hreg
  obtain ⟨p, hp⟩ := (hr 0).1 w hw
  have hpm := (mem_harmonicPolynomials 0 p.val).1 p.property
  set c := MvPolynomial.coeff 0 p.val with hc
  have hpc : p.val = MvPolynomial.C c :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hpm.1)
  have res : restrictContinuumPolynomial C p.val = fun _ => c := by
    funext x
    rw [hpc]
    simp [restrictContinuumPolynomial]
  have main : ∀ r, X ≤ r → componentBallL2 C 0 r (w - fun _ => c) ≤ K 0 * r ^ (-δ) * |c| := by
    intro r hXr
    have r0 : 0 < r := by linarith
    have hb : componentBallL2 C 0 r (w - restrictContinuumPolynomial C p.val)
        ≤ K 0 * r ^ (-δ) * continuumBallSeminorm 0 r (continuumPolynomial p.val) := hp r hXr
    have hn : continuumBallSeminorm 0 r (continuumPolynomial p.val) = |c| := by
      refine continuumBallSeminorm_const 0 r0 fun x => ?_
      rw [continuumPolynomial_apply, hpc, MvPolynomial.eval_C]
    rwa [res, hn] at hb
  have nonempty : ∀ r, X ≤ r → (componentEuclideanBall C 0 r).Nonempty := by
    intro r hXr
    have r0 : 0 < r := by linarith
    have : (0 : ℝ) < ((componentEuclideanBall C 0 r).card : ℝ) :=
      (mul_pos hκ₀ (pow_pos r0 d)).trans_le (hsamp.1 r hXr)
    exact Finset.card_pos.1 (Nat.cast_pos.1 this)
  have decay : Tendsto (fun r : ℝ => K 0 * r ^ (-δ) * |c|) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop hδ).const_mul (K 0)).mul_const |c|
    rwa [mul_zero, zero_mul] at this
  have hc0 : |c| ≤ 0 := by
    have lim := decay.add hsmall
    rw [add_zero] at lim
    refine ge_of_tendsto lim ?_
    filter_upwards [eventually_ge_atTop X] with r hXr
    have e : (fun _ : C => c) = (-1 : ℝ) • (w - fun _ => c) + w := by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have tri := componentBallL2_add_le C 0 r ((-1 : ℝ) • (w - fun _ => c)) w
    rw [← e, componentBallL2_smul, componentBallL2_const C 0 r c (nonempty r hXr)] at tri
    rw [abs_neg, abs_one, one_mul] at tri
    exact tri.trans (add_le_add (main r hXr) le_rfl)
  have c0 : c = 0 := abs_nonpos_iff.1 hc0
  funext x
  set r := max X (dist (latticeEuclideanEmbedding x.val) (latticeEuclideanEmbedding (0 : Vertex d)) + 1)
    with hrdef
  have hXr : X ≤ r := le_max_left _ _
  have hz : componentBallL2 C 0 r w = 0 := by
    refine le_antisymm ?_ (componentBallL2_nonneg _ _ _ _)
    have e : (w - fun _ => c) = w := by
      funext y
      simp [c0]
    have := main r hXr
    rwa [e, c0, abs_zero, mul_zero] at this
  refine (componentBallL2_eq_zero_iff C 0 r w).1 hz x ?_
  rw [mem_componentEuclideanBall]
  exact (lt_add_one _).trans_le (le_max_right _ _)

theorem orderZeroSmall (d : ℕ) [NeZero d] : OrderZeroSmall d :=
  fun _ _ hreg w hw hsmall => eq_zero_of_order_zero _ hreg w hw hsmall

theorem approxLinear (d : ℕ) : ApproxLinear d := by
  intro ω C k
  have nn : ∀ u : C → ℝ, ∀ᶠ r : ℝ in atTop, 0 ≤ componentBallL2 C 0 r u / r ^ k := by
    intro u
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact div_nonneg (componentBallL2_nonneg _ _ _ _) (pow_nonneg hr _)
  refine ⟨?_, fun w₁ P₁ w₂ P₂ h1 h2 => ?_, fun a w P h => ?_⟩
  · have e : (0 : C → ℝ) - restrictContinuumPolynomial C (0 : MvPolynomial (Fin d) ℝ)
        = fun _ => 0 := by
      funext x
      simp [restrictContinuumPolynomial]
    unfold Approx
    simp only [e, LatticeProb.Percolation.componentBallL2_zero, zero_div]
    exact tendsto_const_nhds
  · have e : (w₁ + w₂) - restrictContinuumPolynomial C (P₁ + P₂)
        = (w₁ - restrictContinuumPolynomial C P₁) + (w₂ - restrictContinuumPolynomial C P₂) := by
      funext x
      simp only [restrictContinuumPolynomial, map_add, Pi.add_apply, Pi.sub_apply]
      ring
    have lim := h1.add h2
    rw [add_zero] at lim
    refine squeeze_zero' (nn _) ?_ lim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    rw [e, ← add_div]
    exact div_le_div_of_nonneg_right (componentBallL2_add_le _ _ _ _ _) (pow_nonneg hr _)
  · have e : a • w - restrictContinuumPolynomial C (a • P)
        = a • (w - restrictContinuumPolynomial C P) := by
      funext x
      simp only [restrictContinuumPolynomial, MvPolynomial.smul_eval, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul]
      ring
    have lim := Tendsto.const_mul |a| h
    rw [mul_zero] at lim
    refine lim.congr fun r => ?_
    rw [e, componentBallL2_smul, mul_div_assoc]

theorem factor : Factor := by
  intro S W _ _ _ _ T F hle
  obtain ⟨L, hL⟩ := LinearMap.exists_extend
    ((LinearMap.ker T).liftQ F hle ∘ₗ T.quotKerEquivRange.symm.toLinearMap)
  refine ⟨L, fun s => ?_⟩
  have h := LinearMap.congr_fun hL ⟨T s, LinearMap.mem_range_self T s⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
    T.quotKerEquivRange_symm_apply_image s, Submodule.mkQ_apply, Submodule.liftQ_apply] at h
  exact h.symm

end RigidityDecay.TopAux

namespace RigidityDecay

open LatticeProb.Percolation Rigidity.Proofs.Regularity TopAux

theorem TopPart_of (d : ℕ) (h1 : LowerOrder d) (h2 : OrderZeroSmall d) (h3 : ApproxLinear d)
    (h4 : Factor) : TopPart d := by
  intro ω h hreg k f hf horth
  obtain ⟨zero, add, smul⟩ := h3 ω (uniqueInfiniteComponent h) k
  have fin : ∀ w : uniqueInfiniteComponent h → ℝ, (Function.support fun x => f x * w x).Finite :=
    fun w => hf.subset (Function.support_mul_subset_left _ _)
  let S : Submodule ℝ ((uniqueInfiniteComponent h → ℝ) × MvPolynomial (Fin d) ℝ) :=
    { carrier := {z | z.1 ∈ harmonicGrowthSpace (uniqueInfiniteComponent h) k ∧
        z.2.totalDegree ≤ k ∧ Approx (uniqueInfiniteComponent h) k z.1 z.2}
      zero_mem' := ⟨Submodule.zero_mem _, by simp, zero⟩
      add_mem' := fun {a b} ha hb =>
        ⟨Submodule.add_mem _ ha.1 hb.1,
          (MvPolynomial.totalDegree_add _ _).trans (max_le ha.2.1 hb.2.1),
          add _ _ _ _ ha.2.2 hb.2.2⟩
      smul_mem' := fun c z hz =>
        ⟨Submodule.smul_mem _ c hz.1, (MvPolynomial.totalDegree_smul_le _ _).trans hz.2.1,
          smul c _ _ hz.2.2⟩ }
  let F : S →ₗ[ℝ] ℝ :=
    { toFun := fun s => ∑ᶠ x, f x * s.1.1 x
      map_add' := fun a b => by
        rw [← finsum_add_distrib (fin _) (fin _)]
        exact finsum_congr fun x => by
          simp only [Submodule.coe_add, Prod.fst_add, Pi.add_apply, mul_add]
      map_smul' := fun c a => by
        rw [RingHom.id_apply, smul_finsum' c (fin _)]
        exact finsum_congr fun x => by
          simp only [Submodule.coe_smul, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
          ring }
  let T : S →ₗ[ℝ] MvPolynomial (Fin d) ℝ :=
    MvPolynomial.homogeneousComponent k ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ S.subtype
  have ker : LinearMap.ker T ≤ LinearMap.ker F := by
    rintro ⟨⟨w, P⟩, hw, hdeg, happ⟩ hs
    have htop : MvPolynomial.homogeneousComponent k P = 0 := hs
    change (∑ᶠ x, f x * w x) = 0
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have hP : P = 0 := by
        rw [MvPolynomial.homogeneousComponent_zero] at htop
        have hdeg' : P.totalDegree ≤ 0 := hdeg
        exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hdeg')).trans htop
      have hw0 : w = 0 := by
        refine h2 ω h hreg w hw ?_
        have e : w - restrictContinuumPolynomial (uniqueInfiniteComponent h) P = w := by
          funext x
          simp [hP, restrictContinuumPolynomial]
        simpa only [Approx, e, pow_zero, div_one] using happ
      simp [hw0]
    · exact horth (k - 1) (by omega) w (h1 ω _ k hk w hw P hdeg htop happ)
  obtain ⟨L, hL⟩ := h4 S _ T F ker
  refine ⟨L, fun w hw P hdeg happ => ?_⟩
  exact hL ⟨(w, P), hw, hdeg, happ⟩

/-- The pairing with a harmonic function of order `k` depends linearly on the top part. -/
theorem TopPart_holds (d : ℕ) (hd : 3 ≤ d) : TopPart d :=
  haveI : NeZero d := ⟨by omega⟩
  TopPart_of d (lowerOrder d) (orderZeroSmall d) (approxLinear d) factor

end RigidityDecay

#print axioms RigidityDecay.TopPart_holds
