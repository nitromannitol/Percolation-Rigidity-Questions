/-
The expansion of a potential at infinity, from its parts: `Expansion d` follows from
`TaylorKernel d`, `KernelApprox d`, `CoefficientBound d` and `TopPart d`. The four parts are
hypotheses here; they are not proved in this file. The symmetry of potentials is proved in
PotentialSymmetry.lean.
-/
import RapidDecay.PiecesRare
import RapidDecay.PotentialSymmetry

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology Classical

namespace RigidityDecay

open LatticeProb.Percolation Rigidity.Proofs.Regularity

variable {d : ℕ} {ω : Configuration d}

/-! ### Norms on balls about the origin -/

theorem enorm'_lt_of_mem_ball (C : OpenComponent ω) {r : ℝ} {y : C}
    (hy : y ∈ componentEuclideanBall C 0 r) : enorm' y < r := by
  have h0 : latticeEuclideanEmbedding (0 : Vertex d) = 0 := by
    ext i
    show (((0 : Vertex d) i : ℤ) : ℝ) = 0
    simp
  rw [mem_componentEuclideanBall, h0, dist_zero_right] at hy
  exact hy

theorem mem_ball_of_enorm'_lt (C : OpenComponent ω) {r : ℝ} {y : C} (hy : enorm' y < r) :
    y ∈ componentEuclideanBall C 0 r := by
  have h0 : latticeEuclideanEmbedding (0 : Vertex d) = 0 := by
    ext i
    show (((0 : Vertex d) i : ℤ) : ℝ) = 0
    simp
  rw [mem_componentEuclideanBall, h0, dist_zero_right]
  exact hy

theorem componentBallL2_sub_comm (C : OpenComponent ω) (r : ℝ) (a b : C → ℝ) :
    componentBallL2 C 0 r (a - b) = componentBallL2 C 0 r (b - a) := by
  unfold componentBallL2
  congr 2
  exact Finset.sum_congr rfl fun x _ => by simp only [Pi.sub_apply]; ring

theorem componentBallL2_triangle (C : OpenComponent ω) (r : ℝ) (a b c : C → ℝ) :
    componentBallL2 C 0 r (a - c) ≤
      componentBallL2 C 0 r (a - b) + componentBallL2 C 0 r (b - c) := by
  have h : a - c = (a - b) + (b - c) := by abel
  rw [h]
  exact LatticeProb.Percolation.componentBallL2_add_le C 0 r (a - b) (b - c)

/-- The value at a vertex of a ball is bounded by the normalized norm on the ball. -/
theorem abs_le_sqrt_card_mul_componentBallL2 (C : OpenComponent ω) (r : ℝ) (a : C → ℝ) {z : C}
    (hz : z ∈ componentEuclideanBall C 0 r) :
    |a z| ≤ Real.sqrt ((componentEuclideanBall C 0 r).card : ℝ) * componentBallL2 C 0 r a := by
  have hc : (0 : ℝ) < (componentEuclideanBall C 0 r).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨z, hz⟩
  unfold componentBallL2
  rw [← Real.sqrt_mul hc.le, mul_div_cancel₀ _ hc.ne']
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (f := fun x => (a x) ^ 2) (fun x _ => sq_nonneg _) hz

/-- A polynomial of degree at most `k` is `O(r^k)` on the ball of radius `r`. -/
theorem componentBallL2_polynomial_le (C : OpenComponent ω) (k : ℕ)
    (P : MvPolynomial (Fin d) ℝ) (hP : P.totalDegree ≤ k) {r : ℝ} (hr : 1 ≤ r) :
    componentBallL2 C 0 r (restrictContinuumPolynomial C P) ≤
      (∑ m ∈ P.support, |MvPolynomial.coeff m P|) * r ^ k := by
  have hr0 : (0 : ℝ) ≤ r := zero_le_one.trans hr
  have hS : 0 ≤ ∑ m ∈ P.support, |MvPolynomial.coeff m P| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine componentBallL2_le_of_abs_le C 0 r _ (mul_nonneg hS (pow_nonneg hr0 k)) ?_
  intro x hx
  have hx' := enorm'_lt_of_mem_ball C hx
  have hcoord : ∀ i, |(x.val i : ℝ)| ≤ r := by
    intro i
    have h1 : ‖(latticeEuclideanEmbedding x.val) i‖ ≤ ‖latticeEuclideanEmbedding x.val‖ :=
      PiLp.norm_apply_le _ i
    exact h1.trans hx'.le
  show |MvPolynomial.eval (fun i => (x.val i : ℝ)) P| ≤ _
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hdeg : ∑ i, m i ≤ k := by
    have h1 := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    exact h1.trans hP
  calc ∏ i, |(x.val i : ℝ) ^ m i| ≤ ∏ i, r ^ m i := by
        refine Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ?_
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) _
    _ = r ^ ∑ i, m i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ r ^ k := pow_le_pow_right₀ hr hdeg

/-! ### The top part of a polynomial -/

theorem homogeneousComponent_eq_sum_finsuppAntidiag (k : ℕ) (P : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.homogeneousComponent k P =
      ∑ m ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin d)) k,
        MvPolynomial.monomial m (MvPolynomial.coeff m P) := by
  ext n
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_finsuppAntidiag,
    Finset.subset_univ, and_true, Finsupp.degree_eq_sum]

theorem linearMap_homogeneousComponent (k : ℕ) (L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ)
    (P : MvPolynomial (Fin d) ℝ) :
    L (MvPolynomial.homogeneousComponent k P) =
      ∑ m ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin d)) k,
        MvPolynomial.coeff m P * L (MvPolynomial.monomial m 1) := by
  rw [homogeneousComponent_eq_sum_finsuppAntidiag, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h : MvPolynomial.monomial m (MvPolynomial.coeff m P) =
      MvPolynomial.coeff m P • MvPolynomial.monomial m (1 : ℝ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, smul_eq_mul]

/-! ### The expansion -/

set_option maxHeartbeats 800000 in
-- one long chain of estimates; the default limit is not enough
theorem expansion_of (d : ℕ) (hd : 3 ≤ d) :
    TaylorKernel d → KernelApprox d → CoefficientBound d → TopPart d → Expansion d := by
  intro hTaylor hKernel hCoeff hTop ω h hreg c₀ hgreen hpot k f u hf horth hu
  have hinf : (uniqueInfiniteComponent h).supp.Infinite := uniqueInfiniteComponent_infinite h
  choose g hg using hpot
  have hδfin : ∀ x : uniqueInfiniteComponent h,
      (Function.support (Pi.single x (1 : ℝ) : uniqueInfiniteComponent h → ℝ)).Finite :=
    fun x => (Set.finite_singleton x).subset Pi.support_single_subset
  -- by symmetry, `u x` is the pairing of the source with the potential of the unit mass at `x`
  have hrepr : ∀ x, u x = ∑ z ∈ hf.toFinset, f z * g x z := by
    intro x
    have h1 := potential_symm (uniqueInfiniteComponent h) hinf f (Pi.single x 1) u (g x) hf
      (hδfin x) hu (hg x)
    have h2 : (∑ᶠ z, (Pi.single x (1 : ℝ) : uniqueInfiniteComponent h → ℝ) z * u z) = u x := by
      rw [finsum_eq_single _ x]
      · simp
      · intro z hz
        simp [hz]
    have h3 : (∑ᶠ z, f z * g x z) = ∑ z ∈ hf.toFinset, f z * g x z := by
      refine finsum_eq_sum_of_support_subset _ fun z hz => ?_
      rw [Set.Finite.coe_toFinset]
      exact left_ne_zero_of_mul hz
    rw [← h2, ← h1, h3]
  obtain ⟨KT, hKT, T, hTa, hTb⟩ := hTaylor k
  obtain ⟨M₀, X, R₁, hX, hKA⟩ := hKernel ω h hreg c₀ hgreen k
  obtain ⟨MC₀, XC, hXC, hCB⟩ := hCoeff ω h hreg k
  obtain ⟨L, hL⟩ := hTop ω h hreg k f hf horth
  obtain ⟨Xr, δ, κ, κ₀, Kr, hXr, hδ, hκ, hκ₀, hKr, -, hpoly⟩ := hreg
  obtain ⟨happ, -, -⟩ := hpoly k
  -- positive constants
  obtain ⟨M, hM0, hMle⟩ : ∃ M : ℝ, 0 ≤ M ∧ M₀ ≤ M :=
    ⟨max M₀ 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨MC, hMC0, hMCle⟩ : ∃ MC : ℝ, 0 < MC ∧ MC₀ ≤ MC :=
    ⟨max MC₀ 1, one_pos.trans_le (le_max_right _ _), le_max_left _ _⟩
  obtain ⟨E, hE0, hEdef⟩ : ∃ E : ℝ, 0 < E ∧ E = Kr k := ⟨Kr k, hKr k, rfl⟩
  -- the leading polynomial
  set S : Finset (Fin d →₀ ℕ) := Finset.finsuppAntidiag (Finset.univ : Finset (Fin d)) k
    with hSdef
  have hSsum : ∀ m ∈ S, ∑ i, m i = k := fun m hm => (Finset.mem_finsuppAntidiag.mp hm).1
  have hQm : ∀ m : Fin d →₀ ℕ, ∃ Q : MvPolynomial (Fin d) ℝ, Q.IsHomogeneous k ∧
      (m ∈ S → ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → MvPolynomial.coeff m (T x) =
        MvPolynomial.eval (fun i => x i) Q / ‖x‖ ^ (d - 2 + 2 * k)) := by
    intro m
    by_cases hm : m ∈ S
    · obtain ⟨Q, hQ, hQ'⟩ := hTb m (hSsum m hm)
      exact ⟨Q, hQ, fun _ => hQ'⟩
    · exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, fun h' => absurd h' hm⟩
  choose Qm hQhom hQeval using hQm
  set Lm : (Fin d →₀ ℕ) → ℝ := fun m => L (MvPolynomial.monomial m 1) with hLm
  set Q : MvPolynomial (Fin d) ℝ := ∑ m ∈ S, MvPolynomial.C (c₀ * Lm m) * Qm m with hQdef
  refine ⟨Q, MvPolynomial.IsHomogeneous.sum _ _ _ fun m _ => (hQhom m).C_mul _, ?_⟩
  -- a fixed ball that contains the support of the source
  obtain ⟨r₀, hr₀X, hr₀⟩ : ∃ r₀ : ℝ, X ≤ r₀ ∧ ∀ z ∈ hf.toFinset, enorm' z < r₀ := by
    have hsum : 0 ≤ ∑ z ∈ hf.toFinset, enorm' z := Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine ⟨X + (∑ z ∈ hf.toFinset, enorm' z) + 1, by linarith, fun z hz => ?_⟩
    have h1 : enorm' z ≤ ∑ z ∈ hf.toFinset, enorm' z :=
      Finset.single_le_sum (f := fun z : uniqueInfiniteComponent h => enorm' z)
        (fun _ _ => norm_nonneg _) hz
    linarith
  have hr₀1 : (1 : ℝ) ≤ r₀ := hX.trans hr₀X
  obtain ⟨B, hB0, hBdef⟩ : ∃ B : ℝ, 0 ≤ B ∧ B = (∑ z ∈ hf.toFinset, |f z|) *
      (Real.sqrt ((componentEuclideanBall (uniqueInfiniteComponent h) 0 r₀).card : ℝ) *
        (M * r₀ ^ (k + 1))) := by
    refine ⟨_, ?_, rfl⟩
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hM0 (pow_nonneg (by linarith) _)))
  -- it is enough to bound the error far away
  suffices hmain : ∀ τ : ℝ, 0 < τ → ∃ R₀ : ℝ, ∀ x : uniqueInfiniteComponent h, R₀ ≤ enorm' x →
      |enorm' x ^ (d - 2 + k) *
        (u x - limitFunction Q k (latticeEuclideanEmbedding x.val))| ≤ τ by
    rw [Metric.tendsto_nhds]
    intro τ hτ
    obtain ⟨R₀, hR₀⟩ := hmain (τ / 2) (by positivity)
    rw [Filter.eventually_cofinite]
    refine (componentEuclideanBall (uniqueInfiniteComponent h) 0 R₀).finite_toSet.subset
      fun x hx => ?_
    refine mem_ball_of_enorm'_lt _ ?_
    by_contra hle
    refine hx ?_
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (hR₀ x (not_lt.mp hle)) (by linarith)
  intro τ hτ
  -- the sizes of the constants: first `η`, then `ε`, then `|x|` large
  obtain ⟨LS, hLS0, hLSdef⟩ : ∃ LS : ℝ, 0 ≤ LS ∧ LS = ∑ m ∈ S, |Lm m| :=
    ⟨_, Finset.sum_nonneg fun _ _ => abs_nonneg _, rfl⟩
  obtain ⟨τ', hτ'0, hτ'def⟩ : ∃ τ' : ℝ, 0 < τ' ∧ τ' = τ / (2 * (LS + 1)) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨A₁, hA₁0, hA₁def⟩ : ∃ A : ℝ, 0 < A ∧ A = M + |c₀| * KT + 1 :=
    ⟨_, by have := mul_nonneg (abs_nonneg c₀) hKT.le; linarith, rfl⟩
  obtain ⟨η, hη0, hη4, hηA⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ MC * (A₁ * η) ≤ τ' / 3 := by
    refine ⟨min (1 / 4) (τ' / (3 * (MC * A₁))), lt_min (by norm_num) (by positivity),
      min_le_left _ _, ?_⟩
    have h1 : min (1 / 4 : ℝ) (τ' / (3 * (MC * A₁))) * (3 * (MC * A₁)) ≤ τ' :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith [h1]
  have hη1 : η ≤ 1 := hη4.trans (by norm_num)
  have hηk : 0 < η ^ k := pow_pos hη0 k
  obtain ⟨ε, hε0, hε1, hεM⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ MC * ε ≤ τ' / 3 * η ^ k := by
    refine ⟨min 1 (τ' / 3 * η ^ k / MC), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    have h1 : min (1 : ℝ) (τ' / 3 * η ^ k / MC) * MC ≤ τ' / 3 * η ^ k :=
      (le_div_iff₀ hMC0).mp (min_le_right _ _)
    linarith
  obtain ⟨B₀, hB₀0, hB₀def⟩ : ∃ B₀ : ℝ, 0 < B₀ ∧ B₀ = M + 1 + |c₀| * 2 ^ (d - 2) := by
    refine ⟨_, ?_, rfl⟩
    have := mul_nonneg (abs_nonneg c₀) (pow_nonneg (zero_le_two (α := ℝ)) (d - 2))
    linarith
  obtain ⟨θ, hθ0, hθhalf, hθτ⟩ : ∃ θ : ℝ, 0 < θ ∧ MC * E * θ ≤ 1 / 2 ∧
      MC * (2 * MC * B₀ * E * θ) ≤ τ' / 3 * η ^ k := by
    refine ⟨min (1 / (2 * (MC * E))) (τ' / 3 * η ^ k / (MC * (2 * MC * B₀ * E))),
      lt_min (by positivity) (by positivity), ?_, ?_⟩
    · have h1 : min (1 / (2 * (MC * E))) (τ' / 3 * η ^ k / (MC * (2 * MC * B₀ * E))) *
          (2 * (MC * E)) ≤ 1 :=
        (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
      linarith [h1]
    · have h1 : min (1 / (2 * (MC * E))) (τ' / 3 * η ^ k / (MC * (2 * MC * B₀ * E))) *
          (MC * (2 * MC * B₀ * E)) ≤ τ' / 3 * η ^ k :=
        (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      linarith [h1]
  obtain ⟨R₂, hR₂⟩ := hgreen ε hε0
  obtain ⟨R₃, hR₃⟩ : ∃ R₃ : ℝ, ∀ r : ℝ, R₃ ≤ r → r ^ (-δ) ≤ θ := by
    have h1 : ∀ᶠ r : ℝ in atTop, r ^ (-δ) < θ :=
      (tendsto_rpow_neg_atTop hδ).eventually (gt_mem_nhds hθ0)
    obtain ⟨R₃, hR₃⟩ := eventually_atTop.mp h1
    exact ⟨R₃, fun r hr => (hR₃ r hr).le⟩
  obtain ⟨Y, hYX, hYXr, hYXC, hY1, hYR₃⟩ : ∃ Y : ℝ, X ≤ Y ∧ Xr ≤ Y ∧ XC ≤ Y ∧ 1 ≤ Y ∧
      R₃ ≤ Y :=
    ⟨max X (max Xr (max XC (max 1 R₃))), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _),
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)⟩
  refine ⟨max R₁ (max R₂ (max (4 * r₀) (max (Y / η) (2 * B / τ + 1)))), fun x hx => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨hxR₁, hxR₂, hxr₀, hxY, hxB⟩ := hx
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = enorm' x := ⟨_, rfl⟩
  rw [← hs] at hxR₁ hxR₂ hxr₀ hxY hxB ⊢
  have hs1 : (1 : ℝ) ≤ s := by
    have : 0 ≤ 2 * B / τ := by positivity
    linarith
  have hs0 : 0 < s := one_pos.trans_le hs1
  have hx0 : latticeEuclideanEmbedding x.val ≠ 0 := by
    intro h0
    have : enorm' x = 0 := by
      show ‖latticeEuclideanEmbedding x.val‖ = 0
      rw [h0, norm_zero]
    linarith
  have hnx : ‖latticeEuclideanEmbedding x.val‖ = s := hs.symm
  obtain ⟨a, ha0, hadef⟩ : ∃ a : ℝ, 0 < a ∧ a = (s ^ (d - 2))⁻¹ :=
    ⟨_, inv_pos.mpr (pow_pos hs0 _), rfl⟩
  -- the two approximations of the potential of the unit mass at `x`
  obtain ⟨w, hw, hwr⟩ := hKA x (hs ▸ hxR₁) (g x) (hg x)
  obtain ⟨p, hp⟩ := happ w hw
  have hpdeg : p.val.totalDegree ≤ k := ((mem_harmonicPolynomials k p.val).mp p.2).1
  -- the top part pairs with the source as `w` does
  have hpair : (∑ z ∈ hf.toFinset, f z * w z) =
      L (MvPolynomial.homogeneousComponent k p.val) := by
    have h1 : (∑ᶠ z, f z * w z) = ∑ z ∈ hf.toFinset, f z * w z := by
      refine finsum_eq_sum_of_support_subset _ fun z hz => ?_
      rw [Set.Finite.coe_toFinset]
      exact left_ne_zero_of_mul hz
    rw [← h1]
    refine hL w hw p.val hpdeg ?_
    obtain ⟨Sp, hSp0, hSpdef⟩ : ∃ Sp : ℝ, 0 ≤ Sp ∧
        Sp = ∑ m ∈ p.val.support, |MvPolynomial.coeff m p.val| :=
      ⟨_, Finset.sum_nonneg fun _ _ => abs_nonneg _, rfl⟩
    have hlim : Tendsto (fun r : ℝ => E * (MC * Sp) * r ^ (-δ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hδ).const_mul (E * (MC * Sp))
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      exact div_nonneg (componentBallL2_nonneg _ _ _ _) (pow_nonneg hr k)
    · filter_upwards [eventually_ge_atTop Y] with r hr
      have hr1 : 1 ≤ r := hY1.trans hr
      have hr0 : 0 < r := one_pos.trans_le hr1
      have h2 := hp r (hYXr.trans hr)
      have h3 := (hCB p.val hpdeg r (hYXC.trans hr)).2
      have h4 := componentBallL2_polynomial_le (uniqueInfiniteComponent h) k p.val hpdeg hr1
      rw [← hSpdef] at h4
      have h5 : continuumBallSeminorm 0 r (continuumPolynomial p.val) ≤ MC * (Sp * r ^ k) :=
        h3.trans ((mul_le_mul_of_nonneg_right hMCle (componentBallL2_nonneg _ _ _ _)).trans
          (mul_le_mul_of_nonneg_left h4 hMC0.le))
      rw [div_le_iff₀ (pow_pos hr0 k)]
      refine h2.trans ?_
      rw [← hEdef]
      have h6 : 0 ≤ E * r ^ (-δ) := mul_nonneg hE0.le (Real.rpow_nonneg hr0.le _)
      refine (mul_le_mul_of_nonneg_left h5 h6).trans (le_of_eq ?_)
      ring
  -- the radius `η |x|`
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = η * s := ⟨_, rfl⟩
  have hrY : Y ≤ r := by
    have := (div_le_iff₀ hη0).mp hxY
    rw [hrdef, mul_comm]
    exact this
  have hr0 : 0 < r := by linarith
  have hr4 : r ≤ s / 4 := by
    rw [hrdef]
    have := mul_le_mul_of_nonneg_right hη4 hs0.le
    linarith
  have hrs : r / s = η := by
    rw [hrdef]
    field_simp
  obtain ⟨N, hN⟩ : ∃ N : (uniqueInfiniteComponent h → ℝ) → ℝ,
      N = componentBallL2 (uniqueInfiniteComponent h) 0 r := ⟨_, rfl⟩
  have hNnonneg : ∀ v, 0 ≤ N v := fun v => by rw [hN]; exact componentBallL2_nonneg _ _ _ _
  have hNtri : ∀ v₁ v₂ v₃, N (v₁ - v₃) ≤ N (v₁ - v₂) + N (v₂ - v₃) := fun v₁ v₂ v₃ => by
    rw [hN]; exact componentBallL2_triangle _ _ _ _ _
  have hNbound : ∀ (v : uniqueInfiniteComponent h → ℝ) (b : ℝ), 0 ≤ b →
      (∀ y : uniqueInfiniteComponent h, enorm' y < r → |v y| ≤ b) → N v ≤ b := by
    intro v b hb hv
    rw [hN]
    exact componentBallL2_le_of_abs_le _ _ _ _ hb fun y hy =>
      hv y (enorm'_lt_of_mem_ball _ hy)
  obtain ⟨K, hK⟩ : ∃ K : uniqueInfiniteComponent h → ℝ, K = fun y =>
      (‖latticeEuclideanEmbedding x.val - latticeEuclideanEmbedding y.val‖ ^ (d - 2))⁻¹ :=
    ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : uniqueInfiniteComponent h → ℝ,
      t = restrictContinuumPolynomial (uniqueInfiniteComponent h)
        (T (latticeEuclideanEmbedding x.val)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : uniqueInfiniteComponent h → ℝ,
      q = restrictContinuumPolynomial (uniqueInfiniteComponent h) p.val := ⟨_, rfl⟩
  have h1 : N (g x - w) ≤ M * η ^ (k + 1) * a := by
    have h := hwr r (hYX.trans hrY) (hs ▸ hr4)
    rw [← hN, ← hs, hrs] at h
    refine h.trans ?_
    rw [div_eq_mul_inv, ← hadef]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hMle (pow_nonneg hη0.le _)) ha0.le
  have h2 : N (g x - c₀ • K) ≤ ε * a := by
    refine hNbound _ _ (mul_nonneg hε0.le ha0.le) fun y hy => ?_
    have h := hR₂ x y (hs ▸ hxR₂) (by rw [← hs]; linarith) (g x) (hg x)
    rw [← hs, ← hadef] at h
    simpa [hK] using h
  have h3 : N (c₀ • K - c₀ • t) ≤ |c₀| * KT * η ^ (k + 1) * a := by
    refine hNbound _ _ (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hKT.le)
      (pow_nonneg hη0.le _)) ha0.le) fun y hy => ?_
    have hy' : ‖latticeEuclideanEmbedding y.val‖ < r := hy
    have h := (hTa _ hx0).2 (latticeEuclideanEmbedding y.val) (by rw [hnx]; linarith)
    rw [hnx, ← hadef] at h
    have h' : |K y - t y| ≤ KT * η ^ (k + 1) * a := by
      rw [hK, ht]
      refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hKT.le) ha0.le)
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [← hrs]
      exact div_le_div_of_nonneg_right hy'.le hs0.le
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← mul_sub, abs_mul]
    refine (mul_le_mul_of_nonneg_left h' (abs_nonneg _)).trans (le_of_eq ?_)
    ring
  have h4 : N (c₀ • K) ≤ |c₀| * 2 ^ (d - 2) * a := by
    refine hNbound _ _ (mul_nonneg (mul_nonneg (abs_nonneg _) (by positivity)) ha0.le)
      fun y hy => ?_
    have hy' : ‖latticeEuclideanEmbedding y.val‖ < r := hy
    have hfar : s / 2 ≤ ‖latticeEuclideanEmbedding x.val - latticeEuclideanEmbedding y.val‖ := by
      have := norm_sub_norm_le (latticeEuclideanEmbedding x.val)
        (latticeEuclideanEmbedding y.val)
      rw [hnx] at this
      linarith
    have hKy : |K y| ≤ 2 ^ (d - 2) * a := by
      rw [hK]
      simp only []
      rw [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)), hadef]
      have h5 : (s / 2) ^ (d - 2) ≤
          ‖latticeEuclideanEmbedding x.val - latticeEuclideanEmbedding y.val‖ ^ (d - 2) :=
        pow_le_pow_left₀ (by positivity) hfar _
      refine (inv_anti₀ (pow_pos (by positivity) _) h5).trans (le_of_eq ?_)
      rw [div_pow, inv_div, div_eq_mul_inv]
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hKy (abs_nonneg _)
  have hηpow : η ^ (k + 1) ≤ 1 := pow_le_one₀ hη0.le hη1
  have h5 : N w ≤ B₀ * a := by
    have e1 := hNtri w (g x) 0
    have e2 := hNtri (g x) (c₀ • K) 0
    simp only [sub_zero] at e1 e2
    have e3 : N (w - g x) = N (g x - w) := by rw [hN]; exact componentBallL2_sub_comm _ _ _ _
    have e4 : M * η ^ (k + 1) * a ≤ M * a :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM0 hηpow) ha0.le
    have e5 : ε * a ≤ 1 * a := mul_le_mul_of_nonneg_right hε1 ha0.le
    rw [hB₀def]
    linarith [e1, e2, e3, e4, e5, h1, h2, h4]
  have hrθ : r ^ (-δ) ≤ θ := hR₃ r (hYR₃.trans hrY)
  have hrpow : 0 ≤ r ^ (-δ) := Real.rpow_nonneg hr0.le _
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = continuumBallSeminorm 0 r (continuumPolynomial p.val) :=
    ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; exact apply_nonneg _ _
  have h6 : N (w - q) ≤ E * r ^ (-δ) * A := by
    have h := hp r (hYXr.trans hrY)
    beta_reduce at h
    rw [← hN, ← hq, ← hA, ← hEdef] at h
    exact h
  have h7 : A ≤ 2 * MC * B₀ * a := by
    have e1 : A ≤ MC * N q := by
      have h := (hCB p.val hpdeg r (hYXC.trans hrY)).2
      rw [← hN, ← hq, ← hA] at h
      exact h.trans (mul_le_mul_of_nonneg_right hMCle (hNnonneg _))
    have e2 := hNtri q w 0
    simp only [sub_zero] at e2
    have e3 : N (q - w) = N (w - q) := by rw [hN]; exact componentBallL2_sub_comm _ _ _ _
    have e4 : N q ≤ E * r ^ (-δ) * A + B₀ * a := by linarith
    have e5 : MC * E * r ^ (-δ) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hrθ (mul_nonneg hMC0.le hE0.le)).trans hθhalf
    have e6 : MC * E * r ^ (-δ) * A ≤ 1 / 2 * A := mul_le_mul_of_nonneg_right e5 hA0
    have e7 := e1.trans (mul_le_mul_of_nonneg_left e4 hMC0.le)
    linarith [e6, e7]
  have h8 : N (q - w) ≤ 2 * MC * B₀ * E * θ * a := by
    have e3 : N (q - w) = N (w - q) := by rw [hN]; exact componentBallL2_sub_comm _ _ _ _
    have e1 : E * r ^ (-δ) * A ≤ E * θ * (2 * MC * B₀ * a) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hrθ hE0.le) h7 hA0 (mul_nonneg hE0.le hθ0.le)
    rw [e3]
    refine h6.trans (e1.trans (le_of_eq ?_))
    ring
  -- the difference of the two polynomials
  obtain ⟨D, hD⟩ : ∃ D : MvPolynomial (Fin d) ℝ,
      D = p.val - MvPolynomial.C c₀ * T (latticeEuclideanEmbedding x.val) := ⟨_, rfl⟩
  have hDdeg : D.totalDegree ≤ k := by
    rw [hD]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le hpdeg ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (hTa _ hx0).1
  have hDrestrict : restrictContinuumPolynomial (uniqueInfiniteComponent h) D = q - c₀ • t := by
    funext y
    simp [restrictContinuumPolynomial, hD, hq, ht]
  have h9 : N (q - c₀ • t) ≤
      (2 * MC * B₀ * E * θ + M * η ^ (k + 1) + ε + |c₀| * KT * η ^ (k + 1)) * a := by
    have e1 := hNtri q w (c₀ • t)
    have e2 := hNtri w (g x) (c₀ • t)
    have e3 := hNtri (g x) (c₀ • K) (c₀ • t)
    have e4 : N (w - g x) = N (g x - w) := by rw [hN]; exact componentBallL2_sub_comm _ _ _ _
    linarith [e1, e2, e3, e4, h8, h1, h2, h3]
  have hcoeff : ∀ m ∈ S, |MvPolynomial.coeff m D| * s ^ (d - 2 + k) ≤ τ' := by
    intro m hm
    have e1 := (hCB D hDdeg r (hYXC.trans hrY)).1 m
    rw [← hN, hDrestrict, hSsum m hm] at e1
    have e2 : |MvPolynomial.coeff m D| * r ^ k ≤
        MC * ((2 * MC * B₀ * E * θ + M * η ^ (k + 1) + ε + |c₀| * KT * η ^ (k + 1)) * a) :=
      e1.trans ((mul_le_mul_of_nonneg_right hMCle (hNnonneg _)).trans
        (mul_le_mul_of_nonneg_left h9 hMC0.le))
    have e3 : MC * (2 * MC * B₀ * E * θ + M * η ^ (k + 1) + ε + |c₀| * KT * η ^ (k + 1)) ≤
        τ' * η ^ k := by
      have e4 : MC * ((M + |c₀| * KT) * η) * η ^ k ≤ τ' / 3 * η ^ k := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hηA) hηk.le
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hη0.le) hMC0.le
        rw [hA₁def]
        linarith
      have e5 : MC * ((M + |c₀| * KT) * η) * η ^ k =
          MC * (M * η ^ (k + 1) + |c₀| * KT * η ^ (k + 1)) := by
        rw [pow_succ]
        ring
      linarith [e4, e5, hθτ, hεM]
    have e6 : |MvPolynomial.coeff m D| * s ^ k * η ^ k ≤ τ' * a * η ^ k := by
      have e7 : |MvPolynomial.coeff m D| * s ^ k * η ^ k = |MvPolynomial.coeff m D| * r ^ k := by
        rw [hrdef, mul_pow]
        ring
      have e8 := mul_le_mul_of_nonneg_right e3 ha0.le
      rw [e7]
      refine e2.trans ?_
      linarith [e8]
    have e9 : |MvPolynomial.coeff m D| * s ^ k ≤ τ' * a := le_of_mul_le_mul_right e6 hηk
    have e10 : a * s ^ (d - 2) = 1 := by
      rw [hadef]
      exact inv_mul_cancel₀ (pow_pos hs0 _).ne'
    calc |MvPolynomial.coeff m D| * s ^ (d - 2 + k)
        = (|MvPolynomial.coeff m D| * s ^ k) * s ^ (d - 2) := by rw [pow_add]; ring
      _ ≤ (τ' * a) * s ^ (d - 2) :=
          mul_le_mul_of_nonneg_right e9 (pow_nonneg hs0.le _)
      _ = τ' := by rw [mul_assoc, e10, mul_one]
  -- the error at the support of the source
  have hsupp : |∑ z ∈ hf.toFinset, f z * (g x z - w z)| * s ^ (d - 2 + k) ≤ B / s := by
    have e1 := hwr r₀ hr₀X (by rw [← hs]; linarith)
    rw [← hs] at e1
    have e2 : componentBallL2 (uniqueInfiniteComponent h) 0 r₀ (g x - w) ≤
        M * r₀ ^ (k + 1) / s ^ (d - 1 + k) := by
      refine e1.trans ?_
      have e3 : s ^ (d - 1 + k) = s ^ (k + 1) * s ^ (d - 2) := by
        rw [← pow_add]
        congr 1
        omega
      rw [e3, div_pow, ← mul_div_assoc, div_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hMle (pow_nonneg (by linarith) _)) (by positivity)
    have e4 : |∑ z ∈ hf.toFinset, f z * (g x z - w z)| ≤
        (∑ z ∈ hf.toFinset, |f z|) *
          (Real.sqrt ((componentEuclideanBall (uniqueInfiniteComponent h) 0 r₀).card : ℝ) *
            (M * r₀ ^ (k + 1) / s ^ (d - 1 + k))) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have e5 := abs_le_sqrt_card_mul_componentBallL2 (uniqueInfiniteComponent h) r₀ (g x - w)
        (mem_ball_of_enorm'_lt _ (hr₀ z hz))
      exact e5.trans (mul_le_mul_of_nonneg_left e2 (Real.sqrt_nonneg _))
    have e6 : s ^ (d - 1 + k) = s ^ (d - 2 + k) * s := by
      rw [← pow_succ]
      congr 1
      omega
    refine (mul_le_mul_of_nonneg_right e4 (pow_nonneg hs0.le _)).trans (le_of_eq ?_)
    rw [hBdef, e6]
    have e7 : s ^ (d - 2 + k) ≠ 0 := (pow_pos hs0 _).ne'
    have e8 : s ≠ 0 := hs0.ne'
    field_simp
  -- assembling
  have hlimit : limitFunction Q k (latticeEuclideanEmbedding x.val) =
      ∑ m ∈ S, c₀ * MvPolynomial.coeff m (T (latticeEuclideanEmbedding x.val)) * Lm m := by
    unfold limitFunction
    rw [hQdef, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hQeval m hm _ hx0, map_mul, MvPolynomial.eval_C]
    ring
  have hsplit : u x - limitFunction Q k (latticeEuclideanEmbedding x.val) =
      (∑ z ∈ hf.toFinset, f z * (g x z - w z)) + ∑ m ∈ S, MvPolynomial.coeff m D * Lm m := by
    have e1 : u x = (∑ z ∈ hf.toFinset, f z * (g x z - w z)) +
        ∑ z ∈ hf.toFinset, f z * w z := by
      rw [hrepr x, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    have e2 : (∑ m ∈ S, MvPolynomial.coeff m D * Lm m) =
        L (MvPolynomial.homogeneousComponent k p.val) -
          limitFunction Q k (latticeEuclideanEmbedding x.val) := by
      rw [linearMap_homogeneousComponent, hlimit, ← hSdef, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hD, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul]
      simp only [hLm]
      ring
    rw [e1, hpair, e2]
    ring
  have htop : |∑ m ∈ S, MvPolynomial.coeff m D * Lm m| * s ^ (d - 2 + k) ≤ τ' * LS := by
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
      (pow_nonneg hs0.le _)).trans ?_
    rw [hLSdef, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [abs_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hcoeff m hm) (abs_nonneg _)
  have hBs : B / s ≤ τ / 2 := by
    have e1 : 2 * B / τ ≤ s := by linarith
    have e2 := (div_le_iff₀ hτ).mp e1
    rw [div_le_iff₀ hs0]
    linarith [e2]
  have hτLS : τ' * LS ≤ τ / 2 := by
    have e1 : τ' * (2 * (LS + 1)) = τ := by
      rw [hτ'def]
      field_simp
    linarith [e1, hτ'0]
  rw [abs_mul, abs_of_nonneg (pow_nonneg hs0.le _), hsplit, mul_comm]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hs0.le _)).trans ?_
  rw [add_mul]
  linarith

end RigidityDecay

#print axioms RigidityDecay.expansion_of
