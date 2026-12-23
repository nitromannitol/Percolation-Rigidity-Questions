/-
`ZeroGradientRare`, `OrthogonalOfDecay`, `DecayOfOrthogonal` and `PlaneEdgesDense` follow from
the pieces of PiecesRare.lean. Besides the pieces, only elementary facts are proved here: the
number of points in a ball, homogeneity of polynomials, and that the growth orders are nested.
-/
import RapidDecay.PiecesRare
import RapidDecay.Root

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology Classical

namespace RigidityDecay

open LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d} {p : unitInterval}

/-! ### Balls -/

theorem mem_ball_zero_iff (C : OpenComponent ω) (r : ℝ) (x : C) :
    x ∈ componentEuclideanBall C 0 r ↔ enorm' x < r := by
  rw [mem_componentEuclideanBall, embedding_zero, dist_zero_right]
  rfl

theorem ncard_enorm_lt_le (C : OpenComponent ω) {r : ℝ} (hr : 0 ≤ r) :
    ({x : C | enorm' x < r}.ncard : ℝ) ≤ (2 * r + 1) ^ d := by
  set n : ℤ := ⌊r⌋ with hn
  have hn0 : 0 ≤ n := Int.floor_nonneg.mpr hr
  have hmaps : ∀ x ∈ {x : C | enorm' x < r},
      x.val ∈ (Fintype.piFinset fun _ : Fin d => Finset.Icc (-n) n : Set (Vertex d)) := by
    intro x hx
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    have h1 : ‖latticeEuclideanEmbedding x.val i‖ ≤ enorm' x := PiLp.norm_apply_le _ i
    have h2 : |((x.val i : ℤ) : ℝ)| ≤ r := h1.trans (le_of_lt hx)
    rw [abs_le] at h2
    rw [Finset.mem_Icc]
    refine ⟨?_, Int.le_floor.mpr h2.2⟩
    have h3 : -x.val i ≤ n := Int.le_floor.mpr (by push_cast; linarith [h2.1])
    omega
  have h4 := Set.ncard_le_ncard_of_injOn (fun x : C => x.val) hmaps
    Subtype.val_injective.injOn (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Fintype.card_piFinset] at h4
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h4
  have h5 : (((n + 1 - -n).toNat : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by
    have h6 : (((n + 1 - -n).toNat : ℕ) : ℤ) = 2 * n + 1 := by omega
    exact_mod_cast h6
  calc ({x : C | enorm' x < r}.ncard : ℝ)
      ≤ (((n + 1 - -n).toNat : ℕ) : ℝ) ^ d := by exact_mod_cast h4
    _ = (2 * (n : ℝ) + 1) ^ d := by rw [h5]
    _ ≤ (2 * r + 1) ^ d := by
        have h7 : (n : ℝ) ≤ r := Int.floor_le r
        have h8 : (0 : ℝ) ≤ n := by exact_mod_cast hn0
        gcongr

theorem ncard_edges_lt_le (C : OpenComponent ω) {r : ℝ} (hr : 0 ≤ r) :
    ({e : C × C | e ∈ orientedEdges C ∧ enorm' e.1 < r}.ncard : ℝ) ≤ d * (2 * r + 1) ^ d := by
  set T : Set (C × Vertex d) :=
    {x : C | enorm' x < r} ×ˢ Set.range (fun i : Fin d => (Pi.single i 1 : Vertex d)) with hT
  have hTfin : T.Finite := (finite_enorm_lt C r).prod (Set.finite_range _)
  have h1 : {e : C × C | e ∈ orientedEdges C ∧ enorm' e.1 < r}.ncard ≤ T.ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun e : C × C => (e.1, e.2.val - e.1.val)) ?_ ?_ hTfin
    · rintro e ⟨⟨_, i, hi⟩, he⟩
      exact ⟨he, i, by simp [hi]⟩
    · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      exact Prod.ext rfl (Subtype.ext (sub_left_injective h2))
  have h2 : T.ncard ≤ {x : C | enorm' x < r}.ncard * d := by
    rw [hT, Set.ncard_prod]
    refine Nat.mul_le_mul le_rfl ?_
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
  have h3 : ({e : C × C | e ∈ orientedEdges C ∧ enorm' e.1 < r}.ncard : ℝ) ≤
      ({x : C | enorm' x < r}.ncard : ℝ) * d := by exact_mod_cast h1.trans h2
  calc ({e : C × C | e ∈ orientedEdges C ∧ enorm' e.1 < r}.ncard : ℝ)
      ≤ ({x : C | enorm' x < r}.ncard : ℝ) * d := h3
    _ ≤ (2 * r + 1) ^ d * d := by
        exact mul_le_mul_of_nonneg_right (ncard_enorm_lt_le C hr) (Nat.cast_nonneg d)
    _ = d * (2 * r + 1) ^ d := by ring

/-! ### Homogeneous polynomials and the leading term -/

theorem eval_mul_of_isHomogeneous {Q : MvPolynomial (Fin d) ℝ} {k : ℕ} (hQ : Q.IsHomogeneous k)
    (r : ℝ) (y : Fin d → ℝ) :
    MvPolynomial.eval (fun i => r * y i) Q = r ^ k * MvPolynomial.eval y Q := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 : ∑ i, m i = k := by
    have h := hQ (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype] at h
    · simpa using h
    · simp
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

theorem abs_eval_le_of_isHomogeneous {Q : MvPolynomial (Fin d) ℝ} {k : ℕ}
    (hQ : Q.IsHomogeneous k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : EuclideanSpace ℝ (Fin d),
      |MvPolynomial.eval (fun i => y i) Q| ≤ B * ‖y‖ ^ k := by
  refine ⟨∑ m ∈ Q.support, |MvPolynomial.coeff m Q|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun y => ?_⟩
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  have h1 : ∑ i, m i = k := by
    have h := hQ (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype] at h
    · simpa using h
    · simp
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← h1, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le y i) _

/-- `limitField Q k i` is homogeneous of degree `-(d-1+k)`. -/
theorem limitField_smul (hd : 3 ≤ d) {Q : MvPolynomial (Fin d) ℝ} {k : ℕ}
    (hQ : Q.IsHomogeneous k) (i : Fin d) {r : ℝ} (hr : 0 < r) (y : EuclideanSpace ℝ (Fin d)) :
    r ^ (d - 1 + k) * limitField Q k i (r • y) = limitField Q k i y := by
  have hcoe : (fun j => (r • y) j) = fun j => r * y j := by
    funext j
    simp
  have hpd : r * MvPolynomial.eval (fun j => r * y j) (MvPolynomial.pderiv i Q) =
      r ^ k * MvPolynomial.eval (fun j => y j) (MvPolynomial.pderiv i Q) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have h0 : MvPolynomial.pderiv i Q = 0 := by
        have h1 := (MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin d)).mpr hQ
        rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h1
        rw [h1, MvPolynomial.pderiv_C]
      simp [h0]
    · rw [eval_mul_of_isHomogeneous hQ.pderiv r, ← mul_assoc, ← pow_succ',
        Nat.sub_add_cancel hk]
  have hnorm : ‖r • y‖ = r * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
  have hri : (r • y) i = r * y i := by simp
  have hnum : ‖r • y‖ ^ 2 * MvPolynomial.eval (fun j => (r • y) j) (MvPolynomial.pderiv i Q) -
        ((d - 2 + 2 * k : ℕ) : ℝ) * (r • y) i * MvPolynomial.eval (fun j => (r • y) j) Q =
      r ^ (k + 1) * (‖y‖ ^ 2 * MvPolynomial.eval (fun j => y j) (MvPolynomial.pderiv i Q) -
        ((d - 2 + 2 * k : ℕ) : ℝ) * y i * MvPolynomial.eval (fun j => y j) Q) := by
    rw [hcoe, hnorm, hri, eval_mul_of_isHomogeneous hQ r]
    linear_combination (r * ‖y‖ ^ 2) * hpd
  unfold limitField
  rw [hnum, hnorm, mul_pow]
  have hexp : r ^ (d - 1 + k) * r ^ (k + 1) = r ^ (d + 2 * k) := by
    rw [← pow_add]
    congr 1
    omega
  have hrne : r ^ (d + 2 * k) ≠ 0 := pow_ne_zero _ hr.ne'
  rw [mul_div_assoc', ← mul_assoc, hexp, mul_div_mul_left _ _ hrne]

/-! ### Growth orders and point sources -/

theorem harmonicGrowthSpace_mono (C : OpenComponent ω) {j k : ℕ} (hjk : j ≤ k) {q : C → ℝ}
    (hq : q ∈ harmonicGrowthSpace C j) : q ∈ harmonicGrowthSpace C k := by
  obtain ⟨hharm, hgrow⟩ := hq
  refine ⟨hharm, ?_⟩
  have hnn : ∀ (m : ℕ) (R : ℝ), 0 ≤ R → 0 ≤ (R ^ (m + 1))⁻¹ * componentBallL2 C 0 R q :=
    fun m R hR => mul_nonneg (inv_nonneg.mpr (pow_nonneg hR _)) (componentBallL2_nonneg C 0 R q)
  refine squeeze_zero' ?_ ?_ hgrow
  · exact eventually_atTop.mpr ⟨0, fun R hR => hnn k R hR⟩
  · refine eventually_atTop.mpr ⟨1, fun R hR => ?_⟩
    have h1 : (R ^ (k + 1))⁻¹ ≤ (R ^ (j + 1))⁻¹ :=
      inv_anti₀ (pow_pos (one_pos.trans_le hR) _) (pow_le_pow_right₀ hR (by omega))
    exact mul_le_mul_of_nonneg_right h1 (componentBallL2_nonneg C 0 R q)

theorem point_potentials [NeZero d] {h : HasUniqueInfiniteOpenComponent ω}
    (hpot : ∀ f : uniqueInfiniteComponent h → ℝ, (Function.support f).Finite →
      ∃ u, IsPotential (uniqueInfiniteComponent h) f u)
    (x : uniqueInfiniteComponent h) :
    ∃ g, IsPotential (uniqueInfiniteComponent h) (Pi.single x (1 : ℝ)) g :=
  hpot _ ((Set.finite_singleton x).subset Pi.support_single_subset)

/-! ### Decay and orthogonality -/

theorem orthogonalOfDecay_of [NeZero d] (hd : 3 ≤ d) (hR : RegularAll d p)
    (hS : OrthogonalOfSmall d) : OrthogonalOfDecay d p := by
  filter_upwards [hR] with ω hreg h f u hf hu hdec q hq
  refine hS ω h (hreg h) 1 f u hf hu ?_ q hq
  have hexp : d - 2 + 1 = d - 1 := by omega
  rw [hexp, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R₀, hR₀⟩ := hdec (ε / 2) (by positivity)
  refine eventually_cofinite.mpr ((finite_enorm_lt _ (max R₀ 1)).subset fun x hx => ?_)
  by_contra hnot
  have hx1 : max R₀ 1 ≤ enorm' x := not_lt.mp hnot
  have h0 : 0 < enorm' x := one_pos.trans_le ((le_max_right _ _).trans hx1)
  have h1 := hR₀ (2 * enorm' x) (by linarith [le_max_left R₀ 1]) x (by linarith) (by linarith)
  have h2 : enorm' x ^ (d - 1) * |u x| ≤ (2 * enorm' x) ^ (d - 1) * |u x| :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0.le (by linarith) _) (abs_nonneg _)
  apply hx
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (pow_nonneg h0.le _)]
  linarith

theorem decayOfOrthogonal_of [NeZero d] (hd : 3 ≤ d) (hG : GreenAtInfinity d p)
    (hR : RegularAll d p) (hE : Expansion d) (hP : PotentialExists d p) :
    DecayOfOrthogonal d p := by
  obtain ⟨c₀, _, hG⟩ := hG
  filter_upwards [hG, hR, hP] with ω hG hreg hpot h k f u hf horth hu
  set n : ℕ := d - 1 + k with hn
  obtain ⟨Q, hQ, hlim⟩ := hE ω h (hreg h) c₀ (hG h) (point_potentials (hpot h)) (k + 1) f u hf
    (fun j hj q hq => horth q (harmonicGrowthSpace_mono _ (Nat.lt_succ_iff.mp hj) hq)) hu
  have hexp : d - 2 + (k + 1) = n := by omega
  rw [hexp] at hlim
  obtain ⟨B, hB0, hB⟩ := abs_eval_le_of_isHomogeneous hQ
  have hev := (Metric.tendsto_nhds.mp hlim) 1 one_pos
  rw [eventually_cofinite] at hev
  set F : Set (uniqueInfiniteComponent h) := _ ∪ {x | enorm' x < 1} with hF
  have hFfin : F.Finite := hev.union (finite_enorm_lt _ 1)
  have hsum0 : 0 ≤ ∑ x ∈ hFfin.toFinset, (1 + enorm' x) ^ n * |u x| :=
    Finset.sum_nonneg fun x _ =>
      mul_nonneg (pow_nonneg (by linarith [enorm'_nonneg x]) _) (abs_nonneg _)
  refine ⟨2 ^ n * (B + 1) + ∑ x ∈ hFfin.toFinset, (1 + enorm' x) ^ n * |u x|, fun x => ?_⟩
  by_cases hx : x ∈ F
  · have h1 : (1 + enorm' x) ^ n * |u x| ≤
        ∑ y ∈ hFfin.toFinset, (1 + enorm' y) ^ n * |u y| :=
      Finset.single_le_sum (f := fun y => (1 + enorm' y) ^ n * |u y|)
        (fun y _ => mul_nonneg (pow_nonneg (by linarith [enorm'_nonneg y]) _) (abs_nonneg _))
        (hFfin.mem_toFinset.mpr hx)
    have h2 : (0 : ℝ) ≤ 2 ^ n * (B + 1) := by positivity
    linarith
  · have hx1 : 1 ≤ enorm' x := not_lt.mp fun hlt => hx (Or.inr hlt)
    have h0 : 0 < enorm' x := one_pos.trans_le hx1
    have h3 : dist (enorm' x ^ n *
        (u x - limitFunction Q (k + 1) (latticeEuclideanEmbedding x.val))) 0 < 1 := by
      by_contra hcon
      exact hx (Or.inl hcon)
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (pow_nonneg h0.le _)] at h3
    have h4 : enorm' x ^ n * |limitFunction Q (k + 1) (latticeEuclideanEmbedding x.val)| ≤ B := by
      have h5 := hB (latticeEuclideanEmbedding x.val)
      have h6 : ‖latticeEuclideanEmbedding x.val‖ = enorm' x := rfl
      have h7 : d - 2 + 2 * (k + 1) = n + (k + 1) := by omega
      unfold limitFunction
      rw [abs_div, abs_of_nonneg (pow_nonneg (norm_nonneg _) _), h6, h7, mul_div_assoc',
        div_le_iff₀ (pow_pos h0 _), pow_add (enorm' x) n (k + 1)]
      rw [h6] at h5
      calc enorm' x ^ n *
            |MvPolynomial.eval (fun i => latticeEuclideanEmbedding x.val i) Q|
          ≤ enorm' x ^ n * (B * enorm' x ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left h5 (pow_nonneg h0.le _)
        _ = B * (enorm' x ^ n * enorm' x ^ (k + 1)) := by ring
    have h8 : enorm' x ^ n * |u x| ≤ B + 1 := by
      have h9 := abs_sub_abs_le_abs_sub (u x)
        (limitFunction Q (k + 1) (latticeEuclideanEmbedding x.val))
      have h10 := mul_le_mul_of_nonneg_left h9 (pow_nonneg h0.le n)
      rw [mul_sub] at h10
      linarith
    have h11 : (1 + enorm' x) ^ n ≤ 2 ^ n * enorm' x ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    calc (1 + enorm' x) ^ n * |u x| ≤ 2 ^ n * enorm' x ^ n * |u x| :=
          mul_le_mul_of_nonneg_right h11 (abs_nonneg _)
      _ = 2 ^ n * (enorm' x ^ n * |u x|) := by ring
      _ ≤ 2 ^ n * (B + 1) := mul_le_mul_of_nonneg_left h8 (by positivity)
      _ ≤ _ := le_add_of_nonneg_right hsum0

/-! ### Zero gradient -/

/-- A potential with infinite support has a nonzero leading term. -/
theorem exists_leading_term [NeZero d] {h : HasUniqueInfiniteOpenComponent ω}
    (hE : Expansion d) (hS : OrthogonalOfSmall d) (hPU : PotentialUnique d)
    (hreg : RegularAtOrigin (uniqueInfiniteComponent h)) {c₀ : ℝ}
    (hG : GreenAsymptoticAt (uniqueInfiniteComponent h) c₀)
    (hpot : ∀ f : uniqueInfiniteComponent h → ℝ, (Function.support f).Finite →
      ∃ u, IsPotential (uniqueInfiniteComponent h) f u)
    (hnull : ∀ D : Finset (Vertex d), D.Nonempty → ω ∉ momentEvent D)
    {f u : uniqueInfiniteComponent h → ℝ} (hf : (Function.support f).Finite)
    (hu : IsPotential (uniqueInfiniteComponent h) f u) (hinf : ¬ (Function.support u).Finite) :
    ∃ (k : ℕ) (Q : MvPolynomial (Fin d) ℝ), Q.IsHomogeneous k ∧ Q ≠ 0 ∧
      Tendsto (fun x : uniqueInfiniteComponent h => enorm' x ^ (d - 2 + k) *
        (u x - limitFunction Q k (latticeEuclideanEmbedding x.val))) cofinite (𝓝 0) := by
  have hex : ∃ k, ∃ q ∈ harmonicGrowthSpace (uniqueInfiniteComponent h) k,
      (∑ᶠ x, f x * q x) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hfne : f ≠ 0 := by
      intro hf0
      have h0 : IsPotential (uniqueInfiniteComponent h) f (fun _ => 0) := by
        refine ⟨fun x => ?_, tendsto_const_nhds⟩
        simp [componentLaplacian, hf0]
      apply hinf
      rw [hPU ω h f u _ hu h0]
      simp
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hfne
    let f' : Vertex d → ℝ := fun x =>
      if hx : x ∈ (uniqueInfiniteComponent h).supp then f ⟨x, hx⟩ else 0
    have hagree : ∀ x : uniqueInfiniteComponent h, f' x.val = f x := by
      intro x
      exact dif_pos x.2
    let D : Finset (Vertex d) := hf.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩
    have hmem : ∀ x : uniqueInfiniteComponent h, f x ≠ 0 → x.val ∈ D := by
      intro x hx
      exact Finset.mem_map.mpr ⟨x, hf.mem_toFinset.mpr hx, rfl⟩
    refine hnull D ⟨x₀.val, hmem x₀ hx₀⟩ ⟨h, ?_, f', ?_, ?_, u, ?_, hinf⟩
    · intro z hz
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hz
      exact x.2
    · intro x hx
      by_cases hxC : x ∈ (uniqueInfiniteComponent h).supp
      · refine (hagree ⟨x, hxC⟩).trans ?_
        by_contra hne
        exact hx (hmem ⟨x, hxC⟩ hne)
      · exact dif_neg hxC
    · intro q hq
      simp only [hagree]
      exact hcon _ q hq
    · simp only [hagree]
      exact hu
  obtain ⟨q, hq, hne⟩ := Nat.find_spec hex
  have hlow : ∀ j < Nat.find hex,
      ∀ q ∈ harmonicGrowthSpace (uniqueInfiniteComponent h) j, (∑ᶠ x, f x * q x) = 0 := by
    intro j hj q hq
    by_contra hne
    exact Nat.find_min hex hj ⟨q, hq, hne⟩
  obtain ⟨Q, hQ, hlim⟩ := hE ω h hreg c₀ hG (point_potentials hpot) _ f u hf hlow hu
  refine ⟨_, Q, hQ, ?_, hlim⟩
  intro hQ0
  refine hne (hS ω h hreg _ f u hf hu ?_ q hq)
  refine hlim.congr fun x => ?_
  simp [hQ0, limitFunction]

/-- The count of edges with zero gradient, for one configuration. -/
theorem rare_of_leading_term [NeZero d] (hd : 3 ≤ d) (hGA : GradientApprox d)
    (hJ : JointDensity d) (hN : NullDirection d) {h : HasUniqueInfiniteOpenComponent ω}
    {Φ : Fin d → uniqueInfiniteComponent h → ℝ}
    (hΦ : IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ)
    {f u : uniqueInfiniteComponent h → ℝ} (hf : (Function.support f).Finite)
    (hu : IsSolution (uniqueInfiniteComponent h) f u)
    {k : ℕ} {Q : MvPolynomial (Fin d) ℝ} (hQ : Q.IsHomogeneous k) (hQ0 : Q ≠ 0)
    (hlim : Tendsto (fun x : uniqueInfiniteComponent h => enorm' x ^ (d - 2 + k) *
      (u x - limitFunction Q k (latticeEuclideanEmbedding x.val))) cofinite (𝓝 0))
    {μ : Fin d → Measure (Fin d → ℝ)} (hμfin : ∀ i, IsFiniteMeasure (μ i))
    (hμ0 : ∀ i, μ i {0} = 0) (hcell : HasCellDensity (uniqueInfiniteComponent h) Φ μ) :
    ¬ PositiveUpperDensity (uniqueInfiniteComponent h)
      {e | e ∈ orientedEdges (uniqueInfiniteComponent h) ∧
        (∃ i, Φ i e.1 ≠ Φ i e.2) ∧ u e.1 = u e.2} := by
  rintro ⟨c, hc, hcount⟩
  have hd1 : 1 ≤ d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
  set ρ : ℝ := min (1 / 2) (c / (4 * d * 3 ^ d)) with hρdef
  have hρ0 : 0 < ρ := lt_min (by norm_num) (div_pos hc (by positivity))
  have hρ1 : ρ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hρd : (d : ℝ) * 3 ^ d * ρ ^ d ≤ c / 4 := by
    have h1 : ρ ^ d ≤ ρ := pow_le_of_le_one hρ0.le hρ1.le (NeZero.ne d)
    have h2 : ρ ≤ c / (4 * d * 3 ^ d) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 : (d : ℝ) * 3 ^ d * ρ ^ d ≤ d * 3 ^ d * ρ :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  obtain ⟨hcont, hnull⟩ := hN k Q hQ hQ0
  obtain ⟨ε, hε, R₁, h1⟩ := hJ ω (uniqueInfiniteComponent h) Φ μ hμfin hμ0 hcell
    (limitField Q k) hcont hnull ρ hρ0 hρ1 (c / 4) (by positivity)
  obtain ⟨R₂, h2⟩ := hGA ω h Φ hΦ f u hf hu k Q hQ hlim ρ hρ0 hρ1 (c * ε ^ 2 / 4)
    (by positivity)
  obtain ⟨R, hR, hcR⟩ := hcount (max R₁ (max R₂ (1 / ρ)))
  have hR1 : R₁ ≤ R := (le_max_left _ _).trans hR
  have hR2 : R₂ ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hR3 : 1 / ρ ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hR0 : 0 < R := (div_pos one_pos hρ0).trans_le hR3
  have hρR : 1 ≤ ρ * R := by
    rw [div_le_iff₀ hρ0] at hR3
    linarith
  generalize uniqueInfiniteComponent h = C at *
  set inner : Set (C × C) := {e | e ∈ orientedEdges C ∧ enorm' e.1 < ρ * R} with hinner
  set small : Set (C × C) := {e | e ∈ annulusEdges C ρ R ∧ coordJump Φ e ≠ 0 ∧
    |∑ j, limitField Q k j (R⁻¹ • latticeEuclideanEmbedding e.1.val) * coordJump Φ e j| ≤ ε}
    with hsmall
  set large : Set (C × C) := {e | e ∈ annulusEdges C ρ R ∧ u e.1 = u e.2 ∧
    ε < |∑ j, limitField Q k j (R⁻¹ • latticeEuclideanEmbedding e.1.val) * coordJump Φ e j|}
    with hlarge
  have hann : (annulusEdges C ρ R).Finite :=
    (finite_edges_ball C R).subset fun e he => ⟨he.1, (mem_ball_zero_iff C R e.1).mpr he.2.2⟩
  have hinnerfin : inner.Finite :=
    (finite_edges_ball C (ρ * R)).subset fun e he =>
      ⟨he.1, (mem_ball_zero_iff C _ e.1).mpr he.2⟩
  have hsmallfin : small.Finite := hann.subset fun e he => he.1
  have hlargefin : large.Finite := hann.subset fun e he => he.1
  have hcover : edgeCount C {e | e ∈ orientedEdges C ∧ (∃ i, Φ i e.1 ≠ Φ i e.2) ∧
      u e.1 = u e.2} R ≤ inner.ncard + small.ncard + large.ncard := by
    unfold edgeCount
    have hsub : {e | e ∈ {e | e ∈ orientedEdges C ∧ (∃ i, Φ i e.1 ≠ Φ i e.2) ∧ u e.1 = u e.2} ∧
        e.1 ∈ componentEuclideanBall C 0 R} ⊆ inner ∪ small ∪ large := by
      rintro e ⟨⟨hor, ⟨i, hi⟩, huu⟩, hball⟩
      rw [mem_ball_zero_iff] at hball
      by_cases hin : enorm' e.1 < ρ * R
      · exact Or.inl (Or.inl ⟨hor, hin⟩)
      have ha : e ∈ annulusEdges C ρ R := ⟨hor, not_lt.mp hin, hball⟩
      by_cases hs : |∑ j, limitField Q k j (R⁻¹ • latticeEuclideanEmbedding e.1.val) *
          coordJump Φ e j| ≤ ε
      · refine Or.inl (Or.inr ⟨ha, fun h0 => hi ?_, hs⟩)
        exact sub_eq_zero.mp (congrFun h0 i)
      · exact Or.inr ⟨ha, huu, not_le.mp hs⟩
    refine (Set.ncard_le_ncard hsub ((hinnerfin.union hsmallfin).union hlargefin)).trans ?_
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
  have hinnerle : (inner.ncard : ℝ) ≤ c / 4 * R ^ d := by
    refine (ncard_edges_lt_le C (by linarith : 0 ≤ ρ * R)).trans ?_
    have h3 : (2 * (ρ * R) + 1) ^ d ≤ (3 * ρ * R) ^ d :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    calc (d : ℝ) * (2 * (ρ * R) + 1) ^ d ≤ d * (3 * ρ * R) ^ d :=
          mul_le_mul_of_nonneg_left h3 hdR.le
      _ = (d * 3 ^ d * ρ ^ d) * R ^ d := by rw [mul_pow, mul_pow]; ring
      _ ≤ c / 4 * R ^ d := mul_le_mul_of_nonneg_right hρd (by positivity)
  have hsmallle : (small.ncard : ℝ) ≤ c / 4 * R ^ d := h1 R hR1
  have hlargele : (large.ncard : ℝ) ≤ c / 4 * R ^ d := by
    set n : ℕ := d - 1 + k with hn
    set t : C × C → ℝ := fun e => (u e.1 - u e.2 -
      ∑ i, limitField Q k i (latticeEuclideanEmbedding e.1.val) * coordJump Φ e i) ^ 2 with ht
    have h3 : R ^ (2 * n) * (∑ᶠ e ∈ annulusEdges C ρ R, t e) ≤ c * ε ^ 2 / 4 * R ^ d := h2 R hR2
    rw [finsum_mem_eq_finite_toFinset_sum _ hann] at h3
    have h4 : ∀ e ∈ large, ε ^ 2 ≤ R ^ (2 * n) * t e := by
      rintro e ⟨_, huu, hbig⟩
      have h5 : ∑ j, limitField Q k j (R⁻¹ • latticeEuclideanEmbedding e.1.val) * coordJump Φ e j
          = R ^ n * ∑ j, limitField Q k j (latticeEuclideanEmbedding e.1.val) *
              coordJump Φ e j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h6 := limitField_smul hd hQ j (inv_pos.mpr hR0)
          (latticeEuclideanEmbedding e.1.val)
        rw [← hn, inv_pow] at h6
        rw [← h6, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR0.ne'), one_mul]
      have h7 := sq_le_sq' (by linarith [abs_nonneg (∑ j, limitField Q k j
        (R⁻¹ • latticeEuclideanEmbedding e.1.val) * coordJump Φ e j)]) hbig.le
      rw [sq_abs, h5, mul_pow, ← pow_mul, mul_comm n 2] at h7
      have h8 : t e = (∑ i, limitField Q k i (latticeEuclideanEmbedding e.1.val) *
          coordJump Φ e i) ^ 2 := by
        simp only [ht, huu, sub_self, zero_sub, neg_sq]
      rw [h8]
      exact h7
    have h9 : (large.ncard : ℝ) * ε ^ 2 ≤
        R ^ (2 * n) * ∑ e ∈ hann.toFinset, t e := by
      rw [Finset.mul_sum, Set.ncard_eq_toFinset_card large hlargefin, ← nsmul_eq_mul,
        ← Finset.sum_const]
      refine (Finset.sum_le_sum fun e he => h4 e (hlargefin.mem_toFinset.mp he)).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e _ _ => ?_
      · exact hann.mem_toFinset.mpr (hlargefin.mem_toFinset.mp he).1
      · exact mul_nonneg (pow_nonneg hR0.le _) (sq_nonneg _)
    have h10 : (large.ncard : ℝ) * ε ^ 2 ≤ (c / 4 * R ^ d) * ε ^ 2 := by
      refine (h9.trans h3).trans_eq ?_
      ring
    exact le_of_mul_le_mul_right h10 (by positivity)
  have htotal : (edgeCount C {e | e ∈ orientedEdges C ∧ (∃ i, Φ i e.1 ≠ Φ i e.2) ∧
      u e.1 = u e.2} R : ℝ) ≤ inner.ncard + small.ncard + large.ncard := by
    exact_mod_cast hcover
  have hpos : 0 < c * R ^ d := mul_pos hc (pow_pos hR0 _)
  linarith

theorem zeroGradientRare_of [NeZero d] (hd : 3 ≤ d) (hG : GreenAtInfinity d p)
    (hR : RegularAll d p) (hE : Expansion d) (hGA : GradientApprox d) (hC : CellDensity d p)
    (hJ : JointDensity d) (hN : NullDirection d) (hS : OrthogonalOfSmall d)
    (hPE : PotentialExists d p) (hPU : PotentialUnique d) (hM : OrthogonalNull d p) :
    ZeroGradientRare d p := by
  obtain ⟨c₀, _, hG⟩ := hG
  obtain ⟨μ, hμfin, hμ0, hcell, _⟩ := hC
  have hall : ∀ᵐ ω ∂latticeBondLaw d p, ∀ D : Finset (Vertex d), D.Nonempty →
      ω ∉ momentEvent D := by
    refine ae_all_iff.mpr fun D => ?_
    by_cases hD : D.Nonempty
    · filter_upwards [hM D hD] with ω hω _ using hω
    · exact ae_of_all _ fun ω h => absurd h hD
  filter_upwards [hG, hR, hPE, hcell, hall] with ω hG hreg hpot hcell hall h Φ hΦ f u hf hu hinf
  obtain ⟨k, Q, hQ, hQ0, hlim⟩ :=
    exists_leading_term hE hS hPU (hreg h) (hG h) (hpot h) hall hf hu hinf
  exact rare_of_leading_term hd hGA hJ hN hΦ hf hu.1 hQ hQ0 hlim hμfin hμ0 (hcell h Φ hΦ)

/-! ### Edges on which a corrected plane is not constant -/

/-- A function without jumps on the oriented edges is constant on the component. -/
theorem const_of_edges (C : OpenComponent ω) (L : C → ℝ)
    (hL : ∀ e ∈ orientedEdges C, L e.1 = L e.2) (x y : C) : L x = L y := by
  have step : ∀ a b : C, (componentGraph C).Adj a b → L a = L b := by
    intro a b hab
    have hab' : (openGraph ω).Adj a.val b.val := hab
    obtain ⟨hnn, _⟩ := id hab'
    obtain ⟨i, h | h⟩ := hnn
    · exact hL (a, b) ⟨hab', i, h⟩
    · exact (hL (b, a) ⟨hab'.symm, i, h⟩).symm
  obtain ⟨w⟩ := (C.connected_toSimpleGraph).preconnected x y
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (step _ _ hadj).trans ih

theorem exists_cell_pos (μ : Measure (Fin d → ℝ)) {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hμ : μ U ≠ 0) :
    ∃ a b : Fin d → ℚ, (Set.univ.pi fun j => Set.Ico (a j : ℝ) (b j : ℝ)) ⊆ U ∧
      μ (Set.univ.pi fun j => Set.Ico (a j : ℝ) (b j : ℝ)) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hμ
  let box : (Fin d → ℚ) × (Fin d → ℚ) → Set (Fin d → ℝ) :=
    fun ab => Set.univ.pi fun j => Set.Ico (ab.1 j : ℝ) (ab.2 j : ℝ)
  have hcover : U ⊆ ⋃ ab ∈ {ab | box ab ⊆ U}, box ab := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
    choose a ha using fun j => exists_rat_btwn (show x j - ε < x j by linarith)
    choose b hb using fun j => exists_rat_btwn (show x j < x j + ε by linarith)
    have hsub : box (a, b) ⊆ U := by
      intro y hy
      apply hball
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro j
      have hj := hy j (Set.mem_univ j)
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith [hj.1, (ha j).1]
      · linarith [hj.2, (hb j).2]
    refine Set.mem_biUnion hsub ?_
    intro j _
    exact ⟨(ha j).2.le, (hb j).1⟩
  refine measure_mono_null hcover ((measure_biUnion_null_iff (Set.to_countable _)).mpr ?_)
  intro ab hab
  exact hcon ab.1 ab.2 hab

theorem planeEdgesDense_of [NeZero d] (hU : UniqueCluster d p) (hP : PlaneInput d p)
    (hC : CellDensity d p) : PlaneEdgesDense d p := by
  obtain ⟨μ, hμfin, _, hcell, hnull⟩ := hC
  have hopen : ∀ q : Fin d → ℝ, IsOpen {v : Fin d → ℝ | (∑ j, q j * v j) ≠ 0} := by
    intro q
    refine isOpen_ne_fun ?_ continuous_const
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  -- the limit measures are not concentrated on a hyperplane
  have key : ∀ q : Fin d → ℝ, q ≠ 0 → ∃ i, μ i {v | (∑ j, q j * v j) ≠ 0} ≠ 0 := by
    intro q hq
    by_contra hcon
    push Not at hcon
    have hz := ae_all_iff.mpr fun i => hnull i _ (hopen q).measurableSet (hcon i)
    obtain ⟨ω, h, hPl, hn⟩ := (hU.and (hP.and hz)).exists
    obtain ⟨o⟩ := exists_vertex h
    choose Φ hΦ using fun i : Fin d => exists_plane _ (hPl h) o (Pi.single i 1)
    set L := ∑ i, q i • Φ i with hLdef
    have hL : IsCorrectedPlane (uniqueInfiniteComponent h) q L :=
      plane_combination _ hΦ q
    have hjump : ∀ e ∈ orientedEdges (uniqueInfiniteComponent h), L e.1 = L e.2 := by
      intro e he
      obtain ⟨_, i, hi⟩ := id he
      have h1 : (∑ j, q j * coordJump Φ e j) = 0 := by
        by_contra hne
        have h2 := hn i h Φ hΦ e he hi hne
        exact hne (by simp [h2])
      have h3 : L e.1 - L e.2 = ∑ j, q j * coordJump Φ e j := by
        simp only [hLdef, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordJump, mul_sub,
          Finset.sum_sub_distrib]
      linarith
    have hconst : L - (fun _ => L o) = 0 := by
      funext x
      simp [const_of_edges _ L hjump x o]
    have h4 := isCorrectedPlane_sub _ hL (isCorrectedPlane_const (uniqueInfiniteComponent h) (L o))
    rw [hconst, sub_zero] at h4
    have h5 : IsCorrectedPlane (uniqueInfiniteComponent h) 0 0 :=
      isCorrectedPlane_const (uniqueInfiniteComponent h) 0
    obtain ⟨q₀, _, huniq⟩ := (hPl h).2 0 (Submodule.zero_mem _)
    exact hq ((huniq q h4).trans (huniq 0 h5).symm)
  filter_upwards [hP, hcell] with ω hPl hc h q hq l hl
  obtain ⟨i, hi⟩ := key q hq
  obtain ⟨a', b', hsub, hpos⟩ := exists_cell_pos (μ i) (hopen q) hi
  set S : Set (Fin d → ℝ) := Set.univ.pi fun j => Set.Ico (a' j : ℝ) (b' j : ℝ) with hS
  obtain ⟨o⟩ := exists_vertex h
  have hPh := hPl h
  have hch := hc h
  generalize uniqueInfiniteComponent h = C at o hPh hch l hl ⊢
  choose Φ hΦ using fun i : Fin d => exists_plane C hPh o (Pi.single i 1)
  set L := ∑ i, q i • Φ i with hLdef
  have hL : IsCorrectedPlane C q L := plane_combination _ hΦ q
  have hlL := plane_unique C hPh hl hL o
  set a : Fin d → ℚ := fun _ => -(1 / ((d : ℚ) + 1)) with ha
  set b : Fin d → ℚ := fun _ => 1 / ((d : ℚ) + 1) with hb
  have hab : a ≤ b := by
    intro j
    have h1 : (0 : ℚ) ≤ 1 / ((d : ℚ) + 1) := by positivity
    simp only [ha, hb]
    linarith
  set lim : ℝ := (∏ j, ((b j : ℝ) - (a j : ℝ))) * (μ i S).toReal with hlimdef
  have hlim0 : 0 < lim := by
    have := hμfin i
    refine mul_pos (Finset.prod_pos fun j _ => ?_)
      (ENNReal.toReal_pos hpos (measure_ne_top _ _))
    have h1 : (0 : ℝ) < 1 / ((d : ℝ) + 1) := by positivity
    simp only [ha, hb]
    push_cast
    linarith
  have htend := hch Φ hΦ i a b hab S (Set.mem_insert_of_mem _ ⟨a', b', rfl⟩)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend.eventually_const_lt (half_lt_self hlim0))
  refine ⟨lim / 2 / 2 ^ d, by positivity, (N₀ : ℝ) + 2, fun R hR => ?_⟩
  have hR2 : (2 : ℝ) ≤ R := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) N₀]) hR
  set N : ℕ := ⌊R⌋₊ with hN
  have hNR : (N : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hNR' : R < (N : ℝ) + 1 := Nat.lt_floor_add_one R
  have hNhalf : R / 2 ≤ (N : ℝ) := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hNN₀ : N₀ ≤ N := Nat.le_floor (by linarith)
  have hcount := hN₀ N hNN₀
  rw [lt_div_iff₀ (pow_pos hN0 _)] at hcount
  have hle : (cellEdges C Φ i a b S N).ncard ≤
      edgeCount C {e | e ∈ orientedEdges C ∧ l e.1 ≠ l e.2} R := by
    unfold edgeCount
    refine Set.ncard_le_ncard ?_ ((finite_edges_ball C R).subset fun e he => ⟨he.1.1, he.2⟩)
    rintro e ⟨hor, _, hbox, hjS, _⟩
    refine ⟨⟨hor, ?_⟩, ?_⟩
    · have h1 : (∑ j, q j * coordJump Φ e j) ≠ 0 := hsub hjS
      have h3 : L e.1 - L e.2 = ∑ j, q j * coordJump Φ e j := by
        simp only [hLdef, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordJump, mul_sub,
          Finset.sum_sub_distrib]
      intro hcontra
      apply h1
      have h4 := hlL e.1
      have h5 := hlL e.2
      linarith
    · rw [mem_ball_zero_iff]
      refine lt_of_lt_of_le ?_ hNR
      have hcoord : ∀ j, ‖latticeEuclideanEmbedding e.1.val j‖ ≤ (N : ℝ) / ((d : ℝ) + 1) := by
        intro j
        have h1 := hbox j
        simp only [ha, hb] at h1
        push_cast at h1
        have h2 : (N : ℝ) * (1 / ((d : ℝ) + 1)) = N / ((d : ℝ) + 1) := by ring
        change |((e.1.val j : ℤ) : ℝ)| ≤ _
        rw [abs_le]
        constructor
        · linarith [h1.1]
        · linarith [h1.2]
      have hsq : enorm' e.1 ^ 2 < (N : ℝ) ^ 2 := by
        unfold enorm'
        rw [EuclideanSpace.norm_sq_eq]
        refine (Finset.sum_le_sum fun j _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hcoord j) 2).trans_lt ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
          mul_div_assoc', div_lt_iff₀ (by positivity)]
        have h1 : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) d]
        nlinarith [mul_lt_mul_of_pos_right h1 (pow_pos hN0 2)]
      exact lt_of_pow_lt_pow_left₀ 2 hN0.le hsq
  have h6 : lim / 2 / 2 ^ d * R ^ d ≤ lim / 2 * (N : ℝ) ^ d := by
    have h7 : (R / 2) ^ d ≤ (N : ℝ) ^ d := pow_le_pow_left₀ (by linarith) hNhalf _
    rw [div_pow] at h7
    calc lim / 2 / 2 ^ d * R ^ d = lim / 2 * (R ^ d / 2 ^ d) := by ring
      _ ≤ lim / 2 * (N : ℝ) ^ d := mul_le_mul_of_nonneg_left h7 (by positivity)
  have h8 : ((cellEdges C Φ i a b S N).ncard : ℝ) ≤
      (edgeCount C {e | e ∈ orientedEdges C ∧ l e.1 ≠ l e.2} R : ℝ) := by exact_mod_cast hle
  linarith

/-! ### The four statements -/

theorem rare_of_pieces [NeZero d] (hd : 3 ≤ d) (H : RarePieces d p) :
    ZeroGradientRare d p ∧ OrthogonalOfDecay d p ∧ DecayOfOrthogonal d p ∧
      PlaneEdgesDense d p :=
  ⟨zeroGradientRare_of hd H.green H.regular H.expansion H.gradient H.cellDensity H.jointDensity
      H.nullDirection H.small H.potential H.potentialUnique H.moments,
    orthogonalOfDecay_of hd H.regular H.small,
    decayOfOrthogonal_of hd H.green H.regular H.expansion H.potential,
    planeEdgesDense_of H.unique H.planes H.cellDensity⟩

end RigidityDecay

#print axioms RigidityDecay.rare_of_pieces
