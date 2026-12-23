import RigidityAllD.StatementsA

/-!
# Duality

The functional `w Δv ↦ ∑ f v` on the range of `v ↦ w Δv` is bounded by the assumed estimate. A
Hahn-Banach extension and the Riesz representation give `g ∈ ℓ²` with `⟨g, w Δv⟩ = ∑ f v`, and
`u = w g` solves `Δu = f` because `Δ` is symmetric.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Topology Classical InnerProductSpace

namespace RigidityAllD

/-- An estimate for finitely supported functions solves the equation `Δu = f` with a bound on
`u`. -/
theorem duality : Duality := by
  intro V G _ w ρ hw hρ C hC hest f hf
  -- `Δv` has finite support
  have hΔfin : ∀ v : V → ℝ, (Function.support v).Finite →
      (Function.support (graphLap G v)).Finite := by
    intro v hv
    refine (hv.union (hv.biUnion fun y _ => (G.neighborFinset y).finite_toSet)).subset
      fun x hx => ?_
    by_contra hcon
    rw [Set.mem_union, not_or, Set.mem_iUnion₂] at hcon
    obtain ⟨h1, h2⟩ := hcon
    refine hx (Finset.sum_eq_zero fun y hy => ?_)
    have hx0 : v x = 0 := by simpa using h1
    have hy0 : v y = 0 := by
      by_contra hy0
      refine h2 ⟨y, hy0, ?_⟩
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
      exact ((G.mem_neighborFinset x y).1 hy).symm
    rw [hx0, hy0, sub_zero]
  have hlin : ∀ v v' : V → ℝ, graphLap G (v + v') = graphLap G v + graphLap G v' := by
    intro v v'; funext x
    simp only [graphLap, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hsmul : ∀ (r : ℝ) (v : V → ℝ), graphLap G (r • v) = r • graphLap G v := by
    intro r v; funext x
    simp only [graphLap, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hmem : ∀ v : V →₀ ℝ, Memℓp (fun x => w x * graphLap G v x) 2 := by
    intro v
    refine memℓp_gen (summable_of_hasFiniteSupport ?_)
    refine (hΔfin v v.hasFiniteSupport).subset fun x hx => ?_
    contrapose! hx
    have h0 : graphLap G v x = 0 := by simpa using hx
    simp [h0]
  let T : (V →₀ ℝ) →ₗ[ℝ] lp (fun _ : V => ℝ) 2 :=
    { toFun := fun v => ⟨fun x => w x * graphLap G v x, hmem v⟩
      map_add' := fun v v' => by
        refine Subtype.ext (funext fun x => ?_)
        change w x * graphLap G ⇑(v + v') x = w x * graphLap G ⇑v x + w x * graphLap G ⇑v' x
        rw [Finsupp.coe_add, hlin, Pi.add_apply, mul_add]
      map_smul' := fun r v => by
        refine Subtype.ext (funext fun x => ?_)
        change w x * graphLap G ⇑(r • v) x = r * (w x * graphLap G ⇑v x)
        rw [Finsupp.coe_smul, hsmul, Pi.smul_apply, smul_eq_mul]
        ring }
  let φ : (V →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ f
  have hφ : ∀ v : V →₀ ℝ, φ v = ∑ x ∈ v.support, v x * f x := by
    intro v
    simp only [φ, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
  have hnorm : ∀ g : lp (fun _ : V => ℝ) 2, ‖g‖ = Real.sqrt (∑' x, (g x) ^ 2) := by
    intro g
    rw [lp.norm_eq_tsum_rpow (by norm_num), Real.sqrt_eq_rpow]
    congr 1
    refine tsum_congr fun x => ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  set M : ℝ := C * Real.sqrt (∑' x, (ρ x * f x / w x) ^ 2) with hM
  have hM0 : 0 ≤ M := mul_nonneg hC (Real.sqrt_nonneg _)
  -- the bound of the functional
  have hbound : ∀ v : V →₀ ℝ, |φ v| ≤ M * ‖T v‖ := by
    intro v
    set F : V → ℝ := fun x => ρ x * f x / w x with hF
    set H : V → ℝ := fun x => w x * v x / ρ x with hH
    have hFsum : Summable (fun x => F x ^ 2) := by
      refine summable_of_hasFiniteSupport (hf.subset fun x hx => ?_)
      contrapose! hx
      have h0 : f x = 0 := by simpa using hx
      simp [hF, h0]
    have hHsum : Summable (fun x => H x ^ 2) := by
      refine summable_of_hasFiniteSupport (v.hasFiniteSupport.subset fun x hx => ?_)
      contrapose! hx
      have h0 : v x = 0 := by simpa using hx
      simp [hH, h0]
    have hprod : ∀ x, v x * f x = F x * H x := by
      intro x
      simp only [hF, hH]
      have h1 := (hw x).ne'
      have h2 := (hρ x).ne'
      field_simp
    have hCS : ∀ (a b : V → ℝ), Summable (fun x => a x ^ 2) → Summable (fun x => b x ^ 2) →
        ∑ x ∈ v.support, a x * b x ≤
          Real.sqrt (∑' x, a x ^ 2) * Real.sqrt (∑' x, b x ^ 2) := by
      intro a b ha hb
      refine (Real.sum_mul_le_sqrt_mul_sqrt _ a b).trans ?_
      exact mul_le_mul
        (Real.sqrt_le_sqrt (ha.sum_le_tsum _ fun _ _ => sq_nonneg _))
        (Real.sqrt_le_sqrt (hb.sum_le_tsum _ fun _ _ => sq_nonneg _))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h1 : |φ v| ≤ Real.sqrt (∑' x, F x ^ 2) * Real.sqrt (∑' x, H x ^ 2) := by
      rw [hφ, abs_le]
      constructor
      · have h2 := hCS (fun x => -F x) H (by simpa only [neg_sq] using hFsum) hHsum
        simp only [neg_mul, Finset.sum_neg_distrib, neg_sq] at h2
        rw [Finset.sum_congr rfl (fun x _ => hprod x)]
        linarith
      · rw [Finset.sum_congr rfl (fun x _ => hprod x)]
        exact hCS F H hFsum hHsum
    have h3 : Real.sqrt (∑' x, H x ^ 2) ≤ C * ‖T v‖ := by
      rw [hnorm]
      exact hest v v.hasFiniteSupport
    refine h1.trans ((mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)).trans (le_of_eq ?_))
    rw [hM]
    simp only [hF]
    ring
  -- the functional on the range, extended to `ℓ²`
  obtain ⟨σ, hσ⟩ := T.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict T)
  have hTσ : ∀ y : LinearMap.range T, T (σ y) = (y : lp (fun _ : V => ℝ) 2) := by
    intro y
    have h1 := LinearMap.congr_fun hσ y
    exact congrArg Subtype.val h1
  let ψ₀ : LinearMap.range T →ₗ[ℝ] ℝ := φ ∘ₗ σ
  have hψ₀ : ∀ y : LinearMap.range T, ‖ψ₀ y‖ ≤ M * ‖y‖ := by
    intro y
    have h1 := hbound (σ y)
    rw [hTσ] at h1
    exact h1
  let ψ : StrongDual ℝ (LinearMap.range T) := ψ₀.mkContinuous M hψ₀
  obtain ⟨Ψ, hΨ, hΨn⟩ := exists_extension_norm_eq (LinearMap.range T) ψ
  set g : lp (fun _ : V => ℝ) 2 :=
    (InnerProductSpace.toDual ℝ (lp (fun _ : V => ℝ) 2)).symm Ψ with hg
  have hgnorm : ‖g‖ ≤ M := by
    rw [hg, LinearIsometryEquiv.norm_map, hΨn]
    exact ψ₀.mkContinuous_norm_le hM0 hψ₀
  have hpair : ∀ v : V →₀ ℝ, ⟪g, T v⟫_ℝ = φ v := by
    intro v
    rw [hg, InnerProductSpace.toDual_symm_apply]
    have h1 : Ψ (T v) = ψ₀ ⟨T v, LinearMap.mem_range_self T v⟩ :=
      hΨ ⟨T v, LinearMap.mem_range_self T v⟩
    rw [h1]
    have h2 := hbound (σ ⟨T v, LinearMap.mem_range_self T v⟩ - v)
    rw [map_sub T, hTσ, sub_self, norm_zero, mul_zero] at h2
    have h3 := abs_nonpos_iff.1 h2
    rw [map_sub φ, sub_eq_zero] at h3
    exact h3
  set u : V → ℝ := fun x => w x * g x with hu
  have hug : ∀ x, u x / w x = g x := by
    intro x
    simp only [hu]
    rw [mul_div_cancel_left₀ _ (hw x).ne']
  refine ⟨u, fun x => ?_, ?_, ?_⟩
  · -- test with the indicator of `x`
    have h1 := hpair (Finsupp.single x 1)
    have h2 : φ (Finsupp.single x 1) = f x := by
      simp only [φ, Finsupp.linearCombination_single, one_smul]
    rw [h2, lp.inner_eq_tsum] at h1
    set δ : V → ℝ := ⇑(Finsupp.single x (1 : ℝ)) with hδ
    have hδx : δ x = 1 := by simp [hδ]
    have hδne : ∀ y, y ≠ x → δ y = 0 := fun y hy => by
      rw [hδ, Finsupp.single_eq_of_ne hy]
    have hxx : x ∉ G.neighborFinset x := by simp
    have hΔx : graphLap G δ x = -((G.neighborFinset x).card : ℝ) := by
      unfold graphLap
      rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℝ))]
      · simp
      · intro z hz
        rw [hδne z (fun h => hxx (h ▸ hz)), hδx, zero_sub]
    have hΔn : ∀ y ∈ G.neighborFinset x, graphLap G δ y = 1 := by
      intro y hy
      have hyx : y ≠ x := fun h => hxx (h ▸ hy)
      have hxy : x ∈ G.neighborFinset y := by
        rw [SimpleGraph.mem_neighborFinset]
        exact ((G.mem_neighborFinset x y).1 hy).symm
      unfold graphLap
      rw [Finset.sum_eq_single_of_mem x hxy]
      · rw [hδx, hδne y hyx, sub_zero]
      · intro z _ hz
        rw [hδne z hz, hδne y hyx, sub_zero]
    have hΔ0 : ∀ y ∉ insert x (G.neighborFinset x), graphLap G δ y = 0 := by
      intro y hy
      rw [Finset.mem_insert, not_or] at hy
      refine Finset.sum_eq_zero fun z hz => ?_
      have hzx : z ≠ x := by
        intro h
        subst h
        refine hy.2 ?_
        rw [SimpleGraph.mem_neighborFinset]
        exact ((G.mem_neighborFinset y z).1 hz).symm
      rw [hδne z hzx, hδne y hy.1, sub_zero]
    have h3 : (∑' y, ⟪g y, (T (Finsupp.single x 1)) y⟫_ℝ)
        = ∑ y ∈ insert x (G.neighborFinset x), u y * graphLap G δ y := by
      have h4 : ∀ y, ⟪g y, (T (Finsupp.single x 1)) y⟫_ℝ = u y * graphLap G δ y := by
        intro y
        rw [RCLike.inner_apply, conj_trivial]
        change w y * graphLap G δ y * g y = w y * g y * graphLap G δ y
        ring
      rw [tsum_congr h4]
      exact tsum_eq_sum fun y hy => by rw [hΔ0 y hy, mul_zero]
    rw [h3, Finset.sum_insert hxx, hΔx,
      Finset.sum_congr rfl (fun y hy => by rw [hΔn y hy, mul_one])] at h1
    unfold graphLap
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← h1]
    ring
  · have h1 := (lp.memℓp g).summable (p := 2) (by norm_num)
    refine h1.congr fun x => ?_
    rw [hug, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  · simp only [hug]
    rw [← hnorm]
    exact hgnorm

end RigidityAllD

#print axioms RigidityAllD.duality
