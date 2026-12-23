/-
`InterpCount` (the interpolation lemma): few steep bonds are blocked by a set of
less than `m` vertices.
-/
import RapidDecay.CoverCount
import RapidDecay.InterpIndependent

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter
open scoped Classical

namespace RigidityDecay

open LatticeProb.Percolation Rigidity.Proofs.Regularity

/-- Of `m` functions of `A_m` whose gradients on `m` bonds form an invertible matrix, some
combination vanishes on `D` and not on all the bonds, if `D` has less than `m` points. -/
theorem not_all_blocked {d : ℕ} {ω : Configuration d} (C : OpenComponent ω) (m : ℕ)
    (D : Finset (Vertex d)) (hD : D.card < m) (e : Fin m → C × C)
    (hblock : ∀ j, Blocked C m D (e j)) (q : Fin m → C → ℝ)
    (hq : ∀ i, q i ∈ harmonicGrowthSpace C m)
    (hdet : (Matrix.of fun i j => q i (e j).1 - q i (e j).2).det ≠ 0) : False := by
  -- the values at the points of `D` which lie in the component
  let ev : (Fin m → ℝ) →ₗ[ℝ] (D → ℝ) :=
    LinearMap.pi fun z => ∑ i : Fin m,
      (if h : z.1 ∈ C.supp then q i ⟨z.1, h⟩ else 0) • LinearMap.proj i
  have hker : LinearMap.ker ev ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    rwa [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_fin]
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp hker
  set Q : C → ℝ := ∑ i, c i • q i with hQ
  have hQmem : Q ∈ harmonicGrowthSpace C m :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hq i)
  have hQD : ∀ z : C, z.val ∈ D → Q z = 0 := by
    intro z hz
    have h := congrFun (LinearMap.mem_ker.mp hc) ⟨z.val, hz⟩
    have hzC : z.val ∈ C.supp := z.2
    simp only [ev, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, dif_pos hzC, Subtype.coe_eta, smul_eq_mul, Pi.zero_apply] at h
    rw [hQ, Finset.sum_apply]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  refine hdet (Matrix.exists_vecMul_eq_zero_iff.mp ⟨c, hc0, ?_⟩)
  funext j
  have h := hblock j Q hQmem hQD
  rw [hQ, Finset.sum_apply, Finset.sum_apply] at h
  simp only [Pi.smul_apply, smul_eq_mul] at h
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply, mul_sub]
  rw [Finset.sum_sub_distrib, h, sub_self]

/-- `InterpCount` from `InterpIndependent` and `CoverCount`. -/
theorem interpCount_of_interpIndependent (d : ℕ) (hind : InterpIndependent d)
    (hcover : CoverCount d) : InterpCount d := by
  intro m b A δ K κ hm hA hδ hK hκ
  obtain ⟨ε, C₁, T₀, hε, hε1, hC₁, _, hI⟩ := hind m b δ K κ hm hδ hK hκ
  obtain ⟨B, R₁, hB⟩ := hcover m ε (A * C₁) hm hε hε1 (mul_pos hA hC₁)
  have hL : Tendsto (fun R : ℝ => Real.log (2 + R)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 2 tendsto_id)
  have hlarge : ∀ᶠ R : ℝ in atTop,
      T₀ ≤ scaleT A R ∧ max (d : ℝ) 1 ≤ Real.log (2 + R) ∧ 0 < R :=
    (((tendsto_rpow_atTop hA).comp hL).eventually_ge_atTop T₀).and
      ((hL.eventually_ge_atTop _).and (eventually_gt_atTop 0))
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp hlarge
  refine ⟨B + 1, max R₁ R₂, fun R hR ω C Φ hΦ hest D hD => ?_⟩
  obtain ⟨hT, hlog, hR0⟩ := hR₂ R ((le_max_right _ _).trans hR)
  have hlog1 : 1 ≤ Real.log (2 + R) := (le_max_right _ _).trans hlog
  have hlogd : (d : ℝ) ≤ Real.log (2 + R) := (le_max_left _ _).trans hlog
  have hlog0 : 0 < Real.log (2 + R) := by linarith
  have hpow : scaleT (A * C₁) R = scaleT A R ^ C₁ := by
    unfold scaleT
    exact Real.rpow_mul hlog0.le A C₁
  set S := bondsWith C (2 * R) fun e =>
    Steep Φ (scaleT A R ^ b)⁻¹ e ∧ Blocked C m D e with hS
  have hSfin : S.Finite := by
    refine ((finite_latticeEuclideanBall (0 : Vertex d) (2 * R)).prod
      (Set.finite_univ (α := Fin d))).subset fun a ha => ⟨?_, Set.mem_univ _⟩
    exact ha.1
  -- the base points of the bonds
  set Z : Finset (Vertex d) := hSfin.toFinset.image Prod.fst with hZ
  have hZmem : ∀ z ∈ Z, vdist z 0 < 2 * R ∧ ∃ e : C × C, e.1.val = z ∧ IsStep e ∧
      Steep Φ (scaleT A R ^ b)⁻¹ e ∧ Blocked C m D e := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hball, e, h1, h2, h3⟩ := hSfin.mem_toFinset.mp ha
    exact ⟨hball, e, h1, ⟨a.2, by rw [h2, h1]⟩, h3⟩
  have hZcard : (Z.card : ℝ) ≤ Real.log (2 + R) ^ B := by
    refine hB R ((le_max_left _ _).trans hR) Z (fun z hz => (hZmem z hz).1) ?_
    intro z₀ hz₀ s hs hs4 Y hYZ hYball hYsep
    by_contra! hcon
    obtain ⟨Y', hY', hY'card⟩ := Finset.exists_subset_card_eq hcon
    let pt : Fin m → Vertex d := fun j => (Y'.equivFinOfCardEq hY'card).symm j
    have hptY : ∀ j, pt j ∈ Y := fun j => hY' ((Y'.equivFinOfCardEq hY'card).symm j).2
    have hptinj : Function.Injective pt :=
      Subtype.val_injective.comp (Y'.equivFinOfCardEq hY'card).symm.injective
    have hE : ∀ j, ∃ e : C × C, e.1.val = pt j ∧ IsStep e ∧
        Steep Φ (scaleT A R ^ b)⁻¹ e ∧ Blocked C m D e :=
      fun j => (hZmem _ (hYZ (hptY j))).2
    choose e he hstep hsteep hblock using hE
    have hnear : ∀ z : Vertex d, vdist z z₀ ≤ s → EstimatesAt C m δ K κ z (scaleT A R) := by
      intro z hz
      refine hest z ?_
      have h1 : vdist z 0 ≤ vdist z z₀ + vdist z₀ 0 := dist_triangle _ _ _
      have h2 := (hZmem z₀ hz₀).1
      linarith
    obtain ⟨q, hq, hdet⟩ := hI ω C Φ hΦ (scaleT A R) s hT (hpow ▸ hs) z₀ hnear e hstep
      (fun j => by rw [he]; exact hYball _ (hptY j))
      (fun i j hij => by
        rw [he, he]
        exact hYsep _ (hptY i) _ (hptY j) fun h => hij (hptinj h))
      hsteep
    exact not_all_blocked C m D hD e hblock q hq hdet
  -- at most `d` bonds at each base point
  have hcard : S.ncard ≤ d * Z.card := by
    have h : hSfin.toFinset ⊆ Z ×ˢ (Finset.univ : Finset (Fin d)) := fun a ha =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha, Finset.mem_univ _⟩
    have h' := Finset.card_le_card h
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm] at h'
    rwa [Set.ncard_eq_toFinset_card S hSfin]
  calc (S.ncard : ℝ) ≤ d * Z.card := by exact_mod_cast hcard
    _ ≤ Real.log (2 + R) * Real.log (2 + R) ^ B :=
        mul_le_mul hlogd hZcard (by positivity) hlog0.le
    _ = Real.log (2 + R) ^ (B + 1) := by
        rw [Real.rpow_add hlog0, Real.rpow_one, mul_comm]

/-- `InterpCount` from `InterpIndependent`, with `CoverCount` proved. -/
theorem interpCount_of (d : ℕ) (hd : 3 ≤ d) (hind : InterpIndependent d) : InterpCount d :=
  interpCount_of_interpIndependent d hind (CoverCount_holds d hd)

/-- `InterpCount`, the interpolation lemma. -/
theorem InterpCount_holds (d : ℕ) (hd : 3 ≤ d) : InterpCount d :=
  interpCount_of d hd (interpIndependent_holds d hd)

end RigidityDecay

#print axioms RigidityDecay.interpCount_of
#print axioms RigidityDecay.InterpCount_holds
