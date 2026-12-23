/-
The effect of closing one open bond (piece S8). On the
same set of vertices the Laplacian before closing is the Laplacian after closing plus a matrix of
rank one. The harmonic functions and the potentials of the two configurations therefore differ by
multiples of the potential of the dipole of the bond, computed after closing.

The three facts are stated for any component `C` of `ω` and any component `C'` of the changed
configuration that have the same vertices, so that they apply to all harmonic functions and not
only to corrected planes.
-/
import RapidDecay.PotentialSymmetry
import RapidDecay.SameVertices

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology Classical

namespace RigidityDecay

open LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d} {i : Fin d}

section TwoComponents

variable (C : OpenComponent ω) (a b : C)
  (C' : OpenComponent (flipBond ω (dirBond a.val i)))
  (σ : C ≃ C') (hσ : ∀ x, (σ x).val = x.val)
  (hadj : (openGraph ω).Adj a.val b.val) (he2 : b.val = a.val + Pi.single i 1)

include hσ hadj he2

/-- The Laplacian before closing is the Laplacian after closing plus a rank-one term. -/
theorem laplacian_flip (w : C' → ℝ) (x : C) :
    componentLaplacian C (fun z => w (σ z)) x
      = componentLaplacian C' w (σ x) - (w (σ a) - w (σ b)) * dipole C (a, b) x := by
  have hG' : openGraph (flipBond ω (dirBond a.val i)) =
      (openGraph ω).deleteEdges {s(a.val, b.val)} := by
    rw [he2]
    exact openGraph_flipBond_of_adj _ _ (he2 ▸ hadj)
  have hab : a ≠ b := fun h => hadj.ne (congrArg Subtype.val h)
  have habC : (componentGraph C).Adj a b := hadj
  have hmemC : ∀ y z : C, z ∈ (componentGraph C).neighborFinset y ↔
      (openGraph ω).Adj y.val z.val := by
    intro y z
    rw [SimpleGraph.mem_neighborFinset]
    exact Iff.rfl
  have hmemC' : ∀ y z : C', z ∈ (componentGraph C').neighborFinset y ↔
      (openGraph (flipBond ω (dirBond a.val i))).Adj y.val z.val := by
    intro y z
    rw [SimpleGraph.mem_neighborFinset]
    exact Iff.rfl
  have hkeep : componentLaplacian C' w (σ x)
      = ∑ y ∈ ((componentGraph C).neighborFinset x).filter
          (fun y => s(x.val, y.val) ≠ s(a.val, b.val)), (w (σ y) - w (σ x)) := by
    unfold componentLaplacian
    refine (Finset.sum_equiv σ (fun y => ?_) (fun y _ => rfl)).symm
    have key : ∀ p q : Vertex d, (openGraph (flipBond ω (dirBond a.val i))).Adj p q ↔
        (openGraph ω).Adj p q ∧ s(p, q) ≠ s(a.val, b.val) := by
      intro p q
      rw [hG', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    rw [Finset.mem_filter, hmemC, hmemC', key, hσ, hσ]
  have hgone : ∑ y ∈ ((componentGraph C).neighborFinset x).filter
        (fun y => ¬s(x.val, y.val) ≠ s(a.val, b.val)), (w (σ y) - w (σ x))
      = -((w (σ a) - w (σ b)) * dipole C (a, b) x) := by
    have hset : ((componentGraph C).neighborFinset x).filter
          (fun y => ¬s(x.val, y.val) ≠ s(a.val, b.val))
        = if x = a then {b} else if x = b then {a} else ∅ := by
      ext y
      rw [Finset.mem_filter, not_not, hmemC]
      constructor
      · rintro ⟨_, hs⟩
        rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [if_pos (Subtype.ext h1), Finset.mem_singleton]
          exact Subtype.ext h2
        · have hxb : x = b := Subtype.ext h1
          have hxa : x ≠ a := fun h => hab (h.symm.trans hxb)
          rw [if_neg hxa, if_pos hxb, Finset.mem_singleton]
          exact Subtype.ext h2
      · intro hy
        split_ifs at hy with h1 h2
        · rw [Finset.mem_singleton] at hy
          rw [h1, hy]
          exact ⟨hadj, rfl⟩
        · rw [Finset.mem_singleton] at hy
          rw [h2, hy]
          exact ⟨hadj.symm, Sym2.eq_swap⟩
        · exact absurd hy (Finset.notMem_empty _)
    rw [hset]
    unfold dipole
    dsimp only
    by_cases h1 : x = a
    · subst h1
      rw [if_pos rfl, Finset.sum_singleton, if_pos rfl, if_neg hab]
      ring
    · by_cases h2 : x = b
      · subst h2
        rw [if_neg h1, if_pos rfl, Finset.sum_singleton, if_neg h1, if_pos rfl]
        ring
      · rw [if_neg h1, if_neg h2, Finset.sum_empty, if_neg h1, if_neg h2]
        ring
  have hsplit := Finset.sum_filter_add_sum_filter_not ((componentGraph C).neighborFinset x)
    (fun y => s(x.val, y.val) ≠ s(a.val, b.val)) (fun y => w (σ y) - w (σ x))
  rw [← hkeep, hgone] at hsplit
  rw [sub_eq_add_neg, hsplit]
  rfl

omit hσ hadj he2 in
theorem dipole_transport (_hσ : ∀ x, (σ x).val = x.val) (x : C) :
    dipole C' (σ a, σ b) (σ x) = dipole C (a, b) x := by
  unfold dipole
  simp only [σ.injective.eq_iff]

/-- The Laplacian of the dipole potential before closing is a multiple of the dipole. -/
theorem laplacian_flip_dipolePotential (ψ : C' → ℝ)
    (hψ : IsPotential C' (dipole C' (σ a, σ b)) ψ) (x : C) :
    componentLaplacian C (fun z => ψ (σ z)) x
      = -((1 + (ψ (σ a) - ψ (σ b))) * dipole C (a, b) x) := by
  rw [laplacian_flip C a b C' σ hσ hadj he2]
  have h := hψ.1 (σ x)
  rw [dipole_transport C a b C' σ hσ] at h
  rw [show componentLaplacian C' ψ (σ x) = -dipole C (a, b) x by rw [← h, neg_neg]]
  ring

omit hσ hadj he2 in
theorem componentLaplacian_sub_mul (q ψ : C → ℝ) (c : ℝ) (x : C) :
    componentLaplacian C (fun z => q z - c * ψ z) x
      = componentLaplacian C q x - c * componentLaplacian C ψ x := by
  unfold componentLaplacian
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- A harmonic function after closing, corrected by a multiple of the dipole potential, is
harmonic before closing. -/
theorem harmonic_sub_rankOne (ψ : C' → ℝ) (hψ : IsPotential C' (dipole C' (σ a, σ b)) ψ)
    (hr : 0 ≤ ψ (σ a) - ψ (σ b)) (q : C' → ℝ) (hq : ∀ x, componentLaplacian C' q x = 0) (x : C) :
    componentLaplacian C (fun z => q (σ z)
      - (q (σ a) - q (σ b)) / (1 + (ψ (σ a) - ψ (σ b))) * ψ (σ z)) x = 0 := by
  have h1 : (1 : ℝ) + (ψ (σ a) - ψ (σ b)) ≠ 0 := by linarith
  rw [componentLaplacian_sub_mul C (fun z => q (σ z)) (fun z => ψ (σ z)),
    laplacian_flip C a b C' σ hσ hadj he2 q, hq,
    laplacian_flip_dipolePotential C a b C' σ hσ hadj he2 ψ hψ]
  field_simp
  ring

/-- The potential before closing is the potential after closing minus a multiple of the dipole
potential, and the difference across the bond is divided by `1 + r`. -/
theorem potential_rankOne (ψ : C' → ℝ) (hψ : IsPotential C' (dipole C' (σ a, σ b)) ψ)
    (hr : 0 ≤ ψ (σ a) - ψ (σ b)) (huniq : ∀ (f u v : C → ℝ), IsPotential C f u →
      IsPotential C f v → u = v)
    (f u : C → ℝ) (u' : C' → ℝ) (hu : IsPotential C f u)
    (hu' : IsPotential C' (fun x => f (σ.symm x)) u') :
    (∀ x, u x = u' (σ x)
        - (u' (σ a) - u' (σ b)) / (1 + (ψ (σ a) - ψ (σ b))) * ψ (σ x)) ∧
      u' (σ a) - u' (σ b) = (1 + (ψ (σ a) - ψ (σ b))) * (u a - u b) := by
  set r := ψ (σ a) - ψ (σ b) with hr'
  set D := u' (σ a) - u' (σ b) with hD
  have h1 : (1 : ℝ) + r ≠ 0 := by linarith
  have hw : IsPotential C f (fun x => u' (σ x) - D / (1 + r) * ψ (σ x)) := by
    constructor
    · intro x
      rw [componentLaplacian_sub_mul C (fun z => u' (σ z))
          (fun z => ψ (σ z)),
        laplacian_flip C a b C' σ hσ hadj he2 u',
        laplacian_flip_dipolePotential C a b C' σ hσ hadj he2 ψ hψ, ← hr', ← hD]
      have h := hu'.1 (σ x)
      simp only [σ.symm_apply_apply] at h
      rw [show componentLaplacian C' u' (σ x) = -f x by rw [← h, neg_neg]]
      field_simp
      ring
    · have t1 : Tendsto (fun x => u' (σ x)) cofinite (𝓝 0) :=
        Filter.Tendsto.comp hu'.2 σ.injective.tendsto_cofinite
      have t2 : Tendsto (fun x => ψ (σ x)) cofinite (𝓝 0) :=
        Filter.Tendsto.comp hψ.2 σ.injective.tendsto_cofinite
      have := t1.sub (t2.const_mul (D / (1 + r)))
      simpa [VanishesAtInfinity] using this
  have heq := huniq f u _ hu hw
  refine ⟨fun x => congrFun heq x, ?_⟩
  have ha := congrFun heq a
  have hb := congrFun heq b
  have : u a - u b = D / (1 + r) := by
    rw [ha, hb]
    have : u' (σ a) - D / (1 + r) * ψ (σ a) - (u' (σ b) - D / (1 + r) * ψ (σ b))
        = D - D / (1 + r) * r := by
      rw [hD, hr']
      ring
    rw [this]
    field_simp
    ring
  rw [this]
  field_simp

end TwoComponents

/-- A function vanishing at infinity that is subharmonic away from `a` is at most
`max (w a) 0`. -/
theorem le_max_of_subharmonic_off (C : OpenComponent ω) (hC : C.supp.Infinite) (w : C → ℝ)
    (hw : VanishesAtInfinity C w) (a : C)
    (hsub : ∀ x, x ≠ a → 0 ≤ componentLaplacian C w x) : ∀ x, w x ≤ max (w a) 0 := by
  intro x
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := max (w a) 0 + δ with hε
  have hε0 : 0 < ε := by
    have := le_max_right (w a) 0
    linarith
  have hfin : {x : C | ε < w x}.Finite :=
    (finite_lt_abs hw hε0).subset fun y (hy : ε < w y) => hy.trans_le (le_abs_self _)
  refine le_of_subharmonic_on_finset C hC w hfin.toFinset ε (fun y hy => ?_)
    (fun y _ hy => hsub y fun h => ?_) x
  · exact not_lt.mp fun h => hy ((Set.Finite.mem_toFinset _).mpr h)
  · have := le_max_left (w a) 0
    rw [h] at hy
    linarith

/-- The resistance of the dipole potential is nonnegative. -/
theorem dipolePotential_nonneg (C : OpenComponent ω) (hC : C.supp.Infinite) (a b : C)
    (_hab : a ≠ b) (ψ : C → ℝ) (hψ : IsPotential C (dipole C (a, b)) ψ) : 0 ≤ ψ a - ψ b := by
  have hΔ : ∀ x, componentLaplacian C ψ x = -dipole C (a, b) x := by
    intro x
    rw [← hψ.1 x, neg_neg]
  have h1 := le_max_of_subharmonic_off C hC ψ hψ.2 a (fun x hx => by
    rw [hΔ]
    unfold dipole
    dsimp only
    rw [if_neg hx]
    split_ifs <;> norm_num) b
  have h2 := le_max_of_subharmonic_off C hC (fun z => -ψ z)
    (by simpa [VanishesAtInfinity] using Filter.Tendsto.neg hψ.2) b (fun x hx => by
    rw [componentLaplacian_neg, hΔ, neg_neg]
    unfold dipole
    dsimp only
    rw [if_neg hx]
    split_ifs <;> norm_num) a
  by_contra hcon
  have hlt : ψ a < ψ b := by
    have := not_le.mp hcon
    linarith
  have hb0 : ψ b ≤ 0 := by
    rcases le_max_iff.mp h1 with h | h
    · exact absurd h (not_le.mpr hlt)
    · exact h
  rcases le_max_iff.mp h2 with h | h
  · linarith
  · linarith

/-- The plane after closing a bond, for any infinite component `C` of `ω` and infinite component
`C'` of the changed configuration with the same vertices. -/
theorem planeAfterFlip_components (C : OpenComponent ω) (a b : C)
    (C' : OpenComponent (flipBond ω (dirBond a.val i)))
    (hadj : (openGraph ω).Adj a.val b.val) (he2 : b.val = a.val + Pi.single i 1)
    (hsupp : C'.supp = C.supp) (_hinf : C.supp.Infinite) (hinf' : C'.supp.Infinite)
    (hpot : ∀ g : C' → ℝ, (Function.support g).Finite → ∃ v, IsPotential C' g v)
    (huniq : ∀ (f u v : C → ℝ), IsPotential C f u → IsPotential C f v → u = v)
    (huniqPlane : ∀ (q : Fin d → ℝ) (l₁ l₂ : C → ℝ), IsCorrectedPlane C q l₁ →
      IsCorrectedPlane C q l₂ → ∃ c : ℝ, ∀ x, l₁ x = l₂ x + c) :
    ∃ r : ℝ, 0 ≤ r ∧
      ∀ (f : Vertex d → ℝ), (Function.support f).Finite →
        (∀ x, f x ≠ 0 → x ∈ C.supp) → (∑ᶠ x : C, f x.val) = 0 →
        ∀ (q : Fin d → ℝ) (l u : C → ℝ) (l' : C' → ℝ), IsCorrectedPlane C q l →
          IsCorrectedPlane C' q l' → (∑ᶠ x : C, f x.val * l x) = 0 →
          IsPotential C (fun x => f x.val) u →
          (∑ᶠ x : C', f x.val * l' x) = (1 + r) * (u a - u b) * (l a - l b) := by
  let σ : C ≃ C' := Equiv.setCongr hsupp.symm
  have hσ : ∀ x, (σ x).val = x.val := fun _ => rfl
  have hab : a ≠ b := fun h => hadj.ne (congrArg Subtype.val h)
  have hfin_dip : (Function.support (dipole C' (σ a, σ b))).Finite := by
    refine (Set.toFinite {σ a, σ b}).subset fun x hx => ?_
    by_contra hx'
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx'
    exact hx (by
      unfold dipole
      dsimp only
      rw [if_neg hx'.1, if_neg hx'.2, sub_zero])
  obtain ⟨ψ, hψ⟩ := hpot (dipole C' (σ a, σ b)) hfin_dip
  have hr : 0 ≤ ψ (σ a) - ψ (σ b) :=
    dipolePotential_nonneg C' hinf' (σ a) (σ b) (σ.injective.ne hab) ψ hψ
  set r := ψ (σ a) - ψ (σ b) with hr'
  have h1r : (1 : ℝ) + r ≠ 0 := by linarith
  refine ⟨r, hr, ?_⟩
  intro f hffin hfC hfsum q l u l' hl hl' hfl hu
  set g : C' → ℝ := fun x => f x.val with hg
  have hgfin : (Function.support g).Finite :=
    hffin.preimage Subtype.val_injective.injOn
  obtain ⟨u', hu'⟩ := hpot g hgfin
  have hgσ : (fun x : C => g (σ x)) = fun x => f x.val := rfl
  have hu'' : IsPotential C' (fun x => (fun z : C => f z.val) (σ.symm x)) u' := by
    have : (fun x : C' => f (σ.symm x).val) = g := by
      funext x
      show f (σ.symm x).val = f x.val
      rw [← hσ (σ.symm x), σ.apply_symm_apply]
    rw [this]
    exact hu'
  obtain ⟨_, hgrad⟩ := potential_rankOne C a b C' σ hσ hadj he2 ψ hψ hr huniq
    (fun z => f z.val) u u' hu hu''
  rw [← hr'] at hgrad
  -- the plane of the changed configuration, carried back
  set c := (l' (σ a) - l' (σ b)) / (1 + r) with hc
  have hΔ' : ∀ x, componentLaplacian C' l' x = 0 :=
    fun x => harmonic_of_plane_aux hl' x
  have hmplane : IsCorrectedPlane C q (fun x => l' (σ x) - c * ψ (σ x)) := by
    have hharm : ∀ x, componentLaplacian C (fun z => l' (σ z) - c * ψ (σ z)) x = 0 := by
      intro x
      exact harmonic_sub_rankOne C a b C' σ hσ hadj he2 ψ hψ hr l' hΔ' x
    have hψ0 : VanishesAtInfinity C' ψ := hψ.2
    obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : C, |c * ψ (σ x)| ≤ B := by
      have hfin1 := finite_lt_abs hψ0 one_pos
      refine ⟨|c| * (1 + ∑ y ∈ hfin1.toFinset, |ψ y|), ?_, fun x => ?_⟩
      · exact mul_nonneg (abs_nonneg _)
          (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      · rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        by_cases hx : 1 < |ψ (σ x)|
        · have := Finset.single_le_sum (f := fun y => |ψ y|) (fun _ _ => abs_nonneg _)
            ((Set.Finite.mem_toFinset hfin1).mpr hx)
          linarith
        · have : 0 ≤ ∑ y ∈ hfin1.toFinset, |ψ y| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          linarith [not_lt.mp hx]
    have hball : ∀ R : ℝ, componentEuclideanBall C' 0 R
        = (componentEuclideanBall C 0 R).map σ.toEmbedding := by
      intro R
      ext y
      rw [Finset.mem_map_equiv, mem_componentEuclideanBall, mem_componentEuclideanBall,
        ← hσ (σ.symm y), σ.apply_symm_apply]
    have hL2 : ∀ (R : ℝ) (w : C' → ℝ),
        componentBallL2 C 0 R (fun x => w (σ x)) = componentBallL2 C' 0 R w := by
      intro R w
      unfold componentBallL2
      rw [hball, Finset.sum_map, Finset.card_map]
      rfl
    have hgrow1 : componentL2Subpolynomial C 1 (fun x => l' (σ x)) := by
      have := ((mem_harmonicGrowthSpace_iff C' 1 l').mp hl'.1).2
      unfold componentL2Subpolynomial at this ⊢
      exact this.congr fun R => congrArg _ (hL2 R l').symm
    have hgrow2 : componentL2Subpolynomial C 1 (fun x => -(c * ψ (σ x))) := by
      unfold componentL2Subpolynomial
      have hbound : ∀ R : ℝ, componentBallL2 C 0 R (fun x => -(c * ψ (σ x))) ≤ B := by
        intro R
        unfold componentBallL2
        rw [Real.sqrt_le_left hB0]
        refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (sq_nonneg _) ?_
        rw [mul_comm, ← nsmul_eq_mul]
        refine Finset.sum_le_card_nsmul _ _ _ fun x _ => ?_
        rw [neg_sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
      have hlim : Tendsto (fun R : ℝ => (R ^ (1 + 1))⁻¹ * B) atTop (𝓝 0) := by
        have := (tendsto_pow_atTop (α := ℝ) (n := 1 + 1) (by norm_num)).inv_tendsto_atTop
        simpa using this.mul_const B
      refine squeeze_zero' ?_ ?_ hlim
      · filter_upwards [eventually_ge_atTop 0] with R hR
        exact componentL2_scaled_nonneg C 1 _ hR
      · filter_upwards [eventually_ge_atTop 0] with R hR
        exact mul_le_mul_of_nonneg_left (hbound R) (inv_nonneg.mpr (pow_nonneg hR _))
    refine ⟨(mem_harmonicGrowthSpace_iff C 1 _).mpr ⟨hharm, ?_⟩, ?_⟩
    · have hsplit : (fun x => l' (σ x) - c * ψ (σ x))
          = (fun x => l' (σ x)) + fun x => -(c * ψ (σ x)) := by
        funext x
        simp only [Pi.add_apply, sub_eq_add_neg]
      have hsum := componentL2Subpolynomial_add C 1 hgrow1 hgrow2
      rw [← hsplit] at hsum
      exact hsum
    · intro ε hε
      obtain ⟨R₀, hR₀, hs⟩ := hl'.2 (ε / 2) (half_pos hε)
      refine ⟨max R₀ (2 * B / ε), lt_of_lt_of_le hR₀ (le_max_left _ _), fun R hR x hx => ?_⟩
      have hx' : σ x ∈ componentEuclideanBall C' 0 R := by
        rw [hball, Finset.mem_map_equiv, σ.symm_apply_apply]
        exact hx
      have h1 := hs R ((le_max_left _ _).trans hR) (σ x) hx'
      have h2 : componentSlope C' q (σ x) = componentSlope C q x := rfl
      have h3 : B ≤ ε / 2 * R := by
        have h4 : 2 * B / ε ≤ R := (le_max_right _ _).trans hR
        rw [div_le_iff₀ hε] at h4
        linarith
      rw [h2] at h1
      have h5 := abs_sub (l' (σ x) - componentSlope C q x) (c * ψ (σ x))
      rw [show l' (σ x) - c * ψ (σ x) - componentSlope C q x
        = l' (σ x) - componentSlope C q x - c * ψ (σ x) by ring]
      linarith [hB x]
  obtain ⟨k, hk⟩ := huniqPlane q l (fun x => l' (σ x) - c * ψ (σ x)) hl hmplane
  have hl'σ : ∀ x : C, l' (σ x) = l x + c * ψ (σ x) - k := by
    intro x
    have := hk x
    linarith
  have hce : c = l a - l b := by
    have : l a - l b = (l' (σ a) - l' (σ b)) - c * r := by
      rw [hk a, hk b, hr']
      ring
    rw [this, hc]
    field_simp
    ring
  -- the pairing
  have hfC' : (Function.support fun x : C => f x.val).Finite :=
    hffin.preimage Subtype.val_injective.injOn
  set S := hfC'.toFinset with hS
  have hsum : ∀ w : C → ℝ, (∑ᶠ x : C, f x.val * w x) = ∑ x ∈ S, f x.val * w x := by
    intro w
    refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
    rw [hS, Set.Finite.coe_toFinset]
    exact fun h0 => hx (by simp [show f x.val = 0 from h0])
  have htransport : ∀ w : C' → ℝ,
      (∑ᶠ x : C', f x.val * w x) = ∑ᶠ x : C, f x.val * w (σ x) := by
    intro w
    exact (finsum_comp_equiv σ (f := fun x : C' => f x.val * w x)).symm
  have hsym : (∑ᶠ x : C', g x * ψ x) = u' (σ a) - u' (σ b) := by
    rw [potential_symm C' hinf' g (dipole C' (σ a, σ b)) u' ψ hgfin hfin_dip hu' hψ]
    have hs : (Function.support fun x => dipole C' (σ a, σ b) x * u' x)
        ⊆ (({σ a, σ b} : Finset C') : Set C') := by
      intro x hx
      by_contra hx'
      rw [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
        not_or] at hx'
      refine hx ?_
      show dipole C' (σ a, σ b) x * u' x = 0
      unfold dipole
      dsimp only
      rw [if_neg hx'.1, if_neg hx'.2, sub_zero, zero_mul]
    have hne : σ a ≠ σ b := σ.injective.ne hab
    rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_pair hne]
    unfold dipole
    dsimp only
    rw [if_pos rfl, if_neg hne, if_neg hne.symm, if_pos rfl]
    ring
  have hsumf : ∑ x ∈ S, f x.val = 0 := by
    have : (∑ᶠ x : C, f x.val) = ∑ x ∈ S, f x.val := by
      refine finsum_eq_sum_of_support_subset _ ?_
      rw [hS, Set.Finite.coe_toFinset]
    rw [← this]
    exact hfsum
  rw [htransport l', hsum, ← hgrad, ← hsym, htransport ψ, hsum, ← hce]
  rw [hsum] at hfl
  have : ∑ x ∈ S, f x.val * l' (σ x)
      = ∑ x ∈ S, f x.val * l x + c * ∑ x ∈ S, f x.val * ψ (σ x) - k * ∑ x ∈ S, f x.val := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [hl'σ]; ring
  rw [this, hfl, hsumf]
  ring

/-- S8: the plane after closing a bond, tested against a source of finite support. -/
theorem planeAfterFlip_holds (d : ℕ) : PlaneAfterFlip d := by
  intro ω h e i hadj he2 h' hsupp hpot huniqPlane
  exact planeAfterFlip_components _ e.1 e.2 _ hadj he2 hsupp
    (uniqueInfiniteComponent_infinite h) (uniqueInfiniteComponent_infinite h') hpot
    (fun f u v hu hv => potentialUnique_holds d ω h f u v hu hv) huniqPlane

end RigidityDecay

#print axioms RigidityDecay.planeAfterFlip_holds
