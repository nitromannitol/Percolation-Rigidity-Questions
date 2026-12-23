/-
Symmetry of potentials on the infinite cluster: if `u` is a potential of `f` and `v` of `g`, both
sources of finite support, then the pairing of `f` with `v` equals the pairing of `g` with `u`.
The proof solves the Dirichlet problem on large finite sets, where the Laplacian is a symmetric
matrix, and passes to the limit with the maximum principle.
-/
import RapidDecay.FiniteOrthogonal
import RapidDecay.PotentialUnique

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology Classical

namespace RigidityDecay

open LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d}

/-- Maximum principle relative to a finite set in an infinite component. -/
theorem le_of_subharmonic_on_finset (C : OpenComponent ω) (hC : C.supp.Infinite) (w : C → ℝ)
    (Λ : Finset C) (ε : ℝ) (hout : ∀ x, x ∉ Λ → w x ≤ ε)
    (hsub : ∀ x ∈ Λ, ε < w x → 0 ≤ componentLaplacian C w x) : ∀ x, w x ≤ ε := by
  intro x₀
  by_contra hcon
  have h0 : ε < w x₀ := not_le.mp hcon
  have hx₀ : x₀ ∈ Λ := by
    by_contra h
    exact hcon (hout x₀ h)
  obtain ⟨m, _, hmax⟩ := Finset.exists_max_image Λ w ⟨x₀, hx₀⟩
  have hεm : ε < w m := h0.trans_le (hmax x₀ hx₀)
  have hglob : ∀ x, w x ≤ w m := by
    intro x
    by_cases hx : x ∈ Λ
    · exact hmax x hx
    · exact (hout x hx).trans hεm.le
  have hmem : ∀ x, w x = w m → x ∈ Λ := by
    intro x hx
    by_contra h
    exact absurd (hout x h) (not_le.mpr (hx ▸ hεm))
  have hstep : ∀ x y : C, (componentGraph C).Adj x y → w x = w m → w y = w m := by
    intro x y hxy hx
    have h1 := hsub x (hmem x hx) (hx ▸ hεm)
    have h2 : ∀ z ∈ (componentGraph C).neighborFinset x, w z - w x ≤ 0 := by
      intro z _
      rw [hx]
      exact sub_nonpos.mpr (hglob z)
    have h3 : ∑ z ∈ (componentGraph C).neighborFinset x, (w z - w x) = 0 :=
      le_antisymm (Finset.sum_nonpos h2) h1
    have h4 := (Finset.sum_eq_zero_iff_of_nonpos h2).mp h3 y
      (by rwa [SimpleGraph.mem_neighborFinset])
    rw [← hx]
    exact sub_eq_zero.mp h4
  have hall : ∀ x, w x = w m := forall_of_adj_closed C m rfl hstep
  have : Infinite C := hC.to_subtype
  exact Set.infinite_univ (α := C) (Λ.finite_toSet.subset fun x _ => hmem x (hall x))

/-- The function on the component that equals `v` on `Λ` and zero outside. -/
noncomputable def extendZero {C : OpenComponent ω} (Λ : Finset C) (v : Λ → ℝ) : C → ℝ :=
  fun x => if h : x ∈ Λ then v ⟨x, h⟩ else 0

/-- Solvability of the Dirichlet problem on a finite set of an infinite component. -/
theorem exists_dirichlet (C : OpenComponent ω) (hC : C.supp.Infinite) (Λ : Finset C)
    (f : C → ℝ) : ∃ u : C → ℝ, (∀ x, x ∉ Λ → u x = 0) ∧
      ∀ x ∈ Λ, -componentLaplacian C u x = f x := by
  have hadd : ∀ (v w : Λ → ℝ) (x : C), componentLaplacian C (extendZero Λ (v + w)) x
      = componentLaplacian C (extendZero Λ v) x + componentLaplacian C (extendZero Λ w) x := by
    intro v w x
    have he : ∀ z, extendZero Λ (v + w) z = extendZero Λ v z + extendZero Λ w z := by
      intro z
      unfold extendZero
      split_ifs <;> simp
    unfold componentLaplacian
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by rw [he, he]; ring
  have hsmul : ∀ (c : ℝ) (v : Λ → ℝ) (x : C), componentLaplacian C (extendZero Λ (c • v)) x
      = c * componentLaplacian C (extendZero Λ v) x := by
    intro c v x
    have he : ∀ z, extendZero Λ (c • v) z = c * extendZero Λ v z := by
      intro z
      unfold extendZero
      split_ifs <;> simp
    unfold componentLaplacian
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [he, he]; ring
  let T : (Λ → ℝ) →ₗ[ℝ] (Λ → ℝ) :=
    { toFun := fun v y => -componentLaplacian C (extendZero Λ v) y.val
      map_add' := fun v w => by
        funext y
        simp only [hadd, Pi.add_apply]
        ring
      map_smul' := fun c v => by
        funext y
        simp only [hsmul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hout : ∀ (v : Λ → ℝ) x, x ∉ Λ → extendZero Λ v x = 0 := by
    intro v x hx
    unfold extendZero
    rw [dif_neg hx]
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hΔ : ∀ x ∈ Λ, componentLaplacian C (extendZero Λ v) x = 0 := by
      intro x hx
      have := congrFun hv ⟨x, hx⟩
      exact neg_eq_zero.mp this
    have h1 := le_of_subharmonic_on_finset C hC (extendZero Λ v) Λ 0
      (fun x hx => (hout v x hx).le) (fun x hx _ => (hΔ x hx).ge)
    have h2 := le_of_subharmonic_on_finset C hC (fun z => -extendZero Λ v z) Λ 0
      (fun x hx => by rw [hout v x hx, neg_zero])
      (fun x hx _ => by rw [componentLaplacian_neg, hΔ x hx, neg_zero])
    funext y
    have a := h1 y.val
    have b := h2 y.val
    have he : extendZero Λ v y.val = v y := by
      unfold extendZero
      rw [dif_pos y.property]
    rw [he] at a b
    simp only [Pi.zero_apply]
    linarith
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.mp hinj (fun y => f y.val)
  exact ⟨extendZero Λ v, hout v, fun x hx => congrFun hv ⟨x, hx⟩⟩

/-- The pairing identity for two Dirichlet solutions on the same set. -/
theorem dirichlet_symm (C : OpenComponent ω) (Λ : Finset C) (f g u v : C → ℝ)
    (hu0 : ∀ x, x ∉ Λ → u x = 0) (hv0 : ∀ x, x ∉ Λ → v x = 0)
    (hu : ∀ x ∈ Λ, -componentLaplacian C u x = f x)
    (hv : ∀ x ∈ Λ, -componentLaplacian C v x = g x) :
    ∑ x ∈ Λ, f x * v x = ∑ x ∈ Λ, g x * u x := by
  have hparts := sum_laplacian_mul_comm C u v Λ (thicken C Λ) hu0 (subset_thicken C Λ)
    (neighborFinset_subset_thicken C Λ)
  have hL : ∑ x ∈ thicken C Λ, componentLaplacian C u x * v x
      = -∑ x ∈ Λ, f x * v x := by
    rw [← Finset.sum_neg_distrib]
    refine ((Finset.sum_subset (subset_thicken C Λ) fun x _ hx => ?_).symm).trans
      (Finset.sum_congr rfl fun x hx => ?_)
    · rw [hv0 x hx, mul_zero]
    · rw [← hu x hx]
      ring
  have hR : ∑ x ∈ thicken C Λ, u x * componentLaplacian C v x = -∑ x ∈ Λ, g x * u x := by
    rw [← Finset.sum_neg_distrib]
    refine ((Finset.sum_subset (subset_thicken C Λ) fun x _ hx => ?_).symm).trans
      (Finset.sum_congr rfl fun x hx => ?_)
    · rw [hu0 x hx, zero_mul]
    · rw [← hv x hx]
      ring
  rw [hL, hR] at hparts
  exact neg_inj.mp hparts

/-- A Dirichlet solution on `Λ` is within `ε` of the potential if the potential is at most `ε` in
absolute value outside `Λ`. -/
theorem abs_dirichlet_sub_le (C : OpenComponent ω) (hC : C.supp.Infinite) (Λ : Finset C)
    (f u uΛ : C → ℝ) (ε : ℝ) (hu : IsSolution C f u) (hsmall : ∀ x, x ∉ Λ → |u x| ≤ ε)
    (h0 : ∀ x, x ∉ Λ → uΛ x = 0) (hΛ : ∀ x ∈ Λ, -componentLaplacian C uΛ x = f x) :
    ∀ x, |u x - uΛ x| ≤ ε := by
  have hΔ : ∀ x ∈ Λ, componentLaplacian C (fun z => u z - uΛ z) x = 0 := by
    intro x hx
    rw [componentLaplacian_sub]
    have h1 := hu x
    have h2 := hΛ x hx
    linarith
  have h1 := le_of_subharmonic_on_finset C hC (fun z => u z - uΛ z) Λ ε
    (fun x hx => by
      rw [h0 x hx, sub_zero]
      exact (le_abs_self _).trans (hsmall x hx))
    (fun x hx _ => (hΔ x hx).ge)
  have h2 := le_of_subharmonic_on_finset C hC (fun z => -(u z - uΛ z)) Λ ε
    (fun x hx => by
      rw [h0 x hx, sub_zero]
      exact (neg_le_abs _).trans (hsmall x hx))
    (fun x hx _ => by rw [componentLaplacian_neg, hΔ x hx, neg_zero])
  intro x
  exact abs_le.mpr ⟨by linarith [h2 x], h1 x⟩

theorem finite_lt_abs {C : OpenComponent ω} {u : C → ℝ} (hu : VanishesAtInfinity C u)
    {ε : ℝ} (hε : 0 < ε) : {x : C | ε < |u x|}.Finite := by
  have habs : Tendsto (fun x => |u x|) cofinite (𝓝 0) := by
    have := Filter.Tendsto.abs hu
    rwa [abs_zero] at this
  have h : ∀ᶠ x in cofinite, |u x| < ε := habs.eventually (gt_mem_nhds hε)
  rw [Filter.eventually_cofinite] at h
  exact h.subset fun x hx => not_lt.mpr (le_of_lt hx)

/-- Symmetry of potentials. -/
theorem potential_symm (C : OpenComponent ω) (hC : C.supp.Infinite) (f g u v : C → ℝ)
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite)
    (hu : IsPotential C f u) (hv : IsPotential C g v) :
    (∑ᶠ x, f x * v x) = ∑ᶠ x, g x * u x := by
  have hsf : (Function.support fun x => f x * v x) ⊆ (hf.toFinset : Set C) := by
    intro x hx
    rw [Set.Finite.coe_toFinset]
    exact fun h => hx (by simp [h])
  have hsg : (Function.support fun x => g x * u x) ⊆ (hg.toFinset : Set C) := by
    intro x hx
    rw [Set.Finite.coe_toFinset]
    exact fun h => hx (by simp [h])
  rw [finsum_eq_sum_of_support_subset _ hsf, finsum_eq_sum_of_support_subset _ hsg]
  set A := ∑ x ∈ hf.toFinset, f x * v x with hA
  set B := ∑ x ∈ hg.toFinset, g x * u x with hB
  set K := ∑ x ∈ hf.toFinset, |f x| + ∑ x ∈ hg.toFinset, |g x| with hK
  have hK0 : 0 ≤ K :=
    add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have key : ∀ ε : ℝ, 0 < ε → |A - B| ≤ ε * K := by
    intro ε hε
    set Λ : Finset C := hf.toFinset ∪ hg.toFinset ∪ (finite_lt_abs hu.2 hε).toFinset
      ∪ (finite_lt_abs hv.2 hε).toFinset with hΛ
    have hfΛ : hf.toFinset ⊆ Λ := fun x hx =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
    have hgΛ : hg.toFinset ⊆ Λ := fun x hx =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have husmall : ∀ x, x ∉ Λ → |u x| ≤ ε := by
      intro x hx
      by_contra h
      exact hx (Finset.mem_union_left _ (Finset.mem_union_right _
        ((Set.Finite.mem_toFinset _).mpr (not_le.mp h))))
    have hvsmall : ∀ x, x ∉ Λ → |v x| ≤ ε := by
      intro x hx
      by_contra h
      exact hx (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr (not_le.mp h)))
    obtain ⟨uΛ, hu0, huΛ⟩ := exists_dirichlet C hC Λ f
    obtain ⟨vΛ, hv0, hvΛ⟩ := exists_dirichlet C hC Λ g
    have hsym := dirichlet_symm C Λ f g uΛ vΛ hu0 hv0 huΛ hvΛ
    have huc := abs_dirichlet_sub_le C hC Λ f u uΛ ε hu.1 husmall hu0 huΛ
    have hvc := abs_dirichlet_sub_le C hC Λ g v vΛ ε hv.1 hvsmall hv0 hvΛ
    have hfsum : ∑ x ∈ Λ, f x * vΛ x = ∑ x ∈ hf.toFinset, f x * vΛ x := by
      refine (Finset.sum_subset hfΛ fun x _ hx => ?_).symm
      have : f x = 0 := by simpa [Set.Finite.mem_toFinset] using hx
      rw [this, zero_mul]
    have hgsum : ∑ x ∈ Λ, g x * uΛ x = ∑ x ∈ hg.toFinset, g x * uΛ x := by
      refine (Finset.sum_subset hgΛ fun x _ hx => ?_).symm
      have : g x = 0 := by simpa [Set.Finite.mem_toFinset] using hx
      rw [this, zero_mul]
    rw [hfsum, hgsum] at hsym
    have hbound : ∀ (s : Finset C) (p q r : C → ℝ), (∀ x, |q x - r x| ≤ ε) →
        |∑ x ∈ s, p x * q x - ∑ x ∈ s, p x * r x| ≤ ε * ∑ x ∈ s, |p x| := by
      intro s p q r h
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [← mul_sub, abs_mul, mul_comm ε]
      exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg _)
    have h1 := hbound hf.toFinset f v vΛ hvc
    have h2 := hbound hg.toFinset g u uΛ huc
    rw [← hA, hsym] at h1
    rw [← hB] at h2
    rw [hK, mul_add]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  by_contra hne
  have hpos : 0 < |A - B| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hK1 : 0 < K + 1 := by linarith
  have hsm := key (|A - B| / (2 * (K + 1))) (div_pos hpos (by linarith))
  have : |A - B| / (2 * (K + 1)) * K < |A - B| := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    exact mul_lt_mul_of_pos_left (by linarith) hpos
  linarith

end RigidityDecay

#print axioms RigidityDecay.potential_symm
