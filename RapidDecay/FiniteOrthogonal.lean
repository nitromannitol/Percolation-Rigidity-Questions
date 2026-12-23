/-
The source of a finitely supported function is orthogonal to every function that is harmonic on
its support (piece FiniteOrthogonal). The summation by
parts is stated for a finite set that contains the support and its neighbors, so that it can be
used again for Dirichlet solutions.
-/
import RapidDecay.Pieces

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology Classical

namespace RigidityDecay

open LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d}

/-- Summation by parts on a finite set `S` of vertices that contains `K` and all neighbors of
`K`, for a function `u` that vanishes outside `K`. -/
theorem sum_laplacian_mul_comm (C : OpenComponent ω) (u g : C → ℝ) (K S : Finset C)
    (hu : ∀ x, x ∉ K → u x = 0) (hKS : K ⊆ S)
    (hN : ∀ y ∈ K, (componentGraph C).neighborFinset y ⊆ S) :
    ∑ x ∈ S, componentLaplacian C u x * g x = ∑ x ∈ S, u x * componentLaplacian C g x := by
  have hsym : ∀ x y : C, y ∈ (componentGraph C).neighborFinset x ↔
      x ∈ (componentGraph C).neighborFinset y := by
    intro x y
    simp only [SimpleGraph.mem_neighborFinset]
    exact (componentGraph C).adj_comm x y
  have hL : ∑ x ∈ S, ∑ y ∈ (componentGraph C).neighborFinset x, u y * g x
      = ∑ y ∈ K, ∑ x ∈ (componentGraph C).neighborFinset y, u y * g x := by
    have h1 : ∀ x ∈ S, ∑ y ∈ (componentGraph C).neighborFinset x, u y * g x
        = ∑ y ∈ ((componentGraph C).neighborFinset x).filter (· ∈ K), u y * g x := by
      intro x _
      refine (Finset.sum_filter_of_ne fun y _ hne => ?_).symm
      by_contra hy
      exact hne (by rw [hu y hy, zero_mul])
    rw [Finset.sum_congr rfl h1]
    refine Finset.sum_comm' fun x y => ?_
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨_, hy, hyK⟩
      exact ⟨(hsym x y).mp hy, hyK⟩
    · rintro ⟨hx, hyK⟩
      exact ⟨hN y hyK hx, (hsym x y).mpr hx, hyK⟩
  have hR : ∑ x ∈ S, ∑ y ∈ (componentGraph C).neighborFinset x, u x * g y
      = ∑ y ∈ K, ∑ x ∈ (componentGraph C).neighborFinset y, u y * g x := by
    refine (Finset.sum_subset hKS fun x _ hx => ?_).symm
    exact Finset.sum_eq_zero fun y _ => by rw [hu x hx, zero_mul]
  have hD : ∑ x ∈ S, ∑ _y ∈ (componentGraph C).neighborFinset x, u x * g x
      = ∑ x ∈ S, ∑ y ∈ (componentGraph C).neighborFinset x, u y * g x
        - ∑ x ∈ S, componentLaplacian C u x * g x := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [componentLaplacian, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hD' : ∑ x ∈ S, ∑ _y ∈ (componentGraph C).neighborFinset x, u x * g x
      = ∑ x ∈ S, ∑ y ∈ (componentGraph C).neighborFinset x, u x * g y
        - ∑ x ∈ S, u x * componentLaplacian C g x := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [componentLaplacian, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hD, hL, ← hR] at hD'
  linarith

/-- A finite set of vertices together with all its neighbors. -/
noncomputable def thicken (C : OpenComponent ω) (K : Finset C) : Finset C :=
  K ∪ K.biUnion fun y => (componentGraph C).neighborFinset y

theorem subset_thicken (C : OpenComponent ω) (K : Finset C) : K ⊆ thicken C K :=
  Finset.subset_union_left

theorem neighborFinset_subset_thicken (C : OpenComponent ω) (K : Finset C) :
    ∀ y ∈ K, (componentGraph C).neighborFinset y ⊆ thicken C K := by
  intro y hy x hx
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hy, hx⟩)

/-- The Laplacian of a function that vanishes outside `K` vanishes outside `thicken C K`. -/
theorem componentLaplacian_eq_zero_of_not_mem_thicken (C : OpenComponent ω) (u : C → ℝ)
    (K : Finset C) (hu : ∀ x, x ∉ K → u x = 0) (x : C) (hx : x ∉ thicken C K) :
    componentLaplacian C u x = 0 := by
  unfold componentLaplacian
  refine Finset.sum_eq_zero fun y hy => ?_
  have hxK : x ∉ K := fun h => hx (subset_thicken C K h)
  have hyK : y ∉ K := by
    intro h
    refine hx (neighborFinset_subset_thicken C K y h ?_)
    rw [SimpleGraph.mem_neighborFinset] at hy ⊢
    exact hy.symm
  rw [hu x hxK, hu y hyK, sub_zero]

/-- The source of a finitely supported function is orthogonal to every function that is harmonic
on its support. -/
theorem finiteOrthogonal_holds (d : ℕ) : FiniteOrthogonal d := by
  intro ω C f u g hfin hsol hg
  have hu : ∀ x, x ∉ hfin.toFinset → u x = 0 := by
    intro x hx
    simpa [Set.Finite.mem_toFinset] using hx
  have hsupp : (Function.support fun x => f x * g x) ⊆ (thicken C hfin.toFinset : Set C) := by
    intro x hx
    by_contra hxS
    refine hx ?_
    have h0 := componentLaplacian_eq_zero_of_not_mem_thicken C u _ hu x hxS
    have h1 := hsol x
    rw [h0, neg_zero] at h1
    show f x * g x = 0
    rw [← h1, zero_mul]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hparts := sum_laplacian_mul_comm C u g _ _ hu (subset_thicken C hfin.toFinset)
    (neighborFinset_subset_thicken C hfin.toFinset)
  have hzero : ∑ x ∈ thicken C hfin.toFinset, u x * componentLaplacian C g x = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : u x = 0
    · rw [hx, zero_mul]
    · rw [hg x hx, mul_zero]
  have hf : ∑ x ∈ thicken C hfin.toFinset, f x * g x
      = -∑ x ∈ thicken C hfin.toFinset, componentLaplacian C u x * g x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hsol x, neg_mul]
  rw [hf, hparts, hzero, neg_zero]

end RigidityDecay

#print axioms RigidityDecay.finiteOrthogonal_holds
