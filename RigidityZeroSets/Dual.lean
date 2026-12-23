import RigidityZeroSets.Pieces
/-
Part of the planar case of Problem 1.7 of Bou-Rabee, Cooperman and Dario: in dimension two the
printed statement is false.

Here: the criterion for interpolation by harmonic functions on a component. The values `g` on `A`
extend to a harmonic function provided `g` is orthogonal to each finitely supported function
with Laplacian supported in `A`. A linear functional which vanishes on the Laplacians of the points and
takes the values `g` on the points of `A` is well defined on their span, and is extended to all
finitely supported functions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical

namespace RigidityZeroSets

open LatticeProb.Percolation

section Dual

variable {F : Type} [Field F] {ω : Configuration 2} (C : OpenComponent ω)

/-- The Laplacian of the indicator of `x`. -/
private noncomputable def deltaPoint (x : C) : C →₀ F :=
  ∑ y ∈ (componentGraph C).neighborFinset x, (Finsupp.single y 1 - Finsupp.single x 1)

/-- The Laplacian is symmetric: the combination of the `deltaPoint x` with weights `α x` is the
Laplacian of `α`. -/
private lemma linearCombination_deltaPoint (α : C →₀ F) (z : C) :
    Finsupp.linearCombination F (deltaPoint C) α z = laplacianOver C α z := by
  have h : (Finsupp.lapply z ∘ₗ Finsupp.linearCombination F (deltaPoint C) : (C →₀ F) →ₗ[F] F)
      = ∑ w ∈ (componentGraph C).neighborFinset z, (Finsupp.lapply w - Finsupp.lapply z) := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
      one_smul, Finsupp.lapply_apply, deltaPoint, Finsupp.finsetSum_apply, Finsupp.sub_apply,
      LinearMap.sum_apply, LinearMap.sub_apply, Finsupp.single_apply, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_const, SimpleGraph.mem_neighborFinset]
    by_cases hxz : x = z
    · subst hxz
      rfl
    · simp [hxz, SimpleGraph.adj_comm]
  have := LinearMap.congr_fun h α
  simpa [laplacianOver, LinearMap.sum_apply] using this

end Dual

/-- Lemma 4.1: the criterion for interpolation by harmonic functions. -/
theorem lemma41_holds : Lemma41 := by
  intro F _ ω C A g hyp
  -- the generators, and the values which the functional has to take on them
  let T : (C →₀ F) × (A →₀ F) →ₗ[F] (C →₀ F) :=
    (Finsupp.linearCombination F (deltaPoint C)).coprod (Finsupp.lmapDomain F F Subtype.val)
  let ψ : (C →₀ F) × (A →₀ F) →ₗ[F] F :=
    (Finsupp.linearCombination F fun y : A => g y) ∘ₗ LinearMap.snd F _ _
  have hker : LinearMap.ker T ≤ LinearMap.ker ψ := by
    rintro ⟨α, β⟩ h
    have h' : ∀ z, laplacianOver C α z + Finsupp.mapDomain Subtype.val β z = 0 := fun z => by
      have := DFunLike.congr_fun (LinearMap.mem_ker.mp h) z
      simpa [T, linearCombination_deltaPoint] using this
    have hout : ∀ z, z ∉ A → laplacianOver C α z = 0 := fun z hz => by
      have h0 : Finsupp.mapDomain Subtype.val β z = 0 :=
        Finsupp.mapDomain_notin_range _ _ (by rwa [Subtype.range_coe])
      simpa [h0] using h' z
    have hin : ∀ y : A, laplacianOver C α y = -β y := fun y => by
      have := h' y
      rw [Finsupp.mapDomain_apply Subtype.val_injective] at this
      exact eq_neg_of_add_eq_zero_left this
    have hz := hyp α α.hasFiniteSupport hout
    rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_support_subset _ (s := β.support)] at hz
    · simp only [hin, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at hz
      rw [LinearMap.mem_ker]
      simp only [ψ, LinearMap.comp_apply, LinearMap.snd_apply, Finsupp.linearCombination_apply,
        Finsupp.sum, smul_eq_mul]
      rw [← hz]
      exact Finset.sum_congr rfl fun y _ => mul_comm _ _
    · intro y hy
      rw [Function.mem_support, hin] at hy
      exact Finsupp.mem_support_iff.mpr fun h0 => hy (by simp [h0])
  let f : LinearMap.range T →ₗ[F] F :=
    (LinearMap.ker T).liftQ ψ hker ∘ₗ T.quotKerEquivRange.symm.toLinearMap
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend f
  have key : ∀ w, φ (T w) = ψ w := fun w => by
    have := LinearMap.congr_fun hφ ⟨T w, LinearMap.mem_range_self T w⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
    rw [this]
    simp [f, LinearMap.quotKerEquivRange_symm_apply_image]
  refine ⟨fun x => φ (Finsupp.single x 1), fun x => ?_, fun y hy => ?_⟩
  · have hT : T (Finsupp.single x 1, 0) = deltaPoint C x := by simp [T]
    have := key (Finsupp.single x 1, 0)
    rw [hT, deltaPoint, map_sum] at this
    simp only [map_sub, ψ, LinearMap.comp_apply, LinearMap.snd_apply, map_zero] at this
    exact this
  · have hT : T (0, Finsupp.single ⟨y, hy⟩ 1) = Finsupp.single y 1 := by simp [T]
    have := key (0, Finsupp.single ⟨y, hy⟩ 1)
    rw [hT] at this
    simpa [ψ] using this

end RigidityZeroSets
