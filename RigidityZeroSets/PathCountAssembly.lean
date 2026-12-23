/-
The count of Step 4, assembled from the disjoint connected sets: a set `E` far from the support,
the walks cut at their first point of the support, the sign components, and the planar count.
-/
import RigidityZeroSets.PathCountDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical

namespace RigidityZeroSets

open LatticeProb.Percolation Rigidity.External

/-- Squares of radius `10 K` about tile centres more than twenty tiles apart do not meet. -/
private lemma eq_of_mem_far_cubes {K : ℕ} (hK : 0 < K) {i j x : Vertex 2} (h : 20 < linf i j)
    (hi : x ∈ cubeAt (tileCentre K i) (10 * K)) (hj : x ∈ cubeAt (tileCentre K j) (10 * K)) :
    False := by
  have key : ∀ k : Fin 2, |i k - j k| ≤ 20 := by
    intro k
    have h1 := abs_le.mp (hi k)
    have h2 := abs_le.mp (hj k)
    simp only [tileCentre, Nat.cast_mul, Nat.cast_ofNat] at h1 h2
    have hK' : (0 : ℤ) < K := by exact_mod_cast hK
    refine abs_le.mpr ⟨?_, ?_⟩
    · by_contra hc
      have : (K : ℤ) * (i k - j k) ≤ (K : ℤ) * (-21) :=
        mul_le_mul_of_nonneg_left (by omega) hK'.le
      rw [mul_sub] at this
      omega
    · by_contra hc
      have : (K : ℤ) * 21 ≤ (K : ℤ) * (i k - j k) :=
        mul_le_mul_of_nonneg_left (by omega) hK'.le
      rw [mul_sub] at this
      omega
  exact absurd h (not_lt.mpr (max_le (key 0) (key 1)))

theorem pathCountOfParts_holds : PathCountOfParts := by
  intro hFar hFirst hSign hCount hTriple hSource
  refine ⟨4, fun K hK h4 ω hu v hfin F hF hdisj r i o hoF hfar hpath => ?_⟩
  obtain ⟨E, hE, hcube, hES, hEadj⟩ := hFar K hK h4 (Subtype.val '' Function.support v) F hF
    hdisj (Finset.univ.image o) (by
      intro j hj
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hj
      exact hoF k)
  have hE0 : ∀ a : uniqueInfiniteComponent hu, a.val ∈ E → v a = 0 := by
    intro a ha
    by_contra h
    exact hES _ ha ⟨a, h, rfl⟩
  have hE1 : ∀ a b : uniqueInfiniteComponent hu, a.val ∈ E →
      (componentGraph (uniqueInfiniteComponent hu)).Adj a b → v b = 0 := by
    intro a b ha hab
    by_contra h
    obtain ⟨hnn, -⟩ := hab
    exact hEadj _ ha _ ⟨hnn, rfl⟩ ⟨b, h, rfl⟩
  have hcut : ∀ k : Fin r, ∃ (β : Finset (Vertex 2)) (z x : uniqueInfiniteComponent hu),
      SiteConnected β ∧ (∀ s ∈ β, s ∈ cubeAt (tileCentre K (i k)) (10 * K)) ∧ Disjoint E β ∧
      (∃ s ∈ β, ∃ e ∈ E, grid.Adj s e) ∧
      (∀ a : uniqueInfiniteComponent hu, a.val ∈ β → v a = 0) ∧
      z.val ∈ β ∧ (componentGraph (uniqueInfiniteComponent hu)).Adj z x ∧ v x ≠ 0 := by
    intro k
    obtain ⟨y, w, γ, -, hy, hw, hsupp⟩ := hpath k
    have hyE : y.val ∈ E := hcube (o k) (Finset.mem_image_of_mem _ (Finset.mem_univ k)) _ hy
    obtain ⟨β, z, x, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      hFirst ω (uniqueInfiniteComponent hu) v E y w γ hyE hw hE0 hE1
    refine ⟨β, z, x, h1, fun s hs => ?_, h3, h4, h5, h6, h7, h8⟩
    obtain ⟨c, hc, rfl⟩ := h2 s hs
    exact hsupp c hc
  choose β z x hβ hbox hEβ hadj hβ0 hz hzx hx using hcut
  have hββ : Pairwise fun k l => Disjoint (β k) (β l) := by
    intro k l hkl
    refine Finset.disjoint_left.mpr fun s hsk hsl => ?_
    exact eq_of_mem_far_cubes (by omega) (hfar k l hkl) (hbox k s hsk) (hbox l s hsl)
  obtain ⟨hsrc, n, P, σ, hP, hn⟩ := hSign hSource ω hu v hfin
  exact hCount hTriple ω (uniqueInfiniteComponent hu) v n P σ hP hsrc hn E hE hE0 r β z x
    hβ hEβ hββ hadj hβ0 hz hzx hx

end RigidityZeroSets

#print axioms RigidityZeroSets.pathCountOfParts_holds
