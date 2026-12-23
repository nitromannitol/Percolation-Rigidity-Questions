import RigidityZeroSets.Contour
/-
Part of the planar case of Problem 1.7 of Bou-Rabee, Cooperman and Dario: in dimension two the
printed statement is false.

Here: the contour around the support of a function, from the properties of the set of tiles near
the support, of the unbounded component of its complement and of the edges between the two. A
connected set takes every value between two of its coordinates, so its width in either direction
is at most half the number of boundary edges.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical

namespace RigidityZeroSets

open LatticeProb.Percolation

private lemma abs_coord_le_of_adj {x y : Vertex 2} (h : grid.Adj x y) (k : Fin 2) :
    |x k - y k| ≤ 1 := by
  have h' : (openGraph (d := 2) (fun _ => true)).Adj x y := h
  obtain ⟨hn, -⟩ := h'
  have h1 := lattice_adj_iff_l1Dist.mp hn
  rw [latticeL1Dist, Fin.sum_univ_two] at h1
  have := abs_nonneg (x 0 - y 0)
  have := abs_nonneg (x 1 - y 1)
  fin_cases k
  · show |x 0 - y 0| ≤ 1
    omega
  · show |x 1 - y 1| ≤ 1
    omega

/-- A connected set takes every value between two of its coordinates. -/
theorem coordinatesFill_holds : CoordinatesFill := by
  intro N hN hconn k a ha b hb
  have key : ∀ z : N, Relation.ReflTransGen (grid.induce N).Adj ⟨a, ha⟩ z →
      ∀ c ∈ Finset.uIcc (a k) (z.val k), ∃ x ∈ N, x k = c := by
    intro z hz
    induction hz with
    | refl =>
      intro c hc
      rw [Finset.uIcc_self, Finset.mem_singleton] at hc
      exact ⟨a, ha, hc.symm⟩
    | @tail u w _ huw ih =>
      intro c hc
      by_cases hcw : c = w.val k
      · exact ⟨w.val, w.property, hcw.symm⟩
      refine ih c ?_
      have h1 := abs_le.mp (abs_coord_le_of_adj (show grid.Adj u.val w.val from huw) k)
      rw [Finset.mem_uIcc] at hc ⊢
      omega
  have hreach := key ⟨b, hb⟩ ((SimpleGraph.reachable_iff_reflTransGen _ _).mp
    (hconn.preconnected ⟨a, ha⟩ ⟨b, hb⟩))
  have hsub : (↑(Finset.uIcc (a k) (b k)) : Set ℤ) ⊆ (fun x : Vertex 2 => x k) '' N :=
    fun c hc => hreach c hc
  have h := Set.ncard_le_ncard hsub (hN.image _)
  rw [Set.ncard_coe_finset, Int.card_uIcc] at h
  rw [abs_sub_comm, Int.abs_eq_natAbs]
  omega

/-- The two facts about the tile of a point. -/
theorem tileBounds_holds : TileBounds := by
  intro K hK x y k
  have hx : tileOf K x k = (x k + (K : ℤ) / 2) / (K : ℤ) := rfl
  have hy : tileOf K y k = (y k + (K : ℤ) / 2) / (K : ℤ) := rfl
  have hK0 : (0 : ℤ) < K := by omega
  have ex := Int.mul_ediv_add_emod (x k + (K : ℤ) / 2) K
  have ey := Int.mul_ediv_add_emod (y k + (K : ℤ) / 2) K
  rw [← hx] at ex
  rw [← hy] at ey
  have x0 := Int.emod_nonneg (x k + (K : ℤ) / 2) hK0.ne'
  have x1 := Int.emod_lt_of_pos (x k + (K : ℤ) / 2) hK0
  have y0 := Int.emod_nonneg (y k + (K : ℤ) / 2) hK0.ne'
  have y1 := Int.emod_lt_of_pos (y k + (K : ℤ) / 2) hK0
  set rx := (x k + (K : ℤ) / 2) % (K : ℤ) with hrx
  set ry := (y k + (K : ℤ) / 2) % (K : ℤ) with hry
  constructor
  · have e : x k - y k = (K : ℤ) * (tileOf K x k - tileOf K y k) + (rx - ry) := by
      rw [mul_sub]
      omega
    have h1 : |rx - ry| ≤ (K : ℤ) - 1 := abs_le.mpr ⟨by omega, by omega⟩
    have h2 := abs_add_le ((K : ℤ) * (tileOf K x k - tileOf K y k)) (rx - ry)
    rw [← e, abs_mul, abs_of_pos hK0] at h2
    omega
  · have e : (K : ℤ) * tileOf K x k = x k + ((K : ℤ) / 2 - rx) := by omega
    have h1 : |(K : ℤ) / 2 - rx| ≤ (K : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have h2 := abs_add_le (x k) ((K : ℤ) / 2 - rx)
    rw [← e, abs_mul, abs_of_pos hK0] at h2
    omega

/-- The contour around the support, from its parts. -/
theorem contourAssembly_holds : ContourAssembly := by
  intro hnear hout hedges hlines hfill htile hBC hSQ K hK _ S hS hconn D hD hclose
  obtain ⟨x₀, hx₀, hx₀D⟩ := hclose
  obtain ⟨hNfin, hNconn⟩ := hnear K hK S hS hconn ⟨x₀, hx₀⟩
  have htileN : ∀ x ∈ S, tileOf K x ∈ nearTiles K S := fun x hx =>
    ⟨x, hx, by simp [linf]⟩
  obtain ⟨F, R, hdisj, hFconn, hclosed, hNR, hFout⟩ := hout _ hNfin
  obtain ⟨hEfin, hEconn⟩ := hedges hBC hSQ _ F hNfin hNconn hFconn hdisj.symm hclosed
  have h2 := hlines _ F hNfin hclosed R hNR hFout hEfin
  set Γ := hEfin.toFinset with hΓ
  have hcard : (boundaryEdges (nearTiles K S) F).ncard = Γ.card :=
    Set.ncard_eq_toFinset_card _ hEfin
  -- the difference of two tiles is less than half the number of edges
  have hwidth : ∀ (k : Fin 2), ∀ u ∈ nearTiles K S, ∀ w ∈ nearTiles K S,
      2 * (|u k - w k| + 1) ≤ (Γ.card : ℤ) := by
    intro k u hu w hw
    have h3 := hfill _ hNfin hNconn k u hu w hw
    have h4 := (h2 k).1
    rw [hcard] at h4
    omega
  have hDs : D ≤ K * Γ.card := by
    obtain ⟨a, ha, b, hb, hab⟩ := hD.1
    obtain ⟨k, hk⟩ : ∃ k : Fin 2, |a k - b k| = (D : ℤ) := by
      unfold linf at hab
      rcases max_choice |a 0 - b 0| |a 1 - b 1| with h | h
      · exact ⟨0, h.symm.trans hab⟩
      · exact ⟨1, h.symm.trans hab⟩
    have h3 := (htile K hK a b k).1
    have h4 := hwidth k _ (htileN a ha) _ (htileN b hb)
    have h5 := abs_nonneg (tileOf K a k - tileOf K b k)
    have h6 : (K : ℤ) * (|tileOf K a k - tileOf K b k| + 1) ≤ K * Γ.card :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    rw [mul_add, mul_one] at h6
    have h7 : (D : ℤ) ≤ (K : ℤ) * Γ.card := by omega
    exact_mod_cast h7
  refine ⟨F, Γ, hdisj, hFconn, ?_, ?_, hDs, ?_⟩
  · intro g hg
    obtain ⟨i, hi, o, ho, hadj, rfl⟩ := hEfin.mem_toFinset.mp hg
    exact ⟨i, o, rfl, hadj, hi, ho⟩
  · rw [hΓ, hEfin.coe_toFinset]
    exact hEconn
  -- an edge near the origin
  set t := tileOf K x₀ with ht
  have htN : t ∈ nearTiles K S := htileN x₀ hx₀
  obtain ⟨i, hiN, hi0, g, hg, hig⟩ := (h2 0).2 t htN
  refine ⟨g, hEfin.mem_toFinset.mpr hg, i, hig, ?_⟩
  have htk : ∀ k : Fin 2, |t k| ≤ 10 * (Γ.card : ℤ) + 1 := by
    intro k
    have h3 := (htile K hK x₀ x₀ k).2
    have h4 : |x₀ k| ≤ 10 * (D : ℤ) := by
      refine le_trans ?_ hx₀D
      unfold linf
      fin_cases k
      · exact le_max_of_le_left (by simp)
      · exact le_max_of_le_right (by simp)
    have h5 : (D : ℤ) ≤ (K : ℤ) * Γ.card := by exact_mod_cast hDs
    have h6 : (K : ℤ) * |t k| ≤ (K : ℤ) * (10 * (Γ.card : ℤ) + 1) := by
      have e : (K : ℤ) * (10 * (Γ.card : ℤ) + 1) = 10 * ((K : ℤ) * Γ.card) + K := by ring
      rw [e, ht]
      omega
    exact le_of_mul_le_mul_left h6 (by omega)
  have h3 := hwidth 1 i hiN t htN
  have h4 := htk 0
  have h5 := htk 1
  have h6 := abs_nonneg (i 1 - t 1)
  have h7 : |i 1| ≤ |t 1| + |i 1 - t 1| := by
    have := abs_add_le (t 1) (i 1 - t 1)
    rwa [add_sub_cancel] at this
  unfold linf
  simp only [Pi.zero_apply, zero_sub, abs_neg]
  rw [hi0]
  exact max_le (by omega) (by omega)

/-- The contour around the support of a function. -/
theorem contourAroundSupport_holds : ContourAroundSupport :=
  contourAssembly_holds nearTilesConnected_holds outerComponent_holds
    boundaryEdgesConnected_holds twoEdgesPerLine_holds coordinatesFill_holds tileBounds_holds

end RigidityZeroSets
