/-
Part of the planar case of Problem 1.7 of Bou-Rabee, Cooperman and Dario: in dimension two the
printed statement is false.

Here: at a good tile next to the support there is a simple open path, inside the large square of
the tile, from a central square of a neighbouring tile to a point of the support.
-/
import RigidityZeroSets.Pieces

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical

namespace RigidityZeroSets

open LatticeProb.Percolation Rigidity.External

/-- A vertex of a walk of open edges inside `B` that ends in `B` lies in `B`. -/
private lemma mem_of_mem_support_openIn {ω : Configuration 2} {B : Set (Vertex 2)}
    {a b : Vertex 2} (p : (openIn ω B).Walk a b) (hb : b ∈ B) : ∀ z ∈ p.support, z ∈ B := by
  induction p with
  | nil =>
    intro z hz
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ hb
  | cons h q ih =>
    intro z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    exacts [h.2.1, ih hb z hz]

/-- A walk of open edges that ends in the component `C` is a walk of `C`. -/
private lemma walk_in_component {ω : Configuration 2} (C : OpenComponent ω) {B : Set (Vertex 2)}
    {a b : Vertex 2} (p : (openIn ω B).Walk a b) (hb : b ∈ C.supp) :
    ∃ (ha : a ∈ C.supp) (γ : (componentGraph C).Walk ⟨a, ha⟩ ⟨b, hb⟩),
      ∀ z ∈ γ.support, z.val ∈ p.support := by
  induction p with
  | nil =>
    refine ⟨hb, .nil, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    rw [hz]
    simp
  | @cons a c b h q ih =>
    obtain ⟨hc, γ, hγ⟩ := ih hb
    have hadj : (openGraph ω).Adj a c := h.1
    have ha : a ∈ C.supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hc ⊢
      rw [← hc]
      exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
    have hadj' : (componentGraph C).Adj ⟨a, ha⟩ ⟨c, hc⟩ := hadj
    refine ⟨ha, .cons hadj' γ, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons]
    rcases hz with rfl | hz
    exacts [Or.inl rfl, Or.inr (hγ z hz)]

/-- An open path that leaves `cubeAt c r` can be stopped at its first exit, which lies in any
set that contains `cubeAt c (r + 1)`. -/
private lemma reach_exit {ω : Configuration 2} {B : Set (Vertex 2)} (c : Vertex 2) (r : ℕ)
    (hB : cubeAt c (r + 1) ⊆ B) {a t : Vertex 2} (p : (openGraph ω).Walk a t)
    (ha : a ∈ cubeAt c r) (ht : t ∉ cubeAt c r) :
    ∃ x, (openIn ω B).Reachable a x ∧ x ∉ cubeAt c r := by
  induction p with
  | nil => exact absurd ha ht
  | @cons a m t h q ih =>
    have hstep : ∀ k, |m k - a k| ≤ 1 := by
      intro k
      obtain ⟨hn, -⟩ := h
      have h1 := lattice_adj_iff_l1Dist.mp hn
      rw [latticeL1Dist, Fin.sum_univ_two] at h1
      have h0 : 0 ≤ |a 0 - m 0| := abs_nonneg _
      have h0' : 0 ≤ |a 1 - m 1| := abs_nonneg _
      rw [abs_sub_comm]
      fin_cases k
      · change |a 0 - m 0| ≤ 1; linarith
      · change |a 1 - m 1| ≤ 1; linarith
    have haB : a ∈ B := hB fun k => by
      have := ha k
      push_cast
      omega
    have hmB : m ∈ B := hB fun k => by
      have h1 := hstep k
      have h2 := ha k
      have h3 := abs_sub_le (m k) (a k) (c k)
      push_cast
      omega
    have hadj : (openIn ω B).Adj a m := ⟨h, haB, hmB⟩
    by_cases hm : m ∈ cubeAt c r
    · obtain ⟨x, hx, hxc⟩ := ih hm ht
      exact ⟨x, hadj.reachable.trans hx, hxc⟩
    · exact ⟨m, hadj.reachable, hm⟩

theorem pathToSupport_holds : PathToSupport := by
  refine ⟨4, fun K hK _ ω hu v i o hio hi _ hgood => ?_⟩
  set C := uniqueInfiniteComponent hu with hC
  obtain ⟨s, ⟨w, hw, rfl⟩, hnear⟩ := hi
  set B : Set (Vertex 2) := cubeAt (tileCentre K i) (10 * K) with hB
  -- `w` is within `2 K` of the centre of the tile
  have hwi : ∀ k, |w.val k - tileCentre K i k| ≤ 2 * (K : ℤ) := by
    intro k
    have hK' : (0 : ℤ) < K := by exact_mod_cast (by omega : 0 < K)
    have h1 : |i k - tileOf K w.val k| ≤ 1 := by
      fin_cases k
      · exact le_trans (le_max_left _ _) hnear
      · exact le_trans (le_max_right _ _) hnear
    have h2 := Int.emod_add_mul_ediv (w.val k + (K : ℤ) / 2) K
    have h3 := Int.emod_nonneg (w.val k + (K : ℤ) / 2) hK'.ne'
    have h4 := Int.emod_lt_of_pos (w.val k + (K : ℤ) / 2) hK'
    have h5 : tileOf K w.val k = (w.val k + (K : ℤ) / 2) / K := rfl
    rw [← h5] at h2
    obtain ⟨h6, h7⟩ := abs_le.mp h1
    have h8 : (K : ℤ) * tileOf K w.val k ≤ K * i k + K := by
      have := mul_le_mul_of_nonneg_left (show tileOf K w.val k ≤ i k + 1 by omega) hK'.le
      rwa [mul_add, mul_one] at this
    have h9 : (K : ℤ) * i k - K ≤ K * tileOf K w.val k := by
      have := mul_le_mul_of_nonneg_left (show i k - 1 ≤ tileOf K w.val k by omega) hK'.le
      rwa [mul_sub, mul_one] at this
    simp only [tileCentre]
    exact abs_le.mpr ⟨by omega, by omega⟩
  -- an open path from `w` that leaves the square of radius `5 K`
  have hfin : (cubeAt (tileCentre K i) (5 * K)).Finite := by
    refine Set.Finite.subset (Set.Finite.pi fun k => Set.finite_Icc
      (tileCentre K i k - (5 * K : ℕ)) (tileCentre K i k + (5 * K : ℕ))) fun y hy k _ => ?_
    have := abs_le.mp (hy k)
    exact ⟨by omega, by omega⟩
  obtain ⟨t, htC, ht⟩ := (uniqueInfiniteComponent_infinite hu).exists_notMem_finset hfin.toFinset
    |>.imp fun t h => (⟨h.1, fun h' => h.2 (hfin.mem_toFinset.mpr h')⟩ :
      t ∈ C.supp ∧ t ∉ cubeAt (tileCentre K i) (5 * K))
  obtain ⟨p⟩ : (openGraph ω).Reachable w.val t :=
    SimpleGraph.ConnectedComponent.exact
      (((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp w.property).trans
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp htC).symm)
  have hw5 : w.val ∈ cubeAt (tileCentre K i) (5 * K) := fun k => by
    have := hwi k
    push_cast
    omega
  have hsub : cubeAt (tileCentre K i) (5 * K + 1) ⊆ B := fun y hy k => by
    have := hy k
    push_cast at this ⊢
    omega
  obtain ⟨x', hx', hx'out⟩ := reach_exit _ _ hsub p hw5 ht
  have hwB : w.val ∈ B := hsub fun k => by
    have := hw5 k
    push_cast at this ⊢
    omega
  have hlong : (K : ℤ) ≤ 5 * linf w.val x' := by
    obtain ⟨k, hk⟩ : ∃ k, ((5 * K : ℕ) : ℤ) < |x' k - tileCentre K i k| := by
      by_contra h
      push Not at h
      exact hx'out h
    have h1 := hwi k
    have h2 := abs_sub_le (x' k) (w.val k) (tileCentre K i k)
    have h3 : |w.val k - x' k| ≤ linf w.val x' := by
      fin_cases k
      · exact le_max_left _ _
      · exact le_max_right _ _
    rw [abs_sub_comm (x' k) (w.val k)] at h2
    push_cast at hk
    omega
  -- the open path across the central square of the outside tile
  obtain ⟨k, x, hx, y, hy, hxk, hyk, hxy⟩ := hgood.1 o hio
  have hcentre : cubeAt (tileCentre K o) (K / 4) ⊆ B := by
    intro z hz j
    have h1 := hz j
    have h2 : |tileCentre K o j - tileCentre K i j| ≤ (K : ℤ) := by
      have h3 : |o j - i j| ≤ 1 := by
        obtain ⟨⟨m, h | h⟩, -⟩ := hio
        · rw [h]
          by_cases hj : j = m <;> simp [LatticeProb.unit, hj]
        · rw [h]
          by_cases hj : j = m <;> simp [LatticeProb.unit, hj]
      simp only [tileCentre]
      rw [← mul_sub, abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_right (Int.natCast_nonneg _) h3
    have h4 := abs_sub_le (z j) (tileCentre K o j) (tileCentre K i j)
    have h5 : K / 4 + K ≤ 10 * K := by omega
    omega
  have hle : openIn ω (cubeAt (tileCentre K o) (K / 4)) ≤ openIn ω B :=
    fun _ _ h => ⟨h.1, hcentre h.2.1, hcentre h.2.2⟩
  have hxy' : (openIn ω B).Reachable x y := hxy.mono hle
  have hxylong : (K : ℤ) ≤ 5 * linf x y := by
    have h3 : |x k - y k| ≤ linf x y := by
      fin_cases k
      · exact le_max_left _ _
      · exact le_max_right _ _
    have h4 := neg_le_abs (x k - y k)
    omega
  -- the two paths are joined inside the large square
  have hjoin : (openIn ω B).Reachable x w.val :=
    (hgood.2 w.val x' x y hwB (hcentre hx) hx' hxy' hlong hxylong).symm
  obtain ⟨q⟩ := hjoin
  obtain ⟨hxC, γ, hγ⟩ := walk_in_component C q w.property
  refine ⟨⟨x, hxC⟩, w, γ.bypass, γ.bypass_isPath, hx, hw, fun z hz => ?_⟩
  exact mem_of_mem_support_openIn q hwB _ (hγ z (γ.support_bypass_subset_support hz))

end RigidityZeroSets

#print axioms RigidityZeroSets.pathToSupport_holds
