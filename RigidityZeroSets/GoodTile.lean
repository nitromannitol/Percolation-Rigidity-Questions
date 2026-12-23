import RigidityZeroSets.Pieces
/-
A piece of the answer to the planar case of Problem 1.7 of Bou-Rabee, Cooperman and Dario:
in dimension two the printed statement is false.

A well-connected square of radius `500 K` around the centre of a tile makes the tile good. The
central squares of the neighbouring tiles and the square of radius `10 K` are among the squares
which well-connectedness controls.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical

namespace RigidityZeroSets

open LatticeProb.Percolation Rigidity.External

/-- A step of the lattice moves every coordinate by at most one. -/
private lemma abs_sub_le_one_of_adj {x y : Vertex 2} (h : (nearestNeighborGraph 2).Adj x y)
    (k : Fin 2) : |y k - x k| ≤ 1 := by
  obtain ⟨i, hi | hi⟩ := h
  · rw [hi, Pi.add_apply, add_sub_cancel_left]
    unfold LatticeProb.unit
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  · rw [hi, Pi.add_apply, abs_sub_comm, add_sub_cancel_left]
    unfold LatticeProb.unit
    rw [Pi.single_apply]
    split_ifs <;> norm_num

/-- A walk in the open edges of a box is at least as long as the distance it covers. -/
private lemma abs_sub_le_length {ω : Configuration 2} {B : Set (Vertex 2)} {x y : Vertex 2}
    (p : (openIn ω B).Walk x y) (k : Fin 2) : |y k - x k| ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    obtain ⟨hnn, -⟩ := h.1
    have h1 := abs_sub_le_one_of_adj hnn k
    have h2 := abs_sub_le (c k) (b k) (a k)
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

/-- The open cluster in a box of a point of the box stays in the box. -/
private lemma mem_of_reachable {ω : Configuration 2} {B : Set (Vertex 2)} {a y : Vertex 2}
    (ha : a ∈ B) (h : (openIn ω B).Reachable a y) : y ∈ B := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ha
  | tail _ hab _ => exact hab.2.2

theorem goodOfWellConnected_holds : GoodOfWellConnected := by
  refine ⟨2000, fun K hK h4 ω i hwc => ?_⟩
  obtain ⟨-, -, hsub⟩ := hwc
  have hKr : (2000 : ℝ) ≤ K := by exact_mod_cast hK
  have hroot : (((500 * K : ℕ) : ℝ)) ^ (1 / (10 * ((2 : ℕ) : ℝ)) ^ 2) ≤ (K : ℝ) / 2 := by
    have h1 : (1 : ℝ) ≤ ((500 * K : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 500 * K by omega)
    refine (Real.rpow_le_rpow_of_exponent_le h1
      (show (1 / (10 * ((2 : ℕ) : ℝ)) ^ 2 : ℝ) ≤ 1 / 2 by norm_num)).trans ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity)]
    push_cast
    nlinarith
  -- every square of radius between `K / 4` and `50 K` centred near the tile is a good subcube
  have hgood : ∀ (j : Vertex 2) (M : ℕ), (∀ k, |j k - i k| ≤ 1) → K / 4 ≤ M → M ≤ 50 * K →
      IsGoodSubcube ω (tileCentre K j) M := by
    intro j M hj hlo hhi
    refine hsub (tileCentre K j) M ?_ ?_ ⟨tileCentre K j, ?_, ?_⟩
    · have h1 : ((K / 4 : ℕ) : ℝ) = (K : ℝ) / 4 := by
        rw [Nat.cast_div h4 (by norm_num)]
        norm_num
      have h2 : ((K / 4 : ℕ) : ℝ) ≤ M := by exact_mod_cast hlo
      linarith
    · have h1 : (M : ℝ) ≤ 50 * K := by exact_mod_cast hhi
      push_cast
      linarith
    · intro k
      simp
    · intro k
      have h : tileCentre K j k - tileCentre K i k = (K : ℤ) * (j k - i k) := by
        simp only [tileCentre]
        ring
      rw [h, abs_mul, Nat.abs_cast]
      have h1 := mul_le_mul_of_nonneg_left (hj k) (Int.natCast_nonneg K)
      push_cast
      omega
  refine ⟨fun j hj => ?_, ?_⟩
  · -- the central squares of the neighbours are crossed
    obtain ⟨hnn, -⟩ := hj
    obtain ⟨V, ⟨⟨a, ha, hV⟩, -⟩, hcross, -⟩ :=
      hgood j (K / 4) (abs_sub_le_one_of_adj hnn) le_rfl (by omega)
    obtain ⟨⟨y, hy, hy0⟩, ⟨z, hz, hz0⟩⟩ := hcross 0
    rw [hV] at hy hz
    exact ⟨0, y, mem_of_reachable ha hy, z, mem_of_reachable ha hz, hy0, hz0,
      hy.symm.trans hz⟩
  · -- long paths in the big square are joined
    obtain ⟨V, ⟨⟨a, -, hV⟩, -⟩, -, hlong⟩ :=
      hgood i (10 * K) (fun k => by simp) (by omega) (by omega)
    have hjoin : ∀ x x' : Vertex 2,
        (openIn ω (cubeAt (tileCentre K i) (10 * K))).Reachable x x' →
        (K : ℤ) ≤ 5 * linf x x' →
        (openIn ω (cubeAt (tileCentre K i) (10 * K))).Reachable a x := by
      intro x x' hxx' hfar
      obtain ⟨p, hp⟩ := hxx'.exists_isPath
      have hlen : linf x x' ≤ p.length := by
        unfold linf
        rw [abs_sub_comm (x 0), abs_sub_comm (x 1)]
        exact max_le (abs_sub_le_length p 0) (abs_sub_le_length p 1)
      obtain ⟨y, hy, hxy⟩ := hlong p.length (fun m => p.getVert m)
        (fun m n h => Fin.ext (hp.getVert_injOn (Nat.lt_succ_iff.mp m.isLt)
          (Nat.lt_succ_iff.mp n.isLt) h))
        (fun m => by
          simpa using p.adj_getVert_succ m.isLt)
        (by
          have h : K ≤ 5 * p.length := by omega
          have h' : (K : ℝ) ≤ 5 * p.length := by exact_mod_cast h
          have h'' : (0 : ℝ) ≤ p.length := Nat.cast_nonneg _
          push_cast
          linarith)
      rw [hV] at hy
      have h0 : p.getVert ((0 : Fin (p.length + 1)) : ℕ) = x := by simp
      rw [h0] at hxy
      exact hy.trans hxy.symm
    intro x x' y y' _ _ hxx' hyy' h1 h2
    exact (hjoin x x' hxx' h1).symm.trans (hjoin y y' hyy' h2)

end RigidityZeroSets

#print axioms RigidityZeroSets.goodOfWellConnected_holds
