import IntegerRigidity.CutT
import LatticeProb.Network.Dirichlet

/-!
The bridge is a gadget and forces divisibility. All but one clause are the properties of the
bridge. The remaining one, that no other boundary vertex carries an edge, comes from the harmonic
extension of the indicator of that vertex and the maximum principle.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace IntegerRigidity.CutT

open LatticeProb.Percolation LatticeProb.Network

variable {d : ℕ}

private lemma no_other_end (K : ℕ) (A C : Vertex d) (R₀ : ℕ) (W : SimpleGraph (Vertex d))
    (hA : A ∉ innerCube (0 : Vertex d) K)
    (hle : W ≤ nearestNeighborGraph d)
    (hedge : ∀ x y, W.Adj x y → x ∈ cube 0 K ∧ y ∈ cube 0 K ∧
      (x ∈ innerCube 0 K ∨ y ∈ innerCube 0 K))
    (hreach : ∀ x y, W.Adj x y → W.Reachable A x)
    (hresp : ∀ u : Vertex d → ℝ, (∀ x ∈ innerCube (0 : Vertex d) K, flux W u x = 0) →
      ∀ x ∈ cube (0 : Vertex d) K, x ∉ innerCube (0 : Vertex d) K →
        flux W u x = if x = A then (u A - u C) / R₀ else if x = C then (u C - u A) / R₀ else 0)
    (b y₁ : Vertex d) (hby : W.Adj b y₁) (hb : b ∉ innerCube (0 : Vertex d) K)
    (hbA : b ≠ A) (hbC : b ≠ C) : False := by
  classical
  haveI : W.LocallyFinite := fun v =>
    (((nearestNeighborGraph d).neighborSet v).toFinite.subset fun w hw => hle hw).fintype
  have hflux : ∀ (u : Vertex d → ℝ) (x : Vertex d),
      flux W u x = ∑ y ∈ W.neighborFinset x, (u x - u y) := by
    intro u x
    unfold flux
    rw [← finsum_mem_coe_finset, SimpleGraph.coe_neighborFinset]
  set c : Vertex d → Vertex d → ℝ := fun x y => if W.Adj x y then 1 else 0 with hcdef
  have hc : IsCond W c := by
    refine ⟨fun x y => ?_, fun x y h => ?_, fun x y h => ?_⟩
    · simp only [hcdef, W.adj_comm]
    · simp [hcdef, h]
    · simp [hcdef, h]
  have hlap : ∀ (f : Vertex d → ℝ) (x : Vertex d), netLaplacian W c f x = -flux W f x := by
    intro f x
    rw [hflux, ← Finset.sum_neg_distrib]
    unfold netLaplacian
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [SimpleGraph.mem_neighborFinset] at hy
    simp only [hcdef, if_pos hy]
    ring
  -- the inner vertices which are joined to `A`
  have hfin : (innerCube (0 : Vertex d) K).Finite := by
    refine (Fintype.piFinset fun _ : Fin d =>
      Finset.Icc (-(K : ℤ)) (K : ℤ)).finite_toSet.subset fun v hv => ?_
    refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_)
    have h : |v i - 0| < (K : ℤ) := hv i
    rw [sub_zero] at h
    exact abs_le.1 h.le
  set In : Finset (Vertex d) := hfin.toFinset.filter fun v => W.Reachable A v with hIn
  have hInmem : ∀ v, v ∈ In ↔ v ∈ innerCube (0 : Vertex d) K ∧ W.Reachable A v := by
    intro v
    rw [hIn, Finset.mem_filter, Set.Finite.mem_toFinset]
  have hAIn : A ∉ In := fun h => hA ((hInmem A).1 h).1
  have haccess : BoundaryAccessible W In := fun v hv =>
    ⟨A, hAIn, ((hInmem v).1 hv).2.symm⟩
  set g : Vertex d → ℝ := fun v => if v = b then 1 else 0 with hg
  obtain ⟨u, ⟨hsol, hoff⟩, -⟩ := existsUnique_dirichlet hc In haccess g
  have hbIn : b ∉ In := fun h => hb ((hInmem b).1 h).1
  have hub : u b = 1 := by
    rw [hoff b hbIn]
    simp [hg]
  have hle1 : ∀ v, u v ≤ 1 := by
    refine subharmonic_maximum_principle hc In haccess u 1 (fun v hv => (hsol v hv).ge) ?_
    intro v hv
    rw [hoff v hv]
    simp only [hg]
    split_ifs <;> norm_num
  have hbreach : W.Reachable A b := hreach b y₁ hby
  have huharm : ∀ z ∈ innerCube (0 : Vertex d) K, flux W u z = 0 := by
    intro z hz
    by_cases hzIn : z ∈ In
    · have h := hsol z hzIn
      rw [hlap] at h
      linarith
    · rw [hflux]
      refine Finset.sum_eq_zero fun y hy => ?_
      rw [SimpleGraph.mem_neighborFinset] at hy
      have hzr : ¬ W.Reachable A z := fun h => hzIn ((hInmem z).2 ⟨hz, h⟩)
      have hyr : ¬ W.Reachable A y := fun h => hzr (h.trans hy.symm.reachable)
      have hyIn : y ∉ In := fun h => hyr ((hInmem y).1 h).2
      have hzb : z ≠ b := fun h => hb (h ▸ hz)
      have hyb : y ≠ b := fun h => hyr (h ▸ hbreach)
      rw [hoff z hzIn, hoff y hyIn]
      simp [hg, hzb, hyb]
  -- the response at `b` vanishes, so `u` is 1 at every neighbour of `b`
  have hinner : ∀ y, W.Adj b y → y ∈ innerCube (0 : Vertex d) K := fun y hy =>
    (hedge b y hy).2.2.resolve_left hb
  have hzero : flux W u b = 0 := by
    rw [hresp u huharm b (hedge b y₁ hby).1 hb, if_neg hbA, if_neg hbC]
  have hnb : ∀ y, W.Adj b y → u y = 1 := by
    intro y hy
    rw [hflux] at hzero
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => by
      rw [hub]; linarith [hle1 z]).1 hzero y ((W.mem_neighborFinset b y).2 hy)
    rw [hub] at h
    linarith
  -- a path from `b` to `A` leaves `b` once, and then `u = 1` travels along it to `A`
  have hwalk : ∀ (z : Vertex d) (q : W.Walk z A), b ∉ q.support → u z = 1 → False := by
    have key : ∀ (z w : Vertex d) (q : W.Walk z w), w = A → b ∉ q.support → u z = 1 → False := by
      intro z w q
      induction q with
      | nil =>
        rintro rfl _ hu
        rw [hoff _ hAIn] at hu
        simp only [hg, if_neg hbA.symm] at hu
        exact zero_ne_one hu
      | @cons z z' w h q ih =>
        intro hw hbq hu
        rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hbq
        have hzr : W.Reachable A z := by
          rw [← hw]
          exact (SimpleGraph.Walk.cons h q).reachable.symm
        have hzIn : z ∈ In := by
          by_contra hzIn
          rw [hoff z hzIn] at hu
          simp only [hg, if_neg (Ne.symm hbq.1)] at hu
          exact zero_ne_one hu
        have hf := huharm z ((hInmem z).1 hzIn).1
        rw [hflux] at hf
        have h' := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => by
          rw [hu]; linarith [hle1 t]).1 hf z' ((W.mem_neighborFinset z z').2 h)
        exact ih hw hbq.2 (by linarith)
    exact fun z q => key z A q rfl
  obtain ⟨p, hp⟩ := hbreach.symm.exists_isPath
  cases p with
  | nil => exact hbA rfl
  | @cons _ y _ h q =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    exact hwalk y q hp.2 (hnb y h)

theorem bridgeGadget_holds : BridgeGadgetStatement := by
  intro d K A C R₀ n W q _ hA _ hW hq hqn h480
  obtain ⟨hle, hedge, hreach, hresp, hdiv⟩ := hW
  refine ⟨⟨hle, fun x y h => hedge x y h, hresp, fun x y h hx => ?_⟩, fun u hu => ?_⟩
  · by_contra hne
    rw [not_or] at hne
    exact no_other_end K A C R₀ W hA hle hedge hreach hresp x y h hx hne.1 hne.2
  · obtain ⟨I, hI, hnI⟩ := hdiv u hu
    have hq480 : (q : ℤ) ∣ 480 * I := (Int.natCast_dvd_natCast.2 hqn).trans hnI
    have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
    rcases hqZ.dvd_or_dvd hq480 with h | h
    · have := Int.le_of_dvd (by norm_num) h
      omega
    · rw [hI]
      exact h.mul_left _

end IntegerRigidity.CutT
