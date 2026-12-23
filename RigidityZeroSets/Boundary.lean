/-
The edge boundary between a connected set `N` and a connected component `F` of its complement is
connected, two edges being neighbours when they lie on one unit square.

The closed walk that crosses from `N` to `F` at one boundary edge and comes back at another one is,
modulo two, a sum of unit squares. A unit square meets the class of the first edge in an even
number of edges, so the class meets the walk evenly and contains the second edge.
-/
import RigidityZeroSets.Pieces

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical

namespace RigidityZeroSets

open LatticeProb.Percolation

/-- The pairs with one end in `N` and one in `F`. -/
def crossEdges (N F : Set (Vertex 2)) : Set (Sym2 (Vertex 2)) :=
  {e | ∃ a ∈ N, ∃ b ∈ F, e = s(a, b)}

/-- **B4a**: a unit square has an even number of edges between `N` and `F`. -/
def SquareBoundaryEven : Prop :=
  ∀ N F : Set (Vertex 2), Disjoint N F → (∀ x ∈ F, ∀ y, grid.Adj x y → y ∉ F → y ∈ N) →
    ∀ c : Vertex 2, Even ((unitSquare c).filter fun e => e ∈ crossEdges N F).card

/-- **B4b**: two edges of one unit square are neighbours. -/
def SquareEdgesAdj : Prop :=
  ∀ c : Vertex 2, ∀ e ∈ unitSquare c, ∀ e' ∈ unitSquare c, e ≠ e' → coarseGraph.Adj e e'

/-- **B4c**: an even edge set whose only edges between `N` and `F` are the two given ones
(the edges traversed an odd number of times by a closed walk through `N` and `F`). -/
def CrossingCycle : Prop :=
  ∀ N F : Set (Vertex 2), (grid.induce N).Connected → (grid.induce F).Connected → Disjoint N F →
    ∀ x y x' y' : Vertex 2, x ∈ N → y ∈ F → grid.Adj x y → x' ∈ N → y' ∈ F → grid.Adj x' y' →
    s(x, y) ≠ s(x', y') →
    ∃ (a b : Vertex 2) (Z : Finset (Sym2 (Vertex 2))), IsEvenSet (gridOn (rect a b)) Z ∧
      ∀ e ∈ crossEdges N F, (e ∈ Z ↔ e = s(x, y) ∨ e = s(x', y'))

/-- The assembly: with A1, the class of `s(x, y)` meets `Z` in an even number of edges. -/
def BoundaryConnectedOfParts : Prop :=
  SquareBoundaryEven → SquareEdgesAdj → CrossingCycle → BoundaryConnected

/-! ## The unit square -/

private def corner (c : Vertex 2) (s t : ℤ) : Vertex 2 := ![c 0 + s, c 1 + t]

private lemma corner_eq_iff (c : Vertex 2) (s t s' t' : ℤ) :
    corner c s t = corner c s' t' ↔ s = s' ∧ t = t' := by
  unfold corner
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    omega
  · rintro ⟨rfl, rfl⟩; rfl

private lemma unitSquare_corners (c : Vertex 2) : unitSquare c =
    {s(corner c 0 0, corner c 1 0), s(corner c 1 0, corner c 1 1),
      s(corner c 0 1, corner c 1 1), s(corner c 0 0, corner c 0 1)} := by
  have h00 : c = corner c 0 0 := by funext i; fin_cases i <;> simp [corner]
  have h10 : c + ![1, 0] = corner c 1 0 := by funext i; fin_cases i <;> simp [corner]
  have h01 : c + ![0, 1] = corner c 0 1 := by funext i; fin_cases i <;> simp [corner]
  have h11 : c + ![1, 1] = corner c 1 1 := by funext i; fin_cases i <;> simp [corner]
  unfold unitSquare
  rw [h10, h01, h11, ← h00]

private lemma grid_adj_corner (c : Vertex 2) (s t s' t' : ℤ)
    (h : (s' = s + 1 ∧ t' = t) ∨ (s' = s ∧ t' = t + 1)) :
    grid.Adj (corner c s t) (corner c s' t') := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨⟨0, Or.inl ?_⟩, rfl⟩
    funext i; fin_cases i <;> simp [corner, LatticeProb.unit] <;> omega
  · refine ⟨⟨1, Or.inl ?_⟩, rfl⟩
    funext i; fin_cases i <;> simp [corner, LatticeProb.unit] <;> omega

theorem squareBoundaryEven_holds : SquareBoundaryEven := by
  intro N F hd hbd c
  have key : ∀ u v : Vertex 2, grid.Adj u v →
      (s(u, v) ∈ crossEdges N F ↔ ¬(u ∈ F ↔ v ∈ F)) := by
    intro u v huv
    constructor
    · rintro ⟨a, ha, b, hb, h⟩ hiff
      have haF : a ∉ F := Set.disjoint_left.mp hd ha
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact haF (hiff.mpr hb)
      · exact haF (hiff.mp hb)
    · intro h
      by_cases hu : u ∈ F
      · have hv : v ∉ F := fun hv => h ⟨fun _ => hv, fun _ => hu⟩
        exact ⟨v, hbd u hu v huv hv, u, hu, Sym2.eq_swap⟩
      · have hv : v ∈ F := by
          by_contra hv
          exact h ⟨fun hu' => absurd hu' hu, fun hv' => absurd hv' hv⟩
        exact ⟨u, hbd v hv u huv.symm hu, v, hv, rfl⟩
  have h1 := key _ _ (grid_adj_corner c 0 0 1 0 (by omega))
  have h2 := key _ _ (grid_adj_corner c 1 0 1 1 (by omega))
  have h3 := key _ _ (grid_adj_corner c 0 1 1 1 (by omega))
  have h4 := key _ _ (grid_adj_corner c 0 0 0 1 (by omega))
  rw [unitSquare_corners, Finset.card_filter, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_insert, Finset.sum_singleton]
  · simp only [h1, h2, h3, h4]
    by_cases a : corner c 0 0 ∈ F <;> by_cases b : corner c 1 0 ∈ F <;>
      by_cases d : corner c 1 1 ∈ F <;> by_cases e : corner c 0 1 ∈ F <;>
      simp [a, b, d, e, Nat.even_iff]
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, corner_eq_iff]
    omega

theorem squareEdgesAdj_holds : SquareEdgesAdj := by
  intro c e he e' he' hne
  have hgrid : ∀ g ∈ unitSquare c, g ∈ grid.edgeSet := by
    intro g hg
    rw [unitSquare_corners] at hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      exact (SimpleGraph.mem_edgeSet _).mpr (grid_adj_corner c _ _ _ _ (by omega))
  have hnear : ∀ g ∈ unitSquare c, ∀ a ∈ g,
      (c 0 ≤ a 0 ∧ a 0 ≤ c 0 + 1) ∧ c 1 ≤ a 1 ∧ a 1 ≤ c 1 + 1 := by
    intro g hg a ha
    rw [unitSquare_corners] at hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      rcases Sym2.mem_iff.mp ha with rfl | rfl <;>
      simp [corner]
  refine ⟨hne, hgrid e he, hgrid e' he', fun a ha b hb => ?_⟩
  have h1 := hnear e he a ha
  have h2 := hnear e' he' b hb
  unfold linf
  refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩) <;> omega

/-! ## The closed walk -/

/-- The number of edges of a walk at a point is odd exactly when the point is one of two different
ends. -/
private lemma odd_countP_edges {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (a : V) :
    Odd (p.edges.countP fun e => decide (a ∈ e)) ↔ ¬(a = u ↔ a = v) := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    have huw : u ≠ w := h.ne
    rw [SimpleGraph.Walk.edges_cons, List.countP_cons]
    by_cases hu : a = u
    · have hw : a ≠ w := fun hw => huw (hu.symm.trans hw)
      have hm : decide (a ∈ s(u, w)) = true := by simp [hu]
      rw [if_pos hm, Nat.odd_add_one, ih]
      tauto
    · by_cases hw : a = w
      · have hm : decide (a ∈ s(u, w)) = true := by simp [hw]
        rw [if_pos hm, Nat.odd_add_one, ih]
        tauto
      · have hm : ¬decide (a ∈ s(u, w)) = true := by simp [hu, hw]
        rw [if_neg hm, add_zero, ih]
        tauto

/-- A walk in an induced subgraph, seen in the grid. -/
private lemma exists_walk_in (F : Set (Vertex 2)) (h : (grid.induce F).Connected)
    (y y' : Vertex 2) (hy : y ∈ F) (hy' : y' ∈ F) :
    ∃ q : grid.Walk y y', ∀ e ∈ q.edges, ∀ z ∈ e, z ∈ F := by
  have key : ∀ (u v : F) (p : (grid.induce F).Walk u v),
      ∃ q : grid.Walk u.val v.val, ∀ z ∈ q.support, z ∈ F := by
    intro u v p
    induction p with
    | @nil u =>
      refine ⟨.nil, fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ u.property
    | @cons u w v h p ih =>
      obtain ⟨q, hq⟩ := ih
      have h' : grid.Adj u.val w.val := h
      refine ⟨.cons h' q, fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact u.property
      · exact hq z hz
  obtain ⟨p⟩ := h.preconnected ⟨y, hy⟩ ⟨y', hy'⟩
  obtain ⟨q, hq⟩ := key _ _ p
  refine ⟨q, fun e he z hz => hq z ?_⟩
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact q.fst_mem_support_of_mem_edges he
    · exact q.snd_mem_support_of_mem_edges he

theorem crossingCycle_holds : CrossingCycle := by
  intro N F hN hF hd x y x' y' hx hy hxy hx' hy' hxy' hne
  obtain ⟨q, hq⟩ := exists_walk_in F hF y y' hy hy'
  obtain ⟨r, hr⟩ := exists_walk_in N hN x' x hx' hx
  set w : grid.Walk x x := .cons hxy (q.append (.cons hxy'.symm r)) with hw
  have hwe : w.edges = s(x, y) :: (q.edges ++ s(y', x') :: r.edges) := by
    rw [hw, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_append,
      SimpleGraph.Walk.edges_cons]
  set Z : Finset (Sym2 (Vertex 2)) := w.edges.toFinset.filter fun e => Odd (w.edges.count e)
    with hZ
  have hne' : w.support.toFinset.Nonempty := ⟨x, List.mem_toFinset.mpr w.start_mem_support⟩
  set a : Vertex 2 := fun i => (w.support.toFinset.image fun z => z i).min' (hne'.image _) with ha
  set b : Vertex 2 := fun i => (w.support.toFinset.image fun z => z i).max' (hne'.image _) with hb
  have hbox : ∀ z ∈ w.support, z ∈ rect a b := by
    intro z hz
    have hm : ∀ i : Fin 2, z i ∈ w.support.toFinset.image fun z => z i := fun i =>
      Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hz)
    exact ⟨Finset.min'_le _ _ (hm 0), Finset.le_max' _ _ (hm 0), Finset.min'_le _ _ (hm 1),
      Finset.le_max' _ _ (hm 1)⟩
  refine ⟨a, b, Z, ⟨fun e he => ?_, fun z => ?_⟩, fun e he => ?_⟩
  · have hew : e ∈ w.edges := List.mem_toFinset.mp (Finset.mem_filter.mp he).1
    induction e using Sym2.ind with
    | _ u v =>
      exact (SimpleGraph.mem_edgeSet _).mpr ⟨w.adj_of_mem_edges hew,
        hbox u (w.fst_mem_support_of_mem_edges hew), hbox v (w.snd_mem_support_of_mem_edges hew)⟩
  · have hsum : (w.edges.countP fun e => decide (z ∈ e))
        = ∑ e ∈ w.edges.toFinset.filter (fun e => z ∈ e), w.edges.count e := by
      rw [List.countP_eq_length_filter,
        ← List.sum_toFinset_count_eq_length (w.edges.filter fun e => decide (z ∈ e)),
        List.toFinset_filter]
      refine Finset.sum_congr (Finset.filter_congr fun e _ => by simp) fun e he => ?_
      rw [List.count_filter]
      simpa using (Finset.mem_filter.mp he).2
    have heven : ¬Odd (w.edges.countP fun e => decide (z ∈ e)) := by
      rw [odd_countP_edges]
      simp
    rw [hsum, Finset.odd_sum_iff_odd_card_odd, Nat.not_odd_iff_even] at heven
    convert heven using 2
    ext e
    simp only [hZ, Finset.mem_filter]
    tauto
  · obtain ⟨u, hu, v, hv, rfl⟩ := he
    have huF : u ∉ F := Set.disjoint_left.mp hd hu
    have hvN : v ∉ N := Set.disjoint_right.mp hd hv
    have hq0 : q.edges.count s(u, v) = 0 :=
      List.count_eq_zero.mpr fun h => huF (hq _ h u (Sym2.mem_mk_left _ _))
    have hr0 : r.edges.count s(u, v) = 0 :=
      List.count_eq_zero.mpr fun h => hvN (hr _ h v (Sym2.mem_mk_right _ _))
    have hcount : w.edges.count s(u, v)
        = (if s(x, y) = s(u, v) then 1 else 0) + (if s(x', y') = s(u, v) then 1 else 0) := by
      have hsw : s(y', x') = s(x', y') := Sym2.eq_swap
      rw [hwe, List.count_cons, List.count_append, List.count_cons, hq0, hr0, hsw]
      simp only [beq_iff_eq]
      omega
    rw [hZ, Finset.mem_filter, List.mem_toFinset, ← List.count_pos_iff, hcount]
    by_cases h1 : s(x, y) = s(u, v)
    · have h2 : ¬s(x', y') = s(u, v) := fun h2 => hne (h1.trans h2.symm)
      rw [if_pos h1, if_neg h2]
      exact ⟨fun _ => Or.inl h1.symm, fun _ => ⟨by omega, odd_one⟩⟩
    · by_cases h2 : s(x', y') = s(u, v)
      · rw [if_neg h1, if_pos h2]
        exact ⟨fun _ => Or.inr h2.symm, fun _ => ⟨by omega, by simp⟩⟩
      · rw [if_neg h1, if_neg h2]
        constructor
        · intro h
          omega
        · rintro (h | h)
          · exact absurd h.symm h1
          · exact absurd h.symm h2

/-! ## The assembly -/

theorem boundaryConnectedOfParts_holds : BoundaryConnectedOfParts := by
  intro hA hB hC hspan N F hN hF hd hbd x y x' y' hx hy hxy hx' hy' hxy'
  set R : Sym2 (Vertex 2) → Sym2 (Vertex 2) → Prop := Relation.ReflTransGen
    (fun g g' : Sym2 (Vertex 2) => coarseGraph.Adj g g' ∧ ∃ a ∈ N, ∃ b ∈ F, g' = s(a, b))
    with hR
  change R s(x, y) s(x', y')
  by_cases hsame : s(x, y) = s(x', y')
  · rw [hsame]
  obtain ⟨a, b, Z, hZ, hZc⟩ := hC N F hN hF hd x y x' y' hx hy hxy hx' hy' hxy' hsame
  obtain ⟨I, -, hIZ⟩ := hspan a b Z hZ
  set A : Sym2 (Vertex 2) → Prop := fun e => e ∈ crossEdges N F ∧ R s(x, y) e with hAdef
  -- every unit square has an even number of edges in the class
  have hsq : ∀ c : Vertex 2, Even ((unitSquare c).filter A).card := by
    intro c
    by_cases h : ∃ g ∈ unitSquare c, A g
    · obtain ⟨g, hg, hgA⟩ := h
      have : (unitSquare c).filter A = (unitSquare c).filter fun e => e ∈ crossEdges N F := by
        refine Finset.filter_congr fun e he => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
        by_cases heg : g = e
        · exact heg ▸ hgA.2
        · exact hgA.2.tail ⟨hB c g hg e he heg, h⟩
      rw [this]
      exact hA N F hd hbd c
    · rw [Finset.filter_eq_empty_iff.mpr fun g hg hgA => h ⟨g, hg, hgA⟩, Finset.card_empty]
      exact Even.zero
  -- so `Z` has an even number of edges in the class
  set T : Finset (Sym2 (Vertex 2)) := (I.biUnion unitSquare).filter A with hT
  have hsum : Even (∑ e ∈ T, (I.filter fun c => e ∈ unitSquare c).card) := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := I) (t := T) (fun (c : Vertex 2) (e : Sym2 (Vertex 2)) => e ∈ unitSquare c)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
    rw [← h]
    refine Finset.even_sum _ fun c hc => ?_
    have : (T.filter fun e => e ∈ unitSquare c) = (unitSquare c).filter A := by
      ext e
      simp only [hT, Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨⟨c, hc, h.1⟩, h.2⟩, h.1⟩⟩
    obtain ⟨k, hk⟩ := hsq c
    refine ⟨k, ?_⟩
    rw [← hk, ← this]
  have hZT : Z.filter A = T.filter fun e => Odd (I.filter fun c => e ∈ unitSquare c).card := by
    ext e
    rw [Finset.mem_filter, Finset.mem_filter, hT, Finset.mem_filter, hIZ]
    constructor
    · rintro ⟨hodd, hAe⟩
      refine ⟨⟨?_, hAe⟩, hodd⟩
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hodd.pos
      rw [Finset.mem_filter] at hc
      exact Finset.mem_biUnion.mpr ⟨c, hc.1, hc.2⟩
    · exact fun h => ⟨h.2, h.1.2⟩
  have heven : Even (Z.filter A).card := by
    rw [hZT, ← Finset.even_sum_iff_even_card_odd]
    exact hsum
  by_contra hno
  have h1 : s(x, y) ∈ crossEdges N F := ⟨x, hx, y, hy, rfl⟩
  have : Z.filter A = {s(x, y)} := by
    ext e
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨heZ, heA⟩
      rcases (hZc e heA.1).mp heZ with h | h
      · exact h
      · exact absurd (h ▸ heA.2) hno
    · rintro rfl
      exact ⟨(hZc _ h1).mpr (Or.inl rfl), h1, Relation.ReflTransGen.refl⟩
  rw [this, Finset.card_singleton] at heven
  exact Nat.not_even_one heven

end RigidityZeroSets
