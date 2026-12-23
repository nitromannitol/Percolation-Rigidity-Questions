/-
In a rectangle of the square grid every even edge set is a sum of unit squares.

The square with lower left corner `(x, y)` is taken if the set has an odd number of horizontal
edges from column `x` to column `x + 1` at height at most `y`.
-/
import RigidityZeroSets.Pieces

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical

namespace RigidityZeroSets

open LatticeProb.Percolation

/-! ## The edges of the grid -/

/-- The horizontal edge from `(x, y)`. -/
private def hEdge (x y : ℤ) : Sym2 (Vertex 2) := s(![x, y], ![x + 1, y])

/-- The vertical edge from `(x, y)`. -/
private def vEdge (x y : ℤ) : Sym2 (Vertex 2) := s(![x, y], ![x, y + 1])

private lemma vertex_eta (c : Vertex 2) : c = ![c 0, c 1] := by
  funext i; fin_cases i <;> rfl

private lemma vec_eq_iff (a b c d : ℤ) : (![a, b] : Vertex 2) = ![c, d] ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma hEdge_inj (a b c d : ℤ) : hEdge a b = hEdge c d ↔ a = c ∧ b = d := by
  unfold hEdge
  rw [Sym2.eq_iff, vec_eq_iff, vec_eq_iff, vec_eq_iff, vec_eq_iff]
  omega

private lemma vEdge_inj (a b c d : ℤ) : vEdge a b = vEdge c d ↔ a = c ∧ b = d := by
  unfold vEdge
  rw [Sym2.eq_iff, vec_eq_iff, vec_eq_iff, vec_eq_iff, vec_eq_iff]
  omega

private lemma hEdge_ne_vEdge (a b c d : ℤ) : hEdge a b ≠ vEdge c d := by
  unfold hEdge vEdge
  rw [Ne, Sym2.eq_iff, vec_eq_iff, vec_eq_iff, vec_eq_iff, vec_eq_iff]
  omega

private lemma grid_edge_cases (e : Sym2 (Vertex 2)) (he : e ∈ grid.edgeSet) :
    (∃ x y, e = hEdge x y) ∨ ∃ x y, e = vEdge x y := by
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨⟨i, h | h⟩, -⟩ := (SimpleGraph.mem_edgeSet _).mp he
    all_goals
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      fin_cases i <;> simp [LatticeProb.unit] at h0 h1
    · have hv : (![u 0 + 1, u 1] : Vertex 2) = v := by
        rw [← h0, ← h1]; exact (vertex_eta v).symm
      refine Or.inl ⟨u 0, u 1, ?_⟩
      unfold hEdge
      rw [hv, ← vertex_eta u]
    · have hv : (![u 0, u 1 + 1] : Vertex 2) = v := by
        rw [← h1, ← h0]; exact (vertex_eta v).symm
      refine Or.inr ⟨u 0, u 1, ?_⟩
      unfold vEdge
      rw [hv, ← vertex_eta u]
    · have hu : (![v 0 + 1, v 1] : Vertex 2) = u := by
        rw [← h0, ← h1]; exact (vertex_eta u).symm
      refine Or.inl ⟨v 0, v 1, ?_⟩
      unfold hEdge
      rw [hu, ← vertex_eta v, Sym2.eq_swap]
    · have hu : (![v 0, v 1 + 1] : Vertex 2) = u := by
        rw [← h1, ← h0]; exact (vertex_eta u).symm
      refine Or.inr ⟨v 0, v 1, ?_⟩
      unfold vEdge
      rw [hu, ← vertex_eta v, Sym2.eq_swap]

private lemma unitSquare_eq (c : Vertex 2) : unitSquare c =
    {hEdge (c 0) (c 1), vEdge (c 0 + 1) (c 1), hEdge (c 0) (c 1 + 1), vEdge (c 0) (c 1)} := by
  have h00 : c = ![c 0, c 1] := vertex_eta c
  have h10 : c + ![1, 0] = ![c 0 + 1, c 1] := by funext i; fin_cases i <;> simp
  have h01 : c + ![0, 1] = ![c 0, c 1 + 1] := by funext i; fin_cases i <;> simp
  have h11 : c + ![1, 1] = ![c 0 + 1, c 1 + 1] := by funext i; fin_cases i <;> simp
  unfold unitSquare hEdge vEdge
  rw [h10, h01, h11, ← h00]

private lemma hEdge_mem_unitSquare (x y : ℤ) (c : Vertex 2) :
    hEdge x y ∈ unitSquare c ↔ c = ![x, y] ∨ c = ![x, y - 1] := by
  rw [unitSquare_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton, hEdge_inj, hEdge_ne_vEdge, false_or,
    or_false]
  rw [vertex_eta c, vec_eq_iff, vec_eq_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

private lemma vEdge_mem_unitSquare (x y : ℤ) (c : Vertex 2) :
    vEdge x y ∈ unitSquare c ↔ c = ![x, y] ∨ c = ![x - 1, y] := by
  rw [unitSquare_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton, vEdge_inj, (hEdge_ne_vEdge _ _ _ _).symm,
    false_or]
  rw [vertex_eta c, vec_eq_iff, vec_eq_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-- A set that meets a finite set in two possible points has an odd number of them when exactly one
is in it. -/
private lemma odd_card_filter_pair {α : Type*} [DecidableEq α] (I : Finset α) (P : α → Prop)
    [DecidablePred P] (p q : α) (hpq : p ≠ q) (hP : ∀ c, P c ↔ c = p ∨ c = q) :
    Odd (I.filter P).card ↔ ¬(p ∈ I ↔ q ∈ I) := by
  have h : I.filter P = ({p, q} : Finset α).filter (· ∈ I) := by
    ext c
    rw [Finset.mem_filter, Finset.mem_filter, hP, Finset.mem_insert, Finset.mem_singleton,
      and_comm]
  rw [h]
  by_cases hp : p ∈ I <;> by_cases hq : q ∈ I <;>
    simp [Finset.filter_insert, Finset.filter_singleton, hp, hq, hpq]

/-! ## The theorem -/

theorem squaresSpan_holds : SquaresSpan := by
  intro a b S hS
  obtain ⟨hsub, heven⟩ := hS
  -- the ends of an edge of `S`
  have hends : ∀ u v : Vertex 2, s(u, v) ∈ S → grid.Adj u v ∧ u ∈ rect a b ∧ v ∈ rect a b := by
    intro u v h
    exact (SimpleGraph.mem_edgeSet _).mp (hsub h)
  have hcases : ∀ e ∈ S, (∃ x y, e = hEdge x y) ∨ ∃ x y, e = vEdge x y := by
    intro e he
    refine grid_edge_cases e ?_
    have := hsub he
    induction e using Sym2.ind with
    | _ u v => exact (SimpleGraph.mem_edgeSet _).mpr ((SimpleGraph.mem_edgeSet _).mp this).1
  have hH : ∀ x y, hEdge x y ∈ S → a 0 ≤ x ∧ x + 1 ≤ b 0 ∧ a 1 ≤ y ∧ y ≤ b 1 := by
    intro x y h
    obtain ⟨-, hu, hv⟩ := hends _ _ h
    simp only [rect, Set.mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hu hv
    omega
  have hV : ∀ x y, vEdge x y ∈ S → a 0 ≤ x ∧ x ≤ b 0 ∧ a 1 ≤ y ∧ y + 1 ≤ b 1 := by
    intro x y h
    obtain ⟨-, hu, hv⟩ := hends _ _ h
    simp only [rect, Set.mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hu hv
    omega
  -- the number of horizontal edges of `S` in column `x` up to height `y`
  set N : ℤ → ℤ → ℕ := fun x y => (S.filter fun e => ∃ t ≤ y, e = hEdge x t).card with hN
  have hN0 : ∀ x y, (x < a 0 ∨ b 0 ≤ x ∨ y < a 1) → N x y = 0 := by
    intro x y h
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
    rintro e he ⟨t, ht, rfl⟩
    have := hH _ _ he
    omega
  have hNtop : ∀ x y, b 1 ≤ y → N x y = N x (b 1) := by
    intro x y h
    refine congrArg Finset.card (Finset.filter_congr fun e he => ?_)
    constructor
    · rintro ⟨t, -, rfl⟩
      exact ⟨t, (hH _ _ he).2.2.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht.trans h, rfl⟩
  have hstep : ∀ x y, N x y = N x (y - 1) + if hEdge x y ∈ S then 1 else 0 := by
    intro x y
    have hsplit : (S.filter fun e => ∃ t ≤ y, e = hEdge x t)
        = (S.filter fun e => ∃ t ≤ y - 1, e = hEdge x t) ∪ S.filter fun e => e = hEdge x y := by
      rw [← Finset.filter_or]
      refine Finset.filter_congr fun e _ => ?_
      constructor
      · rintro ⟨t, ht, rfl⟩
        rcases eq_or_lt_of_le ht with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨t, by omega, rfl⟩
      · rintro (⟨t, ht, rfl⟩ | rfl)
        · exact ⟨t, by omega, rfl⟩
        · exact ⟨y, le_rfl, rfl⟩
    have hdisj : Disjoint (S.filter fun e => ∃ t ≤ y - 1, e = hEdge x t)
        (S.filter fun e => e = hEdge x y) := by
      rw [Finset.disjoint_filter]
      rintro e _ ⟨t, ht, rfl⟩ h
      have := (hEdge_inj _ _ _ _).mp h
      omega
    change (S.filter _).card = (S.filter _).card + _
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.filter_eq']
    split_ifs <;> simp
  -- the handshake lemma on the part of column `x` up to height `y`
  have hpar : ∀ x y, Even ((if vEdge x y ∈ S then 1 else 0) + N x y + N (x - 1) y) := by
    intro x y
    set W : Finset (Vertex 2) := (Finset.Icc (a 1) y).image fun t => ![x, t] with hW
    have hmemW : ∀ c d : ℤ, (![c, d] : Vertex 2) ∈ W ↔ c = x ∧ a 1 ≤ d ∧ d ≤ y := by
      intro c d
      rw [hW, Finset.mem_image]
      constructor
      · rintro ⟨t, ht, h⟩
        rw [vec_eq_iff] at h
        rw [Finset.mem_Icc] at ht
        omega
      · rintro ⟨rfl, h1, h2⟩
        exact ⟨d, Finset.mem_Icc.mpr ⟨h1, h2⟩, rfl⟩
    have hsum : Even (∑ e ∈ S, (W.filter fun v => v ∈ e).card) := by
      have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := W) (t := S) (fun (v : Vertex 2) (e : Sym2 (Vertex 2)) => v ∈ e)
      simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
      rw [← h]
      refine Finset.even_sum _ fun v _ => ?_
      obtain ⟨k, hk⟩ := heven v
      exact ⟨k, by convert hk⟩
    have hodd : Even (S.filter fun e => Odd (W.filter fun v => v ∈ e).card).card := by
      rw [← Finset.even_sum_iff_even_card_odd]
      exact hsum
    have hset : (S.filter fun e => Odd (W.filter fun v => v ∈ e).card)
        = (S.filter fun e => e = vEdge x y) ∪ (S.filter fun e => ∃ t ≤ y, e = hEdge x t)
          ∪ S.filter fun e => ∃ t ≤ y, e = hEdge (x - 1) t := by
      rw [← Finset.filter_or, ← Finset.filter_or]
      refine Finset.filter_congr fun e he => ?_
      rcases hcases e he with ⟨x', y', rfl⟩ | ⟨x', y', rfl⟩
      · have hb := hH _ _ he
        have hne : (![x', y'] : Vertex 2) ≠ ![x' + 1, y'] := by
          rw [Ne, vec_eq_iff]; omega
        rw [odd_card_filter_pair W (fun v => v ∈ hEdge x' y') _ _ hne
          (fun c => Sym2.mem_iff), hmemW, hmemW]
        constructor
        · intro h
          have hy : y' ≤ y := by
            by_contra hc
            exact h ⟨fun h' => by omega, fun h' => by omega⟩
          have hx : x' = x ∨ x' = x - 1 := by
            by_contra hc
            exact h ⟨fun h' => by omega, fun h' => by omega⟩
          rcases hx with rfl | rfl
          · exact Or.inl (Or.inr ⟨y', hy, rfl⟩)
          · exact Or.inr ⟨y', hy, rfl⟩
        · rintro ((h | ⟨t, ht, h⟩) | ⟨t, ht, h⟩) hiff
          · exact hEdge_ne_vEdge _ _ _ _ h
          · obtain ⟨h1, h2⟩ := (hEdge_inj _ _ _ _).mp h
            have := hiff.mp ⟨h1, by omega, by omega⟩
            omega
          · obtain ⟨h1, h2⟩ := (hEdge_inj _ _ _ _).mp h
            have := hiff.mpr ⟨by omega, by omega, by omega⟩
            omega
      · have hb := hV _ _ he
        have hne : (![x', y'] : Vertex 2) ≠ ![x', y' + 1] := by
          rw [Ne, vec_eq_iff]; omega
        rw [odd_card_filter_pair W (fun v => v ∈ vEdge x' y') _ _ hne
          (fun c => Sym2.mem_iff), hmemW, hmemW]
        constructor
        · intro h
          have hx : x' = x := by
            by_contra hc
            exact h ⟨fun h' => absurd h'.1 hc, fun h' => absurd h'.1 hc⟩
          have hy : y' = y := by
            by_contra hc
            exact h ⟨fun h' => ⟨hx, by omega, by omega⟩, fun h' => ⟨hx, by omega, by omega⟩⟩
          exact Or.inl (Or.inl (by rw [hx, hy]))
        · rintro ((h | ⟨t, -, h⟩) | ⟨t, -, h⟩) hiff
          · obtain ⟨h1, h2⟩ := (vEdge_inj _ _ _ _).mp h
            have := hiff.mp ⟨h1, by omega, by omega⟩
            omega
          · exact hEdge_ne_vEdge _ _ _ _ h.symm
          · exact hEdge_ne_vEdge _ _ _ _ h.symm
    have hd1 : Disjoint (S.filter fun e => e = vEdge x y)
        (S.filter fun e => ∃ t ≤ y, e = hEdge x t) := by
      rw [Finset.disjoint_filter]
      rintro e _ rfl ⟨t, -, h⟩
      exact hEdge_ne_vEdge _ _ _ _ h.symm
    have hd2 : Disjoint ((S.filter fun e => e = vEdge x y)
        ∪ S.filter fun e => ∃ t ≤ y, e = hEdge x t)
        (S.filter fun e => ∃ t ≤ y, e = hEdge (x - 1) t) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_filter, Finset.disjoint_filter]
      constructor
      · rintro e _ rfl ⟨t, -, h⟩
        exact hEdge_ne_vEdge _ _ _ _ h.symm
      · rintro e _ ⟨t, -, rfl⟩ ⟨t', -, h⟩
        have := (hEdge_inj _ _ _ _).mp h
        omega
    rw [hset, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.filter_eq'] at hodd
    have hc : ({e ∈ S | e = vEdge x y}).card = if vEdge x y ∈ S then 1 else 0 := by
      rw [Finset.filter_eq']; split_ifs <;> simp
    have hc' : (if vEdge x y ∈ S then ({vEdge x y} : Finset _) else ∅).card
        = if vEdge x y ∈ S then 1 else 0 := by
      split_ifs <;> simp
    rw [hc'] at hodd
    exact hodd
  have htop : ∀ x, Even (N x (b 1)) := by
    have hind : ∀ x, a 0 - 1 ≤ x → Even (N x (b 1)) := by
      intro x hx
      induction x, hx using Int.leInduction with
      | base => rw [hN0 _ _ (Or.inl (by omega))]; exact Even.zero
      | succ x _ ih =>
        have h := hpar (x + 1) (b 1)
        have hv : vEdge (x + 1) (b 1) ∉ S := fun h => by
          have := hV _ _ h
          omega
        rw [if_neg hv, zero_add, add_sub_cancel_right] at h
        exact (Nat.even_add.mp h).mpr ih
    intro x
    rcases le_or_gt (a 0 - 1) x with h | h
    · exact hind x h
    · rw [hN0 _ _ (Or.inl (by omega))]; exact Even.zero
  -- the squares
  set I : Finset (Vertex 2) :=
    ((Finset.Icc (a 0) (b 0 - 1) ×ˢ Finset.Icc (a 1) (b 1 - 1)).image
      fun p => (![p.1, p.2] : Vertex 2)).filter fun c => Odd (N (c 0) (c 1)) with hI
  have hbounds : ∀ x y, Odd (N x y) → a 0 ≤ x ∧ x < b 0 ∧ a 1 ≤ y ∧ y < b 1 := by
    intro x y h
    have h1 : ¬(x < a 0 ∨ b 0 ≤ x ∨ y < a 1) := fun hc => by
      rw [hN0 _ _ hc] at h
      exact Nat.not_odd_zero h
    have h2 : y < b 1 := by
      by_contra hc
      rw [hNtop _ _ (not_lt.mp hc)] at h
      exact Nat.not_even_iff_odd.mpr h (htop x)
    omega
  have hmemI : ∀ x y, (![x, y] : Vertex 2) ∈ I ↔ Odd (N x y) := by
    intro x y
    rw [hI, Finset.mem_filter]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · exact fun h => h.2
    · intro h
      have := hbounds _ _ h
      refine ⟨Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
        rfl⟩, h⟩
  refine ⟨I, fun c hc e he => ?_, fun e => ?_⟩
  · have hc' : Odd (N (c 0) (c 1)) := (Finset.mem_filter.mp hc).2
    have hb := hbounds _ _ hc'
    have hrect : ∀ u v : ℤ, c 0 ≤ u → u ≤ c 0 + 1 → c 1 ≤ v → v ≤ c 1 + 1 →
        (![u, v] : Vertex 2) ∈ rect a b := by
      intro u v _ _ _ _
      simp only [rect, Set.mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
    have hadjH : ∀ x y : ℤ, grid.Adj ![x, y] ![x + 1, y] := by
      intro x y
      refine ⟨⟨0, Or.inl ?_⟩, rfl⟩
      funext i; fin_cases i <;> simp [LatticeProb.unit]
    have hadjV : ∀ x y : ℤ, grid.Adj ![x, y] ![x, y + 1] := by
      intro x y
      refine ⟨⟨1, Or.inl ?_⟩, rfl⟩
      funext i; fin_cases i <;> simp [LatticeProb.unit]
    have key : ∀ u v : Vertex 2, grid.Adj u v → u ∈ rect a b → v ∈ rect a b →
        s(u, v) ∈ (gridOn (rect a b)).edgeSet := fun u v h1 h2 h3 =>
      (SimpleGraph.mem_edgeSet _).mpr ⟨h1, h2, h3⟩
    rw [unitSquare_eq] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact key _ _ (hadjH _ _) (hrect _ _ (by omega) (by omega) (by omega) (by omega))
        (hrect _ _ (by omega) (by omega) (by omega) (by omega))
    · exact key _ _ (hadjV _ _) (hrect _ _ (by omega) (by omega) (by omega) (by omega))
        (hrect _ _ (by omega) (by omega) (by omega) (by omega))
    · exact key _ _ (hadjH _ _) (hrect _ _ (by omega) (by omega) (by omega) (by omega))
        (hrect _ _ (by omega) (by omega) (by omega) (by omega))
    · exact key _ _ (hadjV _ _) (hrect _ _ (by omega) (by omega) (by omega) (by omega))
        (hrect _ _ (by omega) (by omega) (by omega) (by omega))
  · by_cases hg : e ∈ grid.edgeSet
    · rcases grid_edge_cases e hg with ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩
      · have hne : (![x, y] : Vertex 2) ≠ ![x, y - 1] := by
          rw [Ne, vec_eq_iff]; omega
        rw [odd_card_filter_pair I (fun c => hEdge x y ∈ unitSquare c) _ _ hne
          (hEdge_mem_unitSquare x y), hmemI, hmemI, hstep x y]
        split_ifs with h
        · simp only [h]
          rw [Nat.odd_add_one]
          tauto
        · simp [h]
      · have hne : (![x, y] : Vertex 2) ≠ ![x - 1, y] := by
          rw [Ne, vec_eq_iff]; omega
        rw [odd_card_filter_pair I (fun c => vEdge x y ∈ unitSquare c) _ _ hne
          (vEdge_mem_unitSquare x y), hmemI, hmemI]
        have h := hpar x y
        split_ifs at h with hv
        · rw [add_assoc, add_comm, Nat.even_add_one, Nat.even_add] at h
          simp only [hv, true_iff]
          rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd]
          tauto
        · rw [zero_add, Nat.even_add] at h
          simp only [hv, false_iff, not_not]
          rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd]
          tauto
    · have h1 : e ∉ S := fun h => hg (by
        rcases hcases e h with ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩
        · have := hsub h
          exact (SimpleGraph.mem_edgeSet _).mpr ((SimpleGraph.mem_edgeSet _).mp this).1
        · have := hsub h
          exact (SimpleGraph.mem_edgeSet _).mpr ((SimpleGraph.mem_edgeSet _).mp this).1)
      have h2 : (I.filter fun c => e ∈ unitSquare c) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun c _ he => hg ?_
        rw [unitSquare_eq] at he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        have hadjH : ∀ x y : ℤ, hEdge x y ∈ grid.edgeSet := by
          intro x y
          refine (SimpleGraph.mem_edgeSet _).mpr ⟨⟨0, Or.inl ?_⟩, rfl⟩
          funext i; fin_cases i <;> simp [LatticeProb.unit]
        have hadjV : ∀ x y : ℤ, vEdge x y ∈ grid.edgeSet := by
          intro x y
          refine (SimpleGraph.mem_edgeSet _).mpr ⟨⟨1, Or.inl ?_⟩, rfl⟩
          funext i; fin_cases i <;> simp [LatticeProb.unit]
        rcases he with rfl | rfl | rfl | rfl
        exacts [hadjH _ _, hadjV _ _, hadjH _ _, hadjV _ _]
      rw [h2]
      simp [h1]

end RigidityZeroSets

#print axioms RigidityZeroSets.squaresSpan_holds
