/-
General lemmas for the path of cubes in a box of the folded bridge: a path through all cells of a
box in any dimension that moves by one unit step at a time, and the symmetries of the cube of side
120, which carry the standard cube into place. The result is about Problem 1.4.
-/
import IntegerRigidity.BridgePaths

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BridgePaths

open IntegerRigidity BridgeCut LatticeProb.Percolation

/-! ### A path through all cells of a box -/

section Snake

variable {α : Type*}

/-- Copies `0, ..., n - 1` of the list `l`, every second one walked backwards. -/
def snake (l : List α) : ℕ → List (ℕ × α)
  | 0 => []
  | m + 1 => snake l m ++ (if Even m then l else l.reverse).map (Prod.mk m)

lemma mem_snake {l : List α} {n a : ℕ} {x : α} : (a, x) ∈ snake l n ↔ a < n ∧ x ∈ l := by
  induction n with
  | zero => simp [snake]
  | succ n ih =>
    have h : x ∈ (if Even n then l else l.reverse) ↔ x ∈ l := by
      split <;> simp
    simp only [snake, List.mem_append, ih, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨y, hy, rfl, rfl⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, h.1 hy⟩
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1 | rfl
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨x, h.2 h2, rfl, rfl⟩

lemma length_snake (l : List α) (n : ℕ) : (snake l n).length = n * l.length := by
  induction n with
  | zero => simp [snake]
  | succ n ih =>
    rw [snake, List.length_append, ih, List.length_map, Nat.succ_mul]
    split <;> simp

lemma nodup_snake {l : List α} (hl : l.Nodup) (n : ℕ) : (snake l n).Nodup := by
  induction n with
  | zero => simp [snake]
  | succ n ih =>
    have h : (if Even n then l else l.reverse).Nodup := by
      split
      · exact hl
      · exact List.nodup_reverse.2 hl
    refine List.nodup_append.2 ⟨ih, h.map (Prod.mk_right_injective n), fun p hp q hq e => ?_⟩
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hq
    subst e
    exact lt_irrefl n (mem_snake.1 hp).1

lemma head?_snake {l : List α} {x : α} (hx : l.head? = some x) (n : ℕ) :
    (snake l (n + 1)).head? = some (0, x) := by
  induction n with
  | zero => simp [snake, List.head?_map, hx]
  | succ n ih =>
    rw [snake, List.head?_append, ih]
    rfl

lemma getLast?_snake {l : List α} {x y : α} (hx : l.head? = some x) (hy : l.getLast? = some y)
    (n : ℕ) : (snake l (n + 1)).getLast? = some (n, if Even n then y else x) := by
  have h : ((if Even n then l else l.reverse).map (Prod.mk n)).getLast?
      = some (n, if Even n then y else x) := by
    rw [List.getLast?_map]
    split
    · rw [hy]; rfl
    · rw [List.getLast?_reverse, hx]; rfl
  rw [snake, List.getLast?_append, h]
  rfl

lemma isChain_snake {l : List α} {R : α → α → Prop} {S : ℕ × α → ℕ × α → Prop}
    (hl : l.IsChain R) {x y : α} (hx : l.head? = some x) (hy : l.getLast? = some y)
    (hR : ∀ a b, R a b → R b a) (hin : ∀ m a b, R a b → S (m, a) (m, b))
    (hstep : ∀ m a, S (m, a) (m + 1, a)) (n : ℕ) : (snake l n).IsChain S := by
  induction n with
  | zero => simp [snake]
  | succ n ih =>
    have h : ((if Even n then l else l.reverse).map (Prod.mk n)).IsChain S := by
      rw [List.isChain_map]
      split
      · exact hl.imp fun a b h => hin n a b h
      · rw [List.isChain_reverse]
        exact hl.imp fun a b h => hin n b a (hR a b h)
    refine List.isChain_append.2 ⟨ih, h, fun p hp q hq => ?_⟩
    cases n with
    | zero => simp [snake] at hp
    | succ n =>
      rw [getLast?_snake hx hy, Option.mem_some_iff] at hp
      have hq' : q = (n + 1, if Even n then y else x) := by
        rw [List.head?_map, Option.mem_def] at hq
        by_cases hn : Even n
        · rw [if_neg (by rw [Nat.even_add_one]; exact not_not_intro hn), List.head?_reverse,
            hy] at hq
          rw [if_pos hn]
          exact (Option.some.inj hq).symm
        · rw [if_pos (by rw [Nat.even_add_one]; exact hn), hx] at hq
          rw [if_neg hn]
          exact (Option.some.inj hq).symm
      rw [← hp, hq']
      exact hstep _ _

end Snake

/-- Two cells that differ by one unit step. -/
def CellStep {d : ℕ} (a b : Fin d → ℕ) : Prop :=
  ∃ k : Fin d, (b k = a k + 1 ∨ a k = b k + 1) ∧ ∀ i, i ≠ k → a i = b i

lemma CellStep.symm {d : ℕ} {a b : Fin d → ℕ} (h : CellStep a b) : CellStep b a := by
  obtain ⟨k, hk, h⟩ := h
  unfold CellStep
  exact ⟨k, hk.symm, fun i hi => (h i hi).symm⟩

/-- A box with all sides positive has a simple path of unit steps through all its cells, starting
at the origin. -/
theorem exists_cellPath : ∀ (d : ℕ) (n : Fin d → ℕ), (∀ i, 0 < n i) →
    ∃ z : List (Fin d → ℕ), z.head? = some 0 ∧ z.Nodup ∧ z.IsChain CellStep ∧
      (∀ a ∈ z, ∀ i, a i < n i) ∧ z.length = ∏ i, n i := by
  intro d
  induction d with
  | zero =>
    intro n _
    exact ⟨[0], rfl, List.nodup_singleton _, List.isChain_singleton _,
      fun a _ i => i.elim0, by simp⟩
  | succ d ih =>
    intro n hn
    obtain ⟨l, hhead, hnd, hch, hlt, hlen⟩ := ih (fun i => n i.succ) fun i => hn i.succ
    have hne : l ≠ [] := by
      rintro rfl
      simp at hhead
    obtain ⟨y, hy⟩ : ∃ y, l.getLast? = some y :=
      Option.ne_none_iff_exists'.1 (mt List.getLast?_eq_none_iff.1 hne)
    obtain ⟨m, hm⟩ : ∃ m, n 0 = m + 1 := ⟨n 0 - 1, by have := hn 0; omega⟩
    set f : ℕ × (Fin d → ℕ) → (Fin (d + 1) → ℕ) := fun p => Fin.cons p.1 p.2 with hf
    have hinj : Function.Injective f := by
      intro p q h
      obtain ⟨h1, h2⟩ := Fin.cons_inj.1 h
      exact Prod.ext h1 h2
    refine ⟨(snake l (n 0)).map f, ?_, (nodup_snake hnd _).map hinj, ?_, ?_, ?_⟩
    · rw [List.head?_map, hm, head?_snake hhead]
      simp only [Option.map_some, Option.some.injEq, hf]
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    · rw [List.isChain_map]
      refine isChain_snake (R := CellStep) hch hhead hy (fun a b h => h.symm) ?_ ?_ _
      · rintro m a b ⟨k, hk, h⟩
        unfold CellStep
        refine ⟨k.succ, by simpa [hf] using hk, fun i hi => ?_⟩
        revert hi
        refine Fin.cases (fun _ => by simp [hf]) (fun j hj => ?_) i
        simpa [hf] using h j fun e => hj (by rw [e])
      · intro m a
        unfold CellStep
        refine ⟨0, Or.inl (by simp [hf]), fun i hi => ?_⟩
        revert hi
        refine Fin.cases (fun hi => absurd rfl hi) (fun j _ => by simp [hf]) i
    · intro a ha i
      obtain ⟨⟨m', x⟩, hp, rfl⟩ := List.mem_map.1 ha
      rw [mem_snake] at hp
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [hf] using hp.1
      · simpa [hf] using hlt x hp.2 j
    · rw [List.length_map, length_snake, hlen, Fin.prod_univ_succ]

/-! ### The symmetries of the cube of side 120 -/

variable {d : ℕ}

/-- The symmetry of the cube given by a permutation of the axes and a sign for each axis, followed
by the translation that puts the lowest corner at `z`. -/
def cubeMap (z : Vertex d) (π : Equiv.Perm (Fin d)) (ε : Fin d → ℤ) (x : Vertex d) : Vertex d :=
  fun i => z i + 60 + ε i * (x (π i) - 60)

lemma sq_sign {e : ℤ} (h : e = 1 ∨ e = -1) : e * e = 1 := by
  rcases h with rfl | rfl <;> norm_num

lemma abs_sign {e : ℤ} (h : e = 1 ∨ e = -1) : |e| = 1 := by
  rcases h with rfl | rfl <;> norm_num

lemma cubeMap_injective (z : Vertex d) (π : Equiv.Perm (Fin d)) {ε : Fin d → ℤ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) : Function.Injective (cubeMap z π ε) := by
  intro x y h
  funext j
  have h' := congrFun h (π.symm j)
  simp only [cubeMap, Equiv.apply_symm_apply, add_right_inj] at h'
  have h'' := mul_left_cancel₀ (fun h0 => by
    have := sq_sign (hε (π.symm j))
    rw [h0] at this
    norm_num at this) h'
  omega

lemma adj_cubeMap (z : Vertex d) (π : Equiv.Perm (Fin d)) {ε : Fin d → ℤ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (x y : Vertex d) (h : (nearestNeighborGraph d).Adj x y) :
    (nearestNeighborGraph d).Adj (cubeMap z π ε x) (cubeMap z π ε y) := by
  rw [lattice_adj_iff_l1Dist, latticeL1Dist] at h ⊢
  rw [← h, ← Equiv.sum_comp π fun j => |x j - y j|]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : cubeMap z π ε x i - cubeMap z π ε y i = ε i * (x (π i) - y (π i)) := by
    simp only [cubeMap]
    ring
  rw [e, abs_mul, abs_sign (hε i), one_mul]

lemma path_cubeMap (z : Vertex d) (π : Equiv.Perm (Fin d)) {ε : Fin d → ℤ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) {p : List (Vertex d)} {x y : Vertex d}
    (h : IsLatticePath p x y) :
    IsLatticePath (p.map (cubeMap z π ε)) (cubeMap z π ε x) (cubeMap z π ε y) :=
  IsPath.map (A := (nearestNeighborGraph d).Adj) (B := (nearestNeighborGraph d).Adj) h _
    (cubeMap_injective z π hε) (adj_cubeMap z π hε)

/-- A point at distance at least two from the faces of the standard cube goes to a point at
distance at least two from the faces of the cube at `z`. -/
lemma cubeMap_shrink (z : Vertex d) (π : Equiv.Perm (Fin d)) {ε : Fin d → ℤ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) {x : Vertex d} (hx : x ∈ shrink d) (i : Fin d) :
    z i + 2 ≤ cubeMap z π ε x i ∧ cubeMap z π ε x i ≤ z i + 118 := by
  have h := hx (π i)
  simp only [cubeMap]
  rcases hε i with e | e <;> rw [e] <;> omega

/-- Three distinct axes can be sent to any three distinct axes. -/
lemma exists_perm3 {a b c a' b' c' : Fin d} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c') :
    ∃ π : Equiv.Perm (Fin d), π a = a' ∧ π b = b' ∧ π c = c' := by
  set p1 : Equiv.Perm (Fin d) := Equiv.swap a a' with h1
  have ha : p1 a = a' := Equiv.swap_apply_left _ _
  have hb1 : p1 b ≠ a' := fun h => hab (p1.injective (ha.trans h.symm))
  have hc1 : p1 c ≠ a' := fun h => hac (p1.injective (ha.trans h.symm))
  set p2 : Equiv.Perm (Fin d) := p1.trans (Equiv.swap (p1 b) b') with h2
  have ha2 : p2 a = a' := by
    rw [h2, Equiv.trans_apply, ha]
    exact Equiv.swap_apply_of_ne_of_ne hb1.symm hab'
  have hb2 : p2 b = b' := by
    rw [h2, Equiv.trans_apply]
    exact Equiv.swap_apply_left _ _
  have hca : p2 c ≠ a' := fun h => hac (p2.injective (ha2.trans h.symm))
  have hcb : p2 c ≠ b' := fun h => hbc (p2.injective (hb2.trans h.symm))
  refine ⟨p2.trans (Equiv.swap (p2 c) c'), ?_, ?_, ?_⟩
  · rw [Equiv.trans_apply, ha2]
    exact Equiv.swap_apply_of_ne_of_ne hca.symm hac'
  · rw [Equiv.trans_apply, hb2]
    exact Equiv.swap_apply_of_ne_of_ne hcb.symm hbc'
  · rw [Equiv.trans_apply]
    exact Equiv.swap_apply_left _ _

end BridgePaths
