import IntegerRigidity.BridgeCut

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntegerRigidity
open LatticeProb.Percolation

/-!
# From the abstract network to the lattice

A path system is a list of simple lattice paths that meet only in common end points. We show
that the lattice graph made of the edges of the paths has the properties of a bridge, as soon as
the abstract network of the system (one edge per path, of length the number of edges of the
path) has them. Inside a path every vertex has exactly its two neighbours on the path, so zero
flux at the inner vertices makes a function linear along each path; at an end point the flux is
then the current of the abstract network.
-/

namespace BridgeNetwork
open BridgeCut

/-! ## Lists -/

/-- A pair is a pair of consecutive points of a list exactly when the list splits around it. -/
theorem mem_zip_tail_iff {α : Type} : ∀ {p : List α} {e : α × α},
    e ∈ p.zip p.tail ↔ ∃ l₁ l₂, p = l₁ ++ e.1 :: e.2 :: l₂
  | [], e => by simp
  | [a], e => by
      constructor
      · intro h; simp at h
      · rintro ⟨l₁, l₂, h⟩
        have := congrArg List.length h
        simp at this
        omega
  | a :: b :: r, e => by
      have ih := @mem_zip_tail_iff α (b :: r) e
      rw [List.tail_cons] at ih
      rw [List.tail_cons, List.zip_cons_cons, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨l₁, l₂, h⟩)
        · exact ⟨[], r, rfl⟩
        · exact ⟨a :: l₁, l₂, by rw [h, List.cons_append]⟩
      · rintro ⟨l₁, l₂, h⟩
        rcases l₁ with _ | ⟨c, l₁⟩
        · simp only [List.nil_append, List.cons.injEq] at h
          exact Or.inl (Prod.ext h.1.symm h.2.1.symm)
        · simp only [List.cons_append, List.cons.injEq] at h
          exact Or.inr ⟨l₁, l₂, h.2⟩

theorem mem_of_mem_zip_tail {α : Type} {p : List α} {e : α × α} (he : e ∈ p.zip p.tail) :
    e.1 ∈ p ∧ e.2 ∈ p := by
  obtain ⟨l₁, l₂, h⟩ := mem_zip_tail_iff.1 he
  rw [h]; simp

/-- In a list without repetitions, a point splits the list in only one way. -/
theorem split_unique {α : Type} {x : α} : ∀ {l₁ l₂ m₁ m₂ : List α},
    (l₁ ++ x :: l₂).Nodup → l₁ ++ x :: l₂ = m₁ ++ x :: m₂ → l₁ = m₁ ∧ l₂ = m₂
  | [], l₂, [], m₂, _, h => by simpa using h
  | [], l₂, c :: m₁, m₂, hn, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp at hn
  | c :: l₁, l₂, [], m₂, hn, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp at hn
  | c :: l₁, l₂, c' :: m₁, m₂, hn, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [List.cons_append, List.nodup_cons] at hn
      obtain ⟨h1, h2⟩ := split_unique hn.2 h
      exact ⟨by rw [h1], h2⟩

theorem split_unique' {α : Type} {p l₁ l₂ m₁ m₂ : List α} {x : α} (hn : p.Nodup)
    (h1 : p = l₁ ++ x :: l₂) (h2 : p = m₁ ++ x :: m₂) : l₁ = m₁ ∧ l₂ = m₂ := by
  subst h1; exact split_unique hn h2

/-- A list without repetitions does not contain a point twice. -/
theorem no_twice {α : Type} {p l₁ m l₂ : List α} {x : α} (hn : p.Nodup)
    (h : p = l₁ ++ x :: (m ++ x :: l₂)) : False := by
  have := (split_unique' hn h (show p = (l₁ ++ x :: m) ++ x :: l₂ by simp [h])).1
  have := congrArg List.length this
  simp at this

/-- The consecutive pairs of a list without repetitions that contain a given point. -/
theorem edge_at {α : Type} {p l₁ l₂ : List α} {x : α} {e : α × α} (hn : p.Nodup)
    (hp : p = l₁ ++ x :: l₂) (he : e ∈ p.zip p.tail) :
    (e.1 = x → l₂.head? = some e.2) ∧ (e.2 = x → l₁.getLast? = some e.1) := by
  obtain ⟨m₁, m₂, hm⟩ := mem_zip_tail_iff.1 he
  constructor
  · intro h1
    have := split_unique' hn hp (show p = m₁ ++ x :: e.2 :: m₂ by rw [hm, h1])
    simp [this.2]
  · intro h2
    have := split_unique' hn hp (show p = (m₁ ++ [e.1]) ++ x :: m₂ by rw [hm, ← h2]; simp)
    simp [this.1]

theorem pw_mem {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : R a b ∨ R b a := by
  induction h with
  | nil => simp at ha
  | @cons x l hx _ ih =>
    rcases List.mem_cons.1 ha with ha' | ha'
    · rcases List.mem_cons.1 hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact Or.inl (hx b hb')
    · rcases List.mem_cons.1 hb with hb' | hb'
      · rw [hb']; exact Or.inr (hx a ha')
      · exact ih ha' hb'

theorem zip_nodup {α : Type} : ∀ {p : List α}, p.Nodup → (p.zip p.tail).Nodup
  | [], _ => by simp
  | [a], _ => by simp
  | a :: b :: r, hn => by
      rw [List.tail_cons, List.zip_cons_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, zip_nodup (p := b :: r) (List.nodup_cons.1 hn).2⟩
      exact (List.nodup_cons.1 hn).1 (mem_of_mem_zip_tail (p := b :: r) hmem).1

/-- If the differences along consecutive pairs of a list are constant on overlapping pairs, they
are all equal to the first one. -/
theorem step_const {α : Type} (f : α → ℝ) : ∀ (a b : α) (r : List α),
    (∀ l₁ x y z l₂, a :: b :: r = l₁ ++ x :: y :: z :: l₂ → f y - f x = f z - f y) →
    ∀ e ∈ (a :: b :: r).zip (b :: r), f e.2 - f e.1 = f b - f a
  | a, b, [], _ => by
      intro e he
      have : e = (a, b) := by simpa using he
      subst this; rfl
  | a, b, c :: r, h => by
      intro e he
      rw [List.zip_cons_cons, List.mem_cons] at he
      rcases he with rfl | he
      · rfl
      · have h1 := step_const f b c r
          (fun l₁ x y z l₂ hl => h (a :: l₁) x y z l₂ (by rw [hl, List.cons_append])) e he
        have h2 := h [] a b c r rfl
        rw [h1]; linarith

/-- Constant differences along a list add up to the difference between its ends. -/
theorem telescope {α : Type} (f : α → ℝ) (c : ℝ) : ∀ (a : α) (q : List α),
    (∀ e ∈ (a :: q).zip q, f e.2 - f e.1 = c) → f (q.getLastD a) - f a = (q.length : ℝ) * c
  | a, [], _ => by simp
  | a, b :: q, h => by
      have h1 := telescope f c b q (fun e he => h e (by
        rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ he))
      have h2 : f b - f a = c := h (a, b) (by simp)
      rw [List.getLastD_cons, List.length_cons]
      push_cast
      linear_combination h1 + h2

theorem getLast?_cons' {α : Type} (a : α) (r : List α) :
    (a :: r).getLast? = some (r.getLastD a) := by
  induction r generalizing a with
  | nil => rfl
  | cons b r ih => rw [List.getLastD_cons, ← ih b]; simp

theorem getLastD_mem' {α : Type} (a : α) (q : List α) : q.getLastD a ∈ a :: q := by
  induction q generalizing a with
  | nil => simp
  | cons b q ih => rw [List.getLastD_cons]; exact List.mem_cons_of_mem _ (ih b)

variable {d : ℕ}

theorem headD_mem {q : List (Vertex d)} (hq : q ≠ []) : q.headD 0 ∈ q := by
  obtain ⟨a, r, rfl⟩ := List.exists_cons_of_ne_nil hq
  simp

theorem getLastD_mem {q : List (Vertex d)} (hq : q ≠ []) : q.getLastD 0 ∈ q := by
  obtain ⟨a, r, rfl⟩ := List.exists_cons_of_ne_nil hq
  rw [List.getLastD_cons]; exact getLastD_mem' a r

theorem end_iff {q : List (Vertex d)} {x : Vertex d} (hq : q ≠ []) :
    IsEnd q x ↔ q.headD 0 = x ∨ q.getLastD 0 = x := by
  obtain ⟨a, r, rfl⟩ := List.exists_cons_of_ne_nil hq
  rw [IsEnd, getLast?_cons', List.getLastD_cons]
  simp

theorem end_mem {q : List (Vertex d)} {x : Vertex d} (hq : q ≠ []) (h : IsEnd q x) : x ∈ q := by
  rcases (end_iff hq).1 h with h | h
  · rw [← h]; exact headD_mem hq
  · rw [← h]; exact getLastD_mem hq

/-! ## Paths of a path system -/

/-- A point of a path that is not an end of it lies on no other path of the system. -/
theorem same_path {S : List (List (Vertex d))} (hS : IsPathSystem S) {p q : List (Vertex d)}
    {v : Vertex d} (hp : p ∈ S) (hq : q ∈ S) (hvp : v ∈ p) (hvq : v ∈ q) (hv : ¬IsEnd p v) :
    q = p := by
  by_contra hne
  rcases pw_mem hS.2 hp hq (Ne.symm hne) with h | h
  · exact hv (h v hvp hvq).1
  · exact hv (h v hvq hvp).2

/-- A point between two points of a simple path is not an end of it. -/
theorem not_end_inner {p l₁ l₂ : List (Vertex d)} {a b c : Vertex d} (hn : p.Nodup)
    (h : p = l₁ ++ a :: b :: c :: l₂) : ¬IsEnd p b := by
  have h' : p = (l₁ ++ [a]) ++ b :: c :: l₂ := by simp [h]
  rintro (he | he)
  · obtain ⟨ys, hys⟩ := List.head?_eq_some_iff.1 he
    have := (split_unique' hn (show p = [] ++ b :: ys by simpa using hys) h').1
    simp at this
  · obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 he
    have := (split_unique' hn (show p = ys ++ b :: [] by simpa using hys) h').2
    simp at this

/-- Two consecutive points of a simple path with at least three points are not both ends. -/
theorem not_both_end {p l₁ l₂ : List (Vertex d)} {a b : Vertex d} (hn : p.Nodup)
    (hlen : 3 ≤ p.length) (h : p = l₁ ++ a :: b :: l₂) (ha : IsEnd p a) (hb : IsEnd p b) :
    False := by
  have h' : p = (l₁ ++ [a]) ++ b :: l₂ := by simp [h]
  have hl₁ : l₁ = [] := by
    rcases ha with he | he
    · obtain ⟨ys, hys⟩ := List.head?_eq_some_iff.1 he
      exact (split_unique' hn h (show p = [] ++ a :: ys by simpa using hys)).1
    · obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 he
      have := (split_unique' hn h (show p = ys ++ a :: [] by simpa using hys)).2
      simp at this
  have hl₂ : l₂ = [] := by
    rcases hb with he | he
    · obtain ⟨ys, hys⟩ := List.head?_eq_some_iff.1 he
      have := (split_unique' hn h' (show p = [] ++ b :: ys by simpa using hys)).1
      simp at this
    · obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 he
      exact (split_unique' hn h' (show p = ys ++ b :: [] by simpa using hys)).2
  subst hl₁ hl₂
  rw [h] at hlen
  simp at hlen

/-- The directed edges of a path system: the pairs of consecutive points of its paths. -/
def edges (S : List (List (Vertex d))) : List (Vertex d × Vertex d) :=
  S.flatMap fun p => p.zip p.tail

theorem mem_edges {S : List (List (Vertex d))} {e : Vertex d × Vertex d} :
    e ∈ edges S ↔ ∃ p ∈ S, e ∈ p.zip p.tail := List.mem_flatMap

theorem edge_ne {S : List (List (Vertex d))} (hS : IsPathSystem S) {e : Vertex d × Vertex d}
    (he : e ∈ edges S) : e.1 ≠ e.2 := by
  obtain ⟨p, hp, hep⟩ := mem_edges.1 he
  obtain ⟨l₁, l₂, h⟩ := mem_zip_tail_iff.1 hep
  intro heq
  exact no_twice (hS.1 p hp).2.1 (l₁ := l₁) (m := []) (x := e.2) (l₂ := l₂) (by simp [h, heq])

/-- No edge of a path system is run through in both directions. -/
theorem edge_asymm {S : List (List (Vertex d))} (hS : IsPathSystem S) {a b : Vertex d}
    (h1 : (a, b) ∈ edges S) (h2 : (b, a) ∈ edges S) : False := by
  obtain ⟨p, hp, hab⟩ := mem_edges.1 h1
  obtain ⟨q, hq, hba⟩ := mem_edges.1 h2
  obtain ⟨hlen, hn, -⟩ := hS.1 p hp
  obtain ⟨l₁, l₂, h⟩ := mem_zip_tail_iff.1 hab
  replace h : p = l₁ ++ a :: b :: l₂ := h
  by_cases hpq : q = p
  · rw [hpq] at hba
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 ((edge_at hn h hba).2 rfl)
    exact no_twice hn (l₁ := ys) (m := [a]) (x := b) (l₂ := l₂) (by simp [h, hys])
  · have ha : a ∈ p := (mem_of_mem_zip_tail hab).1
    have hb : b ∈ p := (mem_of_mem_zip_tail hab).2
    have ha' : a ∈ q := (mem_of_mem_zip_tail hba).2
    have hb' : b ∈ q := (mem_of_mem_zip_tail hba).1
    rcases pw_mem hS.2 hp hq (Ne.symm hpq) with H | H
    · exact not_both_end hn hlen h (H a ha ha').1 (H b hb hb').1
    · exact not_both_end hn hlen h (H a ha' ha).2 (H b hb' hb).2

/-- Different paths share no edge, and a simple path runs through each edge once. -/
theorem edges_nodup {S : List (List (Vertex d))} (hS : IsPathSystem S) : (edges S).Nodup := by
  rw [edges, List.nodup_flatMap]
  refine ⟨fun p hp => zip_nodup (hS.1 p hp).2.1, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ hS.2
  intro p q hp _ hpq e hep heq
  obtain ⟨l₁, l₂, h⟩ := mem_zip_tail_iff.1 hep
  have h1 := hpq e.1 (mem_of_mem_zip_tail hep).1 (mem_of_mem_zip_tail heq).1
  have h2 := hpq e.2 (mem_of_mem_zip_tail hep).2 (mem_of_mem_zip_tail heq).2
  exact not_both_end (hS.1 p hp).2.1 (hS.1 p hp).1 h h1.1 h2.1

theorem adj_iff {S : List (List (Vertex d))} (hS : IsPathSystem S) {x y : Vertex d} :
    (systemGraph S).Adj x y ↔ (x, y) ∈ edges S ∨ (y, x) ∈ edges S := by
  simp only [systemGraph, SimpleGraph.fromRel_adj, mem_edges]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    rcases h with h | h <;> exact edge_ne hS (mem_edges.2 h) rfl

theorem adj_nn {S : List (List (Vertex d))} (hS : IsPathSystem S) {x y : Vertex d}
    (h : (x, y) ∈ edges S) : (nearestNeighborGraph d).Adj x y := by
  obtain ⟨p, hp, he⟩ := mem_edges.1 h
  obtain ⟨l₁, l₂, hl⟩ := mem_zip_tail_iff.1 he
  exact List.isChain_iff_forall_rel_of_append_cons_cons.1 (hS.1 p hp).2.2 hl

/-! ## The flux as a sum over edges -/

/-- The contribution of the directed edge `e` to the flux at `x`. -/
noncomputable def g (u : Vertex d → ℝ) (x : Vertex d) (e : Vertex d × Vertex d) : ℝ :=
  (if e.1 = x then u x - u e.2 else 0) + (if e.2 = x then u x - u e.1 else 0)

theorem g_zero {u : Vertex d → ℝ} {x : Vertex d} {e : Vertex d × Vertex d} (h1 : e.1 ≠ x)
    (h2 : e.2 ≠ x) : g u x e = 0 := by
  simp [g, h1, h2]

/-- The flux at `x` in the graph of a path system is the sum over its directed edges of their
contributions: the neighbours of `x` correspond one to one to the edges that contain `x`. -/
theorem flux_eq_finset {S : List (List (Vertex d))} (hS : IsPathSystem S) (u : Vertex d → ℝ)
    (x : Vertex d) : flux (systemGraph S) u x = ∑ e ∈ (edges S).toFinset, g u x e := by
  have hN : (systemGraph S).neighborSet x =
      (((edges S).toFinset.filter (fun e => e.1 = x)).image Prod.snd : Set (Vertex d)) ∪
        (((edges S).toFinset.filter (fun e => e.2 = x)).image Prod.fst : Set (Vertex d)) := by
    ext y
    simp only [SimpleGraph.mem_neighborSet, adj_iff hS, Set.mem_union, Finset.mem_coe,
      Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro (h | h)
      · exact Or.inl ⟨(x, y), ⟨h, rfl⟩, rfl⟩
      · exact Or.inr ⟨(y, x), ⟨h, rfl⟩, rfl⟩
    · rintro (⟨e, ⟨he, h1⟩, h2⟩ | ⟨e, ⟨he, h1⟩, h2⟩)
      · left; rw [← h1, ← h2]; exact he
      · right; rw [← h1, ← h2]; exact he
  have hdisj : Disjoint
      (((edges S).toFinset.filter (fun e => e.1 = x)).image Prod.snd : Set (Vertex d))
      (((edges S).toFinset.filter (fun e => e.2 = x)).image Prod.fst : Set (Vertex d)) := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset] at hy1 hy2
    obtain ⟨e, ⟨he, h1⟩, h2⟩ := hy1
    obtain ⟨e', ⟨he', h1'⟩, h2'⟩ := hy2
    refine edge_asymm hS (a := x) (b := y) ?_ ?_
    · rw [← h1, ← h2]; exact he
    · rw [← h1', ← h2']; exact he'
  rw [flux, hN, finsum_mem_union hdisj (Finset.finite_toSet _) (Finset.finite_toSet _),
    finsum_mem_coe_finset, finsum_mem_coe_finset, Finset.sum_image, Finset.sum_image,
    Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  · rfl
  all_goals
    intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
    exact Prod.ext (by first | exact hab | exact ha.2.trans hb.2.symm)
      (by first | exact hab | exact ha.2.trans hb.2.symm)

/-- The flux at `x` carried by the edges of one path. -/
noncomputable def lf (u : Vertex d → ℝ) (x : Vertex d) (p : List (Vertex d)) : ℝ :=
  ((p.zip p.tail).map (g u x)).sum

theorem sum_flatMap_zip (S : List (List (Vertex d))) (f : Vertex d × Vertex d → ℝ) :
    ((S.flatMap fun p => p.zip p.tail).map f).sum =
      (S.map fun p => ((p.zip p.tail).map f).sum).sum := by
  induction S with
  | nil => simp
  | cons p S ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]

/-- The flux is the sum over the paths of the flux carried by each path. -/
theorem flux_eq_list {S : List (List (Vertex d))} (hS : IsPathSystem S) (u : Vertex d → ℝ)
    (x : Vertex d) : flux (systemGraph S) u x = (S.map (lf u x)).sum := by
  rw [flux_eq_finset hS, List.sum_toFinset _ (edges_nodup hS), edges, sum_flatMap_zip]
  rfl

theorem lf_single {u : Vertex d → ℝ} {x : Vertex d} {p : List (Vertex d)} (hn : p.Nodup)
    (e₀ : Vertex d × Vertex d) (h₀ : e₀ ∈ p.zip p.tail)
    (hz : ∀ e ∈ p.zip p.tail, e ≠ e₀ → g u x e = 0) : lf u x p = g u x e₀ := by
  rw [lf, ← List.sum_toFinset _ (zip_nodup hn)]
  exact Finset.sum_eq_single_of_mem e₀ (List.mem_toFinset.2 h₀)
    (fun e he hne => hz e (List.mem_toFinset.1 he) hne)

theorem lf_head {u : Vertex d → ℝ} {x b : Vertex d} {p r : List (Vertex d)} (hn : p.Nodup)
    (h : p = x :: b :: r) : lf u x p = u x - u b := by
  have hxb : x ≠ b := fun e =>
    no_twice hn (l₁ := []) (m := []) (x := x) (l₂ := r) (by simp [h, e])
  have h' : p = [] ++ x :: b :: r := by simp [h]
  rw [lf_single hn (x, b) (mem_zip_tail_iff.2 ⟨[], r, by simp [h]⟩)]
  · simp [g, Ne.symm hxb]
  · intro e he hne
    by_cases h1 : e.1 = x
    · have := (edge_at hn h' he).1 h1
      simp at this
      exact absurd (Prod.ext h1 this.symm) hne
    · by_cases h2 : e.2 = x
      · have := (edge_at hn h' he).2 h2
        simp at this
      · exact g_zero h1 h2

theorem lf_last {u : Vertex d → ℝ} {x a : Vertex d} {p l : List (Vertex d)} (hn : p.Nodup)
    (h : p = l ++ [a, x]) : lf u x p = u x - u a := by
  have hax : a ≠ x := fun e =>
    no_twice hn (l₁ := l) (m := []) (x := x) (l₂ := []) (by simp [h, e])
  have h' : p = (l ++ [a]) ++ x :: [] := by simp [h]
  rw [lf_single hn (a, x) (mem_zip_tail_iff.2 ⟨l, [], by simp [h]⟩)]
  · simp [g, hax]
  · intro e he hne
    by_cases h1 : e.1 = x
    · have := (edge_at hn h' he).1 h1
      simp at this
    · by_cases h2 : e.2 = x
      · have := (edge_at hn h' he).2 h2
        simp at this
        exact absurd (Prod.ext this.symm h2) hne
      · exact g_zero h1 h2

theorem lf_not_mem {u : Vertex d → ℝ} {x : Vertex d} {p : List (Vertex d)} (hx : x ∉ p) :
    lf u x p = 0 := by
  unfold lf
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
  have hm := mem_of_mem_zip_tail he
  exact g_zero (fun h => hx (by rw [← h]; exact hm.1)) (fun h => hx (by rw [← h]; exact hm.2))

/-- At a point between two consecutive points `a` and `c` of a path, the flux is the sum of the
two differences towards `a` and towards `c`. -/
theorem flux_inner {S : List (List (Vertex d))} (hS : IsPathSystem S) {u : Vertex d → ℝ}
    {p l₁ l₂ : List (Vertex d)} {a b c : Vertex d} (hp : p ∈ S)
    (h : p = l₁ ++ a :: b :: c :: l₂) :
    flux (systemGraph S) u b = (u b - u a) + (u b - u c) := by
  have hn := (hS.1 p hp).2.1
  have hab : a ≠ b := fun e =>
    no_twice hn (l₁ := l₁) (m := []) (x := b) (l₂ := c :: l₂) (by simp [h, e])
  have hbc : b ≠ c := fun e =>
    no_twice hn (l₁ := l₁ ++ [a]) (m := []) (x := b) (l₂ := l₂) (by simp [h, ← e])
  rw [flux_eq_finset hS, Finset.sum_eq_add_of_mem (a, b) (b, c) ?_ ?_ (by simp [hab]) ?_]
  · simp [g, hab, Ne.symm hbc]
  · exact List.mem_toFinset.2 (mem_edges.2 ⟨p, hp, mem_zip_tail_iff.2 ⟨l₁, c :: l₂, by simp [h]⟩⟩)
  · exact List.mem_toFinset.2
      (mem_edges.2 ⟨p, hp, mem_zip_tail_iff.2 ⟨l₁ ++ [a], l₂, by simp [h]⟩⟩)
  · intro e he hne
    obtain ⟨q, hq, heq⟩ := mem_edges.1 (List.mem_toFinset.1 he)
    have hbp : b ∈ p := by rw [h]; simp
    have hnb := not_end_inner hn h
    have h' : p = (l₁ ++ [a]) ++ b :: c :: l₂ := by simp [h]
    by_cases h1 : e.1 = b
    · have hqp := same_path hS hp hq hbp (by rw [← h1]; exact (mem_of_mem_zip_tail heq).1) hnb
      rw [hqp] at heq
      have := (edge_at hn h' heq).1 h1
      simp at this
      exact absurd (Prod.ext h1 this.symm) hne.2
    · by_cases h2 : e.2 = b
      · have hqp := same_path hS hp hq hbp (by rw [← h2]; exact (mem_of_mem_zip_tail heq).2) hnb
        rw [hqp] at heq
        have := (edge_at hn h' heq).2 h2
        simp at this
        exact absurd (Prod.ext this.symm h2) hne.1
      · exact g_zero h1 h2

/-! ## Linearity along the paths -/

/-- Zero flux at the inner points makes a function linear along every path of the system: the
difference along each edge is a constant `c`, and the difference between the ends is the number
of edges times `c`. -/
theorem linear {K : ℕ} {A C : Vertex d} {S : List (List (Vertex d))} (hS : IsPathSystem S)
    (hin : ∀ p ∈ S, ∀ v ∈ p, v ∈ innerCube 0 K ∨ ((v = A ∨ v = C) ∧ IsEnd p v))
    {u : Vertex d → ℝ} (hu : ∀ x ∈ innerCube (0 : Vertex d) K, flux (systemGraph S) u x = 0)
    {p : List (Vertex d)} (hp : p ∈ S) :
    ∃ c : ℝ, (∀ e ∈ p.zip p.tail, u e.2 - u e.1 = c) ∧
      u (p.getLastD 0) - u (p.headD 0) = ((p.length - 1 : ℕ) : ℝ) * c := by
  obtain ⟨hlen, hn, -⟩ := hS.1 p hp
  obtain ⟨a, q, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega) : p ≠ [])
  obtain ⟨b, r, rfl⟩ := List.exists_cons_of_ne_nil (show q ≠ [] by rintro rfl; simp at hlen)
  have htrip : ∀ l₁ x y z l₂, a :: b :: r = l₁ ++ x :: y :: z :: l₂ → u y - u x = u z - u y := by
    intro l₁ x y z l₂ h
    have hy : y ∈ innerCube (0 : Vertex d) K := by
      rcases hin _ hp y (by rw [h]; simp) with h' | ⟨-, h'⟩
      · exact h'
      · exact absurd h' (not_end_inner hn h)
    have := flux_inner hS hp h (u := u)
    rw [hu y hy] at this
    linarith
  have hc := step_const u a b r htrip
  refine ⟨u b - u a, hc, ?_⟩
  have := telescope u (u b - u a) a (b :: r) hc
  rw [List.getLastD_cons]
  have hl : (a :: b :: r).length - 1 = (b :: r).length := by simp
  rw [hl]
  exact this

/-- The current of the abstract edge of the path `p` leaving `x`. -/
noncomputable def pathCurrent (u : Vertex d → ℝ) (x : Vertex d) (p : List (Vertex d)) : ℝ :=
  (if p.headD 0 = x then (u x - u (p.getLastD 0)) / ((p.length - 1 : ℕ) : ℝ) else 0) +
    (if p.getLastD 0 = x then (u x - u (p.headD 0)) / ((p.length - 1 : ℕ) : ℝ) else 0)

theorem current_eq (S : List (List (Vertex d))) (u : Vertex d → ℝ) (x : Vertex d) :
    current (netOf S) u x = (S.map (pathCurrent u x)).sum := by
  simp only [current, netOf, Multiset.map_coe, Multiset.sum_coe, List.map_map]
  rfl

/-- For a function linear along a path, the flux carried by the path at a point that is not an
inner point of it is the current of its abstract edge. -/
theorem lf_eq_h {u : Vertex d → ℝ} {x : Vertex d} {p : List (Vertex d)} (hn : p.Nodup)
    (hlen : 3 ≤ p.length) (hend : x ∈ p → IsEnd p x) (c : ℝ)
    (hc : ∀ e ∈ p.zip p.tail, u e.2 - u e.1 = c)
    (htot : u (p.getLastD 0) - u (p.headD 0) = ((p.length - 1 : ℕ) : ℝ) * c) :
    lf u x p = pathCurrent u x p := by
  have hp0 : p ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hpos : ((p.length - 1 : ℕ) : ℝ) ≠ 0 := by
    have : p.length - 1 ≠ 0 := by omega
    exact_mod_cast this
  obtain ⟨a, q, hpa⟩ := List.exists_cons_of_ne_nil hp0
  have hhead : p.headD 0 = a := by rw [hpa]; rfl
  obtain ⟨L, hL⟩ : ∃ L, p.getLastD 0 = L := ⟨_, rfl⟩
  rw [hhead, hL] at htot
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1
    (show p.getLast? = some L by rw [← hL, hpa, getLast?_cons', List.getLastD_cons])
  have haL : a ≠ L := by
    intro e
    have := (split_unique' hn (show p = [] ++ a :: q by simp [hpa])
      (show p = ys ++ a :: [] by rw [e]; exact hys)).2
    rw [this] at hpa; rw [hpa] at hlen; simp at hlen
  unfold pathCurrent
  rw [hhead, hL]
  by_cases hxp : x ∈ p
  · rcases (end_iff hp0).1 (hend hxp) with hx | hx
    · rw [hhead] at hx
      rw [← hx]
      obtain ⟨b, r, hqbr⟩ := List.exists_cons_of_ne_nil
        (show q ≠ [] by rintro rfl; rw [hpa] at hlen; simp at hlen)
      have hp' : p = a :: b :: r := by rw [hpa, hqbr]
      rw [lf_head hn hp', if_pos rfl, if_neg (Ne.symm haL), add_zero, eq_div_iff hpos]
      have hstep : u b - u a = c := hc (a, b) (mem_zip_tail_iff.2 ⟨[], r, by simp [hp']⟩)
      linear_combination (-((p.length - 1 : ℕ) : ℝ)) * hstep + htot
    · rw [hL] at hx
      rw [← hx]
      rcases List.eq_nil_or_concat' ys with rfl | ⟨ys', w, rfl⟩
      · simp at hys; rw [hys] at hlen; simp at hlen
      · have hp' : p = ys' ++ [w, L] := by rw [hys]; simp
        rw [lf_last hn hp', if_neg haL, if_pos rfl, zero_add, eq_div_iff hpos]
        have hstep : u L - u w = c := hc (w, L) (mem_zip_tail_iff.2 ⟨ys', [], by simp [hp']⟩)
        linear_combination ((p.length - 1 : ℕ) : ℝ) * hstep - htot
  · rw [lf_not_mem hxp]
    have h1 : a ≠ x := fun h => hxp (by rw [hpa, h]; simp)
    have h2 : L ≠ x := fun h => hxp (by rw [hys, h]; simp)
    rw [if_neg h1, if_neg h2, add_zero]

/-- At a point that is an end of every path through it, the flux of a function linear along
the paths equals the current of the abstract network. -/
theorem flux_eq_current {S : List (List (Vertex d))} (hS : IsPathSystem S) {u : Vertex d → ℝ}
    {x : Vertex d}
    (hlin : ∀ p ∈ S, ∃ c : ℝ, (∀ e ∈ p.zip p.tail, u e.2 - u e.1 = c) ∧
      u (p.getLastD 0) - u (p.headD 0) = ((p.length - 1 : ℕ) : ℝ) * c)
    (hend : ∀ p ∈ S, x ∈ p → IsEnd p x) :
    flux (systemGraph S) u x = current (netOf S) u x := by
  rw [flux_eq_list hS, current_eq]
  congr 1
  apply List.map_congr_left
  intro p hp
  obtain ⟨c, hc, htot⟩ := hlin p hp
  exact lf_eq_h (hS.1 p hp).2.1 (hS.1 p hp).1 (hend p hp) c hc htot

/-- Zero flux at the inner vertices of the cube gives zero current of the abstract network at
every node other than `A` and `C`. -/
theorem current_zero {K : ℕ} {A C : Vertex d} {S : List (List (Vertex d))} (hS : IsPathSystem S)
    (hin : ∀ p ∈ S, ∀ v ∈ p, v ∈ innerCube 0 K ∨ ((v = A ∨ v = C) ∧ IsEnd p v))
    {u : Vertex d → ℝ} (hu : ∀ x ∈ innerCube (0 : Vertex d) K, flux (systemGraph S) u x = 0) :
    ∀ x, x ≠ A → x ≠ C → current (netOf S) u x = 0 := by
  intro x hA hC
  by_cases hinner : ∃ p ∈ S, x ∈ p ∧ ¬IsEnd p x
  · obtain ⟨p, hp, hxp, hne⟩ := hinner
    rw [current_eq]
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
    have hq0 : q ≠ [] := List.ne_nil_of_length_pos (by have := (hS.1 _ hq).1; omega)
    have hqe : ¬IsEnd q x := by
      intro hend
      have := same_path hS hp hq hxp (end_mem hq0 hend) hne
      rw [this] at hend; exact hne hend
    rw [end_iff hq0, not_or] at hqe
    unfold pathCurrent
    rw [if_neg hqe.1, if_neg hqe.2, add_zero]
  · push Not at hinner
    rw [← flux_eq_current hS (fun p hp => linear hS hin hu hp) hinner]
    by_cases hxi : x ∈ innerCube (0 : Vertex d) K
    · exact hu x hxi
    · rw [flux_eq_list hS]
      apply List.sum_eq_zero
      intro y hy
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
      apply lf_not_mem
      intro hxq
      rcases hin q hq x hxq with h | ⟨h | h, -⟩
      · exact hxi h
      · exact hA h
      · exact hC h

/-! ## Reachability -/

theorem reach_head {G : SimpleGraph (Vertex d)} : ∀ (a : Vertex d) (q : List (Vertex d)),
    (∀ e ∈ (a :: q).zip q, G.Reachable e.1 e.2) → ∀ w ∈ a :: q, G.Reachable a w
  | a, [], _ => by
      intro w hw
      rw [List.mem_singleton] at hw
      subst hw; exact SimpleGraph.Reachable.refl _
  | a, b :: q, h => by
      intro w hw
      have hab : G.Reachable a b := h (a, b) (by simp)
      rcases List.mem_cons.1 hw with rfl | hw
      · exact SimpleGraph.Reachable.refl _
      · exact hab.trans (reach_head b q (fun e he => h e (by
          rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ he)) w hw)

/-- Any two points of a path of the system are joined in the graph of the system. -/
theorem path_reach {S : List (List (Vertex d))} (hS : IsPathSystem S) {p : List (Vertex d)}
    (hp : p ∈ S) {v w : Vertex d} (hv : v ∈ p) (hw : w ∈ p) : (systemGraph S).Reachable v w := by
  have hp0 : p ≠ [] := List.ne_nil_of_length_pos (by have := (hS.1 _ hp).1; omega)
  obtain ⟨a, q, rfl⟩ := List.exists_cons_of_ne_nil hp0
  have H := reach_head a q (fun e he =>
    SimpleGraph.Adj.reachable ((adj_iff hS).2 (Or.inl (mem_edges.2 ⟨_, hp, he⟩))))
  exact (H v hv).symm.trans (H w hw)

theorem reach_of_rtg {S : List (List (Vertex d))} (hS : IsPathSystem S) {x y : Vertex d}
    (h : Relation.ReflTransGen (netAdj (netOf S)) x y) : (systemGraph S).Reachable x y := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ hbc ih =>
    obtain ⟨e, he, hxy⟩ := hbc
    simp only [netOf, Multiset.mem_coe, List.mem_map] at he
    obtain ⟨p, hp, rfl⟩ := he
    have hp0 : p ≠ [] := List.ne_nil_of_length_pos (by have := (hS.1 _ hp).1; omega)
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ih.trans (path_reach hS hp ?_ ?_)
      · rw [← h1]; exact headD_mem hp0
      · rw [← h2]; exact getLastD_mem hp0
    · refine ih.trans (path_reach hS hp ?_ ?_)
      · rw [← h2]; exact getLastD_mem hp0
      · rw [← h1]; exact headD_mem hp0

end BridgeNetwork

namespace BridgeCut
open BridgeNetwork

/-- **The lattice form of the network.** A path system in the cube whose points are inner points
of the cube, except for the ends `A` and `C`, gives a bridge as soon as its abstract network is
connected from `A`, has effective resistance `R` between `A` and `C`, and forces the
divisibility by `n`. -/
theorem networkPart_holds (d : ℕ) : NetworkPart d := by
  intro K A C R n S hS hcube hin hreach h2T hdiv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    rcases (adj_iff hS).1 hxy with h | h
    · exact adj_nn hS h
    · exact (adj_nn hS h).symm
  · intro x y hxy
    obtain ⟨p, hp, l₁, l₂, hl⟩ : ∃ p ∈ S, ∃ l₁ l₂,
        p = l₁ ++ x :: y :: l₂ ∨ p = l₁ ++ y :: x :: l₂ := by
      rcases (adj_iff hS).1 hxy with h | h
      · obtain ⟨p, hp, he⟩ := mem_edges.1 h
        obtain ⟨l₁, l₂, hl⟩ := mem_zip_tail_iff.1 he
        exact ⟨p, hp, l₁, l₂, Or.inl hl⟩
      · obtain ⟨p, hp, he⟩ := mem_edges.1 h
        obtain ⟨l₁, l₂, hl⟩ := mem_zip_tail_iff.1 he
        exact ⟨p, hp, l₁, l₂, Or.inr hl⟩
    have hx : x ∈ p := by rcases hl with hl | hl <;> rw [hl] <;> simp
    have hy : y ∈ p := by rcases hl with hl | hl <;> rw [hl] <;> simp
    refine ⟨hcube p hp x hx, hcube p hp y hy, ?_⟩
    by_contra hno
    push Not at hno
    obtain ⟨hlen, hnd, -⟩ := hS.1 p hp
    have ex := ((hin p hp x hx).resolve_left hno.1).2
    have ey := ((hin p hp y hy).resolve_left hno.2).2
    rcases hl with hl | hl
    · exact not_both_end hnd hlen hl ex ey
    · exact not_both_end hnd hlen hl ey ex
  · intro x y hxy
    obtain ⟨p, hp, hx⟩ : ∃ p ∈ S, x ∈ p := by
      rcases (adj_iff hS).1 hxy with h | h
      · obtain ⟨p, hp, he⟩ := mem_edges.1 h; exact ⟨p, hp, (mem_of_mem_zip_tail he).1⟩
      · obtain ⟨p, hp, he⟩ := mem_edges.1 h; exact ⟨p, hp, (mem_of_mem_zip_tail he).2⟩
    have hp0 : p ≠ [] := List.ne_nil_of_length_pos (by have := (hS.1 _ hp).1; omega)
    have hmem : (p.headD 0, p.getLastD 0, p.length - 1) ∈ netOf S :=
      Multiset.mem_coe.2 (List.mem_map.2 ⟨p, hp, rfl⟩)
    exact (reach_of_rtg hS (hreach _ hmem)).trans (path_reach hS hp (headD_mem hp0) hx)
  · intro u hu x hx hxi
    have h0 := current_zero hS hin hu
    obtain ⟨hA, hC⟩ := h2T u h0
    rw [flux_eq_current hS (fun p hp => linear hS hin hu hp)
      (fun p hp hxp => ((hin p hp x hxp).resolve_left hxi).2)]
    split_ifs with h1 h2
    · rw [h1]; exact hA
    · rw [h2]; exact hC
    · exact h0 x h1 h2
  · intro u hu
    refine hdiv u (current_zero hS hin hu) ?_
    intro e he
    simp only [netOf, Multiset.mem_coe, List.mem_map] at he
    obtain ⟨p, hp, rfl⟩ := he
    obtain ⟨c, hc, htot⟩ := linear hS hin hu hp
    obtain ⟨hlen, -, -⟩ := hS.1 p hp
    obtain ⟨a, q, hpa⟩ :=
      List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega) : p ≠ [])
    obtain ⟨b, r, hqbr⟩ := List.exists_cons_of_ne_nil
      (show q ≠ [] by rintro rfl; rw [hpa] at hlen; simp at hlen)
    have hp' : p = a :: b :: r := by rw [hpa, hqbr]
    have hstep : ((u b : ℤ) : ℝ) - ((u a : ℤ) : ℝ) = c :=
      hc (a, b) (mem_zip_tail_iff.2 ⟨[], r, by simp [hp']⟩)
    have hhead : p.headD 0 = a := by rw [hp']; rfl
    have htot' : ((u (p.getLastD 0) : ℤ) : ℝ) - ((u a : ℤ) : ℝ) =
        ((p.length - 1 : ℕ) : ℝ) * (((u b : ℤ) : ℝ) - ((u a : ℤ) : ℝ)) := by
      rw [hstep]; rw [hhead] at htot; exact htot
    show ((p.length - 1 : ℕ) : ℤ) ∣ u (p.getLastD 0) - u (p.headD 0)
    rw [hhead]
    refine ⟨u b - u a, ?_⟩
    exact_mod_cast htot'

end BridgeCut

end IntegerRigidity
