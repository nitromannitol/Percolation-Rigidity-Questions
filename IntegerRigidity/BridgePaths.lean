/-
Common lemmas on explicit lattice paths, used by the parts of the folded bridge: straight
segments, combs, the joining of two paths that meet only in the common end, and loop data with a
given total width. The result is about Problem 1.4.

A comb is treated over any additive group, so that paths can be built in two or three integer
coordinates and then carried into the lattice by a map that keeps unit steps.
-/
import IntegerRigidity.BridgeCut

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BridgePaths

section Generic

variable {G H : Type*}

/-- A simple path for the relation `A` from `x` to `y`. -/
def IsPath (A : G → G → Prop) (p : List G) (x y : G) : Prop :=
  p.head? = some x ∧ p.getLast? = some y ∧ p.Nodup ∧ p.IsChain A

lemma IsPath.cons_tail {A : G → G → Prop} {p : List G} {x y : G} (h : IsPath A p x y) :
    p = x :: p.tail := by
  obtain ⟨hh, -⟩ := h
  cases p with
  | nil => simp at hh
  | cons a l => simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; rfl

/-- Two paths that meet only in the common end give one path. -/
lemma IsPath.append {A : G → G → Prop} {p q : List G} {x y z : G} (hp : IsPath A p x y)
    (hq : IsPath A q y z) (hm : ∀ c ∈ p, c ∈ q → c = y) : IsPath A (p ++ q.tail) x z := by
  have hqc := hq.cons_tail
  obtain ⟨p0, rfl⟩ := List.getLast?_eq_some_iff.1 hp.2.1
  obtain ⟨-, hqlast, hqn, hqch⟩ := hq
  rw [hqc] at hqlast hqn hqch
  have hyq : y ∉ q.tail := (List.nodup_cons.1 hqn).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.head?_append, hp.1]
    rfl
  · rw [List.append_assoc, List.singleton_append, List.getLast?_append, hqlast]
    rfl
  · refine List.nodup_append.2 ⟨hp.2.2.1, (List.nodup_cons.1 hqn).2, fun a ha b hb hab => ?_⟩
    subst hab
    have : a = y := hm a ha (by rw [hqc]; exact List.mem_cons_of_mem _ hb)
    exact hyq (this ▸ hb)
  · rw [List.append_assoc, List.singleton_append]
    exact List.isChain_split.2 ⟨hp.2.2.2, hqch⟩

lemma mem_append_tail {p q : List G} {c : G} (h : c ∈ p ++ q.tail) : c ∈ p ∨ c ∈ q :=
  (List.mem_append.1 h).imp id List.mem_of_mem_tail

lemma length_append_tail (p q : List G) :
    (p ++ q.tail).length = p.length + (q.length - 1) := by
  simp

lemma IsPath.reverse {A : G → G → Prop} {p : List G} {x y : G} (hp : IsPath A p x y)
    (hA : ∀ a b, A a b → A b a) : IsPath A p.reverse y x := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  refine ⟨by rw [List.head?_reverse]; exact h2, by rw [List.getLast?_reverse]; exact h1,
    List.nodup_reverse.2 h3, List.isChain_reverse.2 ?_⟩
  exact h4.imp fun a b h => hA a b h

lemma IsPath.map {A : G → G → Prop} {B : H → H → Prop} {p : List G} {x y : G}
    (hp : IsPath A p x y) (f : G → H) (hf : Function.Injective f)
    (hAB : ∀ a b, A a b → B (f a) (f b)) : IsPath B (p.map f) (f x) (f y) := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  refine ⟨by rw [List.head?_map, h1]; rfl, by rw [List.getLast?_map, h2]; rfl, h3.map hf, ?_⟩
  rw [List.isChain_map]
  exact h4.imp hAB

variable [AddCommGroup G] [AddCommGroup H]

/-- The straight segment of `n` steps from `x` in direction `v`. -/
def ray (x v : G) (n : ℕ) : List G := (List.range (n + 1)).map (fun k : ℕ => x + (k : ℤ) • v)

lemma length_ray (x v : G) (n : ℕ) : (ray x v n).length = n + 1 := by simp [ray]

lemma mem_ray {x v p : G} {n : ℕ} : p ∈ ray x v n ↔ ∃ k : ℕ, k ≤ n ∧ p = x + (k : ℤ) • v := by
  simp only [ray, List.mem_map, List.mem_range, Nat.lt_succ_iff]
  exact ⟨fun ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩, fun ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩⟩

lemma ray_eq_cons (x v : G) (n : ℕ) :
    ray x v n = x :: (List.range' 1 n).map (fun k : ℕ => x + (k : ℤ) • v) := by
  rw [ray, List.range_eq_range', List.range'_succ, List.map_cons]
  simp

lemma ray_succ (x v : G) (n : ℕ) :
    ray x v (n + 1) = ray x v n ++ [x + ((n : ℤ) + 1) • v] := by
  rw [ray, List.range_succ, List.map_append, ray, List.map_cons, List.map_nil, Nat.cast_add,
    Nat.cast_one]

lemma head?_ray (x v : G) (n : ℕ) : (ray x v n).head? = some x := by
  rw [ray_eq_cons]
  rfl

lemma getLast?_ray (x v : G) (n : ℕ) : (ray x v n).getLast? = some (x + (n : ℤ) • v) := by
  rw [ray, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.getLast?_concat]

lemma isChain_ray {A : G → G → Prop} {x v : G} (n : ℕ) (hv : ∀ p, A p (p + v)) :
    (ray x v n).IsChain A := by
  rw [ray, List.isChain_map, List.isChain_range]
  intro m _
  have e : x + ((m.succ : ℕ) : ℤ) • v = x + (m : ℤ) • v + v := by
    rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]
  rw [e]
  exact hv _

lemma nodup_ray {x v : G} (n : ℕ) (hv : ∀ a b : ℤ, a • v = b • v → a = b) :
    (ray x v n).Nodup := by
  refine (List.nodup_range).map fun a b h => ?_
  exact_mod_cast hv _ _ (add_left_cancel h)

lemma isPath_ray {A : G → G → Prop} {x v y : G} {n : ℕ} (hv : ∀ p, A p (p + v))
    (hinj : ∀ a b : ℤ, a • v = b • v → a = b) (hy : x + (n : ℤ) • v = y) :
    IsPath A (ray x v n) x y :=
  ⟨head?_ray _ _ _, hy ▸ getLast?_ray _ _ _, nodup_ray _ hinj, isChain_ray _ hv⟩

/-- A comb with the loop width of row `t` given by `W t`. -/
def gcomb (x u v : G) (h : ℕ) (W : ℕ → ℕ) : List G :=
  (List.range h).flatMap (fun t : ℕ => (x + (t : ℤ) • u) ::
    ((List.range' 1 (W t)).map (fun k : ℕ => x + (t : ℤ) • u + (k : ℤ) • v) ++
      ((List.range' 1 (W t)).reverse).map
        (fun k : ℕ => x + ((t : ℤ) + 1) • u + (k : ℤ) • v))) ++ [x + (h : ℤ) • u]

/-- The part of the comb between row `h` and row `h + 1`, from the start of row `h` on. -/
lemma gcomb_succ (x u v : G) (h : ℕ) (W : ℕ → ℕ) :
    gcomb x u v (h + 1) W =
      (List.range h).flatMap (fun t : ℕ => (x + (t : ℤ) • u) ::
        ((List.range' 1 (W t)).map (fun k : ℕ => x + (t : ℤ) • u + (k : ℤ) • v) ++
          ((List.range' 1 (W t)).reverse).map
            (fun k : ℕ => x + ((t : ℤ) + 1) • u + (k : ℤ) • v))) ++
      (ray (x + (h : ℤ) • u) v (W h) ++ (ray (x + ((h : ℤ) + 1) • u) v (W h)).reverse) := by
  rw [gcomb, List.range_succ, List.flatMap_append, List.append_assoc, ray_eq_cons, ray_eq_cons,
    List.reverse_cons, ← List.map_reverse]
  simp

lemma getLast?_gcomb (x u v : G) (h : ℕ) (W : ℕ → ℕ) :
    (gcomb x u v h W).getLast? = some (x + (h : ℤ) • u) := by
  rw [gcomb, List.getLast?_concat]

lemma gcomb_zero (x u v : G) (W : ℕ → ℕ) : gcomb x u v 0 W = [x] := by simp [gcomb]

lemma head?_gcomb (x u v : G) (h : ℕ) (W : ℕ → ℕ) : (gcomb x u v h W).head? = some x := by
  induction h with
  | zero => rw [gcomb_zero]; rfl
  | succ h ih =>
    rw [gcomb_succ]
    rw [gcomb] at ih
    revert ih
    generalize (List.range h).flatMap _ = D
    intro ih
    cases D with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at ih ⊢
      rw [ray_eq_cons, ih]
      rfl
    | cons a l => simpa using ih

lemma length_gcomb (x u v : G) (h : ℕ) (W : ℕ → ℕ) :
    (gcomb x u v h W).length = h + 1 + 2 * ∑ t ∈ Finset.range h, W t := by
  induction h with
  | zero => simp [gcomb_zero]
  | succ h ih =>
    rw [gcomb_succ, List.length_append, List.length_append, List.length_reverse, length_ray,
      length_ray]
    rw [gcomb, List.length_append, List.length_singleton] at ih
    rw [Finset.sum_range_succ]
    omega

lemma mem_gcomb {x u v p : G} {h : ℕ} {W : ℕ → ℕ} (hp : p ∈ gcomb x u v h W) :
    ∃ t k : ℕ, p = x + (t : ℤ) • u + (k : ℤ) • v ∧ t ≤ h ∧
      (k = 0 ∨ ∃ s, s < h ∧ (t = s ∨ t = s + 1) ∧ k ≤ W s ∧ 0 < W s) := by
  induction h with
  | zero =>
    rw [gcomb_zero, List.mem_singleton] at hp
    exact ⟨0, 0, by simp [hp], le_rfl, Or.inl rfl⟩
  | succ h ih =>
    rw [gcomb_succ, List.mem_append, List.mem_append, List.mem_reverse, mem_ray, mem_ray] at hp
    rcases hp with hp | ⟨k, hk, hp⟩ | ⟨k, hk, hp⟩
    · have : p ∈ gcomb x u v h W := by
        rw [gcomb]
        exact List.mem_append_left _ hp
      obtain ⟨t, k, e, ht, hc⟩ := ih this
      refine ⟨t, k, e, Nat.le_succ_of_le ht, hc.imp id ?_⟩
      rintro ⟨s, hs, hr⟩
      exact ⟨s, Nat.lt_succ_of_lt hs, hr⟩
    · refine ⟨h, k, hp, Nat.le_succ h, ?_⟩
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exact Or.inl h0
      · exact Or.inr ⟨h, Nat.lt_succ_self h, Or.inl rfl, hk, lt_of_lt_of_le h0 hk⟩
    · refine ⟨h + 1, k, by push_cast; exact hp, le_rfl, ?_⟩
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exact Or.inl h0
      · exact Or.inr ⟨h, Nat.lt_succ_self h, Or.inr rfl, hk, lt_of_lt_of_le h0 hk⟩

/-- The directions `u`, `v` are independent. -/
def Indep (u v : G) : Prop := ∀ a b a' b' : ℤ, a • u + b • v = a' • u + b' • v → a = a' ∧ b = b'

lemma Indep.coords {u v x : G} (h : Indep u v) {a b a' b' : ℤ}
    (e : x + a • u + b • v = x + a' • u + b' • v) : a = a' ∧ b = b' := by
  rw [add_assoc, add_assoc] at e
  exact h _ _ _ _ (add_left_cancel e)

/-- A comb is a simple path when loops are not on consecutive rows. -/
lemma isPath_gcomb {A : G → G → Prop} {x u v y : G} {h : ℕ} {W : ℕ → ℕ}
    (hu : ∀ p, A p (p + u)) (hv : ∀ p, A p (p + v)) (hvs : ∀ p, A (p + v) p) (hind : Indep u v)
    (hgap : ∀ s, W s = 0 ∨ W (s + 1) = 0) (hy : x + (h : ℤ) • u = y) :
    IsPath A (gcomb x u v h W) x y := by
  subst hy
  refine ⟨head?_gcomb _ _ _ _ _, getLast?_gcomb _ _ _ _ _, ?_⟩
  have hinj : ∀ a b : ℤ, a • v = b • v → a = b := fun a b e =>
    (hind 0 a 0 b (by rw [e])).2
  induction h with
  | zero => rw [gcomb_zero]; exact ⟨List.nodup_singleton _, List.isChain_singleton _⟩
  | succ h ih =>
    have hmem := @mem_gcomb G _ x u v
    have hgc : gcomb x u v h W = (List.range h).flatMap (fun t : ℕ => (x + (t : ℤ) • u) ::
        ((List.range' 1 (W t)).map (fun k : ℕ => x + (t : ℤ) • u + (k : ℤ) • v) ++
          ((List.range' 1 (W t)).reverse).map
            (fun k : ℕ => x + ((t : ℤ) + 1) • u + (k : ℤ) • v))) ++ [x + (h : ℤ) • u] := rfl
    rw [gcomb_succ]
    obtain ⟨ihn, ihc⟩ := ih
    revert hgc
    generalize (List.range h).flatMap _ = D
    intro hgc
    set a := x + (h : ℤ) • u with ha
    set b := x + ((h : ℤ) + 1) • u with hb
    have hab : ∀ k : ℕ, b + (k : ℤ) • v = a + (k : ℤ) • v + u := by
      intro k
      rw [hb, ha, add_smul, one_smul]
      abel
    have hDa : ∀ p ∈ D, p ≠ a := by
      intro p hp e
      rw [hgc] at ihn
      exact (List.nodup_append.1 ihn).2.2 p hp a (List.mem_singleton_self _) e
    have hDg : ∀ p ∈ D, p ∈ gcomb x u v h W := fun p hp => by
      rw [hgc]; exact List.mem_append_left _ hp
    constructor
    · refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
      · rw [hgc] at ihn
        exact (List.nodup_append.1 ihn).1
      · refine List.nodup_append.2 ⟨nodup_ray _ hinj,
          List.nodup_reverse.2 (nodup_ray _ hinj), ?_⟩
        intro p hp q hq e
        subst e
        obtain ⟨k, -, ek⟩ := mem_ray.1 hp
        obtain ⟨k', -, ek'⟩ := mem_ray.1 (List.mem_reverse.1 hq)
        have := (hind.coords (ek.symm.trans ek')).1
        omega
      · intro p hp q hq e
        subst e
        have hpg := hDg p hp
        obtain ⟨t, j, et, ht, hc⟩ := hmem hpg
        rcases List.mem_append.1 hq with hq | hq
        · obtain ⟨k, hk, ek⟩ := mem_ray.1 hq
          rcases Nat.eq_zero_or_pos k with h0 | h0
          · exact hDa p hp (by rw [ek, h0]; simp)
          · obtain ⟨e1, e2⟩ := hind.coords (et.symm.trans ek)
            have e1' : t = h := by exact_mod_cast e1
            have e2' : j = k := by exact_mod_cast e2
            rcases hc with hc | ⟨s, hs, hts, hjs, hs0⟩
            · omega
            · have hsh : s + 1 = h := by omega
              rcases hgap s with hg | hg
              · omega
              · rw [hsh] at hg
                omega
        · obtain ⟨k, -, ek⟩ := mem_ray.1 (List.mem_reverse.1 hq)
          have := (hind.coords (et.symm.trans ek)).1
          omega
    · have hray : ray a v (W h) ++ (ray b v (W h)).reverse =
          a :: ((List.range' 1 (W h)).map (fun k : ℕ => a + (k : ℤ) • v) ++
            (ray b v (W h)).reverse) := by
        rw [ray_eq_cons a, List.cons_append]
      have hch : (ray a v (W h) ++ (ray b v (W h)).reverse).IsChain A := by
        refine List.isChain_append.2 ⟨isChain_ray _ hv, List.isChain_reverse.2 ?_, ?_⟩
        · rw [ray, List.isChain_map, List.isChain_range]
          intro m _
          have e : b + ((m.succ : ℕ) : ℤ) • v = b + (m : ℤ) • v + v := by
            rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
            abel
          change A (b + ((m.succ : ℕ) : ℤ) • v) (b + (m : ℤ) • v)
          rw [e]
          exact hvs _
        · intro p hp q hq
          rw [getLast?_ray, Option.mem_some_iff] at hp
          rw [List.head?_reverse, getLast?_ray, Option.mem_some_iff] at hq
          subst hp hq
          rw [hab]
          exact hu _
      rw [hray] at hch ⊢
      rw [hgc] at ihc
      exact List.isChain_split.2 ⟨ihc, hch⟩

lemma map_gcomb (f : G → H) {x u v : G} {x' u' v' : H} (h : ℕ) (W : ℕ → ℕ)
    (hf : ∀ t k : ℕ, f (x + (t : ℤ) • u + (k : ℤ) • v) = x' + (t : ℤ) • u' + (k : ℤ) • v') :
    (gcomb x u v h W).map f = gcomb x' u' v' h W := by
  have h0 : ∀ t : ℕ, f (x + (t : ℤ) • u) = x' + (t : ℤ) • u' := fun t => by
    simpa using hf t 0
  have h1 : ∀ t k : ℕ, f (x + ((t : ℤ) + 1) • u + (k : ℤ) • v)
      = x' + ((t : ℤ) + 1) • u' + (k : ℤ) • v' := fun t k => by
    simpa using hf (t + 1) k
  simp only [gcomb, List.map_append, List.map_flatMap, List.map_cons, List.map_map,
    List.map_nil, Function.comp_def, hf, h0, h1]

end Generic

/-! ### Loop data -/

open IntegerRigidity

/-- The loop width that the data `L` gives to row `t`. -/
def width (L : List (ℕ × ℕ)) (t : ℕ) : ℕ := (List.lookup t L).getD 0

lemma width_cons (r a t : ℕ) (L : List (ℕ × ℕ)) :
    width ((r, a) :: L) t = if t = r then a else width L t := by
  unfold width
  rw [List.lookup_cons]
  by_cases h : t = r
  · simp [h]
  · rw [if_neg h, beq_false_of_ne h]

lemma mem_of_width_pos {L : List (ℕ × ℕ)} {t : ℕ} (h : 0 < width L t) : (t, width L t) ∈ L := by
  induction L with
  | nil => simp [width] at h
  | cons e L ih =>
    obtain ⟨r, a⟩ := e
    rw [width_cons] at h ⊢
    split at h
    · next e => subst e; simp
    · next e => rw [if_neg e]; exact List.mem_cons_of_mem _ (ih h)

lemma width_bounds {L : List (ℕ × ℕ)} {rows : Set ℕ} {wmax t : ℕ}
    (h : BridgeCut.CombData L rows wmax) (ht : 0 < width L t) : t ∈ rows ∧ width L t ≤ wmax := by
  have := h.1 _ (mem_of_width_pos ht)
  exact ⟨this.1, this.2.2⟩

lemma width_gap {L : List (ℕ × ℕ)} {rows : Set ℕ} {wmax : ℕ}
    (h : BridgeCut.CombData L rows wmax) (s : ℕ) : width L s = 0 ∨ width L (s + 1) = 0 := by
  by_contra hc
  rw [not_or] at hc
  have h1 := mem_of_width_pos (Nat.pos_of_ne_zero hc.1)
  have h2 := mem_of_width_pos (Nat.pos_of_ne_zero hc.2)
  have hsym : Std.Symm (fun e f : ℕ × ℕ => e.1 + 3 ≤ f.1 ∨ f.1 + 3 ≤ e.1) :=
    ⟨fun _ _ h => h.symm⟩
  have := h.2.forall h1 h2 (fun e => by
    have := congrArg Prod.fst e
    simp at this)
  simp only at this
  omega

lemma sum_width {L : List (ℕ × ℕ)} {h : ℕ} (hn : (L.map Prod.fst).Nodup)
    (hlt : ∀ e ∈ L, e.1 < h) : ∑ t ∈ Finset.range h, width L t = (L.map Prod.snd).sum := by
  induction L with
  | nil => simp [width]
  | cons e L ih =>
    obtain ⟨r, a⟩ := e
    rw [List.map_cons, List.nodup_cons] at hn
    have h0 : width L r = 0 := by
      by_contra hc
      exact hn.1 (List.mem_map.2 ⟨_, mem_of_width_pos (Nat.pos_of_ne_zero hc), rfl⟩)
    have hsplit : ∀ t, width ((r, a) :: L) t = (if t = r then a else 0) + width L t := by
      intro t
      rw [width_cons]
      split
      · next e => rw [e, h0, add_zero]
      · rw [zero_add]
    have hr : r ∈ Finset.range h := Finset.mem_range.2 (hlt (r, a) List.mem_cons_self)
    rw [Finset.sum_congr rfl fun t _ => hsplit t, Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos hr, ih hn.2 fun e he => hlt e (List.mem_cons_of_mem _ he)]
    simp

/-- Fill the listed rows with loops of width at most `W` until the total is `T`. -/
def fill (W : ℕ) : List ℕ → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | r :: rs, T => if T = 0 then [] else (r, min W T) :: fill W rs (T - min W T)

lemma fill_spec (W : ℕ) (hW : 1 ≤ W) (rs : List ℕ) (T : ℕ) (hT : T ≤ W * rs.length) :
    ((fill W rs T).map Prod.fst).Sublist rs ∧ ((fill W rs T).map Prod.snd).sum = T ∧
      ∀ e ∈ fill W rs T, 1 ≤ e.2 ∧ e.2 ≤ W := by
  induction rs generalizing T with
  | nil =>
    have : T = 0 := by simpa using hT
    simp [fill, this]
  | cons r rs ih =>
    rw [fill]
    split
    · next h => simp [h]
    · next h =>
      rw [List.length_cons, Nat.mul_succ] at hT
      obtain ⟨h1, h2, h3⟩ := ih (T - min W T) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [List.map_cons]
        exact h1.cons_cons r
      · rw [List.map_cons, List.sum_cons, h2]
        exact Nat.add_sub_cancel' (min_le_right W T)
      · intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact ⟨by simp only; omega, min_le_left W T⟩
        · exact h3 e he

/-- Loop data on the rows `r₀, r₀ + 3, ...` with total width `T`. -/
lemma exists_loops (r₀ n W T h lo hi : ℕ) (hW : 1 ≤ W) (hT : T ≤ W * n) (hlo : lo ≤ r₀)
    (hhi : r₀ + 3 * n ≤ hi + 3) (hh : hi < h) :
    ∃ L : List (ℕ × ℕ), BridgeCut.CombData L (Set.Icc lo hi) W ∧
      ∑ t ∈ Finset.range h, width L t = T := by
  set rs := (List.range n).map (fun i => r₀ + 3 * i) with hrs
  have hrsp : rs.Pairwise (fun a b => a + 3 ≤ b) := by
    rw [hrs, List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => by omega
  obtain ⟨h1, h2, h3⟩ := fill_spec W hW rs T (by simpa [hrs] using hT)
  have hrow : ∀ e ∈ fill W rs T, lo ≤ e.1 ∧ e.1 ≤ hi := by
    intro e he
    have : e.1 ∈ rs := h1.subset (List.mem_map.2 ⟨e, he, rfl⟩)
    obtain ⟨i, hi', e'⟩ := List.mem_map.1 this
    rw [List.mem_range] at hi'
    omega
  have hp := hrsp.sublist h1
  refine ⟨fill W rs T, ⟨fun e he => ⟨hrow e he, h3 e he⟩, ?_⟩, ?_⟩
  · exact (List.pairwise_map.1 hp).imp fun h => Or.inl h
  · rw [sum_width, h2]
    · exact hp.imp fun h => by omega
    · exact fun e he => lt_of_le_of_lt (hrow e he).2 hh

end BridgePaths
