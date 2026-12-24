/-
The effective resistance of the two-rail ladders built from the digits of a continued fraction,
by induction on the digits. This is a part of the proof of the bridge piece, in the work on
Problem 1.4.

One digit `b` gives a single edge. If the flag is `true` the edge has length `480 b` (480 for the
digit 1, 2400 for the digit 5). If it is `false` its length is `480 / b` (480 and 96).
-/
import IntegerRigidity.BridgeCut

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntegerRigidity.BridgeCut

/-! ### Currents of a network built edge by edge -/

lemma current_cons {α : Type} [DecidableEq α] (e : α × α × ℕ) (E : Net α) (φ : α → ℝ) (x : α) :
    current (e ::ₘ E) φ x = ((if e.1 = x then (φ x - φ e.2.1) / e.2.2 else 0) +
      (if e.2.1 = x then (φ x - φ e.1) / e.2.2 else 0)) + current E φ x := by
  simp [current]

lemma current_zero {α : Type} [DecidableEq α] (φ : α → ℝ) (x : α) :
    current (0 : Net α) φ x = 0 := by
  simp [current]

/-- No current leaves a node that lies on no edge. -/
lemma current_eq_zero_of_forall {α : Type} [DecidableEq α] (E : Net α) (φ : α → ℝ) (x : α)
    (h : ∀ e ∈ E, e.1 ≠ x ∧ e.2.1 ≠ x) : current E φ x = 0 := by
  refine Multiset.sum_eq_zero fun y hy => ?_
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 hy
  rw [if_neg (h e he).1, if_neg (h e he).2, add_zero]

lemma netAdj_mono {α : Type} {E F : Net α} (h : ∀ e ∈ E, e ∈ F) {a b : α}
    (hab : Relation.ReflTransGen (netAdj E) a b) : Relation.ReflTransGen (netAdj F) a b :=
  Relation.ReflTransGen.mono
    (fun _ _ (hxy : netAdj E _ _) =>
      let ⟨e, he, h'⟩ := hxy
      ⟨e, h e he, h'⟩) _ _ hab

/-! ### The induction -/

/-- What the induction carries: the nodes have index at least `k`, the resistance between the two
first nodes is `R`, the second of them is reached from the first, and so is every edge. -/
structure LadderGood (k : ℕ) (E : Net (ℕ × Bool)) (R : ℝ) : Prop where
  index : ∀ e ∈ E, k ≤ e.1.1 ∧ k ≤ e.2.1.1
  res : IsTwoTerminal E (k, false) (k, true) R
  across : Relation.ReflTransGen (netAdj E) (k, false) (k, true)
  reach : NetReach E (k, false)

/-- A single edge. -/
lemma ladderGood_single (k ℓ : ℕ) :
    LadderGood k (((k, false), (k, true), ℓ) ::ₘ 0) (ℓ : ℝ) := by
  refine ⟨fun e he => ?_, fun φ _ => ?_, ?_, fun e he => ?_⟩
  · rw [Multiset.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨le_rfl, le_rfl⟩
    · exact absurd he (Multiset.notMem_zero _)
  · constructor <;> rw [current_cons, current_zero] <;> simp
  · exact Relation.ReflTransGen.single
      ⟨_, Multiset.mem_cons_self _ _, Or.inl ⟨rfl, rfl⟩⟩
  · rw [Multiset.mem_cons] at he
    rcases he with rfl | he
    · exact Relation.ReflTransGen.refl
    · exact absurd he (Multiset.notMem_zero _)

/-- A rung in parallel. -/
lemma ladderGood_rung (k ℓ : ℕ) {E : Net (ℕ × Bool)} {r R : ℝ} (h : LadderGood k E r)
    (hR : (ℓ : ℝ)⁻¹ + r⁻¹ = R⁻¹) : LadderGood k (((k, false), (k, true), ℓ) ::ₘ E) R := by
  have sub : ∀ e ∈ E, e ∈ ((k, false), (k, true), ℓ) ::ₘ E :=
    fun e he => Multiset.mem_cons_of_mem he
  refine ⟨fun e he => ?_, fun φ hφ => ?_, ?_, fun e he => ?_⟩
  · rcases Multiset.mem_cons.1 he with rfl | he
    · exact ⟨le_rfl, le_rfl⟩
    · exact h.index e he
  · have harm : ∀ x, x ≠ (k, false) → x ≠ (k, true) → current E φ x = 0 := by
      intro x h1 h2
      have := hφ x h1 h2
      rwa [current_cons, if_neg (Ne.symm h1), if_neg (Ne.symm h2), add_zero, zero_add] at this
    obtain ⟨ha, hc⟩ := h.res φ harm
    have ne : (k, false) ≠ (k, true) := by simp
    constructor
    · rw [current_cons, if_pos rfl, if_neg (Ne.symm ne), add_zero, ha,
        div_eq_mul_inv _ R, ← hR]
      ring
    · rw [current_cons, if_neg ne, if_pos rfl, zero_add, hc, div_eq_mul_inv _ R, ← hR]
      ring
  · exact Relation.ReflTransGen.single
      ⟨_, Multiset.mem_cons_self _ _, Or.inl ⟨rfl, rfl⟩⟩
  · rcases Multiset.mem_cons.1 he with rfl | he
    · exact Relation.ReflTransGen.refl
    · exact netAdj_mono sub (h.reach e he)

/-- One step in series on each of the two rails. -/
lemma ladderGood_series (k x y : ℕ) (hx : 0 < x) (hy : 0 < y) {E : Net (ℕ × Bool)} {r : ℝ}
    (hr : 0 < r) (h : LadderGood (k + 1) E r) :
    LadderGood k (((k, false), (k + 1, false), x) ::ₘ ((k, true), (k + 1, true), y) ::ₘ E)
      ((x : ℝ) + r + y) := by
  set F := ((k, false), (k + 1, false), x) ::ₘ ((k, true), (k + 1, true), y) ::ₘ E with hF
  have sub : ∀ e ∈ E, e ∈ F :=
    fun e he => Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem he)
  have m1 : ((k, false), (k + 1, false), x) ∈ F := Multiset.mem_cons_self _ _
  have m2 : ((k, true), (k + 1, true), y) ∈ F :=
    Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
  have s1 : Relation.ReflTransGen (netAdj F) (k, false) (k + 1, false) :=
    Relation.ReflTransGen.single ⟨_, m1, Or.inl ⟨rfl, rfl⟩⟩
  have s2 : Relation.ReflTransGen (netAdj F) (k, false) (k + 1, true) :=
    s1.trans (netAdj_mono sub h.across)
  have s3 : Relation.ReflTransGen (netAdj F) (k, false) (k, true) :=
    s2.tail ⟨_, m2, Or.inr ⟨rfl, rfl⟩⟩
  refine ⟨fun e he => ?_, fun φ hφ => ?_, s3, fun e he => ?_⟩
  · rcases Multiset.mem_cons.1 he with rfl | he
    · exact ⟨le_rfl, Nat.le_succ k⟩
    rcases Multiset.mem_cons.1 he with rfl | he
    · exact ⟨le_rfl, Nat.le_succ k⟩
    have := h.index e he
    omega
  · have low : ∀ b : Bool, current E φ (k, b) = 0 := by
      intro b
      refine current_eq_zero_of_forall E φ _ fun e he => ?_
      have := h.index e he
      constructor <;> intro c <;> rw [c] at this <;> simp at this
    have harm : ∀ z, z ≠ (k + 1, false) → z ≠ (k + 1, true) → current E φ z = 0 := by
      intro z h1 h2
      by_cases hz1 : z = (k, false)
      · rw [hz1]; exact low false
      by_cases hz2 : z = (k, true)
      · rw [hz2]; exact low true
      have := hφ z hz1 hz2
      rwa [hF, current_cons, current_cons, if_neg (Ne.symm hz1), if_neg (Ne.symm h1),
        if_neg (Ne.symm hz2), if_neg (Ne.symm h2), add_zero, zero_add, zero_add] at this
    obtain ⟨ha, hc⟩ := h.res φ harm
    have hp := hφ (k + 1, false) (by simp) (by simp)
    have hq := hφ (k + 1, true) (by simp) (by simp)
    simp [hF, current_cons, ha] at hp
    simp [hF, current_cons, hc] at hq
    have x0 : (x : ℝ) ≠ 0 := by positivity
    have y0 : (y : ℝ) ≠ 0 := by positivity
    have r0 : r ≠ 0 := hr.ne'
    have R0 : (x : ℝ) + r + y ≠ 0 := by positivity
    set I : ℝ := (φ (k + 1, false) - φ (k + 1, true)) / r with hI
    have e1 : φ (k, false) - φ (k + 1, false) = x * I := by
      have : (φ (k + 1, false) - φ (k, false)) / x = -I := by linarith
      rw [div_eq_iff x0] at this
      linarith
    have e2 : φ (k + 1, true) - φ (k, true) = y * I := by
      have hq' : (φ (k + 1, true) - φ (k + 1, false)) / r = -I := by
        rw [hI]; ring
      have : (φ (k + 1, true) - φ (k, true)) / y = I := by linarith
      rw [div_eq_iff y0] at this
      linarith
    have e3 : φ (k + 1, false) - φ (k + 1, true) = r * I := by
      rw [hI]
      field_simp
    have e4 : φ (k, false) - φ (k, true) = ((x : ℝ) + r + y) * I := by
      linear_combination e1 + e2 + e3
    constructor
    · have : current F φ (k, false) = I := by
        simp [hF, current_cons, low false]
        rw [e1]
        field_simp
      rw [this, e4]
      field_simp
    · have : current F φ (k, true) = -I := by
        simp [hF, current_cons, low true]
        rw [show φ (k, true) - φ (k + 1, true) = -(y * I) by linarith]
        field_simp
      rw [this, show φ (k, true) - φ (k, false) = -(((x : ℝ) + r + y) * I) by linarith]
      field_simp
  · rcases Multiset.mem_cons.1 he with rfl | he
    · exact Relation.ReflTransGen.refl
    rcases Multiset.mem_cons.1 he with rfl | he
    · exact s3
    exact s1.trans (netAdj_mono sub (h.reach e he))

lemma cfFull_cons_cons (b c : ℕ) (l : List ℕ) :
    cfFull (b :: c :: l) = b + 1 / cfFull (c :: l) := by
  simp only [cfFull, continuedFractionValue]

lemma continuedFractionValue_nonneg : ∀ l : List ℕ, 0 ≤ continuedFractionValue l
  | [] => le_rfl
  | a :: l => by
    have := continuedFractionValue_nonneg l
    simp only [continuedFractionValue]
    positivity

lemma cfFull_pos (b : ℕ) (l : List ℕ) (hb : 1 ≤ b) : 0 < cfFull (b :: l) := by
  have := continuedFractionValue_nonneg l
  have : (1 : ℚ) ≤ b := by exact_mod_cast hb
  simp only [cfFull]
  linarith

lemma ladderGood_of_matches : ∀ (β : List ℕ) (s : Bool) (st : List Step) (k : ℕ),
    (∀ b ∈ β, 1 ≤ b ∧ b ≤ 5) → Matches s β st →
      LadderGood k (ladderNet k st) (if s then 480 * (cfFull β : ℝ) else 480 / (cfFull β : ℝ))
  | [], s, st, _, _, h => by
    cases s <;> simp [Matches] at h
  | [b], s, st, k, hβ, h => by
    have hb := (hβ b (by simp)).1
    have hb0 : (b : ℝ) ≠ 0 := by
      have : 0 < b := hb
      positivity
    have hcf : cfFull [b] = b := by simp [cfFull, continuedFractionValue]
    rcases st with _ | ⟨⟨x, y⟩ | ℓ, st⟩
    · cases s <;> simp [Matches] at h
    · cases s <;> simp [Matches] at h
    rcases st with _ | ⟨t, st⟩
    swap
    · cases s <;> simp [Matches] at h
    have key : (ℓ : ℝ) = if s then 480 * (cfFull [b] : ℝ) else 480 / (cfFull [b] : ℝ) := by
      rw [hcf]
      cases s
      · simp only [Matches] at h
        have e : (ℓ : ℝ) * b = 480 := by exact_mod_cast h
        simp only [Bool.false_eq_true, if_false, Rat.cast_natCast]
        rw [eq_div_iff hb0]
        exact e
      · simp only [Matches] at h
        simp only [if_true, Rat.cast_natCast]
        exact_mod_cast h
    rw [← key]
    simpa [ladderNet] using ladderGood_single k ℓ
  | b :: c :: β, s, st, k, hβ, h => by
    have hb := (hβ b (by simp)).1
    have hc := (hβ c (by simp)).1
    have htail : ∀ a ∈ c :: β, 1 ≤ a ∧ a ≤ 5 := fun a ha => hβ a (List.mem_cons_of_mem _ ha)
    have hb0 : (b : ℝ) ≠ 0 := by
      have : 0 < b := hb
      positivity
    have hτ : (0 : ℝ) < (cfFull (c :: β) : ℝ) := by exact_mod_cast cfFull_pos c β hc
    have hcons : (cfFull (b :: c :: β) : ℝ) = b + 1 / (cfFull (c :: β) : ℝ) := by
      rw [cfFull_cons_cons]
      push_cast
      ring
    have hsum : (0 : ℝ) < b + 1 / (cfFull (c :: β) : ℝ) := by
      have : (0 : ℝ) < b := by exact_mod_cast hb
      positivity
    cases s
    · rcases st with _ | ⟨⟨x, y⟩ | ℓ, st⟩
      · simp [Matches] at h
      · simp [Matches] at h
      simp only [Matches] at h
      obtain ⟨hℓ, hm⟩ := h
      have ih := ladderGood_of_matches (c :: β) true st k htail hm
      simp only [if_true] at ih
      simp only [Bool.false_eq_true, if_false, ladderNet]
      refine ladderGood_rung k ℓ ih ?_
      have e : (ℓ : ℝ) * b = 480 := by exact_mod_cast hℓ
      have eℓ : (ℓ : ℝ) = 480 / b := by
        rw [eq_div_iff hb0]; exact e
      rw [hcons, eℓ, inv_div, inv_div, mul_inv, add_div]
      field_simp
    · rcases st with _ | ⟨⟨x, y⟩ | ℓ, st⟩
      · simp [Matches] at h
      swap
      · simp [Matches] at h
      simp only [Matches] at h
      obtain ⟨hx, hy, hxy, hm⟩ := h
      have ih := ladderGood_of_matches (c :: β) false st (k + 1) htail hm
      simp only [Bool.false_eq_true, if_false] at ih
      simp only [if_true, ladderNet]
      have e : (x : ℝ) + y = 480 * b := by exact_mod_cast hxy
      have val : 480 * (cfFull (b :: c :: β) : ℝ) =
          (x : ℝ) + 480 / (cfFull (c :: β) : ℝ) + y := by
        rw [hcons, mul_add, ← e, mul_one_div]
        ring
      rw [val]
      exact ladderGood_series k x y hx hy (by positivity) ih

theorem ladderPart_holds : LadderPart := by
  intro s β st hβ h
  have g := ladderGood_of_matches β s st 0 hβ h
  exact ⟨g.res, g.reach⟩

end IntegerRigidity.BridgeCut
