/-
The two outer paths from a face vertex and a middle vertex of the large cube to the two ends of
the central part. Each goes straight inwards to the boundary of a smaller cube, crosses that
boundary and follows the first axis. Walks are built first and their loops erased afterwards. The
routes on the boundary of the cube are explicit; where a point has to be avoided, two routes
without common inner points are given. The result is about Problem 1.4.
-/
import IntegerRigidity.BridgeAsm

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BridgePaths

open IntegerRigidity BridgeCut LatticeProb.Percolation

variable {d : ℕ}

/-! ### Walks in a given set -/

/-- There is a walk from `x` to `y` in `S` with at most `n` steps. -/
def Go (S : Set (Vertex d)) (x y : Vertex d) (n : ℕ) : Prop :=
  ∃ w : (nearestNeighborGraph d).Walk x y, (∀ v ∈ w.support, v ∈ S) ∧ w.length ≤ n

lemma Go.refl {S : Set (Vertex d)} {x : Vertex d} (h : x ∈ S) (n : ℕ) : Go S x x n :=
  ⟨.nil, by simpa using h, Nat.zero_le _⟩

lemma Go.mono {S T : Set (Vertex d)} {x y : Vertex d} {n m : ℕ} (h : Go S x y n)
    (hS : ∀ v ∈ S, v ∈ T) (hn : n ≤ m) : Go T x y m := by
  obtain ⟨w, hw, hl⟩ := h
  exact ⟨w, fun v hv => hS v (hw v hv), hl.trans hn⟩

lemma Go.trans {S : Set (Vertex d)} {x y z : Vertex d} {n m : ℕ} (h : Go S x y n)
    (h' : Go S y z m) : Go S x z (n + m) := by
  obtain ⟨w, hw, hl⟩ := h
  obtain ⟨w', hw', hl'⟩ := h'
  refine ⟨w.append w', fun v hv => ?_, ?_⟩
  · rw [SimpleGraph.Walk.mem_support_append_iff] at hv
    exact hv.elim (hw v) (hw' v)
  · rw [SimpleGraph.Walk.length_append]
    omega

lemma Go.path {S : Set (Vertex d)} {x y : Vertex d} {n : ℕ} (h : Go S x y n) :
    ∃ p : List (Vertex d), IsLatticePath p x y ∧ (∀ v ∈ p, v ∈ S) ∧ p.length ≤ n + 1 := by
  obtain ⟨w, hw, hl⟩ := h
  refine ⟨w.bypass.support, ⟨?_, ?_, ?_, w.bypass.isChain_adj_support⟩, ?_, ?_⟩
  · rw [List.head?_eq_some_head w.bypass.support_ne_nil, w.bypass.head_support]
  · rw [List.getLast?_eq_some_getLast w.bypass.support_ne_nil, w.bypass.getLast_support]
  · exact w.bypass_isPath.support_nodup
  · exact fun v hv => hw v (w.support_bypass_subset_support hv)
  · rw [SimpleGraph.Walk.length_support]
    have := w.length_bypass_le_length
    omega

lemma adj_update (v : Vertex d) (j : Fin d) (a b : ℤ) (h : |a - b| = 1) :
    (nearestNeighborGraph d).Adj (Function.update v j a) (Function.update v j b) := by
  rw [lattice_adj_iff_l1Dist, latticeL1Dist, Finset.sum_eq_single j]
  · simpa using h
  · intro k _ hk
    simp [Function.update_of_ne hk]
  · simp

/-- The straight walk that changes the coordinate `j` to `b`. -/
lemma go_seg (j : Fin d) (b : ℤ) (v : Vertex d) :
    Go {w | w j ∈ Set.uIcc (v j) b ∧ ∀ k, k ≠ j → w k = v k} v (Function.update v j b)
      (b - v j).natAbs := by
  induction hn : (b - v j).natAbs generalizing v with
  | zero =>
    have hb : b = v j := by omega
    rw [hb, Function.update_eq_self]
    refine Go.refl ?_ _
    exact ⟨Set.left_mem_uIcc, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨c, hc, hcn, hcm⟩ : ∃ c, |v j - c| = 1 ∧ (b - c).natAbs = n ∧
        c ∈ Set.uIcc (v j) b := by
      rcases le_total (v j) b with h | h
      · refine ⟨v j + 1, by rw [abs_eq (by norm_num)]; omega, by omega, ?_⟩
        rw [Set.mem_uIcc]
        omega
      · refine ⟨v j - 1, by rw [abs_eq (by norm_num)]; omega, by omega, ?_⟩
        rw [Set.mem_uIcc]
        omega
    have step : Go {w | w j ∈ Set.uIcc (v j) b ∧ ∀ k, k ≠ j → w k = v k} v
        (Function.update v j c) 1 := by
      have hadj := adj_update v j (v j) c hc
      rw [Function.update_eq_self] at hadj
      refine ⟨hadj.toWalk, fun w hw => ?_, le_rfl⟩
      simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨Set.left_mem_uIcc, fun _ _ => rfl⟩
      · exact ⟨by simpa using hcm, fun k hk => Function.update_of_ne hk _ _⟩
    have rest := ih (Function.update v j c) (by simpa using hcn)
    rw [Function.update_idem] at rest
    refine (step.trans (rest.mono ?_ le_rfl)).mono (fun _ h => h) (by omega)
    rintro w ⟨hw, hk⟩
    refine ⟨?_, fun k hkj => ?_⟩
    · rw [Function.update_self] at hw
      exact Set.uIcc_subset_uIcc_right hcm hw
    · rw [hk k hkj, Function.update_of_ne hkj]

/-- The walk that changes the coordinates of the list to those of `g`, one after the other. -/
lemma go_moves (g : Vertex d) (l : List (Fin d)) (M : ℕ) : ∀ v : Vertex d,
    (∀ k ∈ l, (g k - v k).natAbs ≤ M) → l.Nodup →
    Go {w | ∀ k, w k ∈ Set.uIcc (v k) (g k) ∧ (k ∉ l → w k = v k)} v
      (fun k => if k ∈ l then g k else v k) (l.length * M) := by
  induction l with
  | nil =>
    intro v _ _
    simp only [List.not_mem_nil, if_false]
    exact Go.refl (fun _ => ⟨Set.left_mem_uIcc, fun _ => rfl⟩) _
  | cons j l ih =>
    intro v hM hnd
    rw [List.nodup_cons] at hnd
    have first := go_seg j (g j) v
    have rest := ih (Function.update v j (g j)) (fun k hk => by
      have hkj : k ≠ j := fun e => hnd.1 (e ▸ hk)
      rw [Function.update_of_ne hkj]
      exact hM k (List.mem_cons_of_mem _ hk)) hnd.2
    have hend : (fun k => if k ∈ l then g k else Function.update v j (g j) k)
        = fun k => if k ∈ j :: l then g k else v k := by
      funext k
      by_cases hkj : k = j
      · subst k
        simp [hnd.1]
      · simp [hkj]
    rw [hend] at rest
    refine ((first.mono ?_ le_rfl).trans (rest.mono ?_ le_rfl)).mono (fun _ h => h) ?_
    · rintro w ⟨hw, hk⟩ k
      by_cases hkj : k = j
      · subst k
        exact ⟨hw, fun h => absurd (List.mem_cons_self ..) h⟩
      · rw [hk k hkj]
        exact ⟨Set.left_mem_uIcc, fun _ => rfl⟩
    · intro w hw k
      by_cases hkj : k = j
      · subst k
        have h2 := (hw j).2 hnd.1
        rw [Function.update_self] at h2
        rw [h2]
        exact ⟨Set.right_mem_uIcc, fun h => absurd (List.mem_cons_self ..) h⟩
      · have := hw k
        rw [Function.update_of_ne hkj] at this
        exact ⟨this.1, fun h => this.2 fun h' => h (List.mem_cons_of_mem _ h')⟩
    · have := hM j (List.mem_cons_self ..)
      rw [List.length_cons, add_mul, one_mul]
      omega

/-- All coordinates outside `s` are changed to those of `g`. -/
lemma go_others (g v : Vertex d) (s : Finset (Fin d)) (M : ℕ)
    (hM : ∀ k, k ∉ s → (g k - v k).natAbs ≤ M) :
    Go {w | (∀ k, k ∈ s → w k = v k) ∧ ∀ k, k ∉ s → w k ∈ Set.uIcc (v k) (g k)} v
      (fun k => if k ∈ s then v k else g k) (d * M) := by
  have h := go_moves g (Finset.univ \ s).toList M v (fun k hk => by
    rw [Finset.mem_toList, Finset.mem_sdiff] at hk
    exact hM k hk.2) (Finset.nodup_toList _)
  have hend : (fun k => if k ∈ (Finset.univ \ s).toList then g k else v k)
      = fun k => if k ∈ s then v k else g k := by
    funext k
    by_cases hk : k ∈ s <;> simp [hk]
  rw [hend] at h
  refine h.mono (fun w hw => ⟨fun k hk => ?_, fun k hk => (hw k).1⟩) ?_
  · exact (hw k).2 (by simp [hk])
  · rw [Finset.length_toList]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans_eq (Fintype.card_fin d))

/-! ### The boundary of a cube -/

/-- The point at distance `a` from the origin on the first axis. -/
def onAxis (d : ℕ) (a : ℤ) : Vertex d := fun k => if k.val = 0 then a else 0

/-- The boundary of the cube of radius `R`. -/
def shell (d : ℕ) (R : ℤ) : Set (Vertex d) := {v | (∀ k, |v k| ≤ R) ∧ ∃ k, |v k| = R}

lemma mem_shell {R : ℤ} {v : Vertex d} (hb : ∀ k, |v k| ≤ R) (k : Fin d) (hk : |v k| = R) :
    v ∈ shell d R := ⟨hb, k, hk⟩

/-- A route on the boundary from any point to the centre of a face across the first axis, which
misses the centre of the opposite face. -/
lemma go_shell (hd : 2 ≤ d) {R σ : ℤ} (hR : 0 < R) (hσ : σ = 1 ∨ σ = -1) {u : Vertex d}
    (hu : u ∈ shell d R) (hne : u ≠ onAxis d (-σ * R)) :
    Go {v | v ∈ shell d R ∧ v ≠ onAxis d (-σ * R)} u (onAxis d (σ * R))
      ((d + 3) * R.natAbs) := by
  set z : Fin d := ⟨0, by omega⟩ with hz
  have hz0 : ∀ k : Fin d, k.val = 0 ↔ k = z := fun k => by rw [hz, Fin.ext_iff]
  have hub : ∀ k, -R ≤ u k ∧ u k ≤ R := fun k => abs_le.1 (hu.1 k)
  have hσR : σ * R = R ∨ σ * R = -R := by rcases hσ with h | h <;> subst h <;> omega
  have hneg : -σ * R = -(σ * R) := neg_mul σ R
  -- the last leg: from a point of the target face all other coordinates go to zero
  have last : ∀ v : Vertex d, v z = σ * R → (∀ k, |v k| ≤ R) →
      Go {v | v ∈ shell d R ∧ v ≠ onAxis d (-σ * R)} v (onAxis d (σ * R)) (d * R.natAbs) := by
    intro v hv hb
    have h := go_others (onAxis d (σ * R)) v {z} R.natAbs (fun k hk => by
      rw [Finset.mem_singleton] at hk
      have := abs_le.1 (hb k)
      rw [onAxis, if_neg (mt (hz0 k).1 hk)]
      omega)
    have hend : (fun k => if k ∈ ({z} : Finset (Fin d)) then v k else onAxis d (σ * R) k)
        = onAxis d (σ * R) := by
      funext k
      by_cases hk : k = z
      · rw [if_pos (Finset.mem_singleton.2 hk), hk, hv, onAxis, if_pos ((hz0 z).2 rfl)]
      · rw [if_neg (mt Finset.mem_singleton.1 hk)]
    rw [hend] at h
    refine h.mono (fun w hw => ?_) le_rfl
    have w0 : w z = σ * R := (hw.1 z (Finset.mem_singleton_self z)).trans hv
    have wb : ∀ k, |w k| ≤ R := by
      intro k
      by_cases hk : k = z
      · rw [hk, w0, abs_le]; omega
      · have := hw.2 k (mt Finset.mem_singleton.1 hk)
        rw [Set.mem_uIcc, onAxis, if_neg (mt (hz0 k).1 hk)] at this
        have := abs_le.1 (hb k)
        rw [abs_le]; omega
    refine ⟨mem_shell wb z (by rw [w0, abs_eq hR.le]; exact hσR), fun e => ?_⟩
    have := congrFun e z
    rw [w0, onAxis, if_pos ((hz0 z).2 rfl), hneg] at this
    omega
  -- a leg along the first axis towards the target face, with another coordinate extremal
  have across : ∀ (v : Vertex d) (i : Fin d), i ≠ z → |v i| = R → (∀ k, |v k| ≤ R) →
      Go {v | v ∈ shell d R ∧ v ≠ onAxis d (-σ * R)} v (onAxis d (σ * R))
        ((d + 2) * R.natAbs) := by
    intro v i hi hvi hb
    have h1 := go_seg z (σ * R) v
    have h2 := last (Function.update v z (σ * R)) (Function.update_self ..) (fun k => by
      by_cases hk : k = z
      · rw [hk, Function.update_self, abs_le]; omega
      · rw [Function.update_of_ne hk]; exact hb k)
    have := abs_le.1 (hb z)
    refine ((h1.mono (fun w hw => ?_) (show _ ≤ 2 * R.natAbs by omega)).trans h2).mono
      (fun _ h => h) (by rw [add_mul]; omega)
    have wi : w i = v i := hw.2 i hi
    have wb : ∀ k, |w k| ≤ R := by
      intro k
      by_cases hk : k = z
      · have := hw.1
        rw [Set.mem_uIcc] at this
        rw [hk, abs_le]; omega
      · rw [hw.2 k hk]; exact hb k
    refine ⟨mem_shell wb i (by rw [wi]; exact hvi), fun e => ?_⟩
    have := congrFun e i
    rw [wi, onAxis, if_neg (mt (hz0 i).1 hi)] at this
    rw [this, abs_zero] at hvi
    omega
  by_cases hex : ∃ i, i ≠ z ∧ |u i| = R
  · obtain ⟨i, hi, hui⟩ := hex
    exact (across u i hi hui hu.1).mono (fun _ h => h) (Nat.mul_le_mul_right _ (by omega))
  have huz : |u z| = R := by
    obtain ⟨k, hk⟩ := hu.2
    by_cases h : k = z
    · rwa [h] at hk
    · exact absurd ⟨k, h, hk⟩ hex
  rw [abs_eq hR.le] at huz
  by_cases hface : u z = σ * R
  · exact (last u hface hu.1).mono (fun _ h => h) (Nat.mul_le_mul_right _ (by omega))
  have hopp : u z = -(σ * R) := by omega
  obtain ⟨j, hj, huj⟩ : ∃ j, j ≠ z ∧ u j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hne (funext fun k => ?_)
    by_cases hk : k = z
    · rw [onAxis, if_pos ((hz0 k).2 hk), hk, hopp, hneg]
    · rw [onAxis, if_neg (mt (hz0 k).1 hk), hcon k hk]
  obtain ⟨ε, hε, hεu⟩ : ∃ ε : ℤ, (ε = R ∨ ε = -R) ∧ (0 < u j ∧ ε = R ∨ u j < 0 ∧ ε = -R) := by
    rcases lt_or_gt_of_ne huj with h | h
    exacts [⟨-R, Or.inr rfl, Or.inr ⟨h, rfl⟩⟩, ⟨R, Or.inl rfl, Or.inl ⟨h, rfl⟩⟩]
  have := hub j
  have h1 := go_seg j ε u
  have h2 := across (Function.update u j ε) j hj
    (by rw [Function.update_self, abs_eq hR.le]; exact hε) (fun k => by
      by_cases hk : k = j
      · rw [hk, Function.update_self, abs_le]; omega
      · rw [Function.update_of_ne hk]; exact hu.1 k)
  refine ((h1.mono (fun w hw => ?_) (show _ ≤ 1 * R.natAbs by omega)).trans h2).mono
    (fun _ h => h) (by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega))
  have wj := hw.1
  rw [Set.mem_uIcc] at wj
  have wz : w z = u z := hw.2 z (Ne.symm hj)
  have wb : ∀ k, |w k| ≤ R := by
    intro k
    by_cases hk : k = j
    · rw [hk, abs_le]; omega
    · rw [hw.2 k hk]; exact hu.1 k
  refine ⟨mem_shell wb z (by rw [wz, abs_eq hR.le]; omega), fun e => ?_⟩
  have := congrFun e j
  rw [onAxis, if_neg (mt (hz0 j).1 hj)] at this
  omega

/-- Two routes from a point inside a face to the centre of a face across the first axis that have
no other common points, so that one of them misses a given point. -/
lemma go_avoid (hd : 2 ≤ d) {R σ : ℤ} (hR : 0 < R) (hσ : σ = 1 ∨ σ = -1) {u q : Vertex d}
    (i : Fin d) (hui : |u i| = R) (huk : ∀ k, k ≠ i → |u k| < R) (hqu : q ≠ u)
    (hqt : q ≠ onAxis d (σ * R)) :
    Go {v | v ∈ shell d R ∧ v ≠ q} u (onAxis d (σ * R)) ((d + 10) * R.natAbs) := by
  set z : Fin d := ⟨0, by omega⟩ with hz
  have hz0 : ∀ k : Fin d, k.val = 0 ↔ k = z := fun k => by rw [hz, Fin.ext_iff]
  have hub : ∀ k, -R ≤ u k ∧ u k ≤ R := by
    intro k
    by_cases h : k = i
    · rw [h]; exact abs_le.1 hui.le
    · exact abs_le.1 (huk k h).le
  have hσR : σ * R = R ∨ σ * R = -R := by rcases hσ with h | h <;> subst h <;> omega
  have tz : onAxis d (σ * R) z = σ * R := if_pos ((hz0 z).2 rfl)
  have tk : ∀ k, k ≠ z → onAxis d (σ * R) k = 0 := fun k hk => if_neg (mt (hz0 k).1 hk)
  set T : ℤ := σ * R with hT
  -- the points of a route are described by the first coordinate, another one, and the rest
  let P (j : Fin d) (A B : ℤ → Prop) (C : Fin d → ℤ → Prop) : Set (Vertex d) :=
    {w | A (w z) ∧ B (w j) ∧ ∀ k, k ≠ z → k ≠ j → C k (w k)}
  have inshell : ∀ (j : Fin d), j ≠ z → ∀ w : Vertex d, |w z| ≤ R → |w j| ≤ R →
      (∀ k, k ≠ z → k ≠ j → |w k| ≤ R) → (|w z| = R ∨ |w j| = R) → w ∈ shell d R := by
    intro j _ w h1 h2 h3 h4
    have hb : ∀ k, |w k| ≤ R := by
      intro k
      by_cases a : k = z
      · rw [a]; exact h1
      by_cases b : k = j
      · rw [b]; exact h2
      exact h3 k a b
    rcases h4 with h | h
    exacts [⟨hb, z, h⟩, ⟨hb, j, h⟩]
  -- legs along the first axis, along the other axis, and the clearing of the rest
  have legz : ∀ (j : Fin d), j ≠ z → ∀ (v : Vertex d) (a b y : ℤ) (C : Fin d → ℤ → Prop),
      v z = a → v j = y → (∀ k, k ≠ z → k ≠ j → C k (v k)) →
      ∀ S : Set (Vertex d), (∀ w ∈ P j (· ∈ Set.uIcc a b) (· = y) C, w ∈ S) →
      (b - a).natAbs ≤ 2 * R.natAbs → Go S v (Function.update v z b) (2 * R.natAbs) := by
    intro j hj v a b y C ha hy hC S hS hn
    refine (go_seg z b v).mono (fun w hw => hS w ?_) (ha ▸ hn)
    refine ⟨ha ▸ hw.1, ?_, fun k k1 k2 => ?_⟩
    · exact (hw.2 j hj).trans hy
    · rw [hw.2 k k1]; exact hC k k1 k2
  have legj : ∀ (j : Fin d), j ≠ z → ∀ (v : Vertex d) (x a b : ℤ) (C : Fin d → ℤ → Prop),
      v z = x → v j = a → (∀ k, k ≠ z → k ≠ j → C k (v k)) →
      ∀ S : Set (Vertex d), (∀ w ∈ P j (· = x) (· ∈ Set.uIcc a b) C, w ∈ S) →
      (b - a).natAbs ≤ 2 * R.natAbs → Go S v (Function.update v j b) (2 * R.natAbs) := by
    intro j hj v x a b C hx ha hC S hS hn
    refine (go_seg j b v).mono (fun w hw => hS w ?_) (ha ▸ hn)
    refine ⟨?_, ha ▸ hw.1, fun k k1 k2 => ?_⟩
    · exact (hw.2 z (Ne.symm hj)).trans hx
    · rw [hw.2 k k2]; exact hC k k1 k2
  have clear : ∀ (j : Fin d), j ≠ z → ∀ (v : Vertex d) (y : ℤ), v z = T → v j = y →
      (∀ k, k ≠ z → k ≠ j → v k = u k) → ∀ S : Set (Vertex d),
      (∀ w ∈ P j (· = T) (· = y) (fun k c => c ∈ Set.uIcc (u k) 0), w ∈ S) →
      Go S v (fun k => if k = z then T else if k = j then y else 0) (d * R.natAbs) := by
    intro j hj v y hvz hvj hv S hS
    have h := go_others (onAxis d T) v {z, j} R.natAbs (fun k hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [tk k hk.1, hv k hk.1 hk.2]
      have := hub k
      omega)
    have hend : (fun k => if k ∈ ({z, j} : Finset (Fin d)) then v k else onAxis d T k)
        = fun k => if k = z then T else if k = j then y else 0 := by
      funext k
      by_cases a : k = z
      · simp [a, hvz]
      by_cases b : k = j
      · simp [b, hj, hvj]
      simp [a, b, tk k a]
    rw [hend] at h
    refine h.mono (fun w hw => hS w ?_) le_rfl
    refine ⟨(hw.1 z (by simp)).trans hvz, (hw.1 j (by simp)).trans hvj, fun k k1 k2 => ?_⟩
    have := hw.2 k (by simp [k1, k2])
    rwa [hv k k1 k2, tk k k1] at this
  -- reaching `u` or the target from the coordinates
  have isu : ∀ (j : Fin d), j ≠ z → ∀ w : Vertex d, w z = u z → w j = u j →
      (∀ k, k ≠ z → k ≠ j → w k = u k) → w = u := by
    intro j _ w h1 h2 h3
    funext k
    by_cases a : k = z
    · rw [a]; exact h1
    by_cases b : k = j
    · rw [b]; exact h2
    exact h3 k a b
  have ist : ∀ (j : Fin d), j ≠ z → ∀ w : Vertex d, w z = T → w j = 0 →
      (∀ k, k ≠ z → k ≠ j → w k = 0) → w = onAxis d T := by
    intro j _ w h1 h2 h3
    funext k
    by_cases a : k = z
    · rw [a, tz]; exact h1
    rw [tk k a]
    by_cases b : k = j
    · rw [b]; exact h2
    exact h3 k a b
  -- conclude from two routes
  have two : ∀ S₁ S₂ : Set (Vertex d), (∀ w, w ∈ S₁ → w ∈ shell d R) →
      (∀ w, w ∈ S₂ → w ∈ shell d R) → (∀ w, w ∈ S₁ → w ∈ S₂ → w = u ∨ w = onAxis d T) →
      Go S₁ u (onAxis d T) ((d + 10) * R.natAbs) →
      Go S₂ u (onAxis d T) ((d + 10) * R.natAbs) →
      Go {v | v ∈ shell d R ∧ v ≠ q} u (onAxis d T) ((d + 10) * R.natAbs) := by
    intro S₁ S₂ h1 h2 h12 g1 g2
    by_cases hq : q ∈ S₁
    · have hq2 : q ∉ S₂ := fun h => (h12 q hq h).elim hqu hqt
      exact g2.mono (fun w hw => ⟨h2 w hw, fun e => hq2 (e ▸ hw)⟩) le_rfl
    · exact g1.mono (fun w hw => ⟨h1 w hw, fun e => hq (e ▸ hw)⟩) le_rfl
  have hcount : ∀ a : ℕ, a ≤ 10 → a * R.natAbs + d * R.natAbs ≤ (d + 10) * R.natAbs := by
    intro a ha
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  by_cases hiz : i = z
  swap
  · -- the extremal coordinate is not the first one
    have huz : |u z| < R := huk z (Ne.symm hiz)
    rw [abs_lt] at huz
    rw [abs_eq hR.le] at hui
    set y : ℤ := u i with hy
    let Cu : Fin d → ℤ → Prop := fun k c => c = u k
    let Cm : Fin d → ℤ → Prop := fun k c => c ∈ Set.uIcc (u k) 0
    let C0 : Fin d → ℤ → Prop := fun _ c => c = 0
    let S₁ : Set (Vertex d) := P i (· ∈ Set.uIcc (u z) T) (· = y) Cu ∪ P i (· = T) (· = y) Cm ∪
      P i (· = T) (· ∈ Set.uIcc y 0) C0
    let S₂ : Set (Vertex d) := P i (· ∈ Set.uIcc (u z) (-T)) (· = y) Cu ∪
      P i (· = -T) (· ∈ Set.uIcc y (-y)) Cu ∪ P i (· ∈ Set.uIcc (-T) T) (· = -y) Cu ∪
      P i (· = T) (· = -y) Cm ∪ P i (· = T) (· ∈ Set.uIcc (-y) 0) C0
    have rest : ∀ v : Vertex d, v z = T → (∀ k, k ≠ z → k ≠ i → v k = u k) →
        ∀ (b : ℤ), v i = b → (b = y ∨ b = -y) → ∀ S : Set (Vertex d),
        (∀ w ∈ P i (· = T) (· = b) Cm, w ∈ S) → (∀ w ∈ P i (· = T) (· ∈ Set.uIcc b 0) C0, w ∈ S) →
        Go S v (onAxis d T) (d * R.natAbs + 2 * R.natAbs) := by
      intro v hvz hv b hb hby S hSm hS0
      have h1 := clear i hiz v b hvz hb hv S hSm
      set v1 : Vertex d := fun k => if k = z then T else if k = i then b else 0 with hv1
      have e1 : v1 z = T := by simp [hv1]
      have e2 : v1 i = b := by simp [hv1, hiz]
      have h2 := legj i hiz v1 T b 0 C0 e1 e2 (fun k a c => by simp [C0, hv1, a, c]) S hS0
        (by omega)
      have hend : Function.update v1 i 0 = onAxis d T := by
        refine ist i hiz _ ?_ (Function.update_self ..) fun k a c => ?_
        · rw [Function.update_of_ne (Ne.symm hiz)]; exact e1
        · rw [Function.update_of_ne c]; simp [hv1, a, c]
      rw [hend] at h2
      exact h1.trans h2
    refine two S₁ S₂ ?_ ?_ ?_ ?_ ?_
    · rintro w ((⟨a, b, c⟩ | ⟨a, b, c⟩) | ⟨a, b, c⟩)
      all_goals
        refine inshell i hiz w ?_ ?_ (fun k k1 k2 => ?_) ?_
        · try simp only [Set.mem_uIcc] at a
          rw [abs_le]; omega
        · try simp only [Set.mem_uIcc] at b
          rw [abs_le]; omega
        · have h := c k k1 k2
          simp only [Cu, Cm, C0, Set.mem_uIcc] at h
          have := hub k
          rw [abs_le]; omega
        · try simp only [Set.mem_uIcc] at a b
          rw [abs_eq hR.le, abs_eq hR.le]; omega
    · rintro w ((((⟨a, b, c⟩ | ⟨a, b, c⟩) | ⟨a, b, c⟩) | ⟨a, b, c⟩) | ⟨a, b, c⟩)
      all_goals
        refine inshell i hiz w ?_ ?_ (fun k k1 k2 => ?_) ?_
        · try simp only [Set.mem_uIcc] at a
          rw [abs_le]; omega
        · try simp only [Set.mem_uIcc] at b
          rw [abs_le]; omega
        · have h := c k k1 k2
          simp only [Cu, Cm, C0, Set.mem_uIcc] at h
          have := hub k
          rw [abs_le]; omega
        · try simp only [Set.mem_uIcc] at a b
          rw [abs_eq hR.le, abs_eq hR.le]; omega
    · intro w h1 h2
      have key : (w z = u z ∧ w i = y ∧ ∀ k, k ≠ z → k ≠ i → w k = u k) ∨
          (w z = T ∧ w i = 0 ∧ ∀ k, k ≠ z → k ≠ i → w k = 0) := by
        rcases h1 with (⟨a, b, c⟩ | ⟨a, b, c⟩) | ⟨a, b, c⟩ <;>
          rcases h2 with (((⟨a', b', c'⟩ | ⟨a', b', c'⟩) | ⟨a', b', c'⟩) | ⟨a', b', c'⟩) |
            ⟨a', b', c'⟩ <;>
          (try simp only [Set.mem_uIcc] at a b a' b') <;>
          first
            | (exfalso; omega)
            | exact Or.inl ⟨by omega, by omega, fun k k1 k2 => by
                exact c k k1 k2⟩
            | exact Or.inr ⟨by omega, by omega, fun k k1 k2 => by
                exact c k k1 k2⟩
      rcases key with ⟨a, b, c⟩ | ⟨a, b, c⟩
      exacts [Or.inl (isu i hiz w a b c), Or.inr (ist i hiz w a b c)]
    · have h1 := legz i hiz u (u z) T y Cu rfl rfl (fun _ _ _ => rfl) S₁
        (fun w hw => Or.inl (Or.inl hw)) (by omega)
      have h2 := rest (Function.update u z T) (Function.update_self ..)
        (fun k k1 _ => Function.update_of_ne k1 _ _) y (Function.update_of_ne hiz _ _)
        (Or.inl rfl) S₁ (fun w hw => Or.inl (Or.inr hw)) (fun w hw => Or.inr hw)
      refine (h1.trans h2).mono (fun _ h => h) ?_
      have := hcount 4 (by omega)
      omega
    · have h1 := legz i hiz u (u z) (-T) y Cu rfl rfl (fun _ _ _ => rfl) S₂
        (fun w hw => Or.inl (Or.inl (Or.inl (Or.inl hw)))) (by omega)
      set v1 := Function.update u z (-T) with hv1
      have e1 : v1 z = -T := Function.update_self ..
      have e2 : v1 i = y := Function.update_of_ne hiz _ _
      have e3 : ∀ k, k ≠ z → k ≠ i → v1 k = u k := fun k k1 _ => Function.update_of_ne k1 _ _
      have h2 := legj i hiz v1 (-T) y (-y) Cu e1 e2 e3 S₂
        (fun w hw => Or.inl (Or.inl (Or.inl (Or.inr hw)))) (by omega)
      set v2 := Function.update v1 i (-y) with hv2
      have f1 : v2 z = -T := by rw [hv2, Function.update_of_ne (Ne.symm hiz)]; exact e1
      have f2 : v2 i = -y := Function.update_self ..
      have f3 : ∀ k, k ≠ z → k ≠ i → v2 k = u k := fun k k1 k2 => by
        rw [hv2, Function.update_of_ne k2]; exact e3 k k1 k2
      have h3 := legz i hiz v2 (-T) T (-y) Cu f1 f2 f3 S₂
        (fun w hw => Or.inl (Or.inl (Or.inr hw))) (by omega)
      set v3 := Function.update v2 z T with hv3
      have g2 : v3 i = -y := by rw [hv3, Function.update_of_ne hiz]; exact f2
      have g3 : ∀ k, k ≠ z → k ≠ i → v3 k = u k := fun k k1 k2 => by
        rw [hv3, Function.update_of_ne k1]; exact f3 k k1 k2
      have h4 := rest v3 (Function.update_self ..) g3 (-y) g2 (Or.inr rfl) S₂
        (fun w hw => Or.inl (Or.inr hw)) (fun w hw => Or.inr hw)
      refine (((h1.trans h2).trans h3).trans h4).mono (fun _ h => h) ?_
      have := hcount 8 (by omega)
      omega
  -- the extremal coordinate is the first one
  rw [hiz, abs_eq hR.le] at hui
  rw [hiz] at huk
  by_cases hface : u z = T
  · by_cases hut : ∀ k, k ≠ z → u k = 0
    · have : u = onAxis d T := by
        funext k
        by_cases a : k = z
        · rw [a, tz, hface]
        · rw [tk k a, hut k a]
      rw [← this]
      refine Go.refl ?_ _
      refine ⟨⟨fun k => abs_le.2 (hub k), z, ?_⟩, Ne.symm hqu⟩
      rw [abs_eq hR.le]
      exact hui
    push Not at hut
    obtain ⟨j, hj, huj⟩ := hut
    have hujR := abs_lt.1 (huk j hj)
    obtain ⟨e, he, heu⟩ : ∃ e : ℤ, (e = R ∨ e = -R) ∧ (0 < u j ∧ e = R ∨ u j < 0 ∧ e = -R) := by
      rcases lt_or_gt_of_ne huj with h | h
      exacts [⟨-R, Or.inr rfl, Or.inr ⟨h, rfl⟩⟩, ⟨R, Or.inl rfl, Or.inl ⟨h, rfl⟩⟩]
    set y : ℤ := u j with hy
    let Cu : Fin d → ℤ → Prop := fun k c => c = u k
    let Cm : Fin d → ℤ → Prop := fun k c => c ∈ Set.uIcc (u k) 0
    let C0 : Fin d → ℤ → Prop := fun _ c => c = 0
    let S₁ : Set (Vertex d) := P j (· = T) (· ∈ Set.uIcc y 0) Cu ∪ P j (· = T) (· = 0) Cm
    let S₂ : Set (Vertex d) := P j (· = T) (· ∈ Set.uIcc y e) Cu ∪
      P j (· ∈ Set.uIcc T (-T)) (· = e) Cu ∪ P j (· = -T) (· ∈ Set.uIcc e (-e)) Cu ∪
      P j (· ∈ Set.uIcc (-T) T) (· = -e) Cu ∪ P j (· = T) (· = -e) Cm ∪
      P j (· = T) (· ∈ Set.uIcc (-e) 0) C0
    refine two S₁ S₂ ?_ ?_ ?_ ?_ ?_
    · rintro w (⟨a, b, c⟩ | ⟨a, b, c⟩)
      all_goals
        refine inshell j hj w ?_ ?_ (fun k k1 k2 => ?_) ?_
        · rw [abs_le]; omega
        · try simp only [Set.mem_uIcc] at b
          rw [abs_le]; omega
        · have h := c k k1 k2
          simp only [Cu, Cm, Set.mem_uIcc] at h
          have := hub k
          rw [abs_le]; omega
        · exact Or.inl (by rw [abs_eq hR.le]; omega)
    · rintro w (((((⟨a, b, c⟩ | ⟨a, b, c⟩) | ⟨a, b, c⟩) | ⟨a, b, c⟩) | ⟨a, b, c⟩) | ⟨a, b, c⟩)
      all_goals
        refine inshell j hj w ?_ ?_ (fun k k1 k2 => ?_) ?_
        · try simp only [Set.mem_uIcc] at a
          rw [abs_le]; omega
        · try simp only [Set.mem_uIcc] at b
          rw [abs_le]; omega
        · have h := c k k1 k2
          simp only [Cu, Cm, C0, Set.mem_uIcc] at h
          have := hub k
          rw [abs_le]; omega
        · try simp only [Set.mem_uIcc] at a b
          rw [abs_eq hR.le, abs_eq hR.le]; omega
    · intro w h1 h2
      have key : (w z = u z ∧ w j = y ∧ ∀ k, k ≠ z → k ≠ j → w k = u k) ∨
          (w z = T ∧ w j = 0 ∧ ∀ k, k ≠ z → k ≠ j → w k = 0) := by
        rcases h1 with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
          rcases h2 with ((((⟨a', b', c'⟩ | ⟨a', b', c'⟩) | ⟨a', b', c'⟩) | ⟨a', b', c'⟩) |
            ⟨a', b', c'⟩) | ⟨a', b', c'⟩ <;>
          (try simp only [Set.mem_uIcc] at a b a' b') <;>
          first
            | (exfalso; omega)
            | exact Or.inl ⟨by omega, by omega, fun k k1 k2 => by
                exact c k k1 k2⟩
            | exact Or.inr ⟨by omega, by omega, fun k k1 k2 => by
                first | exact c k k1 k2 | exact c' k k1 k2⟩
      rcases key with ⟨a, b, c⟩ | ⟨a, b, c⟩
      exacts [Or.inl (isu j hj w a b c), Or.inr (ist j hj w a b c)]
    · have h1 := legj j hj u T y 0 Cu hface rfl (fun _ _ _ => rfl) S₁ (fun w hw => Or.inl hw)
        (by omega)
      set v1 := Function.update u j 0 with hv1
      have e1 : v1 z = T := by rw [hv1, Function.update_of_ne (Ne.symm hj)]; exact hface
      have e2 : v1 j = 0 := Function.update_self ..
      have h2 := clear j hj v1 0 e1 e2 (fun k _ k2 => Function.update_of_ne k2 _ _) S₁
        (fun w hw => Or.inr hw)
      have hend : (fun k => if k = z then T else if k = j then (0 : ℤ) else 0) = onAxis d T := by
        refine ist j hj _ (by simp) (by simp [hj]) fun k a b => by simp [a, b]
      rw [hend] at h2
      refine (h1.trans h2).mono (fun _ h => h) ?_
      have := hcount 2 (by omega)
      omega
    · have h1 := legj j hj u T y e Cu hface rfl (fun _ _ _ => rfl) S₂
        (fun w hw => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hw))))) (by omega)
      set v1 := Function.update u j e with hv1
      have a1 : v1 z = T := by rw [hv1, Function.update_of_ne (Ne.symm hj)]; exact hface
      have a2 : v1 j = e := Function.update_self ..
      have a3 : ∀ k, k ≠ z → k ≠ j → v1 k = u k := fun k _ k2 => Function.update_of_ne k2 _ _
      have h2 := legz j hj v1 T (-T) e Cu a1 a2 a3 S₂
        (fun w hw => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hw))))) (by omega)
      set v2 := Function.update v1 z (-T) with hv2
      have b1 : v2 z = -T := Function.update_self ..
      have b2 : v2 j = e := by rw [hv2, Function.update_of_ne hj]; exact a2
      have b3 : ∀ k, k ≠ z → k ≠ j → v2 k = u k := fun k k1 k2 => by
        rw [hv2, Function.update_of_ne k1]; exact a3 k k1 k2
      have h3 := legj j hj v2 (-T) e (-e) Cu b1 b2 b3 S₂
        (fun w hw => Or.inl (Or.inl (Or.inl (Or.inr hw)))) (by omega)
      set v3 := Function.update v2 j (-e) with hv3
      have c1 : v3 z = -T := by rw [hv3, Function.update_of_ne (Ne.symm hj)]; exact b1
      have c2 : v3 j = -e := Function.update_self ..
      have c3 : ∀ k, k ≠ z → k ≠ j → v3 k = u k := fun k k1 k2 => by
        rw [hv3, Function.update_of_ne k2]; exact b3 k k1 k2
      have h4 := legz j hj v3 (-T) T (-e) Cu c1 c2 c3 S₂
        (fun w hw => Or.inl (Or.inl (Or.inr hw))) (by omega)
      set v4 := Function.update v3 z T with hv4
      have d1 : v4 z = T := Function.update_self ..
      have d2 : v4 j = -e := by rw [hv4, Function.update_of_ne hj]; exact c2
      have d3 : ∀ k, k ≠ z → k ≠ j → v4 k = u k := fun k k1 k2 => by
        rw [hv4, Function.update_of_ne k1]; exact c3 k k1 k2
      have h5 := clear j hj v4 (-e) d1 d2 d3 S₂ (fun w hw => Or.inl (Or.inr hw))
      set v5 : Vertex d := fun k => if k = z then T else if k = j then -e else 0 with hv5
      have f1 : v5 z = T := by simp [hv5]
      have f2 : v5 j = -e := by simp [hv5, hj]
      have h6 := legj j hj v5 T (-e) 0 C0 f1 f2 (fun k a b => by simp [C0, hv5, a, b]) S₂
        (fun w hw => Or.inr hw) (by omega)
      have hend : Function.update v5 j 0 = onAxis d T := by
        refine ist j hj _ ?_ (Function.update_self ..) fun k a b => ?_
        · rw [Function.update_of_ne (Ne.symm hj)]; exact f1
        · rw [Function.update_of_ne b]; simp [hv5, a, b]
      rw [hend] at h6
      refine (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).mono (fun _ h => h) ?_
      have := hcount 10 le_rfl
      omega
  -- the point lies on the face opposite to the target
  have hopp : u z = -T := by omega
  obtain ⟨j, hj⟩ : ∃ j : Fin d, j ≠ z :=
    ⟨⟨1, by omega⟩, fun h => by simpa [hz] using congrArg Fin.val h⟩
  have hujR := abs_lt.1 (huk j hj)
  set y : ℤ := u j with hy
  let Cu : Fin d → ℤ → Prop := fun k c => c = u k
  let Cm : Fin d → ℤ → Prop := fun k c => c ∈ Set.uIcc (u k) 0
  let C0 : Fin d → ℤ → Prop := fun _ c => c = 0
  let S (e : ℤ) : Set (Vertex d) := P j (· = -T) (· ∈ Set.uIcc y e) Cu ∪
    P j (· ∈ Set.uIcc (-T) T) (· = e) Cu ∪ P j (· = T) (· = e) Cm ∪
    P j (· = T) (· ∈ Set.uIcc e 0) C0
  have inS : ∀ e : ℤ, e = R ∨ e = -R → ∀ w, w ∈ S e → w ∈ shell d R := by
    rintro e he w (((⟨a, b, c⟩ | ⟨a, b, c⟩) | ⟨a, b, c⟩) | ⟨a, b, c⟩)
    all_goals
      refine inshell j hj w ?_ ?_ (fun k k1 k2 => ?_) ?_
      · try simp only [Set.mem_uIcc] at a
        rw [abs_le]; omega
      · try simp only [Set.mem_uIcc] at b
        rw [abs_le]; omega
      · have h := c k k1 k2
        simp only [Cu, Cm, C0, Set.mem_uIcc] at h
        have := hub k
        rw [abs_le]; omega
      · try simp only [Set.mem_uIcc] at a b
        rw [abs_eq hR.le, abs_eq hR.le]; omega
  have route : ∀ e : ℤ, e = R ∨ e = -R → Go (S e) u (onAxis d T) ((d + 10) * R.natAbs) := by
    intro e he
    have h1 := legj j hj u (-T) y e Cu hopp rfl (fun _ _ _ => rfl) (S e)
      (fun w hw => Or.inl (Or.inl (Or.inl hw))) (by omega)
    set v1 := Function.update u j e with hv1
    have a1 : v1 z = -T := by rw [hv1, Function.update_of_ne (Ne.symm hj)]; exact hopp
    have a2 : v1 j = e := Function.update_self ..
    have a3 : ∀ k, k ≠ z → k ≠ j → v1 k = u k := fun k _ k2 => Function.update_of_ne k2 _ _
    have h2 := legz j hj v1 (-T) T e Cu a1 a2 a3 (S e)
      (fun w hw => Or.inl (Or.inl (Or.inr hw))) (by omega)
    set v2 := Function.update v1 z T with hv2
    have b1 : v2 z = T := Function.update_self ..
    have b2 : v2 j = e := by rw [hv2, Function.update_of_ne hj]; exact a2
    have b3 : ∀ k, k ≠ z → k ≠ j → v2 k = u k := fun k k1 k2 => by
      rw [hv2, Function.update_of_ne k1]; exact a3 k k1 k2
    have h3 := clear j hj v2 e b1 b2 b3 (S e) (fun w hw => Or.inl (Or.inr hw))
    set v3 : Vertex d := fun k => if k = z then T else if k = j then e else 0 with hv3
    have c1 : v3 z = T := by simp [hv3]
    have c2 : v3 j = e := by simp [hv3, hj]
    have h4 := legj j hj v3 T e 0 C0 c1 c2 (fun k a b => by simp [C0, hv3, a, b]) (S e)
      (fun w hw => Or.inr hw) (by omega)
    have hend : Function.update v3 j 0 = onAxis d T := by
      refine ist j hj _ ?_ (Function.update_self ..) fun k a b => ?_
      · rw [Function.update_of_ne (Ne.symm hj)]; exact c1
      · rw [Function.update_of_ne b]; simp [hv3, a, b]
    rw [hend] at h4
    refine (((h1.trans h2).trans h3).trans h4).mono (fun _ h => h) ?_
    have := hcount 6 (by omega)
    omega
  refine two (S R) (S (-R)) (inS R (Or.inl rfl)) (inS (-R) (Or.inr rfl)) ?_
    (route R (Or.inl rfl)) (route (-R) (Or.inr rfl))
  intro w h1 h2
  have key : (w z = u z ∧ w j = y ∧ ∀ k, k ≠ z → k ≠ j → w k = u k) ∨
      (w z = T ∧ w j = 0 ∧ ∀ k, k ≠ z → k ≠ j → w k = 0) := by
    rcases h1 with ((⟨a, b, c⟩ | ⟨a, b, c⟩) | ⟨a, b, c⟩) | ⟨a, b, c⟩ <;>
      rcases h2 with ((⟨a', b', c'⟩ | ⟨a', b', c'⟩) | ⟨a', b', c'⟩) | ⟨a', b', c'⟩ <;>
      (try simp only [Set.mem_uIcc] at a b a' b') <;>
      first
        | (exfalso; omega)
        | exact Or.inl ⟨by omega, by omega, fun k k1 k2 => by
            exact c k k1 k2⟩
        | exact Or.inr ⟨by omega, by omega, fun k k1 k2 => by
            exact c k k1 k2⟩
  rcases key with ⟨a, b, c⟩ | ⟨a, b, c⟩
  exacts [Or.inl (isu j hj w a b c), Or.inr (ist j hj w a b c)]

/-! ### The two outer paths -/

lemma onAxis_abs (a : ℤ) (k : Fin d) : |onAxis d a k| ≤ |a| := by
  unfold onAxis
  split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg a

lemma pt_eq_onAxis (a : ℤ) : pt d a 0 0 0 = onAxis d a := by
  funext k
  simp only [pt, onAxis]
  split_ifs <;> rfl

lemma flip_onAxis (σ : Bool) (a : ℤ) :
    flipIf σ (onAxis d a) = onAxis d (if σ then -a else a) := by
  funext k
  cases σ
  · simp [flipIf]
  · simp only [flipIf, if_true, refl0, onAxis]
    split_ifs <;> simp

lemma update_onAxis (a b : ℤ) (z : Fin d) (hz : z.val = 0) :
    Function.update (onAxis d a) z b = onAxis d b := by
  funext k
  by_cases h : k = z
  · rw [h, Function.update_self, onAxis, if_pos hz]
  · have : k.val ≠ 0 := fun e => h (Fin.ext (e.trans hz.symm))
    rw [Function.update_of_ne h, onAxis, onAxis, if_neg this, if_neg this]

theorem outerPart (d : ℕ) : OuterPart d := by
  intro hd
  refine ⟨2000, fun K hK A C hA hC hAC => ?_⟩
  obtain ⟨i, hiA, hAo⟩ := hA
  obtain ⟨-, i', hiC, hCo⟩ := hC
  set z : Fin d := ⟨0, by omega⟩ with hz
  have hz0 : z.val = 0 := rfl
  set σ : Bool := decide (A = onAxis d K) with hσ
  set τ : ℤ := if A = onAxis d K then 1 else -1 with hτ
  have hτ1 : τ = 1 ∨ τ = -1 := by
    rw [hτ]; split_ifs <;> simp
  have hτm : -τ = 1 ∨ -τ = -1 := by omega
  set s : ℤ := if 0 ≤ A i then 1 else -1 with hs
  set s' : ℤ := if 0 ≤ C i' then 1 else -1 with hs'
  have hs1 : s = 1 ∨ s = -1 := by
    rw [hs]; split_ifs <;> simp
  have hs'1 : s' = 1 ∨ s' = -1 := by
    rw [hs']; split_ifs <;> simp
  have mulc : ∀ e : ℤ, e = 1 ∨ e = -1 → ∀ t : ℤ, e * t = t ∨ e * t = -t := by
    rintro e (rfl | rfl) t
    exacts [Or.inl (one_mul t), Or.inr (neg_one_mul t)]
  have hAi : A i = s * K := by
    rw [abs_eq (by positivity)] at hiA
    rw [hs]
    split_ifs with h <;> omega
  have hCi : C i' = s' * K := by
    rw [abs_eq (by positivity)] at hiC
    rw [hs']
    split_ifs with h <;> omega
  have hAj : ∀ j, j ≠ i → -(K : ℤ) + 1 ≤ A j ∧ A j ≤ K - 1 := by
    intro j hj
    have := abs_lt.1 (hAo j hj)
    omega
  have hCj : ∀ j, j ≠ i' → -(K : ℤ) + 10 ≤ C j ∧ C j ≤ K - 10 := by
    intro j hj
    have := abs_le.1 (hCo j hj)
    omega
  -- when `A` lies on the first axis the two signs agree
  have haxis : i = z → (∀ j, j ≠ i → A j = 0) → s = τ := by
    intro hiz h0
    have hf : A = onAxis d (A i) := by
      funext k
      by_cases h : k = i
      · rw [h, onAxis, if_pos (by rw [hiz])]
      · rw [h0 k h, onAxis, if_neg]
        exact fun e => h (by rw [hiz]; exact Fin.ext e)
    rw [hτ]
    split_ifs with h
    · have : A i = K := by rw [h, onAxis, if_pos (by rw [hiz])]
      rcases hs1 with e | e
      · exact e
      · rw [e] at hAi; omega
    · rcases hs1 with e | e
      · refine absurd ?_ h
        rw [e, one_mul] at hAi
        rw [hAi] at hf
        exact hf
      · exact e
  set cl : ℤ → ℤ := fun a => max (-((K : ℤ) - 7)) (min a ((K : ℤ) - 7)) with hcl
  have cl0 : ∀ a : ℤ, cl a = 0 → a = 0 := by
    intro a h
    simp only [hcl] at h
    omega
  -- the clamped points are not the excluded face centres
  have notq : ∀ R : ℤ, 0 < R →
      (fun j => if j = i then s * R else cl (A j)) ≠ onAxis d (-τ * R) := by
    intro R hR e
    have hsR := mulc s hs1 R
    have hi := congrFun e i
    rw [if_pos rfl] at hi
    have hiz : i = z := by
      by_contra h
      rw [onAxis, if_neg (fun e => h (Fin.ext e))] at hi
      omega
    have h0 : ∀ j, j ≠ i → A j = 0 := by
      intro j hj
      have := congrFun e j
      rw [if_neg hj, onAxis, if_neg] at this
      · exact cl0 _ this
      · exact fun e => hj (by rw [hiz]; exact Fin.ext e)
    rw [haxis hiz h0, onAxis, if_pos (by rw [hiz]), neg_mul] at hi
    have := mulc τ hτ1 R
    omega
  set pA : Vertex d := fun j => if j = i then s * ((K : ℤ) - 5) else cl (A j) with hpA
  set IA : Set (Vertex d) := {v | v = A ∨ ∃ t : ℤ, (K : ℤ) - 7 ≤ t ∧ t ≤ K - 1 ∧ v i = s * t ∧
    (∀ j, j ≠ i → v j ∈ Set.uIcc (cl (A j)) (A j)) ∧
    (t < K - 1 → ∀ j, j ≠ i → v j = cl (A j))} with hIA
  set SA : Set (Vertex d) :=
    {v | v ∈ shell d ((K : ℤ) - 7) ∧ v ≠ onAxis d (-τ * ((K : ℤ) - 7))} with hSA
  set XA : Set (Vertex d) := {v | ∃ t : ℤ, 40 ≤ t ∧ t ≤ K - 7 ∧ v = onAxis d (τ * t)} with hXA
  set IC : Set (Vertex d) := {v | v = C ∨ ∃ t : ℤ, (K : ℤ) - 5 ≤ t ∧ t ≤ K - 1 ∧ v i' = s' * t ∧
    ∀ j, j ≠ i' → v j = C j} with hIC
  set SC : Set (Vertex d) := {v | v ∈ shell d ((K : ℤ) - 5) ∧ v ≠ pA} with hSC
  set XC : Set (Vertex d) := {v | ∃ t : ℤ, 40 ≤ t ∧ t ≤ K - 5 ∧ v = onAxis d (-τ * t)} with hXC
  -- sizes of the coordinates on the pieces
  have rIA : ∀ v ∈ IA, v ≠ A → ∃ t : ℤ, (K : ℤ) - 7 ≤ t ∧ t ≤ K - 1 ∧ |v i| = t ∧
      ∀ k, |v k| ≤ t := by
    rintro v (h | ⟨t, t1, t2, hvi, hvj, hlow⟩) hne
    · exact absurd h hne
    have hst := mulc s hs1 t
    have e : |v i| = t := by
      rw [hvi, abs_eq (by omega)]; exact hst
    refine ⟨t, t1, t2, e, fun k => ?_⟩
    by_cases hk : k = i
    · rw [hk, e]
    rw [abs_le]
    by_cases h : t < K - 1
    · rw [hlow h k hk]
      simp only [hcl]
      omega
    · have := hvj k hk
      rw [Set.mem_uIcc] at this
      simp only [hcl] at this
      have := hAj k hk
      omega
  have rIC : ∀ v ∈ IC, v ≠ C → ∃ t : ℤ, (K : ℤ) - 5 ≤ t ∧ t ≤ K - 1 ∧ |v i'| = t ∧
      ∀ k, |v k| ≤ t := by
    rintro v (h | ⟨t, t1, t2, hvi, hvj⟩) hne
    · exact absurd h hne
    have hst := mulc s' hs'1 t
    have e : |v i'| = t := by
      rw [hvi, abs_eq (by omega)]; exact hst
    refine ⟨t, t1, t2, e, fun k => ?_⟩
    by_cases hk : k = i'
    · rw [hk, e]
    rw [hvj k hk, abs_le]
    have := hCj k hk
    omega
  have bSA : ∀ v ∈ SA ∪ XA, ∀ k, |v k| ≤ (K : ℤ) - 7 := by
    rintro v (h | ⟨t, t1, t2, rfl⟩) k
    · exact h.1.1 k
    have hst := mulc τ hτ1 t
    refine (onAxis_abs _ k).trans ?_
    rw [abs_le]
    omega
  have iIC : ∀ v ∈ IC, (K : ℤ) - 5 ≤ |v i'| := by
    intro v hv
    by_cases h : v = C
    · rw [h, hiC]; omega
    obtain ⟨t, t1, -, e, -⟩ := rIC v hv h
    omega
  have disj : ∀ v ∈ IA ∪ SA ∪ XA, v ∉ IC ∪ SC ∪ XC := by
    intro v hv hv'
    rcases hv with (hv | hv) | hv
    swap
    · rcases hv' with (hv' | hv') | ⟨t', t1, t2, e⟩
      · have := bSA v (Or.inl hv) i'
        have := iIC v hv'
        omega
      · obtain ⟨k, hk⟩ := hv'.1.2
        have := bSA v (Or.inl hv) k
        omega
      · obtain ⟨k, hk⟩ := hv.1.2
        have hst := mulc (-τ) hτm t'
        have h1 : |v k| ≤ |-τ * t'| := e ▸ onAxis_abs _ k
        have h2 : |-τ * t'| ≤ t' := by rw [abs_le]; omega
        have : t' = K - 7 := by
          have := hv.1.1 k
          have h3 : |v z| ≤ (K : ℤ) - 7 := hv.1.1 z
          have hvz : v z = -τ * t' := by
            rw [e]; exact if_pos hz0
          rw [hvz, abs_le] at h3
          omega
        exact hv.2 (this ▸ e)
    swap
    · rcases hv' with (hv' | hv') | ⟨t', t1, t2, e⟩
      · have := bSA v (Or.inr hv) i'
        have := iIC v hv'
        omega
      · obtain ⟨k, hk⟩ := hv'.1.2
        have := bSA v (Or.inr hv) k
        omega
      · obtain ⟨t, t3, t4, e'⟩ := hv
        have := congrFun (e'.symm.trans e) z
        rw [onAxis, onAxis, if_pos hz0, if_pos hz0, neg_mul] at this
        rcases hτ1 with h | h <;> rw [h] at this <;> omega
    have iIA : (K : ℤ) - 7 ≤ |v i| := by
      by_cases h : v = A
      · rw [h, hiA]; omega
      obtain ⟨t, t1, -, e, -⟩ := rIA v hv h
      omega
    rcases hv' with (hv' | hv') | ⟨t', t1, t2, e⟩
    · have vC : ∀ j, j ≠ i' → v j = C j := by
        intro j hj
        rcases hv' with h | ⟨t, -, -, -, h⟩
        exacts [by rw [h], h j hj]
      by_cases hii : i = i'
      swap
      · have := vC i hii
        have := hCo i hii
        rw [‹v i = C i›] at iIA
        omega
      have hsame : A i = C i := by
        have h1 : ∃ t : ℤ, (K : ℤ) - 7 ≤ t ∧ v i = s * t := by
          rcases hv with h | ⟨t, t1, -, h, -⟩
          · exact ⟨K, by omega, by rw [h, hAi]⟩
          · exact ⟨t, t1, h⟩
        have h2 : ∃ t : ℤ, (K : ℤ) - 7 ≤ t ∧ v i = s' * t := by
          rw [hii]
          rcases hv' with h | ⟨t, t1, -, h, -⟩
          · exact ⟨K, by omega, by rw [h, hCi]⟩
          · exact ⟨t, by omega, h⟩
        obtain ⟨t, t1, e1⟩ := h1
        obtain ⟨u, u1, e2⟩ := h2
        rw [hAi, hii, hCi]
        rcases hs1 with a | a <;> rcases hs'1 with b | b <;> rw [a, b] <;> rw [a] at e1 <;>
          rw [b] at e2 <;> omega
      obtain ⟨j, hj, hne⟩ : ∃ j, j ≠ i ∧ A j ≠ C j := by
        by_contra hcon
        push Not at hcon
        refine hAC (funext fun k => ?_)
        by_cases hk : k = i
        · rw [hk, hsame]
        · exact hcon k hk
      have h1 := vC j (hii ▸ hj)
      have h2 := hCj j (hii ▸ hj)
      rcases hv with h | ⟨t, -, -, -, h, -⟩
      · exact hne (by rw [← h1, h])
      have h3 := h j hj
      have := hAj j hj
      rw [Set.mem_uIcc] at h3
      simp only [hcl] at h3
      omega
    · obtain ⟨k, hk⟩ := hv'.1.2
      have hvA : v ≠ A := by
        intro h
        have := hv'.1.1 i
        rw [h, hiA] at this
        omega
      rcases hv with h | ⟨t, t3, t4, hvi, hvj, hlow⟩
      · exact hvA h
      have hst := mulc s hs1 t
      have eti : |v i| = t := by
        rw [hvi, abs_eq (by omega)]; exact hst
      have ht : t = K - 5 := by
        have h5 := hv'.1.1 i
        obtain ⟨t', -, -, e', hall⟩ := rIA v (Or.inr ⟨t, t3, t4, hvi, hvj, hlow⟩) hvA
        have := hall k
        omega
      refine hv'.2 (funext fun j => ?_)
      by_cases hj : j = i
      · rw [hj, hvi, ht, hpA]
        exact (if_pos rfl).symm
      · rw [hlow (by omega) j hj, hpA]
        exact (if_neg hj).symm
    · have hst := mulc (-τ) hτm t'
      have h2 : |-τ * t'| ≤ t' := by rw [abs_le]; omega
      have small : ∀ k, |v k| ≤ t' := fun k => (e ▸ onAxis_abs _ k).trans h2
      have hvA : v ≠ A := by
        intro h
        have := small i
        rw [h, hiA] at this
        omega
      rcases hv with h | ⟨t, t3, t4, hvi, hvj, hlow⟩
      · exact hvA h
      have hst' := mulc s hs1 t
      have eti : |v i| = t := by
        rw [hvi, abs_eq (by omega)]; exact hst'
      have := small i
      have hiz : i = z := by
        by_contra h
        have h0 := congrFun e i
        rw [onAxis, if_neg (fun e => h (Fin.ext e))] at h0
        rw [h0, abs_zero] at eti
        omega
      have hvz : v i = -τ * t' := by
        rw [e, onAxis, if_pos (by rw [hiz])]
      have h0 : ∀ j, j ≠ i → A j = 0 := by
        intro j hj
        refine cl0 _ ?_
        rw [← hlow (by omega) j hj, e, onAxis, if_neg]
        exact fun e => hj (by rw [hiz]; exact Fin.ext e)
      have hsτ := haxis hiz h0
      rw [hvi, hsτ, neg_mul] at hvz
      rcases hτ1 with h | h <;> rw [h] at hvz <;> omega
  -- the pieces lie in the collar and the corridor
  have incube : ∀ v : Vertex d, (∀ k, |v k| ≤ (K : ℤ) - 1) → v ∈ cube (d := d) 0 (K - 1) := by
    intro v h k
    have := h k
    simp only [Pi.zero_apply, sub_zero]
    omega
  have incollar : ∀ v : Vertex d, (∀ k, |v k| ≤ (K : ℤ) - 1) → (∃ k, (K : ℤ) - 7 ≤ |v k|) →
      v ∈ collar d K ∪ corridor d K := by
    rintro v h ⟨k, hk⟩
    refine Or.inl ⟨incube v h, fun h' => ?_⟩
    have := h' k
    simp only [Pi.zero_apply, sub_zero] at this
    omega
  have incorr : ∀ (e t : ℤ), e = 1 ∨ e = -1 → 40 ≤ t → t ≤ K - 5 →
      onAxis d (e * t) ∈ collar d K ∪ corridor d K := by
    intro e t he t1 t2
    have hst := mulc e he t
    refine Or.inr ⟨incube _ fun k => (onAxis_abs _ k).trans (by rw [abs_le]; omega), ?_,
      fun k hk => ?_⟩
    · have : coord (onAxis d (e * t)) 0 = e * t := by
        unfold coord
        rw [dif_pos (show 0 < d by omega)]
        exact if_pos rfl
      rw [this, le_abs]
      omega
    · exact if_neg (by omega)
  have colA : ∀ v ∈ IA ∪ SA ∪ XA, v ≠ A → v ∈ collar d K ∪ corridor d K := by
    rintro v ((h | h) | ⟨t, t1, t2, rfl⟩) hne
    · obtain ⟨t, t1, t2, e, hall⟩ := rIA v h hne
      exact incollar v (fun k => (hall k).trans t2) ⟨i, by omega⟩
    · obtain ⟨k, hk⟩ := h.1.2
      exact incollar v (fun k => (h.1.1 k).trans (by omega)) ⟨k, by omega⟩
    · exact incorr τ t hτ1 t1 (by omega)
  have colC : ∀ v ∈ IC ∪ SC ∪ XC, v ≠ C → v ∈ collar d K ∪ corridor d K := by
    rintro v ((h | h) | ⟨t, t1, t2, rfl⟩) hne
    · obtain ⟨t, t1, t2, e, hall⟩ := rIC v h hne
      exact incollar v (fun k => (hall k).trans t2) ⟨i', by omega⟩
    · obtain ⟨k, hk⟩ := h.1.2
      exact incollar v (fun k => (h.1.1 k).trans (by omega)) ⟨k, by omega⟩
    · exact incorr (-τ) t hτm t1 t2
  -- the walk from `A`
  set nA : ℕ := 1 + d * 6 + 6 + (d + 3) * K + K with hnA
  set nC : ℕ := 5 + (d + 10) * K + K with hnC
  have walkA : Go (IA ∪ SA ∪ XA) A (onAxis d (τ * 40)) nA := by
    set A1 : Vertex d := Function.update A i (s * ((K : ℤ) - 1)) with hA1
    set A2 : Vertex d := fun k => if k = i then s * ((K : ℤ) - 1) else cl (A k) with hA2
    set A3 : Vertex d := fun k => if k = i then s * ((K : ℤ) - 7) else cl (A k) with hA3
    have hs7 := mulc s hs1 ((K : ℤ) - 7)
    have hs1' := mulc s hs1 ((K : ℤ) - 1)
    have inIA : ∀ (t : ℤ) (w : Vertex d), (K : ℤ) - 7 ≤ t → t ≤ K - 1 → w i = s * t →
        (∀ j, j ≠ i → w j ∈ Set.uIcc (cl (A j)) (A j)) →
        (t < K - 1 → ∀ j, j ≠ i → w j = cl (A j)) → w ∈ IA ∪ SA ∪ XA :=
      fun t w a b c e f => Or.inl (Or.inl (Or.inr ⟨t, a, b, c, e, f⟩))
    have g1 : Go (IA ∪ SA ∪ XA) A A1 1 := by
      refine (go_seg i (s * ((K : ℤ) - 1)) A).mono (fun w hw => ?_) ?_
      · obtain ⟨h1, h2⟩ := hw
        rw [Set.mem_uIcc, hAi] at h1
        have : w i = s * K ∨ w i = s * ((K : ℤ) - 1) := by
          rcases hs1 with e | e <;> rw [e] at h1 ⊢ <;> omega
        rcases this with e | e
        · refine Or.inl (Or.inl (Or.inl (funext fun k => ?_)))
          by_cases hk : k = i
          · rw [hk, e, hAi]
          · exact h2 k hk
        · refine inIA (K - 1) w (by omega) le_rfl e (fun j hj => ?_) (fun h => ?_)
          · rw [h2 j hj]; exact Set.right_mem_uIcc
          · omega
      · rw [hAi]
        rcases hs1 with e | e <;> rw [e] <;> omega
    have g2 : Go (IA ∪ SA ∪ XA) A1 A2 (d * 6) := by
      have hl : ∀ k, k ∈ (Finset.univ.erase i).toList ↔ k ≠ i := by simp
      have h := go_moves A2 (Finset.univ.erase i).toList 6 A1 (fun k hk => by
        rw [hl] at hk
        have := hAj k hk
        rw [hA1, Function.update_of_ne hk, hA2]
        simp only [if_neg hk, hcl]
        omega) (Finset.nodup_toList _)
      have hend : (fun k => if k ∈ (Finset.univ.erase i).toList then A2 k else A1 k) = A2 := by
        funext k
        by_cases hk : k = i
        · rw [if_neg (by rw [hl]; exact fun h => h hk), hk, hA1, Function.update_self, hA2]
          exact (if_pos rfl).symm
        · rw [if_pos ((hl k).2 hk)]
      rw [hend] at h
      refine h.mono (fun w hw => ?_) ?_
      · have wi : w i = s * ((K : ℤ) - 1) := by
          rw [(hw i).2 (by rw [hl]; exact fun h => h rfl), hA1, Function.update_self]
        refine inIA (K - 1) w (by omega) le_rfl wi (fun j hj => ?_) (fun h => by omega)
        have := (hw j).1
        rw [hA1, Function.update_of_ne hj, hA2] at this
        simp only [if_neg hj] at this
        rwa [Set.uIcc_comm]
      · rw [Finset.length_toList]
        exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans_eq (Fintype.card_fin d))
    have g3 : Go (IA ∪ SA ∪ XA) A2 A3 6 := by
      have h := go_seg i (s * ((K : ℤ) - 7)) A2
      have e2 : A2 i = s * ((K : ℤ) - 1) := if_pos rfl
      have hend : Function.update A2 i (s * ((K : ℤ) - 7)) = A3 := by
        funext k
        by_cases hk : k = i
        · rw [hk, Function.update_self]; exact (if_pos rfl).symm
        · rw [Function.update_of_ne hk, hA2, hA3]
          simp only [if_neg hk]
      rw [hend] at h
      refine h.mono (fun w hw => ?_) ?_
      · obtain ⟨h1, h2⟩ := hw
        rw [Set.mem_uIcc, e2] at h1
        have wj : ∀ j, j ≠ i → w j = cl (A j) := fun j hj => by
          rw [h2 j hj]; exact if_neg hj
        obtain ⟨t, t1, t2, et⟩ : ∃ t : ℤ, (K : ℤ) - 7 ≤ t ∧ t ≤ K - 1 ∧ w i = s * t := by
          rcases hs1 with e | e <;> rw [e] at h1
          · exact ⟨w i, by omega, by omega, by rw [e, one_mul]⟩
          · exact ⟨-w i, by omega, by omega, by rw [e]; ring⟩
        refine inIA t w t1 t2 et (fun j hj => ?_) (fun _ => wj)
        rw [wj j hj]; exact Set.left_mem_uIcc
      · rw [e2]
        rcases hs1 with e | e <;> rw [e] <;> omega
    have hA3shell : A3 ∈ shell d ((K : ℤ) - 7) := by
      have e : |A3 i| = (K : ℤ) - 7 := by
        have : A3 i = s * ((K : ℤ) - 7) := if_pos rfl
        rw [this, abs_eq (by omega)]
        exact hs7
      refine mem_shell (fun k => ?_) i e
      by_cases hk : k = i
      · rw [hk, e]
      · have : A3 k = cl (A k) := if_neg hk
        rw [this, abs_le]
        simp only [hcl]
        omega
    have g4 := go_shell hd (R := (K : ℤ) - 7) (by omega) hτ1 hA3shell (notq _ (by omega))
    have g5 := go_seg z (τ * 40) (onAxis d (τ * ((K : ℤ) - 7)))
    rw [update_onAxis _ _ z hz0] at g5
    have g5' : Go (IA ∪ SA ∪ XA) (onAxis d (τ * ((K : ℤ) - 7))) (onAxis d (τ * 40)) K := by
      have ez : onAxis d (τ * ((K : ℤ) - 7)) z = τ * ((K : ℤ) - 7) := if_pos hz0
      refine g5.mono (fun w hw => Or.inr ?_) ?_
      · obtain ⟨h1, h2⟩ := hw
        rw [Set.mem_uIcc, ez] at h1
        obtain ⟨t, t1, t2, et⟩ : ∃ t : ℤ, 40 ≤ t ∧ t ≤ K - 7 ∧ w z = τ * t := by
          rcases hτ1 with e | e <;> rw [e] at h1
          · exact ⟨w z, by omega, by omega, by rw [e, one_mul]⟩
          · exact ⟨-w z, by omega, by omega, by rw [e]; ring⟩
        refine ⟨t, t1, t2, funext fun k => ?_⟩
        by_cases hk : k = z
        · rw [hk, et]; exact (if_pos hz0).symm
        · have : k.val ≠ 0 := fun e => hk (Fin.ext e)
          rw [h2 k hk, onAxis, onAxis, if_neg this, if_neg this]
      · rw [ez]
        rcases hτ1 with e | e <;> rw [e] <;> omega
    refine ((((g1.trans g2).trans g3).trans (g4.mono (T := IA ∪ SA ∪ XA)
      (fun w hw => Or.inl (Or.inr hw)) (m := (d + 3) * K)
      (Nat.mul_le_mul_left _ (by omega)))).trans g5')
  have walkC : Go (IC ∪ SC ∪ XC) C (onAxis d (-τ * 40)) nC := by
    set C1 : Vertex d := Function.update C i' (s' * ((K : ℤ) - 5)) with hC1
    have hs5 := mulc s' hs'1 ((K : ℤ) - 5)
    have g1 : Go (IC ∪ SC ∪ XC) C C1 5 := by
      refine (go_seg i' (s' * ((K : ℤ) - 5)) C).mono (fun w hw => Or.inl (Or.inl ?_)) ?_
      · obtain ⟨h1, h2⟩ := hw
        rw [Set.mem_uIcc, hCi] at h1
        obtain ⟨t, t1, t2, et⟩ : ∃ t : ℤ, (K : ℤ) - 5 ≤ t ∧ t ≤ K ∧ w i' = s' * t := by
          rcases hs'1 with e | e <;> rw [e] at h1
          · exact ⟨w i', by omega, by omega, by rw [e, one_mul]⟩
          · exact ⟨-w i', by omega, by omega, by rw [e]; ring⟩
        by_cases h : t = K
        · refine Or.inl (funext fun k => ?_)
          by_cases hk : k = i'
          · rw [hk, et, h, hCi]
          · exact h2 k hk
        · exact Or.inr ⟨t, t1, by omega, et, h2⟩
      · rw [hCi]
        rcases hs'1 with e | e <;> rw [e] <;> omega
    have e1 : C1 i' = s' * ((K : ℤ) - 5) := Function.update_self ..
    have a1 : |C1 i'| = (K : ℤ) - 5 := by
      rw [e1, abs_eq (by omega)]
      exact hs5
    have a2 : ∀ k, k ≠ i' → |C1 k| < (K : ℤ) - 5 := by
      intro k hk
      rw [hC1, Function.update_of_ne hk]
      exact lt_of_le_of_lt (hCo k hk) (by omega)
    have q1 : pA ≠ C1 := by
      intro e
      have hpIA : pA ∈ IA := by
        have hsi : pA i = s * ((K : ℤ) - 5) := if_pos rfl
        have hsj : ∀ j, j ≠ i → pA j = cl (A j) := fun j hj => if_neg hj
        refine Or.inr ⟨K - 5, by omega, by omega, hsi, fun j hj => ?_, fun _ => hsj⟩
        rw [hsj j hj]; exact Set.left_mem_uIcc
      have hCIC : C1 ∈ IC := by
        refine Or.inr ⟨K - 5, le_rfl, by omega, e1, fun j hj => ?_⟩
        exact Function.update_of_ne hj _ _
      exact disj pA (Or.inl (Or.inl hpIA)) (Or.inl (Or.inl (e ▸ hCIC)))
    have q2 : pA ≠ onAxis d (-τ * ((K : ℤ) - 5)) := notq _ (by omega)
    have g2 := go_avoid hd (R := (K : ℤ) - 5) (by omega) hτm i' a1 a2 q1 q2
    have g3 := go_seg z (-τ * 40) (onAxis d (-τ * ((K : ℤ) - 5)))
    rw [update_onAxis _ _ z hz0] at g3
    have g3' : Go (IC ∪ SC ∪ XC) (onAxis d (-τ * ((K : ℤ) - 5))) (onAxis d (-τ * 40)) K := by
      have ez : onAxis d (-τ * ((K : ℤ) - 5)) z = -τ * ((K : ℤ) - 5) := if_pos hz0
      refine g3.mono (fun w hw => Or.inr ?_) ?_
      · obtain ⟨h1, h2⟩ := hw
        rw [Set.mem_uIcc, ez] at h1
        obtain ⟨t, t1, t2, et⟩ : ∃ t : ℤ, 40 ≤ t ∧ t ≤ K - 5 ∧ w z = -τ * t := by
          rcases hτ1 with e | e <;> rw [e] at h1
          · exact ⟨-w z, by omega, by omega, by rw [e]; ring⟩
          · exact ⟨w z, by omega, by omega, by rw [e]; ring⟩
        refine ⟨t, t1, t2, funext fun k => ?_⟩
        by_cases hk : k = z
        · rw [hk, et]; exact (if_pos hz0).symm
        · have : k.val ≠ 0 := fun e => hk (Fin.ext e)
          rw [h2 k hk, onAxis, onAxis, if_neg this, if_neg this]
      · rw [ez]
        rcases hτ1 with e | e <;> rw [e] <;> omega
    exact (g1.trans (g2.mono (T := IC ∪ SC ∪ XC) (fun w hw => Or.inl (Or.inr hw))
      (m := (d + 10) * K) (Nat.mul_le_mul_left _ (by omega)))).trans g3'
  obtain ⟨γA, pathA, memA, lenA⟩ := walkA.path
  obtain ⟨γC, pathC, memC, lenC⟩ := walkC.path
  have endA : flipIf σ (pt d (-40) 0 0 0) = onAxis d (τ * 40) := by
    rw [pt_eq_onAxis, flip_onAxis]
    refine congrArg _ ?_
    by_cases h : A = onAxis d K <;> simp [hσ, hτ, h]
  have endC : flipIf σ (pt d 40 0 0 0) = onAxis d (-τ * 40) := by
    rw [pt_eq_onAxis, flip_onAxis]
    refine congrArg _ ?_
    by_cases h : A = onAxis d K <;> simp [hσ, hτ, h]
  have far : ∀ (X : Vertex d) (j : Fin d) (e : ℤ), |X j| = (K : ℤ) → e = 1 ∨ e = -1 →
      2 ≤ |X j - onAxis d (e * 40) j| := by
    intro X j e hX he
    have h1 := (onAxis_abs (e * 40) j).trans (show |e * 40| ≤ 40 by
      rcases he with h | h <;> rw [h] <;> norm_num)
    have h2 := abs_sub_abs_le_abs_sub (X j) (onAxis d (e * 40) j)
    omega
  have notA : ∀ v ∈ γA.tail, v ≠ A := by
    intro v hv e
    have h := pathA.2.2.1
    rw [IsPath.cons_tail (A := (nearestNeighborGraph d).Adj) pathA, List.nodup_cons] at h
    exact h.1 (e ▸ hv)
  have notC : ∀ v ∈ γC.tail, v ≠ C := by
    intro v hv e
    have h := pathC.2.2.1
    rw [IsPath.cons_tail (A := (nearestNeighborGraph d).Adj) pathC, List.nodup_cons] at h
    exact h.1 (e ▸ hv)
  refine ⟨σ, γA, γC, endA ▸ pathA, endC ▸ pathC, fun v hv => ?_,
    fun v hvA hvC => disj v (memA v hvA) (memC v hvC),
    three_le_of_far pathA i (far A i τ hiA hτ1),
    three_le_of_far pathC i' (far C i' (-τ) hiC hτm), ?_⟩
  · rcases List.mem_append.1 hv with h | h
    · exact colA v (memA v (List.mem_of_mem_tail h)) (notA v h)
    · exact colC v (memC v (List.mem_of_mem_tail h)) (notC v h)
  have hsum : nA + nC ≤ 12 * d * K := by
    have h1 : 19 * K + 6 * d + 12 ≤ 10 * d * K := by
      have : 20 * K ≤ 10 * d * K := by
        have := Nat.mul_le_mul_right K (show 20 ≤ 10 * d by omega)
        simpa using this
      have : 6 * d * 1000 ≤ 6 * d * K := Nat.mul_le_mul_left _ (by omega)
      rcases Nat.lt_or_ge d 3 with h | h
      · omega
      have : 30 * K ≤ 10 * d * K := by
        have := Nat.mul_le_mul_right K (show 30 ≤ 10 * d by omega)
        simpa using this
      have : d * 2000 ≤ d * K := Nat.mul_le_mul_left _ hK
      have e : 10 * d * K = 10 * (d * K) := by ring
      omega
    have e1 : nA + nC = 2 * (d * K) + 15 * K + 6 * d + 12 := by
      rw [hnA, hnC]; ring
    have e2 : 12 * d * K = 2 * (d * K) + 10 * d * K := by ring
    omega
  omega

end BridgePaths
