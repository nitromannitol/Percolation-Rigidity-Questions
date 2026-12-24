/-
The parts of the folded bridge that build explicit lattice paths: the rung comb, the rails of the
straight, orthogonal and in-plane cubes, the closing path of the last cube, and the eleven paths of
the central square. The result is about Problem 1.4.

Every path is made of straight segments and combs. The two rails of a cube bend their loops away
from each other, so that disjointness follows from coordinate inequalities.
-/
import IntegerRigidity.BridgePaths

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BridgePaths

open IntegerRigidity BridgeCut LatticeProb.Percolation

variable {d : ℕ}

/-! ### From two or three coordinates to the lattice -/

/-- A unit step in two coordinates. -/
def Step2 (p q : ℤ × ℤ) : Prop := |q.1 - p.1| + |q.2 - p.2| = 1

/-- A unit step in three coordinates. -/
def Step3 (p q : ℤ × ℤ × ℤ) : Prop := |q.1 - p.1| + |q.2.1 - p.2.1| + |q.2.2 - p.2.2| = 1

/-- The plane with third coordinate `c` and further coordinates `r`. -/
def f2 (d : ℕ) (c r : ℤ) (p : ℤ × ℤ) : Vertex d := pt d p.1 p.2 c r

/-- The three-space with further coordinates `r`. -/
def f3 (d : ℕ) (r : ℤ) (p : ℤ × ℤ × ℤ) : Vertex d := pt d p.1 p.2.1 p.2.2 r

lemma adj_f2 (hd : 2 ≤ d) (c r : ℤ) (p q : ℤ × ℤ) (h : Step2 p q) :
    (nearestNeighborGraph d).Adj (f2 d c r p) (f2 d c r q) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  rw [lattice_adj_iff_l1Dist, latticeL1Dist]
  unfold Step2 at h
  rw [abs_sub_comm, abs_sub_comm q.2] at h
  simpa [Fin.sum_univ_succ, f2, pt] using h

lemma adj_f3 (hd : 3 ≤ d) (r : ℤ) (p q : ℤ × ℤ × ℤ) (h : Step3 p q) :
    (nearestNeighborGraph d).Adj (f3 d r p) (f3 d r q) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
  rw [lattice_adj_iff_l1Dist, latticeL1Dist]
  unfold Step3 at h
  rw [abs_sub_comm, abs_sub_comm q.2.1, abs_sub_comm q.2.2] at h
  simpa [Fin.sum_univ_succ, f3, pt, add_assoc] using h

lemma coord_pt0 (hd : 2 ≤ d) (a b c r : ℤ) : coord (pt d a b c r) 0 = a := by
  unfold coord
  rw [dif_pos (show 0 < d by omega)]
  simp [pt]

lemma coord_pt1 (hd : 2 ≤ d) (a b c r : ℤ) : coord (pt d a b c r) 1 = b := by
  unfold coord
  rw [dif_pos (show 1 < d by omega)]
  simp [pt]

lemma inj_f2 (hd : 2 ≤ d) (c r : ℤ) : Function.Injective (f2 d c r) := by
  intro p q h
  have h0 := congrArg (fun x => coord x 0) h
  have h1 := congrArg (fun x => coord x 1) h
  simp only [f2, coord_pt0 hd, coord_pt1 hd] at h0 h1
  exact Prod.ext h0 h1

lemma inj_f3 (hd : 3 ≤ d) (r : ℤ) : Function.Injective (f3 d r) := by
  intro p q h
  have h0 := congrArg (fun x => coord x 0) h
  have h1 := congrArg (fun x => coord x 1) h
  have h2 := congrFun h ⟨2, by omega⟩
  simp only [f3, coord_pt0 (show 2 ≤ d by omega), coord_pt1 (show 2 ≤ d by omega)] at h0 h1
  simp [f3, pt] at h2
  exact Prod.ext h0 (Prod.ext h1 h2)

lemma lift2 (hd : 2 ≤ d) (c r : ℤ) {p : List (ℤ × ℤ)} {x y : ℤ × ℤ} (h : IsPath Step2 p x y) :
    IsLatticePath (p.map (f2 d c r)) (f2 d c r x) (f2 d c r y) :=
  h.map _ (inj_f2 hd c r) (adj_f2 hd c r)

lemma lift3 (hd : 3 ≤ d) (r : ℤ) {p : List (ℤ × ℤ × ℤ)} {x y : ℤ × ℤ × ℤ}
    (h : IsPath Step3 p x y) : IsLatticePath (p.map (f3 d r)) (f3 d r x) (f3 d r y) :=
  h.map _ (inj_f3 hd r) (adj_f3 hd r)

lemma pt_congr {a a' b b' c c' r : ℤ} (ha : a = a') (hb : b = b') (hc : c = c') :
    pt d a b c r = pt d a' b' c' r := by rw [ha, hb, hc]

lemma pt_sub0 (a b c r t : ℤ) : pt d a b c r - t • eVec d 0 = pt d (a - t) b c r := by
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pt, eVec]
  split_ifs <;> omega

lemma pt_sub1 (a b c r t : ℤ) : pt d a b c r - t • eVec d 1 = pt d a (b - t) c r := by
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pt, eVec]
  split_ifs <;> omega

lemma pt_sub2 (a b c r t : ℤ) : pt d a b c r - t • eVec d 2 = pt d a b (c - t) r := by
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pt, eVec]
  split_ifs <;> omega

/-! ### Segments and combs in two coordinates -/

lemma seg2 (x v y : ℤ × ℤ) (n : ℕ) (hv : |v.1| + |v.2| = 1) (hy : x + (n : ℤ) • v = y) :
    IsPath Step2 (ray x v n) x y := by
  refine isPath_ray (fun p => by simpa [Step2] using hv) (fun a b h => ?_) hy
  have h1 : a * v.1 = b * v.1 := by
    have := congrArg Prod.fst h
    simp only [Prod.smul_fst, smul_eq_mul] at this
    exact this
  have h2 : a * v.2 = b * v.2 := by
    have := congrArg Prod.snd h
    simp only [Prod.smul_snd, smul_eq_mul] at this
    exact this
  by_cases h0 : v.1 = 0
  · refine mul_right_cancel₀ (fun h0' : v.2 = 0 => ?_) h2
    simp [h0, h0'] at hv
  · exact mul_right_cancel₀ h0 h1

lemma comb2 (x u v y : ℤ × ℤ) (h : ℕ) {L : List (ℕ × ℕ)} {rows : Set ℕ} {wmax : ℕ}
    (hL : CombData L rows wmax) (hu : |u.1| + |u.2| = 1) (hv : |v.1| + |v.2| = 1)
    (hind : Indep u v) (hy : x + (h : ℤ) • u = y) :
    IsPath Step2 (gcomb x u v h (width L)) x y :=
  isPath_gcomb (fun p => by simpa [Step2] using hu) (fun p => by simpa [Step2] using hv)
    (fun p => by simpa [Step2] using hv) hind (width_gap hL) hy

lemma mem_comb2 {x u v p : ℤ × ℤ} {h : ℕ} {L : List (ℕ × ℕ)} {lo hi wmax : ℕ}
    (hL : CombData L (Set.Icc lo hi) wmax) (hp : p ∈ gcomb x u v h (width L)) :
    ∃ t k : ℕ, p.1 = x.1 + t * u.1 + k * v.1 ∧ p.2 = x.2 + t * u.2 + k * v.2 ∧ t ≤ h ∧
      (k = 0 ∨ 1 ≤ k ∧ k ≤ wmax ∧ lo ≤ t ∧ t ≤ hi + 1) := by
  obtain ⟨t, k, e, ht, hk⟩ := mem_gcomb hp
  refine ⟨t, k, by simp [e], by simp [e], ht, ?_⟩
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · exact Or.inl h0
  · rcases hk with hk | ⟨s, -, hts, hks, hs0⟩
    · exact Or.inl hk
    · obtain ⟨hr, hw⟩ := width_bounds hL hs0
      rw [Set.mem_Icc] at hr
      exact Or.inr ⟨h0, hks.trans hw, by omega, by omega⟩

lemma mem_seg2 {x v p : ℤ × ℤ} {n : ℕ} (hp : p ∈ ray x v n) :
    ∃ k : ℕ, k ≤ n ∧ p.1 = x.1 + k * v.1 ∧ p.2 = x.2 + k * v.2 := by
  obtain ⟨k, hk, e⟩ := mem_ray.1 hp
  exact ⟨k, hk, by simp [e], by simp [e]⟩

lemma comb_eq (x u v : Vertex d) (h : ℕ) (L : List (ℕ × ℕ)) :
    comb x u v h L = gcomb x u v h (width L) := rfl

/-! ### The rung -/

/-- The rung comb in the two coordinates of its plane. -/
def rung2 (L : List (ℕ × ℕ)) : List (ℤ × ℤ) := gcomb (2, 48) (0, 1) (1, 0) 24 (width L)

lemma rungComb_eq (L : List (ℕ × ℕ)) : rungComb d L = (rung2 L).map (f2 d 60 60) := by
  rw [rungComb, comb_eq, rung2]
  symm
  apply map_gcomb
  intro t k
  funext i
  simp only [f2, gP, eVec, pt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  split_ifs <;> omega

lemma rung_path (hd : 2 ≤ d) {L : List (ℕ × ℕ)} (hL : CombData L (Set.Icc 1 22) 34) :
    IsLatticePath (rungComb d L) (gP d) (gQ d) := by
  rw [rungComb_eq]
  exact lift2 hd 60 60 (comb2 (2, 48) (0, 1) (1, 0) (2, 72) 24 hL (by norm_num) (by norm_num)
    (by intro a b a' b' h; simp [Prod.ext_iff] at h; omega) (by norm_num [Prod.ext_iff]))

lemma three_le_rung (L : List (ℕ × ℕ)) : 3 ≤ (rungComb d L).length := by
  rw [rungComb, comb_eq, length_gcomb]
  omega

/-- The rung meets the region away from its ends only between the two rails. -/
lemma mem_rung (hd : 2 ≤ d) {L : List (ℕ × ℕ)} (hL : CombData L (Set.Icc 1 22) 34)
    {v : Vertex d} (hv : v ∈ rungComb d L) :
    v = gP d ∨ v = gQ d ∨ (coord v 0 ≤ 36 ∧ 48 < coord v 1 ∧ coord v 1 < 72) := by
  rw [rungComb_eq] at hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
  obtain ⟨t, k, h1, h2, ht, hk⟩ := mem_comb2 hL hp
  simp only at h1 h2
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · left
    have : p = (2, 48) := Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    subst this; rfl
  rcases eq_or_lt_of_le ht with h24 | h24
  · right; left
    have : p = (2, 72) := Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    subst this; rfl
  · right; right
    rw [f2, coord_pt0 hd, coord_pt1 hd]
    omega

theorem rungCombPart (d : ℕ) : RungCombPart d := by
  intro p hp1 hp5
  obtain ⟨L, hL, hsum⟩ := exists_loops 1 8 34 (240 / p - 12) 24 1 22 (by norm_num)
    (by interval_cases p <;> norm_num) le_rfl (by norm_num) (by norm_num)
  refine ⟨L, hL, ?_⟩
  rw [rungComb, comb_eq, length_gcomb, hsum]
  interval_cases p <;> norm_num

/-! ### The rails of a cube -/

/-- Outside the region that the rung can occupy away from its ends. -/
def Clear (v : Vertex d) : Prop := ¬(coord v 0 ≤ 36 ∧ 48 < coord v 1 ∧ coord v 1 < 72)

lemma isEnd_head {p : List (Vertex d)} {x y : Vertex d} (h : IsLatticePath p x y) : IsEnd p x :=
  Or.inl h.1

lemma isEnd_last {p : List (Vertex d)} {x y : Vertex d} (h : IsLatticePath p x y) : IsEnd p y :=
  Or.inr h.2.1

lemma gadget (hd : 2 ≤ d) {P' Q' : Vertex d} {ax s : ℕ} {r₁ r₂ : List (Vertex d)}
    (h1 : IsLatticePath r₁ (gP d) P') (h2 : IsLatticePath r₂ (gQ d) Q') (n1 : 3 ≤ r₁.length)
    (n2 : 3 ≤ r₂.length) (hlen : r₁.length + r₂.length = 480 * s + 2)
    (c1 : ∀ v ∈ r₁, v ≠ gQ d ∧ Clear v) (c2 : ∀ v ∈ r₂, v ≠ gP d ∧ Clear v)
    (h12 : ∀ v ∈ r₁, v ∉ r₂)
    (hs : ∀ v ∈ r₁ ++ r₂, v ∈ shrink d ∨
      ∃ t : ℤ, 0 ≤ t ∧ t ≤ 3 ∧ (v = P' - t • eVec d ax ∨ v = Q' - t • eVec d ax)) :
    GadgetRails d P' Q' ax s r₁ r₂ := by
  refine ⟨h1, h2, hlen, fun L hL => ⟨?_, ?_⟩, hs⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨three_le_rung L, (rung_path hd hL).2.2⟩
    · exact ⟨n1, h1.2.2⟩
    · exact ⟨n2, h2.2.2⟩
  · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
    · intro q hq v hv hvq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rcases mem_rung hd hL hv with rfl | rfl | h
        · exact ⟨isEnd_head (rung_path hd hL), isEnd_head h1⟩
        · exact absurd rfl (c1 _ hvq).1
        · exact absurd h (c1 _ hvq).2
      · rcases mem_rung hd hL hv with rfl | rfl | h
        · exact absurd rfl (c2 _ hvq).1
        · exact ⟨isEnd_last (rung_path hd hL), isEnd_head h2⟩
        · exact absurd h (c2 _ hvq).2
    · intro q hq v hv hvq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact absurd hvq (h12 v hv)

lemma shrink_f2 (p : ℤ × ℤ) (h : 2 ≤ p.1 ∧ p.1 ≤ 118 ∧ 2 ≤ p.2 ∧ p.2 ≤ 118) :
    f2 d 60 60 p ∈ shrink d := by
  intro i
  simp only [f2, pt]
  split_ifs <;> omega

lemma shrink_f3 (p : ℤ × ℤ × ℤ)
    (h : 2 ≤ p.1 ∧ p.1 ≤ 118 ∧ 2 ≤ p.2.1 ∧ p.2.1 ≤ 118 ∧ 2 ≤ p.2.2 ∧ p.2.2 ≤ 118) :
    f3 d 60 p ∈ shrink d := by
  intro i
  simp only [f3, pt]
  split_ifs <;> omega

/-- The conditions of `gadget` on the images of two plane paths. -/
lemma clear_f2 (hd : 2 ≤ d) (p : ℤ × ℤ) (e : ℤ × ℤ) (hne : p ≠ e)
    (h : ¬(p.1 ≤ 36 ∧ 48 < p.2 ∧ p.2 < 72)) :
    f2 d 60 60 p ≠ f2 d 60 60 e ∧ Clear (f2 d 60 60 p) := by
  refine ⟨fun h' => hne (inj_f2 hd 60 60 h'), ?_⟩
  rw [Clear, f2, coord_pt0 hd, coord_pt1 hd]
  exact h

theorem cubeInPlanePart (d : ℕ) : CubeInPlanePart d := by
  intro hd s hs1 hs5
  obtain ⟨L, hL, hsum⟩ := exists_loops 0 24 46 (240 * s - 120) 70 0 69 (by norm_num)
    (by omega) le_rfl (by norm_num) (by norm_num)
  have hA : ∀ p ∈ gcomb ((2, 48) : ℤ × ℤ) (1, 0) (0, -1) 70 (width L),
      2 ≤ p.1 ∧ p.1 ≤ 72 ∧ 2 ≤ p.2 ∧ p.2 ≤ 48 := by
    intro p hp
    obtain ⟨t, k, h1, h2, ht, hk⟩ := mem_comb2 hL hp
    simp only at h1 h2
    omega
  have hB : ∀ p ∈ ray ((72, 48) : ℤ × ℤ) (0, 1) 74, p.1 = 72 ∧ 48 ≤ p.2 ∧ p.2 ≤ 122 := by
    intro p hp
    obtain ⟨k, hk, h1, h2⟩ := mem_seg2 hp
    simp only at h1 h2
    omega
  have hC : ∀ p ∈ ray ((2, 72) : ℤ × ℤ) (1, 0) 46, p.2 = 72 ∧ 2 ≤ p.1 ∧ p.1 ≤ 48 := by
    intro p hp
    obtain ⟨k, hk, h1, h2⟩ := mem_seg2 hp
    simp only at h1 h2
    omega
  have hD : ∀ p ∈ ray ((48, 72) : ℤ × ℤ) (0, 1) 50, p.1 = 48 ∧ 72 ≤ p.2 ∧ p.2 ≤ 122 := by
    intro p hp
    obtain ⟨k, hk, h1, h2⟩ := mem_seg2 hp
    simp only at h1 h2
    omega
  have P1 : IsPath Step2 (gcomb (2, 48) (1, 0) (0, -1) 70 (width L) ++
      (ray (72, 48) (0, 1) 74).tail) (2, 48) (72, 122) := by
    refine (comb2 (2, 48) (1, 0) (0, -1) (72, 48) 70 hL (by norm_num) (by norm_num)
      (by intro a b a' b' h; simp [Prod.ext_iff] at h; omega) (by norm_num [Prod.ext_iff])).append
      (seg2 (72, 48) (0, 1) (72, 122) 74 (by norm_num) (by norm_num [Prod.ext_iff]))
      (fun c h1 h2 => ?_)
    have := hA c h1
    have := hB c h2
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  have P2 : IsPath Step2 (ray (2, 72) (1, 0) 46 ++ (ray (48, 72) (0, 1) 50).tail)
      (2, 72) (48, 122) := by
    refine (seg2 (2, 72) (1, 0) (48, 72) 46 (by norm_num) (by norm_num [Prod.ext_iff])).append
      (seg2 (48, 72) (0, 1) (48, 122) 50 (by norm_num) (by norm_num [Prod.ext_iff]))
      (fun c h1 h2 => ?_)
    have := hC c h1
    have := hD c h2
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  have M1 := fun p (hp : p ∈ gcomb ((2, 48) : ℤ × ℤ) (1, 0) (0, -1) 70 (width L) ++
      (ray (72, 48) (0, 1) 74).tail) => (mem_append_tail hp).imp (hA p) (hB p)
  have M2 := fun p (hp : p ∈ ray ((2, 72) : ℤ × ℤ) (1, 0) 46 ++ (ray (48, 72) (0, 1) 50).tail) =>
    (mem_append_tail hp).imp (hC p) (hD p)
  refine ⟨_, _, gadget hd (lift2 hd 60 60 P1) (lift2 hd 60 60 P2) ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [List.length_map, length_append_tail, length_gcomb, length_ray]; omega
  · rw [List.length_map, length_append_tail, length_ray, length_ray]; omega
  · rw [List.length_map, List.length_map, length_append_tail, length_append_tail, length_gcomb,
      length_ray, length_ray, length_ray, hsum]
    omega
  · intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
    have := M1 p hp
    exact clear_f2 hd p (2, 72) (fun h => by rw [h] at this; norm_num at this) (by omega)
  · intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
    have := M2 p hp
    exact clear_f2 hd p (2, 48) (fun h => by rw [h] at this; norm_num at this) (by omega)
  · intro v hv hv'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
    obtain ⟨q, hq, e⟩ := List.mem_map.1 hv'
    rw [inj_f2 hd 60 60 e] at hq
    have := M1 p hp
    have := M2 p hq
    omega
  · intro v hv
    rcases List.mem_append.1 hv with hv | hv <;> obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
    · have := M1 p hp
      by_cases h : p.2 ≤ 118
      · exact Or.inl (shrink_f2 p (by omega))
      · refine Or.inr ⟨122 - p.2, by omega, by omega, Or.inl ?_⟩
        rw [pt_sub1, f2]
        exact pt_congr (by omega) (by omega) (by omega)
    · have := M2 p hp
      by_cases h : p.2 ≤ 118
      · exact Or.inl (shrink_f2 p (by omega))
      · refine Or.inr ⟨122 - p.2, by omega, by omega, Or.inr ?_⟩
        rw [pt_sub1, f2]
        exact pt_congr (by omega) (by omega) (by omega)

theorem cubeStraightPart (d : ℕ) : CubeStraightPart d := by
  intro hd s hs1 hs5
  obtain ⟨L, hL, hsum⟩ := exists_loops 0 24 46 (240 * s - 120) 120 0 69 (by norm_num)
    (by omega) le_rfl (by norm_num) (by norm_num)
  have M1 : ∀ p ∈ gcomb ((2, 48) : ℤ × ℤ) (1, 0) (0, -1) 120 (width L),
      2 ≤ p.1 ∧ p.1 ≤ 122 ∧ 2 ≤ p.2 ∧ p.2 ≤ 48 ∧ (p.1 ≤ 72 ∨ p.2 = 48) := by
    intro p hp
    obtain ⟨t, k, h1, h2, ht, hk⟩ := mem_comb2 hL hp
    simp only at h1 h2
    omega
  have M2 : ∀ p ∈ ray ((2, 72) : ℤ × ℤ) (1, 0) 120, p.2 = 72 ∧ 2 ≤ p.1 ∧ p.1 ≤ 122 := by
    intro p hp
    obtain ⟨k, hk, h1, h2⟩ := mem_seg2 hp
    simp only at h1 h2
    omega
  have P1 := comb2 (2, 48) (1, 0) (0, -1) (122, 48) 120 hL (by norm_num) (by norm_num)
    (by intro a b a' b' h; simp [Prod.ext_iff] at h; omega) (by norm_num [Prod.ext_iff])
  have P2 := seg2 (2, 72) (1, 0) (122, 72) 120 (by norm_num) (by norm_num [Prod.ext_iff])
  refine ⟨_, _, gadget hd (lift2 hd 60 60 P1) (lift2 hd 60 60 P2) ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [List.length_map, length_gcomb]; omega
  · rw [List.length_map, length_ray]; omega
  · rw [List.length_map, List.length_map, length_gcomb, length_ray, hsum]
    omega
  · intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
    have := M1 p hp
    exact clear_f2 hd p (2, 72) (fun h => by rw [h] at this; norm_num at this) (by omega)
  · intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
    have := M2 p hp
    exact clear_f2 hd p (2, 48) (fun h => by rw [h] at this; norm_num at this) (by omega)
  · intro v hv hv'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
    obtain ⟨q, hq, e⟩ := List.mem_map.1 hv'
    rw [inj_f2 hd 60 60 e] at hq
    have := M1 p hp
    have := M2 p hq
    omega
  · intro v hv
    rcases List.mem_append.1 hv with hv | hv <;> obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
    · have := M1 p hp
      by_cases h : p.1 ≤ 118
      · exact Or.inl (shrink_f2 p (by omega))
      · refine Or.inr ⟨122 - p.1, by omega, by omega, Or.inl ?_⟩
        rw [pt_sub0, f2]
        exact pt_congr (by omega) (by omega) (by omega)
    · have := M2 p hp
      by_cases h : p.1 ≤ 118
      · exact Or.inl (shrink_f2 p (by omega))
      · refine Or.inr ⟨122 - p.1, by omega, by omega, Or.inr ?_⟩
        rw [pt_sub0, f2]
        exact pt_congr (by omega) (by omega) (by omega)

theorem cubeLastPart (d : ℕ) : CubeLastPart d := by
  intro hd s hs1 hs5
  obtain ⟨L, hL, hsum⟩ := exists_loops 0 24 46 (240 * s - 126) 114 0 69 (by norm_num)
    (by omega) le_rfl (by norm_num) (by norm_num)
  have hA : ∀ p ∈ gcomb ((2, 48) : ℤ × ℤ) (1, 0) (0, -1) 114 (width L),
      2 ≤ p.1 ∧ p.1 ≤ 116 ∧ 2 ≤ p.2 ∧ p.2 ≤ 48 := by
    intro p hp
    obtain ⟨t, k, h1, h2, ht, hk⟩ := mem_comb2 hL hp
    simp only at h1 h2
    omega
  have hB : ∀ p ∈ ray ((116, 48) : ℤ × ℤ) (0, 1) 24, p.1 = 116 ∧ 48 ≤ p.2 ∧ p.2 ≤ 72 := by
    intro p hp
    obtain ⟨k, hk, h1, h2⟩ := mem_seg2 hp
    simp only at h1 h2
    omega
  have hC : ∀ p ∈ ray ((116, 72) : ℤ × ℤ) (-1, 0) 114, p.2 = 72 ∧ 2 ≤ p.1 ∧ p.1 ≤ 116 := by
    intro p hp
    obtain ⟨k, hk, h1, h2⟩ := mem_seg2 hp
    simp only at h1 h2
    omega
  have M1 := fun p (hp : p ∈ gcomb ((2, 48) : ℤ × ℤ) (1, 0) (0, -1) 114 (width L) ++
      (ray (116, 48) (0, 1) 24).tail) => (mem_append_tail hp).imp (hA p) (hB p)
  have P1 : IsPath Step2 (gcomb (2, 48) (1, 0) (0, -1) 114 (width L) ++
      (ray (116, 48) (0, 1) 24).tail) (2, 48) (116, 72) := by
    refine (comb2 (2, 48) (1, 0) (0, -1) (116, 48) 114 hL (by norm_num) (by norm_num)
      (by intro a b a' b' h; simp [Prod.ext_iff] at h; omega) (by norm_num [Prod.ext_iff])).append
      (seg2 (116, 48) (0, 1) (116, 72) 24 (by norm_num) (by norm_num [Prod.ext_iff]))
      (fun c h1 h2 => ?_)
    have := hA c h1
    have := hB c h2
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  have P2 := P1.append
    (seg2 (116, 72) (-1, 0) (2, 72) 114 (by norm_num) (by norm_num [Prod.ext_iff]))
    (fun c h1 h2 => by
      have := M1 c h1
      have := hC c h2
      exact Prod.ext (by dsimp only; omega) (by dsimp only; omega))
  have M2 := fun p (hp : p ∈ gcomb ((2, 48) : ℤ × ℤ) (1, 0) (0, -1) 114 (width L) ++
      (ray (116, 48) (0, 1) 24).tail ++ (ray (116, 72) (-1, 0) 114).tail) =>
    (mem_append_tail hp).imp (M1 p) (hC p)
  have Q := lift2 hd 60 60 P2
  have hlen : ((gcomb ((2, 48) : ℤ × ℤ) (1, 0) (0, -1) 114 (width L) ++
      (ray (116, 48) (0, 1) 24).tail ++ (ray (116, 72) (-1, 0) 114).tail).map
        (f2 d 60 60)).length = 480 * s + 1 := by
    rw [List.length_map, length_append_tail, length_append_tail, length_gcomb, length_ray,
      length_ray, hsum]
    omega
  refine ⟨_, Q, hlen, fun L' hL' => ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨three_le_rung L', (rung_path hd hL').2.2⟩
    · exact ⟨by omega, Q.2.2⟩
  · refine List.Pairwise.cons ?_ (List.pairwise_singleton _ _)
    intro q hq v hv hvq
    rw [List.mem_singleton] at hq
    subst hq
    rcases mem_rung hd hL' hv with rfl | rfl | h
    · exact ⟨isEnd_head (rung_path hd hL'), isEnd_head Q⟩
    · exact ⟨isEnd_last (rung_path hd hL'), isEnd_last Q⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hvq
      rw [f2, coord_pt0 hd, coord_pt1 hd] at h
      have := M2 p hp
      omega
  · intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
    have := M2 p hp
    exact shrink_f2 p (by omega)

theorem cubeOrthPart (d : ℕ) : CubeOrthPart d := by
  intro hd s hs1 hs5
  have hd2 : 2 ≤ d := by omega
  obtain ⟨L, hL, hsum⟩ := exists_loops 0 19 46 (min (240 * s - 120) 874) 58 0 54 (by norm_num)
    (by omega) le_rfl (by norm_num) (by norm_num)
  obtain ⟨L', hL', hsum'⟩ := exists_loops 0 19 46
    (240 * s - 120 - min (240 * s - 120) 874) 58 0 54 (by norm_num) (by omega) le_rfl
    (by norm_num) (by norm_num)
  have hseg : ∀ x y : ℤ × ℤ × ℤ, x + ((62 : ℕ) : ℤ) • ((0, 0, 1) : ℤ × ℤ × ℤ) = y →
      IsPath Step3 (ray x (0, 0, 1) 62) x y := fun x y h =>
    isPath_ray (fun p => by simp [Step3]) (fun a b h' => by simpa [Prod.ext_iff] using h') h
  have hcomb : ∀ (x v y : ℤ × ℤ × ℤ) (L : List (ℕ × ℕ)), CombData L (Set.Icc 0 54) 46 →
      v = (0, -1, 0) ∨ v = (0, 1, 0) →
      x + ((58 : ℕ) : ℤ) • ((1, 0, 0) : ℤ × ℤ × ℤ) = y →
      IsPath Step3 (gcomb x (1, 0, 0) v 58 (width L)) x y := by
    intro x v y L hL hv hy
    have hv1 : ∀ p : ℤ × ℤ × ℤ, Step3 p (p + v) := fun p => by
      rcases hv with rfl | rfl <;> simp [Step3]
    have hv2 : ∀ p : ℤ × ℤ × ℤ, Step3 (p + v) p := fun p => by
      rcases hv with rfl | rfl <;> simp [Step3]
    have hind : Indep ((1, 0, 0) : ℤ × ℤ × ℤ) v := by
      intro a b a' b' h
      rcases hv with rfl | rfl <;> · simp [Prod.ext_iff] at h; omega
    exact isPath_gcomb (fun p => by simp [Step3]) hv1 hv2 hind (width_gap hL) hy
  have mem3 : ∀ (x v p : ℤ × ℤ × ℤ) (L : List (ℕ × ℕ)), CombData L (Set.Icc 0 54) 46 →
      p ∈ gcomb x (1, 0, 0) v 58 (width L) →
      ∃ t k : ℕ, p.1 = x.1 + t + k * v.1 ∧ p.2.1 = x.2.1 + k * v.2.1 ∧
        p.2.2 = x.2.2 + k * v.2.2 ∧ t ≤ 58 ∧ k ≤ 46 := by
    intro x v p L hL hp
    obtain ⟨t, k, e, ht, hk⟩ := mem_gcomb hp
    refine ⟨t, k, by simp [e], by simp [e], by simp [e], ht, ?_⟩
    rcases hk with hk | ⟨s, -, -, hks, hs0⟩
    · omega
    · exact hks.trans (width_bounds hL hs0).2
  have hray : ∀ (x p : ℤ × ℤ × ℤ), p ∈ ray x (0, 0, 1) 62 →
      p.1 = x.1 ∧ p.2.1 = x.2.1 ∧ x.2.2 ≤ p.2.2 ∧ p.2.2 ≤ x.2.2 + 62 := by
    intro x p hp
    obtain ⟨k, hk, e⟩ := mem_ray.1 hp
    have h1 : p.1 = x.1 := by simp [e]
    have h2 : p.2.1 = x.2.1 := by simp [e]
    have h3 : p.2.2 = x.2.2 + k := by simp [e]
    omega
  have hA : ∀ p ∈ gcomb ((2, 48, 60) : ℤ × ℤ × ℤ) (1, 0, 0) (0, -1, 0) 58 (width L),
      2 ≤ p.1 ∧ p.1 ≤ 60 ∧ 2 ≤ p.2.1 ∧ p.2.1 ≤ 48 ∧ p.2.2 = 60 := by
    intro p hp
    obtain ⟨t, k, h1, h2, h3, ht, hk⟩ := mem3 _ _ _ _ hL hp
    simp only at h1 h2 h3
    omega
  have hB : ∀ p ∈ gcomb ((2, 72, 60) : ℤ × ℤ × ℤ) (1, 0, 0) (0, 1, 0) 58 (width L'),
      2 ≤ p.1 ∧ p.1 ≤ 60 ∧ 72 ≤ p.2.1 ∧ p.2.1 ≤ 118 ∧ p.2.2 = 60 := by
    intro p hp
    obtain ⟨t, k, h1, h2, h3, ht, hk⟩ := mem3 _ _ _ _ hL' hp
    simp only at h1 h2 h3
    omega
  have hC : ∀ p ∈ ray ((60, 48, 60) : ℤ × ℤ × ℤ) (0, 0, 1) 62,
      p.1 = 60 ∧ p.2.1 = 48 ∧ 60 ≤ p.2.2 ∧ p.2.2 ≤ 122 := fun p hp => by
    have := hray _ _ hp
    simp only at this
    omega
  have hD : ∀ p ∈ ray ((60, 72, 60) : ℤ × ℤ × ℤ) (0, 0, 1) 62,
      p.1 = 60 ∧ p.2.1 = 72 ∧ 60 ≤ p.2.2 ∧ p.2.2 ≤ 122 := fun p hp => by
    have := hray _ _ hp
    simp only at this
    omega
  have P1 : IsPath Step3 (gcomb (2, 48, 60) (1, 0, 0) (0, -1, 0) 58 (width L) ++
      (ray (60, 48, 60) (0, 0, 1) 62).tail) (2, 48, 60) (60, 48, 122) := by
    refine (hcomb (2, 48, 60) (0, -1, 0) (60, 48, 60) L hL (Or.inl rfl)
      (by norm_num [Prod.ext_iff])).append
      (hseg (60, 48, 60) (60, 48, 122) (by norm_num [Prod.ext_iff])) (fun c h1 h2 => ?_)
    have := hA c h1
    have := hC c h2
    exact Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
  have P2 : IsPath Step3 (gcomb (2, 72, 60) (1, 0, 0) (0, 1, 0) 58 (width L') ++
      (ray (60, 72, 60) (0, 0, 1) 62).tail) (2, 72, 60) (60, 72, 122) := by
    refine (hcomb (2, 72, 60) (0, 1, 0) (60, 72, 60) L' hL' (Or.inr rfl)
      (by norm_num [Prod.ext_iff])).append
      (hseg (60, 72, 60) (60, 72, 122) (by norm_num [Prod.ext_iff])) (fun c h1 h2 => ?_)
    have := hB c h1
    have := hD c h2
    exact Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
  have M1 := fun p (hp : p ∈ gcomb ((2, 48, 60) : ℤ × ℤ × ℤ) (1, 0, 0) (0, -1, 0) 58 (width L) ++
      (ray (60, 48, 60) (0, 0, 1) 62).tail) => (mem_append_tail hp).imp (hA p) (hC p)
  have M2 := fun p (hp : p ∈ gcomb ((2, 72, 60) : ℤ × ℤ × ℤ) (1, 0, 0) (0, 1, 0) 58 (width L') ++
      (ray (60, 72, 60) (0, 0, 1) 62).tail) => (mem_append_tail hp).imp (hB p) (hD p)
  have clear3 : ∀ (p e : ℤ × ℤ × ℤ), p ≠ e → ¬(p.1 ≤ 36 ∧ 48 < p.2.1 ∧ p.2.1 < 72) →
      f3 d 60 p ≠ f3 d 60 e ∧ Clear (f3 d 60 p) := by
    intro p e hne h
    refine ⟨fun h' => hne (inj_f3 hd 60 h'), ?_⟩
    rw [Clear, f3, coord_pt0 hd2, coord_pt1 hd2]
    exact h
  refine ⟨_, _, gadget hd2 (lift3 hd 60 P1) (lift3 hd 60 P2) ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [List.length_map, length_append_tail, length_gcomb, length_ray]; omega
  · rw [List.length_map, length_append_tail, length_gcomb, length_ray]; omega
  · rw [List.length_map, List.length_map, length_append_tail, length_append_tail, length_gcomb,
      length_gcomb, length_ray, length_ray, hsum, hsum']
    omega
  · intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
    have := M1 p hp
    exact clear3 p (2, 72, 60) (fun h => by rw [h] at this; norm_num at this) (by omega)
  · intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
    have := M2 p hp
    exact clear3 p (2, 48, 60) (fun h => by rw [h] at this; norm_num at this) (by omega)
  · intro v hv hv'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
    obtain ⟨q, hq, e⟩ := List.mem_map.1 hv'
    rw [inj_f3 hd 60 e] at hq
    have := M1 p hp
    have := M2 p hq
    omega
  · intro v hv
    rcases List.mem_append.1 hv with hv | hv <;> obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
    · have := M1 p hp
      by_cases h : p.2.2 ≤ 118
      · exact Or.inl (shrink_f3 p (by omega))
      · refine Or.inr ⟨122 - p.2.2, by omega, by omega, Or.inl ?_⟩
        rw [pt_sub2, f3]
        exact pt_congr (by omega) (by omega) (by omega)
    · have := M2 p hp
      by_cases h : p.2.2 ≤ 118
      · exact Or.inl (shrink_f3 p (by omega))
      · refine Or.inr ⟨122 - p.2.2, by omega, by omega, Or.inr ?_⟩
        rw [pt_sub2, f3]
        exact pt_congr (by omega) (by omega) (by omega)

/-! ### The central square -/

lemma mem_rect2 (hd : 2 ≤ d) {a₁ a₂ b₁ b₂ : ℤ} (p : ℤ × ℤ)
    (h : a₁ ≤ p.1 ∧ p.1 ≤ a₂ ∧ b₁ ≤ p.2 ∧ p.2 ≤ b₂) : f2 d 0 0 p ∈ rect d a₁ a₂ b₁ b₂ := by
  refine ⟨?_, ?_, ?_, ?_, fun i hi => ?_⟩
  · rw [f2, coord_pt0 hd]; exact h.1
  · rw [f2, coord_pt0 hd]; exact h.2.1
  · rw [f2, coord_pt1 hd]; exact h.2.2.1
  · rw [f2, coord_pt1 hd]; exact h.2.2.2
  · simp only [f2, pt]
    split_ifs <;> omega

lemma rot_pt (a b : ℤ) : rot (pt d a b 0 0) = pt d (-a) (-b) 0 0 := by
  funext i
  simp only [rot, pt]
  split_ifs <;> omega

lemma rot_path {p : List (Vertex d)} {x y : Vertex d} (h : IsLatticePath p x y) :
    IsLatticePath (p.map rot) (rot x) (rot y) := by
  have hinv : Function.Involutive (rot (d := d)) := by
    intro x
    funext i
    simp only [rot]
    split_ifs <;> simp
  refine IsPath.map (A := (nearestNeighborGraph d).Adj) (B := (nearestNeighborGraph d).Adj) h rot
    hinv.injective fun a b hab => ?_
  rw [lattice_adj_iff_l1Dist] at hab ⊢
  rw [← hab]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [rot]
  split_ifs
  · rw [neg_sub_neg, abs_sub_comm]
  · rfl

/-- A central path of `ω` in two coordinates carried into the lattice, with its region. -/
lemma central_of (hd : 2 ≤ d) {q : List (ℤ × ℤ)} {x y : ℤ × ℤ} {S : Set (Vertex d)}
    (h : IsPath Step2 q x y) (hS : ∀ p ∈ q, f2 d 0 0 p ∈ S) :
    IsLatticePath (q.map (f2 d 0 0)) (f2 d 0 0 x) (f2 d 0 0 y) ∧
      ∀ v ∈ q.map (f2 d 0 0), v ∈ S := by
  refine ⟨lift2 hd 0 0 h, fun v hv => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
  exact hS p hp

lemma central_rot {q : List (Vertex d)} {x y x' y' : Vertex d} {S : Set (Vertex d)}
    (h : IsLatticePath q x y ∧ ∀ v ∈ q, v ∈ S) (hx : rot x = x') (hy : rot y = y') :
    IsLatticePath (q.map rot) x' y' ∧ ∀ v ∈ q.map rot, v ∈ rot '' S := by
  subst hx hy
  refine ⟨rot_path h.1, fun v hv => ?_⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
  exact ⟨u, h.2 u hu, rfl⟩

lemma central_mid (hd : 2 ≤ d) : ∃ L : List (ℕ × ℕ), CombData L (Set.Icc 1 39) 10 ∧
    (midPath d L L).length = 481 ∧
    IsLatticePath (midPath d L L) (pt d 0 (-40) 0 0) (pt d 0 40 0 0) ∧
    ∀ v ∈ midPath d L L,
      v ∈ rect d 0 0 (-40) 40 ∪ rect d 1 10 (-39) 0 ∪ rect d (-10) (-1) 0 39 := by
  obtain ⟨L, hL, hsum⟩ := exists_loops 1 13 10 100 40 1 39 (by norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num)
  refine ⟨L, hL, ?_⟩
  have e : midPath d L L = (gcomb (0, -40) (0, 1) (1, 0) 40 (width L) ++
      (gcomb (0, 40) (0, -1) (-1, 0) 40 (width L)).reverse.tail).map (f2 d 0 0) := by
    have h1 : (gcomb ((0, -40) : ℤ × ℤ) (0, 1) (1, 0) 40 (width L)).map (f2 d 0 0)
        = comb (pt d 0 (-40) 0 0) (eVec d 1) (eVec d 0) 40 L := by
      rw [comb_eq]
      apply map_gcomb
      intro t k
      funext i
      simp only [f2, eVec, pt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add,
        Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
      split_ifs <;> omega
    have h2 : (gcomb ((0, 40) : ℤ × ℤ) (0, -1) (-1, 0) 40 (width L)).map (f2 d 0 0)
        = comb (pt d 0 40 0 0) (-eVec d 1) (-eVec d 0) 40 L := by
      rw [comb_eq]
      apply map_gcomb
      intro t k
      funext i
      simp only [f2, eVec, pt, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
      split_ifs <;> omega
    rw [midPath, ← h1, ← h2, List.map_append, List.map_tail, List.map_reverse]
  have hA : ∀ p ∈ gcomb ((0, -40) : ℤ × ℤ) (0, 1) (1, 0) 40 (width L),
      p.1 = 0 ∧ -40 ≤ p.2 ∧ p.2 ≤ 0 ∨ 1 ≤ p.1 ∧ p.1 ≤ 10 ∧ -39 ≤ p.2 ∧ p.2 ≤ 0 := by
    intro p hp
    obtain ⟨t, k, h1, h2, ht, hk⟩ := mem_comb2 hL hp
    simp only at h1 h2
    omega
  have hB : ∀ p ∈ (gcomb ((0, 40) : ℤ × ℤ) (0, -1) (-1, 0) 40 (width L)).reverse,
      p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ 40 ∨ -10 ≤ p.1 ∧ p.1 ≤ -1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 39 := by
    intro p hp
    obtain ⟨t, k, h1, h2, ht, hk⟩ := mem_comb2 hL (List.mem_reverse.1 hp)
    simp only at h1 h2
    omega
  have P : IsPath Step2 (gcomb (0, -40) (0, 1) (1, 0) 40 (width L) ++
      (gcomb (0, 40) (0, -1) (-1, 0) 40 (width L)).reverse.tail) (0, -40) (0, 40) := by
    refine (comb2 (0, -40) (0, 1) (1, 0) (0, 0) 40 hL (by norm_num) (by norm_num)
      (by intro a b a' b' h; simp [Prod.ext_iff] at h; omega)
      (by norm_num [Prod.ext_iff])).append
      ((comb2 (0, 40) (0, -1) (-1, 0) (0, 0) 40 hL (by norm_num) (by norm_num)
        (by intro a b a' b' h; simp [Prod.ext_iff] at h; omega)
        (by norm_num [Prod.ext_iff])).reverse
          (fun a b h => by unfold Step2 at h ⊢; rwa [abs_sub_comm, abs_sub_comm a.2]))
      (fun c h1 h2 => ?_)
    have := hA c h1
    have := hB c h2
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  rw [e]
  refine ⟨?_, central_of hd P fun p hp => ?_⟩
  · rw [List.length_map, length_append_tail, List.length_reverse, length_gcomb, length_gcomb,
      hsum]
  · rcases mem_append_tail hp with h | h
    · rcases hA p h with h | h
      · exact Or.inl (Or.inl (mem_rect2 hd p (by omega)))
      · exact Or.inl (Or.inr (mem_rect2 hd p (by omega)))
    · rcases hB p h with h | h
      · exact Or.inl (Or.inl (mem_rect2 hd p (by omega)))
      · exact Or.inr (mem_rect2 hd p (by omega))

lemma central_rung (hd : 2 ≤ d) (b : ℕ) (hb1 : 1 ≤ b) (hb5 : b ≤ 5) :
    ∃ L : List (ℕ × ℕ), CombData L (Set.Icc 0 38) 24 ∧ (swRung d L).length = 480 / b + 1 ∧
      IsLatticePath (swRung d L) (pt d (-40) 0 0 0) (pt d 0 (-40) 0 0) ∧
      ∀ v ∈ swRung d L, v ∈ rect d (-40) (-36) 0 0 ∪ rect d (-36) (-36) (-40) 0 ∪
        rect d (-35) (-12) (-39) 0 ∪ rect d (-36) 0 (-40) (-40) := by
  obtain ⟨L, hL, hsum⟩ := exists_loops 0 13 24 (240 / b - 40) 40 0 38 (by norm_num)
    (by interval_cases b <;> norm_num) le_rfl (by norm_num) (by norm_num)
  refine ⟨L, hL, ?_⟩
  have PC := comb2 (-36, 0) (0, -1) (1, 0) (-36, -40) 40 hL (by norm_num) (by norm_num)
    (by intro a b a' b' h; simp [Prod.ext_iff] at h; omega) (by norm_num [Prod.ext_iff])
  have e : swRung d L = (ray (-40, 0) (1, 0) 4 ++
      (gcomb (-36, 0) (0, -1) (1, 0) 40 (width L)).tail ++
        (ray (-36, -40) (1, 0) 36).tail).map (f2 d 0 0) := by
    have hC : (gcomb ((-36, 0) : ℤ × ℤ) (0, -1) (1, 0) 40 (width L)).map (f2 d 0 0)
        = comb (pt d (-36) 0 0 0) (-eVec d 1) (eVec d 0) 40 L := by
      rw [comb_eq]
      apply map_gcomb
      intro t k
      funext i
      simp only [f2, eVec, pt, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
      split_ifs <;> omega
    have hA : ray ((-40, 0) : ℤ × ℤ) (1, 0) 4
        = (List.range 4).map (fun k : ℕ => ((-40 + (k : ℤ), 0) : ℤ × ℤ)) ++ [(-36, 0)] := by
      rw [ray, List.range_succ, List.map_append]
      simp
    have hB : (ray ((-36, -40) : ℤ × ℤ) (1, 0) 36).tail
        = (List.range' 1 36).map (fun k : ℕ => ((-36 + (k : ℤ), -40) : ℤ × ℤ)) := by
      rw [ray_eq_cons, List.tail_cons]
      simp
    have hC' := PC.cons_tail
    rw [swRung, ← hC, hA, hB]
    conv_lhs => rw [hC']
    simp [f2, List.map_append, Function.comp_def]
  have hA : ∀ p ∈ ray ((-40, 0) : ℤ × ℤ) (1, 0) 4, p.2 = 0 ∧ -40 ≤ p.1 ∧ p.1 ≤ -36 := by
    intro p hp
    obtain ⟨k, hk, h1, h2⟩ := mem_seg2 hp
    simp only at h1 h2
    omega
  have hC : ∀ p ∈ gcomb ((-36, 0) : ℤ × ℤ) (0, -1) (1, 0) 40 (width L),
      (p.1 = -36 ∧ -40 ≤ p.2 ∧ p.2 ≤ 0) ∨
        (-35 ≤ p.1 ∧ p.1 ≤ -12 ∧ -39 ≤ p.2 ∧ p.2 ≤ 0) := by
    intro p hp
    obtain ⟨t, k, h1, h2, ht, hk⟩ := mem_comb2 hL hp
    simp only at h1 h2
    omega
  have hB : ∀ p ∈ ray ((-36, -40) : ℤ × ℤ) (1, 0) 36, p.2 = -40 ∧ -36 ≤ p.1 ∧ p.1 ≤ 0 := by
    intro p hp
    obtain ⟨k, hk, h1, h2⟩ := mem_seg2 hp
    simp only at h1 h2
    omega
  have P1 : IsPath Step2 (ray (-40, 0) (1, 0) 4 ++
      (gcomb (-36, 0) (0, -1) (1, 0) 40 (width L)).tail) (-40, 0) (-36, -40) := by
    refine (seg2 (-40, 0) (1, 0) (-36, 0) 4 (by norm_num) (by norm_num [Prod.ext_iff])).append PC
      (fun c h1 h2 => ?_)
    have := hA c h1
    have := hC c h2
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  have P2 := P1.append
    (seg2 (-36, -40) (1, 0) (0, -40) 36 (by norm_num) (by norm_num [Prod.ext_iff]))
    (fun c h1 h2 => by
      have := hB c h2
      rcases mem_append_tail h1 with h | h
      · have := hA c h; omega
      · have := hC c h
        exact Prod.ext (by dsimp only; omega) (by dsimp only; omega))
  rw [e]
  refine ⟨?_, central_of hd P2 fun p hp => ?_⟩
  · rw [List.length_map, length_append_tail, length_append_tail, length_ray, length_gcomb,
      length_ray, hsum]
    interval_cases b <;> norm_num
  · rcases mem_append_tail hp with h | h
    · rcases mem_append_tail h with h | h
      · have := hA p h
        exact Or.inl (Or.inl (Or.inl (mem_rect2 hd p (by omega))))
      · rcases hC p h with h | h
        · exact Or.inl (Or.inl (Or.inr (mem_rect2 hd p (by omega))))
        · exact Or.inl (Or.inr (mem_rect2 hd p (by omega)))
    · have := hB p h
      exact Or.inr (mem_rect2 hd p (by omega))

lemma central_sw (hd : 2 ≤ d) (b : ℕ) (hb1 : 1 ≤ b) (hb5 : b ≤ 5) :
    ∃ o i : List (Vertex d), o.length + i.length = 480 * b + 2 ∧
      (IsLatticePath o (pt d (-40) 0 0 0) (pt d (-72) (-122) 0 0) ∧
        ∀ v ∈ o, v ∈ rect d (-40) (-40) (-42) 0 ∪ rect d (-72) (-40) (-42) (-42) ∪
          rect d (-116) (-72) (-119) (-43) ∪ rect d (-72) (-72) (-122) (-120)) ∧
      (IsLatticePath i (pt d 0 (-40) 0 0) (pt d (-48) (-122) 0 0) ∧
        ∀ v ∈ i, v ∈ rect d 0 0 (-46) (-40) ∪ rect d (-48) 0 (-46) (-46) ∪
          rect d (-48) (-6) (-119) (-47) ∪ rect d (-48) (-48) (-122) (-120)) := by
  obtain ⟨L, hL, hsum⟩ := exists_loops 1 26 44 (240 * b - 142) 80 1 76 (by norm_num)
    (by omega) le_rfl (by norm_num) (by norm_num)
  have hA : ∀ p ∈ ray ((-40, 0) : ℤ × ℤ) (0, -1) 42, p.1 = -40 ∧ -42 ≤ p.2 ∧ p.2 ≤ 0 := by
    intro p hp
    obtain ⟨k, hk, h1, h2⟩ := mem_seg2 hp
    simp only at h1 h2
    omega
  have hB : ∀ p ∈ ray ((-40, -42) : ℤ × ℤ) (-1, 0) 32, p.2 = -42 ∧ -72 ≤ p.1 ∧ p.1 ≤ -40 := by
    intro p hp
    obtain ⟨k, hk, h1, h2⟩ := mem_seg2 hp
    simp only at h1 h2
    omega
  have hC : ∀ p ∈ gcomb ((-72, -42) : ℤ × ℤ) (0, -1) (-1, 0) 80 (width L),
      (p.1 = -72 ∧ -122 ≤ p.2 ∧ p.2 ≤ -42) ∨
        (-116 ≤ p.1 ∧ p.1 ≤ -73 ∧ -119 ≤ p.2 ∧ p.2 ≤ -43) := by
    intro p hp
    obtain ⟨t, k, h1, h2, ht, hk⟩ := mem_comb2 hL hp
    simp only at h1 h2
    omega
  have hD : ∀ p ∈ ray ((0, -40) : ℤ × ℤ) (0, -1) 6, p.1 = 0 ∧ -46 ≤ p.2 ∧ p.2 ≤ -40 := by
    intro p hp
    obtain ⟨k, hk, h1, h2⟩ := mem_seg2 hp
    simp only at h1 h2
    omega
  have hE : ∀ p ∈ ray ((0, -46) : ℤ × ℤ) (-1, 0) 48, p.2 = -46 ∧ -48 ≤ p.1 ∧ p.1 ≤ 0 := by
    intro p hp
    obtain ⟨k, hk, h1, h2⟩ := mem_seg2 hp
    simp only at h1 h2
    omega
  have hF : ∀ p ∈ ray ((-48, -46) : ℤ × ℤ) (0, -1) 76, p.1 = -48 ∧ -122 ≤ p.2 ∧ p.2 ≤ -46 := by
    intro p hp
    obtain ⟨k, hk, h1, h2⟩ := mem_seg2 hp
    simp only at h1 h2
    omega
  have O1 : IsPath Step2 (ray (-40, 0) (0, -1) 42 ++ (ray (-40, -42) (-1, 0) 32).tail)
      (-40, 0) (-72, -42) := by
    refine (seg2 (-40, 0) (0, -1) (-40, -42) 42 (by norm_num) (by norm_num [Prod.ext_iff])).append
      (seg2 (-40, -42) (-1, 0) (-72, -42) 32 (by norm_num) (by norm_num [Prod.ext_iff]))
      (fun c h1 h2 => ?_)
    have := hA c h1
    have := hB c h2
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  have O2 := O1.append (comb2 (-72, -42) (0, -1) (-1, 0) (-72, -122) 80 hL (by norm_num)
      (by norm_num) (by intro a b a' b' h; simp [Prod.ext_iff] at h; omega)
      (by norm_num [Prod.ext_iff]))
    (fun c h1 h2 => by
      have := hC c h2
      rcases mem_append_tail h1 with h | h
      · have := hA c h; omega
      · have := hB c h
        exact Prod.ext (by dsimp only; omega) (by dsimp only; omega))
  have I1 : IsPath Step2 (ray (0, -40) (0, -1) 6 ++ (ray (0, -46) (-1, 0) 48).tail)
      (0, -40) (-48, -46) := by
    refine (seg2 (0, -40) (0, -1) (0, -46) 6 (by norm_num) (by norm_num [Prod.ext_iff])).append
      (seg2 (0, -46) (-1, 0) (-48, -46) 48 (by norm_num) (by norm_num [Prod.ext_iff]))
      (fun c h1 h2 => ?_)
    have := hD c h1
    have := hE c h2
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  have I2 := I1.append
    (seg2 (-48, -46) (0, -1) (-48, -122) 76 (by norm_num) (by norm_num [Prod.ext_iff]))
    (fun c h1 h2 => by
      have := hF c h2
      rcases mem_append_tail h1 with h | h
      · have := hD c h; omega
      · have := hE c h
        exact Prod.ext (by dsimp only; omega) (by dsimp only; omega))
  refine ⟨_, _, ?_, central_of hd O2 fun p hp => ?_, central_of hd I2 fun p hp => ?_⟩
  · rw [List.length_map, List.length_map, length_append_tail, length_append_tail,
      length_append_tail, length_append_tail, length_ray, length_ray, length_gcomb, length_ray,
      length_ray, length_ray, hsum]
    omega
  · rcases mem_append_tail hp with h | h
    · rcases mem_append_tail h with h | h
      · have := hA p h
        exact Or.inl (Or.inl (Or.inl (mem_rect2 hd p (by omega))))
      · have := hB p h
        exact Or.inl (Or.inl (Or.inr (mem_rect2 hd p (by omega))))
    · rcases hC p h with h | h
      · by_cases h1 : p.2 = -42
        · exact Or.inl (Or.inl (Or.inr (mem_rect2 hd p (by omega))))
        by_cases h2 : p.2 ≤ -120
        · exact Or.inr (mem_rect2 hd p (by omega))
        · exact Or.inl (Or.inr (mem_rect2 hd p (by omega)))
      · exact Or.inl (Or.inr (mem_rect2 hd p (by omega)))
  · rcases mem_append_tail hp with h | h
    · rcases mem_append_tail h with h | h
      · have := hD p h
        exact Or.inl (Or.inl (Or.inl (mem_rect2 hd p (by omega))))
      · have := hE p h
        exact Or.inl (Or.inl (Or.inr (mem_rect2 hd p (by omega))))
    · have := hF p h
      by_cases h1 : p.2 = -46
      · exact Or.inl (Or.inl (Or.inr (mem_rect2 hd p (by omega))))
      by_cases h2 : p.2 ≤ -120
      · exact Or.inr (mem_rect2 hd p (by omega))
      · exact Or.inl (Or.inr (mem_rect2 hd p (by omega)))

lemma central_nw (hd : 2 ≤ d) (b : ℕ) (hb1 : 1 ≤ b) (hb5 : b ≤ 5) :
    ∃ o i : List (Vertex d), o.length + i.length = 480 * b + 2 ∧
      (IsLatticePath o (pt d (-40) 0 0 0) (pt d (-72) 122 0 0) ∧
        ∀ v ∈ o, v ∈ rect d (-40) (-40) 0 36 ∪ rect d (-72) (-40) 36 36 ∪
          rect d (-116) (-72) 37 119 ∪ rect d (-72) (-72) 120 122) ∧
      (IsLatticePath i (pt d 0 40 0 0) (pt d (-48) 122 0 0) ∧
        ∀ v ∈ i, v ∈ rect d (-48) 0 40 40 ∪ rect d (-48) (-12) 41 119 ∪
          rect d (-48) (-48) 120 122) := by
  obtain ⟨L, hL, hsum⟩ := exists_loops 1 26 44 (240 * b - 142) 86 1 76 (by norm_num)
    (by omega) le_rfl (by norm_num) (by norm_num)
  have hA : ∀ p ∈ ray ((-40, 0) : ℤ × ℤ) (0, 1) 36, p.1 = -40 ∧ 0 ≤ p.2 ∧ p.2 ≤ 36 := by
    intro p hp
    obtain ⟨k, hk, h1, h2⟩ := mem_seg2 hp
    simp only at h1 h2
    omega
  have hB : ∀ p ∈ ray ((-40, 36) : ℤ × ℤ) (-1, 0) 32, p.2 = 36 ∧ -72 ≤ p.1 ∧ p.1 ≤ -40 := by
    intro p hp
    obtain ⟨k, hk, h1, h2⟩ := mem_seg2 hp
    simp only at h1 h2
    omega
  have hC : ∀ p ∈ gcomb ((-72, 36) : ℤ × ℤ) (0, 1) (-1, 0) 86 (width L),
      (p.1 = -72 ∧ 36 ≤ p.2 ∧ p.2 ≤ 122) ∨
        (-116 ≤ p.1 ∧ p.1 ≤ -73 ∧ 37 ≤ p.2 ∧ p.2 ≤ 119) := by
    intro p hp
    obtain ⟨t, k, h1, h2, ht, hk⟩ := mem_comb2 hL hp
    simp only at h1 h2
    omega
  have hD : ∀ p ∈ ray ((0, 40) : ℤ × ℤ) (-1, 0) 48, p.2 = 40 ∧ -48 ≤ p.1 ∧ p.1 ≤ 0 := by
    intro p hp
    obtain ⟨k, hk, h1, h2⟩ := mem_seg2 hp
    simp only at h1 h2
    omega
  have hE : ∀ p ∈ ray ((-48, 40) : ℤ × ℤ) (0, 1) 82, p.1 = -48 ∧ 40 ≤ p.2 ∧ p.2 ≤ 122 := by
    intro p hp
    obtain ⟨k, hk, h1, h2⟩ := mem_seg2 hp
    simp only at h1 h2
    omega
  have O1 : IsPath Step2 (ray (-40, 0) (0, 1) 36 ++ (ray (-40, 36) (-1, 0) 32).tail)
      (-40, 0) (-72, 36) := by
    refine (seg2 (-40, 0) (0, 1) (-40, 36) 36 (by norm_num) (by norm_num [Prod.ext_iff])).append
      (seg2 (-40, 36) (-1, 0) (-72, 36) 32 (by norm_num) (by norm_num [Prod.ext_iff]))
      (fun c h1 h2 => ?_)
    have := hA c h1
    have := hB c h2
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  have O2 := O1.append (comb2 (-72, 36) (0, 1) (-1, 0) (-72, 122) 86 hL (by norm_num)
      (by norm_num) (by intro a b a' b' h; simp [Prod.ext_iff] at h; omega)
      (by norm_num [Prod.ext_iff]))
    (fun c h1 h2 => by
      have := hC c h2
      rcases mem_append_tail h1 with h | h
      · have := hA c h; omega
      · have := hB c h
        exact Prod.ext (by dsimp only; omega) (by dsimp only; omega))
  have I1 : IsPath Step2 (ray (0, 40) (-1, 0) 48 ++ (ray (-48, 40) (0, 1) 82).tail)
      (0, 40) (-48, 122) := by
    refine (seg2 (0, 40) (-1, 0) (-48, 40) 48 (by norm_num) (by norm_num [Prod.ext_iff])).append
      (seg2 (-48, 40) (0, 1) (-48, 122) 82 (by norm_num) (by norm_num [Prod.ext_iff]))
      (fun c h1 h2 => ?_)
    have := hD c h1
    have := hE c h2
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  refine ⟨_, _, ?_, central_of hd O2 fun p hp => ?_, central_of hd I1 fun p hp => ?_⟩
  · rw [List.length_map, List.length_map, length_append_tail, length_append_tail,
      length_append_tail, length_ray, length_ray, length_gcomb, length_ray, length_ray, hsum]
    omega
  · rcases mem_append_tail hp with h | h
    · rcases mem_append_tail h with h | h
      · have := hA p h
        exact Or.inl (Or.inl (Or.inl (mem_rect2 hd p (by omega))))
      · have := hB p h
        exact Or.inl (Or.inl (Or.inr (mem_rect2 hd p (by omega))))
    · rcases hC p h with h | h
      · by_cases h1 : p.2 = 36
        · exact Or.inl (Or.inl (Or.inr (mem_rect2 hd p (by omega))))
        by_cases h2 : 120 ≤ p.2
        · exact Or.inr (mem_rect2 hd p (by omega))
        · exact Or.inl (Or.inr (mem_rect2 hd p (by omega)))
      · exact Or.inl (Or.inr (mem_rect2 hd p (by omega)))
  · rcases mem_append_tail hp with h | h
    · have := hD p h
      exact Or.inl (Or.inl (mem_rect2 hd p (by omega)))
    · have := hE p h
      by_cases h1 : p.2 = 40
      · exact Or.inl (Or.inl (mem_rect2 hd p (by omega)))
      by_cases h2 : 120 ≤ p.2
      · exact Or.inr (mem_rect2 hd p (by omega))
      · exact Or.inl (Or.inr (mem_rect2 hd p (by omega)))

lemma central_gamma (hd : 2 ≤ d) : ∃ γ : List (Vertex d),
    IsLatticePath γ (pt d (-40) 0 0 0) (pt d 40 0 0 0) ∧ γ.length = 481 ∧
      ∀ v ∈ γ, v ∈ rect d (-40) 40 (-40) 40 := by
  obtain ⟨L, hL, hsum⟩ := exists_loops 0 5 40 200 80 0 12 (by norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num)
  have P := comb2 (-40, 0) (1, 0) (0, 1) (40, 0) 80 hL (by norm_num) (by norm_num)
    (by intro a b a' b' h; simp [Prod.ext_iff] at h; omega) (by norm_num [Prod.ext_iff])
  have H := central_of hd (S := rect d (-40) 40 (-40) 40) P fun p hp => by
    obtain ⟨t, k, h1, h2, ht, hk⟩ := mem_comb2 hL hp
    simp only at h1 h2
    exact mem_rect2 hd p (by omega)
  refine ⟨_, H.1, ?_, H.2⟩
  rw [List.length_map, length_gcomb, hsum]

theorem centralPart (d : ℕ) : CentralPart d := by
  intro hd b₀ b₁ h01 h05 h11 h15
  obtain ⟨Lm, hLm, lm, pm, rm⟩ := central_mid hd
  obtain ⟨Lr, hLr, lr, pr, rr⟩ := central_rung hd b₀ h01 h05
  obtain ⟨so, si, ls, so', si'⟩ := central_sw hd b₁ h11 h15
  obtain ⟨no, ni, ln, no', ni'⟩ := central_nw hd b₀ h01 h05
  obtain ⟨γ, hγ⟩ := central_gamma hd
  have hrot : ∀ a b a' b' : ℤ, -a = a' → -b = b' → rot (pt d a b 0 0) = pt d a' b' 0 0 := by
    intro a b a' b' h h'
    rw [rot_pt, h, h']
  have r6 := central_rot (x' := pt d 40 0 0 0) (y' := pt d 0 40 0 0) ⟨pr, rr⟩
    (hrot _ _ _ _ (by norm_num) (by norm_num)) (hrot _ _ _ _ (by norm_num) (by norm_num))
  have r7 := central_rot (x' := pt d 40 0 0 0) (y' := pt d 72 122 0 0) so'
    (hrot _ _ _ _ (by norm_num) (by norm_num)) (hrot _ _ _ _ (by norm_num) (by norm_num))
  have r8 := central_rot (x' := pt d 0 40 0 0) (y' := pt d 48 122 0 0) si'
    (hrot _ _ _ _ (by norm_num) (by norm_num)) (hrot _ _ _ _ (by norm_num) (by norm_num))
  have r9 := central_rot (x' := pt d 40 0 0 0) (y' := pt d 72 (-122) 0 0) no'
    (hrot _ _ _ _ (by norm_num) (by norm_num)) (hrot _ _ _ _ (by norm_num) (by norm_num))
  have r10 := central_rot (x' := pt d 0 (-40) 0 0) (y' := pt d 48 (-122) 0 0) ni'
    (hrot _ _ _ _ (by norm_num) (by norm_num)) (hrot _ _ _ _ (by norm_num) (by norm_num))
  refine ⟨![midPath d Lm Lm, swRung d Lr, so, si, no, ni, (swRung d Lr).map rot, so.map rot,
    si.map rot, no.map rot, ni.map rot], ?_, ⟨Lm, Lm, hLm, hLm, rfl⟩, ⟨Lr, hLr, rfl, rfl⟩,
    lm, lr, ls, ?_, ln, ?_, γ, hγ⟩
  · intro k
    fin_cases k
    exacts [⟨pm, rm⟩, ⟨pr, rr⟩, so', si', no', ni', r6, r7, r8, r9, r10]
  · change (so.map rot).length + (si.map rot).length = 480 * b₁ + 2
    rw [List.length_map, List.length_map, ls]
  · change (no.map rot).length + (ni.map rot).length = 480 * b₀ + 2
    rw [List.length_map, List.length_map, ln]

end BridgePaths
