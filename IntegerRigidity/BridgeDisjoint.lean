/-
Disjointness and position of the central regions, the boxes, the collar and the corridor. All the
regions lie in the plane of the first two axes apart from the boxes and the collar, so the claims
reduce to finitely many comparisons of rectangles, which the kernel decides. The result is about
Problem 1.4.
-/
import IntegerRigidity.BridgeGeometry

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BridgePaths

open IntegerRigidity BridgeCut LatticeProb.Percolation

variable {d : ℕ}

/-- A rectangle: lower and upper bound of the first coordinate, then of the second. -/
abbrev Rct : Type := ℤ × ℤ × ℤ × ℤ

/-- The rectangles of the eleven central regions. -/
def regionRects : Fin 11 → List Rct :=
  ![[(0, 0, -40, 40), (1, 10, -39, 0), (-10, -1, 0, 39)],
    [(-40, -36, 0, 0), (-36, -36, -40, 0), (-35, -12, -39, 0), (-36, 0, -40, -40)],
    [(-40, -40, -42, 0), (-72, -40, -42, -42), (-116, -72, -119, -43), (-72, -72, -122, -120)],
    [(0, 0, -46, -40), (-48, 0, -46, -46), (-48, -6, -119, -47), (-48, -48, -122, -120)],
    [(-40, -40, 0, 36), (-72, -40, 36, 36), (-116, -72, 37, 119), (-72, -72, 120, 122)],
    [(-48, 0, 40, 40), (-48, -12, 41, 119), (-48, -48, 120, 122)],
    [(36, 40, 0, 0), (36, 36, 0, 40), (12, 35, 0, 39), (0, 36, 40, 40)],
    [(40, 40, 0, 42), (40, 72, 42, 42), (72, 116, 43, 119), (72, 72, 120, 122)],
    [(0, 0, 40, 46), (0, 48, 46, 46), (6, 48, 47, 119), (48, 48, 120, 122)],
    [(40, 40, -36, 0), (40, 72, -36, -36), (72, 116, -119, -37), (72, 72, -122, -120)],
    [(0, 48, -40, -40), (12, 48, -119, -41), (48, 48, -122, -120)]]

/-- First points of the central paths, in the plane. -/
def startPt : Fin 11 → ℤ × ℤ :=
  ![(0, -40), (-40, 0), (-40, 0), (0, -40), (-40, 0), (0, 40), (40, 0), (40, 0), (0, 40),
    (40, 0), (0, -40)]

/-- Last points of the central paths, in the plane. -/
def endPt : Fin 11 → ℤ × ℤ :=
  ![(0, 40), (0, -40), (-72, -122), (-48, -122), (-72, 122), (-48, 122), (0, 40), (72, 122),
    (48, 122), (72, -122), (48, -122)]

/-- The quadrant of box `j`, cut off far away. -/
def boxRect : Fin 4 → Rct :=
  ![(-1000, -2, 122, 1000), (2, 1000, -1000, -122), (-1000, -2, -1000, -122),
    (2, 1000, 122, 1000)]

/-- The two halves of the corridor, cut off far away. -/
def corridorRects : List Rct := [(-1000, -40, 0, 0), (40, 1000, 0, 0)]

/-- The common points of two rectangles belong to both lists. -/
abbrev Meets (r s : Rct) (A B : List (ℤ × ℤ)) : Prop :=
  max r.1 s.1 ≤ min r.2.1 s.2.1 → max r.2.2.1 s.2.2.1 ≤ min r.2.2.2 s.2.2.2 →
    max r.1 s.1 = min r.2.1 s.2.1 ∧ max r.2.2.1 s.2.2.1 = min r.2.2.2 s.2.2.2 ∧
      (max r.1 s.1, max r.2.2.1 s.2.2.1) ∈ A ∧ (max r.1 s.1, max r.2.2.1 s.2.2.1) ∈ B

abbrev Small (r : Rct) : Prop :=
  -1000 ≤ r.1 ∧ r.2.1 ≤ 1000 ∧ -1000 ≤ r.2.2.1 ∧ r.2.2.2 ≤ 1000

abbrev inR (d : ℕ) (r : Rct) : Set (Vertex d) := rect d r.1 r.2.1 r.2.2.1 r.2.2.2

lemma regions_meet : ∀ k l : Fin 11, k ≠ l → ∀ r ∈ regionRects k, ∀ s ∈ regionRects l,
    Meets r s [startPt k, endPt k] [startPt l, endPt l] := by
  decide +kernel

lemma regions_box : ∀ (k : Fin 11) (j : Fin 4), ∀ r ∈ regionRects k,
    Meets r (boxRect j) [endPt k] [endPt k] := by
  decide +kernel

lemma regions_corridor : ∀ k : Fin 11, ∀ r ∈ regionRects k, ∀ s ∈ corridorRects,
    Meets r s [(-40, 0), (40, 0)] [(-40, 0), (40, 0)] := by
  decide +kernel

lemma square_corridor : ∀ s ∈ corridorRects,
    Meets (-40, 40, -40, 40) s [(-40, 0), (40, 0)] [(-40, 0), (40, 0)] := by
  decide +kernel

lemma regions_small : ∀ k : Fin 11, ∀ r ∈ regionRects k, Small r := by
  decide +kernel

lemma of_meets {r s : Rct} {A B : List (ℤ × ℤ)} (h : Meets r s A B) {v : Vertex d}
    (h1 : v ∈ inR d r) (h2 : v ∈ inR d s) :
    (coord v 0, coord v 1) ∈ A ∧ (coord v 0, coord v 1) ∈ B := by
  obtain ⟨a1, a2, a3, a4, -⟩ := h1
  obtain ⟨b1, b2, b3, b4, -⟩ := h2
  obtain ⟨e1, e2, m1, m2⟩ := h (by omega) (by omega)
  have x0 : coord v 0 = max r.1 s.1 := by omega
  have x1 : coord v 1 = max r.2.2.1 s.2.2.1 := by omega
  rw [x0, x1]
  exact ⟨m1, m2⟩

lemma eq_pt_of_plane (hd : 2 ≤ d) {v : Vertex d} (h : ∀ i : Fin d, 2 ≤ i.val → v i = 0) :
    v = pt d (coord v 0) (coord v 1) 0 0 := by
  funext i
  simp only [pt]
  split_ifs with h0 h1 h2
  · unfold coord
    rw [dif_pos (show 0 < d by omega)]
    exact congrArg v (Fin.ext h0)
  · unfold coord
    rw [dif_pos (show 1 < d by omega)]
    exact congrArg v (Fin.ext h1)
  · exact h i (by omega)
  · exact h i (by omega)

lemma eq_of_plane (hd : 2 ≤ d) {v : Vertex d} {r : Rct} (h : v ∈ inR d r) {p : ℤ × ℤ}
    (e : (coord v 0, coord v 1) = p) : v = pt d p.1 p.2 0 0 := by
  rw [← e]
  exact eq_pt_of_plane hd h.2.2.2.2

lemma rot_inR (hd : 2 ≤ d) {u : Vertex d} {a b c e : ℤ} (h : u ∈ rect d a b c e) :
    rot u ∈ rect d (-b) (-a) (-e) (-c) := by
  have h0 : coord (rot u) 0 = -coord u 0 := by
    unfold coord
    rw [dif_pos (show 0 < d by omega), dif_pos (show 0 < d by omega)]
    simp [rot]
  have h1 : coord (rot u) 1 = -coord u 1 := by
    unfold coord
    rw [dif_pos (show 1 < d by omega), dif_pos (show 1 < d by omega)]
    simp [rot]
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  refine ⟨by omega, by omega, by omega, by omega, fun i hi => ?_⟩
  simp only [rot, if_neg (show ¬ i.val < 2 by omega)]
  exact a5 i hi

lemma rot_inR' (hd : 2 ≤ d) {u : Vertex d} {r r' : Rct} (h : u ∈ inR d r)
    (e : r' = (-r.2.1, -r.1, -r.2.2.2, -r.2.2.1)) : rot u ∈ inR d r' := by
  subst e
  exact rot_inR hd h

lemma mem_region (hd : 2 ≤ d) (k : Fin 11) {v : Vertex d} (hm : v ∈ ctrRegion d k) :
    ∃ r ∈ regionRects k, v ∈ inR d r := by
  have three : ∀ (a b c : Rct), v ∈ inR d a ∪ inR d b ∪ inR d c → ∃ r ∈ [a, b, c], v ∈ inR d r := by
    rintro a b c ((h | h) | h)
    exacts [⟨a, by simp, h⟩, ⟨b, by simp, h⟩, ⟨c, by simp, h⟩]
  have four : ∀ (a b c e : Rct), v ∈ inR d a ∪ inR d b ∪ inR d c ∪ inR d e →
      ∃ r ∈ [a, b, c, e], v ∈ inR d r := by
    rintro a b c e (((h | h) | h) | h)
    exacts [⟨a, by simp, h⟩, ⟨b, by simp, h⟩, ⟨c, by simp, h⟩, ⟨e, by simp, h⟩]
  have rthree : ∀ (a b c a' b' c' : Rct),
      (∀ u : Vertex d, u ∈ inR d a → rot u ∈ inR d a') →
      (∀ u : Vertex d, u ∈ inR d b → rot u ∈ inR d b') →
      (∀ u : Vertex d, u ∈ inR d c → rot u ∈ inR d c') →
      v ∈ rot '' (inR d a ∪ inR d b ∪ inR d c) → ∃ r ∈ [a', b', c'], v ∈ inR d r := by
    rintro a b c a' b' c' ha hb hc ⟨u, (h | h) | h, rfl⟩
    exacts [⟨a', by simp, ha u h⟩, ⟨b', by simp, hb u h⟩, ⟨c', by simp, hc u h⟩]
  have rfour : ∀ (a b c e a' b' c' e' : Rct),
      (∀ u : Vertex d, u ∈ inR d a → rot u ∈ inR d a') →
      (∀ u : Vertex d, u ∈ inR d b → rot u ∈ inR d b') →
      (∀ u : Vertex d, u ∈ inR d c → rot u ∈ inR d c') →
      (∀ u : Vertex d, u ∈ inR d e → rot u ∈ inR d e') →
      v ∈ rot '' (inR d a ∪ inR d b ∪ inR d c ∪ inR d e) →
        ∃ r ∈ [a', b', c', e'], v ∈ inR d r := by
    rintro a b c e a' b' c' e' ha hb hc he ⟨u, ((h | h) | h) | h, rfl⟩
    exacts [⟨a', by simp, ha u h⟩, ⟨b', by simp, hb u h⟩, ⟨c', by simp, hc u h⟩,
      ⟨e', by simp, he u h⟩]
  fin_cases k
  · exact three (0, 0, -40, 40) (1, 10, -39, 0) (-10, -1, 0, 39) hm
  · exact four (-40, -36, 0, 0) (-36, -36, -40, 0) (-35, -12, -39, 0) (-36, 0, -40, -40) hm
  · exact four (-40, -40, -42, 0) (-72, -40, -42, -42) (-116, -72, -119, -43)
      (-72, -72, -122, -120) hm
  · exact four (0, 0, -46, -40) (-48, 0, -46, -46) (-48, -6, -119, -47) (-48, -48, -122, -120) hm
  · exact four (-40, -40, 0, 36) (-72, -40, 36, 36) (-116, -72, 37, 119) (-72, -72, 120, 122) hm
  · exact three (-48, 0, 40, 40) (-48, -12, 41, 119) (-48, -48, 120, 122) hm
  · exact rfour (-40, -36, 0, 0) (-36, -36, -40, 0) (-35, -12, -39, 0) (-36, 0, -40, -40)
      (36, 40, 0, 0) (36, 36, 0, 40) (12, 35, 0, 39) (0, 36, 40, 40)
      (fun _ h => rot_inR' hd h (by decide)) (fun _ h => rot_inR' hd h (by decide))
      (fun _ h => rot_inR' hd h (by decide))
      (fun _ h => rot_inR' hd h (by decide)) hm
  · exact rfour (-40, -40, -42, 0) (-72, -40, -42, -42) (-116, -72, -119, -43)
      (-72, -72, -122, -120) (40, 40, 0, 42) (40, 72, 42, 42) (72, 116, 43, 119)
      (72, 72, 120, 122)
      (fun _ h => rot_inR' hd h (by decide)) (fun _ h => rot_inR' hd h (by decide))
      (fun _ h => rot_inR' hd h (by decide))
      (fun _ h => rot_inR' hd h (by decide)) hm
  · exact rfour (0, 0, -46, -40) (-48, 0, -46, -46) (-48, -6, -119, -47) (-48, -48, -122, -120)
      (0, 0, 40, 46) (0, 48, 46, 46) (6, 48, 47, 119) (48, 48, 120, 122)
      (fun _ h => rot_inR' hd h (by decide)) (fun _ h => rot_inR' hd h (by decide))
      (fun _ h => rot_inR' hd h (by decide))
      (fun _ h => rot_inR' hd h (by decide)) hm
  · exact rfour (-40, -40, 0, 36) (-72, -40, 36, 36) (-116, -72, 37, 119) (-72, -72, 120, 122)
      (40, 40, -36, 0) (40, 72, -36, -36) (72, 116, -119, -37) (72, 72, -122, -120)
      (fun _ h => rot_inR' hd h (by decide)) (fun _ h => rot_inR' hd h (by decide))
      (fun _ h => rot_inR' hd h (by decide))
      (fun _ h => rot_inR' hd h (by decide)) hm
  · exact rthree (-48, 0, 40, 40) (-48, -12, 41, 119) (-48, -48, 120, 122)
      (0, 48, -40, -40) (12, 48, -119, -41) (48, 48, -122, -120)
      (fun _ h => rot_inR' hd h (by decide)) (fun _ h => rot_inR' hd h (by decide))
      (fun _ h => rot_inR' hd h (by decide)) hm

lemma small_coords (hd : 2 ≤ d) {v : Vertex d} {r : Rct} (hr : Small r) (h : v ∈ inR d r)
    (i : Fin d) : |v i| ≤ 1000 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  obtain ⟨b1, b2, b3, b4⟩ := hr
  have e := congrFun (eq_pt_of_plane (v := v) hd a5) i
  rw [abs_le, e]
  simp only [pt]
  split_ifs <;> omega

lemma plane_inner (hd : 2 ≤ d) {K : ℕ} (hK : 2000 ≤ K) {v : Vertex d} {r : Rct} (hr : Small r)
    (h : v ∈ inR d r) : v ∈ innerCube (d := d) 0 K := by
  intro i
  have := small_coords hd hr h i
  simp only [Pi.zero_apply, sub_zero]
  omega

lemma plane_outer (hd : 2 ≤ d) {K : ℕ} (hK : 2000 ≤ K) {v : Vertex d} {r : Rct} (hr : Small r)
    (h : v ∈ inR d r) (ho : v ∈ collar d K ∪ corridor d K)
    (hm : ∀ s ∈ corridorRects, Meets r s [(-40, 0), (40, 0)] [(-40, 0), (40, 0)]) :
    v ∈ ({pt d (-40) 0 0 0, pt d 40 0 0 0} : Set (Vertex d)) := by
  rcases ho with ho | ho
  · refine absurd (fun i => ?_) ho.2
    have := small_coords hd hr h i
    simp only [Pi.zero_apply, sub_zero]
    omega
  obtain ⟨-, h40, hz⟩ := ho
  have x1 : coord v 1 = 0 := by
    unfold coord
    rw [dif_pos (show 1 < d by omega)]
    exact hz _ le_rfl
  have x0 : |coord v 0| ≤ 1000 := by
    unfold coord
    rw [dif_pos (show 0 < d by omega)]
    exact small_coords hd hr h _
  rw [abs_le] at x0
  have hs : ∃ s ∈ corridorRects, v ∈ inR d s := by
    rcases le_abs'.1 h40 with h' | h'
    · exact ⟨(-1000, -40, 0, 0), by simp [corridorRects], by dsimp only; omega,
        by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, h.2.2.2.2⟩
    · exact ⟨(40, 1000, 0, 0), by simp [corridorRects], by dsimp only; omega,
        by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, h.2.2.2.2⟩
  obtain ⟨s, hs, hvs⟩ := hs
  have := (of_meets (hm s hs) h hvs).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with e | e
  · exact Or.inl (eq_of_plane hd h e)
  · exact Or.inr (eq_of_plane hd h e)

lemma ctrStart_eq (k : Fin 11) : ctrStart d k = pt d (startPt k).1 (startPt k).2 0 0 := by
  fin_cases k <;> rfl

lemma ctrEnd_eq (k : Fin 11) : ctrEnd d k = pt d (endPt k).1 (endPt k).2 0 0 := by
  fin_cases k <;> rfl

lemma box_signs (K : ℕ) (j : Fin 4) {v : Vertex d} (h : v ∈ boxInner d K j) :
    (j = 0 ∧ coord v 0 ≤ -2 ∧ 122 ≤ coord v 1) ∨ (j = 1 ∧ 2 ≤ coord v 0 ∧ coord v 1 ≤ -122) ∨
      (j = 2 ∧ coord v 0 ≤ -2 ∧ coord v 1 ≤ -122) ∨
        (j = 3 ∧ 2 ≤ coord v 0 ∧ 122 ≤ coord v 1) := by
  obtain ⟨h1, -, h3, -, -⟩ := h
  fin_cases j <;> simp [sx, sy] at h1 h3 ⊢ <;> omega

theorem disjointPart (d : ℕ) : DisjointPart d := by
  intro hd
  refine ⟨2000, fun K hK => ?_⟩
  have hbox : ∀ j : Fin 4, ∀ v ∈ boxInner d K j, ∀ i : Fin d, |v i| ≤ (K : ℤ) - 12 := by
    intro j v hv i
    obtain ⟨h1, h2, h3, h4, h5⟩ := hv
    rw [abs_le]
    by_cases hi0 : i.val = 0
    · have e : coord v 0 = v i := by
        unfold coord
        rw [dif_pos (show 0 < d by omega)]
        exact congrArg v (Fin.ext hi0.symm)
      have : sx j = 1 ∨ sx j = -1 := by
        fin_cases j <;> simp [sx]
      rcases this with s | s <;> rw [s] at h1 h2 <;> omega
    by_cases hi1 : i.val = 1
    · have e : coord v 1 = v i := by
        unfold coord
        rw [dif_pos (show 1 < d by omega)]
        exact congrArg v (Fin.ext hi1.symm)
      have : sy j = 1 ∨ sy j = -1 := by
        fin_cases j <;> simp [sy]
      rcases this with s | s <;> rw [s] at h3 h4 <;> omega
    have := h5 i (by omega)
    omega
  have hsq : Small (-40, 40, -40, 40) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro k l hkl v ⟨hk, hl⟩
    obtain ⟨r, hr, hvr⟩ := mem_region hd k hk
    obtain ⟨s, hs, hvs⟩ := mem_region hd l hl
    obtain ⟨m1, m2⟩ := of_meets (regions_meet k l hkl r hr s hs) hvr hvs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m1 m2
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, ctrStart_eq,
      ctrEnd_eq]
    exact ⟨m1.imp (eq_of_plane hd hvr) (eq_of_plane hd hvr),
      m2.imp (eq_of_plane hd hvr) (eq_of_plane hd hvr)⟩
  · rintro k j v ⟨hk, hj⟩
    obtain ⟨r, hr, hvr⟩ := mem_region hd k hk
    have hs := regions_small k r hr
    have x0 : |coord v 0| ≤ 1000 := by
      unfold coord
      rw [dif_pos (show 0 < d by omega)]
      exact small_coords hd hs hvr _
    have x1 : |coord v 1| ≤ 1000 := by
      unfold coord
      rw [dif_pos (show 1 < d by omega)]
      exact small_coords hd hs hvr _
    rw [abs_le] at x0 x1
    have hb : v ∈ inR d (boxRect j) := by
      rcases box_signs K j hj with ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩ <;>
      · refine ⟨?_, ?_, ?_, ?_, hvr.2.2.2.2⟩ <;> simp [boxRect] <;> omega
    have m := (of_meets (regions_box k j r hr) hvr hb).1
    rw [List.mem_singleton] at m
    rw [Set.mem_singleton_iff, ctrEnd_eq]
    exact eq_of_plane hd hvr m
  · intro j j' hjj
    refine Set.disjoint_left.2 fun v h h' => hjj ?_
    rcases box_signs K j h with ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩ <;>
      rcases box_signs K j' h' with ⟨rfl, a', b'⟩ | ⟨rfl, a', b'⟩ | ⟨rfl, a', b'⟩ |
        ⟨rfl, a', b'⟩ <;>
      first
        | rfl
        | (exfalso; omega)
  · rintro k v ⟨hk, ho⟩
    obtain ⟨r, hr, hvr⟩ := mem_region hd k hk
    exact plane_outer hd hK (regions_small k r hr) hvr ho (regions_corridor k r hr)
  · rintro v ⟨hv, ho⟩
    exact plane_outer (r := (-40, 40, -40, 40)) hd hK hsq hv ho square_corridor
  · intro j
    refine Set.disjoint_left.2 fun v h ho => ?_
    rcases ho with ho | ho
    · refine ho.2 fun i => ?_
      have := hbox j v h i
      simp only [Pi.zero_apply, sub_zero]
      omega
    · have x1 : coord v 1 = 0 := by
        unfold coord
        rw [dif_pos (show 1 < d by omega)]
        exact ho.2.2 _ le_rfl
      rcases box_signs K j h with ⟨-, -, b⟩ | ⟨-, -, b⟩ | ⟨-, -, b⟩ | ⟨-, -, b⟩ <;> omega
  · intro k v hk
    obtain ⟨r, hr, hvr⟩ := mem_region hd k hk
    exact plane_inner hd hK (regions_small k r hr) hvr
  · intro v hv
    exact plane_inner (r := (-40, 40, -40, 40)) hd hK hsq hv
  · intro j v hv i
    have := hbox j v hv i
    simp only [Pi.zero_apply, sub_zero]
    omega

end BridgePaths
