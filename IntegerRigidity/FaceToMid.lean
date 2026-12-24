/-
`FaceToMid`, a part of the density piece: all face vertices of `Q_K` with an infinite cluster of
the configuration with closed interior reach one middle-face vertex by a short path. The result is
about Problem 1.4.

Route: the vertex is taken on the face `x_1 = K` of the crossing cluster of the cube of radius
`K / 8` about `(K + K / 8) e_1`. A path to infinity from a face vertex reaches sup norm `2 K`; its
next `K / 8` steps lie in a good cube, so it is joined to the crossing cluster of that cube, and
then to the chosen vertex by `AnnulusConnected`. All this stays in `Q_{4K}`, which bounds the
length of a simple path.
-/
import IntegerRigidity.AnnulusConnected

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter

namespace IntegerRigidity.CutD

open LatticeProb.Percolation Rigidity.External Rigidity.Proofs.S6.SingleExit

namespace Annulus

variable {d : ℕ} {ω : Configuration d}

lemma ω_of_outer {K : ℕ} {b : Bond d} (h : outer K ω b = true) : ω b = true := by
  unfold outer at h
  split_ifs at h
  exact h

lemma openGraph_outer_le (K : ℕ) : openGraph (outer K ω) ≤ openGraph ω :=
  fun _ _ ⟨h, ho⟩ => ⟨h, ω_of_outer ho⟩

/-- A bond with no end in the interior of `Q_K` is not changed. -/
lemma outer_apply_of_notMem {K : ℕ} {a b : Vertex d} (h : (nearestNeighborGraph d).Adj a b)
    (ha : a ∉ innerCube (0 : Vertex d) K) (hb : b ∉ innerCube (0 : Vertex d) K) :
    outer K ω (bondOfAdjacent h) = ω (bondOfAdjacent h) := by
  unfold outer
  rw [if_neg]
  rintro ⟨x, y, h', he, -, -, hin⟩
  have he' : s(a, b) = s(x, y) := congrArg Subtype.val he
  rcases Sym2.eq_iff.1 he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hin.elim ha hb
  · exact hin.elim hb ha

lemma openIn_annulus_le (K : ℕ) :
    openIn ω (annulus d K) ≤ openIn (outer K ω) (cube (0 : Vertex d) (4 * K)) := by
  rintro a b ⟨⟨h, ho⟩, ha, hb⟩
  exact ⟨⟨h, by rw [outer_apply_of_notMem h ha.2 hb.2]; exact ho⟩, ha.1, hb.1⟩

lemma abs_getVert_add_sub_le {G : SimpleGraph (Vertex d)} (hG : G ≤ openGraph ω)
    {u v : Vertex d} (p : G.Walk u v) (n j : ℕ) (i : Fin d) :
    |p.getVert (n + j) i - p.getVert n i| ≤ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rcases lt_or_ge (n + j) p.length with hj | hj
    · have h1 := abs_sub_le_one_of_adj (hG (p.adj_getVert_succ hj)) i
      have h2 := abs_sub_le (p.getVert (n + j + 1) i) (p.getVert (n + j) i) (p.getVert n i)
      rw [← Nat.add_assoc]
      push_cast
      linarith
    · rw [p.getVert_of_length_le (by omega : p.length ≤ n + (j + 1))]
      rw [p.getVert_of_length_le hj] at ih
      push_cast
      linarith

/-- A walk of `openIn ω B` which starts in `B` stays in `B`. -/
lemma mem_of_mem_support {B : Set (Vertex d)} {u v : Vertex d} (q : (openIn ω B).Walk u v)
    (hu : u ∈ B) : ∀ a ∈ q.support, a ∈ B := by
  induction q with
  | nil =>
    intro a ha
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at ha
    exact ha ▸ hu
  | cons hadj _ ih =>
    intro a ha
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact hu
    · exact ih hadj.2.2 a ha

/-- A simple path inside `Q_R` has at most `(2R + 1) ^ d` vertices. -/
lemma length_le_of_isPath {R : ℕ} {u v : Vertex d}
    (q : (openIn ω (cube (0 : Vertex d) R)).Walk u v) (hq : q.IsPath)
    (hu : u ∈ cube (0 : Vertex d) R) : q.length ≤ (2 * R + 1) ^ d := by
  classical
  set B : Finset (Vertex d) := Fintype.piFinset fun _ => Finset.Icc (-(R : ℤ)) R with hB
  have hsub : q.support.toFinset ⊆ B := by
    intro a ha
    rw [List.mem_toFinset] at ha
    have h := mem_of_mem_support q hu a ha
    rw [hB, Fintype.mem_piFinset]
    intro i
    have hi := h i
    simp only [Pi.zero_apply, sub_zero] at hi
    exact Finset.mem_Icc.2 (abs_le.1 hi)
  have hcard : B.card = (2 * R + 1) ^ d := by
    rw [hB, Fintype.card_piFinset_const, Int.card_Icc]
    congr 1
    omega
  have h := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hq.support_nodup, q.length_support, hcard] at h
  omega

end Annulus

open Annulus in
theorem faceToMid_holds : FaceToMid := by
  intro h7 d hd
  filter_upwards [h7 d hd, eventually_ge_atTop 144] with K h7K hK ω hω
  haveI : NeZero d := ⟨by omega⟩
  set i₀ : Fin d := ⟨0, by omega⟩ with hi₀
  set z₀ : Vertex d := Pi.single i₀ ((K : ℤ) + (K / 8 : ℕ)) with hz₀def
  have hz₀ : InShell K z₀ := by
    refine ⟨fun k => ?_, ⟨i₀, ?_⟩⟩
    · by_cases hk : k = i₀
      · rw [hk, hz₀def, Pi.single_eq_same, abs_of_nonneg (by omega)]
        omega
      · rw [hz₀def, Pi.single_eq_of_ne hk, abs_zero]
        omega
    · rw [hz₀def, Pi.single_eq_same]
      exact le_abs_self _
  have hg₀ := good_of_wellConnected hd hK hω hz₀.abs_le_four (M := K / 8) (by omega) le_rfl
  obtain ⟨⟨c, hc, hc0⟩, -⟩ := (goodCluster_spec hg₀).2.1 i₀
  have hcK : c i₀ = (K : ℤ) := by
    rw [hc0, hz₀def, Pi.single_eq_same]
    ring
  refine ⟨c, ⟨by omega, i₀, ?_, fun k hk => ?_⟩, fun x hx hinf => ?_⟩
  · rw [hcK]
    exact abs_of_nonneg (by positivity)
  · have h := goodCluster_subset hg₀ hc k
    rw [hz₀def, Pi.single_eq_of_ne hk, sub_zero] at h
    omega
  have hxK : ∀ k, |x k| ≤ (K : ℤ) := by
    obtain ⟨i, hi, hlt⟩ := hx
    intro k
    by_cases hk : k = i
    · rw [hk, hi]
    · exact (hlt k hk).le
  set G := openGraph (outer K ω) with hG
  have hGle : G ≤ openGraph ω := openGraph_outer_le K
  -- a vertex of the cluster of `x` outside `Q_{4K}`
  obtain ⟨v, hv, hvB⟩ := hinf.exists_notMem_finset
    (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(4 * K : ℤ)) (4 * K))
  have hfar : ∃ k, 4 * (K : ℤ) < |v k| := by
    by_contra h
    push Not at h
    exact hvB (Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 (abs_le.1 (h k)))
  obtain ⟨k, hk⟩ := hfar
  have hreach : G.Reachable x v :=
    (SimpleGraph.ConnectedComponent.exact
      ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 hv)).symm
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  -- the first vertex of the path with sup norm at least `2K`
  have hex : ∃ n, n ≤ p.length ∧ ∃ i, 2 * (K : ℤ) ≤ |p.getVert n i| := by
    refine ⟨p.length, le_rfl, k, ?_⟩
    rw [p.getVert_length]
    omega
  classical
  set n := Nat.find hex with hn
  obtain ⟨hnp, i₁, hi₁⟩ := Nat.find_spec hex
  rw [← hn] at hnp hi₁
  have hbefore : ∀ m, m < n → ∀ i, |p.getVert m i| < 2 * (K : ℤ) := by
    intro m hm i
    by_contra h
    exact Nat.find_min hex hm ⟨by omega, i, by omega⟩
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, p.getVert_zero] at hi₁
      have := hxK i₁
      omega
    · exact h
  have hupto : ∀ m, m ≤ n → ∀ i, |p.getVert m i| ≤ 2 * (K : ℤ) := by
    intro m hm i
    rcases lt_or_eq_of_le hm with h | h
    · exact (hbefore m h i).le
    · have h1 := hbefore (n - 1) (by omega) i
      have h2 := abs_getVert_add_sub_le hGle p (n - 1) 1 i
      rw [show n - 1 + 1 = m by omega] at h2
      have h3 := abs_sub_abs_le_abs_sub (p.getVert m i) (p.getVert (n - 1) i)
      push_cast at h2
      omega
  set w := p.getVert n with hw
  have hwS : InShell K w := by
    refine ⟨fun i => ?_, ⟨i₁, ?_⟩⟩
    · have := hupto n le_rfl i
      rw [← hw] at this
      omega
    · omega
  have hlen : n + K / 8 ≤ p.length := by
    have h1 := abs_getVert_add_sub_le hGle p n (p.length - n) k
    rw [show n + (p.length - n) = p.length by omega, p.getVert_length, ← hw] at h1
    have h2 := hupto n le_rfl k
    rw [← hw] at h2
    have h3 := abs_sub_abs_le_abs_sub (v k) (w k)
    omega
  have hgw := good_of_wellConnected hd hK hω hwS.abs_le_four (M := K / 8) (by omega) le_rfl
  have hmem : ∀ j, j ≤ K / 8 → p.getVert (n + j) ∈ cubeAt w (K / 8) := by
    intro j hj i
    have h := abs_getVert_add_sub_le hGle p n j i
    rw [← hw] at h
    exact h.trans (by exact_mod_cast hj)
  set γ : Fin (K / 8 + 1) → Vertex d := fun j => p.getVert (n + j) with hγ
  have hinj : Function.Injective γ := by
    intro a b hab
    have ha := a.2
    have hb := b.2
    have := hp.getVert_injOn (by simp only [Set.mem_setOf_eq]; omega)
      (by simp only [Set.mem_setOf_eq]; omega) hab
    exact Fin.ext (by omega)
  have hadj : ∀ j : Fin (K / 8), (openIn ω (cubeAt w (K / 8))).Adj (γ j.castSucc) (γ j.succ) := by
    intro j
    have hj := j.2
    refine ⟨?_, hmem _ (by simp only [Fin.val_castSucc]; omega),
      hmem _ (by simp only [Fin.val_succ]; omega)⟩
    exact hGle (p.adj_getVert_succ (by omega : n + (j : ℕ) < p.length))
  have hM : ((K / 8 : ℕ) : ℝ) / 100 ≤ ((K / 8 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((K / 8 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨y, hy, hwy⟩ := (goodCluster_spec hgw).2.2 (K / 8) γ hinj hadj hM
  have hγ0 : γ 0 = w := by simp [hγ, hw]
  rw [hγ0] at hwy
  have hwn := supNorm_of_inShell hwS
  have hz₀n := supNorm_of_inShell hz₀
  have hyc := h7K ω hω w z₀ hwn.1 hwn.2 hz₀n.1 hz₀n.2 y hy c hc
  -- join `x`, `w` and `c` inside `Q_{4K}`
  set H := openIn (outer K ω) (cube (0 : Vertex d) (4 * K)) with hH
  have hcube : ∀ m, m ≤ n → p.getVert m ∈ cube (0 : Vertex d) (4 * K) := by
    intro m hm i
    have := hupto m hm i
    simp only [Pi.zero_apply, sub_zero]
    push_cast
    omega
  have hxw : ∀ m, m ≤ n → H.Reachable x (p.getVert m) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [p.getVert_zero]
    | succ m ih =>
      intro hm
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      exact ⟨p.adj_getVert_succ (by omega), hcube m (by omega), hcube (m + 1) hm⟩
  have hwy' : H.Reachable w y :=
    hwy.mono ((openIn_mono (subset_annulus hwS)).trans (openIn_annulus_le K))
  have hxc : H.Reachable x c :=
    ((hxw n le_rfl).trans hwy').trans (hyc.mono (openIn_annulus_le K))
  obtain ⟨q, hq⟩ := hxc.exists_isPath
  have hHG : H ≤ G := fun _ _ h => h.1
  have hx4 : x ∈ cube (0 : Vertex d) (4 * K) := by
    have := hcube 0 (by omega)
    rwa [p.getVert_zero] at this
  refine ⟨q.mapLe hHG, ?_⟩
  have h := length_le_of_isPath q hq hx4
  rw [show 2 * (4 * K) + 1 = 8 * K + 1 by ring] at h
  exact (le_of_eq (SimpleGraph.Walk.length_map (SimpleGraph.Hom.ofLE hHG) q)).trans h

end IntegerRigidity.CutD
