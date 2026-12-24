import IntegerRigidity.CutT

/-!
The good set of the transfer piece. The path is open and its inner vertices have no other open
edge, so the increments of a harmonic function are constant along it. The three positions of the
two ends of the path with respect to the small cube are treated here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace IntegerRigidity.CutT

open LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d} {K : ℕ} {P : List (Vertex d)} {A C z : Vertex d}

/-! ### The path by its indices -/

private lemma getD_lt {i : ℕ} (hi : i < P.length) : P.getD i 0 = P[i] :=
  List.getD_eq_getElem P 0 hi

private lemma len_ge (hP : IsBridgePath K P A C) : 481 ≤ P.length := hP.2.2.2.2.2.2.1

private lemma p_zero (hP : IsBridgePath K P A C) : P.getD 0 0 = A := by
  have h := hP.1
  have := len_ge hP
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
  rw [getD_lt (by omega)]
  exact Option.some.inj h

private lemma p_last (hP : IsBridgePath K P A C) : P.getD (P.length - 1) 0 = C := by
  have h := hP.2.1
  have := len_ge hP
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
  rw [getD_lt (by omega)]
  exact Option.some.inj h

private lemma p_cube (hP : IsBridgePath K P A C) {i : ℕ} (hi : i < P.length) :
    P.getD i 0 ∈ cube (0 : Vertex d) K := by
  rw [getD_lt hi]
  exact hP.2.2.2.2.1 _ (List.getElem_mem hi)

private lemma p_mid {i : ℕ} (h0 : 0 < i) (hi : i + 1 < P.length) :
    P.getD i 0 ∈ P.tail.dropLast := by
  rw [getD_lt (by omega), List.mem_iff_getElem]
  refine ⟨i - 1, by simp only [List.length_dropLast, List.length_tail]; omega, ?_⟩
  rw [List.getElem_dropLast, List.getElem_tail]
  congr 1
  omega

private lemma mid_index {x : Vertex d} (hx : x ∈ P.tail.dropLast) :
    ∃ i, 0 < i ∧ i + 1 < P.length ∧ P.getD i 0 = x := by
  obtain ⟨j, hj, h⟩ := List.mem_iff_getElem.1 hx
  simp only [List.length_dropLast, List.length_tail] at hj
  rw [List.getElem_dropLast, List.getElem_tail] at h
  exact ⟨j + 1, by omega, by omega, by rw [getD_lt (by omega)]; exact h⟩

private lemma p_inner (hP : IsBridgePath K P A C) {i : ℕ} (h0 : 0 < i) (hi : i + 1 < P.length) :
    P.getD i 0 ∈ innerCube (0 : Vertex d) K :=
  hP.2.2.2.2.2.1 _ (p_mid h0 hi)

private lemma p_adj (hP : IsBridgePath K P A C) {i : ℕ} (hi : i + 1 < P.length) :
    (nearestNeighborGraph d).Adj (P.getD i 0) (P.getD (i + 1) 0) := by
  rw [getD_lt hi, getD_lt (by omega)]
  exact List.IsChain.getElem hP.2.2.2.1 i hi

private lemma p_inj (hP : IsBridgePath K P A C) {i j : ℕ} (hi : i < P.length) (hj : j < P.length)
    (h : P.getD i 0 = P.getD j 0) : i = j := by
  rw [getD_lt hi, getD_lt hj] at h
  exact (List.Nodup.getElem_inj_iff hP.2.2.1).1 h

private lemma mem_zip_tail {a b : Vertex d} :
    (a, b) ∈ P.zip P.tail ↔ ∃ i, i + 1 < P.length ∧ P.getD i 0 = a ∧ P.getD (i + 1) 0 = b := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, h⟩
    simp only [List.length_zip, List.length_tail] at hi
    rw [List.getElem_zip, Prod.mk.injEq, List.getElem_tail] at h
    refine ⟨i, by omega, ?_, ?_⟩
    · rw [getD_lt (by omega)]
      exact h.1
    · rw [getD_lt (by omega)]
      exact h.2
  · rintro ⟨i, hi, ha, hb⟩
    refine ⟨i, by simp only [List.length_zip, List.length_tail]; omega, ?_⟩
    rw [getD_lt (by omega)] at ha hb
    rw [List.getElem_zip, List.getElem_tail, ha, hb]

private lemma pathEdge_iff {a b : Vertex d} :
    PathEdge P a b ↔ ∃ i, i + 1 < P.length ∧
      ((P.getD i 0 = a ∧ P.getD (i + 1) 0 = b) ∨ (P.getD i 0 = b ∧ P.getD (i + 1) 0 = a)) := by
  unfold PathEdge
  rw [mem_zip_tail, mem_zip_tail]
  constructor
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    exacts [⟨i, hi, Or.inl h⟩, ⟨i, hi, Or.inr h⟩]
  · rintro ⟨i, hi, h | h⟩
    exacts [Or.inl ⟨i, hi, h⟩, Or.inr ⟨i, hi, h⟩]

/-- An end of the path which is on a path edge: the other end of the edge is the next vertex. -/
private lemma pathEdge_end (hP : IsBridgePath K P A C) {a b : Vertex d} (h : PathEdge P a b)
    (ha : a ∉ P.tail.dropLast) :
    (a = A ∧ b = P.getD 1 0) ∨ (a = C ∧ b = P.getD (P.length - 1 - 1) 0) := by
  have hlen := len_ge hP
  obtain ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := pathEdge_iff.1 h
  · have hi0 : i = 0 := by
      by_contra h0
      exact ha (h1 ▸ p_mid (Nat.pos_of_ne_zero h0) hi)
    subst hi0
    exact Or.inl ⟨by rw [← h1, p_zero hP], h2.symm⟩
  · have hi1 : i + 1 = P.length - 1 := by
      by_contra h0
      exact ha (h2 ▸ p_mid (Nat.succ_pos i) (by omega))
    refine Or.inr ⟨by rw [← h2, hi1, p_last hP], ?_⟩
    rw [← h1]
    congr 1
    omega

/-! ### Shifting by the centre -/

private lemma nn_add (z a b : Vertex d) :
    (nearestNeighborGraph d).Adj (z + a) (z + b) ↔ (nearestNeighborGraph d).Adj a b := by
  rw [add_comm z a, add_comm z b]
  exact nearestNeighborGraph_adj_add_iff a b z

private lemma cube_add (z a : Vertex d) : z + a ∈ cube z K ↔ a ∈ cube (0 : Vertex d) K := by
  simp [cube]

private lemma inner_add (z a : Vertex d) :
    z + a ∈ innerCube z K ↔ a ∈ innerCube (0 : Vertex d) K := by
  simp [innerCube]

private lemma nbr_cube₂ {x y : Vertex d} (h : (nearestNeighborGraph d).Adj x y)
    (hx : x ∈ innerCube z K) : y ∈ cube z K := by
  intro i
  have h1 : |y i - x i| ≤ 1 := by
    obtain ⟨j, hj | hj⟩ := LatticeProb.Graph.Zd.adj_iff.mp h
    all_goals
      rw [hj]
      simp only [LatticeProb.unit, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
      split_ifs <;> norm_num
  have h1 := abs_le.1 h1
  have h2 : |x i - z i| < (K : ℤ) := hx i
  rw [abs_lt] at h2
  rw [abs_le]
  omega

private lemma path_open (hP : IsBridgePath K P A C) (hE : InE1 K P ω z) {i : ℕ}
    (hi : i + 1 < P.length) :
    (openGraph ω).Adj (z + P.getD i 0) (z + P.getD (i + 1) 0) := by
  have hlen := len_ge hP
  refine (hE _ _ ((nn_add _ _ _).2 (p_adj hP hi)) ((cube_add _ _).2 (p_cube hP (by omega)))
    ((cube_add _ _).2 (p_cube hP hi)) ?_).1 ?_
  · rcases Nat.eq_zero_or_pos i with h | h
    · exact Or.inr ((inner_add _ _).2 (p_inner hP (Nat.succ_pos i) (by omega)))
    · exact Or.inl ((inner_add _ _).2 (p_inner hP h hi))
  · rw [add_sub_cancel_left, add_sub_cancel_left]
    exact pathEdge_iff.2 ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩

/-- An open edge from the interior or into it, which the rule of `E_1` does not allow to be
closed, is an edge of the path. -/
private lemma on_path (hE : InE1 K P ω z) {a b : Vertex d} (h : (openGraph ω).Adj (z + a) b)
    (hc : a ∈ cube (0 : Vertex d) K) (hbc : b ∈ cube z K)
    (hin : a ∈ innerCube (0 : Vertex d) K ∨ b ∈ innerCube z K)
    (hcl : z + a ∉ innerCube z K ∨ b ∉ innerCube z K ∨ a ∈ P.tail.dropLast ∨
      b - z ∈ P.tail.dropLast) : PathEdge P a (b - z) := by
  by_contra hn
  have h' := (hE (z + a) b (openGraph_le ω h) ((cube_add _ _).2 hc) hbc
    (hin.imp_left (inner_add _ _).2)).2
  rw [add_sub_cancel_left] at h'
  exact h' hn hcl h

private lemma mid_nbrs (hP : IsBridgePath K P A C) (hE : InE1 K P ω z) {i : ℕ} (h0 : 0 < i)
    (hi : i + 1 < P.length) :
    (openGraph ω).neighborSet (z + P.getD i 0)
      = {z + P.getD (i - 1) 0, z + P.getD (i + 1) 0} := by
  have hin := p_inner hP h0 hi
  ext y
  simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have hyc : y ∈ cube z K := nbr_cube₂ (openGraph_le ω h) ((inner_add _ _).2 hin)
    have he := on_path hE h (p_cube hP (by omega)) hyc (Or.inl hin)
      (Or.inr (Or.inr (Or.inl (p_mid h0 hi))))
    obtain ⟨j, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := pathEdge_iff.1 he
    · have : j = i := p_inj hP (by omega) (by omega) h1
      subst this
      exact Or.inr (by rw [h2, add_sub_cancel])
    · have : j + 1 = i := p_inj hP hj (by omega) h2
      have hj' : i - 1 = j := by omega
      exact Or.inl (by rw [hj', h1, add_sub_cancel])
  · rintro (rfl | rfl)
    · have h := path_open hP hE (i := i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at h
      exact h.symm
    · exact path_open hP hE hi

/-! ### T1: the current along the path -/

theorem pathCurrent_holds : PathCurrentStatement := by
  intro d ω K P A C z hP hE
  have hlen := len_ge hP
  have hreach : ∀ i, i < P.length →
      (openGraph ω).Reachable (z + P.getD 0 0) (z + P.getD i 0) := by
    intro i
    induction i with
    | zero => exact fun _ => SimpleGraph.Reachable.refl _
    | succ i ih =>
      intro hi
      exact (ih (by omega)).trans (path_open hP hE hi).reachable
  refine ⟨?_, ?_, fun v hv => ?_⟩
  · have h := hreach (P.length - 1) (by omega)
    rwa [p_zero hP, p_last hP] at h
  · have h := path_open hP hE (i := 0) (by omega)
    rwa [p_zero hP] at h
  set f : ℕ → ℝ := fun i => v (z + P.getD i 0) with hf
  have hstep : ∀ i, 0 < i → i + 1 < P.length → f (i + 1) - f i = f i - f (i - 1) := by
    intro i h0 hi
    have h := hv _ (p_mid h0 hi)
    unfold flux at h
    have hne : z + P.getD (i - 1) 0 ≠ z + P.getD (i + 1) 0 := by
      intro he
      have := p_inj hP (by omega) hi (add_left_cancel he)
      omega
    rw [mid_nbrs hP hE h0 hi, finsum_mem_pair hne] at h
    simp only [hf]
    linarith
  have hinc : ∀ i, i + 1 < P.length → f (i + 1) - f i = f 1 - f 0 := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      rw [hstep (i + 1) (Nat.succ_pos i) hi, Nat.add_sub_cancel]
      exact ih (by omega)
  have hsum : ∀ n, n < P.length → f n - f 0 = n * (f 1 - f 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have h1 := hinc n hn
      have h2 := ih (by omega)
      push_cast
      linear_combination h1 + h2
  have h := hsum (P.length - 1) (by omega)
  simp only [hf] at h
  rwa [p_zero hP, p_last hP] at h

/-! ### The reversed path -/

private lemma reverse_path (hP : IsBridgePath K P A C) : IsBridgePath K P.reverse C A := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hP
  refine ⟨by rw [List.head?_reverse]; exact h2, by rw [List.getLast?_reverse]; exact h1,
    List.nodup_reverse.2 h3, ?_, fun v hv => h5 v (List.mem_reverse.1 hv), fun v hv => h6 v ?_,
    by rwa [List.length_reverse], by rwa [List.length_reverse]⟩
  · rw [List.isChain_reverse]
    exact h4.imp fun a b h => h.symm
  · rw [List.tail_reverse, List.dropLast_reverse, List.mem_reverse, List.tail_dropLast] at hv
    exact hv

private lemma reverse_getD {i : ℕ} (hi : i < P.length) :
    P.reverse.getD i 0 = P.getD (P.length - 1 - i) 0 := by
  rw [getD_lt (by rwa [List.length_reverse]), getD_lt (by omega), List.getElem_reverse]

private lemma reverse_mid {x : Vertex d} :
    x ∈ P.reverse.tail.dropLast ↔ x ∈ P.tail.dropLast := by
  rw [List.tail_reverse, List.dropLast_reverse, List.mem_reverse, List.tail_dropLast]

private lemma reverse_pathEdge {a b : Vertex d} : PathEdge P.reverse a b ↔ PathEdge P a b := by
  have key : ∀ (Q : List (Vertex d)) (a b : Vertex d), PathEdge Q a b → PathEdge Q.reverse a b := by
    intro Q a b h
    obtain ⟨i, hi, h⟩ := pathEdge_iff.1 h
    refine pathEdge_iff.2 ⟨Q.length - 2 - i, by rw [List.length_reverse]; omega, ?_⟩
    have e1 : Q.reverse.getD (Q.length - 2 - i) 0 = Q.getD (i + 1) 0 := by
      rw [reverse_getD (by omega)]
      congr 1
      omega
    have e2 : Q.reverse.getD (Q.length - 2 - i + 1) 0 = Q.getD i 0 := by
      rw [reverse_getD (by omega)]
      congr 1
      omega
    rw [e1, e2]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [Or.inr ⟨h2, h1⟩, Or.inl ⟨h2, h1⟩]
  refine ⟨fun h => ?_, key P a b⟩
  have := key P.reverse a b h
  rwa [List.reverse_reverse] at this

private lemma reverse_inE1 (hE : InE1 K P ω z) : InE1 K P.reverse ω z := by
  intro x y h hx hy hin
  have := hE x y h hx hy hin
  simp only [reverse_pathEdge, reverse_mid]
  exact this

/-! ### T2 and T3: ends inside the cube -/

private lemma inner_end (hP : IsBridgePath K P A C) (hE : InE1 K P ω z)
    (hA : A ∈ innerCube (0 : Vertex d) K) (hC : C ∉ innerCube (0 : Vertex d) K)
    (v : Vertex d → ℝ) (hv : ∀ x ∈ innerCube z K, flux (openGraph ω) v x = 0) :
    v (z + P.getD 1 0) = v (z + A) := by
  classical
  have hlen := len_ge hP
  have hnotmid : ∀ a : Vertex d, (a = A ∨ a = C) → a ∉ P.tail.dropLast := by
    intro a ha hm
    obtain ⟨i, h0, hi, h⟩ := mid_index hm
    rcases ha with rfl | rfl
    · have := p_inj hP (show i < P.length by omega) (show 0 < P.length by omega)
        (h.trans (p_zero hP).symm)
      omega
    · have := p_inj hP (show i < P.length by omega) (show P.length - 1 < P.length by omega)
        (h.trans (p_last hP).symm)
      omega
  -- the open edges which are not edges of the path
  set H : SimpleGraph (Vertex d) := SimpleGraph.fromRel fun x y =>
    (openGraph ω).Adj x y ∧ ¬ PathEdge P (x - z) (y - z) with hH
  have hsym : ∀ a b : Vertex d, PathEdge P a b ↔ PathEdge P b a := fun a b => Or.comm
  have hHadj : ∀ x y, H.Adj x y ↔ (openGraph ω).Adj x y ∧ ¬ PathEdge P (x - z) (y - z) := by
    intro x y
    rw [hH, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, h | h⟩
      · exact h
      · exact ⟨h.1.symm, fun hp => h.2 ((hsym _ _).1 hp)⟩
    · exact fun h => ⟨h.1.ne, Or.inl h⟩
  -- an edge of `H` from the part of the interior off the path stays in it
  have hstay : ∀ x y, H.Adj x y → x ∈ innerCube z K → x - z ∉ P.tail.dropLast →
      y ∈ innerCube z K ∧ y - z ∉ P.tail.dropLast := by
    intro x y h hx hxm
    obtain ⟨ho, hn⟩ := (hHadj _ _).1 h
    obtain ⟨a, rfl⟩ : ∃ a, x = z + a := ⟨x - z, (add_sub_cancel z x).symm⟩
    have ha : a ∈ innerCube (0 : Vertex d) K := (inner_add _ _).1 hx
    have hyc : y ∈ cube z K := nbr_cube₂ (openGraph_le ω ho) hx
    rw [add_sub_cancel_left] at hn
    constructor
    · by_contra hy
      exact hn (on_path hE ho (fun i => (ha i).le) hyc (Or.inl ha) (Or.inr (Or.inl hy)))
    · intro hym
      exact hn (on_path hE ho (fun i => (ha i).le) hyc (Or.inl ha) (Or.inr (Or.inr (Or.inr hym))))
  set x₀ : Vertex d := z + A with hx₀
  have hx₀in : x₀ ∈ innerCube z K := (inner_add _ _).2 hA
  have hx₀m : x₀ - z ∉ P.tail.dropLast := by
    rw [hx₀, add_sub_cancel_left]
    exact hnotmid A (Or.inl rfl)
  have hwalk : ∀ (a b : Vertex d) (p : H.Walk a b), a ∈ innerCube z K → a - z ∉ P.tail.dropLast →
      b ∈ innerCube z K ∧ b - z ∉ P.tail.dropLast := by
    intro a b p
    induction p with
    | nil => exact fun h1 h2 => ⟨h1, h2⟩
    | cons h p ih =>
      intro h1 h2
      have := hstay _ _ h h1 h2
      exact ih this.1 this.2
  set S : Set (Vertex d) := {y | H.Reachable x₀ y} with hS
  have hSin : ∀ y ∈ S, y ∈ innerCube z K ∧ y - z ∉ P.tail.dropLast := by
    intro y hy
    obtain ⟨p⟩ := hy
    exact hwalk _ _ p hx₀in hx₀m
  have hfinc : (innerCube z K).Finite := by
    refine (Fintype.piFinset fun i : Fin d =>
      Finset.Icc (z i - (K : ℤ)) (z i + K)).finite_toSet.subset fun y hy => ?_
    refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_)
    have h := abs_lt.1 (hy i)
    omega
  have hSfin : S.Finite := hfinc.subset fun y hy => (hSin y hy).1
  set T : Finset (Vertex d) := hSfin.toFinset with hT
  have hmemT : ∀ y, y ∈ T ↔ H.Reachable x₀ y := fun y => by
    rw [hT, Set.Finite.mem_toFinset, hS, Set.mem_setOf_eq]
  -- the flux of `H`, summed over `S`, is zero
  set g : Vertex d → Vertex d → ℝ := fun x y => if H.Adj x y then v x - v y else 0 with hg
  have hzero : ∑ x ∈ T, ∑ y ∈ T, g x y = 0 := by
    have h : ∑ x ∈ T, ∑ y ∈ T, g x y = -∑ x ∈ T, ∑ y ∈ T, g x y := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [hg, H.adj_comm y x]
      split_ifs <;> ring
    linarith
  have hHflux : ∀ x ∈ T, ∑ y ∈ T, g x y = ∑ᶠ y ∈ H.neighborSet x, (v x - v y) := by
    intro x hx
    have hsub : H.neighborSet x = ↑(T.filter fun y => H.Adj x y) := by
      ext y
      rw [Finset.coe_filter, Set.mem_setOf_eq, SimpleGraph.mem_neighborSet, hmemT]
      exact ⟨fun h => ⟨((hmemT x).1 hx).trans h.reachable, h⟩, And.right⟩
    rw [hsub, finsum_mem_coe_finset, Finset.sum_filter]
  have hnb : ∀ x : Vertex d, ((openGraph ω).neighborSet x).Finite := fun x =>
    ((nearestNeighborGraph d).neighborSet x).toFinite.subset fun _ h => openGraph_le ω h
  have hsub : ∀ x, H.neighborSet x ⊆ (openGraph ω).neighborSet x :=
    fun x y h => ((hHadj _ _).1 h).1
  -- at vertices of `S` other than `x₀` all open edges are in `H`
  have hrest : ∀ x ∈ T, x ≠ x₀ → ∑ y ∈ T, g x y = 0 := by
    intro x hx hne
    have hxS := hSin x ((hSfin.mem_toFinset).1 hx)
    rw [hHflux x hx]
    have heq : H.neighborSet x = (openGraph ω).neighborSet x := by
      refine Set.Subset.antisymm (hsub x) fun y hy => ?_
      refine (hHadj _ _).2 ⟨hy, fun hp => ?_⟩
      rcases pathEdge_end hP hp hxS.2 with ⟨h, -⟩ | ⟨h, -⟩
      · exact hne (by rw [hx₀, ← h, add_sub_cancel])
      · have : x = z + C := by rw [← h, add_sub_cancel]
        exact hC ((inner_add _ _).1 (this ▸ hxS.1))
    rw [heq]
    exact hv x hxS.1
  have hx₀T : x₀ ∈ T := (hmemT _).2 (SimpleGraph.Reachable.refl _)
  have hH0 : ∑ᶠ y ∈ H.neighborSet x₀, (v x₀ - v y) = 0 := by
    rw [← hHflux x₀ hx₀T, ← Finset.sum_eq_single_of_mem x₀ hx₀T hrest]
    exact hzero
  -- at `x₀` one edge of the path is added
  have hopen1 : (openGraph ω).Adj x₀ (z + P.getD 1 0) := by
    have h := path_open hP hE (i := 0) (by omega)
    rwa [p_zero hP] at h
  have hdiff : (openGraph ω).neighborSet x₀ \ H.neighborSet x₀ = {z + P.getD 1 0} := by
    ext y
    rw [Set.mem_sdiff, Set.mem_singleton_iff, SimpleGraph.mem_neighborSet,
      SimpleGraph.mem_neighborSet, hHadj, not_and, not_not]
    constructor
    · rintro ⟨h1, h2⟩
      have hp := h2 h1
      rcases pathEdge_end hP hp hx₀m with ⟨-, h⟩ | ⟨h, -⟩
      · rw [← h, add_sub_cancel]
      · have : x₀ = z + C := by rw [← h, add_sub_cancel]
        exact absurd ((inner_add _ _).1 (this ▸ hx₀in)) hC
    · rintro rfl
      refine ⟨hopen1, fun _ => ?_⟩
      rw [hx₀, add_sub_cancel_left, add_sub_cancel_left]
      exact pathEdge_iff.2 ⟨0, by omega, Or.inl ⟨p_zero hP, rfl⟩⟩
  have h := finsum_mem_add_sdiff (f := fun y => v x₀ - v y) (hsub x₀) (hnb x₀)
  rw [hdiff, finsum_mem_singleton, hH0, zero_add] at h
  have h0 := hv x₀ hx₀in
  unfold flux at h0
  rw [h0] at h
  linarith

theorem innerEnd_holds : InnerEnd := by
  intro h1 d ω K P A C z hP hE hends v hv
  rcases hends with ⟨hA, hC⟩ | ⟨hA, hC⟩
  · exact inner_end hP hE hA hC v hv
  have hlen := len_ge hP
  have hP' := reverse_path hP
  have hE' := reverse_inE1 hE
  have h0 := inner_end hP' hE' hC hA v hv
  have hmid : ∀ (Q : List (Vertex d)) (A' C' : Vertex d), IsBridgePath K Q A' C' →
      ∀ x ∈ Q.tail.dropLast, flux (openGraph ω) v (z + x) = 0 := by
    intro Q A' C' hQ x hx
    exact hv _ ((inner_add _ _).2 (hQ.2.2.2.2.2.1 x hx))
  have h2 := (h1 d ω K P.reverse C A z hP' hE').2.2 v (hmid _ _ _ hP')
  rw [h0, sub_self, mul_zero, sub_eq_zero] at h2
  have h3 := (h1 d ω K P A C z hP hE).2.2 v (hmid _ _ _ hP)
  rw [← h2, sub_self] at h3
  have hne : ((P.length - 1 : ℕ) : ℝ) ≠ 0 := by
    have : P.length - 1 ≠ 0 := by omega
    exact_mod_cast this
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3.symm).resolve_left hne)

theorem bothInner_holds : BothInnerStatement := by
  intro d ω K P A C z hP hE hA hC hinf
  have hstay : ∀ x y, (openGraph ω).Adj x y → x ∈ innerCube z K → y ∈ innerCube z K := by
    intro x y h hx
    by_contra hy
    obtain ⟨a, rfl⟩ : ∃ a, x = z + a := ⟨x - z, (add_sub_cancel z x).symm⟩
    have ha : a ∈ innerCube (0 : Vertex d) K := (inner_add _ _).1 hx
    have hyc : y ∈ cube z K := nbr_cube₂ (openGraph_le ω h) hx
    have hp := on_path hE h (fun i => (ha i).le) hyc (Or.inl ha) (Or.inr (Or.inl hy))
    have hb : y - z ∈ P.tail.dropLast → False := fun hm =>
      hy (by
        have := (inner_add z _).2 (hP.2.2.2.2.2.1 _ hm)
        rwa [add_sub_cancel] at this)
    have hne : y - z ≠ A ∧ y - z ≠ C := by
      constructor <;> intro h' <;> apply hy
      · have := (inner_add z _).2 hA
        rwa [← h', add_sub_cancel] at this
      · have := (inner_add z _).2 hC
        rwa [← h', add_sub_cancel] at this
    rcases pathEdge_end hP (Or.symm hp) hb with ⟨h', -⟩ | ⟨h', -⟩
    exacts [hne.1 h', hne.2 h']
  have hwalk : ∀ (a b : Vertex d) (p : (openGraph ω).Walk a b), a ∈ innerCube z K →
      b ∈ innerCube z K := by
    intro a b p
    induction p with
    | nil => exact id
    | cons h p ih => exact fun ha => ih (hstay _ _ h ha)
  have hfin : (innerCube z K).Finite := by
    refine (Fintype.piFinset fun i : Fin d =>
      Finset.Icc (z i - (K : ℤ)) (z i + K)).finite_toSet.subset fun y hy => ?_
    refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_)
    have h := abs_lt.1 (hy i)
    omega
  obtain ⟨y, hy, hreach⟩ := (mem_infiniteComponentEvent_iff ω _).1 hinf hfin.toFinset
  obtain ⟨p⟩ := hreach
  exact hy (hfin.mem_toFinset.2 (hwalk _ _ p ((inner_add _ _).2 hA)))

/-! ### T5: the local graph on the good set -/

theorem etaGadget_holds : EtaGadget := by
  intro h1 d ω K P A C z hP hE hA hC
  have hlen := len_ge hP
  set Y := localGraph ω K z with hY
  have hswap : ∀ a b : Vertex d, IntPair K 0 a b → IntPair K 0 b a :=
    fun a b h => ⟨h.2.1, h.1, h.2.2.symm⟩
  have hYadj : ∀ a b : Vertex d,
      Y.Adj a b ↔ (openGraph ω).Adj (z + a) (z + b) ∧ IntPair K 0 a b := by
    intro a b
    rw [hY, localGraph, SimpleGraph.fromRel_adj, add_comm z a, add_comm z b]
    constructor
    · rintro ⟨-, h | h⟩
      · exact h
      · exact ⟨h.1.symm, hswap _ _ h.2⟩
    · exact fun h => ⟨fun he => h.1.ne (by rw [he]), Or.inl h⟩
  have hYle : Y ≤ nearestNeighborGraph d :=
    fun a b h => (nn_add z a b).1 (openGraph_le ω ((hYadj a b).1 h).1)
  -- the open edges at a boundary vertex are the two end edges of the path
  have hend : ∀ x y : Vertex d, Y.Adj x y → x ∉ innerCube (0 : Vertex d) K →
      (x = A ∧ y = P.getD 1 0) ∨ (x = C ∧ y = P.getD (P.length - 1 - 1) 0) := by
    intro x y h hx
    obtain ⟨ho, hp⟩ := (hYadj _ _).1 h
    have he := on_path hE ho hp.1 ((cube_add _ _).2 hp.2.1)
      (hp.2.2.imp_right (inner_add _ _).2) (Or.inl (fun hi => hx ((inner_add _ _).1 hi)))
    rw [add_sub_cancel_left] at he
    exact pathEdge_end hP he fun hm => hx (hP.2.2.2.2.2.1 _ hm)
  refine ⟨⟨hYle, fun x y h => ((hYadj x y).1 h).2, ?_, ?_⟩, ?_⟩
  · intro u hu x hxc hxi
    set v : Vertex d → ℝ := fun y => u (y - z) with hv
    have hva : ∀ a : Vertex d, v (z + a) = u a := fun a => by rw [hv]; simp
    -- inside the cube the open neighbours are those of the local graph
    have hflux : ∀ a ∈ innerCube (0 : Vertex d) K, flux (openGraph ω) v (z + a) = flux Y u a := by
      intro a ha
      have hset : (openGraph ω).neighborSet (z + a) = (fun b => z + b) '' Y.neighborSet a := by
        ext y
        constructor
        · intro h
          have hyc : y ∈ cube z K := nbr_cube₂ (openGraph_le ω h) ((inner_add _ _).2 ha)
          have hbc : y - z ∈ cube (0 : Vertex d) K := by
            rw [← cube_add z, add_sub_cancel]
            exact hyc
          refine ⟨y - z, (hYadj _ _).2 ⟨by rwa [add_sub_cancel], fun i => (ha i).le, hbc,
            Or.inl ha⟩, add_sub_cancel z y⟩
        · rintro ⟨b, hb, rfl⟩
          exact ((hYadj _ _).1 hb).1
      unfold flux
      rw [hset, finsum_mem_image (add_right_injective z).injOn]
      simp only [hva]
    have hmid : ∀ (Q : List (Vertex d)) (A' C' : Vertex d), IsBridgePath K Q A' C' →
        ∀ a ∈ Q.tail.dropLast, flux (openGraph ω) v (z + a) = 0 := by
      intro Q A' C' hQ a ha
      have hai := hQ.2.2.2.2.2.1 a ha
      rw [hflux a hai]
      exact hu a hai
    have hP' := reverse_path hP
    have hE' := reverse_inE1 hE
    have c1 := (h1 d ω K P A C z hP hE).2.2 v (hmid _ _ _ hP)
    have c2 := (h1 d ω K P.reverse C A z hP' hE').2.2 v (hmid _ _ _ hP')
    rw [List.length_reverse, reverse_getD (by omega)] at c2
    simp only [hva] at c1 c2
    have hR : ((P.length - 1 : ℕ) : ℝ) ≠ 0 := by
      have : P.length - 1 ≠ 0 := by omega
      exact_mod_cast this
    have hAC : A ≠ C := by
      intro h
      have := p_inj hP (show 0 < P.length by omega) (show P.length - 1 < P.length by omega)
        (by rw [p_zero hP, p_last hP, h])
      omega
    -- the single open edge at an end
    have hsingle : ∀ (a b : Vertex d), Y.Adj a b → (∀ y, Y.Adj a y → y = b) →
        flux Y u a = u a - u b := by
      intro a b hab huniq
      have : Y.neighborSet a = {b} :=
        Set.eq_singleton_iff_unique_mem.2 ⟨hab, huniq⟩
      unfold flux
      rw [this, finsum_mem_singleton]
    have hlast : P.length - 1 - 1 + 1 = P.length - 1 := by omega
    have hcube : ∀ i, i < P.length → P.getD i 0 ∈ cube (0 : Vertex d) K :=
      fun i hi => p_cube hP hi
    have hadjA : Y.Adj A (P.getD 1 0) := by
      refine (hYadj _ _).2 ⟨(h1 d ω K P A C z hP hE).2.1, ?_, hcube 1 (by omega),
        Or.inr (p_inner hP one_pos (by omega))⟩
      rw [← p_zero hP]
      exact hcube 0 (by omega)
    have hadjC : Y.Adj C (P.getD (P.length - 1 - 1) 0) := by
      have h := path_open hP hE (i := P.length - 1 - 1) (by omega)
      rw [hlast, p_last hP] at h
      refine (hYadj _ _).2 ⟨h.symm, ?_, hcube _ (by omega),
        Or.inr (p_inner hP (by omega) (by omega))⟩
      rw [← p_last hP]
      exact hcube _ (by omega)
    by_cases hxA : x = A
    · rw [if_pos hxA, hxA]
      rw [hsingle A _ hadjA fun y hy => ?_]
      · rw [eq_div_iff hR]
        linear_combination c1
      · rcases hend A y hy hA with ⟨-, h⟩ | ⟨h, -⟩
        exacts [h, absurd h hAC]
    rw [if_neg hxA]
    by_cases hxC : x = C
    · rw [if_pos hxC, hxC]
      rw [hsingle C _ hadjC fun y hy => ?_]
      · rw [eq_div_iff hR]
        linear_combination c2
      · rcases hend C y hy hC with ⟨h, -⟩ | ⟨-, h⟩
        exacts [absurd h.symm hAC, h]
    rw [if_neg hxC]
    have : Y.neighborSet x = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy => ?_
      rcases hend x y hy hxi with ⟨h, -⟩ | ⟨h, -⟩
      exacts [hxA h, hxC h]
    unfold flux
    rw [this, finsum_mem_empty]
  · intro x y h hx
    rcases hend x y h hx with ⟨h', -⟩ | ⟨h', -⟩
    exacts [Or.inl h', Or.inr h']
  · intro x y hxy hp
    obtain ⟨a, rfl⟩ : ∃ a, x = z + a := ⟨x - z, (add_sub_cancel z x).symm⟩
    obtain ⟨b, rfl⟩ : ∃ b, y = z + b := ⟨y - z, (add_sub_cancel z y).symm⟩
    rw [add_sub_cancel_left, add_sub_cancel_left, hYadj]
    have : IntPair K 0 a b :=
      ⟨(cube_add _ _).1 hp.1, (cube_add _ _).1 hp.2.1,
        hp.2.2.imp (inner_add _ _).1 (inner_add _ _).1⟩
    exact (and_iff_left this).symm

end IntegerRigidity.CutT
