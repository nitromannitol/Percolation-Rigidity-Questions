/-
The assembly of the folded bridge: the eleven central paths, the ladders of the four boxes and the
two outer paths, all reflected when the outer paths ask for it. The result is about Problem 1.4.

The ladder of box `j` is the ladder number `j` of the abstract bridge. Everything but the two outer
paths is first treated without the reflection, which is then applied to all of it at once.
-/
import IntegerRigidity.BridgeBoxAsm

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BridgePaths

open IntegerRigidity BridgeCut LatticeProb.Percolation

variable {d : ℕ}

/-! ### Paths -/

lemma adj_coord_le {x y : Vertex d} (h : (nearestNeighborGraph d).Adj x y) (i : Fin d) :
    |x i - y i| ≤ 1 := by
  rw [lattice_adj_iff_l1Dist, latticeL1Dist] at h
  exact (Finset.single_le_sum (f := fun j => |x j - y j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)).trans_eq h

lemma three_le_of_far {p : List (Vertex d)} {x y : Vertex d} (h : IsLatticePath p x y)
    (i : Fin d) (hfar : 2 ≤ |x i - y i|) : 3 ≤ p.length := by
  obtain ⟨h1, h2, -, h4⟩ := h
  match p, h1, h2, h4 with
  | [], h1, _, _ => simp at h1
  | [a], h1, h2, _ =>
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h1 h2
    rw [← h1, ← h2, sub_self, abs_zero] at hfar
    omega
  | [a, b], h1, h2, h4 =>
    simp only [List.head?_cons, Option.some.injEq] at h1
    have h2' : b = y := by simpa using h2
    have := adj_coord_le (List.isChain_cons_cons.1 h4).1 i
    rw [h1, h2'] at this
    omega
  | a :: b :: c :: l, _, _, _ => simp

lemma ne_of_tail_dropLast {P : List (Vertex d)} {x y v : Vertex d} (h : IsLatticePath P x y)
    (hv : v ∈ P.tail.dropLast) : v ≠ x ∧ v ≠ y := by
  obtain ⟨h1, h2, h3, -⟩ := h
  cases P with
  | nil => simp at hv
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst a
    simp only [List.tail_cons] at hv
    rw [List.nodup_cons] at h3
    have hl : l ≠ [] := by
      rintro rfl
      simp at hv
    obtain ⟨l', z, rfl⟩ : ∃ l' z, l = l' ++ [z] :=
      ⟨l.dropLast, l.getLast hl, (List.dropLast_concat_getLast hl).symm⟩
    rw [List.dropLast_concat] at hv
    rw [← List.cons_append, List.getLast?_concat, Option.some.injEq] at h2
    subst z
    refine ⟨fun e => h3.1 (e ▸ List.mem_append_left _ hv), fun e => ?_⟩
    exact (List.nodup_append.1 h3.2).2.2 v hv y (List.mem_singleton_self y) e

lemma isEnd_reverse {p : List (Vertex d)} {v : Vertex d} (h : IsEnd p v) : IsEnd p.reverse v := by
  rcases h with h | h
  · right; rw [List.getLast?_reverse]; exact h
  · left; rw [List.head?_reverse]; exact h

lemma mem_of_isEnd {p : List (Vertex d)} {v : Vertex d} (h : IsEnd p v) : v ∈ p := by
  rcases h with h | h
  · exact List.mem_of_mem_head? h
  · exact List.mem_of_getLast? h

/-! ### The reflection -/

lemma flip_flip (σ : Bool) (x : Vertex d) : flipIf σ (flipIf σ x) = x := by
  cases σ
  · simp [flipIf]
  · funext i
    simp only [flipIf, if_true, refl0]
    split_ifs <;> simp

lemma flip_injective (σ : Bool) : Function.Injective (flipIf σ : Vertex d → Vertex d) :=
  Function.LeftInverse.injective (flip_flip σ)

lemma flip_abs (σ : Bool) (x : Vertex d) (i : Fin d) : |flipIf σ x i| = |x i| := by
  cases σ
  · simp [flipIf]
  · simp only [flipIf, if_true, refl0]
    split_ifs <;> simp

lemma flip_other (σ : Bool) (x : Vertex d) (i : Fin d) (hi : i.val ≠ 0) : flipIf σ x i = x i := by
  cases σ
  · simp [flipIf]
  · simp [flipIf, refl0, hi]

lemma flip_inner (σ : Bool) (K : ℕ) (x : Vertex d) :
    flipIf σ x ∈ innerCube (d := d) 0 K ↔ x ∈ innerCube (d := d) 0 K := by
  simp only [innerCube, Set.mem_setOf_eq, Pi.zero_apply, sub_zero, flip_abs]

lemma flip_cube (σ : Bool) (K : ℕ) (x : Vertex d) :
    flipIf σ x ∈ cube (d := d) 0 K ↔ x ∈ cube (d := d) 0 K := by
  simp only [cube, Set.mem_setOf_eq, Pi.zero_apply, sub_zero, flip_abs]

lemma flip_outer_of (σ : Bool) (K : ℕ) {x : Vertex d} (h : x ∈ collar d K ∪ corridor d K) :
    flipIf σ x ∈ collar d K ∪ corridor d K := by
  rcases h with h | h
  · exact Or.inl ⟨(flip_cube σ _ x).2 h.1, fun h' => h.2 ((flip_inner σ _ x).1 h')⟩
  · refine Or.inr ⟨(flip_cube σ _ x).2 h.1, ?_, fun i hi => ?_⟩
    · have e : |coord (flipIf σ x) 0| = |coord x 0| := by
        unfold coord
        split_ifs
        · exact flip_abs σ x _
        · rfl
      rw [e]
      exact h.2.1
    · rw [flip_other σ x i (by omega)]
      exact h.2.2 i hi

lemma flip_outer (σ : Bool) (K : ℕ) {x : Vertex d} (h : flipIf σ x ∈ collar d K ∪ corridor d K) :
    x ∈ collar d K ∪ corridor d K := by
  have := flip_outer_of σ K h
  rwa [flip_flip] at this

lemma flip_adj (σ : Bool) (x y : Vertex d) (h : (nearestNeighborGraph d).Adj x y) :
    (nearestNeighborGraph d).Adj (flipIf σ x) (flipIf σ y) := by
  rw [lattice_adj_iff_l1Dist, latticeL1Dist] at h ⊢
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases σ
  · simp [flipIf]
  · simp only [flipIf, if_true, refl0]
    split_ifs
    · rw [neg_sub_neg, abs_sub_comm]
    · rfl

/-! ### Networks of path systems -/

lemma netOf_append (a b : List (List (Vertex d))) : netOf (a ++ b) = netOf a + netOf b := by
  unfold netOf
  rw [List.map_append, ← Multiset.coe_add]

lemma netOf_paths {ι : Type} (l : List ι) (q : ι → List (Vertex d)) (x y : ι → Vertex d)
    (h : ∀ k, IsLatticePath (q k) (x k) (y k)) :
    netOf (l.map q) = ((l.map fun k => (x k, y k, (q k).length - 1) : List _) : Multiset _) := by
  induction l with
  | nil => rfl
  | cons k l ih => rw [List.map_cons, netOf_cons (h k), ih, List.map_cons, Multiset.cons_coe]

lemma netOf_map (S : List (List (Vertex d))) (hS : ∀ p ∈ S, p ≠ []) (f : Vertex d → Vertex d) :
    netOf (S.map (List.map f)) = (netOf S).map (mapEdge f) := by
  unfold netOf
  rw [List.map_map, Multiset.map_coe, List.map_map]
  refine congrArg _ (List.map_congr_left fun p hp => ?_)
  cases p with
  | nil => exact absurd rfl (hS _ hp)
  | cons a l =>
    simp [mapEdge, List.getLastD_eq_getLast?, List.getLast?_cons, List.getLast?_map]

lemma mem_of_netOf {S : List (List (Vertex d))} (hS : ∀ p ∈ S, p ≠ [])
    {e : Vertex d × Vertex d × ℕ} (he : e ∈ netOf S) :
    ∃ p ∈ S, p.head? = some e.1 ∧ p.getLast? = some e.2.1 := by
  unfold netOf at he
  rw [Multiset.mem_coe, List.mem_map] at he
  obtain ⟨p, hp, rfl⟩ := he
  refine ⟨p, hp, ?_, ?_⟩
  · cases p with
    | nil => exact absurd rfl (hS _ hp)
    | cons a l => rfl
  · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (mt List.getLast?_eq_none_iff.1 (hS p hp))
    dsimp only
    rw [List.getLastD_eq_getLast?, hz]
    rfl

lemma meet_of_ne {S : List (List (Vertex d))} (h : IsPathSystem S) {p q : List (Vertex d)}
    (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) {v : Vertex d} (h1 : v ∈ p) (h2 : v ∈ q) :
    IsEnd p v ∧ IsEnd q v := by
  have hpw := h.2
  clear h
  induction S with
  | nil => simp at hp
  | cons a S ih =>
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.1 hp with e | hp' <;> rcases List.mem_cons.1 hq with e' | hq'
    · exact absurd (e.trans e'.symm) hne
    · subst p
      exact hpw.1 q hq' v h1 h2
    · subst q
      exact (hpw.1 p hp' v h2 h1).symm
    · exact ih hp' hq' hpw.2

/-! ### Nodes of the ladders -/

lemma ladder_first {γ : List ℕ} {st : List Step} (h : Matches false γ st) (hγ : γ ≠ []) :
    ∃ ℓ st', st = Step.rung ℓ :: st' := by
  cases γ with
  | nil => exact absurd rfl hγ
  | cons b γ =>
    rcases st with _ | ⟨(⟨x, y⟩ | ⟨ℓ⟩), st'⟩
    · cases γ <;> simp [Matches] at h
    · cases γ <;> simp [Matches] at h
    · exact ⟨ℓ, st', rfl⟩

lemma ladder_level (st : List Step) : ∀ (k : ℕ), ∀ x ∈ nodeSet (ladderNet k st), k ≤ x.1 := by
  induction st with
  | nil =>
    intro k x hx
    rw [ladderNet] at hx
    exact absurd hx (nodeSet_zero x)
  | cons s st ih =>
    intro k x hx
    cases s with
    | series a b =>
      rw [ladderNet, nodeSet_cons, nodeSet_cons] at hx
      rcases hx with (h | h) | (h | h) | h
      · rw [← h]
      · rw [← h]; exact Nat.le_succ k
      · rw [← h]
      · rw [← h]; exact Nat.le_succ k
      · exact (Nat.le_succ k).trans (ih (k + 1) x h)
    | rung ℓ =>
      rw [ladderNet, nodeSet_cons] at hx
      rcases hx with (h | h) | h
      · rw [← h]
      · rw [← h]
      · exact ih k x h

lemma nodes_series (a b : ℕ) (st : List Step) (h1 : ∀ c : Bool, (1, c) ∈ nodeSet (ladderNet 1 st)) :
    ∀ y ∈ nodeSet (ladderNet 0 (Step.series a b :: st)),
      y.1 = 0 ∨ y ∈ nodeSet (ladderNet 1 st) := by
  intro y hy
  rw [ladderNet, nodeSet_cons, nodeSet_cons] at hy
  rcases hy with (h | h) | (h | h) | h
  · left; rw [← h]
  · right; rw [← h]; exact h1 false
  · left; rw [← h]
  · right; rw [← h]; exact h1 true
  · exact Or.inr h

lemma nodes_rung (ℓ : ℕ) (st : List Step) {N : Set (ℕ × Bool)}
    (h : ∀ y ∈ nodeSet (ladderNet 0 st), y.1 = 0 ∨ y ∈ N) :
    ∀ y ∈ nodeSet (ladderNet 0 (Step.rung ℓ :: st)), y.1 = 0 ∨ y ∈ N := by
  intro y hy
  rw [ladderNet, nodeSet_cons] at hy
  rcases hy with (e | e) | hy
  · left; rw [← e]
  · left; rw [← e]
  · exact h y hy

/-! ### The assembly -/

theorem assemblyPart (d : ℕ) : AssemblyPart d := by
  intro hd hCentral hBox hOuter hDisj
  obtain ⟨c, hc, K₁, hbox⟩ := hBox
  obtain ⟨K₂, houter⟩ := hOuter hd
  obtain ⟨K₃, hdisj⟩ := hDisj hd
  refine ⟨c, hc, max (max K₁ K₂) (max K₃ 1), fun K hK A C hA hC hAC => ?_⟩
  have hK1 : K₁ ≤ K := by omega
  have hK2 : K₂ ≤ K := by omega
  have hK3 : K₃ ≤ K := by omega
  have hK4 : 1 ≤ K := by omega
  obtain ⟨σ, γA, γC, hγA, hγC, htail, hdis, h3A, h3C, hlen⟩ := houter K hK2 A C hA hC hAC
  obtain ⟨D1, D2, D3, D4, D5, D6, D7, D8, D9⟩ := hdisj K hK3
  obtain ⟨-, -, -, -, -, -, -, -, -, -, γ, hγ, hγlen, hγrect⟩ :=
    hCentral hd 1 1 le_rfl (by norm_num) le_rfl (by norm_num)
  set W : Fin 4 → Vertex d :=
    ![pt d (-40) 0 0 0, pt d 40 0 0 0, pt d 0 40 0 0, pt d 0 (-40) 0 0] with hW
  have hAin : A ∉ innerCube (d := d) 0 K := by
    obtain ⟨i, hi, -⟩ := hA
    intro h
    have := h i
    simp only [Pi.zero_apply, sub_zero] at this
    omega
  have hCin : C ∉ innerCube (d := d) 0 K := by
    obtain ⟨-, i, hi, -⟩ := hC
    intro h
    have := h i
    simp only [Pi.zero_apply, sub_zero] at this
    omega
  have hAcube : A ∈ cube (d := d) 0 K := by
    intro i
    obtain ⟨j, hj, h⟩ := hA
    simp only [Pi.zero_apply, sub_zero]
    by_cases hij : i = j
    · rw [hij, hj]
    · exact (h i hij).le
  have hCcube : C ∈ cube (d := d) 0 K := by
    intro i
    obtain ⟨-, j, hj, h⟩ := hC
    simp only [Pi.zero_apply, sub_zero]
    by_cases hij : i = j
    · rw [hij, hj]
    · have := h i hij
      omega
  have hsub : ∀ v : Vertex d, v ∈ innerCube (d := d) 0 K → v ∈ cube (d := d) 0 K :=
    fun v h i => (h i).le
  have houtin : ∀ v : Vertex d, v ∈ collar d K ∪ corridor d K → v ∈ innerCube (d := d) 0 K := by
    intro v h i
    have h' : v ∈ cube (d := d) 0 (K - 1) := by
      rcases h with h | h
      exacts [h.1, h.1]
    have := h' i
    simp only [Pi.zero_apply, sub_zero] at this ⊢
    omega
  have hAtail : ∀ v ∈ γA.tail, v ∈ collar d K ∪ corridor d K :=
    fun v hv => htail v (List.mem_append_left _ hv)
  have hCtail : ∀ v ∈ γC.tail, v ∈ collar d K ∪ corridor d K :=
    fun v hv => htail v (List.mem_append_right _ hv)
  have hW0A : flipIf σ (W 0) ∈ γA := List.mem_of_getLast? hγA.2.1
  have hW1C : flipIf σ (W 1) ∈ γC := List.mem_of_getLast? hγC.2.1
  have hAcons : γA = A :: γA.tail := IsPath.cons_tail (A := (nearestNeighborGraph d).Adj) hγA
  have hCcons : γC = C :: γC.tail := IsPath.cons_tail (A := (nearestNeighborGraph d).Adj) hγC
  have hγF : IsLatticePath (γ.map (flipIf σ)) (flipIf σ (W 0)) (flipIf σ (W 1)) :=
    IsPath.map (A := (nearestNeighborGraph d).Adj) (B := (nearestNeighborGraph d).Adj) hγ
      (flipIf σ) (flip_injective σ) (flip_adj σ)
  have hγR : IsLatticePath γC.reverse (flipIf σ (W 1)) C :=
    IsPath.reverse (A := (nearestNeighborGraph d).Adj) hγC (fun _ _ h => h.symm)
  -- the path `P`
  have h12 : IsLatticePath (γA ++ (γ.map (flipIf σ)).tail) A (flipIf σ (W 1)) := by
    refine IsPath.append (A := (nearestNeighborGraph d).Adj) hγA hγF fun v hvA hvγ => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hvγ
    have hui := D8 (hγrect u hu)
    have hvA' := hvA
    rw [hAcons] at hvA'
    rcases List.mem_cons.1 hvA' with e | h
    · exact absurd (e ▸ (flip_inner σ K u).2 hui) hAin
    rcases D5 ⟨hγrect u hu, flip_outer σ K (hAtail _ h)⟩ with e | e
    · rw [e]
    · have e' : u = W 1 := e
      exact absurd (e' ▸ hW1C : flipIf σ u ∈ γC) (hdis _ hvA)
  have hP : IsLatticePath (γA ++ (γ.map (flipIf σ)).tail ++ γC.reverse.tail) A C := by
    refine IsPath.append (A := (nearestNeighborGraph d).Adj) h12 hγR fun v hv hvC => ?_
    rw [List.mem_reverse] at hvC
    rcases mem_append_tail hv with hvA | hvγ
    · exact absurd hvC (hdis v hvA)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hvγ
    have hui := D8 (hγrect u hu)
    have hvC' := hvC
    rw [hCcons] at hvC'
    rcases List.mem_cons.1 hvC' with e | h
    · exact absurd (e ▸ (flip_inner σ K u).2 hui) hCin
    rcases D5 ⟨hγrect u hu, flip_outer σ K (hCtail _ h)⟩ with e | e
    · have e' : u = W 0 := e
      exact absurd hvC (hdis _ (e' ▸ hW0A : flipIf σ u ∈ γA))
    · have e' : u = W 1 := e
      rw [e']
  have hPlen : (γA ++ (γ.map (flipIf σ)).tail ++ γC.reverse.tail).length
      = γA.length + γC.length + 479 := by
    simp only [List.length_append, List.length_tail, List.length_map, List.length_reverse, hγlen]
    omega
  have hPmem : ∀ v ∈ γA ++ (γ.map (flipIf σ)).tail ++ γC.reverse.tail,
      v ∈ innerCube (d := d) 0 K ∨ v = A ∨ v = C := by
    intro v hv
    rcases mem_append_tail hv with h | h
    · rcases mem_append_tail h with h | h
      · rw [hAcons] at h
        rcases List.mem_cons.1 h with e | h
        · exact Or.inr (Or.inl e)
        · exact Or.inl (houtin v (hAtail v h))
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
        exact Or.inl ((flip_inner σ K u).2 (D8 (hγrect u hu)))
    · rw [List.mem_reverse, hCcons] at h
      rcases List.mem_cons.1 h with e | h
      · exact Or.inr (Or.inr e)
      · exact Or.inl (houtin v (hCtail v h))
  refine ⟨γA ++ (γ.map (flipIf σ)).tail ++ γC.reverse.tail, γA.length - 1, γC.length - 1,
    ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, ?_, ?_, by omega, by omega⟩, by omega, by omega,
    by omega, ?_⟩
  · intro v hv
    rcases hPmem v hv with h | rfl | rfl
    exacts [hsub v h, hAcube, hCcube]
  · intro v hv
    have hne := ne_of_tail_dropLast hP hv
    rcases hPmem v (List.mem_of_mem_tail (List.mem_of_mem_dropLast hv)) with h | h | h
    exacts [h, absurd h hne.1, absurd h hne.2]
  -- the path system of the digits
  intro β hβ h4 hβc
  rcases β with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, r⟩⟩⟩⟩
  · simp at h4
  · simp at h4
  · simp at h4
  · simp at h4
  have hb0 := hβ b0 (by simp)
  have hb1 := hβ b1 (by simp)
  obtain ⟨q, hq, -, ⟨L, -, hq1, hq6⟩, hq0len, hq1len, h23, h78, h45, h910, -⟩ :=
    hCentral hd b0 b1 hb0.1 hb0.2 hb1.1 hb1.2
  set γs : Fin 4 → List ℕ :=
    ![b1 :: b2 :: b3 :: r, b1 :: b2 :: b3 :: r, b2 :: b3 :: r, b2 :: b3 :: r] with hγs
  have hsuf : ∀ j, γs j <:+ b0 :: b1 :: b2 :: b3 :: r := by
    intro j
    fin_cases j
    · exact List.suffix_cons _ _
    · exact List.suffix_cons _ _
    · exact (List.suffix_cons _ _).trans (List.suffix_cons _ _)
    · exact (List.suffix_cons _ _).trans (List.suffix_cons _ _)
  have hγne : ∀ j, γs j ≠ [] := by
    intro j
    fin_cases j <;> exact List.cons_ne_nil _ _
  have hlad : ∀ j : Fin 4, ∃ (st : List Step) (node : ℕ × Bool → Vertex d)
      (S : List (List (Vertex d))), Matches false (γs j) st ∧ IsPathSystem S ∧
      netOf S = (ladderNet 1 st).map (mapEdge node) ∧
      node (1, false) = boxPort d j false ∧ node (1, true) = boxPort d j true ∧
      Set.InjOn node (nodeSet (ladderNet 1 st)) ∧ ∀ p ∈ S, ∀ v ∈ p, v ∈ boxInner d K j := by
    intro j
    refine hbox K hK1 j (γs j) (fun b hb => hβ b ((hsuf j).subset hb))
      (List.length_pos_iff.2 (hγne j)) (le_trans ?_ hβc)
    exact_mod_cast (hsuf j).length_le
  choose st' node S' hm hsys hnet hfirst hsecond hinj hin using hlad
  have h1mem : ∀ j (b : Bool), (1, b) ∈ nodeSet (ladderNet 1 (st' j)) := by
    intro j b
    obtain ⟨ℓ, st'', e⟩ := ladder_first (hm j) (hγne j)
    rw [e, ladderNet, nodeSet_cons]
    cases b <;> simp
  have hne : ∀ j, ∀ p ∈ S' j, p ≠ [] := by
    intro j p hp h
    have := ((hsys j).1 p hp).1
    simp [h] at this
  have hnodebox : ∀ j, ∀ y ∈ nodeSet (ladderNet 1 (st' j)),
      node j y ∈ boxInner d K j ∧ ∃ p ∈ S' j, IsEnd p (node j y) := by
    rintro j y ⟨e, he, hy⟩
    have hmem : mapEdge (node j) e ∈ netOf (S' j) := by
      rw [hnet j]
      exact Multiset.mem_map_of_mem _ he
    obtain ⟨p, hp, h1, h2⟩ := mem_of_netOf (hne j) hmem
    have hend : IsEnd p (node j y) := by
      rcases hy with h | h
      · left; rw [h1, ← h]; rfl
      · right; rw [h2, ← h]; rfl
    exact ⟨hin j p hp _ (mem_of_isEnd hend), p, hp, hend⟩
  have hport : ∀ j (b : Bool), ∀ p ∈ S' j, boxPort d j b ∈ p → IsEnd p (boxPort d j b) := by
    intro j b p hp hmem
    obtain ⟨-, p', hp', he⟩ := hnodebox j (1, b) (h1mem j b)
    have e : node j (1, b) = boxPort d j b := by
      cases b
      exacts [hfirst j, hsecond j]
    rw [e] at he
    by_cases h : p = p'
    · exact h ▸ he
    · exact (meet_of_ne (hsys j) hp hp' h hmem (mem_of_isEnd he)).1
  -- the central paths
  have hstartpt : ∀ k, ctrStart d k
      = pt d ((![0, -40, -40, 0, -40, 0, 40, 40, 0, 40, 0] : Fin 11 → ℤ) k)
        ((![-40, 0, 0, -40, 0, 40, 0, 0, 40, 0, -40] : Fin 11 → ℤ) k) 0 0 := by
    intro k
    fin_cases k <;> rfl
  have hendpt : ∀ k, ctrEnd d k
      = pt d ((![0, 0, -72, -48, -72, -48, 0, 72, 48, 72, 48] : Fin 11 → ℤ) k)
        ((![40, -40, -122, -122, 122, 122, 40, 122, 122, -122, -122] : Fin 11 → ℤ) k) 0 0 := by
    intro k
    fin_cases k <;> rfl
  have h3q : ∀ k, 3 ≤ (q k).length := by
    intro k
    have far : ∀ k : Fin 11,
        2 ≤ |(![0, -40, -40, 0, -40, 0, 40, 40, 0, 40, 0] : Fin 11 → ℤ) k
          - (![0, 0, -72, -48, -72, -48, 0, 72, 48, 72, 48] : Fin 11 → ℤ) k| ∨
        2 ≤ |(![-40, 0, 0, -40, 0, 40, 0, 0, 40, 0, -40] : Fin 11 → ℤ) k
          - (![40, -40, -122, -122, 122, 122, 40, 122, 122, -122, -122] : Fin 11 → ℤ) k| := by
      decide
    rcases far k with h | h
    · refine three_le_of_far (hq k).1 ⟨0, by omega⟩ ?_
      rw [hstartpt k, hendpt k]
      simpa [pt] using h
    · refine three_le_of_far (hq k).1 ⟨1, by omega⟩ ?_
      rw [hstartpt k, hendpt k]
      simpa [pt] using h
  have hctrport : ∀ k j, ctrEnd d k ∈ boxInner d K j → ∃ b, ctrEnd d k = boxPort d j b := by
    intro k j h
    obtain ⟨h1, -, h3, -, -⟩ := h
    rw [hendpt k, coord_pt0 hd] at h1
    rw [hendpt k, coord_pt1 hd] at h3
    have key : ∀ (k : Fin 11) (j : Fin 4),
        2 ≤ sx j * (![0, 0, -72, -48, -72, -48, 0, 72, 48, 72, 48] : Fin 11 → ℤ) k →
        122 ≤ sy j
          * (![40, -40, -122, -122, 122, 122, 40, 122, 122, -122, -122] : Fin 11 → ℤ) k →
        ∃ b : Bool, (![0, 0, -72, -48, -72, -48, 0, 72, 48, 72, 48] : Fin 11 → ℤ) k
            = sx j * (if b = decide (sx j = 1) then 72 else 48) ∧
          (![40, -40, -122, -122, 122, 122, 40, 122, 122, -122, -122] : Fin 11 → ℤ) k
            = sy j * 122 := by
      decide
    obtain ⟨b, e1, e2⟩ := key k j h1 h3
    exact ⟨b, by rw [hendpt k, boxPort, e1, e2]⟩
  set q' : Fin 11 → List (Vertex d) := fun k => if k = 6 then (q 6).reverse else q k with hq'def
  set x' : Fin 11 → Vertex d := fun k => if k = 6 then ctrEnd d 6 else ctrStart d k with hx'
  set y' : Fin 11 → Vertex d := fun k => if k = 6 then ctrStart d 6 else ctrEnd d k with hy'
  have hq' : ∀ k, IsLatticePath (q' k) (x' k) (y' k) := by
    intro k
    by_cases h : k = 6
    · simp only [hq'def, hx', hy', if_pos h]
      exact IsPath.reverse (A := (nearestNeighborGraph d).Adj) (hq 6).1 (fun _ _ h => h.symm)
    · simp only [hq'def, hx', hy', if_neg h]
      exact (hq k).1
  have hmem' : ∀ k (v : Vertex d), v ∈ q' k → v ∈ q k := by
    intro k v hv
    by_cases h : k = 6
    · simp only [hq'def, if_pos h, List.mem_reverse] at hv
      rw [h]
      exact hv
    · simp only [hq'def, if_neg h] at hv
      exact hv
  have hend' : ∀ k, IsEnd (q' k) (ctrStart d k) ∧ IsEnd (q' k) (ctrEnd d k) := by
    intro k
    have h1 := (hq k).1.1
    have h2 := (hq k).1.2.1
    by_cases h : k = 6
    · subst k
      simp only [hq'def, if_true]
      exact ⟨isEnd_reverse (Or.inl h1), isEnd_reverse (Or.inr h2)⟩
    · simp only [hq'def, if_neg h]
      exact ⟨Or.inl h1, Or.inr h2⟩
  have h3q' : ∀ k, 3 ≤ (q' k).length := by
    intro k
    by_cases h : k = 6
    · simp only [hq'def, if_pos h, List.length_reverse]
      exact h3q 6
    · simp only [hq'def, if_neg h]
      exact h3q k
  have hreg : ∀ k, ∀ v ∈ q' k, v ∈ ctrRegion d k := fun k v hv => (hq k).2 v (hmem' k v hv)
  have hendof : ∀ k (v : Vertex d), v ∈ ({ctrStart d k, ctrEnd d k} : Set (Vertex d)) →
      IsEnd (q' k) v := by
    rintro k v (rfl | rfl)
    exacts [(hend' k).1, (hend' k).2]
  have hstartmem : ∀ m, ctrStart d m ∈ q m := fun m => List.mem_of_mem_head? (hq m).1.1
  have hstart : ∀ k m, ctrStart d m ∈ q' k → IsEnd (q' k) (ctrStart d m) := by
    intro k m hv
    by_cases h : m = k
    · rw [h]
      exact (hend' k).1
    · have := D1 k m (Ne.symm h) ⟨hreg k _ hv, (hq m).2 _ (hstartmem m)⟩
      exact hendof k _ this.1
  set ks : List (Fin 11) := [0, 4, 5, 10, 9, 1, 2, 3, 6, 8, 7] with hks
  set Inner : List (List (Vertex d)) := ks.map q' ++ (List.finRange 4).flatMap S' with hInnerdef
  have hprop : ∀ p ∈ Inner, ∀ v ∈ p, v ∈ innerCube (d := d) 0 K ∧
      (v ∈ collar d K ∪ corridor d K → (v = W 0 ∨ v = W 1) ∧ IsEnd p v) := by
    intro p hp v hv
    rcases List.mem_append.1 hp with h | h
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 h
      refine ⟨D7 k (hreg k v hv), fun ho => ?_⟩
      rcases D4 k ⟨hreg k v hv, ho⟩ with e | e
      · refine ⟨Or.inl e, ?_⟩
        have e' : v = ctrStart d 1 := e
        rw [e'] at hv ⊢
        exact hstart k 1 hv
      · refine ⟨Or.inr e, ?_⟩
        have e' : v = ctrStart d 6 := e
        rw [e'] at hv ⊢
        exact hstart k 6 hv
    · obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 h
      have hvj := hin j p hj v hv
      exact ⟨D9 j hvj, fun ho => absurd ho (Set.disjoint_left.1 (D6 j) hvj)⟩
  have hInner : IsPathSystem Inner := by
    refine ⟨fun p hp => ?_, ?_⟩
    · rcases List.mem_append.1 hp with h | h
      · obtain ⟨k, -, rfl⟩ := List.mem_map.1 h
        exact ⟨h3q' k, (hq' k).2.2.1, (hq' k).2.2.2⟩
      · obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 h
        exact (hsys j).1 p hj
    refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      have hnd : ks.Nodup := by
        rw [hks]
        decide
      refine hnd.imp fun {k l} hkl v hk hl => ?_
      have := D1 k l hkl ⟨hreg k v hk, hreg l v hl⟩
      exact ⟨hendof k v this.1, hendof l v this.2⟩
    · rw [List.pairwise_flatMap]
      refine ⟨fun j _ => (hsys j).2,
        (List.nodup_finRange 4).imp fun {j j'} hjj p hp p' hp' v hv hv' => ?_⟩
      exact absurd (hin j' p' hp' v hv') (Set.disjoint_left.1 (D3 j j' hjj) (hin j p hp v hv))
    · intro p hp p' hp' v hv hv'
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
      obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hp'
      have hvj := hin j p' hj v hv'
      have e : v = ctrEnd d k := D2 k j ⟨hreg k v hv, hvj⟩
      rw [e] at hvj hv' ⊢
      obtain ⟨b, eb⟩ := hctrport k j hvj
      refine ⟨(hend' k).2, ?_⟩
      rw [eb] at hv' ⊢
      exact hport j b p' hj hv'
  have hInnerne : ∀ p ∈ Inner, p ≠ [] := by
    intro p hp h
    have := (hInner.1 p hp).1
    simp [h] at this
  -- the bridge
  set T : Fin 4 → List Step :=
    ![Step.series ((q 4).length - 1) ((q 5).length - 1) :: st' 0,
      Step.series ((q 10).length - 1) ((q 9).length - 1) :: st' 1,
      Step.rung ((q 1).length - 1) ::
        Step.series ((q 2).length - 1) ((q 3).length - 1) :: st' 2,
      Step.rung ((q 6).length - 1) ::
        Step.series ((q 8).length - 1) ((q 7).length - 1) :: st' 3] with hT
  set Pts : Fin 6 → Vertex d :=
    ![A, C, flipIf σ (W 0), flipIf σ (W 1), flipIf σ (W 2), flipIf σ (W 3)] with hPts
  set pos : BNode → Vertex d :=
    Sum.elim Pts (fun y => flipIf σ (node y.1 (y.2.1, y.2.2))) with hpos
  set nodes : Fin 4 → ℕ × Bool → Vertex d := fun i x =>
    if x.1 = 0 then
      (if x.2 then (![W 2, W 1, W 3, W 1] : Fin 4 → Vertex d) i
        else (![W 0, W 3, W 0, W 2] : Fin 4 → Vertex d) i)
    else node i x with hnodes
  have hq6len : (q 6).length = (q 1).length := by rw [hq6, hq1, List.length_map]
  have hℓ : ((q 1).length - 1) * b0 = 480 := by
    obtain ⟨h1, h5⟩ := hb0
    rw [hq1len, Nat.add_sub_cancel]
    interval_cases b0 <;> norm_num
  have hmatch : ∀ i, Matches (ladderSeries i) (b0 :: b1 :: b2 :: b3 :: r) (T i) := by
    intro i
    have := h3q 2
    have := h3q 3
    have := h3q 4
    have := h3q 5
    have := h3q 7
    have := h3q 8
    have := h3q 9
    have := h3q 10
    fin_cases i
    · exact ⟨show 0 < (q 4).length - 1 by omega, show 0 < (q 5).length - 1 by omega,
        show (q 4).length - 1 + ((q 5).length - 1) = 480 * b0 by omega, hm 0⟩
    · exact ⟨show 0 < (q 10).length - 1 by omega, show 0 < (q 9).length - 1 by omega,
        show (q 10).length - 1 + ((q 9).length - 1) = 480 * b0 by omega, hm 1⟩
    · exact ⟨hℓ, show 0 < (q 2).length - 1 by omega, show 0 < (q 3).length - 1 by omega,
        show (q 2).length - 1 + ((q 3).length - 1) = 480 * b1 by omega, hm 2⟩
    · exact ⟨show ((q 6).length - 1) * b0 = 480 by rw [hq6len]; exact hℓ,
        show 0 < (q 8).length - 1 by omega, show 0 < (q 7).length - 1 by omega,
        show (q 8).length - 1 + ((q 7).length - 1) = 480 * b1 by omega, hm 3⟩
  have hTnodes : ∀ i, ∀ y ∈ nodeSet (ladderNet 0 (T i)),
      y.1 = 0 ∨ y ∈ nodeSet (ladderNet 1 (st' i)) := by
    intro i
    fin_cases i
    · exact nodes_series _ _ _ (h1mem 0)
    · exact nodes_series _ _ _ (h1mem 1)
    · exact nodes_rung _ _ (nodes_series _ _ _ (h1mem 2))
    · exact nodes_rung _ _ (nodes_series _ _ _ (h1mem 3))
  have hlev : ∀ i, (ladderNet 1 (st' i)).map (mapEdge (nodes i)) = netOf (S' i) := by
    intro i
    rw [hnet i]
    refine Multiset.map_congr rfl fun e he => ?_
    have h1 := ladder_level _ _ e.1 ⟨e, he, Or.inl rfl⟩
    have h2 := ladder_level _ _ e.2.1 ⟨e, he, Or.inr rfl⟩
    simp only [mapEdge, hnodes, if_neg (show e.1.1 ≠ 0 by omega),
      if_neg (show e.2.1.1 ≠ 0 by omega)]
  have hn1 : ∀ i (b : Bool), nodes i (1, b) = boxPort d i b := by
    intro i b
    cases b
    exacts [hfirst i, hsecond i]
  have e0 : (ladderNet 0 (T 0)).map (mapEdge (nodes 0))
      = (W 0, boxPort d 0 false, (q 4).length - 1) ::ₘ
        (W 2, boxPort d 0 true, (q 5).length - 1) ::ₘ netOf (S' 0) := by
    change (ladderNet 0 (Step.series _ _ :: st' 0)).map _ = _
    rw [ladderNet, Multiset.map_cons, Multiset.map_cons, zero_add, hlev 0]
    simp only [mapEdge, hn1]
    rfl
  have e1 : (ladderNet 0 (T 1)).map (mapEdge (nodes 1))
      = (W 3, boxPort d 1 false, (q 10).length - 1) ::ₘ
        (W 1, boxPort d 1 true, (q 9).length - 1) ::ₘ netOf (S' 1) := by
    change (ladderNet 0 (Step.series _ _ :: st' 1)).map _ = _
    rw [ladderNet, Multiset.map_cons, Multiset.map_cons, zero_add, hlev 1]
    simp only [mapEdge, hn1]
    rfl
  have e2 : (ladderNet 0 (T 2)).map (mapEdge (nodes 2))
      = (W 0, W 3, (q 1).length - 1) ::ₘ (W 0, boxPort d 2 false, (q 2).length - 1) ::ₘ
        (W 3, boxPort d 2 true, (q 3).length - 1) ::ₘ netOf (S' 2) := by
    change (ladderNet 0 (Step.rung _ :: Step.series _ _ :: st' 2)).map _ = _
    rw [ladderNet, ladderNet, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, zero_add,
      hlev 2]
    simp only [mapEdge, hn1]
    rfl
  have e3 : (ladderNet 0 (T 3)).map (mapEdge (nodes 3))
      = (W 2, W 1, (q 6).length - 1) ::ₘ (W 2, boxPort d 3 false, (q 8).length - 1) ::ₘ
        (W 1, boxPort d 3 true, (q 7).length - 1) ::ₘ netOf (S' 3) := by
    change (ladderNet 0 (Step.rung _ :: Step.series _ _ :: st' 3)).map _ = _
    rw [ladderNet, ladderNet, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, zero_add,
      hlev 3]
    simp only [mapEdge, hn1]
    rfl
  have hcentral : ks.map (fun k => (x' k, y' k, (q' k).length - 1))
      = [(W 3, W 2, (q 0).length - 1), (W 0, boxPort d 0 false, (q 4).length - 1),
        (W 2, boxPort d 0 true, (q 5).length - 1), (W 3, boxPort d 1 false, (q 10).length - 1),
        (W 1, boxPort d 1 true, (q 9).length - 1), (W 0, W 3, (q 1).length - 1),
        (W 0, boxPort d 2 false, (q 2).length - 1), (W 3, boxPort d 2 true, (q 3).length - 1),
        (W 2, W 1, (q 6).reverse.length - 1), (W 2, boxPort d 3 false, (q 8).length - 1),
        (W 1, boxPort d 3 true, (q 7).length - 1)] := rfl
  have hnetInner : netOf Inner
      = (W 3, W 2, 480) ::ₘ ∑ i, (ladderNet 0 (T i)).map (mapEdge (nodes i)) := by
    have hflat : (List.finRange 4).flatMap S' = S' 0 ++ S' 1 ++ S' 2 ++ S' 3 := by
      simp [List.finRange_succ, List.append_assoc]
    rw [hInnerdef, netOf_append, netOf_paths ks q' x' y' hq', hcentral, hflat, netOf_append,
      netOf_append, netOf_append, Fin.sum_univ_four, e0, e1, e2, e3, List.length_reverse,
      show (q 0).length - 1 = 480 by omega]
    simp only [← Multiset.cons_coe, Multiset.coe_nil, ← Multiset.singleton_add, add_zero]
    abel
  have hpair : ∀ i x, pos (pairNode i x) = flipIf σ (nodes i x) := by
    rintro i ⟨n, b⟩
    by_cases h : n = 0
    · subst n
      cases b <;> fin_cases i <;> rfl
    · simp only [pairNode, hnodes, if_neg h]
      rfl
  set S : List (List (Vertex d)) := γA :: γC.reverse :: Inner.map (List.map (flipIf σ)) with hS
  have hmap := system_map hInner (flipIf σ) (flip_injective σ) (flip_adj σ)
  -- the outer paths against the rest
  have hout : ∀ (γ₁ γ₂ : List (Vertex d)) (X a b : Vertex d),
      IsLatticePath γ₁ X (flipIf σ a) → X ∉ innerCube (d := d) 0 K →
      (∀ v ∈ γ₁.tail, v ∈ collar d K ∪ corridor d K) → flipIf σ b ∈ γ₂ →
      (∀ v ∈ γ₁, v ∉ γ₂) → (a = W 0 ∧ b = W 1 ∨ a = W 1 ∧ b = W 0) →
      ∀ p ∈ Inner.map (List.map (flipIf σ)), ∀ v ∈ γ₁, v ∈ p → IsEnd γ₁ v ∧ IsEnd p v := by
    intro γ₁ γ₂ X a b h hX ht h2 hd12 hab p hp v hv hvp
    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hvp
    obtain ⟨hui, huo⟩ := hprop p0 hp0 u hu
    have hv' := hv
    rw [IsPath.cons_tail (A := (nearestNeighborGraph d).Adj) h] at hv'
    rcases List.mem_cons.1 hv' with e | hv'
    · exact absurd (e ▸ (flip_inner σ K u).2 hui) hX
    obtain ⟨hw, hend⟩ := huo (flip_outer σ K (ht _ hv'))
    refine ⟨Or.inr ?_, isEnd_map _ hend⟩
    have hua : u = a := by
      have hub : u ≠ b := fun e => hd12 _ hv (e ▸ h2)
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hw with e | e
      · exact e.trans ha.symm
      · exact absurd (e.trans hb.symm) hub
      · exact absurd (e.trans hb.symm) hub
      · exact e.trans ha.symm
    rw [hua]
    exact h.2.1
  have hsystem : IsPathSystem S := by
    refine ⟨fun p hp => ?_, ?_⟩
    · rcases List.mem_cons.1 hp with e | hp
      · rw [e]
        exact ⟨h3A, hγA.2.2.1, hγA.2.2.2⟩
      rcases List.mem_cons.1 hp with e | hp
      · rw [e]
        exact ⟨by rw [List.length_reverse]; exact h3C, hγR.2.2.1, hγR.2.2.2⟩
      exact hmap.1 p hp
    refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, hmap.2⟩⟩
    · intro p hp v hvA hv
      rcases List.mem_cons.1 hp with e | hp
      · rw [e, List.mem_reverse] at hv
        exact absurd hv (hdis v hvA)
      exact hout γA γC A (W 0) (W 1) hγA hAin hAtail hW1C hdis (Or.inl ⟨rfl, rfl⟩) p hp v hvA hv
    · intro p hp v hvC hv
      rw [List.mem_reverse] at hvC
      have := hout γC γA C (W 1) (W 0) hγC hCin hCtail hW0A (fun v h h' => hdis v h' h)
        (Or.inr ⟨rfl, rfl⟩) p hp v hvC hv
      exact ⟨isEnd_reverse this.1, this.2⟩
  have hnetS : netOf S = bridgeNet pos (γA.length - 1) (γC.length - 1) T := by
    have hsumeq : (∑ i, (ladderNet 0 (T i)).map (mapEdge (pairNode i))).map (mapEdge pos)
        = (∑ i, (ladderNet 0 (T i)).map (mapEdge (nodes i))).map (mapEdge (flipIf σ)) := by
      have h : ∀ i, mapEdge pos ∘ mapEdge (pairNode i)
          = mapEdge (flipIf σ) ∘ mapEdge (nodes i) := by
        intro i
        funext e
        simp only [Function.comp_apply, mapEdge, hpair]
      simp only [Fin.sum_univ_four, Multiset.map_add, Multiset.map_map, h]
    have hmapne : netOf (Inner.map (List.map (flipIf σ)))
        = (netOf Inner).map (mapEdge (flipIf σ)) := netOf_map Inner hInnerne _
    change netOf S = (bridgeIdx (γA.length - 1) (γC.length - 1) T).map (mapEdge pos)
    rw [hS, netOf_cons hγA, netOf_cons hγR, hmapne, hnetInner, List.length_reverse, bridgeIdx,
      Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, hsumeq]
    rfl
  -- the nodes are placed at different points
  have hWin : ∀ w, W w ∈ innerCube (d := d) 0 K := by
    have key : ∀ k, ∀ v ∈ q k, v ∈ innerCube (d := d) 0 K := fun k v hv => D7 k ((hq k).2 v hv)
    intro w
    fin_cases w
    · exact key 1 _ (hstartmem 1)
    · exact key 6 _ (hstartmem 6)
    · exact key 0 _ (List.mem_of_getLast? (hq 0).1.2.1)
    · exact key 0 _ (hstartmem 0)
  have c0 : ∀ w, coord (W w) 0 = (![-40, 40, 0, 0] : Fin 4 → ℤ) w := by
    intro w
    fin_cases w <;> exact coord_pt0 hd _ _ _ _
  have c1 : ∀ w, coord (W w) 1 = (![0, 0, 40, -40] : Fin 4 → ℤ) w := by
    intro w
    fin_cases w <;> exact coord_pt1 hd _ _ _ _
  have hWinj : ∀ w w', W w = W w' → w = w' := by
    intro w w' h
    have h0 := congrArg (fun x => coord x 0) h
    have h1 := congrArg (fun x => coord x 1) h
    simp only [c0] at h0
    simp only [c1] at h1
    have key : ∀ a b : Fin 4, (![-40, 40, 0, 0] : Fin 4 → ℤ) a = ![-40, 40, 0, 0] b →
        (![0, 0, 40, -40] : Fin 4 → ℤ) a = ![0, 0, 40, -40] b → a = b := by decide
    exact key w w' h0 h1
  have hWbox : ∀ (i w : Fin 4), W w ∉ boxInner d K i := by
    intro i w h
    have h3 := h.2.2.1
    rw [c1] at h3
    have key : ∀ i w : Fin 4, ¬ 122 ≤ sy i * (![0, 0, 40, -40] : Fin 4 → ℤ) w := by decide
    exact key i w h3
  have hclass : ∀ x ∈ nodeSet (bridgeIdx (γA.length - 1) (γC.length - 1) T),
      (∃ m : Fin 6, x = Sum.inl m) ∨
        (∃ i y, y ∈ nodeSet (ladderNet 1 (st' i)) ∧ x = Sum.inr (i, y.1, y.2)) := by
    rintro x ⟨e, he, hx⟩
    simp only [bridgeIdx, Multiset.mem_cons, Multiset.mem_sum, Finset.mem_univ, true_and] at he
    rcases he with he | he | he | ⟨i, hi⟩
    · rw [he] at hx
      rcases hx with h | h <;> exact Or.inl ⟨_, h.symm⟩
    · rw [he] at hx
      rcases hx with h | h <;> exact Or.inl ⟨_, h.symm⟩
    · rw [he] at hx
      rcases hx with h | h <;> exact Or.inl ⟨_, h.symm⟩
    obtain ⟨f, hf, ef⟩ := Multiset.mem_map.1 hi
    obtain ⟨y, hy, exy⟩ : ∃ y ∈ nodeSet (ladderNet 0 (T i)), x = pairNode i y := by
      rw [← ef] at hx
      rcases hx with h | h
      · exact ⟨f.1, ⟨f, hf, Or.inl rfl⟩, h.symm⟩
      · exact ⟨f.2.1, ⟨f, hf, Or.inr rfl⟩, h.symm⟩
    by_cases h : y.1 = 0
    · exact Or.inl ⟨_, exy.trans (if_pos h)⟩
    · exact Or.inr ⟨i, y, (hTnodes i y hy).resolve_left h, exy.trans (if_neg h)⟩
  have hPcase : ∀ m : Fin 6, m = 0 ∨ m = 1 ∨ ∃ w : Fin 4, Pts m = flipIf σ (W w) ∧
      m = w.succ.succ := by
    intro m
    fin_cases m
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨0, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨1, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨2, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨3, rfl, rfl⟩)
  have hP0 : Pts 0 = A := rfl
  have hP1 : Pts 1 = C := rfl
  have hPin : ∀ w, flipIf σ (W w) ∈ innerCube (d := d) 0 K :=
    fun w => (flip_inner σ K _).2 (hWin w)
  have hmixed : ∀ (m : Fin 6) (j : Fin 4) (b : ℕ × Bool), b ∈ nodeSet (ladderNet 1 (st' j)) →
      Pts m ≠ flipIf σ (node j b) := by
    intro m j b hb h
    have hn := (hnodebox j b hb).1
    have hni : flipIf σ (node j b) ∈ innerCube (d := d) 0 K := (flip_inner σ K _).2 (D9 j hn)
    rw [← h] at hni
    rcases hPcase m with e | e | ⟨w, e, -⟩
    · rw [e, hP0] at hni
      exact hAin hni
    · rw [e, hP1] at hni
      exact hCin hni
    · rw [e] at h
      exact hWbox j w ((flip_injective σ h) ▸ hn)
  have hinjpos : Set.InjOn pos (nodeSet (bridgeIdx (γA.length - 1) (γC.length - 1) T)) := by
    intro x hx y hy hxy
    rcases hclass x hx with ⟨m, em⟩ | ⟨i, a, ha, em⟩ <;>
      rcases hclass y hy with ⟨m', em'⟩ | ⟨j, b, hb, em'⟩ <;>
      rw [em, em'] at hxy ⊢
    · change Pts m = Pts m' at hxy
      refine congrArg Sum.inl ?_
      rcases hPcase m with e | e | ⟨w, e, ew⟩ <;> rcases hPcase m' with e' | e' | ⟨w', e', ew'⟩
      · rw [e, e']
      · rw [e, e', hP0, hP1] at hxy
        exact absurd hxy hAC
      · rw [e', e, hP0] at hxy
        exact absurd (hxy ▸ hPin w') hAin
      · rw [e, e', hP0, hP1] at hxy
        exact absurd hxy.symm hAC
      · rw [e, e']
      · rw [e', e, hP1] at hxy
        exact absurd (hxy ▸ hPin w') hCin
      · rw [e, e', hP0] at hxy
        exact absurd (hxy ▸ hPin w) hAin
      · rw [e, e', hP1] at hxy
        exact absurd (hxy ▸ hPin w) hCin
      · rw [e, e'] at hxy
        rw [ew, ew', hWinj w w' (flip_injective σ hxy)]
    · exact absurd hxy (hmixed m j b hb)
    · exact absurd hxy.symm (hmixed m' i a ha)
    · change flipIf σ (node i a) = flipIf σ (node j b) at hxy
      have e := flip_injective σ hxy
      by_cases h : i = j
      · subst j
        rw [hinj i ha hb e]
      · have h1 := (hnodebox i a ha).1
        rw [e] at h1
        exact absurd (hnodebox j b hb).1 (Set.disjoint_left.1 (D3 i j h) h1)
  have hall : ∀ p ∈ S, ∀ v ∈ p,
      v ∈ innerCube (d := d) 0 K ∨ ((v = A ∨ v = C) ∧ IsEnd p v) := by
    intro p hp v hv
    rcases List.mem_cons.1 hp with e | hp
    · rw [e] at hv ⊢
      have hv' := hv
      rw [hAcons] at hv'
      rcases List.mem_cons.1 hv' with e' | h
      · rw [e']
        exact Or.inr ⟨Or.inl rfl, Or.inl hγA.1⟩
      · exact Or.inl (houtin v (hAtail v h))
    rcases List.mem_cons.1 hp with e | hp
    · rw [e] at hv ⊢
      rw [List.mem_reverse, hCcons] at hv
      rcases List.mem_cons.1 hv with e' | h
      · rw [e']
        exact Or.inr ⟨Or.inr rfl, Or.inr hγR.2.1⟩
      · exact Or.inl (houtin v (hCtail v h))
    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    exact Or.inl ((flip_inner σ K u).2 (hprop p0 hp0 u hu).1)
  refine ⟨T, pos, S, hmatch, hsystem, hnetS, hinjpos, rfl, rfl, fun p hp v hv => ?_, hall⟩
  rcases hall p hp v hv with h | ⟨h | h, -⟩
  · exact hsub v h
  · rw [h]
    exact hAcube
  · rw [h]
    exact hCcube

end BridgePaths
