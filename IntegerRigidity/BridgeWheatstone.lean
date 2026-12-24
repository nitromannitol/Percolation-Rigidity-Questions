import IntegerRigidity.BridgeCut

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntegerRigidity
open LatticeProb.Percolation

/-!
# The folded Wheatstone bridge

Each of the four ladders of the bridge behaves, seen from its two end nodes, like a single
resistance. Replacing the ladders by these resistances, the Kirchhoff equations at the four inner
nodes `A''`, `M₁`, `M₂`, `C''` form a small linear system, which is solved explicitly. The two
ladders of the first kind have resistance `r₁ = 480 m₁ / m₂`, those of the second kind
`r₂ = 480 m₂ / m₁`, so that `r₁ r₂ = 480²`; for this reason the part of the bridge between `A''`
and `C''` has resistance exactly `480`.
-/

namespace BridgeWheatstone
open BridgeCut

section General

variable {α β : Type} [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] in
theorem mem_nodeSet {E : Net α} {x : α} : x ∈ nodeSet E ↔ ∃ e ∈ E, e.1 = x ∨ e.2.1 = x :=
  Iff.rfl

theorem current_zero (φ : α → ℝ) (x : α) : current (0 : Net α) φ x = 0 := by
  unfold current
  rw [Multiset.map_zero, Multiset.sum_zero]

/-- The current of a network with one more edge. -/
theorem current_cons (e : α × α × ℕ) (E : Net α) (φ : α → ℝ) (x : α) :
    current (e ::ₘ E) φ x = ((if e.1 = x then (φ x - φ e.2.1) / (e.2.2 : ℝ) else 0) +
      (if e.2.1 = x then (φ x - φ e.1) / (e.2.2 : ℝ) else 0)) + current E φ x := by
  unfold current
  rw [Multiset.map_cons, Multiset.sum_cons]

/-- The current of a network with a single edge. -/
theorem current_singleton (e : α × α × ℕ) (φ : α → ℝ) (x : α) :
    current ({e} : Net α) φ x = (if e.1 = x then (φ x - φ e.2.1) / (e.2.2 : ℝ) else 0) +
      (if e.2.1 = x then (φ x - φ e.1) / (e.2.2 : ℝ) else 0) := by
  unfold current
  rw [Multiset.map_singleton, Multiset.sum_singleton]

/-- Currents add when networks are put side by side. -/
theorem current_add (E F : Net α) (φ : α → ℝ) (x : α) :
    current (E + F) φ x = current E φ x + current F φ x := by
  unfold current
  rw [Multiset.map_add, Multiset.sum_add]

theorem current_sum4 (E : Fin 4 → Net α) (φ : α → ℝ) (x : α) :
    current (∑ i, E i) φ x = ∑ i, current (E i) φ x := by
  simp only [Fin.sum_univ_four, current_add]

/-- No current leaves a point that is not a node of the network. -/
theorem current_of_not_mem {E : Net α} {y : α} (hy : y ∉ nodeSet E) (φ : α → ℝ) :
    current E φ y = 0 := by
  unfold current
  apply Multiset.sum_eq_zero
  intro t ht
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 ht
  have h1 : e.1 ≠ y := fun h => hy (mem_nodeSet.2 ⟨e, he, Or.inl h⟩)
  have h2 : e.2.1 ≠ y := fun h => hy (mem_nodeSet.2 ⟨e, he, Or.inr h⟩)
  simp [h1, h2]

/-- A potential that takes the same value at the two ends of every edge carries no current. -/
theorem current_const {E : Net α} {φ : α → ℝ} (h : ∀ e ∈ E, φ e.1 = φ e.2.1) (x : α) :
    current E φ x = 0 := by
  unfold current
  apply Multiset.sum_eq_zero
  intro t ht
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 ht
  have h' := h e he
  have k1 : (if e.1 = x then (φ x - φ e.2.1) / (e.2.2 : ℝ) else 0) = 0 := by
    split_ifs with h1
    · rw [← h1, h', sub_self, zero_div]
    · rfl
  have k2 : (if e.2.1 = x then (φ x - φ e.1) / (e.2.2 : ℝ) else 0) = 0 := by
    split_ifs with h2
    · rw [← h2, h', sub_self, zero_div]
    · rfl
  simp only [k1, k2, add_zero]

/-- Renaming the nodes does not change the current, as long as the renaming does not identify
the node in question with another node of the network. -/
theorem current_map (f : β → α) (E : Net β) (φ : α → ℝ) (y : β)
    (h : ∀ e ∈ E, (f e.1 = f y ↔ e.1 = y) ∧ (f e.2.1 = f y ↔ e.2.1 = y)) :
    current (E.map (mapEdge f)) φ (f y) = current E (φ ∘ f) y := by
  unfold current
  rw [Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro e he
  obtain ⟨h1, h2⟩ := h e he
  simp only [Function.comp_apply, mapEdge, h1, h2]

omit [DecidableEq β] in
/-- After a renaming, no current leaves a point outside the image of the renaming. -/
theorem current_map_of_ne (f : β → α) (E : Net β) (φ : α → ℝ) (z : α) (h : ∀ x, f x ≠ z) :
    current (E.map (mapEdge f)) φ z = 0 := by
  unfold current
  apply Multiset.sum_eq_zero
  intro t ht
  obtain ⟨e', he', rfl⟩ := Multiset.mem_map.1 ht
  obtain ⟨e, -, rfl⟩ := Multiset.mem_map.1 he'
  simp [mapEdge, h]

omit [DecidableEq α] [DecidableEq β] in
theorem netAdj_map (f : β → α) {E : Net β} {x y : β} (h : netAdj E x y) :
    netAdj (E.map (mapEdge f)) (f x) (f y) := by
  obtain ⟨e, he, hxy⟩ := h
  refine ⟨mapEdge f e, Multiset.mem_map_of_mem _ he, ?_⟩
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by simp [mapEdge, h1], by simp [mapEdge, h2]⟩
  · exact Or.inr ⟨by simp [mapEdge, h1], by simp [mapEdge, h2]⟩

omit [DecidableEq α] in
theorem netAdj_mono {E F : Net α} (hEF : ∀ e ∈ E, e ∈ F) {x y : α} (h : netAdj E x y) :
    netAdj F x y := by
  obtain ⟨e, he, hxy⟩ := h
  exact ⟨e, hEF e he, hxy⟩

/-- In a network with a nonzero resistance between `a` and `c` in which every edge can be
reached from `a`, the node `c` can be reached from `a`. Otherwise the potential equal to `1` at
`c` and `0` elsewhere would carry no current at all, against the nonzero resistance. -/
theorem reach_of_twoTerminal {E : Net α} {a c : α} {R : ℝ} (hac : a ≠ c) (hR : R ≠ 0)
    (hT : IsTwoTerminal E a c R) (hN : NetReach E a) :
    Relation.ReflTransGen (netAdj E) a c := by
  by_cases hc : c ∈ nodeSet E
  · obtain ⟨e, he, h | h⟩ := mem_nodeSet.1 hc
    · rw [← h]
      exact hN e he
    · rw [← h]
      exact (hN e he).tail ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
  · exfalso
    let ψ : α → ℝ := fun x => if x = c then 1 else 0
    have hψ : ∀ e ∈ E, ψ e.1 = ψ e.2.1 := by
      intro e he
      have h1 : e.1 ≠ c := fun h => hc (mem_nodeSet.2 ⟨e, he, Or.inl h⟩)
      have h2 : e.2.1 ≠ c := fun h => hc (mem_nodeSet.2 ⟨e, he, Or.inr h⟩)
      simp [ψ, h1, h2]
    obtain ⟨h1, -⟩ := hT ψ (fun x _ _ => current_const hψ x)
    rw [current_const hψ a] at h1
    have hd : ψ a - ψ c = -1 := by simp [ψ, hac]
    rw [hd] at h1
    rcases div_eq_zero_iff.1 h1.symm with h | h
    · norm_num at h
    · exact hR h

end General

/-! ## The bridge -/

/-- The three edges of the bridge outside the ladders: `γ_A`, `γ_C` and the middle path. -/
def outerNet (s₁ s₂ : ℕ) : Net BNode :=
  (Sum.inl 0, Sum.inl 2, s₁) ::ₘ (Sum.inl 3, Sum.inl 1, s₂) ::ₘ (Sum.inl 5, Sum.inl 4, 480) ::ₘ 0

theorem bridgeIdx_eq (s₁ s₂ : ℕ) (st : Fin 4 → List Step) :
    bridgeIdx s₁ s₂ st =
      outerNet s₁ s₂ + ∑ i, (ladderNet 0 (st i)).map (mapEdge (pairNode i)) := by
  unfold bridgeIdx outerNet
  simp only [Multiset.cons_add, zero_add]

theorem current_bridge_split (s₁ s₂ : ℕ) (st : Fin 4 → List Step) (Φ : BNode → ℝ) (y : BNode) :
    current (bridgeIdx s₁ s₂ st) Φ y = current (outerNet s₁ s₂) Φ y +
      ∑ i, current ((ladderNet 0 (st i)).map (mapEdge (pairNode i))) Φ y := by
  rw [bridgeIdx_eq, current_add, current_sum4]

theorem inr_not_mem_outer (s₁ s₂ : ℕ) (z : Fin 4 × ℕ × Bool) :
    (Sum.inr z : BNode) ∉ nodeSet (outerNet s₁ s₂) := by
  intro h
  obtain ⟨e, he, h⟩ := mem_nodeSet.1 h
  simp only [outerNet, Multiset.mem_cons, Multiset.notMem_zero, or_false] at he
  rcases he with rfl | rfl | rfl <;> simp at h

theorem pairNode_zero_false (i : Fin 4) : pairNode i (0, false) = Sum.inl (ladderEnds i).1 := by
  simp [pairNode]

theorem pairNode_zero_true (i : Fin 4) : pairNode i (0, true) = Sum.inl (ladderEnds i).2 := by
  simp [pairNode]

theorem pairNode_of_ne (i : Fin 4) {k : ℕ} (hk : k ≠ 0) (b : Bool) :
    pairNode i (k, b) = Sum.inr (i, k, b) := by
  simp [pairNode, hk]

theorem ladderEnds_ne (i : Fin 4) : (ladderEnds i).1 ≠ (ladderEnds i).2 := by
  fin_cases i <;> decide

/-- The nodes of a ladder are placed at distinct nodes of the bridge. -/
theorem pairNode_injective (i : Fin 4) : Function.Injective (pairNode i) := by
  rintro ⟨k, b⟩ ⟨k', b'⟩ h
  by_cases hk : k = 0 <;> by_cases hk' : k' = 0
  · subst hk
    subst hk'
    cases b <;> cases b'
    · rfl
    · rw [pairNode_zero_false, pairNode_zero_true] at h
      exact absurd (Sum.inl.inj h) (ladderEnds_ne i)
    · rw [pairNode_zero_false, pairNode_zero_true] at h
      exact absurd (Sum.inl.inj h).symm (ladderEnds_ne i)
    · rfl
  · subst hk
    rw [pairNode_of_ne i hk' b'] at h
    cases b
    · rw [pairNode_zero_false] at h
      exact absurd h Sum.inl_ne_inr
    · rw [pairNode_zero_true] at h
      exact absurd h Sum.inl_ne_inr
  · subst hk'
    rw [pairNode_of_ne i hk b] at h
    cases b'
    · rw [pairNode_zero_false] at h
      exact absurd h.symm Sum.inl_ne_inr
    · rw [pairNode_zero_true] at h
      exact absurd h.symm Sum.inl_ne_inr
  · rw [pairNode_of_ne i hk b, pairNode_of_ne i hk' b'] at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    rfl

/-- Seen from the outer nodes of the bridge, a ladder of resistance `R` whose inner nodes are in
equilibrium acts as one edge of resistance `R` between its two end nodes. -/
theorem ladder_current_inl (i : Fin 4) (E : Net (ℕ × Bool)) (Φ : BNode → ℝ) (R : ℝ)
    (hE : ∀ x, x ≠ (0, false) → x ≠ (0, true) → current E (Φ ∘ pairNode i) x = 0)
    (hT : IsTwoTerminal E (0, false) (0, true) R) (j : Fin 6) :
    current (E.map (mapEdge (pairNode i))) Φ (Sum.inl j) =
      (if j = (ladderEnds i).1 then
        (Φ (Sum.inl (ladderEnds i).1) - Φ (Sum.inl (ladderEnds i).2)) / R else 0) +
      (if j = (ladderEnds i).2 then
        (Φ (Sum.inl (ladderEnds i).2) - Φ (Sum.inl (ladderEnds i).1)) / R else 0) := by
  have hne := ladderEnds_ne i
  obtain ⟨h1, h2⟩ := hT (Φ ∘ pairNode i) hE
  have hinj := pairNode_injective i
  have hmap : ∀ y, current (E.map (mapEdge (pairNode i))) Φ (pairNode i y) =
      current E (Φ ∘ pairNode i) y :=
    fun y => current_map _ _ _ _ (fun e _ => ⟨hinj.eq_iff, hinj.eq_iff⟩)
  by_cases hj1 : j = (ladderEnds i).1
  · subst hj1
    rw [if_pos rfl, if_neg hne, add_zero, ← pairNode_zero_false, ← pairNode_zero_true, hmap, h1]
    rfl
  · by_cases hj2 : j = (ladderEnds i).2
    · subst hj2
      rw [if_neg (Ne.symm hne), if_pos rfl, zero_add, ← pairNode_zero_false,
        ← pairNode_zero_true, hmap, h2]
      rfl
    · rw [if_neg hj1, if_neg hj2, add_zero]
      apply current_map_of_ne
      intro x hx
      unfold pairNode at hx
      by_cases h0 : x.1 = 0
      · rw [if_pos h0] at hx
        have hx' := Sum.inl.inj hx
        cases hb : x.2
        · rw [hb] at hx'
          exact hj1 (by simpa using hx'.symm)
        · rw [hb] at hx'
          exact hj2 (by simpa using hx'.symm)
      · rw [if_neg h0] at hx
        exact Sum.inr_ne_inl hx

/-- Every edge of the bridge can be reached from `A_K`. -/
theorem bridge_reach (s₁ s₂ : ℕ) (st : Fin 4 → List Step)
    (hrung : ∀ i, Relation.ReflTransGen (netAdj (ladderNet 0 (st i))) (0, false) (0, true))
    (hN : ∀ i, NetReach (ladderNet 0 (st i)) (0, false)) :
    NetReach (bridgeIdx s₁ s₂ st) (Sum.inl 0) := by
  have hsub : ∀ i, ∀ e ∈ (ladderNet 0 (st i)).map (mapEdge (pairNode i)),
      e ∈ bridgeIdx s₁ s₂ st := by
    intro i e he
    rw [bridgeIdx_eq]
    exact Multiset.mem_add.2 (Or.inr (Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, he⟩))
  have hlift : ∀ i (x y : ℕ × Bool), Relation.ReflTransGen (netAdj (ladderNet 0 (st i))) x y →
      Relation.ReflTransGen (netAdj (bridgeIdx s₁ s₂ st)) (pairNode i x) (pairNode i y) :=
    fun i x y h => Relation.ReflTransGen.lift (pairNode i)
      (fun a b hab => netAdj_mono (hsub i) (netAdj_map (pairNode i) hab)) x y h
  have hends : ∀ i, Relation.ReflTransGen (netAdj (bridgeIdx s₁ s₂ st))
      (Sum.inl (ladderEnds i).1) (Sum.inl (ladderEnds i).2) := by
    intro i
    have h := hlift i _ _ (hrung i)
    rwa [pairNode_zero_false, pairNode_zero_true] at h
  have r2 : Relation.ReflTransGen (netAdj (bridgeIdx s₁ s₂ st)) (Sum.inl 0) (Sum.inl 2) :=
    Relation.ReflTransGen.single
      ⟨(Sum.inl 0, Sum.inl 2, s₁), by simp [bridgeIdx], Or.inl ⟨rfl, rfl⟩⟩
  have r4 : Relation.ReflTransGen (netAdj (bridgeIdx s₁ s₂ st)) (Sum.inl 0) (Sum.inl 4) :=
    r2.trans (hends 0)
  have r5 : Relation.ReflTransGen (netAdj (bridgeIdx s₁ s₂ st)) (Sum.inl 0) (Sum.inl 5) :=
    r2.trans (hends 2)
  have r3 : Relation.ReflTransGen (netAdj (bridgeIdx s₁ s₂ st)) (Sum.inl 0) (Sum.inl 3) :=
    r5.trans (hends 1)
  have hstart : ∀ i, Relation.ReflTransGen (netAdj (bridgeIdx s₁ s₂ st)) (Sum.inl 0)
      (Sum.inl (ladderEnds i).1) := by
    intro i
    fin_cases i
    · exact r2
    · exact r5
    · exact r2
    · exact r4
  intro e he
  rw [bridgeIdx_eq] at he
  rcases Multiset.mem_add.1 he with ho | hl
  · simp only [outerNet, Multiset.mem_cons, Multiset.notMem_zero, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact r3
    · exact r5
  · obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hl
    obtain ⟨e', he', rfl⟩ := Multiset.mem_map.1 hi
    have h := hlift i _ _ (hN i e' he')
    rw [pairNode_zero_false] at h
    exact (hstart i).trans h

/-- The Kirchhoff equations of the bridge with the ladders replaced by single resistances
`r₁ = 480 M₁ / M₂` and `r₂ = 480 / (M₁ / M₂)`, and their solution. The potentials are `x₀` at
`A_K`, `x₁` at `C_K`, `x₂` at `A''`, `x₃` at `C''`, `x₄` at `M₁`, `x₅` at `M₂`. -/
theorem kirchhoff (M1 M2 S1 S2 x0 x1 x2 x3 x4 x5 : ℝ) (hM1 : 0 < M1) (hM2 : 0 < M2)
    (hS1 : 0 < S1) (hS2 : 0 < S2)
    (EA : (x2 - x0) / S1 + (x2 - x4) / (480 * (M1 / M2)) + (x2 - x5) / (480 / (M1 / M2)) = 0)
    (EC : (x3 - x1) / S2 + (x3 - x5) / (480 * (M1 / M2)) + (x3 - x4) / (480 / (M1 / M2)) = 0)
    (E4 : (x4 - x5) / 480 + (x4 - x2) / (480 * (M1 / M2)) + (x4 - x3) / (480 / (M1 / M2)) = 0)
    (E5 : (x5 - x4) / 480 + (x5 - x3) / (480 * (M1 / M2)) + (x5 - x2) / (480 / (M1 / M2)) = 0) :
    x4 - x2 = M1 / (M1 + M2) * (x3 - x2) ∧
    (S1 + 480 + S2) * (x3 - x2) = 480 * (x1 - x0) ∧
    (S1 + 480 + S2) * (x2 - x0) = S1 * (x1 - x0) ∧
    (x0 - x2) / S1 = (x0 - x1) / (S1 + 480 + S2) ∧
    (x1 - x3) / S2 = (x1 - x0) / (S1 + 480 + S2) := by
  have hM1' := hM1.ne'
  have hM2' := hM2.ne'
  have hS1' := hS1.ne'
  have hS2' := hS2.ne'
  have F4 : M1 * M2 * (x4 - x5) + M2 ^ 2 * (x4 - x2) + M1 ^ 2 * (x4 - x3) =
      480 * M1 * M2 * ((x4 - x5) / 480 + (x4 - x2) / (480 * (M1 / M2)) +
        (x4 - x3) / (480 / (M1 / M2))) := by
    field_simp
  rw [E4, mul_zero] at F4
  have F5 : M1 * M2 * (x5 - x4) + M2 ^ 2 * (x5 - x3) + M1 ^ 2 * (x5 - x2) =
      480 * M1 * M2 * ((x5 - x4) / 480 + (x5 - x3) / (480 * (M1 / M2)) +
        (x5 - x2) / (480 / (M1 / M2))) := by
    field_simp
  rw [E5, mul_zero] at F5
  have FA : 480 * M1 * M2 * (x2 - x0) + S1 * M2 ^ 2 * (x2 - x4) + S1 * M1 ^ 2 * (x2 - x5) =
      480 * M1 * M2 * S1 * ((x2 - x0) / S1 + (x2 - x4) / (480 * (M1 / M2)) +
        (x2 - x5) / (480 / (M1 / M2))) := by
    field_simp
  rw [EA, mul_zero] at FA
  have FC : 480 * M1 * M2 * (x3 - x1) + S2 * M2 ^ 2 * (x3 - x5) + S2 * M1 ^ 2 * (x3 - x4) =
      480 * M1 * M2 * S2 * ((x3 - x1) / S2 + (x3 - x5) / (480 * (M1 / M2)) +
        (x3 - x4) / (480 / (M1 / M2))) := by
    field_simp
  rw [EC, mul_zero] at FC
  have hsq : M1 ^ 2 + M2 ^ 2 ≠ 0 := by positivity
  have hsum : x4 + x5 = x2 + x3 := by
    have h : (M1 ^ 2 + M2 ^ 2) * (x4 + x5 - x2 - x3) = 0 := by linear_combination F4 + F5
    have h' := (mul_eq_zero.1 h).resolve_left hsq
    linear_combination h'
  have hMs : M1 + M2 ≠ 0 := by positivity
  have hx4 : (M1 + M2) * x4 = M2 * x2 + M1 * x3 := by
    have h : (M1 + M2) * ((M1 + M2) * x4 - M2 * x2 - M1 * x3) = 0 := by
      linear_combination F4 + M1 * M2 * hsum
    have h' := (mul_eq_zero.1 h).resolve_left hMs
    linear_combination h'
  have hx5 : (M1 + M2) * x5 = M1 * x2 + M2 * x3 := by
    linear_combination (M1 + M2) * hsum - hx4
  have hMM : M1 * M2 * (M1 + M2) ≠ 0 := by positivity
  have hA : 480 * (x2 - x0) = S1 * (x3 - x2) := by
    have h : M1 * M2 * (M1 + M2) * (480 * (x2 - x0) - S1 * (x3 - x2)) = 0 := by
      linear_combination (M1 + M2) * FA + S1 * M2 ^ 2 * hx4 + S1 * M1 ^ 2 * hx5
    have h' := (mul_eq_zero.1 h).resolve_left hMM
    linear_combination h'
  have hC : 480 * (x1 - x3) = S2 * (x3 - x2) := by
    have h : M1 * M2 * (M1 + M2) * (480 * (x1 - x3) - S2 * (x3 - x2)) = 0 := by
      linear_combination -(M1 + M2) * FC - S2 * M2 ^ 2 * hx5 - S2 * M1 ^ 2 * hx4
    have h' := (mul_eq_zero.1 h).resolve_left hMM
    linear_combination h'
  have hR : S1 + 480 + S2 ≠ 0 := by positivity
  have c2 : (S1 + 480 + S2) * (x3 - x2) = 480 * (x1 - x0) := by
    linear_combination -hA - hC
  have c3 : (S1 + 480 + S2) * (x2 - x0) = S1 * (x1 - x0) := by
    linear_combination ((S1 + 480 + S2) / 480) * hA + (S1 / 480) * c2
  refine ⟨?_, c2, c3, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hMs]
    linear_combination hx4
  · rw [div_eq_div_iff hS1' hR]
    linear_combination -c3
  · rw [div_eq_div_iff hS2' hR]
    linear_combination -c2 - c3

/-- The bridge with abstract nodes: if the potential `Φ` is in equilibrium away from `A_K` and
`C_K`, the currents at `A_K` and `C_K` are those of a single resistance `s₁ + 480 + s₂`, and the
potentials at the inner nodes satisfy the three relations of the bridge. -/
theorem core (m₁ m₂ s₁ s₂ : ℕ) (st : Fin 4 → List Step) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hlad : ∀ i, IsTwoTerminal (ladderNet 0 (st i)) (0, false) (0, true)
        (if ladderSeries i then 480 * ((m₁ : ℝ) / m₂) else 480 / ((m₁ : ℝ) / m₂)))
    (Φ : BNode → ℝ)
    (hΦ : ∀ y, y ≠ Sum.inl 0 → y ≠ Sum.inl 1 → current (bridgeIdx s₁ s₂ st) Φ y = 0) :
    current (bridgeIdx s₁ s₂ st) Φ (Sum.inl 0) =
        (Φ (Sum.inl 0) - Φ (Sum.inl 1)) / ((s₁ + 480 + s₂ : ℕ) : ℝ) ∧
      current (bridgeIdx s₁ s₂ st) Φ (Sum.inl 1) =
        (Φ (Sum.inl 1) - Φ (Sum.inl 0)) / ((s₁ + 480 + s₂ : ℕ) : ℝ) ∧
      Φ (Sum.inl 4) - Φ (Sum.inl 2) =
        (m₁ : ℝ) / ((m₁ : ℝ) + m₂) * (Φ (Sum.inl 3) - Φ (Sum.inl 2)) ∧
      ((s₁ + 480 + s₂ : ℕ) : ℝ) * (Φ (Sum.inl 3) - Φ (Sum.inl 2)) =
        480 * (Φ (Sum.inl 1) - Φ (Sum.inl 0)) ∧
      ((s₁ + 480 + s₂ : ℕ) : ℝ) * (Φ (Sum.inl 2) - Φ (Sum.inl 0)) =
        (s₁ : ℝ) * (Φ (Sum.inl 1) - Φ (Sum.inl 0)) := by
  -- the ladders are in equilibrium at their inner nodes
  have hL : ∀ i, ∀ x : ℕ × Bool, x ≠ (0, false) → x ≠ (0, true) →
      current (ladderNet 0 (st i)) (Φ ∘ pairNode i) x = 0 := by
    intro i x hx1 hx2
    obtain ⟨k, b⟩ := x
    have hk : k ≠ 0 := by
      rintro rfl
      cases b
      · exact hx1 rfl
      · exact hx2 rfl
    have key := hΦ (Sum.inr (i, k, b)) Sum.inr_ne_inl Sum.inr_ne_inl
    rw [current_bridge_split, current_of_not_mem (inr_not_mem_outer s₁ s₂ _), zero_add,
      Finset.sum_eq_single i] at key
    · rw [← pairNode_of_ne i hk b, current_map _ _ _ _
        (fun e _ => ⟨(pairNode_injective i).eq_iff, (pairNode_injective i).eq_iff⟩)] at key
      exact key
    · intro j _ hj
      apply current_map_of_ne
      intro x hx
      unfold pairNode at hx
      by_cases h0 : x.1 = 0
      · rw [if_pos h0] at hx
        exact Sum.inl_ne_inr hx
      · rw [if_neg h0] at hx
        simp only [Sum.inr.injEq, Prod.mk.injEq] at hx
        exact hj hx.1
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hlc := fun i j => ladder_current_inl i _ Φ _ (hL i) (hlad i) j
  have hsplit := current_bridge_split s₁ s₂ st Φ
  have EA := hΦ (Sum.inl 2) (by decide) (by decide)
  have EC := hΦ (Sum.inl 3) (by decide) (by decide)
  have E4 := hΦ (Sum.inl 4) (by decide) (by decide)
  have E5 := hΦ (Sum.inl 5) (by decide) (by decide)
  simp only [hsplit, Fin.sum_univ_four, hlc] at EA EC E4 E5
  simp [outerNet, current_cons, current_singleton, ladderEnds, ladderSeries] at EA EC E4 E5
  have h0 : current (bridgeIdx s₁ s₂ st) Φ (Sum.inl 0) =
      (Φ (Sum.inl 0) - Φ (Sum.inl 2)) / s₁ := by
    simp only [hsplit, Fin.sum_univ_four, hlc]
    simp [outerNet, current_cons, current_singleton, ladderEnds]
  have h1 : current (bridgeIdx s₁ s₂ st) Φ (Sum.inl 1) =
      (Φ (Sum.inl 1) - Φ (Sum.inl 3)) / s₂ := by
    simp only [hsplit, Fin.sum_univ_four, hlc]
    simp [outerNet, current_cons, current_singleton, ladderEnds]
  have hM1 : (0 : ℝ) < m₁ := by exact_mod_cast hm₁
  have hM2 : (0 : ℝ) < m₂ := by exact_mod_cast hm₂
  have hS1 : (0 : ℝ) < s₁ := by exact_mod_cast hs₁
  have hS2 : (0 : ℝ) < s₂ := by exact_mod_cast hs₂
  obtain ⟨k1, k2, k3, k4, k5⟩ := kirchhoff (m₁ : ℝ) m₂ s₁ s₂ (Φ (Sum.inl 0)) (Φ (Sum.inl 1))
    (Φ (Sum.inl 2)) (Φ (Sum.inl 3)) (Φ (Sum.inl 4)) (Φ (Sum.inl 5)) hM1 hM2 hS1 hS2
    (by linear_combination EA) (by linear_combination EC) (by linear_combination E4)
    (by linear_combination E5)
  have hR : ((s₁ + 480 + s₂ : ℕ) : ℝ) = (s₁ : ℝ) + 480 + s₂ := by norm_num
  rw [h0, h1, hR]
  exact ⟨k4, k5, k1, k2, k3⟩

end BridgeWheatstone

namespace BridgeCut
open BridgeWheatstone

/-- **The folded Wheatstone bridge.** If the four ladders have resistances `480 m₁ / m₂` and
`480 m₂ / m₁` and the nodes of the bridge are placed at distinct points, then the bridge has
resistance `s₁ + 480 + s₂` between `A_K` and `C_K`, every edge can be reached from `A_K`, and
every potential in equilibrium away from `A_K` and `C_K` satisfies the three relations of the
bridge: `M₁` divides `A''C''` in the ratio `m₁ : m₂`, and the drops along `γ_A`, the centre and
`γ_C` are proportional to `s₁`, `480`, `s₂`. -/
theorem wheatstonePart_holds : WheatstonePart := by
  intro α _ pos m₁ m₂ s₁ s₂ st hm₁ hm₂ hs₁ hs₂ hinj hlad
  have mem0 : (Sum.inl 0 : BNode) ∈ nodeSet (bridgeIdx s₁ s₂ st) :=
    mem_nodeSet.2 ⟨(Sum.inl 0, Sum.inl 2, s₁), by simp [bridgeIdx], Or.inl rfl⟩
  have mem1 : (Sum.inl 1 : BNode) ∈ nodeSet (bridgeIdx s₁ s₂ st) :=
    mem_nodeSet.2 ⟨(Sum.inl 3, Sum.inl 1, s₂), by simp [bridgeIdx], Or.inr rfl⟩
  have hcm : ∀ y ∈ nodeSet (bridgeIdx s₁ s₂ st), ∀ φ : α → ℝ,
      current (bridgeNet pos s₁ s₂ st) φ (pos y) = current (bridgeIdx s₁ s₂ st) (φ ∘ pos) y := by
    intro y hy φ
    apply current_map
    intro e he
    have h1 : e.1 ∈ nodeSet (bridgeIdx s₁ s₂ st) := mem_nodeSet.2 ⟨e, he, Or.inl rfl⟩
    have h2 : e.2.1 ∈ nodeSet (bridgeIdx s₁ s₂ st) := mem_nodeSet.2 ⟨e, he, Or.inr rfl⟩
    exact ⟨hinj.eq_iff h1 hy, hinj.eq_iff h2 hy⟩
  have hpull : ∀ φ : α → ℝ, (∀ x, x ≠ pos (.inl 0) → x ≠ pos (.inl 1) →
      current (bridgeNet pos s₁ s₂ st) φ x = 0) →
      ∀ y, y ≠ Sum.inl 0 → y ≠ Sum.inl 1 → current (bridgeIdx s₁ s₂ st) (φ ∘ pos) y = 0 := by
    intro φ hφ y hy0 hy1
    by_cases hy : y ∈ nodeSet (bridgeIdx s₁ s₂ st)
    · rw [← hcm y hy]
      exact hφ (pos y) (fun h => hy0 (hinj hy mem0 h)) (fun h => hy1 (hinj hy mem1 h))
    · exact current_of_not_mem hy _
  have hMR : ∀ i, (if ladderSeries i then 480 * ((m₁ : ℝ) / m₂) else 480 / ((m₁ : ℝ) / m₂))
      ≠ 0 := by
    have hq : (m₁ : ℝ) / m₂ ≠ 0 :=
      div_ne_zero (by exact_mod_cast hm₁.ne') (by exact_mod_cast hm₂.ne')
    intro i
    split_ifs
    · exact mul_ne_zero (by norm_num) hq
    · exact div_ne_zero (by norm_num) hq
  refine ⟨?_, ?_, ?_⟩
  · intro φ hφ
    obtain ⟨c0, c1, -, -, -⟩ :=
      core m₁ m₂ s₁ s₂ st hm₁ hm₂ hs₁ hs₂ (fun i => (hlad i).1) (φ ∘ pos) (hpull φ hφ)
    rw [hcm _ mem0, hcm _ mem1]
    exact ⟨c0, c1⟩
  · have hrung : ∀ i, Relation.ReflTransGen (netAdj (ladderNet 0 (st i))) (0, false) (0, true) :=
      fun i => reach_of_twoTerminal (by decide) (hMR i) (hlad i).1 (hlad i).2
    have hB := bridge_reach s₁ s₂ st hrung (fun i => (hlad i).2)
    intro e he
    obtain ⟨e', he', rfl⟩ := Multiset.mem_map.1 he
    exact Relation.ReflTransGen.lift pos (fun a b h => netAdj_map pos h) _ _ (hB e' he')
  · intro φ hφ
    obtain ⟨-, -, c2, c3, c4⟩ :=
      core m₁ m₂ s₁ s₂ st hm₁ hm₂ hs₁ hs₂ (fun i => (hlad i).1) (φ ∘ pos) (hpull φ hφ)
    exact ⟨c2, c3, c4⟩

end BridgeCut

end IntegerRigidity
