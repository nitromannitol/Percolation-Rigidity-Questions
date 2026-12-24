/-
The ladder of the digits in one box of the folded bridge: one cube of the path of cubes per pair of
digits, each cube carrying a standard cube solution moved into place by a symmetry of the cube. The
result is about Problem 1.4.

A vertex of the ladder is either deep inside one cube, at distance at least two from all its faces,
or in the doorway between two consecutive cubes, within one step of their common face. These two
kinds of vertex, for different cubes, never coincide, which gives the disjointness.
-/
import IntegerRigidity.BridgeCubes
import IntegerRigidity.BridgeGeometry

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BridgePaths

open IntegerRigidity BridgeCut LatticeProb.Percolation

variable {d : ℕ}

/-! ### Deep points and doorways -/

/-- At distance at least two from every face of the cube with lowest corner `b`. -/
def Deep (b v : Vertex d) : Prop := ∀ i, b i + 2 ≤ v i ∧ v i ≤ b i + 118

/-- Within one step of the common face of the neighbouring cubes `b` and `b'`, and at distance at
least two from all other faces. -/
def Door (b b' v : Vertex d) : Prop :=
  ∃ x : Fin d, (∀ i, i ≠ x → b' i = b i ∧ b i + 2 ≤ v i ∧ v i ≤ b i + 118) ∧
    ((b' x = b x + 120 ∧ b x + 119 ≤ v x ∧ v x ≤ b x + 121) ∨
      (b' x = b x - 120 ∧ b x - 1 ≤ v x ∧ v x ≤ b x + 1))

/-- The two lowest corners differ by multiples of the side. -/
def Aligned (a b : Vertex d) : Prop := ∀ i, (120 : ℤ) ∣ b i - a i

lemma deep_unique {a b v : Vertex d} (h : Aligned a b) (ha : Deep a v) (hb : Deep b v) :
    a = b := by
  funext i
  have := h i
  have := ha i
  have := hb i
  omega

lemma deep_not_door {a b b' v : Vertex d} (h : Aligned a b) (ha : Deep a v) (hb : Door b b' v) :
    False := by
  obtain ⟨x, -, hx⟩ := hb
  have := h x
  have := ha x
  omega

lemma door_door {a a' b b' v : Vertex d} (h : Aligned a b) (ha : Door a a' v)
    (hb : Door b b' v) : a = b ∨ a = b' := by
  obtain ⟨x, hx, hxa⟩ := ha
  obtain ⟨y, hy, hyb⟩ := hb
  have hxy : x = y := by
    by_contra hne
    have := h x
    have := hy x hne
    omega
  subst y
  have hoff : ∀ i, i ≠ x → a i = b i ∧ a i = b' i := by
    intro i hi
    have := h i
    have := hx i hi
    have := hy i hi
    omega
  have := h x
  have hcase : a x = b x ∨ a x = b' x := by omega
  rcases hcase with e | e
  · left
    funext i
    by_cases hi : i = x
    · rw [hi]; exact e
    · exact (hoff i hi).1
  · right
    funext i
    by_cases hi : i = x
    · rw [hi]; exact e
    · exact (hoff i hi).2

/-! ### Neighbouring cubes -/

/-- The cube next to `a` in the direction `η` of the axis `x`. -/
def move (a : Vertex d) (x : Fin d) (η : ℤ) : Vertex d :=
  fun i => a i + (if i = x then 120 * η else 0)

lemma cubeStep_move {a b : Vertex d} (h : CubeStep a b) :
    ∃ (x : Fin d) (η : ℤ), (η = 1 ∨ η = -1) ∧ b = move a x η := by
  obtain ⟨k, hk, h | h⟩ := h
  · refine ⟨⟨k, hk⟩, 1, Or.inl rfl, ?_⟩
    funext i
    simp only [h, move, eVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.ext_iff]
    split_ifs <;> omega
  · refine ⟨⟨k, hk⟩, -1, Or.inr rfl, ?_⟩
    funext i
    simp only [h, move, eVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.ext_iff]
    split_ifs <;> omega

lemma aligned_step {a b c : Vertex d} (h : Aligned a b) (hs : CubeStep b c) : Aligned a c := by
  obtain ⟨x, η, -, rfl⟩ := cubeStep_move hs
  intro i
  have := h i
  simp only [move]
  split_ifs <;> omega

lemma aligned_chain {z : List (Vertex d)} (hch : z.IsChain CubeStep) {a : Vertex d}
    (ha : z.head? = some a) : ∀ b ∈ z, Aligned a b := by
  have key : ∀ (z : List (Vertex d)) (c : Vertex d), (c :: z).IsChain CubeStep →
      Aligned a c → ∀ b ∈ c :: z, Aligned a b := by
    intro z
    induction z with
    | nil =>
      intro c _ hc b hb
      rw [List.mem_singleton] at hb
      exact hb ▸ hc
    | cons e z ih =>
      intro c hch hc b hb
      rw [List.isChain_cons_cons] at hch
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hc
      · exact ih e hch.2 (aligned_step hc hch.1) b hb
  cases z with
  | nil => simp at ha
  | cons c z =>
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    exact key z c hch fun i => by simp

/-! ### Points of a cube given by two of its axes -/

/-- The centre of the cube `a`, moved by `α` along the axis `t` and by `β` along the axis `e`. -/
def mk2 (a : Vertex d) (t : Fin d) (α : ℤ) (e : Fin d) (β : ℤ) : Vertex d :=
  fun i => a i + 60 + (if i = t then α else 0) + (if i = e then β else 0)

lemma mk2_comm (a : Vertex d) (t : Fin d) (α : ℤ) (e : Fin d) (β : ℤ) :
    mk2 a t α e β = mk2 a e β t α := by
  funext i
  simp only [mk2]
  omega

lemma deep_mk2 {a : Vertex d} {t e : Fin d} (h : t ≠ e) {α β : ℤ} (hα : -58 ≤ α ∧ α ≤ 58)
    (hβ : -58 ≤ β ∧ β ≤ 58) : Deep a (mk2 a t α e β) := by
  intro i
  simp only [mk2]
  by_cases h1 : i = t
  · have h2 : i ≠ e := h1 ▸ h
    rw [if_pos h1, if_neg h2]
    omega
  · rw [if_neg h1]
    split_ifs <;> omega

lemma door_mk2 {a : Vertex d} {x y : Fin d} (h : x ≠ y) {η τ β : ℤ} (hη : η = 1 ∨ η = -1)
    (hτ : 1 ≤ τ ∧ τ ≤ 3) (hβ : -12 ≤ β ∧ β ≤ 12) :
    Door a (move a x η) (mk2 a x (η * (62 - τ)) y β) := by
  refine ⟨x, fun i hi => ?_, ?_⟩
  · simp only [move, mk2, if_neg hi]
    split_ifs <;> omega
  · simp only [move, mk2, if_true, if_neg h]
    rcases hη with rfl | rfl <;> omega

lemma frame2 (a : Vertex d) (π : Equiv.Perm (Fin d)) (ε : Fin d → ℤ) {t e : Fin d} (h : t ≠ e)
    (ht : (π t).val = 0) (he : (π e).val = 1) (x0 x1 : ℤ) :
    cubeMap a π ε (pt d x0 x1 60 60) = mk2 a t (ε t * (x0 - 60)) e (ε e * (x1 - 60)) := by
  funext i
  simp only [cubeMap, mk2]
  by_cases h1 : i = t
  · have h2 : i ≠ e := h1 ▸ h
    rw [if_pos h1, if_neg h2, h1]
    simp [pt, ht]
  by_cases h2 : i = e
  · rw [if_neg h1, if_pos h2, h2]
    simp [pt, he]
  have h3 : (π i).val ≠ 0 := fun h' => h1 (π.injective (Fin.ext (h'.trans ht.symm)))
  have h4 : (π i).val ≠ 1 := fun h' => h2 (π.injective (Fin.ext (h'.trans he.symm)))
  rw [if_neg h1, if_neg h2]
  simp [pt, h3, h4]

lemma frame3 (a : Vertex d) (π : Equiv.Perm (Fin d)) (ε : Fin d → ℤ) {t e f : Fin d} (h : t ≠ e)
    (htf : t ≠ f) (hef : e ≠ f) (ht : (π t).val = 0) (he : (π e).val = 1) (hf : (π f).val = 2)
    (x0 x1 x2 : ℤ) (i : Fin d) :
    cubeMap a π ε (pt d x0 x1 x2 60) i =
      mk2 a t (ε t * (x0 - 60)) e (ε e * (x1 - 60)) i +
        (if i = f then ε f * (x2 - 60) else 0) := by
  simp only [cubeMap, mk2]
  by_cases h1 : i = t
  · have h2 : i ≠ e := h1 ▸ h
    have h3 : i ≠ f := h1 ▸ htf
    rw [if_pos h1, if_neg h2, if_neg h3, h1]
    simp [pt, ht]
  by_cases h2 : i = e
  · have h3 : i ≠ f := h2 ▸ hef
    rw [if_neg h1, if_pos h2, if_neg h3, h2]
    simp [pt, he]
  by_cases h3 : i = f
  · rw [if_neg h1, if_neg h2, if_pos h3, h3]
    simp [pt, hf]
  have h4 : (π i).val ≠ 0 := fun h' => h1 (π.injective (Fin.ext (h'.trans ht.symm)))
  have h5 : (π i).val ≠ 1 := fun h' => h2 (π.injective (Fin.ext (h'.trans he.symm)))
  have h6 : (π i).val ≠ 2 := fun h' => h3 (π.injective (Fin.ext (h'.trans hf.symm)))
  rw [if_neg h1, if_neg h2, if_neg h3]
  simp [pt, h4, h5, h6]

/-- The signs of a symmetry of the cube: `εt` on the axis `t`, `δ` on `e`, `η` on `f`. -/
def signs (t : Fin d) (εt : ℤ) (e : Fin d) (δ : ℤ) (f : Fin d) (η : ℤ) : Fin d → ℤ :=
  fun i => if i = t then εt else if i = e then δ else if i = f then η else 1

lemma signs_unit {t e f : Fin d} {εt δ η : ℤ} (h1 : εt = 1 ∨ εt = -1) (h2 : δ = 1 ∨ δ = -1)
    (h3 : η = 1 ∨ η = -1) (i : Fin d) :
    signs t εt e δ f η i = 1 ∨ signs t εt e δ f η i = -1 := by
  unfold signs
  split_ifs
  exacts [h1, h2, h3, Or.inl rfl]

/-! ### Paths and path systems -/

lemma netOf_cons {p : List (Vertex d)} {x y : Vertex d} (h : IsLatticePath p x y)
    (S : List (List (Vertex d))) : netOf (p :: S) = (x, y, p.length - 1) ::ₘ netOf S := by
  unfold netOf
  rw [List.map_cons, ← Multiset.cons_coe, List.headD_eq_head?_getD, List.getLastD_eq_getLast?,
    h.1, h.2.1]
  rfl

lemma netOf_nil : netOf ([] : List (List (Vertex d))) = 0 := rfl

lemma isEnd_map {p : List (Vertex d)} {v : Vertex d} (f : Vertex d → Vertex d) (h : IsEnd p v) :
    IsEnd (p.map f) (f v) := by
  rcases h with h | h
  · left; rw [List.head?_map, h]; rfl
  · right; rw [List.getLast?_map, h]; rfl

lemma system_map {S : List (List (Vertex d))} (h : IsPathSystem S) (f : Vertex d → Vertex d)
    (hf : Function.Injective f)
    (hA : ∀ x y, (nearestNeighborGraph d).Adj x y → (nearestNeighborGraph d).Adj (f x) (f y)) :
    IsPathSystem (S.map (List.map f)) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨h1, h2, h3⟩ := h.1 q hq
    refine ⟨by simpa using h1, h2.map hf, ?_⟩
    rw [List.isChain_map]
    exact h3.imp hA
  · rw [List.pairwise_map]
    refine h.2.imp fun {p q} hpq v hvp hvq => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hvp
    obtain ⟨y, hy, e⟩ := List.mem_map.1 hvq
    rw [hf e] at hy
    exact ⟨isEnd_map f (hpq x hx hy).1, isEnd_map f (hpq x hx hy).2⟩

lemma system_reverse {p : List (Vertex d)} {S : List (List (Vertex d))}
    (h : IsPathSystem (p :: S)) : IsPathSystem (p.reverse :: S) := by
  have hend : ∀ v, IsEnd p v → IsEnd p.reverse v := by
    rintro v (h | h)
    · right; rw [List.getLast?_reverse]; exact h
    · left; rw [List.head?_reverse]; exact h
  refine ⟨fun q hq => ?_, ?_⟩
  · rcases List.mem_cons.1 hq with e | hq
    · subst q
      obtain ⟨h1, h2, h3⟩ := h.1 p List.mem_cons_self
      refine ⟨by simpa using h1, List.nodup_reverse.2 h2, List.isChain_reverse.2 ?_⟩
      exact h3.imp fun a b hab => hab.symm
    · exact h.1 q (List.mem_cons_of_mem _ hq)
  · rw [List.pairwise_cons]
    have h2 := List.pairwise_cons.1 h.2
    refine ⟨fun q hq v hvp hvq => ?_, h2.2⟩
    have := h2.1 q hq v (List.mem_reverse.1 hvp) hvq
    exact ⟨hend v this.1, this.2⟩

lemma system_swap {p q r : List (Vertex d)} (h : IsPathSystem [p, q, r]) :
    IsPathSystem [p, r, q] := by
  have hperm : List.Perm [p, q, r] [p, r, q] := (List.Perm.swap r q []).cons p
  refine ⟨fun x hx => h.1 x (hperm.mem_iff.2 hx), ?_⟩
  exact (hperm.pairwise_iff fun {a b} hab v hvb hva => (hab v hva hvb).symm).1 h.2

lemma rung_shrink {L : List (ℕ × ℕ)} (hL : CombData L (Set.Icc 1 22) 34) {v : Vertex d}
    (hv : v ∈ rungComb d L) : v ∈ shrink d := by
  rw [rungComb, comb_eq] at hv
  obtain ⟨t, k, e, ht, hk⟩ := mem_gcomb hv
  have hk34 : k ≤ 34 := by
    rcases hk with hk | ⟨s, -, -, hks, hs0⟩
    · omega
    · exact hks.trans (width_bounds hL hs0).2
  intro i
  rw [e]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gP, pt, eVec]
  split_ifs <;> omega

lemma deep_cubeMap (a : Vertex d) (π : Equiv.Perm (Fin d)) {ε : Fin d → ℤ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) {x : Vertex d} (hx : x ∈ shrink d) :
    Deep a (cubeMap a π ε x) := fun i => cubeMap_shrink a π hε hx i

/-! ### One cube with two rails -/

/-- A gadget moved into place. The flag says that the rail from `gP` starts at the second node of
the pair, so that the rails change their roles and the rung is read backwards. -/
lemma gadget_image (hd : 2 ≤ d) (a a' : Vertex d) (π : Equiv.Perm (Fin d)) {ε : Fin d → ℤ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) {P' Q' : Vertex d} {x s : ℕ} {r₁ r₂ : List (Vertex d)}
    (hG : GadgetRails d P' Q' x s r₁ r₂) {L : List (ℕ × ℕ)} (hL : CombData L (Set.Icc 1 22) 34)
    (flag : Bool) (Nf Nt Nf' Nt' : Vertex d)
    (hP : cubeMap a π ε (gP d) = cond flag Nt Nf) (hQ : cubeMap a π ε (gQ d) = cond flag Nf Nt)
    (hP' : cubeMap a π ε P' = cond flag Nt' Nf') (hQ' : cubeMap a π ε Q' = cond flag Nf' Nt')
    (hexit : ∀ τ : ℤ, 1 ≤ τ → τ ≤ 3 → Door a a' (cubeMap a π ε (P' - τ • eVec d x)) ∧
      Door a a' (cubeMap a π ε (Q' - τ • eVec d x))) :
    ∃ Rg Af At : List (Vertex d), IsLatticePath Rg Nf Nt ∧ IsLatticePath Af Nf Nf' ∧
      IsLatticePath At Nt Nt' ∧ IsPathSystem [Rg, Af, At] ∧
      Rg.length = (rungComb d L).length ∧ Af.length + At.length = 480 * s + 2 ∧
      (∀ v ∈ Rg, Deep a v) ∧
      (∀ v, v ∈ Af ∨ v ∈ At → Deep a v ∨ Door a a' v ∨ v = Nf' ∨ v = Nt') := by
  obtain ⟨h1, h2, hlen, hsys, hreg⟩ := hG
  have hinj := cubeMap_injective a π hε
  have hrung := path_cubeMap a π hε (rung_path hd hL)
  have r1 := path_cubeMap a π hε h1
  have r2 := path_cubeMap a π hε h2
  have hS := system_map (hsys L hL) _ hinj (adj_cubeMap a π hε)
  simp only [List.map_cons, List.map_nil] at hS
  have hRgd : ∀ v ∈ (rungComb d L).map (cubeMap a π ε), Deep a v := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
    exact deep_cubeMap a π hε (rung_shrink hL hy)
  have hrails : ∀ v, v ∈ r₁.map (cubeMap a π ε) ∨ v ∈ r₂.map (cubeMap a π ε) →
      Deep a v ∨ Door a a' v ∨ v = cubeMap a π ε P' ∨ v = cubeMap a π ε Q' := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ r₁ ++ r₂, cubeMap a π ε y = v := by
      rcases hv with hv | hv <;> obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
      · exact ⟨y, List.mem_append_left _ hy, rfl⟩
      · exact ⟨y, List.mem_append_right _ hy, rfl⟩
    rcases hreg y hy with h | ⟨τ, h0, h3, h⟩
    · exact Or.inl (deep_cubeMap a π hε h)
    rcases eq_or_lt_of_le h0 with h0 | h0
    · subst h0
      rcases h with rfl | rfl
      · right; right; left; simp
      · right; right; right; simp
    · rcases h with rfl | rfl
      · exact Or.inr (Or.inl (hexit τ (by omega) h3).1)
      · exact Or.inr (Or.inl (hexit τ (by omega) h3).2)
  rw [hP] at r1 hrung
  rw [hQ] at r2 hrung
  rw [hP'] at r1
  rw [hQ'] at r2
  cases flag with
  | false =>
    simp only [cond_false] at r1 r2 hrung hP' hQ'
    refine ⟨_, _, _, hrung, r1, r2, hS, List.length_map _, ?_, hRgd, fun v hv => ?_⟩
    · rw [List.length_map, List.length_map, hlen]
    · rcases hrails v hv with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (h.trans hP')))
      · exact Or.inr (Or.inr (Or.inr (h.trans hQ')))
  | true =>
    simp only [cond_true] at r1 r2 hrung hP' hQ'
    refine ⟨_, _, _, IsPath.reverse (A := (nearestNeighborGraph d).Adj) hrung
      (fun _ _ h => h.symm), r2, r1, system_swap (system_reverse hS),
      by rw [List.length_reverse, List.length_map], ?_,
      fun v hv => hRgd v (List.mem_reverse.1 hv), fun v hv => ?_⟩
    · rw [List.length_map, List.length_map, Nat.add_comm, hlen]
    · rcases hrails v hv.symm with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (h.trans hP')))
      · exact Or.inr (Or.inr (Or.inl (h.trans hQ')))

/-! ### The ladder along the path of cubes -/

/-- The first rung node of the pair held by the cube `a`: travel `εt` along `t`, and `σ` along `e`
points from the first node to the second. -/
def nodeF (a : Vertex d) (t : Fin d) (εt : ℤ) (e : Fin d) (σ : ℤ) : Vertex d :=
  mk2 a t (-58 * εt) e (-12 * σ)

/-- The second rung node. -/
def nodeT (a : Vertex d) (t : Fin d) (εt : ℤ) (e : Fin d) (σ : ℤ) : Vertex d :=
  mk2 a t (-58 * εt) e (12 * σ)

lemma deep_nodes (a : Vertex d) {t e : Fin d} (h : t ≠ e) {εt σ : ℤ} (hε : εt = 1 ∨ εt = -1)
    (hσ : σ = 1 ∨ σ = -1) : Deep a (nodeF a t εt e σ) ∧ Deep a (nodeT a t εt e σ) :=
  ⟨deep_mk2 h (by omega) (by omega), deep_mk2 h (by omega) (by omega)⟩

lemma nodeF_ne_nodeT (a : Vertex d) {t e : Fin d} (h : t ≠ e) (εt : ℤ) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) : nodeF a t εt e σ ≠ nodeT a t εt e σ := by
  intro heq
  have := congrFun heq e
  simp only [nodeF, nodeT, mk2, if_neg h.symm, if_true] at this
  omega

/-- What is built for the digits `γ` on the cubes `z`, from the pair number `k` on. -/
structure Built (k : ℕ) (z : List (Vertex d)) (γ : List ℕ) (Nf Nt : Vertex d) (st : List Step)
    (node : ℕ × Bool → Vertex d) (S : List (List (Vertex d))) : Prop where
  matches' : Matches false γ st
  system : IsPathSystem S
  net : netOf S = (ladderNet k st).map (mapEdge node)
  first : node (k, false) = Nf
  second : node (k, true) = Nt
  nodes : ∀ x ∈ nodeSet (ladderNet k st), k ≤ x.1 ∧ ∃ b ∈ z, Deep b (node x)
  inj : Set.InjOn node (nodeSet (ladderNet k st))
  region : ∀ p ∈ S, ∀ v ∈ p, (∃ b ∈ z, Deep b v) ∨ (∃ b ∈ z, ∃ b' ∈ z, Door b b' v)
  ends : ∀ p ∈ S, ∀ s : Bool, node (k, s) ∈ p → IsEnd p (node (k, s))

lemma nodeSet_cons (x : (ℕ × Bool) × (ℕ × Bool) × ℕ) (E : Net (ℕ × Bool)) (y : ℕ × Bool) :
    y ∈ nodeSet (x ::ₘ E) ↔ (x.1 = y ∨ x.2.1 = y) ∨ y ∈ nodeSet E := by
  simp only [nodeSet, Set.mem_setOf_eq, Multiset.mem_cons, exists_eq_or_imp]

lemma nodeSet_zero (y : ℕ × Bool) : ¬ y ∈ nodeSet (0 : Net (ℕ × Bool)) := by
  simp [nodeSet]

/-- The labelling that puts the pair `k` at `Nf`, `Nt` and follows `node` elsewhere. -/
def extend (k : ℕ) (Nf Nt : Vertex d) (node : ℕ × Bool → Vertex d) : ℕ × Bool → Vertex d :=
  fun x => if x.1 = k then (if x.2 then Nt else Nf) else node x

lemma extend_false (k : ℕ) (Nf Nt : Vertex d) (node : ℕ × Bool → Vertex d) :
    extend k Nf Nt node (k, false) = Nf := by simp [extend]

lemma extend_true (k : ℕ) (Nf Nt : Vertex d) (node : ℕ × Bool → Vertex d) :
    extend k Nf Nt node (k, true) = Nt := by simp [extend]

/-- One more cube with its rung and two rails in front of what is already built. -/
lemma built_cons {k p s q : ℕ} {rest : List ℕ} {a a' : Vertex d} {z : List (Vertex d)}
    (haz : a ∉ z) (hal : ∀ b ∈ z, Aligned a b) {Nf Nt Nf' Nt' : Vertex d}
    {st : List Step} {node : ℕ × Bool → Vertex d} {S : List (List (Vertex d))}
    (h : Built (k + 1) z (q :: rest) Nf' Nt' st node S) {Rg Af At : List (Vertex d)}
    (hR : IsLatticePath Rg Nf Nt) (hF : IsLatticePath Af Nf Nf') (hT : IsLatticePath At Nt Nt')
    (hsys : IsPathSystem [Rg, Af, At]) (hRd : ∀ v ∈ Rg, Deep a v)
    (hrails : ∀ v, v ∈ Af ∨ v ∈ At → Deep a v ∨ Door a a' v ∨ v = Nf' ∨ v = Nt')
    (hNf : Deep a Nf) (hNt : Deep a Nt) (hne : Nf ≠ Nt)
    (hℓ : (Rg.length - 1) * p = 480) (hx : 0 < Af.length - 1) (hy : 0 < At.length - 1)
    (hxy : (Af.length - 1) + (At.length - 1) = 480 * s) (ha' : a' ∈ z) :
    Built k (a :: z) (p :: s :: q :: rest) Nf Nt
      (Step.rung (Rg.length - 1) :: Step.series (Af.length - 1) (At.length - 1) :: st)
      (extend k Nf Nt node) (Rg :: Af :: At :: S) := by
  have hsucc : ∀ c : Bool, extend k Nf Nt node (k + 1, c) = node (k + 1, c) := by
    intro c
    simp [extend]
  have hlev : ∀ x ∈ nodeSet (ladderNet (k + 1) st), extend k Nf Nt node x = node x := by
    intro x hx
    have := (h.nodes x hx).1
    simp [extend, show x.1 ≠ k by omega]
  have hstart : ∀ c : Bool, (k + 1, c) ∈ nodeSet (ladderNet (k + 1) st) := by
    obtain ⟨ℓ, st', rfl⟩ : ∃ ℓ st', st = Step.rung ℓ :: st' := by
      have hm := h.matches'
      rcases st with _ | ⟨(⟨x, y⟩ | ⟨ℓ⟩), st'⟩
      · cases rest <;> simp [Matches] at hm
      · cases rest <;> simp [Matches] at hm
      · exact ⟨ℓ, st', rfl⟩
    intro c
    rw [ladderNet, nodeSet_cons]
    cases c <;> simp
  have hnodes : ∀ x ∈ nodeSet (ladderNet k (Step.rung (Rg.length - 1) ::
      Step.series (Af.length - 1) (At.length - 1) :: st)),
      (x.1 = k ∧ extend k Nf Nt node x = cond x.2 Nt Nf) ∨
        x ∈ nodeSet (ladderNet (k + 1) st) := by
    intro x hx
    have hk : ∀ c : Bool, x = (k, c) →
        x.1 = k ∧ extend k Nf Nt node x = cond x.2 Nt Nf := by
      rintro c rfl
      cases c <;> simp [extend]
    rw [ladderNet, nodeSet_cons, ladderNet, nodeSet_cons, nodeSet_cons] at hx
    rcases hx with (h1 | h1) | (h1 | h1) | (h1 | h1) | h1
    · exact Or.inl (hk _ h1.symm)
    · exact Or.inl (hk _ h1.symm)
    · exact Or.inl (hk _ h1.symm)
    · exact Or.inr (h1 ▸ hstart false)
    · exact Or.inl (hk _ h1.symm)
    · exact Or.inr (h1 ▸ hstart true)
    · exact Or.inr h1
  have hdeepk : ∀ c : Bool, Deep a (cond c Nt Nf) := fun c => by
    cases c
    exacts [hNf, hNt]
  -- the paths already built stay away from the new cube
  have hfar : ∀ r ∈ S, ∀ v ∈ r, ¬ Deep a v ∧ ¬ Door a a' v := by
    intro r hr v hv
    rcases h.region r hr v hv with ⟨b, hb, hbv⟩ | ⟨b, hb, b', hb', hbv⟩
    · refine ⟨fun hav => ?_, fun hav => ?_⟩
      · exact haz (deep_unique (hal b hb) hav hbv ▸ hb)
      · refine deep_not_door (a := b) (b := a) (fun i => ?_) hbv hav
        have := hal b hb i
        omega
    · refine ⟨fun hav => deep_not_door (hal b hb) hav hbv, fun hav => ?_⟩
      rcases door_door (hal b hb) hav hbv with e | e
      · exact haz (e ▸ hb)
      · exact haz (e ▸ hb')
  have hRmem := hsys.1
  have hpw := hsys.2
  rw [List.pairwise_cons, List.pairwise_cons] at hpw
  obtain ⟨hRAB, hAB, -⟩ := hpw
  have hRF := hRAB Af List.mem_cons_self
  have hRT := hRAB At (List.mem_cons_of_mem _ List.mem_cons_self)
  have hFT := hAB At List.mem_cons_self
  have hmemF : Nf' ∈ Af := List.mem_of_getLast? hF.2.1
  have hmemT : Nt' ∈ At := List.mem_of_getLast? hT.2.1
  have hcross : ∀ r ∈ [Rg, Af, At], ∀ r' ∈ S, ∀ v, v ∈ r → v ∈ r' → IsEnd r v ∧ IsEnd r' v := by
    intro r hr r' hr' v hv hv'
    have hf := hfar r' hr' v hv'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have hnext : v = Nf' ∨ v = Nt' → IsEnd r' v := by
      rintro (rfl | rfl)
      · have := h.ends r' hr' false
        rw [h.first] at this
        exact this hv'
      · have := h.ends r' hr' true
        rw [h.second] at this
        exact this hv'
    rcases hr with rfl | rfl | rfl
    · exact absurd (hRd v hv) hf.1
    · rcases hrails v (Or.inl hv) with h1 | h1 | h1 | h1
      · exact absurd h1 hf.1
      · exact absurd h1 hf.2
      · exact ⟨Or.inr (h1 ▸ hF.2.1), hnext (Or.inl h1)⟩
      · exact ⟨(hFT v hv (h1 ▸ hmemT)).1, hnext (Or.inr h1)⟩
    · rcases hrails v (Or.inr hv) with h1 | h1 | h1 | h1
      · exact absurd h1 hf.1
      · exact absurd h1 hf.2
      · exact ⟨(hFT v (h1 ▸ hmemF) hv).2, hnext (Or.inl h1)⟩
      · exact ⟨Or.inr (h1 ▸ hT.2.1), hnext (Or.inr h1)⟩
  refine ⟨?_, ?_, ?_, extend_false _ _ _ _, extend_true _ _ _ _, ?_, ?_, ?_, ?_⟩
  · exact ⟨hℓ, hx, hy, hxy, h.matches'⟩
  · refine ⟨fun r hr => ?_, ?_⟩
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact hRmem _ List.mem_cons_self
      rcases List.mem_cons.1 hr with rfl | hr
      · exact hRmem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rcases List.mem_cons.1 hr with rfl | hr
      · exact hRmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      exact h.system.1 r hr
    · change ([Rg, Af, At] ++ S).Pairwise _
      exact List.pairwise_append.2 ⟨hsys.2, h.system.2, hcross⟩
  · rw [netOf_cons hR, netOf_cons hF, netOf_cons hT, h.net, ladderNet, ladderNet,
      Multiset.map_cons, Multiset.map_cons, Multiset.map_cons]
    have hcongr : (ladderNet (k + 1) st).map (mapEdge (extend k Nf Nt node))
        = (ladderNet (k + 1) st).map (mapEdge node) := by
      refine Multiset.map_congr rfl fun e he => ?_
      simp only [mapEdge]
      rw [hlev e.1 ⟨e, he, Or.inl rfl⟩, hlev e.2.1 ⟨e, he, Or.inr rfl⟩]
    rw [hcongr]
    simp only [mapEdge, extend_false, extend_true, hsucc, h.first, h.second]
  · intro x hx
    rcases hnodes x hx with ⟨h1, h2⟩ | h1
    · exact ⟨h1.ge, a, List.mem_cons_self, h2 ▸ hdeepk _⟩
    · obtain ⟨h2, b, hb, hbv⟩ := h.nodes x h1
      exact ⟨by omega, b, List.mem_cons_of_mem _ hb, (hlev x h1).symm ▸ hbv⟩
  · intro x hx y hy hxyn
    have hold : ∀ u v : ℕ × Bool, u.1 = k → extend k Nf Nt node u = cond u.2 Nt Nf →
        v ∈ nodeSet (ladderNet (k + 1) st) →
        extend k Nf Nt node u ≠ extend k Nf Nt node v := by
      intro u v _ hu hv e
      obtain ⟨-, b, hb, hbv⟩ := h.nodes v hv
      rw [hlev v hv] at e
      rw [← e, hu] at hbv
      exact haz (deep_unique (hal b hb) (hdeepk _) hbv ▸ hb)
    rcases hnodes x hx with ⟨x1, x2⟩ | x1 <;> rcases hnodes y hy with ⟨y1, y2⟩ | y1
    · rw [x2, y2] at hxyn
      refine Prod.ext (x1.trans y1.symm) ?_
      cases hxc : x.2 <;> cases hyc : y.2 <;> simp only [hxc, hyc, cond_true, cond_false] at hxyn
      · rfl
      · exact absurd hxyn hne
      · exact absurd hxyn.symm hne
      · rfl
    · exact absurd hxyn (hold x y x1 x2 y1)
    · exact absurd hxyn.symm (hold y x y1 y2 x1)
    · rw [hlev x x1, hlev y y1] at hxyn
      exact h.inj x1 y1 hxyn
  · intro r hr v hv
    have hdeep : Deep a v → (∃ b ∈ a :: z, Deep b v) ∨
        (∃ b ∈ a :: z, ∃ b' ∈ a :: z, Door b b' v) :=
      fun hd => Or.inl ⟨a, List.mem_cons_self, hd⟩
    have hrail : v ∈ Af ∨ v ∈ At → (∃ b ∈ a :: z, Deep b v) ∨
        (∃ b ∈ a :: z, ∃ b' ∈ a :: z, Door b b' v) := by
      intro hv
      have hnext : ∀ c : Bool, v = node (k + 1, c) → (∃ b ∈ a :: z, Deep b v) ∨
          (∃ b ∈ a :: z, ∃ b' ∈ a :: z, Door b b' v) := by
        intro c e
        obtain ⟨-, b, hb, hbv⟩ := h.nodes _ (hstart c)
        exact Or.inl ⟨b, List.mem_cons_of_mem _ hb, e ▸ hbv⟩
      rcases hrails v hv with h1 | h1 | h1 | h1
      · exact hdeep h1
      · exact Or.inr ⟨a, List.mem_cons_self, a', List.mem_cons_of_mem _ ha', h1⟩
      · exact hnext false (h1.trans h.first.symm)
      · exact hnext true (h1.trans h.second.symm)
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hdeep (hRd v hv)
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hrail (Or.inl hv)
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hrail (Or.inr hv)
    rcases h.region r hr v hv with ⟨b, hb, hbv⟩ | ⟨b, hb, b', hb', hbv⟩
    · exact Or.inl ⟨b, List.mem_cons_of_mem _ hb, hbv⟩
    · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, b', List.mem_cons_of_mem _ hb', hbv⟩
  · intro r hr c hc
    have e : extend k Nf Nt node (k, c) = cond c Nt Nf := by
      cases c <;> simp [extend]
    rw [e] at hc ⊢
    have hR0 : cond c Nt Nf ∈ Rg := by
      cases c
      · exact List.mem_of_mem_head? hR.1
      · exact List.mem_of_getLast? hR.2.1
    have hRe : IsEnd Rg (cond c Nt Nf) := by
      cases c
      · exact Or.inl hR.1
      · exact Or.inr hR.2.1
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hRe
    rcases List.mem_cons.1 hr with rfl | hr
    · exact (hRF _ hR0 hc).2
    rcases List.mem_cons.1 hr with rfl | hr
    · exact (hRT _ hR0 hc).2
    exact absurd (hdeepk c) (hfar r hr _ hc).1

/-- The last cube: the rung, possibly followed by the closing path of a last series digit. -/
lemma built_last {k p : ℕ} {a : Vertex d} {z : List (Vertex d)} {Nf Nt : Vertex d}
    (hNf : Deep a Nf) (hNt : Deep a Nt) (hne : Nf ≠ Nt) {Rg : List (Vertex d)}
    (hR : IsLatticePath Rg Nf Nt) (hsys : IsPathSystem [Rg]) (hRd : ∀ v ∈ Rg, Deep a v)
    (hℓ : (Rg.length - 1) * p = 480) :
    Built k (a :: z) [p] Nf Nt [Step.rung (Rg.length - 1)] (extend k Nf Nt fun _ => Nf) [Rg] := by
  have hnodes : ∀ x ∈ nodeSet (ladderNet k [Step.rung (Rg.length - 1)]),
      ∃ c : Bool, x = (k, c) := by
    intro x hx
    rw [ladderNet, nodeSet_cons, ladderNet] at hx
    rcases hx with (h1 | h1) | h1
    · exact ⟨_, h1.symm⟩
    · exact ⟨_, h1.symm⟩
    · exact absurd h1 (nodeSet_zero x)
  have hext : ∀ c : Bool, extend k Nf Nt (fun _ => Nf) (k, c) = cond c Nt Nf := by
    intro c
    cases c <;> simp [extend]
  refine ⟨hℓ, hsys, ?_, extend_false _ _ _ _, extend_true _ _ _ _, ?_, ?_, ?_, ?_⟩
  · rw [netOf_cons hR, netOf_nil, ladderNet, ladderNet, Multiset.map_cons, Multiset.map_zero]
    simp only [mapEdge, extend_false, extend_true]
  · intro x hx
    obtain ⟨c, rfl⟩ := hnodes x hx
    refine ⟨le_rfl, a, List.mem_cons_self, ?_⟩
    rw [hext]
    cases c
    exacts [hNf, hNt]
  · intro x hx y hy hxy
    obtain ⟨c, rfl⟩ := hnodes x hx
    obtain ⟨c', rfl⟩ := hnodes y hy
    rw [hext, hext] at hxy
    cases c <;> cases c' <;> simp only [cond_true, cond_false] at hxy
    · rfl
    · exact absurd hxy hne
    · exact absurd hxy.symm hne
    · rfl
  · intro r hr v hv
    rw [List.mem_singleton] at hr
    exact Or.inl ⟨a, List.mem_cons_self, hRd v (hr ▸ hv)⟩
  · intro r hr c _
    rw [List.mem_singleton] at hr
    subst hr
    rw [hext]
    cases c
    · exact Or.inl hR.1
    · exact Or.inr hR.2.1

lemma built_close {k p s : ℕ} {a : Vertex d} {z : List (Vertex d)} {Nf Nt : Vertex d}
    (hNf : Deep a Nf) (hNt : Deep a Nt) (hne : Nf ≠ Nt) {Rg C : List (Vertex d)}
    (hR : IsLatticePath Rg Nf Nt) (hC : IsLatticePath C Nf Nt) (hsys : IsPathSystem [Rg, C])
    (hRd : ∀ v ∈ Rg, Deep a v) (hCd : ∀ v ∈ C, Deep a v) (hℓ : (Rg.length - 1) * p = 480)
    (hc : C.length - 1 = 480 * s) :
    Built k (a :: z) [p, s] Nf Nt [Step.rung (Rg.length - 1), Step.rung (C.length - 1)]
      (extend k Nf Nt fun _ => Nf) [Rg, C] := by
  have hnodes : ∀ x ∈ nodeSet (ladderNet k
      [Step.rung (Rg.length - 1), Step.rung (C.length - 1)]), ∃ c : Bool, x = (k, c) := by
    intro x hx
    rw [ladderNet, nodeSet_cons, ladderNet, nodeSet_cons, ladderNet] at hx
    rcases hx with (h1 | h1) | (h1 | h1) | h1
    · exact ⟨_, h1.symm⟩
    · exact ⟨_, h1.symm⟩
    · exact ⟨_, h1.symm⟩
    · exact ⟨_, h1.symm⟩
    · exact absurd h1 (nodeSet_zero x)
  have hext : ∀ c : Bool, extend k Nf Nt (fun _ => Nf) (k, c) = cond c Nt Nf := by
    intro c
    cases c <;> simp [extend]
  refine ⟨⟨hℓ, hc⟩, hsys, ?_, extend_false _ _ _ _, extend_true _ _ _ _, ?_, ?_, ?_, ?_⟩
  · rw [netOf_cons hR, netOf_cons hC, netOf_nil, ladderNet, ladderNet, ladderNet,
      Multiset.map_cons, Multiset.map_cons, Multiset.map_zero]
    simp only [mapEdge, extend_false, extend_true]
  · intro x hx
    obtain ⟨c, rfl⟩ := hnodes x hx
    refine ⟨le_rfl, a, List.mem_cons_self, ?_⟩
    rw [hext]
    cases c
    exacts [hNf, hNt]
  · intro x hx y hy hxy
    obtain ⟨c, rfl⟩ := hnodes x hx
    obtain ⟨c', rfl⟩ := hnodes y hy
    rw [hext, hext] at hxy
    cases c <;> cases c' <;> simp only [cond_true, cond_false] at hxy
    · rfl
    · exact absurd hxy hne
    · exact absurd hxy.symm hne
    · rfl
  · intro r hr v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Or.inl ⟨a, List.mem_cons_self, hRd v hv⟩
    · exact Or.inl ⟨a, List.mem_cons_self, hCd v hv⟩
  · intro r hr c _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [hext]
    rcases hr with rfl | rfl
    · cases c
      · exact Or.inl hR.1
      · exact Or.inr hR.2.1
    · cases c
      · exact Or.inl hC.1
      · exact Or.inr hC.2.1

/-- A symmetry of the cube that carries the standard pair to the pair of the cube `a`. -/
lemma frame_nodes (a : Vertex d) (π : Equiv.Perm (Fin d)) (ε : Fin d → ℤ) {t e : Fin d}
    (h : t ≠ e) (ht : (π t).val = 0) (he : (π e).val = 1) {εt σ : ℤ} (hεt : ε t = εt)
    (hεe : ε e = σ) :
    cubeMap a π ε (gP d) = nodeF a t εt e σ ∧ cubeMap a π ε (gQ d) = nodeT a t εt e σ := by
  constructor
  · rw [gP, frame2 a π ε h ht he, nodeF, hεt, hεe]
    congr 1 <;> omega
  · rw [gQ, frame2 a π ε h ht he, nodeT, hεt, hεe]
    congr 1 <;> omega

lemma exists_perm2 {a b a' b' : Fin d} (hab : a ≠ b) (hab' : a' ≠ b') :
    ∃ π : Equiv.Perm (Fin d), π a = a' ∧ π b = b' := by
  set p1 : Equiv.Perm (Fin d) := Equiv.swap a a' with h1
  have ha : p1 a = a' := Equiv.swap_apply_left _ _
  have hb1 : p1 b ≠ a' := fun h => hab (p1.injective (ha.trans h.symm))
  refine ⟨p1.trans (Equiv.swap (p1 b) b'), ?_, ?_⟩
  · rw [Equiv.trans_apply, ha]
    exact Equiv.swap_apply_of_ne_of_ne hb1.symm hab'
  · rw [Equiv.trans_apply]
    exact Equiv.swap_apply_left _ _

/-- A symmetry with `t` as the axis of travel and `e` as the axis of separation. -/
lemma exists_frame (hd : 2 ≤ d) {t e : Fin d} (h : t ≠ e) :
    ∃ π : Equiv.Perm (Fin d), (π t).val = 0 ∧ (π e).val = 1 := by
  obtain ⟨π, h1, h2⟩ := exists_perm2 (a' := ⟨0, by omega⟩) (b' := ⟨1, by omega⟩) h
    (by simp [Fin.ext_iff])
  exact ⟨π, by rw [h1], by rw [h2]⟩

/-- The next cube: the rails of this cube and the pair of the next one, for each kind of turn. -/
lemma exists_turn (hd : 2 ≤ d) (hStraight : CubeStraightPart d) (hOrth : CubeOrthPart d)
    (hInPlane : CubeInPlanePart d) {s : ℕ} (hs1 : 1 ≤ s) (hs5 : s ≤ 5) {L : List (ℕ × ℕ)}
    (hL : CombData L (Set.Icc 1 22) 34) (a : Vertex d) {t e f : Fin d} (hte : t ≠ e)
    {εt σ η : ℤ} (hεt : εt = 1 ∨ εt = -1) (hσ : σ = 1 ∨ σ = -1) (hη : η = 1 ∨ η = -1)
    (hback : f = t → η = εt) :
    ∃ (e' : Fin d) (σ' : ℤ) (Rg Af At : List (Vertex d)), f ≠ e' ∧ (σ' = 1 ∨ σ' = -1) ∧
      IsLatticePath Rg (nodeF a t εt e σ) (nodeT a t εt e σ) ∧
      IsLatticePath Af (nodeF a t εt e σ) (nodeF (move a f η) f η e' σ') ∧
      IsLatticePath At (nodeT a t εt e σ) (nodeT (move a f η) f η e' σ') ∧
      IsPathSystem [Rg, Af, At] ∧ Rg.length = (rungComb d L).length ∧
      Af.length + At.length = 480 * s + 2 ∧ (∀ v ∈ Rg, Deep a v) ∧
      (∀ v, v ∈ Af ∨ v ∈ At → Deep a v ∨ Door a (move a f η) v ∨
        v = nodeF (move a f η) f η e' σ' ∨ v = nodeT (move a f η) f η e' σ') := by
  by_cases hft : f = t
  · -- straight on
    have hηt := hback hft
    subst t
    subst εt
    obtain ⟨π, ht, he⟩ := exists_frame hd hte
    obtain ⟨r₁, r₂, hG⟩ := hStraight hd s hs1 hs5
    set ε := signs f η e σ e 1 with hεdef
    have hε : ∀ i, ε i = 1 ∨ ε i = -1 := signs_unit hεt hσ (Or.inl rfl)
    have e1 : ε f = η := by simp [hεdef, signs]
    have e2 : ε e = σ := by simp [hεdef, signs, hte.symm]
    obtain ⟨hP, hQ⟩ := frame_nodes a π ε hte ht he e1 e2
    have hpt : ∀ x0 x1 : ℤ, cubeMap a π ε (pt d x0 x1 60 60)
        = mk2 a f (η * (x0 - 60)) e (σ * (x1 - 60)) := fun x0 x1 => by
      rw [frame2 a π ε hte ht he, e1, e2]
    have hnext : ∀ β : ℤ, mk2 a f (η * (122 - 60)) e β = mk2 (move a f η) f (-58 * η) e β := by
      intro β
      funext i
      simp only [mk2, move]
      split_ifs <;> omega
    obtain ⟨Rg, Af, At, h⟩ := gadget_image hd a (move a f η) π hε hG hL false
      (nodeF a f η e σ) (nodeT a f η e σ) (nodeF (move a f η) f η e σ)
      (nodeT (move a f η) f η e σ) hP hQ
      (by rw [cond_false, hpt, hnext, nodeF]; congr 1; omega)
      (by rw [cond_false, hpt, hnext, nodeT]; congr 1; omega)
      (fun τ h1 h3 => by
        rw [pt_sub0, pt_sub0, hpt, hpt, show η * (122 - τ - 60) = η * (62 - τ) by ring]
        exact ⟨door_mk2 hte hεt ⟨h1, h3⟩ (by omega), door_mk2 hte hεt ⟨h1, h3⟩ (by omega)⟩)
    exact ⟨e, σ, Rg, Af, At, hte, hσ, h⟩
  by_cases hfe : f = e
  · -- a turn in the plane of travel and separation
    subst e
    obtain ⟨π, ht, he⟩ := exists_frame hd hte
    obtain ⟨r₁, r₂, hG⟩ := hInPlane hd s hs1 hs5
    set ε := signs t εt f η f 1 with hεdef
    have hε : ∀ i, ε i = 1 ∨ ε i = -1 := signs_unit hεt hη (Or.inl rfl)
    have e1 : ε t = εt := by simp [hεdef, signs]
    have e2 : ε f = η := by simp [hεdef, signs, hte.symm]
    have hpt : ∀ x0 x1 : ℤ, cubeMap a π ε (pt d x0 x1 60 60)
        = mk2 a t (εt * (x0 - 60)) f (η * (x1 - 60)) := fun x0 x1 => by
      rw [frame2 a π ε hte ht he, e1, e2]
    have hnext : ∀ α : ℤ, mk2 a t α f (η * (122 - 60))
        = mk2 (move a f η) f (-58 * η) t α := by
      intro α
      funext i
      simp only [mk2, move]
      split_ifs <;> omega
    have hgP : cubeMap a π ε (gP d) = mk2 a t (-58 * εt) f (-12 * η) := by
      rw [gP, hpt]
      congr 1 <;> omega
    have hgQ : cubeMap a π ε (gQ d) = mk2 a t (-58 * εt) f (12 * η) := by
      rw [gQ, hpt]
      congr 1 <;> omega
    set flag : Bool := decide (η ≠ σ) with hflag
    set σ' : ℤ := if η = σ then -εt else εt with hσ'def
    have hσ' : σ' = 1 ∨ σ' = -1 := by
      rw [hσ'def]
      split_ifs <;> omega
    have hcases : (flag = false ∧ σ = η ∧ σ' = -εt) ∨ (flag = true ∧ σ = -η ∧ σ' = εt) := by
      by_cases h : η = σ
      · exact Or.inl ⟨by simp [hflag, h], h.symm, by rw [hσ'def, if_pos h]⟩
      · exact Or.inr ⟨by simp [hflag, h], by omega, by rw [hσ'def, if_neg h]⟩
    obtain ⟨Rg, Af, At, h⟩ := gadget_image hd a (move a f η) π hε hG hL flag
      (nodeF a t εt f σ) (nodeT a t εt f σ) (nodeF (move a f η) f η t σ')
      (nodeT (move a f η) f η t σ')
      (by
        rcases hcases with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> rw [h1, hgP]
        · rw [cond_false, nodeF, h2]
        · rw [cond_true, nodeT, h2]; congr 1; omega)
      (by
        rcases hcases with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> rw [h1, hgQ]
        · rw [cond_false, nodeT, h2]
        · rw [cond_true, nodeF, h2]; congr 1; omega)
      (by
        rcases hcases with ⟨h1, -, h2⟩ | ⟨h1, -, h2⟩ <;> rw [h1, hpt, hnext]
        · rw [cond_false, nodeF, h2]; congr 1; omega
        · rw [cond_true, nodeT, h2]; congr 1; omega)
      (by
        rcases hcases with ⟨h1, -, h2⟩ | ⟨h1, -, h2⟩ <;> rw [h1, hpt, hnext]
        · rw [cond_false, nodeT, h2]; congr 1; omega
        · rw [cond_true, nodeF, h2]; congr 1; omega)
      (fun τ h1 h3 => by
        rw [pt_sub1, pt_sub1, hpt, hpt, show η * (122 - τ - 60) = η * (62 - τ) by ring,
          mk2_comm a t (εt * (72 - 60)), mk2_comm a t (εt * (48 - 60))]
        exact ⟨door_mk2 hte.symm hη ⟨h1, h3⟩ (by omega),
          door_mk2 hte.symm hη ⟨h1, h3⟩ (by omega)⟩)
    exact ⟨t, σ', Rg, Af, At, hte.symm, hσ', h⟩
  · -- a turn out of that plane
    have htf : t ≠ f := Ne.symm hft
    have hef : e ≠ f := Ne.symm hfe
    have hd3 : 3 ≤ d := by
      have h1 : t.val ≠ e.val := fun h => hte (Fin.ext h)
      have h2 : t.val ≠ f.val := fun h => htf (Fin.ext h)
      have h3 : e.val ≠ f.val := fun h => hef (Fin.ext h)
      omega
    obtain ⟨π, h0, h1, h2⟩ := exists_perm3 (a' := ⟨0, by omega⟩) (b' := ⟨1, by omega⟩)
      (c' := ⟨2, by omega⟩) hte htf hef (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff])
    have ht : (π t).val = 0 := by rw [h0]
    have he : (π e).val = 1 := by rw [h1]
    have hf : (π f).val = 2 := by rw [h2]
    obtain ⟨r₁, r₂, hG⟩ := hOrth hd3 s hs1 hs5
    set ε := signs t εt e σ f η with hεdef
    have hε : ∀ i, ε i = 1 ∨ ε i = -1 := signs_unit hεt hσ hη
    have e1 : ε t = εt := by simp [hεdef, signs]
    have e2 : ε e = σ := by simp [hεdef, signs, hte.symm]
    have e3 : ε f = η := by simp [hεdef, signs, hft, hfe]
    obtain ⟨hP, hQ⟩ := frame_nodes a π ε hte ht he e1 e2
    have hpt : ∀ x1 x2 : ℤ, cubeMap a π ε (pt d 60 x1 x2 60)
        = mk2 a f (η * (x2 - 60)) e (σ * (x1 - 60)) := by
      intro x1 x2
      funext i
      rw [frame3 a π ε hte htf hef ht he hf, e1, e2, e3]
      simp only [mk2, sub_self, mul_zero, ite_self, add_zero]
      omega
    have hnext : ∀ β : ℤ, mk2 a f (η * (122 - 60)) e β = mk2 (move a f η) f (-58 * η) e β := by
      intro β
      funext i
      simp only [mk2, move]
      split_ifs <;> omega
    obtain ⟨Rg, Af, At, h⟩ := gadget_image hd a (move a f η) π hε hG hL false
      (nodeF a t εt e σ) (nodeT a t εt e σ) (nodeF (move a f η) f η e σ)
      (nodeT (move a f η) f η e σ) hP hQ
      (by rw [cond_false, hpt, hnext, nodeF]; congr 1; omega)
      (by rw [cond_false, hpt, hnext, nodeT]; congr 1; omega)
      (fun τ h1 h3 => by
        rw [pt_sub2, pt_sub2, hpt, hpt, show η * (122 - τ - 60) = η * (62 - τ) by ring]
        exact ⟨door_mk2 hef.symm hη ⟨h1, h3⟩ (by omega),
          door_mk2 hef.symm hη ⟨h1, h3⟩ (by omega)⟩)
    exact ⟨e, σ, Rg, Af, At, hef.symm, hσ, h⟩

lemma exists_built (hd : 2 ≤ d) (hRung : RungCombPart d) (hStraight : CubeStraightPart d)
    (hOrth : CubeOrthPart d) (hInPlane : CubeInPlanePart d) (hLast : CubeLastPart d) :
    ∀ (γ : List ℕ), (∀ b ∈ γ, 1 ≤ b ∧ b ≤ 5) → γ ≠ [] → ∀ (z : List (Vertex d)) (a : Vertex d),
      z.head? = some a → z.Nodup → z.IsChain CubeStep → γ.length ≤ z.length →
      ∀ (k : ℕ) (t e : Fin d) (εt σ : ℤ), t ≠ e → (εt = 1 ∨ εt = -1) → (σ = 1 ∨ σ = -1) →
      move a t (-εt) ∉ z →
      ∃ st node S, Built k z γ (nodeF a t εt e σ) (nodeT a t εt e σ) st node S
  | [], _, h0 => absurd rfl h0
  | p :: rest, hγ, _ => by
    intro z a hhead hnd hch hlen k t e εt σ hte hεt hσ hback
    obtain ⟨z', rfl⟩ : ∃ z', z = a :: z' := by
      cases z with
      | nil => simp at hhead
      | cons c z' =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        exact ⟨z', by rw [hhead]⟩
    have hp := hγ p List.mem_cons_self
    obtain ⟨L, hL, hLlen⟩ := hRung p hp.1 hp.2
    have hℓ : ((rungComb d L).length - 1) * p = 480 := by
      obtain ⟨h1, h5⟩ := hp
      rw [hLlen, Nat.add_sub_cancel]
      interval_cases p <;> norm_num
    obtain ⟨hNf, hNt⟩ := deep_nodes a hte hεt hσ
    have hne := nodeF_ne_nodeT a hte εt hσ
    -- the rung alone, in the frame of this cube
    obtain ⟨π, ht, he⟩ := exists_frame hd hte
    set ε := signs t εt e σ e 1 with hεdef
    have hε : ∀ i, ε i = 1 ∨ ε i = -1 := signs_unit hεt hσ (Or.inl rfl)
    obtain ⟨hP, hQ⟩ := frame_nodes a π ε hte ht he (εt := εt) (σ := σ)
      (by simp [hεdef, signs]) (by simp [hεdef, signs, hte.symm])
    have hR := path_cubeMap a π hε (rung_path hd hL)
    rw [hP, hQ] at hR
    have hRd : ∀ v ∈ (rungComb d L).map (cubeMap a π ε), Deep a v := by
      intro v hv
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
      exact deep_cubeMap a π hε (rung_shrink hL hy)
    have hRlen : ((rungComb d L).map (cubeMap a π ε)).length = (rungComb d L).length :=
      List.length_map _
    have h3 : 3 ≤ (rungComb d L).length := three_le_rung L
    match rest, hγ, hlen with
    | [], _, _ =>
      have hsys : IsPathSystem [(rungComb d L).map (cubeMap a π ε)] := by
        refine ⟨fun r hr => ?_, List.pairwise_singleton _ _⟩
        rw [List.mem_singleton] at hr
        subst hr
        exact ⟨by rw [hRlen]; exact h3, hR.2.2⟩
      exact ⟨_, _, _, built_last (z := z') (p := p) hNf hNt hne hR hsys hRd (by rw [hRlen, hℓ])⟩
    | [s], hγ, _ =>
      have hs := hγ s (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨c, hc, hclen, hcsys, hcin⟩ := hLast hd s hs.1 hs.2
      have hC := path_cubeMap a π hε hc
      rw [hP, hQ] at hC
      have hsys := system_map (hcsys L hL) _ (cubeMap_injective a π hε) (adj_cubeMap a π hε)
      simp only [List.map_cons, List.map_nil] at hsys
      have hCd : ∀ v ∈ c.map (cubeMap a π ε), Deep a v := by
        intro v hv
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
        exact deep_cubeMap a π hε (hcin y hy)
      exact ⟨_, _, _, built_close (z := z') (p := p) (s := s) hNf hNt hne hR hC hsys hRd hCd
        (by rw [hRlen, hℓ]) (by rw [List.length_map, hclen, Nat.add_sub_cancel])⟩
    | s :: q :: rest', hγ, hlen =>
      have hs := hγ s (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨a', z'', rfl⟩ : ∃ a' z'', z' = a' :: z'' := by
        cases z' with
        | nil => simp at hlen
        | cons c z'' => exact ⟨c, z'', rfl⟩
      rw [List.isChain_cons_cons] at hch
      obtain ⟨f, η, hη, rfl⟩ := cubeStep_move hch.1
      have hbk : f = t → η = εt := by
        intro hft
        by_contra hc
        have : η = -εt := by omega
        rw [hft, this] at hback
        exact hback (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨e', σ', Rg, Af, At, hfe', hσ', hRg, hAf, hAt, hsys, hRglen, hsum, hRgd, hrails⟩ :=
        exists_turn hd hStraight hOrth hInPlane hs.1 hs.2 hL a hte hεt hσ hη hbk
      have hnd' := List.nodup_cons.1 hnd
      have hback' : move (move a f η) f (-η) ∉ move a f η :: z'' := by
        have e0 : move (move a f η) f (-η) = a := by
          funext i
          simp only [move]
          split_ifs <;> omega
        rw [e0]
        exact hnd'.1
      obtain ⟨st, node, S, hb⟩ := exists_built hd hRung hStraight hOrth hInPlane hLast
        (q :: rest') (fun b hb => hγ b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)))
        (List.cons_ne_nil _ _) (move a f η :: z'') (move a f η) rfl hnd'.2 hch.2
        (by simp only [List.length_cons] at hlen ⊢; omega) (k + 1) f e' η σ' hfe' hη hσ' hback'
      have hal : ∀ b ∈ move a f η :: z'', Aligned a b := by
        have := aligned_chain (z := a :: move a f η :: z'') (a := a)
          (List.isChain_cons_cons.2 hch) rfl
        exact fun b hb => this b (List.mem_cons_of_mem _ hb)
      have hAf3 := (hsys.1 Af (List.mem_cons_of_mem _ List.mem_cons_self)).1
      have hAt3 := (hsys.1 At
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
      exact ⟨_, _, _, built_cons (p := p) (s := s) hnd'.1 hal hb hRg hAf hAt hsys hRgd hrails
        hNf hNt hne (by rw [hRglen, hℓ]) (by omega) (by omega) (by omega) List.mem_cons_self⟩
  termination_by γ => γ.length

/-- A point between the low side of one cube of the box and the high side of another lies in the
inner box. -/
lemma mem_boxInner (hd : 2 ≤ d) {K : ℕ} {j : Fin 4} {v : Vertex d}
    (h : ∀ i, ∃ b b' : Vertex d, cubeAt b ⊆ boxClosed d K j ∧ cubeAt b' ⊆ boxClosed d K j ∧
      b i + 2 ≤ v i ∧ v i ≤ b' i + 118) : v ∈ boxInner d K j := by
  have hsx : sx j = 1 ∨ sx j = -1 := by fin_cases j <;> simp [sx]
  have hsy : sy j = 1 ∨ sy j = -1 := by fin_cases j <;> simp [sy]
  have hlo : ∀ b : Vertex d, cubeAt b ⊆ boxClosed d K j → b ∈ boxClosed d K j :=
    fun b hb => hb fun i => ⟨le_rfl, by omega⟩
  have hhi : ∀ b : Vertex d, cubeAt b ⊆ boxClosed d K j →
      (fun i => b i + 120) ∈ boxClosed d K j :=
    fun b hb => hb fun i => ⟨by omega, le_rfl⟩
  have hc : ∀ (x : Vertex d) (k : ℕ) (hk : k < d), coord x k = x ⟨k, hk⟩ := fun x k hk => by
    simp [coord, hk]
  have two : ∀ (k : ℕ) (hk : k < d), ∃ b b' : Vertex d,
      (0 ≤ sx j * coord b 0 ∧ sx j * coord b 0 ≤ (K : ℤ) - 10 ∧
        120 ≤ sy j * coord b 1 ∧ sy j * coord b 1 ≤ (K : ℤ) - 10) ∧
      (0 ≤ sx j * (coord b 0 + 120) ∧ sx j * (coord b 0 + 120) ≤ (K : ℤ) - 10 ∧
        120 ≤ sy j * (coord b 1 + 120) ∧ sy j * (coord b 1 + 120) ≤ (K : ℤ) - 10) ∧
      (0 ≤ sx j * coord b' 0 ∧ sx j * coord b' 0 ≤ (K : ℤ) - 10 ∧
        120 ≤ sy j * coord b' 1 ∧ sy j * coord b' 1 ≤ (K : ℤ) - 10) ∧
      (0 ≤ sx j * (coord b' 0 + 120) ∧ sx j * (coord b' 0 + 120) ≤ (K : ℤ) - 10 ∧
        120 ≤ sy j * (coord b' 1 + 120) ∧ sy j * (coord b' 1 + 120) ≤ (K : ℤ) - 10) ∧
      coord b k + 2 ≤ coord v k ∧ coord v k ≤ coord b' k + 118 := by
    intro k hk
    obtain ⟨b, b', hb, hb', h1, h2⟩ := h ⟨k, hk⟩
    have c0 : ∀ x : Vertex d, coord (fun i => x i + 120) 0 = coord x 0 + 120 := fun x => by
      rw [hc _ 0 (by omega), hc x 0 (by omega)]
    have c1 : ∀ x : Vertex d, coord (fun i => x i + 120) 1 = coord x 1 + 120 := fun x => by
      rw [hc _ 1 (by omega), hc x 1 (by omega)]
    have B : ∀ x : Vertex d, x ∈ boxClosed d K j → 0 ≤ sx j * coord x 0 ∧
        sx j * coord x 0 ≤ (K : ℤ) - 10 ∧ 120 ≤ sy j * coord x 1 ∧
        sy j * coord x 1 ≤ (K : ℤ) - 10 := fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
    have T : ∀ x : Vertex d, cubeAt x ⊆ boxClosed d K j →
        0 ≤ sx j * (coord x 0 + 120) ∧ sx j * (coord x 0 + 120) ≤ (K : ℤ) - 10 ∧
        120 ≤ sy j * (coord x 1 + 120) ∧ sy j * (coord x 1 + 120) ≤ (K : ℤ) - 10 := fun x hx => by
      have := B _ (hhi x hx)
      rwa [c0, c1] at this
    refine ⟨b, b', B b (hlo b hb), T b hb, B b' (hlo b' hb'), T b' hb', ?_, ?_⟩
    · rw [hc b k hk, hc v k hk]; exact h1
    · rw [hc b' k hk, hc v k hk]; exact h2
  refine ⟨?_, ?_, ?_, ?_, fun i hi => ?_⟩
  · obtain ⟨b, b', p, q, r, s, h1, h2⟩ := two 0 (by omega)
    rcases hsx with e | e <;> rw [e] at p q r s ⊢ <;> omega
  · obtain ⟨b, b', p, q, r, s, h1, h2⟩ := two 0 (by omega)
    rcases hsx with e | e <;> rw [e] at p q r s ⊢ <;> omega
  · obtain ⟨b, b', p, q, r, s, h1, h2⟩ := two 1 (by omega)
    rcases hsy with e | e <;> rw [e] at p q r s ⊢ <;> omega
  · obtain ⟨b, b', p, q, r, s, h1, h2⟩ := two 1 (by omega)
    rcases hsy with e | e <;> rw [e] at p q r s ⊢ <;> omega
  · obtain ⟨b, b', hb, hb', h1, h2⟩ := h i
    have l := ((hlo b hb).2.2.2.2 i hi).1
    have u := ((hhi b' hb').2.2.2.2 i hi).2
    dsimp only at u
    omega

theorem boxAssemblyPart (d : ℕ) : BoxAssemblyPart d := by
  intro hd hRung hStraight hOrth hInPlane hLast hPath
  obtain ⟨c, hc, K₁, hpath⟩ := hPath hd
  refine ⟨c, hc, K₁, fun K hK j γ hγ hγ1 hγc => ?_⟩
  obtain ⟨z, hhead, hnd, hch, hbox, hcount⟩ := hpath K hK j
  have hlen : γ.length ≤ z.length := by exact_mod_cast hγc.trans hcount
  have hne : γ ≠ [] := by
    rintro rfl
    simp at hγ1
  have hsy : sy j = 1 ∨ sy j = -1 := by fin_cases j <;> simp [sy]
  set t : Fin d := ⟨1, by omega⟩ with ht
  set e : Fin d := ⟨0, by omega⟩ with he
  have hte : t ≠ e := by simp [ht, he, Fin.ext_iff]
  -- the cube behind the first one is outside the box
  have hback : move (firstCube d j) t (-sy j) ∉ z := by
    intro hm
    set b := move (firstCube d j) t (-sy j) with hb
    have hx : (fun i => b i + if i = t ∧ sy j = -1 then 120 else 0) ∈ cubeAt b := by
      intro i
      constructor <;> dsimp only <;> split_ifs <;> omega
    have h1 := (hbox b hm hx).2.2.1
    have ec : ∀ x : Vertex d, coord x 1 = x t := fun x => by
      simp [coord, ht, show 1 < d by omega]
    rw [ec] at h1
    have hfc : firstCube d j t = if sy j = 1 then 120 else -240 := by
      simp [firstCube, pt, ht]
    simp only [hb, move, if_true, true_and, hfc] at h1
    rcases hsy with h | h <;> simp [h] at h1
  obtain ⟨st, node, S, hbuilt⟩ := exists_built hd hRung hStraight hOrth hInPlane hLast γ hγ hne z
    (firstCube d j) hhead hnd hch hlen 1 t e (sy j) 1 hte hsy (Or.inl rfl) hback
  have hsx : sx j = 1 ∨ sx j = -1 := by fin_cases j <;> simp [sx]
  have hport : nodeF (firstCube d j) t (sy j) e 1 = boxPort d j false ∧
      nodeT (firstCube d j) t (sy j) e 1 = boxPort d j true := by
    constructor <;> funext i <;>
      simp only [nodeF, nodeT, mk2, boxPort, firstCube, pt, ht, he, Fin.ext_iff] <;>
      rcases hsx with h | h <;> rcases hsy with h' | h' <;> simp [h, h'] <;> split_ifs <;> omega
  refine ⟨st, node, S, hbuilt.matches', hbuilt.system, hbuilt.net, hbuilt.first.trans hport.1,
    hbuilt.second.trans hport.2, hbuilt.inj, fun p hp v hv => ?_⟩
  refine mem_boxInner hd fun i => ?_
  rcases hbuilt.region p hp v hv with ⟨b, hb, hbv⟩ | ⟨b, hb, b', hb', x, hoff, hx⟩
  · exact ⟨b, b, hbox b hb, hbox b hb, (hbv i).1, (hbv i).2⟩
  by_cases hi : i = x
  · subst hi
    rcases hx with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨b, b', hbox b hb, hbox b' hb', by omega, by omega⟩
    · exact ⟨b', b, hbox b' hb', hbox b hb, by omega, by omega⟩
  · exact ⟨b, b, hbox b hb, hbox b hb, (hoff i hi).2.1, (hoff i hi).2.2⟩

end BridgePaths
