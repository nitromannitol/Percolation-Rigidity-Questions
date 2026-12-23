/-
The two constructions of disjoint connected sets in Step 4.

* The set `E` far from the support: all sites of a finite connected set of tiles of `F`.
* The sets `β`: the piece of a walk after its last visit to `E` and before the first point where
  `v` is not zero.
-/
import RigidityZeroSets.PathCountDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical

namespace RigidityZeroSets

open LatticeProb.Percolation Rigidity.External

/-! ## Connectedness of finite sets of sites -/

/-- A step of the grid that stays in `A`. -/
private def StepIn (A : Finset (Vertex 2)) (a b : Vertex 2) : Prop :=
  a ∈ A ∧ b ∈ A ∧ grid.Adj a b

private lemma stepIn_symm (A : Finset (Vertex 2)) {a b : Vertex 2}
    (h : Relation.ReflTransGen (StepIn A) a b) : Relation.ReflTransGen (StepIn A) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .head ⟨hbc.2.1, hbc.1, hbc.2.2.symm⟩ ih

private lemma siteConnected_of_reach {A : Finset (Vertex 2)} {b : Vertex 2} (hb : b ∈ A)
    (h : ∀ x ∈ A, Relation.ReflTransGen (StepIn A) b x) : SiteConnected A := by
  unfold SiteConnected
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨b, hb⟩, fun ⟨x, hx⟩ => ?_⟩
  have key : ∀ y, Relation.ReflTransGen (StepIn A) b y → ∀ hy : y ∈ A,
      (grid.induce (↑A : Set (Vertex 2))).Reachable ⟨b, hb⟩ ⟨y, hy⟩ := by
    intro y hr
    induction hr with
    | refl => exact fun _ => .refl _
    | @tail c d _ hcd ih =>
      intro hd
      refine (ih hcd.1).trans (SimpleGraph.Adj.reachable ?_)
      exact hcd.2.2
  exact key x (h x hx) hx

private lemma grid_adj_step (x y : Vertex 2) (i : Fin 2) (h : y i = x i + 1 ∨ x i = y i + 1)
    (ho : ∀ k, k ≠ i → y k = x k) : grid.Adj x y := by
  rcases h with h | h
  · refine ⟨⟨i, Or.inl ?_⟩, rfl⟩
    funext k
    by_cases hk : k = i
    · subst hk; simpa [LatticeProb.unit] using h
    · simp [LatticeProb.unit, hk, ho k hk]
  · refine ⟨⟨i, Or.inr ?_⟩, rfl⟩
    funext k
    by_cases hk : k = i
    · subst hk; simpa [LatticeProb.unit] using h
    · simp [LatticeProb.unit, hk, ho k hk]

/-- Two points of a rectangle contained in `A` are joined inside `A`. -/
private lemma reach_rect (A : Finset (Vertex 2)) (lo hi : Vertex 2)
    (hA : ∀ z : Vertex 2, (∀ k, lo k ≤ z k ∧ z k ≤ hi k) → z ∈ A) (y : Vertex 2)
    (hy : ∀ k, lo k ≤ y k ∧ y k ≤ hi k) :
    ∀ x : Vertex 2, (∀ k, lo k ≤ x k ∧ x k ≤ hi k) → Relation.ReflTransGen (StepIn A) x y := by
  have key : ∀ (n : ℕ) (x : Vertex 2), (∀ k, lo k ≤ x k ∧ x k ≤ hi k) →
      (y 0 - x 0).natAbs + (y 1 - x 1).natAbs = n → Relation.ReflTransGen (StepIn A) x y := by
    intro n
    induction n with
    | zero =>
      intro x _ hn
      have : x = y := by
        funext k; fin_cases k <;> simp <;> omega
      rw [this]
    | succ n ih =>
      intro x hx hn
      have hne : ∃ i : Fin 2, x i ≠ y i := by
        by_contra hc
        push Not at hc
        rw [hc 0, hc 1] at hn
        omega
      obtain ⟨i, hxy⟩ := hne
      set x' : Vertex 2 := Function.update x i (if x i < y i then x i + 1 else x i - 1) with hx'
      have hi_val : x' i = if x i < y i then x i + 1 else x i - 1 := by
        rw [hx', Function.update_self]
      have hoth : ∀ k, k ≠ i → x' k = x k := fun k hk => by rw [hx', Function.update_of_ne hk]
      have hx'box : ∀ k, lo k ≤ x' k ∧ x' k ≤ hi k := by
        intro k
        by_cases hk : k = i
        · subst hk
          have h1 := hx k
          have h2 := hy k
          rw [hi_val]
          split_ifs <;> constructor <;> omega
        · rw [hoth k hk]; exact hx k
      have hadj : grid.Adj x x' := by
        refine grid_adj_step x x' i ?_ hoth
        rw [hi_val]
        split_ifs <;> omega
      refine .head ⟨hA x hx, hA x' hx'box, hadj⟩ (ih x' hx'box ?_)
      have h0 : i = 0 ∨ i = 1 := by omega
      rcases h0 with rfl | rfl
      · rw [hoth 1 (by decide), hi_val]
        split_ifs <;> omega
      · rw [hoth 0 (by decide), hi_val]
        split_ifs <;> omega
  exact fun x hx => key _ x hx rfl

/-! ## Tiles -/

/-- The sites of the tile `j`. -/
private noncomputable def tileSites (K : ℕ) (j : Vertex 2) : Finset (Vertex 2) :=
  Fintype.piFinset fun k =>
    Finset.Icc ((K : ℤ) * j k - (K / 2 : ℕ)) ((K : ℤ) * j k + (K / 2 : ℕ) - 1)

private lemma mem_tileSites (K : ℕ) (j x : Vertex 2) : x ∈ tileSites K j ↔
    ∀ k, (K : ℤ) * j k - (K / 2 : ℕ) ≤ x k ∧ x k ≤ (K : ℤ) * j k + (K / 2 : ℕ) - 1 := by
  simp only [tileSites, Fintype.mem_piFinset, Finset.mem_Icc]

private lemma tileOf_of_mem_tileSites {K : ℕ} (hK : 0 < K) (h2 : 2 * (K / 2) = K)
    {j x : Vertex 2} (h : x ∈ tileSites K j) : tileOf K x = j := by
  funext k
  have h1 := (mem_tileSites K j x).mp h k
  have hK' : (0 : ℤ) < K := by exact_mod_cast hK
  have h2' : (2 : ℤ) * ((K / 2 : ℕ) : ℤ) = K := by exact_mod_cast h2
  have hcast : ((K / 2 : ℕ) : ℤ) = (K : ℤ) / 2 := by omega
  unfold tileOf
  rw [← hcast]
  have hsplit : x k + ((K / 2 : ℕ) : ℤ)
      = (x k - (K : ℤ) * j k + (K / 2 : ℕ)) + (K : ℤ) * j k := by ring
  rw [hsplit, Int.add_mul_ediv_left _ _ hK'.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega),
    zero_add]

/-- Sites of one tile are joined inside it. -/
private lemma reach_tile {K : ℕ} {A : Finset (Vertex 2)} {j x y : Vertex 2}
    (hA : tileSites K j ⊆ A) (hx : x ∈ tileSites K j) (hy : y ∈ tileSites K j) :
    Relation.ReflTransGen (StepIn A) x y := by
  refine reach_rect A (fun k => (K : ℤ) * j k - (K / 2 : ℕ))
    (fun k => (K : ℤ) * j k + (K / 2 : ℕ) - 1) (fun z hz => hA ?_) y ?_ x ?_
  · exact (mem_tileSites K j z).mpr hz
  · exact (mem_tileSites K j y).mp hy
  · exact (mem_tileSites K j x).mp hx

private lemma centre_mem_tileSites {K : ℕ} (hK : 4 ≤ K) (j : Vertex 2) :
    tileCentre K j ∈ tileSites K j := by
  refine (mem_tileSites K j _).mpr fun k => ?_
  have h : 1 ≤ K / 2 := by omega
  simp only [tileCentre]
  omega

/-- The centres of two neighbouring tiles are joined inside the two tiles. -/
private lemma reach_next_tile {K : ℕ} (hK : 4 ≤ K) (h2 : 2 * (K / 2) = K)
    {A : Finset (Vertex 2)} {j j' : Vertex 2} (hadj : grid.Adj j j')
    (hA : tileSites K j ⊆ A) (hA' : tileSites K j' ⊆ A) :
    Relation.ReflTransGen (StepIn A) (tileCentre K j) (tileCentre K j') := by
  have h2' : (2 : ℤ) * ((K / 2 : ℕ) : ℤ) = K := by exact_mod_cast h2
  have hh : (2 : ℤ) ≤ ((K / 2 : ℕ) : ℤ) := by
    have : 2 ≤ K / 2 := by omega
    exact_mod_cast this
  -- it is enough to treat a step upwards in one coordinate
  have up : ∀ (a b : Vertex 2) (i : Fin 2), b i = a i + 1 → (∀ k, k ≠ i → b k = a k) →
      tileSites K a ⊆ A → tileSites K b ⊆ A →
      Relation.ReflTransGen (StepIn A) (tileCentre K a) (tileCentre K b) := by
    intro a b i hi ho ha hb
    set p : Vertex 2 := Function.update (tileCentre K a) i ((K : ℤ) * a i + (K / 2 : ℕ) - 1)
      with hp
    set q : Vertex 2 := Function.update (tileCentre K a) i ((K : ℤ) * a i + (K / 2 : ℕ)) with hq
    have hpa : p ∈ tileSites K a := by
      refine (mem_tileSites K a p).mpr fun k => ?_
      by_cases hk : k = i
      · subst hk; rw [hp, Function.update_self]; omega
      · rw [hp, Function.update_of_ne hk]; simp only [tileCentre]; omega
    have hqb : q ∈ tileSites K b := by
      refine (mem_tileSites K b q).mpr fun k => ?_
      by_cases hk : k = i
      · subst hk
        rw [hq, Function.update_self, hi, mul_add, mul_one]
        omega
      · rw [hq, Function.update_of_ne hk, ho k hk]; simp only [tileCentre]; omega
    have hpq : grid.Adj p q := by
      refine grid_adj_step p q i (Or.inl ?_) fun k hk => ?_
      · rw [hp, hq, Function.update_self, Function.update_self]; omega
      · rw [hp, hq, Function.update_of_ne hk, Function.update_of_ne hk]
    refine (reach_tile ha (centre_mem_tileSites hK a) hpa).trans
      (.head ⟨ha hpa, hb hqb, hpq⟩ (reach_tile hb hqb (centre_mem_tileSites hK b)))
  obtain ⟨⟨i, h | h⟩, -⟩ := hadj
  · refine up j j' i ?_ (fun k hk => ?_) hA hA'
    · rw [h]; simp [LatticeProb.unit]
    · rw [h]; simp [LatticeProb.unit, hk]
  · refine stepIn_symm A (up j' j i ?_ (fun k hk => ?_) hA' hA)
    · rw [h]; simp [LatticeProb.unit]
    · rw [h]; simp [LatticeProb.unit, hk]

/-! ## C3a -/

theorem farSites_holds : FarSites := by
  intro K hK h4 S F hF hdisj T hT
  have h2 : 2 * (K / 2) = K := by omega
  obtain ⟨j₀⟩ := hF.nonempty
  have hwalk : ∀ t : (↑T : Set (Vertex 2)), Nonempty
      ((grid.induce F).Walk j₀ ⟨t.val, hT t.property⟩) := fun t =>
    hF.preconnected _ _
  let p : ∀ t : (↑T : Set (Vertex 2)), (grid.induce F).Walk j₀ ⟨t.val, hT t.property⟩ := fun t =>
    Classical.choice (hwalk t)
  -- the tiles of the walks from one tile of `F` to the given ones
  set J : Finset (Vertex 2) := insert j₀.val
    (T.attach.biUnion fun t => ((p ⟨t.val, t.property⟩).support.map Subtype.val).toFinset) with hJ
  have hJF : ∀ j ∈ J, j ∈ F := by
    intro j hj
    rw [hJ, Finset.mem_insert, Finset.mem_biUnion] at hj
    rcases hj with rfl | ⟨t, -, ht⟩
    · exact j₀.property
    · rw [List.mem_toFinset, List.mem_map] at ht
      obtain ⟨w, -, rfl⟩ := ht
      exact w.property
  have hTJ : ∀ t ∈ T, t ∈ J := by
    intro t ht
    rw [hJ, Finset.mem_insert, Finset.mem_biUnion]
    refine Or.inr ⟨⟨t, ht⟩, Finset.mem_attach _ _, ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨_, (p ⟨t, ht⟩).end_mem_support, rfl⟩
  set E : Finset (Vertex 2) := J.biUnion (tileSites K) with hE
  have hsubE : ∀ j ∈ J, tileSites K j ⊆ E := fun j hj =>
    Finset.subset_biUnion_of_mem (tileSites K) hj
  have hj₀ : j₀.val ∈ J := Finset.mem_insert_self _ _
  -- the centres of the tiles of one walk
  have along : ∀ (u v : F) (q : (grid.induce F).Walk u v), (∀ w ∈ q.support, w.val ∈ J) →
      ∀ w ∈ q.support, Relation.ReflTransGen (StepIn E) (tileCentre K u.val)
        (tileCentre K w.val) := by
    intro u v q
    induction q with
    | nil =>
      intro _ w hw
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      rw [hw]
    | @cons u x v h q ih =>
      intro hq w hw
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact .refl
      · have hq' : ∀ w ∈ q.support, w.val ∈ J := fun w hw =>
          hq w (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hw)
        have hu : u.val ∈ J := hq u (by simp)
        have hx : x.val ∈ J := hq' x q.start_mem_support
        exact (reach_next_tile hK h2 h (hsubE _ hu) (hsubE _ hx)).trans (ih hq' w hw)
  have hcentres : ∀ j ∈ J,
      Relation.ReflTransGen (StepIn E) (tileCentre K j₀.val) (tileCentre K j) := by
    intro j hj
    rw [hJ, Finset.mem_insert, Finset.mem_biUnion] at hj
    rcases hj with rfl | ⟨t, -, ht⟩
    · exact .refl
    · rw [List.mem_toFinset, List.mem_map] at ht
      obtain ⟨w, hw, rfl⟩ := ht
      refine along _ _ (p ⟨t.val, t.property⟩) (fun w' hw' => ?_) w hw
      rw [hJ, Finset.mem_insert, Finset.mem_biUnion]
      refine Or.inr ⟨t, Finset.mem_attach _ _, ?_⟩
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨w', hw', rfl⟩
  have hfar : ∀ x ∈ E, ∀ s : Vertex 2, linf (tileOf K x) (tileOf K s) ≤ 1 → s ∉ S := by
    intro x hx s hs hsS
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
    rw [tileOf_of_mem_tileSites (by omega) h2 hxj] at hs
    exact Set.disjoint_left.mp hdisj (hJF j hj) ⟨s, hsS, hs⟩
  refine ⟨E, siteConnected_of_reach (hsubE _ hj₀ (centre_mem_tileSites hK _)) fun x hx => ?_,
    fun j hj y hy => ?_, fun x hx => hfar x hx x (by simp [linf]), fun x hx y hxy => ?_⟩
  · obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
    exact (hcentres j hj).trans (reach_tile (hsubE j hj) (centre_mem_tileSites hK j) hxj)
  · refine hsubE j (hTJ j hj) ((mem_tileSites K j y).mpr fun k => ?_)
    have h1 := abs_le.mp (hy k)
    simp only [tileCentre] at h1
    have h3 : K / 4 < K / 2 := by omega
    omega
  · refine hfar x hx y ?_
    have hstep : ∀ k, |x k - y k| ≤ 1 := by
      intro k
      obtain ⟨⟨i, h | h⟩, -⟩ := hxy
      · rw [h]
        by_cases hk : k = i <;> simp [LatticeProb.unit, hk]
      · rw [h]
        by_cases hk : k = i <;> simp [LatticeProb.unit, hk]
    have htile : ∀ k, |tileOf K x k - tileOf K y k| ≤ 1 := by
      intro k
      have hK' : (0 : ℤ) < K := by exact_mod_cast (by omega : 0 < K)
      have h1 := abs_le.mp (hstep k)
      have hK4 : (4 : ℤ) ≤ K := by exact_mod_cast hK
      have mono : ∀ a b : ℤ, a ≤ b + K → a / (K : ℤ) ≤ b / (K : ℤ) + 1 := by
        intro a b hab
        have := Int.ediv_le_ediv hK' hab
        rwa [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hK'.ne'] at this
      have m1 := mono (x k + (K : ℤ) / 2) (y k + (K : ℤ) / 2) (by omega)
      have m2 := mono (y k + (K : ℤ) / 2) (x k + (K : ℤ) / 2) (by omega)
      unfold tileOf
      exact abs_le.mpr ⟨by omega, by omega⟩
    exact max_le (htile 0) (htile 1)

/-! ## C3b -/

theorem firstHit_holds : FirstHit := by
  intro ω C v E y w γ hyE hw hE0 hE1
  -- the walk up to the point before the first point where `v` is not zero
  have first : ∀ (a b : C) (q : (componentGraph C).Walk a b), v b ≠ 0 → v a = 0 →
      ∃ (z x : C) (δ : (componentGraph C).Walk a z), (∀ c ∈ δ.support, c ∈ q.support) ∧
        (∀ c ∈ δ.support, v c = 0) ∧ (componentGraph C).Adj z x ∧ v x ≠ 0 := by
    intro a b q
    induction q with
    | nil => exact fun h h' => absurd h' h
    | @cons a c b h q ih =>
      intro hb ha
      by_cases hc : v c = 0
      · obtain ⟨z, x, δ, h1, h2, h3, h4⟩ := ih hb hc
        refine ⟨z, x, .cons h δ, fun d hd => ?_, fun d hd => ?_, h3, h4⟩
        · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hd ⊢
          exact hd.imp_right (h1 d)
        · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hd
          rcases hd with rfl | hd
          exacts [ha, h2 d hd]
      · refine ⟨a, c, .nil, fun d hd => ?_, fun d hd => ?_, h, hc⟩
        · rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hd
          rw [hd]; exact SimpleGraph.Walk.start_mem_support _
        · rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hd
          rw [hd]; exact ha
  -- the part of a walk after its last visit to `E`
  have last : ∀ (a z : C) (δ : (componentGraph C).Walk a z), z.val ∉ E →
      (∃ s ∈ δ.support, s.val ∈ E) →
      ∃ (b e : C) (ε : (componentGraph C).Walk b z), (∀ c ∈ ε.support, c ∈ δ.support) ∧
        (∀ c ∈ ε.support, c.val ∉ E) ∧ e.val ∈ E ∧ (componentGraph C).Adj e b := by
    intro a z δ
    induction δ with
    | nil =>
      rintro hz ⟨s, hs, hsE⟩
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hs
      exact absurd (hs ▸ hsE) hz
    | @cons a c z h δ ih =>
      rintro hz ⟨s, hs, hsE⟩
      by_cases hlater : ∃ s ∈ δ.support, s.val ∈ E
      · obtain ⟨b, e, ε, h1, h2, h3, h4⟩ := ih hz hlater
        refine ⟨b, e, ε, fun d hd => ?_, h2, h3, h4⟩
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ (h1 d hd)
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hs
        rcases hs with rfl | hs
        · refine ⟨c, s, δ, fun d hd => ?_, fun d hd hdE => hlater ⟨d, hd, hdE⟩, hsE, h⟩
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ hd
        · exact absurd ⟨s, hs, hsE⟩ hlater
  obtain ⟨z, x, δ, hδγ, hδ0, hzx, hx⟩ := first y w γ hw (hE0 y hyE)
  have hzE : z.val ∉ E := fun h => hx (hE1 z x h hzx)
  obtain ⟨b, e, ε, hεδ, hεE, heE, heb⟩ := last y z δ hzE ⟨y, δ.start_mem_support, hyE⟩
  have hgrid : ∀ a c : C, (componentGraph C).Adj a c → grid.Adj a.val c.val := by
    intro a c h
    obtain ⟨hnn, -⟩ := h
    exact ⟨hnn, rfl⟩
  set β : Finset (Vertex 2) := (ε.support.map Subtype.val).toFinset with hβ
  have hmemβ : ∀ s, s ∈ β ↔ ∃ c ∈ ε.support, c.val = s := by
    intro s
    rw [hβ, List.mem_toFinset, List.mem_map]
  have hbβ : b.val ∈ β := (hmemβ _).mpr ⟨b, ε.start_mem_support, rfl⟩
  have along : ∀ (a c : C) (q : (componentGraph C).Walk a c), (∀ d ∈ q.support, d.val ∈ β) →
      ∀ d ∈ q.support, Relation.ReflTransGen (StepIn β) a.val d.val := by
    intro a c q
    induction q with
    | nil =>
      intro _ d hd
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hd
      rw [hd]
    | @cons a m c h q ih =>
      intro hq d hd
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact .refl
      · have hq' : ∀ d ∈ q.support, d.val ∈ β := fun d hd =>
          hq d (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hd)
        exact .head ⟨hq a (by simp), hq' m q.start_mem_support, hgrid _ _ h⟩ (ih hq' d hd)
  refine ⟨β, z, x, siteConnected_of_reach hbβ fun s hs => ?_, fun s hs => ?_, ?_,
    ⟨b.val, hbβ, e.val, heE, (hgrid _ _ heb).symm⟩, fun a ha => ?_,
    (hmemβ _).mpr ⟨z, ε.end_mem_support, rfl⟩, hzx, hx⟩
  · obtain ⟨c, hc, rfl⟩ := (hmemβ s).mp hs
    exact along b z ε (fun d hd => (hmemβ _).mpr ⟨d, hd, rfl⟩) c hc
  · obtain ⟨c, hc, rfl⟩ := (hmemβ s).mp hs
    exact ⟨c, hδγ c (hεδ c hc), rfl⟩
  · refine Finset.disjoint_left.mpr fun s hsE hsβ => ?_
    obtain ⟨c, hc, rfl⟩ := (hmemβ s).mp hsβ
    exact hεE c hc hsE
  · obtain ⟨c, hc, hca⟩ := (hmemβ _).mp ha
    have : c = a := Subtype.ext hca
    exact this ▸ hδ0 c (hεδ c hc)

end RigidityZeroSets

#print axioms RigidityZeroSets.farSites_holds
#print axioms RigidityZeroSets.firstHit_holds
