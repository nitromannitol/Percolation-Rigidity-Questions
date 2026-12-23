import RigidityZeroSets.CutB5

/-
A piece of the answer to the planar case of Problem 1.7 of Bou-Rabee, Cooperman and Dario:
in dimension two the printed statement is false.

Four facts about the tiles near a finite set and the outer boundary of this set of tiles:
it is connected, the complement has one component which contains everything far away, the
edges between the two are connected, and every line through the set crosses two of them.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical

namespace RigidityZeroSets

open LatticeProb.Percolation

private lemma grid_adj_update (x : Vertex 2) (j : Fin 2) (a : ℤ) (h : a = x j + 1 ∨ a = x j - 1) :
    grid.Adj x (Function.update x j a) := by
  have key : Function.update x j a = x + LatticeProb.unit j ∨
      x = Function.update x j a + LatticeProb.unit j := by
    rcases h with h | h
    · left
      funext i
      by_cases hi : i = j
      · subst hi
        simp [LatticeProb.unit, h]
      · simp [LatticeProb.unit, hi]
    · right
      funext i
      by_cases hi : i = j
      · subst hi
        simp [LatticeProb.unit, h]
      · simp [LatticeProb.unit, hi]
  exact ⟨⟨j, key⟩, rfl⟩

/-- One step of a walk which stays in `A`. -/
private def stepIn (A : Set (Vertex 2)) (u v : Vertex 2) : Prop :=
  grid.Adj u v ∧ v ∈ A

private lemma walk_line (A : Set (Vertex 2)) (x : Vertex 2) (j : Fin 2) (a : ℤ)
    (h : ∀ b, min (x j) a ≤ b → b ≤ max (x j) a → Function.update x j b ∈ A) :
    Relation.ReflTransGen (stepIn A) x (Function.update x j a) := by
  suffices H : ∀ n : ℕ, ∀ a : ℤ, (a - x j).natAbs = n →
      (∀ b, min (x j) a ≤ b → b ≤ max (x j) a → Function.update x j b ∈ A) →
      Relation.ReflTransGen (stepIn A) x (Function.update x j a) from H _ a rfl h
  intro n
  induction n with
  | zero =>
    intro a ha _
    have : a = x j := by omega
    rw [this, Function.update_eq_self]
  | succ n ih =>
    intro a ha h
    obtain ⟨c, hc, hca, hcn⟩ : ∃ c : ℤ, (c - x j).natAbs = n ∧ (a = c + 1 ∨ a = c - 1) ∧
        (min (x j) a ≤ c ∧ c ≤ max (x j) a) := by
      rcases le_total (x j) a with hle | hle
      · exact ⟨a - 1, by omega, by omega, by omega⟩
      · exact ⟨a + 1, by omega, by omega, by omega⟩
    have h1 := ih c hc (fun b hb1 hb2 => h b (by omega) (by omega))
    refine h1.tail ⟨?_, h a (by omega) (by omega)⟩
    have := grid_adj_update (Function.update x j c) j a (by simpa using hca)
    simpa using this

private lemma reachable_of_walk (A : Set (Vertex 2)) {x y : Vertex 2} (hx : x ∈ A)
    (h : Relation.ReflTransGen (stepIn A) x y) :
    ∃ hy : y ∈ A, (grid.induce A).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction h with
  | refl => exact ⟨hx, SimpleGraph.Reachable.refl _⟩
  | tail _ hstep ih =>
    obtain ⟨hb, hr⟩ := ih
    exact ⟨hstep.2, hr.trans (SimpleGraph.Adj.reachable (by exact hstep.1))⟩

private lemma update_two (x y : Vertex 2) :
    Function.update (Function.update x 0 (y 0)) 1 (y 1) = y := by
  funext i
  fin_cases i <;> simp

/-! ## The unbounded component -/

theorem outerComponent_holds : OuterComponent := by
  intro N hN
  set R : ℕ := hN.toFinset.sup (fun x => (linf 0 x).toNat) with hR
  have hbound : ∀ x ∈ N, linf 0 x ≤ R := by
    intro x hx
    have h1 : (linf 0 x).toNat ≤ R :=
      Finset.le_sup (f := fun x => (linf 0 x).toNat) (hN.mem_toFinset.2 hx)
    omega
  have hoff : ∀ (x : Vertex 2) (k : Fin 2), (R : ℤ) < |x k| → x ∈ Nᶜ := by
    intro x k hk hx
    have h1 := hbound x hx
    have h2 : |x k| ≤ linf 0 x := by
      unfold linf
      fin_cases k <;> simp
    omega
  set z : Vertex 2 := ![(R : ℤ) + 1, 0] with hz
  have hz0 : z 0 = (R : ℤ) + 1 := by simp [hz]
  have hRabs : (R : ℤ) < |(R : ℤ) + 1| := by
    rw [abs_of_nonneg (by positivity)]
    omega
  have hzN : z ∈ Nᶜ := hoff z 0 (by rw [hz0]; exact hRabs)
  set F : Set (Vertex 2) := {y | Relation.ReflTransGen (stepIn Nᶜ) z y} with hF
  have hFN : ∀ y ∈ F, y ∈ Nᶜ := fun y hy => (reachable_of_walk Nᶜ hzN hy).1
  have hzF : z ∈ F := Relation.ReflTransGen.refl
  have houter : ∀ y : Vertex 2, (R : ℤ) < linf 0 y → y ∈ F := by
    intro y hy
    have h01 : (R : ℤ) < |y 0| ∨ (R : ℤ) < |y 1| := by
      unfold linf at hy
      simpa using lt_max_iff.1 hy
    rcases h01 with h0 | h1
    · have s1 : Relation.ReflTransGen (stepIn Nᶜ) z (Function.update z 1 ((R : ℤ) + 1)) := by
        refine walk_line Nᶜ z 1 _ (fun b _ _ => hoff _ 0 ?_)
        rw [Function.update_of_ne (by decide), hz0]
        exact hRabs
      set w := Function.update z 1 ((R : ℤ) + 1) with hw
      have s2 : Relation.ReflTransGen (stepIn Nᶜ) w (Function.update w 0 (y 0)) := by
        refine walk_line Nᶜ w 0 _ (fun b _ _ => hoff _ 1 ?_)
        rw [Function.update_of_ne (by decide), hw, Function.update_self]
        exact hRabs
      set v := Function.update w 0 (y 0) with hv
      have s3 : Relation.ReflTransGen (stepIn Nᶜ) v (Function.update v 1 (y 1)) := by
        refine walk_line Nᶜ v 1 _ (fun b _ _ => hoff _ 0 ?_)
        rw [Function.update_of_ne (by decide), hv, Function.update_self]
        exact h0
      have hvy : Function.update v 1 (y 1) = y := by
        funext i
        fin_cases i <;> simp [hv, hw]
      rw [hvy] at s3
      exact (s1.trans s2).trans s3
    · have s1 : Relation.ReflTransGen (stepIn Nᶜ) z (Function.update z 1 (y 1)) := by
        refine walk_line Nᶜ z 1 _ (fun b _ _ => hoff _ 0 ?_)
        rw [Function.update_of_ne (by decide), hz0]
        exact hRabs
      set w := Function.update z 1 (y 1) with hw
      have s2 : Relation.ReflTransGen (stepIn Nᶜ) w (Function.update w 0 (y 0)) := by
        refine walk_line Nᶜ w 0 _ (fun b _ _ => hoff _ 1 ?_)
        rw [Function.update_of_ne (by decide), hw, Function.update_self]
        exact h1
      have hwy : Function.update w 0 (y 0) = y := by
        funext i
        fin_cases i <;> simp [hw]
      rw [hwy] at s2
      exact s1.trans s2
  refine ⟨F, R, ?_, ?_, ?_, hbound, houter⟩
  · rw [Set.disjoint_left]
    exact fun y hy => hFN y hy
  · have hreach : ∀ y, ∀ hy : Relation.ReflTransGen (stepIn Nᶜ) z y,
        (grid.induce F).Reachable ⟨z, hzF⟩ ⟨y, hy⟩ := by
      intro y hy
      induction hy with
      | refl => exact SimpleGraph.Reachable.refl _
      | tail hab hstep ih => exact ih.trans (SimpleGraph.Adj.reachable (by exact hstep.1))
    exact (SimpleGraph.connected_iff_exists_forall_reachable _).2
      ⟨⟨z, hzF⟩, fun w => hreach w.1 w.2⟩
  · intro x hx y hxy hy
    by_contra h
    exact hy (Relation.ReflTransGen.tail hx ⟨hxy, h⟩)

/-! ## Two boundary edges on every line -/

private lemma next_mem_outer (N F : Set (Vertex 2))
    (hcl : ∀ x ∈ F, ∀ y, grid.Adj x y → y ∉ F → y ∈ N)
    (R : ℕ) (hfar : ∀ y : Vertex 2, (R : ℤ) < linf 0 y → y ∈ F)
    (i : Vertex 2) (j : Fin 2) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hray : ∀ t : ℤ, 1 ≤ t → Function.update i j (i j + σ * t) ∉ N) :
    Function.update i j (i j + σ) ∈ F := by
  have H : ∀ n : ℕ, ∀ t : ℤ, 1 ≤ t → (R : ℤ) + |i j| + 1 ≤ t + n →
      Function.update i j (i j + σ * t) ∈ F := by
    intro n
    induction n with
    | zero =>
      intro t ht hbig
      apply hfar
      have h1 : (R : ℤ) < |i j + σ * t| := by
        rcases hσ with rfl | rfl
        · have := neg_abs_le (i j)
          have := le_abs_self (i j + 1 * t)
          push_cast at hbig
          omega
        · have := le_abs_self (i j)
          have := neg_le_abs (i j + -1 * t)
          push_cast at hbig
          omega
      have h2 : |i j + σ * t| ≤ linf 0 (Function.update i j (i j + σ * t)) := by
        have h3 : |Function.update i j (i j + σ * t) j| ≤
            linf 0 (Function.update i j (i j + σ * t)) := by
          unfold linf
          generalize Function.update i j (i j + σ * t) = p
          fin_cases j <;> simp
        simpa using h3
      omega
    | succ n ih =>
      intro t ht hbig
      have h1 := ih (t + 1) (by omega) (by push_cast at hbig ⊢; omega)
      by_contra hc
      refine hray t ht (hcl _ h1 _ ?_ hc)
      have := grid_adj_update (Function.update i j (i j + σ * (t + 1))) j (i j + σ * t)
        (by
          rw [Function.update_self]
          rcases hσ with rfl | rfl <;> omega)
      simpa using this
  have := H ((R : ℤ) + |i j| + 1).toNat 1 le_rfl (by
    have := abs_nonneg (i j)
    omega)
  simpa using this

theorem twoEdgesPerLine_holds : TwoEdgesPerLine := by
  intro N F hN hcl R _ hfar hfin k
  obtain ⟨j, hjk⟩ : ∃ j : Fin 2, k ≠ j := by
    fin_cases k
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  -- the extreme points of `N` on a line, in the direction `σ`
  have hext : ∀ σ : ℤ, σ = 1 ∨ σ = -1 → ∀ x ∈ N, ∃ i ∈ N, i k = x k ∧
      (∀ y ∈ N, y k = x k → σ * y j ≤ σ * i j) ∧
      Function.update i j (i j + σ) ∈ F := by
    intro σ hσ x hx
    have hne : (hN.toFinset.filter fun y => y k = x k).Nonempty :=
      ⟨x, Finset.mem_filter.2 ⟨hN.mem_toFinset.2 hx, rfl⟩⟩
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ (fun y => σ * y j) hne
    rw [Finset.mem_filter, hN.mem_toFinset] at hi
    have hmax' : ∀ y ∈ N, y k = x k → σ * y j ≤ σ * i j := fun y hy hyk =>
      hmax y (Finset.mem_filter.2 ⟨hN.mem_toFinset.2 hy, hyk⟩)
    refine ⟨i, hi.1, hi.2, hmax', next_mem_outer N F hcl R hfar i j σ hσ ?_⟩
    intro t ht hmem
    have h1 := hmax' _ hmem (by rw [Function.update_of_ne hjk]; exact hi.2)
    rw [Function.update_self] at h1
    rcases hσ with rfl | rfl <;> omega
  have hedge : ∀ (σ : ℤ), σ = 1 ∨ σ = -1 → ∀ i ∈ N, Function.update i j (i j + σ) ∈ F →
      s(i, Function.update i j (i j + σ)) ∈ boundaryEdges N F := by
    intro σ hσ i hi ho
    refine ⟨i, hi, _, ho, grid_adj_update i j _ ?_, rfl⟩
    rcases hσ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by ring)
  constructor
  · set σ : Bool → ℤ := fun b => if b then 1 else -1 with hσdef
    have hσ : ∀ b, σ b = 1 ∨ σ b = -1 := fun b => by cases b <;> simp [hσdef]
    set I : Finset ℤ := hN.toFinset.image (fun x => x k) with hI
    have hImem : ∀ v ∈ I, ∃ x ∈ N, x k = v := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
      exact ⟨x, hN.mem_toFinset.1 hx, rfl⟩
    have hcard : ((fun x : Vertex 2 => x k) '' N).ncard = I.card := by
      rw [← Set.ncard_coe_finset, hI, Finset.coe_image, hN.coe_toFinset]
    have hch : ∀ p : ℤ × Bool, p.1 ∈ I → ∃ i ∈ N, i k = p.1 ∧
        (∀ y ∈ N, y k = p.1 → σ p.2 * y j ≤ σ p.2 * i j) ∧
        Function.update i j (i j + σ p.2) ∈ F := by
      intro p hp
      obtain ⟨x, hx, hxk⟩ := hImem _ hp
      rw [← hxk]
      exact hext (σ p.2) (hσ p.2) x hx
    choose! top htopN htopk htopmax htopF using hch
    have hle : (I ×ˢ (Finset.univ : Finset Bool)).card ≤ hfin.toFinset.card := by
      refine Finset.card_le_card_of_injOn
        (fun p => s(top p, Function.update (top p) j (top p j + σ p.2))) ?_ ?_
      · intro p hp
        have hp1 : p.1 ∈ I := (Finset.mem_product.1 hp).1
        exact hfin.mem_toFinset.2 (hedge _ (hσ _) _ (htopN p hp1) (htopF p hp1))
      · intro p hp q hq hpq
        have hp1 : p.1 ∈ I := (Finset.mem_product.1 hp).1
        have hq1 : q.1 ∈ I := (Finset.mem_product.1 hq).1
        have hpk := htopk p hp1
        have hqk := htopk q hq1
        rcases Sym2.eq_iff.1 hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hfst : p.1 = q.1 := by rw [← hpk, ← hqk, h1]
          have h3 := congrFun h2 j
          rw [Function.update_self, Function.update_self, h1] at h3
          have h4 : σ p.2 = σ q.2 := by omega
          have hsnd : p.2 = q.2 := by
            revert h4
            cases p.2 <;> cases q.2 <;> simp [hσdef]
          exact Prod.ext hfst hsnd
        · have hfst : p.1 = q.1 := by
            have h3 := congrFun h1 k
            rw [Function.update_of_ne hjk] at h3
            rw [← hpk, ← hqk, h3]
          have h3 := congrFun h1 j
          rw [Function.update_self] at h3
          have h4 := congrFun h2 j
          rw [Function.update_self] at h4
          have h5 : σ q.2 = - σ p.2 := by omega
          have h6 := htopmax p hp1 (top q) (htopN q hq1) (by rw [hqk, hfst])
          rcases hσ p.2 with h | h
          · rw [h] at h6 h5
            omega
          · rw [h] at h6 h5
            omega
    rw [hcard, Set.ncard_eq_toFinset_card _ hfin]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at hle
    omega
  · intro x hx
    obtain ⟨i, hi, hik, _, hiF⟩ := hext 1 (Or.inl rfl) x hx
    exact ⟨i, hi, hik, _, hedge 1 (Or.inl rfl) i hi hiF, Sym2.mem_mk_left _ _⟩

/-! ## The tiles near the set -/

private lemma tileOf_close (K : ℕ) (hK : 4 ≤ K) (x y : Vertex 2) (h : linf x y ≤ 2) :
    linf (tileOf K y) (tileOf K x) ≤ 1 := by
  have key : ∀ a b : ℤ, |a - b| ≤ 2 →
      (a + (K : ℤ) / 2) / (K : ℤ) ≤ (b + (K : ℤ) / 2) / (K : ℤ) + 1 := by
    intro a b hab
    have hK0 : (0 : ℤ) < K := by omega
    have h1 : a + (K : ℤ) / 2 ≤ b + (K : ℤ) / 2 + 1 * (K : ℤ) := by
      have := (abs_le.1 hab).2
      omega
    have h2 := Int.ediv_le_ediv hK0 h1
    rwa [Int.add_mul_ediv_right _ _ hK0.ne'] at h2
  have hk : ∀ k : Fin 2, |tileOf K y k - tileOf K x k| ≤ 1 := by
    intro k
    have hxy : |x k - y k| ≤ 2 := by
      unfold linf at h
      fin_cases k
      · exact le_trans (le_max_left _ _) h
      · exact le_trans (le_max_right _ _) h
    have h1 := key (x k) (y k) hxy
    have h2 := key (y k) (x k) (by rwa [abs_sub_comm])
    unfold tileOf
    rw [abs_le]
    omega
  exact max_le (hk 0) (hk 1)

theorem nearTilesConnected_holds : NearTilesConnected := by
  intro K hK S hS hcon hne
  constructor
  · have hsub : nearTiles K S ⊆ ⋃ x ∈ S,
        (↑(Finset.Icc (fun k => tileOf K x k - 1) (fun k => tileOf K x k + 1)) :
          Set (Vertex 2)) := by
      rintro i ⟨x, hx, hix⟩
      refine Set.mem_biUnion hx ?_
      have h0 := abs_le.1 (le_trans (le_max_left _ _) hix)
      have h1 := abs_le.1 (le_trans (le_max_right _ _) hix)
      rw [Finset.coe_Icc, Set.mem_Icc]
      constructor <;> intro k <;> fin_cases k <;> simp <;> omega
    exact (hS.biUnion (fun _ _ => Finset.finite_toSet _)).subset hsub
  have hblock : ∀ x ∈ S, ∀ i : Vertex 2, linf i (tileOf K x) ≤ 1 →
      Relation.ReflTransGen (stepIn (nearTiles K S)) (tileOf K x) i := by
    intro x hx i hi
    set t := tileOf K x with ht
    have h0 := abs_le.1 (le_trans (le_max_left _ _) hi)
    have h1 := abs_le.1 (le_trans (le_max_right _ _) hi)
    have hmem : ∀ p : Vertex 2, |p 0 - t 0| ≤ 1 → |p 1 - t 1| ≤ 1 → p ∈ nearTiles K S :=
      fun p hp0 hp1 => ⟨x, hx, max_le hp0 hp1⟩
    have s1 : Relation.ReflTransGen (stepIn (nearTiles K S)) t (Function.update t 0 (i 0)) := by
      refine walk_line _ t 0 _ (fun b hb1 hb2 => hmem _ ?_ ?_)
      · rw [Function.update_self, abs_le]
        omega
      · rw [Function.update_of_ne (by decide)]
        simp
    set w := Function.update t 0 (i 0) with hw
    have hw0 : w 0 = i 0 := by simp [hw]
    have hw1 : w 1 = t 1 := by simp [hw]
    have s2 : Relation.ReflTransGen (stepIn (nearTiles K S)) w (Function.update w 1 (i 1)) := by
      refine walk_line _ w 1 _ (fun b hb1 hb2 => hmem _ ?_ ?_)
      · rw [Function.update_of_ne (by decide), hw0, abs_le]
        omega
      · rw [Function.update_self, abs_le]
        rw [hw1] at hb1 hb2
        omega
    have hwi : Function.update w 1 (i 1) = i := update_two t i
    rw [hwi] at s2
    exact s1.trans s2
  have hself : ∀ x ∈ S, tileOf K x ∈ nearTiles K S := fun x hx => ⟨x, hx, by simp [linf]⟩
  obtain ⟨x0, hx0⟩ := hne
  have hchain : ∀ x ∈ S,
      Relation.ReflTransGen (stepIn (nearTiles K S)) (tileOf K x0) (tileOf K x) := by
    intro x hx
    have h := hcon x0 hx0 x hx
    clear hx
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hab hstep ih =>
      have hbS : b ∈ S := by
        cases hab with
        | refl => exact hx0
        | tail _ h => exact h.1
      exact ih.trans (hblock b hbS _ (tileOf_close K hK b c hstep.2))
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2
    ⟨⟨tileOf K x0, hself x0 hx0⟩, ?_⟩
  rintro ⟨i, x, hx, hix⟩
  exact (reachable_of_walk _ (hself x0 hx0) ((hchain x hx).trans (hblock x hx i hix))).2

/-! ## The edges between the two -/

private lemma exists_exit (F : Set (Vertex 2)) {a b : Vertex 2} (ha : a ∈ F) (hb : b ∉ F)
    (h : Relation.ReflTransGen (stepIn Set.univ) a b) :
    ∃ u ∈ F, ∃ v, v ∉ F ∧ grid.Adj u v := by
  induction h with
  | refl => exact absurd ha hb
  | @tail c d _ hstep ih =>
    by_cases hc : c ∈ F
    · exact ⟨c, hc, d, hb, hstep.1⟩
    · exact ih hc

theorem boundaryEdgesConnected_holds : BoundaryEdgesConnected := by
  intro hb hs N F hN hNc hFc hd hcl
  have hfin : (boundaryEdges N F).Finite := by
    have hsub : boundaryEdges N F ⊆ ⋃ i ∈ N, ⋃ k : Fin 2,
        ({s(i, i + LatticeProb.unit k), s(i, i - LatticeProb.unit k)} :
          Set (Sym2 (Vertex 2))) := by
      rintro g ⟨i, hi, o, _, hadj, rfl⟩
      obtain ⟨⟨k, hk⟩, -⟩ := hadj
      refine Set.mem_biUnion hi (Set.mem_iUnion.2 ⟨k, ?_⟩)
      rcases hk with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [Set.mem_singleton_iff, h, add_sub_cancel_right])
    exact (hN.biUnion (fun _ _ => Set.finite_iUnion (fun _ => Set.toFinite _))).subset hsub
  refine ⟨hfin, ?_⟩
  -- there is one edge between the two, since the lattice is connected
  obtain ⟨⟨a, haN⟩⟩ := hNc.nonempty
  obtain ⟨⟨c, hcF⟩⟩ := hFc.nonempty
  have hca : Relation.ReflTransGen (stepIn Set.univ) c a := by
    have s1 := walk_line Set.univ c 0 (a 0) (fun _ _ _ => Set.mem_univ _)
    have s2 := walk_line Set.univ (Function.update c 0 (a 0)) 1 (a 1)
      (fun _ _ _ => Set.mem_univ _)
    rw [update_two c a] at s2
    exact s1.trans s2
  obtain ⟨u, huF, v, hvF, huv⟩ := exists_exit F hcF (Set.disjoint_left.1 hd haN) hca
  have hvN : v ∈ N := hcl u huF v huv hvF
  have h0 : s(v, u) ∈ boundaryEdges N F := ⟨v, hvN, u, huF, huv.symm, rfl⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨s(v, u), h0⟩, ?_⟩
  rintro ⟨g, hg⟩
  obtain ⟨i, hi, o, ho, hio, rfl⟩ := hg
  have key : ∀ g',
      Relation.ReflTransGen (fun g g' : Sym2 (Vertex 2) => coarseGraph.Adj g g' ∧
        ∃ a ∈ N, ∃ b ∈ F, g' = s(a, b)) s(v, u) g' →
      ∃ h : g' ∈ boundaryEdges N F,
        (coarseGraph.induce (boundaryEdges N F)).Reachable ⟨s(v, u), h0⟩ ⟨g', h⟩ := by
    intro g' h
    induction h with
    | refl => exact ⟨h0, SimpleGraph.Reachable.refl _⟩
    | @tail g1 g2 _ hstep ih =>
      obtain ⟨h1, hr⟩ := ih
      obtain ⟨hadj, a', ha', b', hb', rfl⟩ := hstep
      have h2 : s(a', b') ∈ boundaryEdges N F :=
        ⟨a', ha', b', hb', (SimpleGraph.mem_edgeSet grid).1 hadj.2.2.1, rfl⟩
      exact ⟨h2, hr.trans (SimpleGraph.Adj.reachable (by exact hadj))⟩
  exact (key _ (hb hs N F hNc hFc hd hcl v u i o hvN huF huv.symm hi ho hio)).2

end RigidityZeroSets

#print axioms RigidityZeroSets.outerComponent_holds
#print axioms RigidityZeroSets.twoEdgesPerLine_holds
#print axioms RigidityZeroSets.nearTilesConnected_holds
#print axioms RigidityZeroSets.boundaryEdgesConnected_holds
