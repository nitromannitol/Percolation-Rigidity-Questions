import IntegerRigidity.CutD
import IntegerRigidity.BoxProof

/-!
Putting the path back: with the path open and no other bond joining the interior of the cube to the
cluster, the corrected plane has a definite gradient along the first edge of the path. For
Problem 1.4.

The function which is the outer plane minus a multiple of a dipole potential on the outer cluster,
and linear along the path, is a corrected plane of the whole configuration.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology

namespace IntegerRigidity.CutD

open LatticeProb.Percolation Rigidity.External Rigidity.Proofs.S6.SingleExit
open LatticeProb.Graph

variable {d : ℕ} {ω : Configuration d}

/-! ### Open edges of the outer configuration -/

/-- The bond from `x` to `y` is a bond of the cube with an end inside. -/
private def Inner (K : ℕ) (x y : Vertex d) : Prop :=
  x ∈ cube (0 : Vertex d) K ∧ y ∈ cube (0 : Vertex d) K ∧
    (x ∈ innerCube (0 : Vertex d) K ∨ y ∈ innerCube (0 : Vertex d) K)

private lemma isInteriorBond_iff (K : ℕ) {x y : Vertex d}
    (h : (nearestNeighborGraph d).Adj x y) :
    IsInteriorBond K (bondOfAdjacent h) ↔ Inner K x y := by
  constructor
  · rintro ⟨x', y', h', he, hx, hy, hin⟩
    have hs : s(x, y) = s(x', y') := congrArg Subtype.val he
    rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hx, hy, hin⟩
    · exact ⟨hy, hx, hin.symm⟩
  · rintro ⟨hx, hy, hin⟩
    exact ⟨x, y, h, rfl, hx, hy, hin⟩

private lemma outer_adj_iff (K : ℕ) (x y : Vertex d) :
    (openGraph (outer K ω)).Adj x y ↔ (openGraph ω).Adj x y ∧ ¬ Inner K x y := by
  classical
  constructor
  · rintro ⟨h, ho⟩
    unfold outer at ho
    by_cases hb : IsInteriorBond K (bondOfAdjacent h)
    · rw [if_pos hb] at ho
      exact absurd ho Bool.false_ne_true
    · rw [if_neg hb] at ho
      exact ⟨⟨h, ho⟩, fun hc => hb ((isInteriorBond_iff K h).2 hc)⟩
  · rintro ⟨⟨h, ho⟩, hn⟩
    refine ⟨h, ?_⟩
    unfold outer
    rw [if_neg (fun hb => hn ((isInteriorBond_iff K h).1 hb))]
    exact ho

/-- A neighbour of an inner vertex lies in the cube. -/
private lemma mem_cube_of_adj {K : ℕ} {x y : Vertex d} (h : (openGraph ω).Adj x y)
    (hx : x ∈ innerCube (0 : Vertex d) K) : y ∈ cube (0 : Vertex d) K := by
  intro k
  have h1 := hx k
  obtain ⟨i, h2 | h2⟩ := LatticeProb.Graph.Zd.adj_iff.mp (openGraph_le ω h)
  all_goals
    have h3 := congrFun h2 k
    rw [Pi.zero_apply, sub_zero] at h1 ⊢
    rw [abs_lt] at h1
    rw [abs_le]
    by_cases hk : k = i
    · subst hk
      simp [LatticeProb.unit] at h3
      omega
    · simp [LatticeProb.unit, hk] at h3
      omega

/-! ### The Laplacian in ambient form -/

private lemma lap_ambient (C : OpenComponent ω) (f : C → ℝ) (F : Vertex d → ℝ)
    (hF : ∀ y : C, f y = F y.val) (y : C) (S : Finset (Vertex d))
    (hS : ∀ v, v ∈ S ↔ (openGraph ω).Adj y.val v) :
    componentLaplacian C f y = ∑ v ∈ S, (F v - F y.val) := by
  classical
  unfold componentLaplacian
  refine Finset.sum_bij (fun z _ => z.val) ?_ ?_ ?_ ?_
  · intro z hz
    rw [SimpleGraph.mem_neighborFinset] at hz
    exact (hS _).2 hz
  · intro z _ z' _ h
    exact Subtype.ext h
  · intro v hv
    have h := (hS v).1 hv
    have hvC : v ∈ C.supp := (C.mem_supp_congr_adj h).1 y.2
    exact ⟨⟨v, hvC⟩, (SimpleGraph.mem_neighborFinset _ _ _).2 h, rfl⟩
  · intro z _
    rw [hF, hF]

/-! ### The drop of a dipole potential along a walk -/

/-- A potential whose energy is at most twice its drop between the ends of a walk has a drop
between `0` and the length of the walk. -/
private lemma drop_bound (U : Vertex d → ℝ) {a b : Vertex d} (q : (openGraph ω).Walk a b)
    (hq : q.IsPath) (N : ℕ) (hN : q.length ≤ N)
    (hE : IntegerRigidity.CutBox.finEnergy ω U q.support.toFinset ≤ 2 * (U b - U a)) :
    0 ≤ U b - U a ∧ U b - U a ≤ N := by
  classical
  have h1 := IntegerRigidity.CutBox.two_mul_sum_darts_le U q hq
  have hnd : q.darts.Nodup := SimpleGraph.Walk.darts_nodup_of_support_nodup hq.support_nodup
  have h2 : ∑ e ∈ q.darts.toFinset, (U e.snd - U e.fst) = U b - U a := by
    rw [List.sum_toFinset _ hnd]
    exact IntegerRigidity.CutBox.sum_darts_sub U q
  have h3 := sq_sum_le_card_mul_sum_sq (s := q.darts.toFinset)
    (f := fun e => U e.snd - U e.fst)
  rw [h2] at h3
  have h4 : (q.darts.toFinset.card : ℝ) ≤ N := by
    rw [List.toFinset_card_of_nodup hnd, SimpleGraph.Walk.length_darts]
    exact_mod_cast hN
  have h5 : 0 ≤ ∑ e ∈ q.darts.toFinset, (U e.snd - U e.fst) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h6 : ∑ e ∈ q.darts.toFinset, (U e.snd - U e.fst) ^ 2 ≤ U b - U a := by linarith
  have h7 : 0 ≤ U b - U a := h5.trans h6
  refine ⟨h7, ?_⟩
  have h8 : (U b - U a) ^ 2 ≤ N * (U b - U a) :=
    h3.trans (mul_le_mul h4 h6 h5 (Nat.cast_nonneg _))
  rcases h7.eq_or_lt with h9 | h9
  · rw [← h9]
    exact Nat.cast_nonneg _
  · rw [sq] at h8
    exact le_of_mul_le_mul_right h8 h9

/-! ### The part -/

theorem insertPath_holds : InsertPath := by
  intro hPot d _ hd ω K P A C hP hE1 hG _ h₀ h₁ a c ha hc N hwalk
  classical
  obtain ⟨hhead, hlast, hnd, hchain, hcube, hinner, hlen, -⟩ := hP
  set n := P.length with hn
  set p : ℕ → Vertex d := fun k => P.getD k 0 with hp
  -- the path as a sequence
  have hpget : ∀ k (hk : k < P.length), p k = P[k] := fun k hk =>
    List.getD_eq_getElem _ _ hk
  have hpinj : ∀ k l, k < n → l < n → p k = p l → k = l := by
    intro k l hk hl h
    rw [hpget k hk, hpget l hl] at h
    exact (List.Nodup.getElem_inj_iff hnd).1 h
  have hp0 : p 0 = A := by
    have h0 : 0 < P.length := by omega
    rw [hpget 0 h0]
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] at hhead
    exact Option.some.inj hhead
  have hpC : p (n - 1) = C := by
    have h0 : n - 1 < P.length := by omega
    rw [hpget _ h0]
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem h0] at hlast
    exact Option.some.inj hlast
  have hstep : ∀ k, k + 1 < n → (nearestNeighborGraph d).Adj (p k) (p (k + 1)) := by
    intro k hk
    rw [hpget k (by omega), hpget (k + 1) hk]
    exact List.isChain_iff_getElem.1 hchain k hk
  have hpcube : ∀ k, k < n → p k ∈ cube (0 : Vertex d) K := by
    intro k hk
    rw [hpget k hk]
    exact hcube _ (List.getElem_mem _)
  have hmid : ∀ k, 1 ≤ k → k + 1 < n → p k ∈ P.tail.dropLast := by
    intro k hk1 hk2
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h1 : j < P.tail.dropLast.length := by
      rw [List.length_dropLast, List.length_tail]
      omega
    have h2 : P.tail.dropLast[j] = p (j + 1) := by
      rw [List.getElem_dropLast, List.getElem_tail, hpget (j + 1) (by omega)]
    rw [← h2]
    exact List.getElem_mem _
  have hpin : ∀ k, 1 ≤ k → k + 1 < n → p k ∈ innerCube (0 : Vertex d) K :=
    fun k hk1 hk2 => hinner _ (hmid k hk1 hk2)
  have hedge : ∀ x y : Vertex d, PathEdge P x y ↔
      ∃ k, k + 1 < n ∧ (p k = x ∧ p (k + 1) = y ∨ p k = y ∧ p (k + 1) = x) := by
    have key : ∀ x y : Vertex d,
        (x, y) ∈ P.zip P.tail ↔ ∃ k, k + 1 < n ∧ p k = x ∧ p (k + 1) = y := by
      intro x y
      rw [List.mem_iff_getElem]
      constructor
      · rintro ⟨k, hk, h⟩
        have hk' : k + 1 < n := by
          rw [List.length_zip, List.length_tail] at hk
          omega
        rw [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at h
        exact ⟨k, hk', by rw [hpget k (by omega)]; exact h.1,
          by rw [hpget (k + 1) hk']; exact h.2⟩
      · rintro ⟨k, hk, h1, h2⟩
        have hk' : k < (P.zip P.tail).length := by
          rw [List.length_zip, List.length_tail]
          omega
        refine ⟨k, hk', ?_⟩
        rw [List.getElem_zip, List.getElem_tail, ← hpget k (by omega), ← hpget (k + 1) hk, h1, h2]
    intro x y
    unfold PathEdge
    rw [key, key]
    constructor
    · rintro (⟨k, hk, h⟩ | ⟨k, hk, h⟩)
      · exact ⟨k, hk, Or.inl h⟩
      · exact ⟨k, hk, Or.inr h⟩
    · rintro ⟨k, hk, h | h⟩
      · exact Or.inl ⟨k, hk, h⟩
      · exact Or.inr ⟨k, hk, h⟩
  -- what the local condition says
  have hE : ∀ x y : Vertex d, (nearestNeighborGraph d).Adj x y → Inner K x y →
      (PathEdge P x y → (openGraph ω).Adj x y) ∧
      (¬ PathEdge P x y → (x ∉ innerCube (0 : Vertex d) K ∨ y ∉ innerCube (0 : Vertex d) K ∨
        x ∈ P.tail.dropLast ∨ y ∈ P.tail.dropLast) → ¬ (openGraph ω).Adj x y) := by
    intro x y hxy h
    have h1 := hE1 x y hxy h.1 h.2.1 h.2.2
    simpa only [sub_zero] using h1
  have hpopen : ∀ k, k + 1 < n → (openGraph ω).Adj (p k) (p (k + 1)) := by
    intro k hk
    refine (hE _ _ (hstep k hk) ⟨hpcube k (by omega), hpcube _ hk, ?_⟩).1
      ((hedge _ _).2 ⟨k, hk, Or.inl ⟨rfl, rfl⟩⟩)
    rcases Nat.eq_zero_or_pos k with h | h
    · exact Or.inr (hpin (k + 1) (by omega) (by omega))
    · exact Or.inl (hpin k h hk)
  have hpnot : ∀ k, k + 1 < n → ¬ (openGraph (outer K ω)).Adj (p k) (p (k + 1)) := by
    intro k hk h
    refine ((outer_adj_iff K _ _).1 h).2 ⟨hpcube k (by omega), hpcube _ hk, ?_⟩
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exact Or.inr (hpin (k + 1) (by omega) (by omega))
    · exact Or.inl (hpin k h0 hk)
  -- the outer cluster stays off the interior
  let G₁ : OpenComponent (outer K ω) := uniqueInfiniteComponent h₁
  let G₀ : OpenComponent ω := uniqueInfiniteComponent h₀
  have hinf : G₁.supp.Infinite := uniqueInfiniteComponent_infinite h₁
  have hout : ∀ v ∈ G₁.supp, v ∉ innerCube (0 : Vertex d) K := by
    intro v hv hin
    obtain ⟨u, hu, huv⟩ := hinf.exists_notMem_finset {v}
    have hr : (openGraph (outer K ω)).Reachable v u := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv hu
      exact SimpleGraph.ConnectedComponent.exact (hv.trans hu.symm)
    obtain ⟨q⟩ := hr
    cases q with
    | nil => exact huv (Finset.mem_singleton_self _)
    | cons h _ =>
      have h1 := (outer_adj_iff K _ _).1 h
      refine h1.2 ⟨fun i => (hin i).le, mem_cube_of_adj h1.1 hin, Or.inl hin⟩
  have haA : A ∈ G₁.supp := by rw [← ha]; exact a.2
  have hcC : C ∈ G₁.supp := by rw [← hc]; exact c.2
  have hpnotin : ∀ k, 1 ≤ k → k + 1 < n → p k ∉ G₁.supp :=
    fun k hk1 hk2 h => hout _ h (hpin k hk1 hk2)
  -- the whole cluster contains the outer one and the path
  have hle : openGraph (outer K ω) ≤ openGraph ω := fun x y h => ((outer_adj_iff K _ _).1 h).1
  have hcomp : (openGraph ω).connectedComponentMk A = G₀ := by
    refine (eq_uniqueInfiniteComponent_iff h₀ _).2 (hinf.mono fun v hv => ?_)
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv haA ⊢
    exact SimpleGraph.ConnectedComponent.sound
      ((SimpleGraph.ConnectedComponent.exact (hv.trans haA.symm)).mono hle)
  have hmem₀ : ∀ v, v ∈ G₀.supp ↔ (openGraph ω).Reachable A v := by
    intro v
    rw [← hcomp, SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
      SimpleGraph.reachable_comm]
  have hAG₀ : A ∈ G₀.supp := (hmem₀ A).2 (SimpleGraph.Reachable.refl _)
  refine ⟨hAG₀, fun Φ₀ Φ₁ hΦ₀ hΦ₁ s t hs ht => ?_⟩
  have hsub : ∀ v ∈ G₁.supp, v ∈ G₀.supp := by
    intro v hv
    refine (hmem₀ v).2 ?_
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv haA
    exact (SimpleGraph.ConnectedComponent.exact (haA.trans hv.symm)).mono hle
  have hpG₀ : ∀ k, k < n → p k ∈ G₀.supp := by
    intro k
    induction k with
    | zero => intro _; rw [hp0]; exact hAG₀
    | succ k ih =>
      intro hk
      exact (G₀.mem_supp_congr_adj (hpopen k hk)).1 (ih (by omega))
  -- the open neighbours
  have hN1 : ∀ x ∈ G₁.supp, ∀ y, (openGraph ω).Adj x y → ¬ (openGraph (outer K ω)).Adj x y →
      x = A ∧ y = p 1 ∨ x = C ∧ y = p (n - 2) := by
    intro x hx y hxy hno
    have hI : Inner K x y := by
      by_contra h
      exact hno ((outer_adj_iff K _ _).2 ⟨hxy, h⟩)
    have hxni := hout x hx
    have hpe : PathEdge P x y := by
      by_contra h
      exact (hE x y (openGraph_le ω hxy) hI).2 h (Or.inl hxni) hxy
    obtain ⟨k, hk, h | h⟩ := (hedge x y).1 hpe
    · have hk0 : k = 0 := by
        by_contra h0
        exact hxni (h.1 ▸ hpin k (by omega) hk)
      subst hk0
      exact Or.inl ⟨h.1.symm.trans hp0, h.2.symm⟩
    · have hk1 : k + 1 = n - 1 := by
        by_contra h0
        exact hxni (h.2 ▸ hpin (k + 1) (by omega) (by omega))
      have hk2 : k = n - 2 := by omega
      refine Or.inr ⟨?_, ?_⟩
      · rw [← h.2, hk1, hpC]
      · rw [← h.1, hk2]
  have hNmid : ∀ k, 1 ≤ k → k + 1 < n → ∀ y, (openGraph ω).Adj (p k) y ↔
      y = p (k - 1) ∨ y = p (k + 1) := by
    intro k hk1 hk2 y
    constructor
    · intro h
      have hxin := hpin k hk1 hk2
      have hI : Inner K (p k) y :=
        ⟨hpcube k (by omega), mem_cube_of_adj h hxin, Or.inl hxin⟩
      have hpe : PathEdge P (p k) y := by
        by_contra hc'
        exact (hE _ _ (openGraph_le ω h) hI).2 hc' (Or.inr (Or.inr (Or.inl (hmid k hk1 hk2)))) h
      obtain ⟨l, hl, h' | h'⟩ := (hedge _ _).1 hpe
      · have hlk : l = k := hpinj l k (by omega) (by omega) h'.1
        exact Or.inr (by rw [← h'.2, hlk])
      · have hlk : l + 1 = k := hpinj (l + 1) k hl (by omega) h'.2
        refine Or.inl ?_
        rw [← h'.1]
        congr 1
        omega
    · rintro (rfl | rfl)
      · have h := hpopen (k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega] at h
        exact h.symm
      · exact hpopen k hk2
  -- the cluster is the outer cluster and the inside of the path
  have hG₀mem : ∀ v ∈ G₀.supp, v ∈ G₁.supp ∨ ∃ k, 1 ≤ k ∧ k + 1 < n ∧ v = p k := by
    have hclosed : ∀ x y : Vertex d, (openGraph ω).Adj x y →
        (x ∈ G₁.supp ∨ ∃ k, 1 ≤ k ∧ k + 1 < n ∧ x = p k) →
        (y ∈ G₁.supp ∨ ∃ k, 1 ≤ k ∧ k + 1 < n ∧ y = p k) := by
      intro x y hxy hx
      rcases hx with hx | ⟨k, hk1, hk2, rfl⟩
      · by_cases ho : (openGraph (outer K ω)).Adj x y
        · exact Or.inl ((G₁.mem_supp_congr_adj ho).1 hx)
        · rcases hN1 x hx y hxy ho with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact Or.inr ⟨1, le_rfl, by omega, rfl⟩
          · exact Or.inr ⟨n - 2, by omega, by omega, rfl⟩
      · rcases (hNmid k hk1 hk2 y).1 hxy with rfl | rfl
        · rcases Nat.lt_or_ge k 2 with h | h
          · rw [show k - 1 = 0 by omega, hp0]
            exact Or.inl haA
          · exact Or.inr ⟨k - 1, by omega, by omega, rfl⟩
        · rcases Nat.lt_or_ge (k + 2) n with h | h
          · exact Or.inr ⟨k + 1, by omega, h, rfl⟩
          · rw [show k + 1 = n - 1 by omega, hpC]
            exact Or.inl hcC
    have hwalk' : ∀ (x y : Vertex d) (q : (openGraph ω).Walk x y),
        (x ∈ G₁.supp ∨ ∃ k, 1 ≤ k ∧ k + 1 < n ∧ x = p k) →
        (y ∈ G₁.supp ∨ ∃ k, 1 ≤ k ∧ k + 1 < n ∧ y = p k) := by
      intro x y q
      induction q with
      | nil => exact id
      | cons h _ ih => exact fun hx => ih (hclosed _ _ h hx)
    intro v hv
    obtain ⟨q⟩ := (hmem₀ v).1 hv
    exact hwalk' _ _ q (Or.inl haA)
  -- the dipole potential on the outer cluster
  have hAC : A ≠ C := by
    intro h
    have := hpinj 0 (n - 1) (by omega) (by omega) (by rw [hp0, hpC, h])
    omega
  have hac : a ≠ c := fun h => hAC (by rw [← ha, ← hc, h])
  set ρ : G₁ → ℝ := fun x => (if x = c then 1 else 0) - (if x = a then 1 else 0) with hρ
  have hρ0 : ∀ x, x ∉ ({c, a} : Finset G₁) → ρ x = 0 := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp only [hρ, if_neg hx.1, if_neg hx.2, sub_zero]
  have hρc : ρ c = 1 := by simp only [hρ, if_true, if_neg hac.symm, sub_zero]
  have hρa : ρ a = -1 := by simp only [hρ, if_true, if_neg hac, zero_sub]
  have hρsum : ∑ x ∈ ({c, a} : Finset G₁), ρ x = 0 := by
    rw [Finset.sum_pair hac.symm, hρc, hρa]
    ring
  obtain ⟨w, hlap, ⟨M, hM⟩, henergy⟩ := hPot d (outer K ω) G₁ hinf ρ {c, a} hρ0 hρsum
  set W : Vertex d → ℝ := fun v => if hv : v ∈ G₁.supp then w ⟨v, hv⟩ else 0 with hW
  have hWw : ∀ x : G₁, w x = W x.val := by
    intro x
    change w x = dite (x.val ∈ G₁.supp) (fun hv => w ⟨x.val, hv⟩) (fun _ => 0)
    rw [dif_pos (show x.val ∈ G₁.supp from x.2)]
  have hWa : W A = w a := by rw [hWw, ha]
  have hWc : W C = w c := by rw [hWw, hc]
  -- the drop of the potential
  obtain ⟨wlk, hwlk⟩ := hwalk
  set q := wlk.bypass with hq
  have hqpath : q.IsPath := wlk.bypass_isPath
  have hqlen : q.length ≤ N := (wlk.length_bypass_le_length).trans hwlk
  have hqsupp : ∀ v ∈ q.support.toFinset, v ∈ G₁.supp := by
    intro v hv
    have h1 : (openGraph (outer K ω)).Reachable A v :=
      ⟨q.takeUntil v (List.mem_toFinset.1 hv)⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at haA ⊢
    exact (SimpleGraph.ConnectedComponent.sound h1).symm.trans haA
  have hdrop : 0 ≤ w c - w a ∧ w c - w a ≤ N := by
    have hS := henergy (q.support.toFinset.subtype fun v => v ∈ G₁.supp)
    have h1 : ∑ x ∈ ({c, a} : Finset G₁), ρ x * w x = w c - w a := by
      rw [Finset.sum_pair hac.symm, hρc, hρa]
      ring
    have h2 : IntegerRigidity.CutBox.finEnergy (outer K ω) W q.support.toFinset
        = ∑ x ∈ q.support.toFinset.subtype (fun v => v ∈ G₁.supp),
            ∑ y ∈ q.support.toFinset.subtype (fun v => v ∈ G₁.supp),
              (if (openGraph (outer K ω)).Adj x.val y.val then (w y - w x) ^ 2 else 0) := by
      unfold IntegerRigidity.CutBox.finEnergy
      simp only [hWw]
      rw [← Finset.sum_subtype_of_mem (p := fun v => v ∈ G₁.supp) _ hqsupp]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_subtype_of_mem (p := fun v => v ∈ G₁.supp) _ hqsupp]
    have h3 := drop_bound W q hqpath N hqlen (by rw [h2, hWa, hWc, ← h1]; exact hS)
    rwa [hWa, hWc] at h3
  -- the step along the path
  set D : ℝ := ((n - 1 : ℕ) : ℝ) + (w c - w a) with hD
  have hn1 : (480 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    have : 480 ≤ n - 1 := by omega
    exact_mod_cast this
  have hD0 : 0 < D := by linarith [hdrop.1]
  set I : ℝ := (Φ₁ c - Φ₁ a) / D with hI
  have hID : I * D = Φ₁ c - Φ₁ a := div_mul_cancel₀ _ hD0.ne'
  set base : ℝ := Φ₁ a - I * w a with hbase
  set V : Vertex d → ℝ := fun v =>
    if hv : v ∈ G₁.supp then Φ₁ ⟨v, hv⟩ - I * w ⟨v, hv⟩ else base + I * (P.idxOf v : ℝ) with hV
  have hVin : ∀ x : G₁, V x.val = Φ₁ x - I * w x := by
    intro x
    change dite (x.val ∈ G₁.supp) (fun hv => Φ₁ ⟨x.val, hv⟩ - I * w ⟨x.val, hv⟩)
      (fun _ => base + I * (P.idxOf x.val : ℝ)) = _
    rw [dif_pos (show x.val ∈ G₁.supp from x.2)]
  have hVa : V A = base := by rw [← ha, hVin]
  have hVc : V C = base + I * ((n - 1 : ℕ) : ℝ) := by
    rw [← hc, hVin, hbase]
    rw [hD] at hID
    linear_combination (-1 : ℝ) * hID
  have hVp : ∀ k, k < n → V (p k) = base + I * (k : ℝ) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, hp0, hVa, Nat.cast_zero, mul_zero, add_zero]
    · rcases Nat.lt_or_ge (k + 1) n with h1 | h1
      · have h2 : V (p k) = base + I * (P.idxOf (p k) : ℝ) := by
          change dite (p k ∈ G₁.supp) _ (fun _ => base + I * (P.idxOf (p k) : ℝ)) = _
          rw [dif_neg (hpnotin k h0 h1)]
        have h3 : P.idxOf (p k) = k := by
          rw [hpget k hk]
          exact hnd.idxOf_getElem k hk
        rw [h2, h3]
      · have h2 : k = n - 1 := by omega
        rw [h2, hpC, hVc]
  set v : G₀ → ℝ := fun x => V x.val with hv
  have hΦ₁' := (isCorrectedPlane_iff_harmonic_and_slope_asymptotics _ _ _).1 hΦ₁
  have hplane : IsCorrectedPlane G₀ (Pi.single 0 1) v := by
    refine (isCorrectedPlane_iff_harmonic_and_slope_asymptotics _ _ _).2 ⟨?_, ?_⟩
    · -- harmonic
      intro x
      rcases hG₀mem x.val x.2 with hx | ⟨k, hk1, hk2, hx⟩
      · set z : G₁ := ⟨x.val, hx⟩ with hz
        have hout' := lap_ambient G₁ (fun y : G₁ => V y.val) V (fun _ => rfl) z
          ((openGraph (outer K ω)).neighborFinset x.val)
          (fun u => SimpleGraph.mem_neighborFinset _ _ _)
        have hlin : componentLaplacian G₁ (fun y : G₁ => V y.val) z = I * ρ z := by
          have h1 : componentLaplacian G₁ (fun y : G₁ => V y.val) z
              = componentLaplacian G₁ Φ₁ z - I * componentLaplacian G₁ w z := by
            unfold componentLaplacian
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun y _ => ?_
            change V y.val - V z.val = Φ₁ y - Φ₁ z - I * (w y - w z)
            rw [hVin, hVin]
            ring
          rw [h1, hΦ₁'.1 z, hlap z]
          ring
        rw [hlin] at hout'
        change I * ρ z = ∑ u ∈ (openGraph (outer K ω)).neighborFinset x.val, (V u - V x.val)
          at hout'
        by_cases hxA : x.val = A
        · have hza : z = a := Subtype.ext (by rw [ha]; exact hxA)
          have hS : ∀ u, u ∈ insert (p 1) ((openGraph (outer K ω)).neighborFinset x.val)
              ↔ (openGraph ω).Adj x.val u := by
            intro u
            rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
            constructor
            · rintro (rfl | h)
              · have h := hpopen 0 (by omega)
                rwa [hp0, ← hxA] at h
              · exact hle h
            · intro h
              by_cases ho : (openGraph (outer K ω)).Adj x.val u
              · exact Or.inr ho
              · rcases hN1 x.val hx u h ho with ⟨-, h'⟩ | ⟨h', -⟩
                · exact Or.inl h'
                · exact absurd (hxA.symm.trans h') hAC
          have hnotin : p 1 ∉ (openGraph (outer K ω)).neighborFinset x.val := by
            rw [SimpleGraph.mem_neighborFinset, hxA, ← hp0]
            exact hpnot 0 (by omega)
          rw [lap_ambient G₀ v V (fun _ => rfl) x _ hS, Finset.sum_insert hnotin, ← hout', hza,
            hρa, hxA, hVa, hVp 1 (by omega)]
          push_cast
          ring
        by_cases hxC : x.val = C
        · have hzc : z = c := Subtype.ext (by rw [hc]; exact hxC)
          have hS : ∀ u, u ∈ insert (p (n - 2)) ((openGraph (outer K ω)).neighborFinset x.val)
              ↔ (openGraph ω).Adj x.val u := by
            intro u
            have hn2 : n - 2 + 1 = n - 1 := by omega
            rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
            constructor
            · rintro (rfl | h)
              · have h := hpopen (n - 2) (by omega)
                rw [hn2, hpC, ← hxC] at h
                exact h.symm
              · exact hle h
            · intro h
              by_cases ho : (openGraph (outer K ω)).Adj x.val u
              · exact Or.inr ho
              · rcases hN1 x.val hx u h ho with ⟨h', -⟩ | ⟨-, h'⟩
                · exact absurd h' hxA
                · exact Or.inl h'
          have hnotin : p (n - 2) ∉ (openGraph (outer K ω)).neighborFinset x.val := by
            rw [SimpleGraph.mem_neighborFinset, hxC, ← hpC]
            intro h
            have h' := hpnot (n - 2) (by omega)
            rw [show n - 2 + 1 = n - 1 by omega] at h'
            exact h' h.symm
          rw [lap_ambient G₀ v V (fun _ => rfl) x _ hS, Finset.sum_insert hnotin, ← hout', hzc,
            hρc, hxC, hVc, hVp (n - 2) (by omega)]
          have h2 : ((n - 1 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) + 1 := by
            have : n - 1 = n - 2 + 1 := by omega
            exact_mod_cast this
          rw [h2]
          ring
        · have hS : ∀ u, u ∈ (openGraph (outer K ω)).neighborFinset x.val
              ↔ (openGraph ω).Adj x.val u := by
            intro u
            rw [SimpleGraph.mem_neighborFinset]
            refine ⟨fun h => hle h, fun h => ?_⟩
            by_contra ho
            rcases hN1 x.val hx u h ho with ⟨h', -⟩ | ⟨h', -⟩
            · exact hxA h'
            · exact hxC h'
          have hρz : ρ z = 0 := by
            refine hρ0 z ?_
            rw [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hxC ((congrArg Subtype.val h).trans hc),
              fun h => hxA ((congrArg Subtype.val h).trans ha)⟩
          rw [lap_ambient G₀ v V (fun _ => rfl) x _ hS, ← hout', hρz, mul_zero]
      · have hS : ∀ u, u ∈ ({p (k - 1), p (k + 1)} : Finset (Vertex d))
            ↔ (openGraph ω).Adj x.val u := by
          intro u
          rw [Finset.mem_insert, Finset.mem_singleton, hx, hNmid k hk1 hk2]
        have hne : p (k - 1) ≠ p (k + 1) := by
          intro h
          have := hpinj (k - 1) (k + 1) (by omega) hk2 h
          omega
        rw [lap_ambient G₀ v V (fun _ => rfl) x _ hS, Finset.sum_pair hne, hx,
          hVp k (by omega), hVp (k - 1) (by omega), hVp (k + 1) hk2]
        have h2 : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
          have : k = k - 1 + 1 := by omega
          exact_mod_cast this
        push_cast
        rw [h2]
        ring
    · -- the slope
      intro ε hε
      obtain ⟨R₁, hR₁, hslope⟩ := hΦ₁'.2 (ε / 2) (by positivity)
      set B : ℝ := ∑ k ∈ Finset.range n,
        |V (p k) - ∑ i, (Pi.single 0 1 : Fin d → ℝ) i * ((p k) i : ℝ)| with hB
      refine ⟨max R₁ (max (2 * (|I| * |M|) / ε) (B / ε)), lt_of_lt_of_le hR₁ (le_max_left _ _),
        fun R hR x hx => ?_⟩
      have hR1 : R₁ ≤ R := (le_max_left _ _).trans hR
      have hR2 : 2 * (|I| * |M|) / ε ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
      have hR3 : B / ε ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
      rw [div_le_iff₀ hε] at hR2 hR3
      rcases hG₀mem x.val x.2 with hx1 | ⟨k, hk1, hk2, hxk⟩
      · set z : G₁ := ⟨x.val, hx1⟩ with hz
        have hzball : z ∈ componentEuclideanBall G₁ 0 R := by
          rw [mem_componentEuclideanBall] at hx ⊢
          exact hx
        have h1 := hslope R hR1 z hzball
        have h2 : v x = Φ₁ z - I * w z := hVin z
        have h3 : componentSlope G₀ (Pi.single 0 1) x = componentSlope G₁ (Pi.single 0 1) z := rfl
        have h4 : |I * w z| ≤ |I| * |M| := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left ((hM z).trans (le_abs_self M)) (abs_nonneg _)
        rw [h2, h3, sub_right_comm]
        refine (abs_sub _ _).trans ?_
        linarith
      · have h1 : |v x - componentSlope G₀ (Pi.single 0 1) x| ≤ B := by
          have h2 : v x - componentSlope G₀ (Pi.single 0 1) x
              = V (p k) - ∑ i, (Pi.single 0 1 : Fin d → ℝ) i * ((p k) i : ℝ) := by
            unfold componentSlope
            rw [← hxk]
          rw [h2, hB]
          exact Finset.single_le_sum (f := fun k =>
            |V (p k) - ∑ i, (Pi.single 0 1 : Fin d → ℝ) i * ((p k) i : ℝ)|)
            (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
        exact h1.trans (by linarith)
  -- uniqueness of the plane
  obtain ⟨h, huniq, -⟩ := hG
  have hsubc : ∀ f : G₀ → ℝ, IsCorrectedPlane G₀ (Pi.single 0 1) f →
      IsCorrectedPlane G₀ (Pi.single 0 1) (f - fun _ => f s) ∧
        (f - fun _ => f s : G₀ → ℝ) s = 0 := by
    intro f hf
    have h1 := isCorrectedPlane_sub G₀ hf (isCorrectedPlane_const G₀ (f s))
    rw [sub_zero] at h1
    exact ⟨h1, sub_self _⟩
  have h1 := (huniq (Pi.single 0 1) s).unique (hsubc _ hΦ₀) (hsubc _ hplane)
  have h2 := congrFun h1 t
  simp only [Pi.sub_apply] at h2
  have h3 : v t - v s = I := by
    have h4 : v t = V (p 1) := by change V t.val = V (p 1); rw [ht]
    have h5 : v s = V (p 0) := by change V s.val = V (p 0); rw [hs]
    rw [h4, h5, hVp 1 (by omega), hVp 0 (by omega)]
    push_cast
    ring
  rw [h2, h3, hI, abs_div, abs_of_pos hD0]
  refine div_le_div_of_nonneg_left (abs_nonneg _) hD0 ?_
  rw [hD]
  linarith [hdrop.2]

end IntegerRigidity.CutD
