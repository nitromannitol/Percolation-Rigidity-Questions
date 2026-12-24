import IntegerRigidity.CutR

/-!
Selection of an edge on which a given harmonic function varies and one of the corrected planes has
a gradient which is not small. For Problem 1.4.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace IntegerRigidity.CutR

open LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Corrector.GeneralDim

variable {d : ℕ}

private lemma walk_abs_sub_le {V : Type*} {G : SimpleGraph V} (f : V → ℝ) (τ : ℝ)
    (h : ∀ x y, G.Adj x y → |f y - f x| ≤ τ) {a c : V} (p : G.Walk a c) :
    |f c - f a| ≤ (p.length : ℝ) * τ := by
  induction p with
  | nil => simp
  | @cons x y z hxy p ih =>
    have h1 := h x y hxy
    have h2 := abs_sub_le (f z) (f y) (f x)
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    linarith

theorem edgeSelection_holds : EdgeSelection := by
  intro d hd ω h N L hN hNL hsub Φ hΦ a b u ha hab hu hub
  classical
  let C : OpenComponent ω := uniqueInfiniteComponent h
  set H : SimpleGraph C :=
    { Adj := fun s t => (openGraph ω).Adj s.val t.val ∧ s.val ∈ cube (0 : Vertex d) N ∧
        t.val ∈ cube (0 : Vertex d) N ∧ u s ≠ u t
      symm := ⟨fun s t h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
      loopless := ⟨fun s h => h.2.2.2 rfl⟩ } with hH
  have haN : a.val ∈ cube (0 : Vertex d) N := by
    intro k
    rw [ha, sub_self, abs_zero]
    positivity
  have hbN : b.val ∈ cube (0 : Vertex d) N := by
    intro k
    obtain ⟨i, h1 | h1⟩ := openGraph_le ω hab
    all_goals
      rw [ha] at h1
      rw [Pi.zero_apply, sub_zero]
      have h2 := congrFun h1 k
      by_cases hk : k = i
      · subst hk
        simp [LatticeProb.unit] at h2
        rw [abs_le]
        omega
      · simp [LatticeProb.unit, hk] at h2
        rw [abs_le]
        omega
  have hHab : H.Adj a b := by
    refine ⟨hab, haN, hbN, fun h1 => ?_⟩
    rw [h1, sub_self] at hub
    exact zero_ne_one hub
  -- the vertices of the cluster in the cube
  set Q : Finset (Vertex d) := Fintype.piFinset fun _ : Fin d => Finset.Icc (-(N : ℤ)) N with hQ
  have hQmem : ∀ v : Vertex d, v ∈ Q ↔ v ∈ cube (0 : Vertex d) N := by
    intro v
    rw [hQ, Fintype.mem_piFinset]
    refine forall_congr' fun k => ?_
    rw [Finset.mem_Icc, Pi.zero_apply, sub_zero, abs_le]
  have hQcard : Q.card = (2 * N + 1) ^ d := by
    rw [hQ, Fintype.card_piFinset]
    have h1 : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by
      rw [Int.card_Icc]
      omega
    rw [Finset.prod_const, h1, Finset.card_univ, Fintype.card_fin]
  set S : Finset C := Q.preimage (fun q : C => q.val) Subtype.val_injective.injOn with hS
  have hSmem : ∀ q : C, q ∈ S ↔ q.val ∈ cube (0 : Vertex d) N := by
    intro q
    rw [hS, Finset.mem_preimage, hQmem]
  have hScard : S.card ≤ (2 * N + 1) ^ d := by
    rw [← hQcard]
    refine Finset.card_le_card_of_injOn (fun q : C => q.val) (fun q hq => ?_)
      Subtype.val_injective.injOn
    rw [Finset.mem_coe, hS, Finset.mem_preimage] at hq
    exact hq
  -- the edges on which `u` varies lead from the origin to the boundary of the cube
  have hout : ∃ c : C, H.Reachable a c ∧ c.val ∈ cube (0 : Vertex d) N ∧
      c.val ∉ innerCube (0 : Vertex d) N := by
    by_contra hcon
    have hreachQ : ∀ x y : C, H.Walk x y → x.val ∈ cube (0 : Vertex d) N →
        y.val ∈ cube (0 : Vertex d) N := by
      intro x y p
      induction p with
      | nil => exact id
      | cons hxy _ ih => exact fun _ => ih hxy.2.2.1
    set A : Finset C := S.filter fun q => H.Reachable a q with hA
    have haA : a ∈ A := by
      rw [hA, Finset.mem_filter, hSmem]
      exact ⟨haN, SimpleGraph.Reachable.refl _⟩
    obtain ⟨m, hmA, hmax⟩ := A.exists_max_image u ⟨a, haA⟩
    rw [hA, Finset.mem_filter, hSmem] at hmA
    have hmin : m.val ∈ innerCube (0 : Vertex d) N := by
      by_contra hc
      exact hcon ⟨m, hmA.2, hmA.1, hc⟩
    have hnbr : ∃ t : C, H.Adj m t := by
      obtain ⟨p⟩ := hmA.2.symm
      cases p with
      | nil => exact ⟨b, hHab⟩
      | cons h1 _ => exact ⟨_, h1⟩
    obtain ⟨t, ht⟩ := hnbr
    have hlap := hu m (fun k => by
      have h1 := hmin k
      omega)
    unfold componentLaplacian at hlap
    have hle : ∀ z ∈ (componentGraph C).neighborFinset m, u z - u m ≤ 0 := by
      intro z hz
      rw [SimpleGraph.mem_neighborFinset] at hz
      have hz' : (openGraph ω).Adj m.val z.val := hz
      by_cases hzu : u m = u z
      · rw [hzu, sub_self]
      have hzN : z.val ∈ cube (0 : Vertex d) N := by
        intro k
        have h1 := hmin k
        rw [Pi.zero_apply, sub_zero] at h1 ⊢
        obtain ⟨i, h2 | h2⟩ := openGraph_le ω hz'
        all_goals
          have h3 := congrFun h2 k
          rw [abs_lt] at h1
          rw [abs_le]
          by_cases hk : k = i
          · subst hk
            simp [LatticeProb.unit] at h3
            omega
          · simp [LatticeProb.unit, hk] at h3
            omega
      have hHz : H.Adj m z := ⟨hz', hmA.1, hzN, hzu⟩
      have hzA : z ∈ A := by
        rw [hA, Finset.mem_filter, hSmem]
        exact ⟨hzN, hmA.2.trans hHz.reachable⟩
      have := hmax z hzA
      linarith
    have htn : t ∈ (componentGraph C).neighborFinset m :=
      (SimpleGraph.mem_neighborFinset _ _ _).2 ht.1
    have h0 := (Finset.sum_eq_zero_iff_of_nonpos hle).1 hlap t htn
    exact ht.2.2.2 (by linarith)
  obtain ⟨c, hac, hcN, hcni⟩ := hout
  -- the plane in the direction of the face rises by `N/2`
  obtain ⟨i, hi⟩ : ∃ i, ¬ |c.val i - (0 : Vertex d) i| < (N : ℤ) := not_forall.1 hcni
  have hrise : (N : ℝ) / 2 ≤ |Φ i c - Φ i a| := by
    have h1 := hsub h Φ hΦ a c ha hcN hcni i
    have h2 : (N : ℤ) ≤ |c.val i| := by
      have h3 := not_lt.1 hi
      rwa [Pi.zero_apply, sub_zero] at h3
    have h4 : (N : ℝ) ≤ |(c.val i : ℝ)| := by exact_mod_cast h2
    have h5 := abs_sub_abs_le_abs_sub ((c.val i : ℝ)) (Φ i c - Φ i a)
    rw [abs_sub_comm (c.val i : ℝ)] at h5
    linarith
  set τ : ℝ := ((N : ℝ) / 2) / (2 * d * (2 * (N : ℝ) + 1) ^ d) with hτ
  by_contra hcon
  have hsmall : ∀ s t : C, H.Adj s t → |Φ i t - Φ i s| ≤ τ := by
    intro s t hst
    by_contra hlt
    exact hcon ⟨s, t, hst.1, hst.2.1, hst.2.2.1, hst.2.2.2, i, (not_le.1 hlt).le⟩
  obtain ⟨p0⟩ := hac
  set p := p0.bypass with hp
  have hpath : p.IsPath := p0.bypass_isPath
  have hlen : p.length ≤ (2 * N + 1) ^ d := by
    have hsupp : ∀ (x y : C) (q : H.Walk x y), x ∈ S → ∀ v ∈ q.support, v ∈ S := by
      intro x y q
      induction q with
      | nil =>
        intro hx v hv
        rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
        exact hv ▸ hx
      | cons hxy _ ih =>
        intro hx v hv
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact hx
        · exact ih ((hSmem _).2 hxy.2.2.1) v hv
    have h1 : p.support.toFinset ⊆ S := fun v hv =>
      hsupp a c p ((hSmem _).2 haN) v (List.mem_toFinset.1 hv)
    have h2 := Finset.card_le_card h1
    rw [List.toFinset_card_of_nodup hpath.support_nodup, SimpleGraph.Walk.length_support] at h2
    omega
  have h1 := walk_abs_sub_le (Φ i) τ hsmall p
  have hτ0 : 0 ≤ τ := by positivity
  have h2 : (p.length : ℝ) * τ ≤ (2 * (N : ℝ) + 1) ^ d * τ := by
    refine mul_le_mul_of_nonneg_right ?_ hτ0
    exact_mod_cast hlen
  have h3 : (2 * (N : ℝ) + 1) ^ d * τ = (N : ℝ) / (4 * d) := by
    have h4 : (2 * (N : ℝ) + 1) ^ d ≠ 0 := pow_ne_zero _ (by positivity)
    have h5 : (d : ℝ) ≠ 0 := by
      have : 0 < d := by omega
      positivity
    rw [hτ]
    field_simp
    ring
  have h6 : (N : ℝ) / (4 * d) < (N : ℝ) / 2 := by
    have h7 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h8 : (0 : ℝ) < N := by
      have : 0 < N := by omega
      positivity
    exact div_lt_div_of_pos_left h8 (by norm_num) (by linarith)
  linarith

end IntegerRigidity.CutR
