import IntegerRigidity.CutR

/-!
The deterministic count of the radius piece, for Problem 1.4. At a point
where the toggled event and the dipole event both hold, the witness plus the dipole potential is
harmonic in the unchanged configuration, and its gradient vanishes on the good translates which do
not see the toggled bond. The dimension bound for functions harmonic in a cube then limits the
number of good translates that can be used.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace IntegerRigidity.CutR

open LatticeProb.Percolation Rigidity.External Rigidity.Corrector.GeneralDim

variable {d : ℕ} {ω : Configuration d}

/-! ### Opening one bond between two points of the cluster -/

private lemma open_adj_iff (e : Bond d) (x y : Vertex d) (hxy : (nearestNeighborGraph d).Adj x y)
    (he : e.1 = s(x, y)) (u v : Vertex d) :
    (openGraph (setBond e true ω)).Adj u v ↔ (openGraph ω).Adj u v ∨ s(u, v) = s(x, y) := by
  constructor
  · rintro ⟨h, ho⟩
    by_cases hc : bondOfAdjacent h = e
    · exact Or.inr ((congrArg Subtype.val hc).trans he)
    · refine Or.inl ⟨h, ?_⟩
      unfold setBond at ho
      rwa [Function.update_of_ne hc] at ho
  · rintro (⟨h, ho⟩ | h)
    · refine ⟨h, ?_⟩
      unfold setBond
      by_cases hc : bondOfAdjacent h = e
      · rw [hc, Function.update_self]
      · rwa [Function.update_of_ne hc]
    · have hadj : (nearestNeighborGraph d).Adj u v := by
        rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hxy
        · rw [h1, h2]; exact hxy.symm
      refine ⟨hadj, ?_⟩
      have hc : bondOfAdjacent hadj = e := Subtype.ext (h.trans he.symm)
      unfold setBond
      rw [hc, Function.update_self]

private lemma open_reachable_iff (e : Bond d) (x y : Vertex d)
    (hxy : (nearestNeighborGraph d).Adj x y) (he : e.1 = s(x, y))
    (hr : (openGraph ω).Reachable x y) (u v : Vertex d) :
    (openGraph (setBond e true ω)).Reachable u v ↔ (openGraph ω).Reachable u v := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      rcases (open_adj_iff e x y hxy he _ _).1 h with h1 | h1
      · exact h1.reachable
      · rcases Sym2.eq_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · rw [h2, h3]; exact hr
        · rw [h2, h3]; exact hr.symm
  · exact fun h => h.mono fun a b hab => (open_adj_iff e x y hxy he a b).2 (Or.inl hab)

/-! ### The Laplacian in ambient form -/

private lemma lap_eq (C : OpenComponent ω) (f : C → ℝ) (F : Vertex d → ℝ)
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

/-! ### The count -/

private lemma card_box (x : Vertex d) (K : ℕ) :
    (Fintype.piFinset fun i => Finset.Icc (x i - (K : ℤ)) (x i + K)).card = (2 * K + 1) ^ d := by
  rw [Fintype.card_piFinset]
  have h : ∀ i : Fin d, (Finset.Icc (x i - (K : ℤ)) (x i + K)).card = 2 * K + 1 := by
    intro i
    rw [Int.card_Icc]
    omega
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma mem_box (x v : Vertex d) (K : ℕ) :
    v ∈ (Fintype.piFinset fun i => Finset.Icc (x i - (K : ℤ)) (x i + K)) ↔
      ∀ i, |v i - x i| ≤ (K : ℤ) := by
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Icc, abs_le]
  omega

theorem countBound_holds : CountBound := by
  intro hDim hTrace hDip d hd ω hSL K P A C hP κ j N L r R hr hR hL
  classical
  set T : Set (Vertex d) := {x | x ∈ cube (0 : Vertex d) (L / 2) ∧
    ω ∈ toggledEvent K P κ j x (2 * L - N) ∧ dipoleEvent ω K P x j r R} with hT
  set t : ℝ := (2 * (K : ℝ) + 1) ^ d + R ^ 3 with ht
  rcases T.eq_empty_or_nonempty with hTe | ⟨x0, hx0⟩
  · rw [hTe, Set.ncard_empty]
    exact Nat.zero_le _
  -- the path
  obtain ⟨-, -, -, hchain, hmem, hinner, hlen, -⟩ := hP
  have hP1 : 1 < P.length := by omega
  have hP0m : P.getD 0 0 ∈ cube (0 : Vertex d) K := by
    rw [List.getD_eq_getElem _ _ (by omega : 0 < P.length)]
    exact hmem _ (List.getElem_mem _)
  have hP1m : P.getD 1 0 ∈ innerCube (0 : Vertex d) K := by
    rw [List.getD_eq_getElem _ _ hP1]
    refine hinner _ (List.mem_iff_getElem.2 ⟨0, ?_, ?_⟩)
    · rw [List.length_dropLast, List.length_tail]
      omega
    · rw [List.getElem_dropLast, List.getElem_tail]
  have hPadj : (nearestNeighborGraph d).Adj (P.getD 0 0) (P.getD 1 0) := by
    rw [List.getD_eq_getElem _ _ (by omega : 0 < P.length), List.getD_eq_getElem _ _ hP1]
    exact List.IsChain.getElem hchain 0 hP1
  have hPedge : PathEdge P (P.getD 0 0) (P.getD 1 0) := by
    left
    rw [List.getD_eq_getElem _ _ (by omega : 0 < P.length), List.getD_eq_getElem _ _ hP1]
    refine List.mem_iff_getElem.2 ⟨0, ?_, ?_⟩
    · rw [List.length_zip, List.length_tail]
      omega
    · rw [List.getElem_zip, List.getElem_tail]
  -- the cluster
  obtain ⟨-, -, -, ⟨h, -, -⟩, -, -⟩ := hx0.2.1
  set Cl : OpenComponent ω := uniqueInfiniteComponent h with hCl
  have hinf : Cl.supp.Infinite := uniqueInfiniteComponent_infinite h
  have hgoodedge : ∀ z : Vertex d, z ∈ goodSet Cl K P →
      (openGraph ω).Adj (z + P.getD 0 0) (z + P.getD 1 0) ∧ z + P.getD 1 0 ∈ Cl.supp := by
    intro z hz
    have hm0 : z + P.getD 0 0 ∈ cube z K := by
      intro i
      have h1 := hP0m i
      simp only [Pi.add_apply, Pi.zero_apply, sub_zero, add_sub_cancel_left] at h1 ⊢
      exact h1
    have hm1 : z + P.getD 1 0 ∈ innerCube z K := by
      intro i
      have h1 := hP1m i
      simp only [Pi.add_apply, Pi.zero_apply, sub_zero, add_sub_cancel_left] at h1 ⊢
      exact h1
    have hadj := (hz.1 (z + P.getD 0 0) (z + P.getD 1 0)
      (by rw [add_comm z, add_comm z]; exact (nearestNeighborGraph_adj_add_iff _ _ z).2 hPadj)
      hm0 (fun i => (hm1 i).le) (Or.inr hm1)).1
      (by rw [add_sub_cancel_left, add_sub_cancel_left]; exact hPedge)
    exact ⟨hadj, (Cl.mem_supp_congr_adj hadj).1 hz.2⟩
  -- the good translates inside the cube of radius `L`
  set Zf : Finset (Vertex d) := (Fintype.piFinset fun i : Fin d =>
      Finset.Icc ((0 : Vertex d) i - (L : ℤ)) ((0 : Vertex d) i + L)).filter
    (fun z => cube z K ⊆ innerCube (0 : Vertex d) L ∧ z ∈ goodSet Cl K P) with hZf
  have hZmem : ∀ z, z ∈ Zf ↔ cube z K ⊆ innerCube (0 : Vertex d) L ∧ z ∈ goodSet Cl K P := by
    intro z
    rw [hZf, Finset.mem_filter, and_iff_right_iff_imp]
    intro hz
    rw [mem_box]
    have hzz : z ∈ cube z K := fun i => by simp
    exact fun i => (hz.1 hzz i).le
  set mkp : ↥Zf → Cl × Cl := fun z =>
    (⟨z.1 + P.getD 0 0, ((hZmem _).1 z.2).2.2⟩,
      ⟨z.1 + P.getD 1 0, (hgoodedge _ ((hZmem _).1 z.2).2).2⟩) with hmkp
  have hmkinj : Function.Injective mkp := by
    intro z z' hzz
    exact Subtype.ext (add_right_cancel (congrArg (fun q => q.1.val) hzz))
  set I : Finset (Cl × Cl) := Finset.univ.image mkp with hI
  have hIin : ∀ e ∈ I, e.1.val ∈ cube (0 : Vertex d) L ∧ e.2.val ∈ cube (0 : Vertex d) L ∧
      (openGraph ω).Adj e.1.val e.2.val := by
    intro e he
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 he
    have hz := (hZmem _).1 z.2
    refine ⟨fun i => (hz.1 ?_ i).le, fun i => (hz.1 ?_ i).le, (hgoodedge _ hz.2).1⟩
    · intro k
      have h1 := hP0m k
      simp only [hmkp, Pi.add_apply, Pi.zero_apply, sub_zero, add_sub_cancel_left] at h1 ⊢
      exact h1
    · intro k
      have h1 := (hP1m k).le
      simp only [hmkp, Pi.add_apply, Pi.zero_apply, sub_zero, add_sub_cancel_left] at h1 ⊢
      exact h1
  have hL1 : 1 ≤ L := by omega
  obtain ⟨W, hWrank, hW⟩ := hTrace d hd ω Cl hinf L hL1 I hIin
  -- what each point of `T` gives
  have key : ∀ x ∈ T, ∃ z : ↥Zf, (∀ i, |x i - z.1 i| ≤ 2 * (r : ℤ)) ∧
      ∀ hz : mkp z ∈ I, ∃ v ∈ W, v ⟨mkp z, hz⟩ = 1 ∧ ∑ q, min 1 ((v q) ^ 2) ≤ t := by
    intro x hx
    obtain ⟨hxc, htog, hdip⟩ := hx
    obtain ⟨e, he, heω, ⟨h1, hxC, hyC⟩, -, hwit⟩ := htog
    obtain ⟨h2, a, b, w, ha, hb, hw, hwR, z, hzg, hzin, hzout, s, s', hs, hs', hsw⟩ := hdip
    set y : Vertex d := x + Pi.single j 1 with hy
    have hxy : (nearestNeighborGraph d).Adj x y := ⟨j, Or.inl rfl⟩
    have hreach : (openGraph ω).Reachable x y := by
      have h3 : (openGraph ω).connectedComponentMk x = (openGraph ω).connectedComponentMk y := by
        have h4 : (openGraph ω).connectedComponentMk x = Cl := hxC
        have h5 : (openGraph ω).connectedComponentMk y = Cl := hyC
        rw [h4, h5]
      exact SimpleGraph.ConnectedComponent.exact h3
    obtain ⟨h3, a', b', u, ha', hb', hu, hug, hub⟩ := hwit
    let C' : OpenComponent (setBond e true ω) := uniqueInfiniteComponent h3
    -- the cluster is the same after opening the bond
    have hsupp : ∀ v : Vertex d, v ∈ C'.supp ↔ v ∈ Cl.supp := by
      have hsame : ((openGraph (setBond e true ω)).connectedComponentMk x).supp = Cl.supp := by
        ext v
        have h4 : (openGraph ω).connectedComponentMk x = Cl := hxC
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
          SimpleGraph.ConnectedComponent.mem_supp_iff, ← h4,
          SimpleGraph.ConnectedComponent.eq, SimpleGraph.ConnectedComponent.eq,
          open_reachable_iff e x y hxy he hreach]
      have h5 : (openGraph (setBond e true ω)).connectedComponentMk x = C' :=
        (eq_uniqueInfiniteComponent_iff h3 _).2 (by rw [hsame]; exact hinf)
      intro v
      rw [← h5, hsame]
    set U : Vertex d → ℝ := fun v => if hv : v ∈ C'.supp then u ⟨v, hv⟩ else 0 with hU
    have hUu : ∀ q : C', u q = U q.val := by
      intro q
      change u q = dite (q.val ∈ C'.supp) (fun hv => u ⟨q.val, hv⟩) (fun _ => 0)
      rw [dif_pos (show q.val ∈ C'.supp from q.2)]
    set u1 : Cl → ℝ := fun q => U q.val with hu1
    set v : Cl → ℝ := fun q => u1 q + w q with hv
    have hxC' : x ∈ C'.supp := (hsupp x).2 hxC
    have hyC' : y ∈ C'.supp := (hsupp y).2 hyC
    have hU1 : U y - U x = 1 := by
      have h4 : U y = u b' := by
        rw [hUu b', hb']
      have h5 : U x = u a' := by
        rw [hUu a', ha']
      rw [h4, h5]
      exact hub
    have hclosed : ¬ (openGraph ω).Adj x y := by
      rintro ⟨h4, h5⟩
      have h6 : bondOfAdjacent h4 = e := Subtype.ext he.symm
      rw [h6, heω] at h5
      exact Bool.false_ne_true h5
    have hyx : y ≠ x := hxy.ne'
    have hzfar : ∀ i, |z i - x i| ≤ 2 * (r : ℤ) - K := by
      intro i
      have h4 := hzin i
      have h5 : ((2 * r - K : ℕ) : ℤ) = 2 * r - K := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rwa [h5] at h4
    have hxL : ∀ i, |x i| ≤ ((L / 2 : ℕ) : ℤ) := by
      intro i
      have h4 := hxc i
      simpa using h4
    have hbig : ∀ q : Vertex d, q ∈ innerCube (0 : Vertex d) L → q ∈ innerCube x (2 * L - N) := by
      intro q hq i
      have h4 := hq i
      have h5 := hxL i
      simp only [Pi.zero_apply, sub_zero] at h4
      have h6 : ((2 * L - N : ℕ) : ℤ) = 2 * L - N := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      have h7 := abs_sub (q i) (x i)
      rw [h6]
      push_cast at h5
      omega
    -- the sum of the two potentials is harmonic for `ω`
    have hvh : HarmonicOnSet Cl (innerCube 0 L) v := by
      intro q hq
      have hqC' : q.val ∈ C'.supp := (hsupp _).2 q.2
      have h4 : componentLaplacian Cl v q
          = componentLaplacian Cl u1 q + componentLaplacian Cl w q := by
        unfold componentLaplacian
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by rw [hv]; ring
      have h5 := lap_eq Cl u1 U (fun _ => rfl) q ((openGraph ω).neighborFinset q.val)
        (fun p => SimpleGraph.mem_neighborFinset _ _ _)
      have h6 := hu ⟨q.val, hqC'⟩ (hbig _ hq)
      have h7 := hw.1 q
      have hqa : q = a ↔ q.val = x := by
        rw [← ha]
        exact Subtype.ext_iff
      have hqb : q = b ↔ q.val = y := by
        rw [← hb]
        exact Subtype.ext_iff
      rw [h4, h5, h7]
      by_cases hqx : q.val = x
      · have h8 := lap_eq C' u U hUu ⟨q.val, hqC'⟩
          (insert y ((openGraph ω).neighborFinset q.val)) (fun p => by
            change p ∈ insert y ((openGraph ω).neighborFinset q.val)
              ↔ (openGraph (setBond e true ω)).Adj q.val p
            rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset,
              open_adj_iff e x y hxy he, hqx, or_comm, Sym2.congr_right])
        rw [h6, Finset.sum_insert (by
          rw [SimpleGraph.mem_neighborFinset, hqx]; exact hclosed)] at h8
        change 0 = U y - U q.val + ∑ p ∈ (openGraph ω).neighborFinset q.val, (U p - U q.val) at h8
        rw [if_pos (hqa.2 hqx), if_neg (fun hc => hyx ((hqb.1 hc).symm.trans hqx))]
        have h9 : U y - U q.val = 1 := by rw [hqx]; exact hU1
        linarith
      by_cases hqy : q.val = y
      · have h8 := lap_eq C' u U hUu ⟨q.val, hqC'⟩
          (insert x ((openGraph ω).neighborFinset q.val)) (fun p => by
            change p ∈ insert x ((openGraph ω).neighborFinset q.val)
              ↔ (openGraph (setBond e true ω)).Adj q.val p
            rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset,
              open_adj_iff e x y hxy he, hqy, or_comm, Sym2.eq_swap (a := x), Sym2.congr_right])
        rw [h6, Finset.sum_insert (by
          rw [SimpleGraph.mem_neighborFinset, hqy]; exact fun hc => hclosed hc.symm)] at h8
        change 0 = U x - U q.val + ∑ p ∈ (openGraph ω).neighborFinset q.val, (U p - U q.val) at h8
        rw [if_neg (fun hc => hqx (hqa.1 hc)), if_pos (hqb.2 hqy)]
        have h9 : U x - U q.val = -1 := by rw [hqy]; linarith
        linarith
      · have h8 := lap_eq C' u U hUu ⟨q.val, hqC'⟩ ((openGraph ω).neighborFinset q.val)
          (fun p => by
            change p ∈ (openGraph ω).neighborFinset q.val
              ↔ (openGraph (setBond e true ω)).Adj q.val p
            rw [SimpleGraph.mem_neighborFinset, open_adj_iff e x y hxy he]
            refine ⟨Or.inl, fun hc => hc.resolve_right fun hc => ?_⟩
            rcases Sym2.eq_iff.1 hc with ⟨h9, -⟩ | ⟨h9, -⟩
            · exact hqx h9
            · exact hqy h9)
        rw [h6] at h8
        change 0 = ∑ p ∈ (openGraph ω).neighborFinset q.val, (U p - U q.val) at h8
        rw [if_neg (fun hc => hqx (hqa.1 hc)), if_neg (fun hc => hqy (hqb.1 hc))]
        linarith
    -- the chosen translate lies well inside
    have hzL : cube z K ⊆ innerCube (0 : Vertex d) L := by
      intro q hq i
      have h4 := hq i
      have h5 := hzfar i
      have h6 := hxL i
      have h7 := abs_add_le (q i - z i) (z i - x i)
      have h8 := abs_add_le (q i - x i) (x i)
      rw [sub_add_sub_cancel] at h7
      rw [sub_add_cancel] at h8
      simp only [Pi.zero_apply, sub_zero]
      push_cast at h6
      omega
    have hzZ : z ∈ Zf := (hZmem z).2 ⟨hzL, hzg⟩
    refine ⟨⟨z, hzZ⟩, fun i => ?_, fun hzI => ?_⟩
    · rw [abs_sub_comm]
      change |z i - x i| ≤ _
      have h4 := hzfar i
      omega
    -- the gradients on the good translates
    set g : I → ℝ := fun q => v q.1.2 - v q.1.1 with hg
    have hgW : g ∈ W := hW v hvh
    set zof : I → Vertex d := fun q => q.1.1.val - P.getD 0 0 with hzof
    have hzofspec : ∀ q : I, zof q ∈ Zf ∧ q.1.1.val = zof q + P.getD 0 0 ∧
        q.1.2.val = zof q + P.getD 1 0 := by
      intro q
      obtain ⟨z1, -, hz1⟩ := Finset.mem_image.1 q.2
      have h4 : zof q = z1.1 := by
        rw [hzof]
        change q.1.1.val - P.getD 0 0 = z1.1
        rw [← hz1]
        exact add_sub_cancel_right _ _
      rw [h4]
      exact ⟨z1.2, by rw [← hz1], by rw [← hz1]⟩
    have hzofinj : Function.Injective zof := by
      intro q q' hqq
      obtain ⟨-, h4, h5⟩ := hzofspec q
      obtain ⟨-, h6, h7⟩ := hzofspec q'
      rw [hqq] at h4 h5
      exact Subtype.ext (Prod.ext (Subtype.ext (h4.trans h6.symm))
        (Subtype.ext (h5.trans h7.symm)))
    -- the translates which do not see the bond carry the gradient of the dipole potential
    set sees : I → Prop := fun q => x ∈ cube (zof q) K ∧ y ∈ cube (zof q) K with hsees
    have hflat : ∀ q : I, ¬ sees q → g q = w q.1.2 - w q.1.1 := by
      intro q hq
      obtain ⟨hzq, h4, h5⟩ := hzofspec q
      have hz := (hZmem _).1 hzq
      have hz' : zof q ∈ goodSet C' K P := by
        refine ⟨?_, ?_⟩
        · intro p1 p2 hadj hp1 hp2 hint
          have hiff : (openGraph (setBond e true ω)).Adj p1 p2 ↔ (openGraph ω).Adj p1 p2 := by
            rw [open_adj_iff e x y hxy he]
            refine ⟨fun hc => hc.resolve_right fun hc => hq ?_, Or.inl⟩
            rcases Sym2.eq_iff.1 hc with ⟨h9, h10⟩ | ⟨h9, h10⟩
            · exact ⟨h9 ▸ hp1, h10 ▸ hp2⟩
            · exact ⟨h10 ▸ hp2, h9 ▸ hp1⟩
          have h9 := hz.2.1 p1 p2 hadj hp1 hp2 hint
          exact ⟨fun hp => hiff.2 (h9.1 hp), fun hp hor hc => h9.2 hp hor (hiff.1 hc)⟩
        · exact (hsupp _).2 hz.2.2
      have h6 : q.1.1.val ∈ C'.supp := (hsupp _).2 q.1.1.2
      have h7 : q.1.2.val ∈ C'.supp := (hsupp _).2 q.1.2.2
      have h8 := hug (zof q) hz' (fun p hp => hbig _ (hz.1 hp)) ⟨_, h6⟩ ⟨_, h7⟩ h4 h5
      rw [hUu, hUu] at h8
      change U q.1.1.val = U q.1.2.val at h8
      rw [hg]
      change (U q.1.2.val + w q.1.2) - (U q.1.1.val + w q.1.1) = _
      rw [h8]
      ring
    set i0 : I := ⟨mkp ⟨z, hzZ⟩, hzI⟩ with hi0
    have hi0z : zof i0 = z := by
      rw [hzof]
      change (z + P.getD 0 0) - P.getD 0 0 = z
      exact add_sub_cancel_right _ _
    have hi0sees : ¬ sees i0 := by
      rintro ⟨h4, -⟩
      rw [hi0z] at h4
      refine hzout fun i => ?_
      have h5 := h4 i
      rw [abs_sub_comm] at h5
      push_cast
      omega
    have hgi0 : R⁻¹ ≤ |g i0| := by
      rw [hflat i0 hi0sees]
      have h4 : i0.1.1 = s := Subtype.ext (by rw [hs])
      have h5 : i0.1.2 = s' := Subtype.ext (by rw [hs'])
      rw [h4, h5]
      exact hsw
    have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
    have hgi0' : g i0 ≠ 0 := by
      intro h4
      rw [h4, abs_zero] at hgi0
      exact absurd hgi0 (not_le.2 (inv_pos.2 hR0))
    refine ⟨(g i0)⁻¹ • g, W.smul_mem _ hgW, ?_, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hgi0']
    -- the sum
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ sees]
    refine add_le_add ?_ ?_
    · refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun q _ => min_le_left _ _).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have h4 : (Finset.univ.filter sees).card ≤ (2 * K + 1) ^ d := by
        rw [← card_box x K]
        refine Finset.card_le_card_of_injOn zof (fun q hq => ?_) hzofinj.injOn
        rw [Finset.coe_filter] at hq
        rw [Finset.mem_coe, mem_box]
        intro i
        rw [abs_sub_comm]
        exact hq.2.1 i
      exact_mod_cast h4
    · set J : Finset I := Finset.univ.filter fun q => ¬ sees q with hJ
      have hterm : ∀ q ∈ J, min 1 (((g i0)⁻¹ • g) q ^ 2)
          ≤ R ^ 2 * (w q.1.2 - w q.1.1) ^ 2 := by
        intro q hq
        refine (min_le_right _ _).trans ?_
        rw [Pi.smul_apply, smul_eq_mul, mul_pow, hflat q (Finset.mem_filter.1 hq).2]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        refine sq_le_sq.2 ?_
        rw [abs_inv, abs_of_pos hR0]
        exact inv_le_of_inv_le₀ hR0 hgi0
      have henergy : ∑ q ∈ J, (w q.1.2 - w q.1.1) ^ 2 ≤ R := by
        set S0 : Finset Cl := J.image (fun q => q.1.1) ∪ J.image (fun q => q.1.2) with hS0
        have h4 := ((hDip d ω hSL h2 a b).2 w hw).2 S0
        set F : Cl × Cl → ℝ := fun p =>
          if (openGraph ω).Adj p.1.val p.2.val then (w p.2 - w p.1) ^ 2 else 0 with hF
        have h5 : ∑ p ∈ S0 ×ˢ S0, F p ≤ 2 * (w b - w a) := by
          rw [Finset.sum_product]
          exact h4
        set E1 : Finset (Cl × Cl) := J.image (fun q => q.1) with hE1
        set E2 : Finset (Cl × Cl) := J.image (fun q => q.1.swap) with hE2
        have hdisj : Disjoint E1 E2 := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hp1
          obtain ⟨q', -, hq'⟩ := Finset.mem_image.1 hp2
          obtain ⟨-, h6, h7⟩ := hzofspec q
          obtain ⟨-, h8, h9⟩ := hzofspec q'
          have h10 : zof q' + P.getD 1 0 = zof q + P.getD 0 0 := by
            rw [← h9, ← h6]
            exact congrArg (fun p => p.1.val) hq'
          have h11 : zof q' + P.getD 0 0 = zof q + P.getD 1 0 := by
            rw [← h8, ← h7]
            exact congrArg (fun p => p.2.val) hq'
          refine hPadj.ne (funext fun i => ?_)
          have e1 := congrFun h10 i
          have e2 := congrFun h11 i
          simp only [Pi.add_apply] at e1 e2
          omega
        have hsub : E1 ∪ E2 ⊆ S0 ×ˢ S0 := by
          intro p hp
          rw [Finset.mem_product, hS0, Finset.mem_union, Finset.mem_union]
          rcases Finset.mem_union.1 hp with hp | hp
          · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
            exact ⟨Or.inl (Finset.mem_image_of_mem (fun q : I => q.1.1) hq),
              Or.inr (Finset.mem_image_of_mem (fun q : I => q.1.2) hq)⟩
          · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
            exact ⟨Or.inr (Finset.mem_image_of_mem (fun q : I => q.1.2) hq),
              Or.inl (Finset.mem_image_of_mem (fun q : I => q.1.1) hq)⟩
        have hadjJ : ∀ q : I, (openGraph ω).Adj q.1.1.val q.1.2.val := by
          intro q
          exact (hIin q.1 q.2).2.2
        have hs1 : ∑ p ∈ E1, F p = ∑ q ∈ J, (w q.1.2 - w q.1.1) ^ 2 := by
          rw [hE1, Finset.sum_image (fun q _ q' _ h => Subtype.ext h)]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [hF]
          exact if_pos (hadjJ q)
        have hs2 : ∑ p ∈ E2, F p = ∑ q ∈ J, (w q.1.2 - w q.1.1) ^ 2 := by
          rw [hE2, Finset.sum_image (fun q _ q' _ h => Subtype.ext (Prod.swap_injective h))]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [hF]
          change (if (openGraph ω).Adj q.1.2.val q.1.1.val then (w q.1.1 - w q.1.2) ^ 2 else 0) = _
          rw [if_pos (hadjJ q).symm]
          ring
        have h6 : ∑ p ∈ E1 ∪ E2, F p ≤ ∑ p ∈ S0 ×ˢ S0, F p := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => ?_
          rw [hF]
          dsimp only
          split_ifs
          · exact sq_nonneg _
          · exact le_rfl
        rw [Finset.sum_union hdisj, hs1, hs2] at h6
        linarith
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum, show R ^ 3 = R ^ 2 * R by ring]
      exact mul_le_mul_of_nonneg_left henergy (sq_nonneg _)
  -- the count
  have hTfin : T.Finite := by
    refine Set.Finite.subset (Fintype.piFinset fun i : Fin d =>
      Finset.Icc ((0 : Vertex d) i - ((L / 2 : ℕ) : ℤ))
        ((0 : Vertex d) i + ((L / 2 : ℕ) : ℤ))).finite_toSet fun x hx => ?_
    rw [Finset.mem_coe, mem_box]
    exact hx.1
  set Tf : Finset (Vertex d) := hTfin.toFinset with hTf
  have hTfmem : ∀ x : ↥Tf, (x : Vertex d) ∈ T := fun x => hTfin.mem_toFinset.1 x.2
  choose zs hzs using fun x : ↥Tf => key x.1 (hTfmem x)
  set Zs : Finset ↥Zf := Tf.attach.image zs with hZs
  have hcount1 : Tf.card ≤ (4 * r + 1) ^ d * Zs.card := by
    rw [← Finset.card_attach]
    refine Finset.card_le_mul_card_image _ _ fun z _ => ?_
    have h4 : (4 * r + 1) ^ d = (2 * (2 * r) + 1) ^ d := by ring_nf
    rw [h4, ← card_box z.1 (2 * r)]
    refine Finset.card_le_card_of_injOn (fun x => (x : Vertex d)) (fun x hx => ?_)
      Subtype.val_injective.injOn
    rw [Finset.coe_filter] at hx
    rw [Finset.mem_coe, mem_box]
    intro i
    have h5 := (hzs x).1 i
    rw [hx.2] at h5
    push_cast
    exact h5
  have hcount2 : Zs.card ≤ ⌊48 * (d : ℝ) * (2 * (L : ℝ) + 1) ^ (d - 1) * t⌋₊ := by
    have hmkI : ∀ z : ↥Zf, mkp z ∈ I := fun z =>
      Finset.mem_image_of_mem _ (Finset.mem_univ z)
    set S : Finset I := Zs.image (fun z => ⟨mkp z, hmkI z⟩) with hS
    have hcard : S.card = Zs.card :=
      Finset.card_image_of_injective _ fun z z' h => hmkinj (congrArg Subtype.val h)
    have ht1 : 1 ≤ t := by
      have h4 : (1 : ℝ) ≤ R ^ 3 := one_le_pow₀ hR
      have h5 : (0 : ℝ) ≤ (2 * (K : ℝ) + 1) ^ d := by positivity
      rw [ht]
      linarith
    have h4 := hDim I W t ht1 S (by
      intro i hi
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz
      exact (hzs x).2 (hmkI _))
    refine Nat.le_floor ?_
    rw [← hcard]
    refine h4.trans ?_
    have h5 : (Module.finrank ℝ W : ℝ) ≤ 2 * d * (2 * (L : ℝ) + 1) ^ (d - 1) := by
      exact_mod_cast hWrank
    have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 24 by norm_num)
    have h7 := mul_le_mul_of_nonneg_right h6 (le_trans zero_le_one ht1)
    refine h7.trans (le_of_eq (by ring))
  rw [Set.ncard_eq_toFinset_card T hTfin]
  exact hcount1.trans (Nat.mul_le_mul le_rfl hcount2)

end IntegerRigidity.CutR
