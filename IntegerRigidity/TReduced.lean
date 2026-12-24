import IntegerRigidity.CutT

/-!
The reduced graph of the transfer piece. Cubes at distinct centres share no vertex. At a vertex on
the face of a cube the interior edges act like the added edge, because the graph shown in the cube
has the boundary response of one edge. An open walk which passes through the inside of a cube enters
and leaves at the two ends of the added edge. A function which is harmonic for the reduced graph is
determined by its boundary values.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace IntegerRigidity.CutT

open LatticeProb.Percolation

variable {d : ℕ}

/-! ### Cubes and neighbours -/

private lemma nn_coord {x y : Vertex d} (h : (nearestNeighborGraph d).Adj x y) (i : Fin d) :
    |y i - x i| ≤ 1 := by
  obtain ⟨j, hj | hj⟩ := LatticeProb.Graph.Zd.adj_iff.mp h
  all_goals
    rw [hj]
    simp only [LatticeProb.unit, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> norm_num

private lemma nn_shift (z : Vertex d) {x y : Vertex d} (h : (nearestNeighborGraph d).Adj x y) :
    (nearestNeighborGraph d).Adj (x + z) (y + z) := by
  obtain ⟨j, hj⟩ := LatticeProb.Graph.Zd.adj_iff.mp h
  refine LatticeProb.Graph.Zd.adj_iff.mpr ⟨j, ?_⟩
  rcases hj with rfl | rfl
  · exact Or.inl (by abel)
  · exact Or.inr (by abel)

private lemma nbr_finite {G : SimpleGraph (Vertex d)} (hG : G ≤ nearestNeighborGraph d)
    (x : Vertex d) : (G.neighborSet x).Finite :=
  ((nearestNeighborGraph d).neighborSet x).toFinite.subset fun _ h => hG h

private lemma nbr_cube {x y z : Vertex d} {K : ℕ} (h : (nearestNeighborGraph d).Adj x y)
    (hx : x ∈ innerCube z K) : y ∈ cube z K := by
  intro i
  have h1 := abs_le.1 (nn_coord h i)
  have h2 : |x i - z i| < (K : ℤ) := hx i
  rw [abs_lt] at h2
  rw [abs_le]
  omega

private lemma mem_cube_sub {x z : Vertex d} {K : ℕ} : x - z ∈ cube 0 K ↔ x ∈ cube z K := by
  simp [cube]

private lemma mem_inner_sub {x z : Vertex d} {K : ℕ} :
    x - z ∈ innerCube 0 K ↔ x ∈ innerCube z K := by
  simp [innerCube]

private lemma inner_sub_cube {x z : Vertex d} {K : ℕ} (h : x ∈ innerCube z K) : x ∈ cube z K :=
  fun i => (h i).le

private lemma intPair_symm {K : ℕ} {z x y : Vertex d} (h : IntPair K z x y) : IntPair K z y x :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

private lemma centre_bound {K R : ℕ} {z : Vertex d} (hz : z ∈ centres d K R)
    (hR : 4 * K + 4 < R) (i : Fin d) : |z i| ≤ (R : ℤ) - 2 * K - 2 := by
  rw [centres, Finset.mem_filter, Fintype.mem_piFinset] at hz
  have := Finset.mem_Icc.mp (hz.1 i)
  rw [abs_le]
  omega

private lemma cube_inside {K R : ℕ} {z x : Vertex d} (hz : z ∈ centres d K R)
    (hR : 4 * K + 4 < R) (hx : x ∈ cube z K) : x ∈ innerCube 0 R := by
  intro i
  have h1 := abs_le.1 (centre_bound hz hR i)
  have h2 := abs_le.1 (hx i)
  change |x i - 0| < (R : ℤ)
  rw [sub_zero, abs_lt]
  omega

private lemma centres_unique {K R : ℕ} {z z' x : Vertex d} (hz : z ∈ centres d K R)
    (hz' : z' ∈ centres d K R) (hx : x ∈ cube z K) (hx' : x ∈ cube z' K) : z = z' := by
  funext i
  have h1 := abs_le.1 (hx i)
  have h2 := abs_le.1 (hx' i)
  rw [centres, Finset.mem_filter] at hz hz'
  have h3 : z i - z' i = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd (dvd_sub (hz.2 i) (hz'.2 i)) ?_
    rw [abs_lt]
    push_cast
    omega
  omega

/-- On an interior pair of the cube the open edges are those of the graph shown. -/
private lemma open_iff {ω : Configuration d} {K : ℕ} {Y : SimpleGraph (Vertex d)} {z : Vertex d}
    (hY : Y ≤ nearestNeighborGraph d) (hs : ω ∈ showsAt K Y z) {a b : Vertex d}
    (hab : IntPair K z (a + z) (b + z)) : (openGraph ω).Adj (a + z) (b + z) ↔ Y.Adj a b := by
  by_cases h : (nearestNeighborGraph d).Adj (a + z) (b + z)
  · have := hs _ _ h hab
    rwa [add_sub_cancel_right, add_sub_cancel_right] at this
  · constructor
    · exact fun h' => absurd (openGraph_le ω h') h
    · exact fun h' => absurd (nn_shift z (hY h')) h

private lemma intPair_shift {K : ℕ} {z a b : Vertex d} (ha : a ∈ cube 0 K) (hb : b ∈ cube 0 K)
    (hab : a ∈ innerCube 0 K ∨ b ∈ innerCube 0 K) : IntPair K z (a + z) (b + z) := by
  refine ⟨mem_cube_sub.1 (by simpa using ha), mem_cube_sub.1 (by simpa using hb), ?_⟩
  exact hab.imp (fun h => mem_inner_sub.1 (by simpa using h))
    (fun h => mem_inner_sub.1 (by simpa using h))

/-- The sum over the neighbours, moved by `z`. -/
private lemma finsum_shift (Y : SimpleGraph (Vertex d)) (v : Vertex d → ℝ) (a z : Vertex d) :
    (∑ᶠ y ∈ (fun b => b + z) '' Y.neighborSet a, (v (a + z) - v y))
      = flux Y (fun b => v (b + z)) a :=
  finsum_mem_image (add_left_injective z).injOn

/-- At a vertex inside the cube the flux of the open graph is that of the graph shown. -/
private lemma flux_inner {ω : Configuration d} {K : ℕ} {Y : SimpleGraph (Vertex d)} {z : Vertex d}
    (hY : Y ≤ nearestNeighborGraph d) (hs : ω ∈ showsAt K Y z) (v : Vertex d → ℝ) {a : Vertex d}
    (ha : a ∈ innerCube 0 K) : flux (openGraph ω) v (a + z) = flux Y (fun b => v (b + z)) a := by
  have haz : a + z ∈ innerCube z K := mem_inner_sub.1 (by simpa using ha)
  have hset : (openGraph ω).neighborSet (a + z) = (fun b => b + z) '' Y.neighborSet a := by
    ext y
    constructor
    · intro hy
      have hyc : y ∈ cube z K := nbr_cube (openGraph_le ω hy) haz
      have hpair : IntPair K z (a + z) (y - z + z) := by
        rw [sub_add_cancel]
        exact ⟨inner_sub_cube haz, hyc, Or.inl haz⟩
      refine ⟨y - z, (open_iff hY hs hpair).1 ?_, sub_add_cancel y z⟩
      rw [sub_add_cancel]
      exact hy
    · rintro ⟨b, hb, rfl⟩
      have hbc : b ∈ cube 0 K := nbr_cube (hY hb) ha
      exact (open_iff hY hs (intPair_shift (inner_sub_cube ha) hbc (Or.inl ha))).2 hb
  unfold flux at *
  rw [hset]
  exact finsum_shift Y v a z

private lemma harmonic_shift {ω : Configuration d} {K : ℕ} {Y : SimpleGraph (Vertex d)}
    {z : Vertex d} (hY : Y ≤ nearestNeighborGraph d) (hs : ω ∈ showsAt K Y z) (v : Vertex d → ℤ)
    {S : Set (Vertex d)} (hv : OpenHarmonic ω S v) (hS : ∀ a ∈ innerCube (0 : Vertex d) K, a + z ∈ S) :
    ∀ a ∈ innerCube (0 : Vertex d) K, flux Y (fun b => (v (b + z) : ℝ)) a = 0 := by
  intro a ha
  rw [← flux_inner hY hs (fun y => (v y : ℝ)) ha]
  exact hv _ (hS a ha)

theorem forced_holds : ForcedStatement := by
  intro d ω K A C R₀ q Y z v hg hs hf hv
  have h := hf (fun b => v (b + z)) (harmonic_shift hg.1 hs v hv
    fun a ha => mem_inner_sub.1 (by simpa using ha))
  simpa only [add_comm z] using h

/-! ### The reduced graph -/

private lemma outGraph_adj {ω : Configuration d} {K : ℕ} {J : Finset (Vertex d)} {x y : Vertex d} :
    (outGraph ω K J).Adj x y ↔ (openGraph ω).Adj x y ∧ ∀ z ∈ J, ¬ IntPair K z x y := by
  rw [outGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact ⟨h.1.symm, fun z hz hp => h.2 z hz (intPair_symm hp)⟩
  · exact fun h => ⟨h.1.ne, Or.inl h⟩

private lemma outGraph_le (ω : Configuration d) (K : ℕ) (J : Finset (Vertex d)) :
    outGraph ω K J ≤ nearestNeighborGraph d :=
  fun _ _ h => openGraph_le ω (outGraph_adj.1 h).1

private lemma red_out {ω : Configuration d} {K : ℕ} {A C : Vertex d} {J : Finset (Vertex d)}
    {R : ℕ} {x y : Vertex d} (h : (outGraph ω K J).Adj x y) (hx : x ∈ cube 0 R)
    (hy : y ∈ cube 0 R) : (redGraph ω K A C J R).Adj x y := by
  rw [redGraph, SimpleGraph.fromRel_adj]
  exact ⟨h.ne, Or.inl (Or.inl ⟨h, hx, hy⟩)⟩

private lemma red_added {ω : Configuration d} {K : ℕ} {A C : Vertex d} {J : Finset (Vertex d)}
    {R : ℕ} {z : Vertex d} (hz : z ∈ J) (hAC : A ≠ C) :
    (redGraph ω K A C J R).Adj (z + A) (z + C) := by
  rw [redGraph, SimpleGraph.fromRel_adj]
  exact ⟨fun h => hAC (add_left_cancel h), Or.inl (Or.inr ⟨z, hz, rfl, rfl⟩)⟩

private lemma conn_of_adj {ω : Configuration d} {K : ℕ} {A C : Vertex d} {J : Finset (Vertex d)}
    {R : ℕ} {x y : Vertex d} (h : (redGraph ω K A C J R).Adj x y) (hx : x ∈ cube 0 R)
    (hy : y ∈ conn ω K A C J R) : x ∈ conn ω K A C J R := by
  obtain ⟨-, b, hb, hbi, hr⟩ := hy
  exact ⟨hx, b, hb, hbi, h.reachable.trans hr⟩

private lemma conn_ends {ω : Configuration d} {K : ℕ} {A C : Vertex d} {J : Finset (Vertex d)}
    {R : ℕ} (hA : A ∈ cube 0 K) (hC : C ∈ cube 0 K) (hAC : A ≠ C) (hR : 4 * K + 4 < R)
    (hJ : J ⊆ centres d K R) {z : Vertex d} (hz : z ∈ J) :
    z + A ∈ conn ω K A C J R ↔ z + C ∈ conn ω K A C J R := by
  have hin : ∀ X : Vertex d, X ∈ cube 0 K → z + X ∈ cube (0 : Vertex d) R := by
    intro X hX
    refine inner_sub_cube (cube_inside (hJ hz) hR (mem_cube_sub.1 ?_))
    rwa [add_sub_cancel_left]
  constructor
  · exact fun h => conn_of_adj (red_added hz hAC).symm (hin C hC) h
  · exact fun h => conn_of_adj (red_added hz hAC) (hin A hA) h

private lemma shown_gadget {ω : Configuration d} {K R₀ : ℕ} {A C z : Vertex d}
    {Yη Yw : SimpleGraph (Vertex d)} (hη : IsGadget K A C R₀ Yη) (hw : IsGadget K A C R₀ Yw)
    (h : ω ∈ showsAt K Yη z ∨ ω ∈ showsAt K Yw z) :
    ∃ Y, IsGadget K A C R₀ Y ∧ ω ∈ showsAt K Y z := by
  rcases h with h | h
  exacts [⟨Yη, hη, h⟩, ⟨Yw, hw, h⟩]

/-! ### A harmonic function of the open graph -/

theorem witness_holds : WitnessStatement := by
  intro d ω K A C R₀ q Yη Yw J R v hfd hR hJ hshow hv
  classical
  obtain ⟨-, hAc, hCc, hAi, hCi, hAC, -, -, hgη, hgw, -⟩ := hfd
  refine ⟨fun x hx => Set.indicator_of_notMem hx v, fun x hxc hxR => ?_⟩
  have hxcube : x ∈ cube (0 : Vertex d) R := inner_sub_cube hxR
  have hin : ∀ z ∈ J, ∀ X : Vertex d, X ∈ cube 0 K → z + X ∈ cube (0 : Vertex d) R := by
    intro z hz X hX
    refine inner_sub_cube (cube_inside (hJ hz) hR (mem_cube_sub.1 ?_))
    rwa [add_sub_cancel_left]
  -- every vertex which enters the flux at `x` is in the connected part
  have hout : ∀ y ∈ (outGraph ω K J).neighborSet x, y ∈ conn ω K A C J R := by
    intro y hy
    have hyc : y ∈ cube (0 : Vertex d) R :=
      nbr_cube (outGraph_le ω K J hy) hxR
    exact conn_of_adj (red_out (A := A) (C := C) hy hxcube hyc).symm hyc hxc
  have hC' : ∀ z ∈ J, x = z + A → z + C ∈ conn ω K A C J R := by
    intro z hz h
    exact (conn_ends hAc hCc hAC hR hJ hz).1 (h ▸ hxc)
  have hA' : ∀ z ∈ J, x = z + C → z + A ∈ conn ω K A C J R := by
    intro z hz h
    exact (conn_ends hAc hCc hAC hR hJ hz).2 (h ▸ hxc)
  have hfl : redFlux ω K A C R₀ J (fun y => ((Set.indicator (conn ω K A C J R) v y : ℤ) : ℝ)) x
      = redFlux ω K A C R₀ J (fun y => (v y : ℝ)) x := by
    unfold redFlux
    congr 1
    · unfold flux
      refine finsum_mem_congr rfl fun y hy => ?_
      simp only [Set.indicator_of_mem hxc, Set.indicator_of_mem (hout y hy)]
    · refine Finset.sum_congr rfl fun z hz => ?_
      congr 1
      · split_ifs with h
        · simp only [Set.indicator_of_mem hxc, Set.indicator_of_mem (hC' z hz h)]
        · rfl
      · split_ifs with h
        · simp only [Set.indicator_of_mem hxc, Set.indicator_of_mem (hA' z hz h)]
        · rfl
  rw [hfl]
  set u : Vertex d → ℝ := fun y => (v y : ℝ) with hu
  have hopen : flux (openGraph ω) u x = 0 := hv x hxR
  by_cases hcube : ∃ z ∈ J, x ∈ cube z K
  swap
  · -- no cube of `J` touches `x`
    have hset : (outGraph ω K J).neighborSet x = (openGraph ω).neighborSet x := by
      ext y
      simp only [SimpleGraph.mem_neighborSet, outGraph_adj]
      exact ⟨fun h => h.1, fun h => ⟨h, fun z hz hp => hcube ⟨z, hz, hp.1⟩⟩⟩
    have h1 : flux (outGraph ω K J) u x = 0 := by
      unfold flux at hopen ⊢
      rw [hset]
      exact hopen
    unfold redFlux
    rw [h1, zero_add]
    refine Finset.sum_eq_zero fun z hz => ?_
    have hne : ∀ X ∈ cube (0 : Vertex d) K, x ≠ z + X := by
      intro X hX h
      refine hcube ⟨z, hz, mem_cube_sub.1 ?_⟩
      rwa [h, add_sub_cancel_left]
    rw [if_neg (hne A hAc), if_neg (hne C hCc), add_zero]
  obtain ⟨z, hz, hxz⟩ := hcube
  have huniq : ∀ z' ∈ J, x ∈ cube z' K → z' = z := fun z' hz' h =>
    centres_unique (hJ hz') (hJ hz) h hxz
  have hsum : ∑ z' ∈ J, ((if x = z' + A then (u x - u (z' + C)) / R₀ else 0) +
        (if x = z' + C then (u x - u (z' + A)) / R₀ else 0))
      = (if x = z + A then (u x - u (z + C)) / R₀ else 0) +
        (if x = z + C then (u x - u (z + A)) / R₀ else 0) := by
    refine Finset.sum_eq_single z (fun z' hz' hne => ?_) (fun h => absurd hz h)
    have hne' : ∀ X ∈ cube (0 : Vertex d) K, x ≠ z' + X := by
      intro X hX h
      refine hne (huniq z' hz' (mem_cube_sub.1 ?_))
      rwa [h, add_sub_cancel_left]
    rw [if_neg (hne' A hAc), if_neg (hne' C hCc), add_zero]
  unfold redFlux
  rw [hsum]
  obtain ⟨a, rfl⟩ : ∃ a, x = a + z := ⟨x - z, (sub_add_cancel x z).symm⟩
  have hac : a ∈ cube (0 : Vertex d) K := by simpa using mem_cube_sub.2 hxz
  have hA_iff : a + z = z + A ↔ a = A := by rw [add_comm z, add_left_inj]
  have hC_iff : a + z = z + C ↔ a = C := by rw [add_comm z, add_left_inj]
  by_cases hai : a ∈ innerCube (0 : Vertex d) K
  · -- inside the cube all edges are removed
    have haz : a + z ∈ innerCube z K := mem_inner_sub.1 (by simpa using hai)
    have hset : (outGraph ω K J).neighborSet (a + z) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy => ?_
      rw [SimpleGraph.mem_neighborSet, outGraph_adj] at hy
      exact hy.2 z hz ⟨hxz, nbr_cube (openGraph_le ω hy.1) haz, Or.inl haz⟩
    have h1 : flux (outGraph ω K J) u (a + z) = 0 := by
      unfold flux
      rw [hset, finsum_mem_empty]
    rw [h1, if_neg (fun h => hAi ((hA_iff.1 h) ▸ hai)), if_neg (fun h => hCi ((hC_iff.1 h) ▸ hai))]
    simp
  -- on a face of the cube the interior edges act like the added edge
  obtain ⟨Y, hY, hs⟩ := shown_gadget hgη hgw (hshow z hz)
  have hharm : ∀ b ∈ innerCube (0 : Vertex d) K, flux Y (fun c => u (c + z)) b = 0 := by
    refine harmonic_shift hY.1 hs v hv fun b hb => ?_
    exact cube_inside (hJ hz) hR (mem_cube_sub.1 (by simpa using inner_sub_cube hb))
  have hresp := hY.2.2.1 (fun c => u (c + z)) hharm a hac hai
  have hsub : (outGraph ω K J).neighborSet (a + z) ⊆ (openGraph ω).neighborSet (a + z) :=
    fun y hy => (outGraph_adj.1 hy).1
  have hdiff : (openGraph ω).neighborSet (a + z) \ (outGraph ω K J).neighborSet (a + z)
      = (fun b => b + z) '' Y.neighborSet a := by
    ext y
    constructor
    · rintro ⟨hy, hno⟩
      rw [SimpleGraph.mem_neighborSet] at hy
      rw [SimpleGraph.mem_neighborSet, outGraph_adj, not_and] at hno
      have hex : ∃ z' ∈ J, IntPair K z' (a + z) y := by
        by_contra h
        exact hno hy fun z' hz' hp => h ⟨z', hz', hp⟩
      obtain ⟨z', hz', hp⟩ := hex
      rw [huniq z' hz' hp.1] at hp
      have hpair : IntPair K z (a + z) (y - z + z) := by rwa [sub_add_cancel]
      refine ⟨y - z, (open_iff hY.1 hs hpair).1 ?_, sub_add_cancel y z⟩
      rwa [sub_add_cancel]
    · rintro ⟨b, hb, rfl⟩
      have hab := hY.2.1 a b hb
      have hpair : IntPair K z (a + z) (b + z) := intPair_shift hac hab.2.1 hab.2.2
      refine ⟨(open_iff hY.1 hs hpair).2 hb, fun h => ?_⟩
      exact (outGraph_adj.1 h).2 z hz hpair
  have hsplit : flux (outGraph ω K J) u (a + z) + flux Y (fun c => u (c + z)) a = 0 := by
    have h := finsum_mem_add_sdiff (f := fun y => u (a + z) - u y) hsub
      (nbr_finite (openGraph_le ω) (a + z))
    rw [hdiff, finsum_shift] at h
    rw [← hopen]
    exact h
  have hterm : flux Y (fun c => u (c + z)) a
      = (if a + z = z + A then (u (a + z) - u (z + C)) / R₀ else 0) +
        (if a + z = z + C then (u (a + z) - u (z + A)) / R₀ else 0) := by
    rw [hresp]
    simp only [hA_iff, hC_iff, add_comm A z, add_comm C z]
    by_cases haA : a = A
    · have haC : a ≠ C := haA ▸ hAC
      rw [if_pos haA, if_pos haA, if_neg haC, add_zero, haA, add_comm A z]
    · rw [if_neg haA, if_neg haA, zero_add]
      by_cases haC : a = C
      · rw [if_pos haC, if_pos haC, haC, add_comm C z]
      · rw [if_neg haC, if_neg haC]
  rw [← hterm]
  exact hsplit

/-! ### The connected part reaches the boundary -/

theorem reach_holds : ReachStatement := by
  intro d ω K A C R₀ q Yη Yw J R x hfd hR hJ hshow hx hxin hinf
  classical
  obtain ⟨-, hAc, hCc, -, -, hAC, -, -, hgη, hgw, -⟩ := hfd
  -- an interior edge of a cube of `J` which leaves a face does so at `A` or `C`
  have hface : ∀ z ∈ J, ∀ a b : Vertex d, (openGraph ω).Adj a b → a ∉ innerCube z K →
      b ∈ innerCube z K → a = z + A ∨ a = z + C := by
    intro z hz a b hab ha hb
    obtain ⟨Y, hY, hs⟩ := shown_gadget hgη hgw (hshow z hz)
    have hac : a ∈ cube z K := nbr_cube (openGraph_le ω hab.symm) hb
    have hpair : IntPair K z (a - z + z) (b - z + z) := by
      rw [sub_add_cancel, sub_add_cancel]
      exact ⟨hac, inner_sub_cube hb, Or.inr hb⟩
    have hYab : Y.Adj (a - z) (b - z) := by
      refine (open_iff hY.1 hs hpair).1 ?_
      rwa [sub_add_cancel, sub_add_cancel]
    rcases hY.2.2.2 _ _ hYab (fun h => ha (mem_inner_sub.1 h)) with h | h
    · exact Or.inl (by rw [← h]; abel)
    · exact Or.inr (by rw [← h]; abel)
  have hboth : ∀ z ∈ J, ∀ a : Vertex d, a = z + A ∨ a = z + C →
      (a ∈ conn ω K A C J R ↔ z + A ∈ conn ω K A C J R) := by
    rintro z hz a (rfl | rfl)
    · exact Iff.rfl
    · exact (conn_ends hAc hCc hAC hR hJ hz).symm
  -- along an open walk which leaves the big cube
  have key : ∀ (a b : Vertex d) (p : (openGraph ω).Walk a b), b ∉ cube (0 : Vertex d) R →
      a ∈ cube (0 : Vertex d) R →
      ((∀ z ∈ J, a ∉ innerCube z K) → a ∈ conn ω K A C J R) ∧
        ∀ z ∈ J, a ∈ innerCube z K → z + A ∈ conn ω K A C J R := by
    intro a b p
    induction p with
    | nil => exact fun hb ha => absurd ha hb
    | @cons a a' b h p ih =>
      intro hb ha
      by_cases ha' : a' ∈ cube (0 : Vertex d) R
      swap
      · have hbdry : a ∉ innerCube (0 : Vertex d) R :=
          fun hi => ha' (nbr_cube (openGraph_le ω h) hi)
        refine ⟨fun _ => ⟨ha, a, ha, hbdry, SimpleGraph.Reachable.refl _⟩, fun z hz hi => ?_⟩
        exact absurd (inner_sub_cube (cube_inside (hJ hz) hR
          (nbr_cube (openGraph_le ω h) hi))) ha'
      obtain ⟨ih1, ih2⟩ := ih hb ha'
      by_cases hin : ∃ z ∈ J, a ∈ innerCube z K
      · obtain ⟨z, hz, haz⟩ := hin
        have hgoal : z + A ∈ conn ω K A C J R := by
          by_cases hin' : ∃ z' ∈ J, a' ∈ innerCube z' K
          · obtain ⟨z', hz', haz'⟩ := hin'
            have : z' = z := centres_unique (hJ hz') (hJ hz) (inner_sub_cube haz')
              (nbr_cube (openGraph_le ω h) haz)
            exact this ▸ ih2 z' hz' haz'
          · have h1 : a' ∉ innerCube z K := fun h1 => hin' ⟨z, hz, h1⟩
            have h2 := hface z hz a' a h.symm h1 haz
            exact (hboth z hz a' h2).1 (ih1 fun z' hz' h3 => hin' ⟨z', hz', h3⟩)
        refine ⟨fun h1 => absurd haz (h1 z hz), fun z' hz' haz' => ?_⟩
        have : z' = z := centres_unique (hJ hz') (hJ hz) (inner_sub_cube haz')
          (inner_sub_cube haz)
        exact this ▸ hgoal
      · have hnot : ∀ z ∈ J, a ∉ innerCube z K := fun z hz h1 => hin ⟨z, hz, h1⟩
        refine ⟨fun _ => ?_, fun z hz haz => absurd haz (hnot z hz)⟩
        by_cases hin' : ∃ z' ∈ J, a' ∈ innerCube z' K
        · obtain ⟨z', hz', haz'⟩ := hin'
          have h2 := hface z' hz' a a' h (hnot z' hz') haz'
          exact (hboth z' hz' a h2).2 (ih2 z' hz' haz')
        · have hout : (outGraph ω K J).Adj a a' :=
            outGraph_adj.2 ⟨h, fun z hz hp => hp.2.2.elim (hnot z hz)
              (fun h1 => hin' ⟨z, hz, h1⟩)⟩
          exact conn_of_adj (red_out hout ha ha') ha
            (ih1 fun z' hz' h3 => hin' ⟨z', hz', h3⟩)
  have hfin : (cube (0 : Vertex d) R).Finite := by
    refine (Fintype.piFinset fun _ : Fin d =>
      Finset.Icc (-(R : ℤ)) (R : ℤ)).finite_toSet.subset fun y hy => ?_
    refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_)
    have h : |y i - 0| ≤ (R : ℤ) := hy i
    rw [sub_zero] at h
    exact abs_le.1 h
  obtain ⟨b, hb, hreach⟩ := (mem_infiniteComponentEvent_iff ω x).1 hinf hfin.toFinset
  obtain ⟨p⟩ := hreach
  exact (key x b p (fun h => hb (hfin.mem_toFinset.2 h)) hx).1 hxin

/-! ### The dimension of the reductions -/

private lemma flux_add {G : SimpleGraph (Vertex d)} (hG : G ≤ nearestNeighborGraph d)
    (u v : Vertex d → ℝ) (x : Vertex d) :
    flux G (fun y => u y + v y) x = flux G u x + flux G v x := by
  unfold flux
  rw [← finsum_mem_add_distrib (nbr_finite hG x)]
  exact finsum_mem_congr rfl fun y _ => by ring

private lemma flux_smul {G : SimpleGraph (Vertex d)} (hG : G ≤ nearestNeighborGraph d)
    (c : ℝ) (u : Vertex d → ℝ) (x : Vertex d) :
    flux G (fun y => c * u y) x = c * flux G u x := by
  have h := nbr_finite hG x
  unfold flux
  rw [finsum_mem_eq_finite_toFinset_sum _ h, finsum_mem_eq_finite_toFinset_sum _ h,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

private lemma redFlux_add (ω : Configuration d) (K : ℕ) (A C : Vertex d) (R₀ : ℕ)
    (J : Finset (Vertex d)) (u v : Vertex d → ℝ) (x : Vertex d) :
    redFlux ω K A C R₀ J (fun y => u y + v y) x
      = redFlux ω K A C R₀ J u x + redFlux ω K A C R₀ J v x := by
  unfold redFlux
  rw [flux_add (outGraph_le ω K J), add_add_add_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> ring

private lemma redFlux_smul (ω : Configuration d) (K : ℕ) (A C : Vertex d) (R₀ : ℕ)
    (J : Finset (Vertex d)) (c : ℝ) (u : Vertex d → ℝ) (x : Vertex d) :
    redFlux ω K A C R₀ J (fun y => c * u y) x = c * redFlux ω K A C R₀ J u x := by
  unfold redFlux
  rw [flux_smul (outGraph_le ω K J), mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> ring

/-- A function of `redSet` which vanishes on the boundary has no positive value. -/
private lemma redSet_nonpos {ω : Configuration d} {K : ℕ} {A C : Vertex d} {R₀ : ℕ}
    {J : Finset (Vertex d)} {R : ℕ} {u : Vertex d → ℤ} (hR₀ : 0 < R₀) (hAC : A ≠ C)
    (hu : u ∈ redSet ω K A C R₀ J R)
    (hb : ∀ y ∈ cube (0 : Vertex d) R, y ∉ innerCube (0 : Vertex d) R → u y = 0)
    (hfin : (conn ω K A C J R).Finite) (x : Vertex d) : u x ≤ 0 := by
  classical
  by_contra hx
  push Not at hx
  have hxc : x ∈ conn ω K A C J R := by
    by_contra h
    rw [hu.1 x h] at hx
    exact lt_irrefl _ hx
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image hfin.toFinset u ⟨x, hfin.mem_toFinset.2 hxc⟩
  rw [Set.Finite.mem_toFinset] at hm
  have hM : 0 < u m := lt_of_lt_of_le hx (hmax x (hfin.mem_toFinset.2 hxc))
  have hle : ∀ y, u y ≤ u m := by
    intro y
    by_cases h : y ∈ conn ω K A C J R
    · exact hmax y (hfin.mem_toFinset.2 h)
    · rw [hu.1 y h]
      exact hM.le
  have hR₀' : (0 : ℝ) < R₀ := by exact_mod_cast hR₀
  -- at a vertex with the largest value all neighbours have it
  have hstep : ∀ w w', (redGraph ω K A C J R).Adj w w' → w ∈ conn ω K A C J R → u w = u m →
      u w' = u m := by
    intro w w' hadj hw huw
    have hwi : w ∈ innerCube (0 : Vertex d) R := by
      by_contra h
      rw [hb w hw.1 h] at huw
      omega
    have h0 := hu.2 w hw hwi
    have hge : ∀ y, (0 : ℝ) ≤ (u w : ℝ) - (u y : ℝ) := by
      intro y
      rw [sub_nonneg, huw]
      exact_mod_cast hle y
    set f : Vertex d → ℝ := fun z =>
      (if w = z + A then ((u w : ℝ) - (u (z + C) : ℝ)) / R₀ else 0) +
        (if w = z + C then ((u w : ℝ) - (u (z + A) : ℝ)) / R₀ else 0) with hf
    have hif : ∀ (P : Prop) [Decidable P] (y : Vertex d),
        (0 : ℝ) ≤ if P then ((u w : ℝ) - (u y : ℝ)) / R₀ else 0 := by
      intro P _ y
      split_ifs
      exacts [div_nonneg (hge y) hR₀'.le, le_rfl]
    have hf0 : ∀ z ∈ J, 0 ≤ f z := fun z _ => add_nonneg (hif _ _) (hif _ _)
    have hfl0 : 0 ≤ flux (outGraph ω K J) (fun y => (u y : ℝ)) w := by
      unfold flux
      exact finsum_mem_induction (fun t : ℝ => 0 ≤ t) le_rfl (fun _ _ => add_nonneg)
        fun y _ => hge y
    have hsum0 : 0 ≤ ∑ z ∈ J, f z := Finset.sum_nonneg hf0
    change flux (outGraph ω K J) (fun y => (u y : ℝ)) w + ∑ z ∈ J, f z = 0 at h0
    have hfl : flux (outGraph ω K J) (fun y => (u y : ℝ)) w = 0 := by linarith
    have hsum : ∑ z ∈ J, f z = 0 := by linarith
    have hadded : ∀ z ∈ J, ∀ X Y : Vertex d, w = z + X → w' = z + Y →
        (X = A ∧ Y = C) ∨ (X = C ∧ Y = A) → u w' = u m := by
      intro z hz X Y hX hY hXY
      have hz0 := (Finset.sum_eq_zero_iff_of_nonneg hf0).1 hsum z hz
      have h1 := (add_eq_zero_iff_of_nonneg (hif (w = z + A) (z + C))
        (hif (w = z + C) (z + A))).1 hz0
      have key : ((u w : ℝ) - (u w' : ℝ)) / R₀ = 0 := by
        rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have := h1.1
          rwa [if_pos hX, ← hY] at this
        · have := h1.2
          rwa [if_pos hX, ← hY] at this
      rw [div_eq_zero_iff, or_iff_left hR₀'.ne', sub_eq_zero] at key
      have : u w = u w' := by exact_mod_cast key
      omega
    rw [redGraph, SimpleGraph.fromRel_adj] at hadj
    have hout : (outGraph ω K J).Adj w w' → u w' = u m := by
      intro h
      have hfin' := nbr_finite (outGraph_le ω K J) w
      unfold flux at hfl
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin'] at hfl
      have := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hge y).1 hfl w'
        (hfin'.mem_toFinset.2 h)
      rw [sub_eq_zero] at this
      have : u w = u w' := by exact_mod_cast this
      omega
    rcases hadj.2 with (⟨h, -, -⟩ | ⟨z, hz, h1, h2⟩) | (⟨h, -, -⟩ | ⟨z, hz, h1, h2⟩)
    · exact hout h
    · exact hadded z hz A C h1 h2 (Or.inl ⟨rfl, rfl⟩)
    · exact hout h.symm
    · exact hadded z hz C A h2 h1 (Or.inr ⟨rfl, rfl⟩)
  have hwalk : ∀ (w y : Vertex d) (p : (redGraph ω K A C J R).Walk w y),
      y ∈ cube (0 : Vertex d) R → y ∉ innerCube (0 : Vertex d) R →
      w ∈ conn ω K A C J R → u w = u m → False := by
    intro w y p
    induction p with
    | nil =>
      intro hy hyi _ huw
      rw [hb _ hy hyi] at huw
      omega
    | @cons w w' y h p ih =>
      intro hy hyi hw huw
      have huw' := hstep w w' h hw huw
      have hw' : w' ∈ conn ω K A C J R := by
        by_contra hc
        rw [hu.1 w' hc] at huw'
        omega
      exact ih hy hyi hw' huw'
  obtain ⟨-, y, hy, hyi, ⟨p⟩⟩ := id hm
  exact hwalk m y p hy hyi hm rfl

theorem rank_holds : RankStatement := by
  intro d ω K A C R₀ q J R hR₀ hq hAC _ _ _ _
  haveI : Fact q.Prime := ⟨hq⟩
  classical
  have hfinc : (conn ω K A C J R).Finite := by
    refine (Fintype.piFinset fun _ : Fin d =>
      Finset.Icc (-(R : ℤ)) (R : ℤ)).finite_toSet.subset fun y hy => ?_
    refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_)
    have h : |y i - 0| ≤ (R : ℤ) := hy.1 i
    rw [sub_zero] at h
    exact abs_le.1 h
  have hcast : ∀ u v : Vertex d → ℤ, (fun y => (((u + v) y : ℤ) : ℝ))
      = fun y => (u y : ℝ) + (v y : ℝ) := by
    intro u v
    funext y
    simp
  have hsmul : ∀ (n : ℤ) (u : Vertex d → ℤ), (fun y => (((n • u) y : ℤ) : ℝ))
      = fun y => (n : ℝ) * (u y : ℝ) := by
    intro n u
    funext y
    simp
  set S : Submodule ℤ (Vertex d → ℤ) :=
    { carrier := redSet ω K A C R₀ J R
      zero_mem' := by
        refine ⟨fun _ _ => rfl, fun x _ _ => ?_⟩
        have h := redFlux_smul ω K A C R₀ J 0 (fun _ => 0) x
        simp only [zero_mul] at h
        simpa using h
      add_mem' := by
        intro u v hu hv
        refine ⟨fun x hx => ?_, fun x hx hxi => ?_⟩
        · rw [Pi.add_apply, hu.1 x hx, hv.1 x hx, add_zero]
        · rw [hcast, redFlux_add, hu.2 x hx hxi, hv.2 x hx hxi, add_zero]
      smul_mem' := by
        intro n u hu
        refine ⟨fun x hx => ?_, fun x hx hxi => ?_⟩
        · rw [Pi.smul_apply, hu.1 x hx, smul_zero]
        · rw [hsmul, redFlux_smul, hu.2 x hx hxi, mul_zero] } with hS
  set res : S →ₗ[ℤ] (qbdry d R → ℤ) :=
    (LinearMap.funLeft ℤ ℤ (fun y : qbdry d R => y.1)).comp S.subtype with hres
  have hinj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hb : ∀ y ∈ cube (0 : Vertex d) R, y ∉ innerCube (0 : Vertex d) R → u.1 y = 0 := by
      intro y hy hyi
      have hmem : y ∈ qbdry d R := by
        rw [qbdry, Finset.mem_filter, Fintype.mem_piFinset]
        have hle : ∀ i, |y i| ≤ (R : ℤ) := fun i => by simpa using hy i
        refine ⟨fun i => Finset.mem_Icc.2 (abs_le.1 (hle i)), ?_⟩
        have h : ¬ ∀ i, |y i - 0| < (R : ℤ) := hyi
        push Not at h
        obtain ⟨i, hi⟩ := h
        rw [sub_zero] at hi
        exact ⟨i, le_antisymm (hle i) hi⟩
      exact congrFun hu ⟨y, hmem⟩
    have hneg : -u.1 ∈ redSet ω K A C R₀ J R := (S.neg_mem u.2 :)
    refine Subtype.ext (funext fun x => ?_)
    have h1 := redSet_nonpos hR₀ hAC u.2 hb hfinc x
    have h2 := redSet_nonpos hR₀ hAC hneg
      (fun y hy hyi => by rw [Pi.neg_apply, hb y hy hyi, neg_zero]) hfinc x
    rw [Pi.neg_apply] at h2
    change u.1 x = 0
    omega
  haveI : Module.Finite ℤ S := Module.Finite.of_injective res hinj
  have hrank : Module.finrank ℤ S ≤ (qbdry d R).card := by
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
  set bs := Module.finBasis ℤ S with hbs
  set red : (Vertex d → ℤ) → (Vertex d → ZMod q) := fun u x => (u x : ZMod q) with hred
  set gen : Fin (Module.finrank ℤ S) → (Vertex d → ZMod q) := fun i => red (bs i).1 with hgen
  have hle : redSpace q ω K A C R₀ J R ≤ Submodule.span (ZMod q) (Set.range gen) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    have hsum := bs.sum_repr ⟨u, hu⟩
    have hsum' : u = ∑ i, bs.repr ⟨u, hu⟩ i • (bs i).1 := by
      have h := congrArg Subtype.val hsum
      simp only [Submodule.coe_sum, SetLike.val_smul] at h
      exact h.symm
    have hmap : (fun x => (u x : ZMod q)) = ∑ i, ((bs.repr ⟨u, hu⟩ i : ℤ) : ZMod q) • gen i := by
      funext x
      conv_lhs => rw [hsum']
      simp [hgen, hred, Finset.sum_apply]
    rw [SetLike.mem_coe]
    change (fun x => (u x : ZMod q)) ∈ Submodule.span (ZMod q) (Set.range gen)
    rw [hmap]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  haveI : Module.Finite (ZMod q) (Submodule.span (ZMod q) (Set.range gen)) :=
    Module.Finite.span_of_finite _ (Set.finite_range gen)
  refine ⟨Submodule.finiteDimensional_of_le hle, ?_⟩
  refine (Submodule.finrank_mono hle).trans ?_
  refine (finrank_range_le_card gen).trans ?_
  rw [Fintype.card_fin]
  exact hrank

end IntegerRigidity.CutT
