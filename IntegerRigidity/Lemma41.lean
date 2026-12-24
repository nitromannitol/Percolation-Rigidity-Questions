/-
`Lemma41`, a part of the density piece: the energy of the plane in `Q_{K-1}` is bounded by the
oscillation, on the face, of the plane of the configuration with the interior of `Q_K` closed. It
uses the parts `ClusterCompare` and `Potential`, which are premises of its type. The result is about
Problem 1.4.

All sums are finite. The plane of the inner cluster is the outer plane plus a bounded potential, up
to a constant; comparing energies over the edges which leave the outer cluster gives the bound.
-/
import IntegerRigidity.CutD

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology

namespace IntegerRigidity.CutD

open LatticeProb LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d} {K : ℕ} {x y z z' : Vertex d}

/-! ## The bonds of the changed configuration -/

lemma adj_of_outer_adj (h : (openGraph (outer K ω)).Adj x y) : (openGraph ω).Adj x y := by
  obtain ⟨h, ho⟩ := h
  refine ⟨h, ?_⟩
  unfold outer at ho
  split_ifs at ho
  exact ho

lemma coord_le_one (h : (nearestNeighborGraph d).Adj x y) (i : Fin d) : |x i - y i| ≤ 1 := by
  have h1 : ∑ k, |x k - y k| = 1 := lattice_adj_iff_l1Dist.1 h
  have h2 := Finset.single_le_sum (f := fun k => |x k - y k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)
  exact h2.trans h1.le

lemma coord_eq_of_ne (h : (nearestNeighborGraph d).Adj x y) {i j : Fin d} (hi : x i ≠ y i)
    (hij : j ≠ i) : x j = y j := by
  have h1 : ∑ k, |x k - y k| = 1 := lattice_adj_iff_l1Dist.1 h
  have h2 : ∑ k ∈ ({i, j} : Finset (Fin d)), |x k - y k| ≤ ∑ k, |x k - y k| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
  rw [Finset.sum_pair hij.symm, h1] at h2
  have h3 : 0 < |x i - y i| := abs_pos.2 (sub_ne_zero.2 hi)
  have h4 : |x j - y j| = 0 := le_antisymm (by omega) (abs_nonneg _)
  exact sub_eq_zero.1 (abs_eq_zero.1 h4)

lemma not_outer_adj_of_inner (hx : x ∈ innerCube (0 : Vertex d) K) :
    ¬ (openGraph (outer K ω)).Adj x y := by
  rintro ⟨h, ho⟩
  have hxc : x ∈ cube (0 : Vertex d) K := fun i => (hx i).le
  have hyc : y ∈ cube (0 : Vertex d) K := fun i => by
    have h1 := abs_le.1 (coord_le_one h i)
    have h2 : |x i - 0| < (K : ℤ) := hx i
    rw [sub_zero, abs_lt] at h2
    change |y i - 0| ≤ (K : ℤ)
    rw [sub_zero, abs_le]
    omega
  have hb : IsInteriorBond K (bondOfAdjacent h) := ⟨x, y, h, rfl, hxc, hyc, Or.inl hx⟩
  simp [outer, hb] at ho

lemma outer_adj_of (h : (openGraph ω).Adj x y) (hx : x ∉ innerCube (0 : Vertex d) K)
    (hy : y ∉ innerCube (0 : Vertex d) K) : (openGraph (outer K ω)).Adj x y := by
  obtain ⟨h, ho⟩ := h
  have hb : ¬ IsInteriorBond K (bondOfAdjacent h) := by
    rintro ⟨a, b, hab, heq, -, -, hin⟩
    have h' : s(x, y) = s(a, b) := congrArg Subtype.val heq
    rcases Sym2.eq_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hin with hin | hin
      · exact hx (h1 ▸ hin)
      · exact hy (h2 ▸ hin)
    · rcases hin with hin | hin
      · exact hy (h2 ▸ hin)
      · exact hx (h1 ▸ hin)
  refine ⟨h, ?_⟩
  simpa [outer, hb] using ho

/-- An interior point is isolated, so it is in no infinite cluster. -/
lemma not_mem_of_inner (C : OpenComponent (outer K ω)) (hC : C.supp.Infinite)
    (hx : x ∈ innerCube (0 : Vertex d) K) : x ∉ C.supp := by
  intro hxC
  obtain ⟨w, hw, hne⟩ := (hC.sdiff (Set.finite_singleton x)).nonempty
  have hr : (openGraph (outer K ω)).Reachable x w :=
    SimpleGraph.ConnectedComponent.exact
      (((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 hxC).trans
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 hw).symm)
  obtain ⟨p⟩ := hr
  cases p with
  | nil => exact hne rfl
  | cons hab _ => exact not_outer_adj_of_inner hx hab

/-- An open edge of `ω` which leaves the changed cluster goes from the face into the interior. -/
lemma face_of_leaving (C : OpenComponent (outer K ω)) (hC : C.supp.Infinite)
    (hy : y ∈ C.supp) (hz : z ∉ C.supp) (h : (openGraph ω).Adj y z) :
    FaceVertex K y ∧ z ∈ innerCube (0 : Vertex d) K := by
  have hyi : y ∉ innerCube (0 : Vertex d) K := fun hin => not_mem_of_inner C hC hin hy
  have hzi : z ∈ innerCube (0 : Vertex d) K := by
    by_contra hzi
    exact hz ((SimpleGraph.ConnectedComponent.mem_supp_congr_adj C
      (outer_adj_of h hyi hzi)).1 hy)
  refine ⟨?_, hzi⟩
  obtain ⟨i, hi⟩ := not_forall.1 hyi
  have hzi' : ∀ j, |z j| < (K : ℤ) := fun j => by
    have h := hzi j
    change |z j - 0| < (K : ℤ) at h
    rwa [sub_zero] at h
  have hyK : (K : ℤ) ≤ |y i| := by
    change ¬ |y i - 0| < (K : ℤ) at hi
    rw [sub_zero] at hi
    exact not_lt.1 hi
  have h1 := coord_le_one h.choose i
  have hne : y i ≠ z i := by
    intro he
    rw [he] at hyK
    exact absurd (hzi' i) (not_lt.2 hyK)
  have h2 := hzi' i
  have h3 : |y i| - |z i| ≤ |y i - z i| := abs_sub_abs_le_abs_sub _ _
  refine ⟨i, by omega, fun j hj => ?_⟩
  rw [coord_eq_of_ne h.choose hne hj]
  exact hzi' j

/-- A face point has at most one interior neighbor. -/
lemma inner_nbr_unique (hy : FaceVertex K y) (hz : z ∈ innerCube (0 : Vertex d) K)
    (hz' : z' ∈ innerCube (0 : Vertex d) K) (h : (nearestNeighborGraph d).Adj y z)
    (h' : (nearestNeighborGraph d).Adj y z') : z = z' := by
  obtain ⟨i, hi, -⟩ := hy
  have hin : ∀ w ∈ innerCube (0 : Vertex d) K, |w i| < (K : ℤ) := fun w hw => by
    have h := hw i
    change |w i - 0| < (K : ℤ) at h
    rwa [sub_zero] at h
  have hne : ∀ w ∈ innerCube (0 : Vertex d) K, y i ≠ w i := by
    intro w hw he
    have h := hin w hw
    rw [← he, hi] at h
    exact lt_irrefl _ h
  funext j
  by_cases hj : j = i
  · rw [hj]
    have h1 := abs_le.1 (coord_le_one h i)
    have h2 := abs_le.1 (coord_le_one h' i)
    have h3 := abs_lt.1 (hin z hz)
    have h4 := abs_lt.1 (hin z' hz')
    have h5 := hne z hz
    have h6 := hne z' hz'
    rcases (abs_eq (Int.natCast_nonneg K)).1 hi with h7 | h7 <;> omega
  · rw [← coord_eq_of_ne h (hne z hz) hj, ← coord_eq_of_ne h' (hne z' hz') hj]

/-! ## Counting the face -/

/-- The face of `Q_K` without its edges. -/
noncomputable def faceSet (d K : ℕ) : Finset (Vertex d) :=
  Finset.univ.biUnion fun i : Fin d => Fintype.piFinset fun j =>
    if j = i then {-(K : ℤ), (K : ℤ)} else Finset.Icc (-(K : ℤ) + 1) ((K : ℤ) - 1)

lemma mem_faceSet (h : FaceVertex K y) : y ∈ faceSet d K := by
  obtain ⟨i, hi, ho⟩ := h
  refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Fintype.mem_piFinset.2 fun j => ?_⟩
  split_ifs with hj
  · rw [hj, Finset.mem_insert, Finset.mem_singleton]
    rcases (abs_eq (Int.natCast_nonneg K)).1 hi with h | h
    · exact Or.inr h
    · exact Or.inl h
  · have h := abs_lt.1 (ho j hj)
    rw [Finset.mem_Icc]
    omega

lemma card_faceSet_le (hK : 1 ≤ K) : (faceSet d K).card ≤ d * (2 * (2 * K - 1) ^ (d - 1)) := by
  refine Finset.card_biUnion_le.trans (le_of_eq ?_)
  have h2 : ({-(K : ℤ), (K : ℤ)} : Finset ℤ).card = 2 := Finset.card_pair (by omega)
  have h3 : (Finset.Icc (-(K : ℤ) + 1) ((K : ℤ) - 1)).card = 2 * K - 1 := by
    rw [Int.card_Icc]
    omega
  have h : ∀ i : Fin d, (Fintype.piFinset fun j : Fin d =>
      if j = i then {-(K : ℤ), (K : ℤ)} else Finset.Icc (-(K : ℤ) + 1) ((K : ℤ) - 1)).card
        = 2 * (2 * K - 1) ^ (d - 1) := by
    intro i
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      if_pos rfl, h2]
    congr 1
    rw [Finset.prod_congr rfl (g := fun _ => 2 * K - 1) fun j hj => by
      rw [if_neg (Finset.ne_of_mem_erase hj), h3], Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-! ## Slopes -/

/-- A function within a bounded distance of a function of slope `p` has slope `p`. -/
lemma slope_of_bounded_diff {η η' : Configuration d} (C : OpenComponent η)
    (C' : OpenComponent η') (ι : C → C') (hι : ∀ x, (ι x).val = x.val) (p : Fin d → ℝ)
    (u : C' → ℝ) (v : C → ℝ) (B : ℝ) (hB : ∀ x, |v x - u (ι x)| ≤ B)
    (hu : componentSlopeAsymptotics C' p u) : componentSlopeAsymptotics C p v := by
  intro ε hε
  obtain ⟨R₀, hR₀, h⟩ := hu (ε / 2) (half_pos hε)
  refine ⟨max R₀ (2 * B / ε), lt_of_lt_of_le hR₀ (le_max_left _ _), fun R hR x hx => ?_⟩
  have hx' : ι x ∈ componentEuclideanBall C' 0 R := by
    rw [mem_componentEuclideanBall] at hx ⊢
    rwa [hι]
  have h1 := h R ((le_max_left _ _).trans hR) _ hx'
  have hs : componentSlope C' p (ι x) = componentSlope C p x := by
    unfold componentSlope
    rw [hι]
  rw [hs] at h1
  have h2 : 2 * B ≤ R * ε := (div_le_iff₀ hε).1 ((le_max_right _ _).trans hR)
  calc |v x - componentSlope C p x|
      ≤ |v x - u (ι x)| + |u (ι x) - componentSlope C p x| := abs_sub_le _ _ _
    _ ≤ B + ε / 2 * R := add_le_add (hB x) h1
    _ ≤ ε * R := by linarith

/-- A harmonic function with a slope is in the growth space. -/
lemma mem_growth_of_slope {η : Configuration d} (C : OpenComponent η) (p : Fin d → ℝ)
    (u : C → ℝ) (hu : ∀ x, componentLaplacian C u x = 0)
    (hs : componentSlopeAsymptotics C p u) : u ∈ harmonicGrowthSpace C 1 := by
  obtain ⟨R₀, hR₀, h⟩ := hs 1 one_pos
  set P : ℝ := ∑ i, |p i| with hP
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine mem_harmonicGrowthSpace_one_of_global_l1_bound C u hu (M := P + R₀ + 2)
    (by linarith) fun x => ?_
  set S : ℝ := ∑ i : Fin d, |(x.val i : ℝ)| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdist : dist (latticeEuclideanEmbedding x.val) (latticeEuclideanEmbedding 0) ≤ S := by
    rw [EuclideanSpace.dist_eq, Real.sqrt_le_left hS0]
    have h0 : ∀ i, dist ((latticeEuclideanEmbedding x.val) i)
        ((latticeEuclideanEmbedding (0 : Vertex d)) i) = |(x.val i : ℝ)| := fun i => by
      change dist (x.val i : ℝ) ((0 : ℤ) : ℝ) = _
      rw [Int.cast_zero, Real.dist_eq, sub_zero]
    simp only [h0]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
  have hx : x ∈ componentEuclideanBall C 0 (R₀ + S + 1) := by
    rw [mem_componentEuclideanBall]
    exact lt_of_le_of_lt hdist (by linarith)
  have h1 := h (R₀ + S + 1) (by linarith) x hx
  have h2 : |componentSlope C p x| ≤ P * S := by
    unfold componentSlope
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hP, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i => |(x.val i : ℝ)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)) (abs_nonneg _)
  have h3 : |u x| ≤ |u x - componentSlope C p x| + |componentSlope C p x| := by
    have h := abs_add_le (u x - componentSlope C p x) (componentSlope C p x)
    rwa [sub_add_cancel] at h
  nlinarith [mul_nonneg hR₀.le hS0]

/-! ## D5 -/

/-- The bound for the two clusters. `C0` is the cluster of `ω` and `C1` that of the changed
configuration. -/
lemma energy_le_face [NeZero d] (hP : Potential) (hK : 1 ≤ K) (C0 : OpenComponent ω)
    (C1 : OpenComponent (outer K ω)) (hsub : C1.supp ⊆ C0.supp)
    (hfin : (C0.supp \ C1.supp).Finite) (hinf : C1.supp.Infinite)
    (huniq : ∀ o : C1, ∃! u : C1 → ℝ, IsCorrectedPlane C1 (Pi.single 0 1) u ∧ u o = 0)
    (Φ₀ : C0 → ℝ) (Φ₁ : C1 → ℝ) (hΦ0 : IsCorrectedPlane C0 (Pi.single 0 1) Φ₀)
    (hΦ1 : IsCorrectedPlane C1 (Pi.single 0 1) Φ₁) (m M : ℝ)
    (hface : ∀ x : C1, FaceVertex K x.val → m ≤ Φ₁ x ∧ Φ₁ x ≤ M) :
    cubeEnergy C0 (K - 1) Φ₀
      ≤ 4 * (d : ℝ) * (2 * (K : ℝ) - 1) ^ (d - 1) * (M - m) ^ 2 := by
  classical
  let ι : C1 → C0 := fun x => ⟨x.val, hsub x.property⟩
  have hιinj : Function.Injective ι := fun a b h =>
    Subtype.ext (congrArg (fun c : C0 => c.val) h)
  have hcg0 : ∀ a b : C0, (componentGraph C0).Adj a b ↔ (openGraph ω).Adj a.val b.val :=
    fun _ _ => Iff.rfl
  have hcg1 : ∀ a b : C1,
      (componentGraph C1).Adj a b ↔ (openGraph (outer K ω)).Adj a.val b.val := fun _ _ => Iff.rfl
  -- the part of the big cluster outside the small one
  have hSfin : {x : C0 | x.val ∉ C1.supp}.Finite :=
    (hfin.preimage (f := fun x : C0 => x.val) Subtype.val_injective.injOn).subset
      fun x hx => ⟨x.property, hx⟩
  set S : Finset C0 := hSfin.toFinset with hSdef
  have hmemS : ∀ x : C0, x ∈ S ↔ x.val ∉ C1.supp := fun x => hSfin.mem_toFinset
  have hcubefin : (cube (0 : Vertex d) K).Finite := by
    refine (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(K : ℤ)) K).finite_toSet.subset
      fun x hx => ?_
    refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_)
    have h : |x i - 0| ≤ (K : ℤ) := hx i
    rwa [sub_zero, abs_le] at h
  have hTfin : {y : C1 | y.val ∈ cube (0 : Vertex d) K}.Finite :=
    hcubefin.preimage (f := fun y : C1 => y.val) Subtype.val_injective.injOn
  set T : Finset C1 := hTfin.toFinset with hTdef
  have hmemT : ∀ y : C1, y ∈ T ↔ y.val ∈ cube (0 : Vertex d) K := fun y => hTfin.mem_toFinset
  have hfaceT : ∀ y : C1, FaceVertex K y.val → y ∈ T := by
    intro y hy
    obtain ⟨i, hi, ho⟩ := hy
    refine (hmemT y).2 fun j => ?_
    change |y.val j - 0| ≤ (K : ℤ)
    rw [sub_zero]
    by_cases hj : j = i
    · rw [hj, hi]
    · exact (ho j hj).le
  have hleave : ∀ (y : C1) (z : C0), z ∈ S → (componentGraph C0).Adj (ι y) z →
      FaceVertex K y.val ∧ z.val ∈ innerCube (0 : Vertex d) K := fun y z hz h =>
    face_of_leaving C1 hinf y.property ((hmemS z).1 hz) ((hcg0 _ _).1 h)
  -- the two Laplacians
  have hsplit : ∀ (y : C1) (g : C0 → ℝ),
      ∑ z ∈ (componentGraph C0).neighborFinset (ι y), g z
        = ∑ w ∈ (componentGraph C1).neighborFinset y, g (ι w)
          + ∑ z ∈ S, if (componentGraph C0).Adj (ι y) z then g z else 0 := by
    intro y g
    rw [← Finset.sum_filter_add_sum_filter_not ((componentGraph C0).neighborFinset (ι y))
      (fun z => z.val ∈ C1.supp)]
    congr 1
    · have himg : ((componentGraph C0).neighborFinset (ι y)).filter (fun z => z.val ∈ C1.supp)
          = ((componentGraph C1).neighborFinset y).image ι := by
        ext z
        rw [Finset.mem_filter, Finset.mem_image, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hadj, hz⟩
          refine ⟨⟨z.val, hz⟩, ?_, Subtype.ext rfl⟩
          rw [SimpleGraph.mem_neighborFinset, hcg1]
          exact outer_adj_of ((hcg0 _ _).1 hadj)
            (fun h => not_mem_of_inner C1 hinf h y.property)
            (fun h => not_mem_of_inner C1 hinf h hz)
        · rintro ⟨w, hw, rfl⟩
          rw [SimpleGraph.mem_neighborFinset, hcg1] at hw
          exact ⟨(hcg0 _ _).2 (adj_of_outer_adj hw), w.property⟩
      rw [himg, Finset.sum_image fun a _ b _ h => hιinj h]
    · rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext z
      rw [Finset.mem_filter, Finset.mem_filter, SimpleGraph.mem_neighborFinset, hmemS, and_comm]
  have hharm : ∀ x : C0, componentLaplacian C0 Φ₀ x = 0 :=
    ((mem_harmonicGrowthSpace_iff _ _ _).1 hΦ0.1).1
  set f : C1 → ℝ := fun y => Φ₀ (ι y) with hf
  set ρ : C1 → ℝ := fun y => componentLaplacian C1 f y with hρdef
  have hρ : ∀ y : C1,
      ρ y = -∑ z ∈ S, if (componentGraph C0).Adj (ι y) z then Φ₀ z - Φ₀ (ι y) else 0 := by
    intro y
    have h := hharm (ι y)
    unfold componentLaplacian at h
    rw [hsplit y fun z => Φ₀ z - Φ₀ (ι y)] at h
    exact eq_neg_of_add_eq_zero_left h
  have hρ0 : ∀ y, y ∉ T → ρ y = 0 := by
    intro y hy
    rw [hρ, neg_eq_zero]
    refine Finset.sum_eq_zero fun z hz => if_neg fun h => hy ?_
    exact hfaceT y (hleave y z hz h).1
  -- the set on which all sums are taken
  set T0 : Finset C0 := T.image ι with hT0
  set W : Finset C0 := S ∪ T0 with hW
  have hdisj : Disjoint S T0 := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx'
    exact (hmemS _).1 hx y.property
  have hnbrW : ∀ x ∈ S, ∀ y, (componentGraph C0).Adj x y → y ∈ W := by
    intro x hx y hxy
    by_cases hy : y ∈ S
    · exact Finset.mem_union_left _ hy
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ?_)
      have hy' : y.val ∈ C1.supp := by
        by_contra h
        exact hy ((hmemS y).2 h)
      have hι : ι ⟨y.val, hy'⟩ = y := Subtype.ext rfl
      have h := hleave ⟨y.val, hy'⟩ x hx (by rw [hι]; exact hxy.symm)
      exact ⟨⟨y.val, hy'⟩, hfaceT _ h.1, hι⟩
  set A : C0 → C0 → ℝ := fun x y =>
    if (componentGraph C0).Adj x y then Φ₀ y - Φ₀ x else 0 with hA
  have hAanti : ∀ x y, A x y = -A y x := by
    intro x y
    simp only [hA]
    by_cases h : (componentGraph C0).Adj x y
    · rw [if_pos h, if_pos h.symm, neg_sub]
    · rw [if_neg h, if_neg fun h' => h h'.symm, neg_zero]
  have hAS : ∀ x ∈ S, ∑ y ∈ W, A x y = 0 := by
    intro x hx
    have h := hharm x
    unfold componentLaplacian at h
    rw [← h]
    simp only [hA]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.2, fun h => ⟨hnbrW x hx y h, h⟩⟩
  have hAT : ∀ w : C1, ∑ z ∈ S, A (ι w) z = -ρ w := by
    intro w
    simp only [hρ, neg_neg, hA]
  have hρsum : ∑ y ∈ T, ρ y = 0 := by
    have h1 : ∑ x ∈ S, ∑ y ∈ W, A x y = 0 := Finset.sum_eq_zero hAS
    have h2 : ∑ x ∈ S, ∑ y ∈ S, A x y = 0 := by
      have h : ∑ x ∈ S, ∑ y ∈ S, A x y = -∑ x ∈ S, ∑ y ∈ S, A x y := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun y _ => hAanti _ _
      linarith
    simp only [hW, Finset.sum_union hdisj, Finset.sum_add_distrib] at h1
    rw [h2, zero_add, Finset.sum_comm, hT0,
      Finset.sum_image fun a _ b _ h => hιinj h] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_congr rfl fun x _ => hAanti x (ι w), Finset.sum_neg_distrib, hAT, neg_neg]
  -- the potential and the inner plane
  obtain ⟨ψ, hψlap, ⟨B, hB⟩, hψen⟩ := hP d (outer K ω) C1 hinf ρ T hρ0 hρsum
  have hpos : 0 ≤ ∑ y ∈ T, ρ y * ψ y := by
    have h := hψen ∅
    rw [Finset.sum_empty] at h
    linarith
  set u : C1 → ℝ := fun y => f y + ψ y with hu
  have huharm : ∀ y, componentLaplacian C1 u y = 0 := by
    intro y
    have h : componentLaplacian C1 u y = componentLaplacian C1 f y + componentLaplacian C1 ψ y := by
      unfold componentLaplacian
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ => by simp only [hu]; ring
    rw [h, hψlap]
    exact add_neg_cancel _
  have huslope : componentSlopeAsymptotics C1 (Pi.single 0 1) u :=
    slope_of_bounded_diff C1 C0 ι (fun _ => rfl) _ Φ₀ u B
      (fun y => by
        have h : u y - Φ₀ (ι y) = ψ y := by simp only [hu, hf]; ring
        rw [h]
        exact hB y) hΦ0.2
  have huplane : IsCorrectedPlane C1 (Pi.single 0 1) u :=
    ⟨mem_growth_of_slope C1 _ u huharm huslope, huslope⟩
  have hshift : ∀ (g : C1 → ℝ) (c : ℝ), IsCorrectedPlane C1 (Pi.single 0 1) g →
      IsCorrectedPlane C1 (Pi.single 0 1) fun y => g y - c := by
    intro g c hg
    refine ⟨Submodule.sub_mem _ hg.1 (const_mem_harmonicGrowthSpace C1 1 c), ?_⟩
    exact slope_of_bounded_diff C1 C1 id (fun _ => rfl) _ g _ |c|
      (fun y => by
        have h : g y - c - g (id y) = -c := by simp only [id]; ring
        rw [h, abs_neg]) hg.2
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ y, Φ₁ y = u y - c := by
    obtain ⟨o, ho⟩ := hinf.nonempty
    have h := (huniq ⟨o, ho⟩).unique
      (y₁ := fun y => u y - u ⟨o, ho⟩) (y₂ := fun y => Φ₁ y - Φ₁ ⟨o, ho⟩)
      ⟨hshift u _ huplane, sub_self _⟩ ⟨hshift Φ₁ _ hΦ1, sub_self _⟩
    refine ⟨u ⟨o, ho⟩ - Φ₁ ⟨o, ho⟩, fun y => ?_⟩
    have h' := congrFun h y
    change u y - u ⟨o, ho⟩ = Φ₁ y - Φ₁ ⟨o, ho⟩ at h'
    linarith
  -- the competitor
  set v : C0 → ℝ := fun x => if h : x.val ∈ C1.supp then Φ₁ ⟨x.val, h⟩ else (m + M) / 2 with hv
  have hvS : ∀ x ∈ S, v x = (m + M) / 2 := fun x hx => dif_neg ((hmemS x).1 hx)
  have hvι : ∀ y : C1, v (ι y) = Φ₁ y := fun y => dif_pos y.property
  set w : C0 → ℝ := fun x => v x - Φ₀ x with hw
  have hwι : ∀ y : C1, w (ι y) = ψ y - c := by
    intro y
    simp only [hw, hvι, hc, hu, hf]
    ring
  set χ : C0 → C0 → ℝ := fun x y =>
    if (componentGraph C0).Adj x y ∧ (x ∈ S ∨ y ∈ S) then 1 else 0 with hχ
  have hχsymm : ∀ x y, χ x y = χ y x := by
    intro x y
    simp only [hχ]
    exact if_congr (and_congr (SimpleGraph.adj_comm _ _ _) or_comm) rfl rfl
  have hχ0 : ∀ x y, 0 ≤ χ x y := by
    intro x y
    simp only [hχ]
    split_ifs <;> norm_num
  have hχS : ∀ x ∈ S, ∀ y, χ x y * (Φ₀ y - Φ₀ x) = A x y := by
    intro x hx y
    simp only [hχ, hA]
    by_cases h : (componentGraph C0).Adj x y
    · rw [if_pos ⟨h, Or.inl hx⟩, if_pos h, one_mul]
    · rw [if_neg fun h' => h h'.1, if_neg h, zero_mul]
  have hχT : ∀ x ∈ T0, ∀ y ∈ W, χ x y * (Φ₀ y - Φ₀ x) = if y ∈ S then A x y else 0 := by
    intro x hx y _
    have hxS : x ∉ S := fun h => Finset.disjoint_left.1 hdisj h hx
    simp only [hχ, hA]
    by_cases hy : y ∈ S
    · rw [if_pos hy]
      by_cases h : (componentGraph C0).Adj x y
      · rw [if_pos ⟨h, Or.inr hy⟩, if_pos h, one_mul]
      · rw [if_neg fun h' => h h'.1, if_neg h, zero_mul]
    · rw [if_neg hy, if_neg fun h' => h'.2.elim hxS hy, zero_mul]
  set X : ℝ := ∑ x ∈ W, ∑ y ∈ W, χ x y * ((Φ₀ y - Φ₀ x) * (w y - w x)) with hX
  have hXval : X = 2 * ∑ y ∈ T, ρ y * ψ y := by
    have h1 : X = -2 * ∑ x ∈ W, w x * ∑ y ∈ W, χ x y * (Φ₀ y - Φ₀ x) := by
      have ha : ∑ x ∈ W, ∑ y ∈ W, χ x y * (Φ₀ y - Φ₀ x) * w y
          = -∑ x ∈ W, ∑ y ∈ W, χ x y * (Φ₀ y - Φ₀ x) * w x := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hχsymm y x]
        ring
      have hb : X = ∑ x ∈ W, ∑ y ∈ W, χ x y * (Φ₀ y - Φ₀ x) * w y
          - ∑ x ∈ W, ∑ y ∈ W, χ x y * (Φ₀ y - Φ₀ x) * w x := by
        rw [hX, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
      have hc' : ∑ x ∈ W, w x * ∑ y ∈ W, χ x y * (Φ₀ y - Φ₀ x)
          = ∑ x ∈ W, ∑ y ∈ W, χ x y * (Φ₀ y - Φ₀ x) * w x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [hb, ha, hc']
      ring
    have h2 : ∑ x ∈ S, w x * ∑ y ∈ W, χ x y * (Φ₀ y - Φ₀ x) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.sum_congr rfl fun y _ => hχS x hx y, hAS x hx, mul_zero]
    have h3 : ∑ x ∈ T0, w x * ∑ y ∈ W, χ x y * (Φ₀ y - Φ₀ x)
        = ∑ y ∈ T, (ψ y - c) * -ρ y := by
      rw [Finset.sum_congr rfl (g := fun x => w x * ∑ z ∈ S, A x z) fun x hx => by
        rw [Finset.sum_congr rfl (hχT x hx), Finset.sum_ite_mem,
          Finset.inter_eq_right.2 fun a ha => Finset.mem_union_left _ ha]]
      rw [hT0, Finset.sum_image fun a _ b _ h => hιinj h]
      exact Finset.sum_congr rfl fun y _ => by rw [hwι, hAT]
    have h4 : ∑ y ∈ T, (ψ y - c) * -ρ y = -∑ y ∈ T, ρ y * ψ y := by
      have h : ∀ y, (ψ y - c) * -ρ y = c * ρ y - ρ y * ψ y := fun y => by ring
      rw [Finset.sum_congr rfl fun y _ => h y, Finset.sum_sub_distrib, ← Finset.mul_sum, hρsum,
        mul_zero, zero_sub]
    have h5 : ∀ F : C0 → ℝ, ∑ x ∈ W, F x = ∑ x ∈ S, F x + ∑ x ∈ T0, F x :=
      fun F => Finset.sum_union hdisj
    rw [h1, h5, h2, h3, h4]
    ring
  set E0 : ℝ := ∑ x ∈ W, ∑ y ∈ W, χ x y * (Φ₀ y - Φ₀ x) ^ 2 with hE0
  set Ev : ℝ := ∑ x ∈ W, ∑ y ∈ W, χ x y * (v y - v x) ^ 2 with hEv
  have hle : E0 ≤ Ev := by
    have h : E0 + 2 * X ≤ Ev := by
      rw [hE0, hEv, hX, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      have hd : v y - v x = (Φ₀ y - Φ₀ x) + (w y - w x) := by
        simp only [hw]
        ring
      rw [hd]
      nlinarith [mul_nonneg (hχ0 x y) (sq_nonneg (w y - w x))]
    linarith
  -- the competitor has energy only on the edges into the face
  set β : C0 → C0 → ℝ := fun x y =>
    if (componentGraph C0).Adj x y ∧ x ∈ S ∧ y ∉ S then 1 else 0 with hβ
  have hβ0 : ∀ x y, 0 ≤ β x y := by
    intro x y
    simp only [hβ]
    split_ifs <;> norm_num
  have hbdry : ∀ x y : C0, (componentGraph C0).Adj x y → x ∈ S → y ∉ S →
      (v y - v x) ^ 2 ≤ (M - m) ^ 2 / 4 := by
    intro x y hxy hx hy
    have hy' : y.val ∈ C1.supp := by
      by_contra h
      exact hy ((hmemS y).2 h)
    have hι : ι ⟨y.val, hy'⟩ = y := Subtype.ext rfl
    have h := hleave ⟨y.val, hy'⟩ x hx (by rw [hι]; exact hxy.symm)
    have hb := hface ⟨y.val, hy'⟩ h.1
    have hvy : v y = Φ₁ ⟨y.val, hy'⟩ := dif_pos hy'
    rw [hvS x hx, hvy]
    nlinarith [mul_nonneg (sub_nonneg.2 hb.1) (sub_nonneg.2 hb.2)]
  have hpoint : ∀ x y : C0,
      χ x y * (v y - v x) ^ 2 ≤ (M - m) ^ 2 / 4 * (β x y + β y x) := by
    intro x y
    have hrhs : 0 ≤ (M - m) ^ 2 / 4 * (β x y + β y x) :=
      mul_nonneg (by positivity) (add_nonneg (hβ0 _ _) (hβ0 _ _))
    by_cases h : (componentGraph C0).Adj x y ∧ (x ∈ S ∨ y ∈ S)
    swap
    · simp only [hχ, if_neg h, zero_mul]
      exact hrhs
    have hχ1 : χ x y = 1 := by simp only [hχ, if_pos h]
    rw [hχ1, one_mul]
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ S
      · rw [hvS x hx, hvS y hy, sub_self, zero_pow two_ne_zero]
        exact hrhs
      · have h1 : β x y = 1 := by simp only [hβ]; exact if_pos ⟨h.1, hx, hy⟩
        have h2 : β y x = 0 := by simp only [hβ]; exact if_neg fun h => hy h.2.1
        rw [h1, h2, add_zero, mul_one]
        exact hbdry x y h.1 hx hy
    · have hy : y ∈ S := h.2.resolve_left hx
      have h1 : β x y = 0 := by simp only [hβ]; exact if_neg fun h => hx h.2.1
      have h2 : β y x = 1 := by simp only [hβ]; exact if_pos ⟨h.1.symm, hy, hx⟩
      rw [h1, h2, zero_add, mul_one]
      have h3 := hbdry y x h.1.symm hy hx
      nlinarith
  have hcount : ∑ x ∈ W, ∑ y ∈ W, β x y ≤ ((faceSet d K).card : ℝ) := by
    set P : Finset (C0 × C0) := (W ×ˢ W).filter
      (fun e => (componentGraph C0).Adj e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∉ S) with hPdef
    have h1 : ∑ x ∈ W, ∑ y ∈ W, β x y = (P.card : ℝ) := by
      rw [hPdef, Finset.card_filter, Nat.cast_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [hβ, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have hkey : ∀ e ∈ P, ∃ h : e.2.val ∈ C1.supp,
        FaceVertex K e.2.val ∧ e.1.val ∈ innerCube (0 : Vertex d) K := by
      intro e he
      obtain ⟨-, hadj, hx, hy⟩ := Finset.mem_filter.1 he
      have hy' : e.2.val ∈ C1.supp := by
        by_contra h
        exact hy ((hmemS _).2 h)
      have hι : ι ⟨e.2.val, hy'⟩ = e.2 := Subtype.ext rfl
      exact ⟨hy', hleave ⟨e.2.val, hy'⟩ e.1 hx (by rw [hι]; exact hadj.symm)⟩
    have h2 : P.card ≤ (faceSet d K).card := by
      refine Finset.card_le_card_of_injOn (fun e => e.2.val) (fun e he => ?_)
        (fun a ha b hb hab => ?_)
      · obtain ⟨_, h, -⟩ := hkey e he
        exact mem_faceSet h
      · obtain ⟨_, haf, hai⟩ := hkey a ha
        obtain ⟨_, -, hbi⟩ := hkey b hb
        have ha' := ((hcg0 _ _).1 (Finset.mem_filter.1 ha).2.1).symm.choose
        have hb' := ((hcg0 _ _).1 (Finset.mem_filter.1 hb).2.1).symm.choose
        have hab' : a.2.val = b.2.val := hab
        rw [← hab'] at hb'
        exact Prod.ext (Subtype.ext (inner_nbr_unique haf hai hbi ha' hb')) (Subtype.ext hab')
    rw [h1]
    exact_mod_cast h2
  have hEvle : Ev ≤ (M - m) ^ 2 / 4 * (2 * ((faceSet d K).card : ℝ)) := by
    have h1 : Ev ≤ (M - m) ^ 2 / 4 * ∑ x ∈ W, ∑ y ∈ W, (β x y + β y x) := by
      rw [hEv, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => hpoint x y
    have h2 : ∑ x ∈ W, ∑ y ∈ W, (β x y + β y x) = 2 * ∑ x ∈ W, ∑ y ∈ W, β x y := by
      simp only [Finset.sum_add_distrib]
      rw [two_mul]
      congr 1
      exact Finset.sum_comm
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  -- the energy in the cube
  have hcube : cubeEnergy C0 (K - 1) Φ₀ ≤ E0 := by
    set Q : Finset (C0 × C0) := (W ×ˢ W).filter (fun e =>
      (openGraph ω).Adj e.1.val e.2.val ∧ e.1.val ∈ cube (0 : Vertex d) (K - 1) ∧
        e.2.val ∈ cube (0 : Vertex d) (K - 1)) with hQ
    have hinS : ∀ x : C0, x.val ∈ cube (0 : Vertex d) (K - 1) → x ∈ S := by
      intro x hx
      refine (hmemS x).2 (not_mem_of_inner C1 hinf fun i => ?_)
      have h : |x.val i - 0| ≤ ((K - 1 : ℕ) : ℤ) := hx i
      change |x.val i - 0| < (K : ℤ)
      omega
    have hset : {e : C0 × C0 | (openGraph ω).Adj e.1.val e.2.val ∧
        e.1.val ∈ cube (0 : Vertex d) (K - 1) ∧ e.2.val ∈ cube (0 : Vertex d) (K - 1)}
          = (Q : Set (C0 × C0)) := by
      ext e
      rw [hQ, Finset.coe_filter]
      constructor
      · intro h
        exact ⟨Finset.mem_product.2 ⟨Finset.mem_union_left _ (hinS _ h.2.1),
          Finset.mem_union_left _ (hinS _ h.2.2)⟩, h⟩
      · exact fun h => h.2
    unfold cubeEnergy
    rw [hset, finsum_mem_coe_finset, hQ, Finset.sum_filter, Finset.sum_product, hE0]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    split_ifs with h
    · have h1 : χ x y = 1 := by
        simp only [hχ]
        exact if_pos ⟨(hcg0 _ _).2 h.1, Or.inl (hinS x h.2.1)⟩
      rw [h1, one_mul]
    · exact mul_nonneg (hχ0 _ _) (sq_nonneg _)
  -- conclusion
  have hcard : ((faceSet d K).card : ℝ) ≤ (d : ℝ) * (2 * (2 * (K : ℝ) - 1) ^ (d - 1)) := by
    have h : ((2 * K - 1 : ℕ) : ℝ) = 2 * (K : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [← h]
    exact_mod_cast card_faceSet_le (d := d) hK
  have hpow : (0 : ℝ) ≤ (2 * (K : ℝ) - 1) ^ (d - 1) := by
    have h : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    exact pow_nonneg (by linarith) _
  have hD : (0 : ℝ) ≤ (d : ℝ) * (2 * (K : ℝ) - 1) ^ (d - 1) * (M - m) ^ 2 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hpow) (sq_nonneg _)
  calc cubeEnergy C0 (K - 1) Φ₀ ≤ Ev := hcube.trans hle
    _ ≤ (M - m) ^ 2 / 4 * (2 * ((d : ℝ) * (2 * (2 * (K : ℝ) - 1) ^ (d - 1)))) :=
        hEvle.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ = (d : ℝ) * (2 * (K : ℝ) - 1) ^ (d - 1) * (M - m) ^ 2 := by ring
    _ ≤ 4 * (d : ℝ) * (2 * (K : ℝ) - 1) ^ (d - 1) * (M - m) ^ 2 := by linarith

theorem lemma41_holds : Lemma41 := by
  intro hCC hP d _ _ ω K hK _ hgood1 h₀ h₁ Φ₀ Φ₁ hΦ0 hΦ1 m M hface
  obtain ⟨_, huniq, -⟩ := hgood1
  exact energy_le_face hP hK _ _ (hCC d ω K h₀ h₁).1 (hCC d ω K h₀ h₁).2
    (uniqueInfiniteComponent_infinite h₁) (fun o => huniq (Pi.single 0 1) o) Φ₀ Φ₁ hΦ0 hΦ1 m M
    hface

end IntegerRigidity.CutD
