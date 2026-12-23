/-
The blocked event is measurable for the completed law (piece M14), for `p_c < p < 1`. On a measurable set of full measure the event is an
explicit measurable set: steepness is read off measurably chosen corrected planes, and a function
of `A_m` which separates the two ends of the bond exists if and only if one of countably many
sections of a closed set is not empty.
-/
import RapidDecay.PiecesMoments
import RapidDecay.LibraryInputs
import RapidDecay.FeasibleClosed
import RapidDecay.GrowthSpaceBound
import RapidDecay.FlipBlocked
import LatticeProb.Prob.Percolation.MeasurableRootedPlane

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology Classical

namespace RigidityDecay

open LatticeProb LatticeProb.Percolation Rigidity.Proofs.Regularity

namespace BlockedMeasurableProof

variable {d : ℕ} {ω : Configuration d}

theorem adj_add_iff (y : Vertex d) (j : Fin d) :
    (openGraph ω).Adj y (y + Pi.single j 1) ↔ ω (dirBond y j) = true := by
  have h : (nearestNeighborGraph d).Adj y (y + Pi.single j 1) := ⟨j, Or.inl rfl⟩
  exact ⟨fun ⟨_, ho⟩ => ho, fun ho => ⟨h, ho⟩⟩

theorem adj_sub_iff (y : Vertex d) (j : Fin d) :
    (openGraph ω).Adj y (y - Pi.single j 1) ↔ ω (dirBond (y - Pi.single j 1) j) = true := by
  have h := adj_add_iff (ω := ω) (y - Pi.single j 1) j
  rw [sub_add_cancel] at h
  rw [SimpleGraph.adj_comm]
  exact h

theorem adj_iff_dir (y z : Vertex d) (h : (openGraph ω).Adj y z) :
    ∃ j : Fin d, z = y + Pi.single j 1 ∨ z = y - Pi.single j 1 := by
  obtain ⟨⟨j, hj | hj⟩, -⟩ := h
  · exact ⟨j, Or.inl hj⟩
  · refine ⟨j, Or.inr ?_⟩
    rw [hj]
    exact (add_sub_cancel_right z _).symm

theorem add_ne_sub (y : Vertex d) (j k : Fin d) : y + Pi.single j 1 ≠ y - Pi.single k 1 := by
  intro h
  have h1 := congrFun h j
  rw [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same] at h1
  by_cases hjk : j = k
  · subst hjk
    rw [Pi.single_eq_same] at h1
    omega
  · rw [Pi.single_eq_of_ne hjk] at h1
    omega

/-- The Laplacian of the cluster as a sum over the directions of the lattice. -/
theorem componentLaplacian_eq_dirSum (C : OpenComponent ω) (u : C → ℝ) (q : Vertex d → ℝ)
    (hq : ∀ z : C, q z.val = u z) (x : C) :
    componentLaplacian C u x = ∑ j : Fin d,
      ((if ω (dirBond x.val j) = true then q (x.val + Pi.single j 1) - q x.val else 0) +
        (if ω (dirBond (x.val - Pi.single j 1) j) = true
          then q (x.val - Pi.single j 1) - q x.val else 0)) := by
  set P : Finset (Vertex d) := (Finset.univ.filter fun j => ω (dirBond x.val j) = true).image
    fun j => x.val + Pi.single j 1 with hP
  set N : Finset (Vertex d) :=
    (Finset.univ.filter fun j => ω (dirBond (x.val - Pi.single j 1) j) = true).image
      fun j => x.val - Pi.single j 1 with hN
  have hmap : ((componentGraph C).neighborFinset x).map
      (Function.Embedding.subtype fun v => v ∈ C) = P ∪ N := by
    ext z
    rw [Finset.mem_map, Finset.mem_union]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hadj : (openGraph ω).Adj x.val w.val := hw
      obtain ⟨j, hj | hj⟩ := adj_iff_dir _ _ hadj
      · refine Or.inl (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          hj.symm⟩)
        rw [hj] at hadj
        exact (adj_add_iff _ _).mp hadj
      · refine Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          hj.symm⟩)
        rw [hj] at hadj
        exact (adj_sub_iff _ _).mp hadj
    · intro hz
      have hadj : (openGraph ω).Adj x.val z := by
        rcases hz with hz | hz
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
          exact (adj_add_iff _ _).mpr (Finset.mem_filter.mp hj).2
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
          exact (adj_sub_iff _ _).mpr (Finset.mem_filter.mp hj).2
      have hz' : z ∈ C := (C.mem_supp_congr_adj hadj).mp x.property
      refine ⟨⟨z, hz'⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hadj
  have hsum : componentLaplacian C u x = ∑ z ∈ P ∪ N, (q z - q x.val) := by
    rw [← hmap, Finset.sum_map]
    unfold componentLaplacian
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← hq w, ← hq x]
    rfl
  have hdisj : Disjoint P N := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hz'
    exact add_ne_sub _ _ _ hk.symm
  have hinj1 : ∀ j k : Fin d, x.val + Pi.single j 1 = x.val + Pi.single k 1 → j = k := by
    intro j k h
    by_contra hjk
    have h1 := congrFun (add_left_cancel h) j
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hjk] at h1
    exact one_ne_zero h1
  have hinj2 : ∀ j k : Fin d, x.val - Pi.single j 1 = x.val - Pi.single k 1 → j = k := by
    intro j k h
    by_contra hjk
    have h1 := congrFun (sub_right_injective h) j
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hjk] at h1
    exact one_ne_zero h1
  rw [hsum, Finset.sum_union hdisj, hP, hN,
    Finset.sum_image fun j _ k _ h => hinj1 j k h,
    Finset.sum_image fun j _ k _ h => hinj2 j k h,
    Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]

/-- A sum of squares over a ball of the cluster is the sum over the ball of the lattice for the
extension by zero. -/
theorem sum_ball_eq (C : OpenComponent ω) (u : C → ℝ) (q : Vertex d → ℝ)
    (hq : ∀ z : C, q z.val = u z) (h0 : ∀ y, y ∉ C → q y = 0) (r : ℝ) :
    ∑ x ∈ componentEuclideanBall C 0 r, u x ^ 2
      = ∑ y ∈ (finite_latticeEuclideanBall (0 : Vertex d) r).toFinset, q y ^ 2 := by
  have hmap : (componentEuclideanBall C 0 r).map (Function.Embedding.subtype fun v => v ∈ C)
      = (finite_latticeEuclideanBall (0 : Vertex d) r).toFinset.filter fun y => y ∈ C := by
    ext y
    rw [Finset.mem_map, Finset.mem_filter, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(mem_componentEuclideanBall C 0 r w).mp hw, w.property⟩
    · rintro ⟨hy, hyC⟩
      exact ⟨⟨y, hyC⟩, (mem_componentEuclideanBall C 0 r _).mpr hy, rfl⟩
  calc ∑ x ∈ componentEuclideanBall C 0 r, u x ^ 2
      = ∑ x ∈ componentEuclideanBall C 0 r, q x.val ^ 2 :=
        Finset.sum_congr rfl fun x _ => by rw [hq x]
    _ = ∑ y ∈ (componentEuclideanBall C 0 r).map
          (Function.Embedding.subtype fun v => v ∈ C), q y ^ 2 := by
        rw [Finset.sum_map]
        rfl
    _ = _ := by
        rw [hmap]
        refine Finset.sum_filter_of_ne fun y _ hy => ?_
        by_contra hyC
        rw [h0 y hyC] at hy
        exact hy (zero_pow two_ne_zero)

/-- A function of `A_m` vanishing on `D` with increment one along the bond exists if and only if
one of the sections of `feasibleSet` is not empty. -/
theorem exists_feasible_iff (C : OpenComponent ω) (m : ℕ) (D : Finset (Vertex d))
    (a : Vertex d × Fin d) (s : Vertex d → Bool) (hs : ∀ y, s y = true ↔ y ∈ C)
    (hA : ∀ u : C → ℝ, u ∈ harmonicGrowthSpace C m ↔
      (∀ x, componentLaplacian C u x = 0) ∧ ∃ M : ℝ, ∀ n : ℕ,
        ∑ x ∈ componentEuclideanBall C 0 (n + 1), u x ^ 2 ≤
          M * ((n : ℝ) + 1) ^ (2 * m + d))
    (e1 e2 : C) (h1 : e1.val = a.1) (h2 : e2.val = a.1 + Pi.single a.2 1) :
    (∃ n : ℕ, (ω, s) ∈ feasibleSet m (n : ℝ) D a) ↔
      ∃ u ∈ harmonicGrowthSpace C m, (∀ z : C, z.val ∈ D → u z = 0) ∧ u e1 - u e2 = 1 := by
  have hsf : ∀ y, s y = false ↔ y ∉ C := fun y => by
    rw [← hs y, Bool.not_eq_true]
  constructor
  · rintro ⟨n, q, hout, hD, hlap, hbd, hinc⟩
    set u : C → ℝ := fun z => q z.val with hu
    have h0 : ∀ y, y ∉ C → q y = 0 := fun y hy => hout y ((hsf y).mpr hy)
    refine ⟨u, (hA u).mpr ⟨fun x => ?_, (n : ℝ), fun k => ?_⟩, fun z hz => hD _ hz, ?_⟩
    · rw [componentLaplacian_eq_dirSum C u q (fun _ => rfl) x]
      exact hlap x.val ((hs _).mpr x.property)
    · rw [sum_ball_eq C u q (fun _ => rfl) h0]
      exact hbd k
    · simp only [hu, h1, h2]
      exact hinc
  · rintro ⟨u, hu, hD, hinc⟩
    obtain ⟨hlap, M, hM⟩ := (hA u).mp hu
    set q : Vertex d → ℝ := fun y => if hy : y ∈ C then u ⟨y, hy⟩ else 0 with hq
    have hqC : ∀ z : C, q z.val = u z := fun z => dif_pos z.property
    have h0 : ∀ y, y ∉ C → q y = 0 := fun y hy => dif_neg hy
    refine ⟨⌈M⌉₊, q, fun y hy => h0 y ((hsf y).mp hy), fun y hy => ?_, fun y hy => ?_,
      fun n => ?_, ?_⟩
    · by_cases hyC : y ∈ C
      · exact (hqC ⟨y, hyC⟩).trans (hD _ hy)
      · exact h0 y hyC
    · have h := componentLaplacian_eq_dirSum C u q hqC ⟨y, (hs y).mp hy⟩
      rw [hlap] at h
      exact h.symm
    · rw [← sum_ball_eq C u q hqC h0]
      exact (hM n).trans
        (mul_le_mul_of_nonneg_right (Nat.le_ceil M) (pow_nonneg (by positivity) _))
    · rw [← h2, ← h1, hqC, hqC]
      exact hinc

/-- `Blocked` says that no function of `A_m` which vanishes on `D` has increment one. -/
theorem blocked_iff (C : OpenComponent ω) (m : ℕ) (D : Finset (Vertex d)) (e : C × C) :
    Blocked C m D e ↔
      ¬ ∃ u ∈ harmonicGrowthSpace C m, (∀ z : C, z.val ∈ D → u z = 0) ∧ u e.1 - u e.2 = 1 := by
  constructor
  · rintro h ⟨u, hu, hD, hinc⟩
    rw [h u hu hD, sub_self] at hinc
    exact zero_ne_one hinc
  · intro h u hu hD
    by_contra hne
    have hne' : u e.1 - u e.2 ≠ 0 := sub_ne_zero.mpr hne
    refine h ⟨(u e.1 - u e.2)⁻¹ • u, Submodule.smul_mem _ _ hu, fun z hz => ?_, ?_⟩
    · rw [Pi.smul_apply, hD z hz, smul_zero]
    · rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub,
        inv_mul_cancel₀ hne']

/-- Steepness for all harmonic coordinates can be read off any one choice of them. -/
theorem forall_steep_iff (C : OpenComponent ω) (hC : PlanesAt C) (t : ℝ) (e : C × C)
    (U : Fin d → C → ℝ) (hU : ∀ i, IsCorrectedPlane C (Pi.single i 1) (U i)) :
    (∀ Φ, IsHarmonicCoordinates C Φ → Steep Φ t e) ↔ ∃ i, t ≤ |U i e.1 - U i e.2| := by
  constructor
  · intro h
    exact h U hU
  · rintro ⟨i, hi⟩ Φ hΦ
    obtain ⟨c, hc⟩ := FlipBlockedProof.plane_unique C hC e.1 _ (Φ i) (U i) (hΦ i) (hU i)
    refine ⟨i, ?_⟩
    rw [hc, hc, add_sub_add_right_eq_sub]
    exact hi

end BlockedMeasurableProof

open BlockedMeasurableProof

/-- M14: the blocked event is measurable for the completed law, for `p_c < p < 1`. -/
theorem BlockedMeasurable_holds (d : ℕ) [NeZero d] (hd : 3 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) : BlockedMeasurable d p := by
  intro m t D a
  set μ := latticeBondLaw d p with hμ
  set x : Vertex d := a.1 with hx
  set y : Vertex d := a.1 + Pi.single a.2 1 with hy
  have hae : ∀ᵐ ω ∂μ, HasUniqueInfiniteOpenComponent ω ∧
      ∀ h : HasUniqueInfiniteOpenComponent ω, PlanesAt (uniqueInfiniteComponent h) ∧
        ∀ u : uniqueInfiniteComponent h → ℝ,
          u ∈ harmonicGrowthSpace (uniqueInfiniteComponent h) m ↔
            (∀ z, componentLaplacian (uniqueInfiniteComponent h) u z = 0) ∧
              ∃ M : ℝ, ∀ n : ℕ,
                ∑ z ∈ componentEuclideanBall (uniqueInfiniteComponent h) 0 (n + 1), u z ^ 2 ≤
                  M * ((n : ℝ) + 1) ^ (2 * m + d) := by
    filter_upwards [uniqueCluster_holds d p hpc, planeInput_holds d hd p hpc hp1,
      GrowthSpaceBound_holds d hd p hpc hp1] with ω h1 h2 h3
    exact ⟨h1, fun h => ⟨h2 h, h3 h m⟩⟩
  obtain ⟨G, hG, hGae, hGgood⟩ : ∃ G : Set (Configuration d), MeasurableSet G ∧
      (∀ᵐ ω ∂μ, ω ∈ G) ∧ ∀ ω ∈ G, HasUniqueInfiniteOpenComponent ω ∧
      ∀ h : HasUniqueInfiniteOpenComponent ω, PlanesAt (uniqueInfiniteComponent h) ∧
        ∀ u : uniqueInfiniteComponent h → ℝ,
          u ∈ harmonicGrowthSpace (uniqueInfiniteComponent h) m ↔
            (∀ z, componentLaplacian (uniqueInfiniteComponent h) u z = 0) ∧
              ∃ M : ℝ, ∀ n : ℕ,
                ∑ z ∈ componentEuclideanBall (uniqueInfiniteComponent h) 0 (n + 1), u z ^ 2 ≤
                  M * ((n : ℝ) + 1) ^ (2 * m + d) := by
    obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
    refine ⟨Nᶜ, hN.compl, measure_eq_zero_iff_ae_notMem.mp hN0, fun ω hω => ?_⟩
    by_contra hc
    exact hω (hsub hc)
  have hvalid : G ⊆ correctorValidEvent d := fun ω hω =>
    ⟨(hGgood ω hω).1, fun h => ((hGgood ω hω).2 h).1⟩
  obtain ⟨F, hF, hFspec⟩ := exists_measurable_rooted_plane_on_valid_set G hG hvalid x
  have hB : MeasurableSet (G ∩ infiniteComponentEvent x) :=
    hG.inter (measurableSet_infiniteComponentEvent x)
  set T : Set (Configuration d) := ⋃ i : Fin d, Subtype.val ''
    {z : ↥(G ∩ infiniteComponentEvent x) |
      t ≤ |F (z, Pi.single i 1) x - F (z, Pi.single i 1) y|} with hT
  have hTm : MeasurableSet T := by
    refine MeasurableSet.iUnion fun i =>
      (MeasurableEmbedding.subtype_coe hB).measurableSet_image.mpr ?_
    have hFi : Measurable fun z : ↥(G ∩ infiniteComponentEvent x) => F (z, Pi.single i 1) :=
      hF.comp (measurable_id.prodMk measurable_const)
    exact measurableSet_le measurable_const
      (((measurable_pi_apply x).comp hFi).sub ((measurable_pi_apply y).comp hFi)).norm
  set S : Configuration d → Vertex d → Bool :=
    fun ω v => decide (ω ∈ infiniteComponentEvent v) with hS
  have hSm : Measurable S := by
    refine measurable_pi_lambda _ fun v => measurable_to_countable' fun b => ?_
    cases b
    · have h : (fun ω => S ω v) ⁻¹' {false} = (infiniteComponentEvent v)ᶜ := by
        ext ω
        simp [hS]
      rw [h]
      exact (measurableSet_infiniteComponentEvent v).compl
    · have h : (fun ω => S ω v) ⁻¹' {true} = infiniteComponentEvent v := by
        ext ω
        simp [hS]
      rw [h]
      exact measurableSet_infiniteComponentEvent v
  set Q : Set (Configuration d) :=
    ⋃ n : ℕ, (fun ω => (ω, S ω)) ⁻¹' feasibleSet m (n : ℝ) D a with hQ
  have hQm : MeasurableSet Q := MeasurableSet.iUnion fun n =>
    (FeasibleClosed_holds d hd m n D a).measurableSet.preimage (measurable_id.prodMk hSm)
  set E : Set (Configuration d) := {ω | ω (dirBond a.1 a.2) = false} ∩
    (G ∩ infiniteComponentEvent x ∩ infiniteComponentEvent y) ∩ T ∩ Qᶜ with hE
  have hEm : MeasurableSet E := by
    refine ((MeasurableSet.inter ?_ (hB.inter (measurableSet_infiniteComponentEvent y))).inter
      hTm).inter hQm.compl
    exact measurableSet_eq_fun (measurable_pi_apply (dirBond a.1 a.2)) measurable_const
  have key : ∀ ω ∈ G, (ω ∈ E ↔ ω ∈ blockedEvent m t D a) := by
    intro ω hω
    obtain ⟨h, hgood⟩ := hGgood ω hω
    obtain ⟨hplanes, hA⟩ := hgood h
    set C := uniqueInfiniteComponent h with hCdef
    have hmem : ∀ v, v ∈ C ↔ ω ∈ infiniteComponentEvent v := fun v =>
      mem_uniqueInfiniteComponent_iff h v
    have main : ∀ (hxC : x ∈ C) (hyC : y ∈ C),
        (ω ∈ T ∧ ω ∉ Q) ↔
          (∀ Φ, IsHarmonicCoordinates C Φ → Steep Φ t (⟨x, hxC⟩, ⟨y, hyC⟩)) ∧
            Blocked C m D (⟨x, hxC⟩, ⟨y, hyC⟩) := by
      intro hxC hyC
      set z : ↥(G ∩ infiniteComponentEvent x) := ⟨ω, hω, (hmem x).mp hxC⟩ with hz
      have hcomp : (openGraph ω).connectedComponentMk x = C :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hxC
      have hU : ∀ i : Fin d,
          IsCorrectedPlane C (Pi.single i 1) (fun v => F (z, Pi.single i 1) v.val) := by
        intro i
        have h1 := ((hFspec (z, Pi.single i 1) _).mpr rfl).2.1
        have h2 : ∀ C' : OpenComponent ω, (openGraph ω).connectedComponentMk x = C' →
            IsCorrectedPlane ((openGraph ω).connectedComponentMk x) (Pi.single i 1)
              (fun v => F (z, Pi.single i 1) v.val) →
            IsCorrectedPlane C' (Pi.single i 1) (fun v => F (z, Pi.single i 1) v.val) := by
          rintro C' rfl h
          exact h
        exact h2 C hcomp h1
      have hTiff : ω ∈ T ↔
          ∃ i : Fin d, t ≤ |F (z, Pi.single i 1) x - F (z, Pi.single i 1) y| := by
        rw [hT, Set.mem_iUnion]
        refine exists_congr fun i => ⟨?_, fun hi => ⟨z, hi, rfl⟩⟩
        rintro ⟨w, hw, hwω⟩
        have hwz : w = z := Subtype.ext hwω
        rw [hwz] at hw
        exact hw
      have hQiff : ω ∈ Q ↔ ∃ u ∈ harmonicGrowthSpace C m,
          (∀ v : C, v.val ∈ D → u v = 0) ∧ u ⟨x, hxC⟩ - u ⟨y, hyC⟩ = 1 := by
        rw [hQ, Set.mem_iUnion]
        refine exists_feasible_iff C m D a (S ω) (fun v => ?_) hA _ _ rfl rfl
        rw [hmem v]
        simp [hS]
      rw [forall_steep_iff C hplanes t _ (fun i v => F (z, Pi.single i 1) v.val) hU,
        blocked_iff, ← hQiff, hTiff]
    constructor
    · rintro ⟨⟨⟨hb, ⟨-, hxI⟩, hyI⟩, hTω⟩, hQω⟩
      have hxC : x ∈ C := (hmem x).mpr hxI
      have hyC : y ∈ C := (hmem y).mpr hyI
      obtain ⟨hst, hbl⟩ := (main hxC hyC).mp ⟨hTω, hQω⟩
      exact ⟨hb, h, (⟨x, hxC⟩, ⟨y, hyC⟩), rfl, rfl, hst, hbl⟩
    · rintro ⟨hb, h', ⟨e1, e2⟩, h1, h2, hst, hbl⟩
      change e1.val = x at h1
      change e2.val = y at h2
      have hxC : x ∈ C := h1 ▸ e1.property
      have hyC : y ∈ C := h2 ▸ e2.property
      have he1 : e1 = ⟨x, hxC⟩ := Subtype.ext h1
      have he2 : e2 = ⟨y, hyC⟩ := Subtype.ext h2
      rw [he1, he2] at hst hbl
      obtain ⟨hTω, hQω⟩ := (main hxC hyC).mpr ⟨hst, hbl⟩
      exact ⟨⟨⟨hb, ⟨hω, (hmem x).mp hxC⟩, (hmem y).mp hyC⟩, hTω⟩, hQω⟩
  refine hEm.nullMeasurableSet.congr ?_
  filter_upwards [hGae] with ω hω
  exact propext (key ω hω)

end RigidityDecay

#print axioms RigidityDecay.BlockedMeasurable_holds
