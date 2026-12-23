import RapidDecay.Pieces
import RapidDecay.RectangleErgodic
import PercolationClusterHomogenization.Proofs.Percolation.SupercriticalUniqueness
import LatticeProb.Prob.Percolation.LatticeBondFiniteFlip
import LatticeProb.Prob.Percolation.LatticeBondErgodicity
import LatticeProb.Prob.Percolation.LatticeBondTranslationLaw
import LatticeProb.Prob.Percolation.OpenGraphTranslation
import LatticeProb.Prob.Percolation.FiniteBondDeletion

/-!
# Positive lower density of the edges at leaves

The origin has degree one in an infinite cluster with positive probability: in a configuration in
which the origin is in an infinite cluster, one neighbour of the origin is joined to infinity away
from the origin, and closing all the other bonds at the origin changes finitely many bonds. The
ergodic theorem on boxes then counts the translates.
-/

namespace RigidityDecay

open MeasureTheory Filter
open scoped Topology Classical ENNReal
open LatticeProb LatticeProb.Percolation

variable {d : ℕ}

/-- The vertex `z` lies in an infinite open cluster and has exactly one open neighbour. -/
def IsLeafAt (ω : Configuration d) (z : Vertex d) : Prop :=
  ((openGraph ω).connectedComponentMk z).supp.Infinite ∧ ∃! w, (openGraph ω).Adj z w

theorem measurableSet_openAdj (x y : Vertex d) :
    MeasurableSet {ω : Configuration d | (openGraph ω).Adj x y} := by
  by_cases h : (nearestNeighborGraph d).Adj x y
  · have : {ω : Configuration d | (openGraph ω).Adj x y} =
        (fun ω : Configuration d => ω (bondOfAdjacent h)) ⁻¹' {true} := by
      ext ω
      exact ⟨fun ⟨_, ho⟩ => ho, fun ho => ⟨h, ho⟩⟩
    rw [this]
    exact measurable_pi_apply (bondOfAdjacent h) (measurableSet_singleton true)
  · have : {ω : Configuration d | (openGraph ω).Adj x y} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨h', _⟩ => h h'
    rw [this]
    exact MeasurableSet.empty

theorem measurableSet_isLeafAt (z : Vertex d) :
    MeasurableSet {ω : Configuration d | IsLeafAt ω z} := by
  have h2 : MeasurableSet {ω : Configuration d | ∃! w, (openGraph ω).Adj z w} := by
    have : {ω : Configuration d | ∃! w, (openGraph ω).Adj z w} =
        ⋃ w, ({ω | (openGraph ω).Adj z w} ∩
          ⋂ y, ⋂ (_ : y ≠ w), {ω | (openGraph ω).Adj z y}ᶜ) := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff]
      constructor
      · rintro ⟨w, hw, hu⟩
        exact ⟨w, hw, fun y hy h => hy (hu y h)⟩
      · rintro ⟨w, hw, hu⟩
        exact ⟨w, hw, fun y h => by_contra fun hy => hu y hy h⟩
    rw [this]
    exact MeasurableSet.iUnion fun w => (measurableSet_openAdj z w).inter
      (MeasurableSet.iInter fun y => MeasurableSet.iInter fun _ => (measurableSet_openAdj z y).compl)
  exact (measurableSet_infiniteComponentEvent z).inter h2

/-- Closing all open bonds at the origin but one changes finitely many bonds and leaves the origin
a leaf of an infinite cluster. -/
theorem exists_flip_isLeafAt (ω : Configuration d)
    (hinf : ((openGraph ω).connectedComponentMk (0 : Vertex d)).supp.Infinite) :
    ∃ F : Finset (Bond d), IsLeafAt (finiteBondFlip F ω) 0 := by
  set G0 := (openGraph ω).deleteIncidenceSet (0 : Vertex d) with hG0
  have hG0adj : ∀ x y, G0.Adj x y ↔ (openGraph ω).Adj x y ∧ x ≠ 0 ∧ y ≠ 0 := fun x y =>
    SimpleGraph.deleteIncidenceSet_adj
  -- one neighbour is joined to infinity away from the origin
  have hv : ∃ v, (openGraph ω).Adj 0 v ∧ {x | G0.Reachable v x}.Infinite := by
    by_contra hcon
    push Not at hcon
    have hsub : ((openGraph ω).connectedComponentMk (0 : Vertex d)).supp ⊆
        {0} ∪ ⋃ v ∈ (openGraph ω).neighborSet 0, {x | G0.Reachable v x} := by
      intro x hx
      have hr : (openGraph ω).Reachable 0 x :=
        (SimpleGraph.ConnectedComponent.exact hx).symm
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      clear hx
      induction hr with
      | refl => exact Or.inl rfl
      | @tail y z _ hyz ih =>
        by_cases hz : z = 0
        · exact Or.inl hz
        refine Or.inr (Set.mem_iUnion₂.mpr ?_)
        rcases ih with hy | hy
        · have hy0 : y = 0 := hy
          exact ⟨z, hy0 ▸ hyz, SimpleGraph.Reachable.refl z⟩
        · obtain ⟨v, hv, hvy⟩ := Set.mem_iUnion₂.mp hy
          by_cases hy0 : y = 0
          · exact ⟨z, hy0 ▸ hyz, SimpleGraph.Reachable.refl z⟩
          · exact ⟨v, hv, hvy.trans ((hG0adj y z).mpr ⟨hyz, hy0, hz⟩).reachable⟩
    refine hinf (Set.Finite.subset ?_ hsub)
    refine (Set.finite_singleton 0).union (Set.Finite.biUnion ?_ fun v hv => hcon v hv)
    exact Set.toFinite _
  obtain ⟨v, h0v, hvinf⟩ := hv
  have hFfin : {b : Bond d | (∃ y, (openGraph ω).Adj 0 y ∧ b.val = s(0, y)) ∧
      b.val ≠ s(0, v)}.Finite := by
    have h1 : ((fun y => s((0 : Vertex d), y)) '' (openGraph ω).neighborSet 0).Finite :=
      (Set.toFinite _).image _
    refine (h1.preimage (f := fun b : Bond d => b.val) Subtype.val_injective.injOn).subset ?_
    rintro b ⟨⟨y, hy, hb⟩, -⟩
    exact ⟨y, hy, hb.symm⟩
  refine ⟨hFfin.toFinset, ?_⟩
  have hadj : ∀ x y, (openGraph (finiteBondFlip hFfin.toFinset ω)).Adj x y ↔
      (openGraph ω).Adj x y ∧ ¬ ((∃ u, (openGraph ω).Adj 0 u ∧ s(x, y) = s(0, u)) ∧
        s(x, y) ≠ s(0, v)) := by
    intro x y
    rw [openGraph_finiteBondFlip_adj_iff]
    have hmem : ∀ h : (nearestNeighborGraph d).Adj x y,
        bondOfAdjacent h ∈ hFfin.toFinset ↔
          (∃ u, (openGraph ω).Adj 0 u ∧ s(x, y) = s(0, u)) ∧ s(x, y) ≠ s(0, v) := fun h => by
      rw [Set.Finite.mem_toFinset]
      rfl
    have hopen : ∀ h : (nearestNeighborGraph d).Adj x y,
        bondOfAdjacent h ∈ hFfin.toFinset → ω (bondOfAdjacent h) = true := by
      intro h hb
      obtain ⟨⟨u, hu, e⟩, -⟩ := (hmem h).mp hb
      have : (openGraph ω).Adj x y := by
        rcases Sym2.eq_iff.mp e with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [hx, hy]; exact hu
        · rw [hx, hy]; exact hu.symm
      exact this.choose_spec
    constructor
    · rintro ⟨h, ⟨hb, hf⟩ | ⟨hb, ht⟩⟩
      · rw [hopen h hb] at hf
        exact absurd hf (by decide)
      · exact ⟨⟨h, ht⟩, fun hc => hb ((hmem h).mpr hc)⟩
    · rintro ⟨⟨h, ht⟩, hc⟩
      exact ⟨h, Or.inr ⟨fun hb => hc ((hmem h).mp hb), ht⟩⟩
  have h0v' : (openGraph (finiteBondFlip hFfin.toFinset ω)).Adj 0 v :=
    (hadj 0 v).mpr ⟨h0v, fun hc => hc.2 rfl⟩
  have hle : G0 ≤ openGraph (finiteBondFlip hFfin.toFinset ω) := by
    intro x y hxy
    obtain ⟨h1, hx, hy⟩ := (hG0adj x y).mp hxy
    refine (hadj x y).mpr ⟨h1, fun ⟨⟨u, _, e⟩, _⟩ => ?_⟩
    rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨-, h⟩
    · exact hx h
    · exact hy h
  refine ⟨?_, v, h0v', fun w hw => ?_⟩
  · refine hvinf.mono fun x hx => ?_
    exact SimpleGraph.ConnectedComponent.sound
      ((SimpleGraph.Reachable.mono hle hx).symm.trans h0v'.reachable.symm)
  · obtain ⟨h1, hc⟩ := (hadj 0 w).mp hw
    by_contra hne
    exact hc ⟨⟨w, h1, rfl⟩, fun e => hne (Sym2.congr_right.mp e)⟩

theorem measureReal_isLeafAt_pos [NeZero d] (p : unitInterval)
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    0 < (latticeBondLaw d p).real {ω | IsLeafAt ω 0} := by
  have hp0 : 0 < (p : ℝ) := by
    refine lt_of_le_of_lt ?_ hpc
    refine Real.sInf_nonneg fun q hq => ?_
    obtain ⟨p', hp', -⟩ := hq
    exact hp' ▸ p'.2.1
  have hθ := Rigidity.Percolation.theta_pos_of_criticalProbability_lt d p hpc
  have hA := measurableSet_isLeafAt (d := d) 0
  refine lt_of_le_of_ne measureReal_nonneg fun hzero => ?_
  have h0 : latticeBondLaw d p {ω | IsLeafAt ω 0} = 0 :=
    (measureReal_eq_zero_iff).mp hzero.symm
  have hfull := latticeBondLaw_allFiniteBondFlipsEvent p hp0 hp1 hA.compl
    ((prob_compl_eq_one_iff hA).mpr h0)
  have hnull := (prob_compl_eq_zero_iff
    (measurableSet_allFiniteBondFlipsEvent hA.compl)).mpr hfull
  have hinf : latticeBondLaw d p (infiniteComponentEvent 0) = 0 := by
    have hsub : infiniteComponentEvent (0 : Vertex d) ⊆
        (allFiniteBondFlipsEvent {ω : Configuration d | IsLeafAt ω 0}ᶜ)ᶜ := by
      intro ω hω hall
      obtain ⟨F, hF⟩ := exists_flip_isLeafAt ω hω
      exact hall F hF
    exact measure_mono_null hsub hnull
  rw [theta, measureReal_def, hinf] at hθ
  exact lt_irrefl _ hθ

/-- A leaf at the origin of the configuration translated by `z` is a leaf at `z`. -/
theorem isLeafAt_of_translation (ω : Configuration d) (z : Vertex d)
    (h : IsLeafAt (configurationTranslation (-z) ω) 0) : IsLeafAt ω z := by
  set φ := openGraphTranslation (-z) ω with hφ
  have hφz : φ z = 0 := by
    change z + -z = 0
    exact add_neg_cancel z
  obtain ⟨hinf, w, hw, hu⟩ := h
  constructor
  · have hsub : ((openGraph (configurationTranslation (-z) ω)).connectedComponentMk 0).supp ⊆
        φ '' ((openGraph ω).connectedComponentMk z).supp := by
      intro y hy
      refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
      refine SimpleGraph.ConnectedComponent.sound (φ.reachable_iff.mp ?_)
      rw [φ.apply_symm_apply, hφz]
      exact SimpleGraph.ConnectedComponent.exact hy
    exact (hinf.mono hsub).of_image _
  · refine ⟨φ.symm w, ?_, fun y hy => ?_⟩
    · refine φ.map_adj_iff.mp ?_
      rw [hφz, φ.apply_symm_apply]
      exact hw
    · have h1 := φ.map_adj_iff.mpr hy
      rw [hφz] at h1
      rw [← hu _ h1, φ.symm_apply_apply]

theorem norm_embedding_le_sum (x : Vertex d) :
    ‖latticeEuclideanEmbedding x‖ ≤ ∑ i, |(x i : ℝ)| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _

theorem degreeOneDense_holds (d : ℕ) [NeZero d] (_hd : 3 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) : DegreeOneDense d p := by
  set μ := latticeBondLaw d p with hμ
  set A : Set (Configuration d) := {ω | IsLeafAt ω 0} with hAdef
  have hA : MeasurableSet A := measurableSet_isLeafAt 0
  have hApos : 0 < μ.real A := measureReal_isLeafAt_pos p hpc hp1
  set τ : Vertex d → Configuration d → Configuration d :=
    fun z ω => configurationTranslation (-z) ω with hτ
  have hτ_apply : ∀ z ω (e : Bond d), τ z ω e = ω (bondTranslation z e) := by
    intro z ω e
    change ω (bondTranslation (- -z) e) = _
    rw [neg_neg]
  have hτ_add : ∀ z w ω, τ (z + w) ω = τ z (τ w ω) := by
    intro z w ω
    funext e
    rw [hτ_apply, hτ_apply, hτ_apply, bondTranslation_add, add_comm w z]
  have herg : ∀ B : Set (Configuration d), MeasurableSet B → (∀ z, τ z ⁻¹' B = B) →
      μ B = 0 ∨ μ B = 1 := by
    intro B hB hinv
    have hz : (Pi.single (0 : Fin d) 1 : Vertex d) ≠ 0 := by
      intro h
      have := congrFun h 0
      simp at this
    refine latticeBondLaw_zero_or_one_of_translationInvariant p hz hB ?_
    have := hinv (-(Pi.single (0 : Fin d) 1))
    simpa only [hτ, neg_neg] using this
  have herg' := rectangleErgodicFull_holds d μ τ
    (fun z => measurePreserving_configurationTranslation p (-z)) hτ_add herg
    (A.indicator 1) (measurable_one.indicator hA)
    ⟨1, zero_le_one, fun ω => by
      by_cases h : ω ∈ A <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]⟩
    (fun _ => -1) (fun _ => 1) (fun _ => by norm_num)
  change ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ => (N : ℝ) ^ (-(d : ℝ)) *
      ∑ x ∈ rectBox (fun _ : Fin d => (-1 : ℝ)) (fun _ => 1) N, A.indicator 1 (τ x ω)) atTop
    (𝓝 ((∏ _i : Fin d, ((1 : ℝ) - -1)) * ∫ ω, A.indicator (1 : Configuration d → ℝ) ω ∂μ))
    at herg'
  rw [integral_indicator_one hA, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at herg'
  set L : ℝ := (1 - -1) ^ d * μ.real A with hL
  have hL0 : 0 < L := by
    have : (0 : ℝ) < (1 - -1) ^ d := by positivity
    exact mul_pos this hApos
  filter_upwards [herg'] with ω hω h
  have hev := (hω.eventually_const_lt (half_lt_self hL0)).exists_forall_of_atTop
  obtain ⟨N₀, hN₀⟩ := hev
  set D : ℝ := (d : ℝ) + 1 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨L / (4 * (2 * D) ^ d), by positivity, D * ((N₀ : ℝ) + 2), fun R hR => ?_⟩
  have hRD : (N₀ : ℝ) + 2 ≤ R / D := by
    rw [le_div_iff₀ hD0, mul_comm]
    exact hR
  have hN₀0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  set N : ℕ := ⌊R / D⌋₊ with hN
  have hNle : (N : ℝ) ≤ R / D := Nat.floor_le (by positivity)
  have hNgt : R / D - 1 < (N : ℝ) := by
    have := Nat.lt_floor_add_one (R / D)
    rw [← hN] at this
    linarith
  have hNN₀ : N₀ ≤ N := by
    have : (N₀ : ℝ) < N := by linarith
    exact_mod_cast this.le
  have hN0 : (0 : ℝ) < N := by linarith
  have hNlow : R / (2 * D) ≤ (N : ℝ) := by
    have e : R / (2 * D) = R / D / 2 := by
      rw [mul_comm, div_div]
    rw [e]
    linarith
  have hNd : (N : ℝ) * d + 1 < R := by
    have h1 : (N : ℝ) * D ≤ R := (le_div_iff₀ hD0).mp hNle
    have h2 : (1 : ℝ) < N := by linarith
    rw [hD] at h1
    nlinarith only [h1, h2]
  set box := rectBox (fun _ : Fin d => (-1 : ℝ)) (fun _ => 1) N with hbox
  set good := box.filter (fun z => IsLeafAt ω z) with hgood
  -- the average is at most the number of leaves in the box
  have hsum : (∑ x ∈ box, A.indicator (1 : Configuration d → ℝ) (τ x ω)) ≤ good.card := by
    have : (good.card : ℝ) = ∑ x ∈ box, if IsLeafAt ω x then (1 : ℝ) else 0 := by
      rw [hgood, Finset.sum_boole]
    rw [this]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : τ x ω ∈ A
    · rw [Set.indicator_of_mem hx, if_pos (isLeafAt_of_translation ω x hx)]
      exact le_rfl
    · rw [Set.indicator_of_notMem hx]
      split <;> norm_num
  have hcount : L / 2 * (N : ℝ) ^ d < good.card := by
    have h1 := hN₀ N hNN₀
    rw [Real.rpow_neg hN0.le, Real.rpow_natCast, ← hbox, inv_mul_eq_div,
      lt_div_iff₀ (pow_pos hN0 d)] at h1
    exact lt_of_lt_of_le h1 hsum
  -- every leaf of the box is an endpoint of a counted edge
  set C := uniqueInfiniteComponent h with hC
  set S : Set (C × C) := {e | e ∈ orientedEdges C ∧
    ((componentGraph C).degree e.1 = 1 ∨ (componentGraph C).degree e.2 = 1)} with hS
  set E : Set (C × C) := {e | e ∈ S ∧ e.1 ∈ componentEuclideanBall C 0 R} with hE
  have hEfin : E.Finite := by
    have h1 : (⋃ x ∈ (componentEuclideanBall C 0 R : Set C),
        (fun y => (x, y)) '' (componentGraph C).neighborSet x).Finite :=
      (componentEuclideanBall C 0 R).finite_toSet.biUnion fun x _ => (Set.toFinite _).image _
    refine h1.subset fun e he => ?_
    refine Set.mem_iUnion₂.mpr ⟨e.1, he.2, e.2, ?_, rfl⟩
    exact he.1.1.1
  have hball : ∀ x : C, (∑ i, |((x.val i : ℤ) : ℝ)|) < R → x ∈ componentEuclideanBall C 0 R := by
    intro x hx
    have h0 : latticeEuclideanEmbedding (0 : Vertex d) = 0 := by
      ext i
      show (((0 : Vertex d) i : ℤ) : ℝ) = 0
      simp
    rw [mem_componentEuclideanBall, h0, dist_zero_right]
    exact lt_of_le_of_lt (norm_embedding_le_sum x.val) hx
  have hcover : good ⊆ hEfin.toFinset.image (fun e => e.1.val) ∪
      hEfin.toFinset.image (fun e => e.2.val) := by
    intro z hz
    obtain ⟨hzbox, hzleaf⟩ := Finset.mem_filter.mp hz
    have hzN : ∑ i, |(z i : ℝ)| ≤ (N : ℝ) * d := by
      have hzi : ∀ i, |(z i : ℝ)| ≤ (N : ℝ) := by
        intro i
        have h1 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hzbox i)
        have e1 : ⌈(N : ℝ) * -1⌉ = -(N : ℤ) := by
          rw [mul_neg_one, Int.ceil_neg, Int.floor_natCast]
        have e2 : ⌈(N : ℝ) * 1⌉ = (N : ℤ) := by rw [mul_one, Int.ceil_natCast]
        rw [e1, e2] at h1
        rw [abs_le]
        constructor
        · exact_mod_cast h1.1
        · exact_mod_cast h1.2.le
      refine le_trans (Finset.sum_le_sum fun i _ => hzi i) ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    have hzC : z ∈ C.supp := by
      have : (openGraph ω).connectedComponentMk z = C :=
        (eq_uniqueInfiniteComponent_iff h _).mpr hzleaf.1
      exact this
    obtain ⟨w, hzw, huniq⟩ := hzleaf.2
    have hwC : w ∈ C.supp := C.mem_supp_of_adj_mem_supp hzC hzw
    set x : C := ⟨z, hzC⟩ with hx
    set y : C := ⟨w, hwC⟩ with hy
    have hdeg : (componentGraph C).degree x = 1 := by
      rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
      refine ⟨y, hzw, fun y' hy' => Subtype.ext ?_⟩
      exact huniq y'.val hy'
    obtain ⟨i, hi⟩ := openGraph_le ω hzw
    rcases hi with hi | hi
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, y), ?_, rfl⟩)
      rw [Set.Finite.mem_toFinset]
      refine ⟨⟨⟨hzw, i, hi⟩, Or.inl hdeg⟩, hball x ?_⟩
      exact lt_of_le_of_lt hzN (by linarith)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(y, x), ?_, rfl⟩)
      rw [Set.Finite.mem_toFinset]
      refine ⟨⟨⟨hzw.symm, i, hi⟩, Or.inr hdeg⟩, hball y ?_⟩
      have hle : ∑ j, |(w j : ℝ)| ≤ ∑ j, |(z j : ℝ)| + 1 := by
        have h1 : ∀ j, |(w j : ℝ)| ≤ |(z j : ℝ)| + (Pi.single i 1 : Fin d → ℝ) j := by
          intro j
          have hj : (z j : ℝ) = (w j : ℝ) + (Pi.single i 1 : Fin d → ℝ) j := by
            have := congrFun hi j
            rw [this]
            simp only [LatticeProb.unit, Pi.add_apply, Pi.single_apply]
            split_ifs <;> simp
          have h0 : 0 ≤ (Pi.single i 1 : Fin d → ℝ) j := by
            by_cases hij : j = i
            · subst hij
              simp
            · simp [hij]
          have e : (w j : ℝ) = (z j : ℝ) - (Pi.single i 1 : Fin d → ℝ) j := by
            rw [hj]; ring
          rw [e]
          refine le_trans (abs_sub _ _) ?_
          rw [abs_of_nonneg h0]
        refine le_trans (Finset.sum_le_sum fun j _ => h1 j) ?_
        rw [Finset.sum_add_distrib, Finset.sum_pi_single']
        simp
      exact lt_of_le_of_lt hle (by linarith)
  have hgoodE : (good.card : ℝ) ≤ 2 * (E.ncard : ℝ) := by
    have h1 := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_image_le (s := hEfin.toFinset) (f := fun e => e.1.val)
    have h3 := Finset.card_image_le (s := hEfin.toFinset) (f := fun e => e.2.val)
    rw [Set.ncard_eq_toFinset_card E hEfin]
    exact_mod_cast (by omega : good.card ≤ 2 * hEfin.toFinset.card)
  change L / (4 * (2 * D) ^ d) * R ^ d ≤ (E.ncard : ℝ)
  have hpow : (R / (2 * D)) ^ d ≤ (N : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hNlow d
  have e : L / (4 * (2 * D) ^ d) * R ^ d = L / 4 * (R / (2 * D)) ^ d := by
    rw [div_pow]
    field_simp
  rw [e]
  have := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ L / 2)
  nlinarith only [this, hcount, hgoodE]

end RigidityDecay

#print axioms RigidityDecay.degreeOneDense_holds
