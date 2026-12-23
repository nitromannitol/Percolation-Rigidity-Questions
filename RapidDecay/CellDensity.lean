import RapidDecay.PiecesRare
import RapidDecay.RectangleErgodic
import Rigidity.Proofs.Corrector.PlanarMeasurableCorrector

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open LatticeProb.Percolation Rigidity.Proofs.Regularity Rigidity.Corrector

namespace RigidityDecay

namespace CellAux

variable {d : ℕ} [NeZero d] {G : Set (Configuration d)} (hG : MeasurableSet G)
  (hGv : G ⊆ correctorValidEvent d)

/-- The jump `Φ(x) - Φ(x + e_i)` of the harmonic coordinates, written with the measurable
corrector increments. -/
noncomputable def jumpObs (i : Fin d) (x : Vertex d) (ω : Configuration d) : Fin d → ℝ :=
  fun j => correctorDiff hG hGv (Pi.single j 1) ω x (x + Pi.single i 1) - (Pi.single j 1 : Fin d → ℝ) i

theorem measurable_jumpObs (i : Fin d) (x : Vertex d) : Measurable (jumpObs hG hGv i x) :=
  measurable_pi_lambda _ fun j =>
    (measurable_correctorDiff hG hGv (Pi.single j 1) x (x + Pi.single i 1)).sub_const _

/-- The event that the edge `(x, x + e_i)` is an open edge of the infinite cluster. -/
def edgeEvent (G : Set (Configuration d)) (i : Fin d) (x : Vertex d) : Set (Configuration d) :=
  G ∩ infiniteComponentEvent x ∩ {ω | (openGraph ω).Adj x (x + Pi.single i 1)}

theorem measurableSet_adj (x y : Vertex d) :
    MeasurableSet {ω : Configuration d | (openGraph ω).Adj x y} := by
  by_cases h : (nearestNeighborGraph d).Adj x y
  · have : {ω : Configuration d | (openGraph ω).Adj x y}
        = (fun ω => ω (bondOfAdjacent h)) ⁻¹' {true} := by
      ext ω
      constructor
      · rintro ⟨h', ho⟩
        exact ho
      · intro ho
        exact ⟨h, ho⟩
    rw [this]
    exact measurable_pi_apply _ (measurableSet_singleton _)
  · have : {ω : Configuration d | (openGraph ω).Adj x y} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h', -⟩
      exact h h'
    rw [this]
    exact MeasurableSet.empty

include hG in
theorem measurableSet_edgeEvent (i : Fin d) (x : Vertex d) :
    MeasurableSet (edgeEvent G i x) :=
  (hG.inter (measurableSet_infiniteComponentEvent x)).inter (measurableSet_adj _ _)

/-- The event counted by the edge `(x, x + e_i)` and the set `S`. -/
def jumpEvent (i : Fin d) (S : Set (Fin d → ℝ)) (x : Vertex d) : Set (Configuration d) :=
  edgeEvent G i x ∩ jumpObs hG hGv i x ⁻¹' (S ∩ {0}ᶜ)

theorem measurableSet_jumpEvent (i : Fin d) {S : Set (Fin d → ℝ)} (hS : MeasurableSet S)
    (x : Vertex d) : MeasurableSet (jumpEvent hG hGv i S x) :=
  (measurableSet_edgeEvent hG i x).inter
    (measurable_jumpObs hG hGv i x (hS.inter (measurableSet_singleton 0).compl))

/-- The law of the nonzero jumps across the edge `(0, e_i)`. -/
noncomputable def jumpMeasure (p : unitInterval) (i : Fin d) : Measure (Fin d → ℝ) :=
  (((latticeBondLaw d p).restrict (edgeEvent G i 0)).map (jumpObs hG hGv i 0)).restrict {0}ᶜ

theorem jumpMeasure_apply (p : unitInterval) (i : Fin d) {S : Set (Fin d → ℝ)}
    (hS : MeasurableSet S) :
    jumpMeasure hG hGv p i S = latticeBondLaw d p (jumpEvent hG hGv i S 0) := by
  have hT : MeasurableSet (S ∩ {0}ᶜ : Set (Fin d → ℝ)) :=
    hS.inter (measurableSet_singleton 0).compl
  rw [jumpMeasure, Measure.restrict_apply hS,
    Measure.map_apply (measurable_jumpObs hG hGv i 0) hT,
    Measure.restrict_apply (measurable_jumpObs hG hGv i 0 hT), Set.inter_comm]
  rfl

/-- On a valid configuration the jumps of any harmonic coordinates are the observable. -/
theorem coordJump_eq {ω : Configuration d} (hω : ω ∈ G) {C : OpenComponent ω}
    (hC : C.supp.Infinite) {Φ : Fin d → C → ℝ} (hΦ : IsHarmonicCoordinates C Φ) (i : Fin d)
    (e : C × C) (he : e.2.val = e.1.val + Pi.single i 1) :
    coordJump Φ e = jumpObs hG hGv i e.1.val ω := by
  funext j
  have h := correctorDiff_eq hG hGv hω hC (hΦ j) e.1 e.2
  rw [he] at h
  have hsum : ∑ k, (Pi.single j 1 : Fin d → ℝ) k * ((e.1.val + Pi.single i 1 : Vertex d) k : ℝ)
      = (∑ k, (Pi.single j 1 : Fin d → ℝ) k * (e.1.val k : ℝ))
        + (Pi.single j 1 : Fin d → ℝ) i := by
    have hone : ∑ k, (Pi.single j 1 : Fin d → ℝ) k * ((Pi.single i (1 : ℤ) : Vertex d) k : ℝ)
        = (Pi.single j 1 : Fin d → ℝ) i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk
        simp [hk]
      · simp
    rw [← hone, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.add_apply, Int.cast_add]
    ring
  rw [hsum] at h
  simp only [coordJump, jumpObs, h]
  ring

/-- Translating the configuration by `-x` moves the edge `(x, x + e_i)` to `(0, e_i)`. -/
theorem jumpEvent_translate (i : Fin d) (S : Set (Fin d → ℝ)) (x : Vertex d)
    {ω : Configuration d} (hω : ω ∈ G) (hω' : configurationTranslation (-x) ω ∈ G) :
    configurationTranslation (-x) ω ∈ jumpEvent hG hGv i S 0 ↔ ω ∈ jumpEvent hG hGv i S x := by
  have h0 : (x + -x : Vertex d) = 0 := add_neg_cancel x
  have h1 : (x + Pi.single i 1 + -x : Vertex d) = 0 + Pi.single i 1 := by abel
  have hinf : configurationTranslation (-x) ω ∈ infiniteComponentEvent (0 : Vertex d) ↔
      ω ∈ infiniteComponentEvent x := by
    change ((openGraph (configurationTranslation (-x) ω)).connectedComponentMk 0).supp.Infinite
      ↔ ((openGraph ω).connectedComponentMk x).supp.Infinite
    rw [← openComponentTranslation_infinite_iff (-x) ((openGraph ω).connectedComponentMk x),
      openComponentTranslation_mk, h0]
  have hadj : (openGraph (configurationTranslation (-x) ω)).Adj 0 (0 + Pi.single i 1) ↔
      (openGraph ω).Adj x (x + Pi.single i 1) := by
    have := openGraph_adj_translation_iff (-x) ω x (x + Pi.single i 1)
    rwa [h0, h1] at this
  have hjump : ω ∈ infiniteComponentEvent x → (openGraph ω).Adj x (x + Pi.single i 1) →
      jumpObs hG hGv i 0 (configurationTranslation (-x) ω) = jumpObs hG hGv i x ω := by
    intro hx hxy
    funext j
    have hb : x + Pi.single i 1 ∈ ((openGraph ω).connectedComponentMk x).supp :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2
        (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hxy.symm)
    have h := correctorDiff_translation hG hGv (q := Pi.single j 1) (-x) hω hω'
      (K := (openGraph ω).connectedComponentMk x) hx
      ⟨x, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
      ⟨x + Pi.single i 1, hb⟩
    simp only [h0, h1] at h
    simp only [jumpObs, h]
  constructor
  · rintro ⟨⟨⟨-, hx⟩, hxy⟩, hS⟩
    have hx' := hinf.1 hx
    have hxy' := hadj.1 hxy
    refine ⟨⟨⟨hω, hx'⟩, hxy'⟩, ?_⟩
    rw [Set.mem_preimage, ← hjump hx' hxy']
    exact hS
  · rintro ⟨⟨⟨-, hx⟩, hxy⟩, hS⟩
    refine ⟨⟨⟨hω', hinf.2 hx⟩, hadj.2 hxy⟩, ?_⟩
    rw [Set.mem_preimage, hjump hx hxy]
    exact hS

/-- The integer box of the scaled rectangle. -/
theorem mem_rectBox_iff (a b : Fin d → ℚ) (N : ℕ) (x : Vertex d) :
    x ∈ LatticeProb.rectBox (fun j => (a j : ℝ)) (fun j => (b j : ℝ)) N ↔
      ∀ j, (N : ℝ) * (a j : ℝ) ≤ (x j : ℝ) ∧ (x j : ℝ) < (N : ℝ) * (b j : ℝ) := by
  rw [LatticeProb.rectBox, Fintype.mem_piFinset]
  refine forall_congr' fun j => ?_
  rw [Finset.mem_Ico, Int.ceil_le, Int.lt_ceil]

/-- The number of edges of a cell is the number of points of the box where the event holds. -/
theorem ncard_cellEdges {ω : Configuration d} (hω : ω ∈ G)
    (htr : ∀ z, configurationTranslation z ω ∈ G) {C : OpenComponent ω} (hC : C.supp.Infinite)
    (huniq : ∀ K : OpenComponent ω, K.supp.Infinite → K = C)
    {Φ : Fin d → C → ℝ} (hΦ : IsHarmonicCoordinates C Φ) (i : Fin d) (a b : Fin d → ℚ)
    (S : Set (Fin d → ℝ)) (N : ℕ) :
    ((cellEdges C Φ i a b S N).ncard : ℝ)
      = ∑ x ∈ LatticeProb.rectBox (fun j => (a j : ℝ)) (fun j => (b j : ℝ)) N,
          (jumpEvent hG hGv i S 0).indicator (fun _ => (1 : ℝ))
            (configurationTranslation (-x) ω) := by
  classical
  set B := LatticeProb.rectBox (fun j => (a j : ℝ)) (fun j => (b j : ℝ)) N with hB
  have hsum : (∑ x ∈ B, (jumpEvent hG hGv i S 0).indicator (fun _ => (1 : ℝ))
      (configurationTranslation (-x) ω))
        = ((B.filter fun x => ω ∈ jumpEvent hG hGv i S x).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Set.indicator_apply]
    simp only [jumpEvent_translate hG hGv i S x hω (htr (-x))]
  have himage : (fun e : C × C => e.1.val) '' cellEdges C Φ i a b S N
      = ↑(B.filter fun x => ω ∈ jumpEvent hG hGv i S x) := by
    ext x
    rw [Finset.coe_filter]
    constructor
    · rintro ⟨e, ⟨⟨hadj, -⟩, he, hbox, hS, hne⟩, rfl⟩
      refine ⟨(mem_rectBox_iff a b N _).2 hbox, ⟨⟨hω, ?_⟩, ?_⟩, ?_⟩
      · change ((openGraph ω).connectedComponentMk e.1.val).supp.Infinite
        rw [(SimpleGraph.ConnectedComponent.mem_supp_iff C e.1.val).1 e.1.2]
        exact hC
      · change (openGraph ω).Adj e.1.val (e.1.val + Pi.single i 1)
        rw [← he]
        exact hadj
      · rw [Set.mem_preimage, ← coordJump_eq hG hGv hω hC hΦ i e he]
        exact ⟨hS, hne⟩
    · rintro ⟨hbox, ⟨⟨-, hx⟩, hxy⟩, hS⟩
      have hK : (openGraph ω).connectedComponentMk x = C := huniq _ hx
      have hxC : x ∈ C.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff C x).2 hK
      have hyC : x + Pi.single i 1 ∈ C.supp :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff C _).2
          ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hxy.symm).trans hK)
      have hj := coordJump_eq hG hGv hω hC hΦ i (⟨x, hxC⟩, ⟨x + Pi.single i 1, hyC⟩) rfl
      rw [Set.mem_preimage, ← hj] at hS
      exact ⟨(⟨x, hxC⟩, ⟨x + Pi.single i 1, hyC⟩),
        ⟨⟨hxy, i, rfl⟩, rfl, (mem_rectBox_iff a b N _).1 hbox, hS.1, hS.2⟩, rfl⟩
  have hinj : Set.InjOn (fun e : C × C => e.1.val) (cellEdges C Φ i a b S N) := by
    rintro e he f hf hef
    have h1 : e.1 = f.1 := Subtype.ext hef
    refine Prod.ext h1 (Subtype.ext ?_)
    rw [he.2.1, hf.2.1, h1]
  rw [hsum, ← hinj.ncard_image, himage, Set.ncard_coe_finset]

theorem measurableSet_of_mem_cells {S : Set (Fin d → ℝ)} (hS : S ∈ cells d) :
    MeasurableSet S := by
  rcases hS with rfl | ⟨a, b, rfl⟩
  · exact MeasurableSet.univ
  · exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

include hG in
/-- Almost surely every translate of the configuration is valid. -/
theorem ae_forall_translate (p : unitInterval) (hae : ∀ᵐ ω ∂latticeBondLaw d p, ω ∈ G) :
    ∀ᵐ ω ∂latticeBondLaw d p, ∀ z : Vertex d, configurationTranslation z ω ∈ G := by
  rw [ae_all_iff]
  intro z
  exact (measurePreserving_configurationTranslation p z).quasiMeasurePreserving.ae hae

/-- The ergodic limit of one cell. -/
theorem tendsto_cell (p : unitInterval) (i : Fin d) {S : Set (Fin d → ℝ)} (hS : MeasurableSet S)
    (a b : Fin d → ℚ) (hab : a ≤ b) :
    ∀ᵐ ω ∂latticeBondLaw d p, Tendsto (fun N : ℕ => (N : ℝ) ^ (-(d : ℝ)) *
        ∑ x ∈ LatticeProb.rectBox (fun j => (a j : ℝ)) (fun j => (b j : ℝ)) N,
          (jumpEvent hG hGv i S 0).indicator (fun _ => (1 : ℝ))
            (configurationTranslation (-x) ω)) atTop
      (𝓝 ((∏ j, ((b j : ℝ) - (a j : ℝ))) * (jumpMeasure hG hGv p i S).toReal)) := by
  have hE := measurableSet_jumpEvent hG hGv i hS (0 : Vertex d)
  have hint : ∫ ω, (jumpEvent hG hGv i S 0).indicator (fun _ => (1 : ℝ)) ω ∂latticeBondLaw d p
      = (jumpMeasure hG hGv p i S).toReal := by
    rw [integral_indicator_const _ hE, jumpMeasure_apply hG hGv p i hS]
    simp [measureReal_def]
  have h := LatticeProb.rectangleErgodicFull_holds d (Ω := Configuration d)
    (latticeBondLaw d p) (fun z ω => configurationTranslation (-z) ω)
    (fun z => measurePreserving_configurationTranslation p (-z))
    (fun z w ω => by
      rw [configurationTranslation_add, neg_add])
    (fun A hA hinv => by
      have hne : (Pi.single (0 : Fin d) (1 : ℤ) : Vertex d) ≠ 0 := by
        intro h0
        have := congrFun h0 0
        simp at this
      exact latticeBondLaw_zero_or_one_of_translationInvariant p (neg_ne_zero.2 hne) hA
        (hinv _))
    ((jumpEvent hG hGv i S 0).indicator (fun _ => (1 : ℝ)))
    (measurable_const.indicator hE)
    ⟨1, zero_le_one, fun ω => by
      by_cases hω : ω ∈ jumpEvent hG hGv i S 0 <;> simp [hω]⟩
    (fun j => (a j : ℝ)) (fun j => (b j : ℝ)) (fun j => by exact_mod_cast hab j)
  rw [hint] at h
  exact h

end CellAux

open CellAux in
theorem CellDensity_holds (d : ℕ) [NeZero d] (hd : 3 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) : CellDensity d p := by
  obtain ⟨G, hG, hae, hGv⟩ := exists_measurable_correctorValid (d := d) (by omega) hpc hp1
  have htr := ae_forall_translate hG p hae
  refine ⟨jumpMeasure hG hGv p, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · unfold jumpMeasure
    infer_instance
  · unfold jumpMeasure
    rw [Measure.restrict_apply (measurableSet_singleton 0), Set.inter_compl_self, measure_empty]
  · have hlim : ∀ᵐ ω ∂latticeBondLaw d p, ∀ (i : Fin d) (a b : Fin d → ℚ), a ≤ b →
        ∀ S ∈ cells d, Tendsto (fun N : ℕ => (N : ℝ) ^ (-(d : ℝ)) *
          ∑ x ∈ LatticeProb.rectBox (fun j => (a j : ℝ)) (fun j => (b j : ℝ)) N,
            (jumpEvent hG hGv i S 0).indicator (fun _ => (1 : ℝ))
              (configurationTranslation (-x) ω)) atTop
          (𝓝 ((∏ j, ((b j : ℝ) - (a j : ℝ))) * (jumpMeasure hG hGv p i S).toReal)) := by
      have hcells : (cells d).Countable := by
        refine Set.Countable.insert _ ?_
        refine (Set.countable_range fun q : (Fin d → ℚ) × (Fin d → ℚ) =>
          Set.univ.pi fun j => Set.Ico (q.1 j : ℝ) (q.2 j : ℝ)).mono ?_
        rintro S ⟨a, b, rfl⟩
        exact ⟨(a, b), rfl⟩
      rw [ae_all_iff]
      intro i
      rw [ae_all_iff]
      intro a
      rw [ae_all_iff]
      intro b
      by_cases hab : a ≤ b
      · have h : ∀ᵐ ω ∂latticeBondLaw d p, ∀ S ∈ cells d, Tendsto (fun N : ℕ => (N : ℝ) ^ (-(d : ℝ)) *
            ∑ x ∈ LatticeProb.rectBox (fun j => (a j : ℝ)) (fun j => (b j : ℝ)) N,
              (jumpEvent hG hGv i S 0).indicator (fun _ => (1 : ℝ))
                (configurationTranslation (-x) ω)) atTop
            (𝓝 ((∏ j, ((b j : ℝ) - (a j : ℝ))) * (jumpMeasure hG hGv p i S).toReal)) :=
          (ae_ball_iff hcells).2 fun S hS =>
            tendsto_cell hG hGv p i (measurableSet_of_mem_cells hS) a b hab
        filter_upwards [h] with ω hω
        exact fun _ => hω
      · exact Eventually.of_forall fun ω h => absurd h hab
    filter_upwards [hae, htr, hlim] with ω hω hω' hl h Φ hΦ i a b hab S hS
    refine (hl i a b hab S hS).congr fun N => ?_
    rw [ncard_cellEdges hG hGv hω hω' (uniqueInfiniteComponent_infinite h)
      (fun K hK => (eq_uniqueInfiniteComponent_iff h K).2 hK) hΦ, Real.rpow_neg (Nat.cast_nonneg N),
      Real.rpow_natCast, inv_mul_eq_div]
  · intro i B hB hB0
    rw [jumpMeasure_apply hG hGv p i hB] at hB0
    have hnull : ∀ᵐ ω ∂latticeBondLaw d p, ∀ x : Vertex d,
        configurationTranslation (-x) ω ∉ jumpEvent hG hGv i B 0 := by
      rw [ae_all_iff]
      intro x
      exact (measurePreserving_configurationTranslation p (-x)).quasiMeasurePreserving.ae
        (measure_eq_zero_iff_ae_notMem.1 hB0)
    filter_upwards [hae, htr, hnull] with ω hω hω' hn h Φ hΦ e he hei hej
    have hC := uniqueInfiniteComponent_infinite h
    by_contra hne
    refine hn e.1.val ((jumpEvent_translate hG hGv i B e.1.val hω (hω' _)).2 ⟨⟨⟨hω, ?_⟩, ?_⟩, ?_⟩)
    · change ((openGraph ω).connectedComponentMk e.1.val).supp.Infinite
      rw [(SimpleGraph.ConnectedComponent.mem_supp_iff _ e.1.val).1 e.1.2]
      exact hC
    · change (openGraph ω).Adj e.1.val (e.1.val + Pi.single i 1)
      rw [← hei]
      exact he.1
    · rw [Set.mem_preimage, ← coordJump_eq hG hGv hω hC hΦ i e hei]
      exact ⟨hej, hne⟩

end RigidityDecay

#print axioms RigidityDecay.CellDensity_holds
