/-
Rm: the gradient field of the harmonic coordinates is measurable and stationary, and it gives
the differences of any choice of corrected planes.
-/
import IntegerRigidity.LocalEvents
import LatticeProb.Prob.Percolation.MeasurableCorrectorGradients
import LatticeProb.Prob.Percolation.CorrectedPlaneTranslation
import LatticeProb.Prob.Percolation.CorrectedPlaneCharacterization
import LatticeProb.Prob.Percolation.LatticeBondTranslationLaw
import PercolationClusterHomogenization.Proofs.Percolation.BondUniqueness
import PercolationClusterHomogenization.Proofs.Regularity.GeneralCorrectorInput

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped ENNReal

namespace IntegerRigidity.CutR

open LatticeProb LatticeProb.Percolation Rigidity.External

variable {d : ℕ} {ω : Configuration d}

/-- Corrected planes exist with any slope and are determined by one value. -/
def rmPlanes (ω : Configuration d) : Prop :=
  ∀ h : HasUniqueInfiniteOpenComponent ω,
    ∀ q : Fin d → ℝ, ∀ o : uniqueInfiniteComponent h,
      ∃! u : uniqueInfiniteComponent h → ℝ,
        IsCorrectedPlane (uniqueInfiniteComponent h) q u ∧ u o = 0

lemma rm_coords (hc : rmPlanes ω) (h : HasUniqueInfiniteOpenComponent ω)
    (o : uniqueInfiniteComponent h) :
    ∃ Φ : Fin d → uniqueInfiniteComponent h → ℝ,
      IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ := by
  have hex : ∀ i : Fin d, ∃ u : uniqueInfiniteComponent h → ℝ,
      IsCorrectedPlane (uniqueInfiniteComponent h) (Pi.single i 1) u := by
    intro i
    obtain ⟨u, hu, -⟩ := hc h (Pi.single i 1) o
    exact ⟨u, hu.1⟩
  choose Φ hΦ using hex
  exact ⟨Φ, hΦ⟩

lemma rm_diff (hc : rmPlanes ω) (h : HasUniqueInfiniteOpenComponent ω)
    (Φ Φ' : Fin d → uniqueInfiniteComponent h → ℝ)
    (hΦ : IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ)
    (hΦ' : IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ')
    (a b : uniqueInfiniteComponent h) :
    (fun i => Φ' i b - Φ' i a) = fun i => Φ i b - Φ i a := by
  funext i
  have hshift : ∀ Ψ : uniqueInfiniteComponent h → ℝ,
      IsCorrectedPlane (uniqueInfiniteComponent h) (Pi.single i 1) Ψ →
      IsCorrectedPlane (uniqueInfiniteComponent h) (Pi.single i 1) (fun x => Ψ x - Ψ a) := by
    intro Ψ hΨ
    have h1 := isCorrectedPlane_sub _ hΨ (isCorrectedPlane_const (uniqueInfiniteComponent h) (Ψ a))
    rw [sub_zero] at h1
    exact h1
  obtain ⟨u, -, huniq⟩ := hc h (Pi.single i 1) a
  have h1 : (fun x => Φ i x - Φ i a) = u := huniq _ ⟨hshift _ (hΦ i), sub_self _⟩
  have h2 : (fun x => Φ' i x - Φ' i a) = u := huniq _ ⟨hshift _ (hΦ' i), sub_self _⟩
  exact congrFun (h2.trans h1.symm) b

/-- The field is the difference of any harmonic coordinates. -/
lemma rm_grad (hc : rmPlanes ω) (h : HasUniqueInfiniteOpenComponent ω)
    (C : OpenComponent ω) (hC : C = uniqueInfiniteComponent h) (Φ : Fin d → C → ℝ)
    (hΦ : IsHarmonicCoordinates C Φ) (a b : C) :
    grad ω a.val b.val = fun i => Φ i b - Φ i a := by
  subst hC
  have H : ∃ v, IsGrad ω a.val b.val v := ⟨_, h, a, b, Φ, rfl, rfl, hΦ, rfl⟩
  unfold grad
  rw [dif_pos H]
  obtain ⟨h', a', b', Φ', ha, hb, hΦ', hv⟩ := H.choose_spec
  have haa : a' = a := Subtype.ext ha
  have hbb : b' = b := Subtype.ext hb
  rw [hv, haa, hbb]
  exact rm_diff hc h Φ Φ' hΦ hΦ' a b

lemma rm_grad_zero (s t : Vertex d)
    (hn : ¬ ∃ h : HasUniqueInfiniteOpenComponent ω,
      s ∈ (uniqueInfiniteComponent h).supp ∧ t ∈ (uniqueInfiniteComponent h).supp) :
    grad ω s t = 0 := by
  have H : ¬ ∃ v, IsGrad ω s t v := by
    rintro ⟨v, h, a, b, Φ, rfl, rfl, -, -⟩
    exact hn ⟨h, a.2, b.2⟩
  unfold grad
  rw [dif_neg H]

/-- The list `l` continues `s` by open edges and ends at `t`. -/
def rmPath (ω : Configuration d) : Vertex d → List (Vertex d) → Vertex d → Prop
  | s, [], t => s = t
  | s, y :: l, t => (openGraph ω).Adj s y ∧ rmPath ω y l t

/-- The sum of `f` over the steps of the list. -/
def rmSum (f : Vertex d × Vertex d → ℝ) : Vertex d → List (Vertex d) → ℝ
  | _, [] => 0
  | s, y :: l => f (s, y) + rmSum f y l

lemma rm_path_measurable (l : List (Vertex d)) :
    ∀ s t : Vertex d, MeasurableSet {ω : Configuration d | rmPath ω s l t} := by
  induction l with
  | nil => exact fun s t => MeasurableSet.const (s = t)
  | cons y l ih => exact fun s t => (measurableSet_openGraph_adj s y).inter (ih y t)

lemma rm_sum_measurable (f : Configuration d → Vertex d × Vertex d → ℝ)
    (hf : ∀ e, Measurable fun ω => f ω e) (l : List (Vertex d)) :
    ∀ s : Vertex d, Measurable fun ω => rmSum (f ω) s l := by
  induction l with
  | nil => exact fun s => measurable_const
  | cons y l ih => exact fun s => (hf (s, y)).add (ih y)

lemma rm_path_of_reachable {s t : Vertex d} (hr : (openGraph ω).Reachable s t) :
    ∃ l, rmPath ω s l t := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons h _ ih =>
      obtain ⟨l, hl⟩ := ih
      exact ⟨_ :: l, h, hl⟩

lemma rm_sum_path (C : OpenComponent ω) (f : Vertex d × Vertex d → ℝ) (Ψ : C → ℝ)
    (hf : ∀ a b : C, (openGraph ω).Adj a.val b.val → f (a.val, b.val) = Ψ b - Ψ a)
    (t : Vertex d) (l : List (Vertex d)) :
    ∀ a : C, rmPath ω a.val l t → ∃ b : C, b.val = t ∧ rmSum f a.val l = Ψ b - Ψ a := by
  induction l with
  | nil => exact fun a ha => ⟨a, ha, (sub_self _).symm⟩
  | cons y l ih =>
      intro a ha
      obtain ⟨hay, hl⟩ := ha
      have hy : y ∈ C.supp := C.mem_supp_of_adj_mem_supp a.2 hay
      obtain ⟨b, hb, hsum⟩ := ih ⟨y, hy⟩ hl
      refine ⟨b, hb, ?_⟩
      have h1 := hf a ⟨y, hy⟩ hay
      simp only [rmSum]
      dsimp only at h1 hsum
      rw [h1, hsum]
      ring

theorem gradField_holds : GradField := by
  classical
  intro d _ p hs
  have hd : 2 ≤ d := hs.1
  have hpc := hs.2.1
  have hp1 := hs.2.2
  set μ := latticeBondLaw d p with hμ
  obtain ⟨G, hG, hmass, hvalid, g, hgm, -, hgd, -⟩ :=
    exists_measurable_corrector_gradients_of_cited_inputs
      Rigidity.Percolation.supercritical_bond_uniqueness
      Rigidity.Proofs.Regularity.GeneralDim.supercriticalBondCorrectorInput_holds d hd p hpc hp1
  have hGae : ∀ᵐ ω ∂μ, ω ∈ G := (mem_ae_iff_prob_eq_one hG).mpr hmass
  have hgood : ∀ᵐ ω ∂μ, HasUniqueInfiniteOpenComponent ω ∧ rmPlanes ω := by
    filter_upwards [hGae] with ω hω
    exact ⟨(hvalid hω).1, fun h => ((hvalid hω).2 h).1⟩
  refine ⟨fun s t i => ?_, fun z => ?_, ?_⟩
  · set k : Configuration d → Vertex d × Vertex d → ℝ := fun ω e =>
      if h : ω ∈ G then g ⟨ω, h⟩ e i else 0 with hk
    have hkm : ∀ e, Measurable fun ω => k ω e := fun e =>
      Measurable.dite (hgm e i) measurable_const hG
    set S : List (Vertex d) → Set (Configuration d) := fun l =>
      infiniteComponentEvent s ∩ {ω | rmPath ω s l t} with hS
    have hSm : ∀ l, MeasurableSet (S l) := fun l =>
      (measurableSet_infiniteComponentEvent s).inter (rm_path_measurable l s t)
    have hU : MeasurableSet (⋃ l, S l) := MeasurableSet.iUnion hSm
    have hcover : AEMeasurable (fun ω => grad ω s t i)
        (μ.restrict ((⋃ l, S l) ∪ (⋃ l, S l)ᶜ)) := by
      rw [aemeasurable_union_iff, aemeasurable_iUnion_iff]
      constructor
      · intro l
        refine (rm_sum_measurable k hkm l s).aemeasurable.congr ?_
        rw [EventuallyEq, ae_restrict_iff' (hSm l)]
        filter_upwards [hGae, hgood] with ω hω hg' hmem
        obtain ⟨hinf, hpath⟩ := hmem
        obtain ⟨hu, hc⟩ := hg'
        set C := uniqueInfiniteComponent hu with hC
        have hsC : s ∈ C.supp := (mem_uniqueInfiniteComponent_iff hu s).mpr hinf
        obtain ⟨Φ, hΦ⟩ := rm_coords hc hu ⟨s, hsC⟩
        have hstep : ∀ a b : C, (openGraph ω).Adj a.val b.val →
            k ω (a.val, b.val) = Φ i b - Φ i a := by
          intro a b hab
          have h := hgd ⟨ω, hω⟩ (Pi.single i 1) (Φ i) (hΦ i) a b hab
          rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
            (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, one_mul] at h
          rw [hk]
          dsimp only
          rw [dif_pos hω]
          exact h
        obtain ⟨b, hb, hsum⟩ := rm_sum_path C (k ω) (Φ i) hstep t l ⟨s, hsC⟩ hpath
        have h := rm_grad hc hu C hC Φ hΦ ⟨s, hsC⟩ b
        dsimp only at h hsum
        rw [hb] at h
        rw [hsum, h]
      · refine (aemeasurable_const (b := (0 : ℝ))).congr ?_
        rw [EventuallyEq, ae_restrict_iff' hU.compl]
        refine ae_of_all _ fun ω hω => ?_
        have h0 : grad ω s t = 0 := by
          refine rm_grad_zero s t fun ⟨hu, hsC, htC⟩ => hω ?_
          obtain ⟨l, hl⟩ := rm_path_of_reachable
            ((uniqueInfiniteComponent hu).reachable_of_mem_supp hsC htC)
          exact Set.mem_iUnion.mpr ⟨l, (mem_uniqueInfiniteComponent_iff hu s).mp hsC, hl⟩
        rw [h0, Pi.zero_apply]
    rwa [Set.union_compl_self, Measure.restrict_univ] at hcover
  · have hmp := measurePreserving_configurationTranslation (d := d) p z
    filter_upwards [hgood, hmp.quasiMeasurePreserving.ae hgood] with ω h1 h2 s t
    have hiff : ∀ x : Vertex d, (configurationTranslation z ω ∈ infiniteComponentEvent x
        ↔ ω ∈ infiniteComponentEvent (x - z)) := by
      intro x
      have h := l3_infinite_shift (-z) x ω
      rwa [neg_neg, show -z + x = x - z by abel] at h
    by_cases hin : ∃ h : HasUniqueInfiniteOpenComponent ω,
        s - z ∈ (uniqueInfiniteComponent h).supp ∧ t - z ∈ (uniqueInfiniteComponent h).supp
    · obtain ⟨hu, hsC, htC⟩ := hin
      obtain ⟨C, hC⟩ : ∃ C, C = uniqueInfiniteComponent hu := ⟨_, rfl⟩
      obtain ⟨Φ, hΦ⟩ : ∃ Φ : Fin d → C → ℝ, IsHarmonicCoordinates C Φ := by
        subst hC
        exact rm_coords h1.2 hu ⟨s - z, hsC⟩
      rw [← hC] at hsC htC
      set e := openComponentTranslationIso z C with he
      set Ψ : Fin d → openComponentTranslation z ω C → ℝ := fun i y => Φ i (e.symm y) with hΨ
      have hΨc : IsHarmonicCoordinates (openComponentTranslation z ω C) Ψ := fun i =>
        (isCorrectedPlane_translation_iff z C (Pi.single i 1) (Φ i)).mpr (hΦ i)
      set a := e ⟨s - z, hsC⟩ with ha
      set b := e ⟨t - z, htC⟩ with hb
      have haval : a.val = s := sub_add_cancel s z
      have hbval : b.val = t := sub_add_cancel t z
      have hCC : openComponentTranslation z ω C = uniqueInfiniteComponent h2.1 := by
        have h3 : s ∈ (uniqueInfiniteComponent h2.1).supp :=
          (mem_uniqueInfiniteComponent_iff h2.1 s).mpr
            ((hiff s).mpr ((mem_uniqueInfiniteComponent_iff hu (s - z)).mp (by rw [← hC]; exact hsC)))
        have h4 : s ∈ (openComponentTranslation z ω C).supp := haval ▸ a.2
        exact h4.symm.trans h3
      have hT := rm_grad h2.2 h2.1 _ hCC Ψ hΨc a b
      rw [haval, hbval] at hT
      have h0 := rm_grad h1.2 hu C hC Φ hΦ ⟨s - z, hsC⟩ ⟨t - z, htC⟩
      dsimp only at h0
      rw [hT, h0]
      funext i
      simp only [hΨ, ha, hb, RelIso.symm_apply_apply]
    · rw [rm_grad_zero (s - z) (t - z) hin]
      refine rm_grad_zero s t fun ⟨hu, hsC, htC⟩ => hin ?_
      refine ⟨h1.1, (mem_uniqueInfiniteComponent_iff h1.1 _).mpr ((hiff s).mp ?_),
        (mem_uniqueInfiniteComponent_iff h1.1 _).mpr ((hiff t).mp ?_)⟩
      · exact (mem_uniqueInfiniteComponent_iff hu s).mp hsC
      · exact (mem_uniqueInfiniteComponent_iff hu t).mp htC
  · filter_upwards [hgood] with ω h1 hu Φ hΦ a b
    exact rm_grad h1.2 hu _ rfl Φ hΦ a b

end IntegerRigidity.CutR
