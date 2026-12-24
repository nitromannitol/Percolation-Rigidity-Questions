/-
R5a: a dipole potential is, up to a constant, the difference of the two Green columns with poles
at the evaluation point.
-/
import IntegerRigidity.CutR
import Rigidity.Proofs.Green.GreenColumnHolds
import Rigidity.Proofs.Corrector.GeneralFlipResampling
import PercolationClusterHomogenization.Proofs.Percolation.SupercriticalUniqueness

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace IntegerRigidity.CutR

open LatticeProb.Percolation Rigidity.External Rigidity.Corrector.GeneralDim

/-- A Green column grows more slowly than any linear function, up to a constant. -/
lemma dc_column_growth {d : ℕ} (hd : 2 ≤ d) {ω : Configuration d} (C : OpenComponent ω) (y : C)
    (g : C → ℝ) (hg : IsGreenColumn d hd C y g) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ x : C, |g x| ≤ ε * ‖latticeEuclideanEmbedding x.val‖ + B := by
  have h0 : latticeEuclideanEmbedding (0 : Vertex d) = 0 := by
    ext i
    simp [latticeEuclideanEmbedding]
  have htail : ∃ R B₁ : ℝ, 0 ≤ B₁ ∧ ∀ x : C, R ≤ ‖latticeEuclideanEmbedding x.val‖ →
      |g x| ≤ ε * ‖latticeEuclideanEmbedding x.val‖ + B₁ := by
    rcases eq_or_lt_of_le hd with h2 | h3
    · obtain ⟨R, -, h⟩ := (hg.2.1 h2.symm).2 ε hε
      exact ⟨R, 0, le_rfl, fun x hx => by rw [add_zero]; exact h x hx⟩
    · obtain ⟨R, -, h⟩ := hg.2.2 h3 1 one_pos
      refine ⟨R, 1, zero_le_one, fun x hx => (h x hx).trans ?_⟩
      have := mul_nonneg hε.le (norm_nonneg (latticeEuclideanEmbedding x.val))
      linarith
  obtain ⟨R, B₁, hB₁, h⟩ := htail
  set F := componentEuclideanBall C 0 R with hF
  refine ⟨B₁ + ∑ x ∈ F, |g x|, fun x => ?_⟩
  have hsum : 0 ≤ ∑ x ∈ F, |g x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hpos := mul_nonneg hε.le (norm_nonneg (latticeEuclideanEmbedding x.val))
  by_cases hx : x ∈ F
  · have h1 := Finset.single_le_sum (f := fun x => |g x|) (fun _ _ => abs_nonneg _) hx
    linarith
  · have h1 : R ≤ ‖latticeEuclideanEmbedding x.val‖ := by
      rw [hF, mem_componentEuclideanBall, h0, dist_zero_right] at hx
      exact not_lt.mp hx
    linarith [h x h1]

theorem dipoleColumns_holds : DipoleColumns := by
  classical
  intro hsymm hchanged d _ p hs
  have hd : 2 ≤ d := hs.1
  have hpc := hs.2.1
  have hp1 := hs.2.2
  have huniq : ∀ᵐ ω ∂latticeBondLaw d p, HasUniqueInfiniteOpenComponent ω :=
    (mem_ae_iff_prob_eq_one (measurableSet_uniqueInfiniteComponentEvent d)).mpr
      (Rigidity.Percolation.supercritical_bond_uniqueness.2 d hd p hpc hp1)
  have hcols := ae_all_iff.mpr
    (Rigidity.Green.supercriticalBondGreenColumnExistence_holds d hd p hpc hp1)
  have h01 : ∃ e : Bond d, True := by
    let i : Fin d := ⟨0, by omega⟩
    refine ⟨⟨s(0, Pi.single i 1), 0, Pi.single i 1, rfl, ?_⟩, trivial⟩
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  obtain ⟨e, -⟩ := h01
  filter_upwards [huniq, hcols, hsymm d p hs, hchanged d p hs] with ω hu hc hsy hch
  have hsub : SublinearConst ω := by
    have h := (hch e (ω e)).2
    rwa [setBond_self] at h
  intro h
  refine ⟨?_, ?_⟩
  · have hex : ∀ y : uniqueInfiniteComponent h, ∃ g : uniqueInfiniteComponent h → ℝ,
        IsGreenColumn d hs.1 (uniqueInfiniteComponent h) y g := by
      intro y
      exact (hc y.val h y.property).exists
    choose g hg using hex
    exact ⟨g, hg⟩
  intro g hg a b w hw
  obtain ⟨κ, hκ⟩ := hsy h g hg
  have hsubC := hsub h
  generalize uniqueInfiniteComponent h = C at hsubC g hg a b w hw κ hκ ⊢
  obtain ⟨hwlap, M, hM⟩ := hw
  set v : C → ℝ := fun x => g b x - g a x - w x with hv
  have hharm : ∀ x, componentLaplacian C v x = 0 := by
    intro x
    have e1 : componentLaplacian C v x = componentLaplacian C (g b) x
        - componentLaplacian C (g a) x - componentLaplacian C w x := by
      unfold componentLaplacian
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by simp only [hv]; ring
    have hb := (hg b).1 x
    have ha := (hg a).1 x
    rw [e1, hwlap x]
    linarith
  have hslope : componentSlopeAsymptotics C 0 v := by
    intro ε hε
    have hε4 : 0 < ε / 4 := by linarith
    obtain ⟨Ba, hBa⟩ := dc_column_growth hs.1 C a (g a) (hg a) (ε / 4) hε4
    obtain ⟨Bb, hBb⟩ := dc_column_growth hs.1 C b (g b) (hg b) (ε / 4) hε4
    have hB : 0 ≤ (|Ba| + |Bb| + |M|) / (ε / 2) := by positivity
    refine ⟨(|Ba| + |Bb| + |M|) / (ε / 2) + 1, by linarith, fun R hR x hx => ?_⟩
    have h0 : componentSlope C 0 x = 0 := by simp [componentSlope]
    have h00 : latticeEuclideanEmbedding (0 : Vertex d) = 0 := by
      ext i
      simp [latticeEuclideanEmbedding]
    rw [mem_componentEuclideanBall, h00, dist_zero_right] at hx
    have h1 : |Ba| + |Bb| + |M| ≤ ε / 2 * R := by
      have h2 : (|Ba| + |Bb| + |M|) / (ε / 2) ≤ R := by linarith
      rw [div_le_iff₀ (by linarith)] at h2
      linarith
    have h3 : ε / 4 * ‖latticeEuclideanEmbedding x.val‖ ≤ ε / 4 * R :=
      mul_le_mul_of_nonneg_left hx.le hε4.le
    have ha := abs_le.mp ((hBa x).trans (add_le_add h3 (le_abs_self Ba)))
    have hb := abs_le.mp ((hBb x).trans (add_le_add h3 (le_abs_self Bb)))
    have hw' := abs_le.mp ((hM x).trans (le_abs_self M))
    rw [h0, sub_zero, abs_le]
    simp only [hv]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hw'.1, hw'.2]
  obtain ⟨c, hc'⟩ := hsubC v hharm hslope
  refine ⟨κ b - κ a - c, fun x => ?_⟩
  have h1 := hc' x
  have hxb := hκ x b
  have hxa := hκ x a
  simp only [hv] at h1
  linarith

end IntegerRigidity.CutR
