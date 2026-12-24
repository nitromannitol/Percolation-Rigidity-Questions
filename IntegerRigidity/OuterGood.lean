import IntegerRigidity.CutD
import PercolationClusterHomogenization.Proofs.Regularity.GeneralCorrectorInput
import PercolationClusterHomogenization.Proofs.Percolation.SupercriticalUniqueness

/-!
Almost surely both a configuration and the one with the interior bonds of a cube closed have a
unique infinite cluster carrying corrected planes, for all radii at once. For Problem 1.4.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace IntegerRigidity.CutD

open LatticeProb.Percolation Rigidity.External

theorem outerGood_holds : OuterGood := by
  intro hT d _ hd p hpc hp1
  have hp0 : 0 < (p : ℝ) := (criticalProbability_nonneg d).trans_lt hpc
  have hcluster : ∀ᵐ ω ∂latticeBondLaw d p, HasUniqueInfiniteOpenComponent ω :=
    (mem_ae_iff_prob_eq_one (measurableSet_uniqueInfiniteComponentEvent d)).mpr
      (Rigidity.Percolation.uniqueInfiniteComponentEvent_eq_one_of_criticalProbability_lt d p hpc)
  have hgood : ∀ᵐ ω ∂latticeBondLaw d p, GoodSample ω := by
    filter_upwards [hcluster,
      Rigidity.Proofs.Regularity.GeneralDim.supercriticalBondCorrectorInput_holds d hd p hpc hp1]
      with ω h hplanes
    exact ⟨h, (hplanes h).1, (hplanes h).2⟩
  rw [ae_all_iff]
  intro K
  exact hgood.and (hT d p hp0 hp1 GoodSample hgood K)

end IntegerRigidity.CutD
