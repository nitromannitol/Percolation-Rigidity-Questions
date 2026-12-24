/-
R0: almost surely the configuration remains good after one bond is changed.
-/
import IntegerRigidity.CutR
import PercolationClusterHomogenization.Proofs.Percolation.BondUniqueness
import PercolationClusterHomogenization.Proofs.Percolation.SupercriticalUniqueness
import PercolationClusterHomogenization.Proofs.Regularity.GeneralCorrectorInput
import PercolationClusterHomogenization.Proofs.Regularity.GeneralOrderZeroHolds
import Rigidity.Proofs.S3.SublinearLiouville

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace IntegerRigidity.CutR

open LatticeProb.Percolation Rigidity.External Rigidity.Corrector.GeneralDim

theorem changedBond_holds : ChangedBond := by
  intro d _ p hs
  have hd : 2 ≤ d := hs.1
  have hpc := hs.2.1
  have hp1 := hs.2.2
  have hp0 : 0 < (p : ℝ) :=
    (Rigidity.Percolation.supercritical_bond_uniqueness.1 d hd).1.trans hpc
  have hcor := Rigidity.Proofs.Regularity.GeneralDim.supercriticalBondCorrectorInput_holds
    d hd p hpc hp1
  have hlio := Rigidity.Proofs.S3.sublinearLiouvilleStep hd p hpc hp1
    Rigidity.Proofs.Regularity.armstrongDarioOrderZero_holds
  have huniq : ∀ᵐ ω ∂latticeBondLaw d p, HasUniqueInfiniteOpenComponent ω :=
    (mem_ae_iff_prob_eq_one (measurableSet_uniqueInfiniteComponentEvent d)).mpr
      (Rigidity.Percolation.supercritical_bond_uniqueness.2 d hd p hpc hp1)
  have hgood : ∀ᵐ ω ∂latticeBondLaw d p, GoodSample ω ∧ SublinearConst ω := by
    filter_upwards [huniq, hcor, hlio] with ω hu hc hl
    exact ⟨⟨hu, (hc hu).1, (hc hu).2⟩, hl⟩
  exact ae_setBond hp0 hp1 hgood

end IntegerRigidity.CutR
