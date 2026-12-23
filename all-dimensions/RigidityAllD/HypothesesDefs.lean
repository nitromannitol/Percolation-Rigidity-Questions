import RigidityAllD.Statements
import Rigidity.Proofs.Green.GreenTimeIntegralThree
import Rigidity.Proofs.Green.GaussianTimeIntegral
import PercolationClusterHomogenization.External.ClusterDensity
import LatticeProb.Prob.Percolation.LatticeUniqueCluster

/-!
# The definitions in the three hypotheses are those of the library

Every definition that occurs in `DarioGuHeatKernelD`, `ClusterDensityConcentrationInput` and
`InfiniteClusterInput` is equal to the library's: by unfolding, and for the powers of the lazy kernel
by induction.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped Classical

namespace RigidityAllD

theorem lazyPow_eq_library {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (D : ℕ) :
    lazyPow G D = Rigidity.Green.lazyPow G D := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x y
    simp only [lazyPow, Rigidity.Green.lazyPow, ih]

theorem vsrwHeat_eq_library {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (D : ℕ) :
    vsrwHeat G D = Rigidity.Green.vsrwHeat G D := by
  funext t x y
  unfold vsrwHeat Rigidity.Green.vsrwHeat
  rw [lazyPow_eq_library]
  try rfl

theorem openHeatD_eq_library (d : ℕ) : @openHeatD d = @Rigidity.Green.openHeatD d := by
  funext ω t x y
  unfold openHeatD Rigidity.Green.openHeatD
  rw [vsrwHeat_eq_library]
  try rfl

theorem edzD_eq_library (d : ℕ) : @edzD d = @Rigidity.Green.edzD d := rfl

theorem gaussianHeatD_eq_library : gaussianHeatD = Rigidity.Green.gaussianHeatD := rfl

theorem hasUniqueInfiniteOpenComponent_eq_library (d : ℕ) :
    @HasUniqueInfiniteOpenComponent d =
      @LatticeProb.Percolation.HasUniqueInfiniteOpenComponent d := rfl

theorem uniqueInfiniteComponent_eq_library (d : ℕ) :
    @uniqueInfiniteComponent d = @LatticeProb.Percolation.uniqueInfiniteComponent d := rfl

theorem triadicCube_eq_library : triadicCube = Rigidity.External.triadicCube := rfl

theorem infiniteClusterCount_eq_library (d : ℕ) :
    @infiniteClusterCount d = @Rigidity.External.infiniteClusterCount d := rfl

theorem isOsBond_eq_library : IsOsBond = Rigidity.External.IsOsBond := rfl

/-- The second hypothesis follows from the library's statement of it. -/
theorem clusterDensityConcentrationInput_of_library
    (h : Rigidity.External.ClusterDensityConcentrationInput) :
    ClusterDensityConcentrationInput := h

end RigidityAllD

#print axioms RigidityAllD.clusterDensityConcentrationInput_of_library
