import RigidityAllD.ClusterHypotheses
import SandpilePercolationBall.Green.HeatKernelHolds

/-!
# The three hypotheses hold

The inputs of `MainTheorem` are theorems of the library: the heat kernel estimate here, the two on the infinite
cluster in `RigidityAllD.ClusterHypotheses`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace RigidityAllD

/-- The first hypothesis: the heat kernel estimate. -/
theorem darioGuHeatKernelD_holds (d : ℕ) [NeZero d] (hd : 2 ≤ d) : DarioGuHeatKernelD d := by
  unfold DarioGuHeatKernelD
  rw [openHeatD_eq_library]
  exact SandpileBall.darioGuHeatKernelD_holds hd

end RigidityAllD

#print axioms RigidityAllD.darioGuHeatKernelD_holds
#print axioms RigidityAllD.clusterDensityConcentrationInput_holds
#print axioms RigidityAllD.infiniteClusterInput_holds
