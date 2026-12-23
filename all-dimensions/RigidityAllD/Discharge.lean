/- The theorem without hypotheses: the three named hypotheses of `mainTheorem` are theorems of the library. -/
import RigidityAllD.Main
import RigidityAllD.Hypotheses

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RigidityAllD

/-- For every `d ≥ 2` and every `p` above the critical value, a nonconstant harmonic function on the
infinite cluster is small on a set of positive density, and the printed problem fails. There is no
hypothesis. -/
theorem problem17Disproof_holds : Problem17Disproof :=
  mainTheorem (fun d _ hd => darioGuHeatKernelD_holds d hd) clusterDensityConcentrationInput_holds
    infiniteClusterInput_holds

end RigidityAllD

#print axioms RigidityAllD.problem17Disproof_holds
