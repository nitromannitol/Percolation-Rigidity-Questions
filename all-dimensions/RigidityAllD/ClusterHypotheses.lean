import RigidityAllD.HypothesesDefs
import PercolationClusterHomogenization.Proofs.Density.ClusterDensityConcentration
import PercolationClusterHomogenization.Proofs.Percolation.SupercriticalUniqueness
import Rigidity.Proofs.Partition.Uniqueness

/-!
# The two hypotheses on the infinite cluster hold

The density of the infinite cluster concentrates, and above the critical probability the cluster exists and is unique.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace RigidityAllD

/-- The second hypothesis: concentration of the density of the infinite cluster. -/
theorem clusterDensityConcentrationInput_holds : ClusterDensityConcentrationInput :=
  clusterDensityConcentrationInput_of_library Rigidity.Proofs.S2.cluster_density_concentration

/-- The third hypothesis: `θ(p) > 0` above `p_c` and uniqueness of the infinite cluster. -/
theorem infiniteClusterInput_holds : InfiniteClusterInput := by
  intro d _ hd p hp _
  exact ⟨Rigidity.Percolation.theta_pos_of_criticalProbability_lt d p hp,
    Rigidity.Percolation.ae_hasUniqueInfiniteOpenComponent hd hp⟩

end RigidityAllD

#print axioms RigidityAllD.clusterDensityConcentrationInput_holds
#print axioms RigidityAllD.infiniteClusterInput_holds
