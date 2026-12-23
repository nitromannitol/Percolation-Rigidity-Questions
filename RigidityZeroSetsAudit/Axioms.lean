/-
The axioms of the closing theorem, of its form in `Solution.lean`, and of the theorems of the libraries on which the
proof rests. The last one is the value of the critical probability, which the proof uses through a crossing estimate.
-/
import RigidityZeroSetsAudit.Solution

#print axioms RigidityZeroSets.planarProblem17Result_holds
#print axioms RigidityZeroSetsAudit.planarProblem17

-- squares of supercritical planar percolation are well-connected with high probability
#print axioms Rigidity.Percolation.wellConnected_input_two
-- concentration of the density of the infinite cluster in cubes
#print axioms Rigidity.Proofs.S2.cluster_density_concentration
-- there is exactly one infinite cluster
#print axioms Rigidity.Percolation.ae_hasUniqueInfiniteOpenComponent
-- percolation has positive probability above the critical probability
#print axioms Rigidity.Percolation.theta_pos_of_criticalProbability_lt
-- the density of the cluster in all large cubes
#print axioms Rigidity.Proofs.Regularity.exists_clusterCubeDensity_of_concentration
-- the planar counting bound
#print axioms StationaryHarmonic.Planarity.planar_bipartite_bound
-- `p_c(2) = 1/2`
#print axioms Rigidity.Percolation.critical_probability_two_eq_half
