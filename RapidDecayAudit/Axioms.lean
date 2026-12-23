/-
The axioms of the closing theorem, of its form in `Solution.lean`, and of the five theorems of the libraries which
give the facts used from the literature.
-/
import RapidDecayAudit.Solution
import PercolationClusterHomogenization.Proofs.Percolation.PlanarCriticalBound
import PercolationClusterHomogenization.Proofs.Regularity.OrderZeroLiouville
import LatticeProb.Prob.Percolation.LatticeUniqueClusterEvent
import LatticeProb.Prob.Percolation.LatticeBondErgodicity
import RapidDecay.RectangleErgodic

#print axioms RigidityDecay.rapidDecayResult_holds
#print axioms RapidDecayAudit.rapidDecay

-- `p_c(d) < 1` for `d ≥ 2`
#print axioms Rigidity.Percolation.criticalProbability_lt_one
-- a harmonic function of order zero which decays is constant
#print axioms Rigidity.Proofs.Regularity.exists_eq_const_of_decay
-- measurability of the event that a vertex lies in the unique infinite component
#print axioms LatticeProb.Percolation.measurableSet_mem_uniqueInfiniteComponent
-- the law is ergodic under translations
#print axioms LatticeProb.Percolation.latticeBondLaw_zero_or_one_of_translationInvariant
-- the ergodic theorem on boxes
#print axioms LatticeProb.rectangleErgodicFull_holds
