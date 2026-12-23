import RapidDecay.Statements
import RapidDecay.Pieces
import RapidDecay.PotentialUnique
import RapidDecay.FiniteOrthogonal
import RapidDecay.SameVertices
import RapidDecay.PotentialSymmetry
import RapidDecay.PlaneAfterFlip
import RapidDecay.FlipStable
import RapidDecay.FlipLemma
import RapidDecay.Root
import RapidDecay.PiecesMoments
import RapidDecay.RootMoments
import RapidDecay.PiecesRare
import RapidDecay.RootRare
import RapidDecay.CoverCountRoot
import RapidDecay.CoverCount
import RapidDecay.FeasibleClosed
import RapidDecay.TaylorKernel
import RapidDecay.PathInfinite
import RapidDecay.PathCount
import RapidDecay.HarmonicInterpolation
import RapidDecay.LocalComparison
import RapidDecay.InterpIndependent
import RapidDecay.FlipBlocked
import RapidDecay.CoefficientBound
import RapidDecay.NullDirection
import RapidDecay.KernelApproxRoot
import RapidDecay.KernelApprox
import RapidDecay.LibraryInputs
import RapidDecay.ExpansionOf
import RapidDecay.TopPart
import RapidDecay.Expansion
import RapidDecay.InterpCount
import RapidDecay.EstimatesTranslate
import RapidDecay.ScalesSmall
import RapidDecay.EstimatesTailOrigin
import RapidDecay.ScalesSmallHolds
import RapidDecay.GreenAtInfinity
import RapidDecay.JointDensity
import RapidDecay.GrowthSpaceBound
import RapidDecay.RectangleErgodic
import RapidDecay.CellDensity
import RapidDecay.RegularAll
import RapidDecay.BlockedMeasurable
import RapidDecay.BadEventMeasurable
import RapidDecay.DegreeOneDense
import RapidDecay.OrthogonalOfSmall
import RapidDecay.GradientApprox
import RapidDecay.Final
import PercolationClusterHomogenization.Proofs.Percolation.PlanarCriticalBound
import PercolationClusterHomogenization.Proofs.Regularity.OrderZeroLiouville
import LatticeProb.Prob.Percolation.LatticeUniqueClusterEvent
import LatticeProb.Prob.Percolation.LatticeBondErgodicity

/-! The axioms of the finished pieces and of the theorems which derive the results from the pieces.
A theorem whose name ends in `_of` or `_of_pieces` has the pieces as hypotheses. -/

-- finished pieces
#print axioms RigidityDecay.potentialUnique_holds
#print axioms RigidityDecay.finiteOrthogonal_holds
#print axioms RigidityDecay.sameVertices_holds
#print axioms RigidityDecay.potential_symm
#print axioms RigidityDecay.planeAfterFlip_holds
#print axioms RigidityDecay.flipStable
#print axioms RigidityDecay.flipLemma

#print axioms RigidityDecay.CoverCount_holds
#print axioms RigidityDecay.FeasibleClosed_holds
#print axioms RigidityDecay.TaylorKernel_holds
#print axioms RigidityDecay.PathInfinite_holds
#print axioms RigidityDecay.PathCount_holds
#print axioms RigidityDecay.harmonicInterpolation_holds
#print axioms RigidityDecay.localComparison_holds
#print axioms RigidityDecay.interpIndependent_holds
#print axioms RigidityDecay.FlipBlocked_holds
#print axioms RigidityDecay.coefficientBound_holds
#print axioms RigidityDecay.NullDirection_holds
#print axioms RigidityDecay.KernelApprox_holds
#print axioms RigidityDecay.potentialExists_holds
#print axioms RigidityDecay.TopPart_holds
#print axioms RigidityDecay.expansion_holds
#print axioms RigidityDecay.InterpCount_holds
#print axioms RigidityDecay.EstimatesTranslate_holds
#print axioms RigidityDecay.estimatesTailOrigin_holds
#print axioms RigidityDecay.scalesSmall_holds
#print axioms RigidityDecay.greenAtInfinity_holds
#print axioms RigidityDecay.JointDensity_holds
#print axioms RigidityDecay.GrowthSpaceBound_holds
#print axioms LatticeProb.rectangleErgodicFull_holds
#print axioms RigidityDecay.CellDensity_holds
#print axioms RigidityDecay.RegularAll_holds
#print axioms RigidityDecay.BlockedMeasurable_holds
#print axioms RigidityDecay.BadEventMeasurable_holds
#print axioms RigidityDecay.degreeOneDense_holds
#print axioms RigidityDecay.orthogonalOfSmall_holds
#print axioms RigidityDecay.GradientApprox_holds
-- derivations from the pieces
#print axioms RigidityDecay.rapidDecayResult_of
#print axioms RigidityDecay.orthogonalNull_of_pieces
#print axioms RigidityDecay.rare_of_pieces
-- inputs from the libraries
#print axioms Rigidity.Percolation.criticalProbability_lt_one
#print axioms Rigidity.Proofs.Regularity.exists_eq_const_of_decay
#print axioms LatticeProb.Percolation.measurableSet_mem_uniqueInfiniteComponent
#print axioms LatticeProb.Percolation.latticeBondLaw_zero_or_one_of_translationInvariant
-- the final theorem
#print axioms RigidityDecay.rapidDecayResult_holds
