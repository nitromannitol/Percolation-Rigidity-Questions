import RigidityZeroSets.Root
import RigidityZeroSets.SquaresSpan
import RigidityZeroSets.TripleCount
import RigidityZeroSets.GoodTile
import RigidityZeroSets.ConnectedCount
import RigidityZeroSets.PeierlsStep
import RigidityZeroSets.BoundaryConnected
import RigidityZeroSets.Contour
import RigidityZeroSets.Selection
import RigidityZeroSets.SignComponent
import RigidityZeroSets.PathCount
import RigidityZeroSets.Split
import RigidityZeroSets.Dual
import RigidityZeroSets.Density
import RigidityZeroSets.LevelSets
import RigidityZeroSets.Nonzero
import RigidityZeroSets.ContourAssembly
import RigidityZeroSets.PathToSupport
import RigidityZeroSets.Interpolation

/-
The planar case of Problem 1.7 of Bou-Rabee, Cooperman and Dario: in dimension two the printed
statement is false.

The theorem below puts the pieces of the proof together. The planar counting bound which it
uses is taken from the library `stationary-harmonic`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RigidityZeroSets

/-- The result stated in `Statements.lean`, with no hypothesis. -/
theorem planarProblem17Result_holds : PlanarProblem17Result :=
  planarProblem17Result_of squaresSpan_holds tripleCount_holds goodOfWellConnected_holds
    connectedSetCount_holds step1_holds boundaryConnected_holds contourAroundSupport_holds
    separatedSelection_holds pathToSupport_holds finiteSignComponentHasSource_holds
    pathCount_holds splitAtTwo_holds lemma41_holds interpolationStep_holds densityStep_holds
    counterStep_holds nonzeroStep_holds

end RigidityZeroSets

#print axioms RigidityZeroSets.planarProblem17Result_holds
#print axioms StationaryHarmonic.Planarity.planar_bipartite_bound
