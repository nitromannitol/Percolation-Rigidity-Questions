import RigidityZeroSets.Peierls
import RigidityZeroSets.PeierlsCount
/-
A piece of the answer to the planar case of Problem 1.7 of Bou-Rabee, Cooperman and Dario:
in dimension two the printed statement is false.

Step 1, assembled from its parts.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RigidityZeroSets

/-- **B3.** -/
theorem step1_holds : Step1 :=
  step1FromParts_holds badTileSmall_holds goodTileLocal_holds badTilesProduct_holds
    residueClass_holds manyBadTiles_holds oneContourBound_holds coarseGraphBounded_holds
    startEdgesCount_holds contoursOfSize_holds

end RigidityZeroSets

#print axioms RigidityZeroSets.step1_holds
