/-
The count of Step 4: paths from far apart tiles to the support are at most three times as many as
the points where the Laplacian is not zero.
-/
import RigidityZeroSets.PathCountSites
import RigidityZeroSets.PathCountSigns
import RigidityZeroSets.PathCountFromSets
import RigidityZeroSets.PathCountAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RigidityZeroSets

theorem pathCount_holds : PathCount :=
  pathCountOfParts_holds farSites_holds firstHit_holds signFamily_holds countFromSets_holds

end RigidityZeroSets

#print axioms RigidityZeroSets.pathCount_holds
