/-
`BoundaryConnected`, from the three sub-statements of `Boundary` and the spanning of even sets by
unit squares.
-/
import RigidityZeroSets.Boundary
import RigidityZeroSets.SquaresSpan

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RigidityZeroSets

theorem boundaryConnected_holds : BoundaryConnected :=
  boundaryConnectedOfParts_holds squareBoundaryEven_holds squareEdgesAdj_holds
    crossingCycle_holds

end RigidityZeroSets

#print axioms RigidityZeroSets.boundaryConnected_holds
