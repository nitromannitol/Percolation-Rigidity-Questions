/-
The embedding of the folded bridge in dimension at least two, with no remaining hypothesis about
its geometry. This is a part of the proof of the bridge piece; the algebraic parts and the network
part are separate.
-/
import IntegerRigidity.BridgeGeometry
import IntegerRigidity.BridgeCubePath
import IntegerRigidity.BridgeBoxAsm
import IntegerRigidity.BridgeAsm
import IntegerRigidity.BridgeDisjoint
import IntegerRigidity.BridgeOuter

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BridgePaths

open IntegerRigidity BridgeCut LatticeProb.Percolation

theorem embeddingPart (d : ℕ) (hd : 2 ≤ d) : EmbeddingPart d :=
  assemblyPart d hd (centralPart d)
    (boxAssemblyPart d hd (rungCombPart d) (cubeStraightPart d) (cubeOrthPart d)
      (cubeInPlanePart d) (cubeLastPart d) (cubePathPart d))
    (outerPart d) (disjointPart d)

end BridgePaths
