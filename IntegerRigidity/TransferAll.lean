import IntegerRigidity.TBlocks
import IntegerRigidity.TBridge
import IntegerRigidity.TCount
import IntegerRigidity.TExplore
import IntegerRigidity.TPath
import IntegerRigidity.TReduced
import IntegerRigidity.TRoot

/-!
The transfer piece, from its parts. The result concerns Problem 1.4, and
this piece is one step of it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntegerRigidity.CutT

theorem transfer_holds : TransferConclusion :=
  assembly_holds pathCurrent_holds (innerEnd_holds pathCurrent_holds) bothInner_holds
    bridgeGadget_holds (etaGadget_holds pathCurrent_holds)
    (nullAssembly_holds forced_holds witness_holds reach_holds rank_holds block_holds
      localSpace_holds (count_holds exploration_holds) stationary_holds limit_holds)

end IntegerRigidity.CutT
