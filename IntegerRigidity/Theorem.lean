/-
Integer-valued harmonic functions on the percolation cluster: the theorem, with no hypothesis.

`integerRigidity` is `IntegerRigidityTheorem` of `Statements.lean`: every piece of the assembly in
`Final.lean` is proved.
-/
import IntegerRigidity.Final
import IntegerRigidity.MultipleContinuantProof
import IntegerRigidity.MultipleCrossProof
import IntegerRigidity.MultiplePigeonProof
import IntegerRigidity.SupplyProof

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntegerRigidity

/-- For `d ≥ 2` and `p` above the critical probability, with `p < 1`, the integer-valued harmonic
functions on the percolation cluster are rigid, in the sense of `IntegerRigidityAt`. -/
theorem integerRigidity : IntegerRigidityTheorem :=
  integerRigidity_of_elementary Supply.reversalPiece_holds Supply.zeroPiece_holds
    Supply.mergePiece_holds Supply.complementPiece_holds Supply.shiftPiece_holds
    Supply.pigeonPiece_holds Supply.sizePiece_holds Supply.memPiece_holds supplyPiece_holds

end IntegerRigidity
