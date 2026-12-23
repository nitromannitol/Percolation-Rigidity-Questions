/- The estimate at one scale and the sum over the scales are enough for `DiscreteFromContinuum`. -/
import RigidityAllD.StatementsC

namespace RigidityAllD

theorem discreteFromContinuum_of (h₁ : PerScalePiece) (h₂ : SumPiece) : DiscreteFromContinuum :=
  fun d hd P hP _ hR hL => h₂ d hd P (h₁ d hd P hP hR hL)

end RigidityAllD
