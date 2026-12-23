/- The Carleman estimate on the cluster gives the theorem: the steps of this argument, with
`ContinuumSide` and `DiscreteFromContinuum`, are enough for `MainTheorem`. -/
import RigidityAllD.StatementsA

namespace RigidityAllD

theorem mainTheorem_of_pieces
    (hB : ContinuumSide) (hC : DiscreteFromContinuum)
    (a1 : Duality) (a2 : SourceBound) (a3 : SmallSolutionsPiece) (a4 : BallCount)
    (a5 : DensityFromCount) (a6 : CoreAssembly) (a7 : HeatAS) (a8 : DensityAS)
    (a9 : Assembly) : MainTheorem := by
  have hcar : CarlemanSide := fun d hd => by
    obtain ⟨P, h1, h2, h3, h4⟩ := hB d hd
    exact ⟨P, h1, h2, hC d hd P h1 h2 h3 h4⟩
  exact a9 hcar (a6 (fun d hd P hP hG hc => a3 a1 a2 d hd P hP hG hc) a4 a5) a7 a8

end RigidityAllD
