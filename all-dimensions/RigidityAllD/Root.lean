/- All the steps together give `MainTheorem`. A step that uses others takes them as premises, so the
order of the proof is checked here too. -/
import RigidityAllD.RootA
import RigidityAllD.RootB
import RigidityAllD.RootC

namespace RigidityAllD

theorem all_of_pieces
    -- from the Carleman estimate on the cluster to the theorem
    (duality : Duality) (sourceBound : SourceBound) (smallSolutions : SmallSolutionsPiece)
    (ballCount : BallCount) (densityFromCount : DensityFromCount) (coreAssembly : CoreAssembly)
    (heatAS : HeatAS) (densityAS : DensityAS) (assembly : Assembly)
    -- the continuum Carleman lemma
    (linAlg : PLinAlg) (qBounds : PQBounds) (identity1 : PIdentity1) (identity2 : PIdentity2)
    (integrated : PIdentity1 → PIntegrated)
    (carlemanLemma : PLinAlg → PQBounds → PIdentity2 → PIntegrated → CarlemanLemma)
    -- the weight and the localized estimate
    (well : PWell) (wellHess : PWellHess) (radius : PRadius) (phiLocal : PWell → PPhiLocal)
    (phiBounds : PWell → PRadius → PPhiLocal → PPhiBounds)
    (params : PWell → PWellHess → PRadius → PPhiLocal → PParams)
    (shifted : PParams → PPhiBounds → PShifted) (geometry : PPhiLocal → PWell → PGeometry)
    (regular : PRegular) (cutoffs : PCut) (localStep : PLocal)
    -- from the continuum to the cluster
    (semigroup : SemigroupPiece) (schur : SchurPiece) (gaussSums : GaussSumsPiece)
    (gaussDeriv : GaussDerivPiece) (avgKernel : GaussDerivPiece → AvgKernelPiece)
    (davies : SemigroupPiece → DaviesPiece) (heatErr : SchurPiece → GaussSumsPiece → HeatErr)
    (sampling : SchurPiece → GaussSumsPiece → AvgKernelPiece → Sampling)
    (flow : SemigroupPiece → DaviesPiece → Flow)
    (values : SemigroupPiece → AvgKernelPiece → HeatErr → Flow → Values)
    (samples : SemigroupPiece → AvgKernelPiece → HeatErr → Flow → Samples)
    (cubeValues : CubeValues) (cubeLaplace : CubeLaplace)
    (perScale : Sampling → Values → Samples → CubeValues → CubeLaplace → PerScalePiece)
    (sumPiece : SumPiece) : MainTheorem := by
  have hL := phiLocal well
  have hS := shifted (params well wellHess radius hL) (phiBounds well radius hL)
  have hK := carlemanLemma linAlg qBounds identity2 (integrated identity1)
  have hB : ContinuumSide := rootB hK hS (geometry hL well) regular cutoffs localStep
  have hA := avgKernel gaussDeriv
  have hE := heatErr schur gaussSums
  have hF := flow semigroup (davies semigroup)
  have hC : DiscreteFromContinuum := discreteFromContinuum_of
    (perScale (sampling schur gaussSums hA) (values semigroup hA hE hF)
      (samples semigroup hA hE hF) cubeValues cubeLaplace) sumPiece
  exact mainTheorem_of_pieces hB hC duality sourceBound smallSolutions ballCount densityFromCount
    coreAssembly heatAS densityAS assembly

end RigidityAllD

#print axioms RigidityAllD.all_of_pieces
