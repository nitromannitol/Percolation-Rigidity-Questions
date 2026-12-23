/- The main theorem. All the steps are proved, so `MainTheorem` holds: its three hypotheses are part
of its statement, and nothing else is assumed. -/
import RigidityAllD.Root
import RigidityAllD.Assembly
import RigidityAllD.AvgKernel
import RigidityAllD.BallCount
import RigidityAllD.CarlemanLemma
import RigidityAllD.CoreAssembly
import RigidityAllD.CriticalBelowOne
import RigidityAllD.CubeLaplace
import RigidityAllD.CubeValues
import RigidityAllD.DaviesPiece
import RigidityAllD.DensityAS
import RigidityAllD.DensityFromCount
import RigidityAllD.Duality
import RigidityAllD.Flow
import RigidityAllD.GaussDeriv
import RigidityAllD.GaussSums
import RigidityAllD.HeatAS
import RigidityAllD.HeatErr
import RigidityAllD.PCut
import RigidityAllD.PGeometry
import RigidityAllD.PIdentity1
import RigidityAllD.PIdentity2
import RigidityAllD.PIntegrated
import RigidityAllD.PLinAlg
import RigidityAllD.PLocal
import RigidityAllD.PParams
import RigidityAllD.PPhiBounds
import RigidityAllD.PPhiLocal
import RigidityAllD.PQBounds
import RigidityAllD.PRadius
import RigidityAllD.PRegular
import RigidityAllD.PShifted
import RigidityAllD.PWell
import RigidityAllD.PWellHess
import RigidityAllD.PerScale
import RigidityAllD.Samples
import RigidityAllD.Sampling
import RigidityAllD.Schur
import RigidityAllD.SemigroupPiece
import RigidityAllD.SmallSolutions
import RigidityAllD.SourceBound
import RigidityAllD.SumPiece
import RigidityAllD.Values

namespace RigidityAllD

theorem mainTheorem : MainTheorem :=
  all_of_pieces
    -- from the Carleman estimate on the cluster to the theorem
    duality sourceBound smallSolutions_of ballCount densityFromCount coreAssembly_of heatAS densityAS assembly_of
    -- the continuum Carleman lemma
    linAlg qBounds identity1 identity2 integrated_of carlemanLemma_of
    -- the weight and the localized estimate
    pWell pWellHess pRadius pPhiLocal_of pPhiBounds_of pParams_of pShifted_of pGeometry_of regular cutoffs localStep
    -- from the continuum to the cluster
    semigroup schur gaussSums gaussDeriv avgKernel_of davies_of heatErr_of sampling_of flow_of values_of samples_of
    cubeValues cubeLaplace perScale_of sumPiece

end RigidityAllD

#print axioms RigidityAllD.mainTheorem
#print axioms RigidityAllD.criticalProbability_lt_one
