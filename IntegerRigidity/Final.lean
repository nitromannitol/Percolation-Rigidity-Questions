/-
Integer-valued harmonic functions on the supercritical percolation cluster.

The theorem `integerRigidity_of_elementary` is the statement `IntegerRigidityTheorem` given the
eight elementary pieces of `MultiplePiece` and the piece `SupplyPiece` of the elementary supply of
primes. Every other piece of the assembly in `Root.lean` is put in.
-/
import IntegerRigidity.AngleCover
import IntegerRigidity.AnnulusConnected
import IntegerRigidity.AverageBound
import IntegerRigidity.BadTranslation
import IntegerRigidity.BoxProof
import IntegerRigidity.BoxRoot
import IntegerRigidity.BridgeAsm
import IntegerRigidity.BridgeBoxAsm
import IntegerRigidity.BridgeCubePath
import IntegerRigidity.BridgeCubes
import IntegerRigidity.BridgeCut
import IntegerRigidity.BridgeDigits
import IntegerRigidity.BridgeDisjoint
import IntegerRigidity.BridgeDivisibility
import IntegerRigidity.BridgeEmbed
import IntegerRigidity.BridgeGeometry
import IntegerRigidity.BridgeLadder
import IntegerRigidity.BridgeWheatstone
import IntegerRigidity.BridgeNetwork
import IntegerRigidity.BridgeOuter
import IntegerRigidity.BridgePaths
import IntegerRigidity.ChangedBond
import IntegerRigidity.ClusterCompare
import IntegerRigidity.ColumnSymmetry
import IntegerRigidity.CountBound
import IntegerRigidity.CutBox
import IntegerRigidity.CutD
import IntegerRigidity.CutR
import IntegerRigidity.CutRc3
import IntegerRigidity.CutRc3Root
import IntegerRigidity.CutT
import IntegerRigidity.DRoot
import IntegerRigidity.DimensionBound
import IntegerRigidity.DipoleAsymptotics
import IntegerRigidity.DipoleColumns
import IntegerRigidity.DipoleFacts
import IntegerRigidity.EdgeSelection
import IntegerRigidity.EnergyLower
import IntegerRigidity.EventsMeasurable
import IntegerRigidity.FaceToMid
import IntegerRigidity.GradField
import IntegerRigidity.IndependenceOuter
import IntegerRigidity.IndependentCount
import IntegerRigidity.InsertPath
import IntegerRigidity.Lemma41
import IntegerRigidity.Lemma51
import IntegerRigidity.Lemma53
import IntegerRigidity.LocalApprox
import IntegerRigidity.LocalCoordinates
import IntegerRigidity.LocalEvents
import IntegerRigidity.MinimalScaleTail
import IntegerRigidity.OuterGood
import IntegerRigidity.Pairing
import IntegerRigidity.MultipleContinuant
import IntegerRigidity.MultipleCross
import IntegerRigidity.MultipleDefs
import IntegerRigidity.MultiplePigeon
import IntegerRigidity.MultipleRoot
import IntegerRigidity.MultipleStatement
import IntegerRigidity.Plane
import IntegerRigidity.Profile
import IntegerRigidity.RRoot
import IntegerRigidity.Rc3Proof
import IntegerRigidity.RcOne
import IntegerRigidity.RcTwo
import IntegerRigidity.Root
import IntegerRigidity.SectorChoice
import IntegerRigidity.Span
import IntegerRigidity.StepOne
import IntegerRigidity.SupplyStatement
import IntegerRigidity.TBlocks
import IntegerRigidity.TBridge
import IntegerRigidity.TCount
import IntegerRigidity.TExplore
import IntegerRigidity.TPath
import IntegerRigidity.TReduced
import IntegerRigidity.TRoot
import IntegerRigidity.ToggleEdge
import IntegerRigidity.Torsion
import IntegerRigidity.TraceDimension
import IntegerRigidity.TransferAll
import IntegerRigidity.TransferOuter
import IntegerRigidity.Translate

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntegerRigidity

open LatticeProb LatticeProb.Percolation
open IntegerRigidity.CutD IntegerRigidity.CutR IntegerRigidity.CutT BridgeCut BridgePaths
open IntegerRigidity.CutBox IntegerRigidity.CutRc3

/-- The transfer piece, with no hypothesis. -/
theorem transferPiece_holds (d : ℕ) [NeZero d] (hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) : TransferPiece d p :=
  transfer_holds d hd p hpc hp1

/-- The radius piece, with no hypothesis. -/
theorem radiusPiece_holds (d : ℕ) [NeZero d] (hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) : RadiusPiece d p :=
  radiusPiece_of_parts changedBond_holds dipoleFacts_holds gradField_holds columnSymmetry_holds
    minimalScaleTail_holds profileCalculus_holds dipoleColumns_holds dipoleAsymptotics_holds
    localCoordinates_holds localApprox_holds lemma51_holds twoScale_holds lemma52_holds
    lemma52Measurable_holds angleCover_holds sectorChoice_holds localEvents_holds
    independentCount_holds lemma53_holds edgeSelection_holds toggleEdge_holds step1_holds
    dimensionBoundPiece_holds traceDimension_holds countBound_holds eventsMeasurable_holds
    averageBound_holds badTranslation_holds d p ⟨hd, hpc, hp1⟩

/-- The density piece, with no hypothesis. -/
theorem densityPiece_holds (d : ℕ) [NeZero d] (hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) : DensityPiece d p :=
  densityPiece_of_parts transferOuter_holds outerGood_holds clusterCompare_holds potential_holds
    lemma41_holds energyLower_holds annulusConnected_holds faceToMid_holds insertPath_holds
    independenceOuter_holds d hd p hpc hp1

/-- The bridge piece, with no hypothesis. -/
theorem bridgePiece_holds (d : ℕ) (hd : 2 ≤ d) :
    BridgePiece d :=
  bridgePiece_of_parts d hd digitsPart_holds ladderPart_holds
    wheatstonePart_holds divisibilityPart_holds (networkPart_holds d)
    (rungCombPart d) (centralPart d) (cubeStraightPart d) (cubeOrthPart d) (cubeInPlanePart d)
    (cubeLastPart d) (cubePathPart d) (outerPart d) (disjointPart d) (boxAssemblyPart d)
    (assemblyPart d)

/-- Integer-valued harmonic functions on the supercritical percolation cluster, given the supply
of primes. -/
theorem integerRigidity_of_supply (hM : MultiplePiece) (hQ : SupplyPiece) :
    IntegerRigidityTheorem :=
  integerRigidity_of_pieces
    (fun d hd => bridgePiece_holds d hd)
    (fun d hd => hQ hM d hd)
    (fun d _ hd p hpc hp1 => transferPiece_holds d hd p hpc hp1)
    (fun d _ hd p hpc hp1 => densityPiece_holds d hd p hpc hp1)
    (fun d _ hd p hpc hp1 => radiusPiece_holds d hd p hpc hp1)
    spanPiece_holds
    (fun hH d _ => pairingPiece_holds hH d)
    (fun d _ => torsionPiece_holds d)
    (fun d _ hd p hpc hp1 => planePiece_holds d hd p hpc hp1)

/-- The same from the elementary pieces of Theorem 3.A and the supply piece for Lemma 3.2. -/
theorem integerRigidity_of_elementary (hrev : Supply.ReversalPiece) (hzero : Supply.ZeroPiece)
    (hmerge : Supply.MergePiece) (hcomp : Supply.ComplementPiece) (hshift : Supply.ShiftPiece)
    (hpig : Supply.PigeonPiece) (hsize : Supply.SizePiece) (hmem : Supply.MemPiece)
    (hQ : SupplyPiece) : IntegerRigidityTheorem :=
  integerRigidity_of_supply
    (Supply.multiplePiece_of_elementary hrev hzero hmerge hcomp hshift hpig hsize hmem) hQ

end IntegerRigidity
