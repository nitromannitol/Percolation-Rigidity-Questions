import RapidDecay.Root
import RapidDecay.RootMoments
import RapidDecay.RootRare
import RapidDecay.LibraryInputs
import RapidDecay.PotentialUnique
import RapidDecay.FiniteOrthogonal
import RapidDecay.SameVertices
import RapidDecay.PlaneAfterFlip
import RapidDecay.FlipStable
import RapidDecay.FlipLemma
import RapidDecay.ScalesSmallHolds
import RapidDecay.InterpCount
import RapidDecay.PathCount
import RapidDecay.FlipBlocked
import RapidDecay.GreenAtInfinity
import RapidDecay.Expansion
import RapidDecay.JointDensity
import RapidDecay.NullDirection
import RapidDecay.RegularAll
import RapidDecay.CellDensity
import RapidDecay.BlockedMeasurable
import RapidDecay.BadEventMeasurable
import RapidDecay.DegreeOneDense
import RapidDecay.OrthogonalOfSmall
import RapidDecay.GradientApprox

/-!
# The final theorem

Every piece is proved in the imported files. This file puts them together.
-/

namespace RigidityDecay

open LatticeProb.Percolation

/-- All pieces hold, for every dimension `d ≥ 3` and every density between the critical one and `1`. -/
theorem allPieces_holds (d : ℕ) [NeZero d] (hd : 3 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    AllPieces d p := by
  have hUC := uniqueCluster_holds d p hpc
  have hPE := potentialExists_holds d hd p hpc hp1
  have hPI := planeInput_holds d hd p hpc hp1
  have hmom : OrthogonalNull d p :=
    orthogonalNull_of_pieces d p ((criticalProbability_nonneg d).trans_lt hpc) hp1 hUC hPE hPI
      { scales := scalesSmall_holds d hd p hpc hp1
        interp := InterpCount_holds d hd
        path := PathCount_holds d hd
        flipBlocked := FlipBlocked_holds d hd
        measurable := BlockedMeasurable_holds d hd p hpc hp1 }
  obtain ⟨h1, h2, h3, h4⟩ := rare_of_pieces hd
    { unique := hUC
      potential := hPE
      planes := hPI
      potentialUnique := potentialUnique_holds d
      moments := hmom
      green := greenAtInfinity_holds d hd p hpc hp1
      regular := RegularAll_holds d hd p hpc hp1
      expansion := expansion_holds d hd
      gradient := GradientApprox_holds d hd
      cellDensity := CellDensity_holds d hd p hpc hp1
      jointDensity := JointDensity_holds d hd
      nullDirection := NullDirection_holds d hd
      small := orthogonalOfSmall_holds d hd : RarePieces d p }
  exact
    { unique := hUC
      potential := hPE
      planes := hPI
      zero := orderZeroConst_holds d hd p hpc hp1
      flip := flipStable d p hpc hp1
      potentialUnique := potentialUnique_holds d
      finiteOrthogonal := finiteOrthogonal_holds d
      sameVertices := sameVertices_holds d
      planeAfterFlip := planeAfterFlip_holds d
      decay := h3
      orthogonal := h2
      flipLemma := flipLemma d p hpc hp1
      measurable := BadEventMeasurable_holds d hd p hpc hp1
      moments := hmom
      rare := h1
      planeEdges := h4
      degreeOne := degreeOneDense_holds d hd p hpc hp1 }

/-- **The final theorem.** The only hypotheses are `d ≥ 3` and that the density lies strictly between
the critical one and `1`; they are part of the statement. -/
theorem rapidDecayResult_holds : RapidDecayResult :=
  rapidDecayResult_of fun d _ hd p hpc hp1 => allPieces_holds d hd p hpc hp1

end RigidityDecay
