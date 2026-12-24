/-
Bond percolation on `ℤ^d`, the infinite cluster, its Laplacian and the corrected planes, with Mathlib only. The definitions are those of the
library Lattice-Probability, commit 7512f4fbbc3e3d3ecf3e1af8a450ca7f4f082069, under the namespace
`IntegerRigidityAudit`; the file of each is named above it. The short proofs inside definitions are written anew.
`Solution.lean` checks that these definitions are the ones of the library.
-/
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace IntegerRigidityAudit

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

/-! ### The lattice: `LatticeProb/Site.lean`, `LatticeProb/Prob/Percolation/LatticeBondModel.lean` -/

/-- Integer-coordinate vertices of the lattice (`Site`, `Vertex`). -/
abbrev Vertex (d : ℕ) := Fin d → ℤ

/-- The unit vector in direction `i` (`unit`). -/
def unit {d : ℕ} (i : Fin d) : Vertex d := Pi.single i 1

/-- The nearest-neighbour lattice on `ℤ^d` (`lattice`, `nearestNeighborGraph`). -/
def lattice (d : ℕ) : SimpleGraph (Vertex d) where
  Adj x y := ∃ i : Fin d, y = x + unit i ∨ x = y + unit i
  symm := ⟨fun _ _ h => h.imp fun _ hi => hi.symm⟩
  loopless := ⟨fun x h => by
    obtain ⟨i, hi | hi⟩ := h <;>
    · have := congrFun hi i
      simp [unit] at this⟩

/-- Unordered nearest-neighbor bonds (`Bond`). -/
abbrev Bond (d : ℕ) :=
  {e : Sym2 (Vertex d) // ∃ x y : Vertex d, e = s(x, y) ∧ (∑ i, |x i - y i|) = 1}

/-- An open or closed status of every bond (`Configuration`). -/
abbrev Configuration (d : ℕ) := Bond d → Bool

variable {d : ℕ}

/-- The bond between two adjacent vertices (`bondOfAdjacent`). -/
def bondOfAdjacent {x y : Vertex d} (h : (lattice d).Adj x y) : Bond d :=
  ⟨s(x, y), x, y, rfl, by
    obtain ⟨i, rfl | rfl⟩ := h <;> simp [unit, Pi.single_apply, apply_ite abs]⟩

/-! ### The law and the open graph: `LatticeBondProbability.lean`, `LatticeBondGraph.lean` -/

/-- Each bond is open with probability `p`, independently (`latticeBondLaw`). -/
def latticeBondLaw (d : ℕ) (p : unitInterval) : Measure (Configuration d) :=
  Measure.infinitePi (fun _ : Bond d => bernoulliMeasure true false p)

/-- The graph of the open bonds (`openGraph`). -/
def openGraph (ω : Configuration d) : SimpleGraph (Vertex d) where
  Adj x y := ∃ h : (lattice d).Adj x y, ω (bondOfAdjacent h) = true
  symm := ⟨fun x y ⟨h, ho⟩ => ⟨h.symm, by
    have : bondOfAdjacent h.symm = bondOfAdjacent h := Subtype.ext Sym2.eq_swap
    rw [this]; exact ho⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h.ne rfl⟩

/-- Every vertex has finitely many open neighbours (`openGraphLocallyFinite`). -/
instance openGraphLocallyFinite (ω : Configuration d) : (openGraph ω).LocallyFinite :=
  fun x => Set.Finite.fintype <| by
    refine ((Set.finite_range fun i : Fin d => x + unit i).union
      (Set.finite_range fun i : Fin d => x - unit i)).subset ?_
    rintro y ⟨⟨i, h | h⟩, _⟩
    · exact Or.inl ⟨i, h.symm⟩
    · exact Or.inr ⟨i, by rw [h]; simp⟩

/-- Connected components of the open graph (`OpenComponent`). -/
abbrev OpenComponent (ω : Configuration d) := (openGraph ω).ConnectedComponent

/-- There is exactly one infinite open component (`HasUniqueInfiniteOpenComponent`). -/
def HasUniqueInfiniteOpenComponent (ω : Configuration d) : Prop :=
  ∃! C : OpenComponent ω, C.supp.Infinite

/-- That component (`uniqueInfiniteComponent`, `LatticeUniqueCluster.lean`). -/
def uniqueInfiniteComponent {ω : Configuration d} (h : HasUniqueInfiniteOpenComponent ω) :
    OpenComponent ω := h.exists.choose

/-! ### The critical probability: `LatticeBondInfiniteEvent.lean`, `LatticeBondCritical.lean` -/

/-- The component of `x` is infinite (`infiniteComponentEvent`). -/
def infiniteComponentEvent (x : Vertex d) : Set (Configuration d) :=
  {ω | ((openGraph ω).connectedComponentMk x).supp.Infinite}

/-- The probability that the component of the origin is infinite (`theta`). -/
def theta (d : ℕ) (p : unitInterval) : ℝ :=
  (latticeBondLaw d p).real (infiniteComponentEvent 0)

/-- The infimum of the parameters with positive `theta` (`criticalProbability`). -/
def criticalProbability (d : ℕ) [NeZero d] : ℝ :=
  sInf {q : ℝ | ∃ p : unitInterval, (p : ℝ) = q ∧ 0 < theta d p}

/-! ### The Laplacian of a component: `LatticeBondGraph.lean` -/

/-- The graph on the vertices of a component (`componentGraph`). -/
abbrev componentGraph {ω : Configuration d} (C : OpenComponent ω) := C.toSimpleGraph

/-- Neighbours in the component are neighbours in the open graph (`componentNeighborEmbedding`). -/
def componentNeighborEmbedding {ω : Configuration d} (C : OpenComponent ω) (x : C) :
    (componentGraph C).neighborSet x ↪ (openGraph ω).neighborSet x.val where
  toFun y := ⟨y.val.val, y.property⟩
  inj' _ _ h := Subtype.ext <| Subtype.ext <|
    congrArg (fun t : (openGraph ω).neighborSet x.val => t.val) h

/-- (`componentGraphLocallyFinite`) -/
instance componentGraphLocallyFinite {ω : Configuration d} (C : OpenComponent ω) :
    (componentGraph C).LocallyFinite := fun x =>
  Fintype.ofInjective (componentNeighborEmbedding C x) (componentNeighborEmbedding C x).injective

/-- `Δu(x)`, the sum of `u y - u x` over the open neighbours `y` of `x` (`componentLaplacian`). -/
def componentLaplacian {ω : Configuration d} (C : OpenComponent ω) (u : C → ℝ) (x : C) : ℝ :=
  ∑ y ∈ (componentGraph C).neighborFinset x, (u y - u x)

/-! ### The Euclidean norm: `LatticeClusterBall.lean` -/

/-- The inclusion of `ℤ^d` into Euclidean space (`latticeEuclideanEmbedding`). -/
def latticeEuclideanEmbedding : Vertex d ↪ EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (fun i => (x i : ℝ))
  inj' x y h := by
    funext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i) h
    change (x i : ℝ) = (y i : ℝ) at hi
    exact_mod_cast hi

/-- Euclidean balls contain finitely many lattice points (`finite_latticeEuclideanBall`). -/
theorem finite_latticeEuclideanBall (z : Vertex d) (r : ℝ) :
    {x : Vertex d | dist (latticeEuclideanEmbedding x) (latticeEuclideanEmbedding z) < r}.Finite := by
  refine (Set.Finite.pi' fun i : Fin d => Set.finite_Icc (z i - ⌈r⌉) (z i + ⌈r⌉)).subset fun x hx i => ?_
  have hi := PiLp.norm_apply_le (latticeEuclideanEmbedding x - latticeEuclideanEmbedding z) i
  change |(x i : ℝ) - (z i : ℝ)| ≤ ‖latticeEuclideanEmbedding x - latticeEuclideanEmbedding z‖ at hi
  have hb : |(x i : ℝ) - (z i : ℝ)| ≤ (⌈r⌉ : ℝ) :=
    (hi.trans_lt (show ‖latticeEuclideanEmbedding x - latticeEuclideanEmbedding z‖ < r from hx)).le.trans
      (Int.le_ceil r)
  obtain ⟨hl, hu⟩ := abs_le.mp hb
  constructor
  · exact_mod_cast (by linarith : (z i : ℝ) - (⌈r⌉ : ℝ) ≤ (x i : ℝ))
  · exact_mod_cast (by linarith : (x i : ℝ) ≤ (z i : ℝ) + (⌈r⌉ : ℝ))

/-- A component meets a Euclidean ball in a finite set (`finite_componentEuclideanBall`). -/
theorem finite_componentEuclideanBall {ω : Configuration d} (C : OpenComponent ω) (z : Vertex d) (r : ℝ) :
    {x : C | dist (latticeEuclideanEmbedding x.val) (latticeEuclideanEmbedding z) < r}.Finite :=
  (finite_latticeEuclideanBall z r).preimage Subtype.val_injective.injOn

/-- The vertices of the component in the ball (`componentEuclideanBall`). -/
def componentEuclideanBall {ω : Configuration d} (C : OpenComponent ω) (z : Vertex d) (r : ℝ) : Finset C :=
  (finite_componentEuclideanBall C z r).toFinset

/-! ### Corrected planes: `LatticeClusterL2.lean`, `LatticeHarmonicGrowth.lean`,
`CorrectedPlaneCharacterization.lean` -/

/-- The normalized `L²` norm on the ball (`componentBallL2`). -/
def componentBallL2 {ω : Configuration d} (C : OpenComponent ω) (z : Vertex d) (r : ℝ) (u : C → ℝ) : ℝ :=
  Real.sqrt ((∑ x ∈ componentEuclideanBall C z r, (u x) ^ 2) / ((componentEuclideanBall C z r).card : ℝ))

/-- Growth slower than `R ^ (k + 1)` (`componentL2Subpolynomial`). -/
def componentL2Subpolynomial {ω : Configuration d} (C : OpenComponent ω) (k : ℕ) (u : C → ℝ) : Prop :=
  Tendsto (fun R : ℝ => (R ^ (k + 1))⁻¹ * componentBallL2 C 0 R u) atTop (nhds 0)

/-- The linear function of slope `p` (`componentSlope`). -/
def componentSlope {ω : Configuration d} (C : OpenComponent ω) (p : Fin d → ℝ) (x : C) : ℝ :=
  ∑ i, p i * (x.val i : ℝ)

/-- `u` differs from the linear function by less than `ε R` on the ball of radius `R`, for all large `R`
(`componentSlopeAsymptotics`). -/
def componentSlopeAsymptotics {ω : Configuration d} (C : OpenComponent ω) (p : Fin d → ℝ) (u : C → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
    ∀ x ∈ componentEuclideanBall C 0 R, |u x - componentSlope C p x| ≤ ε * R

/-- A harmonic function of at most linear growth with slope `p` at infinity (`IsCorrectedPlane`). The library
writes the first part as membership in the space `harmonicGrowthSpace C 1`. -/
def IsCorrectedPlane {ω : Configuration d} (C : OpenComponent ω) (p : Fin d → ℝ) (u : C → ℝ) : Prop :=
  ((∀ x, componentLaplacian C u x = 0) ∧ componentL2Subpolynomial C 1 u) ∧ componentSlopeAsymptotics C p u

end IntegerRigidityAudit
