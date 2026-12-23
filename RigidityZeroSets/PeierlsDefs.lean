import RigidityZeroSets.Pieces
import PercolationClusterHomogenization.Percolation.SlabFreshBonds
/-
The parts into which Step 1 (`Step1`) is divided, as statements. A piece of the answer to the
planar case of Problem 1.7 of Bou-Rabee, Cooperman and Dario: in dimension two the printed
statement is false.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical
open MeasureTheory ProbabilityTheory

namespace RigidityZeroSets

open LatticeProb.Percolation Rigidity.External Rigidity.Percolation

/-- The bonds with both end points in the square `B_i` of radius `10 K`. -/
def tileBonds (K : ℕ) (i : Vertex 2) : Set (Bond 2) :=
  {b | ∀ a ∈ b.1, a ∈ cubeAt (tileCentre K i) (10 * K)}

/-! ## The probability of a bad tile -/

/-- **B3a.** A tile is bad with probability as small as wanted, uniformly in the tile. -/
def BadTileSmall : Prop :=
  WellConnectedInputTwo → GoodOfWellConnected →
    ∀ p : unitInterval, criticalProbability 2 < (p : ℝ) → (p : ℝ) < 1 →
      ∀ ε : ℝ, 0 < ε → ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ 0 < K ∧ 4 ∣ K ∧
        ∀ i : Vertex 2, latticeBondLaw 2 p {ω | ¬ GoodTile ω K i} ≤ ENNReal.ofReal ε

/-! ## Independence of far tiles -/

/-- **B3b.** Whether a tile is good depends only on the bonds in its square. -/
def GoodTileLocal : Prop :=
  ∀ (K : ℕ) (i : Vertex 2),
    MeasurableSet[bondSigma (tileBonds K i)] {ω : Configuration 2 | GoodTile ω K i}

/-- **B3c.** Tiles more than 20 apart are bad independently. -/
def BadTilesProduct : Prop :=
  GoodTileLocal → ∀ (p : unitInterval) (K : ℕ), 0 < K → ∀ T : Finset (Vertex 2),
    (∀ i ∈ T, ∀ i' ∈ T, i ≠ i' → 20 < linf i i') →
    latticeBondLaw 2 p (⋂ i ∈ T, {ω | ¬ GoodTile ω K i})
      = ∏ i ∈ T, latticeBondLaw 2 p {ω | ¬ GoodTile ω K i}

/-! ## The combinatorics of one contour -/

/-- The tiles which border a set of coarse edges. -/
def tilesOf (Γ : Finset (Sym2 (Vertex 2))) : Finset (Vertex 2) :=
  Γ.biUnion Sym2.toFinset

/-- **B3d.** One of the 625 residue classes modulo 25 carries its share of a set of tiles. -/
def ResidueClass : Prop :=
  ∀ T : Finset (Vertex 2), ∃ T' ⊆ T, T.card ≤ 625 * T'.card ∧
    ∀ i ∈ T', ∀ i' ∈ T', i ≠ i' → 20 < linf i i'

/-- **B3e.** If fewer than half of the edges border two good tiles, many tiles are bad. -/
def ManyBadTiles : Prop :=
  ∀ (Γ : Finset (Sym2 (Vertex 2))) (good : Vertex 2 → Prop),
    (↑Γ : Set (Sym2 (Vertex 2))) ⊆ grid.edgeSet →
    2 * (Γ.filter fun g => ∀ i ∈ g, good i).card < Γ.card →
    (tilesOf Γ).card ≤ 2 * Γ.card ∧
      Γ.card ≤ 8 * ((tilesOf Γ).filter fun i => ¬ good i).card

/-- **B3f.** The probability that a given contour fails: the union over the sets of tiles. -/
def OneContourBound : Prop :=
  GoodTileLocal → BadTilesProduct → ResidueClass → ManyBadTiles →
    ∀ (p : unitInterval) (K : ℕ), 0 < K → ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      (∀ i : Vertex 2,
        latticeBondLaw 2 p {ω | ¬ GoodTile ω K i} ≤ ENNReal.ofReal (r ^ 5000)) →
      ∀ Γ : Finset (Sym2 (Vertex 2)), (↑Γ : Set (Sym2 (Vertex 2))) ⊆ grid.edgeSet →
        latticeBondLaw 2 p
            {ω | 2 * (Γ.filter fun g => ∀ i ∈ g, GoodTile ω K i).card < Γ.card}
          ≤ ENNReal.ofReal ((4 * r) ^ Γ.card)

/-! ## Counting contours -/

/-- **B3g.** The coarse graph has bounded degree. The `LocallyFinite` instance which `B2` asks
for is built from this. -/
def CoarseGraphBounded : Prop :=
  ∃ Δ : ℕ, ∀ g : Sym2 (Vertex 2), ∃ N : Finset (Sym2 (Vertex 2)), N.card ≤ Δ ∧
    ∀ g', coarseGraph.Adj g g' → g' ∈ N

/-- **B3h.** At most `C s^2` coarse edges have an end point within `30 s` of the origin. -/
def StartEdgesCount : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∃ E : Finset (Sym2 (Vertex 2)), E.card ≤ 20000 * s ^ 2 ∧
    ∀ g ∈ grid.edgeSet, (∃ i ∈ g, linf 0 i ≤ 30 * (s : ℤ)) → g ∈ E

/-- **B3i.** The number of contours of size `s` near the origin. -/
def ContoursOfSize : Prop :=
  CoarseGraphBounded → StartEdgesCount → ConnectedSetCount →
    ∃ C C₀ : ℕ, ∀ s : ℕ, 1 ≤ s → ∃ 𝒢 : Finset (Finset (Sym2 (Vertex 2))),
      𝒢.card ≤ C * s ^ 2 * C₀ ^ s ∧
      ∀ Γ : Finset (Sym2 (Vertex 2)), Γ.card = s →
        (↑Γ : Set (Sym2 (Vertex 2))) ⊆ grid.edgeSet →
        (coarseGraph.induce (↑Γ : Set (Sym2 (Vertex 2)))).Connected →
        (∃ g ∈ Γ, ∃ i ∈ g, linf 0 i ≤ 30 * (s : ℤ)) → Γ ∈ 𝒢

/-! ## The end -/

/-- **B3j.** The choice `r = 1 / (8 C₀)`, then `K` by B3a, then Borel-Cantelli in `s`. -/
def Step1FromParts : Prop :=
  BadTileSmall → GoodTileLocal → BadTilesProduct → ResidueClass → ManyBadTiles →
    OneContourBound → CoarseGraphBounded → StartEdgesCount → ContoursOfSize → Step1

end RigidityZeroSets
