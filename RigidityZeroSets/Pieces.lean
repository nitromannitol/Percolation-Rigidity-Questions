/-
The pieces of the proof. Each `def ... : Prop` below is one statement. Definitions and
`def ... : Prop` only; nothing is proved here. `Root.lean` derives the theorems of `Statements.lean`
from them. Dimension two throughout.
-/
import RigidityZeroSets.Statements
import PercolationClusterHomogenization.External.WellConnected
import PercolationClusterHomogenization.External.ClusterDensity

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology Classical

namespace RigidityZeroSets

open LatticeProb.Percolation Rigidity.External

/-! ## Part A: finite lattice geometry

The count at the end of the proof uses Euler's bound for planar bipartite graphs. That bound is
available for disjoint connected sets of sites of `ℤ²`, as
`StationaryHarmonic.Planarity.planar_bipartite_bound`; A2 is the instance needed here. -/

/-- The square grid: the lattice with every edge open. -/
def grid : SimpleGraph (Vertex 2) :=
  openGraph (fun _ => true)

/-- A finite set of edges of `G` in which every vertex has even degree. -/
def IsEvenSet {V : Type*} (G : SimpleGraph V) (S : Finset (Sym2 V)) : Prop :=
  (↑S : Set (Sym2 V)) ⊆ G.edgeSet ∧ ∀ a : V, Even (S.filter fun e => a ∈ e).card

/-- The closed rectangle `[a 0, b 0] x [a 1, b 1]` of lattice points. -/
def rect (a b : Vertex 2) : Set (Vertex 2) :=
  {x | a 0 ≤ x 0 ∧ x 0 ≤ b 0 ∧ a 1 ≤ x 1 ∧ x 1 ≤ b 1}

/-- The grid restricted to a set of points. -/
def gridOn (R : Set (Vertex 2)) : SimpleGraph (Vertex 2) where
  Adj x y := grid.Adj x y ∧ x ∈ R ∧ y ∈ R
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => grid.loopless.irrefl _ h.1⟩

/-- The four edges of the unit square with lower left corner `c`. -/
def unitSquare (c : Vertex 2) : Finset (Sym2 (Vertex 2)) :=
  {s(c, c + ![1, 0]), s(c + ![1, 0], c + ![1, 1]), s(c + ![0, 1], c + ![1, 1]), s(c, c + ![0, 1])}

/-- **A1.** In a rectangle every even edge set is a sum of unit squares of the rectangle. -/
def SquaresSpan : Prop :=
  ∀ (a b : Vertex 2) (S : Finset (Sym2 (Vertex 2))), IsEvenSet (gridOn (rect a b)) S →
    ∃ I : Finset (Vertex 2), (∀ c ∈ I, ∀ e ∈ unitSquare c, e ∈ (gridOn (rect a b)).edgeSet) ∧
      ∀ e, e ∈ S ↔ Odd (I.filter fun c => e ∈ unitSquare c).card

/-- **A2, the count.** Take pairwise disjoint connected sets of sites: one set `E`, sets `P j` of two
kinds (`j ∈ σ` or not) and `t ≥ 1` sets `β k`, each with an edge to `E`, to a set of the first kind and
to a set of the second kind. Then `t + 2 ≤ 2 n`. -/
def TripleCount : Prop :=
  ∀ (n t : ℕ) (E : Finset (Vertex 2)) (P : Fin n → Finset (Vertex 2)) (σ : Finset (Fin n))
    (β : Fin t → Finset (Vertex 2)),
    (grid.induce (↑E : Set (Vertex 2))).Connected →
    (∀ j, (grid.induce (↑(P j) : Set (Vertex 2))).Connected) →
    (∀ k, (grid.induce (↑(β k) : Set (Vertex 2))).Connected) →
    (∀ j, Disjoint E (P j)) → (∀ k, Disjoint E (β k)) → (∀ j k, Disjoint (P j) (β k)) →
    Pairwise (fun j j' => Disjoint (P j) (P j')) →
    Pairwise (fun k k' => Disjoint (β k) (β k')) →
    (∀ k, ∃ x ∈ β k, ∃ y ∈ E, grid.Adj x y) →
    (∀ k, ∃ j ∈ σ, ∃ x ∈ β k, ∃ y ∈ P j, grid.Adj x y) →
    (∀ k, ∃ j ∉ σ, ∃ x ∈ β k, ∃ y ∈ P j, grid.Adj x y) →
    1 ≤ t → t + 2 ≤ 2 * n

/-! ## Part B: tiles (the first two steps of Proposition 3.1) -/

/-- The index of the tile `K i + [-K/2, K/2)^2` that contains `x`. Used with `4 ∣ K`, `K > 0`. -/
def tileOf (K : ℕ) (x : Vertex 2) : Vertex 2 :=
  fun k => (x k + K / 2) / K

/-- The centre `K i` of the tile `i`. -/
def tileCentre (K : ℕ) (i : Vertex 2) : Vertex 2 :=
  fun k => K * i k

/-- The first property of a good tile, for one neighbour `j`: an open path crosses the central square of `j`. -/
def CentreCrossed (ω : Configuration 2) (K : ℕ) (j : Vertex 2) : Prop :=
  ∃ k : Fin 2, ∃ x ∈ cubeAt (tileCentre K j) (K / 4), ∃ y ∈ cubeAt (tileCentre K j) (K / 4),
    x k = tileCentre K j k - (K / 4 : ℕ) ∧ y k = tileCentre K j k + (K / 4 : ℕ) ∧
    (openIn ω (cubeAt (tileCentre K j) (K / 4))).Reachable x y

/-- The second property of a good tile: inside `B_i`, large open paths are connected to each other. Large
means diameter at least `K/5` in the maximum norm; it is measured between the two end points. -/
def LocallyJoined (ω : Configuration 2) (K : ℕ) (i : Vertex 2) : Prop :=
  ∀ x x' y y' : Vertex 2, x ∈ cubeAt (tileCentre K i) (10 * K) →
    y ∈ cubeAt (tileCentre K i) (10 * K) →
    (openIn ω (cubeAt (tileCentre K i) (10 * K))).Reachable x x' →
    (openIn ω (cubeAt (tileCentre K i) (10 * K))).Reachable y y' →
    (K : ℤ) ≤ 5 * linf x x' → (K : ℤ) ≤ 5 * linf y y' →
    (openIn ω (cubeAt (tileCentre K i) (10 * K))).Reachable x y

/-- A good tile: it has both properties. -/
def GoodTile (ω : Configuration 2) (K : ℕ) (i : Vertex 2) : Prop :=
  (∀ j, grid.Adj i j → CentreCrossed ω K j) ∧ LocallyJoined ω K i

/-- **B1.** If the square of radius `500 K` is well-connected, the tile is good. -/
def GoodOfWellConnected : Prop :=
  ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → 4 ∣ K → ∀ (ω : Configuration 2) (i : Vertex 2),
    IsWellConnected ω (tileCentre K i) (500 * K) → GoodTile ω K i

/-- Two coarse edges share an end point. A coarse edge is given by the two tiles it borders, an
edge of the grid of tiles; two of them share an end point exactly when both lie on one unit
square of the grid of tiles. -/
def coarseGraph : SimpleGraph (Sym2 (Vertex 2)) where
  Adj g g' := g ≠ g' ∧ g ∈ grid.edgeSet ∧ g' ∈ grid.edgeSet ∧ ∀ a ∈ g, ∀ b ∈ g', linf a b ≤ 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, fun a ha b hb => by
    have := h.2.2.2 b hb a ha
    simpa [linf, abs_sub_comm] using this⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **B2.** Exponential bound for the number of connected sets, in any graph of bounded degree. -/
def ConnectedSetCount : Prop :=
  ∀ Δ : ℕ, ∃ C₀ : ℕ, ∀ (V : Type) (G : SimpleGraph V) [G.LocallyFinite], (∀ v, G.degree v ≤ Δ) →
    ∀ (s : ℕ) (v : V),
      {Γ : Finset V | v ∈ Γ ∧ Γ.card = s ∧ (G.induce (↑Γ : Set V)).Connected}.Finite ∧
      {Γ : Finset V | v ∈ Γ ∧ Γ.card = s ∧ (G.induce (↑Γ : Set V)).Connected}.ncard ≤ C₀ ^ s

/-- **B3, Step 1**: a Peierls bound. On every long coarse contour near the origin, good tiles lie on both
sides of at least half of the edges. -/
def PeierlsGoodContours (p : unitInterval) : Prop :=
  ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ 0 < K ∧ 4 ∣ K ∧
    ∀ᵐ ω ∂latticeBondLaw 2 p, ∃ s₀ : ℕ, ∀ Γ : Finset (Sym2 (Vertex 2)),
      s₀ ≤ Γ.card → (↑Γ : Set (Sym2 (Vertex 2))) ⊆ grid.edgeSet →
      (coarseGraph.induce (↑Γ : Set (Sym2 (Vertex 2)))).Connected →
      (∃ g ∈ Γ, ∃ i ∈ g, linf 0 i ≤ 30 * Γ.card) →
      Γ.card ≤ 2 * (Γ.filter fun g => ∀ i ∈ g, GoodTile ω K i).card

/-- The statement of B3, from the well-connectedness estimate of the library, B1 and B2. The
independence of far tiles is used in its proof. -/
def Step1 : Prop :=
  WellConnectedInputTwo → GoodOfWellConnected → ConnectedSetCount →
    ∀ p : unitInterval, criticalProbability 2 < (p : ℝ) → (p : ℝ) < 1 → PeierlsGoodContours p

/-- **B4.** The edge boundary between a connected set `N` and a connected component `F` of its
complement is connected, two edges being neighbours when they lie on one unit square. -/
def BoundaryConnected : Prop :=
  SquaresSpan → ∀ N F : Set (Vertex 2), (grid.induce N).Connected → (grid.induce F).Connected →
    Disjoint N F → (∀ x ∈ F, ∀ y, grid.Adj x y → y ∉ F → y ∈ N) →
    ∀ x y x' y' : Vertex 2, x ∈ N → y ∈ F → grid.Adj x y → x' ∈ N → y' ∈ F → grid.Adj x' y' →
      Relation.ReflTransGen (fun g g' : Sym2 (Vertex 2) => coarseGraph.Adj g g' ∧
        ∃ a ∈ N, ∃ b ∈ F, g' = s(a, b)) s(x, y) s(x', y')

/-- The tiles next to a tile which meets `S`, or equal to it (distance at most one in the maximum norm). -/
def nearTiles (K : ℕ) (S : Set (Vertex 2)) : Set (Vertex 2) :=
  {i | ∃ x ∈ S, linf i (tileOf K x) ≤ 1}

/-- **B5, Step 2**: the outer boundary of the tiles near the support. `F` is the unbounded component of
the remaining tiles, and `Γ` consists of the coarse edges between the two. -/
def ContourAroundSupport : Prop :=
  BoundaryConnected → SquaresSpan → ∀ K : ℕ, 4 ≤ K → 4 ∣ K → ∀ S : Set (Vertex 2), S.Finite →
    ConnectedAtTwo S → ∀ D : ℕ, IsGreatest (Set.image2 linf S S) (D : ℤ) →
    (∃ x ∈ S, linf 0 x ≤ 10 * D) →
    ∃ (F : Set (Vertex 2)) (Γ : Finset (Sym2 (Vertex 2))),
      Disjoint F (nearTiles K S) ∧ (grid.induce F).Connected ∧
      (∀ g ∈ Γ, ∃ i o : Vertex 2, g = s(i, o) ∧ grid.Adj i o ∧ i ∈ nearTiles K S ∧ o ∈ F) ∧
      (coarseGraph.induce (↑Γ : Set (Sym2 (Vertex 2)))).Connected ∧ D ≤ K * Γ.card ∧
      ∃ g ∈ Γ, ∃ i ∈ g, linf 0 i ≤ 30 * Γ.card

/-- **B6.** A greedy choice of inside tiles which are far from each other. -/
def SeparatedSelection : Prop :=
  ∀ (I : Finset (Sym2 (Vertex 2))) (i : Sym2 (Vertex 2) → Vertex 2),
    (∀ g ∈ I, g ∈ grid.edgeSet ∧ i g ∈ g) →
    ∃ J ⊆ I, I.card ≤ 4 * 41 ^ 2 * J.card ∧ ∀ g ∈ J, ∀ g' ∈ J, g ≠ g' → 20 < linf (i g) (i g')

/-! ## Part C: the support, the paths and the count (the last two steps) -/

variable {ω : Configuration 2}

/-- **C1, Step 3**: a simple open path which stays in `B_i`, starts in a central square of the outside tile
and ends where `v` is not zero. -/
def PathToSupport : Prop :=
  ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → 4 ∣ K → ∀ (ω : Configuration 2)
    (hu : HasUniqueInfiniteOpenComponent ω) (v : uniqueInfiniteComponent hu → ℝ) (i o : Vertex 2),
    grid.Adj i o → i ∈ nearTiles K (Subtype.val '' Function.support v) →
    o ∉ nearTiles K (Subtype.val '' Function.support v) → GoodTile ω K i →
    ∃ (y w : uniqueInfiniteComponent hu)
      (γ : (componentGraph (uniqueInfiniteComponent hu)).Walk y w), γ.IsPath ∧
      y.val ∈ cubeAt (tileCentre K o) (K / 4) ∧ v w ≠ 0 ∧
      ∀ z ∈ γ.support, z.val ∈ cubeAt (tileCentre K i) (10 * K)

/-- The edges of the component that join two vertices where `v` has the same strict sign. -/
def signGraph (C : OpenComponent ω) (v : C → ℝ) : SimpleGraph C where
  Adj x y := (componentGraph C).Adj x y ∧ ((0 < v x ∧ 0 < v y) ∨ (v x < 0 ∧ v y < 0))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h => (componentGraph C).loopless.irrefl _ h.1⟩

/-- **C2**: every finite sign component of `v` contains a source. No condition on `v`, so this also
serves Theorem 1.3. -/
def FiniteSignComponentHasSource : Prop :=
  ∀ (ω : Configuration 2) (hu : HasUniqueInfiniteOpenComponent ω)
    (v : uniqueInfiniteComponent hu → ℝ) (x : uniqueInfiniteComponent hu), v x ≠ 0 →
    {y | (signGraph (uniqueInfiniteComponent hu) v).Reachable x y}.Finite →
    ∃ y, (signGraph (uniqueInfiniteComponent hu) v).Reachable x y ∧
      componentLaplacian (uniqueInfiniteComponent hu) v y ≠ 0

/-- **C3, the count**: the number of paths, from tiles far from each other to the support, is at most
three times the number of sources. -/
def PathCount : Prop :=
  TripleCount → FiniteSignComponentHasSource →
  ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → 4 ∣ K → ∀ (ω : Configuration 2)
    (hu : HasUniqueInfiniteOpenComponent ω) (v : uniqueInfiniteComponent hu → ℝ),
    (Function.support v).Finite → ∀ F : Set (Vertex 2), (grid.induce F).Connected →
    Disjoint F (nearTiles K (Subtype.val '' Function.support v)) →
    ∀ (r : ℕ) (i o : Fin r → Vertex 2), (∀ k, o k ∈ F) →
    (∀ k l, k ≠ l → 20 < linf (i k) (i l)) →
    (∀ k, ∃ (y w : uniqueInfiniteComponent hu)
      (γ : (componentGraph (uniqueInfiniteComponent hu)).Walk y w), γ.IsPath ∧
      y.val ∈ cubeAt (tileCentre K (o k)) (K / 4) ∧ v w ≠ 0 ∧
      ∀ z ∈ γ.support, z.val ∈ cubeAt (tileCentre K (i k)) (10 * K)) →
    r ≤ 3 * {x | componentLaplacian (uniqueInfiniteComponent hu) v x ≠ 0}.ncard

/-! ## Part D: the theorems -/

/-- **D1**: cut the support of `v` into its components for steps of length two. The corresponding parts of
`v` add up to `v`, and none of them has a source which `v` does not have. -/
def SplitAtTwo : Prop :=
  ∀ (ω : Configuration 2) (hu : HasUniqueInfiniteOpenComponent ω)
    (v : uniqueInfiniteComponent hu → ℝ), (Function.support v).Finite →
    ∃ (k : ℕ) (w : Fin k → uniqueInfiniteComponent hu → ℝ), (∀ x, v x = ∑ i, w i x) ∧
      ∀ i, (Function.support (w i)).Finite ∧ (Function.support (w i)).Nonempty ∧
        ConnectedAtTwo (Subtype.val '' Function.support (w i)) ∧
        (∀ x, w i x ≠ 0 → w i x = v x) ∧
        (∀ x y, w i x ≠ 0 → v y ≠ 0 → linf x.val y.val ≤ 2 → w i y ≠ 0) ∧
        ∀ x, componentLaplacian (uniqueInfiniteComponent hu) (w i) x ≠ 0 →
          componentLaplacian (uniqueInfiniteComponent hu) v x ≠ 0

/-- **D2.** Lemma 4.1. -/
def Lemma41 : Prop := InterpolationCriterion

/-- **D3.** Proposition 3.1 and Lemma 4.1 give Theorem 1.1. -/
def InterpolationStep : Prop :=
  SplitAtTwo → InterpolationCriterion →
    ∀ p : unitInterval, criticalProbability 2 < (p : ℝ) → (p : ℝ) < 1 →
      SourceBound p → Interpolation p

/-- **D4**: a positive share of the points of the squares `I_j` belongs to the cluster. -/
def SquareDensity (p : unitInterval) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂latticeBondLaw 2 p,
    ∃ hu : HasUniqueInfiniteOpenComponent ω, ∀ᶠ j : ℕ in atTop,
      c * 4 ^ j ≤ ({x : uniqueInfiniteComponent hu | InSquare a j x.val}.ncard : ℝ)

/-- The statement of D4, from the density estimate of the library. -/
def DensityStep : Prop :=
  ClusterDensityConcentrationInput → ∀ p : unitInterval, criticalProbability 2 < (p : ℝ) → (p : ℝ) < 1 → SquareDensity p

/-- **D5.** Theorem 1.1 and D4 give Theorem 1.2. -/
def CounterStep : Prop :=
  ∀ p : unitInterval, criticalProbability 2 < (p : ℝ) → (p : ℝ) < 1 →
    Interpolation p → SquareDensity p → TwoLevelSets p

/-- **D6.** Proposition 3.1 gives Theorem 1.3. -/
def NonzeroStep : Prop :=
  SplitAtTwo → FiniteSignComponentHasSource →
    ∀ p : unitInterval, criticalProbability 2 < (p : ℝ) → (p : ℝ) < 1 →
      SourceBound p → NonzeroDensity p

end RigidityZeroSets
