import RigidityZeroSets.Pieces
/-
The statements into which B5, `ContourAroundSupport`, is divided. Definitions only.
Part of the planar case of Problem 1.7 of Bou-Rabee, Cooperman and Dario: in dimension two the
printed statement is false.

The tile set is `N = nearTiles K S`, `F` is the unbounded component of its complement, and `Γ` is
the set of all lattice edges between `N` and `F`. The bound `D ≤ K |Γ|` comes from a count: every line of the lattice which meets `N` has
a highest and a lowest point of `N` on it, and so two edges of `Γ` across it. The same count
bounds the width of `N` by `|Γ| / 2`, which places an edge of `Γ` near the origin.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical

namespace RigidityZeroSets

open LatticeProb.Percolation

/-- The lattice edges with one end in `N` and the other in `F`. -/
def boundaryEdges (N F : Set (Vertex 2)) : Set (Sym2 (Vertex 2)) :=
  {g | ∃ i ∈ N, ∃ o ∈ F, grid.Adj i o ∧ g = s(i, o)}

/-- B5a. The tiles near a finite set which is connected at distance two form a
finite connected set. Neighbouring points of `S` lie in tiles at distance at most one (here
`4 ≤ K` is used), and the blocks of nine tiles around two such tiles meet. -/
def NearTilesConnected : Prop :=
  ∀ K : ℕ, 4 ≤ K → ∀ S : Set (Vertex 2), S.Finite → ConnectedAtTwo S → S.Nonempty →
    (nearTiles K S).Finite ∧ (grid.induce (nearTiles K S)).Connected

/-- B5b. The unbounded component of the complement of a finite set: the outside
of a large square is connected in the plane, and `F` is what can be reached from it off `N`. -/
def OuterComponent : Prop :=
  ∀ N : Set (Vertex 2), N.Finite →
    ∃ (F : Set (Vertex 2)) (R : ℕ), Disjoint F N ∧ (grid.induce F).Connected ∧
      (∀ x ∈ F, ∀ y, grid.Adj x y → y ∉ F → y ∈ N) ∧
      (∀ x ∈ N, linf 0 x ≤ R) ∧ ∀ y : Vertex 2, (R : ℤ) < linf 0 y → y ∈ F

/-- B5c. The edges between `N` and `F` form a finite connected set of coarse
edges, by B4. There is at least one such edge because the lattice is connected. -/
def BoundaryEdgesConnected : Prop :=
  BoundaryConnected → SquaresSpan → ∀ N F : Set (Vertex 2), N.Finite →
    (grid.induce N).Connected → (grid.induce F).Connected → Disjoint N F →
    (∀ x ∈ F, ∀ y, grid.Adj x y → y ∉ F → y ∈ N) →
    (boundaryEdges N F).Finite ∧ (coarseGraph.induce (boundaryEdges N F)).Connected

/-- B5d. Two boundary edges on every line which meets `N`: from the highest
point of `N` on the line the next point is in `F`, because the ray above it stays off `N` and
reaches the outside of the square. The same holds at the lowest point. Here `k` is the direction
which is fixed on the line. -/
def TwoEdgesPerLine : Prop :=
  ∀ N F : Set (Vertex 2), N.Finite → (∀ x ∈ F, ∀ y, grid.Adj x y → y ∉ F → y ∈ N) →
    ∀ R : ℕ, (∀ x ∈ N, linf 0 x ≤ R) → (∀ y : Vertex 2, (R : ℤ) < linf 0 y → y ∈ F) →
    (boundaryEdges N F).Finite → ∀ k : Fin 2,
      2 * ((fun x : Vertex 2 => x k) '' N).ncard ≤ (boundaryEdges N F).ncard ∧
      ∀ x ∈ N, ∃ i ∈ N, i k = x k ∧ ∃ g ∈ boundaryEdges N F, i ∈ g

/-- B5e. A connected set takes every value between two of its coordinates. -/
def CoordinatesFill : Prop :=
  ∀ N : Set (Vertex 2), N.Finite → (grid.induce N).Connected → ∀ k : Fin 2, ∀ a ∈ N, ∀ b ∈ N,
    |a k - b k| < (((fun x : Vertex 2 => x k) '' N).ncard : ℤ)

/-- B5f. The two facts about the tile of a point. -/
def TileBounds : Prop :=
  ∀ K : ℕ, 4 ≤ K → ∀ x y : Vertex 2, ∀ k : Fin 2,
    |x k - y k| ≤ (K : ℤ) * |tileOf K x k - tileOf K y k| + K - 1 ∧
    (K : ℤ) * |tileOf K x k| ≤ |x k| + K

/-- B5g. The assembly. With `s = |Γ|`: two points of `S` at distance `D` differ
by `D` in one coordinate, so `D ≤ K (Δ + 1)` where `Δ` is the difference of their tiles, and
`Δ + 1 ≤ s / 2` by B5e and B5d. For a point `x` of `S` within `10 D` of the origin and `t` its
tile, `|t k| ≤ 10 s + 1`; the point of B5d on the line of `t` is within `s / 2` of `t`. -/
def ContourAssembly : Prop :=
  NearTilesConnected → OuterComponent → BoundaryEdgesConnected → TwoEdgesPerLine →
    CoordinatesFill → TileBounds → ContourAroundSupport

end RigidityZeroSets
