# Planar unique continuation on the percolation cluster: the statement and every definition it uses

The statement is `RigidityZeroSets.PlanarProblem17Result`, in `RigidityZeroSets/Statements.lean`. The closing theorem is `RigidityZeroSets.planarProblem17Result_holds : PlanarProblem17Result`, in `RigidityZeroSets/Final.lean`, with no hypothesis.
Lattice-Probability is at commit 7512f4fbbc3e3d3ecf3e1af8a450ca7f4f082069, Mathlib at 81a5d257c8e410db227a6665ed08f64fea08e997.
All Lean text in the sections of definitions is copied by a script, with file and line. `RigidityZeroSets/` is the library of this result; `LatticeProb/` is Lattice-Probability. Definitions of Mathlib and of Lean are not copied.

**Everything here is in dimension two. In dimension two the printed statement is false. Nothing is said about d >= 3.**

## In words

Setting: bond percolation on Z^2, each bond open with probability p, with p_c(2) < p < 1. Almost surely there is exactly one infinite open cluster C. A real function h on C is harmonic if at every x in C the sum of h(y) - h(x) over the open neighbours y of x is zero. B_N is the set of points of Z^2 at Euclidean distance at most N from 0. A set A of points of C has positive density if there is c > 0 with |A ∩ B_N| >= c |B_N| for all large N.

The target `PlanarProblem17Result` says that for every such p all four of the following hold.

1. `Interpolation`. There are a number 0 < a < 1/32 and the least j0 with floor(a 2^j0) >= 2, such that almost surely there is J >= j0 with the following property. Let I_j be the square of points within l-infinity distance floor(a 2^j) of (2^j, 0). For every real sequence (c_j) there is a harmonic h on C which is 0 on the part of C in I_j for j0 <= j < J and equals c_j on the part of C in I_j for every j >= J. If c_j is rational for all j >= J, then h takes only rational values.
2. `TwoLevelSets`. Almost surely there is a harmonic h on C with rational values which is not constant and for which both {h = 0} and {h = 1} have positive density.
3. `NonzeroDensity`. There is c > 0, depending only on p, such that almost surely every harmonic h on C which is not identically zero satisfies |{h ≠ 0} ∩ B_N| >= c |B_N| for all large N.
4. `¬ PrintedProblemPlanar`. It is not true that almost surely every harmonic function on C which is bounded on a set of positive density is constant.

## Which question this is about, and what it assumes

The question is Problem 1.7 of Bou-Rabee, Cooperman and Dario, in dimension two.

| Question | Answer | Lean | Assumes |
|---|---|---|---|
| Problem 1.7 as printed, d = 2 | in dimension two the printed statement is false | `¬ PrintedProblemPlanar p`; the almost sure counterexample is `TwoLevelSets p` | p_c(2) < p < 1 |
| the same question in d >= 3 | nothing is said | no statement in this result | |

No theorem from the literature is a hypothesis of `PlanarProblem17Result`: its only hypotheses are p_c(2) < p < 1. One step of the proof is a planar counting bound, `StationaryHarmonic.Planarity.planar_bipartite_bound`, proved in the library stationary-harmonic-lean (Apache-2.0, commit c270326); it is used in the proof and does not occur in the statement.

## Where Lean says more or less than the words of the printed problem and of the README

- "Almost surely there is exactly one infinite cluster, and ..." is written `∀ᵐ ω, ∃ hu : HasUniqueInfiniteOpenComponent ω, ...`. The existence of the cluster is asserted by the statement, so parts 1 to 3 are not empty.
- Part 4 alone says only that the property of the printed problem does not hold almost surely. That a counterexample exists almost surely is part 2: there h is 0 on a set of positive density and is not constant.
- "Bounded on a set of positive density" is read as: there is M with {|h| <= M} of positive density.
- The density is measured against all of B_N, not against C ∩ B_N. Since C ∩ B_N is a subset of B_N, a lower bound against B_N is also a lower bound against C ∩ B_N.
- Positive density is written with a constant and "for all large N", not with a liminf.
- Part 1 does not say that the squares meet C. The numbers c_j with j < J are not used.
- Part 3 has "for all large N" rather than a liminf; the two forms agree after c is made smaller. The smallest N depends on the configuration and on h.
- Parts 1 and 2 give real-valued functions; rationality of the values is stated as `∃ q : ℚ, h x = q`.
- The range of p is not empty: `Rigidity.Percolation.criticalProbability_two_lt_one` (Percolation-Cluster-Homogenization, commit 8ca96429, `PercolationClusterHomogenization/Proofs/Percolation/PlanarCriticalBound.lean:71`) gives p_c(2) < 1 for the same `criticalProbability`. This is not part of the statement.

## The statement

`RigidityZeroSets.PlanarProblem17Result`, `RigidityZeroSets/Statements.lean:143`

```lean
/-- **The target.** For each `p` above the critical probability and below one: the three theorems hold,
and the property of the printed problem fails. Dimension two only. -/
def PlanarProblem17Result : Prop :=
  ∀ p : unitInterval, criticalProbability 2 < (p : ℝ) → (p : ℝ) < 1 →
    Interpolation p ∧ TwoLevelSets p ∧ NonzeroDensity p ∧ ¬ PrintedProblemPlanar p
```

## Its four parts

`RigidityZeroSets.Interpolation`, `RigidityZeroSets/Statements.lean:74`

```lean
/-- **Theorem 1.1**: harmonic functions with prescribed constants on separated squares. There are a
ratio `a` and a first index `j₀` such that, almost surely, from some index `J` on the constants can be
chosen at will, while the function is zero on the squares with index from `j₀` to `J - 1`. Rational
constants give rational functions. The index `j₀` is at least 7, the squares are disjoint because
`a < 1/32`, and the constants `c j` with `j < J` play no role. That the squares meet the cluster is
not part of this statement; Theorem 1.2 gives it. -/
def Interpolation (p : unitInterval) : Prop :=
  ∃ a : ℝ, 0 < a ∧ a < 1 / 32 ∧ ∃ j₀ : ℕ, IsLeast {j : ℕ | 2 ≤ squareRadius a j} j₀ ∧
    ∀ᵐ ω ∂latticeBondLaw 2 p, ∃ hu : HasUniqueInfiniteOpenComponent ω,
      ∃ J : ℕ, j₀ ≤ J ∧ ∀ c : ℕ → ℝ, ∃ h : uniqueInfiniteComponent hu → ℝ,
        IsHarmonic (uniqueInfiniteComponent hu) h ∧
        (∀ j, j₀ ≤ j → j < J → ∀ x : uniqueInfiniteComponent hu, InSquare a j x.val → h x = 0) ∧
        (∀ j, J ≤ j → ∀ x : uniqueInfiniteComponent hu, InSquare a j x.val → h x = c j) ∧
        ((∀ j, J ≤ j → ∃ q : ℚ, c j = q) → ∀ x, ∃ q : ℚ, h x = q)
```

`RigidityZeroSets.TwoLevelSets`, `RigidityZeroSets/Statements.lean:89`

```lean
/-- **Theorem 1.2**: some rational harmonic function is not constant and takes each of the values 0 and 1
on a set of positive density. -/
def TwoLevelSets (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw 2 p, ∃ hu : HasUniqueInfiniteOpenComponent ω,
    ∃ h : uniqueInfiniteComponent hu → ℝ,
      IsHarmonic (uniqueInfiniteComponent hu) h ∧ (∀ x, ∃ q : ℚ, h x = q) ∧
      (∃ x y, h x ≠ h y) ∧
      PositiveDensity (uniqueInfiniteComponent hu) {x | h x = 0} ∧
      PositiveDensity (uniqueInfiniteComponent hu) {x | h x = 1}
```

`RigidityZeroSets.NonzeroDensity`, `RigidityZeroSets/Statements.lean:99`

```lean
/-- **Theorem 1.3**: with one constant `c` for all of them, every harmonic function other than zero is
different from zero on at least the share `c` of each large ball. -/
def NonzeroDensity (p : unitInterval) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂latticeBondLaw 2 p, ∃ hu : HasUniqueInfiniteOpenComponent ω,
    ∀ h : uniqueInfiniteComponent hu → ℝ, IsHarmonic (uniqueInfiniteComponent hu) h →
      (∃ x, h x ≠ 0) → ∀ᶠ N : ℕ in atTop,
        c * ((latticeBall N).ncard : ℝ)
          ≤ ((sitesIn (uniqueInfiniteComponent hu) {x | h x ≠ 0} N).ncard : ℝ)
```

`RigidityZeroSets.PrintedProblemPlanar`, `RigidityZeroSets/Statements.lean:136`

```lean
/-- The property which Problem 1.7 asks to prove, in dimension two: almost surely, boundedness on a set
of positive density forces a harmonic function to be constant. -/
def PrintedProblemPlanar (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw 2 p, ∃ hu : HasUniqueInfiniteOpenComponent ω,
    ∀ h : uniqueInfiniteComponent hu → ℝ, IsHarmonic (uniqueInfiniteComponent hu) h →
      (∃ M : ℝ, PositiveDensity (uniqueInfiniteComponent hu) {x | |h x| ≤ M}) → ∀ x y, h x = h y
```


## Definitions of this library

`RigidityZeroSets.IsHarmonic`, `RigidityZeroSets/Statements.lean:35`

```lean
/-- `h` is harmonic at every vertex of the component. -/
def IsHarmonic (C : OpenComponent ω) (h : C → ℝ) : Prop :=
  ∀ x, componentLaplacian C h x = 0
```

`RigidityZeroSets.latticeBall`, `RigidityZeroSets/Statements.lean:39`

```lean
/-- The lattice points within Euclidean distance `N` of the origin. -/
def latticeBall (N : ℕ) : Set (Vertex 2) :=
  {y | ‖latticeEuclideanEmbedding y‖ ≤ (N : ℝ)}
```

`RigidityZeroSets.sitesIn`, `RigidityZeroSets/Statements.lean:43`

```lean
/-- `A ∩ B_N` for a set `A` of vertices of the component. -/
def sitesIn (C : OpenComponent ω) (A : Set C) (N : ℕ) : Set C :=
  {x | x ∈ A ∧ x.val ∈ latticeBall N}
```

`RigidityZeroSets.PositiveDensity`, `RigidityZeroSets/Statements.lean:47`

```lean
/-- `A` has positive density: for all large `N` it takes at least a fixed share of the lattice ball. -/
def PositiveDensity (C : OpenComponent ω) (A : Set C) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    c * ((latticeBall N).ncard : ℝ) ≤ ((sitesIn C A N).ncard : ℝ)
```

`RigidityZeroSets.linf`, `RigidityZeroSets/Statements.lean:52`

```lean
/-- The l-infinity distance on Z^2. -/
def linf (x y : Vertex 2) : ℤ :=
  max |x 0 - y 0| |x 1 - y 1|
```

`RigidityZeroSets.squareRadius`, `RigidityZeroSets/Statements.lean:60`

```lean
/-- The radius `floor (a 2^j)` of the square `I_j`. -/
noncomputable def squareRadius (a : ℝ) (j : ℕ) : ℤ :=
  ⌊a * 2 ^ j⌋
```

`RigidityZeroSets.squareCentre`, `RigidityZeroSets/Statements.lean:64`

```lean
/-- The centre `2^j e_1` of the square `I_j`. -/
def squareCentre (j : ℕ) : Vertex 2 :=
  ![2 ^ j, 0]
```

`RigidityZeroSets.InSquare`, `RigidityZeroSets/Statements.lean:68`

```lean
/-- Membership in the `j`-th square. -/
def InSquare (a : ℝ) (j : ℕ) (x : Vertex 2) : Prop :=
  linf x (squareCentre j) ≤ squareRadius a j
```


## Lattice and percolation law

`LatticeProb.Site`, `LatticeProb/Site.lean:18`

```lean
/-- A site of the lattice `ℤ^d`. -/
abbrev Site (d : ℕ) : Type := Fin d → ℤ
```

`LatticeProb.unit`, `LatticeProb/Site.lean:21`

```lean
/-- The unit vector in direction `i`. -/
def unit {d : ℕ} (i : Fin d) : Site d := Pi.single i 1
```

`LatticeProb.lattice`, `LatticeProb/Site.lean:29`

```lean
/-- The nearest-neighbour lattice on `ℤ^d`. -/
def lattice (d : ℕ) : SimpleGraph (Site d) where
  Adj x y := ∃ i : Fin d, y = x + unit i ∨ x = y + unit i
  symm := ⟨fun _ _ h => h.imp fun _ hi => hi.symm⟩
  loopless := ⟨fun x h => by
    obtain ⟨i, hi | hi⟩ := h
    · exact unit_ne_zero i (by have := congrArg (· - x) hi; simpa using this.symm)
    · exact unit_ne_zero i (by have := congrArg (· - x) hi; simpa using this.symm)⟩
```

`LatticeProb.Percolation.Vertex`, `LatticeProb/Prob/Percolation/LatticeBondModel.lean:17`

```lean
/-- Integer-coordinate vertices of the lattice. -/
abbrev Vertex (d : ℕ) := Fin d → ℤ
```

`LatticeProb.Percolation.Bond`, `LatticeProb/Prob/Percolation/LatticeBondModel.lean:23`

```lean
/-- Unordered nearest-neighbor bonds, with the literal ℓ¹-distance-one carrier. -/
abbrev Bond (d : ℕ) :=
  {e : Sym2 (Vertex d) // ∃ x y : Vertex d,
    e = s(x, y) ∧ (∑ i, |x i - y i|) = 1}
```

`LatticeProb.Percolation.Configuration`, `LatticeProb/Prob/Percolation/LatticeBondModel.lean:28`

```lean
/-- A deterministic assignment of open or closed status to every genuine lattice bond. -/
abbrev Configuration (d : ℕ) := Bond d → Bool
```

`LatticeProb.Percolation.nearestNeighborGraph`, `LatticeProb/Prob/Percolation/LatticeBondModel.lean:31`

```lean
/-- The nearest-neighbor graph already supplied by the lattice library. -/
abbrev nearestNeighborGraph (d : ℕ) := lattice d
```

`LatticeProb.Percolation.bondOfAdjacent`, `LatticeProb/Prob/Percolation/LatticeBondModel.lean:85`

```lean
/-- The bond determined by adjacent vertices; no endpoint ordering is chosen. -/
def bondOfAdjacent {x y : Vertex d} (h : (nearestNeighborGraph d).Adj x y) : Bond d :=
  ⟨s(x, y), x, y, rfl, lattice_adj_iff_l1Dist.mp h⟩
```

`LatticeProb.Percolation.latticeBondLaw`, `LatticeProb/Prob/Percolation/LatticeBondProbability.lean:19`

```lean
/-- The canonical product Bernoulli law on genuine nearest-neighbor bonds. -/
noncomputable def latticeBondLaw (d : ℕ) (p : unitInterval) : Measure (Configuration d) :=
  Measure.infinitePi (fun _ : Bond d => bernoulliMeasure true false p)
```

`LatticeProb.Percolation.infiniteComponentEvent`, `LatticeProb/Prob/Percolation/LatticeBondInfiniteEvent.lean:75`

```lean
/-- The actual component of `x` has infinitely many vertices. -/
def infiniteComponentEvent (x : Vertex d) : Set (Configuration d) :=
  {ω | ((openGraph ω).connectedComponentMk x).supp.Infinite}
```

`LatticeProb.Percolation.theta`, `LatticeProb/Prob/Percolation/LatticeBondInfiniteEvent.lean:124`

```lean
/-- The probability that the actual open component of the origin is infinite. -/
noncomputable def theta (d : ℕ) (p : unitInterval) : ℝ :=
  (latticeBondLaw d p).real (infiniteComponentEvent 0)
```

`LatticeProb.Percolation.criticalProbability`, `LatticeProb/Prob/Percolation/LatticeBondCritical.lean:36`

```lean
/-- The critical probability is literally the real infimum of positive-theta parameters. -/
noncomputable def criticalProbability (d : ℕ) [NeZero d] : ℝ :=
  sInf {q : ℝ | ∃ p : unitInterval, (p : ℝ) = q ∧ 0 < theta d p}
```


## Open graph and its components

`LatticeProb.Percolation.openGraph`, `LatticeProb/Prob/Percolation/LatticeBondGraph.lean:19`

```lean
/-- The graph retaining exactly the bonds assigned `true` by the configuration. -/
def openGraph (ω : Configuration d) : SimpleGraph (Vertex d) where
  Adj x y := ∃ h : (nearestNeighborGraph d).Adj x y, ω (bondOfAdjacent h) = true
  symm := ⟨fun _ _ ⟨h, ho⟩ => ⟨h.symm, by rw [bondOfAdjacent_symm]; exact ho⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h.ne rfl⟩
```

`LatticeProb.Percolation.openGraphLocallyFinite`, `LatticeProb/Prob/Percolation/LatticeBondGraph.lean:34`

```lean
/-- Every open neighbor set is a finite subset of the lattice neighbor set. -/
noncomputable instance openGraphLocallyFinite (ω : Configuration d) :
    (openGraph ω).LocallyFinite :=
  fun x => Set.Finite.fintype
    (((nbrFinset x).finite_toSet).subset (fun _ hy =>
      Graph.Zd.mem_nbrFinset.mpr (Graph.Zd.adj_iff.mp (openGraph_le ω hy))))
```

`LatticeProb.Percolation.OpenComponent`, `LatticeProb/Prob/Percolation/LatticeBondGraph.lean:67`

```lean
/-- Actual connected components of the configuration's open graph. -/
abbrev OpenComponent (ω : Configuration d) := (openGraph ω).ConnectedComponent
```

`LatticeProb.Percolation.HasUniqueInfiniteOpenComponent`, `LatticeProb/Prob/Percolation/LatticeBondGraph.lean:74`

```lean
/-- Existence and uniqueness of an infinite open component, without a chosen carrier. -/
def HasUniqueInfiniteOpenComponent (ω : Configuration d) : Prop :=
  ∃! C : OpenComponent ω, C.supp.Infinite
```

`LatticeProb.Percolation.uniqueInfiniteComponent`, `LatticeProb/Prob/Percolation/LatticeUniqueCluster.lean:42`

```lean
/-- The unique infinite actual component, with no value on configurations lacking uniqueness. -/
noncomputable def uniqueInfiniteComponent (h : HasUniqueInfiniteOpenComponent ω) :
    OpenComponent ω := h.exists.choose
```

`LatticeProb.Percolation.componentGraph`, `LatticeProb/Prob/Percolation/LatticeBondGraph.lean:78`

```lean
/-- The graph on the actual vertices of an open connected component. -/
abbrev componentGraph {ω : Configuration d} (C : OpenComponent ω) := C.toSimpleGraph
```

`_private.LatticeProb.Prob.Percolation.LatticeBondGraph.0.LatticeProb.Percolation.componentNeighborEmbedding`, `LatticeProb/Prob/Percolation/LatticeBondGraph.lean:81`

```lean
/-- Inclusion of component neighbors into the open graph's neighbors is injective. -/
private def componentNeighborEmbedding {ω : Configuration d} (C : OpenComponent ω) (x : C) :
    (componentGraph C).neighborSet x ↪ (openGraph ω).neighborSet x.val where
  toFun y := ⟨y.val.val, y.property⟩
  inj' := by
    intro y z h
    have hv : y.val.val = z.val.val :=
      congrArg (fun t : (openGraph ω).neighborSet x.val => t.val) h
    exact Subtype.ext (Subtype.ext hv)
```

`LatticeProb.Percolation.componentGraphLocallyFinite`, `LatticeProb/Prob/Percolation/LatticeBondGraph.lean:91`

```lean
/-- Component graphs inherit local finiteness through inclusion of their neighbors. -/
noncomputable instance componentGraphLocallyFinite {ω : Configuration d} (C : OpenComponent ω) :
    (componentGraph C).LocallyFinite := fun x =>
  Fintype.ofInjective (componentNeighborEmbedding C x) (componentNeighborEmbedding C x).injective
```

`LatticeProb.Percolation.componentLaplacian`, `LatticeProb/Prob/Percolation/LatticeBondGraph.lean:106`

```lean
/-- The source Laplacian on a component uses functions on its actual vertex subtype. -/
noncomputable def componentLaplacian {ω : Configuration d} (C : OpenComponent ω)
    (u : C → ℝ) (x : C) : ℝ :=
  ∑ y ∈ (componentGraph C).neighborFinset x, (u y - u x)
```


## Euclidean norm

`LatticeProb.Percolation.latticeEuclideanEmbedding`, `LatticeProb/Prob/Percolation/LatticeClusterBall.lean:19`

```lean
/-- The coordinatewise integer inclusion into Euclidean space, with its Euclidean metric. -/
def latticeEuclideanEmbedding : Vertex d ↪ EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (fun i => (x i : ℝ))
  inj' := by
    intro x y h
    funext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i) h
    change (x i : ℝ) = (y i : ℝ) at hi
    exact_mod_cast hi
```


## Generated by Lean

The list of 51 declarations also contains 16 proof obligations which Lean generated inside the definitions above; they have no source lines of their own:

- `LatticeProb.lattice._proof_1`
- `LatticeProb.lattice._proof_2`
- `LatticeProb.Percolation.bondOfAdjacent._proof_1`
- `LatticeProb.Percolation.openGraph._proof_1`
- `LatticeProb.Percolation.openGraph._proof_2`
- `RigidityZeroSets.PlanarProblem17Result._proof_1`
- `RigidityZeroSets.Interpolation._proof_1`
- `RigidityZeroSets.squareRadius._proof_1`
- `LatticeProb.Percolation.uniqueInfiniteComponent._proof_1`
- `LatticeProb.Percolation.openGraphLocallyFinite._proof_1`
- `_private.LatticeProb.Prob.Percolation.LatticeBondGraph.0.LatticeProb.Percolation.componentNeighborEmbedding._proof_1`
- `_private.LatticeProb.Prob.Percolation.LatticeBondGraph.0.LatticeProb.Percolation.componentNeighborEmbedding._proof_2`
- `LatticeProb.Percolation.componentGraphLocallyFinite._proof_1`
- `RigidityZeroSets.Interpolation._proof_2`
- `LatticeProb.Percolation.latticeEuclideanEmbedding._proof_1`
- `LatticeProb.Percolation.latticeEuclideanEmbedding._proof_2`
