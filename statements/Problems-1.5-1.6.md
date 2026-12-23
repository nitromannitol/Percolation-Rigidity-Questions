# The statement and every definition it uses

The closing theorem is `RigidityDecay.rapidDecayResult_holds : RigidityDecay.RapidDecayResult`
(`RapidDecay/Final.lean:86`). Below is the same statement as `RapidDecayAudit/` writes it, with Mathlib only. Each
definition is followed by its source. `RapidDecayAudit/Solution.lean` proves the statement in this form from the theorem
of the library.

Lattice-Probability is at commit `7512f4fbbc3e3d3ecf3e1af8a450ca7f4f082069`, Mathlib at
`81a5d257c8e410db227a6665ed08f64fea08e997`.

## Where Lean says more or less than the words of the README

- "Almost surely there is exactly one infinite cluster, and ..." is written `∀ᵐ ω, ∃ h : HasUniqueInfiniteOpenComponent ω, ...`.
- The potential is not defined by the Green function: it is any solution which tends to zero. Parts 2 and 3 also assert
  that one exists.
- Part 1: the integer source lives on all of `ℤᵈ` and only its values on the cluster enter.
- The decay rate is written without a supremum.
- Balls are open. The densities are written with constants and radii, not with liminf or limsup, and they do not depend on
  whether the balls are open or closed.
- The harmonic coordinates are not normalised by an additive constant; only their gradients enter.
- The second half of part 4 assumes positive upper density only, which is weaker than positive density.
- The printed Problem 1.6 defines positive density for sets of sites, not of edges. Lean counts edges by their base point.
- The range of `p` is not empty, since `p_c(d) < 1` for `d ≥ 2`. This is not part of the statement; it is
  `Rigidity.Percolation.criticalProbability_lt_one` of Percolation-Cluster-Homogenization.

## The closing theorem

```lean
/-- **The final theorem.** The only hypotheses are `d ≥ 3` and that the density lies strictly between
the critical one and `1`; they are part of the statement. -/
theorem rapidDecayResult_holds : RapidDecayResult :=
  rapidDecayResult_of fun d _ hd p hpc hp1 => allPieces_holds d hd p hpc hp1
```

## The statements

Source: `RapidDecay/Statements.lean` of this repository, at the line given.

### `RapidDecayResult`

Source: `RapidDecay/Statements.lean:195`.

```lean
/-- Everything above, for every `d ≥ 3` and every supercritical `p < 1`. It has no hypothesis from the
literature. At `p = 1` Theorem 1.1 is false, so `p < 1` is needed. The range of `p` is
non-empty because `p_c(d) < 1` for `d ≥ 2` (not proved in this file). -/
def RapidDecayResult : Prop :=
  ∀ (d : ℕ) [NeZero d], 3 ≤ d → ∀ p : unitInterval,
    criticalProbability d < (p : ℝ) → (p : ℝ) < 1 →
      FastDecayFiniteSupport d p ∧ OrthogonalFiniteSupport d p ∧ Sensitivity d p ∧
      LevelSets d p ∧ RateIsSharp d p ∧ PrintedFastDecayProblemFalse d p ∧
      PrintedLevelSetProblemFalse d p
```

### `enorm'`

Source: `RapidDecay/Statements.lean:38`.

```lean
/-- The Euclidean norm of a vertex of the component. -/
noncomputable def enorm' {C : OpenComponent ω} (x : C) : ℝ :=
  ‖latticeEuclideanEmbedding x.val‖
```

### `IsSolution`

Source: `RapidDecay/Statements.lean:42`.

```lean
/-- `-Δu = f` at every vertex of the component. -/
def IsSolution (C : OpenComponent ω) (f u : C → ℝ) : Prop :=
  ∀ x, -componentLaplacian C u x = f x
```

### `VanishesAtInfinity`

Source: `RapidDecay/Statements.lean:47`.

```lean
/-- `u` tends to zero at infinity. Balls are finite, so "along the cofinite filter" is the
same as "as |x| → ∞". -/
def VanishesAtInfinity (C : OpenComponent ω) (u : C → ℝ) : Prop :=
  Tendsto u cofinite (𝓝 0)
```

### `IsPotential`

Source: `RapidDecay/Statements.lean:54`.

```lean
/-- `u` is the potential `u_f` of `f`: it solves `-Δu = f` and vanishes at
infinity. It can also be defined by the Green function; it is the only solution which vanishes at
infinity, and Lean uses this characterization. Each statement below that speaks of `u_f` also
asserts that such a `u` exists, so that it is not true for lack of one. -/
def IsPotential (C : OpenComponent ω) (f u : C → ℝ) : Prop :=
  IsSolution C f u ∧ VanishesAtInfinity C u
```

### `DecaysFast`

Source: `RapidDecay/Statements.lean:60`.

```lean
/-- The decay rate: `R^(d-1) sup_{C ∩ (B_R \ B_{R/2})} |u| → 0`. Written without a supremum, so
that an empty or unbounded set gives no junk value. `d - 1` is natural subtraction; `d ≥ 3`
wherever this is used. -/
def DecaysFast (C : OpenComponent ω) (u : C → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ x : C,
    R / 2 ≤ enorm' x → enorm' x < R → R ^ (d - 1) * |u x| ≤ ε
```

### `orientedEdges`

Source: `RapidDecay/Statements.lean:66`.

```lean
/-- The open edges of the component, each once, oriented by the coordinate directions: the pair
`(x, x + e_i)`. The gradient of `u` on it is `u e.1 - u e.2`. -/
def orientedEdges (C : OpenComponent ω) : Set (C × C) :=
  {e | (openGraph ω).Adj e.1.val e.2.val ∧ ∃ i : Fin d, e.2.val = e.1.val + Pi.single i 1}
```

### `edgeCount`

Source: `RapidDecay/Statements.lean:72`.

```lean
/-- The number of edges of `S` whose base point lies in the open ball of radius `R` about 0.
The set is finite when `S ⊆ orientedEdges C`, so `ncard` is the true count. The two densities
below do not depend on whether the balls are open or closed. -/
noncomputable def edgeCount (C : OpenComponent ω) (S : Set (C × C)) (R : ℝ) : ℕ :=
  {e | e ∈ S ∧ e.1 ∈ componentEuclideanBall C 0 R}.ncard
```

### `PositiveLowerDensity`

Source: `RapidDecay/Statements.lean:76`.

```lean
/-- `liminf R^-d #{e ∈ S : x_e ∈ B_R} > 0`, without `liminf`. -/
def PositiveLowerDensity (C : OpenComponent ω) (S : Set (C × C)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → c * R ^ d ≤ (edgeCount C S R : ℝ)
```

### `PositiveUpperDensity`

Source: `RapidDecay/Statements.lean:80`.

```lean
/-- `limsup R^-d #{e ∈ S : x_e ∈ B_R} > 0`, without `limsup`. -/
def PositiveUpperDensity (C : OpenComponent ω) (S : Set (C × C)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ R₀ : ℝ, ∃ R : ℝ, R₀ ≤ R ∧ c * R ^ d ≤ (edgeCount C S R : ℝ)
```

### `IsHarmonicCoordinates`

Source: `RapidDecay/Statements.lean:85`.

```lean
/-- Harmonic coordinates: `Φ i` is a corrected plane of slope the i-th unit vector. The additive
constants are not fixed; only gradients of `Φ` enter the statements. -/
def IsHarmonicCoordinates (C : OpenComponent ω) (Φ : Fin d → C → ℝ) : Prop :=
  ∀ i : Fin d, IsCorrectedPlane C (Pi.single i 1) (Φ i)
```

### `FastDecayFiniteSupport`

Source: `RapidDecay/Statements.lean:93`.

```lean
/-- Theorem 1.1. Problem 1.5 with the rate `o(|x|^(1-d))`.
The source is an integer function on all of `ℤ^d` with finite support; only its
values on the component enter. -/
def FastDecayFiniteSupport (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∃ h : HasUniqueInfiniteOpenComponent ω,
    ∀ f : Vertex d → ℤ, (Function.support f).Finite →
    ∀ u : uniqueInfiniteComponent h → ℝ,
      IsSolution (uniqueInfiniteComponent h) (fun x => (f x.val : ℝ)) u →
      DecaysFast (uniqueInfiniteComponent h) u →
      (Function.support u).Finite
```

### `OrthogonalFiniteSupport`

Source: `RapidDecay/Statements.lean:103`.

```lean
/-- Theorem 1.2. `n = D.card`. For `D = ∅` the source is 0 and the
conclusion holds trivially. -/
def OrthogonalFiniteSupport (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∃ h : HasUniqueInfiniteOpenComponent ω,
    ∀ D : Finset (uniqueInfiniteComponent h), ∀ f : uniqueInfiniteComponent h → ℝ,
      (∀ x, x ∉ D → f x = 0) →
      (∀ q ∈ harmonicGrowthSpace (uniqueInfiniteComponent h) (D.card + 1),
        ∑ x ∈ D, f x * q x = 0) →
      (∃ u, IsPotential (uniqueInfiniteComponent h) f u) ∧
      ∀ u, IsPotential (uniqueInfiniteComponent h) f u → (Function.support u).Finite
```

### `Sensitivity`

Source: `RapidDecay/Statements.lean:115`.

```lean
/-- Theorem 1.3. `∑ᶠ` is the true sum because `f` has finite support.
The corrected plane of slope `q` is asserted to exist, and the conclusion holds for every one
(they differ by constants, so their gradients agree). -/
def Sensitivity (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∃ h : HasUniqueInfiniteOpenComponent ω,
    ∀ f : uniqueInfiniteComponent h → ℝ, (Function.support f).Finite → (∑ᶠ x, f x) = 0 →
      (∃ u, IsPotential (uniqueInfiniteComponent h) f u) ∧
      ∀ u, IsPotential (uniqueInfiniteComponent h) f u → ¬ (Function.support u).Finite →
      ∀ q : Fin d → ℝ, q ≠ 0 →
        (∃ l, IsCorrectedPlane (uniqueInfiniteComponent h) q l) ∧
        ∀ l, IsCorrectedPlane (uniqueInfiniteComponent h) q l →
          PositiveLowerDensity (uniqueInfiniteComponent h)
            {e | e ∈ orientedEdges (uniqueInfiniteComponent h) ∧
              u e.1 ≠ u e.2 ∧ l e.1 ≠ l e.2}
```

### `LevelSets`

Source: `RapidDecay/Statements.lean:130`.

```lean
/-- Theorem 1.4, parts (i) and (ii). Problem 1.6 with the edges of forced
zero gradient removed. Part (ii) assumes only positive UPPER density, which is weaker than the
positive density (a liminf) of the printed Problem 1.6, so it gives that too. -/
def LevelSets (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∃ h : HasUniqueInfiniteOpenComponent ω,
    (∃ Φ, IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ) ∧
    ∀ Φ, IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ →
      -- (i)
      (∀ e ∈ orientedEdges (uniqueInfiniteComponent h),
        (∀ i, Φ i e.1 = Φ i e.2) ↔
          ∃ K : Finset (uniqueInfiniteComponent h), e.1 ∈ K ∧ e.2 ∈ K ∧
            ∀ g : uniqueInfiniteComponent h → ℝ,
              (∀ x ∈ K, componentLaplacian (uniqueInfiniteComponent h) g x = 0) →
              g e.1 = g e.2) ∧
      -- (ii)
      (∀ u : uniqueInfiniteComponent h → ℝ,
        {x | componentLaplacian (uniqueInfiniteComponent h) u x ≠ 0}.Finite →
        VanishesAtInfinity (uniqueInfiniteComponent h) u →
        PositiveUpperDensity (uniqueInfiniteComponent h)
          {e | e ∈ orientedEdges (uniqueInfiniteComponent h) ∧
            (∃ i, Φ i e.1 ≠ Φ i e.2) ∧ u e.1 = u e.2} →
        (Function.support u).Finite)
```

### `RateIsSharp`

Source: `RapidDecay/Statements.lean:156`.

```lean
/-- Some integer source has a solution of size `O(|x|^(1-d))` without finite support. -/
def RateIsSharp (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∃ h : HasUniqueInfiniteOpenComponent ω,
    ∃ f : Vertex d → ℤ, (Function.support f).Finite ∧
    ∃ u : uniqueInfiniteComponent h → ℝ,
      IsSolution (uniqueInfiniteComponent h) (fun x => (f x.val : ℝ)) u ∧
      (∃ M : ℝ, ∀ x : uniqueInfiniteComponent h, enorm' x ^ (d - 1) * |u x| ≤ M) ∧
      ¬ (Function.support u).Finite
```

### `PrintedFastDecayProblemFalse`

Source: `RapidDecay/Statements.lean:169`.

```lean
/-- The printed Problem 1.5 fails. It asks for the planar theorem of Bou-Rabee, Cooperman and
Dario (their Theorem 1.3) in dimensions `d > 2`: an integer source with finite support and a solution with
`R sup_{B_R \ B_{R/2}} |u| → 0` has finite support. Here there are such a source and solution
with infinite support. The rate is written as in `DecaysFast`, with `R` in place of `R^(d-1)`;
it is the same as `|x| |u(x)| → 0`. -/
def PrintedFastDecayProblemFalse (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∃ h : HasUniqueInfiniteOpenComponent ω,
    ∃ f : Vertex d → ℤ, (Function.support f).Finite ∧
    ∃ u : uniqueInfiniteComponent h → ℝ,
      IsSolution (uniqueInfiniteComponent h) (fun x => (f x.val : ℝ)) u ∧
      (∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ x : uniqueInfiniteComponent h,
        R / 2 ≤ enorm' x → enorm' x < R → R * |u x| ≤ ε) ∧
      ¬ (Function.support u).Finite
```

### `PrintedLevelSetProblemFalse`

Source: `RapidDecay/Statements.lean:181`.

```lean
/-- The printed Problem 1.6 fails. There is a `u`, harmonic outside a finite set and
vanishing at infinity, with zero gradient on a set of edges of positive lower density, whose
support is infinite. -/
def PrintedLevelSetProblemFalse (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∃ h : HasUniqueInfiniteOpenComponent ω,
    ∃ u : uniqueInfiniteComponent h → ℝ,
      {x | componentLaplacian (uniqueInfiniteComponent h) u x ≠ 0}.Finite ∧
      VanishesAtInfinity (uniqueInfiniteComponent h) u ∧
      PositiveLowerDensity (uniqueInfiniteComponent h)
        {e | e ∈ orientedEdges (uniqueInfiniteComponent h) ∧ u e.1 = u e.2} ∧
      ¬ (Function.support u).Finite
```

## Percolation, the cluster and the growth spaces

Source: `RapidDecayAudit/Vocabulary/Percolation.lean`, copied from the files of Lattice-Probability named here. Short proofs inside the definitions are written anew.

### `Vertex`

Source: Lattice-Probability, `LatticeProb/Prob/Percolation/LatticeBondModel.lean:18`.

```lean
/-- Integer-coordinate vertices of the lattice (`Site`, `Vertex`). -/
abbrev Vertex (d : ℕ) := Fin d → ℤ
```

### `unit`

Source: Lattice-Probability, `LatticeProb/Site.lean:22`.

```lean
/-- The unit vector in direction `i` (`unit`). -/
def unit {d : ℕ} (i : Fin d) : Vertex d := Pi.single i 1
```

### `lattice`

Source: Lattice-Probability, `LatticeProb/Site.lean:30`.

```lean
/-- The nearest-neighbour lattice on `ℤ^d` (`lattice`, `nearestNeighborGraph`). -/
def lattice (d : ℕ) : SimpleGraph (Vertex d) where
  Adj x y := ∃ i : Fin d, y = x + unit i ∨ x = y + unit i
  symm := ⟨fun _ _ h => h.imp fun _ hi => hi.symm⟩
  loopless := ⟨fun x h => by
    obtain ⟨i, hi | hi⟩ := h <;>
    · have := congrFun hi i
      simp [unit] at this⟩
```

### `Bond`

Source: Lattice-Probability, `LatticeProb/Prob/Percolation/LatticeBondModel.lean:24`.

```lean
/-- Unordered nearest-neighbor bonds (`Bond`). -/
abbrev Bond (d : ℕ) :=
  {e : Sym2 (Vertex d) // ∃ x y : Vertex d, e = s(x, y) ∧ (∑ i, |x i - y i|) = 1}
```

### `Configuration`

Source: Lattice-Probability, `LatticeProb/Prob/Percolation/LatticeBondModel.lean:29`.

```lean
/-- An open or closed status of every bond (`Configuration`). -/
abbrev Configuration (d : ℕ) := Bond d → Bool
```

### `bondOfAdjacent`

Source: Lattice-Probability, `LatticeProb/Prob/Percolation/LatticeBondModel.lean:86`.

```lean
/-- The bond between two adjacent vertices (`bondOfAdjacent`). -/
def bondOfAdjacent {x y : Vertex d} (h : (lattice d).Adj x y) : Bond d :=
  ⟨s(x, y), x, y, rfl, by
    obtain ⟨i, rfl | rfl⟩ := h <;> simp [unit, Pi.single_apply, apply_ite abs]⟩
```

### `latticeBondLaw`

Source: Lattice-Probability, `LatticeProb/Prob/Percolation/LatticeBondProbability.lean:20`.

```lean
/-- Each bond is open with probability `p`, independently (`latticeBondLaw`). -/
def latticeBondLaw (d : ℕ) (p : unitInterval) : Measure (Configuration d) :=
  Measure.infinitePi (fun _ : Bond d => bernoulliMeasure true false p)
```

### `openGraph`

Source: Lattice-Probability, `LatticeProb/Prob/Percolation/LatticeBondGraph.lean:20`.

```lean
/-- The graph of the open bonds (`openGraph`). -/
def openGraph (ω : Configuration d) : SimpleGraph (Vertex d) where
  Adj x y := ∃ h : (lattice d).Adj x y, ω (bondOfAdjacent h) = true
  symm := ⟨fun x y ⟨h, ho⟩ => ⟨h.symm, by
    have : bondOfAdjacent h.symm = bondOfAdjacent h := Subtype.ext Sym2.eq_swap
    rw [this]; exact ho⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h.ne rfl⟩
```

### `openGraphLocallyFinite`

Source: Lattice-Probability, `LatticeProb/Prob/Percolation/LatticeBondGraph.lean:35`.

```lean
/-- Every vertex has finitely many open neighbours (`openGraphLocallyFinite`). -/
instance openGraphLocallyFinite (ω : Configuration d) : (openGraph ω).LocallyFinite :=
  fun x => Set.Finite.fintype <| by
    refine ((Set.finite_range fun i : Fin d => x + unit i).union
      (Set.finite_range fun i : Fin d => x - unit i)).subset ?_
    rintro y ⟨⟨i, h | h⟩, _⟩
    · exact Or.inl ⟨i, h.symm⟩
    · exact Or.inr ⟨i, by rw [h]; simp⟩
```

### `OpenComponent`

Source: Lattice-Probability, `LatticeProb/Prob/Percolation/LatticeBondGraph.lean:68`.

```lean
/-- Connected components of the open graph (`OpenComponent`). -/
abbrev OpenComponent (ω : Configuration d) := (openGraph ω).ConnectedComponent
```

### `HasUniqueInfiniteOpenComponent`

Source: Lattice-Probability, `LatticeProb/Prob/Percolation/LatticeBondGraph.lean:75`.

```lean
/-- There is exactly one infinite open component (`HasUniqueInfiniteOpenComponent`). -/
def HasUniqueInfiniteOpenComponent (ω : Configuration d) : Prop :=
  ∃! C : OpenComponent ω, C.supp.Infinite
```

### `uniqueInfiniteComponent`

Source: Lattice-Probability, `LatticeProb/Prob/Percolation/LatticeUniqueCluster.lean:43`.

```lean
/-- That component (`uniqueInfiniteComponent`, `LatticeUniqueCluster.lean`). -/
def uniqueInfiniteComponent {ω : Configuration d} (h : HasUniqueInfiniteOpenComponent ω) :
    OpenComponent ω := h.exists.choose
```

### `infiniteComponentEvent`

Source: Lattice-Probability, `LatticeProb/Prob/Percolation/LatticeBondInfiniteEvent.lean:76`.

```lean
/-- The component of `x` is infinite (`infiniteComponentEvent`). -/
def infiniteComponentEvent (x : Vertex d) : Set (Configuration d) :=
  {ω | ((openGraph ω).connectedComponentMk x).supp.Infinite}
```

### `theta`

Source: Lattice-Probability, `LatticeProb/Prob/Percolation/LatticeBondInfiniteEvent.lean:125`.

```lean
/-- The probability that the component of the origin is infinite (`theta`). -/
def theta (d : ℕ) (p : unitInterval) : ℝ :=
  (latticeBondLaw d p).real (infiniteComponentEvent 0)
```

### `criticalProbability`

Source: Lattice-Probability, `LatticeProb/Prob/Percolation/LatticeBondCritical.lean:37`.

```lean
/-- The infimum of the parameters with positive `theta` (`criticalProbability`). -/
def criticalProbability (d : ℕ) [NeZero d] : ℝ :=
  sInf {q : ℝ | ∃ p : unitInterval, (p : ℝ) = q ∧ 0 < theta d p}
```

### `componentGraph`

Source: Lattice-Probability, `LatticeProb/Prob/Percolation/LatticeBondGraph.lean:79`.

```lean
/-- The graph on the vertices of a component (`componentGraph`). -/
abbrev componentGraph {ω : Configuration d} (C : OpenComponent ω) := C.toSimpleGraph
```

### `componentNeighborEmbedding`

Source: Lattice-Probability, `LatticeProb/Prob/Percolation/LatticeBondGraph.lean:82`.

```lean
/-- Neighbours in the component are neighbours in the open graph (`componentNeighborEmbedding`). -/
def componentNeighborEmbedding {ω : Configuration d} (C : OpenComponent ω) (x : C) :
    (componentGraph C).neighborSet x ↪ (openGraph ω).neighborSet x.val where
  toFun y := ⟨y.val.val, y.property⟩
  inj' _ _ h := Subtype.ext <| Subtype.ext <|
    congrArg (fun t : (openGraph ω).neighborSet x.val => t.val) h
```

### `componentGraphLocallyFinite`

Source: Lattice-Probability, `LatticeProb/Prob/Percolation/LatticeBondGraph.lean:92`.

```lean
/-- (`componentGraphLocallyFinite`) -/
instance componentGraphLocallyFinite {ω : Configuration d} (C : OpenComponent ω) :
    (componentGraph C).LocallyFinite := fun x =>
  Fintype.ofInjective (componentNeighborEmbedding C x) (componentNeighborEmbedding C x).injective
```

### `componentLaplacian`

Source: Lattice-Probability, `LatticeProb/Prob/Percolation/LatticeBondGraph.lean:107`.

```lean
/-- `Δu(x)`, the sum of `u y - u x` over the open neighbours `y` of `x` (`componentLaplacian`). -/
def componentLaplacian {ω : Configuration d} (C : OpenComponent ω) (u : C → ℝ) (x : C) : ℝ :=
  ∑ y ∈ (componentGraph C).neighborFinset x, (u y - u x)
```

### `latticeEuclideanEmbedding`

Source: Lattice-Probability, `LatticeProb/Prob/Percolation/LatticeClusterBall.lean:20`.

```lean
/-- The inclusion of `ℤ^d` into Euclidean space (`latticeEuclideanEmbedding`). -/
def latticeEuclideanEmbedding : Vertex d ↪ EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (fun i => (x i : ℝ))
  inj' x y h := by
    funext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i) h
    change (x i : ℝ) = (y i : ℝ) at hi
    exact_mod_cast hi
```

### `finite_componentEuclideanBall`

Source: Lattice-Probability, `LatticeProb/Prob/Percolation/LatticeClusterBall.lean:50`.

```lean
/-- A ball holds finitely many vertices of a component (`finite_componentEuclideanBall`). -/
theorem finite_componentEuclideanBall {ω : Configuration d} (C : OpenComponent ω)
    (z : Vertex d) (r : ℝ) :
    {x : C | dist (latticeEuclideanEmbedding x.val) (latticeEuclideanEmbedding z) < r}.Finite := by
  have h : {x : Vertex d | dist (latticeEuclideanEmbedding x) (latticeEuclideanEmbedding z) < r}.Finite := by
    refine (Set.Finite.pi' fun i : Fin d => Set.finite_Icc (z i - ⌈r⌉) (z i + ⌈r⌉)).subset ?_
    intro x hx i
    have hi := PiLp.norm_apply_le (latticeEuclideanEmbedding x - latticeEuclideanEmbedding z) i
    change |(x i : ℝ) - (z i : ℝ)| ≤ ‖latticeEuclideanEmbedding x - latticeEuclideanEmbedding z‖ at hi
    have hb : |(x i : ℝ) - (z i : ℝ)| ≤ (⌈r⌉ : ℝ) :=
      (hi.trans_lt (show ‖latticeEuclideanEmbedding x - latticeEuclideanEmbedding z‖ < r from hx)).le.trans
        (Int.le_ceil r)
    obtain ⟨hl, hu⟩ := abs_le.mp hb
    exact ⟨by exact_mod_cast (by linarith : (z i : ℝ) - (⌈r⌉ : ℝ) ≤ (x i : ℝ)),
      by exact_mod_cast (by linarith : (x i : ℝ) ≤ (z i : ℝ) + (⌈r⌉ : ℝ))⟩
  exact h.preimage Subtype.val_injective.injOn
```

### `componentEuclideanBall`

Source: Lattice-Probability, `LatticeProb/Prob/Percolation/LatticeClusterBall.lean:57`.

```lean
/-- The vertices of a component in the open ball of radius `r` about `z` (`componentEuclideanBall`). -/
def componentEuclideanBall {ω : Configuration d} (C : OpenComponent ω) (z : Vertex d) (r : ℝ) : Finset C :=
  (finite_componentEuclideanBall C z r).toFinset
```

### `componentBallL2`

Source: Lattice-Probability, `LatticeProb/Prob/Percolation/LatticeClusterL2.lean:20`.

```lean
/-- The normalized `L²` norm on that ball, `0` if the ball is empty (`componentBallL2`). -/
def componentBallL2 {ω : Configuration d} (C : OpenComponent ω) (z : Vertex d) (r : ℝ) (u : C → ℝ) : ℝ :=
  Real.sqrt ((∑ x ∈ componentEuclideanBall C z r, (u x) ^ 2) / ((componentEuclideanBall C z r).card : ℝ))
```

### `componentL2Subpolynomial`

Source: Lattice-Probability, `LatticeProb/Prob/Percolation/LatticeHarmonicGrowth.lean:24`.

```lean
/-- The growth condition of order `k` (`componentL2Subpolynomial`). -/
def componentL2Subpolynomial {ω : Configuration d} (C : OpenComponent ω) (k : ℕ) (u : C → ℝ) : Prop :=
  Tendsto (fun R : ℝ => (R ^ (k + 1))⁻¹ * componentBallL2 C 0 R u) atTop (nhds 0)
```

### `harmonicGrowthSpace`

Source: Lattice-Probability, `LatticeProb/Prob/Percolation/LatticeHarmonicGrowth.lean:90`.

```lean
/-- `A_k`: harmonic functions of growth order `k` (`harmonicGrowthSpace`). The library makes this a
submodule; only membership enters the statement, so the set is enough. -/
def harmonicGrowthSpace {ω : Configuration d} (C : OpenComponent ω) (k : ℕ) : Set (C → ℝ) :=
  {u | (∀ x, componentLaplacian C u x = 0) ∧ componentL2Subpolynomial C k u}
```

### `componentSlope`

Source: Lattice-Probability, `LatticeProb/Prob/Percolation/CorrectedPlaneCharacterization.lean:24`.

```lean
/-- The linear function of slope `p` (`componentSlope`). -/
def componentSlope {ω : Configuration d} (C : OpenComponent ω) (p : Fin d → ℝ) (x : C) : ℝ :=
  ∑ i, p i * (x.val i : ℝ)
```

### `componentSlopeAsymptotics`

Source: Lattice-Probability, `LatticeProb/Prob/Percolation/CorrectedPlaneCharacterization.lean:28`.

```lean
/-- `u` has slope `p` up to a sublinear error (`componentSlopeAsymptotics`). -/
def componentSlopeAsymptotics {ω : Configuration d} (C : OpenComponent ω) (p : Fin d → ℝ)
    (u : C → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
    ∀ x ∈ componentEuclideanBall C 0 R, |u x - componentSlope C p x| ≤ ε * R
```

### `IsCorrectedPlane`

Source: Lattice-Probability, `LatticeProb/Prob/Percolation/CorrectedPlaneCharacterization.lean:35`.

```lean
/-- A corrected plane of slope `p` (`IsCorrectedPlane`). -/
def IsCorrectedPlane {ω : Configuration d} (C : OpenComponent ω) (p : Fin d → ℝ) (u : C → ℝ) : Prop :=
  u ∈ harmonicGrowthSpace C 1 ∧ componentSlopeAsymptotics C p u
```
