# The statement and every definition it uses

The closing theorem is `IntegerRigidity.integerRigidity : IntegerRigidity.IntegerRigidityTheorem`
(`IntegerRigidity/Theorem.lean:20`). Below is the same statement as `IntegerRigidityAudit/` writes it, with Mathlib only. Each
definition is followed by its source. `IntegerRigidityAudit/Solution.lean` proves the statement in this form from the theorem
of the library.

Lattice-Probability is at commit `7512f4fbbc3e3d3ecf3e1af8a450ca7f4f082069`, Mathlib at
`81a5d257c8e410db227a6665ed08f64fea08e997`.

## Where Lean says more or less than the words of the README

- "Almost surely there is exactly one infinite cluster, and ..." is written `∀ᵐ ω, ∃ h : HasUniqueInfiniteOpenComponent ω, ...`.
- A function on `Q_R ∩ C∞` is written as a function on all of `C∞` that is harmonic at the vertices of the interior of `Q_R`.
  Only its values on `Q_R` enter there, and only its values on `Q_r`, `r < R`, are restricted.
- `torsionOrder C r R` is the number of torsion elements of `ℤ^(Q_r ∩ C∞) / V_r(R)`, which is `|T(Q_r, Q_R)|`.
- A corrected plane is any harmonic function with the prescribed slope and at most linear growth; no additive constant is
  fixed, and only its differences enter.
- Lean asserts that harmonic coordinates exist and that the other claims hold for every choice of them.
- That `Q_r` has an edge as in part 2 for all large `r` is part of the statement, so part 2 is not empty.
- The range of `p` is not empty, since `p_c(d) < 1` for `d ≥ 2`. This is not part of the statement; it is
  `Rigidity.Percolation.criticalProbability_lt_one` of Percolation-Cluster-Homogenization.

## The closing theorem

```lean
/-- For `d ≥ 2` and `p` above the critical probability, with `p < 1`, the integer-valued harmonic
functions on the percolation cluster are rigid, in the sense of `IntegerRigidityAt`. -/
theorem integerRigidity : IntegerRigidityTheorem :=
  integerRigidity_of_elementary Supply.reversalPiece_holds Supply.zeroPiece_holds
    Supply.mergePiece_holds Supply.complementPiece_holds Supply.shiftPiece_holds
    Supply.pigeonPiece_holds Supply.sizePiece_holds Supply.memPiece_holds supplyPiece_holds
```

## The statements

### `IntegerRigidityTheorem`

Source: `IntegerRigidity/Statements.lean:107`.

```lean
/-- The result: the theorem for every `d ≥ 2` and every supercritical `p < 1`. At `p = 1` part 1
is false (`x ↦ x_1`), so `p < 1` is needed. The range of `p` is not empty because `p_c(d) < 1` for
`d ≥ 2` (`Rigidity.Percolation.criticalProbability_lt_one` in the library
percolation-cluster-homogenization, which this file does not import). -/
def IntegerRigidityTheorem : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ p : unitInterval,
    criticalProbability d < (p : ℝ) → (p : ℝ) < 1 → IntegerRigidityAt d p
```

### `IntegerRigidityAt`

Source: `IntegerRigidity/Statements.lean:91`.

```lean
/-- The theorem at one `d` and `p`, together with the claim that from some
`r` onwards there is an edge as in part 2 (so that part 2 is not empty). -/
def IntegerRigidityAt (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∃ h : HasUniqueInfiniteOpenComponent ω,
    -- part 1
    (∀ u : uniqueInfiniteComponent h → ℤ,
      (∀ x, componentLaplacian (uniqueInfiniteComponent h) (fun y => (u y : ℝ)) x = 0) →
      ∀ x y, u x = u y) ∧
    (∃ Φ, IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ) ∧
    ∀ Φ, IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ →
      (∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → PlaneDrop (uniqueInfiniteComponent h) Φ r) ∧
      -- part 2
      ∀ r : ℕ, 1 ≤ r → PlaneDrop (uniqueInfiniteComponent h) Φ r →
        Tendsto (fun R : ℕ => torsionOrder (uniqueInfiniteComponent h) r R) atTop atTop
```

### `cube`

Source: `IntegerRigidity/Statements.lean:55`.

```lean
/-- `Q_R(x)`. -/
def cube (x : Vertex d) (R : ℕ) : Set (Vertex d) := {y | ∀ i, |y i - x i| ≤ (R : ℤ)}
```

### `innerCube`

Source: `IntegerRigidity/Statements.lean:58`.

```lean
/-- The interior `Q_R°(x)`. -/
def innerCube (x : Vertex d) (R : ℕ) : Set (Vertex d) := {y | ∀ i, |y i - x i| < (R : ℤ)}
```

### `HarmonicOnSet`

Source: `IntegerRigidity/Statements.lean:61`.

```lean
/-- `u` is harmonic at every vertex of the component that lies in `S`. -/
def HarmonicOnSet (C : OpenComponent ω) (S : Set (Vertex d)) (u : C → ℝ) : Prop :=
  ∀ y : C, y.val ∈ S → componentLaplacian C u y = 0
```

### `restrictionLattice`

Source: `IntegerRigidity/Statements.lean:66`.

```lean
/-- `V_r(R)`: the restrictions to `Q_r ∩ C` of the integer functions harmonic in the
interior of `Q_R`. -/
def restrictionLattice (C : OpenComponent ω) (r R : ℕ) :
    AddSubgroup ({y : C // y.val ∈ cube (0 : Vertex d) r} → ℤ) :=
  AddSubgroup.closure {v | ∃ u : C → ℤ,
    HarmonicOnSet C (innerCube 0 R) (fun y => (u y : ℝ)) ∧ ∀ y, v y = u y.val}
```

### `torsionOrder`

Source: `IntegerRigidity/Statements.lean:73`.

```lean
/-- `|T(Q_r, Q_R)|`. The quotient is a finitely generated group, so its torsion is finite and
`Nat.card` is its true order. -/
noncomputable def torsionOrder (C : OpenComponent ω) (r R : ℕ) : ℕ :=
  Nat.card (AddCommGroup.torsion
    (({y : C // y.val ∈ cube (0 : Vertex d) r} → ℤ) ⧸ restrictionLattice C r R))
```

### `IsHarmonicCoordinates`

Source: `IntegerRigidity/Statements.lean:78`.

```lean
/-- The corrected plane `Φ`: `Φ i` has slope the i-th unit vector. -/
def IsHarmonicCoordinates (C : OpenComponent ω) (Φ : Fin d → C → ℝ) : Prop :=
  ∀ i : Fin d, IsCorrectedPlane C (Pi.single i 1) (Φ i)
```

### `PlaneDrop`

Source: `IntegerRigidity/Statements.lean:83`.

```lean
/-- `Q_r` contains an open edge of the component along which `Φ` is not constant. -/
def PlaneDrop (C : OpenComponent ω) (Φ : Fin d → C → ℝ) (r : ℕ) : Prop :=
  ∃ a b : C, a.val ∈ cube (0 : Vertex d) r ∧ b.val ∈ cube (0 : Vertex d) r ∧
    (openGraph ω).Adj a.val b.val ∧ ∃ i, Φ i a ≠ Φ i b
```

### `Vertex`

Source: `LatticeProb/Prob/Percolation/LatticeBondModel.lean:18` of Lattice-Probability.

```lean
/-- Integer-coordinate vertices of the lattice (`Site`, `Vertex`). -/
abbrev Vertex (d : ℕ) := Fin d → ℤ
```

### `unit`

Source: `LatticeProb/Site.lean:22` of Lattice-Probability.

```lean
/-- The unit vector in direction `i` (`unit`). -/
def unit {d : ℕ} (i : Fin d) : Vertex d := Pi.single i 1
```

### `lattice`

Source: `LatticeProb/Site.lean:30` of Lattice-Probability.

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

Source: `LatticeProb/Prob/Percolation/LatticeBondModel.lean:24` of Lattice-Probability.

```lean
/-- Unordered nearest-neighbor bonds (`Bond`). -/
abbrev Bond (d : ℕ) :=
  {e : Sym2 (Vertex d) // ∃ x y : Vertex d, e = s(x, y) ∧ (∑ i, |x i - y i|) = 1}
```

### `Configuration`

Source: `LatticeProb/Prob/Percolation/LatticeBondModel.lean:29` of Lattice-Probability.

```lean
/-- An open or closed status of every bond (`Configuration`). -/
abbrev Configuration (d : ℕ) := Bond d → Bool
```

### `bondOfAdjacent`

Source: `LatticeProb/Prob/Percolation/LatticeBondModel.lean:86` of Lattice-Probability.

```lean
/-- The bond between two adjacent vertices (`bondOfAdjacent`). -/
def bondOfAdjacent {x y : Vertex d} (h : (lattice d).Adj x y) : Bond d :=
  ⟨s(x, y), x, y, rfl, by
    obtain ⟨i, rfl | rfl⟩ := h <;> simp [unit, Pi.single_apply, apply_ite abs]⟩
```

### `latticeBondLaw`

Source: `LatticeProb/Prob/Percolation/LatticeBondProbability.lean:20` of Lattice-Probability.

```lean
/-- Each bond is open with probability `p`, independently (`latticeBondLaw`). -/
def latticeBondLaw (d : ℕ) (p : unitInterval) : Measure (Configuration d) :=
  Measure.infinitePi (fun _ : Bond d => bernoulliMeasure true false p)
```

### `openGraph`

Source: `LatticeProb/Prob/Percolation/LatticeBondGraph.lean:20` of Lattice-Probability.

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

Source: `LatticeProb/Prob/Percolation/LatticeBondGraph.lean:35` of Lattice-Probability.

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

Source: `LatticeProb/Prob/Percolation/LatticeBondGraph.lean:68` of Lattice-Probability.

```lean
/-- Connected components of the open graph (`OpenComponent`). -/
abbrev OpenComponent (ω : Configuration d) := (openGraph ω).ConnectedComponent
```

### `HasUniqueInfiniteOpenComponent`

Source: `LatticeProb/Prob/Percolation/LatticeBondGraph.lean:75` of Lattice-Probability.

```lean
/-- There is exactly one infinite open component (`HasUniqueInfiniteOpenComponent`). -/
def HasUniqueInfiniteOpenComponent (ω : Configuration d) : Prop :=
  ∃! C : OpenComponent ω, C.supp.Infinite
```

### `uniqueInfiniteComponent`

Source: `LatticeProb/Prob/Percolation/LatticeUniqueCluster.lean:43` of Lattice-Probability.

```lean
/-- That component (`uniqueInfiniteComponent`, `LatticeUniqueCluster.lean`). -/
def uniqueInfiniteComponent {ω : Configuration d} (h : HasUniqueInfiniteOpenComponent ω) :
    OpenComponent ω := h.exists.choose
```

### `infiniteComponentEvent`

Source: `LatticeProb/Prob/Percolation/LatticeBondInfiniteEvent.lean:76` of Lattice-Probability.

```lean
/-- The component of `x` is infinite (`infiniteComponentEvent`). -/
def infiniteComponentEvent (x : Vertex d) : Set (Configuration d) :=
  {ω | ((openGraph ω).connectedComponentMk x).supp.Infinite}
```

### `theta`

Source: `LatticeProb/Prob/Percolation/LatticeBondInfiniteEvent.lean:125` of Lattice-Probability.

```lean
/-- The probability that the component of the origin is infinite (`theta`). -/
def theta (d : ℕ) (p : unitInterval) : ℝ :=
  (latticeBondLaw d p).real (infiniteComponentEvent 0)
```

### `criticalProbability`

Source: `LatticeProb/Prob/Percolation/LatticeBondCritical.lean:37` of Lattice-Probability.

```lean
/-- The infimum of the parameters with positive `theta` (`criticalProbability`). -/
def criticalProbability (d : ℕ) [NeZero d] : ℝ :=
  sInf {q : ℝ | ∃ p : unitInterval, (p : ℝ) = q ∧ 0 < theta d p}
```

### `componentGraph`

Source: `LatticeProb/Prob/Percolation/LatticeBondGraph.lean:79` of Lattice-Probability.

```lean
/-- The graph on the vertices of a component (`componentGraph`). -/
abbrev componentGraph {ω : Configuration d} (C : OpenComponent ω) := C.toSimpleGraph
```

### `componentNeighborEmbedding`

Source: `LatticeProb/Prob/Percolation/LatticeBondGraph.lean:82` of Lattice-Probability.

```lean
/-- Neighbours in the component are neighbours in the open graph (`componentNeighborEmbedding`). -/
def componentNeighborEmbedding {ω : Configuration d} (C : OpenComponent ω) (x : C) :
    (componentGraph C).neighborSet x ↪ (openGraph ω).neighborSet x.val where
  toFun y := ⟨y.val.val, y.property⟩
  inj' _ _ h := Subtype.ext <| Subtype.ext <|
    congrArg (fun t : (openGraph ω).neighborSet x.val => t.val) h
```

### `componentGraphLocallyFinite`

Source: `LatticeProb/Prob/Percolation/LatticeBondGraph.lean:92` of Lattice-Probability.

```lean
/-- (`componentGraphLocallyFinite`) -/
instance componentGraphLocallyFinite {ω : Configuration d} (C : OpenComponent ω) :
    (componentGraph C).LocallyFinite := fun x =>
  Fintype.ofInjective (componentNeighborEmbedding C x) (componentNeighborEmbedding C x).injective
```

### `componentLaplacian`

Source: `LatticeProb/Prob/Percolation/LatticeBondGraph.lean:107` of Lattice-Probability.

```lean
/-- `Δu(x)`, the sum of `u y - u x` over the open neighbours `y` of `x` (`componentLaplacian`). -/
def componentLaplacian {ω : Configuration d} (C : OpenComponent ω) (u : C → ℝ) (x : C) : ℝ :=
  ∑ y ∈ (componentGraph C).neighborFinset x, (u y - u x)
```

### `latticeEuclideanEmbedding`

Source: `LatticeProb/Prob/Percolation/LatticeClusterBall.lean:20` of Lattice-Probability.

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

### `finite_latticeEuclideanBall`

Source: `LatticeProb/Prob/Percolation/LatticeClusterBall.lean:30` of Lattice-Probability.

```lean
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
```

### `finite_componentEuclideanBall`

Source: `LatticeProb/Prob/Percolation/LatticeClusterBall.lean:50` of Lattice-Probability.

```lean
/-- A component meets a Euclidean ball in a finite set (`finite_componentEuclideanBall`). -/
theorem finite_componentEuclideanBall {ω : Configuration d} (C : OpenComponent ω) (z : Vertex d) (r : ℝ) :
    {x : C | dist (latticeEuclideanEmbedding x.val) (latticeEuclideanEmbedding z) < r}.Finite :=
  (finite_latticeEuclideanBall z r).preimage Subtype.val_injective.injOn
```

### `componentEuclideanBall`

Source: `LatticeProb/Prob/Percolation/LatticeClusterBall.lean:57` of Lattice-Probability.

```lean
/-- The vertices of the component in the ball (`componentEuclideanBall`). -/
def componentEuclideanBall {ω : Configuration d} (C : OpenComponent ω) (z : Vertex d) (r : ℝ) : Finset C :=
  (finite_componentEuclideanBall C z r).toFinset
```

### `componentBallL2`

Source: `LatticeProb/Prob/Percolation/LatticeClusterL2.lean:20` of Lattice-Probability.

```lean
/-- The normalized `L²` norm on the ball (`componentBallL2`). -/
def componentBallL2 {ω : Configuration d} (C : OpenComponent ω) (z : Vertex d) (r : ℝ) (u : C → ℝ) : ℝ :=
  Real.sqrt ((∑ x ∈ componentEuclideanBall C z r, (u x) ^ 2) / ((componentEuclideanBall C z r).card : ℝ))
```

### `componentL2Subpolynomial`

Source: `LatticeProb/Prob/Percolation/LatticeHarmonicGrowth.lean:24` of Lattice-Probability.

```lean
/-- Growth slower than `R ^ (k + 1)` (`componentL2Subpolynomial`). -/
def componentL2Subpolynomial {ω : Configuration d} (C : OpenComponent ω) (k : ℕ) (u : C → ℝ) : Prop :=
  Tendsto (fun R : ℝ => (R ^ (k + 1))⁻¹ * componentBallL2 C 0 R u) atTop (nhds 0)
```

### `componentSlope`

Source: `LatticeProb/Prob/Percolation/CorrectedPlaneCharacterization.lean:24` of Lattice-Probability.

```lean
/-- The linear function of slope `p` (`componentSlope`). -/
def componentSlope {ω : Configuration d} (C : OpenComponent ω) (p : Fin d → ℝ) (x : C) : ℝ :=
  ∑ i, p i * (x.val i : ℝ)
```

### `componentSlopeAsymptotics`

Source: `LatticeProb/Prob/Percolation/CorrectedPlaneCharacterization.lean:28` of Lattice-Probability.

```lean
/-- `u` differs from the linear function by less than `ε R` on the ball of radius `R`, for all large `R`
(`componentSlopeAsymptotics`). -/
def componentSlopeAsymptotics {ω : Configuration d} (C : OpenComponent ω) (p : Fin d → ℝ) (u : C → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
    ∀ x ∈ componentEuclideanBall C 0 R, |u x - componentSlope C p x| ≤ ε * R
```

### `IsCorrectedPlane`

Source: `LatticeProb/Prob/Percolation/CorrectedPlaneCharacterization.lean:35` of Lattice-Probability.

```lean
/-- A harmonic function of at most linear growth with slope `p` at infinity (`IsCorrectedPlane`). The library
writes the first part as membership in the space `harmonicGrowthSpace C 1`. -/
def IsCorrectedPlane {ω : Configuration d} (C : OpenComponent ω) (p : Fin d → ℝ) (u : C → ℝ) : Prop :=
  ((∀ x, componentLaplacian C u x = 0) ∧ componentL2Subpolynomial C 1 u) ∧ componentSlopeAsymptotics C p u
```
