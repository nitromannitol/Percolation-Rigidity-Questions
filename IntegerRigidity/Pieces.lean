/-
The pieces of the proof, as statements. Definitions only.
-/
import IntegerRigidity.Statements

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology

namespace IntegerRigidity

open LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d}

/-! ### The path `P_0`, the event `E_1` and the set `S_K` (Section 2) -/

/-- The face boundary of `Q_K`: exactly one coordinate has absolute value `K`. -/
def FaceVertex (K : ℕ) (x : Vertex d) : Prop :=
  ∃ i, |x i| = (K : ℤ) ∧ ∀ j, j ≠ i → |x j| < (K : ℤ)

/-- The middle-face boundary, defined for `K ≥ 20`. -/
def MidVertex (K : ℕ) (x : Vertex d) : Prop :=
  20 ≤ K ∧ ∃ i, |x i| = (K : ℤ) ∧ ∀ j, j ≠ i → |x j| ≤ (K : ℤ) - 10

/-- `P` is a simple lattice path from `A` to `C` in `Q_K`, interior vertices inside, of length
`P.length - 1` in `[480, 12 d K + 480]`. Its first edge is `e_*`. -/
def IsBridgePath (K : ℕ) (P : List (Vertex d)) (A C : Vertex d) : Prop :=
  P.head? = some A ∧ P.getLast? = some C ∧ P.Nodup ∧ P.IsChain (nearestNeighborGraph d).Adj ∧
    (∀ v ∈ P, v ∈ cube 0 K) ∧ (∀ v ∈ P.tail.dropLast, v ∈ innerCube 0 K) ∧
    481 ≤ P.length ∧ P.length ≤ 12 * d * K + 481

/-- `{x, y}` is an edge of the path. -/
def PathEdge (P : List (Vertex d)) (x y : Vertex d) : Prop :=
  (x, y) ∈ P.zip P.tail ∨ (y, x) ∈ P.zip P.tail

/-- `ω` restricted to `E_int(z + Q_K)` lies in `E_1(z + Q_K)` (Section 2). -/
def InE1 (K : ℕ) (P : List (Vertex d)) (ω : Configuration d) (z : Vertex d) : Prop :=
  ∀ x y : Vertex d, (nearestNeighborGraph d).Adj x y → x ∈ cube z K → y ∈ cube z K →
    (x ∈ innerCube z K ∨ y ∈ innerCube z K) →
    (PathEdge P (x - z) (y - z) → (openGraph ω).Adj x y) ∧
    (¬ PathEdge P (x - z) (y - z) →
      (x ∉ innerCube z K ∨ y ∉ innerCube z K ∨ x - z ∈ P.tail.dropLast ∨
        y - z ∈ P.tail.dropLast) → ¬ (openGraph ω).Adj x y)

/-- `S_K` (Section 2). The edge `z + e_*` is open by `InE1`; it is asked to lie in the component. -/
def goodSet (C : OpenComponent ω) (K : ℕ) (P : List (Vertex d)) : Set (Vertex d) :=
  {z | InE1 K P ω z ∧ z + P.getD 0 0 ∈ C.supp}

/-- `L_*(e_0, K) ≤ L` for `e_0 = (a, b)` near `x_0` (Section 2). The property is monotone in `L`, so
no smallest radius is needed. -/
def Determines (C : OpenComponent ω) (K : ℕ) (P : List (Vertex d)) (x₀ : Vertex d) (L : ℕ)
    (a b : C) : Prop :=
  ∀ u : C → ℝ, HarmonicOnSet C (innerCube x₀ L) u →
    (∀ z ∈ goodSet C K P, cube z K ⊆ innerCube x₀ L →
      ∀ s t : C, s.val = z + P.getD 0 0 → t.val = z + P.getD 1 0 → u s = u t) →
    u a = u b

/-- The sup norm of a lattice point. -/
def supNorm (z : Vertex d) : ℕ := Finset.univ.sup fun i => (z i).natAbs

/-! ### Section 3 -/

/-- The sum of `u x - u y` over the neighbours of `x` in `W`. A true sum when `W` is a subgraph
of the lattice. -/
noncomputable def flux (W : SimpleGraph (Vertex d)) (u : Vertex d → ℝ) (x : Vertex d) : ℝ :=
  ∑ᶠ y ∈ W.neighborSet x, (u x - u y)

/-- The two properties of the bridge `W_n` of Lemma 3.1. `R` is the length of `P_0`.
Part 2 is stated for integer functions on `Q_K` harmonic inside, which implies the form of the
text. -/
def IsBridge (K : ℕ) (A C : Vertex d) (R n : ℕ) (W : SimpleGraph (Vertex d)) : Prop :=
  W ≤ nearestNeighborGraph d ∧
  (∀ x y, W.Adj x y → x ∈ cube 0 K ∧ y ∈ cube 0 K ∧ (x ∈ innerCube 0 K ∨ y ∈ innerCube 0 K)) ∧
  (∀ x y, W.Adj x y → W.Reachable A x) ∧
  (∀ u : Vertex d → ℝ, (∀ x ∈ innerCube (0 : Vertex d) K, flux W u x = 0) →
    ∀ x ∈ cube (0 : Vertex d) K, x ∉ innerCube (0 : Vertex d) K →
      flux W u x = if x = A then (u A - u C) / R else if x = C then (u C - u A) / R else 0) ∧
  (∀ u : Vertex d → ℤ, (∀ x ∈ innerCube (0 : Vertex d) K, flux W (fun y => (u y : ℝ)) x = 0) →
    ∃ I : ℤ, u C - u A = R * I ∧ (n : ℤ) ∣ 480 * I)

/-- Piece B: Lemma 3.1. Deterministic. -/
def BridgePiece (d : ℕ) : Prop :=
  ∃ c₅ : ℝ, 0 < c₅ ∧ ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ A C : Vertex d,
    FaceVertex K A → MidVertex K C → A ≠ C →
    ∃ P : List (Vertex d), IsBridgePath K P A C ∧
      ∀ n ∈ boundedQuotientDenominators 5, 1000 ≤ n → (n : ℝ) ≤ Real.exp (c₅ * (K : ℝ) ^ d) →
        ∃ W : SimpleGraph (Vertex d), IsBridge K A C (P.length - 1) n W

/-- Piece Q: Lemma 3.2, with the constant `c_* = c₅ log 2 / (16 log 6)`. -/
def PrimeProductPiece (d : ℕ) : Prop :=
  ∀ c₅ : ℝ, 0 < c₅ → ∀ᶠ K : ℕ in atTop, ∃ Q : Finset ℕ,
    (∀ q ∈ Q, q.Prime ∧ 12 * d * K + 480 < q ∧
      ∃ n ∈ boundedQuotientDenominators 5, 1000 ≤ n ∧
        (n : ℝ) ≤ Real.exp (c₅ * (K : ℝ) ^ d) ∧ q ∣ n) ∧
    Real.exp (Real.exp (c₅ * Real.log 2 / (16 * Real.log 6) * (K : ℝ) ^ d)) ≤
      ((∏ q ∈ Q, q : ℕ) : ℝ)

/-- Piece T: the proof of Proposition 3.1, for one prime. -/
def TransferPiece (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ (K : ℕ) (P : List (Vertex d)) (A C : Vertex d), IsBridgePath K P A C →
    ∀ (n : ℕ) (W : SimpleGraph (Vertex d)), IsBridge K A C (P.length - 1) n W →
    ∀ q : ℕ, q.Prime → q ∣ n → 12 * d * K + 480 < q →
    ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
      ∀ z ∈ goodSet (uniqueInfiniteComponent h) K P, ∃ R' : ℕ, ∀ R : ℕ, supNorm z + R' ≤ R →
        ∀ u : uniqueInfiniteComponent h → ℤ,
          HarmonicOnSet (uniqueInfiniteComponent h) (innerCube 0 R) (fun y => (u y : ℝ)) →
          ∀ s t : uniqueInfiniteComponent h, s.val = z + P.getD 0 0 → t.val = z + P.getD 1 0 →
            (q : ℤ) ∣ u t - u s

/-! ### Sections 4 and 5 -/

/-- The conclusion of Proposition 4.1 for a family of paths. -/
def DensityLower (d : ℕ) [NeZero d] (p : unitInterval) (P : ℕ → List (Vertex d)) : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C₂ : ℝ, ∀ᶠ K : ℕ in atTop,
    ENNReal.ofReal (Real.exp (-(C₂ * (K : ℝ) ^ (d - 1)))) ≤
      latticeBondLaw d p {ω | ∃ h : HasUniqueInfiniteOpenComponent ω,
        (0 : Vertex d) ∈ goodSet (uniqueInfiniteComponent h) K (P K) ∧
        ∀ Φ : uniqueInfiniteComponent h → ℝ,
          IsCorrectedPlane (uniqueInfiniteComponent h) (Pi.single 0 1) Φ →
          ∀ s t : uniqueInfiniteComponent h, s.val = (P K).getD 0 0 → t.val = (P K).getD 1 0 →
            c₀ / (K : ℝ) ^ d ≤ |Φ t - Φ s|}

/-- Piece D: Lemma 4.1 and Proposition 4.1. -/
def DensityPiece (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ (K₀ : ℕ) (Pof : ℕ → Vertex d → Vertex d → List (Vertex d)),
    (∀ K : ℕ, K₀ ≤ K → ∀ A C : Vertex d, FaceVertex K A → MidVertex K C → A ≠ C →
      IsBridgePath K (Pof K A C) A C) →
    ∃ A C : ℕ → Vertex d,
      (∀ᶠ K : ℕ in atTop, FaceVertex K (A K) ∧ MidVertex K (C K) ∧ A K ≠ C K) ∧
      DensityLower d p (fun K => Pof K (A K) (C K))

/-- The bad event of Proposition 5.1 for the edge `{x₀, x₀ + e_j}`. -/
def badEvent (K : ℕ) (P : List (Vertex d)) (x₀ : Vertex d) (j : Fin d) (L : ℕ) :
    Set (Configuration d) :=
  {ω | ∃ h : HasUniqueInfiniteOpenComponent ω, ∃ a b : uniqueInfiniteComponent h,
    a.val = x₀ ∧ b.val = x₀ + Pi.single j 1 ∧ (openGraph ω).Adj a.val b.val ∧
    ¬ Determines (uniqueInfiniteComponent h) K P x₀ L a b}

/-- Piece R: Section 5, Proposition 5.1. The limit 0 is the form of the bound
`limsup ≤ ε / 2` for every `ε > 0`. The constant `c` is `c_*`; any positive value serves. -/
def RadiusPiece (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ (A C : ℕ → Vertex d) (P : ℕ → List (Vertex d)),
    (∀ᶠ K : ℕ in atTop, IsBridgePath K (P K) (A K) (C K)) → DensityLower d p P →
    ∀ c : ℝ, 0 < c → ∀ (x₀ : Vertex d) (j : Fin d),
      Tendsto (fun K : ℕ => latticeBondLaw d p
        (badEvent K (P K) x₀ j (2 * ⌊Real.exp (c * (K : ℝ) ^ d / (2 * d))⌋₊))) atTop (𝓝 0)

/-- Lemma 5.4, a part of piece R. -/
def DimensionBoundPiece : Prop :=
  ∀ (I : Type) [Fintype I] (W : Submodule ℝ (I → ℝ)) (t : ℝ), 1 ≤ t →
    ∀ S : Finset I, (∀ i ∈ S, ∃ v ∈ W, v i = 1 ∧ ∑ j, min 1 ((v j) ^ 2) ≤ t) →
      (S.card : ℝ) ≤ 24 * Module.finrank ℝ W * t

/-! ### Section 2 -/

/-- Piece H: Cramer's rule and Hadamard's inequality (Section 2). -/
def SpanPiece : Prop :=
  ∀ (V : Type) [Fintype V] (S : Set (V → ℤ)) (B : ℕ), 1 ≤ B →
    (∀ s ∈ S, ∑ i, (s i) ^ 2 ≤ (B : ℤ) ^ 2) → ∀ b : V → ℤ,
    (∀ u : V → ℝ, (∀ s ∈ S, ∑ i, (s i : ℝ) * u i = 0) → ∑ i, (b i : ℝ) * u i = 0) →
    ∃ D : ℕ, 1 ≤ D ∧ D ≤ B ^ Fintype.card V ∧ (D : ℤ) • b ∈ AddSubgroup.closure S

/-- Piece P: the identity (Section 2) on the cube of radius `2 L`. -/
def PairingPiece (d : ℕ) : Prop :=
  ∀ (ω : Configuration d) (C : OpenComponent ω) (K : ℕ) (P : List (Vertex d)) (x₀ : Vertex d)
    (L : ℕ) (a b : C), 1 ≤ L → (∀ v ∈ P, v ∈ cube (0 : Vertex d) K) → 2 ≤ P.length →
    a.val = x₀ → (openGraph ω).Adj a.val b.val → Determines C K P x₀ (2 * L) a b →
    ∃ D : ℕ, 1 ≤ D ∧ D ≤ (2 * d + 1) ^ ((4 * L + 1) ^ d) ∧
      ∀ (M : ℤ) (u : C → ℤ), HarmonicOnSet C (innerCube x₀ (2 * L)) (fun y => (u y : ℝ)) →
        (∀ z ∈ goodSet C K P, cube z K ⊆ innerCube x₀ (2 * L) →
          ∀ s t : C, s.val = z + P.getD 0 0 → t.val = z + P.getD 1 0 → M ∣ u t - u s) →
        M ∣ (D : ℤ) * (u b - u a)

/-- Piece S: the torsion bound (Section 2). -/
def TorsionPiece (d : ℕ) : Prop :=
  ∀ (ω : Configuration d) (C : OpenComponent ω) (r : ℕ) (a b : C),
    a.val ∈ cube (0 : Vertex d) r → b.val ∈ cube (0 : Vertex d) r →
    (∃ Φ : C → ℝ, (∀ x, componentLaplacian C Φ x = 0) ∧ Φ a ≠ Φ b) →
    (∀ N : ℕ, ∃ q : ℕ, N ≤ q ∧ ∀ᶠ R : ℕ in atTop, ∀ u : C → ℤ,
      HarmonicOnSet C (innerCube 0 R) (fun y => (u y : ℝ)) → (q : ℤ) ∣ u b - u a) →
    Tendsto (fun R : ℕ => torsionOrder C r R) atTop atTop

/-- Piece L: the unique cluster and the corrected plane (theorems of the libraries), and the
plane is not constant. -/
def PlanePiece (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∃ h : HasUniqueInfiniteOpenComponent ω,
    (∃ Φ, IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ) ∧
    ∀ Φ, IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ →
      ∃ a b : uniqueInfiniteComponent h, (openGraph ω).Adj a.val b.val ∧ Φ 0 a ≠ Φ 0 b

end IntegerRigidity
