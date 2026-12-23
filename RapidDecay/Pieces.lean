/-
Rigidity of harmonic functions on the supercritical percolation cluster: exact statements of the
pieces from which the four theorems follow (file Root.lean). Definitions and statements only;
nothing is proved in this file.

Form of the statements:
* A statement about almost every configuration is written `∀ᵐ ω, ∀ h, ...`, where `h` says that
  there is exactly one infinite open component. The existence of such an `h` is `UniqueCluster`.
* A statement without a measure holds for every configuration ("deterministic").
* Two configurations that differ in one bond have different types of functions on their clusters.
  Sources are therefore functions on all of `ℤ^d`, and the clusters are compared by their sets of
  vertices.
-/
import RapidDecay.Statements

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology Classical

namespace RigidityDecay

open LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d}

/-! ### Definitions -/

/-- The bond between `x` and `x + e_i`. -/
def dirBond (x : Vertex d) (i : Fin d) : Bond d :=
  ⟨s(x, x + Pi.single i 1), x, x + Pi.single i 1, rfl, by
    have h : ∀ j, |x j - (x + (Pi.single i 1 : Vertex d)) j| = if j = i then 1 else 0 := by
      intro j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [Finset.sum_congr rfl fun j _ => h j]
    simp⟩

/-- The configuration `ω^e`: the value at one bond is changed. -/
noncomputable def flipBond (ω : Configuration d) (b : Bond d) : Configuration d :=
  fun b' => if b' = b then !(ω b') else ω b'

/-- The dipole `b_e` of a bond. -/
noncomputable def dipole (C : OpenComponent ω) (e : C × C) (x : C) : ℝ :=
  (if x = e.1 then 1 else 0) - (if x = e.2 then 1 else 0)

/-- Number of directed bonds with base point in the open ball of radius `R` about 0 whose change
leads out of `H`. -/
noncomputable def leaveCount (H : Set (Configuration d)) (ω : Configuration d) (R : ℝ) : ℕ :=
  {a : Vertex d × Fin d |
    dist (latticeEuclideanEmbedding a.1) (latticeEuclideanEmbedding 0) < R ∧
      flipBond ω (dirBond a.1 a.2) ∉ H}.ncard

/-- The event `H` in the proof of Theorem 1.1, for one integer source `f` and the slope
`e_1`. -/
def badEvent [NeZero d] (f : Vertex d → ℤ) : Set (Configuration d) :=
  {ω | ∃ h : HasUniqueInfiniteOpenComponent ω,
    (∀ x, f x ≠ 0 → x ∈ (uniqueInfiniteComponent h).supp) ∧
    (∑ᶠ x : uniqueInfiniteComponent h, (f x.val : ℝ)) = 0 ∧
    (∀ l, IsCorrectedPlane (uniqueInfiniteComponent h) (Pi.single 0 1) l →
      (∑ᶠ x : uniqueInfiniteComponent h, (f x.val : ℝ) * l x) = 0) ∧
    ∃ u, IsPotential (uniqueInfiniteComponent h) (fun x => (f x.val : ℝ)) u ∧
      ¬ (Function.support u).Finite}

/-- The event `H_D` of the proof of Theorem 1.2, with `n = D.card`: the cluster contains `D`, and
there are `f` vanishing outside `D`, with `∑ f q = 0` for all `q ∈ A_(n+1)`, and a potential of `f`
whose support is infinite. -/
def momentEvent (D : Finset (Vertex d)) : Set (Configuration d) :=
  {ω | ∃ h : HasUniqueInfiniteOpenComponent ω,
    (∀ z ∈ D, z ∈ (uniqueInfiniteComponent h).supp) ∧
    ∃ f : Vertex d → ℝ, (∀ x, x ∉ D → f x = 0) ∧
      (∀ q ∈ harmonicGrowthSpace (uniqueInfiniteComponent h) (D.card + 1),
        (∑ᶠ x : uniqueInfiniteComponent h, f x.val * q x) = 0) ∧
      ∃ u, IsPotential (uniqueInfiniteComponent h) (fun x => f x.val) u ∧
        ¬ (Function.support u).Finite}

/-- Corrected planes on `C` exist, are unique up to a constant, and exhaust `A_1`. The body
of the library statement `SupercriticalBondCorrectorInput`. -/
def PlanesAt (C : OpenComponent ω) : Prop :=
  (∀ q : Fin d → ℝ, ∀ o : C, ∃! u : C → ℝ, IsCorrectedPlane C q u ∧ u o = 0) ∧
  (∀ u : C → ℝ, u ∈ harmonicGrowthSpace C 1 → ∃! q : Fin d → ℝ, IsCorrectedPlane C q u)

/-! ### Inputs -/

/-- A1. -/
def UniqueCluster (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, HasUniqueInfiniteOpenComponent ω

/-- A8. Every source with finite support has a potential. -/
def PotentialExists (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
    ∀ f : uniqueInfiniteComponent h → ℝ, (Function.support f).Finite →
      ∃ u, IsPotential (uniqueInfiniteComponent h) f u

/-- A9. -/
def PlaneInput (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
    PlanesAt (uniqueInfiniteComponent h)

/-- `A_0` consists of the constants. -/
def OrderZeroConst (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
    ∀ q ∈ harmonicGrowthSpace (uniqueInfiniteComponent h) 0, ∃ c : ℝ, ∀ x, q x = c

/-- S1. A property of almost every configuration survives the change of any one bond. -/
def FlipStable (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ A : Set (Configuration d), (∀ᵐ ω ∂latticeBondLaw d p, ω ∈ A) →
    ∀ᵐ ω ∂latticeBondLaw d p, ∀ b : Bond d, flipBond ω b ∈ A

/-! ### Deterministic lemmas -/

/-- S2. A potential is unique, by the maximum principle. -/
def PotentialUnique (d : ℕ) : Prop :=
  ∀ (ω : Configuration d) (h : HasUniqueInfiniteOpenComponent ω)
    (f u v : uniqueInfiniteComponent h → ℝ),
    IsPotential (uniqueInfiniteComponent h) f u → IsPotential (uniqueInfiniteComponent h) f v →
      u = v

/-- The source of a function
`u` with finite support is orthogonal to every function that is harmonic on the support of `u`. -/
def FiniteOrthogonal (d : ℕ) : Prop :=
  ∀ (ω : Configuration d) (C : OpenComponent ω) (f u g : C → ℝ),
    (Function.support u).Finite → IsSolution C f u →
      (∀ x, u x ≠ 0 → componentLaplacian C g x = 0) → (∑ᶠ x, f x * g x) = 0

/-- S5: closing an open edge on which some corrected plane is not
constant leaves the vertices of the infinite component the same. -/
def SameVertices (d : ℕ) : Prop :=
  ∀ (ω : Configuration d) (h : HasUniqueInfiniteOpenComponent ω)
    (e : uniqueInfiniteComponent h × uniqueInfiniteComponent h) (i : Fin d),
    (openGraph ω).Adj e.1.val e.2.val → e.2.val = e.1.val + Pi.single i 1 →
    ∀ (q : Fin d → ℝ) (l : uniqueInfiniteComponent h → ℝ),
      IsCorrectedPlane (uniqueInfiniteComponent h) q l → l e.1 ≠ l e.2 →
      ∀ h' : HasUniqueInfiniteOpenComponent (flipBond ω (dirBond e.1.val i)),
        (uniqueInfiniteComponent h').supp = (uniqueInfiniteComponent h).supp

/-- S6 for Theorem 1.1: the pairing of the source with the corrected plane
after the change. `r` is the resistance `r_e` of the bond. -/
def PlaneAfterFlip (d : ℕ) : Prop :=
  ∀ (ω : Configuration d) (h : HasUniqueInfiniteOpenComponent ω)
    (e : uniqueInfiniteComponent h × uniqueInfiniteComponent h) (i : Fin d),
    (openGraph ω).Adj e.1.val e.2.val → e.2.val = e.1.val + Pi.single i 1 →
    ∀ h' : HasUniqueInfiniteOpenComponent (flipBond ω (dirBond e.1.val i)),
      (uniqueInfiniteComponent h').supp = (uniqueInfiniteComponent h).supp →
      (∀ g : uniqueInfiniteComponent h' → ℝ, (Function.support g).Finite →
        ∃ v, IsPotential (uniqueInfiniteComponent h') g v) →
      (∀ (q : Fin d → ℝ) (l₁ l₂ : uniqueInfiniteComponent h → ℝ),
        IsCorrectedPlane (uniqueInfiniteComponent h) q l₁ →
        IsCorrectedPlane (uniqueInfiniteComponent h) q l₂ → ∃ c : ℝ, ∀ x, l₁ x = l₂ x + c) →
      ∃ r : ℝ, 0 ≤ r ∧
        ∀ (f : Vertex d → ℝ), (Function.support f).Finite →
          (∀ x, f x ≠ 0 → x ∈ (uniqueInfiniteComponent h).supp) →
          (∑ᶠ x : uniqueInfiniteComponent h, f x.val) = 0 →
          ∀ (q : Fin d → ℝ) (l u : uniqueInfiniteComponent h → ℝ)
            (l' : uniqueInfiniteComponent h' → ℝ),
            IsCorrectedPlane (uniqueInfiniteComponent h) q l →
            IsCorrectedPlane (uniqueInfiniteComponent h') q l' →
            (∑ᶠ x : uniqueInfiniteComponent h, f x.val * l x) = 0 →
            IsPotential (uniqueInfiniteComponent h) (fun x => f x.val) u →
            (∑ᶠ x : uniqueInfiniteComponent h', f x.val * l' x) =
              (1 + r) * (u e.1 - u e.2) * (l e.1 - l e.2)

/-! ### Moments and decay -/

/-- S4 (i) for `j = k ≥ 0`. -/
def DecayOfOrthogonal (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
    ∀ (k : ℕ) (f u : uniqueInfiniteComponent h → ℝ), (Function.support f).Finite →
      (∀ q ∈ harmonicGrowthSpace (uniqueInfiniteComponent h) k, (∑ᶠ x, f x * q x) = 0) →
      IsPotential (uniqueInfiniteComponent h) f u →
      ∃ M : ℝ, ∀ x, (1 + enorm' x) ^ (d - 1 + k) * |u x| ≤ M

/-- S4 (iii), first implication: fast decay makes the source orthogonal to `A_1`. -/
def OrthogonalOfDecay (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
    ∀ f u : uniqueInfiniteComponent h → ℝ, (Function.support f).Finite →
      IsPotential (uniqueInfiniteComponent h) f u → DecaysFast (uniqueInfiniteComponent h) u →
      ∀ q ∈ harmonicGrowthSpace (uniqueInfiniteComponent h) 1, (∑ᶠ x, f x * q x) = 0

/-! ### Changing one bond -/

/-- S7. -/
def FlipLemma (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ H : Set (Configuration d), NullMeasurableSet H (latticeBondLaw d p) →
    (∀ᵐ ω ∂latticeBondLaw d p, ω ∈ H → ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
      c * R ^ d ≤ (leaveCount H ω R : ℝ)) →
    latticeBondLaw d p H = 0

/-- S13 for Theorem 1.1: the event is measurable up to a null set. -/
def BadEventMeasurable (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ f : Vertex d → ℤ, (Function.support f).Finite →
    NullMeasurableSet (badEvent f) (latticeBondLaw d p)

/-! ### Theorem 1.2 for a fixed set -/

/-- S8-S13: `P(H_D) = 0`. Its own pieces are in PiecesMoments.lean. -/
def OrthogonalNull (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ D : Finset (Vertex d), D.Nonempty → ∀ᵐ ω ∂latticeBondLaw d p, ω ∉ momentEvent D

/-! ### Densities -/

/-- S17, zero gradients are rare: among the edges on which some harmonic coordinate is not
constant, those with zero gradient of the potential have density zero. A set of edges has density
zero exactly when it does not have positive upper density. -/
def ZeroGradientRare (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
    ∀ Φ, IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ →
    ∀ f u : uniqueInfiniteComponent h → ℝ, (Function.support f).Finite →
      IsPotential (uniqueInfiniteComponent h) f u → ¬ (Function.support u).Finite →
      ¬ PositiveUpperDensity (uniqueInfiniteComponent h)
        {e | e ∈ orientedEdges (uniqueInfiniteComponent h) ∧
          (∃ i, Φ i e.1 ≠ Φ i e.2) ∧ u e.1 = u e.2}

/-- S18: the edges on which a corrected plane is not constant have positive lower
density. -/
def PlaneEdgesDense (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
    ∀ q : Fin d → ℝ, q ≠ 0 → ∀ l, IsCorrectedPlane (uniqueInfiniteComponent h) q l →
      PositiveLowerDensity (uniqueInfiniteComponent h)
        {e | e ∈ orientedEdges (uniqueInfiniteComponent h) ∧ l e.1 ≠ l e.2}

/-- Almost surely the set of oriented edges of the cluster that touch a leaf (a vertex with a single
open bond) has positive lower density. -/
def DegreeOneDense (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
    PositiveLowerDensity (uniqueInfiniteComponent h)
      {e | e ∈ orientedEdges (uniqueInfiniteComponent h) ∧
        ((componentGraph (uniqueInfiniteComponent h)).degree e.1 = 1 ∨
          (componentGraph (uniqueInfiniteComponent h)).degree e.2 = 1)}

/-! ### All pieces for one `d` and `p` -/

/-- The pieces from which Root.lean derives the seven statements. -/
structure AllPieces (d : ℕ) [NeZero d] (p : unitInterval) : Prop where
  unique : UniqueCluster d p
  potential : PotentialExists d p
  planes : PlaneInput d p
  zero : OrderZeroConst d p
  flip : FlipStable d p
  potentialUnique : PotentialUnique d
  finiteOrthogonal : FiniteOrthogonal d
  sameVertices : SameVertices d
  planeAfterFlip : PlaneAfterFlip d
  decay : DecayOfOrthogonal d p
  orthogonal : OrthogonalOfDecay d p
  flipLemma : FlipLemma d p
  measurable : BadEventMeasurable d p
  moments : OrthogonalNull d p
  rare : ZeroGradientRare d p
  planeEdges : PlaneEdgesDense d p
  degreeOne : DegreeOneDense d p

end RigidityDecay
