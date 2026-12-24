/-
The parts of the density piece (`DensityPiece`, Lemma 4.1 and Proposition 4.1), as statements.
Definitions and `def ... : Prop` only; the parts are proved in other files, and `DRoot.lean` puts
them together. The result is about Problem 1.4.
-/
import IntegerRigidity.Pieces
import PercolationClusterHomogenization.External.WellConnected
import Rigidity.Proofs.S6.SingleExit

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology

namespace IntegerRigidity.CutD

open LatticeProb.Percolation Rigidity.External Rigidity.Proofs.S6.SingleExit

variable {d : ℕ} {ω : Configuration d}

/-! ## The configuration with the interior of `Q_K` closed -/

/-- A bond of `Q_K` with at least one end in the interior. -/
def IsInteriorBond (K : ℕ) (b : Bond d) : Prop :=
  ∃ (x y : Vertex d) (h : (nearestNeighborGraph d).Adj x y), b = bondOfAdjacent h ∧
    x ∈ cube (0 : Vertex d) K ∧ y ∈ cube (0 : Vertex d) K ∧
    (x ∈ innerCube (0 : Vertex d) K ∨ y ∈ innerCube (0 : Vertex d) K)

open Classical in
/-- `ω_out`. For `K = 0` it is `ω`. -/
noncomputable def outer (K : ℕ) (ω : Configuration d) : Configuration d :=
  fun b => if IsInteriorBond K b then false else ω b

/-- One infinite cluster, and on it corrected planes exist and are unique up to constants. -/
def GoodSample (ω : Configuration d) : Prop :=
  ∃ h : HasUniqueInfiniteOpenComponent ω,
    (∀ (q : Fin d → ℝ) (o : uniqueInfiniteComponent h),
      ∃! u : uniqueInfiniteComponent h → ℝ,
        IsCorrectedPlane (uniqueInfiniteComponent h) q u ∧ u o = 0) ∧
    (∀ u ∈ harmonicGrowthSpace (uniqueInfiniteComponent h) 1,
      ∃! q, IsCorrectedPlane (uniqueInfiniteComponent h) q u)

/-- The sum of `(u y - u x)^2` over the ordered open edges `(x, y)` of the component with both
ends in `Q_R`. Every edge is counted twice. The set is finite. -/
noncomputable def cubeEnergy (C : OpenComponent ω) (R : ℕ) (u : C → ℝ) : ℝ :=
  ∑ᶠ e ∈ {e : C × C | (openGraph ω).Adj e.1.val e.2.val ∧ e.1.val ∈ cube (0 : Vertex d) R ∧
    e.2.val ∈ cube (0 : Vertex d) R}, (u e.2 - u e.1) ^ 2

/-! ## D1, D2: almost sure statements for the changed configuration -/

/-- **D1**. Closing a finite set of bonds keeps almost sure statements.
No measurability is asked. Use `Rigidity.Corrector.GeneralDim.ae_setBond` and induction on the set of interior bonds
(apply the induction hypothesis to the property `∀ e b, P (setBond e b ω)`).
For `K = 0` the set is empty. `p = 0` or `1` is excluded.
Part R changes one bond only and uses `ae_setBond` directly. -/
def TransferOuter : Prop :=
  ∀ (d : ℕ) (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 → ∀ P : Configuration d → Prop,
    (∀ᵐ ω ∂latticeBondLaw d p, P ω) → ∀ K : ℕ, ∀ᵐ ω ∂latticeBondLaw d p, P (outer K ω)

/-- **D2.** Both configurations are good, for all `K` at once. Use
`Rigidity.Proofs.Regularity.GeneralDim.supercriticalBondCorrectorInput_holds`, whose statement is
`LatticeProb.External.SupercriticalBondCorrectorInput`, and D1; `0 < p` follows from
`criticalProbability d < p`. So uniqueness of planes on the changed cluster is
a consequence of the finished input and D1. -/
def OuterGood : Prop :=
  TransferOuter →
    ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ p : unitInterval,
      criticalProbability d < (p : ℝ) → (p : ℝ) < 1 →
      ∀ᵐ ω ∂latticeBondLaw d p, ∀ K : ℕ, GoodSample ω ∧ GoodSample (outer K ω)

/-! ## D3: the two clusters -/

/-- **D3.** `G_1` lies in `G_0` with finite complement. Deterministic, from uniqueness on both
sides: an open edge of `outer K ω` is an open edge of `ω`, and each component of `G_0` minus the
finitely many interior bonds contains an end of one of them. Library: the facts on
`uniqueInfiniteComponent`.
`K = 0`: equality. -/
def ClusterCompare : Prop :=
  ∀ (d : ℕ) (ω : Configuration d) (K : ℕ) (h₀ : HasUniqueInfiniteOpenComponent ω)
    (h₁ : HasUniqueInfiniteOpenComponent (outer K ω)),
    (uniqueInfiniteComponent h₁).supp ⊆ (uniqueInfiniteComponent h₀).supp ∧
    ((uniqueInfiniteComponent h₀).supp \ (uniqueInfiniteComponent h₁).supp).Finite

/-! ## D4: the potential of a finite source of total mass zero -/

open Classical in
/-- **D4.** On an infinite component, `-Δ u = ρ` has a bounded solution with the energy bound.
No decay, no symmetry, no Green columns. Proof: solve in finite boxes with value zero outside
(`LatticeProb.Network.existsUnique_dirichlet` and
`boundaryAccessible_of_connected`); the energy of the solution is `∑ ρ u_R`, which bounds
both the energy and the oscillation on the support of `ρ`; for one dipole `δ_b - δ_a` a flux
argument on the set `{u > 0}` gives `u a ≤ 0 ≤ u b` and hence `|u| ≤ u b - u a`; a general `ρ`
is a combination of dipoles, so the solutions are bounded uniformly in the box; take a diagonal
subsequence. The component is connected and has degree at most `2 d`
(`componentGraph_degree_le`).
`ρ = 0` (empty `T`): `u = 0`. The component must be infinite, so that the boxes have a boundary. -/
def Potential : Prop :=
  ∀ (d : ℕ) (ω : Configuration d) (C : OpenComponent ω), C.supp.Infinite →
    ∀ (ρ : C → ℝ) (T : Finset C), (∀ x, x ∉ T → ρ x = 0) → ∑ x ∈ T, ρ x = 0 →
      ∃ u : C → ℝ, (∀ x, componentLaplacian C u x = -ρ x) ∧ (∃ M : ℝ, ∀ x, |u x| ≤ M) ∧
        ∀ S : Finset C,
          ∑ x ∈ S, ∑ y ∈ S, (if (openGraph ω).Adj x.val y.val then (u y - u x) ^ 2 else 0)
            ≤ 2 * ∑ x ∈ T, ρ x * u x

/-! ## D5: Lemma 4.1 -/

/-- **D5.** The energy of the plane in `Q_{K-1}` is bounded by the oscillation of the outer plane
on the face. Proof, with finite sums only. Let `S = G_0 \ G_1` (finite, D3), `f` the restriction
of `Φ₀` to `G_1`, `ρ = Δ_{G_1} f`: it lives on the face and has total mass zero, because `Φ₀` is
harmonic on `G_0`. D4 gives `ψ` with `-Δ ψ = ρ`; then `f + ψ` is harmonic on `G_1`, of linear
growth and of slope `e_1` (`ψ` is bounded), so it is `Φ₁` plus a constant (uniqueness in
`GoodSample (outer K ω)`). Let `v = Φ₁` on `G_1` and `v = (m + M) / 2` on `S`. The edges of `G_0`
that are not edges of `G_1` are the finitely many edges which meet `S`. On them, with
`w = v - Φ₀`, the sum of `|D v|^2` is that of `|D Φ₀|^2 + 2 D Φ₀ D w + |D w|^2`, and summing
by parts over this finite set, the middle term is `2 ∑ ρ ψ >= 0` (D4 with `S` large). So their
`Φ₀`-energy is at most their `v`-energy. `D v` vanishes inside `S`, and an edge from `G_1` to `S`
goes from the face into the interior, so there are at most `2 d (2K-1)^(d-1)` of them, each with
`|D v| <= (M - m) / 2`. All edges of `G_0` in `Q_{K-1}` are among the edges which meet `S`.
The constant `4 d` leaves room. If `G_1` misses the face, `m = M` shows that the energy is zero,
which is right. `K = 0` is excluded.
Library: `harmonicGrowthSpace`,
`IsCorrectedPlane`. The growth and
slope of a restriction: balls of `G_1` and of `G_0` differ by finitely many vertices. -/
def Lemma41 : Prop :=
  ClusterCompare → Potential →
    ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ (ω : Configuration d) (K : ℕ), 1 ≤ K →
      GoodSample ω → GoodSample (outer K ω) →
      ∀ (h₀ : HasUniqueInfiniteOpenComponent ω)
        (h₁ : HasUniqueInfiniteOpenComponent (outer K ω))
        (Φ₀ : uniqueInfiniteComponent h₀ → ℝ) (Φ₁ : uniqueInfiniteComponent h₁ → ℝ),
        IsCorrectedPlane (uniqueInfiniteComponent h₀) (Pi.single 0 1) Φ₀ →
        IsCorrectedPlane (uniqueInfiniteComponent h₁) (Pi.single 0 1) Φ₁ →
        ∀ m M : ℝ,
          (∀ x : uniqueInfiniteComponent h₁, FaceVertex K x.val → m ≤ Φ₁ x ∧ Φ₁ x ≤ M) →
          cubeEnergy (uniqueInfiniteComponent h₀) (K - 1) Φ₀
            ≤ 4 * (d : ℝ) * (2 * (K : ℝ) - 1) ^ (d - 1) * (M - m) ^ 2

/-! ## D6: the energy grows like the volume -/

/-- **D6**. `c K^d` below the energy, almost surely for all large `K`.
This replaces the ergodic theorem by the Poincaré inequality on the cluster:
apply it to `Φ₀` with `R` a small multiple of `K`. The slope gives `|Φ₀ x - x_1| <= ε R` on the
ball, and at most `C ε R^d` lattice points have `x_1` within `ε R` of a given number, while the
ball has at least `R^d / C` cluster points; so the left side is at least `c R`.
Library: `Rigidity.WeakPoincare.clusterPoincare_holds`,
`Rigidity.WeakPoincare.clusterGoodBalls_holds`,
with `clusterBall`, `finAvg`, `nbrEnergy`; the centre is 0.
The constant `c` depends on `d` and `p` only. -/
def EnergyLower : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ p : unitInterval,
    criticalProbability d < (p : ℝ) → (p : ℝ) < 1 →
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂latticeBondLaw d p, ∀ᶠ K : ℕ in atTop,
      ∀ (h₀ : HasUniqueInfiniteOpenComponent ω) (Φ₀ : uniqueInfiniteComponent h₀ → ℝ),
        IsCorrectedPlane (uniqueInfiniteComponent h₀) (Pi.single 0 1) Φ₀ →
        c * (K : ℝ) ^ d ≤ cubeEnergy (uniqueInfiniteComponent h₀) (K - 1) Φ₀

/-! ## D7, D8: paths in the annulus -/

/-- `Q_{4K}` without the interior of `Q_K`. -/
def annulus (d K : ℕ) : Set (Vertex d) := cube (0 : Vertex d) (4 * K) \ innerCube (0 : Vertex d) K

/-- **D7.** The crossing clusters of all cubes of radius `K / 8` in the annulus are joined in the
annulus. Deterministic. Neighbouring centres: the cube of radius `M - 1` about `z` lies in the
cubes of radius `M` about `z` and about `z ± e_i`; use `reachable_goodCluster_of_subset` twice. The set of centres is connected by unit steps because
`d >= 2`. -/
def AnnulusConnected : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ᶠ K : ℕ in atTop, ∀ ω : Configuration d,
    IsWellConnected ω 0 (4 * K) →
    ∀ z z' : Vertex d,
      K + K / 8 ≤ supNorm z → supNorm z + K / 8 ≤ 4 * K →
      K + K / 8 ≤ supNorm z' → supNorm z' + K / 8 ≤ 4 * K →
      ∀ y ∈ goodCluster ω z (K / 8), ∀ y' ∈ goodCluster ω z' (K / 8),
        (openIn ω (annulus d K)).Reachable y y'

/-- **D8.** All face vertices with an infinite outer cluster reach one middle-face vertex by a
short path of `ω_out`. The vertex is taken on the face `x_1 = K` of the crossing cluster of the
cube of radius `K / 8` about `(K + K / 8, 0, ..., 0)`. A path of `ω_out` from a face vertex to
infinity reaches sup norm `2 K` before it leaves `Q_{4K}`; the next `K / 8` steps lie in a cube
of radius `K / 8`, which is good, so D7 applies. An edge of the annulus is not an interior bond,
and a simple path in `Q_{4K}` has length at most `(8K+1)^d`.
If no face vertex has an infinite cluster the statement is empty apart from the choice of `c`. -/
def FaceToMid : Prop :=
  AnnulusConnected →
    ∀ (d : ℕ), 2 ≤ d → ∀ᶠ K : ℕ in atTop, ∀ ω : Configuration d,
      IsWellConnected ω 0 (4 * K) →
      ∃ c : Vertex d, MidVertex K c ∧ ∀ x : Vertex d, FaceVertex K x →
        ((openGraph (outer K ω)).connectedComponentMk x).supp.Infinite →
        ∃ w : (openGraph (outer K ω)).Walk x c, w.length ≤ (8 * K + 1) ^ d

/-! ## D9: putting the path back -/

/-- **D9.** With the path `P` open and the rest of the interior as in `E_1`, the gradient of the
plane along the first edge is at least `|Φ₁ c - Φ₁ a| / (length of P + N)`.
Proof: `w` from D4 with `-Δ w = δ_c - δ_a`; its energy bound along a simple path gives
`0 <= w c - w a <= N`. Put `I = (Φ₁ c - Φ₁ a) / (R₀ + w c - w a)`, `R₀` the number of edges of
`P`. The function equal to `Φ₁ - I w` on `G_1` and linear with step `I` along `P` is harmonic on
`G_0 = G_1 ∪ P`, of linear growth and slope `e_1`, so it is `Φ₀` plus a constant
(`GoodSample ω`). Interior vertices off `P` are not joined to `G_0`. -/
def InsertPath : Prop :=
  Potential →
    ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ (ω : Configuration d) (K : ℕ)
      (P : List (Vertex d)) (A C : Vertex d), IsBridgePath K P A C → InE1 K P ω 0 →
      GoodSample ω → GoodSample (outer K ω) →
      ∀ (h₀ : HasUniqueInfiniteOpenComponent ω)
        (h₁ : HasUniqueInfiniteOpenComponent (outer K ω))
        (a c : uniqueInfiniteComponent h₁), a.val = A → c.val = C →
        ∀ N : ℕ, (∃ w : (openGraph (outer K ω)).Walk A C, w.length ≤ N) →
          A ∈ (uniqueInfiniteComponent h₀).supp ∧
          ∀ (Φ₀ : uniqueInfiniteComponent h₀ → ℝ) (Φ₁ : uniqueInfiniteComponent h₁ → ℝ),
            IsCorrectedPlane (uniqueInfiniteComponent h₀) (Pi.single 0 1) Φ₀ →
            IsCorrectedPlane (uniqueInfiniteComponent h₁) (Pi.single 0 1) Φ₁ →
            ∀ s t : uniqueInfiniteComponent h₀, s.val = P.getD 0 0 → t.val = P.getD 1 0 →
              |Φ₁ c - Φ₁ a| / (((P.length - 1 : ℕ) : ℝ) + N) ≤ |Φ₀ t - Φ₀ s|

/-! ## D10: independence of the interior bonds -/

/-- **D10.** An event which does not see the interior bonds is independent of the values of
finitely many of them, also if the event is not measurable (outer measure). Proof: take a
measurable hull `H` of the intersection and the set `H'` of configurations which lie in `H` after
the bonds of `F` are set to `σ`; `H'` contains `O`, is measurable and does not see `F`. Use
`latticeBondLaw_iIndepFun`.
`F` empty: the two sides are equal. -/
def IndependenceOuter : Prop :=
  ∀ (d : ℕ) (p : unitInterval) (K : ℕ) (O : Set (Configuration d)),
    (∀ ω ω' : Configuration d, (∀ b, ¬ IsInteriorBond K b → ω b = ω' b) → (ω ∈ O ↔ ω' ∈ O)) →
    ∀ (F : Finset (Bond d)), (∀ b ∈ F, IsInteriorBond K b) → ∀ σ : Bond d → Bool,
      latticeBondLaw d p O * ENNReal.ofReal (min (p : ℝ) (1 - (p : ℝ)) ^ F.card)
        ≤ latticeBondLaw d p (O ∩ {ω | ∀ b ∈ F, ω b = σ b})

/-! ## D11: Proposition 4.1 -/

/-- **D11.** The assembly. For vertices `x, c` let `O(x, c)` be the event, seen by `ω_out` only,
that `ω_out` is good, `x` and `c` are in its cluster, joined by a walk of length at most
`(8K+1)^d`, and every outer plane has `|Φ₁ c - Φ₁ x| >= 1`. On `GoodSample`, the energy bound
of D6 and well-connectedness of `Q_{4K}`
(`Rigidity.Percolation.wellConnected_input`), D5
gives an oscillation on the face of order `sqrt K`, so some face vertex `x` has
`|Φ₁ x - Φ₁ c| >= 1` for the `c` of D8 (then `x ≠ c`). So the union of the `O(x, c)` over face
`x` and middle-face `c` has probability at least `1/2` for large `K`, and one pair has at least
`1 / (2 (2K+1)^(2d))`; this pair is `A K, C K`. Then D10 with the interior bonds which `InE1`
fixes (at most a constant times `K^(d-1)`, since `d >= 2` and the path has length `O(K)`), and D9
with `N = (8K+1)^d`. Intersecting with the conull set where `ω` is good changes no measure. -/
def Assembly : Prop :=
  TransferOuter → OuterGood → ClusterCompare → Potential → Lemma41 → EnergyLower →
    AnnulusConnected → FaceToMid → InsertPath → IndependenceOuter →
    ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ p : unitInterval,
      criticalProbability d < (p : ℝ) → (p : ℝ) < 1 → DensityPiece d p

end IntegerRigidity.CutD
