/-
The parts of the transfer piece (`TransferPiece`), as statements. Definitions and `def ... : Prop`
only; the parts are proved in other files, and the last part asks for the piece in exactly the form
in which the root of the theorem takes it. The result is about Problem 1.4.

How the parts give the piece. Split by which ends of the path lie inside `Q_K`: two inner ends give
an empty good set (T3), one inner end gives a zero increment (T2). With both ends on the boundary
the configuration at `z` is one of finitely many graphs `Y` with the same boundary response as the
bridge `W` (T4, T5), and T16 shows that almost surely some finite cube has no integer harmonic
witness against divisibility by `q`. T17 turns this into the radius and divides by the path length.

Names: the graph `Yη`, the bridge graph `Yw`, the path length `R₀`, the large radius `R`, the
centres of the disjoint cubes `centres`, the reduced graph `redGraph`.

Edge cases which are not harmless.
* `K = 0`: there is no bridge path (481 vertices in one point), so T1-T3 and T5 are empty, and
  `FaceData` asks for `A ≠ C` in `Q_0`, so it is empty too.
* `d < 2`: T15 is false for `d = 1` (the boundary is two points). `FaceData` and T15 ask `2 ≤ d`.
* `J = ∅`: the reduced graph is the open graph in `Q_R`. `centres` contains 0, so T15 does not
  divide by zero.
* A vertex outside the infinite cluster: the witness `v` is defined on all of `ℤ^d`, so the parts
  see the cluster only through `infiniteComponentEvent`.
* A closed edge: the added edges of `redGraph` are there whatever the bonds are, and an open bond
  from `z + A` to `z + C` is counted in addition.
* `p = 0` or `1`: T10 and T16 ask `0 < p < 1`; T13 asks that both patterns have positive
  probability.
* An infinite dimensional space has `finrank` 0, so T9 and T13 state finiteness with the bound.
-/
import IntegerRigidity.Pieces
import Mathlib.Data.ZMod.Basic
import LatticeProb.Prob.Percolation.LatticeBondInfiniteEvent
import LatticeProb.Prob.Percolation.LatticeBondTranslationLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology

namespace IntegerRigidity.CutT

open LatticeProb.Percolation

variable {d : ℕ}

/-! ## Definitions -/

/-- A pair of the interior edge set of `z + Q_K`, before asking for adjacency. -/
def IntPair (K : ℕ) (z x y : Vertex d) : Prop :=
  x ∈ cube z K ∧ y ∈ cube z K ∧ (x ∈ innerCube z K ∨ y ∈ innerCube z K)

/-- On the interior edges of `z + Q_K` the configuration is the graph `Y`, shifted by `z`. -/
def showsAt (K : ℕ) (Y : SimpleGraph (Vertex d)) (z : Vertex d) : Set (Configuration d) :=
  {ω | ∀ x y : Vertex d, (nearestNeighborGraph d).Adj x y → IntPair K z x y →
    ((openGraph ω).Adj x y ↔ Y.Adj (x - z) (y - z))}

/-- The interior edges of `z + Q_K` which are open, moved to the origin. -/
def localGraph (ω : Configuration d) (K : ℕ) (z : Vertex d) : SimpleGraph (Vertex d) :=
  SimpleGraph.fromRel fun a b => (openGraph ω).Adj (a + z) (b + z) ∧ IntPair K 0 a b

/-- A graph on the interior edges of `Q_K` whose boundary response is that of one edge `{A, C}`
of weight `1 / R₀`, and which touches no other boundary vertex. -/
def IsGadget (K : ℕ) (A C : Vertex d) (R₀ : ℕ) (Y : SimpleGraph (Vertex d)) : Prop :=
  Y ≤ nearestNeighborGraph d ∧
  (∀ x y, Y.Adj x y → IntPair K 0 x y) ∧
  (∀ u : Vertex d → ℝ, (∀ x ∈ innerCube (0 : Vertex d) K, flux Y u x = 0) →
    ∀ x ∈ cube (0 : Vertex d) K, x ∉ innerCube (0 : Vertex d) K →
      flux Y u x = if x = A then (u A - u C) / R₀ else if x = C then (u C - u A) / R₀ else 0) ∧
  (∀ x y, Y.Adj x y → x ∉ innerCube (0 : Vertex d) K → x = A ∨ x = C)

/-- Every integer function harmonic for `Y` inside `Q_K` has `q ∣ u C - u A`. -/
def Forces (K : ℕ) (A C : Vertex d) (q : ℕ) (Y : SimpleGraph (Vertex d)) : Prop :=
  ∀ u : Vertex d → ℤ,
    (∀ x ∈ innerCube (0 : Vertex d) K, flux Y (fun y => (u y : ℝ)) x = 0) → (q : ℤ) ∣ u C - u A

/-- What the parts on the face case are given. -/
def FaceData (K R₀ q : ℕ) (A C : Vertex d) (Yη Yw : SimpleGraph (Vertex d)) : Prop :=
  2 ≤ d ∧ A ∈ cube 0 K ∧ C ∈ cube 0 K ∧ A ∉ innerCube 0 K ∧ C ∉ innerCube 0 K ∧ A ≠ C ∧
    0 < R₀ ∧ q.Prime ∧ IsGadget K A C R₀ Yη ∧ IsGadget K A C R₀ Yw ∧ Forces K A C q Yw

/-- `v` is harmonic for the open graph at every vertex of `S`. It lives on the whole lattice, so
the event that such a `v` exists does not mention the cluster. -/
def OpenHarmonic (ω : Configuration d) (S : Set (Vertex d)) (v : Vertex d → ℤ) : Prop :=
  ∀ x ∈ S, flux (openGraph ω) (fun y => (v y : ℝ)) x = 0

/-- Some integer function harmonic inside `z + Q_m` is not divisible by `q` across `{A, C}`. -/
def HasWitness (ω : Configuration d) (q : ℕ) (A C z : Vertex d) (m : ℕ) : Prop :=
  ∃ v : Vertex d → ℤ, OpenHarmonic ω (innerCube z m) v ∧ ¬ (q : ℤ) ∣ v (z + C) - v (z + A)

/-- The event at one scale. -/
def witnessEvent (K q : ℕ) (A C : Vertex d) (Y : SimpleGraph (Vertex d)) (z : Vertex d) (m : ℕ) :
    Set (Configuration d) :=
  showsAt K Y z ∩ infiniteComponentEvent (z + A) ∩ {ω | HasWitness ω q A C z m}

/-- The set `U` at `z`: a witness at every scale. -/
def badAt (K q : ℕ) (A C : Vertex d) (Y : SimpleGraph (Vertex d)) (z : Vertex d) :
    Set (Configuration d) :=
  showsAt K Y z ∩ infiniteComponentEvent (z + A) ∩
    {ω | ∀ m : ℕ, K + 1 ≤ m → HasWitness ω q A C z m}

/-- The centres of the disjoint cubes used at radius `R`. -/
noncomputable def centres (d K R : ℕ) : Finset (Vertex d) :=
  (Fintype.piFinset fun _ : Fin d =>
      Finset.Icc (-((R - 2 * K - 2 : ℕ) : ℤ)) ((R - 2 * K - 2 : ℕ) : ℤ)).filter
    fun z => ∀ i, ((2 * K + 1 : ℕ) : ℤ) ∣ z i

/-- The boundary of `Q_R`, as a finite set. -/
noncomputable def qbdry (d R : ℕ) : Finset (Vertex d) :=
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(R : ℤ)) (R : ℤ)).filter
    fun x => ∃ i, |x i| = (R : ℤ)

/-- The open graph without the interior edges of the cubes at `J`. -/
def outGraph (ω : Configuration d) (K : ℕ) (J : Finset (Vertex d)) : SimpleGraph (Vertex d) :=
  SimpleGraph.fromRel fun x y => (openGraph ω).Adj x y ∧ ∀ z ∈ J, ¬ IntPair K z x y

/-- The reduced graph in `Q_R`: `outGraph`, and one edge `{z + A, z + C}` for each `z ∈ J`. -/
def redGraph (ω : Configuration d) (K : ℕ) (A C : Vertex d) (J : Finset (Vertex d)) (R : ℕ) :
    SimpleGraph (Vertex d) :=
  SimpleGraph.fromRel fun x y =>
    ((outGraph ω K J).Adj x y ∧ x ∈ cube 0 R ∧ y ∈ cube 0 R) ∨
      ∃ z ∈ J, x = z + A ∧ y = z + C

/-- The vertices of `Q_R` joined to its boundary in the reduced graph. -/
def conn (ω : Configuration d) (K : ℕ) (A C : Vertex d) (J : Finset (Vertex d)) (R : ℕ) :
    Set (Vertex d) :=
  {x | x ∈ cube 0 R ∧ ∃ y ∈ cube (0 : Vertex d) R, y ∉ innerCube (0 : Vertex d) R ∧
    (redGraph ω K A C J R).Reachable x y}

/-- The weighted flux of the reduced graph. The added edge is counted apart, so it adds to an
open edge between `z + A` and `z + C` if there is one. -/
noncomputable def redFlux (ω : Configuration d) (K : ℕ) (A C : Vertex d) (R₀ : ℕ)
    (J : Finset (Vertex d)) (u : Vertex d → ℝ) (x : Vertex d) : ℝ :=
  flux (outGraph ω K J) u x +
    ∑ z ∈ J, ((if x = z + A then (u x - u (z + C)) / R₀ else 0) +
      (if x = z + C then (u x - u (z + A)) / R₀ else 0))

/-- The integer functions on the connected part which are harmonic for the reduced graph inside,
and 0 elsewhere. -/
def redSet (ω : Configuration d) (K : ℕ) (A C : Vertex d) (R₀ : ℕ) (J : Finset (Vertex d))
    (R : ℕ) : Set (Vertex d → ℤ) :=
  {u | (∀ x, x ∉ conn ω K A C J R → u x = 0) ∧
    ∀ x ∈ conn ω K A C J R, x ∈ innerCube (0 : Vertex d) R →
      redFlux ω K A C R₀ J (fun y => (u y : ℝ)) x = 0}

/-- The reductions mod `q` of `redSet`: the space `V_0`, as a space of functions. -/
noncomputable def redSpace (q : ℕ) (ω : Configuration d) (K : ℕ) (A C : Vertex d) (R₀ : ℕ)
    (J : Finset (Vertex d)) (R : ℕ) : Submodule (ZMod q) (Vertex d → ZMod q) :=
  Submodule.span (ZMod q)
    ((fun (u : Vertex d → ℤ) (x : Vertex d) => (u x : ZMod q)) '' redSet ω K A C R₀ J R)

/-- The interior bonds of `z + Q_K`. -/
def intBonds (K : ℕ) (z : Vertex d) : Set (Bond d) :=
  {e | ∃ x y : Vertex d, e.val = s(x, y) ∧ IntPair K z x y}

/-- The bonds with both ends in `Q_R`. -/
def boxBonds (d R : ℕ) : Set (Bond d) :=
  {e | ∃ x y : Vertex d, e.val = s(x, y) ∧ x ∈ cube (0 : Vertex d) R ∧ y ∈ cube (0 : Vertex d) R}

/-- A cylinder event. -/
def cyl (B : Set (Bond d)) (a : Configuration d) : Set (Configuration d) :=
  {ω | ∀ e ∈ B, ω e = a e}

open Classical in
/-- The configuration which opens exactly the bonds of `Y` shifted by `z`. -/
noncomputable def pat (Y : SimpleGraph (Vertex d)) (z : Vertex d) : Configuration d :=
  fun e => decide (∃ x y : Vertex d, e.val = s(x, y) ∧ Y.Adj (x - z) (y - z))

/-! ## The case split (which ends of the path lie inside `Q_K`)

An end on an edge or a corner of `Q_K` has no inner neighbour, so it carries no bridge path. It
needs no part: the face case below uses only that both ends are not inner. -/

/-- **T1**. On the good set the path is open, and along it the increments of a
function harmonic at its inner vertices are all equal. Induction on the list `P`; each inner vertex
of the path has only its two path edges open (`InE1`, Pieces.lean). Used by T2, T5 and T17. -/
def PathCurrentStatement : Prop :=
  ∀ (d : ℕ) (ω : Configuration d) (K : ℕ) (P : List (Vertex d)) (A C z : Vertex d),
    IsBridgePath K P A C → InE1 K P ω z →
    (openGraph ω).Reachable (z + A) (z + C) ∧
      (openGraph ω).Adj (z + A) (z + P.getD 1 0) ∧
      ∀ v : Vertex d → ℝ, (∀ x ∈ P.tail.dropLast, flux (openGraph ω) v (z + x) = 0) →
        v (z + C) - v (z + A) =
          ((P.length - 1 : ℕ) : ℝ) * (v (z + P.getD 1 0) - v (z + A))

/-- **T2** (an addition to the manuscript, which has both ends on the boundary). Exactly one end inner: the
increment on the first edge is 0. At the inner end the open edges outside the path lead to finite
sets with no other exit, where `v` is constant.
For an inner end `C` use T1. -/
def InnerEndStatement : Prop :=
  ∀ (d : ℕ) (ω : Configuration d) (K : ℕ) (P : List (Vertex d)) (A C z : Vertex d),
    IsBridgePath K P A C → InE1 K P ω z →
    (A ∈ innerCube 0 K ∧ C ∉ innerCube 0 K) ∨ (A ∉ innerCube 0 K ∧ C ∈ innerCube 0 K) →
    ∀ v : Vertex d → ℝ, (∀ x ∈ innerCube z K, flux (openGraph ω) v x = 0) →
      v (z + P.getD 1 0) = v (z + A)

/-- The part T2: what it may use, and its conclusion. -/
def InnerEnd : Prop := PathCurrentStatement → InnerEndStatement

/-- **T3** (an addition to the manuscript). Both ends inner: no open edge leaves the interior from the component
of `z + A`, so that component is finite. -/
def BothInnerStatement : Prop :=
  ∀ (d : ℕ) (ω : Configuration d) (K : ℕ) (P : List (Vertex d)) (A C z : Vertex d),
    IsBridgePath K P A C → InE1 K P ω z → A ∈ innerCube 0 K → C ∈ innerCube 0 K →
    ω ∉ infiniteComponentEvent (z + A)

/-! ## The face case: the two graphs -/

/-- **T4** (Lemma 3.1 in the form `IsBridge`, Pieces.lean). The bridge is a
gadget and forces divisibility: `q` divides `n`, hence `480 I`, hence `I`, as `q > 480`.
The last clause of `IsGadget` is an addition: suppose a boundary vertex `b` other than `A`, `C`
carries an edge. The walk in `W` from `A` to `b` gives a path from a neighbour of `b` through inner
vertices to another boundary vertex; the harmonic extension of the indicator of `b` then has nonzero flux at `b`, against the response formula. -/
def BridgeGadgetStatement : Prop :=
  ∀ (d K : ℕ) (A C : Vertex d) (R₀ n : ℕ) (W : SimpleGraph (Vertex d)) (q : ℕ),
    A ∈ cube 0 K → A ∉ innerCube 0 K → C ∉ innerCube 0 K → IsBridge K A C R₀ n W →
    q.Prime → q ∣ n → 480 < q → IsGadget K A C R₀ W ∧ Forces K A C q W

/-- **T5**. On the good set the local graph is a gadget: the only boundary edges are
the two end edges of the path, and T1 gives the response. -/
def EtaGadgetStatement : Prop :=
  ∀ (d : ℕ) (ω : Configuration d) (K : ℕ) (P : List (Vertex d)) (A C z : Vertex d),
    IsBridgePath K P A C → InE1 K P ω z → A ∉ innerCube 0 K → C ∉ innerCube 0 K →
    IsGadget K A C (P.length - 1) (localGraph ω K z) ∧ ω ∈ showsAt K (localGraph ω K z) z

/-- The part T5: what it may use, and its conclusion. -/
def EtaGadget : Prop := PathCurrentStatement → EtaGadgetStatement

/-! ## The face case: the reduced graph -/

/-- **T6**. Where the configuration shows a graph which forces divisibility, every integer
function harmonic inside that cube has it. Shift by `z`; the neighbours of an inner vertex are the
same in `openGraph ω` and in `Y`. -/
def ForcedStatement : Prop :=
  ∀ (d : ℕ) (ω : Configuration d) (K : ℕ) (A C : Vertex d) (R₀ q : ℕ)
    (Y : SimpleGraph (Vertex d)) (z : Vertex d) (v : Vertex d → ℤ),
    IsGadget K A C R₀ Y → ω ∈ showsAt K Y z → Forces K A C q Y →
    OpenHarmonic ω (innerCube z K) v → (q : ℤ) ∣ v (z + C) - v (z + A)

/-- **T7**. If every cube of `J` shows one of the two graphs, a harmonic function of the
open graph, cut down to the connected part, is in `redSet`. The cubes at distinct centres share no
vertex, and at `z + A`, `z + C` the flux of the graph in the cube is that of the added edge. -/
def WitnessStatement : Prop :=
  ∀ (d : ℕ) (ω : Configuration d) (K : ℕ) (A C : Vertex d) (R₀ q : ℕ)
    (Yη Yw : SimpleGraph (Vertex d)) (J : Finset (Vertex d)) (R : ℕ) (v : Vertex d → ℤ),
    FaceData K R₀ q A C Yη Yw → 4 * K + 4 < R → J ⊆ centres d K R →
    (∀ z ∈ J, ω ∈ showsAt K Yη z ∨ ω ∈ showsAt K Yw z) →
    OpenHarmonic ω (innerCube 0 R) v →
    Set.indicator (conn ω K A C J R) v ∈ redSet ω K A C R₀ J R

/-- **T8** (the cluster reaches the boundary of `Q_R`). A vertex outside
the interiors of the `J` cubes, in an infinite component, is in the connected part. Follow an open
walk to the boundary of `Q_R`; a passage through the inside of a `J` cube starts and ends in
`{z + A, z + C}` (last clause of `IsGadget`), so the added edge replaces it.. -/
def ReachStatement : Prop :=
  ∀ (d : ℕ) (ω : Configuration d) (K : ℕ) (A C : Vertex d) (R₀ q : ℕ)
    (Yη Yw : SimpleGraph (Vertex d)) (J : Finset (Vertex d)) (R : ℕ) (x : Vertex d),
    FaceData K R₀ q A C Yη Yw → 4 * K + 4 < R → J ⊆ centres d K R →
    (∀ z ∈ J, ω ∈ showsAt K Yη z ∨ ω ∈ showsAt K Yw z) →
    x ∈ cube 0 R → (∀ z ∈ J, x ∉ innerCube z K) → ω ∈ infiniteComponentEvent x →
    x ∈ conn ω K A C J R

/-- **T9**. The dimension of the space mod `q` is at most the number of boundary vertices.
A function of `redSet` which is 0 on the boundary is 0 (maximum principle with weights `1` and
`1 / R₀`), so the integer functions have rank at most the boundary,
and the reductions of a basis span. Finiteness is part of the statement, since `finrank` is 0 for
an infinite dimension. -/
def RankStatement : Prop :=
  ∀ (d : ℕ) (ω : Configuration d) (K : ℕ) (A C : Vertex d) (R₀ q : ℕ)
    (J : Finset (Vertex d)) (R : ℕ),
    0 < R₀ → q.Prime → A ≠ C → A ∈ cube 0 K → C ∈ cube 0 K →
    4 * K + 4 < R → J ⊆ centres d K R →
    Module.Finite (ZMod q) (redSpace q ω K A C R₀ J R) ∧
      Module.finrank (ZMod q) (redSpace q ω K A C R₀ J R) ≤ (qbdry d R).card

/-! ## The face case: the count -/

/-- **T10**. The facts on the blocks of bonds: `showsAt` is a cylinder, the blocks of
distinct centres are disjoint, the probability of showing a graph does not depend on the centre and
is positive for `0 < p < 1`, and distinct gadgets differ on each block. -/
def BlockStatement : Prop :=
  ∀ (d K : ℕ) (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 →
    (∀ (Y : SimpleGraph (Vertex d)) (z : Vertex d), showsAt K Y z = cyl (intBonds K z) (pat Y z)) ∧
    (∀ z : Vertex d, (intBonds K z).Finite) ∧
    (∀ (R : ℕ), ∀ z ∈ centres d K R, ∀ z' ∈ centres d K R, z ≠ z' →
      Disjoint (intBonds K z) (intBonds K z')) ∧
    (∀ (Y : SimpleGraph (Vertex d)) (z : Vertex d),
      latticeBondLaw d p (showsAt K Y z) = latticeBondLaw d p (showsAt K Y 0) ∧
        latticeBondLaw d p (showsAt K Y z) ≠ 0) ∧
    (∀ (A C : Vertex d) (R₀ : ℕ) (Y Y' : SimpleGraph (Vertex d)) (z : Vertex d),
      IsGadget K A C R₀ Y → IsGadget K A C R₀ Y' → Y ≠ Y' →
      ∃ e ∈ intBonds K z, pat Y z e ≠ pat Y' z e)

/-- **T11** (the measurability with respect to the outer bonds). The space depends only on
the bonds of `Q_R` outside the blocks of `J`. -/
def LocalSpaceStatement : Prop :=
  ∀ (d q : ℕ) (ω ω' : Configuration d) (K : ℕ) (A C : Vertex d) (R₀ : ℕ)
    (J : Finset (Vertex d)) (R : ℕ),
    (∀ e ∈ boxBonds d R, (∀ z ∈ J, e ∉ intBonds K z) → ω e = ω' e) →
    redSpace q ω K A C R₀ J R = redSpace q ω' K A C R₀ J R

/-- The steps at which some vector, allowed by the earlier open bits, is nonzero on `ℓ t`. -/
def active {F V : Type} [Field F] [AddCommGroup V] [Module F V] {N : ℕ}
    (ℓ : Fin N → V →ₗ[F] F) (b : Fin N → Bool) : Set (Fin N) :=
  {t | ∃ v : V, (∀ s, s < t → b s = true → ℓ s v = 0) ∧ ℓ t v ≠ 0}

/-- **T12** (the martingale and Markov's inequality, for finitely many independent
bits). Each active step with an open bit lowers the dimension by one, so there are at most `B`.
The expectation of the product is 1: induction on `N`, last bit first, since `active` at `t` sees
only earlier bits. Only Mathlib. -/
def ExplorationStatement : Prop :=
  ∀ (F : Type) [Field F] (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (N : ℕ) (ℓ : Fin N → V →ₗ[F] F) (θ : ℝ), 0 < θ → θ < 1 →
    ∀ B : ℕ, Module.finrank F V ≤ B →
      ∑ b : Fin N → Bool,
          Set.indicator {b : Fin N → Bool | ⌈2 * (B : ℝ) / θ⌉₊ ≤ (active ℓ b).ncard}
            (fun b => ∏ t, if b t then θ else 1 - θ) b
        ≤ Real.exp (-(B : ℝ) / 4)

/-- **T13**: conditioning and counting, with no geometry. `B i` are disjoint blocks,
`a i` and `b i` the two patterns, `x i`, `y i` the two ends, `E i` the event counted, `V J ω` the
space when exactly the blocks of `J` show one of the patterns. Split by the set `J`; the
space and the condition that the other blocks show neither pattern do not see the blocks of `J`,
whose patterns are independent of them. Apply T12 to an enumeration of `J`; on the event the number of
`i` with `E i` is at most the number of active steps. All events depend on finitely many bonds. -/
def CountStatement : Prop :=
  ∀ (d q : ℕ), q.Prime → ∀ (p : unitInterval) (ι : Type) [Fintype ι]
    (B : ι → Set (Bond d)) (a b : ι → Configuration d) (πa πb : ℝ) (x y : ι → Vertex d)
    (E : ι → Set (Configuration d)) (Dom : Set (Bond d))
    (V : Finset ι → Configuration d → Submodule (ZMod q) (Vertex d → ZMod q)) (B₀ : ℕ),
    0 < πa → 0 < πb →
    (∀ i, (B i).Finite) → Dom.Finite →
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
    (∀ i, latticeBondLaw d p (cyl (B i) (a i)) = ENNReal.ofReal πa) →
    (∀ i, latticeBondLaw d p (cyl (B i) (b i)) = ENNReal.ofReal πb) →
    (∀ i, ∃ e ∈ B i, a i e ≠ b i e) →
    (∀ i, MeasurableSet (E i)) → (∀ i, E i ⊆ cyl (B i) (a i)) →
    (∀ (J : Finset ι) (ω ω' : Configuration d),
      (∀ e ∈ Dom, (∀ j ∈ J, e ∉ B j) → ω e = ω' e) → V J ω = V J ω') →
    (∀ (J : Finset ι) (ω : Configuration d),
      Module.Finite (ZMod q) (V J ω) ∧ Module.finrank (ZMod q) (V J ω) ≤ B₀) →
    (∀ (J : Finset ι) (ω : Configuration d),
      (∀ i, i ∈ J ↔ ω ∈ cyl (B i) (a i) ∨ ω ∈ cyl (B i) (b i)) →
      ∀ i, ω ∈ E i → ∃ v ∈ V J ω, v (y i) - v (x i) ≠ 0 ∧
        ∀ j ∈ J, ω ∈ cyl (B j) (b j) → v (y j) - v (x j) = 0) →
    ∑ i, (latticeBondLaw d p (E i)).toReal
      ≤ 2 * (B₀ : ℝ) / (πb / (πa + πb)) + 1 + (Fintype.card ι : ℝ) * Real.exp (-(B₀ : ℝ) / 4)

/-- The part T13: what it may use, and its conclusion. -/
def Count : Prop := ExplorationStatement → CountStatement

/-! ## The face case: stationarity and the limit -/

/-- **T14**. The events are measurable and their probabilities do not depend on the centre. -/
def StationaryStatement : Prop :=
  ∀ (d : ℕ) (p : unitInterval) (K q : ℕ) (A C : Vertex d) (Y : SimpleGraph (Vertex d))
    (z : Vertex d) (m : ℕ),
    MeasurableSet (witnessEvent K q A C Y z m) ∧
      latticeBondLaw d p (witnessEvent K q A C Y z m)
        = latticeBondLaw d p (witnessEvent K q A C Y 0 m) ∧
      latticeBondLaw d p (badAt K q A C Y z) = latticeBondLaw d p (badAt K q A C Y 0)

/-- **T15**. The bound divided by the number of cubes goes to 0: the boundary is of order
`R ^ (d - 1)`, which goes to infinity because `d ≥ 2`, and the number of cubes is of order `R ^ d`. -/
def LimitStatement : Prop :=
  ∀ (d K : ℕ), 2 ≤ d → ∀ θ : ℝ, 0 < θ →
    Tendsto (fun R : ℕ =>
      (2 * ((qbdry d R).card : ℝ) / θ + 1 +
          ((centres d K R).card : ℝ) * Real.exp (-((qbdry d R).card : ℝ) / 4))
        / ((centres d K R).card : ℝ)) atTop (𝓝 0)

/-- **T16**. Almost surely no cube has witnesses at all scales. If `Yη = Yw`
the event is empty by T6. Otherwise T13 with the blocks of `centres`, `a = pat Yη`,
`b = pat Yw`, `E` = `witnessEvent` at scale `2 R`, `V` = `redSpace`; the condition on `E` is T8
at `z + A`, the added edge, T7 and T6. Then T14 and T15. -/
def NullStatement : Prop :=
  ∀ (d : ℕ) (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 →
    ∀ (K R₀ q : ℕ) (A C : Vertex d) (Yη Yw : SimpleGraph (Vertex d)),
      FaceData K R₀ q A C Yη Yw → ∀ z : Vertex d, latticeBondLaw d p (badAt K q A C Yη z) = 0

/-- The part T16: what it may use, and its conclusion. -/
def NullAssembly : Prop :=
  ForcedStatement → WitnessStatement → ReachStatement → RankStatement → BlockStatement →
    LocalSpaceStatement → CountStatement → StationaryStatement → LimitStatement → NullStatement

/-! ## The piece -/

/-- The piece T in the form in which the root takes it (`hT` of Root.lean). -/
def TransferConclusion : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ p : unitInterval,
    criticalProbability d < (p : ℝ) → (p : ℝ) < 1 → TransferPiece d p

/-- **T17**: the root of the cut. Almost surely T16 holds for all `z` and all the
finitely many gadgets. Take `z` in the good set and extend `u` by 0 off the component. The radius
`R'` is `K + 1` if an end is inner (T2, T3). Otherwise it is a scale `m ≥ K + 1` with no witness
for the local graph at `z` (T5, T4, T16; witnesses at larger scales are witnesses at `m`), and
`innerCube z m ⊆ innerCube 0 R`. Then T1 and `q` not dividing `P.length - 1`.
`0 < p` is; `z + A` is in an infinite component by. -/
def Assembly : Prop :=
  PathCurrentStatement → InnerEndStatement → BothInnerStatement → BridgeGadgetStatement →
    EtaGadgetStatement → NullStatement → TransferConclusion

end IntegerRigidity.CutT
