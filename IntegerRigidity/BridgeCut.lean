import IntegerRigidity.Pieces

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntegerRigidity
open LatticeProb.Percolation

/-!
# The folded Wheatstone bridge: its parts

This file splits the construction of the bridge (Lemma 3.1) into parts, each stated as a
proposition, and proves that the parts together give `BridgePiece d` for every `d ≥ 2`. The parts
themselves are proved in the other `Bridge` files.

For `d = 1` the statement `BridgePiece 1` is false: the only subgraph of the line that carries the
current from `A` to `C` is the segment itself, and on it the integer difference along the first
edge is `1`, which no large `n` divides. This is why the theorem assumes `2 ≤ d`.

Representation. Every piece of the bridge in the lattice is a finite list of lattice points (a
simple path), and the bridge is a list of such paths that meet only at common end points. We use
lists rather than a `SimpleGraph` because the path `P` of `IsBridgePath` is a list, because
lengths and end points of lists are directly computable, and because the network argument works
one path at a time: inside a path every vertex has exactly two neighbours, so a harmonic function
is linear along it. The graph `W` of `IsBridge` is then the union of the edges of the paths.
-/

namespace BridgeCut

/-! ## Abstract networks -/

/-- An abstract network: a finite multiset of edges, each with two end nodes and a length
(its resistance). -/
abbrev Net (α : Type) := Multiset (α × α × ℕ)

/-- The current leaving the node `x` of the network for the potential `φ`. -/
noncomputable def current {α : Type} [DecidableEq α] (E : Net α) (φ : α → ℝ) (x : α) : ℝ :=
  (E.map fun e => (if e.1 = x then (φ x - φ e.2.1) / e.2.2 else 0) +
    (if e.2.1 = x then (φ x - φ e.1) / e.2.2 else 0)).sum

/-- Between the nodes `a` and `c` the network has effective resistance `R`: every potential that
is harmonic away from `a` and `c` sends the current `(φ a - φ c) / R` out of `a`. -/
def IsTwoTerminal {α : Type} [DecidableEq α] (E : Net α) (a c : α) (R : ℝ) : Prop :=
  ∀ φ : α → ℝ, (∀ x, x ≠ a → x ≠ c → current E φ x = 0) →
    current E φ a = (φ a - φ c) / R ∧ current E φ c = (φ c - φ a) / R

/-- The divisibility forced by the network on integer potentials whose difference across every
edge is a multiple of the length of that edge (as it is for an integer function that is linear
along a lattice path). -/
def ForcesDivisibility {α : Type} [DecidableEq α] (E : Net α) (a c : α) (R n : ℕ) : Prop :=
  ∀ u : α → ℤ, (∀ x, x ≠ a → x ≠ c → current E (fun y => (u y : ℝ)) x = 0) →
    (∀ e ∈ E, (e.2.2 : ℤ) ∣ u e.2.1 - u e.1) →
    ∃ I : ℤ, u c - u a = (R : ℤ) * I ∧ (n : ℤ) ∣ 480 * I

/-- Two nodes are joined by an edge of the network. -/
def netAdj {α : Type} (E : Net α) (x y : α) : Prop :=
  ∃ e ∈ E, (e.1 = x ∧ e.2.1 = y) ∨ (e.1 = y ∧ e.2.1 = x)

/-- Every edge of the network can be reached from the node `a`. -/
def NetReach {α : Type} (E : Net α) (a : α) : Prop :=
  ∀ e ∈ E, Relation.ReflTransGen (netAdj E) a e.1

/-- The nodes of a network. -/
def nodeSet {α : Type} (E : Net α) : Set α := {x | ∃ e ∈ E, e.1 = x ∨ e.2.1 = x}

/-- Rename the nodes of an edge. -/
def mapEdge {α β : Type} (f : α → β) (e : α × α × ℕ) : β × β × ℕ := (f e.1, f e.2.1, e.2.2)

/-! ## Digits and ladders -/

/-- `[b₀; b₁, ..., b_r] = b₀ + [0; b₁, ..., b_r]`. -/
def cfFull : List ℕ → ℚ
  | [] => 0
  | b :: l => b + continuedFractionValue l

/-- One step of a two-rail ladder: a series step adds lengths `a` and `b` to the two rails and
moves to a new pair of nodes; a rung step joins the two current nodes by an edge. -/
inductive Step
  | series (a b : ℕ)
  | rung (ℓ : ℕ)

/-- The ladder as a network on the nodes `(k, false)` (first rail) and `(k, true)` (second rail),
starting at the pair `k`. The closing path of a ladder that ends with a series step is a rung
step, since it joins the two last nodes. -/
def ladderNet : ℕ → List Step → Net (ℕ × Bool)
  | _, [] => 0
  | k, Step.series a b :: st =>
      ((k, false), (k + 1, false), a) ::ₘ ((k, true), (k + 1, true), b) ::ₘ ladderNet (k + 1) st
  | k, Step.rung ℓ :: st => ((k, false), (k, true), ℓ) ::ₘ ladderNet k st

/-- The steps realise the digits. The flag says whether the first digit is a series digit (rails
of total length `480 b`) or a parallel digit (a rung of length `480 / b`). A last series digit
`b` is realised by a closing path of length exactly `480 b`. -/
def Matches : Bool → List ℕ → List Step → Prop
  | true, [b], [Step.rung ℓ] => ℓ = 480 * b
  | false, [b], [Step.rung ℓ] => ℓ * b = 480
  | true, b :: c :: β, Step.series x y :: st =>
      0 < x ∧ 0 < y ∧ x + y = 480 * b ∧ Matches false (c :: β) st
  | false, b :: c :: β, Step.rung ℓ :: st => ℓ * b = 480 ∧ Matches true (c :: β) st
  | _, _, _ => False

/-! ## The bridge as an abstract network -/

/-- Labels of the nodes of the bridge: `inl 0, ..., inl 5` are `A_K`, `C_K`, `A''`, `C''`, `M₁`,
`M₂`; `inr (i, k, b)` is the node of rail `b` of the pair `k ≥ 1` of ladder `i`. -/
abbrev BNode := Fin 6 ⊕ (Fin 4 × ℕ × Bool)

/-- The two end nodes of the four ladders: `H₁` on `{A'', M₁}`, `H₁` on `{M₂, C''}`, `H₂` on
`{A'', M₂}`, `H₂` on `{M₁, C''}`. -/
def ladderEnds : Fin 4 → Fin 6 × Fin 6 := ![(2, 4), (5, 3), (2, 5), (4, 3)]

/-- The first digit of the ladder is a series digit (`H₁`) or a parallel digit (`H₂`). -/
def ladderSeries : Fin 4 → Bool := ![true, true, false, false]

/-- The node of the bridge that is the node `x` of ladder `i`. -/
def pairNode (i : Fin 4) (x : ℕ × Bool) : BNode :=
  if x.1 = 0 then Sum.inl (if x.2 then (ladderEnds i).2 else (ladderEnds i).1)
  else Sum.inr (i, x.1, x.2)

/-- The whole bridge: the outer paths `γ_A` and `γ_C`, the path of length `480` from `M₂` to
`M₁`, and the four ladders. -/
def bridgeIdx (s₁ s₂ : ℕ) (st : Fin 4 → List Step) : Net BNode :=
  (Sum.inl 0, Sum.inl 2, s₁) ::ₘ (Sum.inl 3, Sum.inl 1, s₂) ::ₘ (Sum.inl 5, Sum.inl 4, 480) ::ₘ
    ∑ i, (ladderNet 0 (st i)).map (mapEdge (pairNode i))

/-- The bridge with its nodes placed by `pos`. -/
abbrev bridgeNet {α : Type} (pos : BNode → α) (s₁ s₂ : ℕ) (st : Fin 4 → List Step) : Net α :=
  (bridgeIdx s₁ s₂ st).map (mapEdge pos)

/-! ## B1: algebra -/

/-- **Part B1.1** (step 1, the digits). From `m₀ / n = [0; α₁, ..., α_m]` one passes to
`m₁ / m₂ = [β₀; ..., β_r]` with `m₁ + m₂ = n`, dropping `α₁` when it is `1`. A length-four
expansion has denominator at most `701`, so at least four digits remain; the numerator `m₁`
is at least the Fibonacci number of the length, which bounds the length by `3 log n`. Uses
`continuedFractionValue`, `Nat.Coprime`, `Real.log` and Fibonacci bounds (`Nat.fib`). Extreme cases: an expansion ending with the digit 1 (allowed by
`boundedQuotientDenominators`), and `α₁ = 1`, where the first digit is dropped. -/
def DigitsPart : Prop :=
  ∀ n ∈ boundedQuotientDenominators 5, 1000 ≤ n →
    ∃ (m₁ m₂ : ℕ) (β : List ℕ), m₁ + m₂ = n ∧ Nat.Coprime m₁ m₂ ∧ 0 < m₁ ∧ 0 < m₂ ∧
      (∀ b ∈ β, 1 ≤ b ∧ b ≤ 5) ∧ 4 ≤ β.length ∧ (β.length : ℝ) ≤ 3 * Real.log n ∧
      (m₁ : ℚ) / m₂ = cfFull β

/-- **Part B1.2** (step 1, resistance of the ladders). By induction on the digits, from the last
one: a series step adds `480 b`, a rung of length `480 / b` in parallel turns `480 τ` into
`480 / (b + 1 / τ)`. The ladder is connected from its first node. Uses `Multiset` sums and
field arithmetic. Extreme cases: one digit only (the ladder is a
single edge), a digit equal to 1 (rung of length 480) or 5 (rung of length 96). -/
def LadderPart : Prop :=
  ∀ (s : Bool) (β : List ℕ) (st : List Step), (∀ b ∈ β, 1 ≤ b ∧ b ≤ 5) → Matches s β st →
    IsTwoTerminal (ladderNet 0 st) (0, false) (0, true)
      (if s then 480 * (cfFull β : ℝ) else 480 / (cfFull β : ℝ)) ∧
    NetReach (ladderNet 0 st) (0, false)

/-- **Part B1.3** (step 1, the bridge). If the four ladders have resistances `r₁ = 480 m₁ / m₂`
and `r₂ = 480 m₂ / m₁` and their inner nodes are distinct, then for every potential harmonic
away from `A_K` and `C_K`: `φ(M₁) - φ(A'') = m₁ / n (φ(C'') - φ(A''))`, the bridge between `A''`
and `C''` carries the current of a single resistance `480`, and the total resistance is
`s₁ + 480 + s₂`. The proof replaces each ladder by one edge and solves the Kirchhoff equations
at `A''`, `M₁`, `M₂`, `C''`, using `r₁ r₂ = 480²`. Extreme case: one
ladder that ends at once (its network is a single rung or rail pair). -/
def WheatstonePart : Prop :=
  ∀ (α : Type) [DecidableEq α] (pos : BNode → α) (m₁ m₂ s₁ s₂ : ℕ) (st : Fin 4 → List Step),
    0 < m₁ → 0 < m₂ → 0 < s₁ → 0 < s₂ → Set.InjOn pos (nodeSet (bridgeIdx s₁ s₂ st)) →
    (∀ i, IsTwoTerminal (ladderNet 0 (st i)) (0, false) (0, true)
        (if ladderSeries i then 480 * ((m₁ : ℝ) / m₂) else 480 / ((m₁ : ℝ) / m₂)) ∧
      NetReach (ladderNet 0 (st i)) (0, false)) →
    IsTwoTerminal (bridgeNet pos s₁ s₂ st) (pos (.inl 0)) (pos (.inl 1))
        ((s₁ + 480 + s₂ : ℕ) : ℝ) ∧
      NetReach (bridgeNet pos s₁ s₂ st) (pos (.inl 0)) ∧
      ∀ φ : α → ℝ,
        (∀ x, x ≠ pos (.inl 0) → x ≠ pos (.inl 1) → current (bridgeNet pos s₁ s₂ st) φ x = 0) →
        φ (pos (.inl 4)) - φ (pos (.inl 2)) =
            (m₁ : ℝ) / ((m₁ : ℝ) + m₂) * (φ (pos (.inl 3)) - φ (pos (.inl 2))) ∧
          ((s₁ + 480 + s₂ : ℕ) : ℝ) * (φ (pos (.inl 3)) - φ (pos (.inl 2))) =
            480 * (φ (pos (.inl 1)) - φ (pos (.inl 0))) ∧
          ((s₁ + 480 + s₂ : ℕ) : ℝ) * (φ (pos (.inl 2)) - φ (pos (.inl 0))) =
            (s₁ : ℝ) * (φ (pos (.inl 1)) - φ (pos (.inl 0)))

/-- **Part B1.4** (step 1, the divisibility). With `I` the integer step along `γ_A`, the three
relations of the bridge give `C - A = R I` and `n (M₁ - A'') = 480 m₁ I`; since `m₁` is prime to
`n = m₁ + m₂`, `n` divides `480 I`. Uses `Int.dvd_of_dvd_mul_right_of_gcd_one` or
`IsCoprime.dvd_of_dvd_mul_left`. Extreme case: `I = 0`. -/
def DivisibilityPart : Prop :=
  ∀ (a a'' c'' m c : ℤ) (s₁ s₂ m₁ m₂ : ℕ), 0 < s₁ → Nat.Coprime m₁ m₂ → 0 < m₁ + m₂ →
    (s₁ : ℤ) ∣ a'' - a →
    (m : ℝ) - a'' = (m₁ : ℝ) / ((m₁ : ℝ) + m₂) * ((c'' : ℝ) - a'') →
    ((s₁ + 480 + s₂ : ℕ) : ℝ) * ((c'' : ℝ) - a'') = 480 * ((c : ℝ) - a) →
    ((s₁ + 480 + s₂ : ℕ) : ℝ) * ((a'' : ℝ) - a) = (s₁ : ℝ) * ((c : ℝ) - a) →
    ∃ I : ℤ, c - a = ((s₁ + 480 + s₂ : ℕ) : ℤ) * I ∧ ((m₁ + m₂ : ℕ) : ℤ) ∣ 480 * I

/-! ## B2: from the abstract network to the lattice -/

variable {d : ℕ}

/-- `v` is the first or the last point of `p`. -/
def IsEnd (p : List (Vertex d)) (v : Vertex d) : Prop := p.head? = some v ∨ p.getLast? = some v

/-- A system of simple lattice paths, each with at least two edges, any two of which meet only
in points that are end points of both. -/
def IsPathSystem (S : List (List (Vertex d))) : Prop :=
  (∀ p ∈ S, 3 ≤ p.length ∧ p.Nodup ∧ p.IsChain (nearestNeighborGraph d).Adj) ∧
  S.Pairwise (fun p q => ∀ v, v ∈ p → v ∈ q → IsEnd p v ∧ IsEnd q v)

/-- The network of a path system: one edge per path, of length the number of its edges. -/
def netOf (S : List (List (Vertex d))) : Net (Vertex d) :=
  (S.map fun p => (p.headD 0, p.getLastD 0, p.length - 1) : Multiset _)

/-- The lattice graph made of the edges of the paths. -/
def systemGraph (S : List (List (Vertex d))) : SimpleGraph (Vertex d) :=
  SimpleGraph.fromRel fun x y => ∃ p ∈ S, (x, y) ∈ p.zip p.tail

/-- **Part B2** (step 1, the lattice form of the network). Inside a path every vertex has exactly
its two neighbours on the path, so zero flux makes the function linear along the path; at an end
point the flux is then the current of the abstract network. Integer functions have an integer
step along each path, so the difference across a path is a multiple of its length. The other
clauses of `IsBridge` follow from the position of the paths. Uses `finsum_mem_eq_sum`,
`List.Nodup`, `List.IsChain`, `SimpleGraph.fromRel_adj`, `SimpleGraph.Reachable`. Extreme case: a vertex of the boundary that is not `A` or `C` lies on no path, so
its flux is an empty sum. -/
def NetworkPart (d : ℕ) : Prop :=
  ∀ (K : ℕ) (A C : Vertex d) (R n : ℕ) (S : List (List (Vertex d))),
    IsPathSystem S →
    (∀ p ∈ S, ∀ v ∈ p, v ∈ cube 0 K) →
    (∀ p ∈ S, ∀ v ∈ p, v ∈ innerCube 0 K ∨ ((v = A ∨ v = C) ∧ IsEnd p v)) →
    NetReach (netOf S) A →
    IsTwoTerminal (netOf S) A C (R : ℝ) → ForcesDivisibility (netOf S) A C R n →
    IsBridge K A C R n (systemGraph S)

/-! ## B3: the embedding. Geometry helpers -/

/-- The coordinate `k` of a lattice point (zero if `k ≥ d`). -/
def coord (x : Vertex d) (k : ℕ) : ℤ := if h : k < d then x ⟨k, h⟩ else 0

/-- The point with first three coordinates `a`, `b`, `c` and all further coordinates `r`. -/
def pt (d : ℕ) (a b c r : ℤ) : Vertex d :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else r

/-- The unit vector of axis `k`. -/
def eVec (d k : ℕ) : Vertex d := fun i => if i.val = k then 1 else 0

/-- A rectangle in the plane of the first two axes. -/
def rect (d : ℕ) (a₁ a₂ b₁ b₂ : ℤ) : Set (Vertex d) :=
  {x | a₁ ≤ coord x 0 ∧ coord x 0 ≤ a₂ ∧ b₁ ≤ coord x 1 ∧ coord x 1 ≤ b₂ ∧
    ∀ i : Fin d, 2 ≤ i.val → x i = 0}

/-- The rotation by `180°` in the plane of the first two axes. -/
def rot (x : Vertex d) : Vertex d := fun i => if i.val < 2 then -x i else x i

/-- The reflection across the hyperplane `x₀ = 0`. -/
def refl0 (x : Vertex d) : Vertex d := fun i => if i.val = 0 then -x i else x i

/-- Apply the reflection or not. -/
def flipIf (σ : Bool) (x : Vertex d) : Vertex d := if σ then refl0 x else x

/-- A simple lattice path from `x` to `y`. -/
def IsLatticePath (p : List (Vertex d)) (x y : Vertex d) : Prop :=
  p.head? = some x ∧ p.getLast? = some y ∧ p.Nodup ∧ p.IsChain (nearestNeighborGraph d).Adj

/-! ### Combs -/

/-- The loop of width `w` of a comb at row `t`: `w` steps in direction `v`, one step in direction
`u`, `w` steps back. -/
def combLoop (x u v : Vertex d) (t w : ℕ) : List (Vertex d) :=
  (List.range' 1 w).map (fun k : ℕ => x + (t : ℤ) • u + (k : ℤ) • v) ++
    ((List.range' 1 w).reverse).map (fun k : ℕ => x + ((t : ℤ) + 1) • u + (k : ℤ) • v)

/-- A comb: from `x` it walks `h` unit steps in direction `u`; before the step from row `t` to
row `t + 1` it makes a loop of the width listed for `t` in `L` (none if `t` is not listed),
towards `v`. Each loop of width `w` adds `2 w` edges. -/
def comb (x u v : Vertex d) (h : ℕ) (L : List (ℕ × ℕ)) : List (Vertex d) :=
  (List.range h).flatMap
      (fun t : ℕ => (x + (t : ℤ) • u) :: combLoop x u v t ((List.lookup t L).getD 0)) ++
    [x + (h : ℤ) • u]

/-- Admissible loop data: rows in `rows`, widths between `1` and `wmax`, two loops at least three
rows apart (so one free row separates them). The set `rows` is where a placement rule enters. -/
def CombData (L : List (ℕ × ℕ)) (rows : Set ℕ) (wmax : ℕ) : Prop :=
  (∀ e ∈ L, e.1 ∈ rows ∧ 1 ≤ e.2 ∧ e.2 ≤ wmax) ∧
  L.Pairwise (fun e f => e.1 + 3 ≤ f.1 ∨ f.1 + 3 ≤ e.1)

/-! ### The central square -/

/-- The path of length `480` from `M₂ = (0, -40)` to `M₁ = (0, 40)`: a comb up the axis with loops
to the right, then the rotated comb with loops to the left. -/
def midPath (d : ℕ) (L₁ L₂ : List (ℕ × ℕ)) : List (Vertex d) :=
  comb (pt d 0 (-40) 0 0) (eVec d 1) (eVec d 0) 40 L₁ ++
    (comb (pt d 0 40 0 0) (-eVec d 1) (-eVec d 0) 40 L₂).reverse.tail

/-- The south-west rung from `A'' = (-40, 0)` to `M₂ = (0, -40)`: four steps east, a comb down the
column `-36` with loops to the east, and the row `-40` east to `M₂`. -/
def swRung (d : ℕ) (L : List (ℕ × ℕ)) : List (Vertex d) :=
  (List.range 4).map (fun k : ℕ => pt d (-40 + (k : ℤ)) 0 0 0) ++
    comb (pt d (-36) 0 0 0) (-eVec d 1) (eVec d 0) 40 L ++
    (List.range' 1 36).map (fun k : ℕ => pt d (-36 + (k : ℤ)) (-40) 0 0)

/-- The regions of the eleven central paths: the middle path, then the south-west rung, outer
rail and inner rail, the north-west outer and inner rail, and the rotations by `180°` of the
last five (north-east rung and rails, south-east rails). Each rail region ends with the two
steps into the first cube of its box. -/
def ctrRegion (d : ℕ) : Fin 11 → Set (Vertex d) :=
  let mid := rect d 0 0 (-40) 40 ∪ rect d 1 10 (-39) 0 ∪ rect d (-10) (-1) 0 39
  let rung := rect d (-40) (-36) 0 0 ∪ rect d (-36) (-36) (-40) 0 ∪ rect d (-35) (-12) (-39) 0 ∪
    rect d (-36) 0 (-40) (-40)
  let swOut := rect d (-40) (-40) (-42) 0 ∪ rect d (-72) (-40) (-42) (-42) ∪
    rect d (-116) (-72) (-119) (-43) ∪ rect d (-72) (-72) (-122) (-120)
  let swIn := rect d 0 0 (-46) (-40) ∪ rect d (-48) 0 (-46) (-46) ∪
    rect d (-48) (-6) (-119) (-47) ∪ rect d (-48) (-48) (-122) (-120)
  let nwOut := rect d (-40) (-40) 0 36 ∪ rect d (-72) (-40) 36 36 ∪
    rect d (-116) (-72) 37 119 ∪ rect d (-72) (-72) 120 122
  let nwIn := rect d (-48) 0 40 40 ∪ rect d (-48) (-12) 41 119 ∪ rect d (-48) (-48) 120 122
  ![mid, rung, swOut, swIn, nwOut, nwIn, rot '' rung, rot '' swOut, rot '' swIn, rot '' nwOut,
    rot '' nwIn]

/-- First points of the central paths. -/
def ctrStart (d : ℕ) : Fin 11 → Vertex d :=
  ![pt d 0 (-40) 0 0, pt d (-40) 0 0 0, pt d (-40) 0 0 0, pt d 0 (-40) 0 0, pt d (-40) 0 0 0,
    pt d 0 40 0 0, pt d 40 0 0 0, pt d 40 0 0 0, pt d 0 40 0 0, pt d 40 0 0 0, pt d 0 (-40) 0 0]

/-- Last points of the central paths; for the rails these are the first rung nodes of the boxes. -/
def ctrEnd (d : ℕ) : Fin 11 → Vertex d :=
  ![pt d 0 40 0 0, pt d 0 (-40) 0 0, pt d (-72) (-122) 0 0, pt d (-48) (-122) 0 0,
    pt d (-72) 122 0 0, pt d (-48) 122 0 0, pt d 0 40 0 0, pt d 72 122 0 0, pt d 48 122 0 0,
    pt d 72 (-122) 0 0, pt d 48 (-122) 0 0]

/-- **Part B3.1** (step 2, the central square). For the digits `b₀` (rails of `H₁`, rung of `H₂`)
and `b₁` (rails of `H₂`), the eleven central paths exist in their regions with the right lengths,
and also a path `γ_ctr` of length `480` from `A''` to `C''` (used only for `P`). Placement rules
in the type: the loops of the middle comb avoid the row `-40` and those of its rotated half the
row `40` (rows `1` to `39` from each end); the loops of the south-west rung avoid its own last
row `-40` (rows `0` to `38`). Rails are bent paths with comb detours inside their rectangles.
Uses `comb` lengths and `List.Nodup` on explicit lists. Extreme cases:
`b₀ = 1` (rung of length `480`, close to the comb maximum `600`), `b₀ = 5` (rung `96`, base `80`),
rails with digit `5` (length `2400`, close to the available room). -/
def CentralPart (d : ℕ) : Prop :=
  2 ≤ d → ∀ b₀ b₁ : ℕ, 1 ≤ b₀ → b₀ ≤ 5 → 1 ≤ b₁ → b₁ ≤ 5 →
    ∃ q : Fin 11 → List (Vertex d),
      (∀ k, IsLatticePath (q k) (ctrStart d k) (ctrEnd d k) ∧ ∀ v ∈ q k, v ∈ ctrRegion d k) ∧
      (∃ L₁ L₂ : List (ℕ × ℕ), CombData L₁ (Set.Icc 1 39) 10 ∧ CombData L₂ (Set.Icc 1 39) 10 ∧
        q 0 = midPath d L₁ L₂) ∧
      (∃ L : List (ℕ × ℕ), CombData L (Set.Icc 0 38) 24 ∧ q 1 = swRung d L ∧
        q 6 = (swRung d L).map rot) ∧
      (q 0).length = 481 ∧ (q 1).length = 480 / b₀ + 1 ∧
      (q 2).length + (q 3).length = 480 * b₁ + 2 ∧ (q 7).length + (q 8).length = 480 * b₁ + 2 ∧
      (q 4).length + (q 5).length = 480 * b₀ + 2 ∧ (q 9).length + (q 10).length = 480 * b₀ + 2 ∧
      ∃ γ : List (Vertex d), IsLatticePath γ (pt d (-40) 0 0 0) (pt d 40 0 0 0) ∧
        γ.length = 481 ∧ ∀ v ∈ γ, v ∈ rect d (-40) 40 (-40) 40

/-! ### Cubes of side 120

Local coordinates: the cube is `[0, 120]^d`, the rails enter through the face `x₀ = 0` at
`(0, 48, 60, ..., 60)` and `(0, 72, 60, ..., 60)`, the separation axis is the axis `1`. -/

/-- The first rung node of a cube. -/
def gP (d : ℕ) : Vertex d := pt d 2 48 60 60

/-- The second rung node of a cube. -/
def gQ (d : ℕ) : Vertex d := pt d 2 72 60 60

/-- The cube shrunk by two on every side. -/
def shrink (d : ℕ) : Set (Vertex d) := {x | ∀ i, 2 ≤ x i ∧ x i ≤ 118}

/-- The rung of a cube: a comb from `gP` to `gQ` with loops towards the axis `0`. -/
def rungComb (d : ℕ) (L : List (ℕ × ℕ)) : List (Vertex d) := comb (gP d) (eVec d 1) (eVec d 0) 24 L

/-- **Part B3.2** (step 2, the rung). Every rung length `480 / p` is reached by at most seven loops
of width at most `34`. Placement rule in the type: no loop on the rows `48` and `72` of the rails
(loop rows `1` to `22`; eight loops fit). Extreme cases: `p = 1` (length
`480`, close to the maximum `500`), `p = 5` (length `96`). -/
def RungCombPart (d : ℕ) : Prop :=
  ∀ p : ℕ, 1 ≤ p → p ≤ 5 →
    ∃ L : List (ℕ × ℕ), CombData L (Set.Icc 1 22) 34 ∧ (rungComb d L).length = 480 / p + 1

/-- The two rails of a cube that is not the last: from `gP` to `P'` and from `gQ` to `Q'` (the rung
nodes of the next cube, written in the local coordinates of this cube), of total length
`480 s`, disjoint from every admissible rung, inside the shrunk cube except for the last three
steps along the exit axis `ax` into the next cube. -/
def GadgetRails (d : ℕ) (P' Q' : Vertex d) (ax s : ℕ) (r₁ r₂ : List (Vertex d)) : Prop :=
  IsLatticePath r₁ (gP d) P' ∧ IsLatticePath r₂ (gQ d) Q' ∧ r₁.length + r₂.length = 480 * s + 2 ∧
  (∀ L : List (ℕ × ℕ), CombData L (Set.Icc 1 22) 34 → IsPathSystem [rungComb d L, r₁, r₂]) ∧
  ∀ v ∈ r₁ ++ r₂, v ∈ shrink d ∨
    ∃ t : ℤ, 0 ≤ t ∧ t ≤ 3 ∧ (v = P' - t • eVec d ax ∨ v = Q' - t • eVec d ax)

/-- **Part B3.3** (step 2, straight move). The rails go straight through the cube with comb
detours in the rows `2` to `47` and `73` to `118`. Extreme case: `s = 5`
(surplus `2160`). -/
def CubeStraightPart (d : ℕ) : Prop :=
  2 ≤ d → ∀ s : ℕ, 1 ≤ s → s ≤ 5 → ∃ r₁ r₂ : List (Vertex d),
    GadgetRails d (pt d 122 48 60 60) (pt d 122 72 60 60) 0 s r₁ r₂

/-- **Part B3.4** (step 2, orthogonal turn to the axis `2`, keeping the separation axis). Only for
`d ≥ 3`; for `d = 2` there is no such turn and the path of cubes does not use it. Placement
rule: the loops of the first leg of a rail end one column before the corner, else they meet the
loops of the second leg (room `6864` remains, `2160` is needed). Extreme
case: `s = 5`. -/
def CubeOrthPart (d : ℕ) : Prop :=
  3 ≤ d → ∀ s : ℕ, 1 ≤ s → s ≤ 5 → ∃ r₁ r₂ : List (Vertex d),
    GadgetRails d (pt d 60 48 122 60) (pt d 60 72 122 60) 2 s r₁ r₂

/-- **Part B3.5** (step 2, turn within the plane of travel and separation: the cube is left through
the face `x₁ = 120`, the new separation axis is the axis `0`). The rail from `gP` is the outer one
(base `144`), the rail from `gQ` the inner one (base `96`). Placement rule: on one of the two
rails one loop offset is refused (`15` loops against `24` on the other rail; room `3432` remains,
`2160` is needed). Extreme case: `s = 5`. -/
def CubeInPlanePart (d : ℕ) : Prop :=
  2 ≤ d → ∀ s : ℕ, 1 ≤ s → s ≤ 5 → ∃ r₁ r₂ : List (Vertex d),
    GadgetRails d (pt d 72 122 60 60) (pt d 48 122 60 60) 1 s r₁ r₂

/-- **Part B3.6** (step 2, the last cube when the last digit is a series digit `s`). The closing
path from `gP` to `gQ` runs around the rung and has exactly `480 s` edges, not `480 s - 4`, since
the edges by which the rails enter this cube belong to the rails of the previous cube. (When the
last digit is a parallel digit the last cube holds the rung only and needs no part.) Extreme cases: `s = 1` (base `296`), `s = 5` (`2400`). -/
def CubeLastPart (d : ℕ) : Prop :=
  2 ≤ d → ∀ s : ℕ, 1 ≤ s → s ≤ 5 → ∃ c : List (Vertex d),
    IsLatticePath c (gP d) (gQ d) ∧ c.length = 480 * s + 1 ∧
    (∀ L : List (ℕ × ℕ), CombData L (Set.Icc 1 22) 34 → IsPathSystem [rungComb d L, c]) ∧
    ∀ v ∈ c, v ∈ shrink d

/-! ### The four boxes -/

/-- Sign of the first coordinate in the boxes NW, SE, SW, NE. -/
def sx : Fin 4 → ℤ := ![-1, 1, -1, 1]

/-- Sign of the second coordinate in the boxes NW, SE, SW, NE. -/
def sy : Fin 4 → ℤ := ![1, -1, -1, 1]

/-- The closed box `j`, which the cubes must not leave. -/
def boxClosed (d K : ℕ) (j : Fin 4) : Set (Vertex d) :=
  {x | 0 ≤ sx j * coord x 0 ∧ sx j * coord x 0 ≤ (K : ℤ) - 10 ∧
    120 ≤ sy j * coord x 1 ∧ sy j * coord x 1 ≤ (K : ℤ) - 10 ∧
    ∀ i : Fin d, 2 ≤ i.val → -60 ≤ x i ∧ x i ≤ (K : ℤ) - 10}

/-- The box `j` shrunk by two, where the ladder of the box lies. -/
def boxInner (d K : ℕ) (j : Fin 4) : Set (Vertex d) :=
  {x | 2 ≤ sx j * coord x 0 ∧ sx j * coord x 0 ≤ (K : ℤ) - 12 ∧
    122 ≤ sy j * coord x 1 ∧ sy j * coord x 1 ≤ (K : ℤ) - 12 ∧
    ∀ i : Fin d, 2 ≤ i.val → -58 ≤ x i ∧ x i ≤ (K : ℤ) - 12}

/-- The cube of side `120` with lowest corner `z`. -/
def cubeAt (z : Vertex d) : Set (Vertex d) := {x | ∀ i, z i ≤ x i ∧ x i ≤ z i + 120}

/-- The lowest corner of the cube of box `j` next to the central square. -/
def firstCube (d : ℕ) (j : Fin 4) : Vertex d :=
  pt d (if sx j = 1 then 0 else -120) (if sy j = 1 then 120 else -240) (-60) (-60)

/-- The first rung nodes of box `j` (rail `false`, rail `true`). -/
def boxPort (d : ℕ) (j : Fin 4) (b : Bool) : Vertex d :=
  pt d (sx j * (if b = decide (sx j = 1) then 72 else 48)) (sy j * 122) 0 0

/-- Two cubes are neighbours. -/
def CubeStep (a b : Vertex d) : Prop :=
  ∃ k : ℕ, k < d ∧ (b = a + (120 : ℤ) • eVec d k ∨ b = a - (120 : ℤ) • eVec d k)

/-- **Part B3.7** (step 2, the path of cubes and the count). In every box a boustrophedon path of
distinct neighbouring cubes starts at the cube next to the central square, stays in the box,
and has at least `c K^d` cubes. Uses `Finset.card` of a product of intervals and
`Nat.floor`. Extreme cases: `d = 2` (no orthogonal turn is used),
`K` at its lower bound (the box holds few cubes). -/
def CubePathPart (d : ℕ) : Prop :=
  2 ≤ d → ∃ c : ℝ, 0 < c ∧ ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → ∀ j : Fin 4, ∃ z : List (Vertex d),
    z.head? = some (firstCube d j) ∧ z.Nodup ∧ z.IsChain CubeStep ∧
    (∀ a ∈ z, cubeAt a ⊆ boxClosed d K j) ∧ c * (K : ℝ) ^ d ≤ z.length

/-- The ladder of the digits `γ` (whose first digit is a parallel digit) in box `j`, from its
first rung nodes on. -/
def BoxLadderPart (d : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → ∀ (j : Fin 4) (γ : List ℕ),
    (∀ b ∈ γ, 1 ≤ b ∧ b ≤ 5) → 1 ≤ γ.length → (γ.length : ℝ) ≤ c * (K : ℝ) ^ d →
    ∃ (st : List Step) (node : ℕ × Bool → Vertex d) (S : List (List (Vertex d))),
      Matches false γ st ∧ IsPathSystem S ∧ netOf S = (ladderNet 1 st).map (mapEdge node) ∧
      node (1, false) = boxPort d j false ∧ node (1, true) = boxPort d j true ∧
      Set.InjOn node (nodeSet (ladderNet 1 st)) ∧ ∀ p ∈ S, ∀ v ∈ p, v ∈ boxInner d K j

/-- **Part B3.8** (step 2, the ladder in a box). Place one cube of the path per pair (parallel
digit, series digit), each cube moved into place by a symmetry of the cube that sends the
standard entry face and exit face to the actual ones; consecutive cubes share only the rung
nodes of the later cube; the last cube holds a rung, or a rung and the closing path. Uses the
cube parts and the path of cubes. Extreme cases: one or two digits only
(a single cube), `d = 2`. -/
def BoxAssemblyPart (d : ℕ) : Prop :=
  2 ≤ d → RungCombPart d → CubeStraightPart d → CubeOrthPart d → CubeInPlanePart d →
    CubeLastPart d → CubePathPart d → BoxLadderPart d

/-! ### The outer paths -/

/-- The outer collar `Q_{K-1} \ Q°_{K-7}`. -/
def collar (d K : ℕ) : Set (Vertex d) := {x | x ∈ cube 0 (K - 1) ∧ x ∉ innerCube 0 (K - 7)}

/-- The horizontal corridor: the axis `0` outside `[-39, 39]`. -/
def corridor (d K : ℕ) : Set (Vertex d) :=
  {x | x ∈ cube 0 (K - 1) ∧ 40 ≤ |coord x 0| ∧ ∀ i : Fin d, 1 ≤ i.val → x i = 0}

/-- **Part B3.9** (step 2, `γ_A` and `γ_C`). For a face vertex `A` and a middle vertex `C`, two
disjoint simple paths in the collar and the corridor lead to `A''` and `C''`, or, with
`σ = true`, to their mirror images (used when `A = (K, 0, ..., 0)`). Uses `FaceVertex`,
`MidVertex`, shortest paths in the boundary of a cube. Extreme cases: `A`
in a corner region of its face (its coordinates are clamped to `K - 7` first), `A` and `C` on
the same face, `A` and `C` on opposite faces, `K` at its lower bound. -/
def OuterPart (d : ℕ) : Prop :=
  2 ≤ d → ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → ∀ A C : Vertex d, FaceVertex K A → MidVertex K C → A ≠ C →
    ∃ (σ : Bool) (γA γC : List (Vertex d)),
      IsLatticePath γA A (flipIf σ (pt d (-40) 0 0 0)) ∧
      IsLatticePath γC C (flipIf σ (pt d 40 0 0 0)) ∧
      (∀ v ∈ γA.tail ++ γC.tail, v ∈ collar d K ∪ corridor d K) ∧ (∀ v ∈ γA, v ∉ γC) ∧
      3 ≤ γA.length ∧ 3 ≤ γC.length ∧ γA.length + γC.length ≤ 12 * d * K + 2

/-- **Part B3.10** (step 2, disjointness and position). The central regions meet only in common
end points; a central region meets a box only in its own last point (a first rung node of the
box); the boxes are disjoint; the collar and corridor meet the central regions and the square of
`γ_ctr` only in `A''` and `C''`, and miss the boxes; everything lies inside `Q_K`. Pure integer
arithmetic on coordinates (`omega` after unfolding). Extreme
case: `K` at its lower bound. -/
def DisjointPart (d : ℕ) : Prop :=
  2 ≤ d → ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K →
    (∀ k l : Fin 11, k ≠ l →
      ctrRegion d k ∩ ctrRegion d l ⊆ {ctrStart d k, ctrEnd d k} ∩ {ctrStart d l, ctrEnd d l}) ∧
    (∀ (k : Fin 11) (j : Fin 4), ctrRegion d k ∩ boxInner d K j ⊆ {ctrEnd d k}) ∧
    (∀ j j' : Fin 4, j ≠ j' → Disjoint (boxInner d K j) (boxInner d K j')) ∧
    (∀ k : Fin 11, ctrRegion d k ∩ (collar d K ∪ corridor d K) ⊆
      {pt d (-40) 0 0 0, pt d 40 0 0 0}) ∧
    rect d (-40) 40 (-40) 40 ∩ (collar d K ∪ corridor d K) ⊆ {pt d (-40) 0 0 0, pt d 40 0 0 0} ∧
    (∀ j : Fin 4, Disjoint (boxInner d K j) (collar d K ∪ corridor d K)) ∧
    (∀ k : Fin 11, ctrRegion d k ⊆ innerCube 0 K) ∧ rect d (-40) 40 (-40) 40 ⊆ innerCube 0 K ∧
    (∀ j : Fin 4, boxInner d K j ⊆ innerCube 0 K)

/-- What the embedding provides: the path `P`, and for every admissible list of digits a path
system in `Q_K` whose network is the bridge. -/
def EmbeddingPart (d : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → ∀ A C : Vertex d,
    FaceVertex K A → MidVertex K C → A ≠ C →
    ∃ (P : List (Vertex d)) (s₁ s₂ : ℕ), IsBridgePath K P A C ∧ P.length - 1 = s₁ + 480 + s₂ ∧
      0 < s₁ ∧ 0 < s₂ ∧
      ∀ β : List ℕ, (∀ b ∈ β, 1 ≤ b ∧ b ≤ 5) → 4 ≤ β.length → (β.length : ℝ) ≤ c * (K : ℝ) ^ d →
        ∃ (st : Fin 4 → List Step) (pos : BNode → Vertex d) (S : List (List (Vertex d))),
          (∀ i, Matches (ladderSeries i) β (st i)) ∧ IsPathSystem S ∧
          netOf S = bridgeNet pos s₁ s₂ st ∧ Set.InjOn pos (nodeSet (bridgeIdx s₁ s₂ st)) ∧
          pos (.inl 0) = A ∧ pos (.inl 1) = C ∧
          (∀ p ∈ S, ∀ v ∈ p, v ∈ cube 0 K) ∧
          (∀ p ∈ S, ∀ v ∈ p, v ∈ innerCube 0 K ∨ ((v = A ∨ v = C) ∧ IsEnd p v))

/-- **Part B3.11** (step 2, the assembly). The central paths for `(β₀, β₁)`, the ladders of the
boxes for the remaining digits (`β₁, ...` for `H₁`, `β₂, ...` for `H₂`), and the outer paths,
all reflected when `σ = true`, form the bridge; the paths meet only at nodes by the
disjointness part; `P` is `γ_A`, then `γ_ctr`, then `γ_C` reversed. Some paths are reversed so
that their orientation is that of the abstract network. Extreme cases:
`A` and `C` on opposite faces, the reflected case. -/
def AssemblyPart (d : ℕ) : Prop :=
  2 ≤ d → CentralPart d → BoxLadderPart d → OuterPart d → DisjointPart d → EmbeddingPart d

end BridgeCut

open BridgeCut

/-- **Lemma 3.1 from its parts.** For `d ≥ 2`, the algebra of the bridge, the passage from the
abstract network to the lattice, and the embedding parts give `BridgePiece d`. -/
theorem bridgePiece_of_parts (d : ℕ) (hd : 2 ≤ d)
    (hDigits : DigitsPart) (hLadder : LadderPart) (hWheat : WheatstonePart)
    (hDiv : DivisibilityPart) (hNet : NetworkPart d)
    (hRung : RungCombPart d) (hCentral : CentralPart d) (hStraight : CubeStraightPart d)
    (hOrth : CubeOrthPart d) (hInPlane : CubeInPlanePart d) (hLast : CubeLastPart d)
    (hCubes : CubePathPart d) (hOuter : OuterPart d) (hDisj : DisjointPart d)
    (hBoxAsm : BoxAssemblyPart d) (hAsm : AssemblyPart d) :
    BridgePiece d := by
  obtain ⟨c, hc, K₁, hemb⟩ := hAsm hd hCentral
    (hBoxAsm hd hRung hStraight hOrth hInPlane hLast hCubes) hOuter hDisj
  refine ⟨c / 3, by positivity, K₁, fun K hK A C hA hC hAC => ?_⟩
  obtain ⟨P, s₁, s₂, hP, hPlen, hs₁, hs₂, hβ⟩ := hemb K hK A C hA hC hAC
  refine ⟨P, hP, fun n hn h1000 hnX => ?_⟩
  obtain ⟨m₁, m₂, β, hsum, hcop, hm₁, hm₂, hdig, hlen4, hlenlog, hcf⟩ := hDigits n hn h1000
  -- the number of digits fits into the boxes
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : Real.log n ≤ c / 3 * (K : ℝ) ^ d := (Real.log_le_iff_le_exp hn0).2 hnX
  have hβK : (β.length : ℝ) ≤ c * (K : ℝ) ^ d := by linarith
  subst hsum
  obtain ⟨st, pos, S, hmatch, hS, hnetS, hinj, hposA, hposC, hcube, hinner⟩ :=
    hβ β hdig hlen4 hβK
  subst hposA hposC
  -- the resistances of the four ladders
  have hcfR : ((cfFull β : ℚ) : ℝ) = (m₁ : ℝ) / m₂ := by
    rw [← hcf, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  have hlad : ∀ i, IsTwoTerminal (ladderNet 0 (st i)) (0, false) (0, true)
        (if ladderSeries i then 480 * ((m₁ : ℝ) / m₂) else 480 / ((m₁ : ℝ) / m₂)) ∧
      NetReach (ladderNet 0 (st i)) (0, false) := by
    intro i
    have h := hLadder (ladderSeries i) β (st i) hdig (hmatch i)
    rwa [hcfR] at h
  obtain ⟨h2T, hreach, hrel⟩ := hWheat (Vertex d) pos m₁ m₂ s₁ s₂ st hm₁ hm₂ hs₁ hs₂ hinj hlad
  -- the divisibility
  have hfd : ForcesDivisibility (bridgeNet pos s₁ s₂ st) (pos (.inl 0)) (pos (.inl 1))
      (s₁ + 480 + s₂) (m₁ + m₂) := by
    intro u hharm hdvd
    obtain ⟨h1, h2, h3⟩ := hrel (fun y => (u y : ℝ)) hharm
    have hedge : (s₁ : ℤ) ∣ u (pos (.inl 2)) - u (pos (.inl 0)) :=
      hdvd (pos (.inl 0), pos (.inl 2), s₁)
        (Multiset.mem_map.2 ⟨(Sum.inl 0, Sum.inl 2, s₁), by simp [bridgeIdx], rfl⟩)
    exact hDiv (u (pos (.inl 0))) (u (pos (.inl 2))) (u (pos (.inl 3))) (u (pos (.inl 4)))
      (u (pos (.inl 1))) s₁ s₂ m₁ m₂ hs₁ hcop (by omega) hedge h1 h2 h3
  -- the lattice form
  have hreach' : NetReach (netOf S) (pos (.inl 0)) := by rw [hnetS]; exact hreach
  have h2T' : IsTwoTerminal (netOf S) (pos (.inl 0)) (pos (.inl 1))
      ((s₁ + 480 + s₂ : ℕ) : ℝ) := by rw [hnetS]; exact h2T
  have hfd' : ForcesDivisibility (netOf S) (pos (.inl 0)) (pos (.inl 1)) (s₁ + 480 + s₂)
      (m₁ + m₂) := by rw [hnetS]; exact hfd
  rw [hPlen]
  exact ⟨systemGraph S, hNet K _ _ _ _ S hS hcube hinner hreach' h2T' hfd'⟩

end IntegerRigidity
