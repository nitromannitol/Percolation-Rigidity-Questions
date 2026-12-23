/-
The definitions below the two theorems of `Challenge.lean`, with Mathlib only: the lattice, bond
percolation and its law, the critical probability, the infinite open component, harmonic functions
on it, and the statement `Problem17Disproof`. The code is that of the same declarations in
`RigidityAllD/Statements.lean`, word for word, in a namespace of its own, `RigidityAllDAudit`.
-/
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Topology Classical Laplacian

namespace RigidityAllDAudit

/-! ## The lattice and bond percolation -/

/-- `ℤ^d`. -/
abbrev Vertex (d : ℕ) := Fin d → ℤ

variable {d : ℕ}

/-- The coordinate vector `e_i` of `ℤ^d`. -/
def unit (i : Fin d) : Vertex d := Pi.single i 1

/-- The nearest-neighbour graph. -/
def lattice (d : ℕ) : SimpleGraph (Vertex d) where
  Adj x y := ∃ i : Fin d, y = x + unit i ∨ x = y + unit i
  symm := ⟨fun _ _ h => h.imp fun _ hi => hi.symm⟩
  loopless := ⟨fun x h => by
    obtain ⟨i, hi | hi⟩ := h <;>
    · have h0 := congrFun hi i
      simp [unit] at h0⟩

/-- Unordered nearest-neighbour bonds. -/
abbrev Bond (d : ℕ) :=
  {e : Sym2 (Vertex d) // ∃ x y : Vertex d, e = s(x, y) ∧ (∑ i, |x i - y i|) = 1}

/-- Open or closed for every bond. -/
abbrev Configuration (d : ℕ) := Bond d → Bool

/-- The bond of two neighbours. -/
def bondOfAdjacent {x y : Vertex d} (h : (lattice d).Adj x y) : Bond d :=
  ⟨s(x, y), x, y, rfl, by
    obtain ⟨i, rfl | rfl⟩ := h <;> simp [unit, Pi.single_apply, apply_ite abs]⟩

/-- The law of the bonds: each bond is open with probability `p`, independently of the others. -/
def latticeBondLaw (d : ℕ) (p : unitInterval) : Measure (Configuration d) :=
  Measure.infinitePi (fun _ : Bond d => bernoulliMeasure true false p)

/-- The graph of the open bonds. -/
def openGraph (ω : Configuration d) : SimpleGraph (Vertex d) where
  Adj x y := ∃ h : (lattice d).Adj x y, ω (bondOfAdjacent h) = true
  symm := ⟨fun x y ⟨h, ho⟩ => ⟨h.symm, by
    have e : bondOfAdjacent h.symm = bondOfAdjacent h := Subtype.ext Sym2.eq_swap
    rw [e]; exact ho⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h.ne rfl⟩

instance openGraphLocallyFinite (ω : Configuration d) : (openGraph ω).LocallyFinite :=
  fun x => Set.Finite.fintype
    (((Finset.univ.biUnion fun i : Fin d => ({x + unit i, x - unit i} : Finset (Vertex d))
      ).finite_toSet).subset (fun y hy => by
        obtain ⟨⟨i, h | h⟩, -⟩ := hy
        · exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp [h]⟩
        · exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp [h]⟩))

/-- Connected components of the open graph. -/
abbrev OpenComponent (ω : Configuration d) := (openGraph ω).ConnectedComponent

/-- There is exactly one infinite open component. -/
def HasUniqueInfiniteOpenComponent (ω : Configuration d) : Prop :=
  ∃! C : OpenComponent ω, C.supp.Infinite

/-- That component. -/
def uniqueInfiniteComponent {ω : Configuration d} (h : HasUniqueInfiniteOpenComponent ω) :
    OpenComponent ω := h.exists.choose

/-- The graph on the vertices of a component. -/
abbrev componentGraph {ω : Configuration d} (C : OpenComponent ω) := C.toSimpleGraph

instance componentGraphLocallyFinite {ω : Configuration d} (C : OpenComponent ω) :
    (componentGraph C).LocallyFinite := fun x =>
  Fintype.ofInjective
    (fun y : (componentGraph C).neighborSet x =>
      (⟨y.val.val, y.property⟩ : (openGraph ω).neighborSet x.val))
    (fun y z h => by
      have hv : y.val.val = z.val.val :=
        congrArg (fun t : (openGraph ω).neighborSet x.val => t.val) h
      exact Subtype.ext (Subtype.ext hv))

/-- `Δ u(x) = ∑_{y ~ x} (u y - u x)` on a component: the sum is over the open bonds at `x`. -/
def componentLaplacian {ω : Configuration d} (C : OpenComponent ω) (u : C → ℝ) (x : C) : ℝ :=
  ∑ y ∈ (componentGraph C).neighborFinset x, (u y - u x)

/-- The component of `x` is infinite. -/
def infiniteComponentEvent (x : Vertex d) : Set (Configuration d) :=
  {ω | ((openGraph ω).connectedComponentMk x).supp.Infinite}

/-- `θ(p)`, the probability that the component of the origin is infinite. -/
def theta (d : ℕ) (p : unitInterval) : ℝ :=
  (latticeBondLaw d p).real (infiniteComponentEvent 0)

/-- `p_c(d)`, the infimum of the `p` with `θ(p) > 0`. -/
def criticalProbability (d : ℕ) [NeZero d] : ℝ :=
  sInf {q : ℝ | ∃ p : unitInterval, (p : ℝ) = q ∧ 0 < theta d p}

/-! ## Euclidean space -/

/-- `ℝ^d` with the Euclidean norm and Lebesgue measure. -/
abbrev Rd (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The inclusion of `ℤ^d` into `ℝ^d`. -/
def latticeEuclideanEmbedding : Vertex d ↪ Rd d where
  toFun x := WithLp.toLp 2 (fun i => (x i : ℝ))
  inj' := by
    intro x y h
    funext i
    have hi := congrArg (fun v : Rd d => v i) h
    change (x i : ℝ) = (y i : ℝ) at hi
    exact_mod_cast hi

/-- The point of `ℝ^d` under a vertex of a component. -/
def pos {ω : Configuration d} {C : OpenComponent ω} (x : C) : Rd d :=
  latticeEuclideanEmbedding x.val

/-! ## Dyadic scales and the first coordinate vector -/

/-- A dyadic number: a power of two. -/
def IsDyadic (n : ℕ) : Prop := ∃ k : ℕ, n = 2 ^ k

/-- The vector with `1` in coordinate `i` and `0` elsewhere (zero if `i ≥ d`). The vector `e_1` of
the statements is `basis d 0`. -/
def basis (d i : ℕ) : Rd d := WithLp.toLp 2 (fun j => if (j : ℕ) = i then 1 else 0)

/-! ## The theorem and the printed problem -/

/-- `h` is harmonic at every vertex of the component. -/
def IsHarmonic {ω : Configuration d} (C : OpenComponent ω) (h : C → ℝ) : Prop :=
  ∀ x, componentLaplacian C h x = 0

/-- `B_N`, the lattice points of the closed ball of radius `N`. -/
def latticeBall (d N : ℕ) : Set (Vertex d) :=
  {y | ‖latticeEuclideanEmbedding y‖ ≤ (N : ℝ)}

/-- `A ∩ B_N` for a set `A` of vertices of the component. -/
def sitesIn {ω : Configuration d} (C : OpenComponent ω) (A : Set C) (N : ℕ) : Set C :=
  {x | x ∈ A ∧ x.val ∈ latticeBall d N}

/-- "Positive density": `liminf |A ∩ B_N| / |B_N| > 0`, written without `liminf`. -/
def PositiveDensity {ω : Configuration d} (C : OpenComponent ω) (A : Set C) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    c * ((latticeBall d N).ncard : ℝ) ≤ ((sitesIn C A N).ncard : ℝ)

/-- The vertices of the component in the balls `B_{aT}(T e_1)`, dyadic `T ≥ T₀`. -/
def farBalls {ω : Configuration d} (C : OpenComponent ω) (a : ℝ) (T₀ : ℕ) : Set C :=
  {x | ∃ T : ℕ, IsDyadic T ∧ T₀ ≤ T ∧ ‖pos x - (T : ℝ) • basis d 0‖ ≤ a * T}

/-- For almost every configuration there are a unique infinite component, a nonconstant harmonic
function `h` on it and a `T₀` such that `|h| ≤ exp(-c T^{1/8})` on the balls `B_{aT}(T e_1)`,
dyadic `T ≥ T₀`, and these balls hold a set of positive density. -/
def SmallOnDenseSet (d : ℕ) (p : unitInterval) (a c : ℝ) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∃ hu : HasUniqueInfiniteOpenComponent ω,
    ∃ h : uniqueInfiniteComponent hu → ℝ, IsHarmonic (uniqueInfiniteComponent hu) h ∧
      (∃ x y, h x ≠ h y) ∧ ∃ T₀ : ℕ,
        (∀ T : ℕ, IsDyadic T → T₀ ≤ T → ∀ x : uniqueInfiniteComponent hu,
          ‖pos x - (T : ℝ) • basis d 0‖ ≤ a * T →
            |h x| ≤ Real.exp (-c * (T : ℝ) ^ (1 / 8 : ℝ))) ∧
        PositiveDensity (uniqueInfiniteComponent hu)
          (farBalls (uniqueInfiniteComponent hu) a T₀)

/-- Problem 1.7 of Bou-Rabee, Cooperman and Dario as printed: a harmonic function on the infinite
component which is bounded on a set of positive density is constant. -/
def PrintedProblem (d : ℕ) (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂latticeBondLaw d p, ∃ hu : HasUniqueInfiniteOpenComponent ω,
    ∀ h : uniqueInfiniteComponent hu → ℝ, IsHarmonic (uniqueInfiniteComponent hu) h →
      (∃ M : ℝ, PositiveDensity (uniqueInfiniteComponent hu) {x | |h x| ≤ M}) → ∀ x y, h x = h y

/-- In every dimension at least two there are `a, c > 0`, depending on `d` only, such that for
every `p` in `(p_c, 1)` there is the harmonic function of `SmallOnDenseSet`, and the printed problem
fails. -/
def Problem17Disproof : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
    ∀ p : unitInterval, criticalProbability d < (p : ℝ) → (p : ℝ) < 1 →
      SmallOnDenseSet d p a c ∧ ¬ PrintedProblem d p

end RigidityAllDAudit
