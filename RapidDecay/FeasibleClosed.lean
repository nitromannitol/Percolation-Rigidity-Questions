/-
The set of pairs (configuration, set of vertices) for which some function with the growth bound
changes by 1 across a given bond is closed: it is the projection of a closed set of triples along
a compact product of intervals.
-/
import RapidDecay.PiecesMoments

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set
open scoped BigOperators Topology Classical

namespace RigidityDecay

open LatticeProb.Percolation

namespace FeasibleClosedProof

/-- A function switched by a continuous Boolean is continuous. -/
theorem continuous_switch {X : Type*} [TopologicalSpace X] {b : X → Bool} (hb : Continuous b)
    {f : X → ℝ} (hf : Continuous f) : Continuous fun x => if b x = true then f x else 0 := by
  have clopen : IsClopen {x | b x = true} := (isClopen_discrete {true}).preimage hb
  refine Continuous.if (fun x hx => ?_) hf continuous_const
  rw [clopen.frontier_eq] at hx
  exact hx.elim

theorem isClosed_feasibleSet (d m : ℕ) (M : ℝ) (D : Finset (Vertex d)) (a : Vertex d × Fin d) :
    IsClosed (feasibleSet m M D a) := by
  -- the growth bound bounds every value
  let radius : Vertex d → ℕ := fun y =>
    ⌈dist (latticeEuclideanEmbedding y) (latticeEuclideanEmbedding (0 : Vertex d))⌉₊
  let B : Vertex d → ℝ := fun y => Real.sqrt (M * ((radius y : ℝ) + 1) ^ (2 * m + d))
  set K : Set (Vertex d → ℝ) := Set.pi univ fun y => Icc (-B y) (B y) with hK
  have : CompactSpace K :=
    isCompact_iff_compactSpace.1 (isCompact_univ_pi fun _ => isCompact_Icc)
  -- the closed set of triples
  let T : Set ((Configuration d × (Vertex d → Bool)) × K) :=
    {p | (∀ y, p.1.2 y = false → p.2.val y = 0) ∧ (∀ y ∈ D, p.2.val y = 0) ∧
      (∀ y, p.1.2 y = true → ∑ j : Fin d,
        ((if p.1.1 (dirBond y j) = true then p.2.val (y + Pi.single j 1) - p.2.val y else 0) +
          (if p.1.1 (dirBond (y - Pi.single j 1) j) = true
            then p.2.val (y - Pi.single j 1) - p.2.val y else 0)) = 0) ∧
      (∀ n : ℕ, ∑ y ∈ (finite_latticeEuclideanBall (0 : Vertex d) ((n : ℝ) + 1)).toFinset,
        p.2.val y ^ 2 ≤ M * ((n : ℝ) + 1) ^ (2 * m + d)) ∧
      p.2.val a.1 - p.2.val (a.1 + Pi.single a.2 1) = 1}
  have image : feasibleSet m M D a = Prod.fst '' T := by
    ext w
    constructor
    · rintro ⟨q, h1, h2, h3, h4, h5⟩
      have bound : q ∈ K := by
        rw [hK]
        intro y _
        have mem : y ∈ (finite_latticeEuclideanBall (0 : Vertex d) ((radius y : ℝ) + 1)).toFinset := by
          rw [Set.Finite.mem_toFinset]
          show dist (latticeEuclideanEmbedding y) (latticeEuclideanEmbedding (0 : Vertex d)) <
            (radius y : ℝ) + 1
          exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one (radius y : ℝ))
        have sq : q y ^ 2 ≤ M * ((radius y : ℝ) + 1) ^ (2 * m + d) :=
          (Finset.single_le_sum (f := fun z => q z ^ 2) (fun z _ => sq_nonneg (q z)) mem).trans
            (h4 (radius y))
        exact abs_le.1 (Real.abs_le_sqrt sq)
      exact ⟨(w, ⟨q, bound⟩), ⟨h1, h2, h3, h4, h5⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.2.val, hp⟩
  have value : ∀ y, Continuous fun p : (Configuration d × (Vertex d → Bool)) × K => p.2.val y :=
    fun y => (continuous_apply y).comp (continuous_subtype_val.comp continuous_snd)
  have bond : ∀ b, Continuous fun p : (Configuration d × (Vertex d → Bool)) × K => p.1.1 b :=
    fun b => (continuous_apply b).comp (continuous_fst.comp continuous_fst)
  have site : ∀ y, Continuous fun p : (Configuration d × (Vertex d → Bool)) × K => p.1.2 y :=
    fun y => (continuous_apply y).comp (continuous_snd.comp continuous_fst)
  have switch : ∀ (y : Vertex d) (b : Bool)
      (P : Set ((Configuration d × (Vertex d → Bool)) × K)), IsClosed P →
      IsClosed {p : (Configuration d × (Vertex d → Bool)) × K | p.1.2 y = b → p ∈ P} := by
    intro y b P hP
    have e : {p : (Configuration d × (Vertex d → Bool)) × K | p.1.2 y = b → p ∈ P} =
        (fun p => p.1.2 y) ⁻¹' {b}ᶜ ∪ P := by
      ext p
      exact imp_iff_not_or
    rw [e]
    exact ((isClosed_discrete _).preimage (site y)).union hP
  have closed : IsClosed T := by
    refine IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ ?_)))
    · rw [setOf_forall]
      exact isClosed_iInter fun y => switch y false _ (isClosed_eq (value y) continuous_const)
    · simp only [setOf_forall]
      exact isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_eq (value y) continuous_const
    · rw [setOf_forall]
      refine isClosed_iInter fun y => switch y true _ (isClosed_eq ?_ continuous_const)
      refine continuous_finsetSum _ fun j _ => Continuous.add ?_ ?_
      · exact continuous_switch (bond _) ((value _).sub (value _))
      · exact continuous_switch (bond _) ((value _).sub (value _))
    · rw [setOf_forall]
      exact isClosed_iInter fun n =>
        isClosed_le (continuous_finsetSum _ fun y _ => (value y).pow 2) continuous_const
    · exact isClosed_eq ((value _).sub (value _)) continuous_const
  rw [image]
  exact isClosedMap_fst_of_compactSpace T closed

end FeasibleClosedProof

/-- M13. -/
theorem FeasibleClosed_holds (d : ℕ) (_ : 3 ≤ d) : FeasibleClosed d :=
  fun m M D a => FeasibleClosedProof.isClosed_feasibleSet d m M D a

end RigidityDecay

#print axioms RigidityDecay.FeasibleClosed_holds
