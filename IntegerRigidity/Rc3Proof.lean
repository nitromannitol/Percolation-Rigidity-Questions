/-
The part `Lemma52Measurable`: the three parts of its cut, and with the root of that cut the part
itself. The box solutions and their limit follow from the box statement. A box solution depends on
the configuration only through finitely many bonds and finitely many events, so it is measurable.
The result is about Problem 1.4.
-/
import IntegerRigidity.BoxProof
import IntegerRigidity.CutRc3Root

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped BigOperators

namespace IntegerRigidity.CutRc3

open LatticeProb LatticeProb.Percolation

variable {d : ℕ}

/-- **Rc3a.** -/
theorem boxSolutions_holds : BoxSolutionsStatement :=
  IntegerRigidity.CutBox.boxSolutionsRoot IntegerRigidity.CutBox.boxShared_holds

/-- **Rc3b.** -/
theorem boxLimit_holds : BoxLimit := fun _ h =>
  IntegerRigidity.CutBox.boxLimitRoot IntegerRigidity.CutBox.boxShared_holds h

/-- **Rc3c.** -/
theorem boxMeasurableStatement_holds : BoxMeasurableStatement := by
  classical
  intro d s t n x
  set Q : Finset (Vertex d) := Fintype.piFinset fun _ : Fin d => Finset.Icc (-(n : ℤ)) n with hQ
  set N : Finset (Vertex d) := Q.biUnion fun y => nbrFinset y with hN
  have hmemQ : ∀ y : Vertex d, y ∈ cube (0 : Vertex d) n → y ∈ Q := by
    intro y hy
    rw [hQ, Fintype.mem_piFinset]
    intro i
    have h : |y i - 0| ≤ (n : ℤ) := hy i
    rw [sub_zero, abs_le] at h
    exact Finset.mem_Icc.2 h
  -- the data on which the box problem depends
  set F : Configuration d → (Q × N → Prop) × (Q → Prop) := fun ω =>
    (fun e => (openGraph ω).Adj e.1.val e.2.val, fun q => ω ∈ infiniteComponentEvent q.val) with hF
  have hFm : Measurable F := by
    refine Measurable.prodMk (measurable_pi_lambda _ fun e => ?_)
      (measurable_pi_lambda _ fun q => ?_)
    · exact measurableSet_setOf.1 (measurableSet_openGraph_adj _ _)
    · exact measurableSet_setOf.1 (measurableSet_infiniteComponentEvent _)
  have hkey : ∀ (P P' : (Vertex d → ℝ) → Prop), P = P' →
      (if H : ∃ u, P u then H.choose else 0) = (if H : ∃ u, P' u then H.choose else 0) := by
    intro P P' h
    subst h
    rfl
  have hfac : ∀ ω ω' : Configuration d, F ω = F ω' → boxSol ω s t n = boxSol ω' s t n := by
    intro ω ω' h
    have hinf : ∀ y ∈ cube (0 : Vertex d) n,
        (ω ∈ infiniteComponentEvent y ↔ ω' ∈ infiniteComponentEvent y) := fun y hy =>
      iff_of_eq (congrFun (congrArg Prod.snd h) ⟨y, hmemQ y hy⟩)
    have hadj : ∀ y ∈ cube (0 : Vertex d) n, ∀ z,
        ((openGraph ω).Adj y z ↔ (openGraph ω').Adj y z) := by
      intro y hy z
      by_cases hz : z ∈ nbrFinset y
      · exact iff_of_eq (congrFun (congrArg Prod.fst h)
          (⟨y, hmemQ y hy⟩, ⟨z, Finset.mem_biUnion.2 ⟨y, hmemQ y hy, hz⟩⟩))
      · have hno : ∀ η : Configuration d, ¬ (openGraph η).Adj y z := fun η ha =>
          hz (Graph.Zd.mem_nbrFinset.mpr (Graph.Zd.adj_iff.mp (openGraph_le η ha)))
        exact iff_of_false (hno ω) (hno ω')
    have hlap : ∀ y ∈ cube (0 : Vertex d) n, ∀ u : Vertex d → ℝ,
        openLaplacian ω u y = openLaplacian ω' u y := by
      intro y hy u
      unfold openLaplacian
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext z
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      exact hadj y hy z
    have hsol : SolvesBox ω s t n = SolvesBox ω' s t n := by
      funext u
      refine propext (and_congr ?_ ?_)
      · refine forall_congr' fun y => forall_congr' fun hy => ?_
        rw [hlap y hy u]
        exact imp_congr (hinf y hy) Iff.rfl
      · exact forall_congr' fun y => imp_congr (not_congr (and_congr_right (hinf y))) Iff.rfl
    unfold boxSol
    exact hkey _ _ hsol
  let g : (Q × N → Prop) × (Q → Prop) → ℝ := fun a =>
    if h : ∃ ω, F ω = a then boxSol h.choose s t n x else 0
  have hg : (fun ω : Configuration d => boxSol ω s t n x) = g ∘ F := by
    funext ω
    have h : ∃ ω', F ω' = F ω := ⟨ω, rfl⟩
    change boxSol ω s t n x = dite (∃ ω', F ω' = F ω) (fun h => boxSol h.choose s t n x) _
    rw [dif_pos h, hfac _ _ h.choose_spec]
  rw [hg]
  exact (measurable_of_countable g).comp hFm

theorem boxMeasurable_holds : BoxMeasurable := fun _ => boxMeasurableStatement_holds

/-- The part `Lemma52Measurable` of the cut of R. -/
theorem lemma52Measurable_holds : IntegerRigidity.CutR.Lemma52Measurable :=
  assembly_holds boxSolutions_holds boxLimit_holds boxMeasurable_holds

end IntegerRigidity.CutRc3
