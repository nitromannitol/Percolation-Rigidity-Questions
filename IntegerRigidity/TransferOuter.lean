import IntegerRigidity.CutD
import Rigidity.Proofs.Corrector.GeneralFlipResampling

/-!
A property which holds almost surely still holds almost surely after all interior bonds of a cube
have been closed. For Problem 1.4.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped BigOperators

namespace IntegerRigidity.CutD

open LatticeProb.Percolation Rigidity.Corrector.GeneralDim

variable {d : ℕ}

/-- The cube of radius `K` about the origin is finite. -/
private lemma finite_cube (K : ℕ) : (cube (0 : Vertex d) K).Finite := by
  classical
  refine Set.Finite.subset
    (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(K : ℤ)) (K : ℤ)).finite_toSet
    fun y hy => ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  have h := hy i
  rw [Pi.zero_apply, sub_zero, abs_le] at h
  exact Finset.mem_Icc.2 h

/-- There are finitely many interior bonds. -/
private lemma finite_interior (K : ℕ) : {b : Bond d | IsInteriorBond K b}.Finite := by
  refine Set.Finite.of_finite_image ?_ Subtype.val_injective.injOn
  refine Set.Finite.subset
    (((finite_cube (d := d) K).prod (finite_cube (d := d) K)).image fun q => s(q.1, q.2)) ?_
  rintro _ ⟨b, ⟨x, y, h, rfl, hx, hy, -⟩, rfl⟩
  exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩

/-- Closing finitely many bonds keeps almost sure properties. -/
private lemma ae_close {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (S : Finset (Bond d)) :
    ∀ P : Configuration d → Prop, (∀ᵐ ω ∂latticeBondLaw d p, P ω) →
      ∀ᵐ ω ∂latticeBondLaw d p, P (fun b => if b ∈ S then false else ω b) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro P h
    simpa using h
  | insert e S _ ih =>
    intro P h
    have h1 : ∀ᵐ ω ∂latticeBondLaw d p, P (setBond e false ω) := by
      filter_upwards [ae_setBond hp0 hp1 h] with ω hω
      exact hω e false
    filter_upwards [ih (fun η => P (setBond e false η)) h1] with ω hω
    have h2 : (fun b => if b ∈ insert e S then false else ω b)
        = setBond e false (fun b => if b ∈ S then false else ω b) := by
      funext b
      unfold setBond
      by_cases hb : b = e
      · subst hb
        rw [Function.update_self, if_pos (Finset.mem_insert_self _ _)]
      · rw [Function.update_of_ne hb]
        simp only [Finset.mem_insert, hb, false_or]
    rw [h2]
    exact hω

theorem transferOuter_holds : TransferOuter := by
  intro d p hp0 hp1 P hP K
  classical
  filter_upwards [ae_close hp0 hp1 (finite_interior (d := d) K).toFinset P hP] with ω hω
  have h : outer K ω
      = fun b => if b ∈ (finite_interior (d := d) K).toFinset then false else ω b := by
    funext b
    unfold outer
    by_cases hb : IsInteriorBond K b
    · rw [if_pos hb, if_pos ((finite_interior (d := d) K).mem_toFinset.2 hb)]
    · rw [if_neg hb, if_neg (fun h => hb ((finite_interior (d := d) K).mem_toFinset.1 h))]
  rw [h]
  exact hω

end IntegerRigidity.CutD
