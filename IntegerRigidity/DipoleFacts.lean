/-
R1: a dipole potential exists, two of them differ by a constant, and its energy is at most
twice its effective resistance.
-/
import IntegerRigidity.BoxProof

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntegerRigidity.CutR

open LatticeProb.Percolation

theorem dipoleFacts_holds : DipoleFacts := by
  classical
  intro d ω hsub h
  have hinf := uniqueInfiniteComponent_infinite h
  have hsubC := hsub h
  generalize uniqueInfiniteComponent h = C at hinf hsubC ⊢
  intro a b
  set ρ : C → ℝ := fun x => (if x = b then 1 else 0) - (if x = a then 1 else 0) with hρ
  set T : Finset C := {a, b} with hT
  have hsupp : ∀ x, x ∉ T → ρ x = 0 := by
    intro x hx
    rw [hT, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp only [hρ, if_neg hx.1, if_neg hx.2, sub_self]
  have haT : a ∈ T := by simp [hT]
  have hbT : b ∈ T := by simp [hT]
  have hsum : ∑ x ∈ T, ρ x = 0 := by
    simp only [hρ, Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos haT, if_pos hbT, sub_self]
  obtain ⟨u, hu, hbd, hen⟩ := IntegerRigidity.CutBox.potential_holds d ω C hinf ρ T hsupp hsum
  have hdip : IsDipole C a b u := by
    refine ⟨fun x => ?_, hbd⟩
    rw [hu x]
    simp only [hρ, neg_sub]
  have huniq : ∀ w w', IsDipole C a b w → IsDipole C a b w' →
      ∃ c : ℝ, ∀ x, w x - w' x = c := by
    rintro w w' ⟨hw, M, hM⟩ ⟨hw', M', hM'⟩
    refine hsubC (fun x => w x - w' x) (fun x => ?_) fun ε hε => ?_
    · have e : componentLaplacian C (fun z => w z - w' z) x
          = componentLaplacian C w x - componentLaplacian C w' x := by
        unfold componentLaplacian
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [e, hw x, hw' x, sub_self]
    · have hK : 0 ≤ (|M| + |M'|) / ε := by positivity
      refine ⟨(|M| + |M'|) / ε + 1, by linarith, fun R hR x _ => ?_⟩
      have h0 : componentSlope C 0 x = 0 := by
        simp [componentSlope]
      rw [h0, sub_zero]
      have h1 : |w x - w' x| ≤ |M| + |M'| :=
        (abs_sub _ _).trans (add_le_add ((hM x).trans (le_abs_self _))
          ((hM' x).trans (le_abs_self _)))
      have h2 : |M| + |M'| ≤ ε * R := by
        have h3 : (|M| + |M'|) / ε ≤ R := by linarith
        rw [div_le_iff₀ hε] at h3
        linarith
      exact h1.trans h2
  refine ⟨⟨u, hdip⟩, fun w hw => ⟨fun w' hw' => huniq w w' hw hw', fun S => ?_⟩⟩
  obtain ⟨c, hc⟩ := huniq w u hw hdip
  have hw_eq : ∀ x, w x = u x + c := fun x => by linarith [hc x]
  have hval : ∑ x ∈ T, ρ x * u x = u b - u a := by
    have e : ∀ x ∈ T, ρ x * u x = (if x = b then u x else 0) - (if x = a then u x else 0) := by
      intro x _
      simp only [hρ]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_ite_eq' T b,
      Finset.sum_ite_eq' T a, if_pos haT, if_pos hbT]
  have h := hen S
  rw [hval] at h
  simp only [hw_eq, add_sub_add_right_eq_sub]
  exact h

end IntegerRigidity.CutR
