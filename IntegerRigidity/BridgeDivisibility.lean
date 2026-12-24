/-
B1.4: the three relations of the bridge force the divisibility by `n`.
-/
import IntegerRigidity.BridgeCut

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntegerRigidity.BridgeCut

theorem divisibilityPart_holds : DivisibilityPart := by
  intro a a'' c'' m c s₁ s₂ m₁ m₂ hs hcop hn hdvd h1 h2 h3
  obtain ⟨I, hI⟩ := hdvd
  set R : ℕ := s₁ + 480 + s₂ with hR
  have hR0 : (R : ℤ) ≠ 0 := by
    exact_mod_cast (show R ≠ 0 by omega)
  have hs0 : (s₁ : ℤ) ≠ 0 := by exact_mod_cast hs.ne'
  have h2' : (R : ℤ) * (c'' - a'') = 480 * (c - a) := by exact_mod_cast h2
  have h3' : (R : ℤ) * (a'' - a) = (s₁ : ℤ) * (c - a) := by exact_mod_cast h3
  have hca : c - a = (R : ℤ) * I := by
    rw [hI] at h3'
    exact mul_left_cancel₀ hs0 (by rw [← h3']; ring)
  have hcc : c'' - a'' = 480 * I := by
    rw [hca] at h2'
    exact mul_left_cancel₀ hR0 (by rw [h2']; ring)
  have hn' : ((m₁ : ℝ) + m₂) ≠ 0 := by
    exact_mod_cast hn.ne'
  have h1' : (m - a'') * ((m₁ + m₂ : ℕ) : ℤ) = (m₁ : ℤ) * (c'' - a'') := by
    have h : ((m : ℝ) - a'') * ((m₁ : ℝ) + m₂) = (m₁ : ℝ) * ((c'' : ℝ) - a'') := by
      rw [h1]
      field_simp
    exact_mod_cast h
  refine ⟨I, hca, ?_⟩
  have hco : IsCoprime ((m₁ + m₂ : ℕ) : ℤ) (m₁ : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.coprime_self_add_left.mpr hcop.symm)
  refine hco.dvd_of_dvd_mul_left ⟨m - a'', ?_⟩
  rw [← hcc, ← h1', mul_comm]

end IntegerRigidity.BridgeCut
