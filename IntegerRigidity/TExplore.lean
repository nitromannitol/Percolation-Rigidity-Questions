import IntegerRigidity.CutT

/-!
The counting lemma of the transfer piece, for finitely many independent bits. A step is active if a
vector allowed by the earlier open bits is nonzero on the functional of that step. Each active step
with an open bit lowers the dimension, and an exponential product of expectation one gives the tail.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace IntegerRigidity.CutT

private lemma sum_prod_eq_one (θ c₁ c₀ : ℝ) (hc : θ * c₁ + (1 - θ) * c₀ = 1) :
    ∀ (N : ℕ) (P : (Fin N → Bool) → Fin N → Prop) [∀ b t, Decidable (P b t)],
      (∀ (t : Fin N) (b b' : Fin N → Bool), (∀ s, s < t → b s = b' s) → (P b t ↔ P b' t)) →
      ∑ b : Fin N → Bool, ∏ t, (if b t then θ else 1 - θ) *
        (if P b t then (if b t then c₁ else c₀) else 1) = 1 := by
  intro N
  induction N with
  | zero => intro P _ _; simp
  | succ N ih =>
    intro P _ hP
    have hlast : ∀ (x : Bool) (b : Fin N → Bool) (t : Fin N),
        (P (Fin.snoc b x) t.castSucc ↔ P (Fin.snoc b false) t.castSucc) := by
      intro x b t
      refine hP _ _ _ fun s hs => ?_
      have hsN : s ≠ Fin.last N := by
        intro h
        rw [h] at hs
        exact absurd hs (not_lt.2 (Fin.le_last _))
      obtain ⟨s', rfl⟩ := Fin.exists_castSucc_eq.2 hsN
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    have hlast' : ∀ (x : Bool) (b : Fin N → Bool),
        (P (Fin.snoc b x) (Fin.last N) ↔ P (Fin.snoc b false) (Fin.last N)) := by
      intro x b
      refine hP _ _ _ fun s hs => ?_
      obtain ⟨s', rfl⟩ := Fin.exists_castSucc_eq.2 (ne_of_lt hs)
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    have key := ih (fun b t => P (Fin.snoc b false) t.castSucc) (by
      intro t b b' h
      refine hP _ _ _ fun s hs => ?_
      have hsN : s ≠ Fin.last N :=
        ne_of_lt (lt_of_lt_of_le hs (Fin.le_last _))
      obtain ⟨s', rfl⟩ := Fin.exists_castSucc_eq.2 hsN
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact h s' (Fin.castSucc_lt_castSucc_iff.1 hs))
    rw [← (Fin.snocEquiv fun _ : Fin (N + 1) => Bool).sum_comp, Fintype.sum_prod_type_right]
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) key
    have hsnoc : ∀ x : Bool,
        (Fin.snocEquiv fun _ : Fin (N + 1) => Bool) (x, b) = Fin.snoc b x := fun _ => rfl
    simp only [hsnoc]
    have hfac : ∀ x : Bool,
        (∏ t : Fin (N + 1), (if (Fin.snoc b x : Fin (N + 1) → Bool) t then θ else 1 - θ) *
          (if P (Fin.snoc b x) t then
            (if (Fin.snoc b x : Fin (N + 1) → Bool) t then c₁ else c₀) else 1))
        = (∏ t : Fin N, (if b t then θ else 1 - θ) *
            (if P (Fin.snoc b false) t.castSucc then (if b t then c₁ else c₀) else 1)) *
          ((if x then θ else 1 - θ) *
            (if P (Fin.snoc b false) (Fin.last N) then (if x then c₁ else c₀) else 1)) := by
      intro x
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hlast x b, hlast' x b]
    rw [Fintype.sum_bool, hfac true, hfac false, ← mul_add]
    refine mul_right_eq_self₀.2 (Or.inl ?_)
    by_cases h : P (Fin.snoc b false) (Fin.last N)
    · simp only [if_pos h, if_true, Bool.false_eq_true, if_false]
      exact hc
    · simp only [if_neg h, if_true, Bool.false_eq_true, if_false]
      ring

private lemma card_active_open {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {N : ℕ} (ℓ : Fin N → V →ₗ[F] F) (b : Fin N → Bool)
    [DecidablePred fun t => t ∈ active ℓ b] :
    (Finset.univ.filter fun t => t ∈ active ℓ b ∧ b t = true).card ≤ Module.finrank F V := by
  classical
  set W : ℕ → Submodule F V := fun k =>
    ⨅ s : Fin N, ⨅ _ : (s : ℕ) < k ∧ b s = true, LinearMap.ker (ℓ s) with hW
  have hmem : ∀ (k : ℕ) (v : V), v ∈ W k ↔ ∀ s : Fin N, (s : ℕ) < k → b s = true → ℓ s v = 0 := by
    intro k v
    simp only [hW, Submodule.mem_iInf, LinearMap.mem_ker, and_imp]
  have key : ∀ k : ℕ, k ≤ N →
      Module.finrank F (W k) +
        (Finset.univ.filter fun t : Fin N => (t : ℕ) < k ∧ t ∈ active ℓ b ∧ b t = true).card
        ≤ Module.finrank F V := by
    intro k
    induction k with
    | zero =>
      intro _
      have : (Finset.univ.filter fun t : Fin N => (t : ℕ) < 0 ∧ t ∈ active ℓ b ∧ b t = true)
          = ∅ := Finset.filter_eq_empty_iff.2 fun t _ h => Nat.not_lt_zero _ h.1
      rw [this, Finset.card_empty, add_zero]
      exact Submodule.finrank_le _
    | succ k ih =>
      intro hk
      have hk' : k < N := hk
      have hmono : W (k + 1) ≤ W k := by
        intro v hv
        rw [hmem] at hv ⊢
        exact fun s hs => hv s (Nat.lt_succ_of_lt hs)
      have ih' := ih hk'.le
      by_cases h : (⟨k, hk'⟩ : Fin N) ∈ active ℓ b ∧ b ⟨k, hk'⟩ = true
      · have hset : (Finset.univ.filter fun t : Fin N =>
              (t : ℕ) < k + 1 ∧ t ∈ active ℓ b ∧ b t = true)
            = insert ⟨k, hk'⟩ (Finset.univ.filter fun t : Fin N =>
              (t : ℕ) < k ∧ t ∈ active ℓ b ∧ b t = true) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨ht, h'⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | ht
            · exact Or.inr ⟨ht, h'⟩
            · exact Or.inl (Fin.ext ht)
          · rintro (rfl | ⟨ht, h'⟩)
            · exact ⟨Nat.lt_succ_self k, h⟩
            · exact ⟨Nat.lt_succ_of_lt ht, h'⟩
        have hlt : W (k + 1) < W k := by
          refine lt_of_le_of_ne hmono fun heq => ?_
          obtain ⟨v, hv, hne⟩ := h.1
          have hvk : v ∈ W k := (hmem k v).2 fun s hs hb => hv s hs hb
          rw [← heq] at hvk
          exact hne ((hmem _ v).1 hvk _ (Nat.lt_succ_self k) h.2)
        have hr := Submodule.finrank_lt_finrank_of_lt hlt
        rw [hset, Finset.card_insert_of_notMem]
        · omega
        · simp
      · have hset : (Finset.univ.filter fun t : Fin N =>
              (t : ℕ) < k + 1 ∧ t ∈ active ℓ b ∧ b t = true)
            = Finset.univ.filter fun t : Fin N =>
              (t : ℕ) < k ∧ t ∈ active ℓ b ∧ b t = true := by
          refine Finset.filter_congr fun t _ => ⟨fun ⟨ht, h'⟩ => ?_,
            fun ⟨ht, h'⟩ => ⟨Nat.lt_succ_of_lt ht, h'⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | ht
          · exact ⟨ht, h'⟩
          · have : t = ⟨k, hk'⟩ := Fin.ext ht
            exact absurd (this ▸ h') h
        rw [hset]
        have := Submodule.finrank_mono hmono
        omega
  have h := key N le_rfl
  have hset : (Finset.univ.filter fun t : Fin N => (t : ℕ) < N ∧ t ∈ active ℓ b ∧ b t = true)
      = Finset.univ.filter fun t => t ∈ active ℓ b ∧ b t = true :=
    Finset.filter_congr fun t _ => and_iff_right t.2
  rw [hset] at h
  omega

theorem exploration_holds : ExplorationStatement := by
  intro F _ V _ _ _ N ℓ θ hθ hθ1 B hB
  classical
  set c : ℝ := 1 - θ / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have hsum := sum_prod_eq_one θ (2⁻¹ / c) (1 / c) (by
      rw [eq_comm, ← sub_eq_zero]
      have : c ≠ 0 := hc0.ne'
      field_simp
      rw [hc]
      ring) N (fun b t => t ∈ active ℓ b) (by
      intro t b b' h
      have : ∀ v : V, (∀ s, s < t → b s = true → ℓ s v = 0) ↔
          (∀ s, s < t → b' s = true → ℓ s v = 0) := by
        intro v
        constructor
        · intro hv s hs hb
          exact hv s hs (by rw [h s hs]; exact hb)
        · intro hv s hs hb
          exact hv s hs (by rw [← h s hs]; exact hb)
      exact exists_congr fun v => and_congr_left' (this v))
  have hw : ∀ x : Bool, (0 : ℝ) ≤ if x then θ else 1 - θ := by
    intro x
    split_ifs <;> linarith
  have hg : ∀ (b : Fin N → Bool) (t : Fin N), (0 : ℝ) ≤
      if t ∈ active ℓ b then (if b t then 2⁻¹ / c else 1 / c) else 1 := by
    intro b t
    have h1 : (0 : ℝ) ≤ 2⁻¹ / c := div_nonneg (by norm_num) hc0.le
    have h2 : (0 : ℝ) ≤ 1 / c := div_nonneg (by norm_num) hc0.le
    split_ifs <;> first | assumption | exact zero_le_one
  have hpt : ∀ b : Fin N → Bool,
      Set.indicator {b : Fin N → Bool | ⌈2 * (B : ℝ) / θ⌉₊ ≤ (active ℓ b).ncard}
        (fun b => ∏ t, if b t then θ else 1 - θ) b
      ≤ Real.exp (-(B : ℝ) / 4) * ∏ t, (if b t then θ else 1 - θ) *
          (if t ∈ active ℓ b then (if b t then 2⁻¹ / c else 1 / c) else 1) := by
    intro b
    by_cases hb : ⌈2 * (B : ℝ) / θ⌉₊ ≤ (active ℓ b).ncard
    swap
    · rw [Set.indicator_of_notMem (show b ∉ {b : Fin N → Bool |
        ⌈2 * (B : ℝ) / θ⌉₊ ≤ (active ℓ b).ncard} from hb)]
      exact mul_nonneg (Real.exp_pos _).le
        (Finset.prod_nonneg fun t _ => mul_nonneg (hw _) (hg b t))
    rw [Set.indicator_of_mem (show b ∈ {b : Fin N → Bool |
      ⌈2 * (B : ℝ) / θ⌉₊ ≤ (active ℓ b).ncard} from hb), Finset.prod_mul_distrib]
    set Act := Finset.univ.filter fun t => t ∈ active ℓ b with hAct
    set S := Finset.univ.filter fun t => t ∈ active ℓ b ∧ b t = true with hS
    have hprod : ∏ t, (if t ∈ active ℓ b then (if b t then 2⁻¹ / c else 1 / c) else (1 : ℝ))
        = (c⁻¹) ^ Act.card * (2⁻¹) ^ S.card := by
      have h : ∀ t, (if t ∈ active ℓ b then (if b t then 2⁻¹ / c else 1 / c) else (1 : ℝ))
          = (if t ∈ active ℓ b then c⁻¹ else 1) *
            (if t ∈ active ℓ b ∧ b t = true then 2⁻¹ else 1) := by
        intro t
        by_cases ht : t ∈ active ℓ b
        · rcases Bool.eq_false_or_eq_true (b t) with h | h <;>
            simp [ht, h, div_eq_mul_inv, mul_comm]
        · simp [ht]
      simp only [h, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const,
        one_pow, mul_one, hAct, hS]
    have hAcard : (active ℓ b).ncard = Act.card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext t
      simp [hAct]
    have hScard : S.card ≤ B := (card_active_open ℓ b).trans hB
    have hn : 2 * (B : ℝ) / θ ≤ (Act.card : ℝ) := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast hAcard ▸ hb
    have h1 : Real.exp (B : ℝ) ≤ (c⁻¹) ^ Act.card := by
      have hcexp : Real.exp (θ / 2) ≤ c⁻¹ := by
        rw [le_inv_comm₀ (Real.exp_pos _) hc0, ← Real.exp_neg]
        exact Real.one_sub_le_exp_neg _
      have h2 : (B : ℝ) ≤ (Act.card : ℝ) * (θ / 2) := by
        rw [div_le_iff₀ hθ] at hn
        linarith
      refine (Real.exp_le_exp.2 h2).trans ?_
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hcexp _
    have h3 : (2⁻¹ : ℝ) ^ B ≤ (2⁻¹) ^ S.card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hScard
    have h4 : Real.exp ((B : ℝ) / 4) ≤ Real.exp (B : ℝ) * (2⁻¹) ^ B := by
      have e : (2⁻¹ : ℝ) ^ B = Real.exp ((B : ℝ) * -Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log two_pos]
      rw [e, ← Real.exp_add, Real.exp_le_exp]
      have hlog : Real.log 2 ≤ 3 / 4 :=
        (Real.log_two_lt_d9.trans (by norm_num)).le
      nlinarith [Nat.cast_nonneg (α := ℝ) B]
    have h5 : Real.exp ((B : ℝ) / 4) ≤ (c⁻¹) ^ Act.card * (2⁻¹) ^ S.card :=
      h4.trans (mul_le_mul h1 h3 (by positivity) (pow_nonneg (inv_nonneg.2 hc0.le) _))
    have h6 : 1 ≤ Real.exp (-(B : ℝ) / 4) * ((c⁻¹) ^ Act.card * (2⁻¹) ^ S.card) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le)
      rw [← Real.exp_add, show -(B : ℝ) / 4 + (B : ℝ) / 4 = 0 by ring, Real.exp_zero]
    rw [hprod]
    have hP : 0 ≤ ∏ t, (if b t then θ else 1 - θ) := Finset.prod_nonneg fun t _ => hw _
    calc (∏ t, if b t then θ else 1 - θ)
        = (∏ t, if b t then θ else 1 - θ) * 1 := (mul_one _).symm
      _ ≤ (∏ t, if b t then θ else 1 - θ) *
          (Real.exp (-(B : ℝ) / 4) * ((c⁻¹) ^ Act.card * (2⁻¹) ^ S.card)) :=
        mul_le_mul_of_nonneg_left h6 hP
      _ = _ := by ring
  refine (Finset.sum_le_sum fun b _ => hpt b).trans ?_
  rw [← Finset.mul_sum, hsum, mul_one]

end IntegerRigidity.CutT
