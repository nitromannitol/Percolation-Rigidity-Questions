import IntegerRigidity.Pieces
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntegerRigidity
open LatticeProb.Percolation

/-!
# A dimension bound for spaces with many localized vectors

If a subspace `W` of `ℝ^I` contains, for every `i` in a set `S`, a vector equal to `1` at `i`
whose truncated squared entries `min 1 (v j ^ 2)` sum to at most `t`, then `|S| ≤ 15 k t`,
where `k` is the dimension of `W`. The proof colours `S` greedily so that few pairs of the same
colour interact, keeps the elements with small interaction inside their colour class, and bounds
the size of one class by a trace argument for the orthogonal projection onto the restriction of
`W` to that class.
-/

namespace DimensionBound

/-- If every `i ∈ J` has a vector `u` in a subspace `U` of Euclidean space with `u i = 1` and
`‖u‖ ^ 2 ≤ c`, then `|J| ≤ c · dim U`. Writing `u` in an orthonormal basis `b` of `U` and using
the Cauchy–Schwarz and Bessel inequalities gives `1 ≤ c ∑ₗ (b l i) ^ 2`; summing over `i` gives
`c` times the sum of the squared norms of the basis vectors, which is `c · dim U`. -/
theorem card_le_of_euclidean {I : Type*} [Fintype I] (U : Submodule ℝ (EuclideanSpace ℝ I))
    (J : Finset I) (c : ℝ) (hc : 0 ≤ c) (h : ∀ i ∈ J, ∃ u ∈ U, u i = 1 ∧ ‖u‖ ^ 2 ≤ c) :
    (J.card : ℝ) ≤ c * Module.finrank ℝ U := by
  classical
  let b := stdOrthonormalBasis ℝ U
  let e : Fin (Module.finrank ℝ U) → EuclideanSpace ℝ I := fun l => (b l : EuclideanSpace ℝ I)
  have key : ∀ i ∈ J, 1 ≤ c * ∑ l, (e l i) ^ 2 := by
    intro i hi
    obtain ⟨u, hu, hui, hun⟩ := h i hi
    obtain ⟨x, rfl⟩ : ∃ x : U, (x : EuclideanSpace ℝ I) = u := ⟨⟨u, hu⟩, rfl⟩
    have hx : (x : EuclideanSpace ℝ I) i = ∑ l, inner ℝ (b l) x * e l i := by
      have h2 := congrArg (fun y : U => (y : EuclideanSpace ℝ I) i) (b.sum_repr' x)
      simpa [e] using h2.symm
    have hB : ∑ l, (inner ℝ (b l) x) ^ 2 ≤ ‖x‖ ^ 2 := by
      have := b.orthonormal.sum_inner_products_le x (s := Finset.univ)
      simpa [Real.norm_eq_abs, sq_abs] using this
    have hxn : ‖x‖ = ‖(x : EuclideanSpace ℝ I)‖ := rfl
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => inner ℝ (b l) x)
      (fun l => e l i)
    rw [← hx, hui] at hCS
    have hs : 0 ≤ ∑ l, (e l i) ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
    rw [hxn] at hB
    nlinarith
  have hnorm : ∀ l, ∑ i, (e l i) ^ 2 = 1 := by
    intro l
    rw [← EuclideanSpace.real_norm_sq_eq]
    have : ‖e l‖ = 1 := b.orthonormal.1 l
    rw [this]; norm_num
  calc (J.card : ℝ) = ∑ i ∈ J, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ J, c * ∑ l, (e l i) ^ 2 := Finset.sum_le_sum key
    _ ≤ ∑ i, c * ∑ l, (e l i) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro i _ _
        exact mul_nonneg hc (Finset.sum_nonneg fun l _ => sq_nonneg _)
    _ = c * ∑ l, ∑ i, (e l i) ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ = c * Module.finrank ℝ U := by simp [hnorm]

/-- The same bound for a subspace `W` of `ℝ^I`, when the vectors are only controlled on `J`:
if every `i ∈ J` has `v ∈ W` with `v i = 1` and `∑_{j ∈ J} v j ^ 2 ≤ c`, then
`|J| ≤ c · dim W`. One applies the Euclidean bound to the image of `W` under restriction to `J`,
whose dimension is at most that of `W`. -/
theorem card_le_of_restrict {I : Type*} [Fintype I] (W : Submodule ℝ (I → ℝ)) (J : Finset I)
    (c : ℝ) (hc : 0 ≤ c) (h : ∀ i ∈ J, ∃ v ∈ W, v i = 1 ∧ ∑ j ∈ J, (v j) ^ 2 ≤ c) :
    (J.card : ℝ) ≤ c * Module.finrank ℝ W := by
  classical
  let L : (I → ℝ) →ₗ[ℝ] EuclideanSpace ℝ I :=
    { toFun := fun w => WithLp.toLp 2 (fun j => if j ∈ J then w j else 0)
      map_add' := by
        intro x y; ext j
        simp only [PiLp.add_apply, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := by
        intro r x; ext j
        simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        split_ifs <;> simp }
  have h1 := card_le_of_euclidean (W.map L) J c hc ?_
  · calc (J.card : ℝ) ≤ c * Module.finrank ℝ (W.map L) := h1
      _ ≤ c * Module.finrank ℝ W := by
        gcongr
        exact Submodule.finrank_map_le L W
  · intro i hi
    obtain ⟨v, hv, hvi, hvs⟩ := h i hi
    refine ⟨L v, Submodule.mem_map_of_mem hv, ?_, ?_⟩
    · show (if i ∈ J then v i else 0) = 1
      rw [if_pos hi, hvi]
    · have hsq : ∀ j, (L v j) ^ 2 = if j ∈ J then (v j) ^ 2 else 0 := by
        intro j
        show (if j ∈ J then v j else 0) ^ 2 = _
        split_ifs <;> simp
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [hsq]
      rw [Fintype.sum_ite_mem]
      exact hvs

/-- Greedy colouring: for weights `a` vanishing on the diagonal and `M > 0` colours, there is a
colouring of `T` in which the total weight of the pairs of the same colour is at most the total
weight divided by `M`. The elements are added one at a time, each in the colour that adds the
least weight, which is at most the average over the colours. -/
theorem exists_colouring {I : Type*} [DecidableEq I] (a : I → I → ℝ) (ha : ∀ i, a i i = 0)
    (M : ℕ) (hM : 0 < M) (T : Finset I) :
    ∃ f : I → Fin M, ∑ i ∈ T, ∑ j ∈ T, (if f j = f i then a i j else 0) ≤
      (∑ i ∈ T, ∑ j ∈ T, a i j) / M := by
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, hM⟩, by simp⟩
  | insert x T hx ih =>
    obtain ⟨f, hf⟩ := ih
    have hM' : (M : ℝ) ≠ 0 := by positivity
    have hcol : ∃ c : Fin M, ∑ j ∈ T, (if f j = c then a x j + a j x else 0) ≤
        (∑ j ∈ T, (a x j + a j x)) / M := by
      have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
      have hle : ∑ c : Fin M, ∑ j ∈ T, (if f j = c then a x j + a j x else 0) ≤
          ∑ _c : Fin M, (∑ j ∈ T, (a x j + a j x)) / M := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact le_of_eq (by field_simp)
      obtain ⟨c, -, hc⟩ := Finset.exists_le_of_sum_le hne hle
      exact ⟨c, hc⟩
    obtain ⟨c, hc⟩ := hcol
    let g : I → Fin M := Function.update f x c
    have hg : ∀ j ∈ T, g j = f j := fun j hj =>
      Function.update_of_ne (β := fun _ => Fin M) (fun hjx : j = x => hx (hjx ▸ hj)) c f
    have hgx : g x = c := Function.update_self (β := fun _ => Fin M) x c f
    refine ⟨g, ?_⟩
    have e1 : ∑ i ∈ insert x T, ∑ j ∈ insert x T, (if g j = g i then a i j else 0)
        = ∑ j ∈ T, (if f j = c then a x j else 0) + ∑ i ∈ T, ((if c = f i then a i x else 0) +
          ∑ j ∈ T, (if f j = f i then a i j else 0)) := by
      rw [Finset.sum_insert hx, Finset.sum_insert hx, if_pos rfl, ha x, zero_add]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [hg j hj, hgx]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_insert hx, hgx, hg i hi]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hg j hj]
    have e2 : ∑ j ∈ T, (if f j = c then a x j + a j x else 0) =
        ∑ j ∈ T, (if f j = c then a x j else 0) + ∑ i ∈ T, (if c = f i then a i x else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : f j = c
      · simp [h]
      · simp [h, Ne.symm h]
    have e3 : ∑ i ∈ insert x T, ∑ j ∈ insert x T, a i j =
        ∑ i ∈ T, ∑ j ∈ T, a i j + ∑ j ∈ T, (a x j + a j x) := by
      simp only [Finset.sum_insert hx, ha x, zero_add, Finset.sum_add_distrib]
      ring
    rw [e1, e3, Finset.sum_add_distrib, add_div]
    linarith

end DimensionBound

open DimensionBound in
/-- The dimension bound: if a subspace `W` of `ℝ^I` contains, for every `i ∈ S`, a vector `v`
with `v i = 1` and `∑ⱼ min 1 (v j ^ 2) ≤ t`, where `t ≥ 1`, then `|S| ≤ 24 · dim W · t`.
The proof gives the constant `15`. -/
theorem dimensionBoundPiece_holds : DimensionBoundPiece := by
  intro I _ W t ht S hS
  classical
  choose! v hvW hv1 hvt using hS
  set k : ℝ := (Module.finrank ℝ W : ℝ) with hk
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  -- The interaction weights between distinct indices.
  let a : I → I → ℝ := fun i j => if i = j then 0 else min 1 ((v i j) ^ 2)
  have ha0 : ∀ i, a i i = 0 := fun i => if_pos rfl
  have ha_nn : ∀ i j, 0 ≤ a i j := by
    intro i j
    show 0 ≤ (if i = j then 0 else min 1 ((v i j) ^ 2))
    split_ifs
    · exact le_rfl
    · exact le_min zero_le_one (sq_nonneg _)
  -- Each row of the weights sums to at most `t - 1`.
  have hrow : ∀ i ∈ S, ∑ j ∈ S, a i j ≤ t - 1 := by
    intro i hi
    have h1 : ∀ j, a i j = min 1 ((v i j) ^ 2) - if i = j then 1 else 0 := by
      intro j
      by_cases hij : i = j
      · rw [← hij]; simp [a, hv1 i hi]
      · simp [a, hij]
    calc ∑ j ∈ S, a i j ≤ ∑ j, a i j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => ha_nn i j)
      _ = ∑ j, min 1 ((v i j) ^ 2) - 1 := by
          simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      _ ≤ t - 1 := by linarith [hvt i hi]
  -- The number of colours.
  set M : ℕ := ⌈4 * t⌉₊ with hMdef
  have hM : 0 < M := Nat.ceil_pos.2 (by linarith)
  have hM4 : 4 * t ≤ (M : ℝ) := Nat.le_ceil _
  have hM5 : (M : ℝ) < 4 * t + 1 := Nat.ceil_lt_add_one (by linarith)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨f, hf⟩ := exists_colouring a ha0 M hM S
  -- The weight of `i` inside its colour class.
  let r : I → ℝ := fun i => ∑ j ∈ S, if f j = f i then a i j else 0
  have hr0 : ∀ i, 0 ≤ r i := fun i => Finset.sum_nonneg fun j _ => by
    split_ifs
    · exact ha_nn i j
    · exact le_rfl
  have hsum_r : ∑ i ∈ S, r i ≤ S.card / 4 := by
    have hR : ∑ i ∈ S, ∑ j ∈ S, a i j ≤ S.card * (t - 1) := by
      calc _ ≤ ∑ i ∈ S, (t - 1) := Finset.sum_le_sum hrow
        _ = _ := by simp; ring
    have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    calc ∑ i ∈ S, r i ≤ (∑ i ∈ S, ∑ j ∈ S, a i j) / M := hf
      _ ≤ S.card * (t - 1) / M := by gcongr
      _ ≤ S.card / 4 := by
        rw [div_le_div_iff₀ hMpos (by norm_num)]
        nlinarith [mul_nonneg hS0 (by linarith : (0 : ℝ) ≤ M - 4 * (t - 1))]
  -- At least half of the elements are good.
  set G := S.filter (fun i => r i ≤ 1 / 2) with hGdef
  have hGcard : (S.card : ℝ) ≤ 2 * G.card := by
    set B := S.filter (fun i => ¬ r i ≤ 1 / 2) with hBdef
    have hBG : G.card + B.card = S.card := Finset.card_filter_add_card_filter_not _
    have hB : (B.card : ℝ) * (1 / 2) ≤ ∑ i ∈ B, r i := by
      have := Finset.card_nsmul_le_sum B r (1 / 2)
        (fun i hi => le_of_lt (not_le.1 (Finset.mem_filter.1 hi).2))
      rw [nsmul_eq_mul] at this
      exact this
    have hBS : ∑ i ∈ B, r i ≤ ∑ i ∈ S, r i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => hr0 i)
    have : (G.card : ℝ) + B.card = S.card := by exact_mod_cast hBG
    linarith
  -- Some colour class contains at least a fraction `1 / M` of the good elements.
  have hG : ∃ c : Fin M, (G.card : ℝ) ≤ M * ((G.filter fun i => f i = c).card : ℝ) := by
    have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    have hle : ∑ _c : Fin M, (G.card : ℝ) / M ≤
        ∑ c : Fin M, ((G.filter fun i => f i = c).card : ℝ) := by
      have hcard := Finset.card_eq_sum_card_fiberwise (f := f) (s := G)
        (t := Finset.univ) (by intro i _; simp)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hcard]
      push_cast
      exact le_of_eq (by field_simp)
    obtain ⟨c, -, hc⟩ := Finset.exists_le_of_sum_le hne hle
    refine ⟨c, ?_⟩
    rw [div_le_iff₀ hMpos] at hc
    linarith
  obtain ⟨c, hc⟩ := hG
  set J := G.filter fun i => f i = c with hJdef
  -- The good elements of one colour are few, by the Euclidean bound.
  have hJk : (J.card : ℝ) ≤ 3 / 2 * k := by
    refine card_le_of_restrict W J (3 / 2) (by norm_num) ?_
    intro i hi
    have hiG : i ∈ G := (Finset.mem_filter.1 hi).1
    have hfi : f i = c := (Finset.mem_filter.1 hi).2
    have hiS : i ∈ S := (Finset.mem_filter.1 hiG).1
    have hri : r i ≤ 1 / 2 := (Finset.mem_filter.1 hiG).2
    have hJS : J ⊆ S := fun j hj => (Finset.mem_filter.1 (Finset.mem_filter.1 hj).1).1
    have hsumJ : ∑ j ∈ J, a i j ≤ 1 / 2 := by
      calc ∑ j ∈ J, a i j = ∑ j ∈ J, (if f j = f i then a i j else 0) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [if_pos ((Finset.mem_filter.1 hj).2.trans hfi.symm)]
        _ ≤ r i := Finset.sum_le_sum_of_subset_of_nonneg hJS (fun j _ _ => by
            split_ifs
            · exact ha_nn i j
            · exact le_rfl)
        _ ≤ 1 / 2 := hri
    refine ⟨v i, hvW i hiS, hv1 i hiS, ?_⟩
    have hpt : ∀ j ∈ J, (v i j) ^ 2 ≤ (if i = j then 1 else 0) + a i j := by
      intro j hj
      by_cases hij : i = j
      · rw [← hij]; simp [hv1 i hiS, ha0]
      · have haj : a i j ≤ 1 / 2 :=
          le_trans (Finset.single_le_sum (f := fun j => a i j) (fun j _ => ha_nn i j) hj) hsumJ
        have haj' : a i j = min 1 ((v i j) ^ 2) := if_neg hij
        rw [haj'] at haj
        have hv : (v i j) ^ 2 ≤ 1 / 2 := by
          rcases min_le_iff.1 haj with h | h
          · norm_num at h
          · exact h
        rw [if_neg hij, haj', min_eq_right (by linarith), zero_add]
    calc ∑ j ∈ J, (v i j) ^ 2 ≤ ∑ j ∈ J, ((if i = j then 1 else 0) + a i j) :=
          Finset.sum_le_sum hpt
      _ = 1 + ∑ j ∈ J, a i j := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hi]
      _ ≤ 3 / 2 := by linarith
  -- Collecting the bounds: `|S| ≤ 3 M k ≤ 15 k t`.
  have hSJ : (S.card : ℝ) ≤ 2 * M * J.card := by linarith
  have h1 : (M : ℝ) * J.card ≤ M * (3 / 2 * k) := mul_le_mul_of_nonneg_left hJk hMpos.le
  have h2 : (M : ℝ) * k ≤ (4 * t + 1) * k := mul_le_mul_of_nonneg_right hM5.le hk0
  have h3 : (4 * t + 1) * k ≤ 5 * t * k := mul_le_mul_of_nonneg_right (by linarith) hk0
  have h4 : 0 ≤ t * k := mul_nonneg (by linarith) hk0
  nlinarith

end IntegerRigidity
