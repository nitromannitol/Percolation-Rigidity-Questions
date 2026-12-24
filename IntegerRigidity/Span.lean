import IntegerRigidity.Pieces
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntegerRigidity
open LatticeProb.Percolation

namespace Span

/-- A real vector that is orthogonal (for the standard dot product) to every vector which is
orthogonal to a subspace `W` lies in `W`. -/
theorem mem_of_forall_dot {ι : Type} [Fintype ι] (W : Submodule ℝ (ι → ℝ)) (x : ι → ℝ)
    (h : ∀ w : ι → ℝ, (∀ y ∈ W, ∑ i, y i * w i = 0) → ∑ i, x i * w i = 0) : x ∈ W := by
  classical
  by_contra hx
  obtain ⟨f, hfx, hfW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  -- every linear functional is the dot product with the vector of its values on the unit vectors
  have key : ∀ y : ι → ℝ, f y = ∑ i, y i * f (fun j => if i = j then 1 else 0) := by
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ f y]
    simp only [smul_eq_mul]
  apply hfx
  rw [key x]
  apply h
  intro y hy
  rw [← key y]
  have hmem : f y ∈ W.map f := Submodule.mem_map_of_mem hy
  rw [hfW] at hmem
  exact (Submodule.mem_bot ℝ).1 hmem

/-- If the rows `c k` of a real matrix are linearly independent, then one can choose as many
distinct columns as there are rows such that these columns are linearly independent. -/
theorem exists_independent_columns {κ V : Type} [Fintype κ] [Fintype V] (c : κ → V → ℝ)
    (hc : LinearIndependent ℝ c) :
    ∃ g : κ → V, Function.Injective g ∧ LinearIndependent ℝ (fun l k => c k (g l)) := by
  classical
  let col : V → κ → ℝ := fun i k => c k i
  -- the columns span the whole space, since a vector orthogonal to all columns gives a
  -- vanishing linear combination of the rows
  have hcols : Submodule.span ℝ (Set.range col) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    apply mem_of_forall_dot
    intro w hw
    have hw0 : ∑ k, w k • c k = 0 := by
      funext i
      have h1 := hw (col i) (Submodule.subset_span ⟨i, rfl⟩)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact Eq.trans (Finset.sum_congr rfl fun k _ => mul_comm _ _) h1
    have h0 := Fintype.linearIndependent_iff.1 hc w hw0
    simp [h0]
  obtain ⟨κ', a', ha', hspan', hli'⟩ := exists_linearIndependent' ℝ col
  haveI : Finite κ' := Finite.of_injective a' ha'
  letI : Fintype κ' := Fintype.ofFinite κ'
  have hcard : Fintype.card κ' = Fintype.card κ := by
    have h1 := Module.finrank_eq_card_basis
      (Module.Basis.mk hli' (le_of_eq (by rw [hspan', hcols])))
    rw [Module.finrank_fintype_fun_eq_card] at h1
    exact h1.symm
  let e : κ ≃ κ' := Fintype.equivOfCardEq hcard.symm
  exact ⟨a' ∘ e, ha'.comp e.injective, hli'.comp e e.injective⟩

/-- Hadamard's inequality for square matrices indexed by `Fin n`: the absolute value of the
determinant is at most the product of the Euclidean norms of the rows. -/
theorem abs_det_le_fin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ ∏ i, Real.sqrt (∑ j, A i j ^ 2) := by
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨finrank_euclideanSpace_fin⟩
  let ob := EuclideanSpace.basisFun (Fin n) ℝ
  let w : Fin n → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 (A i)
  have h1 : ob.toBasis.det w = A.det := by
    rw [Module.Basis.det_apply, ← Matrix.det_transpose A]
    congr 1
  have h2 := (ob.toBasis.orientation).abs_volumeForm_apply_le w
  rw [(ob.toBasis.orientation).volumeForm_robust' ob w, h1] at h2
  refine h2.trans (le_of_eq (Finset.prod_congr rfl fun i _ => ?_))
  rw [EuclideanSpace.norm_eq]
  simp [w]

/-- Hadamard's inequality for square matrices over an arbitrary finite index type. -/
theorem abs_det_le {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    |A.det| ≤ ∏ i, Real.sqrt (∑ j, A i j ^ 2) := by
  let e := Fintype.equivFin ι
  have h := abs_det_le_fin (Matrix.reindex e e A)
  rw [Matrix.det_reindex_self] at h
  refine h.trans (le_of_eq (Fintype.prod_equiv e.symm _ _ fun i => ?_))
  congr 1
  exact Fintype.sum_equiv e.symm _ _ fun j => by simp [Matrix.reindex_apply]

/-- A sum of nonnegative terms over the image of an injective map is at most the full sum. -/
theorem sum_comp_le {κ V : Type} [Fintype κ] [Fintype V] (f : V → ℤ) (hf : ∀ i, 0 ≤ f i)
    (g : κ → V) (hg : Function.Injective g) : ∑ l, f (g l) ≤ ∑ i, f i := by
  classical
  rw [← Finset.sum_image (s := Finset.univ) (g := g) (f := f) (fun x _ y _ h => hg h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hf i

end Span

/-- **Cramer's rule and Hadamard's inequality.** Let `S` be a set of integer vectors of Euclidean
norm at most `B ≥ 1`, and let `b` be an integer vector orthogonal to every real vector that is
orthogonal to all of `S`. Then some multiple `D • b` with `1 ≤ D ≤ B ^ |V|` is an integer
combination of the vectors of `S`. -/
theorem spanPiece_holds : SpanPiece := by
  classical
  intro V _ S B hB hS b hb
  let v : S → (V → ℝ) := fun s i => ((s : V → ℤ) i : ℝ)
  -- Step 1: `b` lies in the real span of `S`.
  have hbW : (fun i => (b i : ℝ)) ∈ Submodule.span ℝ (Set.range v) := by
    apply Span.mem_of_forall_dot
    intro w hw
    exact hb w fun s hs => hw _ (Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩)
  -- Step 2: a linearly independent family `a` in `S` with the same span, and the coefficients
  -- `t` of `b` in this family.
  obtain ⟨κ, a, -, hspan, hli⟩ := exists_linearIndependent' ℝ v
  haveI : Finite κ := hli.finite_of_isNoetherian
  letI : Fintype κ := Fintype.ofFinite κ
  rw [← hspan] at hbW
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hbW
  have ht' : ∀ i, ∑ k, t k * ((a k : V → ℤ) i : ℝ) = b i := by
    intro i
    have := congr_fun ht i
    simpa [Finset.sum_apply, v] using this
  -- a square submatrix with linearly independent columns
  obtain ⟨g, hg, hgli⟩ := Span.exists_independent_columns
    (fun k i => ((a k : V → ℤ) i : ℝ)) hli
  obtain ⟨A, hA⟩ : ∃ A : Matrix κ κ ℤ, ∀ k l, A k l = (a k : V → ℤ) (g l) :=
    ⟨Matrix.of fun k l => (a k : V → ℤ) (g l), fun _ _ => rfl⟩
  have hAr : IsUnit (A.map (Int.cast : ℤ → ℝ)) := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit]
    have hcol : (A.map (Int.cast : ℤ → ℝ)).col = fun l k => (((a k : V → ℤ) (g l) : ℤ) : ℝ) := by
      funext l k
      simp [hA]
    rw [hcol]
    exact hgli
  have hdetR : ((A.det : ℤ) : ℝ) = (A.map (Int.cast : ℤ → ℝ)).det := Int.cast_det A
  have hdet : A.det ≠ 0 := by
    intro h0
    have h1 := (Matrix.isUnit_iff_isUnit_det _).1 hAr
    rw [← hdetR, h0, Int.cast_zero] at h1
    exact not_isUnit_zero h1
  -- Step 3: Cramer's rule gives integer coefficients `s` for `det A • b` on the chosen columns.
  obtain ⟨s, hsA⟩ : ∃ s : κ → ℤ, ∀ l, ∑ k, A k l * s k = A.det * b (g l) := by
    refine ⟨Matrix.cramer A.transpose (fun l => b (g l)), fun l => ?_⟩
    have := congr_fun (Matrix.mulVec_cramer A.transpose (fun l => b (g l))) l
    rw [Matrix.det_transpose] at this
    simpa [Matrix.mulVec, dotProduct] using this
  -- these coefficients are `det A` times the real coefficients `t`
  have hs : ∀ k, (s k : ℝ) = (A.det : ℝ) * t k := by
    have hrow : LinearIndependent ℝ (A.map (Int.cast : ℤ → ℝ)).row :=
      Matrix.linearIndependent_rows_iff_isUnit.2 hAr
    have hsum : ∑ k, (fun k => (s k : ℝ) - (A.det : ℝ) * t k) k •
        (A.map (Int.cast : ℤ → ℝ)).row k = 0 := by
      funext l
      have h1 : ∑ k, (s k : ℝ) * (A k l : ℝ) = (A.det : ℝ) * (b (g l) : ℝ) := by
        have := congrArg (Int.cast : ℤ → ℝ) (hsA l)
        simp only [Int.cast_sum, Int.cast_mul] at this
        rw [← this]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      have h2 : ∑ k, (A.det : ℝ) * t k * (A k l : ℝ) = (A.det : ℝ) * (b (g l) : ℝ) := by
        rw [← ht' (g l), Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [hA]; ring
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply,
        Matrix.map_apply, sub_mul, Finset.sum_sub_distrib]
      rw [h1, h2, sub_self]
    have hx := Fintype.linearIndependent_iff.1 hrow _ hsum
    intro k
    have := hx k
    linarith
  -- the integer identity `det A • b = ∑ s k • a k` on all of `V`
  have hcomb : A.det • b = ∑ k, s k • (a k : V → ℤ) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have : ((A.det * b i : ℤ) : ℝ) = ((∑ k, s k * (a k : V → ℤ) i : ℤ) : ℝ) := by
      simp only [Int.cast_sum, Int.cast_mul]
      simp_rw [hs]
      rw [← ht' i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    exact Int.cast_injective this
  have hmem : A.det • b ∈ AddSubgroup.closure S := by
    rw [hcomb]
    exact AddSubgroup.sum_mem _ fun k _ =>
      AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (a k).2) _
  refine ⟨A.det.natAbs, Int.natAbs_pos.2 hdet, ?_, ?_⟩
  · -- Step 4: Hadamard's inequality bounds `|det A|`.
    have hbound : |(A.det : ℝ)| ≤ (B : ℝ) ^ Fintype.card κ := by
      have h1 := Span.abs_det_le (A.map (Int.cast : ℤ → ℝ))
      rw [← hdetR] at h1
      refine h1.trans ?_
      rw [← Finset.card_univ, ← Finset.prod_const]
      refine Finset.prod_le_prod (fun k _ => Real.sqrt_nonneg _) fun k _ => ?_
      have hk : ∑ l, ((A.map (Int.cast : ℤ → ℝ)) k l) ^ 2 ≤ (B : ℝ) ^ 2 := by
        have hz : ∑ l, (A k l) ^ 2 ≤ (B : ℤ) ^ 2 := by
          simp only [hA]
          exact (Span.sum_comp_le (fun i => (a k : V → ℤ) i ^ 2) (fun i => sq_nonneg _)
            g hg).trans (hS _ (a k).2)
        have := (Int.cast_le (R := ℝ)).2 hz
        push_cast at this
        simpa using this
      calc Real.sqrt (∑ l, ((A.map (Int.cast : ℤ → ℝ)) k l) ^ 2)
          ≤ Real.sqrt ((B : ℝ) ^ 2) := Real.sqrt_le_sqrt hk
        _ = B := Real.sqrt_sq (Nat.cast_nonneg _)
    have hcardle : Fintype.card κ ≤ Fintype.card V := Fintype.card_le_of_injective g hg
    have h3 : (B : ℝ) ^ Fintype.card κ ≤ (B : ℝ) ^ Fintype.card V :=
      pow_le_pow_right₀ (by exact_mod_cast hB) hcardle
    have : ((A.det.natAbs : ℕ) : ℝ) ≤ ((B ^ Fintype.card V : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, Nat.cast_pow]
      exact hbound.trans h3
    exact_mod_cast this
  · rcases Int.natAbs_eq A.det with h | h
    · rw [h] at hmem
      exact hmem
    · rw [h, neg_smul] at hmem
      exact (neg_mem_iff).1 hmem

end IntegerRigidity
