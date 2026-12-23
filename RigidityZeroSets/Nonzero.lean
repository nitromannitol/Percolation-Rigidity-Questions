import RigidityZeroSets.Pieces
/-
Part of the planar case of Problem 1.7 of Bou-Rabee, Cooperman and Dario: in dimension two the
printed statement is false.

Here: a harmonic function which is not identically zero is nonzero on a set of positive density,
given the bound on the number of sources. The component of the positive set through a point is
infinite, so the restriction of the function to a large square has a component of its support as
large as the square, and its sources lie next to the two shells on either side of the boundary.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Classical

namespace RigidityZeroSets

open LatticeProb.Percolation

/-- The lattice points of the square of radius `R`. -/
private noncomputable def squareFinset (R : ℕ) : Finset (Vertex 2) :=
  Fintype.piFinset fun _ => Finset.Icc (-(R : ℤ)) R

private lemma mem_squareFinset (R : ℕ) (y : Vertex 2) : y ∈ squareFinset R ↔ linf 0 y ≤ R := by
  simp only [squareFinset, Fintype.mem_piFinset, Fin.forall_fin_two, Finset.mem_Icc, linf,
    Pi.zero_apply, zero_sub, abs_neg, max_le_iff, abs_le]

private lemma card_squareFinset (R : ℕ) : (squareFinset R).card = (2 * R + 1) ^ 2 := by
  have : (Finset.Icc (-(R : ℤ)) R).card = 2 * R + 1 := by
    rw [Int.card_Icc]
    omega
  rw [squareFinset, Fintype.card_piFinset, Finset.prod_const, this, Finset.card_univ,
    Fintype.card_fin]

private lemma linf_nonneg'' (a b : Vertex 2) : 0 ≤ linf a b :=
  le_max_of_le_left (abs_nonneg _)

private lemma linf_triangle'' (a b c : Vertex 2) : linf a c ≤ linf a b + linf b c :=
  max_le ((abs_sub_le (a 0) (b 0) (c 0)).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((abs_sub_le (a 1) (b 1) (c 1)).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

private lemma linf_le_one_of_adj {ω : Configuration 2} (C : OpenComponent ω) (x y : C)
    (h : (componentGraph C).Adj x y) : linf x.val y.val ≤ 1 := by
  have h' : (openGraph ω).Adj x.val y.val := h
  obtain ⟨hn, -⟩ := h'
  have h1 := lattice_adj_iff_l1Dist.mp hn
  rw [latticeL1Dist, Fin.sum_univ_two] at h1
  exact max_le (by linarith [abs_nonneg (x.val 1 - y.val 1)])
    (by linarith [abs_nonneg (x.val 0 - y.val 0)])

private lemma mem_latticeBall_of_linf {R N : ℕ} (h : 2 * R ≤ N) {y : Vertex 2}
    (hy : linf 0 y ≤ R) : y ∈ latticeBall N := by
  have hc : ∀ i : Fin 2, |(y i : ℝ)| ≤ R := by
    intro i
    have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp ((mem_squareFinset R y).mpr hy) i)
    rw [abs_le]
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have hR : (2 : ℝ) * R ≤ N := by exact_mod_cast h
  show ‖latticeEuclideanEmbedding y‖ ≤ (N : ℝ)
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (Nat.cast_nonneg _), Fin.sum_univ_two]
  change ‖(y 0 : ℝ)‖ ^ 2 + ‖(y 1 : ℝ)‖ ^ 2 ≤ (N : ℝ) ^ 2
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (hc 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hc 1) 2
  nlinarith [pow_le_pow_left₀ (by positivity) hR 2]

private lemma latticeBall_subset (N : ℕ) : latticeBall N ⊆ ↑(squareFinset N) := by
  intro y hy
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have h : ‖(y i : ℝ)‖ ≤ (N : ℝ) := (PiLp.norm_apply_le (latticeEuclideanEmbedding y) i).trans hy
  rw [Real.norm_eq_abs, abs_le] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

/-- The count, for one configuration and one function which is positive somewhere. -/
private lemma count_nonzero (hsplit : SplitAtTwo) (hfinite : FiniteSignComponentHasSource)
    {ω : Configuration 2} (hu : HasUniqueInfiniteOpenComponent ω) (C₀ : ℝ) (hC₀ : 0 < C₀)
    (X₀ : ℕ)
    (hsrc : ∀ v : uniqueInfiniteComponent hu → ℝ, (Function.support v).Finite →
      ConnectedAtTwo (Subtype.val '' Function.support v) → ∀ D : ℕ,
      IsGreatest (Set.image2 linf (Subtype.val '' Function.support v)
        (Subtype.val '' Function.support v)) (D : ℤ) →
      X₀ ≤ D → (∃ x ∈ Subtype.val '' Function.support v, linf 0 x ≤ 10 * D) →
      (D : ℝ) ≤ C₀ *
        ({x | componentLaplacian (uniqueInfiniteComponent hu) v x ≠ 0}.ncard : ℝ))
    (h : uniqueInfiniteComponent hu → ℝ) (hharm : IsHarmonic (uniqueInfiniteComponent hu) h)
    (x₀ : uniqueInfiniteComponent hu) (hx₀ : 0 < h x₀) :
    ∀ᶠ N : ℕ in atTop, 1 / (36864 * C₀) * ((latticeBall N).ncard : ℝ)
      ≤ ((sitesIn (uniqueInfiniteComponent hu) {x | h x ≠ 0} N).ncard : ℝ) := by
  let box : ℕ → Finset (uniqueInfiniteComponent hu) := fun R =>
    (squareFinset R).preimage Subtype.val Subtype.val_injective.injOn
  have mem_box : ∀ R (x : (uniqueInfiniteComponent hu)), x ∈ box R ↔ linf 0 x.val ≤ R := fun R x =>
      by
    simp only [box, Finset.mem_preimage, mem_squareFinset]
  let shell : ℕ → Finset (uniqueInfiniteComponent hu) := fun m =>
    (box (m + 1)).filter fun x => h x ≠ 0 ∧ (m : ℤ) ≤ linf 0 x.val
  have mem_shell : ∀ m (x : (uniqueInfiniteComponent hu)), x ∈ shell m ↔
      linf 0 x.val ≤ (m : ℤ) + 1 ∧ h x ≠ 0 ∧ (m : ℤ) ≤ linf 0 x.val := fun m x => by
    simp only [shell, Finset.mem_filter, mem_box, Nat.cast_add, Nat.cast_one]
  set r : ℕ := (linf 0 x₀.val).toNat with hr
  have hr' : linf 0 x₀.val = (r : ℤ) := (Int.toNat_of_nonneg (linf_nonneg'' _ _)).symm
  set M : ℕ := max (2 * r + 1) (r + X₀) with hM
  -- the shells carry many points where `h` is not zero
  have hshell : ∀ m : ℕ, M ≤ m → (m : ℝ) ≤ 8 * C₀ * (shell m).card := by
    intro m hm
    have hm1 : 2 * r + 1 ≤ m := (le_max_left _ _).trans hm
    have hm2 : r + X₀ ≤ m := (le_max_right _ _).trans hm
    set v : (uniqueInfiniteComponent hu) → ℝ := fun x => if linf 0 x.val ≤ m then h x else 0 with hv
    have hvin : ∀ x : (uniqueInfiniteComponent hu), linf 0 x.val ≤ m → v x = h x := fun x hx =>
        if_pos hx
    have hvout : ∀ x : (uniqueInfiniteComponent hu), ¬ linf 0 x.val ≤ m → v x = 0 := fun x hx =>
        if_neg hx
    have hvsupp : ∀ x, v x ≠ 0 → linf 0 x.val ≤ m ∧ h x ≠ 0 := fun x hx => by
      by_cases hxm : linf 0 x.val ≤ m
      · exact ⟨hxm, hvin x hxm ▸ hx⟩
      · exact absurd (hvout x hxm) hx
    have hvfin : (Function.support v).Finite :=
      (box m).finite_toSet.subset fun x hx => (mem_box m x).mpr (hvsupp x hx).1
    obtain ⟨k, w, hsum, hw⟩ := hsplit ω hu v hvfin
    have hx₀m : linf 0 x₀.val ≤ m := by omega
    obtain ⟨i, hi⟩ : ∃ i, w i x₀ ≠ 0 := by
      by_contra hc
      push Not at hc
      have := hsum x₀
      rw [Finset.sum_eq_zero fun i _ => hc i, hvin x₀ hx₀m] at this
      exact hx₀.ne' this
    obtain ⟨hufin, -, hconn, hval, hclose, hsources⟩ := hw i
    set u := w i with hu_def
    have hinf : {y | (signGraph (uniqueInfiniteComponent hu) h).Reachable x₀ y}.Infinite := by
      intro hf
      obtain ⟨y, -, hy⟩ := hfinite ω hu h x₀ hx₀.ne' hf
      exact hy (hharm y)
    have path : ∀ z, Relation.ReflTransGen (signGraph (uniqueInfiniteComponent hu) h).Adj x₀ z →
        0 < h z ∧ (u z ≠ 0 ∨ ∃ y, u y ≠ 0 ∧ (m : ℤ) ≤ linf 0 y.val) := by
      intro z hz
      induction hz with
      | refl => exact ⟨hx₀, Or.inl hi⟩
      | @tail b c _ hbc ih =>
        obtain ⟨hadj, hs⟩ := hbc
        have hc : 0 < h c := by
          rcases hs with hs | hs
          · exact hs.2
          · exact absurd hs.1 (not_lt.mpr ih.1.le)
        refine ⟨hc, ?_⟩
        rcases ih.2 with hb | hy
        swap
        · exact Or.inr hy
        have h1 := linf_le_one_of_adj (uniqueInfiniteComponent hu) b c hadj
        by_cases hcm : linf 0 c.val ≤ m
        · exact Or.inl (hclose b c hb (by rw [hvin c hcm]; exact hc.ne') (h1.trans (by norm_num)))
        · have := linf_triangle'' 0 b.val c.val
          exact Or.inr ⟨b, hb, by omega⟩
    obtain ⟨z, hz, hzbox⟩ := hinf.exists_notMem_finset (box m)
    rw [mem_box] at hzbox
    obtain ⟨y, hy, hym⟩ : ∃ y, u y ≠ 0 ∧ (m : ℤ) ≤ linf 0 y.val := by
      rcases (path z ((SimpleGraph.reachable_iff_reflTransGen _ _).mp hz)).2 with huz | h'
      · exact absurd (hvout z hzbox) (hval z huz ▸ huz)
      · exact h'
    set S : Set (Vertex 2) := Subtype.val '' Function.support u with hS
    have hx₀S : x₀.val ∈ S := ⟨x₀, hi, rfl⟩
    have hyS : y.val ∈ S := ⟨y, hy, rfl⟩
    have hTfin : (Set.image2 linf S S).Finite := (hufin.image _).image2 _ (hufin.image _)
    obtain ⟨d, hd, hmax⟩ := Set.exists_max_image (Set.image2 linf S S) id hTfin
      ⟨_, Set.mem_image2_of_mem hx₀S hx₀S⟩
    have hd0 : 0 ≤ d :=
      (linf_nonneg'' x₀.val x₀.val).trans (hmax _ (Set.mem_image2_of_mem hx₀S hx₀S))
    obtain ⟨D, rfl⟩ := Int.eq_ofNat_of_zero_le hd0
    have hDm : (m : ℤ) - r ≤ D := by
      have h1 : linf x₀.val y.val ≤ (D : ℤ) := hmax _ (Set.mem_image2_of_mem hx₀S hyS)
      have h2 := linf_triangle'' 0 x₀.val y.val
      omega
    have hD := hsrc u hufin hconn D ⟨hd, fun t ht => hmax t ht⟩ (by omega)
      ⟨x₀.val, hx₀S, by omega⟩
    -- the sources are next to the two shells
    have hcount : {x | componentLaplacian (uniqueInfiniteComponent hu) u x ≠ 0}.ncard ≤ 4 * (shell
        m).card := by
      have hsub : {x | componentLaplacian (uniqueInfiniteComponent hu) u x ≠ 0}
          ⊆ ↑((shell m).biUnion fun y => (componentGraph (uniqueInfiniteComponent
              hu)).neighborFinset y) := by
        intro x hx
        have hxv : componentLaplacian (uniqueInfiniteComponent hu) v x ≠ 0 := hsources x hx
        have key : ∃ y ∈ (componentGraph (uniqueInfiniteComponent hu)).neighborFinset x, y ∈ shell
            m := by
          unfold componentLaplacian at hxv
          by_cases hxm : linf 0 x.val ≤ m
          · have h0 : ∑ y ∈ (componentGraph (uniqueInfiniteComponent hu)).neighborFinset x, (h y -
              h x) = 0 := hharm x
            have h1 : ∑ y ∈ (componentGraph (uniqueInfiniteComponent hu)).neighborFinset x, (v y -
                h y) ≠ 0 := by
              have e : ∑ y ∈ (componentGraph (uniqueInfiniteComponent hu)).neighborFinset x, (v y -
                  h y)
                  = ∑ y ∈ (componentGraph (uniqueInfiniteComponent hu)).neighborFinset x, (v y - v
                      x)
                    - ∑ y ∈ (componentGraph (uniqueInfiniteComponent hu)).neighborFinset x, (h y -
                        h x) := by
                rw [← Finset.sum_sub_distrib, hvin x hxm]
                exact Finset.sum_congr rfl fun _ _ => by ring
              rw [e, h0, sub_zero]
              exact hxv
            obtain ⟨y, hyn, hyne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
            have hym' : ¬ linf 0 y.val ≤ m := fun hc => hyne (by rw [hvin y hc, sub_self])
            have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hyn
            have h2 := linf_le_one_of_adj (uniqueInfiniteComponent hu) x y hadj
            have h3 := linf_triangle'' 0 x.val y.val
            refine ⟨y, hyn, (mem_shell m y).mpr ⟨by omega, fun hc => hyne ?_, by omega⟩⟩
            rw [hvout y hym', hc, sub_zero]
          · rw [hvout x hxm] at hxv
            simp only [sub_zero] at hxv
            obtain ⟨y, hyn, hyne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxv
            obtain ⟨hym', hhy⟩ := hvsupp y hyne
            have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hyn
            have h2 := linf_le_one_of_adj (uniqueInfiniteComponent hu) y x hadj.symm
            have h3 := linf_triangle'' 0 y.val x.val
            exact ⟨y, hyn, (mem_shell m y).mpr ⟨by omega, hhy, by omega⟩⟩
        obtain ⟨y, hyn, hys⟩ := key
        exact Finset.mem_biUnion.mpr ⟨y, hys, (SimpleGraph.mem_neighborFinset _ _ _).mpr
          ((SimpleGraph.mem_neighborFinset _ _ _).mp hyn).symm⟩
      refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
      rw [Set.ncard_coe_finset, mul_comm]
      refine Finset.card_biUnion_le_card_mul _ _ _ fun y _ => ?_
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact componentGraph_degree_le (uniqueInfiniteComponent hu) y
    have hcount' : ({x | componentLaplacian (uniqueInfiniteComponent hu) u x ≠ 0}.ncard : ℝ) ≤ 4 *
        (shell m).card := by
      exact_mod_cast hcount
    have h2D : (m : ℝ) ≤ 2 * D := by
      have : m ≤ 2 * D := by omega
      exact_mod_cast this
    nlinarith [mul_le_mul_of_nonneg_left hcount' hC₀.le]
  -- sum over every other shell
  refine eventually_atTop.mpr ⟨2 * max 8 (2 * M) + 2, fun N hN => ?_⟩
  set R : ℕ := N / 2 with hR
  have hR8 : 8 ≤ R := by omega
  have hRM : 2 * M ≤ R := by omega
  set nz : Finset (uniqueInfiniteComponent hu) := (box R).filter fun x => h x ≠ 0 with hnz
  have hdisj : (↑(Finset.range (R / 4)) : Set ℕ).PairwiseDisjoint
      fun k => shell (R / 2 + 2 * k) := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun x hxa hxb => hab ?_
    obtain ⟨h1, -, h2⟩ := (mem_shell _ x).mp hxa
    obtain ⟨h3, -, h4⟩ := (mem_shell _ x).mp hxb
    omega
  have hsubnz : (Finset.range (R / 4)).biUnion (fun k => shell (R / 2 + 2 * k)) ⊆ nz := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨h1, h2, -⟩ := (mem_shell _ x).mp hxk
    rw [Finset.mem_range] at hk
    exact Finset.mem_filter.mpr ⟨(mem_box R x).mpr (by omega), h2⟩
  have hsum : ((R / 4 : ℕ) : ℝ) * ((R / 2 : ℕ) : ℝ) ≤ 8 * C₀ * nz.card := by
    have h1 : ∑ _k ∈ Finset.range (R / 4), ((R / 2 : ℕ) : ℝ)
        ≤ ∑ k ∈ Finset.range (R / 4), 8 * C₀ * (shell (R / 2 + 2 * k)).card := by
      refine Finset.sum_le_sum fun k _ => le_trans ?_ (hshell _ (by omega))
      exact_mod_cast Nat.le_add_right _ _
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Nat.cast_sum,
      ← Finset.card_biUnion hdisj] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Finset.card_le_card hsubnz) (by positivity))
  have hR2 : (R : ℝ) ^ 2 ≤ 256 * C₀ * nz.card := by
    have h4 : (R : ℝ) ≤ 8 * ((R / 4 : ℕ) : ℝ) := by
      have : R ≤ 8 * (R / 4) := by omega
      exact_mod_cast this
    have h2 : (R : ℝ) ≤ 4 * ((R / 2 : ℕ) : ℝ) := by
      have : R ≤ 4 * (R / 2) := by omega
      exact_mod_cast this
    have := mul_le_mul h4 h2 (Nat.cast_nonneg _) (by positivity)
    nlinarith
  have hNR : (N : ℝ) ≤ 4 * R := by
    have : N ≤ 4 * R := by omega
    exact_mod_cast this
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ N := by omega
    exact_mod_cast this
  have hball : ((latticeBall N).ncard : ℝ) ≤ 9 * (N : ℝ) ^ 2 := by
    have h1 := Set.ncard_le_ncard (latticeBall_subset N) (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, card_squareFinset] at h1
    have h2 : ((latticeBall N).ncard : ℝ) ≤ (2 * (N : ℝ) + 1) ^ 2 := by exact_mod_cast h1
    nlinarith
  have hsites : (nz.card : ℝ) ≤ ((sitesIn (uniqueInfiniteComponent hu) {x | h x ≠ 0} N).ncard : ℝ)
      := by
    have hfin : (sitesIn (uniqueInfiniteComponent hu) {x | h x ≠ 0} N).Finite :=
      (box N).finite_toSet.subset fun x hx =>
        (mem_box N x).mpr ((mem_squareFinset N _).mp (latticeBall_subset N hx.2))
    have hsub : (↑nz : Set (uniqueInfiniteComponent hu)) ⊆ sitesIn (uniqueInfiniteComponent hu) {x
        | h x ≠ 0} N := by
      intro x hx
      obtain ⟨hxR, hxh⟩ := Finset.mem_filter.mp hx
      exact ⟨hxh, mem_latticeBall_of_linf (by omega) ((mem_box R x).mp hxR)⟩
    have := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset] at this
    exact_mod_cast this
  refine le_trans ?_ hsites
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  have hsq : (N : ℝ) ^ 2 ≤ 16 * (R : ℝ) ^ 2 := by
    nlinarith [mul_le_mul hNR hNR (Nat.cast_nonneg N) (by positivity : (0 : ℝ) ≤ 4 * R)]
  nlinarith

/-- A harmonic function which is not identically zero is nonzero on a set of positive density,
given the bound on the number of sources. -/
theorem nonzeroStep_holds : NonzeroStep := by
  intro hsplit hfinite p _ _ hsb
  obtain ⟨C₀, hC₀, hae⟩ := hsb
  refine ⟨1 / (36864 * C₀), by positivity, hae.mono fun ω hω => ?_⟩
  obtain ⟨hu, X₀, hsrc⟩ := hω
  refine ⟨hu, fun h hharm hne => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hne
  rcases lt_or_gt_of_ne hx₀ with hneg | hpos
  · have hneg' : IsHarmonic (uniqueInfiniteComponent hu) (-h) := fun x => by
      have := hharm x
      unfold componentLaplacian at this ⊢
      rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← this]
      exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.neg_apply]; ring
    have := count_nonzero hsplit hfinite hu C₀ hC₀ X₀ hsrc (-h) hneg' x₀ (by simpa using hneg)
    have e : {x : uniqueInfiniteComponent hu | (-h) x ≠ 0} = {x | h x ≠ 0} := by
      ext x
      simp
    rwa [e] at this
  · exact count_nonzero hsplit hfinite hu C₀ hC₀ X₀ hsrc h hharm x₀ hpos

end RigidityZeroSets
