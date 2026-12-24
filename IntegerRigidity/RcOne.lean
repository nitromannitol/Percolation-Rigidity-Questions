import IntegerRigidity.CutR
import PercolationClusterHomogenization.Proofs.Cluster.Caccioppoli

/-!
The two-scale estimate. The shell is covered by boxes of side about `r ^ (9/10)`. On each box the
dipole potential minus the linearised profile, read in the harmonic coordinates, is harmonic on
the cluster and small, so the Caccioppoli inequality bounds its energy. Then the gradient of the
profile at the box is replaced by the gradient at the midpoint of the edge.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

namespace IntegerRigidity.CutR

open LatticeProb.Percolation Rigidity.External Rigidity.Corrector.GeneralDim

private lemma abs_le_norm2 {d : ℕ} (a : Fin d → ℝ) (i : Fin d) : |a i| ≤ norm2 a :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => a j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i))

private lemma norm2_le_mul {d : ℕ} (hd : 1 ≤ d) (a : Fin d → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, |a i| ≤ B) : norm2 a ≤ d * B := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : ∑ i, a i ^ 2 ≤ ∑ _i : Fin d, B ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := h i
    nlinarith [abs_nonneg (a i), sq_abs (a i)]
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h2 : (d : ℝ) * B ^ 2 ≤ (d : ℝ) ^ 2 * B ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith
  calc ∑ i, a i ^ 2 ≤ (d : ℝ) * B ^ 2 := h1
    _ ≤ ((d : ℝ) * B) ^ 2 := by rw [mul_pow]; exact h2

private lemma adj_coord_le {d : ℕ} {ω : Configuration d} {a b : Vertex d}
    (h : (openGraph ω).Adj a b) (j : Fin d) : |b j - a j| ≤ 1 := by
  obtain ⟨i, hi | hi⟩ := LatticeProb.Graph.Zd.adj_iff.mp (openGraph_le ω h)
  all_goals
    rw [hi]
    simp only [LatticeProb.unit, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> norm_num

set_option maxHeartbeats 1600000 in
theorem twoScale_holds : TwoScale := by
  intro hP d hd c C₀ _hc hC₀
  classical
  obtain ⟨K, hK0, hK⟩ := hP d hd c
  set A : ℝ := C₀ + 72 * (d : ℝ) ^ 2 * 2 ^ d * K + d * K * 2 ^ d * C₀ with hAdef
  set B : ℝ := 4 * (d : ℝ) ^ 2 * 2 ^ d * K * C₀ with hBdef
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  refine ⟨64 * d * 49 ^ d * A ^ 2 + 4 * d * 5 ^ d * B ^ 2, (48 * d) ^ 10, ?_⟩
  intro r hr ω h
  generalize uniqueInfiniteComponent h = Cl
  intro Φ _hΦ j a b _ha _hb w hw hcorr hstep happ
  have hd1 : 1 ≤ d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hr1 : 1 ≤ r := le_trans (Nat.one_le_pow _ _ (by omega)) hr
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hr0 : (0 : ℝ) < r := by linarith
  -- the unit of the scales
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = (r : ℝ) ^ ((1 : ℝ) / 20) := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := hsdef ▸ Real.one_le_rpow hrR (by norm_num)
  have hs0 : 0 < s := by linarith
  have hspow : ∀ n : ℕ, (r : ℝ) ^ ((n : ℝ) / 20) = s ^ n := by
    intro n
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    congr 1
    ring
  have hs20 : s ^ 20 = r := by
    rw [← hspow 20]
    norm_num
  have hs2 : 48 * (d : ℝ) ≤ s ^ 2 := by
    have h1 : (48 * (d : ℝ)) ^ 10 ≤ (s ^ 2) ^ 10 := by
      rw [← pow_mul]
      norm_num only
      rw [hs20]
      exact_mod_cast hr
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
  -- the side of the boxes
  obtain ⟨l, hldef⟩ : ∃ l : ℕ, l = ⌈s ^ 18⌉₊ := ⟨_, rfl⟩
  have hs18 : 1 ≤ s ^ 18 := one_le_pow₀ hs1
  have hlge : s ^ 18 ≤ (l : ℝ) := hldef ▸ Nat.le_ceil _
  have hlle : (l : ℝ) ≤ 2 * s ^ 18 := by
    have := Nat.ceil_lt_add_one (R := ℝ) (a := s ^ 18) (by positivity)
    rw [← hldef] at this
    linarith
  have hl1 : 1 ≤ l := by
    have : (1 : ℝ) ≤ l := le_trans hs18 hlge
    exact_mod_cast this
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  have hlr : 24 * (d : ℝ) * l ≤ r := by
    calc 24 * (d : ℝ) * l ≤ 24 * d * (2 * s ^ 18) :=
          mul_le_mul_of_nonneg_left hlle (by positivity)
      _ = (48 * d) * s ^ 18 := by ring
      _ ≤ s ^ 2 * s ^ 18 := mul_le_mul_of_nonneg_right hs2 (by positivity)
      _ = r := by rw [← pow_add]; exact hs20
  have h48l : 48 * (l : ℝ) ≤ r :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) hl0.le) hlr
  have h48lN : 48 * l ≤ r := by exact_mod_cast h48l
  -- the cluster points and edges of the shell
  set α : Fin d → ℝ := fun i => Φ i b - Φ i a with hα
  have hN0 : 0 ≤ norm2 α := Real.sqrt_nonneg _
  set S : Finset (Vertex d) :=
    (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(2 * r : ℤ)) (2 * r)).filter
      (fun x => x ∉ cube (0 : Vertex d) r) with hSdef
  have hSmem : ∀ x : Vertex d, x ∈ S ↔ x ∈ cube (0 : Vertex d) (2 * r) \ cube (0 : Vertex d) r := by
    intro x
    simp only [hSdef, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Set.mem_sdiff, cube,
      Set.mem_setOf_eq, Pi.zero_apply, sub_zero, abs_le, Nat.cast_mul, Nat.cast_ofNat]
  have hTfin : {x : Cl | x.val ∈ S}.Finite :=
    S.finite_toSet.preimage Subtype.val_injective.injOn
  set T : Finset Cl := hTfin.toFinset with hTdef
  have hTmem : ∀ x : Cl, x ∈ T ↔ x.val ∈ S := fun x => hTfin.mem_toFinset
  set E : Finset (Cl × Cl) := (T ×ˢ T).filter (fun e => (openGraph ω).Adj e.1.val e.2.val) with hEdef
  have hEmem : ∀ e : Cl × Cl, e ∈ E ↔
      (openGraph ω).Adj e.1.val e.2.val ∧ e.1.val ∈ S ∧ e.2.val ∈ S := by
    intro e
    simp only [hEdef, Finset.mem_filter, Finset.mem_product, hTmem]
    tauto
  set idx : Vertex d → Vertex d := fun x i => x i / (l : ℤ) with hidx
  set Y : Vertex d → (Fin d → ℝ) := fun m i => (l : ℝ) * (m i : ℝ) with hY
  set G : Vertex d → Fin d → ℝ := fun m => profileGrad c α (Y m) with hG
  set H : Cl × Cl → Fin d → ℝ :=
    fun e => profileGrad c α (fun k => (re e.1.val k + re e.2.val k) / 2) with hH
  set M : ℝ := A * (1 + norm2 α) * s ^ 16 / (r : ℝ) ^ d with hMdef
  have hM0 : 0 ≤ M := by rw [hMdef]; positivity
  have hrd : (0 : ℝ) < (r : ℝ) ^ d := pow_pos hr0 d
  have hbox : ∀ (m x : Vertex d), idx x = m → ∀ i, 0 ≤ x i - l * m i ∧ x i - l * m i < l := by
    intro m x hx i
    have e : x i - l * m i = x i % (l : ℤ) := by
      rw [← hx, Int.emod_def]
    rw [e]
    have hl' : (0 : ℤ) < l := by exact_mod_cast hl1
    exact ⟨Int.emod_nonneg _ hl'.ne', Int.emod_lt_of_pos _ hl'⟩
  -- the centre of a box which meets the shell is far from the origin
  have hfar : ∀ (m x0 : Vertex d), idx x0 = m → x0 ∈ S → ∃ i, (r : ℤ) - l ≤ |(l : ℤ) * m i| := by
    intro m x0 hx0 hS0
    have h0 := ((hSmem x0).1 hS0).2
    simp only [cube, Set.mem_setOf_eq, Pi.zero_apply, sub_zero, not_forall, not_le] at h0
    obtain ⟨i, hi⟩ := h0
    refine ⟨i, ?_⟩
    have h1 := hbox m x0 hx0 i
    have h2 : |x0 i| - |(l : ℤ) * m i| ≤ |x0 i - l * m i| := abs_sub_abs_le_abs_sub _ _
    rw [abs_of_nonneg h1.1] at h2
    omega
  have hYfar : ∀ (m x0 : Vertex d), idx x0 = m → x0 ∈ S → (r : ℝ) / 2 ≤ norm2 (Y m) := by
    intro m x0 hx0 hS0
    obtain ⟨i, hi⟩ := hfar m x0 hx0 hS0
    have h1 : (r : ℝ) - l ≤ |Y m i| := by
      have : (((r : ℤ) - l : ℤ) : ℝ) ≤ ((|(l : ℤ) * m i| : ℤ) : ℝ) := by exact_mod_cast hi
      simpa [hY] using this
    have h2 := abs_le_norm2 (Y m) i
    linarith
  -- size of the difference between `w` and the linearised profile
  have hsmall : ∀ (m : Vertex d) (x0 : Cl), idx x0.val = m → x0.val ∈ S →
      ∀ x : Cl, (∀ i, |x.val i - l * m i| ≤ 3 * l) →
      |w x - (∑ k, G m k * Φ k x) -
        (profile c α (Y m) - ∑ k, G m k * (Y m k + (Φ k x0 - (x0.val k : ℝ))))| ≤ M := by
    intro m x0 hx0 hS0 x hx
    have hx0box := hbox m x0.val hx0
    have hx0S := ((hSmem x0.val).1 hS0).1
    simp only [cube, Set.mem_setOf_eq, Pi.zero_apply, sub_zero, Nat.cast_mul,
      Nat.cast_ofNat] at hx0S
    have hxx0 : ∀ i, |x.val i - x0.val i| ≤ 4 * l := by
      intro i
      have h1 := abs_le.1 (hx i)
      have h2 := hx0box i
      rw [abs_le]
      omega
    have hx4 : x.val ∈ cube (0 : Vertex d) (4 * r) := by
      intro i
      have h1 := abs_le.1 (hxx0 i)
      have h2 := abs_le.1 (hx0S i)
      simp only [Pi.zero_apply, sub_zero, Nat.cast_mul, Nat.cast_ofNat, abs_le]
      omega
    have hx04 : x0.val ∈ cube (0 : Vertex d) (4 * r) := by
      intro i
      have h2 := abs_le.1 (hx0S i)
      simp only [Pi.zero_apply, sub_zero, Nat.cast_mul, Nat.cast_ofNat, abs_le]
      omega
    have hxfar : (r : ℝ) / 4 ≤ norm2 (re x.val) := by
      have h0 := ((hSmem x0.val).1 hS0).2
      simp only [cube, Set.mem_setOf_eq, Pi.zero_apply, sub_zero, not_forall, not_le] at h0
      obtain ⟨i, hi⟩ := h0
      have h1 : (r : ℤ) - 4 * l ≤ |x.val i| := by
        have h2 : |x0.val i| - |x.val i| ≤ |x0.val i - x.val i| := abs_sub_abs_le_abs_sub _ _
        rw [abs_sub_comm (x0.val i)] at h2
        have h3 := hxx0 i
        omega
      have h4 : (r : ℝ) - 4 * l ≤ |re x.val i| := by
        have : (((r : ℤ) - 4 * l : ℤ) : ℝ) ≤ ((|x.val i| : ℤ) : ℝ) := by exact_mod_cast h1
        simpa [re] using this
      have h5 := abs_le_norm2 (re x.val) i
      linarith
    have hYr := hYfar m x0.val hx0 hS0
    have hdist : norm2 (re x.val - Y m) ≤ d * (3 * l) := by
      refine norm2_le_mul hd1 _ (by positivity) fun i => ?_
      have : ((|x.val i - l * m i| : ℤ) : ℝ) ≤ ((3 * l : ℤ) : ℝ) := by exact_mod_cast hx i
      simpa [re, hY] using this
    have hY1 : 1 ≤ norm2 (Y m) := by
      have : (48 : ℝ) ≤ r := le_trans (by
        have : (1 : ℝ) ≤ l := by exact_mod_cast hl1
        linarith) h48l
      linarith
    have hclose : norm2 (re x.val - Y m) ≤ norm2 (Y m) / 4 := by
      have : (d : ℝ) * (3 * l) ≤ r / 8 := by linarith
      linarith
    have hT := (hK α (Y m) (re x.val) hY1 hclose).1
    have hgrad := (hK α (Y m) (re x.val) hY1 hclose).2.2
    have hYpos : 0 < norm2 (Y m) := by linarith
    -- the three errors
    have e1 : |w x - profile c α (re x.val)| ≤ C₀ * s ^ 16 / (r : ℝ) ^ d := by
      refine (happ x hxfar hx4).trans ?_
      have e : (r : ℝ) ^ (-((d : ℝ) - 3 / 4)) = s ^ 15 / (r : ℝ) ^ d := by
        rw [show -((d : ℝ) - 3 / 4) = ((15 : ℕ) : ℝ) / 20 - (d : ℝ) by push_cast; ring,
          Real.rpow_sub hr0, hspow, Real.rpow_natCast]
      rw [e, ← mul_div_assoc]
      gcongr
      all_goals first | exact hs1 | norm_num
    have e2 : |profile c α (re x.val) - profile c α (Y m) -
        ∑ k, G m k * (re x.val k - Y m k)| ≤
          72 * (d : ℝ) ^ 2 * 2 ^ d * K * norm2 α * s ^ 16 / (r : ℝ) ^ d := by
      refine hT.trans ?_
      have h1 : norm2 (re x.val - Y m) ^ 2 ≤ (6 * d * s ^ 18) ^ 2 := by
        refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (hdist.trans ?_) 2
        calc (d : ℝ) * (3 * l) ≤ d * (3 * (2 * s ^ 18)) := by gcongr
          _ = 6 * d * s ^ 18 := by ring
      have h2 : ((r : ℝ) / 2) ^ (d + 1) ≤ norm2 (Y m) ^ (d + 1) :=
        pow_le_pow_left₀ (by positivity) hYr _
      have e : K * norm2 α * (6 * d * s ^ 18) ^ 2 / ((r : ℝ) / 2) ^ (d + 1)
          = 72 * (d : ℝ) ^ 2 * 2 ^ d * K * norm2 α * s ^ 16 / (r : ℝ) ^ d := by
        rw [div_pow, pow_succ (r : ℝ), pow_succ (2 : ℝ), ← hs20]
        field_simp
        ring
      rw [← e]
      gcongr
    have e3 : |∑ k, G m k * ((Φ k x - (x.val k : ℝ)) - (Φ k x0 - (x0.val k : ℝ)))| ≤
        d * K * 2 ^ d * C₀ * norm2 α * s ^ 16 / (r : ℝ) ^ d := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 : ∀ k : Fin d, |G m k * ((Φ k x - (x.val k : ℝ)) - (Φ k x0 - (x0.val k : ℝ)))| ≤
          K * norm2 α / ((r : ℝ) / 2) ^ d * (C₀ * s) := by
        intro k
        rw [abs_mul]
        refine mul_le_mul ((hgrad k).trans ?_) ?_ (abs_nonneg _) (by positivity)
        · gcongr
        · refine (hcorr k x x0 hx4 hx04).trans ?_
          rw [← hsdef]
      refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have e : (d : ℝ) * (K * norm2 α / ((r : ℝ) / 2) ^ d * (C₀ * s))
          = d * K * 2 ^ d * C₀ * norm2 α * s / (r : ℝ) ^ d := by
        rw [div_pow]
        field_simp
      rw [e]
      gcongr
      exact le_self_pow₀ hs1 (by norm_num)
    have esum : w x - (∑ k, G m k * Φ k x) -
        (profile c α (Y m) - ∑ k, G m k * (Y m k + (Φ k x0 - (x0.val k : ℝ))))
        = (w x - profile c α (re x.val)) +
          (profile c α (re x.val) - profile c α (Y m) - ∑ k, G m k * (re x.val k - Y m k)) -
          ∑ k, G m k * ((Φ k x - (x.val k : ℝ)) - (Φ k x0 - (x0.val k : ℝ))) := by
      have : (∑ k, G m k * (re x.val k - Y m k))
          + ∑ k, G m k * ((Φ k x - (x.val k : ℝ)) - (Φ k x0 - (x0.val k : ℝ)))
          = (∑ k, G m k * Φ k x) - ∑ k, G m k * (Y m k + (Φ k x0 - (x0.val k : ℝ))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [re]
        ring
      linarith
    rw [esum]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add e1 e2)) e3).trans ?_)
    rw [hMdef, ← add_div, ← add_div]
    gcongr
    have h1 : C₀ ≤ A := by
      rw [hAdef]
      have h2 : 0 ≤ 72 * (d : ℝ) ^ 2 * 2 ^ d * K := by positivity
      have h3 : 0 ≤ (d : ℝ) * K * 2 ^ d * C₀ := by positivity
      linarith
    have e4 : A * (1 + norm2 α) * s ^ 16
        = A * s ^ 16 + A * norm2 α * s ^ 16 := by ring
    have e5 : C₀ * s ^ 16 + 72 * (d : ℝ) ^ 2 * 2 ^ d * K * norm2 α * s ^ 16
        + d * K * 2 ^ d * C₀ * norm2 α * s ^ 16
        = C₀ * s ^ 16 + (72 * (d : ℝ) ^ 2 * 2 ^ d * K + d * K * 2 ^ d * C₀) * norm2 α * s ^ 16 := by
      ring
    rw [e4, e5]
    refine add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity)) ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hN0) (by positivity)
    rw [hAdef]
    linarith
  -- the energy on one box
  set Ms : Finset (Vertex d) := T.image (fun x => idx x.val) with hMs
  have hbox_energy : ∀ m ∈ Ms,
      ∑ e ∈ E.filter (fun e => idx e.1.val = m),
        ((w e.2 - w e.1) - ∑ k, G m k * (Φ k e.2 - Φ k e.1)) ^ 2
        ≤ 2 * (8 * d / (l : ℝ) ^ 2 * ((7 * (l : ℝ)) ^ d * M ^ 2)) := by
    intro m hm
    obtain ⟨x0, hx0T, hx0⟩ := Finset.mem_image.1 hm
    have hS0 := (hTmem x0).1 hx0T
    set κ : ℝ := profile c α (Y m) - ∑ k, G m k * (Y m k + (Φ k x0 - (x0.val k : ℝ))) with hκ
    set v : Cl → ℝ := fun x => w x - (∑ k, G m k * Φ k x) - κ with hv
    set u : Vertex d → ℝ := fun z => if hz : z ∈ Cl.supp then v ⟨z, hz⟩ else 0 with hu
    have huval : ∀ x : Cl, u x.val = v x := fun x => dif_pos x.2
    set V : Finset (Vertex d) := S.filter (fun x => idx x = m) with hVdef
    set U : Finset (Vertex d) :=
      Fintype.piFinset fun i => Finset.Icc ((l : ℤ) * m i - 3 * l) (l * m i + 3 * l) with hUdef
    have hUmem : ∀ z : Vertex d, z ∈ U ↔ ∀ i, |z i - l * m i| ≤ 3 * l := by
      intro z
      simp only [hUdef, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
      exact forall_congr' fun i => by omega
    have hVbox : ∀ x ∈ V, ∀ i, 0 ≤ x i - l * m i ∧ x i - l * m i < l := fun x hx =>
      hbox m x (Finset.mem_filter.1 hx).2
    have hVU : V ⊆ U := by
      intro x hx
      refine (hUmem x).2 fun i => ?_
      have := hVbox x hx i
      rw [abs_le]
      omega
    have hsupD : ∀ x ∈ V, ∀ z ∈ U, (∃ y, (openGraph ω).Adj z y ∧ y ∉ U) →
        (l : ℝ) ≤ Rigidity.Proofs.Cluster.supDist x z := by
      rintro x hx z _ ⟨y, hzy, hy⟩
      rw [hUmem] at hy
      push Not at hy
      obtain ⟨i, hi⟩ := hy
      have h1 := adj_coord_le hzy i
      have h2 := hVbox x hx i
      have h3 : (l : ℤ) ≤ |x i - z i| := by
        have h4 : 3 * (l : ℤ) ≤ |z i - l * m i| := by
          have h5 : |y i - l * m i| - |z i - l * m i| ≤ |(y i - l * m i) - (z i - l * m i)| :=
            abs_sub_abs_le_abs_sub _ _
          rw [show (y i - l * m i) - (z i - l * m i) = y i - z i by ring] at h5
          omega
        have h6 : |z i - l * m i| - |x i - l * m i| ≤ |(z i - l * m i) - (x i - l * m i)| :=
          abs_sub_abs_le_abs_sub _ _
        rw [show (z i - l * m i) - (x i - l * m i) = -(x i - z i) by ring, abs_neg,
          abs_of_nonneg h2.1] at h6
        omega
      have h7 := Rigidity.Proofs.Cluster.natAbs_le_supDist x z i
      have h8 : l ≤ Rigidity.Proofs.Cluster.supDist x z := by
        rw [← Int.natCast_natAbs] at h3
        exact le_trans (by exact_mod_cast h3) h7
      exact_mod_cast h8
    have hharm : ∀ x ∈ U, (∀ y, (openGraph ω).Adj x y → y ∈ U) → openLaplacian ω u x = 0 := by
      intro z hz _
      by_cases hzC : z ∈ Cl.supp
      · set x : Cl := ⟨z, hzC⟩ with hxdef
        have hnb : (openGraph ω).neighborFinset z
            = ((componentGraph Cl).neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩ := by
          ext y
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · intro hy
            exact ⟨⟨y, Cl.mem_supp_of_adj_mem_supp hzC hy⟩, hy, rfl⟩
          · rintro ⟨y', hy', rfl⟩
            exact hy'
        have hlap : openLaplacian ω u z = componentLaplacian Cl v x := by
          unfold openLaplacian componentLaplacian
          rw [hnb, Finset.sum_map]
          refine Finset.sum_congr rfl fun y _ => ?_
          change u y.val - u x.val = v y - v x
          rw [huval, huval]
        rw [hlap]
        -- `z` is not a pole of the dipole
        have hzne : ∀ q : Cl, (∀ i, |q.val i| ≤ 1) → x ≠ q := by
          intro q hq hxq
          have hzq : ∀ i, |z i| ≤ 1 := by
            intro i
            have := hq i
            rw [← hxq] at this
            exact this
          have h0 := ((hSmem x0.val).1 hS0).2
          simp only [cube, Set.mem_setOf_eq, Pi.zero_apply, sub_zero, not_forall, not_le] at h0
          obtain ⟨i, hi⟩ := h0
          have h1 := (hUmem z).1 hz i
          have h2 := hbox m x0.val hx0 i
          have h3 : |x0.val i - z i| ≤ 4 * l := by
            have := abs_le.1 h1
            rw [abs_le]
            omega
          have h4 : |x0.val i| - |z i| ≤ |x0.val i - z i| := abs_sub_abs_le_abs_sub _ _
          have h5 := hzq i
          omega
        have hxa : x ≠ a := hzne a fun i => by rw [_ha]; simp
        have hxb : x ≠ b := hzne b fun i => by
          rw [_hb, Pi.single_apply]
          split_ifs <;> simp
        have hwx : componentLaplacian Cl w x = 0 := by
          rw [hw.1 x, if_neg hxa, if_neg hxb, sub_zero]
        have hΦx : ∀ k, componentLaplacian Cl (Φ k) x = 0 := fun k => (_hΦ k).1.1 x
        have hsplit : componentLaplacian Cl v x =
            componentLaplacian Cl w x - ∑ k, G m k * componentLaplacian Cl (Φ k) x := by
          unfold componentLaplacian
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          have e : ∑ k, G m k * (Φ k y - Φ k x)
              = (∑ k, G m k * Φ k y) - ∑ k, G m k * Φ k x := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun k _ => by ring
          rw [e]
          simp only [hv]
          ring
        rw [hsplit, hwx]
        simp [hΦx]
      · unfold openLaplacian
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [SimpleGraph.mem_neighborFinset] at hy
        have hyC : y ∉ Cl.supp := fun hyC => hzC (Cl.mem_supp_of_adj_mem_supp hyC hy.symm)
        simp only [hu, dif_neg hyC, dif_neg hzC, sub_zero]
    have hcac := Rigidity.Proofs.Cluster.caccioppoli_cluster ω U V hVU hl0 hsupD u hharm
    have hu2 : ∀ z ∈ U, u z ^ 2 ≤ M ^ 2 := by
      intro z hz
      by_cases hzC : z ∈ Cl.supp
      · have h1 : |u z| ≤ M := by
          simp only [hu, dif_pos hzC, hv, hκ]
          exact hsmall m x0 hx0 hS0 ⟨z, hzC⟩ ((hUmem z).1 hz)
        have := abs_le.1 h1
        exact sq_le_sq' this.1 this.2
      · simp only [hu, dif_neg hzC]
        rw [zero_pow two_ne_zero]
        exact sq_nonneg _
    have hcardU : (U.card : ℝ) ≤ (7 * (l : ℝ)) ^ d := by
      have h1 : U.card = (6 * l + 1) ^ d := by
        rw [hUdef, Fintype.card_piFinset]
        have : ∀ i : Fin d, (Finset.Icc ((l : ℤ) * m i - 3 * l) (l * m i + 3 * l)).card
            = 6 * l + 1 := by
          intro i
          rw [Int.card_Icc]
          omega
        simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [h1]
      push_cast
      refine pow_le_pow_left₀ (by positivity) ?_ d
      have : (1 : ℝ) ≤ l := by exact_mod_cast hl1
      linarith
    have hsum2 : ∑ x ∈ V, Rigidity.Proofs.Cluster.clusterGradSq ω U u x
        ≤ 8 * d / (l : ℝ) ^ 2 * ((7 * (l : ℝ)) ^ d * M ^ 2) := by
      refine hcac.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => sq_nonneg _)).trans ?_
      refine (Finset.sum_le_sum hu2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcardU (sq_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum2 (by norm_num : (0 : ℝ) ≤ 2))
    set W : Finset (Σ _ : Vertex d, Vertex d) :=
      V.sigma (fun x => ((openGraph ω).neighborFinset x).filter (· ∈ U)) with hWdef
    have hW : ∑ p ∈ W, (u p.1 - u p.2) ^ 2
        = 2 * ∑ x ∈ V, Rigidity.Proofs.Cluster.clusterGradSq ω U u x := by
      rw [hWdef, Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold Rigidity.Proofs.Cluster.clusterGradSq
      ring
    rw [← hW]
    set f : Cl × Cl → Σ _ : Vertex d, Vertex d := fun e => ⟨e.1.val, e.2.val⟩ with hf
    have hfinj : Function.Injective f := by
      intro e e' hee
      simp only [hf, Sigma.mk.injEq, heq_eq_eq] at hee
      exact Prod.ext (Subtype.ext hee.1) (Subtype.ext hee.2)
    have himg : (E.filter (fun e => idx e.1.val = m)).image f ⊆ W := by
      intro p hp
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨heE, hem⟩ := Finset.mem_filter.1 he
      obtain ⟨hadj, h1, _⟩ := (hEmem e).1 heE
      have hxV : e.1.val ∈ V := Finset.mem_filter.2 ⟨h1, hem⟩
      refine Finset.mem_sigma.2 ⟨hxV, Finset.mem_filter.2 ⟨?_, ?_⟩⟩
      · rw [SimpleGraph.mem_neighborFinset]
        exact hadj
      · refine (hUmem _).2 fun i => ?_
        have h2 := abs_le.1 (adj_coord_le hadj i)
        have h3 := hVbox _ hxV i
        have h4 : 1 ≤ (l : ℤ) := by exact_mod_cast hl1
        change |e.2.val i - l * m i| ≤ 3 * l
        rw [abs_le]
        omega
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg himg
      (fun _ _ _ => sq_nonneg _))
    rw [Finset.sum_image (fun x _ y _ hxy => hfinj hxy)]
    refine Finset.sum_congr rfl fun e _ => ?_
    have e1 : u (f e).1 = v e.1 := huval e.1
    have e2 : u (f e).2 = v e.2 := huval e.2
    rw [e1, e2]
    have e3 : ∑ k, G m k * (Φ k e.2 - Φ k e.1)
        = (∑ k, G m k * Φ k e.2) - ∑ k, G m k * Φ k e.1 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e3]
    simp only [hv]
    ring
  -- number of boxes and of edges
  have hcardM : (Ms.card : ℝ) ≤ (7 * (r : ℝ) / l) ^ d := by
    set q : ℕ := 2 * r / l with hq
    have hsub : Ms ⊆ Fintype.piFinset fun _ : Fin d => Finset.Icc (-((q : ℤ) + 1)) (q : ℤ) := by
      intro m hm
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hm
      have h1 := ((hSmem x.val).1 ((hTmem x).1 hx)).1
      simp only [cube, Set.mem_setOf_eq, Pi.zero_apply, sub_zero, Nat.cast_mul,
        Nat.cast_ofNat] at h1
      refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
      have h2 := abs_le.1 (h1 i)
      have hl' : (0 : ℤ) < l := by exact_mod_cast hl1
      have hqZ : ((2 * r : ℤ)) / (l : ℤ) = q := by
        rw [hq]
        push_cast
        rfl
      have hup : x.val i / (l : ℤ) ≤ q := hqZ ▸ Int.ediv_le_ediv hl' h2.2
      refine ⟨?_, hup⟩
      have h3 : -((q : ℤ) + 1) * l ≤ x.val i := by
        have h4 := Int.emod_lt_of_pos (2 * r : ℤ) hl'
        have h5 := Int.emod_def (2 * r : ℤ) l
        rw [hqZ] at h5
        nlinarith [h2.1]
      exact (Int.le_ediv_iff_mul_le hl').2 h3
    have h1 := Finset.card_le_card hsub
    rw [Fintype.card_piFinset] at h1
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    have h2 : ((q : ℤ) + 1 - -((q : ℤ) + 1)).toNat = 2 * q + 2 := by omega
    rw [h2] at h1
    have h3 : (Ms.card : ℝ) ≤ ((2 * q + 2 : ℕ) : ℝ) ^ d := by exact_mod_cast h1
    refine h3.trans (pow_le_pow_left₀ (by positivity) ?_ d)
    rw [le_div_iff₀ hl0]
    have h4 : q * l ≤ 2 * r := Nat.div_mul_le_self _ _
    have h5 : (q : ℝ) * l ≤ 2 * r := by exact_mod_cast h4
    push_cast
    nlinarith
  have hcardE : (E.card : ℝ) ≤ (5 * (r : ℝ)) ^ d * (2 * d) := by
    have hcardT : T.card ≤ (4 * r + 1) ^ d := by
      have h1 : (T.image Subtype.val).card = T.card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      have h2 : T.image Subtype.val ⊆
          Fintype.piFinset fun _ : Fin d => Finset.Icc (-(2 * r : ℤ)) (2 * r) := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
        exact (Finset.mem_filter.1 ((hTmem x).1 hx)).1
      have h3 := Finset.card_le_card h2
      rw [h1, Fintype.card_piFinset] at h3
      simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h3
      have h4 : ((2 * r : ℤ) + 1 - -(2 * r : ℤ)).toNat = 4 * r + 1 := by omega
      rwa [h4] at h3
    have hE1 : E.card ≤ T.card * (2 * d) := by
      have hsub : E ⊆ T.biUnion fun x =>
          ((componentGraph Cl).neighborFinset x).image (fun y => (x, y)) := by
        intro e he
        obtain ⟨hadj, h1, _⟩ := (hEmem e).1 he
        refine Finset.mem_biUnion.2 ⟨e.1, (hTmem _).2 h1, Finset.mem_image.2 ⟨e.2, ?_, rfl⟩⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact hadj
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _ fun x _ => ?_)
      refine Finset.card_image_le.trans ?_
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact componentGraph_degree_le Cl x
    have h5 : E.card ≤ (5 * r) ^ d * (2 * d) := by
      refine hE1.trans (Nat.mul_le_mul_right _ (hcardT.trans ?_))
      exact Nat.pow_le_pow_left (by omega) d
    exact_mod_cast h5
  -- the gradient of the profile at the box and at the edge
  have hswap : ∀ e ∈ E, (∑ k, (G (idx e.1.val) k - H e k) * (Φ k e.2 - Φ k e.1)) ^ 2
      ≤ (B * norm2 α / ((r : ℝ) ^ d * s)) ^ 2 := by
    intro e he
    obtain ⟨hadj, h1, h2⟩ := (hEmem e).1 he
    set m := idx e.1.val with hm
    have hYr := hYfar m e.1.val hm.symm h1
    have hbx := hbox m e.1.val hm.symm
    have hdist : norm2 ((fun k => (re e.1.val k + re e.2.val k) / 2) - Y m) ≤ d * (l : ℝ) := by
      refine norm2_le_mul hd1 _ hl0.le fun i => ?_
      have h3 := abs_le.1 (adj_coord_le hadj i)
      have h4 := hbx i
      have h5 : |(e.1.val i - l * m i) + (e.2.val i - l * m i)| ≤ 2 * (l : ℤ) := by
        rw [abs_le]
        omega
      have h6 : |((e.1.val i : ℝ) - l * m i) + ((e.2.val i : ℝ) - l * m i)| ≤ 2 * (l : ℝ) := by
        exact_mod_cast h5
      have e6 : ((fun k => (re e.1.val k + re e.2.val k) / 2) - Y m) i
          = (((e.1.val i : ℝ) - l * m i) + ((e.2.val i : ℝ) - l * m i)) / 2 := by
        simp only [Pi.sub_apply, re, hY]
        ring
      rw [e6, abs_div, abs_two]
      linarith
    have hY1 : 1 ≤ norm2 (Y m) := by
      have : (48 : ℝ) ≤ r := le_trans (by
        have : (1 : ℝ) ≤ l := by exact_mod_cast hl1
        linarith) h48l
      linarith
    have hclose : norm2 ((fun k => (re e.1.val k + re e.2.val k) / 2) - Y m) ≤ norm2 (Y m) / 4 := by
      have h7 : (d : ℝ) * (l : ℝ) ≤ r / 8 := by
        have : 0 ≤ (d : ℝ) * l := by positivity
        linarith
      linarith
    have hG2 := (hK α (Y m) _ hY1 hclose).2.1
    have hYpos : 0 < norm2 (Y m) := by linarith
    have h4r : ∀ x : Vertex d, x ∈ S → x ∈ cube (0 : Vertex d) (4 * r) := by
      intro x hx i
      have h8 := ((hSmem x).1 hx).1 i
      simp only [Pi.zero_apply, sub_zero, Nat.cast_mul, Nat.cast_ofNat] at h8 ⊢
      omega
    have hk : ∀ k : Fin d, |(G m k - H e k) * (Φ k e.2 - Φ k e.1)| ≤
        K * norm2 α * (d * (2 * s ^ 18)) / ((r : ℝ) / 2) ^ (d + 1) * (C₀ * s) := by
      intro k
      rw [abs_mul]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
      · rw [abs_sub_comm]
        refine (hG2 k).trans ?_
        have h9 : norm2 ((fun k => (re e.1.val k + re e.2.val k) / 2) - Y m) ≤ d * (2 * s ^ 18) :=
          hdist.trans (mul_le_mul_of_nonneg_left hlle (by positivity))
        have h10 : ((r : ℝ) / 2) ^ (d + 1) ≤ norm2 (Y m) ^ (d + 1) :=
          pow_le_pow_left₀ (by positivity) hYr _
        gcongr
      · refine (hstep k e.1 e.2 hadj (h4r _ h1) (h4r _ h2)).trans ?_
        rw [← hsdef]
    have h11 : |∑ k, (G m k - H e k) * (Φ k e.2 - Φ k e.1)| ≤ B * norm2 α / ((r : ℝ) ^ d * s) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hk k).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine le_of_eq ?_
      rw [hBdef, div_pow, pow_succ (r : ℝ), pow_succ (2 : ℝ), ← hs20]
      field_simp
      ring
    have h12 := abs_le.1 h11
    exact sq_le_sq' h12.1 h12.2
  -- assembly
  have hfin : twoScaleError Cl Φ w c α r
      = (r : ℝ) ^ (2 * d) * ∑ e ∈ E, ((w e.2 - w e.1) - ∑ k, (Φ k e.2 - Φ k e.1) * H e k) ^ 2 := by
    unfold twoScaleError
    have hset : {e : Cl × Cl | (openGraph ω).Adj e.1.val e.2.val ∧
        e.1.val ∈ cube (0 : Vertex d) (2 * r) \ cube 0 r ∧
        e.2.val ∈ cube (0 : Vertex d) (2 * r) \ cube 0 r} = (E : Set (Cl × Cl)) := by
      ext e
      simp only [Set.mem_setOf_eq, Finset.mem_coe, hEmem, hSmem]
    rw [hset, finsum_mem_coe_finset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [hH]
    rw [two_mul, pow_add]
    ring
  rw [hfin]
  have hrpow : (r : ℝ) ^ ((d : ℝ) - 1 / 10) = (r : ℝ) ^ d / s ^ 2 := by
    rw [show (d : ℝ) - 1 / 10 = (d : ℝ) - ((2 : ℕ) : ℝ) / 20 by push_cast; ring,
      Real.rpow_sub hr0, hspow, Real.rpow_natCast]
  rw [hrpow]
  set P : ℝ := 8 * d / (l : ℝ) ^ 2 * ((7 * (l : ℝ)) ^ d * M ^ 2) with hPdef
  have hP0 : 0 ≤ P := by rw [hPdef]; positivity
  have hDv : ∑ e ∈ E, ((w e.2 - w e.1) - ∑ k, G (idx e.1.val) k * (Φ k e.2 - Φ k e.1)) ^ 2
      ≤ (7 * (r : ℝ) / l) ^ d * (2 * P) := by
    have hmaps : ∀ e ∈ E, idx e.1.val ∈ Ms := by
      intro e he
      obtain ⟨_, h1, _⟩ := (hEmem e).1 he
      exact Finset.mem_image.2 ⟨e.1, (hTmem _).2 h1, rfl⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine (Finset.sum_le_sum (g := fun _ => 2 * P) fun m hm => ?_).trans ?_
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun e he => ?_)) (hbox_energy m hm)
      rw [(Finset.mem_filter.1 he).2]
    · rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcardM (by positivity)
  have hsw : ∑ e ∈ E, (∑ k, (G (idx e.1.val) k - H e k) * (Φ k e.2 - Φ k e.1)) ^ 2
      ≤ (5 * (r : ℝ)) ^ d * (2 * d) * (B * norm2 α / ((r : ℝ) ^ d * s)) ^ 2 := by
    refine (Finset.sum_le_sum hswap).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcardE (sq_nonneg _)
  have hsplit : ∑ e ∈ E, ((w e.2 - w e.1) - ∑ k, (Φ k e.2 - Φ k e.1) * H e k) ^ 2
      ≤ 2 * ((7 * (r : ℝ) / l) ^ d * (2 * P))
        + 2 * ((5 * (r : ℝ)) ^ d * (2 * d) * (B * norm2 α / ((r : ℝ) ^ d * s)) ^ 2) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hDv (by norm_num : (0 : ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hsw (by norm_num : (0 : ℝ) ≤ 2)))
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    have e1 : (w e.2 - w e.1) - ∑ k, (Φ k e.2 - Φ k e.1) * H e k
        = ((w e.2 - w e.1) - ∑ k, G (idx e.1.val) k * (Φ k e.2 - Φ k e.1))
          + ∑ k, (G (idx e.1.val) k - H e k) * (Φ k e.2 - Φ k e.1) := by
      have : ∑ k, (Φ k e.2 - Φ k e.1) * H e k
          = (∑ k, G (idx e.1.val) k * (Φ k e.2 - Φ k e.1))
            - ∑ k, (G (idx e.1.val) k - H e k) * (Φ k e.2 - Φ k e.1) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [this]
      ring
    rw [e1]
    nlinarith only [sq_nonneg (((w e.2 - w e.1) - ∑ k, G (idx e.1.val) k * (Φ k e.2 - Φ k e.1))
      - ∑ k, (G (idx e.1.val) k - H e k) * (Φ k e.2 - Φ k e.1))]
  -- the powers
  have hmain : (7 * (r : ℝ) / l) ^ d * (2 * P) ≤
      32 * d * 49 ^ d * A ^ 2 * (1 + norm2 α ^ 2) / ((r : ℝ) ^ d * s ^ 2) := by
    have e1 : (7 * (r : ℝ) / l) ^ d * (2 * P)
        = 16 * d * 49 ^ d * (r : ℝ) ^ d * M ^ 2 / (l : ℝ) ^ 2 := by
      have h49 : (49 : ℝ) ^ d = 7 ^ d * 7 ^ d := by
        rw [← mul_pow]
        norm_num
      rw [hPdef, div_pow, mul_pow, mul_pow, h49]
      field_simp
      ring
    have h1 : (1 + norm2 α) ^ 2 ≤ 2 * (1 + norm2 α ^ 2) := by
      nlinarith [sq_nonneg (1 - norm2 α)]
    have h2 : M ^ 2 ≤ 2 * A ^ 2 * (1 + norm2 α ^ 2) * s ^ 32 / (r : ℝ) ^ (2 * d) := by
      have e2 : M ^ 2 = A ^ 2 * (1 + norm2 α) ^ 2 * s ^ 32 / (r : ℝ) ^ (2 * d) := by
        rw [hMdef]
        ring
      rw [e2]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg A)
      linarith
    have h3 : (s ^ 18) ^ 2 ≤ (l : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hlge 2
    rw [e1]
    refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h2 (by positivity))
      (by positivity) h3).trans ?_
    have e3 : 16 * d * 49 ^ d * (r : ℝ) ^ d *
        (2 * A ^ 2 * (1 + norm2 α ^ 2) * s ^ 32 / (r : ℝ) ^ (2 * d)) / (s ^ 18) ^ 2
        = 32 * d * 49 ^ d * A ^ 2 * (1 + norm2 α ^ 2) / ((r : ℝ) ^ d * s ^ 4) := by
      rw [two_mul d, pow_add]
      field_simp
      ring
    rw [e3]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs1 (by norm_num)) hrd.le
  have hsecond : (5 * (r : ℝ)) ^ d * (2 * d) * (B * norm2 α / ((r : ℝ) ^ d * s)) ^ 2
      ≤ 2 * d * 5 ^ d * B ^ 2 * (1 + norm2 α ^ 2) / ((r : ℝ) ^ d * s ^ 2) := by
    have e1 : (5 * (r : ℝ)) ^ d * (2 * d) * (B * norm2 α / ((r : ℝ) ^ d * s)) ^ 2
        = 2 * d * 5 ^ d * B ^ 2 * norm2 α ^ 2 / ((r : ℝ) ^ d * s ^ 2) := by
      rw [mul_pow]
      field_simp
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have htot := hsplit.trans (add_le_add (mul_le_mul_of_nonneg_left hmain (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hsecond (by norm_num : (0 : ℝ) ≤ 2)))
  refine (mul_le_mul_of_nonneg_left htot (by positivity)).trans (le_of_eq ?_)
  rw [two_mul d, pow_add]
  field_simp
  ring

end IntegerRigidity.CutR
