/-
`AnnulusConnected`, a part of the density piece: the crossing clusters of all cubes of radius
`K / 8` in the annulus between `Q_K` and `Q_{4K}` are joined inside the annulus. It is a
deterministic statement about a well-connected cube. The result is about Problem 1.4.

Route: two centres at distance one share a cube of radius `K / 8 - 1`, whose crossing cluster is
joined to both crossing clusters; the set of centres is connected by unit steps since `d ≥ 2`.
-/
import IntegerRigidity.CutD

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter

namespace IntegerRigidity.CutD

open LatticeProb.Percolation Rigidity.External Rigidity.Proofs.S6.SingleExit

namespace Annulus

variable {d : ℕ} {ω : Configuration d}

/-- Cubes of radius `K / 8` or `K / 8 - 1` with centre in `Q_{4K}` are good, for `K ≥ 144`. -/
lemma good_of_wellConnected (hd : 2 ≤ d) {K : ℕ} (hK : 144 ≤ K)
    (hω : IsWellConnected ω 0 (4 * K)) {z : Vertex d} (hz : ∀ i, |z i| ≤ 4 * (K : ℤ))
    {M : ℕ} (hM1 : K / 8 - 1 ≤ M) (hM2 : M ≤ K / 8) : IsGoodSubcube ω z M := by
  apply hω.2.2 z M
  · have h1 : (1 : ℝ) ≤ ((4 * K : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * K)
    have he : (1 : ℝ) / (10 * (d : ℝ)) ^ 2 ≤ 1 / 2 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      apply one_div_le_one_div_of_le (by norm_num)
      nlinarith
    have h2 := Real.rpow_le_rpow_of_exponent_le h1 he
    rw [← Real.sqrt_eq_rpow] at h2
    have h3 : Real.sqrt ((4 * K : ℕ) : ℝ) = 2 * Real.sqrt K := by
      push_cast
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h4 : Real.sqrt K ≤ (M : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      have : K ≤ M ^ 2 := by
        have h12 : K ≤ 12 * M := by omega
        have : 12 ≤ M := by omega
        nlinarith
      exact_mod_cast this
    linarith
  · have : 10 * M ≤ 4 * K := by omega
    have h' : (10 : ℝ) * M ≤ ((4 * K : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  · refine ⟨z, fun i => by simp, fun i => ?_⟩
    simpa using hz i

/-- The centres of the cubes of radius `K / 8` in the annulus. -/
def InShell (K : ℕ) (z : Vertex d) : Prop :=
  (∀ i, |z i| ≤ 4 * (K : ℤ) - (K / 8 : ℕ)) ∧ ∃ i, (K : ℤ) + (K / 8 : ℕ) ≤ |z i|

lemma InShell.abs_le_four {K : ℕ} {z : Vertex d} (hz : InShell K z) (i : Fin d) :
    |z i| ≤ 4 * (K : ℤ) := by
  have := hz.1 i
  omega

lemma inShell_of_supNorm {K : ℕ} (hK : 1 ≤ K) {z : Vertex d} (h1 : K + K / 8 ≤ supNorm z)
    (h2 : supNorm z + K / 8 ≤ 4 * K) : InShell K z := by
  constructor
  · intro i
    have h3 : (z i).natAbs ≤ supNorm z :=
      Finset.le_sup (f := fun i => (z i).natAbs) (Finset.mem_univ i)
    rw [Int.abs_eq_natAbs]
    omega
  · have h0 : (⊥ : ℕ) < K + K / 8 := by
      rw [Nat.bot_eq_zero]
      omega
    obtain ⟨i, -, hi⟩ := (Finset.le_sup_iff h0).1 h1
    refine ⟨i, ?_⟩
    rw [Int.abs_eq_natAbs]
    omega

lemma supNorm_of_inShell {K : ℕ} {z : Vertex d} (hz : InShell K z) :
    K + K / 8 ≤ supNorm z ∧ supNorm z + K / 8 ≤ 4 * K := by
  constructor
  · obtain ⟨i, hi⟩ := hz.2
    have h3 : (z i).natAbs ≤ supNorm z :=
      Finset.le_sup (f := fun i => (z i).natAbs) (Finset.mem_univ i)
    rw [Int.abs_eq_natAbs] at hi
    omega
  · have h3 : supNorm z ≤ 4 * K - K / 8 := by
      refine Finset.sup_le fun i _ => ?_
      have := hz.1 i
      rw [Int.abs_eq_natAbs] at this
      omega
    omega

lemma subset_annulus {K : ℕ} {z : Vertex d} (hz : InShell K z) :
    cubeAt z (K / 8) ⊆ annulus d K := by
  intro y hy
  refine ⟨fun i => ?_, fun h => ?_⟩
  · have h1 := hy i
    have h2 := hz.1 i
    rw [abs_le] at h1 h2 ⊢
    simp only [Pi.zero_apply]
    omega
  · obtain ⟨i, hi⟩ := hz.2
    have h1 := hy i
    have h2 := h i
    rw [abs_le] at h1
    rw [abs_lt] at h2
    rw [le_abs] at hi
    simp only [Pi.zero_apply] at h2
    omega

/-- The crossing clusters of the cubes about `z` and `z'` are joined inside the annulus. -/
def CubesJoined (ω : Configuration d) (K : ℕ) (z z' : Vertex d) : Prop :=
  ∀ y ∈ goodCluster ω z (K / 8), ∀ y' ∈ goodCluster ω z' (K / 8),
    (openIn ω (annulus d K)).Reachable y y'

lemma CubesJoined.symm {K : ℕ} {z z' : Vertex d} (h : CubesJoined ω K z z') : CubesJoined ω K z' z :=
  fun y hy y' hy' => (h y' hy' y hy).symm

lemma CubesJoined.trans (hd : 2 ≤ d) {K : ℕ} (hK : 144 ≤ K) (hω : IsWellConnected ω 0 (4 * K))
    {z w z' : Vertex d} (hw : InShell K w) (h1 : CubesJoined ω K z w) (h2 : CubesJoined ω K w z') :
    CubesJoined ω K z z' := by
  haveI : NeZero d := ⟨by omega⟩
  have hg := good_of_wellConnected hd hK hω hw.abs_le_four (M := K / 8) (by omega) le_rfl
  obtain ⟨a, ha⟩ := goodCluster_nonempty hg
  exact fun y hy y' hy' => (h1 y hy a ha).trans (h2 a ha y' hy')

lemma joined_of_near (hd : 2 ≤ d) {K : ℕ} (hK : 144 ≤ K) (hω : IsWellConnected ω 0 (4 * K))
    {z z' : Vertex d} (hz : InShell K z) (hz' : InShell K z') (hn : ∀ i, |z' i - z i| ≤ 1) :
    CubesJoined ω K z z' := by
  haveI : NeZero d := ⟨by omega⟩
  intro y hy y' hy'
  have hg := good_of_wellConnected hd hK hω hz.abs_le_four (M := K / 8) (by omega) le_rfl
  have hg' := good_of_wellConnected hd hK hω hz'.abs_le_four (M := K / 8) (by omega) le_rfl
  have hs := good_of_wellConnected hd hK hω hz.abs_le_four (M := K / 8 - 1) le_rfl (by omega)
  have hsub : cubeAt z (K / 8 - 1) ⊆ cubeAt z (K / 8) := by
    refine cubeAt_subset_cubeAt fun i => ?_
    simp only [sub_self, abs_zero]
    omega
  have hsub' : cubeAt z (K / 8 - 1) ⊆ cubeAt z' (K / 8) := by
    refine cubeAt_subset_cubeAt fun i => ?_
    have := hn i
    rw [abs_sub_comm] at this
    omega
  have hM : ((K / 8 : ℕ) : ℝ) / 100 ≤ 2 * ((K / 8 - 1 : ℕ) : ℝ) := by
    have h1 : ((K / 8 : ℕ) : ℝ) ≤ 200 * ((K / 8 - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : K / 8 ≤ 200 * (K / 8 - 1))
    linarith
  obtain ⟨a, ha⟩ := goodCluster_nonempty hs
  have r := reachable_goodCluster_of_subset hg hs hsub hM ha hy
  have r' := reachable_goodCluster_of_subset hg' hs hsub' hM ha hy'
  exact (r.mono (openIn_mono (subset_annulus hz))).symm.trans
    (r'.mono (openIn_mono (subset_annulus hz')))

/-- One coordinate can be moved freely while another one keeps the centre away from `Q_K`. -/
lemma joined_update (hd : 2 ≤ d) {K : ℕ} (hK : 144 ≤ K) (hω : IsWellConnected ω 0 (4 * K))
    {i j : Fin d} (hij : j ≠ i) {v : ℤ} (hv : |v| ≤ 4 * (K : ℤ) - (K / 8 : ℕ)) :
    ∀ (n : ℕ) (z : Vertex d), InShell K z → (K : ℤ) + (K / 8 : ℕ) ≤ |z j| →
      (v - z i).natAbs = n →
      InShell K (Function.update z i v) ∧ CubesJoined ω K z (Function.update z i v) := by
  intro n
  induction n with
  | zero =>
    intro z hz _ hn
    have hvz : v = z i := by omega
    rw [hvz, Function.update_eq_self]
    exact ⟨hz, joined_of_near hd hK hω hz hz (fun k => by simp)⟩
  | succ n ih =>
    intro z hz hj hn
    set w : ℤ := if z i < v then z i + 1 else z i - 1 with hw
    have hwb : |w| ≤ 4 * (K : ℤ) - (K / 8 : ℕ) := by
      have h1 := hz.1 i
      rw [abs_le] at h1 hv ⊢
      rw [hw]
      split_ifs <;> omega
    have hj1 : Function.update z i w j = z j := Function.update_of_ne hij _ _
    have hz1 : InShell K (Function.update z i w) := by
      refine ⟨fun k => ?_, ⟨j, by rw [hj1]; exact hj⟩⟩
      by_cases hk : k = i
      · subst hk
        rw [Function.update_self]
        exact hwb
      · rw [Function.update_of_ne hk]
        exact hz.1 k
    have hstep : CubesJoined ω K z (Function.update z i w) := by
      refine joined_of_near hd hK hω hz hz1 fun k => ?_
      by_cases hk : k = i
      · subst hk
        rw [Function.update_self, hw, abs_le]
        split_ifs <;> omega
      · rw [Function.update_of_ne hk]
        simp
    have hn1 : (v - Function.update z i w i).natAbs = n := by
      rw [Function.update_self, hw]
      split_ifs <;> omega
    obtain ⟨h1, h2⟩ := ih (Function.update z i w) hz1 (by rw [hj1]; exact hj) hn1
    rw [Function.update_idem] at h1 h2
    exact ⟨h1, CubesJoined.trans hd hK hω hz1 hstep h2⟩

/-- Every centre is joined to the centre `(K + K / 8) e_{i₀}`. -/
lemma joined_base (hd : 2 ≤ d) {K : ℕ} (hK : 144 ≤ K) (hω : IsWellConnected ω 0 (4 * K))
    (i₀ : Fin d) {z : Vertex d} (hz : InShell K z) :
    InShell K (Pi.single i₀ ((K : ℤ) + (K / 8 : ℕ)) : Vertex d) ∧
      CubesJoined ω K z (Pi.single i₀ ((K : ℤ) + (K / 8 : ℕ))) := by
  set a : ℤ := (K : ℤ) + (K / 8 : ℕ) with ha
  have haa : |a| = a := abs_of_nonneg (by omega)
  have hab : |a| ≤ 4 * (K : ℤ) - (K / 8 : ℕ) := by
    rw [haa]
    omega
  have h0b : |(0 : ℤ)| ≤ 4 * (K : ℤ) - (K / 8 : ℕ) := by
    rw [abs_zero]
    omega
  obtain ⟨i, hi⟩ := hz.2
  obtain ⟨j, hji⟩ : ∃ j : Fin d, j ≠ i := by
    by_cases h : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h⟩
  -- first put the value `a` into the coordinate `j`
  obtain ⟨hs1, hj1⟩ := joined_update hd hK hω (i := j) (j := i) hji.symm hab _ z hz hi rfl
  set z1 := Function.update z j a with hz1def
  have hz1j : z1 j = a := Function.update_self _ _ _
  -- then set the other coordinates to zero
  have hzero : ∀ s : Finset (Fin d), j ∉ s →
      InShell K (fun k => if k ∈ s then 0 else z1 k) ∧
        CubesJoined ω K z (fun k => if k ∈ s then 0 else z1 k) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro _
      simp only [Finset.notMem_empty, if_false]
      exact ⟨hs1, hj1⟩
    | insert k s hk ih =>
      intro hjs
      rw [Finset.mem_insert, not_or] at hjs
      obtain ⟨h1, h2⟩ := ih hjs.2
      have hfj : a ≤ |(fun m => if m ∈ s then (0 : ℤ) else z1 m) j| := by
        simp only [if_neg hjs.2, hz1j, haa, le_refl]
      obtain ⟨h3, h4⟩ := joined_update hd hK hω (i := k) (j := j) hjs.1 h0b _ _ h1 hfj rfl
      have he : Function.update (fun m => if m ∈ s then (0 : ℤ) else z1 m) k 0
          = fun m => if m ∈ insert k s then 0 else z1 m := by
        funext m
        by_cases hm : m = k
        · subst hm
          rw [Function.update_self, if_pos (Finset.mem_insert_self _ _)]
        · rw [Function.update_of_ne hm]
          simp only [Finset.mem_insert, hm, false_or]
      rw [he] at h3 h4
      exact ⟨h3, CubesJoined.trans hd hK hω h1 h2 h4⟩
  have hsingle : (fun k => if k ∈ Finset.univ.erase j then (0 : ℤ) else z1 k)
      = (Pi.single j a : Vertex d) := by
    funext k
    by_cases hk : k = j
    · subst hk
      simp [hz1j]
    · simp [hk]
  obtain ⟨h5, h6⟩ := hzero (Finset.univ.erase j) (Finset.notMem_erase _ _)
  rw [hsingle] at h5 h6
  by_cases hj0 : j = i₀
  · subst hj0
    exact ⟨h5, h6⟩
  -- move the value `a` from the coordinate `j` to the coordinate `i₀`
  have hf1 : a ≤ |(Pi.single j a : Vertex d) j| := by rw [Pi.single_eq_same, haa]
  obtain ⟨h7, h8⟩ := joined_update hd hK hω (i := i₀) (j := j) hj0 hab _ _ h5 hf1 rfl
  set z2 := Function.update (Pi.single j a : Vertex d) i₀ a with hz2
  have hf2 : a ≤ |z2 i₀| := by rw [hz2, Function.update_self, haa]
  obtain ⟨h9, h10⟩ := joined_update hd hK hω (i := j) (j := i₀) (Ne.symm hj0) h0b _ _ h7 hf2 rfl
  have he : Function.update z2 j 0 = (Pi.single i₀ a : Vertex d) := by
    funext k
    by_cases hkj : k = j
    · subst hkj
      rw [Function.update_self, Pi.single_eq_of_ne hj0]
    · rw [Function.update_of_ne hkj, hz2]
      by_cases hk0 : k = i₀
      · subst hk0
        rw [Function.update_self, Pi.single_eq_same]
      · rw [Function.update_of_ne hk0, Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne hk0]
  rw [he] at h9 h10
  exact ⟨h9, CubesJoined.trans hd hK hω h7 (CubesJoined.trans hd hK hω h5 h6 h8) h10⟩

end Annulus

open Annulus in
theorem annulusConnected_holds : AnnulusConnected := by
  intro d hd
  filter_upwards [eventually_ge_atTop 144] with K hK ω hω z z' h1 h2 h3 h4
  have hz := inShell_of_supNorm (by omega) h1 h2
  have hz' := inShell_of_supNorm (by omega) h3 h4
  obtain ⟨hb, hj⟩ := joined_base hd hK hω ⟨0, by omega⟩ hz
  obtain ⟨-, hj'⟩ := joined_base hd hK hω ⟨0, by omega⟩ hz'
  exact CubesJoined.trans hd hK hω hb hj hj'.symm

end IntegerRigidity.CutD
