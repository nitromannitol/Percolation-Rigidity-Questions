/-
Rb2: the difference between a corrected plane and a local coordinate is harmonic on the cluster
points inside the cube, so the maximum principle bounds its oscillation by the oscillation of the
corrector, and the Caccioppoli inequality turns this into an energy bound in the half cube.
-/
import IntegerRigidity.LocalCoordinates
import PercolationClusterHomogenization.Proofs.Cluster.Caccioppoli

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntegerRigidity.CutR

open LatticeProb LatticeProb.Percolation Rigidity.Proofs.Cluster

variable {d : ℕ} {ω : Configuration d} {y : Vertex d} {R : ℕ}

/-- A walk which leaves the interior passes a face point, staying in the cube up to there. -/
lemma rb_exit {v w : Vertex d} (p : (openGraph ω).Walk v w) (hv : v ∈ cube y R)
    (hw : w ∉ innerCube y R) :
    ∃ z ∈ cube y R, z ∉ innerCube y R ∧
      ∃ q : (openGraph ω).Walk v z, ∀ u ∈ q.support, u ∈ cube y R := by
  induction p with
  | @nil v =>
    refine ⟨v, hv, hw, SimpleGraph.Walk.nil, fun u hu => ?_⟩
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
    exact hu ▸ hv
  | @cons v u w h p ih =>
    by_cases hvi : v ∈ innerCube y R
    · obtain ⟨z, hz, hzi, q, hq⟩ := ih (rb_nbr_mem h hvi) hw
      refine ⟨z, hz, hzi, SimpleGraph.Walk.cons h q, fun a ha => ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact hv
      · exact hq a ha
    · refine ⟨v, hv, hvi, SimpleGraph.Walk.nil, fun a ha => ?_⟩
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at ha
      exact ha ▸ hv

/-- Maximum principle: the largest value on the cluster points of the cube is taken at a face
point. -/
lemma rb_max (C : OpenComponent ω) (f : Vertex d → ℝ)
    (hharm : ∀ v ∈ C.supp, v ∈ innerCube y R → openLaplacian ω f v = 0) (m : Vertex d)
    (hmax : ∀ v ∈ cube y R, v ∈ C.supp → f v ≤ f m) {v w : Vertex d}
    (p : (openGraph ω).Walk v w) (hv : v ∈ cube y R) (hvC : v ∈ C.supp) (hfv : f v = f m)
    (hw : w ∉ innerCube y R) :
    ∃ z ∈ cube y R, z ∉ innerCube y R ∧ z ∈ C.supp ∧ f z = f m := by
  induction p with
  | @nil v => exact ⟨v, hv, hw, hvC, hfv⟩
  | @cons v u w h p ih =>
    by_cases hvi : v ∈ innerCube y R
    · have h0 := hharm v hvC hvi
      unfold openLaplacian at h0
      have hle : ∀ a ∈ (openGraph ω).neighborFinset v, f a - f v ≤ 0 := by
        intro a ha
        rw [SimpleGraph.mem_neighborFinset] at ha
        have := hmax a (rb_nbr_mem ha hvi) (C.mem_supp_of_adj_mem_supp hvC ha)
        linarith
      have hz := (Finset.sum_eq_zero_iff_of_nonpos hle).mp h0 u
        ((SimpleGraph.mem_neighborFinset _ _ _).mpr h)
      exact ih (rb_nbr_mem h hvi) (C.mem_supp_of_adj_mem_supp hvC h) (by linarith) hw
    · exact ⟨v, hv, hvi, hvC, hfv⟩

lemma rb_lap_component (C : OpenComponent ω) (U : Vertex d → ℝ) (x : C) :
    openLaplacian ω U x.val = componentLaplacian C (fun z => U z.val) x := by
  classical
  unfold openLaplacian componentLaplacian
  symm
  refine Finset.sum_bij (fun z _ => z.val) ?_ ?_ ?_ ?_
  · intro z hz
    rw [SimpleGraph.mem_neighborFinset] at hz ⊢
    exact hz
  · intro z _ z' _ h
    exact Subtype.ext h
  · intro a ha
    rw [SimpleGraph.mem_neighborFinset] at ha
    refine ⟨⟨a, C.mem_supp_of_adj_mem_supp x.2 ha⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact ha
  · intro z _
    rfl

theorem localApprox_holds : LocalApprox := by
  classical
  intro d hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨256 * d * 2 ^ d, by positivity, ?_⟩
  intro ω h
  have hCinf := uniqueInfiniteComponent_infinite h
  generalize uniqueInfiniteComponent h = C at hCinf ⊢
  intro Φ hΦ R hR M i φ hφ hosc S hS
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hRp : (R : ℝ) ^ ((d : ℝ) - 2) = (R : ℝ) ^ d / (R : ℝ) ^ 2 := by
    rw [Real.rpow_sub hR0, Real.rpow_natCast, Real.rpow_two]
  rcases S.eq_empty_or_nonempty with hSe | ⟨x0, hx0⟩
  · subst hSe
    rw [Finset.sum_empty]
    exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (Real.rpow_nonneg hR0.le _)
  have hsub : ∀ {v : Vertex d} (k : ℕ), k ≤ R → v ∈ cube (0 : Vertex d) k →
      v ∈ cube (0 : Vertex d) R := by
    intro v k hk hv j
    exact (hv j).trans (by exact_mod_cast hk)
  -- the extension of the plane and the difference
  set F : Vertex d → ℝ := fun v => if hv : v ∈ C.supp then Φ i ⟨v, hv⟩ else 0 with hF
  have hFC : ∀ z : C, F z.val = Φ i z := fun z => by
    have hz : z.val ∈ C.supp := z.2
    simp only [hF, dif_pos hz, Subtype.coe_eta]
  set f : Vertex d → ℝ := fun v => F v - φ v with hf
  have hlapf : ∀ (g : Vertex d → ℝ) (k : ℝ) (v : Vertex d),
      (∀ a, g a = f a - k) → openLaplacian ω g v = openLaplacian ω f v := by
    intro g k v hg
    unfold openLaplacian
    exact Finset.sum_congr rfl fun a _ => by rw [hg a, hg v]; ring
  -- cluster points of the cube belong to the boundary cluster
  have hout : ∀ v ∈ C.supp, ∃ w : Vertex d, w ∉ innerCube (0 : Vertex d) R ∧
      Nonempty ((openGraph ω).Walk v w) := by
    intro v hv
    obtain ⟨w, hw, hwQ⟩ := hCinf.exists_notMem_finset
      (rb_cube_finite (0 : Vertex d) R).toFinset
    refine ⟨w, fun hwi => hwQ ?_, C.reachable_of_mem_supp hv hw⟩
    exact (Set.Finite.mem_toFinset _).mpr (rb_inner_sub hwi)
  have hbc : ∀ v ∈ C.supp, v ∈ cube (0 : Vertex d) R → v ∈ boundaryCluster ω 0 R := by
    intro v hv hvQ
    obtain ⟨w, hwi, ⟨p⟩⟩ := hout v hv
    exact rb_exit p hvQ hwi
  have hharm : ∀ v ∈ C.supp, v ∈ innerCube (0 : Vertex d) R → openLaplacian ω f v = 0 := by
    intro v hv hvi
    have h1 : openLaplacian ω F v = 0 := by
      rw [rb_lap_component C F ⟨v, hv⟩, show (fun z : C => F z.val) = Φ i from funext hFC]
      exact (hΦ i).1.1 _
    have h2 : openLaplacian ω φ v = 0 := hφ.1 v (hbc v hv (rb_inner_sub hvi)) hvi
    have h3 : openLaplacian ω f v = openLaplacian ω F v - openLaplacian ω φ v := by
      unfold openLaplacian
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by simp only [hf]; ring
    rw [h3, h1, h2, sub_zero]
  -- the oscillation on the cube
  set W : Finset (Vertex d) := (rb_cube_finite (0 : Vertex d) R).toFinset.filter (· ∈ C.supp)
    with hW
  have hWm : ∀ v, v ∈ W ↔ v ∈ cube (0 : Vertex d) R ∧ v ∈ C.supp := fun v => by
    rw [hW, Finset.mem_filter, Set.Finite.mem_toFinset]
  have hx0R : x0.val ∈ cube (0 : Vertex d) R := hsub (R / 2) (by omega) (hS x0 hx0)
  have hx0W : x0.val ∈ W := (hWm _).mpr ⟨hx0R, x0.2⟩
  have hface : ∀ g : Vertex d → ℝ,
      (∀ v ∈ C.supp, v ∈ innerCube (0 : Vertex d) R → openLaplacian ω g v = 0) →
      ∃ z ∈ cube (0 : Vertex d) R, z ∉ innerCube (0 : Vertex d) R ∧ z ∈ C.supp ∧
        ∀ v ∈ W, g v ≤ g z := by
    intro g hg
    obtain ⟨m, hm, hmax⟩ := W.exists_max_image g ⟨_, hx0W⟩
    obtain ⟨hmQ, hmC⟩ := (hWm _).mp hm
    obtain ⟨w, hwi, ⟨p⟩⟩ := hout m hmC
    obtain ⟨z, hz, hzi, hzC, hgz⟩ := rb_max C g hg m
      (fun v hv hvC => hmax v ((hWm _).mpr ⟨hv, hvC⟩)) p hmQ hmC rfl hwi
    exact ⟨z, hz, hzi, hzC, fun v hv => (hmax v hv).trans_eq hgz.symm⟩
  have hfv : ∀ z ∈ cube (0 : Vertex d) R, z ∉ innerCube (0 : Vertex d) R → ∀ hz : z ∈ C.supp,
      f z = Φ i ⟨z, hz⟩ - (z i : ℝ) := by
    intro z hz hzi hzC
    have hzb : z ∈ boundaryCluster ω 0 R := by
      refine ⟨z, hz, hzi, SimpleGraph.Walk.nil, fun u hu => ?_⟩
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
      exact hu ▸ hz
    have h1 := hφ.2.1 z hzb hzi
    rw [Pi.zero_apply, Int.cast_zero, sub_zero] at h1
    simp only [hf, hF, dif_pos hzC, h1]
  have hbound : ∀ v ∈ W, |f v - f x0.val| ≤ M := by
    intro v hv
    obtain ⟨z1, hz1, hz1i, hz1C, h1⟩ := hface f hharm
    have hneg : ∀ v ∈ C.supp, v ∈ innerCube (0 : Vertex d) R →
        openLaplacian ω (fun a => -f a) v = 0 := by
      intro v hv hvi
      have e : openLaplacian ω (fun a => -f a) v = -openLaplacian ω f v := by
        unfold openLaplacian
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [e, hharm v hv hvi, neg_zero]
    obtain ⟨z2, hz2, hz2i, hz2C, h2⟩ := hface (fun a => -f a) hneg
    have hz : f z1 - f z2 ≤ M := by
      rw [hfv z1 hz1 hz1i hz1C, hfv z2 hz2 hz2i hz2C]
      exact (le_abs_self _).trans (hosc ⟨z1, hz1C⟩ ⟨z2, hz2C⟩ hz1 hz2)
    have h1v := h1 v hv
    have h1x := h1 x0.val hx0W
    have h2v := h2 v hv
    have h2x := h2 x0.val hx0W
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbound _ hx0W)
  set e : Vertex d → ℝ := fun v => f v - f x0.val with he
  -- the two finite sets
  set U : Finset (Vertex d) := W.filter (· ∈ cube (0 : Vertex d) (R - 1)) with hU
  set V : Finset (Vertex d) := W.filter (· ∈ cube (0 : Vertex d) (R / 2)) with hV
  have hUm : ∀ v, v ∈ U ↔ v ∈ cube (0 : Vertex d) (R - 1) ∧ v ∈ C.supp := by
    intro v
    rw [hU, Finset.mem_filter, hWm]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hsub _ (by omega) h.1, h.2⟩, h.1⟩⟩
  have hVm : ∀ v, v ∈ V ↔ v ∈ cube (0 : Vertex d) (R / 2) ∧ v ∈ C.supp := by
    intro v
    rw [hV, Finset.mem_filter, hWm]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hsub _ (by omega) h.1, h.2⟩, h.1⟩⟩
  have hVU : V ⊆ U := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := (hVm _).mp hv
    refine (hUm _).mpr ⟨fun j => (hv1 j).trans ?_, hv2⟩
    exact_mod_cast (show R / 2 ≤ R - 1 by omega)
  have hUinner : ∀ v ∈ U, v ∈ innerCube (0 : Vertex d) R := by
    intro v hv j
    have h1 : |v j - (0 : Vertex d) j| ≤ ((R - 1 : ℕ) : ℤ) := ((hUm _).mp hv).1 j
    omega
  have hcac := caccioppoli_cluster ω U V hVU (r := (R : ℝ) / 4) (by positivity) (by
    intro x hx z hz ⟨a, ha, haU⟩
    have haC : a ∈ C.supp := C.mem_supp_of_adj_mem_supp ((hUm _).mp hz).2 ha
    have haQ : a ∉ cube (0 : Vertex d) (R - 1) := fun h => haU ((hUm _).mpr ⟨h, haC⟩)
    obtain ⟨j, hj⟩ := not_forall.mp haQ
    have h1 := rb_nbr ha j
    have h2 : |x j - (0 : Vertex d) j| ≤ ((R / 2 : ℕ) : ℤ) := ((hVm _).mp hx).1 j
    have h3 : R - 1 - R / 2 ≤ (x j - z j).natAbs := by
      simp only [Pi.zero_apply, sub_zero] at h2 hj
      rw [abs_le] at h2 h1
      rw [abs_le] at hj
      omega
    have h4 : R ≤ 4 * supDist x z := by
      have h5 : (x j - z j).natAbs ≤ supDist x z :=
        Finset.le_sup (f := fun k => (x k - z k).natAbs) (Finset.mem_univ j)
      omega
    have h6 : (R : ℝ) ≤ 4 * (supDist x z : ℝ) := by exact_mod_cast h4
    linarith) e (by
    intro x hx _
    have hxC := ((hUm _).mp hx).2
    rw [hlapf e (f x0.val) x fun _ => rfl]
    exact hharm x hxC (hUinner x hx))
  -- size of the outer set
  have hUcard : (U.card : ℝ) ≤ 2 ^ d * (R : ℝ) ^ d := by
    have h1 : U ⊆ Fintype.piFinset fun _ : Fin d =>
        Finset.Icc (-((R - 1 : ℕ) : ℤ)) ((R - 1 : ℕ) : ℤ) := by
      intro v hv
      rw [Fintype.mem_piFinset]
      intro j
      have h2 : |v j - (0 : Vertex d) j| ≤ ((R - 1 : ℕ) : ℤ) := ((hUm _).mp hv).1 j
      rw [Pi.zero_apply, sub_zero, abs_le] at h2
      exact Finset.mem_Icc.mpr h2
    have h3 := Finset.card_le_card h1
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Int.card_Icc] at h3
    have h4 : (((R - 1 : ℕ) : ℤ) + 1 - -((R - 1 : ℕ) : ℤ)).toNat ≤ 2 * R := by omega
    have h5 : U.card ≤ (2 * R) ^ d := h3.trans (Nat.pow_le_pow_left h4 d)
    rw [← mul_pow]
    exact_mod_cast h5
  have hsq : ∑ x ∈ U.filter (fun x => ¬ (x ∈ V ∧
      ∀ a, (nearestNeighborGraph d).Adj x a → a ∈ V)), e x ^ 2 ≤ (U.card : ℝ) * M ^ 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => sq_nonneg _).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := (hUm _).mp hx
    have := hbound x ((hWm _).mpr ⟨hsub _ (by omega) hx1, hx2⟩)
    exact sq_le_sq' (abs_le.mp this).1 (abs_le.mp this).2
  -- the sum of the statement is at most twice the energy on the half cube
  have hsum : (∑ x ∈ S, ∑ z ∈ S, (if (openGraph ω).Adj x.val z.val then
        ((Φ i z - Φ i x) - (φ z.val - φ x.val)) ^ 2 else 0))
      ≤ 2 * ∑ x ∈ V, clusterGradSq ω U e x := by
    have h2 : 2 * ∑ x ∈ V, clusterGradSq ω U e x
        = ∑ x ∈ V, ∑ a ∈ ((openGraph ω).neighborFinset x).filter (· ∈ U), (e x - e a) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold clusterGradSq
      ring
    rw [h2]
    have hmem : ∀ x ∈ S, x.val ∈ V := fun x hx => (hVm _).mpr ⟨hS x hx, x.2⟩
    refine le_trans (Finset.sum_le_sum (g := fun x : C =>
      ∑ a ∈ ((openGraph ω).neighborFinset x.val).filter (· ∈ U), (e x.val - e a) ^ 2)
      fun x hx => ?_) ?_
    · rw [← Finset.sum_filter]
      have h3 : ∀ z ∈ S.filter (fun z => (openGraph ω).Adj x.val z.val),
          ((Φ i z - Φ i x) - (φ z.val - φ x.val)) ^ 2 = (e x.val - e z.val) ^ 2 := by
        intro z _
        simp only [he, hf, hFC]
        ring
      rw [Finset.sum_congr rfl h3,
        ← Finset.sum_image (g := fun z : C => z.val) (f := fun a => (e x.val - e a) ^ 2)
          Subtype.val_injective.injOn]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun _ _ _ => sq_nonneg _
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hz.2, hVU (hmem z hz.1)⟩
    · rw [← Finset.sum_image (g := fun x : C => x.val)
        (f := fun v => ∑ a ∈ ((openGraph ω).neighborFinset v).filter (· ∈ U), (e v - e a) ^ 2)
        Subtype.val_injective.injOn]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_)
        fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      exact hmem x hx
  rw [hRp]
  have h8 : 8 * (d : ℝ) / ((R : ℝ) / 4) ^ 2 = 128 * d / (R : ℝ) ^ 2 := by
    field_simp
    ring
  rw [h8] at hcac
  have h9 := hcac.trans (mul_le_mul_of_nonneg_left
    (hsq.trans (mul_le_mul_of_nonneg_right hUcard (sq_nonneg M))) (by positivity))
  refine hsum.trans ((mul_le_mul_of_nonneg_left h9 zero_le_two).trans_eq ?_)
  ring

end IntegerRigidity.CutR
