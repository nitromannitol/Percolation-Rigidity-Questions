/-
R2: the Green columns are symmetric up to a function of one variable.  In the plane this is the
library's symmetry of the normalised Green function.  In higher dimensions the columns tend to
zero, so each is close to the Green function of a large finite set, which is symmetric.
-/
import IntegerRigidity.CutR
import Rigidity.Proofs.Section5.GreenSymmetry
import Rigidity.Proofs.Assembly.ProvedCorrectorQuantitative

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace IntegerRigidity.CutR

open LatticeProb.Percolation Rigidity.External

/-- A box of lattice points is finite. -/
lemma cs_box_finite {d : ℕ} (R : ℕ) : {v : Vertex d | ∀ i, |v i| ≤ (R : ℤ)}.Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin d => Set.Icc (-(R : ℤ)) R)
    fun _ => Set.finite_Icc _ _).subset fun v hv i _ => ?_
  exact Set.mem_Icc.mpr (abs_le.mp (hv i))

section Finite

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- The sum of the differences to the neighbours. -/
def csLap (f : V → ℝ) (x : V) : ℝ := ∑ y ∈ G.neighborFinset x, (f y - f x)

lemma cs_lap_sub (f g : V → ℝ) (x : V) :
    csLap G (fun z => f z - g z) x = csLap G f x - csLap G g x := by
  unfold csLap
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- The maximum principle on a finite set from which one can walk out. -/
lemma cs_max (hG : G.Preconnected) (B : Finset V) (hout : ∃ z, z ∉ B) (h : V → ℝ)
    (hh : ∀ x ∈ B, csLap G h x = 0) (ε : ℝ) (hb : ∀ y, y ∉ B → h y ≤ ε) :
    ∀ x ∈ B, h x ≤ ε := by
  intro x hx
  obtain ⟨m, hm, hmax⟩ := B.exists_max_image h ⟨x, hx⟩
  refine (hmax x hx).trans ?_
  by_contra hcon
  have hlt : ε < h m := not_le.mp hcon
  have hstep : ∀ a b : V, G.Adj a b → a ∈ B → h a = h m → b ∈ B ∧ h b = h m := by
    intro a b hab ha ham
    have hle : ∀ y ∈ G.neighborFinset a, h y - h a ≤ 0 := by
      intro y _
      by_cases hy : y ∈ B
      · linarith [hmax y hy]
      · linarith [hb y hy]
    have h0 := (Finset.sum_eq_zero_iff_of_nonpos hle).mp (hh a ha) b
      ((G.mem_neighborFinset a b).mpr hab)
    have hbm : h b = h m := by linarith
    refine ⟨?_, hbm⟩
    by_contra hbB
    linarith [hb b hbB]
  obtain ⟨z, hz⟩ := hout
  obtain ⟨p⟩ := hG m z
  have hwalk : ∀ (a b : V) (p : G.Walk a b), a ∈ B → h a = h m → b ∈ B := by
    intro a b p
    induction p with
    | nil => exact fun ha _ => ha
    | cons hab _ ih =>
        intro ha ham
        obtain ⟨h1, h2⟩ := hstep _ _ hab ha ham
        exact ih h1 h2
  exact hz (hwalk m z p hm rfl)

/-- A finite set has a Green function with zero values outside. -/
lemma cs_green [DecidableEq V] (hG : G.Preconnected) (B : Finset V) (hout : ∃ z, z ∉ B) (a : V) :
    ∃ u : V → ℝ, (∀ x, x ∉ B → u x = 0) ∧ ∀ x ∈ B, csLap G u x = -(if x = a then 1 else 0) := by
  classical
  set ext : (B → ℝ) → V → ℝ := fun f x => if hx : x ∈ B then f ⟨x, hx⟩ else 0 with hext
  have hext0 : ∀ f x, x ∉ B → ext f x = 0 := fun f x hx => dif_neg hx
  set L : (B → ℝ) →ₗ[ℝ] (B → ℝ) :=
    { toFun := fun f x => csLap G (ext f) x.val
      map_add' := fun f g => by
        funext x
        have h1 : ext (f + g) = fun z => ext f z + ext g z := by
          funext z
          by_cases hz : z ∈ B
          · simp only [hext, dif_pos hz, Pi.add_apply]
          · simp only [hext0 _ _ hz, add_zero]
        simp only [csLap, h1, Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
      map_smul' := fun c f => by
        funext x
        have h1 : ext (c • f) = fun z => c * ext f z := by
          funext z
          by_cases hz : z ∈ B
          · simp only [hext, dif_pos hz, Pi.smul_apply, smul_eq_mul]
          · simp only [hext0 _ _ hz, mul_zero]
        simp only [csLap, h1, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring } with hL
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have hh : ∀ x ∈ B, csLap G (ext f) x = 0 := fun x hx => congrFun hf ⟨x, hx⟩
    have h1 := cs_max G hG B hout (ext f) hh 0 fun y hy => (hext0 f y hy).le
    have hneg : ∀ x ∈ B, csLap G (fun z => -ext f z) x = 0 := by
      intro x hx
      have e : csLap G (fun z => -ext f z) x = -csLap G (ext f) x := by
        unfold csLap
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [e, hh x hx, neg_zero]
    have h2 := cs_max G hG B hout _ hneg 0 fun y hy => by rw [hext0 f y hy, neg_zero]
    funext x
    have h3 := h1 x.val x.2
    have h4 := h2 x.val x.2
    have h5 : ext f x.val = f x := by simp only [hext, dif_pos x.2, Subtype.coe_eta]
    rw [Pi.zero_apply]
    linarith
  obtain ⟨f, hf⟩ := LinearMap.injective_iff_surjective.mp hinj
    fun x : B => -(if x.val = a then (1 : ℝ) else 0)
  exact ⟨ext f, hext0 f, fun x hx => congrFun hf ⟨x, hx⟩⟩

/-- Green's identity for two functions which vanish outside `B`. -/
lemma cs_recip [DecidableEq V] (B : Finset V) (u w : V → ℝ) (hu : ∀ x, x ∉ B → u x = 0)
    (hw : ∀ x, x ∉ B → w x = 0) : ∑ x ∈ B, (u x * csLap G w x - w x * csLap G u x) = 0 := by
  classical
  set T : V → V → ℝ := fun x y => if G.Adj x y then u x * w y - w x * u y else 0 with hT
  have h1 : ∀ x ∈ B, u x * csLap G w x - w x * csLap G u x = ∑ y ∈ B, T x y := by
    intro x _
    have h2 : u x * csLap G w x - w x * csLap G u x
        = ∑ y ∈ G.neighborFinset x, (u x * w y - w x * u y) := by
      unfold csLap
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    have h3 : ∑ y ∈ G.neighborFinset x, (u x * w y - w x * u y)
        = ∑ y ∈ G.neighborFinset x ∩ B, (u x * w y - w x * u y) := by
      refine (Finset.sum_subset Finset.inter_subset_left fun y hy hyB => ?_).symm
      have hyB' : y ∉ B := fun h => hyB (Finset.mem_inter.mpr ⟨hy, h⟩)
      rw [hw y hyB', hu y hyB', mul_zero, mul_zero, sub_zero]
    have h4 : G.neighborFinset x ∩ B = B.filter (G.Adj x) := by
      ext y
      rw [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset, and_comm]
    rw [h2, h3, h4, Finset.sum_filter]
  rw [Finset.sum_congr rfl h1]
  have hanti : ∀ x y, T y x = -T x y := by
    intro x y
    simp only [hT, G.adj_comm y x]
    split
    · ring
    · rw [neg_zero]
  have h5 : ∑ x ∈ B, ∑ y ∈ B, T x y = -∑ x ∈ B, ∑ y ∈ B, T x y := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => hanti x y
  linarith

/-- Columns which are small outside every large finite set are symmetric. -/
lemma cs_symm [DecidableEq V] [Infinite V] (hG : G.Preconnected) (a b : V) (ga gb : V → ℝ)
    (ha : ∀ x, csLap G ga x = -(if x = a then 1 else 0))
    (hb : ∀ x, csLap G gb x = -(if x = b then 1 else 0))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ F : Finset V, ∀ x, x ∉ F → |ga x| ≤ ε ∧ |gb x| ≤ ε) :
    ga b = gb a := by
  refine eq_of_forall_dist_le fun η hη => ?_
  obtain ⟨F, hF⟩ := hsmall (η / 2) (half_pos hη)
  set B : Finset V := insert a (insert b F) with hB
  have haB : a ∈ B := Finset.mem_insert_self _ _
  have hbB : b ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hout : ∃ z, z ∉ B := Infinite.exists_notMem_finset B
  have hclose : ∀ (c : V) (g u : V → ℝ), (∀ x, csLap G g x = -(if x = c then 1 else 0)) →
      (∀ x, x ∉ F → |g x| ≤ η / 2) → (∀ x, x ∉ B → u x = 0) →
      (∀ x ∈ B, csLap G u x = -(if x = c then 1 else 0)) → ∀ x ∈ B, |g x - u x| ≤ η / 2 := by
    intro c g u hg hgs hu0 hu x hx
    have hout' : ∀ y, y ∉ B → |g y - u y| ≤ η / 2 := by
      intro y hy
      rw [hu0 y hy, sub_zero]
      exact hgs y fun h => hy (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have h1 := cs_max G hG B hout (fun z => g z - u z)
      (fun z hz => by rw [cs_lap_sub, hg z, hu z hz, sub_self]) (η / 2)
      (fun y hy => (abs_le.mp (hout' y hy)).2) x hx
    have h2 := cs_max G hG B hout (fun z => u z - g z)
      (fun z hz => by rw [cs_lap_sub, hg z, hu z hz, sub_self]) (η / 2)
      (fun y hy => by linarith [(abs_le.mp (hout' y hy)).1]) x hx
    rw [abs_le]
    exact ⟨by linarith, h1⟩
  obtain ⟨u, hu0, hu⟩ := cs_green G hG B hout a
  obtain ⟨w, hw0, hw⟩ := cs_green G hG B hout b
  have hsym : u b = w a := by
    have h := cs_recip G B u w hu0 hw0
    have h1 : ∀ x ∈ B, u x * csLap G w x - w x * csLap G u x
        = (if x = a then w x else 0) - (if x = b then u x else 0) := by
      intro x hx
      rw [hw x hx, hu x hx]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_ite_eq' B a,
      Finset.sum_ite_eq' B b, if_pos haB, if_pos hbB] at h
    linarith
  have h1 := hclose a ga u ha (fun x hx => (hF x hx).1) hu0 hu b hbB
  have h2 := hclose b gb w hb (fun x hx => (hF x hx).2) hw0 hw a haB
  rw [hsym] at h1
  rw [abs_sub_comm] at h2
  rw [Real.dist_eq]
  have h3 := abs_sub_le (ga b) (w a) (gb a)
  linarith

end Finite

theorem columnSymmetry_holds : ColumnSymmetry := by
  classical
  intro d _ p hs
  have hd : 2 ≤ d := hs.1
  have hpc := hs.2.1
  have hp1 := hs.2.2
  rcases eq_or_lt_of_le hd with h2 | h3
  · subst h2
    have h := Rigidity.Proofs.Section5.greenSymmetry
      Rigidity.Assembly.EveryDimension.supercriticalBondGreenQuantitative_holds hpc hp1
    filter_upwards [h] with ω hω hu g hg
    exact hω hu (fun x y => g y x) fun y => hg y
  · refine ae_of_all _ fun ω hu g hg => ⟨fun _ => 0, fun x y => ?_⟩
    rw [sub_zero, sub_zero]
    have hinf := uniqueInfiniteComponent_infinite hu
    generalize uniqueInfiniteComponent hu = C at hinf g hg x y ⊢
    haveI : Infinite C := Set.infinite_coe_iff.mpr hinf
    refine cs_symm (componentGraph C) C.connected_toSimpleGraph.preconnected y x (g y) (g x)
      ?_ ?_ ?_
    · intro z
      have h := (hg y).1 z
      change -csLap (componentGraph C) (g y) z = _ at h
      linarith
    · intro z
      have h := (hg x).1 z
      change -csLap (componentGraph C) (g x) z = _ at h
      linarith
    · intro ε hε
      obtain ⟨R1, -, h1⟩ := (hg y).2.2 h3 ε hε
      obtain ⟨R2, -, h2⟩ := (hg x).2.2 h3 ε hε
      have hfin : {z : C | ‖latticeEuclideanEmbedding z.val‖ ≤ max R1 R2}.Finite := by
        have h4 : {v : Vertex d | ‖latticeEuclideanEmbedding v‖ ≤ max R1 R2}.Finite := by
          refine (cs_box_finite ⌈max R1 R2⌉₊).subset fun v hv i => ?_
          have h5 : |(v i : ℝ)| ≤ max R1 R2 := by
            have h6 := PiLp.norm_apply_le (latticeEuclideanEmbedding v) i
            rw [Real.norm_eq_abs] at h6
            exact h6.trans hv
          exact_mod_cast h5.trans (Nat.le_ceil _)
        exact Set.Finite.preimage Subtype.val_injective.injOn h4
      refine ⟨hfin.toFinset, fun z hz => ?_⟩
      have hz' : max R1 R2 < ‖latticeEuclideanEmbedding z.val‖ := by
        rw [Set.Finite.mem_toFinset] at hz
        exact not_le.mp hz
      exact ⟨h1 z ((le_max_left _ _).trans hz'.le), h2 z ((le_max_right _ _).trans hz'.le)⟩

end IntegerRigidity.CutR
