import IntegerRigidity.CutR

/-!
The events of the radius piece move with translations of the configuration, and translations
preserve the law. For Problem 1.4.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped BigOperators

namespace IntegerRigidity.CutR

open LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Corrector.GeneralDim

variable {d : ℕ}

lemma setBond_apply (e : Bond d) (b : Bool) (ω : Configuration d) :
    setBond e b ω e = b :=
  by simp [setBond]

lemma bondTranslation_mk (z : Vertex d) (e : Bond d) (x y : Vertex d)
    (he : e.1 = s(x, y)) : (bondTranslation z e).1 = s(x + z, y + z) :=
  bondTranslation_endpoints z e x y he

lemma translate_setBond (z : Vertex d) (e : Bond d) (b : Bool) (ω : Configuration d) :
    configurationTranslation z (setBond e b ω)
      = setBond (bondTranslation z e) b (configurationTranslation z ω) := by
  funext f
  by_cases h : f = bondTranslation z e
  · subst h
    rw [configurationTranslation_apply_translated, setBond_apply, setBond_apply]
  · have h' : bondTranslation (-z) f ≠ e := by
      intro hc
      refine h ?_
      rw [← hc, bondTranslation_add, add_neg_cancel, bondTranslation_zero]
    rw [configurationTranslation_apply]
    unfold setBond
    rw [Function.update_of_ne h', Function.update_of_ne h, configurationTranslation_apply]

/-- A witness at `x` is moved to a witness at `x + z`. -/
lemma witness_translate {ω : Configuration d} {K : ℕ} {P : List (Vertex d)}
    {x s t : Vertex d} {L : ℕ} (z : Vertex d) (hW : Witness ω K P x L s t) :
    Witness (configurationTranslation z ω) K P (x + z) L (s + z) (t + z) := by
  obtain ⟨h, a, b, u, ha, hb, hu, hgood, hab⟩ := hW
  let C : OpenComponent ω := uniqueInfiniteComponent h
  set h' := (hasUniqueInfiniteOpenComponent_translation_iff z ω).mpr h with hh'
  have hC' : openComponentTranslation z ω C = uniqueInfiniteComponent h' :=
    openComponentTranslation_uniqueInfiniteComponent z h
  set e := openComponentTranslationIso z C with he
  have key : ∃ (a' b' : openComponentTranslation z ω C)
      (u' : openComponentTranslation z ω C → ℝ), a'.val = s + z ∧ b'.val = t + z ∧
      HarmonicOnSet (openComponentTranslation z ω C) (innerCube (x + z) L) u' ∧
      (∀ w ∈ goodSet (openComponentTranslation z ω C) K P,
        cube w K ⊆ innerCube (x + z) L →
        ∀ s' t' : openComponentTranslation z ω C, s'.val = w + P.getD 0 0 →
          t'.val = w + P.getD 1 0 → u' s' = u' t') ∧ u' b' - u' a' = 1 := by
    refine ⟨e a, e b, fun y => u (e.symm y), ?_, ?_, ?_, ?_, ?_⟩
    · rw [he, openComponentTranslationIso_val, ha]
    · rw [he, openComponentTranslationIso_val, hb]
    · intro y hy
      obtain ⟨y0, rfl⟩ := e.surjective y
      rw [componentLaplacian_translation z C u y0]
      refine hu y0 fun i => ?_
      have h1 := hy i
      rw [he, openComponentTranslationIso_val] at h1
      simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using h1
    · intro w hw hsub s' t' hs' ht'
      have hw0 : w - z ∈ goodSet C K P := by
        refine ⟨?_, ?_⟩
        · intro y1 y2 hadj hy1 hy2 hint
          have hm : ∀ v : Vertex d, v ∈ cube (w - z) K → v + z ∈ cube w K := by
            intro v hv i
            have := hv i
            simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
            rwa [show v i + z i - w i = v i - (w i - z i) by ring]
          have hm' : ∀ v : Vertex d, v ∈ innerCube (w - z) K ↔ v + z ∈ innerCube w K := by
            intro v
            refine forall_congr' fun i => ?_
            simp only [Pi.add_apply, Pi.sub_apply]
            rw [show v i + z i - w i = v i - (w i - z i) by ring]
          have hsh : ∀ v : Vertex d, v + z - w = v - (w - z) := fun v => by
            funext i
            simp only [Pi.add_apply, Pi.sub_apply]
            ring
          have := hw.1 (y1 + z) (y2 + z) ((nearestNeighborGraph_adj_add_iff y1 y2 z).mpr hadj)
            (hm y1 hy1) (hm y2 hy2) (hint.imp (hm' y1).1 (hm' y2).1)
          rw [openGraph_adj_translation_iff, hsh, hsh] at this
          refine ⟨this.1, fun hne hor => this.2 hne ?_⟩
          rcases hor with h1 | h1 | h1 | h1
          · exact Or.inl fun hc => h1 ((hm' y1).2 hc)
          · exact Or.inr (Or.inl fun hc => h1 ((hm' y2).2 hc))
          · exact Or.inr (Or.inr (Or.inl h1))
          · exact Or.inr (Or.inr (Or.inr h1))
        · have h1 := (mem_openComponentTranslation_supp z C _).1 hw.2
          rwa [show w + P.getD 0 0 - z = w - z + P.getD 0 0 by abel] at h1
      have hcube : cube (w - z) K ⊆ innerCube x L := by
        intro v hv i
        have h1 : v + z ∈ cube w K := by
          intro j
          have := hv j
          simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
          rwa [show v j + z j - w j = v j - (w j - z j) by ring]
        have h2 := hsub h1 i
        simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using h2
      refine hgood (w - z) hw0 hcube (e.symm s') (e.symm t') ?_ ?_
      · rw [he, openComponentTranslationIso_symm_val, hs']
        abel
      · rw [he, openComponentTranslationIso_symm_val, ht']
        abel
    · simpa only [e.symm_apply_apply] using hab
  rw [hC'] at key
  obtain ⟨a', b', u', h1, h2, h3, h4, h5⟩ := key
  exact ⟨h', a', b', u', h1, h2, h3, h4, h5⟩

/-- A toggled event at `x` is, in the translated configuration, a toggled event at `x + z`. -/
lemma toggled_translate {ω : Configuration d} {K : ℕ} {P : List (Vertex d)} {κ : ℝ}
    {j : Fin d} {x : Vertex d} {L : ℕ} (z : Vertex d)
    (hg : ∀ s t : Vertex d, grad (configurationTranslation z ω) s t = grad ω (s - z) (t - z))
    (hT : ω ∈ toggledEvent K P κ j x L) :
    configurationTranslation z ω ∈ toggledEvent K P κ j (x + z) L := by
  obtain ⟨e, he, hω, ⟨h, hx, hy⟩, hκ, hW⟩ := hT
  have hxy : x + Pi.single j 1 + z = x + z + Pi.single j 1 := by abel
  refine ⟨bondTranslation z e, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hxy]
    exact bondTranslation_mk z e _ _ he
  · rw [configurationTranslation_apply_translated]
    exact hω
  · refine ⟨(hasUniqueInfiniteOpenComponent_translation_iff z ω).mpr h, ?_, ?_⟩
    · rw [← openComponentTranslation_uniqueInfiniteComponent z h]
      exact (add_mem_openComponentTranslation_supp z _ x).2 hx
    · rw [← openComponentTranslation_uniqueInfiniteComponent z h, ← hxy]
      exact (add_mem_openComponentTranslation_supp z _ _).2 hy
  · rw [hg, ← hxy, add_sub_cancel_right, add_sub_cancel_right]
    exact hκ
  · have h1 := witness_translate z hW
    rw [translate_setBond, hxy] at h1
    exact h1

/-! ### Good translates, the dipole event and the bad event -/

lemma inE1_add (ω : Configuration d) (K : ℕ) (P : List (Vertex d)) (w z : Vertex d) :
    InE1 K P (configurationTranslation z ω) (w + z) ↔ InE1 K P ω w := by
  have hc : ∀ v : Vertex d, v + z ∈ cube (w + z) K ↔ v ∈ cube w K := fun v =>
    forall_congr' fun i => by rw [Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub]
  have hi : ∀ v : Vertex d, v + z ∈ innerCube (w + z) K ↔ v ∈ innerCube w K := fun v =>
    forall_congr' fun i => by rw [Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub]
  have hs : ∀ v : Vertex d, v + z - (w + z) = v - w := fun v => add_sub_add_right_eq_sub _ _ _
  unfold InE1
  constructor
  · intro h y1 y2 hadj h1 h2 h3
    have := h (y1 + z) (y2 + z) ((nearestNeighborGraph_adj_add_iff y1 y2 z).2 hadj)
      ((hc _).2 h1) ((hc _).2 h2) (h3.imp (hi _).2 (hi _).2)
    simpa only [hi, hs, openGraph_adj_translation_iff] using this
  · intro h y1 y2 hadj h1 h2 h3
    obtain ⟨v1, rfl⟩ : ∃ v, y1 = v + z := ⟨y1 - z, (sub_add_cancel _ _).symm⟩
    obtain ⟨v2, rfl⟩ : ∃ v, y2 = v + z := ⟨y2 - z, (sub_add_cancel _ _).symm⟩
    have := h v1 v2 ((nearestNeighborGraph_adj_add_iff v1 v2 z).1 hadj)
      ((hc _).1 h1) ((hc _).1 h2) (h3.imp (hi _).1 (hi _).1)
    simpa only [hi, hs, openGraph_adj_translation_iff] using this

lemma goodSet_add {ω : Configuration d} (C : OpenComponent ω) (K : ℕ) (P : List (Vertex d))
    (w z : Vertex d) :
    w + z ∈ goodSet (openComponentTranslation z ω C) K P ↔ w ∈ goodSet C K P := by
  refine and_congr (inE1_add ω K P w z) ?_
  rw [add_right_comm]
  exact add_mem_openComponentTranslation_supp z C _

lemma dipole_translate {ω : Configuration d} {K : ℕ} {P : List (Vertex d)} {x : Vertex d}
    {j : Fin d} {r : ℕ} {R : ℝ} (z : Vertex d) (hD : dipoleEvent ω K P x j r R) :
    dipoleEvent (configurationTranslation z ω) K P (x + z) j r R := by
  obtain ⟨h, a, b, w, ha, hb, hw, hR, y, hy, hy1, hy2, s, t, hs, ht, hst⟩ := hD
  let C : OpenComponent ω := uniqueInfiniteComponent h
  have h' := (hasUniqueInfiniteOpenComponent_translation_iff z ω).mpr h
  have hC' : openComponentTranslation z ω C = uniqueInfiniteComponent h' :=
    openComponentTranslation_uniqueInfiniteComponent z h
  have key : ∃ (a' b' : openComponentTranslation z ω C)
      (w' : openComponentTranslation z ω C → ℝ), a'.val = x + z ∧
      b'.val = x + z + Pi.single j 1 ∧ IsDipole (openComponentTranslation z ω C) a' b' w' ∧
      w' b' - w' a' ≤ R ∧
      ∃ y' ∈ goodSet (openComponentTranslation z ω C) K P,
        y' ∈ cube (x + z) (2 * r - K) ∧ y' ∉ cube (x + z) (r + K) ∧
        ∃ s' t' : openComponentTranslation z ω C, s'.val = y' + P.getD 0 0 ∧
          t'.val = y' + P.getD 1 0 ∧ R⁻¹ ≤ |w' t' - w' s'| := by
    set e := openComponentTranslationIso z C with he
    have hcube : ∀ n : ℕ, y + z ∈ cube (x + z) n ↔ y ∈ cube x n := fun n =>
      forall_congr' fun i => by rw [Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub]
    refine ⟨e a, e b, fun q => w (e.symm q), ?_, ?_, ⟨?_, ?_⟩, ?_, y + z, ?_, ?_, ?_,
      e s, e t, ?_, ?_, ?_⟩
    · rw [he, openComponentTranslationIso_val, ha]
    · rw [he, openComponentTranslationIso_val, hb, add_right_comm]
    · intro q
      obtain ⟨q0, rfl⟩ := e.surjective q
      rw [componentLaplacian_translation z C w q0, hw.1 q0]
      simp only [e.injective.eq_iff]
    · obtain ⟨M, hM⟩ := hw.2
      exact ⟨M, fun q => hM _⟩
    · simpa only [e.symm_apply_apply] using hR
    · exact (goodSet_add C K P y z).2 hy
    · exact (hcube _).2 hy1
    · exact fun hc => hy2 ((hcube _).1 hc)
    · rw [he, openComponentTranslationIso_val, hs, add_right_comm]
    · rw [he, openComponentTranslationIso_val, ht, add_right_comm]
    · simpa only [e.symm_apply_apply] using hst
  rw [hC'] at key
  obtain ⟨a', b', w', h1⟩ := key
  exact ⟨h', a', b', w', h1⟩

lemma bad_translate {ω : Configuration d} {K : ℕ} {P : List (Vertex d)} {x : Vertex d}
    {j : Fin d} {L : ℕ} (z : Vertex d) (hB : ω ∈ badEvent K P x j L) :
    configurationTranslation z ω ∈ badEvent K P (x + z) j L := by
  obtain ⟨h, a, b, ha, hb, hab, hnd⟩ := hB
  let C : OpenComponent ω := uniqueInfiniteComponent h
  have h' := (hasUniqueInfiniteOpenComponent_translation_iff z ω).mpr h
  have hC' : openComponentTranslation z ω C = uniqueInfiniteComponent h' :=
    openComponentTranslation_uniqueInfiniteComponent z h
  have key : ∃ a' b' : openComponentTranslation z ω C, a'.val = x + z ∧
      b'.val = x + z + Pi.single j 1 ∧
      (openGraph (configurationTranslation z ω)).Adj a'.val b'.val ∧
      ¬ Determines (openComponentTranslation z ω C) K P (x + z) L a' b' := by
    set e := openComponentTranslationIso z C with he
    refine ⟨e a, e b, ?_, ?_, ?_, fun hdet => hnd fun u hu hflat => ?_⟩
    · rw [he, openComponentTranslationIso_val, ha]
    · rw [he, openComponentTranslationIso_val, hb, add_right_comm]
    · rw [he, openComponentTranslationIso_val, openComponentTranslationIso_val,
        openGraph_adj_translation_iff]
      exact hab
    have h1 := hdet (fun q => u (e.symm q)) (fun q hq => ?_) (fun w hw hsub s' t' hs' ht' => ?_)
    · simpa only [e.symm_apply_apply] using h1
    · obtain ⟨q0, rfl⟩ := e.surjective q
      rw [componentLaplacian_translation z C u q0]
      refine hu q0 fun i => ?_
      have h2 := hq i
      rw [he, openComponentTranslationIso_val] at h2
      simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using h2
    · obtain ⟨w0, rfl⟩ : ∃ v, w = v + z := ⟨w - z, (sub_add_cancel _ _).symm⟩
      have hw0 := (goodSet_add C K P w0 z).1 hw
      have hcube : cube w0 K ⊆ innerCube x L := by
        intro v hv i
        have h2 : v + z ∈ cube (w0 + z) K := fun k => by
          rw [Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub]
          exact hv k
        have h3 := hsub h2 i
        simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using h3
      refine hflat w0 hw0 hcube (e.symm s') (e.symm t') ?_ ?_
      · rw [he, openComponentTranslationIso_symm_val, hs', add_right_comm, add_sub_cancel_right]
      · rw [he, openComponentTranslationIso_symm_val, ht', add_right_comm, add_sub_cancel_right]
  rw [hC'] at key
  obtain ⟨a', b', h1⟩ := key
  exact ⟨h', a', b', h1⟩

/-- Translation preserves the law, also for sets not known to be measurable. -/
lemma law_le_of_translate (p : unitInterval) (z : Vertex d) (A B : Set (Configuration d))
    (h : ∀ᵐ ω ∂latticeBondLaw d p, ω ∈ A → configurationTranslation z ω ∈ B) :
    latticeBondLaw d p A ≤ latticeBondLaw d p B := by
  set μ := latticeBondLaw d p with hμ
  have h1 : A ≤ᵐ[μ] configurationTranslation z ⁻¹' toMeasurable μ B := by
    filter_upwards [h] with ω hω hmem
    exact subset_toMeasurable _ _ (hω hmem)
  refine (measure_mono_ae h1).trans (le_of_eq ?_)
  rw [(measurePreserving_configurationTranslation p z).measure_preimage
    (measurableSet_toMeasurable _ _).nullMeasurableSet, measure_toMeasurable]

end IntegerRigidity.CutR
