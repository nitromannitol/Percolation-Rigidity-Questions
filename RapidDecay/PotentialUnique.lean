/-
Uniqueness of potentials (piece S2): two potentials of one source on the infinite cluster are
equal, because their difference is harmonic and vanishes at infinity. The maximum principle behind
this is general enough to also give the sign of the resistance of a bond.
-/
import RapidDecay.Pieces

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology Classical

namespace RigidityDecay

open LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d}

/-- A set of vertices of a component that is closed under adjacency and not empty is all of it. -/
theorem forall_of_adj_closed (C : OpenComponent ω) {P : C → Prop} (a : C) (ha : P a)
    (hstep : ∀ x y : C, (componentGraph C).Adj x y → P x → P y) : ∀ x, P x := by
  intro x
  have hw : ∀ (u v : C) (_ : (componentGraph C).Walk u v), P u → P v := by
    intro u v w
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun hu => ih (hstep _ _ h hu)
  obtain ⟨w⟩ := C.connected_toSimpleGraph.preconnected a x
  exact hw a x w ha

theorem componentLaplacian_sub (C : OpenComponent ω) (u v : C → ℝ) (x : C) :
    componentLaplacian C (fun z => u z - v z) x
      = componentLaplacian C u x - componentLaplacian C v x := by
  unfold componentLaplacian
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem componentLaplacian_neg (C : OpenComponent ω) (u : C → ℝ) (x : C) :
    componentLaplacian C (fun z => -u z) x = -componentLaplacian C u x := by
  unfold componentLaplacian
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- Maximum principle. On an infinite component let `w` vanish at infinity and have `Δw(x) ≥ 0` at
every `x` where `w x > 0`. Then `w ≤ 0` everywhere. -/
theorem nonpos_of_subharmonic (C : OpenComponent ω) (hC : C.supp.Infinite) (w : C → ℝ)
    (hw : VanishesAtInfinity C w) (hsub : ∀ x, 0 < w x → 0 ≤ componentLaplacian C w x) :
    ∀ x, w x ≤ 0 := by
  intro x₀
  by_contra hcon
  have h0 : 0 < w x₀ := not_le.mp hcon
  have : Infinite C := hC.to_subtype
  have hfin : {x : C | w x₀ ≤ w x}.Finite := by
    have h : ∀ᶠ x in cofinite, w x < w x₀ := hw.eventually (gt_mem_nhds h0)
    rw [Filter.eventually_cofinite] at h
    simpa only [not_lt] using h
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image _ w hfin ⟨x₀, le_refl (w x₀)⟩
  have hglob : ∀ x, w x ≤ w m := by
    intro x
    by_cases hx : w x₀ ≤ w x
    · exact hmax x hx
    · exact (le_of_lt (not_le.mp hx)).trans hm
  have hpos : 0 < w m := h0.trans_le hm
  have hstep : ∀ x y : C, (componentGraph C).Adj x y → w x = w m → w y = w m := by
    intro x y hxy hx
    have h1 := hsub x (hx ▸ hpos)
    have h2 : ∀ z ∈ (componentGraph C).neighborFinset x, w z - w x ≤ 0 := by
      intro z _
      rw [hx]
      exact sub_nonpos.mpr (hglob z)
    have h3 : ∑ z ∈ (componentGraph C).neighborFinset x, (w z - w x) = 0 :=
      le_antisymm (Finset.sum_nonpos h2) h1
    have h4 := (Finset.sum_eq_zero_iff_of_nonpos h2).mp h3 y
      (by rwa [SimpleGraph.mem_neighborFinset])
    rw [← hx]
    exact sub_eq_zero.mp h4
  have hall : ∀ x, w x = w m := forall_of_adj_closed C m rfl hstep
  refine Set.infinite_univ (α := C) (hfin.subset fun x _ => ?_)
  show w x₀ ≤ w x
  rw [hall x]
  exact hm

/-- S2: a potential is unique. -/
theorem potentialUnique_holds (d : ℕ) : PotentialUnique d := by
  intro ω h f u v hu hv
  have hinf := uniqueInfiniteComponent_infinite h
  have hΔ : ∀ x, componentLaplacian (uniqueInfiniteComponent h) (fun z => u z - v z) x = 0 := by
    intro x
    rw [componentLaplacian_sub]
    have h1 := hu.1 x
    have h2 := hv.1 x
    linarith
  have hlim : VanishesAtInfinity (uniqueInfiniteComponent h) (fun z => u z - v z) := by
    have := Filter.Tendsto.sub hu.2 hv.2
    simpa [VanishesAtInfinity] using this
  have h1 := nonpos_of_subharmonic _ hinf _ hlim (fun x _ => (hΔ x).ge)
  have h2 := nonpos_of_subharmonic _ hinf (fun z => -(u z - v z))
    (by simpa [VanishesAtInfinity] using hlim.neg)
    (fun x _ => by rw [componentLaplacian_neg, hΔ x, neg_zero])
  funext x
  have a := h1 x
  have b := h2 x
  linarith

end RigidityDecay

#print axioms RigidityDecay.potentialUnique_holds
