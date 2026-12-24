import IntegerRigidity.Pieces
import PercolationClusterHomogenization.Proofs.Regularity.GeneralCorrectorInput
import PercolationClusterHomogenization.Proofs.Percolation.SupercriticalUniqueness

/-!
# The corrected planes on the unique infinite cluster

In the supercritical regime, almost surely there is exactly one infinite open component, it
carries corrected planes of every slope, and the corrected plane of slope the first unit vector
is not constant along the open edges of the component.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntegerRigidity
open LatticeProb.Percolation MeasureTheory

namespace Plane

/-- A function on an open component that takes equal values at the two ends of every open edge
is constant, because any two vertices of the component are joined by an open path. -/
theorem eq_of_open_edges {d : ℕ} {ω : Configuration d} (C : OpenComponent ω) (f : C → ℝ)
    (hf : ∀ a b : C, (openGraph ω).Adj a.val b.val → f a = f b) (x y : C) : f x = f y := by
  have hreach : (openGraph ω).Reachable x.val y.val := by
    have hx : (openGraph ω).connectedComponentMk x.val = C := x.2
    have hy : (openGraph ω).connectedComponentMk y.val = C := y.2
    exact SimpleGraph.ConnectedComponent.exact (hx.trans hy.symm)
  obtain ⟨w⟩ := hreach
  suffices H : ∀ (u v : Vertex d) (_ : (openGraph ω).Walk u v) (hu : u ∈ C) (hv : v ∈ C),
      f ⟨u, hu⟩ = f ⟨v, hv⟩ from H _ _ w x.2 y.2
  intro u v w
  induction w with
  | nil => intro hu hv; rfl
  | @cons a b c hadj w ih =>
    intro hu hv
    have hb : b ∈ C := (C.mem_supp_congr_adj hadj).mp hu
    exact (hf ⟨a, hu⟩ ⟨b, hb⟩ hadj).trans (ih hb hv)

end Plane

/-- In the supercritical regime, almost surely there is a unique infinite open component, it
carries harmonic coordinates (corrected planes of the unit slopes), and for any choice of harmonic
coordinates the first coordinate differs at the two ends of some open edge of the component. -/
theorem planePiece_holds (d : ℕ) [NeZero d] (hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) : PlanePiece d p := by
  classical
  have hcluster : ∀ᵐ ω ∂latticeBondLaw d p, HasUniqueInfiniteOpenComponent ω :=
    (mem_ae_iff_prob_eq_one (measurableSet_uniqueInfiniteComponentEvent d)).mpr
      (Rigidity.Percolation.uniqueInfiniteComponentEvent_eq_one_of_criticalProbability_lt d p hpc)
  filter_upwards [hcluster,
    Rigidity.Proofs.Regularity.GeneralDim.supercriticalBondCorrectorInput_holds d hd p hpc hp1]
    with ω h hplanes
  obtain ⟨o, ho⟩ := (uniqueInfiniteComponent h).nonempty_supp
  let base : uniqueInfiniteComponent h := ⟨o, ho⟩
  refine ⟨h, ?_, ?_⟩
  · -- Each unit slope has a corrected plane, normalized to vanish at a base vertex.
    exact ⟨fun i => Classical.choose ((hplanes h).1 (Pi.single i 1) base),
      fun i => (Classical.choose_spec ((hplanes h).1 (Pi.single i 1) base)).1.1⟩
  · -- If the first coordinate were constant along open edges, it would be constant, hence a
    -- corrected plane of slope zero; the uniqueness of the slope then gives a contradiction.
    intro Φ hΦ
    by_contra hcon
    push Not at hcon
    have hconst : Φ 0 = fun _ => Φ 0 base := by
      funext x
      exact Plane.eq_of_open_edges _ (Φ 0) hcon x base
    have hzero : IsCorrectedPlane (uniqueInfiniteComponent h) 0 (Φ 0) := by
      rw [hconst]
      exact isCorrectedPlane_const _ _
    obtain ⟨s, _, hunique⟩ := (hplanes h).2 (Φ 0) (hΦ 0).1
    have hslope : (Pi.single 0 1 : Fin d → ℝ) = 0 :=
      (hunique _ (hΦ 0)).trans (hunique 0 hzero).symm
    have := congrFun hslope 0
    simp at this

end IntegerRigidity
