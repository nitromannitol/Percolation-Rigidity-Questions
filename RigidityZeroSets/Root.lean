/-
Root: the theorems of Statements.lean follow from the pieces of Pieces.lean. Every piece is a
hypothesis here. Three facts are taken from the libraries and are not hypotheses: well-connected
squares, the density of the infinite cluster, and uniqueness of the infinite cluster.
-/
import RigidityZeroSets.Pieces
import Rigidity.Proofs.Percolation.PlanarWellConnected
import Rigidity.Proofs.Partition.Uniqueness
import PercolationClusterHomogenization.Proofs.Density.ClusterDensityConcentration
import PercolationClusterHomogenization.Proofs.Percolation.KestenCrossing

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators Topology Classical

namespace RigidityZeroSets

open LatticeProb.Percolation Rigidity.External

/-- **Proposition 3.1** from the pieces of parts A, B and C. -/
theorem sourceBound_of (a1 : SquaresSpan) (a2 : TripleCount)
    (b1 : GoodOfWellConnected) (b2 : ConnectedSetCount) (b3 : Step1)
    (b4 : BoundaryConnected) (b5 : ContourAroundSupport) (b6 : SeparatedSelection)
    (c1 : PathToSupport) (c2 : FiniteSignComponentHasSource) (c3 : PathCount)
    (p : unitInterval) (hpc : criticalProbability 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    SourceBound p := by
  obtain ⟨K₁, h1⟩ := c1
  obtain ⟨K₂, h3⟩ := c3 a2 c2
  obtain ⟨K, hK, hK0, h4K, hgood⟩ :=
    b3 Rigidity.Percolation.wellConnected_input_two b1 b2 p hpc hp1 (max (max K₁ K₂) 4)
  have hK1 : K₁ ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
  have hK2 : K₂ ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
  have hK4 : 4 ≤ K := le_trans (le_max_right _ _) hK
  refine ⟨24 * 41 ^ 2 * (K : ℝ), by positivity, ?_⟩
  filter_upwards [hgood,
    Rigidity.Percolation.ae_hasUniqueInfiniteOpenComponent (le_refl 2) hpc] with ω hω hu
  obtain ⟨s₀, hs⟩ := hω
  refine ⟨hu, K * s₀, ?_⟩
  intro v hfin hconn D hD hX hdist
  set S : Set (Vertex 2) := Subtype.val '' Function.support v with hS
  obtain ⟨F, Γ, hdisj, hFconn, hΓ, hΓconn, hDΓ, hmeet⟩ :=
    b5 b4 a1 K hK4 h4K S (hfin.image _) hconn D hD hdist
  have hs₀ : s₀ ≤ Γ.card := by
    have : K * s₀ ≤ K * Γ.card := le_trans hX hDΓ
    exact Nat.le_of_mul_le_mul_left this hK0
  have hΓedge : (↑Γ : Set (Sym2 (Vertex 2))) ⊆ grid.edgeSet := by
    intro g hg
    obtain ⟨i, o, rfl, hio, _, _⟩ := hΓ g hg
    exact hio
  have hhalf := hs Γ hs₀ hΓedge hΓconn hmeet
  set G : Finset (Sym2 (Vertex 2)) := Γ.filter fun g => ∀ i ∈ g, GoodTile ω K i with hG
  -- the inside and the outside tile of each edge of the contour
  have hends : ∀ g ∈ G, ∃ io : Vertex 2 × Vertex 2, g = s(io.1, io.2) ∧ grid.Adj io.1 io.2 ∧
      io.1 ∈ nearTiles K S ∧ io.2 ∈ F := by
    intro g hg
    obtain ⟨i, o, h⟩ := hΓ g (Finset.mem_filter.1 hg).1
    exact ⟨(i, o), h⟩
  choose! io hio using hends
  obtain ⟨J, hJG, hJcard, hsep⟩ := b6 G (fun g => (io g).1) (fun g hg => by
    obtain ⟨hg_eq, hadj, _, _⟩ := hio g hg
    refine ⟨?_, ?_⟩
    · have h : s((io g).1, (io g).2) ∈ grid.edgeSet := hadj
      rwa [← hg_eq] at h
    · have h : (io g).1 ∈ s((io g).1, (io g).2) := Sym2.mem_mk_left _ _
      rwa [← hg_eq] at h)
  -- enumerate the selected edges
  set e : Fin J.card → Sym2 (Vertex 2) := fun k => (J.equivFin.symm k).val with he
  have heJ : ∀ k, e k ∈ J := fun k => (J.equivFin.symm k).property
  have heG : ∀ k, e k ∈ G := fun k => hJG (heJ k)
  have hcount : J.card ≤ 3 * {x | componentLaplacian (uniqueInfiniteComponent hu) v x ≠ 0}.ncard := by
    refine h3 K hK2 h4K ω hu v hfin F hFconn hdisj J.card (fun k => (io (e k)).1)
      (fun k => (io (e k)).2) (fun k => (hio _ (heG k)).2.2.2) ?_ ?_
    · intro k l hkl
      refine hsep _ (heJ k) _ (heJ l) ?_
      intro h
      apply hkl
      exact J.equivFin.symm.injective (Subtype.ext h)
    · intro k
      obtain ⟨hg_eq, hadj, hnear, hF⟩ := hio _ (heG k)
      have hfar : (io (e k)).2 ∉ nearTiles K S := Set.disjoint_left.1 hdisj hF
      have hgoodi : GoodTile ω K (io (e k)).1 := by
        refine (Finset.mem_filter.1 (heG k)).2 _ ?_
        have h : (io (e k)).1 ∈ s((io (e k)).1, (io (e k)).2) := Sym2.mem_mk_left _ _
        rwa [← hg_eq] at h
      exact h1 K hK1 h4K ω hu v _ _ hadj hnear hfar hgoodi
  -- the arithmetic
  have hD3 : D ≤ 24 * 41 ^ 2 * K *
      {x | componentLaplacian (uniqueInfiniteComponent hu) v x ≠ 0}.ncard := by
    set m := {x | componentLaplacian (uniqueInfiniteComponent hu) v x ≠ 0}.ncard with hm
    have h5 : Γ.card ≤ 2 * (4 * 41 ^ 2 * (3 * m)) :=
      le_trans hhalf (Nat.mul_le_mul_left _ (le_trans hJcard (Nat.mul_le_mul_left _ hcount)))
    calc D ≤ K * Γ.card := hDΓ
      _ ≤ K * (2 * (4 * 41 ^ 2 * (3 * m))) := Nat.mul_le_mul_left _ h5
      _ = 24 * 41 ^ 2 * K * m := by ring
  exact_mod_cast hD3

/-- The printed problem is false once there is a nonconstant harmonic function with a level set of
positive density. -/
theorem not_printedProblem_of (p : unitInterval) (h : TwoLevelSets p) :
    ¬ PrintedProblemPlanar p := by
  intro hP
  obtain ⟨ω, ⟨hu, f, hf, _, ⟨x, y, hxy⟩, h0, _⟩, ⟨hu', hall⟩⟩ := (h.and hP).exists
  refine hxy (hall f hf ⟨0, ?_⟩ x y)
  have : {z : uniqueInfiniteComponent hu | |f z| ≤ 0} = {z | f z = 0} := by
    ext z
    simp [abs_nonpos_iff]
  rw [this]
  exact h0

/-- **The result** from all the pieces. -/
theorem planarProblem17Result_of (a1 : SquaresSpan) (a2 : TripleCount)
    (b1 : GoodOfWellConnected) (b2 : ConnectedSetCount) (b3 : Step1)
    (b4 : BoundaryConnected) (b5 : ContourAroundSupport) (b6 : SeparatedSelection)
    (c1 : PathToSupport) (c2 : FiniteSignComponentHasSource) (c3 : PathCount)
    (d1 : SplitAtTwo) (d2 : Lemma41) (d3 : InterpolationStep) (d4 : DensityStep)
    (d5 : CounterStep) (d6 : NonzeroStep) : PlanarProblem17Result := by
  intro p hpc hp1
  have hS : SourceBound p :=
    sourceBound_of a1 a2 b1 b2 b3 b4 b5 b6 c1 c2 c3 p hpc hp1
  have hI : Interpolation p := d3 d1 d2 p hpc hp1 hS
  have hT : TwoLevelSets p :=
    d5 p hpc hp1 hI (d4 Rigidity.Proofs.S2.cluster_density_concentration p hpc hp1)
  exact ⟨hI, hT, d6 d1 c2 p hpc hp1 hS, not_printedProblem_of p hT⟩

end RigidityZeroSets
