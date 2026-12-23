/-
The statements into which the count of Step 4 (`PathCount`) splits: the set far from the support,
the paths cut at their first point of the support, the sign components, and the count itself.
Definitions only.
-/
import RigidityZeroSets.Pieces

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical

namespace RigidityZeroSets

open LatticeProb.Percolation Rigidity.External

/-- A finite set of sites that is connected in the square grid. -/
def SiteConnected (A : Finset (Vertex 2)) : Prop :=
  (grid.induce (↑A : Set (Vertex 2))).Connected

/-- The points of the component where the Laplacian of `v` is not zero. -/
def sources {ω : Configuration 2} (C : OpenComponent ω) (v : C → ℝ) : Set C :=
  {x | componentLaplacian C v x ≠ 0}

/-- `P` lists the sign components of `v` as sets of sites, `σ` the positive ones. -/
def IsSignFamily {ω : Configuration 2} (C : OpenComponent ω) (v : C → ℝ) {n : ℕ}
    (P : Fin n → Finset (Vertex 2)) (σ : Finset (Fin n)) : Prop :=
  (∀ j, SiteConnected (P j)) ∧ Pairwise (fun j j' => Disjoint (P j) (P j')) ∧
    (∀ j, ∀ s ∈ P j, ∃ a : C, a.val = s ∧ v a ≠ 0) ∧
    (∀ a : C, 0 < v a → ∃ j ∈ σ, a.val ∈ P j) ∧
    ∀ a : C, v a < 0 → ∃ j ∉ σ, a.val ∈ P j

/-! ## The disjoint connected sets -/

/-- **C3a**, the set `E`: a connected set of sites that contains the central squares of the given
tiles of `F`, meets no point of `S` and has no neighbour in `S`. -/
def FarSites : Prop :=
  ∀ K : ℕ, 4 ≤ K → 4 ∣ K → ∀ (S F : Set (Vertex 2)), (grid.induce F).Connected →
    Disjoint F (nearTiles K S) → ∀ T : Finset (Vertex 2), (↑T : Set (Vertex 2)) ⊆ F →
    ∃ E : Finset (Vertex 2), SiteConnected E ∧
      (∀ j ∈ T, ∀ y ∈ cubeAt (tileCentre K j) (K / 4), y ∈ E) ∧
      (∀ x ∈ E, x ∉ S) ∧ ∀ x ∈ E, ∀ y, grid.Adj x y → y ∉ S

/-- **C3b**, one set `β`: the piece of a walk after its last visit to `E` and before the first
point where `v` is not zero. -/
def FirstHit : Prop :=
  ∀ (ω : Configuration 2) (C : OpenComponent ω) (v : C → ℝ) (E : Finset (Vertex 2)) (y w : C)
    (γ : (componentGraph C).Walk y w), y.val ∈ E → v w ≠ 0 →
    (∀ a : C, a.val ∈ E → v a = 0) →
    (∀ a b : C, a.val ∈ E → (componentGraph C).Adj a b → v b = 0) →
    ∃ (β : Finset (Vertex 2)) (z x : C),
      SiteConnected β ∧ (∀ s ∈ β, ∃ c ∈ γ.support, c.val = s) ∧ Disjoint E β ∧
      (∃ s ∈ β, ∃ e ∈ E, grid.Adj s e) ∧ (∀ a : C, a.val ∈ β → v a = 0) ∧
      z.val ∈ β ∧ (componentGraph C).Adj z x ∧ v x ≠ 0

/-- **C3c**, the sets `P j`: the sign components, finitely many, at most one for each source. -/
def SignFamily : Prop :=
  FiniteSignComponentHasSource →
  ∀ (ω : Configuration 2) (hu : HasUniqueInfiniteOpenComponent ω)
    (v : uniqueInfiniteComponent hu → ℝ), (Function.support v).Finite →
    (sources (uniqueInfiniteComponent hu) v).Finite ∧
    ∃ (n : ℕ) (P : Fin n → Finset (Vertex 2)) (σ : Finset (Fin n)),
      IsSignFamily (uniqueInfiniteComponent hu) v P σ ∧
      n ≤ (sources (uniqueInfiniteComponent hu) v).ncard

/-! ## The count -/

/-- **C3d**: given the sets, there are at most three paths for each source. No tiles here. -/
def CountFromSets : Prop :=
  TripleCount →
  ∀ (ω : Configuration 2) (C : OpenComponent ω) (v : C → ℝ) (n : ℕ)
    (P : Fin n → Finset (Vertex 2)) (σ : Finset (Fin n)), IsSignFamily C v P σ →
    (sources C v).Finite → n ≤ (sources C v).ncard →
    ∀ E : Finset (Vertex 2), SiteConnected E → (∀ a : C, a.val ∈ E → v a = 0) →
    ∀ (r : ℕ) (β : Fin r → Finset (Vertex 2)) (z x : Fin r → C),
      (∀ k, SiteConnected (β k)) → (∀ k, Disjoint E (β k)) →
      Pairwise (fun k l => Disjoint (β k) (β l)) →
      (∀ k, ∃ s ∈ β k, ∃ e ∈ E, grid.Adj s e) →
      (∀ k, ∀ a : C, a.val ∈ β k → v a = 0) → (∀ k, (z k).val ∈ β k) →
      (∀ k, (componentGraph C).Adj (z k) (x k)) → (∀ k, v (x k) ≠ 0) →
      r ≤ 3 * (sources C v).ncard

/-- The assembly. -/
def PathCountOfParts : Prop :=
  FarSites → FirstHit → SignFamily → CountFromSets → PathCount

end RigidityZeroSets
