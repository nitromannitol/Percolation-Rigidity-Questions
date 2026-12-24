/-
The parts of the radius piece (`RadiusPiece`), as statements. Definitions and `def ... : Prop`
only; the parts are proved in other files, and `RRoot.lean` puts them together. The result is about
Problem 1.4.

Form: where a part uses other parts, its conclusion is named `...Statement` and the part is the
implication; premises are parts without premises or such conclusions, so the root composes. The
radius piece uses `Potential` of `CutD.lean` through its proof; it is not repeated as a premise here.
-/
import IntegerRigidity.Pieces
import PercolationClusterHomogenization.External.CorrectorQuantitative
import Rigidity.Proofs.Corrector.GeneralFlipResampling
import LatticeProb.Prob.Percolation.GreenColumn
import LatticeProb.Prob.Percolation.LatticeBondTranslation

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

namespace IntegerRigidity.CutR

open LatticeProb.Percolation Rigidity.External Rigidity.Corrector.GeneralDim

variable {d : ℕ} {ω : Configuration d}

/-! ## Common notions -/

/-- The parameters of the theorem. -/
def Supercritical (d : ℕ) [NeZero d] (p : unitInterval) : Prop :=
  2 ≤ d ∧ criticalProbability d < (p : ℝ) ∧ (p : ℝ) < 1

/-- One infinite cluster, and on it corrected planes exist and are unique up to constants.
(The same notion as in `CutD.lean`.) -/
def GoodSample (ω : Configuration d) : Prop :=
  ∃ h : HasUniqueInfiniteOpenComponent ω,
    (∀ (q : Fin d → ℝ) (o : uniqueInfiniteComponent h),
      ∃! u : uniqueInfiniteComponent h → ℝ,
        IsCorrectedPlane (uniqueInfiniteComponent h) q u ∧ u o = 0) ∧
    (∀ u ∈ harmonicGrowthSpace (uniqueInfiniteComponent h) 1,
      ∃! q, IsCorrectedPlane (uniqueInfiniteComponent h) q u)

/-- Harmonic functions of sublinear growth on the infinite cluster are constant. -/
def SublinearConst (ω : Configuration d) : Prop :=
  ∀ (h : HasUniqueInfiniteOpenComponent ω) (v : uniqueInfiniteComponent h → ℝ),
    (∀ x, componentLaplacian (uniqueInfiniteComponent h) v x = 0) →
    componentSlopeAsymptotics (uniqueInfiniteComponent h) 0 v → ∃ c : ℝ, ∀ x, v x = c

open Classical in
/-- `w` is a potential of the dipole from `a` to `b`: `-Δw = δ_b - δ_a` and `w` is bounded.
`w b - w a` is the effective resistance. For `a = b` it says that `w` is bounded harmonic. -/
def IsDipole (C : OpenComponent ω) (a b : C) (w : C → ℝ) : Prop :=
  (∀ x, componentLaplacian C w x = (if x = a then 1 else 0) - (if x = b then 1 else 0)) ∧
    ∃ M : ℝ, ∀ x, |w x| ≤ M

/-- `v` is the difference of the corrected planes between the cluster points `s` and `t`. -/
def IsGrad (ω : Configuration d) (s t : Vertex d) (v : Fin d → ℝ) : Prop :=
  ∃ (h : HasUniqueInfiniteOpenComponent ω) (a b : uniqueInfiniteComponent h)
    (Φ : Fin d → uniqueInfiniteComponent h → ℝ), a.val = s ∧ b.val = t ∧
    IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ ∧ v = fun i => Φ i b - Φ i a

open Classical in
/-- `D Φ` from `s` to `t`; zero if one of the two is not in the cluster. -/
noncomputable def grad (ω : Configuration d) (s t : Vertex d) : Fin d → ℝ :=
  if H : ∃ v, IsGrad ω s t v then H.choose else 0

/-- The Euclidean norm on `R^d`. -/
noncomputable def norm2 (x : Fin d → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

/-- A lattice point as a point of `R^d`. -/
def re (x : Vertex d) : Fin d → ℝ := fun i => (x i : ℝ)

/-- `U_a`: `c (a . x) / |x|^d`. It is zero at `x = 0`. -/
noncomputable def profile (c : ℝ) (a x : Fin d → ℝ) : ℝ :=
  c * (∑ i, a i * x i) / norm2 x ^ d

/-- The gradient of `U_a`. -/
noncomputable def profileGrad (c : ℝ) (a x : Fin d → ℝ) : Fin d → ℝ :=
  fun k => c * (a k / norm2 x ^ d - (d : ℝ) * (∑ i, a i * x i) * x k / norm2 x ^ (d + 2))

/-! ## R-a: uniqueness, the gradient field, the dipole potential -/

/-- **R0.** Almost surely the configuration stays good when one bond is changed (`e`, `b` with
`b = ω e` gives `ω` itself). The uniqueness of
planes is not a finished statement for `ω^e`, it is transferred.
Library: `Rigidity.Corrector.GeneralDim.ae_setBond`, `supercriticalBondCorrectorInput_holds`, `Rigidity.Proofs.S3.sublinearLiouvilleStep` with `armstrongDarioOrderZero_holds`. -/
def ChangedBond : Prop :=
  ∀ (d : ℕ) [NeZero d] (p : unitInterval), Supercritical d p →
    ∀ᵐ ω ∂latticeBondLaw d p, ∀ (e : Bond d) (b : Bool),
      GoodSample (setBond e b ω) ∧ SublinearConst (setBond e b ω)

/-- **R1.** Dipole potentials exist, are unique up to constants, and their energy is at most
`w b - w a`. Existence and the energy bound are `Potential` of `CutD.lean` with `ρ = δ_b - δ_a`; two bounded
solutions differ by a bounded harmonic function. `a = b`: `w` constant, energy zero. -/
def DipoleFacts : Prop :=
  ∀ (d : ℕ) (ω : Configuration d), SublinearConst ω →
    ∀ (h : HasUniqueInfiniteOpenComponent ω) (a b : uniqueInfiniteComponent h),
      (∃ w, IsDipole (uniqueInfiniteComponent h) a b w) ∧
      ∀ w, IsDipole (uniqueInfiniteComponent h) a b w →
        (∀ w', IsDipole (uniqueInfiniteComponent h) a b w' → ∃ c : ℝ, ∀ x, w x - w' x = c) ∧
        ∀ S : Finset (uniqueInfiniteComponent h),
          open Classical in
          ∑ x ∈ S, ∑ y ∈ S, (if (openGraph ω).Adj x.val y.val then (w y - w x) ^ 2 else 0)
            ≤ 2 * (w b - w a)

/-- **Rm.** The field `grad` is measurable, stationary, and equals the differences of any
corrected planes. For adjacent points the library has measurable coefficients
(`exists_measurable_corrector_gradients_of_cited_inputs`, fed with
`Rigidity.Percolation.supercritical_bond_uniqueness` and the corrector input); other pairs are
sums along open paths. Stationarity: `isCorrectedPlane_translation_iff`, `configurationTranslation`. A vertex outside the cluster gives zero. -/
def GradField : Prop :=
  ∀ (d : ℕ) [NeZero d] (p : unitInterval), Supercritical d p →
    (∀ (s t : Vertex d) (i : Fin d),
      AEMeasurable (fun ω => grad ω s t i) (latticeBondLaw d p)) ∧
    (∀ z : Vertex d, ∀ᵐ ω ∂latticeBondLaw d p, ∀ s t : Vertex d,
      grad (configurationTranslation z ω) s t = grad ω (s - z) (t - z)) ∧
    (∀ᵐ ω ∂latticeBondLaw d p, ∀ (h : HasUniqueInfiniteOpenComponent ω)
      (Φ : Fin d → uniqueInfiniteComponent h → ℝ),
      IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ →
      ∀ a b : uniqueInfiniteComponent h, grad ω a.val b.val = fun i => Φ i b - Φ i a)

/-- **R2** (the symmetry of the Green columns). `g y` is the column with pole `y`.
`d = 2`: from `Rigidity.Proofs.Section5.greenSymmetry` with `supercriticalBondGreenQuantitative_holds`. `d >= 3`, where `κ = 0` will do:
the column tends to zero, so it is the limit of the finite-box Green functions by the maximum
principle, and those are symmetric. -/
def ColumnSymmetry : Prop :=
  ∀ (d : ℕ) [NeZero d] (p : unitInterval) (hs : Supercritical d p),
    ∀ᵐ ω ∂latticeBondLaw d p, ∀ (h : HasUniqueInfiniteOpenComponent ω)
      (g : uniqueInfiniteComponent h → uniqueInfiniteComponent h → ℝ),
      (∀ y, IsGreenColumn d hs.1 (uniqueInfiniteComponent h) y (g y)) →
      ∃ κ : uniqueInfiniteComponent h → ℝ, ∀ x y, g y x - κ y = g x y - κ x

/-- **R3**. A scale with a uniform stretched-exponential tail at every pole is below half
the distance of the pole from 0, except for finitely many poles. Markov and Borel-Cantelli.
 -/
def MinimalScaleTail : Prop :=
  ∀ (d : ℕ) (p : unitInterval) (s C : ℝ), 0 < s → 0 < C →
    ∀ M : Vertex d → Configuration d → ℝ,
      (∀ y, Measurable (M y) ∧ (∀ ω, 0 ≤ M y ω) ∧ IsOsBond d p (M y) s C) →
      ∀ᵐ ω ∂latticeBondLaw d p, ∀ᶠ y : Vertex d in cofinite,
        M y ω < (∑ i, |(y i : ℝ)|) / 2

/-- **R4** (Taylor). Size and variation of `U_a` and of its gradient away from 0.
Calculus only. `d` at least 2. The relation to the gradient of `Gbar` of the library
(`greenBar_eq_radial`; `fderiv_greenBar_two`) is proved in R5b. -/
def ProfileCalculus : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ c : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a x y : Fin d → ℝ,
    1 ≤ norm2 x → norm2 (y - x) ≤ norm2 x / 4 →
      |profile c a y - profile c a x - ∑ k, profileGrad c a x k * (y k - x k)|
          ≤ C * norm2 a * norm2 (y - x) ^ 2 / norm2 x ^ (d + 1) ∧
      (∀ k, |profileGrad c a y k - profileGrad c a x k|
          ≤ C * norm2 a * norm2 (y - x) / norm2 x ^ (d + 1)) ∧
      (∀ k, |profileGrad c a x k| ≤ C * norm2 a / norm2 x ^ d)

/-- **R5a.** A dipole potential is, up to a constant, the difference of the two columns with
poles at the evaluation point: `w x = g x b - g x a + const`. The difference of the columns with
poles `b` and `a` has the Laplacian of `w` and is sublinear, so it is `w` plus a constant; then
R2. No finite boxes are needed. Columns exist and are unique:
`supercriticalBondGreenColumnExistence_holds`,
`ae_unique_green_column_for_all_poles`. -/
def DipoleColumnsStatement : Prop :=
  ∀ (d : ℕ) [NeZero d] (p : unitInterval) (hs : Supercritical d p),
    ∀ᵐ ω ∂latticeBondLaw d p, ∀ (h : HasUniqueInfiniteOpenComponent ω),
      (∃ g : uniqueInfiniteComponent h → uniqueInfiniteComponent h → ℝ,
        ∀ y, IsGreenColumn d hs.1 (uniqueInfiniteComponent h) y (g y)) ∧
      ∀ g : uniqueInfiniteComponent h → uniqueInfiniteComponent h → ℝ,
        (∀ y, IsGreenColumn d hs.1 (uniqueInfiniteComponent h) y (g y)) →
        ∀ (a b : uniqueInfiniteComponent h) (w : uniqueInfiniteComponent h → ℝ),
          IsDipole (uniqueInfiniteComponent h) a b w →
          ∃ c : ℝ, ∀ x, w x = g x b - g x a + c

/-- The part R5a: what it may use, and its conclusion. -/
def DipoleColumns : Prop :=
  ColumnSymmetry → ChangedBond → DipoleColumnsStatement

/-- **R5b**. The dipole potential of `e_j`, normalised,
is `U_a` up to `|x|^{-(d-3/4)}`, with `a = D Φ` from 0 to `e_j`. 0 and `e_j` are cluster points;
the edge between them may be closed. For a fixed open path from 0 to `e_j`, `w x` is by R5a the
sum of the differences of the column with pole `x` along the path; apply
`Rigidity.Assembly.Unconditional.greenGradientHomogenization` with `δ = 1/8` to each edge (a backward edge is
minus the forward one at the other end), R3, R4, and telescope. `c` and `C` do not depend on
`ω`; the path goes into the random scale `Mb`. `d = 2` included: columns are normalised at
their pole, which the differences do not see. -/
def DipoleAsymptoticsStatement : Prop :=
    ∀ (d : ℕ) [NeZero d] (p : unitInterval), Supercritical d p →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᵐ ω ∂latticeBondLaw d p,
        ∀ (h : HasUniqueInfiniteOpenComponent ω) (j : Fin d) (a b : uniqueInfiniteComponent h),
          a.val = 0 → b.val = Pi.single j 1 →
          ∀ Φ : Fin d → uniqueInfiniteComponent h → ℝ,
            IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ →
            ∃ w, IsDipole (uniqueInfiniteComponent h) a b w ∧ ∃ Mb : ℝ,
              ∀ x : uniqueInfiniteComponent h, Mb ≤ norm2 (re x.val) →
                |w x - profile c (fun i => Φ i b - Φ i a) (re x.val)|
                  ≤ C * norm2 (re x.val) ^ (-((d : ℝ) - 3 / 4))

/-- The part R5b: what it may use, and its conclusion. -/
def DipoleAsymptotics : Prop :=
  MinimalScaleTail → ProfileCalculus → DipoleColumnsStatement → DipoleFacts → ChangedBond →
    DipoleAsymptoticsStatement

/-! ## R-b: Lemma 5.1 -/

/-- The points of `Q_R(y)` joined to the face boundary inside `Q_R(y)`. -/
def boundaryCluster (ω : Configuration d) (y : Vertex d) (R : ℕ) : Set (Vertex d) :=
  {x | ∃ z ∈ cube y R, z ∉ innerCube y R ∧
    ∃ w : (openGraph ω).Walk x z, ∀ v ∈ w.support, v ∈ cube y R}

/-- `φ` is the `i`-th local coordinate of `Q_R(y)`; zero off the boundary cluster. -/
def IsLocalCoord (ω : Configuration d) (y : Vertex d) (R : ℕ) (i : Fin d)
    (φ : Vertex d → ℝ) : Prop :=
  (∀ x ∈ boundaryCluster ω y R, x ∈ innerCube y R → openLaplacian ω φ x = 0) ∧
  (∀ x ∈ boundaryCluster ω y R, x ∉ innerCube y R → φ x = (x i : ℝ) - (y i : ℝ)) ∧
  (∀ x ∉ boundaryCluster ω y R, φ x = 0)

open Classical in
/-- `D Φ^(y,R)` from `s` to `t`. -/
noncomputable def localGrad (ω : Configuration d) (y : Vertex d) (R : ℕ) (s t : Vertex d) :
    Fin d → ℝ :=
  fun i => if H : ∃ φ, IsLocalCoord ω y R i φ then H.choose t - H.choose s else 0

/-- **Rb1.** The local coordinate exists and is unique (finite Dirichlet problem,
`LatticeProb.Network.existsUnique_dirichlet`), `localGrad` sees
only the bonds of the cube, and it is measurable and stationary. `R = 0`: the cube is one point. -/
def LocalCoordinates : Prop :=
  ∀ (d : ℕ) [NeZero d] (y : Vertex d) (R : ℕ),
    (∀ (ω : Configuration d) (i : Fin d), ∃! φ, IsLocalCoord ω y R i φ) ∧
    (∀ ω ω' : Configuration d,
      (∀ b : Bond d, (∀ v ∈ b.1, v ∈ cube y R) → ω b = ω' b) →
      boundaryCluster ω y R = boundaryCluster ω' y R ∧
        ∀ s ∈ cube y R, ∀ t ∈ cube y R, localGrad ω y R s t = localGrad ω' y R s t) ∧
    (∀ (s t : Vertex d) (i : Fin d), Measurable (fun ω => localGrad ω y R s t i)) ∧
    (∀ (z : Vertex d) (ω : Configuration d) (s t : Vertex d),
      localGrad (configurationTranslation z ω) y R s t = localGrad ω (y - z) R (s - z) (t - z))

open Classical in
/-- **Rb2**. The deterministic estimate: an oscillation `M` of the correctors on the
cube gives an energy of the error of order `M^2 R^(d-2)` in the half cube. Maximum principle for
`Φ_i - φ_i - const`, then `caccioppoli_cluster`.
No cluster point in the cube: empty sum. -/
def LocalApprox : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ (ω : Configuration d)
    (h : HasUniqueInfiniteOpenComponent ω) (Φ : Fin d → uniqueInfiniteComponent h → ℝ),
    IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ →
    ∀ R : ℕ, 8 ≤ R → ∀ (M : ℝ) (i : Fin d) (φ : Vertex d → ℝ), IsLocalCoord ω 0 R i φ →
      (∀ a b : uniqueInfiniteComponent h, a.val ∈ cube (0 : Vertex d) R →
        b.val ∈ cube (0 : Vertex d) R →
        |(Φ i a - (a.val i : ℝ)) - (Φ i b - (b.val i : ℝ))| ≤ M) →
      ∀ S : Finset (uniqueInfiniteComponent h), (∀ x ∈ S, x.val ∈ cube (0 : Vertex d) (R / 2)) →
        ∑ x ∈ S, ∑ y ∈ S, (if (openGraph ω).Adj x.val y.val then
          ((Φ i y - Φ i x) - (φ y.val - φ x.val)) ^ 2 else 0)
          ≤ C * M ^ 2 * (R : ℝ) ^ ((d : ℝ) - 2)

/-- **Rb3** (Lemma 5.1). A deterministic shift for which the local gradient of the edge is close
to the true one. Average Rb2 over the edges `x + e` with `x` in `Q_{R1/4}`, use Rm and the
corrector input with `α = 1/4`
(`Rigidity.Assembly.EveryDimension.correctorQuantitativeInput_holds`), and take the best `x`. The second bound
is for finite clusters which reach far: `exists_finite_cluster_radius_le` for `d >= 3`,
`planar_finite_cluster_size_tail_at` for
`d = 2`, which gives only `exp(-c sqrt R1)`; the manuscript has `exp(-c R1)` and nothing later needs
more than what is stated here. -/
def Lemma51Statement : Prop :=
    ∀ (d : ℕ) [NeZero d] (p : unitInterval), Supercritical d p →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N : ℕ, ∀ R1 : ℕ, N ≤ R1 → ∀ s t : Vertex d,
        (nearestNeighborGraph d).Adj s t → s ∈ cube (0 : Vertex d) (R1 / 8) →
        t ∈ cube (0 : Vertex d) (R1 / 8) →
        ∃ y0 ∈ cube (0 : Vertex d) (R1 / 4),
          (∫ ω, Set.indicator
              {ω | ∃ h : HasUniqueInfiniteOpenComponent ω,
                s ∈ (uniqueInfiniteComponent h).supp ∧ (openGraph ω).Adj s t}
              (fun ω => min 1 (∑ i, (grad ω s t i - localGrad ω y0 R1 s t i) ^ 2)) ω
              ∂latticeBondLaw d p) ≤ C * (R1 : ℝ) ^ (-(3 / 2) : ℝ) ∧
          latticeBondLaw d p {ω | ∃ h : HasUniqueInfiniteOpenComponent ω,
              (openGraph ω).Adj s t ∧ s ∈ boundaryCluster ω y0 R1 ∧
              s ∉ (uniqueInfiniteComponent h).supp}
            ≤ ENNReal.ofReal (C * Real.exp (-(c * Real.sqrt R1)))

/-- The part Rb3: what it may use, and its conclusion. -/
def Lemma51 : Prop :=
  GradField → LocalCoordinates → LocalApprox → Lemma51Statement

/-! ## R-c: Lemma 5.2 -/

open Classical in
/-- The squared error of the two-scale expansion on the ordered edges in `Q_{2r} \ Q_r`. -/
noncomputable def twoScaleError (C : OpenComponent ω) (Φ : Fin d → C → ℝ) (w : C → ℝ)
    (c : ℝ) (α : Fin d → ℝ) (r : ℕ) : ℝ :=
  ∑ᶠ e ∈ {e : C × C | (openGraph ω).Adj e.1.val e.2.val ∧
      e.1.val ∈ cube (0 : Vertex d) (2 * r) \ cube 0 r ∧
      e.2.val ∈ cube (0 : Vertex d) (2 * r) \ cube 0 r},
    ((r : ℝ) ^ d * (w e.2 - w e.1) - (r : ℝ) ^ d *
      ∑ i, (Φ i e.2 - Φ i e.1) *
        profileGrad c α (fun k => (re e.1.val k + re e.2.val k) / 2) i) ^ 2

/-- **Rc1** (the two-scale estimate, deterministic). Cover the shell by cubes of side about
`r^(9/10)`, compare `w` with `U(y_m) + grad U(y_m) . (Φ - y_m - const)` by R4 and the corrector
bound, apply `caccioppoli_cluster` on each, then replace `grad U(y_m)` by its value at the
midpoint of the edge. The number of ordered edges in the shell is of order `r^d`. -/
def TwoScaleStatement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ c C₀ : ℝ, 0 < c → 0 < C₀ → ∃ C : ℝ, ∃ r₁ : ℕ,
    ∀ r : ℕ, r₁ ≤ r → ∀ (ω : Configuration d) (h : HasUniqueInfiniteOpenComponent ω)
      (Φ : Fin d → uniqueInfiniteComponent h → ℝ),
      IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ →
      ∀ (j : Fin d) (a b : uniqueInfiniteComponent h), a.val = 0 → b.val = Pi.single j 1 →
      ∀ w, IsDipole (uniqueInfiniteComponent h) a b w →
        (∀ (i : Fin d) (x y : uniqueInfiniteComponent h), x.val ∈ cube (0 : Vertex d) (4 * r) →
          y.val ∈ cube (0 : Vertex d) (4 * r) →
          |(Φ i x - (x.val i : ℝ)) - (Φ i y - (y.val i : ℝ))| ≤ C₀ * (r : ℝ) ^ (1 / 20 : ℝ)) →
        (∀ (i : Fin d) (x y : uniqueInfiniteComponent h), (openGraph ω).Adj x.val y.val →
          x.val ∈ cube (0 : Vertex d) (4 * r) → y.val ∈ cube (0 : Vertex d) (4 * r) →
          |Φ i y - Φ i x| ≤ C₀ * (r : ℝ) ^ (1 / 20 : ℝ)) →
        (∀ x : uniqueInfiniteComponent h, (r : ℝ) / 4 ≤ norm2 (re x.val) →
          x.val ∈ cube (0 : Vertex d) (4 * r) →
          |w x - profile c (fun i => Φ i b - Φ i a) (re x.val)|
            ≤ C₀ * (r : ℝ) ^ (-((d : ℝ) - 3 / 4))) →
        twoScaleError (uniqueInfiniteComponent h) Φ w c (fun i => Φ i b - Φ i a) r
          ≤ C * (1 + norm2 (fun i => Φ i b - Φ i a) ^ 2) * (r : ℝ) ^ ((d : ℝ) - 1 / 10)

/-- The part Rc1: what it may use, and its conclusion. -/
def TwoScale : Prop :=
  ProfileCalculus → TwoScaleStatement

/-- **Rc2** (Lemma 5.2). Almost surely the hypotheses of Rc1 hold beyond a finite scale: the
corrector input with `α = 1/20` and R5b. Rc1 is applied with a deterministic `C₀`, which the
constants of the corrector input and of R5b give; only the scale `X0` depends on `ω`. -/
def Lemma52Statement : Prop :=
    ∀ (d : ℕ) [NeZero d] (p : unitInterval), Supercritical d p →
      ∃ c C : ℝ, 0 < c ∧ ∀ᵐ ω ∂latticeBondLaw d p,
        ∀ (h : HasUniqueInfiniteOpenComponent ω) (Φ : Fin d → uniqueInfiniteComponent h → ℝ),
          IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ →
          ∀ (j : Fin d) (a b : uniqueInfiniteComponent h), a.val = 0 → b.val = Pi.single j 1 →
          ∃ w, IsDipole (uniqueInfiniteComponent h) a b w ∧ ∃ X0 : ℕ, ∀ r : ℕ, X0 ≤ r →
            twoScaleError (uniqueInfiniteComponent h) Φ w c (fun i => Φ i b - Φ i a) r
              ≤ C * (1 + norm2 (fun i => Φ i b - Φ i a) ^ 2) * (r : ℝ) ^ ((d : ℝ) - 1 / 10)

/-- The part Rc2: what it may use, and its conclusion. -/
def Lemma52 : Prop :=
  DipoleAsymptoticsStatement → TwoScaleStatement → Lemma52Statement

/-- The bound of Lemma 5.2 fails at scale `r` for the edge `e_j` at 0. -/
def lemma52Failure (ω : Configuration d) (c C : ℝ) (j : Fin d) (r : ℕ) : Prop :=
  ∃ (h : HasUniqueInfiniteOpenComponent ω) (a b : uniqueInfiniteComponent h)
    (Φ : Fin d → uniqueInfiniteComponent h → ℝ) (w : uniqueInfiniteComponent h → ℝ),
    a.val = 0 ∧ b.val = Pi.single j 1 ∧
    IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ ∧
    IsDipole (uniqueInfiniteComponent h) a b w ∧
    C * (1 + norm2 (fun i => Φ i b - Φ i a) ^ 2) * (r : ℝ) ^ ((d : ℝ) - 1 / 10)
      < twoScaleError (uniqueInfiniteComponent h) Φ w c (fun i => Φ i b - Φ i a) r

/-- **Rc3** (not written in the manuscript). The events "the bound of Lemma 5.2 fails at scale `r`" are
null measurable. Rd5 needs it: Lemma 5.2 gives a finite scale for each `ω`, and to get from this a
probability which tends to 0 the measure has to be continuous from above along these events.
The error sees only differences of `Φ` and of `w`, so it does not matter which potential is taken
(R1, with `SublinearConst` from R0). The differences of `Φ` are `grad` (Rm). The differences of
`w` are limits of finite-box solutions: every limit along a subsequence is a
bounded solution, so they all agree; whether a point is in the cluster is measurable. Rf0 can use
the same limits. -/
def Lemma52MeasurableStatement : Prop :=
    ∀ (d : ℕ) [NeZero d] (p : unitInterval), Supercritical d p →
    ∀ (c C : ℝ) (j : Fin d) (r : ℕ),
      NullMeasurableSet {ω | lemma52Failure ω c C j r} (latticeBondLaw d p)

/-- The part Rc3: what it may use, and its conclusion. -/
def Lemma52Measurable : Prop :=
  ChangedBond → DipoleFacts → GradField → Lemma52MeasurableStatement

/-! ## R-d: Lemma 5.3 -/

/-- **Rd1**. Finitely many sectors for the direction of the gradient, finitely many
caps for the position, and a lower bound of `v . grad U_a` there.
Deterministic. -/
def AngleCover : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ c : ℝ, 0 < c →
    ∃ V U : Finset (Fin d → ℝ), ∃ η θ c6 : ℝ, V.Nonempty ∧ 0 < η ∧ η ≤ 1 / 24 ∧ 0 < θ ∧
      0 < c6 ∧ (∀ u ∈ U, norm2 u = 1) ∧ (∀ v0 ∈ V, norm2 v0 = 1) ∧
      (∀ v : Fin d → ℝ, norm2 v = 1 → ∃ v0 ∈ V, norm2 (v - v0) ≤ η) ∧
      ∀ v0 ∈ V, ∀ a : Fin d → ℝ, norm2 a = 1 → ∃ u ∈ U, ∀ y : Fin d → ℝ, 0 < norm2 y →
        norm2 ((norm2 y)⁻¹ • y - u) < θ → ∀ v : Fin d → ℝ, norm2 (v - v0) ≤ 3 * η →
          c6 / norm2 y ^ d ≤ |∑ k, v k * profileGrad c a y k|

/-- `v` is nonzero and its direction is within `δ` of `v0`. -/
def HasDirection (v v0 : Fin d → ℝ) (δ : ℝ) : Prop :=
  v ≠ 0 ∧ norm2 ((norm2 v)⁻¹ • v - v0) ≤ δ

/-- **Rd2**. One sector `v0` (depending on `K`) keeps a fixed fraction of the
probability of `DensityLower`. Pigeonhole over `V`; the lower bound for the first plane is a
lower bound for the norm of `grad`. The paths have to be bridge paths: then on the good set the
first edge is open, so both its ends are cluster points and `grad` is the difference of the planes.
Uses Rm. -/
def SectorChoiceStatement : Prop :=
  ∀ (d : ℕ) [NeZero d] (p : unitInterval), Supercritical d p →
    ∀ (A C : ℕ → Vertex d) (P : ℕ → List (Vertex d)),
      (∀ᶠ K in atTop, IsBridgePath K (P K) (A K) (C K)) → DensityLower d p P →
      ∀ (V : Finset (Fin d → ℝ)) (η : ℝ), V.Nonempty →
        (∀ v : Fin d → ℝ, norm2 v = 1 → ∃ v0 ∈ V, norm2 (v - v0) ≤ η) →
        ∃ c₀ C₂ : ℝ, 0 < c₀ ∧ 0 < C₂ ∧ ∀ᶠ K : ℕ in atTop, ∃ v0 ∈ V,
          ENNReal.ofReal (Real.exp (-(C₂ * (K : ℝ) ^ (d - 1))) / V.card) ≤
            latticeBondLaw d p {ω | ∃ h : HasUniqueInfiniteOpenComponent ω,
              (0 : Vertex d) ∈ goodSet (uniqueInfiniteComponent h) K (P K) ∧
              c₀ / (K : ℝ) ^ d ≤ norm2 (grad ω ((P K).getD 0 0) ((P K).getD 1 0)) ∧
              HasDirection (grad ω ((P K).getD 0 0) ((P K).getD 1 0)) v0 η}

/-- The part Rd2: what it may use, and its conclusion. -/
def SectorChoice : Prop :=
  GradField → SectorChoiceStatement

/-- The local event `A_loc(z)`: it sees only the bonds of `Q_{R1}(z + y0)`. -/
def localEvent (K : ℕ) (P : List (Vertex d)) (y0 : Vertex d) (R1 : ℕ) (c₀ η : ℝ)
    (v0 : Fin d → ℝ) (z : Vertex d) : Set (Configuration d) :=
  {ω | InE1 K P ω z ∧ (openGraph ω).Adj (z + P.getD 0 0) (z + P.getD 1 0) ∧
    z + P.getD 0 0 ∈ boundaryCluster ω (z + y0) R1 ∧
    3 / 4 * (c₀ / (K : ℝ) ^ d)
      ≤ norm2 (localGrad ω (z + y0) R1 (z + P.getD 0 0) (z + P.getD 1 0)) ∧
    HasDirection (localGrad ω (z + y0) R1 (z + P.getD 0 0) (z + P.getD 1 0)) v0 (3 / 2 * η)}

/-- The failure of the local approximation, `E_approx(z)`. -/
def approxFailure (K : ℕ) (P : List (Vertex d)) (y0 : Vertex d) (R1 : ℕ) (c₀ η : ℝ)
    (z : Vertex d) : Set (Configuration d) :=
  {ω | ∃ h : HasUniqueInfiniteOpenComponent ω,
    (openGraph ω).Adj (z + P.getD 0 0) (z + P.getD 1 0) ∧
    ((z + P.getD 0 0 ∈ boundaryCluster ω (z + y0) R1 ∧
        z + P.getD 0 0 ∉ (uniqueInfiniteComponent h).supp) ∨
      (z + P.getD 0 0 ∈ (uniqueInfiniteComponent h).supp ∧
        η * (c₀ / (K : ℝ) ^ d) / 4 ≤
          norm2 (grad ω (z + P.getD 0 0) (z + P.getD 1 0) -
            localGrad ω (z + y0) R1 (z + P.getD 0 0) (z + P.getD 1 0))))}

/-- **Rd3**. With `R1 = floor(exp(4 C₂ K^(d-1)))` and the shift of Rb3 for the edge
`e_*`: outside `E_approx` the local event gives a good translate with the right gradient; the
failure is rare; the local event is not rare; local events at points of `(4 R1) Z^d` are
independent. `InE1` sees only `Q_K(z)`, which lies in `Q_{R1}(z + y0)`. The direction of the
local gradient is asked within `3η/2`, so that it holds on the event of Rd2 outside `E_approx`. -/
def LocalEventsStatement : Prop :=
    ∀ (d : ℕ) [NeZero d] (p : unitInterval), Supercritical d p →
    ∀ (A C : ℕ → Vertex d) (P : ℕ → List (Vertex d)),
      (∀ᶠ K in atTop, IsBridgePath K (P K) (A K) (C K)) → DensityLower d p P →
    ∀ (V : Finset (Fin d → ℝ)) (η : ℝ), V.Nonempty → 0 < η → η ≤ 1 / 24 →
      (∀ v : Fin d → ℝ, norm2 v = 1 → ∃ v0 ∈ V, norm2 (v - v0) ≤ η) →
    ∃ c₀ C₂ : ℝ, 0 < c₀ ∧ 0 < C₂ ∧ ∀ᶠ K : ℕ in atTop, ∃ v0 ∈ V, ∃ y0 : Vertex d,
      let R1 : ℕ := ⌊Real.exp (4 * C₂ * (K : ℝ) ^ (d - 1))⌋₊
      y0 ∈ cube (0 : Vertex d) (R1 / 4) ∧
      (∀ᵐ ω ∂latticeBondLaw d p, ∀ z : Vertex d,
        ω ∈ localEvent K (P K) y0 R1 c₀ η v0 z → ω ∉ approxFailure K (P K) y0 R1 c₀ η z →
        ∃ h : HasUniqueInfiniteOpenComponent ω,
          z ∈ goodSet (uniqueInfiniteComponent h) K (P K) ∧
          c₀ / (K : ℝ) ^ d / 2 ≤ norm2 (grad ω (z + (P K).getD 0 0) (z + (P K).getD 1 0)) ∧
          HasDirection (grad ω (z + (P K).getD 0 0) (z + (P K).getD 1 0)) v0 (3 * η)) ∧
      (∀ z : Vertex d, latticeBondLaw d p (approxFailure K (P K) y0 R1 c₀ η z)
          ≤ ENNReal.ofReal (Real.exp (-(5 * C₂ * (K : ℝ) ^ (d - 1))))) ∧
      (∀ z : Vertex d, ENNReal.ofReal (Real.exp (-(C₂ * (K : ℝ) ^ (d - 1))) / (2 * V.card))
          ≤ latticeBondLaw d p (localEvent K (P K) y0 R1 c₀ η v0 z)) ∧
      (∀ z, MeasurableSet (localEvent K (P K) y0 R1 c₀ η v0 z)) ∧
      iIndepSet (fun z : Vertex d =>
          localEvent K (P K) y0 R1 c₀ η v0 ((4 * (R1 : ℤ)) • z))
        (latticeBondLaw d p)

/-- The part Rd3: what it may use, and its conclusion. -/
def LocalEvents : Prop :=
  GradField → LocalCoordinates → Lemma51Statement → SectorChoiceStatement → LocalEventsStatement

/-- **Rd4** (the counting). Many of the independent events happen. Chebyshev is enough: there are
finitely many cones, so a Chernoff bound is not needed. -/
def IndependentCount : Prop :=
  ∀ (Ω ι : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ι → Set Ω), (∀ i, MeasurableSet (A i)) → iIndepSet A μ →
    ∀ (F : Finset ι) (q : ℝ), F.Nonempty → 0 < q → (∀ i ∈ F, q ≤ μ.real (A i)) →
      open Classical in
      μ.real {ω | ((F.filter fun i => ω ∈ A i).card : ℝ) < q * F.card / 2}
        ≤ 4 / (q * F.card)

/-- `G_dip(x)`: the resistance is at most `R`, and some good translate in the shell
about `x` sees a gradient of the dipole of the edge at `x` of size at least `1/R`. -/
def dipoleEvent (ω : Configuration d) (K : ℕ) (P : List (Vertex d)) (x : Vertex d)
    (j : Fin d) (r : ℕ) (R : ℝ) : Prop :=
  ∃ (h : HasUniqueInfiniteOpenComponent ω) (a b : uniqueInfiniteComponent h)
    (w : uniqueInfiniteComponent h → ℝ), a.val = x ∧ b.val = x + Pi.single j 1 ∧
    IsDipole (uniqueInfiniteComponent h) a b w ∧ w b - w a ≤ R ∧
    ∃ z ∈ goodSet (uniqueInfiniteComponent h) K P,
      z ∈ cube x (2 * r - K) ∧ z ∉ cube x (r + K) ∧
      ∃ s t : uniqueInfiniteComponent h, s.val = z + P.getD 0 0 ∧ t.val = z + P.getD 1 0 ∧
        R⁻¹ ≤ |w t - w s|

/-- **Rd5** (Lemma 5.3). Scales `r = floor(exp(B₁ K^(d-1)))`, `R = exp(B₂ K^(d-1))`.
Rd1 gives the sectors and caps, Rd3 the local events, Rd4 many of them in every cone, Markov few
failures of the approximation; Lemma 5.2 and Markov show that the edges on which the two-scale
expansion is bad are fewer than the good translates. By Rc3 the bound of Lemma 5.2 holds at scale
`r` with probability tending to 1. The cluster points 0 and `e_j` are not
assumed to be neighbours. `j` and `κ` are fixed. -/
def Lemma53Statement : Prop :=
    ∀ (d : ℕ) [NeZero d] (p : unitInterval), Supercritical d p →
    ∀ (A C : ℕ → Vertex d) (P : ℕ → List (Vertex d)),
      (∀ᶠ K in atTop, IsBridgePath K (P K) (A K) (C K)) → DensityLower d p P →
    ∃ B₁ B₂ : ℝ, 0 < B₁ ∧ 0 < B₂ ∧ ∀ (j : Fin d) (κ : ℝ), 0 < κ →
      Tendsto (fun K : ℕ => latticeBondLaw d p
        {ω | (∃ h : HasUniqueInfiniteOpenComponent ω,
              (0 : Vertex d) ∈ (uniqueInfiniteComponent h).supp ∧
              (Pi.single j 1 : Vertex d) ∈ (uniqueInfiniteComponent h).supp) ∧
            κ ≤ norm2 (grad ω 0 (Pi.single j 1)) ∧
            ¬ dipoleEvent ω K (P K) 0 j ⌊Real.exp (B₁ * (K : ℝ) ^ (d - 1))⌋₊
                (Real.exp (B₂ * (K : ℝ) ^ (d - 1)))})
        atTop (𝓝 0)

/-- The part Rd5: what it may use, and its conclusion. -/
def Lemma53 : Prop :=
  Lemma52Statement → Lemma52MeasurableStatement → AngleCover → LocalEventsStatement →
    IndependentCount → DipoleFacts → ChangedBond → GradField → Lemma53Statement

/-! ## R-e: Step 1 of Proposition 5.1 -/

/-- There is `u` harmonic inside `Q_L(x)`, with zero gradient on the good translates inside,
and with `u t - u s = 1`. -/
def Witness (ω : Configuration d) (K : ℕ) (P : List (Vertex d)) (x : Vertex d) (L : ℕ)
    (s t : Vertex d) : Prop :=
  ∃ (h : HasUniqueInfiniteOpenComponent ω) (a b : uniqueInfiniteComponent h)
    (u : uniqueInfiniteComponent h → ℝ), a.val = s ∧ b.val = t ∧
    HarmonicOnSet (uniqueInfiniteComponent h) (innerCube x L) u ∧
    (∀ z ∈ goodSet (uniqueInfiniteComponent h) K P, cube z K ⊆ innerCube x L →
      ∀ s' t' : uniqueInfiniteComponent h, s'.val = z + P.getD 0 0 → t'.val = z + P.getD 1 0 →
        u s' = u t') ∧
    u b - u a = 1

/-- The planes are sublinear at scale `N` seen from 0 (`E_sublin`). -/
def SublinearAt (ω : Configuration d) (N : ℕ) : Prop :=
  ∀ (h : HasUniqueInfiniteOpenComponent ω) (Φ : Fin d → uniqueInfiniteComponent h → ℝ),
    IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ →
    ∀ a b : uniqueInfiniteComponent h, a.val = 0 → b.val ∈ cube (0 : Vertex d) N →
      b.val ∉ innerCube (0 : Vertex d) N →
      ∀ i, |Φ i b - Φ i a - (b.val i : ℝ)| ≤ (N : ℝ) / 2

/-- **Re1**. Maximum principle: the open edges along which `u` varies lead from 0 to
the boundary of `Q_N`, and along this path the planes rise by `N/2` in some coordinate, so one
of its edges has a large gradient. `0` and `t` are joined by an open edge. -/
def EdgeSelection : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (ω : Configuration d) (h : HasUniqueInfiniteOpenComponent ω)
    (N L : ℕ), 2 ≤ N → N ≤ L → SublinearAt ω N →
    ∀ (Φ : Fin d → uniqueInfiniteComponent h → ℝ),
      IsHarmonicCoordinates (uniqueInfiniteComponent h) Φ →
    ∀ (a b : uniqueInfiniteComponent h) (u : uniqueInfiniteComponent h → ℝ),
      a.val = 0 → (openGraph ω).Adj a.val b.val →
      HarmonicOnSet (uniqueInfiniteComponent h) (innerCube 0 (2 * L)) u → u b - u a = 1 →
      ∃ s t : uniqueInfiniteComponent h, (openGraph ω).Adj s.val t.val ∧
        s.val ∈ cube (0 : Vertex d) N ∧ t.val ∈ cube (0 : Vertex d) N ∧ u s ≠ u t ∧
        ∃ i, ((N : ℝ) / 2) / (2 * d * (2 * (N : ℝ) + 1) ^ d) ≤ |Φ i t - Φ i s|

/-- **Re2**. Closing an edge with nonzero gradient keeps the cluster, and the new
gradient on it is at least the old one (it is `1 + resistance` times the old one): the new planes
are the old ones plus `(D_e Φ)` times the dipole of `e` in the closed configuration, up to
constants. -/
def ToggleEdgeStatement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (ω : Configuration d) (e : Bond d) (s t : Vertex d),
    e.1 = s(s, t) → ω e = true →
    GoodSample ω → GoodSample (setBond e false ω) → SublinearConst (setBond e false ω) →
    (∃ h : HasUniqueInfiniteOpenComponent ω, s ∈ (uniqueInfiniteComponent h).supp) →
    grad ω s t ≠ 0 →
    (∃ (h : HasUniqueInfiniteOpenComponent ω)
      (h' : HasUniqueInfiniteOpenComponent (setBond e false ω)),
      (uniqueInfiniteComponent h').supp = (uniqueInfiniteComponent h).supp) ∧
    ∀ i, |grad ω s t i| ≤ |grad (setBond e false ω) s t i|

/-- The part Re2: what it may use, and its conclusion. -/
def ToggleEdge : Prop :=
  DipoleFacts → ToggleEdgeStatement

/-- `F_j(x)`: the edge `e` at `x` is closed, its ends are cluster points with a large
gradient, and after opening it there is a witness. -/
def toggledEvent (K : ℕ) (P : List (Vertex d)) (κ : ℝ) (j : Fin d) (x : Vertex d) (L : ℕ) :
    Set (Configuration d) :=
  {ω | ∃ e : Bond d, e.1 = s(x, x + Pi.single j 1) ∧ ω e = false ∧
    (∃ h : HasUniqueInfiniteOpenComponent ω, x ∈ (uniqueInfiniteComponent h).supp ∧
      x + Pi.single j 1 ∈ (uniqueInfiniteComponent h).supp) ∧
    κ ≤ norm2 (grad ω x (x + Pi.single j 1)) ∧
    Witness (setBond e true ω) K P x L x (x + Pi.single j 1)}

/-- **Re3**. Step 1. Outside `SublinearAt N`, which has small probability by
sublinearity of the planes, the bad event at `2 L` is covered by the translates of the toggled
events: Re1, Re2 (`ω = ` the toggled configuration plus the edge), finite energy for the one
bond, and stationarity. A negation of `Determines` is a witness after rescaling. -/
def Step1Statement : Prop :=
    ∀ (d : ℕ) [NeZero d] (p : unitInterval), Supercritical d p →
    ∀ (P : ℕ → List (Vertex d)) (j0 : Fin d) (ε : ℝ), 0 < ε →
      ∃ N : ℕ, ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ K L : ℕ, 10 * N + 10 * K ≤ L →
        latticeBondLaw d p (badEvent K (P K) 0 j0 (2 * L)) ≤
          ENNReal.ofReal (ε / 2) + ENNReal.ofReal C *
            ∑ j : Fin d, latticeBondLaw d p (toggledEvent K (P K) κ j 0 (2 * L - N))

/-- The part Re3: what it may use, and its conclusion. -/
def Step1 : Prop :=
  ChangedBond → GradField → EdgeSelection → ToggleEdgeStatement → Step1Statement

/-! ## R-f: the dimension bound and the end -/

/- **Rf1** is the piece `IntegerRigidity.DimensionBoundPiece` of `Pieces.lean`
(Lemma 5.4). -/

/-- **Rf2**. The gradients on edges of `Q_L` of the functions harmonic inside lie in a
space of dimension at most the number of boundary points: such a function is determined on the
components which reach the boundary by its boundary values, and in an infinite cluster every
component of the cube reaches it. -/
def TraceDimension : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (ω : Configuration d) (C : OpenComponent ω), C.supp.Infinite →
    ∀ L : ℕ, 1 ≤ L → ∀ I : Finset (C × C),
      (∀ e ∈ I, e.1.val ∈ cube (0 : Vertex d) L ∧ e.2.val ∈ cube (0 : Vertex d) L ∧
        (openGraph ω).Adj e.1.val e.2.val) →
      ∃ W : Submodule ℝ (I → ℝ), Module.finrank ℝ W ≤ 2 * d * (2 * L + 1) ^ (d - 1) ∧
        ∀ u : C → ℝ, HarmonicOnSet C (innerCube 0 L) u →
          (fun e : I => u e.1.2 - u e.1.1) ∈ W

/-- **Rf3**. Deterministic count: the points of `Q_{L/2}` where the toggled event and the
dipole event both hold are few. For such `x` the witness plus the dipole is harmonic for `ω`
inside `Q_L`; its gradient vanishes on the good translates except those which see the toggled
edge, at most `(2K+1)^d`; Rf1, Rf2 and the energy of the dipole bound the number of translates
`z_*(x)`, and each serves at most `(4r+1)^d` points `x`. -/
def CountBoundStatement : Prop :=
    ∀ (d : ℕ), 2 ≤ d → ∀ (ω : Configuration d), SublinearConst ω →
    ∀ (K : ℕ) (P : List (Vertex d)) (A C : Vertex d), IsBridgePath K P A C →
    ∀ (κ : ℝ) (j : Fin d) (N L r : ℕ) (R : ℝ), 2 * K + 2 < r → 1 ≤ R →
      10 * N + 10 * r + 10 * K ≤ L →
      {x : Vertex d | x ∈ cube (0 : Vertex d) (L / 2) ∧
          ω ∈ toggledEvent K P κ j x (2 * L - N) ∧ dipoleEvent ω K P x j r R}.ncard
        ≤ (4 * r + 1) ^ d *
            ⌊48 * (d : ℝ) * (2 * (L : ℝ) + 1) ^ (d - 1) * ((2 * (K : ℝ) + 1) ^ d + R ^ 3)⌋₊

/-- The part Rf3: what it may use, and its conclusion. -/
def CountBound : Prop :=
  DimensionBoundPiece → TraceDimension → DipoleFacts → CountBoundStatement

/-- **Rf0** (not written in the manuscript). The two events of Rf4 are measurable up to null sets.
Without it the averaging does not follow: outer measure is only subadditive. The witness is a
finite linear system whose data are the bonds of a cube and which of its points are in the
cluster; for the dipole event the values of `w` are limits of finite-box solutions.
All other steps of R use upper bounds by subadditivity or finite energy, which hold for outer
measure, or the local events of Rd3. -/
def EventsMeasurableStatement : Prop :=
    ∀ (d : ℕ) [NeZero d] (p : unitInterval), Supercritical d p →
    ∀ (K : ℕ) (P : List (Vertex d)) (κ : ℝ) (j : Fin d) (x : Vertex d) (L r : ℕ) (R : ℝ),
      NullMeasurableSet (toggledEvent K P κ j x L) (latticeBondLaw d p) ∧
      NullMeasurableSet {ω | dipoleEvent ω K P x j r R} (latticeBondLaw d p)

/-- The part Rf0: what it may use, and its conclusion. -/
def EventsMeasurable : Prop :=
  ChangedBond → DipoleFacts → GradField → EventsMeasurableStatement

/-- **Rf4**. Averaging with stationarity gives the probability at one point. -/
def AverageBoundStatement : Prop :=
    ∀ (d : ℕ) [NeZero d] (p : unitInterval), Supercritical d p →
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (K : ℕ) (P : List (Vertex d)) (A C : Vertex d),
      IsBridgePath K P A C →
      ∀ (κ : ℝ) (j : Fin d) (N L r : ℕ) (R : ℝ), 2 * K + 2 < r → 1 ≤ R →
        10 * N + 10 * r + 10 * K ≤ L →
        latticeBondLaw d p (toggledEvent K P κ j 0 (2 * L - N) ∩
            {ω | dipoleEvent ω K P 0 j r R})
          ≤ ENNReal.ofReal (C₀ * (r : ℝ) ^ d * ((2 * (K : ℝ) + 1) ^ d + R ^ 3) / L)

/-- The part Rf4: what it may use, and its conclusion. -/
def AverageBound : Prop :=
  EventsMeasurableStatement → ChangedBond → GradField → CountBoundStatement →
    AverageBoundStatement

/-- **Rf5** (the reduction to `x₀ = 0`). `Determines` and the good set are moved by
translations. -/
def BadTranslation : Prop :=
  ∀ (d : ℕ) [NeZero d] (p : unitInterval) (K : ℕ) (P : List (Vertex d)) (x₀ : Vertex d)
    (j : Fin d) (L : ℕ),
    latticeBondLaw d p (badEvent K P x₀ j L) = latticeBondLaw d p (badEvent K P 0 j L)

/-- **Rf6** (Proposition 5.1). The assembly: Re3, then each toggled event is split by the dipole
event: Lemma 5.3 and Rf4, with `L = floor(exp(c K^d / (2 d)))`, which is much larger than
`r^d R^3` because these are exponentials of `K^(d-1)`. -/
def Assembly : Prop :=
  Step1Statement → Lemma53Statement → AverageBoundStatement → BadTranslation →
    ∀ (d : ℕ) [NeZero d] (p : unitInterval), Supercritical d p → RadiusPiece d p

end IntegerRigidity.CutR
