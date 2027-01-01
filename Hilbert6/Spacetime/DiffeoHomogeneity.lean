/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.Spacetime.DiffeomorphismTopology
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.UnitInterval

/-!
# Homogeneity of a spacetime under the diffeomorphisms connected to the identity

This file constructs the diffeomorphisms that move an isotopically small set of a spacetime `M`
into any nonempty open set (`lmm:move-into-open-set`), the geometric input to the theorem that
there are no gauge-invariant local observables.

## Main definitions

* `Hilbert6.IsSmallPerturbation`: a smooth compactly supported map `g : E → E` with
  `‖Dg‖ ≤ K < 1`, and its homeomorphism and diffeomorphism `z ↦ z + g z`.
* `Hilbert6.Spacetime.SmoothCoordinateCell`: a `C^∞` partial diffeomorphism from a Euclidean
  ball of `ℝ⁴` onto an open subset of `M`.
* `Hilbert6.Spacetime.SmoothCoordinateCell.transport`: the chart transport `f^φ` of a map of
  `ℝ⁴`, and `transportDiffeo`, the chart-transported diffeomorphism.
* `Hilbert6.Spacetime.SmoothCoordinateCell.straightLineIsotopy`: the transported straight-line
  isotopy `t ↦ F_{t g}^φ`.
* `Hilbert6.Spacetime.IsIsotopicallySmall`: a compact set carried into a smooth coordinate cell
  by a diffeomorphism connected to the identity.

## Main results

* `Hilbert6.Spacetime.exists_mem_identityComponent_apply_eq` (`thrm:homogeneity`): `Diff₀(M)`
  acts transitively on a spacetime.
* `Hilbert6.Spacetime.IsIsotopicallySmall.exists_mem_identityComponent_image_subset`
  (`lmm:move-into-open-set`).
-/

open Set Metric Filter
open scoped Manifold ContDiff NNReal Topology

namespace Hilbert6

/-! ### Small perturbations of the identity -/

section SmallPerturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/--
A small perturbation with constant K: a map g : E → E of a finite-dimensional real normed space
that is `C^∞`, has compact support, and satisfies ‖Dg(z)‖ ≤ K < 1 for every z, the norm being
the operator norm of `fderiv ℝ g z`. Its associated map is F_g = id + g, z ↦ z + g z.

The constant is a nonnegative real, the type of the constant of `ApproximatesLinearOn`.

Blueprint: def:small-perturbation
-/
structure IsSmallPerturbation (K : ℝ≥0) (g : E → E) : Prop where
  /-- The constant is less than one. -/
  lt_one : K < 1
  /-- g is `C^∞`. -/
  contDiff : ContDiff ℝ ∞ g
  /-- g has compact support. -/
  hasCompactSupport : HasCompactSupport g
  /-- ‖Dg(z)‖ ≤ K for every z. -/
  nnnorm_fderiv_le : ∀ z, ‖fderiv ℝ g z‖₊ ≤ K

namespace IsSmallPerturbation

variable {K : ℝ≥0} {g : E → E}

/-- **A small perturbation approximates the identity**: g is K-Lipschitz, F_g = id + g
approximates the identity on all of E with constant K, and E is a subsingleton or
K < ‖id⁻¹‖₊⁻¹, the side condition of `ApproximatesLinearOn.toHomeomorph`.

Blueprint: lmm:small-perturbation-approximates -/
theorem approximates (hg : IsSmallPerturbation K g) :
    LipschitzWith K g ∧
      ApproximatesLinearOn (fun z => z + g z)
        ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ K ∧
      (Subsingleton E ∨
        K < ‖(((ContinuousLinearEquiv.refl ℝ E).symm : E ≃L[ℝ] E) : E →L[ℝ] E)‖₊⁻¹) := by
  sorry

/-- The homeomorphism F_g : E ≃ₜ E of a small perturbation, `ApproximatesLinearOn.toHomeomorph`
applied to `IsSmallPerturbation.approximates`; its underlying map is z ↦ z + g z.

Blueprint: def:small-perturbation-homeomorph -/
noncomputable def toHomeomorph (hg : IsSmallPerturbation K g) : E ≃ₜ E :=
  hg.approximates.2.1.toHomeomorph (fun z => z + g z) hg.approximates.2.2

/-- **The lower bound of a small perturbation**: ‖F_g(x) - F_g(y)‖ ≥ (1 - K) ‖x - y‖.

Blueprint: lmm:small-perturbation-lower-bound -/
theorem lower_bound (hg : IsSmallPerturbation K g) (x y : E) :
    (1 - (K : ℝ)) * ‖x - y‖ ≤ ‖(x + g x) - (y + g y)‖ := by
  sorry

/-- **The derivative of a small perturbation is invertible**: F_g has derivative 1 + Dg(a) at
every a, and 1 + Dg(a) is a continuous linear equivalence of E.

Blueprint: lmm:small-perturbation-derivative -/
theorem hasFDerivAt_isInvertible (hg : IsSmallPerturbation K g) (a : E) :
    HasFDerivAt (fun z => z + g z) (1 + fderiv ℝ g a) a ∧
      (1 + fderiv ℝ g a).IsInvertible := by
  sorry

/-- The diffeomorphism of a small perturbation: F_g = id + g as a `C^∞` diffeomorphism of E
(a Mathlib `Diffeomorph` 𝓘(ℝ, E) → 𝓘(ℝ, E) of smoothness ∞), with the underlying equivalence
of `IsSmallPerturbation.toHomeomorph`. The inverse is smooth by `Homeomorph.contDiff_symm`.

Blueprint: def:small-perturbation-diffeomorphism -/
noncomputable def toDiffeomorph (hg : IsSmallPerturbation K g) :
    Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ where
  toEquiv := hg.toHomeomorph.toEquiv
  contMDiff_toFun := by
    rw [contMDiff_iff_contDiff]
    exact contDiff_id.add hg.contDiff
  contMDiff_invFun := by
    rw [contMDiff_iff_contDiff]
    refine hg.toHomeomorph.contDiff_symm
      (f₀' := fun a => (hg.hasFDerivAt_isInvertible a).2.choose) (fun a => ?_)
      (contDiff_id.add hg.contDiff)
    rw [(hg.hasFDerivAt_isInvertible a).2.choose_spec]
    exact (hg.hasFDerivAt_isInvertible a).1

/-- The underlying map of the diffeomorphism of a small perturbation is z ↦ z + g z.

Blueprint: def:small-perturbation-diffeomorphism -/
theorem toDiffeomorph_apply (hg : IsSmallPerturbation K g) (z : E) :
    hg.toDiffeomorph z = z + g z :=
  rfl

/-- **A small perturbation is the identity off its support**: for z ∉ tsupport g,
F_g(z) = z and F_g⁻¹(z) = z.

Blueprint: lmm:small-perturbation-support -/
theorem toDiffeomorph_apply_of_notMem_tsupport (hg : IsSmallPerturbation K g) {z : E}
    (hz : z ∉ tsupport g) : hg.toDiffeomorph z = z ∧ hg.toDiffeomorph.symm z = z := by
  sorry

/-- **Scaling a small perturbation**: for t ∈ [0, 1], t g is a small perturbation with constant
t K, tsupport (t g) ⊆ tsupport g, and F_{0 · g} = id.

Blueprint: lmm:small-perturbation-scale -/
theorem smul (hg : IsSmallPerturbation K g) (t : unitInterval) :
    IsSmallPerturbation (unitInterval.toNNReal t * K) (fun z => (t : ℝ) • g z) ∧
      tsupport (fun z => (t : ℝ) • g z) ⊆ tsupport g ∧
      (fun z => z + ((0 : unitInterval) : ℝ) • g z) = id := by
  sorry

/-- **The inverse estimate along the straight-line isotopy**: with F_t the diffeomorphism of the
small perturbation t g and G a bound for ‖g‖,
‖F_t⁻¹(z) - F_s⁻¹(w)‖ ≤ (‖z - w‖ + |t - s| G) / (1 - K).

Blueprint: lmm:small-perturbation-isotopy-estimate -/
theorem norm_symm_sub_symm_le (hg : IsSmallPerturbation K g) {G : ℝ}
    (hG : ∀ z, ‖g z‖ ≤ G) (s t : unitInterval) (z w : E) :
    ‖(hg.smul t).1.toDiffeomorph.symm z - (hg.smul s).1.toDiffeomorph.symm w‖ ≤
      (‖z - w‖ + |(t : ℝ) - s| * G) / (1 - (K : ℝ)) := by
  sorry

/-- **The straight-line isotopy is jointly continuous**: with F_t the diffeomorphism of t g,
(t, z) ↦ F_t(z) and (t, z) ↦ F_t⁻¹(z) are continuous on [0, 1] × E.

Blueprint: lmm:small-perturbation-isotopy-continuous -/
theorem continuous_isotopy (hg : IsSmallPerturbation K g) :
    Continuous (fun p : unitInterval × E => (hg.smul p.1).1.toDiffeomorph p.2) ∧
      Continuous (fun p : unitInterval × E => (hg.smul p.1).1.toDiffeomorph.symm p.2) := by
  sorry

end IsSmallPerturbation

/-! ### Bump perturbations -/

/-- **The derivative of a bump function** is bounded, and vanishes outside the closed ball
closedBall c R, R being the outer radius (so tsupport β = closedBall c R).

Blueprint: lmm:bump-derivative-bound -/
theorem exists_nnnorm_fderiv_bump_le {c : E} (β : ContDiffBump c) :
    ∃ C : ℝ≥0, (∀ z, ‖fderiv ℝ β z‖₊ ≤ C) ∧
      ∀ z, β.rOut < ‖z - c‖ → fderiv ℝ β z = 0 := by
  sorry

/-- **A bump translation**: for β a smooth bump function at z₀ with outer radius R and C a bound
for ‖Dβ‖, every v with C ‖v‖ < 1 gives the small perturbation g_v(z) = β(z) v with constant
C ‖v‖, supported in closedBall z₀ R, with F_{g_v}(z₀) = z₀ + v.

Blueprint: lmm:bump-translation -/
theorem isSmallPerturbation_bump_smul {z₀ : E} (β : ContDiffBump z₀) {C : ℝ≥0}
    (hC : ∀ z, ‖fderiv ℝ β z‖₊ ≤ C) {v : E} (hv : C * ‖v‖₊ < 1) :
    IsSmallPerturbation (C * ‖v‖₊) (fun z => β z • v) ∧
      tsupport (fun z => β z • v) ⊆ closedBall z₀ β.rOut ∧
      z₀ + β z₀ • v = z₀ + v := by
  sorry

/-- The contraction factor s = 1 / (2 (1 + C R)) of a bump contraction.

Blueprint: lmm:bump-contraction-derivative -/
noncomputable def bumpContractionFactor (C R : ℝ) : ℝ :=
  1 / (2 * (1 + C * R))

/-- The bump contraction g(z) = -s β(z) (z - c), for β a bump function at c with outer radius
R and s = 1 / (2 (1 + C R)) (`bumpContractionFactor`).

Blueprint: lmm:bump-contraction-derivative -/
noncomputable def bumpContraction {c : E} (β : ContDiffBump c) (C : ℝ≥0) : E → E :=
  fun z => (-bumpContractionFactor C β.rOut * β z) • (z - c)

/-- **The derivative of a bump contraction**: for β the bump function at c with radii ρ < R and
C a bound for ‖Dβ‖, the map g(z) = -s β(z) (z - c) is `C^∞`, with
Dg(z) = -s (β(z) id + Dβ(z).smulRight (z - c)) and ‖Dg(z)‖ ≤ 1/2.

Blueprint: lmm:bump-contraction-derivative -/
theorem bumpContraction_fderiv {c : E} (β : ContDiffBump c) {C : ℝ≥0}
    (hC : ∀ z, ‖fderiv ℝ β z‖₊ ≤ C) :
    ContDiff ℝ ∞ (bumpContraction β C) ∧
      (∀ z, fderiv ℝ (bumpContraction β C) z =
        -bumpContractionFactor C β.rOut •
          (β z • ContinuousLinearMap.id ℝ E + (fderiv ℝ β z).smulRight (z - c))) ∧
      ∀ z, ‖fderiv ℝ (bumpContraction β C) z‖ ≤ 1 / 2 := by
  sorry

/-- **A bump contraction**: s ∈ (0, 1), the bump contraction g is a small perturbation with
constant 1/2 supported in closedBall c R, and F_g(z) = c + (1 - s)(z - c) for ‖z - c‖ ≤ ρ,
ρ < R being the radii of β.

Blueprint: lmm:bump-contraction -/
theorem isSmallPerturbation_bumpContraction {c : E} (β : ContDiffBump c) {C : ℝ≥0}
    (hC : ∀ z, ‖fderiv ℝ β z‖₊ ≤ C) :
    bumpContractionFactor C β.rOut ∈ Ioo (0 : ℝ) 1 ∧
      IsSmallPerturbation (1 / 2) (bumpContraction β C) ∧
      tsupport (bumpContraction β C) ⊆ closedBall c β.rOut ∧
      ∀ z ∈ closedBall c β.rIn,
        z + bumpContraction β C z = c + (1 - bumpContractionFactor C β.rOut) • (z - c) := by
  sorry

end SmallPerturbation

/-- **Iterating a contraction**: if F(z) = c + (1 - s)(z - c) on closedBall c ρ with s ∈ (0, 1),
then F^[n](z) = c + (1 - s)ⁿ (z - c) there, and every subset of closedBall c ρ is carried into
ball c ε by some iterate.

Blueprint: lmm:bump-contraction-iterate -/
theorem iterate_contraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : E}
    {ρ s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {F : E → E}
    (hF : ∀ z ∈ closedBall c ρ, F z = c + (1 - s) • (z - c)) :
    (∀ n : ℕ, ∀ z ∈ closedBall c ρ, F^[n] z = c + (1 - s) ^ n • (z - c)) ∧
      ∀ T ⊆ closedBall c ρ, ∀ ε > 0, ∃ n : ℕ, F^[n] '' T ⊆ ball c ε := by
  sorry

/-- **Radii in a cell**: a compact subset T of ball z r lies in closedBall z ρ for some
0 < ρ < R < r.

Blueprint: lmm:coordinate-cell-radii -/
theorem exists_radii_of_isCompact_subset_ball {z : SpacetimeModel} {r : ℝ} (hr : 0 < r)
    {T : Set SpacetimeModel} (hT : IsCompact T) (hTB : T ⊆ ball z r) :
    ∃ ρ R : ℝ, 0 < ρ ∧ ρ < R ∧ R < r ∧ T ⊆ closedBall z ρ := by
  sorry

/-- **Shrinking in coordinates**: a compact subset T of ball z r is carried into ball z ε by an
iterate of F_g, for a small perturbation g of ℝ⁴ supported in ball z r.

Blueprint: lmm:coordinate-cell-euclidean-shrink -/
theorem exists_isSmallPerturbation_iterate_image_subset_ball {z : SpacetimeModel} {r : ℝ}
    (hr : 0 < r) {T : Set SpacetimeModel} (hT : IsCompact T) (hTB : T ⊆ ball z r) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (g : SpacetimeModel → SpacetimeModel) (K : ℝ≥0), IsSmallPerturbation K g ∧
      tsupport g ⊆ ball z r ∧ ∃ n : ℕ, (fun w => w + g w)^[n] '' T ⊆ ball z ε := by
  sorry

namespace Spacetime

/-! ### The diffeomorphism group -/

namespace DiffeoGroup

variable {M : Spacetime}

/-- **Powers in the diffeomorphism group**: (ψⁿ)(x) = ψ^[n](x).

Blueprint: lmm:diffeomorphism-group-pow-apply -/
theorem pow_apply (ψ : DiffeoGroup M) (n : ℕ) (x : M.Carrier) :
    (ψ ^ n).toDiffeo x = (⇑ψ.toDiffeo)^[n] x := by
  sorry

/-- **A jointly continuous family is a continuous path**: if (t, x) ↦ Φ(t)(x) and
(t, x) ↦ Φ(t)⁻¹(x) are continuous on [0, 1] × M, then Φ : [0, 1] → Diff(M) is continuous.

Blueprint: lmm:isotopy-continuous -/
theorem continuous_of_continuous_uncurry (Φ : unitInterval → DiffeoGroup M)
    (h : Continuous fun p : unitInterval × M.Carrier => (Φ p.1).toDiffeo p.2)
    (h_inv : Continuous fun p : unitInterval × M.Carrier => (Φ p.1)⁻¹.toDiffeo p.2) :
    Continuous Φ := by
  sorry

/-- **A path from the identity stays in the identity component**: if Φ : [0, 1] → Diff(M) is
continuous with Φ(0) = 1, then Φ(t) ∈ Diff₀(M) for every t.

Blueprint: lmm:isotopy-identity-component -/
theorem mem_identityComponent_of_continuous (Φ : unitInterval → DiffeoGroup M)
    (hΦ : Continuous Φ) (h₀ : Φ 0 = 1) (t : unitInterval) :
    Φ t ∈ identityComponent M := by
  sorry

end DiffeoGroup

/-! ### Smooth coordinate cells and chart transport -/

/--
A smooth coordinate cell (z, r, φ) of a spacetime M: a point z ∈ ℝ⁴, a radius r > 0, and a
`C^∞` partial diffeomorphism φ from ℝ⁴ to M (a Mathlib `PartialDiffeomorph` 𝓘(ℝ, ℝ⁴) → I of
smoothness ∞, I the model with corners of M) whose source is the Euclidean ball ball z r. Its
cell is the target V = φ(ball z r), an open subset of M.

The notion does not refer to the atlas; `exists_smoothCoordinateCell_extChartAt` produces cells
from atlas charts.

Implementation note: the source is fixed by the equation field `source_eq`, so that a cell can
be built from a partial diffeomorphism whose source is the ball only propositionally, such as a
restriction of an atlas chart.

Blueprint: def:smooth-coordinate-cell
-/
structure SmoothCoordinateCell (M : Spacetime) where
  /-- The centre z ∈ ℝ⁴ of the ball. -/
  centre : SpacetimeModel
  /-- The radius r of the ball. -/
  radius : ℝ
  /-- The radius is positive. -/
  radius_pos : 0 < radius
  /-- The `C^∞` partial diffeomorphism φ from ℝ⁴ to M. -/
  φ : PartialDiffeomorph 𝓘(ℝ, SpacetimeModel) M.model SpacetimeModel M.Carrier ∞
  /-- The source of φ is the ball of radius r about z. -/
  source_eq : φ.source = ball centre radius

namespace SmoothCoordinateCell

variable {M : Spacetime}

open Classical in
/-- The chart transport f^φ : M → M of a map f of ℝ⁴ through a smooth coordinate cell:
f^φ(x) = φ(f(φ⁻¹(x))) for x in the target V of φ, and f^φ(x) = x otherwise.

Blueprint: def:chart-transport -/
noncomputable def transport (σ : SmoothCoordinateCell M)
    (f : SpacetimeModel → SpacetimeModel) : M.Carrier → M.Carrier :=
  fun x => if x ∈ σ.φ.target then σ.φ (f (σ.φ.symm x)) else x

/-- **Chart transport of a bijection supported in the ball**: for f a bijection of ℝ⁴ that is
the identity outside a set K ⊆ B = ball z r,
(1) f(K) ⊆ K and f(B) ⊆ B; (3) f^φ(x) = x for x ∉ φ(K);
(4) for x ∈ V, f^φ(x) ∈ V and φ⁻¹(f^φ(x)) = f(φ⁻¹(x)).
Item (2), which needs K compact, is `SmoothCoordinateCell.isCompact_image_of_subset_ball`.

Blueprint: lmm:chart-transport-basic -/
theorem transport_basic (σ : SmoothCoordinateCell M) (f : SpacetimeModel ≃ SpacetimeModel)
    {K : Set SpacetimeModel} (hKB : K ⊆ ball σ.centre σ.radius) (hf : ∀ w ∉ K, f w = w) :
    (f '' K ⊆ K ∧ f '' ball σ.centre σ.radius ⊆ ball σ.centre σ.radius) ∧
      (∀ x ∉ σ.φ '' K, σ.transport f x = x) ∧
      (∀ x ∈ σ.φ.target,
        σ.transport f x ∈ σ.φ.target ∧ σ.φ.symm (σ.transport f x) = f (σ.φ.symm x)) := by
  sorry

/-- **The image of a compact subset of the ball** (item (2) of the chart transport of a
compactly supported bijection): for K ⊆ ball z r compact, φ(K) is a compact, closed subset of
the target V.

Blueprint: lmm:chart-transport-basic -/
theorem isCompact_image_of_subset_ball (σ : SmoothCoordinateCell M) {K : Set SpacetimeModel}
    (hK : IsCompact K) (hKB : K ⊆ ball σ.centre σ.radius) :
    IsCompact (σ.φ '' K) ∧ IsClosed (σ.φ '' K) ∧ σ.φ '' K ⊆ σ.φ.target := by
  sorry

/-- **Chart transport of the identity** is the identity: id^φ = id.

Blueprint: lmm:chart-transport-comp -/
theorem transport_id (σ : SmoothCoordinateCell M) : σ.transport id = id := by
  sorry

/-- **Chart transport is functorial**: for a bijection f of ℝ⁴ and a bijection f' of ℝ⁴ that
is the identity outside a set K' ⊆ ball z r, (f ∘ f')^φ = f^φ ∘ f'^φ. No condition on f is
needed: f' maps the ball into itself, so f^φ is evaluated on the target of φ.

Blueprint: lmm:chart-transport-comp -/
theorem transport_comp (σ : SmoothCoordinateCell M) (f f' : SpacetimeModel ≃ SpacetimeModel)
    {K' : Set SpacetimeModel} (hK'B : K' ⊆ ball σ.centre σ.radius)
    (hf' : ∀ w ∉ K', f' w = w) :
    σ.transport (f ∘ f') = σ.transport f ∘ σ.transport f' := by
  sorry

/-- **Chart transport of inverses and iterates**: for f a bijection of ℝ⁴ that is the identity
outside a set K ⊆ ball z r, f⁻¹ is the identity outside K, (f⁻¹)^φ is a two-sided inverse
of f^φ, and (f^[n])^φ = (f^φ)^[n].

Blueprint: lmm:chart-transport-inverse-pow -/
theorem transport_symm_iterate (σ : SmoothCoordinateCell M)
    (f : SpacetimeModel ≃ SpacetimeModel) {K : Set SpacetimeModel}
    (hKB : K ⊆ ball σ.centre σ.radius) (hf : ∀ w ∉ K, f w = w) :
    (∀ w ∉ K, f.symm w = w) ∧
      (Function.LeftInverse (σ.transport f.symm) (σ.transport f) ∧
        Function.RightInverse (σ.transport f.symm) (σ.transport f)) ∧
      ∀ n : ℕ, σ.transport ((⇑f)^[n]) = (σ.transport f)^[n] := by
  sorry

/-- **Chart transport is smooth on the cell**: for f a `C^∞` diffeomorphism of ℝ⁴ that is the
identity outside a set K ⊆ ball z r, f^φ is `C^∞` on the target V.

Blueprint: lmm:chart-transport-smooth-source -/
theorem contMDiffOn_transport (σ : SmoothCoordinateCell M)
    (f : Diffeomorph 𝓘(ℝ, SpacetimeModel) 𝓘(ℝ, SpacetimeModel) SpacetimeModel SpacetimeModel ∞)
    {K : Set SpacetimeModel} (hKB : K ⊆ ball σ.centre σ.radius)
    (hf : ∀ w ∉ K, f w = w) :
    ContMDiffOn M.model M.model ∞ (σ.transport f) σ.φ.target := by
  sorry

/-- **Chart transport of a diffeomorphism is smooth**: for f a `C^∞` diffeomorphism of ℝ⁴ that
is the identity outside a compact set K ⊆ ball z r, f^φ : M → M is `C^∞`.

Blueprint: lmm:chart-transport-smooth -/
theorem contMDiff_transport (σ : SmoothCoordinateCell M)
    (f : Diffeomorph 𝓘(ℝ, SpacetimeModel) 𝓘(ℝ, SpacetimeModel) SpacetimeModel SpacetimeModel ∞)
    {K : Set SpacetimeModel} (hK : IsCompact K) (hKB : K ⊆ ball σ.centre σ.radius)
    (hf : ∀ w ∉ K, f w = w) :
    ContMDiff M.model M.model ∞ (σ.transport f) := by
  sorry

/-- The chart-transported diffeomorphism: for f a `C^∞` diffeomorphism of ℝ⁴ that is the
identity outside a compact set K ⊆ ball z r, the chart transport f^φ as a `C^∞` diffeomorphism
of M, with inverse (f⁻¹)^φ. Its element of Diff(M) is `DiffeoGroup.ofDiffeo`.

Blueprint: def:chart-transport-diffeomorphism -/
noncomputable def transportDiffeo (σ : SmoothCoordinateCell M)
    (f : Diffeomorph 𝓘(ℝ, SpacetimeModel) 𝓘(ℝ, SpacetimeModel) SpacetimeModel SpacetimeModel ∞)
    {K : Set SpacetimeModel} (hK : IsCompact K) (hKB : K ⊆ ball σ.centre σ.radius)
    (hf : ∀ w ∉ K, f w = w) : Diffeo M M where
  toFun := σ.transport f
  invFun := σ.transport f.symm
  left_inv := (σ.transport_symm_iterate f.toEquiv hKB hf).2.1.1
  right_inv := (σ.transport_symm_iterate f.toEquiv hKB hf).2.1.2
  contMDiff_toFun := σ.contMDiff_transport f hK hKB hf
  contMDiff_invFun :=
    σ.contMDiff_transport f.symm hK hKB (σ.transport_symm_iterate f.toEquiv hKB hf).1

/-- The chart-transported diffeomorphism acts as the chart transport f^φ.

Blueprint: def:chart-transport-diffeomorphism -/
theorem transportDiffeo_apply (σ : SmoothCoordinateCell M)
    (f : Diffeomorph 𝓘(ℝ, SpacetimeModel) 𝓘(ℝ, SpacetimeModel) SpacetimeModel SpacetimeModel ∞)
    {K : Set SpacetimeModel} (hK : IsCompact K) (hKB : K ⊆ ball σ.centre σ.radius)
    (hf : ∀ w ∉ K, f w = w) (x : M.Carrier) :
    σ.transportDiffeo f hK hKB hf x = σ.transport f x :=
  rfl

/-- The inverse of the chart-transported diffeomorphism acts as (f⁻¹)^φ.

Blueprint: def:chart-transport-diffeomorphism -/
theorem transportDiffeo_symm_apply (σ : SmoothCoordinateCell M)
    (f : Diffeomorph 𝓘(ℝ, SpacetimeModel) 𝓘(ℝ, SpacetimeModel) SpacetimeModel SpacetimeModel ∞)
    {K : Set SpacetimeModel} (hK : IsCompact K) (hKB : K ⊆ ball σ.centre σ.radius)
    (hf : ∀ w ∉ K, f w = w) (x : M.Carrier) :
    (σ.transportDiffeo f hK hKB hf).symm x = σ.transport f.symm x :=
  rfl

/-- **Chart transport of an isotopy is continuous on the cell**: for bijections f_t of ℝ⁴,
t ∈ [0, 1], each the identity outside a set K ⊆ ball z r, with (t, w) ↦ f_t(w) jointly
continuous, (t, x) ↦ f_t^φ(x) is continuous on [0, 1] × V.

Blueprint: lmm:chart-transport-isotopy-continuous-source -/
theorem continuousOn_transport_isotopy (σ : SmoothCoordinateCell M)
    (f : unitInterval → SpacetimeModel ≃ SpacetimeModel) {K : Set SpacetimeModel}
    (hKB : K ⊆ ball σ.centre σ.radius) (hf : ∀ t, ∀ w ∉ K, f t w = w)
    (hcont : Continuous fun p : unitInterval × SpacetimeModel => f p.1 p.2) :
    ContinuousOn (fun p : unitInterval × M.Carrier => σ.transport (f p.1) p.2)
      (univ ×ˢ σ.φ.target) := by
  sorry

/-- **Chart transport of an isotopy is jointly continuous**: for bijections f_t of ℝ⁴,
t ∈ [0, 1], each the identity outside a compact set K ⊆ ball z r, with (t, w) ↦ f_t(w) jointly
continuous, (t, x) ↦ f_t^φ(x) is continuous on [0, 1] × M.

Blueprint: lmm:chart-transport-isotopy-continuous -/
theorem continuous_transport_isotopy (σ : SmoothCoordinateCell M)
    (f : unitInterval → SpacetimeModel ≃ SpacetimeModel) {K : Set SpacetimeModel}
    (hK : IsCompact K) (hKB : K ⊆ ball σ.centre σ.radius) (hf : ∀ t, ∀ w ∉ K, f t w = w)
    (hcont : Continuous fun p : unitInterval × SpacetimeModel => f p.1 p.2) :
    Continuous (fun p : unitInterval × M.Carrier => σ.transport (f p.1) p.2) := by
  sorry

/-- The transported straight-line isotopy Φ_g : [0, 1] → Diff(M), Φ_g(t) = `ofDiffeo` F_t^φ,
for g a small perturbation of ℝ⁴ with tsupport g ⊆ ball z r and F_t the diffeomorphism of the
small perturbation t g, the identity outside the compact set tsupport g.

Blueprint: def:chart-transport-straight-line-isotopy -/
noncomputable def straightLineIsotopy (σ : SmoothCoordinateCell M)
    {g : SpacetimeModel → SpacetimeModel} {K : ℝ≥0} (hg : IsSmallPerturbation K g)
    (hgB : tsupport g ⊆ ball σ.centre σ.radius) (t : unitInterval) : DiffeoGroup M :=
  DiffeoGroup.ofDiffeo <|
    σ.transportDiffeo (hg.smul t).1.toDiffeomorph hg.hasCompactSupport.isCompact hgB
      fun _ hw => ((hg.smul t).1.toDiffeomorph_apply_of_notMem_tsupport
        fun h => hw ((hg.smul t).2.1 h)).1

/-- **Endpoints and inverses of the transported isotopy**: Φ_g(0) = 1,
Φ_g(1) = `ofDiffeo` F_g^φ, and Φ_g(t)⁻¹(x) = (F_t⁻¹)^φ(x).

Blueprint: lmm:chart-transport-straight-line-isotopy-apply -/
theorem straightLineIsotopy_apply (σ : SmoothCoordinateCell M)
    {g : SpacetimeModel → SpacetimeModel} {K : ℝ≥0} (hg : IsSmallPerturbation K g)
    (hgB : tsupport g ⊆ ball σ.centre σ.radius) :
    σ.straightLineIsotopy hg hgB 0 = 1 ∧
      σ.straightLineIsotopy hg hgB 1 =
        DiffeoGroup.ofDiffeo (σ.transportDiffeo hg.toDiffeomorph hg.hasCompactSupport.isCompact
          hgB fun _ hw => (hg.toDiffeomorph_apply_of_notMem_tsupport hw).1) ∧
      ∀ (t : unitInterval) (x : M.Carrier),
        (σ.straightLineIsotopy hg hgB t)⁻¹.toDiffeo x =
          σ.transport (hg.smul t).1.toDiffeomorph.symm x := by
  sorry

/-- **The transported isotopy is jointly continuous**: (t, x) ↦ Φ_g(t)(x) and
(t, x) ↦ Φ_g(t)⁻¹(x) are continuous on [0, 1] × M.

Blueprint: lmm:chart-transport-straight-line-isotopy-continuous -/
theorem continuous_straightLineIsotopy_uncurry (σ : SmoothCoordinateCell M)
    {g : SpacetimeModel → SpacetimeModel} {K : ℝ≥0} (hg : IsSmallPerturbation K g)
    (hgB : tsupport g ⊆ ball σ.centre σ.radius) :
    Continuous (fun p : unitInterval × M.Carrier =>
        (σ.straightLineIsotopy hg hgB p.1).toDiffeo p.2) ∧
      Continuous (fun p : unitInterval × M.Carrier =>
        (σ.straightLineIsotopy hg hgB p.1)⁻¹.toDiffeo p.2) := by
  sorry

/-- **Transported small perturbations are connected to the identity**: for g a small
perturbation of ℝ⁴ with tsupport g ⊆ ball z r, `ofDiffeo` F_g^φ ∈ Diff₀(M).

Blueprint: lmm:chart-transport-identity-component -/
theorem ofDiffeo_transportDiffeo_mem_identityComponent (σ : SmoothCoordinateCell M)
    {g : SpacetimeModel → SpacetimeModel} {K : ℝ≥0} (hg : IsSmallPerturbation K g)
    (hgB : tsupport g ⊆ ball σ.centre σ.radius) :
    DiffeoGroup.ofDiffeo (σ.transportDiffeo hg.toDiffeomorph hg.hasCompactSupport.isCompact
        hgB fun _ hw => (hg.toDiffeomorph_apply_of_notMem_tsupport hw).1) ∈
      DiffeoGroup.identityComponent M := by
  sorry

/-- **Small translations in a cell**: there is δ > 0 such that for every v ∈ ℝ⁴ with ‖v‖ < δ
some ψ ∈ Diff₀(M) has ψ(φ(z)) = φ(z + v).

Blueprint: lmm:homogeneity-translate -/
theorem exists_translate (σ : SmoothCoordinateCell M) :
    ∃ δ > 0, ∀ v : SpacetimeModel, ‖v‖ < δ →
      ∃ ψ ∈ DiffeoGroup.identityComponent M, ψ.toDiffeo (σ.φ σ.centre) = σ.φ (σ.centre + v) := by
  sorry

/-- **Neighbourhoods of the centre of a cell**: for every neighbourhood W of c = φ(z) there is
ε ∈ (0, r] with φ(ball z ε) ⊆ W.

Blueprint: lmm:coordinate-cell-centre-nhds -/
theorem exists_image_ball_subset (σ : SmoothCoordinateCell M) {W : Set M.Carrier}
    (hW : W ∈ 𝓝 (σ.φ σ.centre)) :
    ∃ ε ∈ Ioc 0 σ.radius, σ.φ '' ball σ.centre ε ⊆ W := by
  sorry

/-- **Shrinking in the spacetime**: for T a compact subset of ball z r and ε > 0, some
ψ ∈ Diff₀(M) has ψ(x) ∈ V and φ⁻¹(ψ(x)) ∈ ball z ε for every x ∈ φ(T).

Blueprint: lmm:coordinate-cell-shrink -/
theorem exists_shrink (σ : SmoothCoordinateCell M) {T : Set SpacetimeModel} (hT : IsCompact T)
    (hTB : T ⊆ ball σ.centre σ.radius) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ ∈ DiffeoGroup.identityComponent M, ∀ x ∈ σ.φ '' T,
      ψ.toDiffeo x ∈ σ.φ.target ∧ σ.φ.symm (ψ.toDiffeo x) ∈ ball σ.centre ε := by
  sorry

/-- **Contracting inside a cell**: for T a compact subset of ball z r and every neighbourhood W
of c = φ(z), some ψ ∈ Diff₀(M) has ψ(φ(T)) ⊆ W.

Blueprint: lmm:coordinate-cell-contraction -/
theorem exists_image_subset_of_mem_nhds (σ : SmoothCoordinateCell M) {T : Set SpacetimeModel}
    (hT : IsCompact T) (hTB : T ⊆ ball σ.centre σ.radius) {W : Set M.Carrier}
    (hW : W ∈ 𝓝 (σ.φ σ.centre)) :
    ∃ ψ ∈ DiffeoGroup.identityComponent M, ψ.toDiffeo '' (σ.φ '' T) ⊆ W := by
  sorry

end SmoothCoordinateCell

variable {M : Spacetime}

/-- **Atlas charts give coordinate cells**: for φ = `extChartAt` I x₀ and ball z r contained in
its target, the restriction of φ⁻¹ to ball z r (`PartialEquiv.restr` of φ.symm) is a smooth
coordinate cell (z, r, ·) that agrees with φ⁻¹ on the ball and has target
{x ∈ source φ | φ(x) ∈ ball z r}.

Blueprint: lmm:chart-ball-cell -/
theorem exists_smoothCoordinateCell_extChartAt (x₀ : M.Carrier) (z : SpacetimeModel) {r : ℝ}
    (hr : 0 < r) (hball : ball z r ⊆ (extChartAt M.model x₀).target) :
    ∃ σ : SmoothCoordinateCell M, σ.centre = z ∧ σ.radius = r ∧
      (∀ w ∈ ball z r, σ.φ w = (extChartAt M.model x₀).symm w) ∧
      σ.φ.target = {x ∈ (extChartAt M.model x₀).source | extChartAt M.model x₀ x ∈ ball z r} := by
  sorry

/-- **Nearby points are related**: every x ∈ M has a neighbourhood W such that for every y ∈ W
some ψ ∈ Diff₀(M) has ψ(x) = y.

Blueprint: lmm:homogeneity-local -/
theorem exists_mem_nhds_forall_exists_mem_identityComponent (x : M.Carrier) :
    ∃ W ∈ 𝓝 x, ∀ y ∈ W, ∃ ψ ∈ DiffeoGroup.identityComponent M, ψ.toDiffeo x = y := by
  sorry

/-- **Homogeneity of a spacetime under Diff₀**: for all x, y ∈ M some ψ ∈ Diff₀(M) has
ψ(x) = y.

Blueprint: thrm:homogeneity -/
theorem exists_mem_identityComponent_apply_eq (x y : M.Carrier) :
    ∃ ψ ∈ DiffeoGroup.identityComponent M, ψ.toDiffeo x = y := by
  sorry

/-! ### Isotopically small sets -/

/-- A set K of points of M is isotopically small via ψ₀ ∈ Diff(M) and a smooth coordinate cell
(z, r, φ) when K is compact and ψ₀(K) ⊆ target φ. `IsIsotopicallySmall` asks in addition that
ψ₀ lie in Diff₀(M).

Blueprint: def:isotopically-small -/
structure IsIsotopicallySmallVia (K : Set M.Carrier) (ψ₀ : DiffeoGroup M)
    (σ : SmoothCoordinateCell M) : Prop where
  /-- K is compact. -/
  isCompact : IsCompact K
  /-- ψ₀ carries K into the cell. -/
  image_subset : ψ₀.toDiffeo '' K ⊆ σ.φ.target

/-- A set K of points of the spacetime M is isotopically small when it is isotopically small via
some ψ₀ ∈ Diff₀(M) and some smooth coordinate cell: K is compact and carried into a smooth
coordinate cell by a diffeomorphism connected to the identity.

Blueprint: def:isotopically-small -/
def IsIsotopicallySmall (M : Spacetime) (K : Set M.Carrier) : Prop :=
  ∃ ψ₀ ∈ DiffeoGroup.identityComponent M, ∃ σ : SmoothCoordinateCell M,
    IsIsotopicallySmallVia K ψ₀ σ

/-- **The image of an isotopically small set in its ball**: if K is isotopically small via ψ₀ and
(z, r, φ), then T = φ⁻¹(ψ₀(K)) is a compact subset of ball z r with φ(T) = ψ₀(K).

Blueprint: lmm:isotopically-small-compact-image -/
theorem IsIsotopicallySmallVia.isCompact_image_symm {K : Set M.Carrier} {ψ₀ : DiffeoGroup M}
    {σ : SmoothCoordinateCell M} (h : IsIsotopicallySmallVia K ψ₀ σ) :
    IsCompact (σ.φ.symm '' (ψ₀.toDiffeo '' K)) ∧
      σ.φ.symm '' (ψ₀.toDiffeo '' K) ⊆ ball σ.centre σ.radius ∧
      σ.φ '' (σ.φ.symm '' (ψ₀.toDiffeo '' K)) = ψ₀.toDiffeo '' K := by
  sorry

/-- **Moving an isotopically small set into an open set**: an isotopically small set K is
carried into any nonempty open set W of M by some ψ ∈ Diff₀(M).

Blueprint: lmm:move-into-open-set -/
theorem IsIsotopicallySmall.exists_mem_identityComponent_image_subset {K : Set M.Carrier}
    (hK : M.IsIsotopicallySmall K) {W : Set M.Carrier} (hW : IsOpen W) (hW' : W.Nonempty) :
    ∃ ψ ∈ DiffeoGroup.identityComponent M, ψ.toDiffeo '' K ⊆ W := by
  sorry

end Spacetime

end Hilbert6
