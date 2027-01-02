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
* `Hilbert6.Spacetime.DiffeoGroup.IsSupportedIn`: a diffeomorphism that is the identity outside a
  compact subset of a set W.

## Main results

* `Hilbert6.Spacetime.exists_mem_identityComponent_apply_eq` (`thrm:homogeneity`): `Diff₀(M)`
  acts transitively on a spacetime.
* `Hilbert6.Spacetime.IsIsotopicallySmall.exists_mem_identityComponent_image_subset`
  (`lmm:move-into-open-set`).
* `Hilbert6.Spacetime.exists_isSupportedIn_apply_eq` (`thrm:homogeneity-within`): the elements
  of `Diff₀(M)` supported in an open, preconnected set W act transitively on W.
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

omit [FiniteDimensional ℝ E] in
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
  have hL : LipschitzWith K g :=
    lipschitzWith_of_nnNorm_fderiv_le (hg.contDiff.differentiable (by simp)) hg.nnnorm_fderiv_le
  refine ⟨hL, fun x _ y _ => ?_, ?_⟩
  · have : x + g x - (y + g y) - (x - y) = g x - g y := by abel
    simpa [this] using hL.norm_sub_le x y
  · rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    · simpa using Or.inr hg.lt_one

/-- The homeomorphism F_g : E ≃ₜ E of a small perturbation, `ApproximatesLinearOn.toHomeomorph`
applied to `IsSmallPerturbation.approximates`; its underlying map is z ↦ z + g z.

Blueprint: def:small-perturbation-homeomorph -/
noncomputable def toHomeomorph (hg : IsSmallPerturbation K g) : E ≃ₜ E :=
  hg.approximates.2.1.toHomeomorph (fun z => z + g z) hg.approximates.2.2

omit [FiniteDimensional ℝ E] in
/-- **The lower bound of a small perturbation**: ‖F_g(x) - F_g(y)‖ ≥ (1 - K) ‖x - y‖.

Blueprint: lmm:small-perturbation-lower-bound -/
theorem lower_bound (hg : IsSmallPerturbation K g) (x y : E) :
    (1 - (K : ℝ)) * ‖x - y‖ ≤ ‖(x + g x) - (y + g y)‖ := by
  have h1 := hg.approximates.1.norm_sub_le x y
  have h2 : ‖x - y‖ ≤ ‖(x + g x) - (y + g y)‖ + ‖g x - g y‖ :=
    calc ‖x - y‖ = ‖((x + g x) - (y + g y)) - (g x - g y)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  linarith

/-- **The derivative of a small perturbation is invertible**: F_g has derivative 1 + Dg(a) at
every a, and 1 + Dg(a) is a continuous linear equivalence of E.

Blueprint: lmm:small-perturbation-derivative -/
theorem hasFDerivAt_isInvertible (hg : IsSmallPerturbation K g) (a : E) :
    HasFDerivAt (fun z => z + g z) (1 + fderiv ℝ g a) a ∧
      (1 + fderiv ℝ g a).IsInvertible := by
  refine ⟨(hasFDerivAt_id a).add ((hg.contDiff.differentiable (by simp)) a).hasFDerivAt, ?_⟩
  have h : ‖-fderiv ℝ g a‖ < 1 := by
    rw [norm_neg]; exact lt_of_le_of_lt (hg.nnnorm_fderiv_le a) hg.lt_one
  refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ E (Units.oneSub _ h), ?_⟩
  ext x
  simp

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
  have h1 : hg.toDiffeomorph z = z := by
    rw [toDiffeomorph_apply, image_eq_zero_of_notMem_tsupport hz, add_zero]
  have h2 := hg.toDiffeomorph.symm_apply_apply z
  rw [h1] at h2
  exact ⟨h1, h2⟩

omit [FiniteDimensional ℝ E] in
/-- **Scaling a small perturbation**: for t ∈ [0, 1], t g is a small perturbation with constant
t K, tsupport (t g) ⊆ tsupport g, and F_{0 · g} = id.

Blueprint: lmm:small-perturbation-scale -/
theorem smul (hg : IsSmallPerturbation K g) (t : unitInterval) :
    IsSmallPerturbation (unitInterval.toNNReal t * K) (fun z => (t : ℝ) • g z) ∧
      tsupport (fun z => (t : ℝ) • g z) ⊆ tsupport g ∧
      (fun z => z + ((0 : unitInterval) : ℝ) • g z) = id := by
  refine ⟨⟨lt_of_le_of_lt (mul_le_of_le_one_left zero_le ?_) hg.lt_one,
    contDiff_const.smul hg.contDiff, hg.hasCompactSupport.smul_left, fun z => ?_⟩,
    tsupport_smul_subset_right _ _, by ext z; simp⟩
  · exact_mod_cast unitInterval.le_one t
  · rw [fderiv_fun_const_smul ((hg.contDiff.differentiable (by simp)).differentiableAt),
      nnNorm_smul]
    gcongr
    · exact le_of_eq (NNReal.eq (by simp [abs_of_nonneg (unitInterval.nonneg t)]))
    · exact hg.nnnorm_fderiv_le z

/-- **The inverse estimate along the straight-line isotopy**: with F_t the diffeomorphism of the
small perturbation t g and G a bound for ‖g‖,
‖F_t⁻¹(z) - F_s⁻¹(w)‖ ≤ (‖z - w‖ + |t - s| G) / (1 - K).

Blueprint: lmm:small-perturbation-isotopy-estimate -/
theorem norm_symm_sub_symm_le (hg : IsSmallPerturbation K g) {G : ℝ}
    (hG : ∀ z, ‖g z‖ ≤ G) (s t : unitInterval) (z w : E) :
    ‖(hg.smul t).1.toDiffeomorph.symm z - (hg.smul s).1.toDiffeomorph.symm w‖ ≤
      (‖z - w‖ + |(t : ℝ) - s| * G) / (1 - (K : ℝ)) := by
  set y := (hg.smul t).1.toDiffeomorph.symm z
  set w' := (hg.smul s).1.toDiffeomorph.symm w
  have hy : y + (t : ℝ) • g y = z := by
    rw [← toDiffeomorph_apply (hg.smul t).1]; exact Diffeomorph.apply_symm_apply _ _
  have hw : w' + (s : ℝ) • g w' = w := by
    rw [← toDiffeomorph_apply (hg.smul s).1]; exact Diffeomorph.apply_symm_apply _ _
  have hK : (K : ℝ) < 1 := by exact_mod_cast hg.lt_one
  have hlb := (hg.smul t).1.lower_bound y w'
  have hkey : (y + (t : ℝ) • g y) - (w' + (t : ℝ) • g w') = (z - w) - ((t : ℝ) - s) • g w' := by
    rw [hy, ← hw, sub_smul]; abel
  rw [hkey] at hlb
  have h1 : (1 - (K : ℝ)) * ‖y - w'‖ ≤
      (1 - ((unitInterval.toNNReal t * K : ℝ≥0) : ℝ)) * ‖y - w'‖ := by
    gcongr
    exact mul_le_of_le_one_left K.coe_nonneg (unitInterval.le_one t)
  have h2 : ‖(z - w) - ((t : ℝ) - s) • g w'‖ ≤ ‖z - w‖ + |(t : ℝ) - s| * G := by
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hG w') (abs_nonneg _)
  rw [le_div_iff₀ (sub_pos.2 hK), mul_comm]
  linarith

/-- **The straight-line isotopy is jointly continuous**: with F_t the diffeomorphism of t g,
(t, z) ↦ F_t(z) and (t, z) ↦ F_t⁻¹(z) are continuous on [0, 1] × E.

Blueprint: lmm:small-perturbation-isotopy-continuous -/
theorem continuous_isotopy (hg : IsSmallPerturbation K g) :
    Continuous (fun p : unitInterval × E => (hg.smul p.1).1.toDiffeomorph p.2) ∧
      Continuous (fun p : unitInterval × E => (hg.smul p.1).1.toDiffeomorph.symm p.2) := by
  refine ⟨continuous_snd.add ((continuous_subtypeVal.comp continuous_fst).smul
    (hg.contDiff.continuous.comp continuous_snd)), ?_⟩
  obtain ⟨G, hG⟩ := hg.contDiff.continuous.bounded_above_of_compact_support hg.hasCompactSupport
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  have hK : 0 < 1 - (K : ℝ) := sub_pos.2 (by exact_mod_cast hg.lt_one)
  refine (LipschitzWith.of_dist_le' (K := (1 + G) / (1 - K)) fun a b => ?_).continuous
  rw [dist_eq_norm, div_mul_eq_mul_div]
  refine (hg.norm_symm_sub_symm_le hG b.1 a.1 a.2 b.2).trans
    ((div_le_div_iff_of_pos_right hK).2 ?_)
  have h1 : ‖a.2 - b.2‖ ≤ dist a b := by
    rw [Prod.dist_eq, ← dist_eq_norm]; exact le_max_right _ _
  have h2 : |(a.1 : ℝ) - b.1| ≤ dist a b := by
    rw [Prod.dist_eq, ← Real.dist_eq, ← Subtype.dist_eq]; exact le_max_left _ _
  nlinarith [dist_nonneg (x := a) (y := b)]

end IsSmallPerturbation

/-! ### Bump perturbations -/

/-- **The derivative of a bump function** is bounded, and vanishes outside the closed ball
closedBall c R, R being the outer radius (so tsupport β = closedBall c R).

Blueprint: lmm:bump-derivative-bound -/
theorem exists_nnnorm_fderiv_bump_le {c : E} (β : ContDiffBump c) :
    ∃ C : ℝ≥0, (∀ z, ‖fderiv ℝ β z‖₊ ≤ C) ∧
      ∀ z, β.rOut < ‖z - c‖ → fderiv ℝ β z = 0 := by
  obtain ⟨C, hC⟩ := ((β.contDiff (n := 1)).continuous_fderiv (by simp))
    |>.bounded_above_of_compact_support (β.hasCompactSupport.fderiv ℝ)
  refine ⟨C.toNNReal, fun z => ?_, fun z hz => fderiv_of_notMem_tsupport ℝ ?_⟩
  · rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hC z).trans (Real.le_coe_toNNReal C)
  · rw [β.tsupport_eq, mem_closedBall_iff_norm]
    exact not_le.2 hz

/-- **A bump translation**: for β a smooth bump function at z₀ with outer radius R and C a bound
for ‖Dβ‖, every v with C ‖v‖ < 1 gives the small perturbation g_v(z) = β(z) v with constant
C ‖v‖, supported in closedBall z₀ R, with F_{g_v}(z₀) = z₀ + v.

Blueprint: lmm:bump-translation -/
theorem isSmallPerturbation_bump_smul {z₀ : E} (β : ContDiffBump z₀) {C : ℝ≥0}
    (hC : ∀ z, ‖fderiv ℝ β z‖₊ ≤ C) {v : E} (hv : C * ‖v‖₊ < 1) :
    IsSmallPerturbation (C * ‖v‖₊) (fun z => β z • v) ∧
      tsupport (fun z => β z • v) ⊆ closedBall z₀ β.rOut ∧
      z₀ + β z₀ • v = z₀ + v := by
  have hβ : ContDiff ℝ ∞ β := β.contDiff
  refine ⟨⟨hv, hβ.smul contDiff_const, β.hasCompactSupport.smul_right, fun z => ?_⟩,
    (tsupport_smul_subset_left _ _).trans β.tsupport_eq.le, ?_⟩
  · rw [fderiv_smul_const (hβ.differentiable (by simp) z) v,
      ContinuousLinearMap.nnNorm_smulRight_apply]
    gcongr
    exact hC z
  · rw [β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le), one_smul]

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
  set s := bumpContractionFactor C β.rOut
  have hβ : ContDiff ℝ ∞ β := β.contDiff
  have hd : ∀ z, HasFDerivAt (bumpContraction β C)
      (-s • (β z • ContinuousLinearMap.id ℝ E + (fderiv ℝ β z).smulRight (z - c))) z := by
    intro z
    have h := (((hβ.differentiable (by simp) z).hasFDerivAt).const_mul (-s)).smul
      ((hasFDerivAt_id z).sub_const c)
    convert h using 1
    · funext w
      simp [bumpContraction, s]
    · ext w
      simp [smul_add, smul_smul]
  have hfd : ∀ z, fderiv ℝ (bumpContraction β C) z =
      -s • (β z • ContinuousLinearMap.id ℝ E + (fderiv ℝ β z).smulRight (z - c)) :=
    fun z => (hd z).fderiv
  refine ⟨(contDiff_const.mul hβ).smul (contDiff_id.sub contDiff_const), hfd, fun z => ?_⟩
  have hCR : 0 ≤ (C : ℝ) * β.rOut := mul_nonneg C.coe_nonneg β.rOut_pos.le
  have hs : s * (1 + C * β.rOut) = 1 / 2 := by
    simp only [s, bumpContractionFactor]
    field_simp
  have key : ‖fderiv ℝ β z‖ * ‖z - c‖ ≤ C * β.rOut := by
    rcases le_or_gt ‖z - c‖ β.rOut with h | h
    · exact mul_le_mul (hC z) h (norm_nonneg _) C.coe_nonneg
    · rw [(exists_nnnorm_fderiv_bump_le β).choose_spec.2 z h, norm_zero, zero_mul]
      exact hCR
  have hs0 : 0 ≤ s := by
    simp only [s, bumpContractionFactor]
    positivity
  rw [hfd, norm_smul, norm_neg, Real.norm_of_nonneg hs0, ← hs]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) hs0
  · rw [norm_smul, Real.norm_of_nonneg β.nonneg]
    exact (mul_le_mul β.le_one ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans
      (by norm_num)
  · rw [ContinuousLinearMap.norm_smulRight_apply]
    exact key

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
  obtain ⟨hcd, -, hnorm⟩ := bumpContraction_fderiv β hC
  have hCR : 0 ≤ (C : ℝ) * β.rOut := mul_nonneg C.coe_nonneg β.rOut_pos.le
  refine ⟨⟨by simp only [bumpContractionFactor]; positivity, ?_⟩, ⟨by norm_num, hcd,
    (β.hasCompactSupport.mul_left (f := fun _ => -bumpContractionFactor C β.rOut)).smul_right,
    fun z => by rw [← NNReal.coe_le_coe]; simpa using hnorm z⟩,
    (tsupport_smul_subset_left _ _).trans
      ((tsupport_mul_subset_right (f := fun _ => -bumpContractionFactor C β.rOut)).trans
        β.tsupport_eq.le), fun z hz => ?_⟩
  · simp only [bumpContractionFactor]
    rw [div_lt_one (by positivity)]
    linarith
  · simp only [bumpContraction, β.one_of_mem_closedBall hz, mul_one]
    module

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
  have h1 : 0 ≤ 1 - s := by linarith [hs.2]
  have h2 : 1 - s ≤ 1 := by linarith [hs.1]
  have hform : ∀ n : ℕ, ∀ z ∈ closedBall c ρ, F^[n] z = c + (1 - s) ^ n • (z - c) := by
    intro n z hz
    induction n with
    | zero => simp
    | succ n ih =>
      have hmem : F^[n] z ∈ closedBall c ρ := by
        rw [ih, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (pow_nonneg h1 n)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h1 h2)).trans
          (mem_closedBall_iff_norm.mp hz)
      rw [Function.iterate_succ_apply', hF _ hmem, ih, add_sub_cancel_left, smul_smul, pow_succ']
  refine ⟨hform, fun T hT ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : (0 : ℝ) < |ρ| + 1))
    (by linarith [hs.1] : 1 - s < 1)
  refine ⟨n, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have hw' := mem_closedBall_iff_norm.mp (hT hw)
  rw [hform n w (hT hw), mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (pow_nonneg h1 n)]
  rw [lt_div_iff₀ (by positivity)] at hn
  calc (1 - s) ^ n * ‖w - c‖ ≤ (1 - s) ^ n * (|ρ| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self ρ]) (pow_nonneg h1 n)
    _ < ε := hn

/-- **Radii in a cell**: a compact subset T of ball z r lies in closedBall z ρ for some
0 < ρ < R < r.

Blueprint: lmm:coordinate-cell-radii -/
theorem exists_radii_of_isCompact_subset_ball {z : SpacetimeModel} {r : ℝ} (hr : 0 < r)
    {T : Set SpacetimeModel} (hT : IsCompact T) (hTB : T ⊆ ball z r) :
    ∃ ρ R : ℝ, 0 < ρ ∧ ρ < R ∧ R < r ∧ T ⊆ closedBall z ρ := by
  obtain ⟨r', hr', hT'⟩ := exists_lt_subset_ball hT.isClosed hTB
  refine ⟨max r' (r / 2), (max r' (r / 2) + r) / 2, by positivity, ?_, ?_, ?_⟩
  · linarith [max_lt hr' (by linarith : r / 2 < r)]
  · linarith [max_lt hr' (by linarith : r / 2 < r)]
  · exact hT'.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (le_max_left _ _)))

/-- **Shrinking in coordinates**: a compact subset T of ball z r is carried into ball z ε by an
iterate of F_g, for a small perturbation g of ℝ⁴ supported in ball z r.

Blueprint: lmm:coordinate-cell-euclidean-shrink -/
theorem exists_isSmallPerturbation_iterate_image_subset_ball {z : SpacetimeModel} {r : ℝ}
    (hr : 0 < r) {T : Set SpacetimeModel} (hT : IsCompact T) (hTB : T ⊆ ball z r) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (g : SpacetimeModel → SpacetimeModel) (K : ℝ≥0), IsSmallPerturbation K g ∧
      tsupport g ⊆ ball z r ∧ ∃ n : ℕ, (fun w => w + g w)^[n] '' T ⊆ ball z ε := by
  obtain ⟨ρ, R, hρ, hρR, hRr, hTρ⟩ := exists_radii_of_isCompact_subset_ball hr hT hTB
  let β : ContDiffBump z := ⟨ρ, R, hρ, hρR⟩
  obtain ⟨C, hC, -⟩ := exists_nnnorm_fderiv_bump_le β
  obtain ⟨hs, hg, hsupp, hform⟩ := isSmallPerturbation_bumpContraction β hC
  obtain ⟨-, hit⟩ := iterate_contraction hs hform
  exact ⟨bumpContraction β C, 1 / 2, hg, hsupp.trans (closedBall_subset_ball hRr),
    hit T hTρ ε hε⟩

namespace Spacetime

/-! ### The diffeomorphism group -/

namespace DiffeoGroup

variable {M : Spacetime}

/-- **Powers in the diffeomorphism group**: (ψⁿ)(x) = ψ^[n](x).

Blueprint: lmm:diffeomorphism-group-pow-apply -/
theorem pow_apply (ψ : DiffeoGroup M) (n : ℕ) (x : M.Carrier) :
    (ψ ^ n).toDiffeo x = (⇑ψ.toDiffeo)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', mul_apply, ih, Function.iterate_succ_apply']

/-- **A jointly continuous family is a continuous path**: if (t, x) ↦ Φ(t)(x) and
(t, x) ↦ Φ(t)⁻¹(x) are continuous on [0, 1] × M, then Φ : [0, 1] → Diff(M) is continuous.

Blueprint: lmm:isotopy-continuous -/
theorem continuous_of_continuous_uncurry (Φ : unitInterval → DiffeoGroup M)
    (h : Continuous fun p : unitInterval × M.Carrier => (Φ p.1).toDiffeo p.2)
    (h_inv : Continuous fun p : unitInterval × M.Carrier => (Φ p.1)⁻¹.toDiffeo p.2) :
    Continuous Φ := by
  rw [continuous_induced_rng]
  exact (ContinuousMap.curry ⟨_, h⟩).continuous.prodMk (ContinuousMap.curry ⟨_, h_inv⟩).continuous

/-- **A path from the identity stays in the identity component**: if Φ : [0, 1] → Diff(M) is
continuous with Φ(0) = 1, then Φ(t) ∈ Diff₀(M) for every t.

Blueprint: lmm:isotopy-identity-component -/
theorem mem_identityComponent_of_continuous (Φ : unitInterval → DiffeoGroup M)
    (hΦ : Continuous Φ) (h₀ : Φ 0 = 1) (t : unitInterval) :
    Φ t ∈ identityComponent M := by
  exact (isConnected_range hΦ).isPreconnected.subset_connectedComponent ⟨0, h₀⟩ ⟨t, rfl⟩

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
  have hball : f '' ball σ.centre σ.radius ⊆ ball σ.centre σ.radius := by
    rintro _ ⟨w, hw, rfl⟩
    by_cases hwK : w ∈ K
    · by_contra h
      have h' : f w ∉ K := fun h'' => h (hKB h'')
      exact h' (by rwa [f.injective (hf _ h')])
    · rwa [hf w hwK]
  refine ⟨⟨?_, hball⟩, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    by_contra h
    exact h (by rwa [f.injective (hf _ h)])
  · intro x hx
    unfold transport
    split_ifs with ht
    · have hK : σ.φ.symm x ∉ K := fun h => hx ⟨_, h, σ.φ.right_inv ht⟩
      rw [hf _ hK]
      exact σ.φ.right_inv ht
    · rfl
  · intro x hx
    have hs : σ.φ.symm x ∈ σ.φ.source := σ.φ.map_target hx
    have hfs : f (σ.φ.symm x) ∈ σ.φ.source := by
      rw [σ.source_eq] at hs ⊢
      exact hball ⟨_, hs, rfl⟩
    simp only [transport, hx, ↓reduceIte]
    exact ⟨σ.φ.map_source hfs, σ.φ.left_inv hfs⟩

/-- **The image of a compact subset of the ball** (item (2) of the chart transport of a
compactly supported bijection): for K ⊆ ball z r compact, φ(K) is a compact, closed subset of
the target V.

Blueprint: lmm:chart-transport-basic -/
theorem isCompact_image_of_subset_ball (σ : SmoothCoordinateCell M) {K : Set SpacetimeModel}
    (hK : IsCompact K) (hKB : K ⊆ ball σ.centre σ.radius) :
    IsCompact (σ.φ '' K) ∧ IsClosed (σ.φ '' K) ∧ σ.φ '' K ⊆ σ.φ.target := by
  have hKs : K ⊆ σ.φ.source := σ.source_eq ▸ hKB
  have hc : IsCompact (σ.φ '' K) :=
    hK.image_of_continuousOn (σ.φ.toOpenPartialHomeomorph.continuousOn.mono hKs)
  exact ⟨hc, hc.isClosed, fun _ ⟨w, hw, h⟩ => h ▸ σ.φ.map_source (hKs hw)⟩

/-- **Chart transport of the identity** is the identity: id^φ = id.

Blueprint: lmm:chart-transport-comp -/
theorem transport_id (σ : SmoothCoordinateCell M) : σ.transport id = id := by
  funext x
  by_cases hx : x ∈ σ.φ.target
  · simp only [transport, hx, ↓reduceIte, id]
    exact σ.φ.right_inv hx
  · simp only [transport, hx, ↓reduceIte, id]

/-- **Chart transport is functorial**: for a bijection f of ℝ⁴ and a bijection f' of ℝ⁴ that
is the identity outside a set K' ⊆ ball z r, (f ∘ f')^φ = f^φ ∘ f'^φ. No condition on f is
needed: f' maps the ball into itself, so f^φ is evaluated on the target of φ.

Blueprint: lmm:chart-transport-comp -/
theorem transport_comp (σ : SmoothCoordinateCell M) (f f' : SpacetimeModel ≃ SpacetimeModel)
    {K' : Set SpacetimeModel} (hK'B : K' ⊆ ball σ.centre σ.radius)
    (hf' : ∀ w ∉ K', f' w = w) :
    σ.transport (f ∘ f') = σ.transport f ∘ σ.transport f' := by
  funext x
  by_cases hx : x ∈ σ.φ.target
  · obtain ⟨h₁, h₂⟩ := (σ.transport_basic f' hK'B hf').2.2 x hx
    have e : σ.transport f (σ.transport f' x) = σ.φ (f (σ.φ.symm (σ.transport f' x))) :=
      ite_eq_left h₁
    rw [Function.comp_apply, e, h₂]
    simp only [transport, hx, ↓reduceIte, Function.comp_apply]
  · simp only [Function.comp_apply, transport, hx, ↓reduceIte]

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
  have hfs : ∀ w ∉ K, f.symm w = w := fun w hw => by
    conv_lhs => rw [← hf w hw]
    exact f.symm_apply_apply w
  have key : ∀ (h : SpacetimeModel ≃ SpacetimeModel), (∀ w ∉ K, h w = w) →
      ∀ g : SpacetimeModel → SpacetimeModel,
        σ.transport (g ∘ h) = σ.transport g ∘ σ.transport h := by
    intro h hh g
    funext x
    by_cases hx : x ∈ σ.φ.target
    · obtain ⟨h₁, h₂⟩ := (σ.transport_basic h hKB hh).2.2 x hx
      have e : σ.transport g (σ.transport h x) = σ.φ (g (σ.φ.symm (σ.transport h x))) :=
        ite_eq_left h₁
      rw [Function.comp_apply, e, h₂]
      simp only [transport, hx, ↓reduceIte, Function.comp_apply]
    · simp only [Function.comp_apply, transport, hx, ↓reduceIte]
  refine ⟨hfs, ⟨fun x => ?_, fun x => ?_⟩, fun n => ?_⟩
  · rw [← Function.comp_apply (f := σ.transport f.symm), ← key f hf, Equiv.symm_comp_self,
      transport_id, id]
  · rw [← Function.comp_apply (f := σ.transport f), ← key f.symm hfs, Equiv.self_comp_symm,
      transport_id, id]
  · induction n with
    | zero => exact σ.transport_id
    | succ n ih => rw [Function.iterate_succ, Function.iterate_succ, key f hf, ih]

/-- **Chart transport is smooth on the cell**: for f a `C^∞` diffeomorphism of ℝ⁴ that is the
identity outside a set K ⊆ ball z r, f^φ is `C^∞` on the target V.

Blueprint: lmm:chart-transport-smooth-source -/
theorem contMDiffOn_transport (σ : SmoothCoordinateCell M)
    (f : Diffeomorph 𝓘(ℝ, SpacetimeModel) 𝓘(ℝ, SpacetimeModel) SpacetimeModel SpacetimeModel ∞)
    {K : Set SpacetimeModel} (hKB : K ⊆ ball σ.centre σ.radius)
    (hf : ∀ w ∉ K, f w = w) :
    ContMDiffOn M.model M.model ∞ (σ.transport f) σ.φ.target := by
  have hb := (σ.transport_basic f.toEquiv hKB hf).1.2
  refine ContMDiffOn.congr (f := fun x => σ.φ (f (σ.φ.symm x))) ?_ fun x hx => ite_eq_left hx
  refine σ.φ.contMDiffOn_toFun.comp (f.contMDiff.comp_contMDiffOn σ.φ.contMDiffOn_invFun) ?_
  intro x hx
  have h1 : σ.φ.symm x ∈ ball σ.centre σ.radius := σ.source_eq ▸ σ.φ.map_target hx
  exact σ.source_eq ▸ hb (mem_image_of_mem f h1)

/-- **Chart transport of a diffeomorphism is smooth**: for f a `C^∞` diffeomorphism of ℝ⁴ that
is the identity outside a compact set K ⊆ ball z r, f^φ : M → M is `C^∞`.

Blueprint: lmm:chart-transport-smooth -/
theorem contMDiff_transport (σ : SmoothCoordinateCell M)
    (f : Diffeomorph 𝓘(ℝ, SpacetimeModel) 𝓘(ℝ, SpacetimeModel) SpacetimeModel SpacetimeModel ∞)
    {K : Set SpacetimeModel} (hK : IsCompact K) (hKB : K ⊆ ball σ.centre σ.radius)
    (hf : ∀ w ∉ K, f w = w) :
    ContMDiff M.model M.model ∞ (σ.transport f) := by
  obtain ⟨-, hKc, hKV⟩ := σ.isCompact_image_of_subset_ball hK hKB
  refine contMDiff_of_locally_contMDiffOn fun x => ?_
  by_cases hx : x ∈ σ.φ '' K
  · exact ⟨σ.φ.target, σ.φ.open_target, hKV hx, σ.contMDiffOn_transport f hKB hf⟩
  · exact ⟨(σ.φ '' K)ᶜ, hKc.isOpen_compl, hx,
      contMDiffOn_id.congr fun y hy => (σ.transport_basic f.toEquiv hKB hf).2.1 y hy⟩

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
  refine ContinuousOn.congr
    (f := fun p : unitInterval × M.Carrier => σ.φ (f p.1 (σ.φ.symm p.2))) ?_
    fun p hp => ite_eq_left hp.2
  refine σ.φ.contMDiffOn_toFun.continuousOn.comp (hcont.comp_continuousOn
    (continuousOn_fst.prodMk
      (σ.φ.contMDiffOn_invFun.continuousOn.comp continuousOn_snd
        fun p (hp : p ∈ univ ×ˢ σ.φ.target) => hp.2))) ?_
  rintro p ⟨-, hp⟩
  have h1 : σ.φ.symm p.2 ∈ ball σ.centre σ.radius := σ.source_eq ▸ σ.φ.map_target hp
  exact σ.source_eq ▸ (σ.transport_basic (f p.1) hKB (hf p.1)).1.2 (mem_image_of_mem _ h1)

/-- **Chart transport of an isotopy is jointly continuous**: for bijections f_t of ℝ⁴,
t ∈ [0, 1], each the identity outside a compact set K ⊆ ball z r, with (t, w) ↦ f_t(w) jointly
continuous, (t, x) ↦ f_t^φ(x) is continuous on [0, 1] × M.

Blueprint: lmm:chart-transport-isotopy-continuous -/
theorem continuous_transport_isotopy (σ : SmoothCoordinateCell M)
    (f : unitInterval → SpacetimeModel ≃ SpacetimeModel) {K : Set SpacetimeModel}
    (hK : IsCompact K) (hKB : K ⊆ ball σ.centre σ.radius) (hf : ∀ t, ∀ w ∉ K, f t w = w)
    (hcont : Continuous fun p : unitInterval × SpacetimeModel => f p.1 p.2) :
    Continuous (fun p : unitInterval × M.Carrier => σ.transport (f p.1) p.2) := by
  obtain ⟨-, hKc, hKV⟩ := σ.isCompact_image_of_subset_ball hK hKB
  have hU : univ ×ˢ σ.φ.target ∪ univ ×ˢ (σ.φ '' K)ᶜ =
      (univ : Set (unitInterval × M.Carrier)) := by
    rw [← prod_union, (eq_univ_of_forall fun x => (em (x ∈ σ.φ '' K)).imp (fun h => hKV h) id :
      σ.φ.target ∪ (σ.φ '' K)ᶜ = univ), univ_prod_univ]
  rw [← continuousOn_univ, ← hU]
  refine (σ.continuousOn_transport_isotopy f hKB hf hcont).union_of_isOpen ?_
    (isOpen_univ.prod σ.φ.open_target) (isOpen_univ.prod hKc.isOpen_compl)
  exact continuousOn_snd.congr fun p hp => (σ.transport_basic (f p.1) hKB (hf p.1)).2.1 p.2 hp.2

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
  refine ⟨DiffeoGroup.ext fun x => ?_, DiffeoGroup.ext fun x => ?_, fun _ _ => rfl⟩
  · have h0 : ⇑(hg.smul 0).1.toDiffeomorph = id := (hg.smul 0).2.2
    change σ.transport (hg.smul 0).1.toDiffeomorph x = x
    rw [h0, σ.transport_id]
    rfl
  · have h1 : ⇑(hg.smul 1).1.toDiffeomorph = ⇑hg.toDiffeomorph := by
      funext z
      simp [IsSmallPerturbation.toDiffeomorph_apply]
    change σ.transport (hg.smul 1).1.toDiffeomorph x = σ.transport hg.toDiffeomorph x
    rw [h1]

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
  have hF := fun (t : unitInterval) (w : SpacetimeModel) (hw : w ∉ tsupport g) =>
    (hg.smul t).1.toDiffeomorph_apply_of_notMem_tsupport fun h => hw ((hg.smul t).2.1 h)
  exact ⟨σ.continuous_transport_isotopy (fun t => (hg.smul t).1.toDiffeomorph.toEquiv)
      hg.hasCompactSupport.isCompact hgB (fun t w hw => (hF t w hw).1) hg.continuous_isotopy.1,
    σ.continuous_transport_isotopy (fun t => (hg.smul t).1.toDiffeomorph.symm.toEquiv)
      hg.hasCompactSupport.isCompact hgB (fun t w hw => (hF t w hw).2) hg.continuous_isotopy.2⟩

/-- **Transported small perturbations are connected to the identity**: for g a small
perturbation of ℝ⁴ with tsupport g ⊆ ball z r, `ofDiffeo` F_g^φ ∈ Diff₀(M).

Blueprint: lmm:chart-transport-identity-component -/
theorem ofDiffeo_transportDiffeo_mem_identityComponent (σ : SmoothCoordinateCell M)
    {g : SpacetimeModel → SpacetimeModel} {K : ℝ≥0} (hg : IsSmallPerturbation K g)
    (hgB : tsupport g ⊆ ball σ.centre σ.radius) :
    DiffeoGroup.ofDiffeo (σ.transportDiffeo hg.toDiffeomorph hg.hasCompactSupport.isCompact
        hgB fun _ hw => (hg.toDiffeomorph_apply_of_notMem_tsupport hw).1) ∈
      DiffeoGroup.identityComponent M := by
  have h := (σ.straightLineIsotopy_apply hg hgB)
  rw [← h.2.1]
  exact DiffeoGroup.mem_identityComponent_of_continuous _
    (DiffeoGroup.continuous_of_continuous_uncurry _
      (σ.continuous_straightLineIsotopy_uncurry hg hgB).1
      (σ.continuous_straightLineIsotopy_uncurry hg hgB).2) h.1 1

/-- **Small translations in a cell**: there is δ > 0 such that for every v ∈ ℝ⁴ with ‖v‖ < δ
some ψ ∈ Diff₀(M) has ψ(φ(z)) = φ(z + v).

Blueprint: lmm:homogeneity-translate -/
theorem exists_translate (σ : SmoothCoordinateCell M) :
    ∃ δ > 0, ∀ v : SpacetimeModel, ‖v‖ < δ →
      ∃ ψ ∈ DiffeoGroup.identityComponent M, ψ.toDiffeo (σ.φ σ.centre) = σ.φ (σ.centre + v) := by
  have hr := σ.radius_pos
  let β : ContDiffBump σ.centre := ⟨σ.radius / 4, σ.radius / 2, by positivity, by linarith⟩
  obtain ⟨C, hC, -⟩ := exists_nnnorm_fderiv_bump_le β
  refine ⟨1 / (C + 1), by positivity, fun v hv => ?_⟩
  have hv' : C * ‖v‖₊ < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnNorm, NNReal.coe_one]
    rw [lt_div_iff₀ (by positivity)] at hv
    nlinarith [norm_nonneg v]
  obtain ⟨hsp, hsupp, heq⟩ := isSmallPerturbation_bump_smul β hC hv'
  have hgB : tsupport (fun z => β z • v) ⊆ ball σ.centre σ.radius :=
    hsupp.trans (closedBall_subset_ball (by change σ.radius / 2 < σ.radius; linarith))
  refine ⟨_, σ.ofDiffeo_transportDiffeo_mem_identityComponent hsp hgB, ?_⟩
  have hz : σ.centre ∈ σ.φ.source := σ.source_eq ▸ mem_ball_self hr
  change σ.transport hsp.toDiffeomorph (σ.φ σ.centre) = _
  have h1 : σ.φ.symm.toPartialEquiv (σ.φ.toPartialEquiv σ.centre) = σ.centre := σ.φ.left_inv hz
  simp only [SmoothCoordinateCell.transport, σ.φ.map_source hz, ↓reduceIte]
  rw [h1, IsSmallPerturbation.toDiffeomorph_apply, heq]

/-- **Neighbourhoods of the centre of a cell**: for every neighbourhood W of c = φ(z) there is
ε ∈ (0, r] with φ(ball z ε) ⊆ W.

Blueprint: lmm:coordinate-cell-centre-nhds -/
theorem exists_image_ball_subset (σ : SmoothCoordinateCell M) {W : Set M.Carrier}
    (hW : W ∈ 𝓝 (σ.φ σ.centre)) :
    ∃ ε ∈ Ioc 0 σ.radius, σ.φ '' ball σ.centre ε ⊆ W := by
  have hz : σ.centre ∈ σ.φ.source := σ.source_eq ▸ mem_ball_self σ.radius_pos
  have hc : ContinuousAt σ.φ σ.centre :=
    σ.φ.contMDiffOn_toFun.continuousOn.continuousAt (σ.φ.open_source.mem_nhds hz)
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 (hc hW)
  refine ⟨min ε σ.radius, ⟨lt_min hε σ.radius_pos, min_le_right _ _⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact hεW (ball_subset_ball (min_le_left _ _) hw)

/-- **Shrinking in the spacetime**: for T a compact subset of ball z r and ε > 0, some
ψ ∈ Diff₀(M) has ψ(x) ∈ V and φ⁻¹(ψ(x)) ∈ ball z ε for every x ∈ φ(T).

Blueprint: lmm:coordinate-cell-shrink -/
theorem exists_shrink (σ : SmoothCoordinateCell M) {T : Set SpacetimeModel} (hT : IsCompact T)
    (hTB : T ⊆ ball σ.centre σ.radius) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ ∈ DiffeoGroup.identityComponent M, ∀ x ∈ σ.φ '' T,
      ψ.toDiffeo x ∈ σ.φ.target ∧ σ.φ.symm (ψ.toDiffeo x) ∈ ball σ.centre ε := by
  obtain ⟨g, K, hg, hgB, n, hn⟩ :=
    exists_isSmallPerturbation_iterate_image_subset_ball σ.radius_pos hT hTB hε
  have hf : ∀ w ∉ tsupport g, hg.toDiffeomorph w = w :=
    fun _ hw => (hg.toDiffeomorph_apply_of_notMem_tsupport hw).1
  have hmem := σ.ofDiffeo_transportDiffeo_mem_identityComponent hg hgB
  refine ⟨_ ^ n, Subgroup.pow_mem _ hmem n, ?_⟩
  rintro _ ⟨w, hwT, rfl⟩
  have hwB := hTB hwT
  have hws : w ∈ σ.φ.source := σ.source_eq ▸ hwB
  have hmaps : MapsTo hg.toDiffeomorph (ball σ.centre σ.radius) (ball σ.centre σ.radius) :=
    mapsTo_iff_image_subset.2
      (σ.transport_basic hg.toDiffeomorph.toEquiv hgB hf).1.2
  have hFn : (⇑hg.toDiffeomorph)^[n] w ∈ σ.φ.source := σ.source_eq ▸ hmaps.iterate n hwB
  have hl : ∀ w ∈ σ.φ.source, σ.φ.symm (σ.φ w) = w := fun _ hw => σ.φ.toPartialEquiv.left_inv hw
  have hwt : σ.φ w ∈ σ.φ.target := σ.φ.map_source hws
  have hit : σ.transport (⇑hg.toDiffeomorph)^[n] = (σ.transport ⇑hg.toDiffeomorph)^[n] :=
    (σ.transport_symm_iterate hg.toDiffeomorph.toEquiv hgB hf).2.2 n
  have key : (⇑(σ.transportDiffeo hg.toDiffeomorph hg.hasCompactSupport.isCompact hgB hf))^[n]
      (σ.φ w) = σ.φ ((⇑hg.toDiffeomorph)^[n] w) := by
    change (σ.transport hg.toDiffeomorph)^[n] _ = _
    rw [← hit]
    simp only [transport, hwt, ite_true, hl w hws]
  rw [DiffeoGroup.pow_apply, DiffeoGroup.toDiffeo_ofDiffeo, key, hl _ hFn]
  exact ⟨σ.φ.map_source hFn, hn ⟨w, hwT, rfl⟩⟩

/-- **Contracting inside a cell**: for T a compact subset of ball z r and every neighbourhood W
of c = φ(z), some ψ ∈ Diff₀(M) has ψ(φ(T)) ⊆ W.

Blueprint: lmm:coordinate-cell-contraction -/
theorem exists_image_subset_of_mem_nhds (σ : SmoothCoordinateCell M) {T : Set SpacetimeModel}
    (hT : IsCompact T) (hTB : T ⊆ ball σ.centre σ.radius) {W : Set M.Carrier}
    (hW : W ∈ 𝓝 (σ.φ σ.centre)) :
    ∃ ψ ∈ DiffeoGroup.identityComponent M, ψ.toDiffeo '' (σ.φ '' T) ⊆ W := by
  obtain ⟨ε, ⟨hε, -⟩, hεW⟩ := σ.exists_image_ball_subset hW
  obtain ⟨ψ, hψ, h⟩ := σ.exists_shrink hT hTB hε
  refine ⟨ψ, hψ, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨ht, hb⟩ := h x hx
  exact hεW ⟨_, hb, σ.φ.toPartialEquiv.right_inv ht⟩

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
  have hsrc : (extChartAt M.model x₀).target ∩ ball z r = ball z r := inter_eq_right.mpr hball
  let e := (extChartAt M.model x₀).symm.restr (ball z r)
  let φ : PartialDiffeomorph 𝓘(ℝ, SpacetimeModel) M.model SpacetimeModel M.Carrier ∞ :=
    { toPartialEquiv := e
      open_source := by
        change IsOpen ((extChartAt M.model x₀).target ∩ ball z r)
        rw [hsrc]; exact isOpen_ball
      open_target := isOpen_extChartAt_preimage' x₀ isOpen_ball
      contMDiffOn_toFun := (contMDiffOn_extChartAt_symm x₀).mono inter_subset_left
      contMDiffOn_invFun := by
        refine (contMDiffOn_extChartAt (x := x₀)).mono ?_
        exact inter_subset_left.trans (extChartAt_source M.model x₀).subset }
  exact ⟨⟨z, r, hr, φ, hsrc⟩, rfl, rfl, fun _ _ => rfl, rfl⟩

/-- **Nearby points are related**: every x ∈ M has a neighbourhood W such that for every y ∈ W
some ψ ∈ Diff₀(M) has ψ(x) = y.

Blueprint: lmm:homogeneity-local -/
theorem exists_mem_nhds_forall_exists_mem_identityComponent (x : M.Carrier) :
    ∃ W ∈ 𝓝 x, ∀ y ∈ W, ∃ ψ ∈ DiffeoGroup.identityComponent M, ψ.toDiffeo x = y := by
  have := M.boundaryless
  set e := extChartAt M.model x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (extChartAt_target_mem_nhds (I := M.model) x)
  obtain ⟨σ, hz, hrad, hφ, -⟩ := exists_smoothCoordinateCell_extChartAt x (e x) hr hball
  obtain ⟨δ, hδ, hψ⟩ := σ.exists_translate
  have hc : σ.φ σ.centre = x := by
    rw [hφ _ (hz ▸ hrad ▸ mem_ball_self σ.radius_pos), hz]
    exact extChartAt_to_inv x
  refine ⟨e.source ∩ e ⁻¹' ball (e x) (min δ r),
    inter_mem (extChartAt_source_mem_nhds x)
      (continuousAt_extChartAt x (ball_mem_nhds _ (lt_min hδ hr))), ?_⟩
  rintro y ⟨hys, hyb⟩
  have hv : ‖e y - e x‖ < δ := (mem_ball_iff_norm.1 hyb).trans_le (min_le_left _ _)
  obtain ⟨ψ, hψ₀, hψy⟩ := hψ _ (hz ▸ hv)
  refine ⟨ψ, hψ₀, ?_⟩
  rw [← hc, hψy, hz, add_sub_cancel,
    hφ _ (ball_subset_ball (min_le_right _ _) hyb)]
  exact e.left_inv hys

/-- **Homogeneity of a spacetime under Diff₀**: for all x, y ∈ M some ψ ∈ Diff₀(M) has
ψ(x) = y.

Blueprint: thrm:homogeneity -/
theorem exists_mem_identityComponent_apply_eq (x y : M.Carrier) :
    ∃ ψ ∈ DiffeoGroup.identityComponent M, ψ.toDiffeo x = y := by
  refine PreconnectedSpace.induction₂'
    (fun x y => ∃ ψ ∈ DiffeoGroup.identityComponent M, ψ.toDiffeo x = y) (fun x => ?_)
    ⟨fun a b c ⟨ψ, hψ, hab⟩ ⟨χ, hχ, hbc⟩ =>
      ⟨χ * ψ, mul_mem hχ hψ, by rw [DiffeoGroup.mul_apply, hab, hbc]⟩⟩ x y
  obtain ⟨W, hW, h⟩ := exists_mem_nhds_forall_exists_mem_identityComponent x
  filter_upwards [hW] with y hy
  obtain ⟨ψ, hψ, hxy⟩ := h y hy
  exact ⟨⟨ψ, hψ, hxy⟩, ψ⁻¹, inv_mem hψ, by
    rw [DiffeoGroup.inv_apply, ← hxy, Diffeomorph.symm_apply_apply]⟩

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
  have hsub := h.image_subset
  refine ⟨(h.isCompact.image ψ₀.toDiffeo.continuous).image_of_continuousOn
    (σ.φ.toOpenPartialHomeomorph.continuousOn_symm.mono hsub), ?_, ?_⟩
  · rw [← σ.source_eq]
    exact (image_mono hsub).trans σ.φ.toPartialEquiv.symm_image_target_eq_source.subset
  · exact σ.φ.toPartialEquiv.image_symm_image_of_subset_target hsub

/-- **Moving an isotopically small set into an open set**: an isotopically small set K is
carried into any nonempty open set W of M by some ψ ∈ Diff₀(M).

Blueprint: lmm:move-into-open-set -/
theorem IsIsotopicallySmall.exists_mem_identityComponent_image_subset {K : Set M.Carrier}
    (hK : M.IsIsotopicallySmall K) {W : Set M.Carrier} (hW : IsOpen W) (hW' : W.Nonempty) :
    ∃ ψ ∈ DiffeoGroup.identityComponent M, ψ.toDiffeo '' K ⊆ W := by
  obtain ⟨ψ₀, hψ₀, σ, hσ⟩ := hK
  obtain ⟨hTc, hTB, hTeq⟩ := hσ.isCompact_image_symm
  obtain ⟨y, hy⟩ := hW'
  obtain ⟨χ, hχ, hχy⟩ := exists_mem_identityComponent_apply_eq (σ.φ σ.centre) y
  have hWc : χ.toDiffeo ⁻¹' W ∈ 𝓝 (σ.φ σ.centre) :=
    (hW.preimage χ.toDiffeo.continuous).mem_nhds (by rw [mem_preimage, hχy]; exact hy)
  obtain ⟨ψ₁, hψ₁, h⟩ := σ.exists_image_subset_of_mem_nhds hTc hTB hWc
  refine ⟨χ * ψ₁ * ψ₀, mul_mem (mul_mem hχ hψ₁) hψ₀, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [DiffeoGroup.mul_apply, DiffeoGroup.mul_apply]
  exact h ⟨ψ₀.toDiffeo x, by rw [hTeq]; exact mem_image_of_mem _ hx, rfl⟩

end Spacetime

/-! ### Uniformly small bump translations -/

section BumpTranslation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Uniformly small bump translations**: for z ∈ E and r > 0 there is δ > 0 such that for every
v ∈ E with ‖v‖ < δ some small perturbation g of E has tsupport g ⊆ closedBall z (r / 2) and
F_g(z) = z + g z = z + v.

Blueprint: lmm:bump-translation-uniform -/
theorem exists_isSmallPerturbation_translate (z : E) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ v : E, ‖v‖ < δ → ∃ (C : ℝ≥0) (g : E → E),
      IsSmallPerturbation C g ∧ tsupport g ⊆ closedBall z (r / 2) ∧ z + g z = z + v := by
  let β : ContDiffBump z := ⟨r / 4, r / 2, by positivity, by linarith⟩
  obtain ⟨C, hC, -⟩ := exists_nnnorm_fderiv_bump_le β
  refine ⟨1 / (C + 1), by positivity, fun v hv => ?_⟩
  have hv' : C * ‖v‖₊ < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnNorm, NNReal.coe_one]
    rw [lt_div_iff₀ (by positivity)] at hv
    nlinarith [norm_nonneg v]
  exact ⟨_, _, isSmallPerturbation_bump_smul β hC hv'⟩

end BumpTranslation

namespace Spacetime

variable {M : Spacetime}

/-! ### Diffeomorphisms supported in a set -/

namespace DiffeoGroup

/-- An element ψ ∈ Diff(M) is supported in a set W of points of M when there is a set K ⊆ W,
compact in the manifold topology of M, with ψ(y) = y for every y ∉ K.

The definition records a compact set outside which ψ is the identity, not the closed support of
ψ, so that a product needs only K₁ ∪ K₂ (`IsSupportedIn.mul`). Being supported in W does not imply
ψ ∈ Diff₀(M); the statements that need both ask for both. The diffeomorphisms supported in
compact subsets of M form the restricted gauge group of diffeomorphisms trivial near infinity.

Blueprint: def:diffeomorphism-supported-in -/
def IsSupportedIn (ψ : DiffeoGroup M) (W : Set M.Carrier) : Prop :=
  ∃ K ⊆ W, IsCompact K ∧ ∀ y ∉ K, ψ.toDiffeo y = y

/-- **The identity is supported in every set**: 1 ∈ Diff(M) is supported in W.

Blueprint: lmm:diffeomorphism-supported-in-subgroup -/
theorem isSupportedIn_one (W : Set M.Carrier) : (1 : DiffeoGroup M).IsSupportedIn W :=
  ⟨∅, Set.empty_subset W, isCompact_empty, fun y _ => one_apply y⟩

namespace IsSupportedIn

variable {W : Set M.Carrier}

/-- **Products of supported diffeomorphisms**: if ψ₁ and ψ₂ are supported in W, so is ψ₁ ψ₂.

Blueprint: lmm:diffeomorphism-supported-in-subgroup -/
theorem mul {ψ₁ ψ₂ : DiffeoGroup M} (h₁ : ψ₁.IsSupportedIn W) (h₂ : ψ₂.IsSupportedIn W) :
    (ψ₁ * ψ₂).IsSupportedIn W := by
  obtain ⟨K₁, hK₁W, hK₁, hψ₁⟩ := h₁
  obtain ⟨K₂, hK₂W, hK₂, hψ₂⟩ := h₂
  refine ⟨K₁ ∪ K₂, Set.union_subset hK₁W hK₂W, hK₁.union hK₂, fun y hy => ?_⟩
  rw [Set.mem_union, not_or] at hy
  rw [mul_apply, hψ₂ y hy.2, hψ₁ y hy.1]

/-- **Inverses of supported diffeomorphisms**: if ψ is supported in W, so is ψ⁻¹.

Blueprint: lmm:diffeomorphism-supported-in-subgroup -/
theorem inv {ψ : DiffeoGroup M} (h : ψ.IsSupportedIn W) : ψ⁻¹.IsSupportedIn W := by
  obtain ⟨K, hKW, hK, hψ⟩ := h
  refine ⟨K, hKW, hK, fun y hy => ?_⟩
  calc ψ⁻¹.toDiffeo y = ψ.toDiffeo.symm (ψ.toDiffeo y) := by rw [hψ y hy, inv_apply]
    _ = y := ψ.toDiffeo.symm_apply_apply y

/-- **A supported diffeomorphism fixes the points outside its set**: if ψ is supported in W,
then ψ(y) = y for every y ∉ W.

Blueprint: lmm:diffeomorphism-supported-in-maps -/
theorem apply_eq_of_notMem {ψ : DiffeoGroup M} (h : ψ.IsSupportedIn W) {y : M.Carrier}
    (hy : y ∉ W) : ψ.toDiffeo y = y := by
  obtain ⟨K, hKW, -, hψ⟩ := h
  exact hψ y fun hyK => hy (hKW hyK)

/-- **A supported diffeomorphism preserves its set**: if ψ is supported in W, then ψ(W) = W.

Blueprint: lmm:diffeomorphism-supported-in-maps -/
theorem image_eq {ψ : DiffeoGroup M} (h : ψ.IsSupportedIn W) : ψ.toDiffeo '' W = W := by
  have maps : ∀ φ : DiffeoGroup M, φ.IsSupportedIn W → ∀ x ∈ W, φ.toDiffeo x ∈ W :=
    fun φ hφ x hx => by_contra fun hc =>
      hc ((φ.toDiffeo.injective (hφ.apply_eq_of_notMem hc)).symm ▸ hx)
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun x hx => maps ψ h x hx) fun y hy => ?_
  exact ⟨ψ⁻¹.toDiffeo y, maps ψ⁻¹ h.inv y hy, ψ.toDiffeo.apply_symm_apply y⟩

/-- **A supported diffeomorphism keeps subsets of its set inside it**: if ψ is supported in W,
then ψ(S) ⊆ W for every S ⊆ W.

Blueprint: lmm:diffeomorphism-supported-in-maps -/
theorem image_subset {ψ : DiffeoGroup M} (h : ψ.IsSupportedIn W) {S : Set M.Carrier}
    (hS : S ⊆ W) : ψ.toDiffeo '' S ⊆ W :=
  (Set.image_mono hS).trans h.image_eq.subset

end IsSupportedIn

end DiffeoGroup

/-! ### Supported translations in a coordinate cell -/

namespace SmoothCoordinateCell

/-- **The support of a transported small perturbation**: for a smooth coordinate cell (z, r, φ)
with target V, a compact set K ⊆ ball z r, and a small perturbation g of ℝ⁴ with
tsupport g ⊆ K, the set φ(K) is a compact subset of V, the chart-transported diffeomorphism F_g^φ
satisfies F_g^φ(y) = y for every y ∉ φ(K), and `ofDiffeo` F_g^φ is supported in every set
W ⊇ V.

Blueprint: lmm:chart-transport-small-perturbation-support -/
theorem transportDiffeo_isSupportedIn (σ : SmoothCoordinateCell M)
    {g : SpacetimeModel → SpacetimeModel} {C : ℝ≥0} (hg : IsSmallPerturbation C g)
    {K : Set SpacetimeModel} (hK : IsCompact K) (hKB : K ⊆ ball σ.centre σ.radius)
    (hgK : tsupport g ⊆ K) :
    (IsCompact (σ.φ '' K) ∧ σ.φ '' K ⊆ σ.φ.target) ∧
      (∀ y ∉ σ.φ '' K, σ.transportDiffeo hg.toDiffeomorph hg.hasCompactSupport.isCompact
          (hgK.trans hKB) (fun _ hw => (hg.toDiffeomorph_apply_of_notMem_tsupport hw).1) y = y) ∧
      ∀ W : Set M.Carrier, σ.φ.target ⊆ W →
        (DiffeoGroup.ofDiffeo (σ.transportDiffeo hg.toDiffeomorph hg.hasCompactSupport.isCompact
          (hgK.trans hKB)
          (fun _ hw => (hg.toDiffeomorph_apply_of_notMem_tsupport hw).1))).IsSupportedIn W := by
  obtain ⟨hc, -, hKV⟩ := σ.isCompact_image_of_subset_ball hK hKB
  have hfix : ∀ y ∉ σ.φ '' K, σ.transportDiffeo hg.toDiffeomorph hg.hasCompactSupport.isCompact
      (hgK.trans hKB) (fun _ hw => (hg.toDiffeomorph_apply_of_notMem_tsupport hw).1) y = y :=
    (σ.transport_basic hg.toDiffeomorph.toEquiv hKB
      fun _ hw => (hg.toDiffeomorph_apply_of_notMem_tsupport fun h => hw (hgK h)).1).2.1
  exact ⟨⟨hc, hKV⟩, hfix, fun W hW => ⟨_, hKV.trans hW, hc, hfix⟩⟩

/-- **Small translations in a cell, with their support**: for a smooth coordinate cell (z, r, φ)
with target V, the set K_φ = φ(closedBall z (r / 2)) is a compact subset of V, and there is
δ > 0 such that for every v ∈ ℝ⁴ with ‖v‖ < δ some ψ ∈ Diff₀(M) has ψ(φ(z)) = φ(z + v) and
ψ(y) = y for every y ∉ K_φ, and is supported in every set W ⊇ V.

Blueprint: lmm:homogeneity-translate-support -/
theorem exists_translate_isSupportedIn (σ : SmoothCoordinateCell M) :
    (IsCompact (σ.φ '' closedBall σ.centre (σ.radius / 2)) ∧
        σ.φ '' closedBall σ.centre (σ.radius / 2) ⊆ σ.φ.target) ∧
      ∃ δ > 0, ∀ v : SpacetimeModel, ‖v‖ < δ →
        ∃ ψ ∈ DiffeoGroup.identityComponent M,
          ψ.toDiffeo (σ.φ σ.centre) = σ.φ (σ.centre + v) ∧
          (∀ y ∉ σ.φ '' closedBall σ.centre (σ.radius / 2), ψ.toDiffeo y = y) ∧
          ∀ W : Set M.Carrier, σ.φ.target ⊆ W → ψ.IsSupportedIn W := by
  have hr := σ.radius_pos
  have hKB : closedBall σ.centre (σ.radius / 2) ⊆ ball σ.centre σ.radius :=
    closedBall_subset_ball (by linarith)
  obtain ⟨hc, -, hKV⟩ := σ.isCompact_image_of_subset_ball (isCompact_closedBall _ _) hKB
  obtain ⟨δ, hδ, hT⟩ := exists_isSmallPerturbation_translate σ.centre hr
  refine ⟨⟨hc, hKV⟩, δ, hδ, fun v hv => ?_⟩
  obtain ⟨C, g, hg, hgK, heq⟩ := hT v hv
  obtain ⟨-, hfix, hsupp⟩ :=
    σ.transportDiffeo_isSupportedIn hg (isCompact_closedBall _ _) hKB hgK
  refine ⟨_, σ.ofDiffeo_transportDiffeo_mem_identityComponent hg (hgK.trans hKB), ?_, hfix,
    hsupp⟩
  have hz : σ.centre ∈ σ.φ.source := σ.source_eq ▸ mem_ball_self hr
  change σ.transport hg.toDiffeomorph (σ.φ σ.centre) = _
  have h1 : σ.φ.symm.toPartialEquiv (σ.φ.toPartialEquiv σ.centre) = σ.centre := σ.φ.left_inv hz
  simp only [SmoothCoordinateCell.transport, σ.φ.map_source hz, ↓reduceIte]
  rw [h1, IsSmallPerturbation.toDiffeomorph_apply, heq]

end SmoothCoordinateCell

/-! ### Homogeneity within a connected open set -/

/-- **A coordinate cell inside a neighbourhood**: for a point x of M and a neighbourhood W of x in
M there is a smooth coordinate cell (z, r, φ) of M with φ(z) = x whose target is contained in W.

Blueprint: lmm:coordinate-cell-in-open-set -/
theorem exists_smoothCoordinateCell_target_subset {x : M.Carrier} {W : Set M.Carrier}
    (hW : W ∈ 𝓝 x) :
    ∃ σ : SmoothCoordinateCell M, σ.φ σ.centre = x ∧ σ.φ.target ⊆ W := by
  have := M.boundaryless
  set e := extChartAt M.model x
  have h1 : e.symm ⁻¹' W ∈ 𝓝 (e x) :=
    (continuousAt_extChartAt_symm x).preimage_mem_nhds (by rwa [extChartAt_to_inv])
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhds_iff.1 (inter_mem (extChartAt_target_mem_nhds (I := M.model) x) h1)
  obtain ⟨σ, hz, hrad, hφ, htgt⟩ :=
    exists_smoothCoordinateCell_extChartAt x (e x) hr (hball.trans inter_subset_left)
  refine ⟨σ, ?_, ?_⟩
  · rw [hφ _ (hz ▸ hrad ▸ mem_ball_self σ.radius_pos), hz]
    exact extChartAt_to_inv x
  · rw [htgt]
    rintro y ⟨hys, hyb⟩
    have hy := (hball hyb).2
    rwa [mem_preimage, e.left_inv hys] at hy

/-- **Nearby points are related within a neighbourhood**: for a point x of M and a neighbourhood W
of x in M there is a neighbourhood W_x of x such that for every y ∈ W_x some ψ ∈ Diff₀(M)
supported in W has ψ(x) = y.

Blueprint: lmm:homogeneity-local-within -/
theorem exists_mem_nhds_forall_exists_isSupportedIn {x : M.Carrier} {W : Set M.Carrier}
    (hW : W ∈ 𝓝 x) :
    ∃ Wx ∈ 𝓝 x, ∀ y ∈ Wx,
      ∃ ψ ∈ DiffeoGroup.identityComponent M, ψ.IsSupportedIn W ∧ ψ.toDiffeo x = y := by
  obtain ⟨σ, hc, hσW⟩ := exists_smoothCoordinateCell_target_subset hW
  obtain ⟨-, δ, hδ, hψ⟩ := σ.exists_translate_isSupportedIn
  have hz : σ.centre ∈ σ.φ.source := σ.source_eq ▸ mem_ball_self σ.radius_pos
  have hxt : x ∈ σ.φ.target := hc ▸ σ.φ.map_source hz
  have hsx : σ.φ.symm x = σ.centre := hc ▸ σ.φ.toPartialEquiv.left_inv hz
  refine ⟨σ.φ.target ∩ σ.φ.symm ⁻¹' ball σ.centre δ,
    inter_mem (σ.φ.open_target.mem_nhds hxt)
      (σ.φ.toOpenPartialHomeomorph.continuousAt_symm hxt (hsx ▸ ball_mem_nhds _ hδ)), ?_⟩
  rintro y ⟨hyt, hyb⟩
  obtain ⟨ψ, hψ₀, hψy, -, hψW⟩ := hψ (σ.φ.symm y - σ.centre) (mem_ball_iff_norm.1 hyb)
  refine ⟨ψ, hψ₀, hψW W hσW, ?_⟩
  rw [← hc, hψy, add_sub_cancel]
  exact σ.φ.toPartialEquiv.right_inv hyt

/-- **Homogeneity within a connected open set**: for an open, preconnected set W of M and all
x, z ∈ W, some ψ ∈ Diff₀(M) supported in W has ψ(z) = x.

Blueprint: thrm:homogeneity-within -/
theorem exists_isSupportedIn_apply_eq {W : Set M.Carrier} (hW : IsOpen W)
    (hWc : IsPreconnected W) {x z : M.Carrier} (hx : x ∈ W) (hz : z ∈ W) :
    ∃ ψ ∈ DiffeoGroup.identityComponent M, ψ.IsSupportedIn W ∧ ψ.toDiffeo z = x := by
  refine hWc.induction₂'
    (fun a b => ∃ ψ ∈ DiffeoGroup.identityComponent M, ψ.IsSupportedIn W ∧ ψ.toDiffeo a = b)
    (fun a ha => ?_) (fun a b c _ _ _ ⟨ψ, hψ, hψW, hab⟩ ⟨χ, hχ, hχW, hbc⟩ =>
      ⟨χ * ψ, mul_mem hχ hψ, hχW.mul hψW, by rw [DiffeoGroup.mul_apply, hab, hbc]⟩) hz hx
  obtain ⟨Wa, hWa, h⟩ := exists_mem_nhds_forall_exists_isSupportedIn (hW.mem_nhds ha)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hWa] with b hb
  obtain ⟨ψ, hψ, hψW, hab⟩ := h b hb
  exact ⟨⟨ψ, hψ, hψW, hab⟩, ψ⁻¹, inv_mem hψ, hψW.inv, by
    rw [DiffeoGroup.inv_apply, ← hab, Diffeomorph.symm_apply_apply]⟩

/-- **Avoiding a point by a supported diffeomorphism**: for an open, preconnected set W of M and
S ⊊ W, every point x of M has some ψ ∈ Diff₀(M) supported in W with ψ(S) ⊆ W and x ∉ ψ(S).

Blueprint: lmm:supported-diffeomorphism-avoid-point -/
theorem exists_isSupportedIn_notMem_image {W S : Set M.Carrier} (hW : IsOpen W)
    (hWc : IsPreconnected W) (hSW : S ⊂ W) (x : M.Carrier) :
    ∃ ψ ∈ DiffeoGroup.identityComponent M,
      ψ.IsSupportedIn W ∧ ψ.toDiffeo '' S ⊆ W ∧ x ∉ ψ.toDiffeo '' S := by
  by_cases hxS : x ∈ S
  · obtain ⟨z, hzW, hzS⟩ := Set.exists_of_ssubset hSW
    obtain ⟨ψ, hψ, hψW, hzx⟩ := exists_isSupportedIn_apply_eq hW hWc (hSW.subset hxS) hzW
    refine ⟨ψ, hψ, hψW, hψW.image_subset hSW.subset, ?_⟩
    rintro ⟨s, hs, hsx⟩
    exact hzS (ψ.toDiffeo.injective (hsx.trans hzx.symm) ▸ hs)
  · have h1 : (1 : DiffeoGroup M).toDiffeo '' S = S := by
      rw [DiffeoGroup.toDiffeo_one, Diffeomorph.coe_refl, image_id]
    exact ⟨1, one_mem _, DiffeoGroup.isSupportedIn_one W, h1.symm ▸ hSW.subset, h1.symm ▸ hxS⟩

end Spacetime

end Hilbert6
