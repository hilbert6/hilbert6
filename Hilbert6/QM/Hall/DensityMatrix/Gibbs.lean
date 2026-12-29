/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.AQFT.KMS
import Hilbert6.QM.Hall.DensityMatrix.DensityMatrix
import Hilbert6.QM.Hall.DensityMatrix.Dynamics
import Hilbert6.Spectral.Unbounded.Eigenvector
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Gibbs states

This file formalises the Gibbs states of Section 19.5 of Hall, *Quantum Theory for
Mathematicians* (GTM 267), and proves that they are KMS states of the Heisenberg flow.

Throughout, `Ĥ` is a self-adjoint operator on `H`, `f_β(x) = e^{-βx}`, and the **Gibbs
hypothesis (G)** is the pair of hypotheses

* `hG : functionalCalculus hĤ (fun x => (Real.exp (-β * x) : ℂ)) = (G : H →ₗ[ℂ] H).toPMap ⊤`:
  the operator `f_β(Ĥ)` of the unbounded functional calculus is everywhere defined and equal to
  the bounded operator `G`, written `G = e^{-βĤ}`;
* `hGtr : IsTraceClass G`.

The convention `β > 0` of the blueprint is assumed (`hβ : 0 < β`) exactly where a statement uses
it.

## Main definitions

* `Hilbert6.DensityMatrix.gibbs` (`def:gibbs-density-matrix`): the Gibbs density matrix
  `ρ_β = e^{-βĤ} / Z`.
* `Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily.toState`
  (`def:expectation-family-gns-state`): the C*-state of `𝓑(H)` of a family of expectation
  values.
* `Hilbert6.QM.Hall.DensityMatrix.heisenbergFlow` (`def:heisenberg-flow`): the Heisenberg flow
  `α_t(A) = U(t) A U(t)⁻¹`.

## Main results

* `Hilbert6.QM.Hall.DensityMatrix.exists_gibbs_eigenbasis` (`prpstn:gibbs-eigenbasis`).
* `Hilbert6.QM.Hall.DensityMatrix.gibbs_isKMSState` (`thrm:gibbs-kms`): the Gibbs state is an
  `(α, β)`-KMS state of the Heisenberg flow.

## Implementation notes

The Gibbs KMS function
`F_ab(z) = ∑_{(j,k)} Z⁻¹ g_j a_{jk} b_{kj} e^{iz(E_k - E_j)}` is written inside the statements,
not as a definition, with `g_j = e^{-βE_j}`, `a_{jk} = ⟪e_j, a e_k⟫` and
`Z = (tr⁺ G).toReal`.
-/

universe u

namespace Hilbert6

open scoped InnerProductSpace InnerProduct ENNReal ComplexOrder Topology
open Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Compact operators -/

omit [CompleteSpace H] in
/-- **Rank-one operators are compact.** Every rank-one operator `|φ⟩⟨ψ|` is compact.

Blueprint: lmm:finite-rank-compact -/
theorem isCompactOperator_rankOne (φ ψ : H) :
    IsCompactOperator (InnerProductSpace.rankOne ℂ φ ψ) := by
  rw [InnerProductSpace.rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ ψ)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ φ)

omit [CompleteSpace H] in
/-- **Finite sums of rank-one operators are compact.** Every finite sum
`∑_{j ∈ F} |φ_j⟩⟨ψ_j|` is compact.

Blueprint: lmm:finite-rank-compact -/
theorem isCompactOperator_sum_rankOne {ι : Type*} (F : Finset ι) (φ ψ : ι → H) :
    IsCompactOperator (∑ j ∈ F, InnerProductSpace.rankOne ℂ (φ j) (ψ j)) :=
  Finset.sum_induction _ IsCompactOperator (fun _ _ ha hb => ha.add hb)
    isCompactOperator_zero fun _ _ => isCompactOperator_rankOne _ _

/-- **The operator norm is at most the Hilbert–Schmidt sum.** If `j ↦ ‖T e_j‖²` is summable
for a Hilbert basis `{e_j}`, then `‖T‖² ≤ ∑_j ‖T e_j‖²`.

Blueprint: lmm:opnorm-le-hs-sum -/
theorem norm_sq_le_tsum_norm_apply_sq {ι : Type*} (T : H →L[ℂ] H) (e : HilbertBasis ι ℂ H)
    (hT : Summable fun j => ‖T (e j)‖ ^ 2) :
    ‖T‖ ^ 2 ≤ ∑' j, ‖T (e j)‖ ^ 2 := by
  have hs : 0 ≤ ∑' j, ‖T (e j)‖ ^ 2 := tsum_nonneg fun _ => by positivity
  have key : ∀ y, ‖ContinuousLinearMap.adjoint T y‖ ≤ √(∑' j, ‖T (e j)‖ ^ 2) * ‖y‖ := fun y => by
    have h1 : ‖ContinuousLinearMap.adjoint T y‖ ^ 2 ≤ (∑' j, ‖T (e j)‖ ^ 2) * ‖y‖ ^ 2 := by
      rw [← e.tsum_norm_inner_sq, ← tsum_mul_right]
      refine (e.summable_norm_inner_sq _).tsum_le_tsum (fun j => ?_) (hT.mul_right _)
      rw [ContinuousLinearMap.adjoint_inner_right, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_mul hs, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h2
  have h2 : ‖ContinuousLinearMap.adjoint T‖ ≤ √(∑' j, ‖T (e j)‖ ^ 2) :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) key
  rw [LinearIsometryEquiv.norm_map] at h2
  exact (Real.le_sqrt (norm_nonneg _) hs).1 h2

/-- **The truncation bound.** Let `∑_j ‖S e_j‖² < ∞` and `S_F = ∑_{j ∈ F} |S e_j⟩⟨e_j|`. Then
`(S - S_F) e_j = [j ∉ F] S e_j`, the family `j ↦ ‖(S - S_F) e_j‖²` is summable, and
`‖S - S_F‖² ≤ ∑_{j ∉ F} ‖S e_j‖²`.

Blueprint: lmm:hs-truncation-bound -/
theorem norm_sub_sum_rankOne_sq_le {ι : Type*} (S : H →L[ℂ] H) (e : HilbertBasis ι ℂ H)
    (hS : Summable fun j => ‖S (e j)‖ ^ 2) (F : Finset ι) :
    (∀ j, (S - ∑ i ∈ F, InnerProductSpace.rankOne ℂ (S (e i)) (e i)) (e j) =
        (↑F : Set ι)ᶜ.indicator (fun i => S (e i)) j) ∧
      Summable (fun j => ‖(S - ∑ i ∈ F, InnerProductSpace.rankOne ℂ (S (e i)) (e i)) (e j)‖ ^ 2) ∧
      ‖S - ∑ i ∈ F, InnerProductSpace.rankOne ℂ (S (e i)) (e i)‖ ^ 2 ≤
        ∑' j : {j // j ∉ F}, ‖S (e j)‖ ^ 2 := by
  classical
  have h1 : ∀ j, (S - ∑ i ∈ F, InnerProductSpace.rankOne ℂ (S (e i)) (e i)) (e j) =
      (↑F : Set ι)ᶜ.indicator (fun i => S (e i)) j := fun j => by
    simp only [sub_apply, sum_apply, InnerProductSpace.rankOne_apply,
      orthonormal_iff_ite.1 e.orthonormal, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq']
    by_cases hj : j ∈ F <;> simp [hj]
  have h2 : ∀ j, ‖(S - ∑ i ∈ F, InnerProductSpace.rankOne ℂ (S (e i)) (e i)) (e j)‖ ^ 2 =
      (↑F : Set ι)ᶜ.indicator (fun i => ‖S (e i)‖ ^ 2) j := fun j => by
    rw [h1]; by_cases hj : j ∈ (↑F : Set ι)ᶜ <;> simp [hj]
  have hsum : Summable (fun j =>
      ‖(S - ∑ i ∈ F, InnerProductSpace.rankOne ℂ (S (e i)) (e i)) (e j)‖ ^ 2) := by
    simp_rw [h2]; exact hS.indicator _
  refine ⟨h1, hsum, (norm_sq_le_tsum_norm_apply_sq _ e hsum).trans_eq ?_⟩
  simp_rw [h2]
  exact (tsum_subtype ((↑F : Set ι)ᶜ) fun i => ‖S (e i)‖ ^ 2).symm

/-- **The truncations converge in norm.** If `∑_j ‖S e_j‖² < ∞`, then
`S_F = ∑_{j ∈ F} |S e_j⟩⟨e_j| → S` in operator norm along the finite sets `F`.

Blueprint: lmm:hs-truncation-tendsto -/
theorem tendsto_sum_rankOne_apply {ι : Type*} (S : H →L[ℂ] H) (e : HilbertBasis ι ℂ H)
    (hS : Summable fun j => ‖S (e j)‖ ^ 2) :
    Tendsto (fun F : Finset ι => ∑ j ∈ F, InnerProductSpace.rankOne ℂ (S (e j)) (e j)) atTop
      (𝓝 S) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun F : Finset ι => √(∑' j : {j // j ∉ F}, ‖S (e j)‖ ^ 2)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_tsum_compl_atTop_zero fun j => ‖S (e j)‖ ^ 2)
    rwa [Real.sqrt_zero] at this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun F => ?_) ht
  rw [norm_sub_rev]
  exact Real.le_sqrt_of_sq_le (norm_sub_sum_rankOne_sq_le S e hS F).2.2

/-- **A finite Hilbert–Schmidt sum implies compactness.** If `∑_j ‖S e_j‖² < ∞` for a Hilbert
basis `{e_j}`, then `S` is compact.

Blueprint: lmm:hs-compact -/
theorem isCompactOperator_of_summable_norm_apply_sq {ι : Type*} (S : H →L[ℂ] H)
    (e : HilbertBasis ι ℂ H) (hS : Summable fun j => ‖S (e j)‖ ^ 2) :
    IsCompactOperator S :=
  isCompactOperator_of_tendsto (tendsto_sum_rankOne_apply S e hS)
    (Eventually.of_forall fun F => by
      convert isCompactOperator_sum_rankOne F (fun j => S (e j)) e
      ext x; simp only [sum_apply, Finset.sum_apply])

/-- **A non-negative operator of finite trace is compact.**

Blueprint: lmm:finite-trace-compact -/
theorem isCompactOperator_of_traceNonneg_lt_top {T : H →L[ℂ] H} (hT : T.IsPositive)
    (hfin : traceNonneg T < ∞) :
    IsCompactOperator T := by
  obtain ⟨-, h1, h2, -⟩ := sqrt_inner_eq_norm_sq hT
  have hs := (traceNonneg_eq_tsum hT (traceBasis H)).2 ▸ hfin
  have hc := isCompactOperator_of_summable_norm_apply_sq _ (traceBasis H)
    (summable_norm_sq_of_tsum_enorm_sq_lt_top (traceBasis H) hs).1
  rw [h1] at h2
  rw [← h2]
  exact hc.clm_comp _

/-- **The eigenspaces of a compact injective operator are finite-dimensional.** For every
`λ ∈ ℂ`, `ker(T - λ)` is finite-dimensional.

Blueprint: lmm:compact-eigenspaces-finite -/
theorem finiteDimensional_eigenspace_of_injective {T : H →L[ℂ] H} (hT : IsCompactOperator T)
    (hinj : Function.Injective T) (μ : ℂ) :
    FiniteDimensional ℂ (Module.End.eigenspace (T : H →ₗ[ℂ] H) μ) := by
  by_cases hμ : μ = 0
  · subst hμ
    rw [Module.End.eigenspace_zero, LinearMap.ker_eq_bot.mpr hinj]
    infer_instance
  · exact ContinuousLinearMap.finite_dimensional_eigenspace hT μ hμ

/-- **The collected eigenvectors are orthonormal.** For a compact, injective, non-negative `T`,
the family on pairs `(λ, i)` of the vectors `v_{λ,i}` of the orthonormal bases
`stdOrthonormalBasis` of the eigenspaces `ker(T - λ)` is orthonormal.

Blueprint: lmm:compact-eigenvectors-orthonormal -/
theorem orthonormal_sigma_eigenspaces {T : H →L[ℂ] H} (hT : IsCompactOperator T)
    (hinj : Function.Injective T) (hpos : T.IsPositive) :
    haveI := finiteDimensional_eigenspace_of_injective hT hinj
    Orthonormal ℂ (fun p : Σ μ : ℂ, Fin (Module.finrank ℂ
        (Module.End.eigenspace (T : H →ₗ[ℂ] H) μ)) =>
      ((stdOrthonormalBasis ℂ (Module.End.eigenspace (T : H →ₗ[ℂ] H) p.1) p.2 : _) : H)) := by
  have := finiteDimensional_eigenspace_of_injective hT hinj
  exact hpos.isSymmetric.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
    fun μ => (stdOrthonormalBasis ℂ _).orthonormal

/-- **The collected eigenvectors are total.** For a compact, injective, non-negative `T`, the
orthogonal complement of the span of the family `v_{(λ,i)}` of
`orthonormal_sigma_eigenspaces` is `{0}`.

Blueprint: lmm:compact-eigenvectors-total -/
theorem orthogonal_span_sigma_eigenspaces_eq_bot {T : H →L[ℂ] H} (hT : IsCompactOperator T)
    (hinj : Function.Injective T) (hpos : T.IsPositive) :
    haveI := finiteDimensional_eigenspace_of_injective hT hinj
    (Submodule.span ℂ (Set.range (fun p : Σ μ : ℂ, Fin (Module.finrank ℂ
        (Module.End.eigenspace (T : H →ₗ[ℂ] H) μ)) =>
      ((stdOrthonormalBasis ℂ (Module.End.eigenspace (T : H →ₗ[ℂ] H) p.1) p.2 : _) : H))))ᗮ =
      ⊥ := by
  have := finiteDimensional_eigenspace_of_injective hT hinj
  refine eq_bot_iff.mpr ((Submodule.orthogonal_le (iSup_le fun μ => ?_)).trans
    (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hT hpos.isSymmetric).le)
  intro x hx
  let b := stdOrthonormalBasis ℂ (Module.End.eigenspace (T : H →ₗ[ℂ] H) μ)
  have hx' : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : H) := by
    conv_lhs => rw [show x = ((⟨x, hx⟩ : Module.End.eigenspace (T : H →ₗ[ℂ] H) μ) : H) from rfl,
      ← b.sum_repr ⟨x, hx⟩]
    simp
  rw [hx']
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨μ, i⟩, rfl⟩)

/-- **A Hilbert basis of eigenvectors.** A compact, injective, non-negative `T` has a Hilbert
basis `{e_j}` of eigenvectors, `T e_j = g_j e_j` with `g_j > 0`.

Blueprint: lmm:compact-positive-eigenbasis -/
theorem exists_hilbertBasis_eigenvectors_of_isCompactOperator {T : H →L[ℂ] H}
    (hT : IsCompactOperator T) (hinj : Function.Injective T) (hpos : T.IsPositive) :
    ∃ (ι : Type) (e : HilbertBasis ι ℂ H) (g : ι → ℝ),
      (∀ j, 0 < g j) ∧ ∀ j, T (e j) = (g j : ℂ) • e j := by
  have := finiteDimensional_eigenspace_of_injective hT hinj
  have key : ∀ (μ : ℂ) (x : H), x ∈ Module.End.eigenspace (T : H →ₗ[ℂ] H) μ → ‖x‖ = 1 →
      T x = (μ.re : ℂ) • x ∧ 0 < μ.re := by
    intro μ x hx hx1
    have hTx : T x = μ • x := Module.End.mem_eigenspace_iff.mp hx
    have hreal : (μ.re : ℂ) = μ := RCLike.conj_eq_iff_re.mp
      (hpos.isSymmetric.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨hx, by rintro rfl; simp at hx1⟩))
    have hnn : 0 ≤ μ.re := by
      have := hpos.re_inner_nonneg_left x
      rw [hTx, inner_smul_left, inner_self_eq_norm_sq_to_K, hx1] at this
      simpa using this
    refine ⟨by rw [hreal, hTx], lt_of_le_of_ne hnn fun h => ?_⟩
    have hμ : μ = 0 := by rw [← hreal, ← h]; simp
    have : x = 0 := hinj (by rw [hTx, hμ, zero_smul, map_zero])
    simp [this] at hx1
  refine ⟨_, HilbertBasis.mkOfOrthogonalEqBot (orthonormal_sigma_eigenspaces hT hinj hpos)
    (orthogonal_span_sigma_eigenspaces_eq_bot hT hinj hpos), fun p => p.1.re, fun p => ?_,
    fun p => ?_⟩ <;>
  · have := key p.1 _ (stdOrthonormalBasis ℂ _ p.2).property
      ((stdOrthonormalBasis ℂ _).orthonormal.1 p.2)
    simp only [HilbertBasis.coe_mkOfOrthogonalEqBot]
    first | exact this.2 | exact this.1

/-- **The trace in an eigenbasis.** If `T ≥ 0` and `T e_j = g_j e_j`, `g_j > 0`, in a Hilbert
basis `{e_j}`, then `tr⁺(T) = ∑_j ofReal g_j`; if moreover `tr⁺(T) < ∞`, then `j ↦ g_j` is
summable and `(tr⁺ T).toReal = ∑_j g_j`.

Blueprint: lmm:gibbs-trace-eigenbasis -/
theorem traceNonneg_eq_tsum_of_eigenbasis {ι : Type*} {T : H →L[ℂ] H} (hT : T.IsPositive)
    (e : HilbertBasis ι ℂ H) (g : ι → ℝ) (hg : ∀ j, 0 < g j)
    (hTe : ∀ j, T (e j) = (g j : ℂ) • e j) :
    traceNonneg T = ∑' j, ENNReal.ofReal (g j) ∧
      (traceNonneg T < ∞ → Summable g ∧ (traceNonneg T).toReal = ∑' j, g j) := by
  have h1 : traceNonneg T = ∑' j, ENNReal.ofReal (g j) := by
    rw [(traceNonneg_eq_tsum hT e).1]
    congr 1; ext j
    rw [hTe, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 j]
    simp
  refine ⟨h1, fun hfin => ?_⟩
  rw [h1] at hfin ⊢
  have hs := ENNReal.summable_toReal hfin.ne
  simp only [ENNReal.toReal_ofReal (hg _).le] at hs
  refine ⟨hs, ?_⟩
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (hg _).le]

/-- **The trace of a non-negative multiple.** `tr⁺(c T) = c tr⁺(T)` for every real `c ≥ 0`.

Blueprint: lmm:trace-nonneg-smul -/
theorem traceNonneg_smul (T : H →L[ℂ] H) {c : ℝ} (hc : 0 ≤ c) :
    traceNonneg ((c : ℂ) • T) = ENNReal.ofReal c * traceNonneg T := by
  unfold traceNonneg
  rw [← ENNReal.tsum_mul_left]
  congr 1; ext w
  rw [show ((c : ℂ) • T) (traceBasis H w) = (c : ℂ) • T (traceBasis H w) from rfl,
    inner_smul_right, Complex.re_ofReal_mul, ENNReal.ofReal_mul hc]

/-! ### Matrix elements -/

/-- **Matrix elements of a product.** In a Hilbert basis `{e_j}`,
`⟪e_j, a c e_j⟫ = ∑_k a_{jk} c_{kj}` as an unconditional sum, with `a_{jk} = ⟪e_j, a e_k⟫`.

Blueprint: lmm:matrix-element-product -/
theorem hasSum_inner_mul_apply {ι : Type*} (e : HilbertBasis ι ℂ H) (a c : H →L[ℂ] H) (j : ι) :
    HasSum (fun k => ⟪e j, a (e k)⟫_ℂ * ⟪e k, c (e j)⟫_ℂ) ⟪e j, (a * c) (e j)⟫_ℂ := by
  have h := e.hasSum_inner_mul_inner (ContinuousLinearMap.adjoint a (e j)) (c (e j))
  simp only [ContinuousLinearMap.adjoint_inner_left] at h
  exact h

/-- **Rows and columns are square-summable.** In a Hilbert basis `{e_j}`, the families
`k ↦ |a_{jk}|²` and `k ↦ |a_{kj}|²` are summable with sums at most `‖a‖²`.

Blueprint: lmm:matrix-row-bessel -/
theorem summable_norm_inner_apply_sq {ι : Type*} (e : HilbertBasis ι ℂ H) (a : H →L[ℂ] H)
    (j : ι) :
    (Summable (fun k => ‖⟪e j, a (e k)⟫_ℂ‖ ^ 2) ∧ ∑' k, ‖⟪e j, a (e k)⟫_ℂ‖ ^ 2 ≤ ‖a‖ ^ 2) ∧
      (Summable (fun k => ‖⟪e k, a (e j)⟫_ℂ‖ ^ 2) ∧ ∑' k, ‖⟪e k, a (e j)⟫_ℂ‖ ^ 2 ≤ ‖a‖ ^ 2) := by
  have hn : ∀ x : H, ‖x‖ ≤ 1 → ‖a x‖ ^ 2 ≤ ‖a‖ ^ 2 ∧
      ‖ContinuousLinearMap.adjoint a x‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    intro x hx
    refine ⟨pow_le_pow_left₀ (norm_nonneg _) ?_ 2, pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
    · simpa using a.le_opNorm_of_le hx
    · simpa [LinearIsometryEquiv.norm_map] using (ContinuousLinearMap.adjoint a).le_opNorm_of_le hx
  have hej : ‖e j‖ ≤ 1 := (e.orthonormal.1 j).le
  have hrow : (fun k => ‖⟪e j, a (e k)⟫_ℂ‖ ^ 2) =
      fun k => ‖⟪e k, ContinuousLinearMap.adjoint a (e j)⟫_ℂ‖ ^ 2 := by
    ext k; rw [← ContinuousLinearMap.adjoint_inner_left, norm_inner_symm]
  rw [hrow]
  exact ⟨⟨Orthonormal.inner_products_summable _ e.orthonormal,
      (Orthonormal.tsum_inner_products_le _ e.orthonormal).trans (hn _ hej).2⟩,
    ⟨Orthonormal.inner_products_summable _ e.orthonormal,
      (Orthonormal.tsum_inner_products_le _ e.orthonormal).trans (hn _ hej).1⟩⟩

end Hilbert6

namespace Hilbert6
namespace QM
namespace Hall
namespace DensityMatrix

open scoped InnerProductSpace InnerProduct ENNReal ComplexOrder Topology
open Filter MeasureTheory Spectral Spectral.Unbounded Spectral.Stone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### The operator `e^{-βĤ}` -/

/-- **Expectation values and norms of `e^{-βĤ}`.** Under `f_β(Ĥ) = G`, for every `ψ`, `f_β`
and `f_β²` are `μ^Ĥ_ψ`-integrable, `⟪ψ, Gψ⟫ = ∫ e^{-βx} dμ^Ĥ_ψ` and
`‖Gψ‖² = ∫ e^{-2βx} dμ^Ĥ_ψ`.

Blueprint: lmm:gibbs-operator-moments -/
theorem gibbsOperator_moments {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) {β : ℝ}
    {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) (ψ : H) :
    Integrable (fun x : ℝ => Real.exp (-β * x)) ((spectralMeasure hĤ).assoc ψ) ∧
      Integrable (fun x : ℝ => Real.exp (-β * x) ^ 2) ((spectralMeasure hĤ).assoc ψ) ∧
      ⟪ψ, G ψ⟫_ℂ = ((∫ x, Real.exp (-β * x) ∂((spectralMeasure hĤ).assoc ψ) : ℝ) : ℂ) ∧
      ‖G ψ‖ ^ 2 = ∫ x, Real.exp (-β * x) ^ 2 ∂((spectralMeasure hĤ).assoc ψ) := by
  set μ := spectralMeasure hĤ
  have hf : Measurable fun x : ℝ => (Real.exp (-β * x) : ℂ) := by fun_prop
  have hdom : ψ ∈ integralDomain μ fun x : ℝ => (Real.exp (-β * x) : ℂ) := by
    rw [← functionalCalculus_domain, hG]; trivial
  have hGψ : pmapIntegral μ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) ⟨ψ, hdom⟩ = G ψ := by
    have key : ∀ (B : H →ₗ.[ℂ] H) (_ : B = (G : H →ₗ[ℂ] H).toPMap ⊤) (h : ψ ∈ B.domain),
        B ⟨ψ, h⟩ = G ψ := by
      rintro B rfl h; rfl
    exact key _ hG hdom
  have : IsFiniteMeasure (μ.assoc ψ) := ⟨by rw [assoc_univ_eq]; exact ENNReal.ofReal_lt_top⟩
  have hsq : ∀ x : ℝ, ‖(Real.exp (-β * x) : ℂ)‖ ^ 2 = Real.exp (-β * x) ^ 2 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [RCLike.re_to_complex, Complex.ofReal_re] using
      (((mem_integralDomain μ).1 hdom).integrable one_le_two).re
  · simpa only [hsq] using ((mem_integralDomain μ).1 hdom).integrable_norm_pow two_ne_zero
  · rw [← hGψ]
    exact (inner_self_pmapIntegral μ hf ⟨ψ, hdom⟩).trans integral_ofReal
  · rw [← hGψ]
    exact (norm_sq_pmapIntegral μ hf ⟨ψ, hdom⟩).trans (by simp only [hsq])

/-- **The expectation values of `e^{-βĤ}` are positive.** Under `f_β(Ĥ) = G`, `⟪ψ, Gψ⟫` is
real and non-negative for every `ψ`, and positive for `ψ ≠ 0`.

Blueprint: lmm:gibbs-operator-inner-pos -/
theorem gibbsOperator_inner_pos {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) {β : ℝ}
    {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) (ψ : H) :
    0 ≤ ⟪ψ, G ψ⟫_ℂ ∧ (ψ ≠ 0 → 0 < ⟪ψ, G ψ⟫_ℂ) := by
  obtain ⟨hi, -, hinner, -⟩ := gibbsOperator_moments hĤ hG ψ
  rw [hinner, Complex.zero_le_real, Complex.zero_lt_real]
  refine ⟨integral_nonneg fun x => (Real.exp_pos _).le, fun hψ => ?_⟩
  rw [integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos _).le) hi,
    Function.support_eq_univ fun x => (Real.exp_pos _).ne', assoc_univ_eq]
  exact ENNReal.ofReal_pos.2 (by positivity)

/-- **`e^{-βĤ}` is non-negative and injective.** Under `f_β(Ĥ) = G`, `G ≥ 0` and `G` is
injective.

Blueprint: lmm:gibbs-operator-positive -/
theorem gibbsOperator_isPositive_injective {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) {β : ℝ}
    {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) :
    G.IsPositive ∧ Function.Injective G := by
  have hreal : ∀ x, ⟪G x, x⟫_ℂ =
      ((∫ y, Real.exp (-β * y) ∂((spectralMeasure hĤ).assoc x) : ℝ) : ℂ) := fun x => by
    rw [← inner_conj_symm, (gibbsOperator_moments hĤ hG x).2.2.1, Complex.conj_ofReal]
  refine ⟨(G.isPositive_iff_complex).2 fun x => ?_, (injective_iff_map_eq_zero G).2 fun x hx => ?_⟩
  · rw [hreal, RCLike.re_to_complex, Complex.ofReal_re]
    exact ⟨rfl, integral_nonneg fun y => (Real.exp_pos _).le⟩
  · by_contra hne
    have := ((gibbsOperator_inner_pos hĤ hG x).2 hne).ne'
    rw [hx, inner_zero_right] at this
    exact this rfl

/-- **The second moment about `g`.** Under `f_β(Ĥ) = G`, for every `ψ` and real `g`,
`x ↦ (e^{-βx} - g)²` is `μ^Ĥ_ψ`-integrable and
`∫ (e^{-βx} - g)² dμ^Ĥ_ψ = ‖Gψ‖² - 2g Re⟪ψ, Gψ⟫ + g²‖ψ‖²`.

Blueprint: lmm:gibbs-operator-moment-expansion -/
theorem gibbsOperator_moment_expansion {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) {β : ℝ}
    {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) (ψ : H) (g : ℝ) :
    Integrable (fun x : ℝ => (Real.exp (-β * x) - g) ^ 2) ((spectralMeasure hĤ).assoc ψ) ∧
      ∫ x, (Real.exp (-β * x) - g) ^ 2 ∂((spectralMeasure hĤ).assoc ψ) =
        ‖G ψ‖ ^ 2 - 2 * g * (⟪ψ, G ψ⟫_ℂ).re + g ^ 2 * ‖ψ‖ ^ 2 := by
  obtain ⟨hf, hf2, hinner, hnorm⟩ := gibbsOperator_moments hĤ hG ψ
  set μ := (spectralMeasure hĤ).assoc ψ
  have : IsFiniteMeasure μ := ⟨by rw [assoc_univ_eq]; exact ENNReal.ofReal_lt_top⟩
  have hexp : (fun x : ℝ => (Real.exp (-β * x) - g) ^ 2) =
      fun x => Real.exp (-β * x) ^ 2 - 2 * g * Real.exp (-β * x) + g ^ 2 * 1 := by
    ext x; ring
  have hi1 : Integrable (fun x : ℝ => Real.exp (-β * x) ^ 2 - 2 * g * Real.exp (-β * x)) μ :=
    hf2.sub (hf.const_mul (2 * g))
  have hi2 : Integrable (fun _ : ℝ => g ^ 2 * (1 : ℝ)) μ := integrable_const _
  refine ⟨hexp ▸ hi1.add hi2, ?_⟩
  have hone : ∫ _ : ℝ, (1 : ℝ) ∂μ = ‖ψ‖ ^ 2 := by
    rw [integral_const, smul_eq_mul, mul_one, Measure.real, assoc_univ_eq,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hexp, integral_add hi1 hi2, integral_sub hf2 (hf.const_mul _), integral_const_mul,
    integral_const_mul, hone, hnorm, hinner, Complex.ofReal_re]

/-- **The variance of `e^{-βĤ}`.** Under `f_β(Ĥ) = G`, for every `ψ` and real `g`,
`x ↦ (e^{-βx} - g)²` is `μ^Ĥ_ψ`-integrable and `∫ (e^{-βx} - g)² dμ^Ĥ_ψ = ‖Gψ - gψ‖²`.

Blueprint: lmm:gibbs-operator-variance -/
theorem gibbsOperator_variance {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) {β : ℝ}
    {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) (ψ : H) (g : ℝ) :
    Integrable (fun x : ℝ => (Real.exp (-β * x) - g) ^ 2) ((spectralMeasure hĤ).assoc ψ) ∧
      ∫ x, (Real.exp (-β * x) - g) ^ 2 ∂((spectralMeasure hĤ).assoc ψ) =
        ‖G ψ - (g : ℂ) • ψ‖ ^ 2 := by
  obtain ⟨hi, heq⟩ := gibbsOperator_moment_expansion hĤ hG ψ g
  refine ⟨hi, ?_⟩
  rw [heq, @norm_sub_sq ℂ, inner_smul_right, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]
  rw [show RCLike.re ((g : ℂ) * ⟪G ψ, ψ⟫_ℂ) = g * (⟪ψ, G ψ⟫_ℂ).re from by
    change ((g : ℂ) * _).re = _
    rw [Complex.re_ofReal_mul, ← inner_conj_symm, Complex.conj_re]]
  ring

/-- **Eigenvectors of `e^{-βĤ}` are spectrally concentrated.** Under `f_β(Ĥ) = G`, if
`Gψ = gψ` with `g > 0`, then `μ^Ĥ({E})ψ = ψ` for `E = -(log g)/β`, so that `g = e^{-βE}`.

Blueprint: lmm:gibbs-eigenvector-concentrated -/
theorem gibbsOperator_spectralMeasure_singleton_apply {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ)
    {β : ℝ} (hβ : 0 < β) {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) {g : ℝ} {ψ : H} (hψ : G ψ = (g : ℂ) • ψ) :
    spectralMeasure hĤ {-Real.log g / β} ψ = ψ := by
  obtain ⟨hint, heq⟩ := gibbsOperator_variance hĤ hG ψ g
  rw [hψ, sub_self, norm_zero] at heq
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hint).1 (by simpa using heq)
  have hnull : (spectralMeasure hĤ).assoc ψ {-Real.log g / β}ᶜ = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hae
    refine measure_mono_null (fun x hx => ?_) hae
    refine pow_ne_zero 2 (sub_ne_zero.2 fun h => hx ?_)
    have := congrArg Real.log h
    rw [Real.log_exp] at this
    change x = -Real.log g / β
    field_simp
    linarith
  have := ((projectionValuedMeasure_apply_of_assoc_eq_zero _ ψ
    (measurableSet_singleton _).compl).2 hnull).2
  rwa [compl_compl] at this

/-- **Vectors of an atom are eigenvectors.** If `A` is self-adjoint and `μ^A({c})ψ = ψ`, then
`ψ ∈ Dom(A)` and `Aψ = cψ`.

Blueprint: lmm:spectral-atom-eigenvector -/
theorem eigenvector_of_spectralMeasure_singleton_apply {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (c : ℝ) {ψ : H} (hψ : spectralMeasure hA {c} ψ = ψ) :
    ∃ h : ψ ∈ A.domain, A ⟨ψ, h⟩ = (c : ℂ) • ψ := by
  have hmem : ψ ∈ A.domain := by
    rw [domain_eq_integralDomain_spectralMeasure hA]
    exact range_subset_integralDomain _ (by fun_prop) (measurableSet_singleton c) (c := |c|)
      (fun x hx => by simp [Set.mem_singleton_iff.1 hx]) ⟨ψ, hψ⟩
  refine ⟨hmem, ?_⟩
  obtain ⟨-, heq⟩ := spectralMeasure_variance hA c hmem
  have hnull := assoc_compl_eq_zero (spectralMeasure hA) (measurableSet_singleton c) ⟨ψ, hψ⟩
  have h0 : ∫ x, (x - c) ^ 2 ∂((spectralMeasure hA).assoc ψ) = 0 := by
    refine integral_eq_zero_of_ae ?_
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx => ?_) hnull
    by_contra h
    exact hx (by simp only [Set.mem_compl_iff, not_not, Set.mem_singleton_iff] at h; simp [h])
  rw [h0, eq_comm, pow_eq_zero_iff two_ne_zero, norm_eq_zero, sub_eq_zero] at heq
  exact heq

/-- **Eigenvectors of `e^{-βĤ}` are eigenvectors of `Ĥ`.** Under `f_β(Ĥ) = G`, if `Gψ = gψ`
with `g > 0`, then there is a real `E` with `g = e^{-βE}`, `ψ ∈ Dom(Ĥ)` and `Ĥψ = Eψ`.

Blueprint: lmm:gibbs-eigenvector-hamiltonian -/
theorem gibbsOperator_eigenvector_hamiltonian {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ)
    {β : ℝ} (hβ : 0 < β) {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) {g : ℝ} (hg : 0 < g) {ψ : H} (hψ : G ψ = (g : ℂ) • ψ) :
    ∃ E : ℝ, g = Real.exp (-β * E) ∧ ∃ h : ψ ∈ Ĥ.domain, Ĥ ⟨ψ, h⟩ = (E : ℂ) • ψ := by
  refine ⟨-Real.log g / β, ?_, eigenvector_of_spectralMeasure_singleton_apply hĤ _
    (gibbsOperator_spectralMeasure_singleton_apply hĤ hβ hG hψ)⟩
  rw [show -β * (-Real.log g / β) = Real.log g by field_simp, Real.exp_log hg]

/-- An orthonormal eigenbasis of `Ĥ` in which `G = e^{-βĤ}` is diagonal with summable
eigenvalues `e^{-βE_j}` — the form (A) of the Gibbs hypothesis: `e_j ∈ Dom(Ĥ)`,
`Ĥ e_j = E_j e_j`, `G e_j = e^{-βE_j} e_j`, and `j ↦ e^{-βE_j}` is summable.

Blueprint: def:gibbs-eigenbasis -/
structure IsGibbsEigenbasis {ι : Type*} (Ĥ : H →ₗ.[ℂ] H) (β : ℝ) (G : H →L[ℂ] H)
    (e : HilbertBasis ι ℂ H) (E : ι → ℝ) : Prop where
  /-- Each `e_j` lies in `Dom(Ĥ)` and `Ĥ e_j = E_j e_j`. -/
  hamiltonian_apply : ∀ j, ∃ h : e j ∈ Ĥ.domain, Ĥ ⟨e j, h⟩ = (E j : ℂ) • e j
  /-- `G e_j = e^{-βE_j} e_j`. -/
  apply : ∀ j, G (e j) = (Real.exp (-β * E j) : ℂ) • e j
  /-- The Boltzmann factors `e^{-βE_j}` are summable. -/
  summable : Summable (fun j => Real.exp (-β * E j))

/-- **The eigenbasis of a Gibbs Hamiltonian.** Under (G), there are a Hilbert basis `{e_j}` of
`H` and real numbers `E_j` with `e_j ∈ Dom(Ĥ)`, `Ĥ e_j = E_j e_j` and `G e_j = e^{-βE_j} e_j`
for every `j`, and `j ↦ e^{-βE_j}` is summable.

Blueprint: prpstn:gibbs-eigenbasis -/
theorem exists_gibbs_eigenbasis {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) {β : ℝ} (hβ : 0 < β)
    {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) (hGtr : IsTraceClass G) :
    ∃ (ι : Type) (e : HilbertBasis ι ℂ H) (E : ι → ℝ), IsGibbsEigenbasis Ĥ β G e E := by
  obtain ⟨hpos, hinj⟩ := gibbsOperator_isPositive_injective hĤ hG
  have hfin : traceNonneg G < ∞ := (isTraceClass_iff_of_isPositive hpos).2.1 hGtr
  obtain ⟨ι, e, g, hg, hGe⟩ := exists_hilbertBasis_eigenvectors_of_isCompactOperator
    (isCompactOperator_of_traceNonneg_lt_top hpos hfin) hinj hpos
  choose E hE hH using fun j => gibbsOperator_eigenvector_hamiltonian hĤ hβ hG (hg j) (hGe j)
  refine ⟨ι, e, E, hH, fun j => by rw [hGe j, hE j], ?_⟩
  convert ((traceNonneg_eq_tsum_of_eigenbasis hpos e g hg hGe).2 hfin).1 using 1
  exact (funext hE).symm

/-- **The partition function.** Under (G) with `H ≠ {0}`, `Z = (tr⁺ G).toReal` satisfies
`0 < Z`, `tr⁺(G) = ofReal Z` and `tr(G) = Z`. The eigenbasis formula `Z = ∑_j g_j` is
`gibbs_partitionFunction_eq_tsum`.

Blueprint: lmm:gibbs-partition-function -/
theorem gibbs_partitionFunction [Nontrivial H] {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ)
    {β : ℝ} {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) (hGtr : IsTraceClass G) :
    0 < (traceNonneg G).toReal ∧
      traceNonneg G = ENNReal.ofReal (traceNonneg G).toReal ∧
      trace G = ((traceNonneg G).toReal : ℂ) := by
  have hpos := (gibbsOperator_isPositive_injective hĤ hG).1
  have hfin := (isTraceClass_iff_of_isPositive hpos).2.1 hGtr
  have hofReal : traceNonneg G = ENNReal.ofReal (traceNonneg G).toReal :=
    (ENNReal.ofReal_toReal hfin.ne).symm
  refine ⟨?_, hofReal, (trace_eq_traceNonneg hpos hfin).2.2⟩
  refine ENNReal.toReal_pos ?_ hfin.ne
  obtain ⟨ψ, hψ⟩ := exists_ne (0 : H)
  set e := traceBasis H
  have hspan : ∃ w, e w ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hψ (by simpa [h] using (e.hasSum_repr ψ).tsum_eq.symm)
  obtain ⟨w, hw⟩ := hspan
  rw [(traceNonneg_eq_tsum hpos e).1]
  have hre : 0 < (⟪e w, G (e w)⟫_ℂ).re := by
    simpa using (Complex.lt_def.1 ((gibbsOperator_inner_pos hĤ hG (e w)).2 hw)).1
  exact ((ENNReal.ofReal_pos.2 hre).trans_le
    (le_tsum (fun j => ENNReal.ofReal (⟪e j, G (e j)⟫_ℂ).re) w)).ne'

/-- **The partition function in an eigenbasis.** Under (G), `Z = (tr⁺ G).toReal = ∑_j g_j`
for every Hilbert basis with `G e_j = g_j e_j`, `g_j > 0`.

Blueprint: lmm:gibbs-partition-function -/
theorem gibbs_partitionFunction_eq_tsum {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ)
    {β : ℝ} {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) (hGtr : IsTraceClass G) {ι : Type*} (e : HilbertBasis ι ℂ H)
    (g : ι → ℝ) (hg : ∀ j, 0 < g j) (hGe : ∀ j, G (e j) = (g j : ℂ) • e j) :
    (traceNonneg G).toReal = ∑' j, g j := by
  have hpos := (gibbsOperator_isPositive_injective hĤ hG).1
  exact ((traceNonneg_eq_tsum_of_eigenbasis hpos e g hg hGe).2
    ((isTraceClass_iff_of_isPositive hpos).2.1 hGtr)).2

end DensityMatrix
end Hall
end QM

/-! ### The Gibbs density matrix -/

namespace DensityMatrix

open scoped ENNReal ComplexOrder
open Spectral.Unbounded

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The **Gibbs density matrix** `ρ_β = Z⁻¹ e^{-βĤ}` (Hall, (19.8) and (19.9)), under (G) and
`H ≠ {0}`, with `Z = (tr⁺ e^{-βĤ}).toReal > 0` (`gibbs_partitionFunction`).

**Extension:** Hall's (19.8) is stated for `β > 0`; this definition needs only hypothesis (G),
and agrees with Hall's for `β > 0`.

Blueprint: def:gibbs-density-matrix -/
noncomputable def gibbs [Nontrivial H] {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) {β : ℝ}
    {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) (hGtr : IsTraceClass G) : DensityMatrix H where
  toOperator := (((traceNonneg G).toReal⁻¹ : ℝ) : ℂ) • G
  isPositive :=
    (QM.Hall.DensityMatrix.gibbsOperator_isPositive_injective hĤ hG).1.smul_of_nonneg
      (Complex.zero_le_real.2 (inv_nonneg.2 ENNReal.toReal_nonneg))
  traceNonneg_eq_one := by
    obtain ⟨hZ, hZG, -⟩ := QM.Hall.DensityMatrix.gibbs_partitionFunction hĤ hG hGtr
    rw [traceNonneg_smul G (inv_nonneg.2 ENNReal.toReal_nonneg), hZG,
      ← ENNReal.ofReal_mul (inv_nonneg.2 ENNReal.toReal_nonneg), ENNReal.toReal_ofReal
        ENNReal.toReal_nonneg, inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

end DensityMatrix

namespace QM
namespace Hall
namespace DensityMatrix

open scoped InnerProductSpace InnerProduct ENNReal ComplexOrder Topology
open Filter MeasureTheory Spectral Spectral.Unbounded Spectral.Stone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### The C*-state of a family of expectation values -/

namespace ExpectationFamily

variable [TopologicalSpace.SeparableSpace H]

/-- **A state forces a nonzero space.** If `Φ` is a family of expectation values, then
`𝟙 ≠ 0` in `𝓑(H)`, so `𝓑(H)` and `H` are nontrivial.

Blueprint: lmm:expectation-family-nontrivial -/
theorem nontrivial (Φ : ExpectationFamily H) :
    (1 : H →L[ℂ] H) ≠ 0 ∧ Nontrivial (H →L[ℂ] H) ∧ Nontrivial H := by
  have h1 : (1 : H →L[ℂ] H) ≠ 0 := fun h => by
    have := Φ.map_one
    rw [h, map_zero] at this
    exact zero_ne_one this
  refine ⟨h1, ⟨⟨1, 0, h1⟩⟩, ?_⟩
  by_contra hH
  rw [not_nontrivial_iff_subsingleton] at hH
  exact h1 (ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _)

/-- The **C*-state of a family of expectation values** `Φ`: the state `ω_Φ` of the C*-algebra
`𝓑(H)` with `ω_Φ(A) = Φ(A)`. Hall's strong sequential continuity is forgotten.

Blueprint: def:expectation-family-gns-state -/
noncomputable def toState (Φ : ExpectationFamily H) : GNS.State (H →L[ℂ] H) where
  toContinuousLinearMap :=
    (PositiveLinearMap.mk₀ Φ.toLinearMap Φ.nonneg).toContinuousLinearMap
  isPositive a := Φ.nonneg _ (star_mul_self_nonneg a)
  isNormalized := by
    have := Φ.nontrivial.2.1
    rw [GNS.norm_eq_re_apply_one_of_positive (fun a => Φ.nonneg _ (star_mul_self_nonneg a))]
    change (Φ.toLinearMap 1).re = 1
    rw [Φ.map_one, Complex.one_re]

/-- The C*-state of `Φ` takes the value `Φ(A)` at `A`.

Blueprint: def:expectation-family-gns-state -/
@[simp]
theorem toState_apply (Φ : ExpectationFamily H) (A : H →L[ℂ] H) : Φ.toState A = Φ A :=
  rfl

end ExpectationFamily

/-- **Values of the Gibbs state.** Under (G), `H ≠ {0}` and `H` separable, the C*-state
`ω_β` of the state of the Gibbs density matrix is `ω_β(A) = tr(e^{-βĤ} A) / Z`.

Blueprint: lmm:gibbs-state-apply -/
theorem gibbs_state_toState_apply [TopologicalSpace.SeparableSpace H] [Nontrivial H]
    {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) {β : ℝ} {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) (hGtr : IsTraceClass G) (A : H →L[ℂ] H) :
    (Hilbert6.DensityMatrix.gibbs hĤ hG hGtr).state.toState A =
      trace (G ∘L A) / ((traceNonneg G).toReal : ℂ) := by
  rw [ExpectationFamily.toState_apply, Hilbert6.DensityMatrix.state_apply]
  change trace (((((traceNonneg G).toReal⁻¹ : ℝ) : ℂ) • G) ∘L A) = _
  rw [ContinuousLinearMap.smul_comp, trace_smul, div_eq_inv_mul, Complex.ofReal_inv]

/-! ### The Heisenberg flow -/

/-- The **Heisenberg flow** of `Ĥ`: the family of *-automorphisms `α_t(A) = U(t) A U(t)⁻¹` of
`𝓑(H)`, conjugation by the exp-unitary group `U(t) = e^{itĤ}` (`ℏ = 1`). No continuity in `t`
is part of the definition.

Blueprint: def:heisenberg-flow -/
noncomputable def heisenbergFlow {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) (t : ℝ) :
    (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H) :=
  (expUnitary hĤ t).conjStarAlgEquiv

/-- **The Heisenberg flow on operators.** `α_t(A) = U(t) A U(-t)`.

Blueprint: lmm:heisenberg-flow-apply -/
theorem heisenbergFlow_apply {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) (t : ℝ) (A : H →L[ℂ] H) :
    heisenbergFlow hĤ t A =
      ((expUnitary hĤ t : H ≃L[ℂ] H) : H →L[ℂ] H) ∘L A ∘L
        ((expUnitary hĤ (-t) : H ≃L[ℂ] H) : H →L[ℂ] H) := by
  have hU := isOneParameterUnitaryGroup_expUnitary hĤ
  refine ContinuousLinearMap.ext fun ψ => ?_
  change expUnitary hĤ t (A ((expUnitary hĤ t).symm ψ)) =
    expUnitary hĤ t (A (expUnitary hĤ (-t) ψ))
  congr 2
  rw [LinearIsometryEquiv.symm_apply_eq, ← hU.map_add, add_neg_cancel, hU.map_zero]

/-- **The Heisenberg flow is a one-parameter automorphism group.**

Blueprint: lmm:heisenberg-flow-one-parameter -/
theorem isOneParameterAut_heisenbergFlow {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) :
    AQFT.IsOneParameterAut (heisenbergFlow hĤ) := by
  have hU := isOneParameterUnitaryGroup_expUnitary hĤ
  refine ⟨fun A => ContinuousLinearMap.ext fun ψ => ?_, fun s t A =>
    ContinuousLinearMap.ext fun ψ => ?_⟩
  · rw [heisenbergFlow_apply]
    change expUnitary hĤ 0 (A (expUnitary hĤ (-0) ψ)) = A ψ
    rw [neg_zero, hU.map_zero, hU.map_zero]
  · rw [heisenbergFlow_apply, heisenbergFlow_apply, heisenbergFlow_apply]
    change expUnitary hĤ (s + t) (A (expUnitary hĤ (-(s + t)) ψ)) =
      expUnitary hĤ s (expUnitary hĤ t (A (expUnitary hĤ (-t) (expUnitary hĤ (-s) ψ))))
    rw [neg_add, add_comm (-s), hU.map_add, hU.map_add]

/-- **Hall's dynamics is the Heisenberg flow.** For a Hall density-matrix system with
Hamiltonian `Ĥ`, `Φ_t(A) = Φ(α_t(A))`.

Blueprint: lmm:heisenberg-flow-evolution -/
theorem HallDensityMatrix.evolution_apply_eq_heisenbergFlow [TopologicalSpace.SeparableSpace H]
    (S : HallDensityMatrix H) (t : ℝ) (Φ : ExpectationFamily H) (A : H →L[ℂ] H) :
    S.evolution t Φ A = Φ (heisenbergFlow S.hamiltonian_isSelfAdjoint t A) := by
  rw [S.evolution_apply, heisenbergFlow_apply]

/-- **The unitary group on eigenvectors.** If `e ∈ Dom(Ĥ)` and `Ĥe = Ee`, then
`U(t) e = e^{itE} e` for every `t`.

Blueprint: lmm:exp-unitary-eigenvector -/
theorem expUnitary_apply_of_eigenvector {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) {e : H}
    (he : e ∈ Ĥ.domain) {E : ℝ} (hE : Ĥ ⟨e, he⟩ = (E : ℂ) • e) (t : ℝ) :
    expUnitary hĤ t e = Complex.exp (Complex.I * t * E) • e := by
  rw [expUnitary_apply, spectralMeasure_integral_apply_of_eigenvector hĤ he hE
    (expFun_mem_bddMeasurable t), expFun]
  push_cast
  ring_nf

/-- **Matrix elements of the flow.** If `Ĥe = Ee` and `Ĥe' = E'e'`, then
`⟪e', α_t(b) e⟫ = e^{it(E' - E)} ⟪e', b e⟫`.

Blueprint: lmm:heisenberg-flow-matrix-element -/
theorem inner_heisenbergFlow_apply_of_eigenvector {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ)
    {e e' : H} (he : e ∈ Ĥ.domain) (he' : e' ∈ Ĥ.domain) {E E' : ℝ}
    (hE : Ĥ ⟨e, he⟩ = (E : ℂ) • e) (hE' : Ĥ ⟨e', he'⟩ = (E' : ℂ) • e') (b : H →L[ℂ] H)
    (t : ℝ) :
    ⟪e', heisenbergFlow hĤ t b e⟫_ℂ =
      Complex.exp (Complex.I * t * ((E' : ℂ) - E)) * ⟪e', b e⟫_ℂ := by
  have h1 : ((expUnitary hĤ (-t) : H ≃L[ℂ] H) : H →L[ℂ] H) e =
      Complex.exp (Complex.I * (-t : ℝ) * E) • e :=
    expUnitary_apply_of_eigenvector hĤ he hE (-t)
  have h2 : ((expUnitary hĤ (-t) : H ≃L[ℂ] H) : H →L[ℂ] H) e' =
      Complex.exp (Complex.I * (-t : ℝ) * E') • e' :=
    expUnitary_apply_of_eigenvector hĤ he' hE' (-t)
  rw [heisenbergFlow_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left, adjoint_expUnitary, h1, h2, map_smul,
    inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.exp_conj, ← Complex.exp_add]
  congr 2
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-! ### The KMS condition

The lemmas below fix an eigenbasis `{e_j}` with `G e_j = g_j e_j`, `g_j = e^{-βE_j}`, as in
`exists_gibbs_eigenbasis`. -/

/-- **The Gibbs trace in the eigenbasis.** If `G` is trace class and `G e_j = e^{-βE_j} e_j`
in a Hilbert basis `{e_j}`, then for every `X`, `j ↦ g_j ⟪e_j, X e_j⟫` is summable and
`tr(G X) = ∑_j g_j ⟪e_j, X e_j⟫`.

Blueprint: lmm:gibbs-trace-diagonal -/
theorem gibbs_trace_comp_eq_tsum {β : ℝ} {G : H →L[ℂ] H} (hGtr : IsTraceClass G) {ι : Type*}
    (e : HilbertBasis ι ℂ H) (E : ι → ℝ)
    (hGe : ∀ j, G (e j) = (Real.exp (-β * E j) : ℂ) • e j) (X : H →L[ℂ] H) :
    Summable (fun j => (Real.exp (-β * E j) : ℂ) * ⟪e j, X (e j)⟫_ℂ) ∧
      trace (G ∘L X) = ∑' j, (Real.exp (-β * E j) : ℂ) * ⟪e j, X (e j)⟫_ℂ := by
  classical
  have hadj : ∀ j, ContinuousLinearMap.adjoint G (e j) = (Real.exp (-β * E j) : ℂ) • e j := by
    intro j
    apply e.repr.injective
    ext k
    rw [e.repr_apply_apply, e.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right, hGe,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, orthonormal_iff_ite.mp e.orthonormal]
    by_cases h : k = j
    · subst h; simp
    · simp [h]
  have hterm : ∀ j, ⟪e j, (G ∘L X) (e j)⟫_ℂ = (Real.exp (-β * E j) : ℂ) * ⟪e j, X (e j)⟫_ℂ := by
    intro j
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, hadj,
      inner_smul_left, Complex.conj_ofReal]
  obtain ⟨h1, h2⟩ := (hGtr.comp_right X).trace_eq_tsum e
  simp only [hterm] at h1 h2
  exact ⟨Summable.of_norm h1, h2⟩

/-- **The weighted majorant.** If `j ↦ g_j = e^{-βE_j}` is summable, then
`(j, k) ↦ g_j |a_{jk}| |b_{kj}|` is summable over `ι × ι`.

Blueprint: lmm:gibbs-weighted-majorant -/
theorem gibbs_summable_weighted_majorant {β : ℝ} {ι : Type*} (e : HilbertBasis ι ℂ H)
    (E : ι → ℝ) (hsum : Summable fun j => Real.exp (-β * E j)) (a b : H →L[ℂ] H) :
    Summable (fun p : ι × ι =>
      Real.exp (-β * E p.1) * ‖⟪e p.1, a (e p.2)⟫_ℂ‖ * ‖⟪e p.2, b (e p.1)⟫_ℂ‖) := by
  have hrow : ∀ j, Summable (fun k => ‖⟪e j, a (e k)⟫_ℂ‖ * ‖⟪e k, b (e j)⟫_ℂ‖) ∧
      ∑' k, ‖⟪e j, a (e k)⟫_ℂ‖ * ‖⟪e k, b (e j)⟫_ℂ‖ ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
    intro j
    obtain ⟨⟨ha, ha'⟩, -⟩ := summable_norm_inner_apply_sq e a j
    obtain ⟨-, ⟨hb, hb'⟩⟩ := summable_norm_inner_apply_sq e b j
    have hle : ∀ k, ‖⟪e j, a (e k)⟫_ℂ‖ * ‖⟪e k, b (e j)⟫_ℂ‖ ≤
        (‖⟪e j, a (e k)⟫_ℂ‖ ^ 2 + ‖⟪e k, b (e j)⟫_ℂ‖ ^ 2) / 2 := fun k => by
      nlinarith [sq_nonneg (‖⟪e j, a (e k)⟫_ℂ‖ - ‖⟪e k, b (e j)⟫_ℂ‖)]
    have hs := (ha.add hb).div_const 2
    have hsm := Summable.of_nonneg_of_le (fun k => by positivity) hle hs
    refine ⟨hsm, (hsm.tsum_le_tsum hle hs).trans ?_⟩
    rw [tsum_div_const, ha.tsum_add hb]
    linarith
  refine (summable_prod_of_nonneg fun p => by positivity).2 ⟨fun j => ?_, ?_⟩
  · simpa only [mul_assoc] using (hrow j).1.mul_left (Real.exp (-β * E j))
  · refine Summable.of_nonneg_of_le (fun j => tsum_nonneg fun k => by positivity) (fun j => ?_)
      (hsum.mul_right ((‖a‖ ^ 2 + ‖b‖ ^ 2) / 2))
    simp only [mul_assoc]
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hrow j).2 (Real.exp_pos _).le

/-- **The double series of the Gibbs state.** For all `a, c`, `(j, k) ↦ g_j a_{jk} c_{kj}` is
summable over `ι × ι` and `ω_β(a c) = Z⁻¹ ∑_{(j,k)} g_j a_{jk} c_{kj}`.

Blueprint: lmm:gibbs-double-series -/
theorem gibbs_toState_mul_eq_tsum [TopologicalSpace.SeparableSpace H] [Nontrivial H]
    {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) {β : ℝ} {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) (hGtr : IsTraceClass G) {ι : Type*} (e : HilbertBasis ι ℂ H)
    (E : ι → ℝ) (hGe : ∀ j, G (e j) = (Real.exp (-β * E j) : ℂ) • e j) (a c : H →L[ℂ] H) :
    Summable (fun p : ι × ι =>
        (Real.exp (-β * E p.1) : ℂ) * ⟪e p.1, a (e p.2)⟫_ℂ * ⟪e p.2, c (e p.1)⟫_ℂ) ∧
      (Hilbert6.DensityMatrix.gibbs hĤ hG hGtr).state.toState (a * c) =
        ((traceNonneg G).toReal : ℂ)⁻¹ * ∑' p : ι × ι,
          (Real.exp (-β * E p.1) : ℂ) * ⟪e p.1, a (e p.2)⟫_ℂ * ⟪e p.2, c (e p.1)⟫_ℂ := by
  have hpos := (gibbsOperator_isPositive_injective hĤ hG).1
  have hsum : Summable fun j => Real.exp (-β * E j) :=
    ((traceNonneg_eq_tsum_of_eigenbasis hpos e _ (fun j => Real.exp_pos _) hGe).2
      ((isTraceClass_iff_of_isPositive hpos).2.1 hGtr)).1
  have hs : Summable (fun p : ι × ι =>
      (Real.exp (-β * E p.1) : ℂ) * ⟪e p.1, a (e p.2)⟫_ℂ * ⟪e p.2, c (e p.1)⟫_ℂ) := by
    refine Summable.of_norm ((gibbs_summable_weighted_majorant e E hsum a c).congr fun p => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ⟨hs, ?_⟩
  rw [gibbs_state_toState_apply, (gibbs_trace_comp_eq_tsum hGtr e E hGe (a * c)).2, div_eq_inv_mul,
    hs.tsum_prod' fun j => ?_]
  · congr 1
    refine tsum_congr fun j => ?_
    rw [← (hasSum_inner_mul_apply e a c j).tsum_eq, ← tsum_mul_left]
    simp only [mul_assoc]
  · simpa only [mul_assoc] using
      (hasSum_inner_mul_apply e a c j).summable.mul_left (Real.exp (-β * E j) : ℂ)

/-- **The reversed product.** For all `a, c`, `(j, k) ↦ g_k a_{jk} c_{kj}` is summable over
`ι × ι` and `ω_β(c a) = Z⁻¹ ∑_{(j,k)} g_k a_{jk} c_{kj}`.

Blueprint: crllr:gibbs-double-series-swap -/
theorem gibbs_toState_mul_swap_eq_tsum [TopologicalSpace.SeparableSpace H] [Nontrivial H]
    {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) {β : ℝ} {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) (hGtr : IsTraceClass G) {ι : Type*} (e : HilbertBasis ι ℂ H)
    (E : ι → ℝ) (hGe : ∀ j, G (e j) = (Real.exp (-β * E j) : ℂ) • e j) (a c : H →L[ℂ] H) :
    Summable (fun p : ι × ι =>
        (Real.exp (-β * E p.2) : ℂ) * ⟪e p.1, a (e p.2)⟫_ℂ * ⟪e p.2, c (e p.1)⟫_ℂ) ∧
      (Hilbert6.DensityMatrix.gibbs hĤ hG hGtr).state.toState (c * a) =
        ((traceNonneg G).toReal : ℂ)⁻¹ * ∑' p : ι × ι,
          (Real.exp (-β * E p.2) : ℂ) * ⟪e p.1, a (e p.2)⟫_ℂ * ⟪e p.2, c (e p.1)⟫_ℂ := by
  obtain ⟨hs, hv⟩ := gibbs_toState_mul_eq_tsum hĤ hG hGtr e E hGe c a
  have hfun : (fun p : ι × ι =>
      (Real.exp (-β * E p.2) : ℂ) * ⟪e p.1, a (e p.2)⟫_ℂ * ⟪e p.2, c (e p.1)⟫_ℂ) =
      (fun p : ι × ι =>
        (Real.exp (-β * E p.1) : ℂ) * ⟪e p.1, c (e p.2)⟫_ℂ * ⟪e p.2, a (e p.1)⟫_ℂ) ∘
        Equiv.prodComm ι ι := by
    funext p
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    ring
  rw [hfun, (Equiv.prodComm ι ι).summable_iff]
  refine ⟨hs, ?_⟩
  rw [hv]
  exact congrArg _ ((Equiv.prodComm ι ι).tsum_eq _).symm

/-- **The exponential bound on the strip.** For real `E, E'` and `0 ≤ Im z ≤ β`,
`|e^{-βE} e^{iz(E' - E)}| ≤ e^{-βE} + e^{-βE'}`.

Blueprint: lmm:kms-strip-exponential-bound -/
theorem norm_exp_mul_exp_le_of_mem_kmsStrip {β : ℝ} (E E' : ℝ) {z : ℂ}
    (hz : z ∈ AQFT.kmsStrip β) :
    ‖(Real.exp (-β * E) : ℂ) * Complex.exp (Complex.I * z * ((E' : ℂ) - E))‖ ≤
      Real.exp (-β * E) + Real.exp (-β * E') := by
  obtain ⟨h0, hβ⟩ := hz
  have hre : (Complex.I * z * ((E' : ℂ) - E)).re = -z.im * (E' - E) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp, hre,
    ← Real.exp_add]
  have h1 := Real.exp_pos (-β * E)
  have h2 := Real.exp_pos (-β * E')
  rcases le_total E E' with h | h
  · have : -β * E + -z.im * (E' - E) ≤ -β * E := by nlinarith [mul_nonneg h0 (sub_nonneg.2 h)]
    linarith [Real.exp_le_exp.2 this]
  · have : -β * E + -z.im * (E' - E) ≤ -β * E' := by
      nlinarith [mul_nonneg (sub_nonneg.2 hβ) (sub_nonneg.2 h)]
    linarith [Real.exp_le_exp.2 this]

/-- **The strip majorant.** With `u_{jk} = Z⁻¹ (g_j + g_k) |a_{jk}| |b_{kj}|`, the family
`(j, k) ↦ u_{jk}` is summable, and `|Z⁻¹ g_j a_{jk} b_{kj} e^{iz(E_k - E_j)}| ≤ u_{jk}` for all
`j, k` and all `z` with `0 ≤ Im z ≤ β`.

Blueprint: lmm:gibbs-kms-majorant -/
theorem gibbs_kms_majorant {β : ℝ} {G : H →L[ℂ] H} {ι : Type*} (e : HilbertBasis ι ℂ H)
    (E : ι → ℝ) (hsum : Summable fun j => Real.exp (-β * E j)) (a b : H →L[ℂ] H) :
    Summable (fun p : ι × ι => (traceNonneg G).toReal⁻¹ *
        (Real.exp (-β * E p.1) + Real.exp (-β * E p.2)) *
          ‖⟪e p.1, a (e p.2)⟫_ℂ‖ * ‖⟪e p.2, b (e p.1)⟫_ℂ‖) ∧
      ∀ (p : ι × ι), ∀ z ∈ AQFT.kmsStrip β,
        ‖((traceNonneg G).toReal : ℂ)⁻¹ * (Real.exp (-β * E p.1) : ℂ) * ⟪e p.1, a (e p.2)⟫_ℂ *
            ⟪e p.2, b (e p.1)⟫_ℂ * Complex.exp (Complex.I * z * ((E p.2 : ℂ) - E p.1))‖ ≤
          (traceNonneg G).toReal⁻¹ * (Real.exp (-β * E p.1) + Real.exp (-β * E p.2)) *
            ‖⟪e p.1, a (e p.2)⟫_ℂ‖ * ‖⟪e p.2, b (e p.1)⟫_ℂ‖ := by
  refine ⟨?_, fun p z hz => ?_⟩
  · have h1 := gibbs_summable_weighted_majorant e E hsum a b
    have h2 := ((Equiv.prodComm ι ι).summable_iff).2
      (gibbs_summable_weighted_majorant e E hsum b a)
    refine ((h1.add h2).mul_left (traceNonneg G).toReal⁻¹).congr fun p => ?_
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    ring
  · have hZ : (0 : ℝ) ≤ (traceNonneg G).toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
    have hb := norm_exp_mul_exp_le_of_mem_kmsStrip (E p.1) (E p.2) hz
    calc _ = (traceNonneg G).toReal⁻¹ * ‖⟪e p.1, a (e p.2)⟫_ℂ‖ * ‖⟪e p.2, b (e p.1)⟫_ℂ‖ *
          ‖(Real.exp (-β * E p.1) : ℂ) *
            Complex.exp (Complex.I * z * ((E p.2 : ℂ) - E p.1))‖ := by
          rw [show ((traceNonneg G).toReal : ℂ)⁻¹ * (Real.exp (-β * E p.1) : ℂ) *
              ⟪e p.1, a (e p.2)⟫_ℂ * ⟪e p.2, b (e p.1)⟫_ℂ *
                Complex.exp (Complex.I * z * ((E p.2 : ℂ) - E p.1)) =
              (((traceNonneg G).toReal⁻¹ : ℝ) : ℂ) * ⟪e p.1, a (e p.2)⟫_ℂ *
                ⟪e p.2, b (e p.1)⟫_ℂ * ((Real.exp (-β * E p.1) : ℂ) *
                  Complex.exp (Complex.I * z * ((E p.2 : ℂ) - E p.1))) by push_cast; ring]
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hZ]
      _ ≤ _ := by
          rw [show (traceNonneg G).toReal⁻¹ * (Real.exp (-β * E p.1) + Real.exp (-β * E p.2)) *
              ‖⟪e p.1, a (e p.2)⟫_ℂ‖ * ‖⟪e p.2, b (e p.1)⟫_ℂ‖ =
              (traceNonneg G).toReal⁻¹ * ‖⟪e p.1, a (e p.2)⟫_ℂ‖ * ‖⟪e p.2, b (e p.1)⟫_ℂ‖ *
                (Real.exp (-β * E p.1) + Real.exp (-β * E p.2)) by ring]
          exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- **The Gibbs KMS function is continuous on the strip.** `F_ab` is continuous on
`0 ≤ Im z ≤ β`.

Blueprint: lmm:gibbs-kms-continuous -/
theorem gibbs_kms_continuousOn {β : ℝ} {G : H →L[ℂ] H} {ι : Type*} (e : HilbertBasis ι ℂ H)
    (E : ι → ℝ) (hsum : Summable fun j => Real.exp (-β * E j)) (a b : H →L[ℂ] H) :
    ContinuousOn (fun z : ℂ => ∑' p : ι × ι,
        ((traceNonneg G).toReal : ℂ)⁻¹ * (Real.exp (-β * E p.1) : ℂ) * ⟪e p.1, a (e p.2)⟫_ℂ *
          ⟪e p.2, b (e p.1)⟫_ℂ * Complex.exp (Complex.I * z * ((E p.2 : ℂ) - E p.1)))
      (AQFT.kmsStrip β) := by
  obtain ⟨hu, hle⟩ := gibbs_kms_majorant (G := G) e E hsum a b
  exact continuousOn_tsum (fun p => (Continuous.continuousOn (by fun_prop))) hu
    fun p z hz => hle p z hz

/-- **The Gibbs KMS function is holomorphic in the strip.** `F_ab` is holomorphic on
`0 < Im z < β`.

Blueprint: lmm:gibbs-kms-holomorphic -/
theorem gibbs_kms_differentiableOn {β : ℝ} {G : H →L[ℂ] H} {ι : Type*}
    (e : HilbertBasis ι ℂ H) (E : ι → ℝ)
    (hsum : Summable fun j => Real.exp (-β * E j)) (a b : H →L[ℂ] H) :
    DifferentiableOn ℂ (fun z : ℂ => ∑' p : ι × ι,
        ((traceNonneg G).toReal : ℂ)⁻¹ * (Real.exp (-β * E p.1) : ℂ) * ⟪e p.1, a (e p.2)⟫_ℂ *
          ⟪e p.2, b (e p.1)⟫_ℂ * Complex.exp (Complex.I * z * ((E p.2 : ℂ) - E p.1)))
      (AQFT.kmsStripInterior β) := by
  obtain ⟨hu, hle⟩ := gibbs_kms_majorant (G := G) e E hsum a b
  have hU : IsOpen (AQFT.kmsStripInterior β) :=
    (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  exact Complex.differentiableOn_tsum_of_summable_norm hu
    (fun p => (Differentiable.differentiableOn (by fun_prop))) hU
    fun p z hz => hle p z ⟨hz.1.le, hz.2.le⟩

/-- **The Gibbs KMS function is bounded on the strip.** There is `C` with `|F_ab(z)| ≤ C`
whenever `0 ≤ Im z ≤ β`.

Blueprint: lmm:gibbs-kms-bounded -/
theorem gibbs_kms_bounded {β : ℝ} {G : H →L[ℂ] H} {ι : Type*} (e : HilbertBasis ι ℂ H)
    (E : ι → ℝ) (hsum : Summable fun j => Real.exp (-β * E j)) (a b : H →L[ℂ] H) :
    ∃ C : ℝ, ∀ z ∈ AQFT.kmsStrip β, ‖∑' p : ι × ι,
        ((traceNonneg G).toReal : ℂ)⁻¹ * (Real.exp (-β * E p.1) : ℂ) * ⟪e p.1, a (e p.2)⟫_ℂ *
          ⟪e p.2, b (e p.1)⟫_ℂ * Complex.exp (Complex.I * z * ((E p.2 : ℂ) - E p.1))‖ ≤ C := by
  obtain ⟨hu, hle⟩ := gibbs_kms_majorant (G := G) e E hsum a b
  refine ⟨∑' p : ι × ι, (traceNonneg G).toReal⁻¹ *
      (Real.exp (-β * E p.1) + Real.exp (-β * E p.2)) *
        ‖⟪e p.1, a (e p.2)⟫_ℂ‖ * ‖⟪e p.2, b (e p.1)⟫_ℂ‖, fun z hz => ?_⟩
  have hs := hu.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => hle p z hz
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun p => hle p z hz) hu)

/-- **The lower boundary value.** `F_ab(t) = ω_β(a α_t(b))` for every real `t`.

Blueprint: lmm:gibbs-kms-lower-boundary -/
theorem gibbs_kms_lower_boundary [TopologicalSpace.SeparableSpace H] [Nontrivial H]
    {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) {β : ℝ} {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) (hGtr : IsTraceClass G) {ι : Type*} (e : HilbertBasis ι ℂ H)
    (E : ι → ℝ) (he : IsGibbsEigenbasis Ĥ β G e E) (a b : H →L[ℂ] H) (t : ℝ) :
    ∑' p : ι × ι,
        ((traceNonneg G).toReal : ℂ)⁻¹ * (Real.exp (-β * E p.1) : ℂ) * ⟪e p.1, a (e p.2)⟫_ℂ *
          ⟪e p.2, b (e p.1)⟫_ℂ * Complex.exp (Complex.I * (t : ℂ) * ((E p.2 : ℂ) - E p.1)) =
      (Hilbert6.DensityMatrix.gibbs hĤ hG hGtr).state.toState (a * heisenbergFlow hĤ t b) := by
  choose hdom hE using he.hamiltonian_apply
  rw [(gibbs_toState_mul_eq_tsum hĤ hG hGtr e E he.apply a (heisenbergFlow hĤ t b)).2,
    ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [inner_heisenbergFlow_apply_of_eigenvector hĤ (hdom p.1) (hdom p.2) (hE p.1) (hE p.2)]
  ring

/-- **The Boltzmann factor at the upper edge.** For all real `E, E', t, β`,
`e^{-βE} e^{i(t + iβ)(E' - E)} = e^{-βE'} e^{it(E' - E)}`.

Blueprint: lmm:gibbs-upper-edge-weight -/
theorem gibbs_upper_edge_weight (E E' t β : ℝ) :
    (Real.exp (-β * E) : ℂ) *
        Complex.exp (Complex.I * ((t : ℂ) + (β : ℂ) * Complex.I) * ((E' : ℂ) - E)) =
      (Real.exp (-β * E') : ℂ) * Complex.exp (Complex.I * (t : ℂ) * ((E' : ℂ) - E)) := by
  rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination ((β : ℂ) * ((E' : ℂ) - E)) * Complex.I_sq

/-- **The upper boundary value.** `F_ab(t + iβ) = ω_β(α_t(b) a)` for every real `t`.

Blueprint: lmm:gibbs-kms-upper-boundary -/
theorem gibbs_kms_upper_boundary [TopologicalSpace.SeparableSpace H] [Nontrivial H]
    {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) {β : ℝ} {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) (hGtr : IsTraceClass G) {ι : Type*} (e : HilbertBasis ι ℂ H)
    (E : ι → ℝ) (he : IsGibbsEigenbasis Ĥ β G e E) (a b : H →L[ℂ] H) (t : ℝ) :
    ∑' p : ι × ι,
        ((traceNonneg G).toReal : ℂ)⁻¹ * (Real.exp (-β * E p.1) : ℂ) * ⟪e p.1, a (e p.2)⟫_ℂ *
          ⟪e p.2, b (e p.1)⟫_ℂ *
            Complex.exp (Complex.I * ((t : ℂ) + (β : ℂ) * Complex.I) * ((E p.2 : ℂ) - E p.1)) =
      (Hilbert6.DensityMatrix.gibbs hĤ hG hGtr).state.toState (heisenbergFlow hĤ t b * a) := by
  choose hdom hE using he.hamiltonian_apply
  rw [(gibbs_toState_mul_swap_eq_tsum hĤ hG hGtr e E he.apply a (heisenbergFlow hĤ t b)).2,
    ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [inner_heisenbergFlow_apply_of_eigenvector hĤ (hdom p.1) (hdom p.2) (hE p.1) (hE p.2)]
  linear_combination (((traceNonneg G).toReal : ℂ)⁻¹ * ⟪e p.1, a (e p.2)⟫_ℂ *
    ⟪e p.2, b (e p.1)⟫_ℂ) * gibbs_upper_edge_weight (E p.1) (E p.2) t β

/-- **Gibbs states are KMS states.** Let `H ≠ {0}` be separable, `Ĥ` self-adjoint, `β > 0`,
and assume (G). Then the Heisenberg flow `α` of `Ĥ` is a one-parameter group of
*-automorphisms, and the Gibbs state `ω_β(A) = tr(e^{-βĤ} A) / tr(e^{-βĤ})`, the C*-state of
the state of the Gibbs density matrix, is an `(α, β)`-KMS state.

Blueprint: thrm:gibbs-kms -/
theorem gibbs_isKMSState [TopologicalSpace.SeparableSpace H] [Nontrivial H]
    {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) {β : ℝ} (hβ : 0 < β) {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) (hGtr : IsTraceClass G) :
    AQFT.IsOneParameterAut (heisenbergFlow hĤ) ∧
      AQFT.IsKMSState (heisenbergFlow hĤ) β
        (Hilbert6.DensityMatrix.gibbs hĤ hG hGtr).state.toState := by
  refine ⟨isOneParameterAut_heisenbergFlow hĤ, fun a b => ?_⟩
  obtain ⟨ι, e, E, he⟩ := exists_gibbs_eigenbasis hĤ hβ hG hGtr
  exact ⟨_, gibbs_kms_continuousOn e E he.summable a b,
    gibbs_kms_differentiableOn e E he.summable a b, gibbs_kms_bounded e E he.summable a b,
    gibbs_kms_lower_boundary hĤ hG hGtr e E he a b,
    gibbs_kms_upper_boundary hĤ hG hGtr e E he a b⟩

end DensityMatrix
end Hall
end QM
end Hilbert6
