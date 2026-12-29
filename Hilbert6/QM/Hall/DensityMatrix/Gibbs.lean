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

/-- **Rank-one operators are compact.** Every rank-one operator `|φ⟩⟨ψ|` is compact.

Blueprint: lmm:finite-rank-compact -/
theorem isCompactOperator_rankOne (φ ψ : H) :
    IsCompactOperator (InnerProductSpace.rankOne ℂ φ ψ) := by
  sorry

/-- **Finite sums of rank-one operators are compact.** Every finite sum
`∑_{j ∈ F} |φ_j⟩⟨ψ_j|` is compact.

Blueprint: lmm:finite-rank-compact -/
theorem isCompactOperator_sum_rankOne {ι : Type*} (F : Finset ι) (φ ψ : ι → H) :
    IsCompactOperator (∑ j ∈ F, InnerProductSpace.rankOne ℂ (φ j) (ψ j)) := by
  sorry

/-- **The operator norm is at most the Hilbert–Schmidt sum.** If `j ↦ ‖T e_j‖²` is summable
for a Hilbert basis `{e_j}`, then `‖T‖² ≤ ∑_j ‖T e_j‖²`.

Blueprint: lmm:opnorm-le-hs-sum -/
theorem norm_sq_le_tsum_norm_apply_sq {ι : Type*} (T : H →L[ℂ] H) (e : HilbertBasis ι ℂ H)
    (hT : Summable fun j => ‖T (e j)‖ ^ 2) :
    ‖T‖ ^ 2 ≤ ∑' j, ‖T (e j)‖ ^ 2 := by
  sorry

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
  sorry

/-- **The truncations converge in norm.** If `∑_j ‖S e_j‖² < ∞`, then
`S_F = ∑_{j ∈ F} |S e_j⟩⟨e_j| → S` in operator norm along the finite sets `F`.

Blueprint: lmm:hs-truncation-tendsto -/
theorem tendsto_sum_rankOne_apply {ι : Type*} (S : H →L[ℂ] H) (e : HilbertBasis ι ℂ H)
    (hS : Summable fun j => ‖S (e j)‖ ^ 2) :
    Tendsto (fun F : Finset ι => ∑ j ∈ F, InnerProductSpace.rankOne ℂ (S (e j)) (e j)) atTop
      (𝓝 S) := by
  sorry

/-- **A finite Hilbert–Schmidt sum implies compactness.** If `∑_j ‖S e_j‖² < ∞` for a Hilbert
basis `{e_j}`, then `S` is compact.

Blueprint: lmm:hs-compact -/
theorem isCompactOperator_of_summable_norm_apply_sq {ι : Type*} (S : H →L[ℂ] H)
    (e : HilbertBasis ι ℂ H) (hS : Summable fun j => ‖S (e j)‖ ^ 2) :
    IsCompactOperator S := by
  sorry

/-- **A non-negative operator of finite trace is compact.**

Blueprint: lmm:finite-trace-compact -/
theorem isCompactOperator_of_traceNonneg_lt_top {T : H →L[ℂ] H} (hT : T.IsPositive)
    (hfin : traceNonneg T < ∞) :
    IsCompactOperator T := by
  sorry

/-- **The eigenspaces of a compact injective operator are finite-dimensional.** For every
`λ ∈ ℂ`, `ker(T - λ)` is finite-dimensional.

Blueprint: lmm:compact-eigenspaces-finite -/
theorem finiteDimensional_eigenspace_of_injective {T : H →L[ℂ] H} (hT : IsCompactOperator T)
    (hinj : Function.Injective T) (μ : ℂ) :
    FiniteDimensional ℂ (Module.End.eigenspace (T : H →ₗ[ℂ] H) μ) := by
  sorry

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
  sorry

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
  sorry

/-- **A Hilbert basis of eigenvectors.** A compact, injective, non-negative `T` has a Hilbert
basis `{e_j}` of eigenvectors, `T e_j = g_j e_j` with `g_j > 0`.

Blueprint: lmm:compact-positive-eigenbasis -/
theorem exists_hilbertBasis_eigenvectors_of_isCompactOperator {T : H →L[ℂ] H}
    (hT : IsCompactOperator T) (hinj : Function.Injective T) (hpos : T.IsPositive) :
    ∃ (ι : Type) (e : HilbertBasis ι ℂ H) (g : ι → ℝ),
      (∀ j, 0 < g j) ∧ ∀ j, T (e j) = (g j : ℂ) • e j := by
  sorry

/-- **The trace in an eigenbasis.** If `T ≥ 0` and `T e_j = g_j e_j`, `g_j > 0`, in a Hilbert
basis `{e_j}`, then `tr⁺(T) = ∑_j ofReal g_j`; if moreover `tr⁺(T) < ∞`, then `j ↦ g_j` is
summable and `(tr⁺ T).toReal = ∑_j g_j`.

Blueprint: lmm:gibbs-trace-eigenbasis -/
theorem traceNonneg_eq_tsum_of_eigenbasis {ι : Type*} {T : H →L[ℂ] H} (hT : T.IsPositive)
    (e : HilbertBasis ι ℂ H) (g : ι → ℝ) (hg : ∀ j, 0 < g j)
    (hTe : ∀ j, T (e j) = (g j : ℂ) • e j) :
    traceNonneg T = ∑' j, ENNReal.ofReal (g j) ∧
      (traceNonneg T < ∞ → Summable g ∧ (traceNonneg T).toReal = ∑' j, g j) := by
  sorry

/-- **The trace of a non-negative multiple.** `tr⁺(c T) = c tr⁺(T)` for every real `c ≥ 0`.

Blueprint: lmm:trace-nonneg-smul -/
theorem traceNonneg_smul (T : H →L[ℂ] H) {c : ℝ} (hc : 0 ≤ c) :
    traceNonneg ((c : ℂ) • T) = ENNReal.ofReal c * traceNonneg T := by
  sorry

/-! ### Matrix elements -/

/-- **Matrix elements of a product.** In a Hilbert basis `{e_j}`,
`⟪e_j, a c e_j⟫ = ∑_k a_{jk} c_{kj}` as an unconditional sum, with `a_{jk} = ⟪e_j, a e_k⟫`.

Blueprint: lmm:matrix-element-product -/
theorem hasSum_inner_mul_apply {ι : Type*} (e : HilbertBasis ι ℂ H) (a c : H →L[ℂ] H) (j : ι) :
    HasSum (fun k => ⟪e j, a (e k)⟫_ℂ * ⟪e k, c (e j)⟫_ℂ) ⟪e j, (a * c) (e j)⟫_ℂ := by
  sorry

/-- **Rows and columns are square-summable.** In a Hilbert basis `{e_j}`, the families
`k ↦ |a_{jk}|²` and `k ↦ |a_{kj}|²` are summable with sums at most `‖a‖²`.

Blueprint: lmm:matrix-row-bessel -/
theorem summable_norm_inner_apply_sq {ι : Type*} (e : HilbertBasis ι ℂ H) (a : H →L[ℂ] H)
    (j : ι) :
    (Summable (fun k => ‖⟪e j, a (e k)⟫_ℂ‖ ^ 2) ∧ ∑' k, ‖⟪e j, a (e k)⟫_ℂ‖ ^ 2 ≤ ‖a‖ ^ 2) ∧
      (Summable (fun k => ‖⟪e k, a (e j)⟫_ℂ‖ ^ 2) ∧ ∑' k, ‖⟪e k, a (e j)⟫_ℂ‖ ^ 2 ≤ ‖a‖ ^ 2) := by
  sorry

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
  sorry

/-- **The expectation values of `e^{-βĤ}` are positive.** Under `f_β(Ĥ) = G`, `⟪ψ, Gψ⟫` is
real and non-negative for every `ψ`, and positive for `ψ ≠ 0`.

Blueprint: lmm:gibbs-operator-inner-pos -/
theorem gibbsOperator_inner_pos {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) {β : ℝ}
    {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) (ψ : H) :
    0 ≤ ⟪ψ, G ψ⟫_ℂ ∧ (ψ ≠ 0 → 0 < ⟪ψ, G ψ⟫_ℂ) := by
  sorry

/-- **`e^{-βĤ}` is non-negative and injective.** Under `f_β(Ĥ) = G`, `G ≥ 0` and `G` is
injective.

Blueprint: lmm:gibbs-operator-positive -/
theorem gibbsOperator_isPositive_injective {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) {β : ℝ}
    {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) :
    G.IsPositive ∧ Function.Injective G := by
  sorry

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
  sorry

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
  sorry

/-- **Eigenvectors of `e^{-βĤ}` are spectrally concentrated.** Under `f_β(Ĥ) = G`, if
`Gψ = gψ` with `g > 0`, then `μ^Ĥ({E})ψ = ψ` for `E = -(log g)/β`, so that `g = e^{-βE}`.

Blueprint: lmm:gibbs-eigenvector-concentrated -/
theorem gibbsOperator_spectralMeasure_singleton_apply {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ)
    {β : ℝ} (hβ : 0 < β) {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) {g : ℝ} (hg : 0 < g) {ψ : H} (hψ : G ψ = (g : ℂ) • ψ) :
    spectralMeasure hĤ {-Real.log g / β} ψ = ψ := by
  sorry

/-- **Vectors of an atom are eigenvectors.** If `A` is self-adjoint and `μ^A({c})ψ = ψ`, then
`ψ ∈ Dom(A)` and `Aψ = cψ`.

Blueprint: lmm:spectral-atom-eigenvector -/
theorem eigenvector_of_spectralMeasure_singleton_apply {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (c : ℝ) {ψ : H} (hψ : spectralMeasure hA {c} ψ = ψ) :
    ∃ h : ψ ∈ A.domain, A ⟨ψ, h⟩ = (c : ℂ) • ψ := by
  sorry

/-- **Eigenvectors of `e^{-βĤ}` are eigenvectors of `Ĥ`.** Under `f_β(Ĥ) = G`, if `Gψ = gψ`
with `g > 0`, then there is a real `E` with `g = e^{-βE}`, `ψ ∈ Dom(Ĥ)` and `Ĥψ = Eψ`.

Blueprint: lmm:gibbs-eigenvector-hamiltonian -/
theorem gibbsOperator_eigenvector_hamiltonian {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ)
    {β : ℝ} (hβ : 0 < β) {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) {g : ℝ} (hg : 0 < g) {ψ : H} (hψ : G ψ = (g : ℂ) • ψ) :
    ∃ E : ℝ, g = Real.exp (-β * E) ∧ ∃ h : ψ ∈ Ĥ.domain, Ĥ ⟨ψ, h⟩ = (E : ℂ) • ψ := by
  sorry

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
  sorry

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
  sorry

/-- **The partition function in an eigenbasis.** Under (G), `Z = (tr⁺ G).toReal = ∑_j g_j`
for every Hilbert basis with `G e_j = g_j e_j`, `g_j > 0`.

Blueprint: lmm:gibbs-partition-function -/
theorem gibbs_partitionFunction_eq_tsum {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ)
    {β : ℝ} {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) (hGtr : IsTraceClass G) {ι : Type*} (e : HilbertBasis ι ℂ H)
    (g : ι → ℝ) (hg : ∀ j, 0 < g j) (hGe : ∀ j, G (e j) = (g j : ℂ) • e j) :
    (traceNonneg G).toReal = ∑' j, g j := by
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- **The Heisenberg flow is a one-parameter automorphism group.**

Blueprint: lmm:heisenberg-flow-one-parameter -/
theorem isOneParameterAut_heisenbergFlow {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) :
    AQFT.IsOneParameterAut (heisenbergFlow hĤ) := by
  sorry

/-- **Hall's dynamics is the Heisenberg flow.** For a Hall density-matrix system with
Hamiltonian `Ĥ`, `Φ_t(A) = Φ(α_t(A))`.

Blueprint: lmm:heisenberg-flow-evolution -/
theorem HallDensityMatrix.evolution_apply_eq_heisenbergFlow [TopologicalSpace.SeparableSpace H]
    (S : HallDensityMatrix H) (t : ℝ) (Φ : ExpectationFamily H) (A : H →L[ℂ] H) :
    S.evolution t Φ A = Φ (heisenbergFlow S.hamiltonian_isSelfAdjoint t A) := by
  sorry

/-- **The unitary group on eigenvectors.** If `e ∈ Dom(Ĥ)` and `Ĥe = Ee`, then
`U(t) e = e^{itE} e` for every `t`.

Blueprint: lmm:exp-unitary-eigenvector -/
theorem expUnitary_apply_of_eigenvector {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) {e : H}
    (he : e ∈ Ĥ.domain) {E : ℝ} (hE : Ĥ ⟨e, he⟩ = (E : ℂ) • e) (t : ℝ) :
    expUnitary hĤ t e = Complex.exp (Complex.I * t * E) • e := by
  sorry

/-- **Matrix elements of the flow.** If `Ĥe = Ee` and `Ĥe' = E'e'`, then
`⟪e', α_t(b) e⟫ = e^{it(E' - E)} ⟪e', b e⟫`.

Blueprint: lmm:heisenberg-flow-matrix-element -/
theorem inner_heisenbergFlow_apply_of_eigenvector {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ)
    {e e' : H} (he : e ∈ Ĥ.domain) (he' : e' ∈ Ĥ.domain) {E E' : ℝ}
    (hE : Ĥ ⟨e, he⟩ = (E : ℂ) • e) (hE' : Ĥ ⟨e', he'⟩ = (E' : ℂ) • e') (b : H →L[ℂ] H)
    (t : ℝ) :
    ⟪e', heisenbergFlow hĤ t b e⟫_ℂ =
      Complex.exp (Complex.I * t * ((E' : ℂ) - E)) * ⟪e', b e⟫_ℂ := by
  sorry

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
  sorry

/-- **The weighted majorant.** If `j ↦ g_j = e^{-βE_j}` is summable, then
`(j, k) ↦ g_j |a_{jk}| |b_{kj}|` is summable over `ι × ι`.

Blueprint: lmm:gibbs-weighted-majorant -/
theorem gibbs_summable_weighted_majorant {β : ℝ} {ι : Type*} (e : HilbertBasis ι ℂ H)
    (E : ι → ℝ) (hsum : Summable fun j => Real.exp (-β * E j)) (a b : H →L[ℂ] H) :
    Summable (fun p : ι × ι =>
      Real.exp (-β * E p.1) * ‖⟪e p.1, a (e p.2)⟫_ℂ‖ * ‖⟪e p.2, b (e p.1)⟫_ℂ‖) := by
  sorry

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
  sorry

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
  sorry

/-- **The exponential bound on the strip.** For real `E, E'` and `0 ≤ Im z ≤ β`,
`|e^{-βE} e^{iz(E' - E)}| ≤ e^{-βE} + e^{-βE'}`.

Blueprint: lmm:kms-strip-exponential-bound -/
theorem norm_exp_mul_exp_le_of_mem_kmsStrip {β : ℝ} (E E' : ℝ) {z : ℂ}
    (hz : z ∈ AQFT.kmsStrip β) :
    ‖(Real.exp (-β * E) : ℂ) * Complex.exp (Complex.I * z * ((E' : ℂ) - E))‖ ≤
      Real.exp (-β * E) + Real.exp (-β * E') := by
  sorry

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
  sorry

/-- **The Gibbs KMS function is continuous on the strip.** `F_ab` is continuous on
`0 ≤ Im z ≤ β`.

Blueprint: lmm:gibbs-kms-continuous -/
theorem gibbs_kms_continuousOn {β : ℝ} {G : H →L[ℂ] H} {ι : Type*} (e : HilbertBasis ι ℂ H)
    (E : ι → ℝ) (hsum : Summable fun j => Real.exp (-β * E j)) (a b : H →L[ℂ] H) :
    ContinuousOn (fun z : ℂ => ∑' p : ι × ι,
        ((traceNonneg G).toReal : ℂ)⁻¹ * (Real.exp (-β * E p.1) : ℂ) * ⟪e p.1, a (e p.2)⟫_ℂ *
          ⟪e p.2, b (e p.1)⟫_ℂ * Complex.exp (Complex.I * z * ((E p.2 : ℂ) - E p.1)))
      (AQFT.kmsStrip β) := by
  sorry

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
  sorry

/-- **The Gibbs KMS function is bounded on the strip.** There is `C` with `|F_ab(z)| ≤ C`
whenever `0 ≤ Im z ≤ β`.

Blueprint: lmm:gibbs-kms-bounded -/
theorem gibbs_kms_bounded {β : ℝ} {G : H →L[ℂ] H} {ι : Type*} (e : HilbertBasis ι ℂ H)
    (E : ι → ℝ) (hsum : Summable fun j => Real.exp (-β * E j)) (a b : H →L[ℂ] H) :
    ∃ C : ℝ, ∀ z ∈ AQFT.kmsStrip β, ‖∑' p : ι × ι,
        ((traceNonneg G).toReal : ℂ)⁻¹ * (Real.exp (-β * E p.1) : ℂ) * ⟪e p.1, a (e p.2)⟫_ℂ *
          ⟪e p.2, b (e p.1)⟫_ℂ * Complex.exp (Complex.I * z * ((E p.2 : ℂ) - E p.1))‖ ≤ C := by
  sorry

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
  sorry

/-- **The Boltzmann factor at the upper edge.** For all real `E, E', t, β`,
`e^{-βE} e^{i(t + iβ)(E' - E)} = e^{-βE'} e^{it(E' - E)}`.

Blueprint: lmm:gibbs-upper-edge-weight -/
theorem gibbs_upper_edge_weight (E E' t β : ℝ) :
    (Real.exp (-β * E) : ℂ) *
        Complex.exp (Complex.I * ((t : ℂ) + (β : ℂ) * Complex.I) * ((E' : ℂ) - E)) =
      (Real.exp (-β * E') : ℂ) * Complex.exp (Complex.I * (t : ℂ) * ((E' : ℂ) - E)) := by
  sorry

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
  sorry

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
  sorry

end DensityMatrix
end Hall
end QM
end Hilbert6
