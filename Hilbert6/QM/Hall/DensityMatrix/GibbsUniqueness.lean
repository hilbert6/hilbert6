/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.QM.Hall.DensityMatrix.Gibbs

/-!
# Uniqueness of the Gibbs KMS state

This file proves that the Gibbs density matrix `ρ_β` is the only density matrix whose C*-state
is an `(α, β)`-KMS state of the Heisenberg flow `α` of `Ĥ`, under the Gibbs hypothesis (G) of
`Hilbert6.QM.Hall.DensityMatrix.Gibbs` and `β > 0` (Bratteli and Robinson, Volume 2,
Section 5.3). Only normal states, those of the form `A ↦ tr(ρ A)`, are compared.

The argument evaluates the KMS condition on the matrix units `|e_j⟩⟨e_k|` of an eigenbasis of
`Ĥ`, written `InnerProductSpace.rankOne ℂ (e j) (e k)` (the operator `x ↦ ⟪e k, x⟫ e j`). A
matrix unit is an eigenoperator of the Heisenberg flow, so the KMS condition reduces to
`AQFT.IsKMSState.apply_mul_eq_of_eigenoperator`.

## Main results

* `Hilbert6.QM.Hall.DensityMatrix.eq_gibbs_of_isKMSState` (`thrm:gibbs-kms-unique`): a density
  matrix with an `(α, β)`-KMS C*-state is the Gibbs density matrix.
* `Hilbert6.QM.Hall.DensityMatrix.existsUnique_isKMSState` (`crllr:gibbs-kms-exists-unique`).
* `Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily.eq_gibbs_state_of_isKMSState`
  (`crllr:gibbs-kms-unique-expectation-family`).
-/

namespace Hilbert6

open scoped InnerProductSpace InnerProduct ENNReal ComplexOrder Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Operators and a Hilbert basis -/

omit [CompleteSpace H] in
/-- **Products of matrix units.** For an orthonormal family `{e_j}`,
`|e_j⟩⟨e_l| |e_l⟩⟨e_k| = |e_j⟩⟨e_k|` and `|e_l⟩⟨e_k| |e_j⟩⟨e_l| = [k = j] |e_l⟩⟨e_l|`.

Blueprint: lmm:matrix-unit-products -/
theorem rankOne_mul_rankOne_of_orthonormal {ι : Type*} [DecidableEq ι] {e : ι → H}
    (he : Orthonormal ℂ e) (j k l : ι) :
    InnerProductSpace.rankOne ℂ (e j) (e l) * InnerProductSpace.rankOne ℂ (e l) (e k) =
        InnerProductSpace.rankOne ℂ (e j) (e k) ∧
      InnerProductSpace.rankOne ℂ (e l) (e k) * InnerProductSpace.rankOne ℂ (e j) (e l) =
        (if k = j then (1 : ℂ) else 0) • InnerProductSpace.rankOne ℂ (e l) (e l) := by
  sorry

omit [CompleteSpace H] in
/-- **An operator with diagonal matrix.** If `{e_j}` is a Hilbert basis and
`⟪e_k, T e_j⟫ = [k = j] d_j` for all `j, k`, then `T e_j = d_j e_j` for every `j`.

Blueprint: lmm:diagonal-operator-apply -/
theorem apply_eq_smul_of_inner_apply_eq_ite {ι : Type*} [DecidableEq ι]
    (e : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) (d : ι → ℂ)
    (h : ∀ j k, ⟪e k, T (e j)⟫_ℂ = (if k = j then (1 : ℂ) else 0) * d j) (j : ι) :
    T (e j) = d j • e j := by
  sorry

omit [CompleteSpace H] in
/-- **Bounded operators agreeing on a Hilbert basis are equal.**

Blueprint: lmm:clm-ext-hilbert-basis -/
theorem ext_of_hilbertBasis {ι : Type*} (e : HilbertBasis ι ℂ H) {S T : H →L[ℂ] H}
    (h : ∀ j, S (e j) = T (e j)) : S = T := by
  sorry

/-- **The C*-state of a density matrix on rank-one operators.** For separable `H`,
`ω_ρ(|φ⟩⟨ψ|) = ⟪ψ, ρ φ⟫`.

Blueprint: lmm:density-cstar-state-rank-one -/
theorem DensityMatrix.state_toState_rankOne [TopologicalSpace.SeparableSpace H]
    (ρ : DensityMatrix H) (φ ψ : H) :
    ρ.state.toState (InnerProductSpace.rankOne ℂ φ ψ) = ⟪ψ, ρ.toOperator φ⟫_ℂ := by
  sorry

namespace QM
namespace Hall
namespace DensityMatrix

open Filter MeasureTheory Spectral Spectral.Unbounded Spectral.Stone

/-! ### The Heisenberg flow on matrix units -/

/-- **The Heisenberg flow on rank-one operators.** `α_t(|φ⟩⟨ψ|) = |U(t)φ⟩⟨U(t)ψ|`.

Blueprint: lmm:heisenberg-flow-rank-one -/
theorem heisenbergFlow_rankOne {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) (φ ψ : H) (t : ℝ) :
    heisenbergFlow hĤ t (InnerProductSpace.rankOne ℂ φ ψ) =
      InnerProductSpace.rankOne ℂ (expUnitary hĤ t φ) (expUnitary hĤ t ψ) := by
  sorry

/-- **Matrix units are eigenoperators of the flow.** If `e, e' ∈ Dom(Ĥ)` with `Ĥe = Ee` and
`Ĥe' = E'e'`, then `α_t(|e⟩⟨e'|) = e^{it(E - E')} |e⟩⟨e'|` for every `t`.

Blueprint: lmm:heisenberg-flow-matrix-unit -/
theorem heisenbergFlow_rankOne_of_eigenvector {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ)
    {e e' : H} (he : e ∈ Ĥ.domain) (he' : e' ∈ Ĥ.domain) {E E' : ℝ}
    (hE : Ĥ ⟨e, he⟩ = (E : ℂ) • e) (hE' : Ĥ ⟨e', he'⟩ = (E' : ℂ) • e') (t : ℝ) :
    heisenbergFlow hĤ t (InnerProductSpace.rankOne ℂ e e') =
      Complex.exp (Complex.I * t * ((E : ℂ) - E')) • InnerProductSpace.rankOne ℂ e e' := by
  sorry

/-! ### Matrix elements of a KMS density matrix -/

/-- **The matrix-unit relation.** Let `H` be separable, `β > 0`, `ρ` a density matrix whose
C*-state is `(α, β)`-KMS for the Heisenberg flow `α` of `Ĥ`, and `{e_j}` an orthonormal family
of eigenvectors, `Ĥ e_j = E_j e_j`. For all `j, k, l`,
`[j = k] ⟪e_l, ρ e_l⟫ = e^{-β(E_l - E_k)} ⟪e_k, ρ e_j⟫`.

Blueprint: lmm:kms-matrix-unit-relation -/
theorem ite_mul_inner_apply_eq_of_isKMSState [TopologicalSpace.SeparableSpace H] {Ĥ : H →ₗ.[ℂ] H}
    (hĤ : IsSelfAdjoint Ĥ) {β : ℝ} (hβ : 0 < β) {ρ : Hilbert6.DensityMatrix H}
    (hρ : AQFT.IsKMSState (heisenbergFlow hĤ) β ρ.state.toState)
    {ι : Type*} [DecidableEq ι] {e : ι → H} (he : Orthonormal ℂ e) {E : ι → ℝ}
    (hE : ∀ j, ∃ h : e j ∈ Ĥ.domain, Ĥ ⟨e j, h⟩ = (E j : ℂ) • e j) (j k l : ι) :
    (if j = k then (1 : ℂ) else 0) * ⟪e l, ρ.toOperator (e l)⟫_ℂ =
      (Real.exp (-β * (E l - E k)) : ℂ) * ⟪e k, ρ.toOperator (e j)⟫_ℂ := by
  sorry

/-- **The off-diagonal matrix elements vanish.** Under the hypotheses of
`ite_mul_inner_apply_eq_of_isKMSState`, `⟪e_k, ρ e_j⟫ = 0` for all `j ≠ k`.

Blueprint: lmm:kms-density-off-diagonal -/
theorem inner_apply_eq_zero_of_isKMSState [TopologicalSpace.SeparableSpace H]
    {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) {β : ℝ} (hβ : 0 < β)
    {ρ : Hilbert6.DensityMatrix H}
    (hρ : AQFT.IsKMSState (heisenbergFlow hĤ) β ρ.state.toState)
    {ι : Type*} {e : ι → H} (he : Orthonormal ℂ e) {E : ι → ℝ}
    (hE : ∀ j, ∃ h : e j ∈ Ĥ.domain, Ĥ ⟨e j, h⟩ = (E j : ℂ) • e j) {j k : ι} (hjk : j ≠ k) :
    ⟪e k, ρ.toOperator (e j)⟫_ℂ = 0 := by
  sorry

/-- **The diagonal matrix elements are Boltzmann weights.** Under the hypotheses of
`ite_mul_inner_apply_eq_of_isKMSState`, there is `c : ℂ` with `⟪e_j, ρ e_j⟫ = c g_j` for
every `j`, where `g_j = e^{-βE_j}`.

Blueprint: lmm:kms-density-diagonal -/
theorem exists_inner_apply_self_eq_of_isKMSState [TopologicalSpace.SeparableSpace H]
    {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) {β : ℝ} (hβ : 0 < β)
    {ρ : Hilbert6.DensityMatrix H}
    (hρ : AQFT.IsKMSState (heisenbergFlow hĤ) β ρ.state.toState)
    {ι : Type*} {e : ι → H} (he : Orthonormal ℂ e) {E : ι → ℝ}
    (hE : ∀ j, ∃ h : e j ∈ Ĥ.domain, Ĥ ⟨e j, h⟩ = (E j : ℂ) • e j) :
    ∃ c : ℂ, ∀ j, ⟪e j, ρ.toOperator (e j)⟫_ℂ = c * (Real.exp (-β * E j) : ℂ) := by
  sorry

/-- **A KMS density matrix is diagonal in an eigenbasis.** Let `H` be separable, `β > 0`, `ρ` a
density matrix whose C*-state is `(α, β)`-KMS for the Heisenberg flow `α` of `Ĥ`, and `{e_j}` a
Hilbert basis of eigenvectors, `Ĥ e_j = E_j e_j`. There is `c : ℂ` with `ρ e_j = (c g_j) e_j`
for every `j`, where `g_j = e^{-βE_j}`.

Blueprint: lmm:kms-density-diagonalised -/
theorem exists_apply_eq_smul_of_isKMSState [TopologicalSpace.SeparableSpace H]
    {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) {β : ℝ} (hβ : 0 < β)
    {ρ : Hilbert6.DensityMatrix H}
    (hρ : AQFT.IsKMSState (heisenbergFlow hĤ) β ρ.state.toState)
    {ι : Type*} (e : HilbertBasis ι ℂ H) {E : ι → ℝ}
    (hE : ∀ j, ∃ h : e j ∈ Ĥ.domain, Ĥ ⟨e j, h⟩ = (E j : ℂ) • e j) :
    ∃ c : ℂ, ∀ j, ρ.toOperator (e j) = (c * (Real.exp (-β * E j) : ℂ)) • e j := by
  sorry

/-! ### The Gibbs density matrix in an eigenbasis -/

/-- **The normalising constant.** Under (G), let `{e_j}`, `E_j` be a Gibbs
eigenbasis for `(Ĥ, β, G)`, `g_j = e^{-βE_j}` and `Z = (tr⁺ G).toReal`. If a density matrix `σ`
satisfies `σ e_j = (c g_j) e_j` for every `j`, then `c = Z⁻¹`.

Blueprint: lmm:kms-density-normalisation -/
theorem eq_inv_partitionFunction_of_apply_eq_smul {Ĥ : H →ₗ.[ℂ] H}
    (hĤ : IsSelfAdjoint Ĥ) {β : ℝ} {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) (hGtr : IsTraceClass G)
    {ι : Type*} {e : HilbertBasis ι ℂ H} {E : ι → ℝ} (he : IsGibbsEigenbasis Ĥ β G e E)
    (σ : Hilbert6.DensityMatrix H) (c : ℂ)
    (hσ : ∀ j, σ.toOperator (e j) = (c * (Real.exp (-β * E j) : ℂ)) • e j) :
    c = ((traceNonneg G).toReal : ℂ)⁻¹ := by
  sorry

/-- **The Gibbs density matrix in the eigenbasis.** Under (G) with `H ≠ {0}`, for a Gibbs
eigenbasis `{e_j}`, `E_j` of `(Ĥ, β, G)`, `ρ_β e_j = (Z⁻¹ g_j) e_j` with `g_j = e^{-βE_j}` and
`Z = (tr⁺ G).toReal`.

Blueprint: lmm:gibbs-density-matrix-apply -/
theorem gibbs_toOperator_apply_of_isGibbsEigenbasis [Nontrivial H] {Ĥ : H →ₗ.[ℂ] H}
    (hĤ : IsSelfAdjoint Ĥ) {β : ℝ} {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) (hGtr : IsTraceClass G)
    {ι : Type*} {e : HilbertBasis ι ℂ H} {E : ι → ℝ} (he : IsGibbsEigenbasis Ĥ β G e E)
    (j : ι) :
    (Hilbert6.DensityMatrix.gibbs hĤ hG hGtr).toOperator (e j) =
      (((traceNonneg G).toReal : ℂ)⁻¹ * (Real.exp (-β * E j) : ℂ)) • e j := by
  sorry

/-! ### Uniqueness -/

/-- **Uniqueness of the Gibbs KMS state.** Let `H ≠ {0}` be separable, `Ĥ` self-adjoint,
`β > 0`, and assume (G). If the C*-state of a density matrix `ρ` is an `(α, β)`-KMS state of the
Heisenberg flow `α` of `Ĥ`, then `ρ` is the Gibbs density matrix `ρ_β`.

Only normal states, those of the form `A ↦ tr(ρ A)`, are compared: when `H` is
infinite-dimensional, `𝓑(H)` also has singular states, and uniqueness among them is not stated.

Blueprint: thrm:gibbs-kms-unique -/
theorem eq_gibbs_of_isKMSState [TopologicalSpace.SeparableSpace H] [Nontrivial H]
    {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) {β : ℝ} (hβ : 0 < β) {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) (hGtr : IsTraceClass G) (ρ : Hilbert6.DensityMatrix H)
    (hρ : AQFT.IsKMSState (heisenbergFlow hĤ) β ρ.state.toState) :
    ρ = Hilbert6.DensityMatrix.gibbs hĤ hG hGtr := by
  sorry

/-- **Exactly one density matrix is KMS.** Under the hypotheses of `eq_gibbs_of_isKMSState` on
`H`, `Ĥ`, `β` and (G), exactly one density matrix has an `(α, β)`-KMS C*-state, namely `ρ_β`.

Blueprint: crllr:gibbs-kms-exists-unique -/
theorem existsUnique_isKMSState [TopologicalSpace.SeparableSpace H] [Nontrivial H]
    {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) {β : ℝ} (hβ : 0 < β) {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) (hGtr : IsTraceClass G) :
    ∃! ρ : Hilbert6.DensityMatrix H, AQFT.IsKMSState (heisenbergFlow hĤ) β ρ.state.toState := by
  sorry

/-- **Uniqueness among families of expectation values.** Under the hypotheses of
`eq_gibbs_of_isKMSState` on `H`, `Ĥ`, `β` and (G), let `Z = (tr⁺ G).toReal`. If the C*-state of
a family of expectation values `Φ` is `(α, β)`-KMS, then `Φ = Φ_{ρ_β}` is the state of the Gibbs
density matrix, and `Φ(A) = tr(G A) / Z` for every `A`.

Blueprint: crllr:gibbs-kms-unique-expectation-family -/
theorem ExpectationFamily.eq_gibbs_state_of_isKMSState [TopologicalSpace.SeparableSpace H]
    [Nontrivial H] {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) {β : ℝ} (hβ : 0 < β)
    {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) (hGtr : IsTraceClass G) (Φ : ExpectationFamily H)
    (hΦ : AQFT.IsKMSState (heisenbergFlow hĤ) β Φ.toState) :
    Φ = (Hilbert6.DensityMatrix.gibbs hĤ hG hGtr).state ∧
      ∀ A : H →L[ℂ] H, Φ A = trace (G ∘L A) / ((traceNonneg G).toReal : ℂ) := by
  sorry

end DensityMatrix
end Hall
end QM
end Hilbert6
