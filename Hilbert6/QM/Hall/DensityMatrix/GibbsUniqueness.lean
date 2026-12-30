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
  constructor <;>
    simp [ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne,
      orthonormal_iff_ite.mp he, he.1]

omit [CompleteSpace H] in
/-- **An operator with diagonal matrix.** If `{e_j}` is a Hilbert basis and
`⟪e_k, T e_j⟫ = [k = j] d_j` for all `j, k`, then `T e_j = d_j e_j` for every `j`.

Blueprint: lmm:diagonal-operator-apply -/
theorem apply_eq_smul_of_inner_apply_eq_ite {ι : Type*} [DecidableEq ι]
    (e : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) (d : ι → ℂ)
    (h : ∀ j k, ⟪e k, T (e j)⟫_ℂ = (if k = j then (1 : ℂ) else 0) * d j) (j : ι) :
    T (e j) = d j • e j := by
  refine (e.hasSum_repr (T (e j))).unique ?_
  convert hasSum_ite_eq j (d j • e j) using 1
  funext k
  rw [e.repr_apply_apply, h]
  split_ifs with hk <;> simp [hk]

omit [CompleteSpace H] in
/-- **Bounded operators agreeing on a Hilbert basis are equal.**

Blueprint: lmm:clm-ext-hilbert-basis -/
theorem ext_of_hilbertBasis {ι : Type*} (e : HilbertBasis ι ℂ H) {S T : H →L[ℂ] H}
    (h : ∀ j, S (e j) = T (e j)) : S = T :=
  ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr e.dense_span)
    (by rintro _ ⟨j, rfl⟩; exact h j)

/-- **The C*-state of a density matrix on rank-one operators.** For separable `H`,
`ω_ρ(|φ⟩⟨ψ|) = ⟪ψ, ρ φ⟫`.

Blueprint: lmm:density-cstar-state-rank-one -/
theorem DensityMatrix.state_toState_rankOne [TopologicalSpace.SeparableSpace H]
    (ρ : DensityMatrix H) (φ ψ : H) :
    ρ.state.toState (InnerProductSpace.rankOne ℂ φ ψ) = ⟪ψ, ρ.toOperator φ⟫_ℂ :=
  ρ.state_rankOne φ ψ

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
  rw [heisenbergFlow_apply, InnerProductSpace.rankOne_comp, adjoint_expUnitary, neg_neg,
    InnerProductSpace.comp_rankOne]
  rfl

/-- **Matrix units are eigenoperators of the flow.** If `e, e' ∈ Dom(Ĥ)` with `Ĥe = Ee` and
`Ĥe' = E'e'`, then `α_t(|e⟩⟨e'|) = e^{it(E - E')} |e⟩⟨e'|` for every `t`.

Blueprint: lmm:heisenberg-flow-matrix-unit -/
theorem heisenbergFlow_rankOne_of_eigenvector {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ)
    {e e' : H} (he : e ∈ Ĥ.domain) (he' : e' ∈ Ĥ.domain) {E E' : ℝ}
    (hE : Ĥ ⟨e, he⟩ = (E : ℂ) • e) (hE' : Ĥ ⟨e', he'⟩ = (E' : ℂ) • e') (t : ℝ) :
    heisenbergFlow hĤ t (InnerProductSpace.rankOne ℂ e e') =
      Complex.exp (Complex.I * t * ((E : ℂ) - E')) • InnerProductSpace.rankOne ℂ e e' := by
  rw [heisenbergFlow_rankOne, expUnitary_apply_of_eigenvector hĤ he hE,
    expUnitary_apply_of_eigenvector hĤ he' hE']
  simp only [map_smulₛₗ, RingHom.id_apply, smul_apply, smul_smul, ← Complex.exp_conj,
    ← Complex.exp_add]
  congr 2
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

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
  obtain ⟨hl, hEl⟩ := hE l
  obtain ⟨hk, hEk⟩ := hE k
  have hb : ∀ t : ℝ, heisenbergFlow hĤ t (InnerProductSpace.rankOne ℂ (e l) (e k)) =
      Complex.exp (Complex.I * t * ((E l - E k : ℝ) : ℂ)) •
        InnerProductSpace.rankOne ℂ (e l) (e k) := fun t => by
    rw [heisenbergFlow_rankOne_of_eigenvector hĤ hl hk hEl hEk t, Complex.ofReal_sub]
  have key := hρ.apply_mul_eq_of_eigenoperator hβ hb (InnerProductSpace.rankOne ℂ (e j) (e l))
  obtain ⟨hab, hba⟩ := rankOne_mul_rankOne_of_orthonormal he j k l
  have hs : ∀ (c : ℂ) (x : H →L[ℂ] H), ρ.state.toState (c • x) = c * ρ.state.toState x :=
    fun c x => map_smul ρ.state.toState.toContinuousLinearMap c x
  rw [hab, hba, hs, DensityMatrix.state_toState_rankOne,
    DensityMatrix.state_toState_rankOne] at key
  simpa only [eq_comm (a := j)] using key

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
  classical
  have h := ite_mul_inner_apply_eq_of_isKMSState hĤ hβ hρ he hE j k j
  simp only [hjk, ↓reduceIte, zero_mul] at h
  rw [eq_comm, mul_eq_zero] at h
  exact h.resolve_left (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')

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
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨m⟩⟩
  · exact ⟨0, fun j => hι.elim j⟩
  refine ⟨(Real.exp (β * E m) : ℂ) * ⟪e m, ρ.toOperator (e m)⟫_ℂ, fun l => ?_⟩
  have h := ite_mul_inner_apply_eq_of_isKMSState hĤ hβ hρ he hE m m l
  simp only [↓reduceIte, one_mul] at h
  rw [h, show -β * (E l - E m) = β * E m + -β * E l by ring, Real.exp_add, Complex.ofReal_mul]
  ring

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
  classical
  obtain ⟨c, hc⟩ := exists_inner_apply_self_eq_of_isKMSState hĤ hβ hρ e.orthonormal hE
  refine ⟨c, apply_eq_smul_of_inner_apply_eq_ite e ρ.toOperator _ fun j k => ?_⟩
  by_cases hkj : k = j
  · subst hkj
    rw [ite_eq_left rfl, one_mul, hc]
  · rw [ite_eq_right hkj, zero_mul,
      inner_apply_eq_zero_of_isKMSState hĤ hβ hρ e.orthonormal hE (Ne.symm hkj)]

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
  obtain ⟨hσtr, hσ1⟩ := σ.isTraceClass_and_trace_eq_one
  have htr := (hσtr.trace_eq_tsum e).2
  have hdiag : ∀ j, ⟪e j, σ.toOperator (e j)⟫_ℂ = c * (Real.exp (-β * E j) : ℂ) := fun j => by
    rw [hσ j, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 j]
    simp
  rw [hσ1, tsum_congr hdiag, tsum_mul_left, ← Complex.ofReal_tsum,
    ← gibbs_partitionFunction_eq_tsum hĤ hG hGtr e _ (fun j => Real.exp_pos _) he.apply] at htr
  exact eq_inv_of_mul_eq_one_left htr.symm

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
  change (((traceNonneg G).toReal⁻¹ : ℝ) : ℂ) • G (e j) = _
  rw [he.apply j, smul_smul, Complex.ofReal_inv]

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
  obtain ⟨ι, e, E, he⟩ := exists_gibbs_eigenbasis hĤ hβ hG hGtr
  obtain ⟨c, hc⟩ := exists_apply_eq_smul_of_isKMSState hĤ hβ hρ e he.hamiltonian_apply
  obtain rfl := eq_inv_partitionFunction_of_apply_eq_smul hĤ hG hGtr he ρ c hc
  exact Hilbert6.DensityMatrix.ext <| ext_of_hilbertBasis e fun j => by
    rw [hc, gibbs_toOperator_apply_of_isGibbsEigenbasis hĤ hG hGtr he]

/-- **Exactly one density matrix is KMS.** Under the hypotheses of `eq_gibbs_of_isKMSState` on
`H`, `Ĥ`, `β` and (G), exactly one density matrix has an `(α, β)`-KMS C*-state, namely `ρ_β`.

Blueprint: crllr:gibbs-kms-exists-unique -/
theorem existsUnique_isKMSState [TopologicalSpace.SeparableSpace H] [Nontrivial H]
    {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) {β : ℝ} (hβ : 0 < β) {G : H →L[ℂ] H}
    (hG : functionalCalculus hĤ (fun x : ℝ => (Real.exp (-β * x) : ℂ)) =
      (G : H →ₗ[ℂ] H).toPMap ⊤) (hGtr : IsTraceClass G) :
    ∃! ρ : Hilbert6.DensityMatrix H, AQFT.IsKMSState (heisenbergFlow hĤ) β ρ.state.toState :=
  ⟨_, (gibbs_isKMSState hĤ hβ hG hGtr).2, fun ρ hρ => eq_gibbs_of_isKMSState hĤ hβ hG hGtr ρ hρ⟩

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
  rw [← Φ.state_densityMatrix] at hΦ ⊢
  rw [eq_gibbs_of_isKMSState hĤ hβ hG hGtr _ hΦ]
  exact ⟨rfl, fun A => gibbs_state_toState_apply hĤ hG hGtr A⟩

end DensityMatrix
end Hall
end QM
end Hilbert6
