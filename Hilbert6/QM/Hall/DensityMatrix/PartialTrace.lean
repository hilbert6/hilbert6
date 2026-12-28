/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.QM.Hall.DensityMatrix.Composite
import Hilbert6.QM.Hall.DensityMatrix.DensityMatrix

/-!
# The partial trace

This file defines the partial traces ρ⁽¹⁾ and ρ⁽²⁾ of a density matrix ρ on H₁ ⊗̂ H₂ (Hall,
*Quantum Theory for Mathematicians*, GTM 267, Section 19.5) as the density matrices of the
reduced states of Φ_ρ, and states Hall's Theorem 19.13 and his formulas (19.6) and (19.7).

## Main definitions

* `Hilbert6.DensityMatrix.partialTrace₁`, `Hilbert6.DensityMatrix.partialTrace₂`
  (`def:hall-partial-trace`): ρ⁽¹⁾ = ρ_{(Φ_ρ)⁽¹⁾} and ρ⁽²⁾ = ρ_{(Φ_ρ)⁽²⁾}.

## Main statements

* `state_partialTrace₁`, `state_partialTrace₂` (`lmm:partial-trace-state`).
* `trace_partialTrace₁_comp`, `trace_partialTrace₂_comp` (`lmm:partial-trace-trace`).
* `eq_partialTrace₁_iff`, `eq_partialTrace₂_iff` (`thrm:hall-19.13-density`).
* `hasSum_inner_partialTrace₁_apply`, `hasSum_inner_partialTrace₂_apply`
  (`thrm:partial-trace-basis-sum`).
-/

namespace Hilbert6
namespace DensityMatrix

open scoped InnerProductSpace Hilbert6

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [TopologicalSpace.SeparableSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [TopologicalSpace.SeparableSpace H₂]

/--
The partial trace ρ⁽¹⁾ ∈ 𝒟(H₁) of a density matrix ρ on H₁ ⊗̂ H₂ with respect to H₂: the
density matrix of the reduced state (Φ_ρ)⁽¹⁾ of the state Φ_ρ.

Blueprint: def:hall-partial-trace
-/
noncomputable def partialTrace₁ (ρ : DensityMatrix (H₁ ⊗̂ H₂)) : DensityMatrix H₁ :=
  ρ.state.reduced₁.densityMatrix

/--
The partial trace ρ⁽²⁾ ∈ 𝒟(H₂) of a density matrix ρ on H₁ ⊗̂ H₂ with respect to H₁: the
density matrix of the reduced state (Φ_ρ)⁽²⁾ of the state Φ_ρ.

Blueprint: def:hall-partial-trace
-/
noncomputable def partialTrace₂ (ρ : DensityMatrix (H₁ ⊗̂ H₂)) : DensityMatrix H₂ :=
  ρ.state.reduced₂.densityMatrix

/--
The state of the first partial trace is the first reduced state: Φ_{ρ⁽¹⁾} = (Φ_ρ)⁽¹⁾.

Blueprint: lmm:partial-trace-state
-/
theorem state_partialTrace₁ (ρ : DensityMatrix (H₁ ⊗̂ H₂)) :
    ρ.partialTrace₁.state = ρ.state.reduced₁ :=
  QM.Hall.DensityMatrix.ExpectationFamily.state_densityMatrix _

/--
The state of the second partial trace is the second reduced state: Φ_{ρ⁽²⁾} = (Φ_ρ)⁽²⁾.

Blueprint: lmm:partial-trace-state
-/
theorem state_partialTrace₂ (ρ : DensityMatrix (H₁ ⊗̂ H₂)) :
    ρ.partialTrace₂.state = ρ.state.reduced₂ :=
  QM.Hall.DensityMatrix.ExpectationFamily.state_densityMatrix _

/--
Hall's equation (19.5) for the first partial trace: tr(ρ⁽¹⁾A) = tr(ρ(A ⊗ I)) for every bounded
operator A on H₁.

Blueprint: lmm:partial-trace-trace
-/
theorem trace_partialTrace₁_comp (ρ : DensityMatrix (H₁ ⊗̂ H₂)) (A : H₁ →L[ℂ] H₁) :
    trace (ρ.partialTrace₁.toOperator ∘L A) =
      trace (ρ.toOperator ∘L HilbertTensor.map A (1 : H₂ →L[ℂ] H₂)) := by
  rw [← state_apply, state_partialTrace₁]
  rfl

/--
Hall's equation (19.5) for the second partial trace: tr(ρ⁽²⁾B) = tr(ρ(I ⊗ B)) for every bounded
operator B on H₂.

Blueprint: lmm:partial-trace-trace
-/
theorem trace_partialTrace₂_comp (ρ : DensityMatrix (H₁ ⊗̂ H₂)) (B : H₂ →L[ℂ] H₂) :
    trace (ρ.partialTrace₂.toOperator ∘L B) =
      trace (ρ.toOperator ∘L HilbertTensor.map (1 : H₁ →L[ℂ] H₁) B) := by
  rw [← state_apply, state_partialTrace₂]
  rfl

/--
Hall's Theorem 19.13 for H₁: a density matrix σ on H₁ equals ρ⁽¹⁾ if and only if
tr(σA) = tr(ρ(A ⊗ I)) for every bounded operator A on H₁. Hence there is a
unique such σ, namely ρ⁽¹⁾.

Blueprint: thrm:hall-19.13-density
-/
theorem eq_partialTrace₁_iff (ρ : DensityMatrix (H₁ ⊗̂ H₂)) (σ : DensityMatrix H₁) :
    σ = ρ.partialTrace₁ ↔
      ∀ A : H₁ →L[ℂ] H₁,
        trace (σ.toOperator ∘L A) =
          trace (ρ.toOperator ∘L HilbertTensor.map A (1 : H₂ →L[ℂ] H₂)) :=
  ⟨fun h => h ▸ trace_partialTrace₁_comp ρ, fun h => ρ.state.reduced₁.hall_19_9.unique
    (fun A => (h A).symm) fun A => (trace_partialTrace₁_comp ρ A).symm⟩

/--
Hall's Theorem 19.13 for H₂: a density matrix τ on H₂ equals ρ⁽²⁾ if and only if
tr(τB) = tr(ρ(I ⊗ B)) for every bounded operator B on H₂. Hence there is a
unique such τ, namely ρ⁽²⁾.

Blueprint: thrm:hall-19.13-density
-/
theorem eq_partialTrace₂_iff (ρ : DensityMatrix (H₁ ⊗̂ H₂)) (τ : DensityMatrix H₂) :
    τ = ρ.partialTrace₂ ↔
      ∀ B : H₂ →L[ℂ] H₂,
        trace (τ.toOperator ∘L B) =
          trace (ρ.toOperator ∘L HilbertTensor.map (1 : H₁ →L[ℂ] H₁) B) :=
  ⟨fun h => h ▸ trace_partialTrace₂_comp ρ, fun h => ρ.state.reduced₂.hall_19_9.unique
    (fun B => (h B).symm) fun B => (trace_partialTrace₂_comp ρ B).symm⟩

/--
Hall's formula (19.6): for φ, ψ ∈ H₁ and a Hilbert basis {f_k} of H₂,
⟨φ, ρ⁽¹⁾ψ⟩ = ∑_k ⟨φ ⊗ f_k, ρ(ψ ⊗ f_k)⟩, the series converging unconditionally.

Blueprint: thrm:partial-trace-basis-sum
-/
theorem hasSum_inner_partialTrace₁_apply {ι : Type*} (ρ : DensityMatrix (H₁ ⊗̂ H₂))
    (φ ψ : H₁) (f : HilbertBasis ι ℂ H₂) :
    HasSum (fun k => ⟪HilbertTensor.tmul φ (f k), ρ.toOperator (HilbertTensor.tmul ψ (f k))⟫_ℂ)
      ⟪φ, ρ.partialTrace₁.toOperator ψ⟫_ℂ := by
  have := countable_of_orthonormal f.orthonormal
  rw [partialTrace₁, QM.Hall.DensityMatrix.ExpectationFamily.inner_densityMatrix_apply]
  simpa only [state_rankOne] using QM.Hall.DensityMatrix.hasSum_reduced₁_rankOne ρ.state ψ φ f

/--
Hall's formula (19.7): for φ, ψ ∈ H₂ and a Hilbert basis {e_j} of H₁,
⟨φ, ρ⁽²⁾ψ⟩ = ∑_j ⟨e_j ⊗ φ, ρ(e_j ⊗ ψ)⟩, the series converging unconditionally.

Blueprint: thrm:partial-trace-basis-sum
-/
theorem hasSum_inner_partialTrace₂_apply {ι : Type*} (ρ : DensityMatrix (H₁ ⊗̂ H₂))
    (φ ψ : H₂) (e : HilbertBasis ι ℂ H₁) :
    HasSum (fun j => ⟪HilbertTensor.tmul (e j) φ, ρ.toOperator (HilbertTensor.tmul (e j) ψ)⟫_ℂ)
      ⟪φ, ρ.partialTrace₂.toOperator ψ⟫_ℂ := by
  have := countable_of_orthonormal e.orthonormal
  rw [partialTrace₂, QM.Hall.DensityMatrix.ExpectationFamily.inner_densityMatrix_apply]
  simpa only [state_rankOne] using QM.Hall.DensityMatrix.hasSum_reduced₂_rankOne ρ.state ψ φ e

end DensityMatrix
end Hilbert6
