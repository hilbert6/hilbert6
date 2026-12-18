/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.Analysis.HilbertTensor
import Hilbert6.Spectral.Stone.Theorem

/-!
# The operator A ⊗ I + I ⊗ B

For self-adjoint operators A on H₁ and B on H₂, the unitaries e^{itA} ⊗ e^{itB} form a strongly
continuous one-parameter unitary group on the Hilbert tensor product H₁ ⊗̂ H₂. Hall's
Definition 19.15 takes A ⊗ I + I ⊗ B to be its infinitesimal generator; by Stone's theorem it is
self-adjoint, and on elementary tensors it acts as Aψ ⊗ χ + ψ ⊗ Bχ.

## Main definitions

* `tensorExpGroup hA hB t` — the unitary U_{A,B}(t) = e^{itA} ⊗ e^{itB}.
* `tensorSum hA hB` — Hall's A ⊗ I + I ⊗ B, the generator of `tensorExpGroup hA hB`.

## Main statements

* `isOneParameterUnitaryGroup_tensorExpGroup`, `isStronglyContinuous_tensorExpGroup`.
* `isSelfAdjoint_tensorSum`, `hasDenseDomain_tensorSum`, `expUnitary_tensorSum`.
* `tmul_mem_tensorSum_domain`, `tensorSum_apply_tmul` — the action on elementary tensors.
-/

namespace Hilbert6
namespace Spectral
namespace Stone

open scoped InnerProductSpace LinearPMap Topology
open Filter Unbounded HilbertTensor

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  {A : H₁ →ₗ.[ℂ] H₁} {B : H₂ →ₗ.[ℂ] H₂}

/--
The tensor product group U_{A,B}(t) = e^{itA} ⊗ e^{itB} on H₁ ⊗̂ H₂, for self-adjoint A on H₁
and B on H₂: the tensor product (`HilbertTensor.mapLIE`) of the unitary groups `expUnitary hA t`
and `expUnitary hB t`. Its underlying bounded operator is the tensor product
`HilbertTensor.map` of e^{itA} and e^{itB} (`HilbertTensor.coe_mapLIE`).

Blueprint: def:tensor-exp-group
-/
noncomputable def tensorExpGroup (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (t : ℝ) :
    H₁ ⊗̂ H₂ ≃ₗᵢ[ℂ] H₁ ⊗̂ H₂ :=
  mapLIE (expUnitary hA t) (expUnitary hB t)

/--
U_{A,B}(t) = e^{itA} ⊗ e^{itB} is a one-parameter unitary group on H₁ ⊗̂ H₂.

Blueprint: lmm:tensor-exp-group-law
-/
theorem isOneParameterUnitaryGroup_tensorExpGroup (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) : IsOneParameterUnitaryGroup (tensorExpGroup hA hB) := by
  have hA' := isOneParameterUnitaryGroup_expUnitary hA
  have hB' := isOneParameterUnitaryGroup_expUnitary hB
  have h0A : ((expUnitary hA 0 : H₁ ≃ₗᵢ[ℂ] H₁) : H₁ →L[ℂ] H₁) = 1 :=
    ContinuousLinearMap.ext hA'.map_zero
  have h0B : ((expUnitary hB 0 : H₂ ≃ₗᵢ[ℂ] H₂) : H₂ →L[ℂ] H₂) = 1 :=
    ContinuousLinearMap.ext hB'.map_zero
  have hsA : ∀ s t, ((expUnitary hA (s + t) : H₁ ≃ₗᵢ[ℂ] H₁) : H₁ →L[ℂ] H₁) =
      (expUnitary hA s : H₁ →L[ℂ] H₁) * (expUnitary hA t : H₁ →L[ℂ] H₁) :=
    fun s t => ContinuousLinearMap.ext (hA'.map_add s t)
  have hsB : ∀ s t, ((expUnitary hB (s + t) : H₂ ≃ₗᵢ[ℂ] H₂) : H₂ →L[ℂ] H₂) =
      (expUnitary hB s : H₂ →L[ℂ] H₂) * (expUnitary hB t : H₂ →L[ℂ] H₂) :=
    fun s t => ContinuousLinearMap.ext (hB'.map_add s t)
  refine ⟨fun ψ => ?_, fun s t ψ => ?_⟩
  · change ((mapLIE (expUnitary hA 0) (expUnitary hB 0) : H₁ ⊗̂ H₂ ≃ₗᵢ[ℂ] H₁ ⊗̂ H₂) :
      H₁ ⊗̂ H₂ →L[ℂ] H₁ ⊗̂ H₂) ψ = ψ
    rw [coe_mapLIE, h0A, h0B, map_one_one]
    rfl
  · change ((mapLIE (expUnitary hA (s + t)) (expUnitary hB (s + t)) : H₁ ⊗̂ H₂ ≃ₗᵢ[ℂ] H₁ ⊗̂ H₂) :
      H₁ ⊗̂ H₂ →L[ℂ] H₁ ⊗̂ H₂) ψ =
      ((mapLIE (expUnitary hA s) (expUnitary hB s) : H₁ ⊗̂ H₂ ≃ₗᵢ[ℂ] H₁ ⊗̂ H₂) :
        H₁ ⊗̂ H₂ →L[ℂ] H₁ ⊗̂ H₂)
      (((mapLIE (expUnitary hA t) (expUnitary hB t) : H₁ ⊗̂ H₂ ≃ₗᵢ[ℂ] H₁ ⊗̂ H₂) :
        H₁ ⊗̂ H₂ →L[ℂ] H₁ ⊗̂ H₂) ψ)
    rw [coe_mapLIE, coe_mapLIE, coe_mapLIE, hsA, hsB, ← map_mul_map]
    rfl

/--
U_{A,B}(t) = e^{itA} ⊗ e^{itB} is strongly continuous.

Blueprint: lmm:tensor-exp-strongly-continuous
-/
theorem isStronglyContinuous_tensorExpGroup (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    IsStronglyContinuous (tensorExpGroup hA hB) := by
  intro χ
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  let T : ℝ → H₁ ⊗̂ H₂ →L[ℂ] H₁ ⊗̂ H₂ := fun t =>
    ((tensorExpGroup hA hB t : H₁ ⊗̂ H₂ ≃ₗᵢ[ℂ] H₁ ⊗̂ H₂) : H₁ ⊗̂ H₂ →L[ℂ] H₁ ⊗̂ H₂)
  refine Hilbert6.tendsto_of_bounded_of_dense_span (T := T) (T₀ := T t₀) (C := 1)
    (fun t => LinearIsometry.norm_toContinuousLinearMap_le _) dense_span_tmul ?_ χ
  rintro _ ⟨⟨φ, ψ⟩, rfl⟩
  simp only [T, tensorExpGroup, coe_mapLIE, map_tmul]
  exact (continuous_tmul.comp ((isStronglyContinuous_expUnitary hA φ).prodMk
    (isStronglyContinuous_expUnitary hB ψ))).continuousAt

/--
Hall's Definition 19.15: the operator A ⊗ I + I ⊗ B on H₁ ⊗̂ H₂, for self-adjoint A on H₁ and B
on H₂, is the infinitesimal generator of the one-parameter unitary group
U_{A,B}(t) = e^{itA} ⊗ e^{itB}, with its domain: the vectors χ for which
(1/i)(U_{A,B}(t)χ − χ)/t has a limit as t → 0, t ≠ 0.

The notation is a name: the operator is not defined as a sum. On elementary tensors it acts as
Aψ ⊗ χ + ψ ⊗ Bχ (`tensorSum_apply_tmul`), and it is self-adjoint (`isSelfAdjoint_tensorSum`).
For B = 0 it is Hall's A ⊗ I, and for A = 0 Hall's I ⊗ B. In Hall's Axiom 10 it is the
Hamiltonian Ĥ₁ ⊗ I + I ⊗ Ĥ₂ of two non-interacting subsystems.

Blueprint: def:hall-19.15
-/
noncomputable def tensorSum (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    H₁ ⊗̂ H₂ →ₗ.[ℂ] H₁ ⊗̂ H₂ :=
  generator (tensorExpGroup hA hB)

/--
A ⊗ I + I ⊗ B is self-adjoint.

Blueprint: lmm:hall-19.15-self-adjoint
-/
theorem isSelfAdjoint_tensorSum (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (tensorSum hA hB) :=
  (stone (isOneParameterUnitaryGroup_tensorExpGroup hA hB)
    (isStronglyContinuous_tensorExpGroup hA hB)).1

/--
A ⊗ I + I ⊗ B is densely defined.

Blueprint: lmm:hall-19.15-self-adjoint
-/
theorem hasDenseDomain_tensorSum (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    HasDenseDomain (tensorSum hA hB) :=
  (stone (isOneParameterUnitaryGroup_tensorExpGroup hA hB)
    (isStronglyContinuous_tensorExpGroup hA hB)).2.1

/--
e^{it(A ⊗ I + I ⊗ B)} = e^{itA} ⊗ e^{itB} for every real t.

Blueprint: lmm:hall-19.15-self-adjoint
-/
theorem expUnitary_tensorSum (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (t : ℝ) :
    expUnitary (isSelfAdjoint_tensorSum hA hB) t = tensorExpGroup hA hB t :=
  ((stone (isOneParameterUnitaryGroup_tensorExpGroup hA hB)
    (isStronglyContinuous_tensorExpGroup hA hB)).2.2.1 t).symm

/--
The difference quotient of U_{A,B} at an elementary tensor: for t ≠ 0, with
q_A(t) = (1/i)(e^{itA}ψ − ψ)/t and q_B(t) = (1/i)(e^{itB}χ − χ)/t,
(1/i)(U_{A,B}(t)(ψ ⊗ χ) − ψ ⊗ χ)/t = q_A(t) ⊗ e^{itB}χ + ψ ⊗ q_B(t).

The hypothesis t ≠ 0 is the blueprint's; the proof does not need it, since at t = 0 both sides
are 0 by the convention 0⁻¹ = 0.

Blueprint: lmm:tensor-exp-group-quotient
-/
@[nolint unusedArguments]
theorem generatorQuotient_tensorExpGroup_tmul (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (ψ : H₁) (χ : H₂) {t : ℝ} (ht : t ≠ 0) :
    generatorQuotient (tensorExpGroup hA hB) (tmul ψ χ) t =
      tmul (generatorQuotient (expUnitary hA) ψ t) (expUnitary hB t χ) +
        tmul ψ (generatorQuotient (expUnitary hB) χ t) := by
  have key : tensorExpGroup hA hB t (tmul ψ χ) = tmul (expUnitary hA t ψ) (expUnitary hB t χ) :=
    (congrArg (fun T : H₁ ⊗̂ H₂ →L[ℂ] H₁ ⊗̂ H₂ => T (tmul ψ χ))
      (coe_mapLIE (expUnitary hA t) (expUnitary hB t))).trans (map_tmul _ _ ψ χ)
  rw [generatorQuotient, key]
  simp only [generatorQuotient, ← tmulL_apply, map_smul, map_sub, FunLike.coe_smul,
    FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, ← smul_add]
  congr 1
  abel

/-- The difference quotient of U_{A,B} at ψ ⊗ χ, for ψ ∈ Dom(A) and χ ∈ Dom(B), tends to
Aψ ⊗ χ + ψ ⊗ Bχ as t → 0, t ≠ 0. -/
private theorem tendsto_generatorQuotient_tensorExpGroup_tmul (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (ψ : A.domain) (χ : B.domain) :
    Tendsto (generatorQuotient (tensorExpGroup hA hB) (tmul (ψ : H₁) (χ : H₂))) (𝓝[≠] 0)
      (𝓝 (tmul (A ψ) (χ : H₂) + tmul (ψ : H₁) (B χ))) := by
  have hUB : Tendsto (fun t => expUnitary hB t (χ : H₂)) (𝓝[≠] 0) (𝓝 (χ : H₂)) := by
    have h := ((isStronglyContinuous_expUnitary hB) (χ : H₂)).tendsto 0
    rw [(isOneParameterUnitaryGroup_expUnitary hB).map_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h1 := (continuous_tmul.tendsto ((A ψ), (χ : H₂))).comp
    ((tendsto_generatorQuotient_expUnitary hA ψ).prodMk_nhds hUB)
  have h2 := (continuous_tmul.tendsto ((ψ : H₁), B χ)).comp
    ((tendsto_const_nhds (x := (ψ : H₁))).prodMk_nhds (tendsto_generatorQuotient_expUnitary hB χ))
  refine (h1.add h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (generatorQuotient_tensorExpGroup_tmul hA hB _ _ ht).symm

/--
For ψ ∈ Dom(A) and χ ∈ Dom(B), the elementary tensor ψ ⊗ χ lies in Dom(A ⊗ I + I ⊗ B).

Blueprint: lmm:hall-19.15-tmul
-/
theorem tmul_mem_tensorSum_domain (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {ψ : H₁}
    (hψ : ψ ∈ A.domain) {χ : H₂} (hχ : χ ∈ B.domain) :
    tmul ψ χ ∈ (tensorSum hA hB).domain :=
  ((exists_generator_eq_iff _ _ _).2
    (tendsto_generatorQuotient_tensorExpGroup_tmul hA hB ⟨ψ, hψ⟩ ⟨χ, hχ⟩)).1

/--
(A ⊗ I + I ⊗ B)(ψ ⊗ χ) = Aψ ⊗ χ + ψ ⊗ Bχ for ψ ∈ Dom(A) and χ ∈ Dom(B).

Blueprint: lmm:hall-19.15-tmul
-/
theorem tensorSum_apply_tmul (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (ψ : A.domain)
    (χ : B.domain) :
    tensorSum hA hB ⟨tmul (ψ : H₁) (χ : H₂), tmul_mem_tensorSum_domain hA hB ψ.2 χ.2⟩ =
      tmul (A ψ) (χ : H₂) + tmul (ψ : H₁) (B χ) :=
  ((exists_generator_eq_iff _ _ _).2
    (tendsto_generatorQuotient_tensorExpGroup_tmul hA hB ψ χ)).2

end Stone
end Spectral
end Hilbert6
