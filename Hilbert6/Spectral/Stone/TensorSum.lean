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
  sorry

/--
U_{A,B}(t) = e^{itA} ⊗ e^{itB} is strongly continuous.

Blueprint: lmm:tensor-exp-strongly-continuous
-/
theorem isStronglyContinuous_tensorExpGroup (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    IsStronglyContinuous (tensorExpGroup hA hB) := by
  sorry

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
    IsSelfAdjoint (tensorSum hA hB) := by
  sorry

/--
A ⊗ I + I ⊗ B is densely defined.

Blueprint: lmm:hall-19.15-self-adjoint
-/
theorem hasDenseDomain_tensorSum (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    HasDenseDomain (tensorSum hA hB) := by
  sorry

/--
e^{it(A ⊗ I + I ⊗ B)} = e^{itA} ⊗ e^{itB} for every real t.

Blueprint: lmm:hall-19.15-self-adjoint
-/
theorem expUnitary_tensorSum (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (t : ℝ) :
    expUnitary (isSelfAdjoint_tensorSum hA hB) t = tensorExpGroup hA hB t := by
  sorry

/--
The difference quotient of U_{A,B} at an elementary tensor: for t ≠ 0, with
q_A(t) = (1/i)(e^{itA}ψ − ψ)/t and q_B(t) = (1/i)(e^{itB}χ − χ)/t,
(1/i)(U_{A,B}(t)(ψ ⊗ χ) − ψ ⊗ χ)/t = q_A(t) ⊗ e^{itB}χ + ψ ⊗ q_B(t).

Blueprint: lmm:tensor-exp-group-quotient
-/
theorem generatorQuotient_tensorExpGroup_tmul (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (ψ : H₁) (χ : H₂) {t : ℝ} (ht : t ≠ 0) :
    generatorQuotient (tensorExpGroup hA hB) (tmul ψ χ) t =
      tmul (generatorQuotient (expUnitary hA) ψ t) (expUnitary hB t χ) +
        tmul ψ (generatorQuotient (expUnitary hB) χ t) := by
  sorry

/--
For ψ ∈ Dom(A) and χ ∈ Dom(B), the elementary tensor ψ ⊗ χ lies in Dom(A ⊗ I + I ⊗ B).

Blueprint: lmm:hall-19.15-tmul
-/
theorem tmul_mem_tensorSum_domain (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {ψ : H₁}
    (hψ : ψ ∈ A.domain) {χ : H₂} (hχ : χ ∈ B.domain) :
    tmul ψ χ ∈ (tensorSum hA hB).domain := by
  sorry

/--
(A ⊗ I + I ⊗ B)(ψ ⊗ χ) = Aψ ⊗ χ + ψ ⊗ Bχ for ψ ∈ Dom(A) and χ ∈ Dom(B).

Blueprint: lmm:hall-19.15-tmul
-/
theorem tensorSum_apply_tmul (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (ψ : A.domain)
    (χ : B.domain) :
    tensorSum hA hB ⟨tmul (ψ : H₁) (χ : H₂), tmul_mem_tensorSum_domain hA hB ψ.2 χ.2⟩ =
      tmul (A ψ) (χ : H₂) + tmul (ψ : H₁) (B χ) := by
  sorry

end Stone
end Spectral
end Hilbert6
