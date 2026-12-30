/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.Operators.Modular.Passive

/-!
# Takesaki's theorem for an invariant subalgebra with a cyclic vector

Let `M` be a von Neumann algebra on `H` with a cyclic and separating vector `Ω`, and `N ⊆ M` a
von Neumann algebra with `NΩ` dense and `Δ_M^{it} N Δ_M^{-it} ⊆ N` for every real `t`. Then
`N = M` (`eq_of_modularUnitaryGroup_invariant`).

The proof shows that the closures of the linearized Tomita pre-operators of `(N, Ω)` and
`(M, Ω)` are equal (`linearizedTomitaPre_closure_eq_of_invariant`), because `NΩ` is a core for
`Δ_M^{1/2}` (`hasCore_modularOperatorSqrt_of_invariant`). The modular objects are functions of
that closure (`modular_objects_of_closure_eq`, `modularConjugation_eq_of_closure_eq`), so `N` and
`M` have the same modular conjugation, and Tomita's theorem gives `N' = M'`
(`centralizer_eq_of_invariant`). No KMS condition and no conditional expectation is used.

Conventions:
* The modular objects are formed with an antiunitary involution `C`, as in
  `Hilbert6.Operators.Modular.Modular`.
* `U[t]` is `Δ_M^{it}` as a bounded operator, for the binders `hM hΩ C hC` in scope, and
  `Δ_M^{it} x Δ_M^{-it}` is written `U[t] ∘L x ∘L U[-t]`, as in `tomita_theorem`.
* `ρ[hA]` is `e^{-A/2} = ρ(A)` for `ρ(λ) = e^{-λ/2}`, as in
  `Hilbert6.Operators.Modular.TakesakiUniqueness`.
* `K = n(log Δ)` with `n(λ) = -λ` is written as the functional calculus of `log Δ` at
  `λ ↦ -λ`.
-/

namespace Hilbert6.Modular

open scoped InnerProductSpace
open Hilbert6.Spectral.Unbounded Hilbert6.Spectral.Stone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option hygiene false in
/-- `Δ_M^{it}` as a bounded operator, for the binders `hM hΩ C hC` in scope. -/
local notation "U[" t "]" =>
  (modularUnitaryGroup hM hΩ C hC t).toLinearIsometry.toContinuousLinearMap

/-- The operator `e^{-A/2} = ρ(A)`, with `ρ(λ) = e^{-λ/2}`. -/
local notation "ρ[" hA "]" =>
  functionalCalculus hA fun x : ℝ => ((Real.exp (-x / 2) : ℝ) : ℂ)

/-! ### The subalgebra and its Tomita operator -/

/-- If `M` is a set of operators with `Ω` cyclic and separating and `N ⊆ M` is a set of operators
with `NΩ` dense, then `M' ⊆ N'` and `Ω` is cyclic and separating for `N`.

Blueprint: lmm:invariant-subalgebra-cyclic-separating -/
theorem isCyclicSeparatingVector_of_subset_of_dense {M N : Set (H →L[ℂ] H)} {Ω : H}
    (hΩ : IsCyclicSeparatingVector M Ω) (hNM : N ⊆ M) (hNΩ : Dense ((fun x => x Ω) '' N)) :
    Set.centralizer M ⊆ Set.centralizer N ∧ IsCyclicSeparatingVector N Ω := by
  sorry

/-- Let `M` be a von Neumann algebra with `Ω` cyclic and separating, `N ⊆ M` a set of operators
and `C` an antiunitary operator. Then the linearized Tomita pre-operator of `(M, Ω)` extends that
of `(N, Ω)`, `S'_{0,N} ≤ S'_{0,M}`, and so do their closures, `S_N' ≤ S_M'`.

Blueprint: lmm:invariant-subalgebra-tomita-le -/
theorem linearizedTomitaPre_le_of_subset {M N : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hNM : N ⊆ M) :
    linearizedTomitaPre N Ω C ≤ linearizedTomitaPre M Ω C ∧
      (linearizedTomitaPre N Ω C).closure ≤ (linearizedTomitaPre M Ω C).closure := by
  sorry

/-- For von Neumann algebras `N ⊆ M` with `Ω` cyclic and separating for both and `x ∈ N`, the
vector `xΩ` lies in `Dom Δ_M^{1/2} ∩ Dom S_N'` and `‖Δ_M^{1/2} xΩ‖ = ‖x* Ω‖ = ‖S_N' xΩ‖`.

Blueprint: lmm:invariant-subalgebra-norm-identity -/
theorem norm_modularOperatorSqrt_eq_norm_closure_of_mem {M N : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hN : IsVonNeumannSet N) (hΩN : IsCyclicSeparatingVector N Ω)
    (hNM : N ⊆ M) {x : H →L[ℂ] H} (hx : x ∈ N) :
    ∃ (h₁ : x Ω ∈ (modularOperatorSqrt hM hΩ C hC).domain)
      (h₂ : x Ω ∈ (linearizedTomitaPre N Ω C).closure.domain),
      ‖modularOperatorSqrt hM hΩ C hC ⟨x Ω, h₁⟩‖ = ‖star x Ω‖ ∧
        ‖star x Ω‖ = ‖(linearizedTomitaPre N Ω C).closure ⟨x Ω, h₂⟩‖ := by
  sorry

/-- If `N` is a set of operators with `Δ_M^{it} N Δ_M^{-it} ⊆ N` for every real `t`, then
`Δ_M^{it} xΩ ∈ NΩ` for every `x ∈ N` and every real `t`.

Blueprint: lmm:invariant-subalgebra-vectors-invariant -/
theorem modularUnitaryGroup_apply_mem_image_of_invariant {M N : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hinv : ∀ t : ℝ, ∀ x ∈ N, U[t] ∘L x ∘L U[-t] ∈ N) :
    ∀ t : ℝ, ∀ x ∈ N, modularUnitaryGroup hM hΩ C hC t (x Ω) ∈ (fun y => y Ω) '' N := by
  sorry

/-! ### `Δ^{1/2}` and `Δ^{it}` through `K = -log Δ` -/

/-- With `L = log Δ` and `K = n(L)`, `n(λ) = -λ`, the operator `K` is self-adjoint and
`ρ(K) = e^{-K/2} = Δ^{1/2}`, including domains, for `ρ(λ) = e^{-λ/2}`.

Blueprint: lmm:modular-sqrt-exp-half -/
theorem modularOperatorSqrt_eq_expHalf_neg_log {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) :
    ∃ hK : IsSelfAdjoint (functionalCalculus (isSelfAdjoint_modularOperator_log hM hΩ C hC)
        fun x : ℝ => ((-x : ℝ) : ℂ)),
      ρ[hK] = modularOperatorSqrt hM hΩ C hC := by
  sorry

/-- With `K = n(log Δ)`, `n(λ) = -λ`, the self-adjoint operator of
`modularOperatorSqrt_eq_expHalf_neg_log`, `e^{itK} = Δ^{-it}` for every real `t`.

Blueprint: lmm:modular-unitary-group-neg-log -/
theorem expUnitary_neg_log_eq_modularUnitaryGroup {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x)
    (hK : IsSelfAdjoint (functionalCalculus (isSelfAdjoint_modularOperator_log hM hΩ C hC)
      fun x : ℝ => ((-x : ℝ) : ℂ))) (t : ℝ) :
    expUnitary hK t = modularUnitaryGroup hM hΩ C hC (-t) := by
  sorry

/-! ### The core and the equality of closures -/

/-- If `N ⊆ M` are von Neumann algebras, `Ω` is cyclic and separating for `M`, `NΩ` is dense and
`Δ_M^{it} N Δ_M^{-it} ⊆ N` for every real `t`, then the subspace `NΩ` is a core for `Δ_M^{1/2}`.

Blueprint: lmm:invariant-subalgebra-core -/
theorem hasCore_modularOperatorSqrt_of_invariant {M N : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hN : IsVonNeumannSet N) (hNM : N ⊆ M)
    (hNΩ : Dense ((fun x => x Ω) '' N)) (hinv : ∀ t : ℝ, ∀ x ∈ N, U[t] ∘L x ∘L U[-t] ∈ N) :
    (modularOperatorSqrt hM hΩ C hC).HasCore (tomitaPreDomain N Ω) := by
  sorry

/-- If `N ⊆ M` are von Neumann algebras, `Ω` is cyclic and separating for `M`, `NΩ` is dense and
`Δ_M^{it} N Δ_M^{-it} ⊆ N` for every real `t`, then the closures of the linearized Tomita
pre-operators of `(N, Ω)` and `(M, Ω)` are equal, `S_N' = S_M'`, including domains.

Blueprint: lmm:invariant-subalgebra-closure-eq -/
theorem linearizedTomitaPre_closure_eq_of_invariant {M N : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hN : IsVonNeumannSet N) (hNM : N ⊆ M)
    (hNΩ : Dense ((fun x => x Ω) '' N)) (hinv : ∀ t : ℝ, ∀ x ∈ N, U[t] ∘L x ∘L U[-t] ∈ N) :
    (linearizedTomitaPre N Ω C).closure = (linearizedTomitaPre M Ω C).closure := by
  sorry

/-! ### Modular objects of equal closures -/

/-- For von Neumann algebras `M₁` and `M₂` with `Ω` cyclic and separating for both, if the
closures of their linearized Tomita pre-operators, formed with `C`, are equal, `S₁' = S₂'`, then
their Tomita operators are equal, `S₁ = S₂` (as graphs, so including domains), and
`Δ₁^{1/2} = Δ₂^{1/2}`, including domains.

Blueprint: lmm:modular-objects-of-closure -/
theorem modular_objects_of_closure_eq {M₁ M₂ : Set (H →L[ℂ] H)} {Ω : H}
    (hM₁ : IsVonNeumannSet M₁) (hΩ₁ : IsCyclicSeparatingVector M₁ Ω)
    (hM₂ : IsVonNeumannSet M₂) (hΩ₂ : IsCyclicSeparatingVector M₂ Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x)
    (heq : (linearizedTomitaPre M₁ Ω C).closure = (linearizedTomitaPre M₂ Ω C).closure) :
    Set.range (fun x : (linearizedTomitaPre M₁ Ω C).closure.domain =>
        ((x : H), tomitaOperator M₁ Ω C x)) =
      Set.range (fun x : (linearizedTomitaPre M₂ Ω C).closure.domain =>
        ((x : H), tomitaOperator M₂ Ω C x)) ∧
      modularOperatorSqrt hM₁ hΩ₁ C hC = modularOperatorSqrt hM₂ hΩ₂ C hC := by
  sorry

/-- For von Neumann algebras `M₁` and `M₂` with `Ω` cyclic and separating for both, if the
closures of their linearized Tomita pre-operators, formed with `C`, are equal, `S₁' = S₂'`, then
their modular conjugations are equal, `J₁ = J₂`.

Blueprint: lmm:modular-conjugation-of-closure -/
theorem modularConjugation_eq_of_closure_eq {M₁ M₂ : Set (H →L[ℂ] H)} {Ω : H}
    (hM₁ : IsVonNeumannSet M₁) (hΩ₁ : IsCyclicSeparatingVector M₁ Ω)
    (hM₂ : IsVonNeumannSet M₂) (hΩ₂ : IsCyclicSeparatingVector M₂ Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x)
    (heq : (linearizedTomitaPre M₁ Ω C).closure = (linearizedTomitaPre M₂ Ω C).closure) :
    ∀ x : H, modularConjugation hM₁ hΩ₁ C hC x = modularConjugation hM₂ hΩ₂ C hC x := by
  sorry

/-! ### Takesaki's theorem, cyclic case -/

/-- If `N ⊆ M` are von Neumann algebras, `Ω` is cyclic and separating for `M`, `NΩ` is dense and
`Δ_M^{it} N Δ_M^{-it} ⊆ N` for every real `t`, then `N' = M'`.

Blueprint: lmm:invariant-subalgebra-commutant-eq -/
theorem centralizer_eq_of_invariant {M N : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hN : IsVonNeumannSet N) (hNM : N ⊆ M)
    (hNΩ : Dense ((fun x => x Ω) '' N)) (hinv : ∀ t : ℝ, ∀ x ∈ N, U[t] ∘L x ∘L U[-t] ∈ N) :
    Set.centralizer N = Set.centralizer M := by
  sorry

/-- **Takesaki's theorem for an invariant subalgebra with a cyclic vector.** Let `M` be a von
Neumann algebra with a cyclic and separating vector `Ω` and modular unitary group `Δ_M^{it}`,
formed with an antiunitary involution `C`. If `N ⊆ M` is a von Neumann algebra with `NΩ` dense
and `Δ_M^{it} N Δ_M^{-it} ⊆ N` for every real `t`, then `N = M`.

This is the case of a cyclic vector for `N` of Takesaki's theorem on conditional expectations;
the general theorem is not stated.

Blueprint: thrm:takesaki-invariant-subalgebra -/
theorem eq_of_modularUnitaryGroup_invariant {M N : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hN : IsVonNeumannSet N) (hNM : N ⊆ M)
    (hNΩ : Dense ((fun x => x Ω) '' N)) (hinv : ∀ t : ℝ, ∀ x ∈ N, U[t] ∘L x ∘L U[-t] ∈ N) :
    N = M := by
  sorry

end Hilbert6.Modular
