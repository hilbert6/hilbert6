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

omit [CompleteSpace H] in
/-- If `M` is a set of operators with `Ω` cyclic and separating and `N ⊆ M` is a set of operators
with `NΩ` dense, then `M' ⊆ N'` and `Ω` is cyclic and separating for `N`.

Blueprint: lmm:invariant-subalgebra-cyclic-separating -/
theorem isCyclicSeparatingVector_of_subset_of_dense {M N : Set (H →L[ℂ] H)} {Ω : H}
    (hΩ : IsCyclicSeparatingVector M Ω) (hNM : N ⊆ M) (hNΩ : Dense ((fun x => x Ω) '' N)) :
    Set.centralizer M ⊆ Set.centralizer N ∧ IsCyclicSeparatingVector N Ω :=
  ⟨Set.centralizer_subset hNM, hNΩ, hΩ.2.mono (Set.image_mono (Set.centralizer_subset hNM))⟩

/-- Let `M` be a von Neumann algebra with `Ω` cyclic and separating, `N ⊆ M` a set of operators
and `C` an antiunitary operator. Then the linearized Tomita pre-operator of `(M, Ω)` extends that
of `(N, Ω)`, `S'_{0,N} ≤ S'_{0,M}`, and so do their closures, `S_N' ≤ S_M'`.

Blueprint: lmm:invariant-subalgebra-tomita-le -/
theorem linearizedTomitaPre_le_of_subset {M N : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hNM : N ⊆ M) :
    linearizedTomitaPre N Ω C ≤ linearizedTomitaPre M Ω C ∧
      (linearizedTomitaPre N Ω C).closure ≤ (linearizedTomitaPre M Ω C).closure := by
  set f := (ContinuousLinearMap.apply ℂ H Ω).toLinearMap.prod
    (C.toLinearEquiv.toLinearMap.comp ((ContinuousLinearMap.apply ℂ H Ω).toLinearMap.comp
      (starLinearEquiv ℂ (A := H →L[ℂ] H)).toLinearMap))
  have hle : (Submodule.span ℂ N).map f ≤ (Submodule.span ℂ M).map f :=
    Submodule.map_mono (Submodule.span_mono hNM)
  have hg : ∀ (p : H × H) (_ : p ∈ (Submodule.span ℂ M).map f) (_ : p.1 = 0), p.2 = 0 := by
    rintro _ ⟨a, ha, rfl⟩ h
    have ha' : a ∈ M := span_eq_of_isVonNeumannSet hM ▸ ha
    change C (star a Ω) = 0
    rw [(isSeparatingVector_of_isCyclicSeparatingVector hΩ).1 a ha' h, star_zero,
      zero_apply, map_zero]
  have h1 : linearizedTomitaPre N Ω C ≤ linearizedTomitaPre M Ω C := by
    refine LinearPMap.le_of_le_graph ?_
    rw [linearizedTomitaPre, linearizedTomitaPre, Submodule.toLinearPMap_graph_eq _ hg,
      Submodule.toLinearPMap_graph_eq _ fun p hp => hg p (hle hp)]
    exact hle
  exact ⟨h1, (linearizedTomitaPre_isClosable hM hΩ C).closure_mono h1⟩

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
  obtain ⟨h₁, e⟩ := modularOperatorSqrt_apply_of_mem hM hΩ C hC (hNM hx)
  have hxD : x Ω ∈ tomitaPreDomain N Ω := Submodule.mem_map_of_mem (Submodule.subset_span hx)
  have hpre : x Ω ∈ (linearizedTomitaPre N Ω C).domain := by
    rw [linearizedTomitaPre_domain]; exact hxD
  have hle := LinearPMap.le_closure (linearizedTomitaPre N Ω C)
  refine ⟨h₁, hle.1 hpre, by rw [e, LinearIsometryEquiv.norm_map], ?_⟩
  rw [← hle.2 (x := ⟨x Ω, hpre⟩) rfl, linearizedTomitaPre_apply hN hΩN C ⟨x Ω, hxD⟩,
    LinearIsometryEquiv.norm_map, (tomitaPre_apply hN hΩN).1 x hx]

/-- If `N` is a set of operators with `Δ_M^{it} N Δ_M^{-it} ⊆ N` for every real `t`, then
`Δ_M^{it} xΩ ∈ NΩ` for every `x ∈ N` and every real `t`.

Blueprint: lmm:invariant-subalgebra-vectors-invariant -/
theorem modularUnitaryGroup_apply_mem_image_of_invariant {M N : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hinv : ∀ t : ℝ, ∀ x ∈ N, U[t] ∘L x ∘L U[-t] ∈ N) :
    ∀ t : ℝ, ∀ x ∈ N, modularUnitaryGroup hM hΩ C hC t (x Ω) ∈ (fun y => y Ω) '' N :=
  fun t x hx => ⟨_, hinv t x hx, by
    simp [modularUnitaryGroup_apply_self hM hΩ C hC (-t)]⟩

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
  obtain ⟨hK, -, hcomp⟩ := functionalCalculus_functionalCalculus
    (isSelfAdjoint_modularOperator_log hM hΩ C hC) (f := fun x : ℝ => -x) measurable_neg
  refine ⟨hK, (hcomp _ (by fun_prop)).trans ?_⟩
  rw [modularOperatorSqrt_eq_functionalCalculus_log hM hΩ C hC]
  congr 1
  funext x
  simp [neg_div]

/-- With `K = n(log Δ)`, `n(λ) = -λ`, the self-adjoint operator of
`modularOperatorSqrt_eq_expHalf_neg_log`, `e^{itK} = Δ^{-it}` for every real `t`.

Blueprint: lmm:modular-unitary-group-neg-log -/
theorem expUnitary_neg_log_eq_modularUnitaryGroup {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x)
    (hK : IsSelfAdjoint (functionalCalculus (isSelfAdjoint_modularOperator_log hM hΩ C hC)
      fun x : ℝ => ((-x : ℝ) : ℂ))) (t : ℝ) :
    expUnitary hK t = modularUnitaryGroup hM hΩ C hC (-t) := by
  obtain ⟨_, -, hcomp⟩ := functionalCalculus_functionalCalculus
    (isSelfAdjoint_modularOperator_log hM hΩ C hC) (f := fun x : ℝ => -x) measurable_neg
  have hf : expFun t ∘ (fun x : ℝ => -x) = expFun (-t) := funext fun x => by
    simp [expFun]
  have e := (functionalCalculus_expFun hK t).symm.trans
    (((hcomp _ (by unfold expFun; fun_prop)).trans (by rw [hf])).trans
      (functionalCalculus_expFun (isSelfAdjoint_modularOperator_log hM hΩ C hC) (-t)))
  obtain ⟨-, hext⟩ := LinearPMap.ext_iff.mp e
  ext ψ
  exact @hext ψ Submodule.mem_top Submodule.mem_top

/-! ### The core and the equality of closures -/

/-- If `N ⊆ M` are von Neumann algebras, `Ω` is cyclic and separating for `M`, `NΩ` is dense and
`Δ_M^{it} N Δ_M^{-it} ⊆ N` for every real `t`, then the subspace `NΩ` is a core for `Δ_M^{1/2}`.

Blueprint: lmm:invariant-subalgebra-core -/
theorem hasCore_modularOperatorSqrt_of_invariant {M N : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hN : IsVonNeumannSet N) (hNM : N ⊆ M)
    (hNΩ : Dense ((fun x => x Ω) '' N)) (hinv : ∀ t : ℝ, ∀ x ∈ N, U[t] ∘L x ∘L U[-t] ∈ N) :
    (modularOperatorSqrt hM hΩ C hC).HasCore (tomitaPreDomain N Ω) := by
  have hΩN := (isCyclicSeparatingVector_of_subset_of_dense hΩ hNM hNΩ).2
  have hset : (tomitaPreDomain N Ω : Set H) = (fun x => x Ω) '' N := by
    rw [tomitaPreDomain, Submodule.map_coe, span_eq_of_isVonNeumannSet hN]
    rfl
  obtain ⟨hK, e⟩ := modularOperatorSqrt_eq_expHalf_neg_log hM hΩ C hC
  have hD : tomitaPreDomain N Ω ≤ ρ[hK].domain := by
    intro v hv
    rw [← SetLike.mem_coe, hset] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    rw [e]
    exact (norm_modularOperatorSqrt_eq_norm_closure_of_mem hM hΩ C hC hN hΩN hNM hx).1
  have hinv' : ∀ t : ℝ, ∀ η ∈ tomitaPreDomain N Ω, expUnitary hK t η ∈ tomitaPreDomain N Ω := by
    intro t η hη
    rw [← SetLike.mem_coe, hset] at hη ⊢
    obtain ⟨x, hx, rfl⟩ := hη
    rw [expUnitary_neg_log_eq_modularUnitaryGroup hM hΩ C hC hK t]
    exact modularUnitaryGroup_apply_mem_image_of_invariant hM hΩ C hC hinv (-t) x hx
  exact e ▸ hasCore_expHalf_of_invariant hK hD (hset ▸ hNΩ) hinv'

/-- If `N ⊆ M` are von Neumann algebras, `Ω` is cyclic and separating for `M`, `NΩ` is dense and
`Δ_M^{it} N Δ_M^{-it} ⊆ N` for every real `t`, then the closures of the linearized Tomita
pre-operators of `(N, Ω)` and `(M, Ω)` are equal, `S_N' = S_M'`, including domains.

Blueprint: lmm:invariant-subalgebra-closure-eq -/
theorem linearizedTomitaPre_closure_eq_of_invariant {M N : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hN : IsVonNeumannSet N) (hNM : N ⊆ M)
    (hNΩ : Dense ((fun x => x Ω) '' N)) (hinv : ∀ t : ℝ, ∀ x ∈ N, U[t] ∘L x ∘L U[-t] ∈ N) :
    (linearizedTomitaPre N Ω C).closure = (linearizedTomitaPre M Ω C).closure := by
  have hΩN := (isCyclicSeparatingVector_of_subset_of_dense hΩ hNM hNΩ).2
  have hA : (modularOperatorSqrt hM hΩ C hC).IsClosed := (absoluteValue_closed _ _).2.2.1
  have hDB : tomitaPreDomain N Ω ≤ (linearizedTomitaPre N Ω C).closure.domain := by
    rw [← linearizedTomitaPre_domain]; exact (LinearPMap.le_closure _).1
  obtain ⟨hdom, -⟩ := domain_le_of_hasCore_norm_eq hA
    (linearizedTomita_closure_properties hN hΩN C hC).1
    (hasCore_modularOperatorSqrt_of_invariant hM hΩ C hC hN hNM hNΩ hinv) hDB
    fun ψ hψA hψB hψ => by
      obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hψ
      have ha' : a ∈ N := span_eq_of_isVonNeumannSet hN ▸ ha
      obtain ⟨h₁, h₂, e₁, e₂⟩ :=
        norm_modularOperatorSqrt_eq_norm_closure_of_mem hM hΩ C hC hN hΩN hNM ha'
      exact e₁.trans e₂
  have hle := (linearizedTomitaPre_le_of_subset hM hΩ C hNM).2
  refine LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 ?_)
  rw [← (modularOperator_properties hM hΩ C hC).2.2.2.2.1]
  exact hdom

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
  have key : ∀ (A B : H →ₗ.[ℂ] H) (hA : HasDenseDomain A) (hAc : A.IsClosed)
      (hB : HasDenseDomain B) (hBc : B.IsClosed), A = B →
      absoluteValue A hA hAc = absoluteValue B hB hBc := by
    rintro A _ _ _ _ _ rfl; rfl
  refine ⟨?_, key _ _ _ _ _ _ heq⟩
  simp only [tomitaOperator]
  rw [heq]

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
  obtain ⟨hdom, hcl⟩ := LinearPMap.ext_iff.mp heq
  obtain ⟨-, hsq⟩ := LinearPMap.ext_iff.mp
    (modular_objects_of_closure_eq hM₁ hΩ₁ hM₂ hΩ₂ C hC heq).2
  obtain ⟨hdom₁, hJ₁⟩ := tomitaOperator_eq_modularConjugation_sqrt hM₁ hΩ₁ C hC
  refine eq_modularConjugation_of_continuous hM₂ hΩ₂ C hC (modularConjugation hM₁ hΩ₁ C hC)
    (modularConjugation hM₁ hΩ₁ C hC).continuous fun ψ h₁ h₂ => ?_
  have h₁' : ψ ∈ (linearizedTomitaPre M₁ Ω C).closure.domain := hdom ▸ h₁
  rw [← hsq (hf := hdom₁ ▸ h₁'), ← hJ₁ ψ h₁' (hdom₁ ▸ h₁')]
  exact congrArg C (hcl (hf := h₁') (hg := h₁))

/-! ### Takesaki's theorem, cyclic case -/

/-- If `N ⊆ M` are von Neumann algebras, `Ω` is cyclic and separating for `M`, `NΩ` is dense and
`Δ_M^{it} N Δ_M^{-it} ⊆ N` for every real `t`, then `N' = M'`.

Blueprint: lmm:invariant-subalgebra-commutant-eq -/
theorem centralizer_eq_of_invariant {M N : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hN : IsVonNeumannSet N) (hNM : N ⊆ M)
    (hNΩ : Dense ((fun x => x Ω) '' N)) (hinv : ∀ t : ℝ, ∀ x ∈ N, U[t] ∘L x ∘L U[-t] ∈ N) :
    Set.centralizer N = Set.centralizer M := by
  obtain ⟨hMN, hΩN⟩ := isCyclicSeparatingVector_of_subset_of_dense hΩ hNM hNΩ
  have hJ := modularConjugation_eq_of_closure_eq hN hΩN hM hΩ C hC
    (linearizedTomitaPre_closure_eq_of_invariant hM hΩ C hC hN hNM hNΩ hinv)
  refine le_antisymm ?_ hMN
  rw [← (tomita_theorem hN hΩN C hC).1, ← (tomita_theorem hM hΩ C hC).1]
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨x, hNM hx, ContinuousLinearMap.ext fun ψ => ?_⟩
  simp only [(modularConjugationConj_apply hN hΩN C hC x).1,
    (modularConjugationConj_apply hM hΩ C hC x).1, hJ]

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
  rw [← hN.2, centralizer_eq_of_invariant hM hΩ C hC hN hNM hNΩ hinv, hM.2]

end Hilbert6.Modular
