/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.Operators.Modular.TakesakiKMS
import Hilbert6.Analysis.GaussianStrip

/-!
# Takesaki's uniqueness theorem

For a von Neumann algebra `M` with a cyclic and separating unit vector `Ω`, the vector state
`ω_Ω` is a KMS state at inverse temperature `1` for the reversed modular flow `t ↦ σ_{-t}`
(`isKMSState_modularAutomorphism`). This file states the converse: a one-parameter group of
`*`-automorphisms `α` of the modular algebra, not assumed continuous, for which `ω_Ω` is
`(α, 1)`-KMS, is the reversed modular flow (`eq_modularAutomorphism_of_isKMSState`).

The route implements `α` by a unitary group `V(t)` (`kmsUnitaryGroup`), writes `V(t) = e^{itK}`
by Stone's theorem, shows `‖e^{-K/2} bΩ‖ = ‖Δ^{1/2} bΩ‖` for `b ∈ M` with the Gaussian smoothing
of `Hilbert6.Analysis.GaussianStrip`, and concludes `e^{-K/2} = Δ^{1/2}` because `MΩ` is a core
for both operators.

## Main definitions

* `Hilbert6.Modular.kmsUnitaryGroup`: the unitary group `V(t)` implementing a KMS flow on `MΩ`.

## Notation

* `ρ[hA]` is `e^{-A/2} = ρ(A)` for `ρ(λ) = e^{-λ/2}`, a functional calculus of `A`.
* `γ[hA, b]` is the bounded operator `γ_b(A)` for the Gaussian damping `γ_b`, written as the
  bounded integral of `γ_b` against the spectral measure of `A`.
* `V[t]` is `kmsUnitaryGroup hM hΩ hΩ1 hα hKMS t`, for the binders in scope.

The generator of `V` is written `K` (the blueprint's `H`), since `H` is the Hilbert space.
-/

namespace Hilbert6

open scoped InnerProductSpace
open MeasureTheory Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The operator `e^{-A/2} = ρ(A)`, with `ρ(λ) = e^{-λ/2}`. -/
local notation "ρ[" hA "]" =>
  Spectral.Unbounded.functionalCalculus hA fun x : ℝ => ((Real.exp (-x / 2) : ℝ) : ℂ)

/-- The bounded operator `γ_b(A)`, the bounded integral of the Gaussian damping `γ_b`. -/
local notation "γ[" hA ", " b "]" =>
  Spectral.ProjectionValuedMeasure.integral (Spectral.Unbounded.spectralMeasure hA)
    fun x : ℝ => ((gaussianDamping b x : ℝ) : ℂ)

namespace Spectral.Unbounded

open Hilbert6.Spectral.Stone

variable {A : H →ₗ.[ℂ] H}

/-! ### Functional calculus and cores -/

/-- For a measurable `f : ℝ → ℝ` with `f ≥ 0`, `f(A)` is a positive self-adjoint operator.

Blueprint: lmm:fc-nonneg-positive -/
theorem isPositive_functionalCalculus_of_nonneg (hA : IsSelfAdjoint A) {f : ℝ → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) :
    IsPositive (functionalCalculus hA fun x => (f x : ℂ)) ∧
      IsSelfAdjoint (functionalCalculus hA fun x => (f x : ℂ)) := by
  sorry

/-- For measurable `f`, bounded measurable `g` and `ψ ∈ W_f`, `g(A)ψ ∈ W_f` and
`f(A) g(A) ψ = g(A) f(A) ψ`; here `g(A)` is the bounded integral of `g`.

Blueprint: lmm:fc-bounded-commutes -/
theorem functionalCalculus_integral_apply_comm (hA : IsSelfAdjoint A) {f g : ℝ → ℂ}
    (hf : Measurable f) (hg : g ∈ BddMeasurable ℝ) {ψ : H}
    (hψ : ψ ∈ (functionalCalculus hA f).domain) :
    ∃ h : (spectralMeasure hA).integral g ψ ∈ (functionalCalculus hA f).domain,
      functionalCalculus hA f ⟨_, h⟩ =
        (spectralMeasure hA).integral g (functionalCalculus hA f ⟨ψ, hψ⟩) := by
  sorry

/-- For `b > 0` and every `ψ`, `t ↦ k_b(t) e^{itA}ψ` is Bochner integrable, and
`ψ ↦ ∫ k_b(t) e^{itA}ψ dt` is a linear map `T_b` of `H`.

Blueprint: lmm:gaussian-average-linear -/
theorem integrable_gaussianKernel_smul_expUnitary (hA : IsSelfAdjoint A) {b : ℝ} (hb : 0 < b) :
    (∀ ψ : H, Integrable fun t : ℝ => gaussianKernel b t • expUnitary hA t ψ) ∧
      ∃ T : H →ₗ[ℂ] H, ∀ ψ : H, T ψ = ∫ t : ℝ, gaussianKernel b t • expUnitary hA t ψ := by
  sorry

/-- For `b > 0`, `⟪ψ, T_b ψ⟫ = ∫ γ_b dμ^A_ψ = ⟪ψ, γ_b(A) ψ⟫`.

Blueprint: lmm:gaussian-average-quadratic-form -/
theorem inner_integral_gaussianKernel_smul_expUnitary (hA : IsSelfAdjoint A) {b : ℝ}
    (hb : 0 < b) (ψ : H) :
    ⟪ψ, ∫ t : ℝ, gaussianKernel b t • expUnitary hA t ψ⟫_ℂ =
        ∫ x, ((gaussianDamping b x : ℝ) : ℂ) ∂(spectralMeasure hA).assoc ψ ∧
      ∫ x, ((gaussianDamping b x : ℝ) : ℂ) ∂(spectralMeasure hA).assoc ψ =
        ⟪ψ, γ[hA, b] ψ⟫_ℂ := by
  sorry

/-- For `b > 0`, the Gaussian average of the unitary group is `γ_b(A)`:
`∫ k_b(t) e^{itA}ψ dt = γ_b(A)ψ`.

Blueprint: lmm:gaussian-average-fc -/
theorem integral_gaussianKernel_smul_expUnitary (hA : IsSelfAdjoint A) {b : ℝ} (hb : 0 < b)
    (ψ : H) :
    ∫ t : ℝ, gaussianKernel b t • expUnitary hA t ψ = γ[hA, b] ψ := by
  sorry

/-- Let `D ⊆ Dom(e^{-A/2})` be a subspace invariant under every `e^{itA}`. For `η ∈ D` and
`b > 0`, `γ_b(A)η ∈ Dom(e^{-A/2})` and `(γ_b(A)η, e^{-A/2}γ_b(A)η)` lies in the closure of the
graph of `e^{-A/2}` restricted to `D`.

Blueprint: lmm:gaussian-average-graph-closure -/
theorem gaussianDamping_mem_closure_graph (hA : IsSelfAdjoint A) {D : Submodule ℂ H}
    (hD : D ≤ ρ[hA].domain) (hinv : ∀ t : ℝ, ∀ η ∈ D, expUnitary hA t η ∈ D) {b : ℝ}
    (hb : 0 < b) {η : H} (hη : η ∈ D) :
    ∃ h : γ[hA, b] η ∈ ρ[hA].domain,
      (γ[hA, b] η, ρ[hA] ⟨_, h⟩) ∈ closure ((ρ[hA].domRestrict D).graph : Set (H × H)) := by
  sorry

/-- For `b > 0`, `ρ γ_b` is bounded and measurable, and `e^{-A/2} γ_b(A) = (ρ γ_b)(A)`, a
bounded operator defined on all of `H`.

Blueprint: lmm:gaussian-damped-exp-half-bounded -/
theorem pmapMul_expHalf_gaussianDamping (hA : IsSelfAdjoint A) {b : ℝ} (hb : 0 < b) :
    (fun x : ℝ => ((Real.exp (-x / 2) * gaussianDamping b x : ℝ) : ℂ)) ∈ BddMeasurable ℝ ∧
      pmapMul ρ[hA] (functionalCalculus hA fun x : ℝ => ((gaussianDamping b x : ℝ) : ℂ)) =
        (((spectralMeasure hA).integral
          fun x : ℝ => ((Real.exp (-x / 2) * gaussianDamping b x : ℝ) : ℂ) : H →L[ℂ] H) :
            H →ₗ[ℂ] H).toPMap ⊤ := by
  sorry

/-- Let `D ⊆ Dom(e^{-A/2})` be a dense subspace invariant under every `e^{itA}`. For
`χ ∈ Dom(e^{-A/2})` and `b > 0`, `γ_b(A)χ ∈ Dom(e^{-A/2})` and `(γ_b(A)χ, e^{-A/2}γ_b(A)χ)` lies
in the closure of the graph of `e^{-A/2}` restricted to `D`.

Blueprint: lmm:gaussian-average-graph-closure-domain -/
theorem gaussianDamping_mem_closure_graph_of_mem_domain (hA : IsSelfAdjoint A)
    {D : Submodule ℂ H} (hD : D ≤ ρ[hA].domain) (hdense : Dense (D : Set H))
    (hinv : ∀ t : ℝ, ∀ η ∈ D, expUnitary hA t η ∈ D) {b : ℝ} (hb : 0 < b) {χ : H}
    (hχ : χ ∈ ρ[hA].domain) :
    ∃ h : γ[hA, b] χ ∈ ρ[hA].domain,
      (γ[hA, b] χ, ρ[hA] ⟨_, h⟩) ∈ closure ((ρ[hA].domRestrict D).graph : Set (H × H)) := by
  sorry

/-- For `χ ∈ Dom(e^{-A/2})`, `γ_n(A)χ → χ` and `e^{-A/2}γ_n(A)χ → e^{-A/2}χ` as `n → ∞`.

Blueprint: lmm:gaussian-average-converges -/
theorem tendsto_gaussianDamping_apply (hA : IsSelfAdjoint A) {χ : H}
    (hχ : χ ∈ ρ[hA].domain) :
    Tendsto (fun n : ℕ => γ[hA, (n : ℝ)] χ) atTop (𝓝 χ) ∧
      ∃ h : ∀ n : ℕ, γ[hA, (n : ℝ)] χ ∈ ρ[hA].domain,
        Tendsto (fun n : ℕ => ρ[hA] ⟨_, h n⟩) atTop (𝓝 (ρ[hA] ⟨χ, hχ⟩)) := by
  sorry

/-- A dense subspace `D ⊆ Dom(e^{-A/2})` invariant under every `e^{itA}` is a core for
`e^{-A/2}`.

Blueprint: lmm:invariant-subspace-core -/
theorem hasCore_expHalf_of_invariant (hA : IsSelfAdjoint A) {D : Submodule ℂ H}
    (hD : D ≤ ρ[hA].domain) (hdense : Dense (D : Set H))
    (hinv : ∀ t : ℝ, ∀ η ∈ D, expUnitary hA t η ∈ D) :
    ρ[hA].HasCore D := by
  sorry

/-- If `Dom P = Dom Q` and `‖Pψ‖ = ‖Qψ‖` on the common domain, then
`⟪Pφ, Pψ⟫ = ⟪Qφ, Qψ⟫` there.

Blueprint: lmm:equal-norms-equal-inner -/
theorem inner_map_eq_of_norm_eq {P Q : H →ₗ.[ℂ] H} (hdom : P.domain = Q.domain)
    (hnorm : ∀ (ψ : H) (hψP : ψ ∈ P.domain) (hψQ : ψ ∈ Q.domain),
      ‖P ⟨ψ, hψP⟩‖ = ‖Q ⟨ψ, hψQ⟩‖)
    (φ ψ : H) (hφP : φ ∈ P.domain) (hφQ : φ ∈ Q.domain) (hψP : ψ ∈ P.domain)
    (hψQ : ψ ∈ Q.domain) :
    ⟪P ⟨φ, hφP⟩, P ⟨ψ, hψP⟩⟫_ℂ = ⟪Q ⟨φ, hφQ⟩, Q ⟨ψ, hψQ⟩⟫_ℂ := by
  sorry

/-- For densely defined `P`, `Q` with `Dom P = Dom Q` and `‖Pψ‖ = ‖Qψ‖` there, `P†P = Q†Q`.

Blueprint: lmm:adjoint-product-equal-norms -/
theorem adjointMulSelf_eq_of_norm_eq {P Q : H →ₗ.[ℂ] H} (hP : HasDenseDomain P)
    (hQ : HasDenseDomain Q) (hdom : P.domain = Q.domain)
    (hnorm : ∀ (ψ : H) (hψP : ψ ∈ P.domain) (hψQ : ψ ∈ Q.domain),
      ‖P ⟨ψ, hψP⟩‖ = ‖Q ⟨ψ, hψQ⟩‖) :
    adjointMulSelf P = adjointMulSelf Q := by
  sorry

/-- Positive self-adjoint operators `P`, `Q` with a common core `D` on which
`‖Pξ‖ = ‖Qξ‖` are equal.

Blueprint: lmm:positive-equal-on-core -/
theorem eq_of_hasCore_norm_eq {P Q : H →ₗ.[ℂ] H} (hPsa : IsSelfAdjoint P) (hPpos : IsPositive P)
    (hQsa : IsSelfAdjoint Q) (hQpos : IsPositive Q) {D : Submodule ℂ H} (hDP : P.HasCore D)
    (hDQ : Q.HasCore D)
    (hnorm : ∀ (ξ : H) (hξP : ξ ∈ P.domain) (hξQ : ξ ∈ Q.domain), ξ ∈ D →
      ‖P ⟨ξ, hξP⟩‖ = ‖Q ⟨ξ, hξQ⟩‖) :
    P = Q := by
  sorry

/-- `e^{itA} = (f_t ∘ ℓ₂)(e^{-A/2})` for `f_t(λ) = e^{itλ}` and `ℓ₂(λ) = -2 log λ`.

Blueprint: lmm:exp-group-via-exp-half -/
theorem expUnitary_eq_functionalCalculus_expHalf (hA : IsSelfAdjoint A)
    (hX : IsSelfAdjoint ρ[hA]) (t : ℝ) :
    (expUnitary hA t).toLinearIsometry.toLinearMap.toPMap ⊤ =
      functionalCalculus hX (expFun t ∘ fun y : ℝ => -2 * Real.log y) := by
  sorry

end Spectral.Unbounded

namespace Modular

open Hilbert6.Spectral.Unbounded Hilbert6.Spectral.Stone

/-! ### The unitary implementation of a KMS flow -/

/-- A KMS flow is isometric on `MΩ`: `‖α_t(x)Ω‖ = ‖xΩ‖`.

Blueprint: lmm:kms-vector-isometry -/
theorem norm_apply_vector_eq_of_isKMSState {M : Set (H →L[ℂ] H)} {Ω : H} (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1))
    (t : ℝ) (x : modularAlgebra M) :
    ‖((α t x : modularAlgebra M) : H →L[ℂ] H) Ω‖ = ‖(x : H →L[ℂ] H) Ω‖ := by
  sorry

/-- For every `t` there is a unique unitary `V(t)` with `V(t) xΩ = α_t(x) Ω` for every `x ∈ M`.

Blueprint: lmm:kms-unitary-implementation -/
theorem existsUnique_kmsUnitary {M : Set (H →L[ℂ] H)} {Ω : H} (hM : IsVonNeumannSet M)
    (hΩ : IsCyclicSeparatingVector M Ω) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1))
    (t : ℝ) :
    ∃! V : H ≃ₗᵢ[ℂ] H, ∀ x : modularAlgebra M,
      V ((x : H →L[ℂ] H) Ω) = ((α t x : modularAlgebra M) : H →L[ℂ] H) Ω := by
  sorry

/-- The unitary `V(t)` implementing a KMS flow `α` on `MΩ`: the unique unitary with
`V(t) xΩ = α_t(x) Ω` for `x ∈ M` (`existsUnique_kmsUnitary`).

Blueprint: lmm:kms-unitary-implementation -/
noncomputable def kmsUnitaryGroup {M : Set (H →L[ℂ] H)} {Ω : H} (hM : IsVonNeumannSet M)
    (hΩ : IsCyclicSeparatingVector M Ω) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1))
    (t : ℝ) : H ≃ₗᵢ[ℂ] H :=
  (existsUnique_kmsUnitary hM hΩ hΩ1 hα hKMS t).exists.choose

set_option hygiene false in
/-- `V(t)`, for the binders `hM hΩ hΩ1 hα hKMS` in scope. -/
local notation "V[" t "]" => kmsUnitaryGroup hM hΩ hΩ1 hα hKMS t

/-- `V(0) = 𝟙` and `V(s + t) = V(s) V(t)`.

Blueprint: lmm:kms-unitary-group -/
theorem isOneParameterUnitaryGroup_kmsUnitaryGroup {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1)) :
    IsOneParameterUnitaryGroup (kmsUnitaryGroup hM hΩ hΩ1 hα hKMS) := by
  sorry

/-- `V(t) Ω = Ω` for every `t`.

Blueprint: lmm:kms-unitary-fixes-omega -/
theorem kmsUnitaryGroup_apply_vector {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1))
    (t : ℝ) :
    V[t] Ω = Ω := by
  sorry

/-- `V(t) x = α_t(x) V(t)`, that is, `V(t) x V(t)* = α_t(x)`, for `x ∈ M`.

Blueprint: lmm:kms-unitary-covariance -/
theorem kmsUnitaryGroup_covariance {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1))
    (t : ℝ) (x : modularAlgebra M) :
    V[t].toLinearIsometry.toContinuousLinearMap ∘L (x : H →L[ℂ] H) =
        ((α t x : modularAlgebra M) : H →L[ℂ] H) ∘L V[t].toLinearIsometry.toContinuousLinearMap ∧
      V[t].toLinearIsometry.toContinuousLinearMap ∘L (x : H →L[ℂ] H) ∘L
          ContinuousLinearMap.adjoint V[t].toLinearIsometry.toContinuousLinearMap =
        ((α t x : modularAlgebra M) : H →L[ℂ] H) := by
  sorry

/-- `t ↦ V(t)ψ` is continuous for every `ψ`.

Blueprint: lmm:kms-unitary-continuous -/
theorem isStronglyContinuous_kmsUnitaryGroup {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1)) :
    IsStronglyContinuous (kmsUnitaryGroup hM hΩ hΩ1 hα hKMS) := by
  sorry

/-- There is a self-adjoint `K` with `V(t) = e^{itK}` for every `t`.

Blueprint: lmm:kms-generator -/
theorem exists_kmsUnitaryGroup_eq_expUnitary {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1)) :
    ∃ (K : H →ₗ.[ℂ] H) (hK : IsSelfAdjoint K), ∀ t : ℝ, V[t] = expUnitary hK t := by
  sorry

/-! ### The norm identity and the cores -/

/-- Let `V(t) = e^{itK}`, `b ∈ M` and `ψ = bΩ`. If `F(t) = ω_Ω(b* α_t(b))` for real `t` (the
lower boundary condition of a KMS function of `(b*, b)`), then
`F(t) = ∫ e^{itλ} dμ^K_ψ(λ)` for real `t`.

Blueprint: lmm:kms-correlation-spectral -/
theorem kmsFunction_eq_integral_spectralMeasure {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1))
    {K : H →ₗ.[ℂ] H} (hK : IsSelfAdjoint K) (hVK : ∀ t : ℝ, V[t] = expUnitary hK t)
    (b : modularAlgebra M) {F : ℂ → ℂ}
    (hF : ∀ t : ℝ, F (t : ℂ) =
      (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1 (star b * α t b) : ℂ))
    (t : ℝ) :
    F (t : ℂ) =
      ∫ x, Complex.exp (Complex.I * t * x) ∂(spectralMeasure hK).assoc ((b : H →L[ℂ] H) Ω) := by
  sorry

/-- Let `b ∈ M`. If `F(t + i) = ω_Ω(α_t(b) b*)` for real `t` (the upper boundary condition of a
KMS function of `(b*, b)`), then `F(i) = ‖b*Ω‖²`.

Blueprint: lmm:kms-correlation-upper -/
theorem kmsFunction_I_eq_norm_sq {M : Set (H →L[ℂ] H)} {Ω : H} (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (b : modularAlgebra M) {F : ℂ → ℂ}
    (hF : ∀ t : ℝ, F ((t : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) =
      (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1 (α t b * star b) : ℂ)) :
    F Complex.I = ((‖((star b : modularAlgebra M) : H →L[ℂ] H) Ω‖ ^ 2 : ℝ) : ℂ) := by
  sorry

/-- Let `V(t) = e^{itK}`. For `b ∈ M`, `bΩ ∈ Dom(e^{-K/2}) ∩ Dom(Δ^{1/2})` and
`‖e^{-K/2} bΩ‖ = ‖Δ^{1/2} bΩ‖`.

Blueprint: lmm:kms-norm-identity -/
theorem norm_expHalf_eq_norm_modularOperatorSqrt {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1))
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x)
    {K : H →ₗ.[ℂ] H} (hK : IsSelfAdjoint K) (hVK : ∀ t : ℝ, V[t] = expUnitary hK t)
    (b : modularAlgebra M) :
    ∃ (h₁ : (b : H →L[ℂ] H) Ω ∈ ρ[hK].domain)
      (h₂ : (b : H →L[ℂ] H) Ω ∈ (modularOperatorSqrt hM hΩ C hC).domain),
      ‖ρ[hK] ⟨_, h₁⟩‖ = ‖modularOperatorSqrt hM hΩ C hC ⟨_, h₂⟩‖ := by
  sorry

/-- `MΩ` is a core for `Δ^{1/2}`.

Blueprint: lmm:algebra-core-modular-sqrt -/
theorem hasCore_modularOperatorSqrt {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) :
    (modularOperatorSqrt hM hΩ C hC).HasCore (tomitaPreDomain M Ω) := by
  sorry

/-- Let `V(t) = e^{itK}`. Then `MΩ` is a core for `e^{-K/2}`.

Blueprint: lmm:kms-algebra-core-generator -/
theorem hasCore_expHalf_kmsGenerator {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1))
    {K : H →ₗ.[ℂ] H} (hK : IsSelfAdjoint K) (hVK : ∀ t : ℝ, V[t] = expUnitary hK t) :
    ρ[hK].HasCore (tomitaPreDomain M Ω) := by
  sorry

/-! ### The theorem -/

/-- Let `V(t) = e^{itK}`. Then `e^{-K/2} = Δ^{1/2}`, including equality of domains.

Blueprint: lmm:kms-exp-half-eq-modular-sqrt -/
theorem expHalf_eq_modularOperatorSqrt {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1))
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x)
    {K : H →ₗ.[ℂ] H} (hK : IsSelfAdjoint K) (hVK : ∀ t : ℝ, V[t] = expUnitary hK t) :
    ρ[hK] = modularOperatorSqrt hM hΩ C hC := by
  sorry

/-- `(f_t ∘ ℓ₂)(Δ^{1/2}) = Δ^{-it}` for `f_t(λ) = e^{itλ}` and `ℓ₂(λ) = -2 log λ`.

Blueprint: lmm:modular-unitary-group-via-sqrt -/
theorem functionalCalculus_modularOperatorSqrt_eq_modularUnitaryGroup {M : Set (H →L[ℂ] H)}
    {Ω : H} (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hS : IsSelfAdjoint (modularOperatorSqrt hM hΩ C hC)) (t : ℝ) :
    functionalCalculus hS (expFun t ∘ fun y : ℝ => -2 * Real.log y) =
      (modularUnitaryGroup hM hΩ C hC (-t)).toLinearIsometry.toLinearMap.toPMap ⊤ := by
  sorry

/-- The unitary group implementing a KMS flow is `V(t) = Δ^{-it}`.

Blueprint: lmm:kms-unitary-group-modular -/
theorem kmsUnitaryGroup_eq_modularUnitaryGroup {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1))
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x) (t : ℝ) :
    V[t] = modularUnitaryGroup hM hΩ C hC (-t) := by
  sorry

/-- **Takesaki's uniqueness theorem.** For a von Neumann algebra `M` with a cyclic and
separating unit vector `Ω`, a one-parameter group `α` of `*`-automorphisms of the modular
algebra, not assumed continuous, for which `ω_Ω` is a KMS state at inverse temperature `1`, is
the reversed modular flow: `α_t = σ_{-t}` for every `t`.

Blueprint: thrm:takesaki-kms-uniqueness -/
theorem eq_modularAutomorphism_of_isKMSState {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1)) :
    α = fun t => modularAutomorphism hM hΩ C hC (-t) := by
  sorry

end Modular

end Hilbert6
