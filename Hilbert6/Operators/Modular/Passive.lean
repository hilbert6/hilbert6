/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.Operators.Modular.TakesakiUniqueness
import Hilbert6.Operators.Modular.Intertwining
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Passive states

Let `M` be a von Neumann algebra on `H` with a cyclic and separating unit vector `Ω`, and `U` a
strongly continuous one-parameter unitary group with `U(t) M U(t)* = M` and `U(t)Ω = Ω`, with
generator `K` (Stone's theorem). This file states the spectral part of the theorem of Pusz and
Woronowicz (Commun. Math. Phys. 58 (1978) 273–290, Sections 3 and 4) that a passive state is a
KMS state or a ground state:

* the flow `α_t = Ad U(t)` on the modular algebra (`implementedFlow`), its smooth elements
  (`IsFlowSmooth`, `flowDerivation`), infinitesimal passivity (P) (`IsInfinitesimallyPassive`) and
  uniqueness of the invariant vector (`IsUniqueInvariantVector`);
* smoothing of operators along a unitary group (`flowSmoothing`), with which (P) extends to the
  whole algebra in the form `⟪QΩ, F(K)QΩ⟫ + ⟪Q*Ω, F(K)Q*Ω⟫ ≥ 0`, `F(λ) = λ e^{-λ²/2}`;
* the commutation of `U` with the modular objects, the joint spectrum `Σ` of `(K, log Δ)`
  (`jointSpectrum`), and the spectral inclusion `Σ ⊆ {ελ ≤ 0}` (`jointSpectrum_subset_passive`);
* spectral supports (`IsSpectrallySeparated`, `HasSpectralSupportIn`) and Facts (A)–(C) of
  Pusz–Woronowicz (Section 4), semi-additivity of `Σ` (`add_mem_jointSpectrum`), and the theorem
  of Pusz and Woronowicz (`isKMSState_or_trivial_of_isInfinitesimallyPassive`).

The flow is not assumed norm continuous; norm-smooth elements serve only as test elements of (P).

## Notation

* `conj[V] a` is `V a V⁻¹` for a unitary `V`, as in `Hilbert6.Operators.Modular.Intertwining`.
* `ℱ[f]` is `f̂(λ) = ∫ f(t) e^{itλ} dt`.
* `g₁` is the Gaussian kernel `k_1(t) = π^{-1/2} e^{-t²}` as a complex function.
* `𝔽` is the function `F(λ) = λ e^{-λ²/2}`; `F[hA]` is the bounded operator `F(A)` and `γ₁[hA]` the
  bounded operator `γ_1(A)`, `γ_1(λ) = e^{-λ²/4}`, both as bounded integrals against the spectral
  measure of a self-adjoint `A`.
* For the binders `hU hUc` in scope, `Ksa` is the proof that the generator `K = generator U` is
  self-adjoint (from `stone`) and `μK` its spectral measure. For the binders `hM hΩ C hC` in
  scope, `Lop` is `L = log Δ`, `μL` its spectral measure, `Δs` is `Δ^{1/2}`, `Δit[τ]` is `Δ^{iτ}`
  and `𝒥` is the modular conjugation `J`.
-/

open scoped InnerProductSpace ComplexConjugate Pointwise
open MeasureTheory Filter Topology

/-- The conjugate `V a V⁻¹` of a bounded operator `a` by a unitary `V`. -/
local notation "conj[" V "] " a =>
  ContinuousLinearMap.comp (LinearIsometry.toContinuousLinearMap
    (LinearIsometryEquiv.toLinearIsometry V))
    (ContinuousLinearMap.comp a (LinearIsometry.toContinuousLinearMap
      (LinearIsometryEquiv.toLinearIsometry (LinearIsometryEquiv.symm V))))

/-- The Fourier average `f̂(λ) = ∫ f(t) e^{itλ} dt`. -/
local notation "ℱ[" f "]" =>
  fun x : ℝ => ∫ t : ℝ, f t * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))

/-- The Gaussian kernel `g = k_1`, `g(t) = π^{-1/2} e^{-t²}`, as a complex function. -/
local notation "g₁" => fun t : ℝ => ((Hilbert6.gaussianKernel 1 t : ℝ) : ℂ)

/-- The function `F(λ) = λ e^{-λ²/2}`. -/
local notation "𝔽" => fun x : ℝ => x * Real.exp (-x ^ 2 / 2)

/-- The bounded operator `F(A)`, `F(λ) = λ e^{-λ²/2}`. -/
local notation "F[" hA "]" =>
  Hilbert6.Spectral.ProjectionValuedMeasure.integral
    (Hilbert6.Spectral.Unbounded.spectralMeasure hA)
    fun x : ℝ => ((x * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ)

/-- The bounded operator `γ_1(A)`, `γ_1(λ) = e^{-λ²/4}`. -/
local notation "γ₁[" hA "]" =>
  Hilbert6.Spectral.ProjectionValuedMeasure.integral
    (Hilbert6.Spectral.Unbounded.spectralMeasure hA)
    fun x : ℝ => ((Hilbert6.gaussianDamping 1 x : ℝ) : ℂ)

set_option hygiene false in
/-- Self-adjointness of the generator `K` of `U`, for the binders `hU hUc` in scope. -/
local notation "Ksa" => (Hilbert6.Spectral.Stone.stone hU hUc).fst

set_option hygiene false in
/-- The spectral measure `E_K` of the generator `K` of `U`, for the binders `hU hUc` in scope. -/
local notation "μK" =>
  Hilbert6.Spectral.Unbounded.spectralMeasure (Hilbert6.Spectral.Stone.stone hU hUc).fst

set_option hygiene false in
/-- `L = log Δ`, for the binders `hM hΩ C hC` in scope. -/
local notation "Lop" =>
  Hilbert6.Spectral.Unbounded.functionalCalculus
    (Hilbert6.Modular.modularOperator_isSelfAdjoint hM hΩ C hC) fun x => (Real.log x : ℂ)

set_option hygiene false in
/-- The spectral measure `E_L` of `L = log Δ`, for the binders `hM hΩ C hC` in scope. -/
local notation "μL" =>
  Hilbert6.Spectral.Unbounded.spectralMeasure
    (Hilbert6.Modular.isSelfAdjoint_modularOperator_log hM hΩ C hC)

set_option hygiene false in
/-- `Δ^{1/2}`, for the binders `hM hΩ C hC` in scope. -/
local notation "Δs" => Hilbert6.Modular.modularOperatorSqrt hM hΩ C hC

set_option hygiene false in
/-- `Δ^{iτ}`, for the binders `hM hΩ C hC` in scope. -/
local notation "Δit[" τ "]" => Hilbert6.Modular.modularUnitaryGroup hM hΩ C hC τ

set_option hygiene false in
/-- The modular conjugation `J`, for the binders `hM hΩ C hC` in scope. -/
local notation "𝒥" => Hilbert6.Modular.modularConjugation hM hΩ C hC

namespace Hilbert6.Modular

open Hilbert6.Spectral.Unbounded Hilbert6.Spectral.Stone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### The flow, smooth elements and passivity -/

/-- The flow `α_t(x) = U(t) x U(t)*` on the modular algebra of `M`, for a unitary family `U` with
`U(t) M U(t)* = M`. It is the restriction of the `*`-automorphism `x ↦ U(t) x U(t)*` of `B(H)`
(`LinearIsometryEquiv.conjStarAlgEquiv`); no continuity of `t ↦ α_t` is assumed.

Blueprint: def:pw-flow -/
noncomputable def implementedFlow {M : Set (H →L[ℂ] H)} (hM : IsVonNeumannSet M)
    {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hUM : ∀ t, (fun a => conj[U t] a) '' M = M) (t : ℝ) :
    modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M where
  toFun x := ⟨(U t).conjStarAlgEquiv x, by
    rw [← SetLike.mem_coe, coe_modularAlgebra hM]
    have hx : (x : H →L[ℂ] H) ∈ M := by
      simpa only [← SetLike.mem_coe, coe_modularAlgebra hM] using x.property
    exact (hUM t).le ⟨x, hx, rfl⟩⟩
  invFun x := ⟨(U t).conjStarAlgEquiv.symm x, by
    rw [← SetLike.mem_coe, coe_modularAlgebra hM]
    have hx : (x : H →L[ℂ] H) ∈ M := by
      simpa only [← SetLike.mem_coe, coe_modularAlgebra hM] using x.property
    obtain ⟨y, hy, hxy⟩ := (hUM t).ge hx
    have e : (U t).conjStarAlgEquiv y = (x : H →L[ℂ] H) := hxy
    rw [← e, StarAlgEquiv.symm_apply_apply]
    exact hy⟩
  left_inv x := Subtype.ext ((U t).conjStarAlgEquiv.symm_apply_apply (x : H →L[ℂ] H))
  right_inv x := Subtype.ext ((U t).conjStarAlgEquiv.apply_symm_apply (x : H →L[ℂ] H))
  map_mul' x y := Subtype.ext (map_mul (U t).conjStarAlgEquiv (x : H →L[ℂ] H) y)
  map_add' x y := Subtype.ext (map_add (U t).conjStarAlgEquiv (x : H →L[ℂ] H) y)
  map_smul' c x := Subtype.ext (map_smul (U t).conjStarAlgEquiv c (x : H →L[ℂ] H))
  map_star' x := Subtype.ext (map_star (U t).conjStarAlgEquiv (x : H →L[ℂ] H))

/-- `α_t(x) = U(t) x U(t)*` as bounded operators.

Blueprint: def:pw-flow -/
@[simp]
theorem coe_implementedFlow_apply {M : Set (H →L[ℂ] H)} (hM : IsVonNeumannSet M)
    {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hUM : ∀ t, (fun a => conj[U t] a) '' M = M) (t : ℝ)
    (x : modularAlgebra M) :
    ((implementedFlow hM hUM t x : modularAlgebra M) : H →L[ℂ] H) = conj[U t] (x : H →L[ℂ] H) :=
  rfl

/-- For a one-parameter unitary group `U`, `t ↦ α_t` is a one-parameter group of
`*`-automorphisms of the modular algebra, and so is `t ↦ α_{ct}` for every `c ∈ ℝ`.

Blueprint: lmm:pw-flow-one-parameter -/
theorem isOneParameterAut_implementedFlow {M : Set (H →L[ℂ] H)} (hM : IsVonNeumannSet M)
    {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUM : ∀ t, (fun a => conj[U t] a) '' M = M) :
    Hilbert6.AQFT.IsOneParameterAut (implementedFlow hM hUM) ∧
      ∀ c : ℝ, Hilbert6.AQFT.IsOneParameterAut fun t => implementedFlow hM hUM (c * t) := by
  sorry

/-- An operator `A` (in the blueprint, an element of `M`) is *smooth* for the flow
`α_t(A) = U(t) A U(t)*` if `t ↦ U(t) A U(t)*` is differentiable at every `t` for the operator norm.

Blueprint: def:pw-smooth -/
def IsFlowSmooth (U : ℝ → (H ≃ₗᵢ[ℂ] H)) (A : H →L[ℂ] H) : Prop :=
  Differentiable ℝ fun t : ℝ => conj[U t] A

/-- The derivative `δ(A)` at `0` of `t ↦ U(t) A U(t)*`, for the operator norm.

Blueprint: def:pw-smooth -/
noncomputable def flowDerivation (U : ℝ → (H ≃ₗᵢ[ℂ] H)) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  deriv (fun t : ℝ => conj[U t] A) 0

/-- If `U(t)Ω = Ω` and `A` is smooth for the flow, then `AΩ ∈ Dom(K)` and `KAΩ = -i δ(A)Ω`, for
the generator `K` of `U`.

Blueprint: lmm:pw-smooth-generator -/
theorem flowSmooth_apply_mem_generator_domain {Ω : H} {U : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hUΩ : ∀ t, U t Ω = Ω) {A : H →L[ℂ] H} (hA : IsFlowSmooth U A) :
    ∃ h : A Ω ∈ (generator U).domain,
      generator U ⟨A Ω, h⟩ = -(Complex.I • flowDerivation U A Ω) := by
  sorry

/-- If `B` is smooth for the flow, then so are `B*`, `A₁ = (B + B*)/2` and `A₂ = (B - B*)/(2i)`;
`A₁` and `A₂` are self-adjoint, `B = A₁ + iA₂` and `B* = A₁ - iA₂`.

Blueprint: lmm:pw-smooth-parts -/
theorem IsFlowSmooth.star_re_im {U : ℝ → (H ≃ₗᵢ[ℂ] H)} {B : H →L[ℂ] H}
    (hB : IsFlowSmooth U B) :
    IsFlowSmooth U (star B) ∧ IsFlowSmooth U ((2⁻¹ : ℂ) • (B + star B)) ∧
      IsFlowSmooth U ((2 * Complex.I)⁻¹ • (B - star B)) ∧
      IsSelfAdjoint ((2⁻¹ : ℂ) • (B + star B)) ∧
      IsSelfAdjoint ((2 * Complex.I)⁻¹ • (B - star B)) ∧
      B = (2⁻¹ : ℂ) • (B + star B) + Complex.I • ((2 * Complex.I)⁻¹ • (B - star B)) ∧
      star B = (2⁻¹ : ℂ) • (B + star B) - Complex.I • ((2 * Complex.I)⁻¹ • (B - star B)) := by
  sorry

/-- **Infinitesimal passivity (P).** `(M, Ω, U)` is infinitesimally passive if
`⟪AΩ, KAΩ⟫ ≥ 0` for every self-adjoint `A ∈ M` that is smooth for the flow `Ad U`, with `K` the
generator of `U`; here `AΩ ∈ Dom(K)` by `flowSmooth_apply_mem_generator_domain`, and the inner
product is real because `K` is symmetric, so only its real part is constrained.

This is (3.4) of Pusz–Woronowicz (p. 283) in Hilbert-space form, the second-order term of their
passivity inequality (Theorem 2.1, p. 278) for the test unitaries `e^{iεA}`. Passivity itself,
their Definition 1.1 (p. 276), and Theorem 2.1 are not formalized.

Blueprint: def:infinitesimal-passivity -/
def IsInfinitesimallyPassive (M : Set (H →L[ℂ] H)) (Ω : H) (U : ℝ → (H ≃ₗᵢ[ℂ] H)) : Prop :=
  ∀ A ∈ M, IsSelfAdjoint A → IsFlowSmooth U A → ∀ h : A Ω ∈ (generator U).domain,
    0 ≤ (⟪A Ω, generator U ⟨A Ω, h⟩⟫_ℂ).re

/-- `Ω` is the *unique invariant vector* of `U`: every `ψ` with `U(t)ψ = ψ` for all `t` is a
scalar multiple of `Ω`. This is the weak clustering of Pusz–Woronowicz (Definition 1.2, p. 277)
for the group of time evolutions itself.

**Restriction:** uniqueness is required for the time evolution `U` itself; the intended general
form allows weak clustering for any locally compact amenable group `G` of automorphisms commuting
with `α`, and is waiting on invariant means on such groups.

Blueprint: def:flow-unique-invariant -/
def IsUniqueInvariantVector (U : ℝ → (H ≃ₗᵢ[ℂ] H)) (Ω : H) : Prop :=
  ∀ ψ : H, (∀ t : ℝ, U t ψ = ψ) → ∃ c : ℂ, ψ = c • Ω

/-! ### Polarization and smoothing -/

/-- **The polarized passivity inequality.** Under (P), for every `B ∈ M` smooth for the flow,
`⟪BΩ, KBΩ⟫ + ⟪B*Ω, KB*Ω⟫ ≥ 0` ((3.5) and (3.6) of Pusz–Woronowicz, pp. 283–284).

Blueprint: lmm:pw-polarized -/
theorem inner_generator_add_inner_generator_star_nonneg {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hP : IsInfinitesimallyPassive M Ω U)
    {B : H →L[ℂ] H} (hBM : B ∈ M) (hB : IsFlowSmooth U B)
    (h₁ : B Ω ∈ (generator U).domain) (h₂ : star B Ω ∈ (generator U).domain) :
    0 ≤ (⟪B Ω, generator U ⟨B Ω, h₁⟩⟫_ℂ + ⟪star B Ω, generator U ⟨star B Ω, h₂⟩⟫_ℂ).re := by
  sorry

open Classical in
/-- The *smoothing* `Q^V_f` of a bounded operator `Q` by `f : ℝ → ℂ` along a unitary family `V`:
the bounded operator `Q^V_f ψ = ∫ f(t) V(t) Q V(t)* ψ dt` (a pointwise Bochner integral) when a
bounded operator representing this integral exists, and `0` when none does. For a strongly
continuous one-parameter unitary group `V` and integrable `f` it exists
(`flowSmoothing_bounded`).

Blueprint: def:flow-smoothing -/
noncomputable def flowSmoothing (V : ℝ → (H ≃ₗᵢ[ℂ] H)) (Q : H →L[ℂ] H) (f : ℝ → ℂ) :
    H →L[ℂ] H :=
  if h : ∃ T : H →L[ℂ] H, ∀ ψ : H, T ψ = ∫ t : ℝ, f t • V t (Q ((V t).symm ψ)) then h.choose
  else 0

/-- For a strongly continuous one-parameter unitary group `V` and integrable `f`, `Q^V_f` is the
bounded operator `ψ ↦ ∫ f(t) V(t) Q V(t)* ψ dt`, with `‖Q^V_f‖ ≤ ‖f‖₁ ‖Q‖`, and `f ↦ Q^V_f` is
linear on integrable functions.

Blueprint: lmm:flow-smoothing-bounded -/
theorem flowSmoothing_bounded {V : ℝ → (H ≃ₗᵢ[ℂ] H)} (hV : IsOneParameterUnitaryGroup V)
    (hVc : IsStronglyContinuous V) (Q : H →L[ℂ] H) {f : ℝ → ℂ} (hf : Integrable f) :
    (∀ ψ : H, flowSmoothing V Q f ψ = ∫ t : ℝ, f t • V t (Q ((V t).symm ψ))) ∧
      ‖flowSmoothing V Q f‖ ≤ (∫ t : ℝ, ‖f t‖) * ‖Q‖ ∧
      (∀ g : ℝ → ℂ, Integrable g →
        flowSmoothing V Q (f + g) = flowSmoothing V Q f + flowSmoothing V Q g) ∧
      ∀ c : ℂ, flowSmoothing V Q (c • f) = c • flowSmoothing V Q f := by
  sorry

/-- If `V(t) M V(t)* ⊆ M` for every `t` and `Q ∈ M`, then `Q^V_f ∈ M`.

Blueprint: lmm:flow-smoothing-in-algebra -/
theorem flowSmoothing_mem {M : Set (H →L[ℂ] H)} (hM : IsVonNeumannSet M)
    {V : ℝ → (H ≃ₗᵢ[ℂ] H)} (hV : IsOneParameterUnitaryGroup V) (hVc : IsStronglyContinuous V)
    (hVM : ∀ t, ∀ a ∈ M, (conj[V t] a) ∈ M) {Q : H →L[ℂ] H} (hQ : Q ∈ M) {f : ℝ → ℂ}
    (hf : Integrable f) :
    flowSmoothing V Q f ∈ M := by
  sorry

/-- `(Q^V_f)* = (Q*)^V_{f̄}`; in particular `(Q^V_f)* = (Q*)^V_f` for real `f`.

Blueprint: lmm:flow-smoothing-adjoint -/
theorem star_flowSmoothing {V : ℝ → (H ≃ₗᵢ[ℂ] H)} (hV : IsOneParameterUnitaryGroup V)
    (hVc : IsStronglyContinuous V) (Q : H →L[ℂ] H) {f : ℝ → ℂ} (hf : Integrable f) :
    star (flowSmoothing V Q f) = flowSmoothing V (star Q) (fun t => conj (f t)) ∧
      ((∀ t, conj (f t) = f t) → star (flowSmoothing V Q f) = flowSmoothing V (star Q) f) := by
  sorry

/-- If `X` and `Y` commute with every `V(t)`, then `X Q^V_f Y = (XQY)^V_f`; in particular
`W Q^V_f W* = (WQW*)^V_f` for a unitary `W` commuting with every `V(t)`.

Blueprint: lmm:flow-smoothing-commuting -/
theorem flowSmoothing_comm {V : ℝ → (H ≃ₗᵢ[ℂ] H)} (hV : IsOneParameterUnitaryGroup V)
    (hVc : IsStronglyContinuous V) (Q : H →L[ℂ] H) {f : ℝ → ℂ} (hf : Integrable f) :
    (∀ X Y : H →L[ℂ] H, (∀ t ψ, X (V t ψ) = V t (X ψ)) → (∀ t ψ, Y (V t ψ) = V t (Y ψ)) →
      X ∘L flowSmoothing V Q f ∘L Y = flowSmoothing V (X ∘L Q ∘L Y) f) ∧
    ∀ W : H ≃ₗᵢ[ℂ] H, (∀ t ψ, W (V t ψ) = V t (W ψ)) →
      (conj[W] flowSmoothing V Q f) = flowSmoothing V (conj[W] Q) f := by
  sorry

/-- `V(s) Q^V_f V(s)* = Q^V_{f(· - s)}`.

Blueprint: lmm:flow-smoothing-translate -/
theorem flowSmoothing_translate {V : ℝ → (H ≃ₗᵢ[ℂ] H)} (hV : IsOneParameterUnitaryGroup V)
    (hVc : IsStronglyContinuous V) (Q : H →L[ℂ] H) {f : ℝ → ℂ} (hf : Integrable f) (s : ℝ) :
    (conj[V s] flowSmoothing V Q f) = flowSmoothing V Q (fun t => f (t - s)) := by
  sorry

/-- **Fourier averages of a unitary group.** For self-adjoint `A` and integrable `f`,
`∫ f(t) e^{itA}ψ dt = f̂(A)ψ`, with `f̂(λ) = ∫ f(t) e^{itλ} dt` and `f̂(A)` the bounded integral
of `f̂` against the spectral measure of `A`.

Blueprint: lmm:fourier-average-fc -/
theorem _root_.Hilbert6.Spectral.Unbounded.integral_smul_expUnitary {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {f : ℝ → ℂ} (hf : Integrable f) (ψ : H) :
    ∫ t : ℝ, f t • expUnitary hA t ψ = (spectralMeasure hA).integral ℱ[f] ψ := by
  sorry

/-- If `V(t) = e^{itA}` and `V(t)Ω = Ω` for all `t`, then `Q^V_f Ω = f̂(A) QΩ`.

Blueprint: lmm:flow-smoothing-vacuum -/
theorem flowSmoothing_expUnitary_apply_vector {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {Ω : H}
    (hΩ : ∀ t, expUnitary hA t Ω = Ω) (Q : H →L[ℂ] H) {f : ℝ → ℂ} (hf : Integrable f) :
    flowSmoothing (expUnitary hA) Q f Ω = (spectralMeasure hA).integral ℱ[f] (Q Ω) := by
  sorry

/-- There is `c > 0` such that for all `u` and `0 < |h| ≤ 1`, the Gaussian kernel `g = k_1`
satisfies `|(g(u - h) - g(u))/h + g'(u)| ≤ c |h| e^{-u²/4}`.

Blueprint: lmm:gaussian-difference-quotient-bound -/
theorem _root_.Hilbert6.gaussianKernel_differenceQuotient_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ u h : ℝ, h ≠ 0 → |h| ≤ 1 →
      |h⁻¹ * (gaussianKernel 1 (u - h) - gaussianKernel 1 u) + deriv (gaussianKernel 1) u| ≤
        c * |h| * Real.exp (-u ^ 2 / 4) := by
  sorry

/-- The difference quotients of the Gaussian kernel `g = k_1` converge in `L¹`:
`∫ |(g(u - h) - g(u))/h + g'(u)| du → 0` as `h → 0`.

Blueprint: lmm:gaussian-translate-l1 -/
theorem _root_.Hilbert6.tendsto_integral_gaussianKernel_differenceQuotient :
    Tendsto (fun h : ℝ => ∫ u : ℝ,
        |h⁻¹ * (gaussianKernel 1 (u - h) - gaussianKernel 1 u) + deriv (gaussianKernel 1) u|)
      (𝓝[≠] 0) (𝓝 0) := by
  sorry

/-- **Gaussian smoothings are smooth.** For every `Q ∈ M`, the smoothing `Q^U_g` by the Gaussian
kernel `g = k_1` lies in `M` and is smooth for the flow.

Blueprint: lmm:gaussian-smoothing-smooth -/
theorem flowSmoothing_gaussianKernel_mem_isFlowSmooth {M : Set (H →L[ℂ] H)}
    (hM : IsVonNeumannSet M) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U) (hUM : ∀ t, (fun a => conj[U t] a) '' M = M)
    {Q : H →L[ℂ] H} (hQ : Q ∈ M) :
    flowSmoothing U Q g₁ ∈ M ∧ IsFlowSmooth U (flowSmoothing U Q g₁) := by
  sorry

/-- **The damped energy form.** For self-adjoint `K` and every `ψ`, `γ_1(K)ψ ∈ Dom(K)` and
`⟪γ_1(K)ψ, Kγ_1(K)ψ⟫ = ⟪ψ, F(K)ψ⟫`, with `γ_1(λ) = e^{-λ²/4}` and `F(λ) = λ e^{-λ²/2}`.

Blueprint: lmm:gaussian-damped-energy-form -/
theorem _root_.Hilbert6.Spectral.Unbounded.inner_gaussianDamping_apply_eq {K : H →ₗ.[ℂ] H}
    (hK : IsSelfAdjoint K) (ψ : H) :
    ∃ h : γ₁[hK] ψ ∈ K.domain, ⟪γ₁[hK] ψ, K ⟨γ₁[hK] ψ, h⟩⟫_ℂ = ⟪ψ, F[hK] ψ⟫_ℂ := by
  sorry

/-- **The passivity inequality on the whole algebra.** Under (P), for every `Q ∈ M`,
`⟪QΩ, F(K)QΩ⟫ + ⟪Q*Ω, F(K)Q*Ω⟫ ≥ 0` with `F(λ) = λ e^{-λ²/2}` ((3.8) of Pusz–Woronowicz,
p. 284, with `e^{-H²}` replaced by `e^{-K²/2}`).

Blueprint: lmm:pw-smoothed-inequality -/
theorem inner_passivityFunction_add_star_nonneg {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U) (hUM : ∀ t, (fun a => conj[U t] a) '' M = M)
    (hUΩ : ∀ t, U t Ω = Ω) (hP : IsInfinitesimallyPassive M Ω U) {Q : H →L[ℂ] H} (hQ : Q ∈ M) :
    0 ≤ (⟪Q Ω, F[Ksa] (Q Ω)⟫_ℂ + ⟪star Q Ω, F[Ksa] (star Q Ω)⟫_ℂ).re := by
  sorry

/-! ### Commutation with the modular objects -/

/-- An antiunitary `W` commuting with every `V(t)` reverses the generator `A` of `V`:
`W A W⁻¹ = -A`, including domains.

Blueprint: lmm:generator-antiunitary-conj -/
theorem _root_.Hilbert6.Spectral.Stone.antiunitaryConj_generator_of_commute
    (V : ℝ → (H ≃ₗᵢ[ℂ] H)) (W : H ≃ₗᵢ⋆[ℂ] H) (hW : ∀ t ψ, W (V t ψ) = V t (W ψ)) :
    antiunitaryConj W (generator V) = -generator V := by
  sorry

/-- A unitary `X` commuting with every `e^{itA}`, `A` self-adjoint, commutes with `A` and with
`f(A)` for every real measurable `f`, including domains (`UnitaryCommutes`), and
`X h(A) = h(A) X` for every bounded measurable `h : ℝ → ℂ`.

Blueprint: lmm:unitary-commutes-group-fc -/
theorem _root_.Hilbert6.Spectral.Unbounded.unitaryCommutes_of_commute_expUnitary
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (X : H ≃ₗᵢ[ℂ] H)
    (hX : ∀ t ψ, X (expUnitary hA t ψ) = expUnitary hA t (X ψ)) :
    UnitaryCommutes X A ∧
      (∀ f : ℝ → ℝ, Measurable f → UnitaryCommutes X (functionalCalculus hA fun x => (f x : ℂ))) ∧
      ∀ h ∈ Spectral.BddMeasurable ℝ, ∀ ψ : H,
        X ((spectralMeasure hA).integral h ψ) = (spectralMeasure hA).integral h (X ψ) := by
  sorry

/-- **The flow commutes with the modular objects.** `U(t) Δ^{iτ} = Δ^{iτ} U(t)` and
`U(t) J = J U(t)` for all `t, τ`, and `J K J = -K`, `J L J = -L`, including domains, for the
generator `K` of `U` and `L = log Δ`.

Blueprint: lmm:pw-flow-modular-commute -/
theorem implementedFlow_modular_commute {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) {U : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hUM : ∀ t, (fun a => conj[U t] a) '' M = M) (hUΩ : ∀ t, U t Ω = Ω) :
    (∀ (t τ : ℝ) (ψ : H), U t (Δit[τ] ψ) = Δit[τ] (U t ψ)) ∧
      (∀ (t : ℝ) (ψ : H), U t (𝒥 ψ) = 𝒥 (U t ψ)) ∧
      antiunitaryConj 𝒥 (generator U) = -generator U ∧
      antiunitaryConj 𝒥 Lop = -Lop := by
  sorry

/-- Each of `U` and `Δ^{i·}` commutes with the bounded functional calculus of the other's
generator: `U(t) h(L) = h(L) U(t)` and `Δ^{iτ} h(K) = h(K) Δ^{iτ}` for bounded measurable `h`;
in particular `U(t)` commutes with every `E_L(J')` and `Δ^{iτ}` with every `E_K(I)`.

Blueprint: lmm:pw-groups-commute-fc -/
theorem implementedFlow_groups_commute_fc {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U) (hUM : ∀ t, (fun a => conj[U t] a) '' M = M)
    (hUΩ : ∀ t, U t Ω = Ω) :
    (∀ t : ℝ, ∀ h ∈ Spectral.BddMeasurable ℝ, ∀ ψ : H,
        U t ((μL).integral h ψ) = (μL).integral h (U t ψ)) ∧
      (∀ τ : ℝ, ∀ h ∈ Spectral.BddMeasurable ℝ, ∀ ψ : H,
        Δit[τ] ((μK).integral h ψ) = (μK).integral h (Δit[τ] ψ)) ∧
      (∀ (t : ℝ) (J' : Set ℝ) (ψ : H), U t (μL J' ψ) = μL J' (U t ψ)) ∧
      ∀ (τ : ℝ) (I : Set ℝ) (ψ : H), Δit[τ] (μK I ψ) = μK I (Δit[τ] ψ) := by
  sorry

/-- The spectral projections of `K` and `L = log Δ` commute: `E_K(I) E_L(J') = E_L(J') E_K(I)`;
moreover `E_L(J')` commutes with `h(K)` for every bounded measurable `h`.

Blueprint: lmm:pw-projections-commute -/
theorem spectralMeasure_generator_comm_log {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U) (hUM : ∀ t, (fun a => conj[U t] a) '' M = M)
    (hUΩ : ∀ t, U t Ω = Ω) :
    (∀ I J' : Set ℝ, μK I * μL J' = μL J' * μK I) ∧
      ∀ (J' : Set ℝ), ∀ h ∈ Spectral.BddMeasurable ℝ,
        μL J' * (μK).integral h = (μK).integral h * μL J' := by
  sorry

/-- `Δ^{1/2} = r(L)` with `r(λ) = e^{λ/2}` and `L = log Δ`, including domains.

Blueprint: lmm:modular-sqrt-exp-log -/
theorem modularOperatorSqrt_eq_functionalCalculus_log {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) :
    Δs = functionalCalculus (isSelfAdjoint_modularOperator_log hM hΩ C hC)
      fun x => ((Real.exp (x / 2) : ℝ) : ℂ) := by
  sorry

/-- If `J' ⊆ [b, b']` is Borel and `ψ = E_L(J')ψ`, then `ψ ∈ Dom(Δ^{1/2})`,
`Δ^{1/2}ψ = E_L(J')Δ^{1/2}ψ` and `e^b ‖ψ‖² ≤ ‖Δ^{1/2}ψ‖² ≤ e^{b'} ‖ψ‖²`.

Blueprint: lmm:modular-sqrt-log-bounds -/
theorem modularOperatorSqrt_spectralMeasure_log_bounds {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) {J' : Set ℝ} (hJ' : MeasurableSet J') {b b' : ℝ}
    (hsub : J' ⊆ Set.Icc b b') {ψ : H} (hψ : μL J' ψ = ψ) :
    ∃ h : ψ ∈ (Δs).domain, Δs ⟨ψ, h⟩ = μL J' (Δs ⟨ψ, h⟩) ∧
      Real.exp b * ‖ψ‖ ^ 2 ≤ ‖Δs ⟨ψ, h⟩‖ ^ 2 ∧ ‖Δs ⟨ψ, h⟩‖ ^ 2 ≤ Real.exp b' * ‖ψ‖ ^ 2 := by
  sorry

/-- For every Borel `I`, `E_K(I)` maps `Dom(Δ^{1/2})` into itself and
`Δ^{1/2} E_K(I) ψ = E_K(I) Δ^{1/2} ψ`.

Blueprint: lmm:pw-projections-commute-modular-sqrt -/
theorem spectralMeasure_generator_comm_modularOperatorSqrt {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U) (hUM : ∀ t, (fun a => conj[U t] a) '' M = M)
    (hUΩ : ∀ t, U t Ω = Ω) (I : Set ℝ) (ψ : H) (hψ : ψ ∈ (Δs).domain) :
    ∃ h : μK I ψ ∈ (Δs).domain, Δs ⟨μK I ψ, h⟩ = μK I (Δs ⟨ψ, hψ⟩) := by
  sorry

/-- **`J` reflects the spectral projections.** For every real measurable `f`,
`J f(K) J = f̌(K)` and `J f(L) J = f̌(L)` with `f̌(λ) = f(-λ)`; in particular
`J E_K(I) J = E_K(-I)`, `J E_L(J') J = E_L(-J')` and `J F(K) J = -F(K)`.

Blueprint: lmm:pw-conjugation-reflects -/
theorem modularConjugation_reflects_spectralMeasure {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U) (hUM : ∀ t, (fun a => conj[U t] a) '' M = M)
    (hUΩ : ∀ t, U t Ω = Ω) :
    (∀ f : ℝ → ℝ, Measurable f →
      antiunitaryConj 𝒥 (functionalCalculus Ksa fun x => (f x : ℂ)) =
        functionalCalculus Ksa fun x => (f (-x) : ℂ)) ∧
    (∀ f : ℝ → ℝ, Measurable f →
      antiunitaryConj 𝒥
          (functionalCalculus (isSelfAdjoint_modularOperator_log hM hΩ C hC)
            fun x => (f x : ℂ)) =
        functionalCalculus (isSelfAdjoint_modularOperator_log hM hΩ C hC)
          fun x => (f (-x) : ℂ)) ∧
    (∀ (I : Set ℝ) (ψ : H), 𝒥 (μK I (𝒥 ψ)) = μK (-I) ψ) ∧
    (∀ (J' : Set ℝ) (ψ : H), 𝒥 (μL J' (𝒥 ψ)) = μL (-J') ψ) ∧
    ∀ ψ : H, 𝒥 (F[Ksa] (𝒥 ψ)) = -F[Ksa] ψ := by
  sorry

/-- `E_K({0})Ω = Ω` and `E_L({0})Ω = Ω`; if `Ω` is the unique invariant vector of `U`, then
`E_K({0})φ = ⟪Ω, φ⟫ Ω` for every `φ`.

Blueprint: lmm:pw-vacuum-spectral -/
theorem spectralMeasure_zero_apply_vector {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1) {U : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hU : IsOneParameterUnitaryGroup U) (hUc : IsStronglyContinuous U) (hUΩ : ∀ t, U t Ω = Ω) :
    μK {0} Ω = Ω ∧ μL {0} Ω = Ω ∧
      (IsUniqueInvariantVector U Ω → ∀ φ : H, μK {0} φ = ⟪Ω, φ⟫_ℂ • Ω) := by
  sorry

/-! ### The joint spectrum and the spectral inclusion -/

/-- The *joint spectrum* `Σ` of two self-adjoint operators `A` and `B`: the set of
`(ε, λ) ∈ ℝ²` such that `E_A(I) E_B(J') ≠ 0` for all open intervals `I ∋ ε` and `J' ∋ λ`. It is
applied to `A = K`, the generator of the flow, and `B = log Δ`; then it is the support of the
joint spectral measure of the commuting pair, the set `Σ^ω` of Pusz–Woronowicz ((3.11), (3.12),
p. 285), which is not constructed.

Blueprint: def:pw-joint-spectrum -/
def jointSpectrum {A B : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    Set (ℝ × ℝ) :=
  {p | ∀ a b c d : ℝ, p.1 ∈ Set.Ioo a b → p.2 ∈ Set.Ioo c d →
    spectralMeasure hA (Set.Ioo a b) * spectralMeasure hB (Set.Ioo c d) ≠ 0}

/-- The joint spectrum `Σ` is closed in `ℝ²`.

Blueprint: lmm:pw-joint-spectrum-closed -/
theorem isClosed_jointSpectrum {A B : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) : IsClosed (jointSpectrum hA hB) := by
  sorry

/-- A compact `C ⊆ ℝ` is the disjoint union of finitely many Borel sets of diameter `< δ`.

Blueprint: lmm:compact-small-partition -/
theorem _root_.Hilbert6.exists_measurableSet_partition_diam_lt {C : Set ℝ} (hC : IsCompact C)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (P : Fin n → Set ℝ), (∀ i, MeasurableSet (P i)) ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧ (⋃ i, P i) = C ∧
      ∀ i, Metric.diam (P i) < δ := by
  sorry

/-- If `C₁, C₂ ⊆ ℝ` are compact and `(C₁ × C₂) ∩ Σ = ∅`, then `E_K(C₁) E_L(C₂) = 0`.

Blueprint: lmm:pw-joint-spectrum-compact-null -/
theorem spectralMeasure_mul_eq_zero_of_disjoint_jointSpectrum {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U) (hUM : ∀ t, (fun a => conj[U t] a) '' M = M)
    (hUΩ : ∀ t, U t Ω = Ω) {C₁ C₂ : Set ℝ} (hC₁ : IsCompact C₁) (hC₂ : IsCompact C₂)
    (hdisj : C₁ ×ˢ C₂ ∩ jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC) = ∅) :
    μK C₁ * μL C₂ = 0 := by
  sorry

/-- The joint spectrum `Σ` of `K` and `log Δ` is symmetric: `(ε, λ) ∈ Σ` implies
`(-ε, -λ) ∈ Σ` (the second relation of (3.17) of Pusz–Woronowicz, p. 286).

Blueprint: lmm:pw-joint-spectrum-symmetric -/
theorem neg_mem_jointSpectrum {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U) (hUM : ∀ t, (fun a => conj[U t] a) '' M = M)
    (hUΩ : ∀ t, U t Ω = Ω) {p : ℝ × ℝ}
    (hp : p ∈ jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC)) :
    -p ∈ jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC) := by
  sorry

/-- **The modular form of the inequality on `MΩ`.** Under (P),
`⟪ψ, F(K)ψ⟫ ≥ ⟪Δ^{1/2}ψ, F(K)Δ^{1/2}ψ⟫` for every `ψ = QΩ`, `Q ∈ M`.

Blueprint: lmm:pw-modular-inequality-algebra -/
theorem inner_passivityFunction_modularOperatorSqrt_le_of_mem {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U) (hUM : ∀ t, (fun a => conj[U t] a) '' M = M)
    (hUΩ : ∀ t, U t Ω = Ω) (hP : IsInfinitesimallyPassive M Ω U) {Q : H →L[ℂ] H} (hQ : Q ∈ M)
    (h : Q Ω ∈ (Δs).domain) :
    (⟪Δs ⟨Q Ω, h⟩, F[Ksa] (Δs ⟨Q Ω, h⟩)⟫_ℂ).re ≤ (⟪Q Ω, F[Ksa] (Q Ω)⟫_ℂ).re := by
  sorry

/-- **The modular form of the inequality.** Under (P),
`⟪ψ, F(K)ψ⟫ ≥ ⟪Δ^{1/2}ψ, F(K)Δ^{1/2}ψ⟫` for every `ψ ∈ Dom(Δ^{1/2})`.

Blueprint: lmm:pw-modular-inequality -/
theorem inner_passivityFunction_modularOperatorSqrt_le {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U) (hUM : ∀ t, (fun a => conj[U t] a) '' M = M)
    (hUΩ : ∀ t, U t Ω = Ω) (hP : IsInfinitesimallyPassive M Ω U) {ψ : H}
    (h : ψ ∈ (Δs).domain) :
    (⟪Δs ⟨ψ, h⟩, F[Ksa] (Δs ⟨ψ, h⟩)⟫_ℂ).re ≤ (⟪ψ, F[Ksa] ψ⟫_ℂ).re := by
  sorry

/-- **`F(K)` on a spectral subspace of `K`.** Let `I` be a Borel set, `m = inf_I F` and
`M = sup_I F`, `F(λ) = λ e^{-λ²/2}`. If `ξ = E_K(I)ξ`, then `⟪ξ, F(K)ξ⟫` is real and
`m ‖ξ‖² ≤ ⟪ξ, F(K)ξ⟫ ≤ M ‖ξ‖²`. The blueprint takes `I` bounded; this is not needed, since `F`
is bounded on `ℝ`.

Blueprint: lmm:pw-quadratic-bounds -/
theorem _root_.Hilbert6.Spectral.Unbounded.inner_passivityFunction_bounds {K : H →ₗ.[ℂ] H}
    (hK : IsSelfAdjoint K) {I : Set ℝ} (hI : MeasurableSet I)
    {ξ : H} (hξ : spectralMeasure hK I ξ = ξ) :
    (((⟪ξ, F[hK] ξ⟫_ℂ).re : ℝ) : ℂ) = ⟪ξ, F[hK] ξ⟫_ℂ ∧
      sInf (𝔽 '' I) * ‖ξ‖ ^ 2 ≤ (⟪ξ, F[hK] ξ⟫_ℂ).re ∧
      (⟪ξ, F[hK] ξ⟫_ℂ).re ≤ sSup (𝔽 '' I) * ‖ξ‖ ^ 2 := by
  sorry

/-- For `ε₀ > 0` and `b > 0` there is `δ ∈ (0, ε₀)` such that `sup_I F < e^b inf_I F` on
`I = (ε₀ - δ, ε₀ + δ)`, `F(λ) = λ e^{-λ²/2}`.

Blueprint: lmm:pw-ratio-interval -/
theorem _root_.Hilbert6.exists_sSup_passivityFunction_lt {ε₀ b : ℝ} (hε₀ : 0 < ε₀) (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε₀ ∧
      sSup (𝔽 '' Set.Ioo (ε₀ - δ) (ε₀ + δ)) <
        Real.exp b * sInf (𝔽 '' Set.Ioo (ε₀ - δ) (ε₀ + δ)) := by
  sorry

/-- **`Σ` misses the open first quadrant.** Under (P), no `(ε₀, λ₀)` with `ε₀ > 0` and
`λ₀ > 0` lies in the joint spectrum of `K` and `log Δ`.

Blueprint: lmm:pw-passive-quadrant -/
theorem not_mem_jointSpectrum_of_pos {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U) (hUM : ∀ t, (fun a => conj[U t] a) '' M = M)
    (hUΩ : ∀ t, U t Ω = Ω) (hP : IsInfinitesimallyPassive M Ω U) {ε₀ l₀ : ℝ} (hε₀ : 0 < ε₀)
    (hl₀ : 0 < l₀) :
    (ε₀, l₀) ∉ jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC) := by
  sorry

/-- **The spectral inclusion.** Under (P), the joint spectrum `Σ` of `K` and `log Δ` lies in
`Σ^passive = {(ε, λ) | ελ ≤ 0}` and is invariant under `(ε, λ) ↦ (-ε, -λ)` (Theorem 3.1 of
Pusz–Woronowicz, p. 285, with `E = 1`).

Blueprint: thrm:pw-spectral-inclusion -/
theorem jointSpectrum_subset_passive {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U) (hUM : ∀ t, (fun a => conj[U t] a) '' M = M)
    (hUΩ : ∀ t, U t Ω = Ω) (hP : IsInfinitesimallyPassive M Ω U) :
    jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC) ⊆
        {p : ℝ × ℝ | p.1 * p.2 ≤ 0} ∧
      ∀ p ∈ jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC),
        -p ∈ jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC) := by
  sorry

/-! ### Spectral supports -/

/-- Two sets `S, T ⊆ ℝ` are *`C`-separated* if there is `δ > 0` with `|t - s - c| ≥ δ` for all
`t ∈ T`, `s ∈ S` and `c ∈ C`.

Blueprint: def:arveson-spectral-support -/
def IsSpectrallySeparated (C S T : Set ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ T, ∀ s ∈ S, ∀ c ∈ C, δ ≤ |t - s - c|

/-- A bounded operator `Q` has *`A`-spectral support in `C`*, for a self-adjoint `A`, if
`E_A(T) Q E_A(S) = 0` for all `C`-separated Borel sets `S, T`. The blueprint's
`Sp Q ⊆ C₁ × C₂` is the conjunction of `K`-spectral support in `C₁` and `log Δ`-spectral support
in `C₂`.

Blueprint: def:arveson-spectral-support -/
def HasSpectralSupportIn {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (C : Set ℝ) (Q : H →L[ℂ] H) :
    Prop :=
  ∀ S T : Set ℝ, MeasurableSet S → MeasurableSet T → IsSpectrallySeparated C S T →
    spectralMeasure hA T * Q * spectralMeasure hA S = 0

/-- If `E_A(T) Q E_A(S) = 0` for all bounded `C`-separated Borel sets `S, T`, then `Q` has
`A`-spectral support in `C`.

Blueprint: lmm:arveson-support-bounded-test -/
theorem hasSpectralSupportIn_of_isBounded {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {C : Set ℝ}
    {Q : H →L[ℂ] H}
    (h : ∀ S T : Set ℝ, MeasurableSet S → MeasurableSet T → Bornology.IsBounded S →
      Bornology.IsBounded T → IsSpectrallySeparated C S T →
        spectralMeasure hA T * Q * spectralMeasure hA S = 0) :
    HasSpectralSupportIn hA C Q := by
  sorry

/-- **Fourier inversion for `f̂(λ) = ∫ f(t) e^{itλ} dt`.** For a Schwartz function `h`, `ĥ` is
Schwartz and `h(y) = (2π)⁻¹ ∫ ĥ(a) e^{-iya} da`; conversely, for a Schwartz `φ` the function
`g(y) = (2π)⁻¹ ∫ φ(a) e^{-iya} da` is Schwartz with `ĝ = φ`.

Blueprint: lmm:fourier-inversion-convention -/
theorem _root_.Hilbert6.fourierAverage_inversion :
    (∀ h : SchwartzMap ℝ ℂ, ∃ hh : SchwartzMap ℝ ℂ, ⇑hh = ℱ[h] ∧
      ∀ y : ℝ, h y = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ a : ℝ, ℱ[h] a * Complex.exp (-(Complex.I * (y : ℂ) * (a : ℂ)))) ∧
    ∀ φ : SchwartzMap ℝ ℂ, ∃ g : SchwartzMap ℝ ℂ,
      (∀ y : ℝ, g y = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ a : ℝ, φ a * Complex.exp (-(Complex.I * (y : ℂ) * (a : ℂ)))) ∧ ℱ[g] = ⇑φ := by
  sorry

/-- **Smooth bumps.** For compact `S ⊆ ℝ` and `δ > 0` there is a smooth `φ : ℝ → [0, 1]` with
`φ = 1` on `S`, `φ = 0` off the `δ`-thickening `S^δ`, and compact support.

Blueprint: lmm:smooth-bump -/
theorem _root_.Hilbert6.exists_contDiff_bump_thickening {S : Set ℝ} (hS : IsCompact S) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ S, φ x = 1) ∧ (∀ x ∉ Metric.thickening δ S, φ x = 0) ∧ HasCompactSupport φ := by
  sorry

/-- **Smooth bumps are Fourier transforms of Schwartz functions.** For compact `S ⊆ ℝ` and
`δ > 0` there is a Schwartz `g` with `ĝ` real, `0 ≤ ĝ ≤ 1`, `ĝ = 1` on `S` and `ĝ = 0` off `S^δ`.

Blueprint: lmm:smooth-bump-fourier -/
theorem _root_.Hilbert6.exists_schwartz_fourierAverage_bump {S : Set ℝ} (hS : IsCompact S)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : SchwartzMap ℝ ℂ, (∀ x, (((ℱ[g] x).re : ℝ) : ℂ) = ℱ[g] x) ∧
      (∀ x, 0 ≤ (ℱ[g] x).re ∧ (ℱ[g] x).re ≤ 1) ∧ (∀ x ∈ S, ℱ[g] x = 1) ∧
      ∀ x ∉ Metric.thickening δ S, ℱ[g] x = 0 := by
  sorry

/-- **The Fourier kernel as a double integral.** For Schwartz `f, g, h`, the kernel
`κ(u, w) = ∫ h(u - x) f(x) g(x + w) dx` equals
`(4π²)⁻¹ ∬ ĥ(a) ĝ(b) f̂(a - b) e^{-i(ua + wb)} da db`.

Blueprint: lmm:fourier-kernel-integral -/
theorem _root_.Hilbert6.integral_fourierKernel_eq (f g h : SchwartzMap ℝ ℂ) (u w : ℝ) :
    ∫ x : ℝ, h (u - x) * f x * g (x + w) =
      ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ a : ℝ, ∫ b : ℝ,
        ℱ[h] a * ℱ[g] b * ℱ[f] (a - b) *
          Complex.exp (-(Complex.I * ((u : ℂ) * (a : ℂ) + (w : ℂ) * (b : ℂ)))) := by
  sorry

/-- **A vanishing Fourier kernel.** For Schwartz `f, g, h` with `ĥ(a) ĝ(b) f̂(a - b) = 0` for all
`a, b`, the kernel `κ(u, w) = ∫ h(u - x) f(x) g(x + w) dx` vanishes identically.

Blueprint: lmm:fourier-kernel-vanishes -/
theorem _root_.Hilbert6.integral_fourierKernel_eq_zero {f g h : SchwartzMap ℝ ℂ}
    (hfgh : ∀ a b : ℝ, ℱ[h] a * ℱ[g] b * ℱ[f] (a - b) = 0) (u w : ℝ) :
    ∫ x : ℝ, h (u - x) * f x * g (x + w) = 0 := by
  sorry

/-- **Separated supports kill the kernel.** Let `S, T` be `C`-separated with constant `δ`, and
let `ĝ = 0` off `(closure S)^{δ/3}`, `ĥ = 0` off `(closure T)^{δ/3}` and `f̂ = 0` off `C`. Then
`ĥ(a) ĝ(b) f̂(a - b) = 0` for all `a, b`.

Blueprint: lmm:separated-kernel-support -/
theorem _root_.Hilbert6.fourierAverage_mul_eq_zero_of_separated {C S T : Set ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hST : ∀ t ∈ T, ∀ s ∈ S, ∀ c ∈ C, δ ≤ |t - s - c|) {f g h : SchwartzMap ℝ ℂ}
    (hg : ∀ b ∉ Metric.thickening (δ / 3) (closure S), ℱ[g] b = 0)
    (hh : ∀ a ∉ Metric.thickening (δ / 3) (closure T), ℱ[h] a = 0)
    (hf : ∀ c ∉ C, ℱ[f] c = 0) (a b : ℝ) :
    ℱ[h] a * ℱ[g] b * ℱ[f] (a - b) = 0 := by
  sorry

/-- **The sandwich integrand is integrable.** For a strongly continuous one-parameter unitary
group `V`, a bounded `Q`, Schwartz `f, g, h` and `ξ ∈ H`, the map
`(x, y, z) ↦ h(y) f(x) g(z) V(x + y) Q V(z - x) ξ` is Bochner integrable on `ℝ³`.

Blueprint: lmm:flow-smoothing-triple-integrable -/
theorem integrable_flowSmoothing_sandwich {V : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hV : IsOneParameterUnitaryGroup V) (hVc : IsStronglyContinuous V) (Q : H →L[ℂ] H)
    (f g h : SchwartzMap ℝ ℂ) (ξ : H) :
    Integrable fun p : ℝ × ℝ × ℝ =>
      (h p.2.1 * f p.1 * g p.2.2) • V (p.1 + p.2.1) (Q (V (p.2.2 - p.1) ξ)) := by
  sorry

/-- **A sandwiched smoothing as a triple integral.** For `V(t) = e^{itA}`, a bounded `Q`,
Schwartz `f, g, h` and `ξ ∈ H`,
`∫_{ℝ³} h(y) f(x) g(z) V(x + y) Q V(z - x) ξ = ĥ(A) Q^V_f ĝ(A) ξ`.

Blueprint: lmm:flow-smoothing-triple-integral -/
theorem integral_flowSmoothing_sandwich {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (Q : H →L[ℂ] H) (f g h : SchwartzMap ℝ ℂ) (ξ : H) :
    ∫ p : ℝ × ℝ × ℝ,
        (h p.2.1 * f p.1 * g p.2.2) •
          expUnitary hA (p.1 + p.2.1) (Q (expUnitary hA (p.2.2 - p.1) ξ)) =
      (spectralMeasure hA).integral ℱ[h]
        (flowSmoothing (expUnitary hA) Q f ((spectralMeasure hA).integral ℱ[g] ξ)) := by
  sorry

/-- **The kernel of a sandwiched smoothing.** For `V(t) = e^{itA}`, a bounded `Q`, Schwartz
`f, g, h` and `ξ ∈ H`, `ĥ(A) Q^V_f ĝ(A) ξ = ∬ κ(u, w) V(u) Q V(w) ξ du dw` with
`κ(u, w) = ∫ h(u - x) f(x) g(x + w) dx`.

Blueprint: lmm:flow-smoothing-kernel -/
theorem fourierAverage_flowSmoothing_eq_integral_kernel {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (Q : H →L[ℂ] H) (f g h : SchwartzMap ℝ ℂ) (ξ : H) :
    (spectralMeasure hA).integral ℱ[h]
        (flowSmoothing (expUnitary hA) Q f ((spectralMeasure hA).integral ℱ[g] ξ)) =
      ∫ p : ℝ × ℝ, (∫ x : ℝ, h (p.1 - x) * f x * g (x + p.2)) •
        expUnitary hA p.1 (Q (expUnitary hA p.2 ξ)) := by
  sorry

/-- **Smoothings are spectrally localized.** For `V(t) = e^{itA}` and a Schwartz `f` with
`f̂ = 0` off a compact `C`, every smoothing `Q^V_f` has `A`-spectral support in `C`.

Blueprint: lmm:flow-smoothing-spectral-support -/
theorem hasSpectralSupportIn_flowSmoothing {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f : SchwartzMap ℝ ℂ} {C : Set ℝ} (hC : IsCompact C) (hf : ∀ x ∉ C, ℱ[f] x = 0)
    (Q : H →L[ℂ] H) :
    HasSpectralSupportIn hA C (flowSmoothing (expUnitary hA) Q f) := by
  sorry

/-- **Spectral supports under commuting operations.** If `Q` has `A`-spectral support in `C` and
`V` is a strongly continuous one-parameter unitary group whose operators commute with every
`E_A(B)`, then `V(t) Q V(t)*` and every smoothing `Q^V_f`, `f` integrable, have `A`-spectral
support in `C`.

Blueprint: lmm:arveson-support-transport -/
theorem HasSpectralSupportIn.conj_flowSmoothing {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {C : Set ℝ} {Q : H →L[ℂ] H} (hQ : HasSpectralSupportIn hA C Q) {V : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hV : IsOneParameterUnitaryGroup V) (hVc : IsStronglyContinuous V)
    (hVA : ∀ (t : ℝ) (B : Set ℝ) (ψ : H), V t (spectralMeasure hA B ψ) =
      spectralMeasure hA B (V t ψ)) :
    (∀ t : ℝ, HasSpectralSupportIn hA C (conj[V t] Q)) ∧
      ∀ f : ℝ → ℂ, Integrable f → HasSpectralSupportIn hA C (flowSmoothing V Q f) := by
  sorry

/-- If `Sp Q ⊆ C₁ × C₂`, that is `Q` has `K`-spectral support in `C₁` and `log Δ`-spectral
support in `C₂`, then `Sp α_t(Q) ⊆ C₁ × C₂` for every `t`, with `α_t(Q) = U(t) Q U(t)*`.

Blueprint: lmm:arveson-support-transport -/
theorem hasSpectralSupportIn_conj_implementedFlow {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U) (hUM : ∀ t, (fun a => conj[U t] a) '' M = M)
    (hUΩ : ∀ t, U t Ω = Ω) {C₁ C₂ : Set ℝ} {Q : H →L[ℂ] H}
    (hQ₁ : HasSpectralSupportIn Ksa C₁ Q)
    (hQ₂ : HasSpectralSupportIn (isSelfAdjoint_modularOperator_log hM hΩ C hC) C₂ Q) (t : ℝ) :
    HasSpectralSupportIn Ksa C₁ (conj[U t] Q) ∧
      HasSpectralSupportIn (isSelfAdjoint_modularOperator_log hM hΩ C hC) C₂ (conj[U t] Q) := by
  sorry

/-- **A vector in a spectral box.** If `(ε₀, λ₀) ∈ Σ` and `I ∋ ε₀`, `J' ∋ λ₀` are open intervals,
then `E_K(I) E_L(J') Q₀Ω ≠ 0` for some `Q₀ ∈ M`.

Blueprint: lmm:arveson-a-vector -/
theorem exists_mem_spectralMeasure_apply_ne_zero {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U) {ε₀ l₀ : ℝ}
    (hp : (ε₀, l₀) ∈ jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC))
    {a b c d : ℝ} (hab : ε₀ ∈ Set.Ioo a b) (hcd : l₀ ∈ Set.Ioo c d) :
    ∃ Q₀ ∈ M, μK (Set.Ioo a b) (μL (Set.Ioo c d) (Q₀ Ω)) ≠ 0 := by
  sorry

/-- **The double smoothing.** For `Q₀ ∈ M` and integrable `f₁, f₂`, let `Q₂ = (Q₀)^Δ_{f₂}` be the
smoothing along `τ ↦ Δ^{iτ}` and `Q = (Q₂)^U_{f₁}`. Then `Q ∈ M` and
`QΩ = f̂₁(K) f̂₂(L) Q₀Ω`, `L = log Δ`.

Blueprint: lmm:arveson-a-double-smoothing -/
theorem flowSmoothing_flowSmoothing_mem_apply {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U) (hUM : ∀ t, (fun a => conj[U t] a) '' M = M)
    (hUΩ : ∀ t, U t Ω = Ω) {Q₀ : H →L[ℂ] H} (hQ₀ : Q₀ ∈ M) {f₁ f₂ : ℝ → ℂ}
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂) :
    flowSmoothing U (flowSmoothing (modularUnitaryGroup hM hΩ C hC) Q₀ f₂) f₁ ∈ M ∧
      flowSmoothing U (flowSmoothing (modularUnitaryGroup hM hΩ C hC) Q₀ f₂) f₁ Ω =
        (μK).integral ℱ[f₁] ((μL).integral ℱ[f₂] (Q₀ Ω)) := by
  sorry

/-- **Cutting off with bumps equal to `1`.** If `h₁, h₂` are bounded measurable with `h₁ = 1` on
`I` and `h₂ = 1` on `J'`, then `E_K(I) E_L(J') h₁(K) h₂(L) = E_K(I) E_L(J')`.

Blueprint: lmm:arveson-a-cutoff -/
theorem spectralMeasure_mul_integral_eq_of_eqOn_one {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U) (hUM : ∀ t, (fun a => conj[U t] a) '' M = M)
    (hUΩ : ∀ t, U t Ω = Ω) {I J' : Set ℝ} {h₁ h₂ : ℝ → ℂ}
    (hh₁ : h₁ ∈ Spectral.BddMeasurable ℝ) (hh₂ : h₂ ∈ Spectral.BddMeasurable ℝ)
    (h₁I : ∀ x ∈ I, h₁ x = 1) (h₂J' : ∀ x ∈ J', h₂ x = 1) :
    μK I * μL J' * (μK).integral h₁ * (μL).integral h₂ = μK I * μL J' := by
  sorry

/-- **The support of the double smoothing.** For a bounded `Q₀` (in the blueprint, `Q₀ ∈ M`) and
Schwartz `f₁, f₂` with `f̂₁ = 0` off a compact `C₁` and `f̂₂ = 0` off a compact `C₂`, the double
smoothing `Q = ((Q₀)^Δ_{f₂})^U_{f₁}` has `Sp Q ⊆ C₁ × C₂`.

Blueprint: lmm:arveson-a-support -/
theorem hasSpectralSupportIn_flowSmoothing_flowSmoothing {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U) (hUM : ∀ t, (fun a => conj[U t] a) '' M = M)
    (hUΩ : ∀ t, U t Ω = Ω) (Q₀ : H →L[ℂ] H) {f₁ f₂ : SchwartzMap ℝ ℂ}
    {C₁ C₂ : Set ℝ} (hC₁ : IsCompact C₁) (hC₂ : IsCompact C₂) (hf₁ : ∀ x ∉ C₁, ℱ[f₁] x = 0)
    (hf₂ : ∀ x ∉ C₂, ℱ[f₂] x = 0) :
    HasSpectralSupportIn Ksa C₁
        (flowSmoothing U (flowSmoothing (modularUnitaryGroup hM hΩ C hC) Q₀ f₂) f₁) ∧
      HasSpectralSupportIn (isSelfAdjoint_modularOperator_log hM hΩ C hC) C₂
        (flowSmoothing U (flowSmoothing (modularUnitaryGroup hM hΩ C hC) Q₀ f₂) f₁) := by
  sorry

/-- **Fact (A): localized operators exist.** If `(ε₀, λ₀) ∈ Σ` and `C₁ = [a, b]`, `C₂ = [c, d]`
are compact intervals with `ε₀` and `λ₀` in their interiors, there is `Q ∈ M` with
`Sp Q ⊆ C₁ × C₂` and `QΩ ≠ 0`.

Blueprint: lmm:arveson-fact-a -/
theorem exists_mem_hasSpectralSupportIn_apply_ne_zero {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U) (hUM : ∀ t, (fun a => conj[U t] a) '' M = M)
    (hUΩ : ∀ t, U t Ω = Ω) {ε₀ l₀ : ℝ}
    (hp : (ε₀, l₀) ∈ jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC))
    {a b c d : ℝ} (hab : ε₀ ∈ Set.Ioo a b) (hcd : l₀ ∈ Set.Ioo c d) :
    ∃ Q ∈ M, HasSpectralSupportIn Ksa (Set.Icc a b) Q ∧
      HasSpectralSupportIn (isSelfAdjoint_modularOperator_log hM hΩ C hC) (Set.Icc c d) Q ∧
      Q Ω ≠ 0 := by
  sorry

/-- **Fact (B): spectral supports add under products.** If `Q` has `A`-spectral support in a
compact `C` and `Q'` in a compact `C'`, then `QQ'` has `A`-spectral support in `C + C'`; applied
to `K` and to `log Δ`, `Sp Q ⊆ C₁ × C₂` and `Sp Q' ⊆ C₁' × C₂'` give
`Sp (QQ') ⊆ (C₁ + C₁') × (C₂ + C₂')`.

Blueprint: lmm:arveson-fact-b -/
theorem HasSpectralSupportIn.mul {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {C C' : Set ℝ}
    (hC : IsCompact C) (hC' : IsCompact C') {Q Q' : H →L[ℂ] H}
    (hQ : HasSpectralSupportIn hA C Q) (hQ' : HasSpectralSupportIn hA C' Q') :
    HasSpectralSupportIn hA (C + C') (Q * Q') := by
  sorry

/-- **A localized operator maps `Ω` into its spectral subspace.** If `Q` has `A`-spectral support
in a compact `C` and `Ω = E_A({0})Ω`, then `QΩ = E_A(C) QΩ`.

Blueprint: lmm:support-vacuum-localization -/
theorem HasSpectralSupportIn.apply_eq_spectralMeasure {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {C : Set ℝ} (hC : IsCompact C) {Q : H →L[ℂ] H} (hQ : HasSpectralSupportIn hA C Q) {Ω : H}
    (hΩ : spectralMeasure hA {0} Ω = Ω) :
    Q Ω = spectralMeasure hA C (Q Ω) := by
  sorry

/-- **Fact (C): localized vectors meet `Σ`.** If `C₁, C₂` are compact, `Sp Q ⊆ C₁ × C₂` and
`QΩ ≠ 0`, then `(C₁ × C₂) ∩ Σ ≠ ∅`.

Blueprint: lmm:arveson-fact-c -/
theorem inter_jointSpectrum_nonempty_of_hasSpectralSupportIn {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1) {U : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hU : IsOneParameterUnitaryGroup U) (hUc : IsStronglyContinuous U)
    (hUM : ∀ t, (fun a => conj[U t] a) '' M = M) (hUΩ : ∀ t, U t Ω = Ω) {C₁ C₂ : Set ℝ}
    (hC₁ : IsCompact C₁) (hC₂ : IsCompact C₂) {Q : H →L[ℂ] H}
    (hQ₁ : HasSpectralSupportIn Ksa C₁ Q)
    (hQ₂ : HasSpectralSupportIn (isSelfAdjoint_modularOperator_log hM hΩ C hC) C₂ Q)
    (hQΩ : Q Ω ≠ 0) :
    (C₁ ×ˢ C₂ ∩ jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC)).Nonempty := by
  sorry

/-! ### Semi-additivity and the theorem of Pusz and Woronowicz -/

/-- **The Gaussian damping tends to the projection onto `ker K`.** For self-adjoint `K` and every
`φ`, `γ_b(K)φ → E_K({0})φ` as `b → 0⁺`, with `γ_b(λ) = e^{-λ²/4b}`.

Blueprint: lmm:gaussian-damping-limit -/
theorem _root_.Hilbert6.Spectral.Unbounded.tendsto_integral_gaussianDamping {K : H →ₗ.[ℂ] H}
    (hK : IsSelfAdjoint K) (φ : H) :
    Tendsto (fun b : ℝ =>
        (spectralMeasure hK).integral (fun x : ℝ => ((gaussianDamping b x : ℝ) : ℂ)) φ)
      (𝓝[>] 0) (𝓝 (spectralMeasure hK {0} φ)) := by
  sorry

/-- For the generator `K` of `U`, `E_K({0})Ω = Ω` when `U(t)Ω = Ω`; if moreover `Ω` is a unit
vector and the unique invariant vector of `U`, then `E_K({0})φ = ⟪Ω, φ⟫ Ω` for every `φ`. This is
the `K`-part of `spectralMeasure_zero_apply_vector`, without modular data.

Blueprint: lmm:pw-vacuum-spectral -/
theorem spectralMeasure_generator_zero_apply {Ω : H} {U : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hU : IsOneParameterUnitaryGroup U) (hUc : IsStronglyContinuous U) (hUΩ : ∀ t, U t Ω = Ω) :
    μK {0} Ω = Ω ∧
      (‖Ω‖ = 1 → IsUniqueInvariantVector U Ω → ∀ φ : H, μK {0} φ = ⟪Ω, φ⟫_ℂ • Ω) := by
  sorry

/-- **The mean ergodic step.** If `Ω` is the unique invariant vector of `U` and
`⟪ψ, U(t)φ⟫ = 0` for all `t`, then `⟪ψ, Ω⟫ ⟪Ω, φ⟫ = 0` ((4.3) of Pusz–Woronowicz, p. 288, for
`G = ℝ`).

Blueprint: lmm:pw-ergodic-mean -/
theorem inner_mul_inner_eq_zero_of_forall_inner_eq_zero {Ω : H} (hΩ1 : ‖Ω‖ = 1)
    {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U) (hUc : IsStronglyContinuous U)
    (hUΩ : ∀ t, U t Ω = Ω) (hUniq : IsUniqueInvariantVector U Ω) {ψ φ : H}
    (h : ∀ t : ℝ, ⟪ψ, U t φ⟫_ℂ = 0) :
    ⟪ψ, Ω⟫_ℂ * ⟪Ω, φ⟫_ℂ = 0 := by
  sorry

/-- **Products along the flow do not annihilate `Ω`.** If `Ω` is the unique invariant vector of
`U` and `Q', Q'' ∈ M` with `Q'Ω ≠ 0` and `Q'' ≠ 0`, then `Q' α_t(Q'') Ω ≠ 0` for some `t`, with
`α_t(Q'') = U(t) Q'' U(t)*` ((4.5) of Pusz–Woronowicz, p. 288).

Blueprint: lmm:pw-product-nonvanishing -/
theorem exists_apply_conj_apply_ne_zero {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (hΩ1 : ‖Ω‖ = 1)
    {U : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hU : IsOneParameterUnitaryGroup U) (hUc : IsStronglyContinuous U)
    (hUM : ∀ t, (fun a => conj[U t] a) '' M = M) (hUΩ : ∀ t, U t Ω = Ω)
    (hUniq : IsUniqueInvariantVector U Ω) {Q' Q'' : H →L[ℂ] H} (hQ' : Q' ∈ M) (hQ'' : Q'' ∈ M)
    (hQ'Ω : Q' Ω ≠ 0) (hQ''0 : Q'' ≠ 0) :
    ∃ t : ℝ, Q' ((conj[U t] Q'') Ω) ≠ 0 := by
  sorry

/-- **Choosing intervals with a given sum.** If an open interval `(a, b)` contains `x' + x''`,
there are compact intervals `C' = [c', d'] ∋ x'` and `C'' = [c'', d''] ∋ x''`, with `x'` and
`x''` interior, such that `C' + C'' ⊆ (a, b)`.

Blueprint: lmm:interval-sum-choice -/
theorem _root_.Hilbert6.exists_Icc_add_Icc_subset_Ioo {x' x'' a b : ℝ}
    (h : x' + x'' ∈ Set.Ioo a b) :
    ∃ c' d' c'' d'' : ℝ, x' ∈ Set.Ioo c' d' ∧ x'' ∈ Set.Ioo c'' d'' ∧
      Set.Icc c' d' + Set.Icc c'' d'' ⊆ Set.Ioo a b := by
  sorry

/-- **`Σ` is semi-additive.** If `Ω` is the unique invariant vector of `U` and `p', p'' ∈ Σ`,
then `p' + p'' ∈ Σ` (Proposition 4.2 of Pusz–Woronowicz, p. 287, with `G = ℝ` and `E = 1`).

Blueprint: prpstn:pw-semi-additive -/
theorem add_mem_jointSpectrum {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1) {U : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hU : IsOneParameterUnitaryGroup U) (hUc : IsStronglyContinuous U)
    (hUM : ∀ t, (fun a => conj[U t] a) '' M = M) (hUΩ : ∀ t, U t Ω = Ω)
    (hUniq : IsUniqueInvariantVector U Ω) {p' p'' : ℝ × ℝ}
    (hp' : p' ∈ jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC))
    (hp'' : p'' ∈ jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC)) :
    p' + p'' ∈ jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC) := by
  sorry

/-- **Lattices meet the open first quadrant.** If `p, q ∈ ℝ²` are linearly independent, there
are `n, m ∈ ℤ` with both coordinates of `np + mq` positive.

Blueprint: lmm:lattice-open-quadrant -/
theorem _root_.Hilbert6.exists_int_smul_add_int_smul_pos {p q : ℝ × ℝ}
    (hpq : LinearIndependent ℝ ![p, q]) :
    ∃ n m : ℤ, 0 < ((n : ℝ) • p + (m : ℝ) • q).1 ∧ 0 < ((n : ℝ) • p + (m : ℝ) • q).2 := by
  sorry

/-- **`Σ` is closed under integer combinations.** With `Ω` the unique invariant vector of `U`,
if `p, q ∈ Σ` then `np + mq ∈ Σ` for all `n, m ∈ ℤ`, not both `0`. The blueprint states this
under (P), but only the symmetry of `Σ` (`neg_mem_jointSpectrum`) is used, which holds without it.

Blueprint: lmm:pw-joint-spectrum-lattice -/
theorem int_smul_add_int_smul_mem_jointSpectrum {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1) {U : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hU : IsOneParameterUnitaryGroup U) (hUc : IsStronglyContinuous U)
    (hUM : ∀ t, (fun a => conj[U t] a) '' M = M) (hUΩ : ∀ t, U t Ω = Ω)
    (hUniq : IsUniqueInvariantVector U Ω) {p q : ℝ × ℝ}
    (hp : p ∈ jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC))
    (hq : q ∈ jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC)) {n m : ℤ}
    (hnm : ¬(n = 0 ∧ m = 0)) :
    (n : ℝ) • p + (m : ℝ) • q ∈
      jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC) := by
  sorry

/-- **Points of `Σ` are pairwise linearly dependent.** Under (P), with `Ω` the unique invariant
vector of `U`, any two points of `Σ` are linearly dependent.

Blueprint: lmm:pw-joint-spectrum-dependent -/
theorem not_linearIndependent_of_mem_jointSpectrum {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1) {U : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hU : IsOneParameterUnitaryGroup U) (hUc : IsStronglyContinuous U)
    (hUM : ∀ t, (fun a => conj[U t] a) '' M = M) (hUΩ : ∀ t, U t Ω = Ω)
    (hP : IsInfinitesimallyPassive M Ω U) (hUniq : IsUniqueInvariantVector U Ω) {p q : ℝ × ℝ}
    (hp : p ∈ jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC))
    (hq : q ∈ jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC)) :
    ¬LinearIndependent ℝ ![p, q] := by
  sorry

/-- **Pairwise dependent passive sets lie on a line.** If `P ⊆ {ελ ≤ 0}` has pairwise linearly
dependent points, then `P ⊆ {0} × ℝ`, or `P ⊆ {(ε, -βε)}` for some `β ≥ 0`.

Blueprint: lmm:dependent-passive-line -/
theorem _root_.Hilbert6.subset_line_of_not_linearIndependent {P : Set (ℝ × ℝ)}
    (hP : P ⊆ {p : ℝ × ℝ | p.1 * p.2 ≤ 0})
    (hdep : ∀ p ∈ P, ∀ q ∈ P, ¬LinearIndependent ℝ ![p, q]) :
    P ⊆ {p : ℝ × ℝ | p.1 = 0} ∨ ∃ β : ℝ, 0 ≤ β ∧ P ⊆ {p : ℝ × ℝ | p.2 = -(β * p.1)} := by
  sorry

/-- **`Σ` lies on a line.** Under (P), with `Ω` the unique invariant vector of `U`, either
`Σ ⊆ {0} × ℝ` or `Σ ⊆ {(ε, -βε)}` for some `β ≥ 0` (case 1 of the proof of Lemma 4.1 of
Pusz–Woronowicz, p. 287).

Blueprint: lmm:pw-joint-spectrum-line -/
theorem jointSpectrum_subset_line {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1) {U : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hU : IsOneParameterUnitaryGroup U) (hUc : IsStronglyContinuous U)
    (hUM : ∀ t, (fun a => conj[U t] a) '' M = M) (hUΩ : ∀ t, U t Ω = Ω)
    (hP : IsInfinitesimallyPassive M Ω U) (hUniq : IsUniqueInvariantVector U Ω) :
    jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC) ⊆
        {p : ℝ × ℝ | p.1 = 0} ∨
      ∃ β : ℝ, 0 ≤ β ∧ jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC) ⊆
        {p : ℝ × ℝ | p.2 = -(β * p.1)} := by
  sorry

/-- **A vertical joint spectrum gives a trivial flow.** If `Σ ⊆ {0} × ℝ`, then `U(t) = 1` for
every `t`.

Blueprint: lmm:pw-joint-spectrum-vertical -/
theorem eq_refl_of_jointSpectrum_subset_vertical {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U) (hUM : ∀ t, (fun a => conj[U t] a) '' M = M)
    (hUΩ : ∀ t, U t Ω = Ω)
    (hJS : jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC) ⊆
      {p : ℝ × ℝ | p.1 = 0}) (t : ℝ) :
    U t = LinearIsometryEquiv.refl ℂ H := by
  sorry

/-- **Approximate eigenvectors.** For self-adjoint `A`, `c ∈ ℝ`, `δ > 0` and `ψ = E_A(I)ψ` with
`I ⊆ [c - δ, c + δ]` Borel, `‖e^{itA}ψ - e^{itc}ψ‖ ≤ |t| δ ‖ψ‖` for every `t`.

Blueprint: lmm:approximate-eigenvector -/
theorem _root_.Hilbert6.Spectral.Unbounded.norm_expUnitary_sub_le {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {c δ : ℝ} (hδ : 0 < δ) {I : Set ℝ} (hI : MeasurableSet I)
    (hIc : I ⊆ Set.Icc (c - δ) (c + δ)) {ψ : H} (hψ : spectralMeasure hA I ψ = ψ) (t : ℝ) :
    ‖expUnitary hA t ψ - Complex.exp (Complex.I * (t : ℂ) * (c : ℂ)) • ψ‖ ≤
      |t| * δ * ‖ψ‖ := by
  sorry

/-- **The cell estimate.** Let `β ≥ 0` with `Σ ⊆ {(ε, -βε)}`, `τ ∈ ℝ`, and `I = [a, a + δ)`,
`J' = [c, c + δ)` half-open intervals of length `δ > 0`. Then
`‖(Δ^{iτ} - U(-βτ))ψ‖ ≤ (1 + β)|τ| δ ‖ψ‖` for every `ψ = E_K(I) E_L(J')ψ`.

Blueprint: lmm:pw-cell-estimate -/
theorem norm_modularUnitaryGroup_sub_le_of_mem_cell {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U) (hUM : ∀ t, (fun a => conj[U t] a) '' M = M)
    (hUΩ : ∀ t, U t Ω = Ω) {β : ℝ} (hβ : 0 ≤ β)
    (hJS : jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC) ⊆
      {p : ℝ × ℝ | p.2 = -(β * p.1)}) (τ : ℝ) {a c δ : ℝ} (hδ : 0 < δ) {ψ : H}
    (hψ : μK (Set.Ico a (a + δ)) (μL (Set.Ico c (c + δ)) ψ) = ψ) :
    ‖Δit[τ] ψ - U (-(β * τ)) ψ‖ ≤ (1 + β) * |τ| * δ * ‖ψ‖ := by
  sorry

/-- **The grid estimate.** Let `X` commute with every `E_K(I)` and `E_L(J')`, `c ≥ 0`, `n ≥ 1`,
`δ = 1/n`, with `‖Xψ‖ ≤ cδ‖ψ‖` whenever `ψ = E_K(I) E_L(J')ψ` for half-open intervals `I, J'`
of length `δ`. Then `‖X E_K([-N, N)) E_L([-N, N)) φ‖ ≤ cδ‖φ‖` for all `N ≥ 1` and `φ`.

Blueprint: lmm:pw-grid-estimate -/
theorem norm_apply_spectralMeasure_Ico_le {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U) (hUM : ∀ t, (fun a => conj[U t] a) '' M = M)
    (hUΩ : ∀ t, U t Ω = Ω) {X : H →L[ℂ] H}
    (hXK : ∀ (I : Set ℝ) (ψ : H), X (μK I ψ) = μK I (X ψ))
    (hXL : ∀ (J' : Set ℝ) (ψ : H), X (μL J' ψ) = μL J' (X ψ)) {c : ℝ} (hc : 0 ≤ c) {n : ℕ}
    (hn : 1 ≤ n)
    (hcell : ∀ (a b : ℝ) (ψ : H),
      μK (Set.Ico a (a + (n : ℝ)⁻¹)) (μL (Set.Ico b (b + (n : ℝ)⁻¹)) ψ) = ψ →
        ‖X ψ‖ ≤ c * (n : ℝ)⁻¹ * ‖ψ‖)
    {N : ℕ} (hN : 1 ≤ N) (φ : H) :
    ‖X (μK (Set.Ico (-(N : ℝ)) N) (μL (Set.Ico (-(N : ℝ)) N) φ))‖ ≤ c * (n : ℝ)⁻¹ * ‖φ‖ := by
  sorry

/-- **A joint spectrum on a line gives `Δ^{iτ} = U(-βτ)`.** If `β ≥ 0` and
`Σ ⊆ {(ε, -βε)}`, then `Δ^{iτ} = U(-βτ)` for every `τ`, that is, `Δ = e^{-βK}`.

Blueprint: lmm:pw-joint-spectrum-line-group -/
theorem modularUnitaryGroup_eq_of_jointSpectrum_subset_line {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U) (hUM : ∀ t, (fun a => conj[U t] a) '' M = M)
    (hUΩ : ∀ t, U t Ω = Ω) {β : ℝ} (hβ : 0 ≤ β)
    (hJS : jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC) ⊆
      {p : ℝ × ℝ | p.2 = -(β * p.1)}) (τ : ℝ) :
    Δit[τ] = U (-(β * τ)) := by
  sorry

/-- **The spectral dichotomy.** Under (P), with `Ω` the unique invariant vector of `U`, either
`U(t) = 1` for all `t`, or there is `β ≥ 0` with `Δ^{iτ} = U(-βτ)` for all `τ` (the conclusion
`Δ = e^{-βH}` of Lemma 4.1 of Pusz–Woronowicz, p. 287).

Blueprint: prpstn:pw-dichotomy -/
theorem eq_refl_or_modularUnitaryGroup_eq_of_isInfinitesimallyPassive {M : Set (H →L[ℂ] H)}
    {Ω : H} (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1) {U : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hU : IsOneParameterUnitaryGroup U) (hUc : IsStronglyContinuous U)
    (hUM : ∀ t, (fun a => conj[U t] a) '' M = M) (hUΩ : ∀ t, U t Ω = Ω)
    (hP : IsInfinitesimallyPassive M Ω U) (hUniq : IsUniqueInvariantVector U Ω) :
    (∀ t : ℝ, U t = LinearIsometryEquiv.refl ℂ H) ∨
      ∃ β : ℝ, 0 ≤ β ∧ ∀ τ : ℝ, Δit[τ] = U (-(β * τ)) := by
  sorry

/-- **Speeding up a KMS flow.** For a one-parameter group `γ` of `*`-automorphisms of a
C*-algebra, a state `ω`, `β ≥ 0` and `c > 0`: if `ω` is KMS at `β` for `γ`, then it is KMS at
`β / c` for `t ↦ γ_{ct}`.

Blueprint: lmm:kms-rescale-one-way -/
theorem _root_.Hilbert6.AQFT.IsKMSState.comp_mul {A : Type*} [CStarAlgebra A]
    {γ : ℝ → (A ≃⋆ₐ[ℂ] A)} (hγ : Hilbert6.AQFT.IsOneParameterAut γ) {ω : Hilbert6.GNS.State A}
    {β c : ℝ} (hβ : 0 ≤ β) (hc : 0 < c) (h : Hilbert6.AQFT.IsKMSState γ β ω) :
    Hilbert6.AQFT.IsKMSState (fun t => γ (c * t)) (β / c) ω := by
  sorry

/-- **Rescaling the KMS condition.** For a one-parameter group `γ` of `*`-automorphisms of a
C*-algebra, a state `ω` and `β > 0`, `ω` is KMS at `β` for `γ` if and only if it is KMS at `1`
for `t ↦ γ_{βt}`.

Blueprint: lmm:kms-time-rescaling -/
theorem _root_.Hilbert6.AQFT.isKMSState_iff_comp_mul {A : Type*} [CStarAlgebra A]
    {γ : ℝ → (A ≃⋆ₐ[ℂ] A)} (hγ : Hilbert6.AQFT.IsOneParameterAut γ) (ω : Hilbert6.GNS.State A)
    {β : ℝ} (hβ : 0 < β) :
    Hilbert6.AQFT.IsKMSState γ β ω ↔ Hilbert6.AQFT.IsKMSState (fun t => γ (β * t)) 1 ω := by
  sorry

/-- **`Δ^{iτ} = U(-βτ)` gives KMS at `β`.** If `β > 0` and `Δ^{iτ} = U(-βτ)` for all `τ`, then
the vector state `ω_Ω` on the modular algebra is KMS at `β` for the flow `α`.

Blueprint: lmm:pw-kms-of-line -/
theorem isKMSState_implementedFlow_of_modularUnitaryGroup_eq {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1) {U : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hU : IsOneParameterUnitaryGroup U) (hUc : IsStronglyContinuous U)
    (hUM : ∀ t, (fun a => conj[U t] a) '' M = M) (hUΩ : ∀ t, U t Ω = Ω) {β : ℝ} (hβ : 0 < β)
    (hline : ∀ τ : ℝ, Δit[τ] = U (-(β * τ))) :
    Hilbert6.AQFT.IsKMSState (implementedFlow hM hUM) β
      (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1) := by
  sorry

/-- **A trivial modular group gives a trace.** If `Δ^{iτ} = 1` for all `τ`, then
`ω_Ω(xy) = ω_Ω(yx)` for all `x, y` in the modular algebra.

Blueprint: lmm:trivial-modular-trace -/
theorem vectorState_mul_comm_of_modularUnitaryGroup_eq_refl {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1)
    (htriv : ∀ τ : ℝ, Δit[τ] = LinearIsometryEquiv.refl ℂ H) (x y : modularAlgebra M) :
    Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1 (x * y) =
      Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1 (y * x) := by
  sorry

/-- **`Δ^{1/2} = 1` gives a trivial modular group.** If `Δ^{1/2}` is the identity, then
`Δ^{it} = 1` for every `t`.

Blueprint: lmm:modular-sqrt-one-trivial -/
theorem modularUnitaryGroup_eq_refl_of_modularOperatorSqrt_eq_id {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (h : Δs = (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤) (t : ℝ) :
    Δit[t] = LinearIsometryEquiv.refl ℂ H := by
  sorry

/-- **A tracial vector state has a trivial modular group.** If `ω_Ω(xy) = ω_Ω(yx)` for all `x, y`
in the modular algebra, then `Δ^{1/2} = 1` and `Δ^{it} = 1` for every `t`.

Blueprint: lmm:trace-modular-trivial -/
theorem modularOperatorSqrt_eq_id_of_vectorState_mul_comm {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1)
    (htr : ∀ x y : modularAlgebra M, Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1 (x * y) =
      Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1 (y * x)) :
    Δs = (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤ ∧
      ∀ t : ℝ, Δit[t] = LinearIsometryEquiv.refl ℂ H := by
  sorry

/-- **A trace is KMS at `β = 0`.** If `ω_Ω(xy) = ω_Ω(yx)` for all `x, y` in the modular
algebra, then `ω_Ω` is KMS at inverse temperature `0` for the flow `α`.

Blueprint: lmm:trace-kms-zero -/
theorem isKMSState_zero_implementedFlow_of_vectorState_mul_comm {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ1 : ‖Ω‖ = 1) {U : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hU : IsOneParameterUnitaryGroup U) (hUc : IsStronglyContinuous U)
    (hUM : ∀ t, (fun a => conj[U t] a) '' M = M) (hUΩ : ∀ t, U t Ω = Ω)
    (htr : ∀ x y : modularAlgebra M, Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1 (x * y) =
      Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1 (y * x)) :
    Hilbert6.AQFT.IsKMSState (implementedFlow hM hUM) 0
      (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1) := by
  sorry

/-- **The theorem of Pusz and Woronowicz.** Let `M` be a von Neumann algebra with a cyclic and
separating unit vector `Ω`, and `U` a strongly continuous one-parameter unitary group with
`U(t) M U(t)* = M` and `U(t)Ω = Ω`, with flow `α_t = Ad U(t)` on the modular algebra. Under (P),
with `Ω` the unique invariant vector of `U`, either the vector state `ω_Ω` is KMS for `α` at some
inverse temperature `β ∈ [0, ∞)`, or `U(t) = 1` for every `t` and then `H = ℂΩ` (Theorem 1.3 of
Pusz–Woronowicz, p. 277).

**Extension:** Pusz–Woronowicz's Theorem 1.3 assumes passivity (Definition 1.1, equivalently
Theorem 2.1); here only its second-order consequence (3.4) on smooth self-adjoint elements,
condition (P), is assumed. That passivity implies (P) is their Theorem 2.1 and expansion
(3.1)–(3.4) in their norm-continuous setting, which is not formalized.

Blueprint: thrm:pusz-woronowicz -/
theorem isKMSState_or_trivial_of_isInfinitesimallyPassive {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1) {U : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hU : IsOneParameterUnitaryGroup U) (hUc : IsStronglyContinuous U)
    (hUM : ∀ t, (fun a => conj[U t] a) '' M = M) (hUΩ : ∀ t, U t Ω = Ω)
    (hP : IsInfinitesimallyPassive M Ω U) (hUniq : IsUniqueInvariantVector U Ω) :
    (∃ β : ℝ, 0 ≤ β ∧ Hilbert6.AQFT.IsKMSState (implementedFlow hM hUM) β
        (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1)) ∨
      ((∀ t : ℝ, U t = LinearIsometryEquiv.refl ℂ H) ∧ ∀ ψ : H, ∃ c : ℂ, ψ = c • Ω) := by
  sorry

end Hilbert6.Modular
