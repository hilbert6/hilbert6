/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.Operators.Modular.TakesakiUniqueness
import Hilbert6.Operators.Modular.Intertwining
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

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
  have h : Hilbert6.AQFT.IsOneParameterAut (implementedFlow hM hUM) := by
    refine ⟨fun a => Subtype.ext ?_, fun s t a => Subtype.ext ?_⟩
    · ext v
      have h0 : (U 0).symm v = v := (U 0).symm_apply_eq.2 (hU.map_zero v).symm
      simp [h0, hU.map_zero]
    · ext v
      have h0 : (U (s + t)).symm v = (U t).symm ((U s).symm v) :=
        (U (s + t)).symm_apply_eq.2 (by rw [hU.map_add]; simp)
      simp [h0, hU.map_add]
  exact ⟨h, fun c => ⟨fun a => by simpa using h.1 a, fun s t a => by
    simpa [mul_add] using h.2 (c * s) (c * t) a⟩⟩

/-- An operator `A` (in the blueprint, an element of `M`) is *smooth* for the flow
`α_t(A) = U(t) A U(t)*` if `t ↦ U(t) A U(t)*` is differentiable at every `t` for the operator norm.

Blueprint: def:pw-smooth -/
def IsFlowSmooth (U : ℝ → (H ≃ₗᵢ[ℂ] H)) (A : H →L[ℂ] H) : Prop :=
  Differentiable ℝ fun t : ℝ => conj[U t] A

/-- The derivative `δ(A)` at `0` of `t ↦ U(t) A U(t)*`, for the operator norm.

Blueprint: def:pw-smooth -/
noncomputable def flowDerivation (U : ℝ → (H ≃ₗᵢ[ℂ] H)) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  deriv (fun t : ℝ => conj[U t] A) 0

omit [CompleteSpace H] in
/-- If `U` is a one-parameter unitary group, `U(t)Ω = Ω` and `A` is smooth for the flow, then
`AΩ ∈ Dom(K)` and `KAΩ = -i δ(A)Ω`, for
the generator `K` of `U`.

Blueprint: lmm:pw-smooth-generator -/
theorem flowSmooth_apply_mem_generator_domain {Ω : H} {U : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hU : IsOneParameterUnitaryGroup U) (hUΩ : ∀ t, U t Ω = Ω) {A : H →L[ℂ] H}
    (hA : IsFlowSmooth U A) :
    ∃ h : A Ω ∈ (generator U).domain,
      generator U ⟨A Ω, h⟩ = -(Complex.I • flowDerivation U A Ω) := by
  have hd := hasDerivAt_iff_tendsto_slope.1 (hA 0).hasDerivAt
  have hc : Continuous fun T : H →L[ℂ] H => -(Complex.I • T Ω) :=
    ((ContinuousLinearMap.apply ℂ H Ω).continuous.const_smul _).neg
  refine (exists_generator_eq_iff U _ _).2 (((hc.tendsto _).comp hd).congr fun t => ?_)
  have h0 : (U 0).symm = LinearIsometryEquiv.refl ℂ H :=
    LinearIsometryEquiv.ext fun v => (U 0).symm_apply_eq.2 (hU.map_zero v).symm
  have hs : (U t).symm Ω = Ω := (U t).symm_apply_eq.2 (hUΩ t).symm
  simp [generatorQuotient, slope, h0, hU.map_zero, hs, RCLike.real_smul_eq_coe_smul (K := ℂ),
    smul_smul, mul_inv_rev, mul_comm]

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
  have hs : IsFlowSmooth U (star B) := by
    have : (fun t : ℝ => conj[U t] (star B)) = fun t => star (conj[U t] B) :=
      funext fun t => (map_star (U t).conjStarAlgEquiv B :)
    unfold IsFlowSmooth
    rw [this]
    exact hB.star
  have hI : Complex.I * (2 * Complex.I)⁻¹ = 2⁻¹ := by field_simp
  have hc : (starRingEnd ℂ) (2 * Complex.I)⁻¹ = -(2 * Complex.I)⁻¹ := by
    simp [map_inv₀, map_ofNat]
  refine ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (fun t : ℝ => conj[U t] ((2⁻¹ : ℂ) • (B + star B))) =
        fun t => (2⁻¹ : ℂ) • ((conj[U t] B) + (conj[U t] (star B))) := funext fun t =>
      ((map_smul (U t).conjStarAlgEquiv _ _).trans
        (congrArg _ (map_add (U t).conjStarAlgEquiv _ _)) :)
    unfold IsFlowSmooth
    rw [this]
    exact (hB.add hs).const_smul (2⁻¹ : ℂ)
  · have : (fun t : ℝ => conj[U t] ((2 * Complex.I)⁻¹ • (B - star B))) =
        fun t => (2 * Complex.I)⁻¹ • ((conj[U t] B) - (conj[U t] (star B))) := funext fun t =>
      ((map_smul (U t).conjStarAlgEquiv _ _).trans
        (congrArg _ (map_sub (U t).conjStarAlgEquiv _ _)) :)
    unfold IsFlowSmooth
    rw [this]
    exact (hB.sub hs).const_smul (2 * Complex.I)⁻¹
  · simp [IsSelfAdjoint, star_smul, add_comm]
  · simp only [IsSelfAdjoint, star_smul, star_sub, star_star, Complex.star_def, hc]
    module
  · rw [smul_smul, hI]; module
  · rw [smul_smul, hI]; module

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
  obtain ⟨-, hs₁, hs₂, hsa₁, hsa₂, -, -⟩ := hB.star_re_im
  set A₁ := (2⁻¹ : ℂ) • (B + star B)
  set A₂ := (2 * Complex.I)⁻¹ • (B - star B)
  set x : (generator U).domain := ⟨B Ω, h₁⟩
  set y : (generator U).domain := ⟨star B Ω, h₂⟩
  set a₁ : (generator U).domain := (2⁻¹ : ℂ) • (x + y)
  set a₂ : (generator U).domain := (2 * Complex.I)⁻¹ • (x - y)
  obtain ⟨S, hS⟩ := (isVonNeumannSet_centralizer hM).2.2.1
  rw [← hS] at hBM
  have hA₁ : A₁ ∈ M := hS ▸ S.smul_mem (S.add_mem hBM (S.star_mem' hBM)) _
  have hA₂ : A₂ ∈ M := hS ▸ S.smul_mem (S.sub_mem hBM (S.star_mem' hBM)) _
  have e₁ : (a₁ : H) = A₁ Ω := by simp [a₁, A₁, x, y]
  have e₂ : (a₂ : H) = A₂ Ω := by simp [a₂, A₂, x, y]
  have p₁ : 0 ≤ (⟪(a₁ : H), generator U a₁⟫_ℂ).re := by
    convert hP A₁ hA₁ hsa₁ hs₁ (e₁ ▸ a₁.property) using 4
  have p₂ : 0 ≤ (⟪(a₂ : H), generator U a₂⟫_ℂ).re := by
    convert hP A₂ hA₂ hsa₂ hs₂ (e₂ ▸ a₂.property) using 4
  have hI : Complex.I * (2 * Complex.I)⁻¹ = 2⁻¹ := by field_simp
  have hx : x = a₁ + Complex.I • a₂ := by
    simp only [a₁, a₂, smul_smul, hI]; module
  have hy : y = a₁ - Complex.I • a₂ := by
    simp only [a₁, a₂, smul_smul, hI]; module
  have key : ∀ u v : (generator U).domain,
      ⟪((u + Complex.I • v : (generator U).domain) : H), generator U (u + Complex.I • v)⟫_ℂ +
        ⟪((u - Complex.I • v : (generator U).domain) : H), generator U (u - Complex.I • v)⟫_ℂ =
      2 * ⟪(u : H), generator U u⟫_ℂ + 2 * ⟪(v : H), generator U v⟫_ℂ := fun u v => by
    rw [LinearPMap.map_add, LinearPMap.map_sub, LinearPMap.map_smul]
    simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, inner_add_left,
      inner_sub_left, inner_add_right, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_I]
    linear_combination (-2 * ⟪(v : H), generator U v⟫_ℂ) * Complex.I_sq
  change 0 ≤ (⟪(x : H), generator U x⟫_ℂ + ⟪(y : H), generator U y⟫_ℂ).re
  clear_value a₁ a₂ x y
  rw [hx, hy, key]
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero]
  linarith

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

omit [CompleteSpace H] in
private lemma norm_flowSmoothing_integrand_le (V : ℝ → (H ≃ₗᵢ[ℂ] H)) (Q : H →L[ℂ] H) (f : ℝ → ℂ)
    (ψ : H) (t : ℝ) : ‖f t • V t (Q ((V t).symm ψ))‖ ≤ ‖f t‖ * (‖Q‖ * ‖ψ‖) := by
  rw [norm_smul, LinearIsometryEquiv.norm_map]
  gcongr
  exact (Q.le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

omit [CompleteSpace H] in
private lemma symm_apply_eq_neg {V : ℝ → (H ≃ₗᵢ[ℂ] H)} (hV : IsOneParameterUnitaryGroup V)
    (t : ℝ) (ψ : H) : (V t).symm ψ = V (-t) ψ :=
  (V t).symm_apply_eq.2 (by rw [← hV.map_add, add_neg_cancel, hV.map_zero])

omit [CompleteSpace H] in
private lemma integrable_flowSmoothing_integrand {V : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hV : IsOneParameterUnitaryGroup V) (hVc : IsStronglyContinuous V) (Q : H →L[ℂ] H)
    {f : ℝ → ℂ} (hf : Integrable f) (ψ : H) :
    Integrable fun t => f t • V t (Q ((V t).symm ψ)) := by
  have hc : Continuous fun t => V t (Q ((V t).symm ψ)) := by
    simp only [symm_apply_eq_neg hV]
    set x : ℝ → H := fun t => Q (V (-t) ψ)
    have hx : Continuous x := Q.continuous.comp ((hVc ψ).comp continuous_neg)
    refine continuous_iff_continuousAt.2 fun t₀ => ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_)
      (g := fun t => ‖x t - x t₀‖ + ‖V t (x t₀) - V t₀ (x t₀)‖) ?_
    · calc ‖V t (x t) - V t₀ (x t₀)‖ = ‖V t (x t - x t₀) + (V t (x t₀) - V t₀ (x t₀))‖ := by
            rw [map_sub]; abel_nf
        _ ≤ _ := (norm_add_le _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
    · simpa using (((hx.tendsto t₀).sub_const (x t₀)).norm.add
        (((hVc (x t₀)).tendsto t₀).sub_const (V t₀ (x t₀))).norm)
  exact Integrable.mono' (hf.norm.mul_const (‖Q‖ * ‖ψ‖))
    (hf.aestronglyMeasurable.smul hc.aestronglyMeasurable)
    (Eventually.of_forall (norm_flowSmoothing_integrand_le V Q f ψ))

omit [CompleteSpace H] in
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
  have hI := fun {g : ℝ → ℂ} (hg : Integrable g) => integrable_flowSmoothing_integrand hV hVc Q hg
  have hb : ∀ g : ℝ → ℂ, Integrable g → ∀ ψ : H,
      ‖∫ t : ℝ, g t • V t (Q ((V t).symm ψ))‖ ≤ (∫ t : ℝ, ‖g t‖) * ‖Q‖ * ‖ψ‖ := fun g hg ψ => by
    rw [mul_assoc, ← integral_mul_const]
    exact norm_integral_le_of_norm_le (hg.norm.mul_const _)
      (Eventually.of_forall (norm_flowSmoothing_integrand_le V Q g ψ))
  have hap : ∀ g : ℝ → ℂ, Integrable g → ∀ ψ : H,
      flowSmoothing V Q g ψ = ∫ t : ℝ, g t • V t (Q ((V t).symm ψ)) := fun g hg => by
    let L : H →ₗ[ℂ] H :=
      { toFun := fun ψ => ∫ t : ℝ, g t • V t (Q ((V t).symm ψ))
        map_add' := fun x y => by
          simp only [map_add, smul_add]; exact integral_add (hI hg x) (hI hg y)
        map_smul' := fun c x => by
          simp only [map_smul, smul_comm (g _) c, RingHom.id_apply]; exact integral_smul c _ }
    have hex : ∃ T : H →L[ℂ] H, ∀ ψ, T ψ = ∫ t : ℝ, g t • V t (Q ((V t).symm ψ)) :=
      ⟨L.mkContinuous _ (hb g hg), fun ψ => rfl⟩
    unfold flowSmoothing
    split_ifs
    exact hex.choose_spec
  refine ⟨hap f hf, ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg _))
    fun ψ => (hap f hf ψ) ▸ hb f hf ψ, fun g hg => ?_, fun c => ?_⟩
  · ext ψ
    change _ = flowSmoothing V Q f ψ + flowSmoothing V Q g ψ
    rw [hap _ (hf.add hg), hap f hf, hap g hg,
      ← integral_add (hI hf ψ) (hI hg ψ)]
    simp [add_smul]
  · ext ψ
    change _ = c • flowSmoothing V Q f ψ
    rw [hap _ (hf.smul c), hap f hf, ← integral_smul]
    simp [mul_smul]

/-- If `V(t) M V(t)* ⊆ M` for every `t` and `Q ∈ M`, then `Q^V_f ∈ M`.

Blueprint: lmm:flow-smoothing-in-algebra -/
theorem flowSmoothing_mem {M : Set (H →L[ℂ] H)} (hM : IsVonNeumannSet M)
    {V : ℝ → (H ≃ₗᵢ[ℂ] H)} (hV : IsOneParameterUnitaryGroup V) (hVc : IsStronglyContinuous V)
    (hVM : ∀ t, ∀ a ∈ M, (conj[V t] a) ∈ M) {Q : H →L[ℂ] H} (hQ : Q ∈ M) {f : ℝ → ℂ}
    (hf : Integrable f) :
    flowSmoothing V Q f ∈ M := by
  have hap := (flowSmoothing_bounded hV hVc Q hf).1
  rw [← hM.2]
  intro y hy
  ext ψ
  have hc : ∀ t z, y (V t (Q ((V t).symm z))) = V t (Q ((V t).symm (y z))) := fun t z =>
    (congrArg (· z) (hy _ (hVM t Q hQ))).symm
  change y (flowSmoothing V Q f ψ) = flowSmoothing V Q f (y ψ)
  rw [hap, hap, ← y.integral_comp_comm (integrable_flowSmoothing_integrand hV hVc Q hf ψ)]
  simp only [map_smul, hc]

/-- `(Q^V_f)* = (Q*)^V_{f̄}`; in particular `(Q^V_f)* = (Q*)^V_f` for real `f`.

Blueprint: lmm:flow-smoothing-adjoint -/
theorem star_flowSmoothing {V : ℝ → (H ≃ₗᵢ[ℂ] H)} (hV : IsOneParameterUnitaryGroup V)
    (hVc : IsStronglyContinuous V) (Q : H →L[ℂ] H) {f : ℝ → ℂ} (hf : Integrable f) :
    star (flowSmoothing V Q f) = flowSmoothing V (star Q) (fun t => conj (f t)) ∧
      ((∀ t, conj (f t) = f t) → star (flowSmoothing V Q f) = flowSmoothing V (star Q) f) := by
  have h : star (flowSmoothing V Q f) = flowSmoothing V (star Q) (fun t => conj (f t)) := by
    have hfc : Integrable fun t => conj (f t) := hf.mono
      (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (Eventually.of_forall fun t => by simp)
    have hap := (flowSmoothing_bounded hV hVc Q hf).1
    have hap' := (flowSmoothing_bounded hV hVc (star Q) hfc).1
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
    have hs : ∀ t, star (conj[V t] Q) = conj[V t] (star Q) := fun t =>
      (map_star (V t).conjStarAlgEquiv Q :).symm
    rw [hap, hap', ← inner_conj_symm,
      ← integral_inner (integrable_flowSmoothing_integrand hV hVc _ hfc x),
      ← integral_inner (integrable_flowSmoothing_integrand hV hVc Q hf y), ← integral_conj]
    congr 1; ext t
    have := ContinuousLinearMap.adjoint_inner_left (conj[V t] Q) y x
    rw [← ContinuousLinearMap.star_eq_adjoint, hs] at this
    rw [inner_smul_right, inner_smul_right, map_mul, Complex.conj_conj, inner_conj_symm]
    exact congrArg _ this
  exact ⟨h, fun hr => by rw [h, funext hr]⟩

/-- If `X` and `Y` commute with every `V(t)`, then `X Q^V_f Y = (XQY)^V_f`; in particular
`W Q^V_f W* = (WQW*)^V_f` for a unitary `W` commuting with every `V(t)`.

Blueprint: lmm:flow-smoothing-commuting -/
theorem flowSmoothing_comm {V : ℝ → (H ≃ₗᵢ[ℂ] H)} (hV : IsOneParameterUnitaryGroup V)
    (hVc : IsStronglyContinuous V) (Q : H →L[ℂ] H) {f : ℝ → ℂ} (hf : Integrable f) :
    (∀ X Y : H →L[ℂ] H, (∀ t ψ, X (V t ψ) = V t (X ψ)) → (∀ t ψ, Y (V t ψ) = V t (Y ψ)) →
      X ∘L flowSmoothing V Q f ∘L Y = flowSmoothing V (X ∘L Q ∘L Y) f) ∧
    ∀ W : H ≃ₗᵢ[ℂ] H, (∀ t ψ, W (V t ψ) = V t (W ψ)) →
      (conj[W] flowSmoothing V Q f) = flowSmoothing V (conj[W] Q) f := by
  have h1 : ∀ X Y : H →L[ℂ] H, (∀ t ψ, X (V t ψ) = V t (X ψ)) →
      (∀ t ψ, Y (V t ψ) = V t (Y ψ)) →
      X ∘L flowSmoothing V Q f ∘L Y = flowSmoothing V (X ∘L Q ∘L Y) f := by
    intro X Y hX hY
    ext ψ
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      (flowSmoothing_bounded hV hVc Q hf).1, (flowSmoothing_bounded hV hVc _ hf).1,
      ← X.integral_comp_comm (integrable_flowSmoothing_integrand hV hVc Q hf _)]
    congr 1; ext t
    simp only [map_smul, hX, ContinuousLinearMap.comp_apply, symm_apply_eq_neg hV, hY]
  refine ⟨h1, fun W hW => h1 _ _ hW fun t ψ => ?_⟩
  change W.symm (V t ψ) = V t (W.symm ψ)
  exact W.symm_apply_eq.2 (by rw [hW, LinearIsometryEquiv.apply_symm_apply])

/-- `V(s) Q^V_f V(s)* = Q^V_{f(· - s)}`.

Blueprint: lmm:flow-smoothing-translate -/
theorem flowSmoothing_translate {V : ℝ → (H ≃ₗᵢ[ℂ] H)} (hV : IsOneParameterUnitaryGroup V)
    (hVc : IsStronglyContinuous V) (Q : H →L[ℂ] H) {f : ℝ → ℂ} (hf : Integrable f) (s : ℝ) :
    (conj[V s] flowSmoothing V Q f) = flowSmoothing V Q (fun t => f (t - s)) := by
  ext ψ
  change (V s).toLinearIsometry.toContinuousLinearMap
    (flowSmoothing V Q f ((V s).symm ψ)) = _
  have e := integral_sub_right_eq_self (μ := volume)
    (fun t => f t • V (t + s) (Q ((V (t + s)).symm ψ))) s
  simp only [sub_add_cancel] at e
  rw [(flowSmoothing_bounded hV hVc Q hf).1,
    (flowSmoothing_bounded hV hVc Q (hf.comp_sub_right s)).1, e,
    ← (V s).toLinearIsometry.toContinuousLinearMap.integral_comp_comm
      (integrable_flowSmoothing_integrand hV hVc Q hf _)]
  congr 1; ext t
  simp only [symm_apply_eq_neg hV]
  rw [add_comm t s, hV.map_add, neg_add_rev, hV.map_add]
  exact map_smul (V s) _ _

/-- **Fourier averages of a unitary group.** For self-adjoint `A` and integrable `f`,
`∫ f(t) e^{itA}ψ dt = f̂(A)ψ`, with `f̂(λ) = ∫ f(t) e^{itλ} dt` and `f̂(A)` the bounded integral
of `f̂` against the spectral measure of `A`.

Blueprint: lmm:fourier-average-fc -/
theorem _root_.Hilbert6.Spectral.Unbounded.integral_smul_expUnitary {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {f : ℝ → ℂ} (hf : Integrable f) (ψ : H) :
    ∫ t : ℝ, f t • expUnitary hA t ψ = (spectralMeasure hA).integral ℱ[f] ψ := by
  have hn : ∀ t x : ℝ, ‖Complex.exp (Complex.I * t * x)‖ = 1 := fun t x => by
    rw [show Complex.I * t * x = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hi : ∀ φ : H, Integrable fun t : ℝ => f t • expUnitary hA t φ := fun φ =>
    (hf.norm.mul_const ‖φ‖).mono'
      (hf.aestronglyMeasurable.smul (isStronglyContinuous_expUnitary hA φ).aestronglyMeasurable)
      (ae_of_all _ fun t => by rw [norm_smul, LinearIsometryEquiv.norm_map])
  have hb : ℱ[f] ∈ Hilbert6.Spectral.BddMeasurable ℝ := by
    refine ⟨(continuous_of_dominated (bound := fun t => ‖f t‖)
      (F := fun (x t : ℝ) => f t * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))
      (fun x => hf.aestronglyMeasurable.mul (by fun_prop : Continuous fun t : ℝ =>
        Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))).aestronglyMeasurable)
      (fun x => ae_of_all _ fun t => by rw [norm_mul, hn, mul_one]) hf.norm
      (ae_of_all _ fun t => by fun_prop)).measurable, ∫ t, ‖f t‖, fun x => ?_⟩
    exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [norm_mul, hn, mul_one])
  let T : H →ₗ[ℂ] H :=
    { toFun := fun φ => ∫ t : ℝ, f t • expUnitary hA t φ
      map_add' := fun φ χ => by
        simp only [map_add, smul_add]; exact integral_add (hi φ) (hi χ)
      map_smul' := fun c φ => by
        simp only [map_smul, RingHom.id_apply, ← integral_smul]
        exact integral_congr_ae (ae_of_all _ fun t => smul_comm _ _ _) }
  have key : ∀ φ : H, ⟪φ, T φ⟫_ℂ = ⟪φ, (spectralMeasure hA).integral ℱ[f] φ⟫_ℂ := fun φ => by
    change ⟪φ, ∫ t : ℝ, f t • expUnitary hA t φ⟫_ℂ = _
    rw [← integral_inner (hi φ), Hilbert6.Spectral.ProjectionValuedMeasure.inner_integral _ hb]
    have hp : Integrable (fun p : ℝ × ℝ => f p.1 * Complex.exp (Complex.I * p.1 * p.2))
        (volume.prod ((spectralMeasure hA).assoc φ)) :=
      (hf.norm.mul_prod (integrable_const (1 : ℝ))).mono'
        (by
          have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1)
              (volume.prod ((spectralMeasure hA).assoc φ)) := hf.aestronglyMeasurable.comp_fst
          have h2 : Continuous fun p : ℝ × ℝ => Complex.exp (Complex.I * p.1 * p.2) := by
            fun_prop
          exact h1.mul h2.aestronglyMeasurable)
        (.of_forall fun p => by rw [norm_mul, hn])
    rw [← integral_integral_swap hp]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    rw [inner_smul_right, expUnitary_apply,
      Hilbert6.Spectral.ProjectionValuedMeasure.inner_integral _ (expFun_mem_bddMeasurable t),
      ← integral_const_mul]
    congr 1; ext x; simp only [expFun]; push_cast; ring_nf
  have := (ext_inner_map T ((spectralMeasure hA).integral ℱ[f] : H →ₗ[ℂ] H)).1 fun φ => by
    rw [← inner_conj_symm, key, inner_conj_symm]; rfl
  exact congrArg (· ψ) this

/-- If `V(t) = e^{itA}` and `V(t)Ω = Ω` for all `t`, then `Q^V_f Ω = f̂(A) QΩ`.

Blueprint: lmm:flow-smoothing-vacuum -/
theorem flowSmoothing_expUnitary_apply_vector {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {Ω : H}
    (hΩ : ∀ t, expUnitary hA t Ω = Ω) (Q : H →L[ℂ] H) {f : ℝ → ℂ} (hf : Integrable f) :
    flowSmoothing (expUnitary hA) Q f Ω = (spectralMeasure hA).integral ℱ[f] (Q Ω) := by
  rw [(flowSmoothing_bounded (isOneParameterUnitaryGroup_expUnitary hA)
    (isStronglyContinuous_expUnitary hA) Q hf).1, ← integral_smul_expUnitary hA hf]
  simp only [(expUnitary hA _).symm_apply_eq.2 (hΩ _).symm]

/-- There is `c > 0` such that for all `u` and `0 < |h| ≤ 1`, the Gaussian kernel `g = k_1`
satisfies `|(g(u - h) - g(u))/h + g'(u)| ≤ c |h| e^{-u²/4}`.

Blueprint: lmm:gaussian-difference-quotient-bound -/
theorem _root_.Hilbert6.gaussianKernel_differenceQuotient_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ u h : ℝ, h ≠ 0 → |h| ≤ 1 →
      |h⁻¹ * (gaussianKernel 1 (u - h) - gaussianKernel 1 u) + deriv (gaussianKernel 1) u| ≤
        c * |h| * Real.exp (-u ^ 2 / 4) := by
  set c := Real.sqrt (1 / Real.pi)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc1 : c ≤ 1 := Real.sqrt_le_one.mpr
    ((div_le_one Real.pi_pos).2 (by linarith [Real.two_le_pi]))
  let G1 : ℝ → ℝ := fun v => c * (-2 * v) * Real.exp (-v ^ 2)
  let G2 : ℝ → ℝ := fun v => c * (4 * v ^ 2 - 2) * Real.exp (-v ^ 2)
  have hd0 : ∀ v, HasDerivAt (gaussianKernel 1) (G1 v) v := fun v => by
    have := (((hasDerivAt_pow 2 v).const_mul (-1 : ℝ)).exp).const_mul c
    convert this using 1
    · ext w; simp [gaussianKernel, c]
    · simp only [G1, neg_one_mul]; push_cast; ring
  have hd1 : ∀ v, HasDerivAt G1 (G2 v) v := fun v => by
    have := (((hasDerivAt_id v).const_mul (-2 : ℝ)).mul
      ((hasDerivAt_pow 2 v).neg.exp)).const_mul c
    convert this using 1
    · ext w; simp only [G1, id, Pi.neg_apply, Pi.mul_apply]; ring
    · simp only [G2, id, Pi.neg_apply]; ring
  set K : ℝ → ℝ := fun u => 10 * Real.exp (1 / 2) * Real.exp (-u ^ 2 / 4)
  have hG2 : ∀ u r : ℝ, |r| ≤ 1 → |G2 (u - r)| ≤ K u := by
    intro u r hr
    have hr2 : r ^ 2 ≤ 1 := by nlinarith [abs_nonneg r, sq_abs r]
    set v := u - r with hv
    have hu : u ^ 2 ≤ 2 * v ^ 2 + 2 := by
      have : u = v + r := by rw [hv]; ring
      rw [this]; nlinarith [sq_nonneg (v - r)]
    have e1 : Real.exp (-v ^ 2) = Real.exp (-v ^ 2 / 2) * Real.exp (-v ^ 2 / 2) := by
      rw [← Real.exp_add]; ring_nf
    have hp := Real.exp_pos (-v ^ 2 / 2)
    have e2 : v ^ 2 * Real.exp (-v ^ 2 / 2) ≤ 2 := by
      have := Real.add_one_le_exp (v ^ 2 / 2)
      have h3 : Real.exp (v ^ 2 / 2) * Real.exp (-v ^ 2 / 2) = 1 := by
        rw [← Real.exp_add, show v ^ 2 / 2 + -v ^ 2 / 2 = 0 by ring, Real.exp_zero]
      nlinarith
    have e3 : Real.exp (-v ^ 2 / 2) ≤ Real.exp (1 / 2) * Real.exp (-u ^ 2 / 4) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have e4 : Real.exp (-v ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg v])
    have e5 : |4 * v ^ 2 - 2| ≤ 4 * v ^ 2 + 2 :=
      abs_le.2 ⟨by nlinarith [sq_nonneg v], by nlinarith [sq_nonneg v]⟩
    simp only [G2, K]
    rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_pos (Real.exp_pos _), e1]
    calc c * |4 * v ^ 2 - 2| * (Real.exp (-v ^ 2 / 2) * Real.exp (-v ^ 2 / 2))
        ≤ 1 * (4 * v ^ 2 + 2) * (Real.exp (-v ^ 2 / 2) * Real.exp (-v ^ 2 / 2)) := by gcongr
      _ = (4 * (v ^ 2 * Real.exp (-v ^ 2 / 2)) + 2 * Real.exp (-v ^ 2 / 2)) *
          Real.exp (-v ^ 2 / 2) := by ring
      _ ≤ 10 * (Real.exp (1 / 2) * Real.exp (-u ^ 2 / 4)) :=
          mul_le_mul (by linarith) e3 hp.le (by norm_num)
      _ = _ := by ring
  have hG1 : ∀ u r : ℝ, |r| ≤ 1 → |G1 (u - r) - G1 u| ≤ K u * |r| := by
    intro u r hr
    have := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => G1 (u - s)) (f' := fun s => G2 (u - s) * -1) (C := K u) (x := 0) (y := r)
      (fun s _ => ((hd1 (u - s)).comp s ((hasDerivAt_id s).const_sub u)).hasDerivWithinAt)
      (fun s hs => by
        rw [norm_mul, norm_neg, norm_one, mul_one, Real.norm_eq_abs]
        exact hG2 u s (abs_le.2 hs))
      (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩) (Set.mem_Icc.2 (abs_le.1 hr))
    simpa using this
  refine ⟨10 * Real.exp (1 / 2), by positivity, fun u h hh h1 => ?_⟩
  have := (convex_uIcc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => gaussianKernel 1 (u - s) + s * G1 u)
    (f' := fun s => G1 (u - s) * -1 + 1 * G1 u) (C := K u * |h|)
    (fun s _ => (((hd0 (u - s)).comp s ((hasDerivAt_id s).const_sub u)).add
      ((hasDerivAt_id s).mul_const _)).hasDerivWithinAt)
    (fun s hs => by
      have hs' : |s| ≤ |h| := by simpa using Set.abs_sub_left_of_mem_uIcc hs
      rw [Real.norm_eq_abs, show G1 (u - s) * -1 + 1 * G1 u = -(G1 (u - s) - G1 u) by ring,
        abs_neg]
      exact (hG1 u s (hs'.trans h1)).trans (by gcongr))
    Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [sub_zero, zero_mul, add_zero, Real.norm_eq_abs] at this
  rw [(hd0 u).deriv, show h⁻¹ * (gaussianKernel 1 (u - h) - gaussianKernel 1 u) + G1 u =
    h⁻¹ * (gaussianKernel 1 (u - h) + h * G1 u - gaussianKernel 1 u) by field_simp; ring,
    abs_mul, abs_inv]
  calc |h|⁻¹ * |gaussianKernel 1 (u - h) + h * G1 u - gaussianKernel 1 u|
      ≤ |h|⁻¹ * (K u * |h| * |h|) := by gcongr
    _ = _ := by simp only [K]; field_simp

/-- The difference quotients of the Gaussian kernel `g = k_1` converge in `L¹`:
`∫ |(g(u - h) - g(u))/h + g'(u)| du → 0` as `h → 0`.

Blueprint: lmm:gaussian-translate-l1 -/
theorem _root_.Hilbert6.tendsto_integral_gaussianKernel_differenceQuotient :
    Tendsto (fun h : ℝ => ∫ u : ℝ,
        |h⁻¹ * (gaussianKernel 1 (u - h) - gaussianKernel 1 u) + deriv (gaussianKernel 1) u|)
      (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨c, -, hc⟩ := Hilbert6.gaussianKernel_differenceQuotient_bound
  have hI : Integrable fun u : ℝ => Real.exp (-u ^ 2 / 4) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).congr
      (ae_of_all _ fun u => by ring_nf)
  have ht : Tendsto (fun h : ℝ => c * |h| * ∫ u : ℝ, Real.exp (-u ^ 2 / 4)) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_const.mul continuous_abs).mul continuous_const).tendsto (0 : ℝ)
      (f := fun h : ℝ => c * |h| * ∫ u : ℝ, Real.exp (-u ^ 2 / 4))
  refine squeeze_zero' (Eventually.of_forall fun h => integral_nonneg fun u => abs_nonneg _) ?_
    (ht.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)] with h hh h1
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h1
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hI.const_mul _)
    (ae_of_all _ fun u => hc u h hh h1)

/-- **Gaussian smoothings are smooth.** For every `Q ∈ M`, the smoothing `Q^U_g` by the Gaussian
kernel `g = k_1` lies in `M` and is smooth for the flow.

Blueprint: lmm:gaussian-smoothing-smooth -/
theorem flowSmoothing_gaussianKernel_mem_isFlowSmooth {M : Set (H →L[ℂ] H)}
    (hM : IsVonNeumannSet M) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U) (hUM : ∀ t, (fun a => conj[U t] a) '' M = M)
    {Q : H →L[ℂ] H} (hQ : Q ∈ M) :
    flowSmoothing U Q g₁ ∈ M ∧ IsFlowSmooth U (flowSmoothing U Q g₁) := by
  obtain ⟨c, -, hc⟩ := Hilbert6.gaussianKernel_differenceQuotient_bound
  have hlim := (Hilbert6.tendsto_integral_gaussianKernel_differenceQuotient.mul_const ‖Q‖)
  set gK := Hilbert6.gaussianKernel 1
  set dK := deriv gK
  have hgK : Integrable gK := (Hilbert6.gaussianKernel_properties one_pos).2.2.1
  have hg : Integrable g₁ := hgK.ofReal
  refine ⟨flowSmoothing_mem hM hU hUc (fun t a ha => (hUM t).le ⟨a, ha, rfl⟩) hQ hg, ?_⟩
  have hI : Integrable fun u : ℝ => Real.exp (-u ^ 2 / 4) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).congr
      (ae_of_all _ fun u => by ring_nf)
  have hdK : Integrable dK := by
    refine Integrable.mono' ((hI.const_mul c).add
        ((hgK.comp_sub_right 1).norm.add hgK.norm))
      (measurable_deriv gK).aestronglyMeasurable (ae_of_all _ fun u => ?_)
    have := hc u 1 one_ne_zero (by norm_num)
    simp only [inv_one, one_mul, abs_one, mul_one] at this
    simp only [Real.norm_eq_abs, Pi.add_apply]
    have := abs_sub (gK (u - 1) - gK u + dK u) (gK (u - 1) - gK u)
    have := abs_sub (gK (u - 1)) (gK u)
    simp only [add_sub_cancel_left] at *
    linarith
  have hT : (fun t : ℝ => conj[U t] (flowSmoothing U Q g₁)) =
      fun t => flowSmoothing U Q fun u => g₁ (u - t) :=
    funext fun t => flowSmoothing_translate hU hUc Q hg t
  unfold IsFlowSmooth
  rw [hT]
  intro s
  refine ((hasDerivAt_iff_tendsto_slope_zero (f' := flowSmoothing U Q
    fun u => -((dK (u - s) : ℝ) : ℂ))).2 ?_).differentiableAt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rw [zero_mul] at hlim
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hlim
  set k : ℝ → ℝ := fun u => t⁻¹ * (gK (u - (s + t)) - gK (u - s)) + dK (u - s)
  have hk : Integrable fun u => ((k u : ℝ) : ℂ) :=
    ((((hgK.comp_sub_right (s + t)).sub (hgK.comp_sub_right s)).const_mul t⁻¹).add
      (hdK.comp_sub_right s)).ofReal
  have hb := (flowSmoothing_bounded hU hUc Q hk).2.1
  have e : t⁻¹ • ((flowSmoothing U Q fun u => g₁ (u - (s + t))) -
      flowSmoothing U Q fun u => g₁ (u - s)) -
      (flowSmoothing U Q fun u => -((dK (u - s) : ℝ) : ℂ)) =
      flowSmoothing U Q fun u => ((k u : ℝ) : ℂ) := by
    ext ψ
    have I := fun {f : ℝ → ℂ} (hf : Integrable f) =>
      integrable_flowSmoothing_integrand hU hUc Q hf ψ
    have h1 : Integrable fun u : ℝ => ((Hilbert6.gaussianKernel 1 (u - (s + t)) : ℝ) : ℂ) :=
      hg.comp_sub_right _
    have h2 : Integrable fun u : ℝ => ((Hilbert6.gaussianKernel 1 (u - s) : ℝ) : ℂ) :=
      hg.comp_sub_right _
    have h3 : Integrable fun u => -((dK (u - s) : ℝ) : ℂ) := 
      Integrable.neg (f := fun u => ((dK (u - s) : ℝ) : ℂ)) (hdK.comp_sub_right s).ofReal
    change t⁻¹ • (flowSmoothing U Q _ ψ - flowSmoothing U Q _ ψ) - flowSmoothing U Q _ ψ = _
    rw [(flowSmoothing_bounded hU hUc Q h1).1, (flowSmoothing_bounded hU hUc Q h2).1,
      (flowSmoothing_bounded hU hUc Q h3).1, (flowSmoothing_bounded hU hUc Q hk).1,
      ← integral_sub (I h1) (I h2), ← integral_smul, ← integral_sub ?_ (I h3)]
    swap; · exact ((I h1).sub (I h2)).smul t⁻¹
    congr 1; ext u
    rw [← sub_smul, ← Complex.coe_smul, smul_smul, ← sub_smul]
    simp only [k, gK]
    congr 1; push_cast; ring
  have hs : ∫ u, ‖((k u : ℝ) : ℂ)‖ =
      ∫ u, |t⁻¹ * (gK (u - t) - gK u) + dK u| := by
    simp only [Complex.norm_real, Real.norm_eq_abs, k, ← sub_sub]
    exact integral_sub_right_eq_self (fun v => |t⁻¹ * (gK (v - t) - gK v) + dK v|) s
  rw [e, ← hs]
  convert hb using 2

/-- **The damped energy form.** For self-adjoint `K` and every `ψ`, `γ_1(K)ψ ∈ Dom(K)` and
`⟪γ_1(K)ψ, Kγ_1(K)ψ⟫ = ⟪ψ, F(K)ψ⟫`, with `γ_1(λ) = e^{-λ²/4}` and `F(λ) = λ e^{-λ²/2}`.

Blueprint: lmm:gaussian-damped-energy-form -/
theorem _root_.Hilbert6.Spectral.Unbounded.inner_gaussianDamping_apply_eq {K : H →ₗ.[ℂ] H}
    (hK : IsSelfAdjoint K) (ψ : H) :
    ∃ h : γ₁[hK] ψ ∈ K.domain, ⟪γ₁[hK] ψ, K ⟨γ₁[hK] ψ, h⟩⟫_ℂ = ⟪ψ, F[hK] ψ⟫_ℂ := by
  set μ := spectralMeasure hK
  set γ : ℝ → ℂ := fun x => ((Hilbert6.gaussianDamping 1 x : ℝ) : ℂ)
  have hι : Measurable fun x : ℝ => (x : ℂ) := Complex.measurable_ofReal
  have hγ : γ ∈ Hilbert6.Spectral.BddMeasurable ℝ :=
    ⟨by simp only [γ, Hilbert6.gaussianDamping]; fun_prop, 1, fun x => by
      rw [Complex.norm_real, Real.norm_of_nonneg
        (Hilbert6.gaussianDamping_bounds_tendsto one_pos x).1.1.le]
      exact (Hilbert6.gaussianDamping_bounds_tendsto one_pos x).1.2⟩
  have hιγ : (fun x : ℝ => (x : ℂ)) * γ ∈ Hilbert6.Spectral.BddMeasurable ℝ :=
    ⟨hι.mul hγ.1, Real.exp 1, fun x => by
      have := Hilbert6.one_add_abs_mul_exp_mul_gaussianDamping_le (c := 0) one_pos x
      have h0 := (Hilbert6.gaussianDamping_bounds_tendsto one_pos x).1.1
      simp only [zero_mul, Real.exp_zero, mul_one, zero_add, one_pow] at this
      rw [Pi.mul_apply, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg h0.le]
      nlinarith⟩
  have bd : ∀ {g : ℝ → ℂ}, g ∈ Hilbert6.Spectral.BddMeasurable ℝ → ∀ (φ : H) hφ,
      pmapIntegral μ g ⟨φ, hφ⟩ = μ.integral g φ := fun hg φ hφ => by
    obtain ⟨-, hext⟩ := LinearPMap.ext_iff.mp (pmapIntegral_of_bddMeasurable μ hg)
    rw [@hext φ hφ Submodule.mem_top]; rfl
  have htop : ∀ {g : ℝ → ℂ}, g ∈ Hilbert6.Spectral.BddMeasurable ℝ → ∀ φ : H,
      φ ∈ integralDomain μ g := fun hg φ => by
    rw [integralDomain_eq_top_of_bddMeasurable μ hg]; trivial
  have hy := (pmapIntegral_mem_integralDomain_iff μ hι hγ.1 ⟨ψ, htop hγ ψ⟩).2 (htop hιγ ψ)
  obtain ⟨_, hc⟩ := (pmapIntegral_comp μ hι hγ.1).2 ⟨ψ, htop hγ ψ⟩ hy
  have e1 := bd hγ ψ (htop hγ ψ)
  have hy' : μ.integral γ ψ ∈ integralDomain μ (fun x : ℝ => (x : ℂ)) := by
    convert hy using 1; exact e1.symm
  have pt : ∀ {x x' : H}, x = x' → ∀ hx hx',
      pmapIntegral μ (fun x : ℝ => (x : ℂ)) ⟨x, hx⟩ =
        pmapIntegral μ (fun x : ℝ => (x : ℂ)) ⟨x', hx'⟩ := by
    intro x x' e _ _; subst e; rfl
  obtain ⟨hdom, hext⟩ := LinearPMap.ext_iff.mp (functionalCalculus_id hK)
  refine ⟨hdom ▸ hy', ?_⟩
  rw [← @hext _ hy' _]
  change ⟪_, pmapIntegral μ (fun x : ℝ => (x : ℂ)) ⟨_, hy'⟩⟫_ℂ = _
  refine (congrArg (fun v => ⟪μ.integral γ ψ, v⟫_ℂ)
    ((pt e1.symm hy' hy).trans (hc.symm.trans (bd hιγ ψ _)))).trans ?_
  have hsa := (μ.isSelfAdjoint_integral_of_real hγ fun x => by simp [γ]).isSymmetric
  refine (hsa _ _).trans ?_
  change ⟪ψ, (μ.integral γ * μ.integral ((fun x : ℝ => (x : ℂ)) * γ)) ψ⟫_ℂ = _
  rw [ ← μ.integral_mul hγ hιγ]
  congr 3
  funext x
  have : Real.exp (-x ^ 2 / (4 * 1)) * Real.exp (-x ^ 2 / (4 * 1)) = Real.exp (-x ^ 2 / 2) := by
    rw [← Real.exp_add]; ring_nf
  simp only [Pi.mul_apply, γ, Hilbert6.gaussianDamping, ← this]
  push_cast; ring

/-- **The passivity inequality on the whole algebra.** Under (P), for every `Q ∈ M`,
`⟪QΩ, F(K)QΩ⟫ + ⟪Q*Ω, F(K)Q*Ω⟫ ≥ 0` with `F(λ) = λ e^{-λ²/2}` ((3.8) of Pusz–Woronowicz,
p. 284, with `e^{-H²}` replaced by `e^{-K²/2}`).

Blueprint: lmm:pw-smoothed-inequality -/
theorem inner_passivityFunction_add_star_nonneg {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U) (hUM : ∀ t, (fun a => conj[U t] a) '' M = M)
    (hUΩ : ∀ t, U t Ω = Ω) (hP : IsInfinitesimallyPassive M Ω U) {Q : H →L[ℂ] H} (hQ : Q ∈ M) :
    0 ≤ (⟪Q Ω, F[Ksa] (Q Ω)⟫_ℂ + ⟪star Q Ω, F[Ksa] (star Q Ω)⟫_ℂ).re := by
  have hg : Integrable g₁ := (Hilbert6.gaussianKernel_properties one_pos).2.2.1.ofReal
  obtain ⟨hBM, hB⟩ := flowSmoothing_gaussianKernel_mem_isFlowSmooth hM hU hUc hUM hQ
  have hstar : star (flowSmoothing U Q g₁) = flowSmoothing U (star Q) g₁ :=
    (star_flowSmoothing hU hUc Q hg).2 fun t => Complex.conj_ofReal _
  have hUe := (stone hU hUc).snd.2.1
  have hvac : ∀ R : H →L[ℂ] H, flowSmoothing U R g₁ Ω = γ₁[Ksa] (R Ω) := fun R => by
    rw [(flowSmoothing_bounded hU hUc R hg).1,
      ← integral_gaussianKernel_smul_expUnitary Ksa one_pos]
    congr 1; ext t
    rw [(U t).symm_apply_eq.2 (hUΩ t).symm, hUe, Complex.coe_smul]
  have pt : ∀ {x y : H}, x = y → ∀ hx hy,
      ⟪x, generator U ⟨x, hx⟩⟫_ℂ = ⟪y, generator U ⟨y, hy⟩⟫_ℂ := by
    intro x y e _ _; subst e; rfl
  obtain ⟨d₁, e₁⟩ := inner_gaussianDamping_apply_eq Ksa (Q Ω)
  obtain ⟨d₂, e₂⟩ := inner_gaussianDamping_apply_eq Ksa (star Q Ω)
  have v₁ := hvac Q
  have v₂ : star (flowSmoothing U Q g₁) Ω = γ₁[Ksa] (star Q Ω) := hstar ▸ hvac (star Q)
  have := inner_generator_add_inner_generator_star_nonneg hM hP hBM hB (v₁ ▸ d₁) (v₂ ▸ d₂)
  rwa [pt v₁ _ d₁, pt v₂ _ d₂, e₁, e₂] at this

/-! ### Commutation with the modular objects -/

omit [CompleteSpace H] in
/-- An antiunitary `W` commuting with every `V(t)` reverses the generator `A` of `V`:
`W A W⁻¹ = -A`, including domains.

Blueprint: lmm:generator-antiunitary-conj -/
theorem _root_.Hilbert6.Spectral.Stone.antiunitaryConj_generator_of_commute
    (V : ℝ → (H ≃ₗᵢ[ℂ] H)) (W : H ≃ₗᵢ⋆[ℂ] H) (hW : ∀ t ψ, W (V t ψ) = V t (W ψ)) :
    antiunitaryConj W (generator V) = -generator V := by
  have key : ∀ W' : H ≃ₗᵢ⋆[ℂ] H, (∀ t ψ, W' (V t ψ) = V t (W' ψ)) → ∀ ψ χ,
      Tendsto (generatorQuotient V ψ) (𝓝[≠] 0) (𝓝 χ) →
        Tendsto (generatorQuotient V (W' ψ)) (𝓝[≠] 0) (𝓝 (-W' χ)) := by
    intro W' hW' ψ χ h
    have hq : generatorQuotient V (W' ψ) = fun t => -W' (generatorQuotient V ψ t) := by
      funext t
      simp [generatorQuotient, ← hW', LinearIsometryEquiv.map_smulₛₗ, ← neg_smul]
    rw [hq]
    exact ((W'.continuous.tendsto χ).comp h).neg
  have hWs : ∀ t ψ, W.symm (V t ψ) = V t (W.symm ψ) := fun t ψ =>
    W.symm_apply_eq.2 (by rw [hW, W.apply_symm_apply])
  have hdom : ∀ x, W.symm x ∈ (generator V).domain ↔ x ∈ (generator V).domain := fun x => by
    refine ⟨fun ⟨χ, h⟩ => ⟨_, by simpa using key W hW _ χ h⟩, fun ⟨χ, h⟩ => ⟨_, key _ hWs _ χ h⟩⟩
  refine LinearPMap.ext (Submodule.ext hdom) fun x hx hy => ?_
  have hx' : W.symm x ∈ (generator V).domain := hx
  obtain ⟨h1, e⟩ := (exists_generator_eq_iff V _ _).2
    (key W hW _ _ ((exists_generator_eq_iff V _ _).1 ⟨hx', rfl⟩))
  have : (⟨W (W.symm x), h1⟩ : (generator V).domain) = ⟨x, hy⟩ :=
    Subtype.ext (W.apply_symm_apply x)
  rw [this] at e
  change W (generator V ⟨W.symm x, hx'⟩) = -generator V ⟨x, hy⟩
  rw [e, neg_neg]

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
  have key : ∀ {f g : H →ₗ.[ℂ] H}, f = g → ∀ x hf hg, f ⟨x, hf⟩ = g ⟨x, hg⟩ := by
    rintro f g rfl x hf hg; rfl
  have hgen := (generator_expUnitary hA).2.2
  have hc : (fun t => (X.symm.trans (expUnitary hA t)).trans X) = expUnitary hA := by
    funext t; ext ψ; simp [hX]
  have hG := (congrArg generator hc).trans hgen
  have hdom : ∀ ψ, ψ ∈ A.domain ↔ X.symm ψ ∈ A.domain := fun ψ => by
    have := mem_generator_conj_domain_iff (expUnitary hA) X ψ
    rwa [hG, hgen] at this
  have hval : ∀ ψ (h : ψ ∈ A.domain) (h' : X.symm ψ ∈ A.domain),
      A ⟨ψ, h⟩ = X (A ⟨X.symm ψ, h'⟩) := fun ψ h h' => by
    rw [key hG.symm ψ h (by rw [hG]; exact h),
      generator_conj_apply _ _ _ _ (by rw [hgen]; exact h'), key hgen]
  have hgr : A.graph.map (LinearMap.prodMap X.toLinearEquiv.toLinearMap
      X.toLinearEquiv.toLinearMap) = A.graph := by
    ext ⟨x, y⟩
    simp only [LinearPMap.mem_graph_iff, Submodule.mem_map]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨a', ha'⟩, rfl, rfl⟩, he⟩
      simp only [LinearMap.prodMap_apply, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨⟨X a', (hdom _).2 (by simpa using ha')⟩, rfl, ?_⟩
      rw [hval _ _ (by simpa using ha')]
      simp
    · rintro ⟨⟨x, hx⟩, rfl, rfl⟩
      exact ⟨(X.symm x, A ⟨X.symm x, (hdom x).1 hx⟩), ⟨⟨_, (hdom x).1 hx⟩, rfl, rfl⟩,
        by simpa using (hval x hx _).symm⟩
  have hcomm := fun f hf => unitaryCommutes_of_graph_map_eq X
    (((functionalCalculus_unitaryConj X hA hgr.symm).2 hA f hf).symm)
  refine ⟨unitaryCommutes_of_graph_map_eq X hgr, hcomm, fun h hh ψ => ?_⟩
  have hU := unitaryCommutes_of_graph_map_eq X
    (functionalCalculus_unitaryConj_of_bounded X hA hA hgr.symm hh.1 hh.2).symm
  rw [(functionalCalculus_of_bddMeasurable hA hh).2] at hU
  obtain ⟨_, e⟩ := hU.1 ψ Submodule.mem_top
  exact e.symm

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
  have h := fun t => modular_objects_unitary_commute hM hΩ C hC (U t) (hUM t) (hUΩ t)
  have hL : Lop = generator (modularUnitaryGroup hM hΩ C hC) :=
    (generator_expUnitary (isSelfAdjoint_modularOperator_log hM hΩ C hC)).2.2.symm
  refine ⟨fun t => (h t).2.2.2.1, fun t => (h t).2.2.2.2,
    antiunitaryConj_generator_of_commute U 𝒥 fun t ψ => ((h t).2.2.2.2 ψ).symm, ?_⟩
  rw [hL]
  exact antiunitaryConj_generator_of_commute _ _ (modularConjugation_modularUnitaryGroup hM hΩ C hC)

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
  obtain ⟨h1, -, -, -⟩ := implementedFlow_modular_commute hM hΩ C hC hUM hUΩ
  have hUe := (stone hU hUc).2.2.1
  have hL := fun t => (unitaryCommutes_of_commute_expUnitary
    (isSelfAdjoint_modularOperator_log hM hΩ C hC) (U t) (h1 t)).2.2
  have hK := fun τ => (unitaryCommutes_of_commute_expUnitary Ksa (Δit[τ])
    fun t ψ => by rw [← hUe]; exact (h1 t τ ψ).symm).2.2
  have hind : ∀ {μ : Spectral.ProjectionValuedMeasure ℝ H} (V : H ≃ₗᵢ[ℂ] H),
      (∀ h ∈ Spectral.BddMeasurable ℝ, ∀ ψ, V (μ.integral h ψ) = μ.integral h (V ψ)) →
        ∀ (E : Set ℝ) ψ, V (μ E ψ) = μ E (V ψ) := by
    intro μ V hV E ψ
    by_cases hE : MeasurableSet E
    · rw [← μ.integral_indicator hE]
      exact hV _ ⟨measurable_const.indicator hE, 1, fun x =>
        (norm_indicator_le_norm_self (1 : ℝ → ℂ) x).trans (by simp)⟩ ψ
    · simp [μ.apply_of_not_measurableSet hE]
  exact ⟨hL, hK, fun t => hind _ (hL t), fun τ => hind _ (hK τ)⟩

/-- For a star projection `P`, the reflection `1 - 2P` as a unitary. -/
private lemma exists_reflection_of_isStarProjection {P : H →L[ℂ] H} (hP : IsStarProjection P) :
    ∃ X : H ≃ₗᵢ[ℂ] H, ∀ ψ, X ψ = ψ - (2 : ℂ) • P ψ := by
  have hPP : ∀ ψ, P (P ψ) = P ψ := fun ψ => congrArg (· ψ) hP.isIdempotentElem.eq
  set u : H →L[ℂ] H := 1 - (2 : ℂ) • P
  have hs : star u = u := by simp [u, hP.isSelfAdjoint.star_eq]
  have huu : u * u = 1 := by
    ext ψ; simp [u, hPP]
    module
  have hu : u ∈ unitary (H →L[ℂ] H) := Unitary.mem_iff.2 ⟨by rw [hs, huu], by rw [hs, huu]⟩
  exact ⟨Unitary.linearIsometryEquiv ⟨u, hu⟩, fun ψ => by
    change (1 - (2 : ℂ) • P) ψ = _; simp⟩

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
  have hUe := (stone hU hUc).2.2.1
  have hcomm := (implementedFlow_groups_commute_fc hM hΩ C hC hU hUc hUM hUΩ).2.2.1
  have key : ∀ (J' : Set ℝ), ∀ h ∈ Spectral.BddMeasurable ℝ,
      μL J' * (μK).integral h = (μK).integral h * μL J' := by
    intro J' h hh
    obtain ⟨X, hX⟩ := exists_reflection_of_isStarProjection ((μL).isStarProjection_apply J')
    have := (unitaryCommutes_of_commute_expUnitary Ksa X fun t ψ => by
      rw [← hUe, hX, hX, map_sub, map_smul, hcomm]).2.2 h hh
    ext ψ
    have e := this ψ
    rw [hX, hX, map_sub, map_smul] at e
    simpa using e
  refine ⟨fun I J' => ?_, key⟩
  by_cases hI : MeasurableSet I
  · rw [← (μK).integral_indicator hI]
    exact (key J' _ ⟨measurable_const.indicator hI, 1, fun x =>
      (norm_indicator_le_norm_self (1 : ℝ → ℂ) x).trans (by simp)⟩).symm
  · simp [(μK).apply_of_not_measurableSet hI]

/-- `Δ^{1/2} = r(L)` with `r(λ) = e^{λ/2}` and `L = log Δ`, including domains.

Blueprint: lmm:modular-sqrt-exp-log -/
theorem modularOperatorSqrt_eq_functionalCalculus_log {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) :
    Δs = functionalCalculus (isSelfAdjoint_modularOperator_log hM hΩ C hC)
      fun x => ((Real.exp (x / 2) : ℝ) : ℂ) := by
  obtain ⟨_, -, hcomp⟩ :=
    functionalCalculus_functionalCalculus (modularOperator_isSelfAdjoint hM hΩ C hC)
      Real.measurable_log
  rw [hcomp _ (by fun_prop)]
  refine pmapIntegral_congr_of_null _ (by fun_prop) (by fun_prop) measurableSet_Iic
    (modularOperator_spectralMeasure_Iic_zero hM hΩ C hC) fun x hx => ?_
  have hx : 0 < x := not_le.1 hx
  simp only [Function.comp_apply, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  ring_nf

/-- If `J' ⊆ [b, b']` is Borel and `ψ = E_L(J')ψ`, then `ψ ∈ Dom(Δ^{1/2})`,
`Δ^{1/2}ψ = E_L(J')Δ^{1/2}ψ` and `e^b ‖ψ‖² ≤ ‖Δ^{1/2}ψ‖² ≤ e^{b'} ‖ψ‖²`.

Blueprint: lmm:modular-sqrt-log-bounds -/
theorem modularOperatorSqrt_spectralMeasure_log_bounds {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) {J' : Set ℝ} (hJ' : MeasurableSet J') {b b' : ℝ}
    (hsub : J' ⊆ Set.Icc b b') {ψ : H} (hψ : μL J' ψ = ψ) :
    ∃ h : ψ ∈ (Δs).domain, Δs ⟨ψ, h⟩ = μL J' (Δs ⟨ψ, h⟩) ∧
      Real.exp b * ‖ψ‖ ^ 2 ≤ ‖Δs ⟨ψ, h⟩‖ ^ 2 ∧ ‖Δs ⟨ψ, h⟩‖ ^ 2 ≤ Real.exp b' * ‖ψ‖ ^ 2 := by
  rw [modularOperatorSqrt_eq_functionalCalculus_log hM hΩ C hC]
  set r : ℝ → ℂ := fun x => ((Real.exp (x / 2) : ℝ) : ℂ) with hr
  have hrm : Measurable r := by fun_prop
  have hn : ∀ x, ‖r x‖ = Real.exp (x / 2) := fun x => by
    rw [hr, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hfin : IsFiniteMeasure ((μL).assoc ψ) :=
    ⟨by rw [assoc_univ_eq]; exact ENNReal.ofReal_lt_top⟩
  have hν : ∀ᵐ x ∂((μL).assoc ψ), x ∈ J' := by
    rw [ae_iff]
    change (μL).assoc ψ J'ᶜ = 0
    rw [measure_compl hJ' (measure_ne_top _ _), assoc_apply_eq_norm_sq _ _ hJ', hψ,
      assoc_univ_eq, tsub_self]
  have hdom : ψ ∈ integralDomain (μL) r :=
    MemLp.of_bound hrm.aestronglyMeasurable (Real.exp (b' / 2)) (hν.mono fun x hx => by
      rw [hn]; exact Real.exp_le_exp.2 (by linarith [(hsub hx).2]))
  have hbd : ∀ᵐ x ∂((μL).assoc ψ), Real.exp b ≤ ‖r x‖ ^ 2 ∧ ‖r x‖ ^ 2 ≤ Real.exp b' :=
    hν.mono fun x hx => by
      rw [hn, sq, ← Real.exp_add, add_halves]
      exact ⟨Real.exp_le_exp.2 (hsub hx).1, Real.exp_le_exp.2 (hsub hx).2⟩
  refine ⟨hdom, ?_, ?_⟩
  · obtain ⟨hn', e⟩ := pmapIntegral_apply_projection (μL) hrm ⟨ψ, hdom⟩ hJ'
    exact (congrArg (⇑(pmapIntegral (μL) r)) (Subtype.ext hψ.symm)).trans e
  · have hsq := norm_sq_pmapIntegral (μL) hrm ⟨ψ, hdom⟩
    have hint : Integrable (fun x => ‖r x‖ ^ 2) ((μL).assoc ψ) :=
      hdom.integrable_norm_pow two_ne_zero
    have hm : ((μL).assoc ψ).real Set.univ = ‖ψ‖ ^ 2 := by
      rw [measureReal_def, assoc_univ_eq, ENNReal.toReal_ofReal (by positivity)]
    have h1 := integral_mono_ae (integrable_const (Real.exp b)) hint (hbd.mono fun x hx => hx.1)
    have h2 := integral_mono_ae hint (integrable_const (Real.exp b')) (hbd.mono fun x hx => hx.2)
    rw [integral_const, hm, smul_eq_mul, mul_comm] at h1 h2
    exact ⟨h1.trans_eq hsq.symm, hsq.trans_le h2⟩

/-- For every Borel `I`, `E_K(I)` maps `Dom(Δ^{1/2})` into itself and
`Δ^{1/2} E_K(I) ψ = E_K(I) Δ^{1/2} ψ`.

Blueprint: lmm:pw-projections-commute-modular-sqrt -/
theorem spectralMeasure_generator_comm_modularOperatorSqrt {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U) (hUM : ∀ t, (fun a => conj[U t] a) '' M = M)
    (hUΩ : ∀ t, U t Ω = Ω) (I : Set ℝ) (ψ : H) (hψ : ψ ∈ (Δs).domain) :
    ∃ h : μK I ψ ∈ (Δs).domain, Δs ⟨μK I ψ, h⟩ = μK I (Δs ⟨ψ, hψ⟩) := by
  obtain ⟨X, hX⟩ := exists_reflection_of_isStarProjection ((μK).isStarProjection_apply I)
  have hcomm := (implementedFlow_groups_commute_fc hM hΩ C hC hU hUc hUM hUΩ).2.2.2
  have hXc : UnitaryCommutes X Δs := by
    rw [modularOperatorSqrt_eq_functionalCalculus_log hM hΩ C hC]
    refine (unitaryCommutes_of_commute_expUnitary (isSelfAdjoint_modularOperator_log hM hΩ C hC)
      X fun τ φ => ?_).2.1 _ (by fun_prop)
    rw [hX, hX, map_sub, map_smul]
    exact congrArg (_ - (2 : ℂ) • ·) (hcomm τ I φ).symm
  obtain ⟨h1, e1⟩ := hXc.1 ψ hψ
  have hmem : μK I ψ ∈ (Δs).domain := by
    have : μK I ψ = (2 : ℂ)⁻¹ • (ψ - X ψ) := by rw [hX]; module
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hψ h1)
  refine ⟨hmem, smul_right_injective H (two_ne_zero (α := ℂ)) ?_⟩
  have key : (2 : ℂ) • (⟨μK I ψ, hmem⟩ : (Δs).domain) = ⟨ψ, hψ⟩ - ⟨X ψ, h1⟩ :=
    Subtype.ext (by simp [hX])
  have e := congrArg Δs key
  rw [LinearPMap.map_smul, LinearPMap.map_sub, e1, hX] at e
  simp only [e, sub_sub_cancel]

/-- `(-f)(μ) = -f(μ)` for measurable `f`. -/
private lemma pmapIntegral_neg_eq {μ : Spectral.ProjectionValuedMeasure ℝ H} {f : ℝ → ℂ}
    (hf : Measurable f) : pmapIntegral μ (-f) = -pmapIntegral μ f := by
  refine (eq_pmapIntegral_of_inner_self μ hf.neg (-pmapIntegral μ f) ?_ fun ψ => ?_).symm
  · ext ψ; exact memLp_neg_iff.symm
  · rw [LinearPMap.neg_apply, inner_neg_right, inner_self_pmapIntegral μ hf ψ, ← integral_neg]
    rfl

/-- For a self-adjoint `A`, `ν(A) = -A` with `ν(λ) = -λ`. -/
private lemma functionalCalculus_neg_eq {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    functionalCalculus hA (fun x => ((-x : ℝ) : ℂ)) = -A := by
  have e : (fun x : ℝ => ((-x : ℝ) : ℂ)) = -fun x : ℝ => (x : ℂ) := by funext x; simp
  change pmapIntegral _ _ = _
  rw [e, pmapIntegral_neg_eq Complex.measurable_ofReal, pmapIntegral_spectralMeasure]

/-- An antiunitary involution `W` with `W A W = -A`, `A` self-adjoint, reflects the functional
calculus and the spectral measure of `A`. -/
private lemma reflects_of_antiunitaryConj_eq_neg (W : H ≃ₗᵢ⋆[ℂ] H) (hW : ∀ x, W (W x) = x)
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hJ : antiunitaryConj W A = -A) :
    (∀ f : ℝ → ℝ, Measurable f → antiunitaryConj W (functionalCalculus hA fun x => (f x : ℂ)) =
        functionalCalculus hA fun x => (f (-x) : ℂ)) ∧
      ∀ (E : Set ℝ) (x : H), W (spectralMeasure hA E (W x)) = spectralMeasure hA (-E) x := by
  have hWs : ∀ x, W.symm x = W x := fun x => W.symm_apply_eq.2 (hW x).symm
  obtain ⟨hn, hpush, hcomp⟩ := functionalCalculus_functionalCalculus hA measurable_neg
  have hB : antiunitaryConj W A = functionalCalculus hA fun x => ((-x : ℝ) : ℂ) :=
    hJ.trans (functionalCalculus_neg_eq hA).symm
  have key : ∀ {B B' : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) (hB' : IsSelfAdjoint B'), B = B' →
      (∀ g, functionalCalculus hB g = functionalCalculus hB' g) ∧
        spectralMeasure hB = spectralMeasure hB' := by
    rintro B _ hB hB' rfl; exact ⟨fun _ => rfl, rfl⟩
  refine ⟨fun f hf => ?_, fun E x => ?_⟩
  · obtain ⟨h, e⟩ := functionalCalculus_antiunitaryConj W hA
    rw [e f hf, (key h hn hB).1, hcomp _ (by fun_prop)]
    rfl
  · obtain ⟨h, e⟩ := spectralMeasure_antiunitaryConj W hA
    have e' := e E x
    rw [hWs, (key h hn hB).2, hpush] at e'
    rw [← e']
    by_cases hE : MeasurableSet E
    · rw [pushforwardPVM_apply _ _ hE]; rfl
    · rw [(pushforwardPVM _ _ _).apply_of_not_measurableSet hE,
        (spectralMeasure hA).apply_of_not_measurableSet fun h =>
          hE (by simpa using measurable_neg h)]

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
  obtain ⟨-, -, hJK, hJL⟩ := implementedFlow_modular_commute hM hΩ C hC hUM hUΩ
  have hJ := (modularConjugation_involution hM hΩ C hC).1
  obtain ⟨hK1, hK2⟩ := reflects_of_antiunitaryConj_eq_neg _ hJ Ksa hJK
  obtain ⟨hL1, hL2⟩ :=
    reflects_of_antiunitaryConj_eq_neg _ hJ (isSelfAdjoint_modularOperator_log hM hΩ C hC) hJL
  refine ⟨hK1, hL1, hK2, hL2, fun ψ => ?_⟩
  set F : ℝ → ℂ := fun x => ((x * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) with hFdef
  have hF : F ∈ Spectral.BddMeasurable ℝ := ⟨by fun_prop, 1, fun x => by
    rw [hFdef, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h2 : |x| ≤ Real.exp (x ^ 2 / 2) := by
      nlinarith [Real.add_one_le_exp (x ^ 2 / 2), sq_abs x, sq_nonneg (|x| - 1)]
    calc |x| * Real.exp (-x ^ 2 / 2) ≤ Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero⟩
  have e : antiunitaryConj 𝒥 (functionalCalculus Ksa F) =
      functionalCalculus Ksa ((-1 : ℂ) • F) := by
    refine (hK1 (fun x => x * Real.exp (-x ^ 2 / 2)) (by fun_prop)).trans ?_
    congr 1; funext x; simp [F]
  rw [(functionalCalculus_of_bddMeasurable Ksa hF).2, (functionalCalculus_of_bddMeasurable Ksa
    ((Spectral.BddMeasurable ℝ).smul_mem (-1) hF)).2] at e
  obtain ⟨hd, hv⟩ := LinearPMap.ext_iff.mp e
  have h2 : 𝒥 ((μK).integral F ((modularConjugation hM hΩ C hC).symm ψ)) =
      (μK).integral ((-1 : ℂ) • F) ψ :=
    @hv ψ (hd ▸ Submodule.mem_top) Submodule.mem_top
  rw [(μK).integral_smul _ hF, (modularConjugation hM hΩ C hC).symm_apply_eq.2 (hJ ψ).symm] at h2
  simpa using h2

/-- A vector `Ω` fixed by a one-parameter group `V` whose generator is the self-adjoint `A`
satisfies `E_A({0})Ω = Ω`. -/
private lemma spectralMeasure_zero_apply_of_fixed {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {V : ℝ → (H ≃ₗᵢ[ℂ] H)} (hAV : generator V = A) {Ω : H} (hVΩ : ∀ t, V t Ω = Ω) :
    spectralMeasure hA {0} Ω = Ω := by
  subst hAV
  obtain ⟨h, e⟩ := (exists_generator_eq_iff V Ω 0).2 (by
    have : generatorQuotient V Ω = fun _ => 0 := funext fun t => by simp [generatorQuotient, hVΩ]
    rw [this]; exact tendsto_const_nhds)
  exact spectralMeasure_singleton_apply_of_eigenvector hA h (by rw [e]; simp)

/-- The `K`-part of `spectralMeasure_zero_apply_vector` (`spectralMeasure_generator_zero_apply`). -/
private lemma spectralMeasure_generator_zero_apply_aux {Ω : H} {U : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hU : IsOneParameterUnitaryGroup U) (hUc : IsStronglyContinuous U) (hUΩ : ∀ t, U t Ω = Ω) :
    μK {0} Ω = Ω ∧
      (‖Ω‖ = 1 → IsUniqueInvariantVector U Ω → ∀ φ : H, μK {0} φ = ⟪Ω, φ⟫_ℂ • Ω) := by
  have h0 := spectralMeasure_zero_apply_of_fixed Ksa rfl hUΩ
  refine ⟨h0, fun hΩ1 huniq φ => ?_⟩
  have hind := indicator_one_mem_bddMeasurable (measurableSet_singleton (0 : ℝ))
  have hinv : ∀ t, U t (μK {0} φ) = μK {0} φ := fun t => by
    rw [(stone hU hUc).2.2.1 t, expUnitary_apply,
      ← (μK).integral_indicator (measurableSet_singleton 0)]
    change ((μK).integral (expFun t) * (μK).integral _) φ = _
    rw [← (μK).integral_mul (expFun_mem_bddMeasurable t) hind]
    congr 3; funext x
    by_cases hx : x = 0 <;> simp [hx, expFun]
  obtain ⟨c, hc⟩ := huniq _ hinv
  have hsym := ((μK).isStarProjection_apply {0}).isSelfAdjoint.isSymmetric
  have hi : ⟪Ω, μK {0} φ⟫_ℂ = ⟪Ω, φ⟫_ℂ :=
    (hsym Ω φ).symm.trans (congrArg (⟪·, φ⟫_ℂ) h0)
  rw [hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ1] at hi
  rw [hc, ← hi]; simp

/-- `E_K({0})Ω = Ω` and `E_L({0})Ω = Ω`; if `Ω` is the unique invariant vector of `U`, then
`E_K({0})φ = ⟪Ω, φ⟫ Ω` for every `φ`.

Blueprint: lmm:pw-vacuum-spectral -/
theorem spectralMeasure_zero_apply_vector {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1) {U : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hU : IsOneParameterUnitaryGroup U) (hUc : IsStronglyContinuous U) (hUΩ : ∀ t, U t Ω = Ω) :
    μK {0} Ω = Ω ∧ μL {0} Ω = Ω ∧
      (IsUniqueInvariantVector U Ω → ∀ φ : H, μK {0} φ = ⟪Ω, φ⟫_ℂ • Ω) := by
  obtain ⟨h1, h2⟩ := spectralMeasure_generator_zero_apply_aux hU hUc hUΩ
  exact ⟨h1, spectralMeasure_zero_apply_of_fixed _ (generator_expUnitary _).2.2
    (modularUnitaryGroup_apply_self hM hΩ C hC), h2 hΩ1⟩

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
  refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun p hp => ?_)
  simp only [Set.mem_compl_iff, jointSpectrum, Set.mem_ofPred_eq, not_forall, not_not] at hp
  obtain ⟨a, b, c, d, h1, h2, h⟩ := hp
  exact ⟨Set.Ioo a b ×ˢ Set.Ioo c d, fun q hq hq' => hq' a b c d hq.1 hq.2 h,
    isOpen_Ioo.prod isOpen_Ioo, h1, h2⟩

/-- A compact `C ⊆ ℝ` is the disjoint union of finitely many Borel sets of diameter `< δ`.

Blueprint: lmm:compact-small-partition -/
theorem _root_.Hilbert6.exists_measurableSet_partition_diam_lt {C : Set ℝ} (hC : IsCompact C)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (P : Fin n → Set ℝ), (∀ i, MeasurableSet (P i)) ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧ (⋃ i, P i) = C ∧
      ∀ i, Metric.diam (P i) < δ := by
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
  set ε := δ / 2 with hε
  have hε0 : 0 < ε := by positivity
  set N : ℕ := ⌈R / ε⌉₊ + 1
  have hN : (N : ℝ) = ⌈R / ε⌉₊ + 1 := by simp [N]
  have hbd : ∀ x ∈ C, -(N : ℤ) ≤ ⌊x / ε⌋ ∧ ⌊x / ε⌋ < N := fun x hx => by
    have hx := abs_le.1 (by simpa [Real.dist_eq] using hR hx : |x| ≤ R)
    have h1 : R / ε ≤ ⌈R / ε⌉₊ := Nat.le_ceil _
    constructor
    · refine Int.le_floor.2 ?_
      push_cast
      rw [le_div_iff₀ hε0]
      nlinarith [(div_le_iff₀ hε0).1 h1, hN]
    · refine Int.floor_lt.2 ?_
      push_cast
      rw [div_lt_iff₀ hε0]
      nlinarith [(div_le_iff₀ hε0).1 h1, hN]
  refine ⟨2 * N, fun i => C ∩ (fun x => ⌊x / ε⌋) ⁻¹' {(i : ℤ) - N}, fun i =>
    hC.isClosed.measurableSet.inter
      ((Int.measurable_floor.comp (measurable_id.div_const ε)) (measurableSet_singleton _)),
    fun i j hij => Set.disjoint_left.2 fun x hi hj => hij (Fin.ext ?_), ?_, fun i => ?_⟩
  · have := hi.2.symm.trans hj.2
    simp only [sub_left_inj, Nat.cast_inj] at this
    exact this
  · refine Set.Subset.antisymm (Set.iUnion_subset fun i => Set.inter_subset_left) fun x hx => ?_
    obtain ⟨h1, h2⟩ := hbd x hx
    refine Set.mem_iUnion.2 ⟨⟨(⌊x / ε⌋ + N).toNat, by omega⟩, hx, ?_⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    omega
  · refine (Metric.diam_le_of_forall_dist_le hε0.le fun x hx y hy => ?_).trans_lt (by linarith)
    have hx' := hx.2; have hy' := hy.2
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx' hy'
    have a1 := Int.floor_le (x / ε); have a2 := Int.lt_floor_add_one (x / ε)
    have b1 := Int.floor_le (y / ε); have b2 := Int.lt_floor_add_one (y / ε)
    rw [hx'] at a1 a2; rw [hy'] at b1 b2
    rw [le_div_iff₀ hε0] at a1 b1; rw [div_lt_iff₀ hε0] at a2 b2
    rw [Real.dist_eq, abs_le]
    constructor <;> nlinarith

/-- Finite additivity of a projection-valued measure on `ℝ`. -/
private lemma pvm_apply_iUnion_fin (μ : Spectral.ProjectionValuedMeasure ℝ H) {n : ℕ}
    (P : Fin n → Set ℝ) (hP : ∀ i, MeasurableSet (P i))
    (hdisj : Pairwise fun i j => Disjoint (P i) (P j)) : μ (⋃ i, P i) = ∑ i, μ (P i) := by
  ext ψ
  set F : ℕ → Set ℝ := fun k => if h : k < n then P ⟨k, h⟩ else ∅ with hFdef
  have hF : ∀ k, MeasurableSet (F k) := fun k => by
    by_cases h : k < n <;> simp [F, h, hP]
  have hFd : Pairwise fun i j => Disjoint (F i) (F j) := fun i j hij => by
    by_cases hi : i < n <;> by_cases hj : j < n
    · simpa [F, hi, hj] using
        hdisj (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) fun e => hij (congrArg Fin.val e)
    all_goals simp [F, hi, hj]
  have e := apply_biUnion_eq_sum μ F hF hFd n ψ
  have hU : (⋃ k ∈ Finset.range n, F k) = ⋃ i, P i := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_range, F]
    exact ⟨fun ⟨k, hk, hx⟩ => ⟨⟨k, hk⟩, by simpa [hk] using hx⟩,
      fun ⟨i, hx⟩ => ⟨i, i.isLt, by simpa [i.isLt] using hx⟩⟩
  rw [hU] at e
  rw [e, ← Fin.sum_univ_eq_sum_range (fun k => μ (F k) ψ)]
  simp [F]

/-- If `C₁, C₂ ⊆ ℝ` are compact and `(C₁ × C₂) ∩ Σ = ∅`, then `E_K(C₁) E_L(C₂) = 0`.

Blueprint: lmm:pw-joint-spectrum-compact-null -/
theorem spectralMeasure_mul_eq_zero_of_disjoint_jointSpectrum {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U) {C₁ C₂ : Set ℝ} (hC₁ : IsCompact C₁) (hC₂ : IsCompact C₂)
    (hdisj : C₁ ×ˢ C₂ ∩ jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC) = ∅) :
    μK C₁ * μL C₂ = 0 := by
  have hcov : C₁ ×ˢ C₂ ⊆ ⋃ j : {q : (ℝ × ℝ) × (ℝ × ℝ) //
      μK (Set.Ioo q.1.1 q.1.2) * μL (Set.Ioo q.2.1 q.2.2) = 0},
      Set.Ioo j.val.1.1 j.val.1.2 ×ˢ Set.Ioo j.val.2.1 j.val.2.2 := fun x hx => by
    have hx' : x ∉ jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC) :=
      fun h => Set.notMem_empty x (hdisj.subset ⟨hx, h⟩)
    simp only [jointSpectrum, Set.mem_ofPred_eq, not_forall, not_not] at hx'
    obtain ⟨a, b, c, d, h1, h2, h⟩ := hx'
    exact Set.mem_iUnion.2 ⟨⟨((a, b), (c, d)), h⟩, h1, h2⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (hC₁.prod hC₂)
    (fun j => isOpen_Ioo.prod isOpen_Ioo) hcov
  obtain ⟨n, P, hPm, hPd, hPU, hPδ⟩ := Hilbert6.exists_measurableSet_partition_diam_lt hC₁ hδ
  obtain ⟨m, Q, hQm, hQd, hQU, hQδ⟩ := Hilbert6.exists_measurableSet_partition_diam_lt hC₂ hδ
  have hempty : ∀ μ : Spectral.ProjectionValuedMeasure ℝ H, μ ∅ = 0 := fun μ => by
    simpa using pvm_apply_iUnion_fin μ (Fin.elim0 : Fin 0 → Set ℝ) (fun i => i.elim0)
      (fun i => i.elim0)
  rw [← hPU, ← hQU, pvm_apply_iUnion_fin _ P hPm hPd, pvm_apply_iUnion_fin _ Q hQm hQd,
    Finset.sum_mul_sum]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
  rcases (P i).eq_empty_or_nonempty with hi | ⟨p, hp⟩
  · rw [hi, hempty, zero_mul]
  rcases (Q k).eq_empty_or_nonempty with hk | ⟨q, hq⟩
  · rw [hk, hempty, mul_zero]
  obtain ⟨⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, h⟩, hj⟩ := hball (p, q)
    ⟨hPU ▸ Set.mem_iUnion.2 ⟨i, hp⟩, hQU ▸ Set.mem_iUnion.2 ⟨k, hq⟩⟩
  have hsub : P i ×ˢ Q k ⊆ Set.Ioo a b ×ˢ Set.Ioo c d := fun y hy => hj (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(Metric.dist_le_diam_of_mem (hC₁.isBounded.subset (hPU ▸ Set.subset_iUnion P i))
        hy.1 hp).trans_lt (hPδ i),
      (Metric.dist_le_diam_of_mem (hC₂.isBounded.subset (hQU ▸ Set.subset_iUnion Q k))
        hy.2 hq).trans_lt (hQδ k)⟩)
  have hPI : P i = P i ∩ Set.Ioo a b :=
    (Set.inter_eq_left.2 fun y hy => (hsub (Set.mk_mem_prod hy hq)).1).symm
  have hQJ : Q k = Set.Ioo c d ∩ Q k :=
    (Set.inter_eq_right.2 fun y hy => (hsub (Set.mk_mem_prod hp hy)).2).symm
  rw [hPI, hQJ, (μK).apply_inter (hPm i) measurableSet_Ioo,
    (μL).apply_inter measurableSet_Ioo (hQm k), mul_assoc, ← mul_assoc (μK (Set.Ioo a b)),
    show μK (Set.Ioo a b) * μL (Set.Ioo c d) = 0 from h, zero_mul, mul_zero]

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
  intro a b c d ha hc h
  rw [Prod.fst_neg, Set.mem_Ioo] at ha
  rw [Prod.snd_neg, Set.mem_Ioo] at hc
  have hJ := (modularConjugation_involution hM hΩ C hC).1
  obtain ⟨-, -, hK, hL, -⟩ :=
    modularConjugation_reflects_spectralMeasure hM hΩ C hC hU hUc hUM hUΩ
  refine hp (-b) (-a) (-d) (-c) ⟨by linarith [ha.2], by linarith [ha.1]⟩
    ⟨by linarith [hc.2], by linarith [hc.1]⟩ ?_
  ext ψ
  rw [← Set.neg_Ioo, ← Set.neg_Ioo]
  change μK (-Set.Ioo a b) (μL (-Set.Ioo c d) ψ) = 0
  rw [← hL, ← hK, hJ]
  change 𝒥 ((μK (Set.Ioo a b) * μL (Set.Ioo c d)) (𝒥 ψ)) = 0
  rw [h]; simp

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
  obtain ⟨-, -, -, -, hF⟩ := modularConjugation_reflects_spectralMeasure hM hΩ C hC hU hUc hUM hUΩ
  have hJ := (modularConjugation_involution hM hΩ C hC).1
  obtain ⟨_, e⟩ := modularOperatorSqrt_apply_of_mem hM hΩ C hC hQ
  have key := inner_passivityFunction_add_star_nonneg hM hU hUc hUM hUΩ hP hQ
  have hs : star Q Ω = 𝒥 (Δs ⟨Q Ω, h⟩) := by rw [e, hJ]
  have hFJ : F[Ksa] (𝒥 (Δs ⟨Q Ω, h⟩)) = 𝒥 (-F[Ksa] (Δs ⟨Q Ω, h⟩)) := by rw [← hF, hJ]
  have hi : ∀ x y : H, ⟪𝒥 x, 𝒥 y⟫_ℂ = conj ⟪x, y⟫_ℂ :=
    inner_map_map_of_conjLinearIsometry (𝒥).toLinearIsometry
  rw [hs, hFJ, hi, inner_neg_right, Complex.add_re, Complex.conj_re, Complex.neg_re] at key
  linarith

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
  obtain ⟨hdom, hS⟩ := tomitaOperator_eq_modularConjugation_sqrt hM hΩ C hC
  obtain ⟨x, hxM, h1, h2⟩ := tomitaOperator_exists_seq_tendsto hM hΩ C hC ⟨ψ, hdom ▸ h⟩
  have hJ := ((modularConjugation hM hΩ C hC).continuous.tendsto _).comp h2
  rw [hS ψ _ h, (modularConjugation_involution hM hΩ C hC).1] at hJ
  have hq : Continuous fun v : H => (⟪v, F[Ksa] v⟫_ℂ).re := by fun_prop
  refine le_of_tendsto_of_tendsto' ((hq.tendsto _).comp hJ) ((hq.tendsto _).comp h1) fun n => ?_
  obtain ⟨hn, e⟩ := modularOperatorSqrt_apply_of_mem hM hΩ C hC (hxM n)
  have := inner_passivityFunction_modularOperatorSqrt_le_of_mem hM hΩ C hC hU hUc hUM hUΩ hP
    (hxM n) hn
  rw [e] at this
  exact this

/-- `|F(λ)| ≤ 1` for `F(λ) = λ e^{-λ²/2}`. -/
private lemma abs_passivityFunction_le (x : ℝ) : |x * Real.exp (-x ^ 2 / 2)| ≤ 1 := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h2 : |x| ≤ Real.exp (x ^ 2 / 2) := by
    nlinarith [Real.add_one_le_exp (x ^ 2 / 2), sq_abs x, sq_nonneg (|x| - 1)]
  calc |x| * Real.exp (-x ^ 2 / 2) ≤ Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero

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
  have hb := abs_passivityFunction_le
  have hF : (fun x : ℝ => ((x * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ)) ∈ Spectral.BddMeasurable ℝ :=
    ⟨by fun_prop, 1, fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hb x⟩
  set μ := spectralMeasure hK
  have hfin : IsFiniteMeasure (μ.assoc ξ) :=
    ⟨by rw [assoc_univ_eq]; exact ENNReal.ofReal_lt_top⟩
  have hν : ∀ᵐ x ∂(μ.assoc ξ), x ∈ I := by
    rw [ae_iff]
    change μ.assoc ξ Iᶜ = 0
    rw [measure_compl hI (measure_ne_top _ _), assoc_apply_eq_norm_sq _ _ hI, hξ,
      assoc_univ_eq, tsub_self]
  have hm : (μ.assoc ξ).real Set.univ = ‖ξ‖ ^ 2 := by
    rw [measureReal_def, assoc_univ_eq, ENNReal.toReal_ofReal (by positivity)]
  have hint : Integrable (fun x : ℝ => x * Real.exp (-x ^ 2 / 2)) (μ.assoc ξ) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  rw [μ.inner_integral hF ξ, integral_complex_ofReal, Complex.ofReal_re]
  refine ⟨rfl, ?_, ?_⟩
  · have h1 := integral_mono_ae (integrable_const (sInf (𝔽 '' I))) hint (hν.mono fun x hx =>
      csInf_le ⟨-1, by rintro _ ⟨y, -, rfl⟩; exact (abs_le.1 (hb y)).1⟩ ⟨x, hx, rfl⟩)
    rwa [integral_const, hm, smul_eq_mul, mul_comm] at h1
  · have h2 := integral_mono_ae hint (integrable_const (sSup (𝔽 '' I))) (hν.mono fun x hx =>
      le_csSup ⟨1, by rintro _ ⟨y, -, rfl⟩; exact (abs_le.1 (hb y)).2⟩ ⟨x, hx, rfl⟩)
    rwa [integral_const, hm, smul_eq_mul, mul_comm] at h2

/-- For `ε₀ > 0` and `b > 0` there is `δ ∈ (0, ε₀)` such that `sup_I F < e^b inf_I F` on
`I = (ε₀ - δ, ε₀ + δ)`, `F(λ) = λ e^{-λ²/2}`.

Blueprint: lmm:pw-ratio-interval -/
theorem _root_.Hilbert6.exists_sSup_passivityFunction_lt {ε₀ b : ℝ} (hε₀ : 0 < ε₀) (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε₀ ∧
      sSup (𝔽 '' Set.Ioo (ε₀ - δ) (ε₀ + δ)) <
        Real.exp b * sInf (𝔽 '' Set.Ioo (ε₀ - δ) (ε₀ + δ)) := by
  set f : ℝ → ℝ := 𝔽
  have hf0 : 0 < f ε₀ := mul_pos hε₀ (Real.exp_pos _)
  have heb : 1 < Real.exp b := Real.one_lt_exp_iff.2 hb
  set η := f ε₀ * (Real.exp b - 1) / (2 * (Real.exp b + 1))
  have hη : 0 < η := div_pos (mul_pos hf0 (by linarith)) (by positivity)
  have hηe : η * (2 * (Real.exp b + 1)) = f ε₀ * (Real.exp b - 1) :=
    div_mul_cancel₀ _ (by positivity)
  obtain ⟨δ', hδ', hδ⟩ := Metric.continuousAt_iff.1 (by fun_prop : Continuous f).continuousAt η hη
  refine ⟨min δ' (ε₀ / 2), lt_min hδ' (by linarith), (min_le_right _ _).trans_lt (by linarith),
    ?_⟩
  have hI : ∀ y ∈ f '' Set.Ioo (ε₀ - min δ' (ε₀ / 2)) (ε₀ + min δ' (ε₀ / 2)), |y - f ε₀| < η := by
    rintro _ ⟨x, hx, rfl⟩
    refine hδ ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2, min_le_left δ' (ε₀ / 2)]
  have hne : (f '' Set.Ioo (ε₀ - min δ' (ε₀ / 2)) (ε₀ + min δ' (ε₀ / 2))).Nonempty :=
    ⟨f ε₀, ε₀, ⟨by linarith [lt_min hδ' (half_pos hε₀)], by linarith [lt_min hδ' (half_pos hε₀)]⟩,
      rfl⟩
  calc _ ≤ f ε₀ + η := csSup_le hne fun y hy => by linarith [(abs_lt.1 (hI y hy)).2]
    _ < Real.exp b * (f ε₀ - η) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_csInf hne fun y hy => by
        linarith [(abs_lt.1 (hI y hy)).1]) (Real.exp_pos _).le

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
  intro hmem
  obtain ⟨δ, hδ, hδε, hlt⟩ := Hilbert6.exists_sSup_passivityFunction_lt hε₀ (half_pos hl₀)
  set I := Set.Ioo (ε₀ - δ) (ε₀ + δ)
  set J' := Set.Ioo (l₀ / 2) (l₀ + 1)
  refine hmem (ε₀ - δ) (ε₀ + δ) (l₀ / 2) (l₀ + 1) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ?_
  have hcomm := (spectralMeasure_generator_comm_log hM hΩ C hC hU hUc hUM hUΩ).1 I J'
  have hidem : ∀ (μ : Spectral.ProjectionValuedMeasure ℝ H) (E : Set ℝ) (x : H),
      μ E (μ E x) = μ E x :=
    fun μ E x => congrArg (· x) (μ.isStarProjection_apply E).isIdempotentElem.eq
  ext φ
  set ψ := μK I (μL J' φ)
  change ψ = 0
  have hψK : μK I ψ = ψ := hidem _ _ _
  have hψL : μL J' ψ = ψ := by
    change (μL J' * μK I) (μL J' φ) = _
    rw [← hcomm]
    change μK I (μL J' (μL J' φ)) = _
    rw [hidem]
  obtain ⟨h, -, hlow, -⟩ := modularOperatorSqrt_spectralMeasure_log_bounds hM hΩ C hC
    measurableSet_Ioo Set.Ioo_subset_Icc_self hψL
  obtain ⟨h', e⟩ :=
    spectralMeasure_generator_comm_modularOperatorSqrt hM hΩ C hC hU hUc hUM hUΩ I ψ h
  have hχ : μK I (Δs ⟨ψ, h⟩) = Δs ⟨ψ, h⟩ := by
    rw [← e]; exact congrArg Δs (Subtype.ext hψK)
  have hmod := inner_passivityFunction_modularOperatorSqrt_le hM hΩ C hC hU hUc hUM hUΩ hP h
  obtain ⟨-, -, hup⟩ := inner_passivityFunction_bounds Ksa measurableSet_Ioo hψK
  obtain ⟨-, hlo, -⟩ := inner_passivityFunction_bounds Ksa measurableSet_Ioo hχ
  have hne : (𝔽 '' I).Nonempty := ⟨_, ε₀, ⟨by linarith, by linarith⟩, rfl⟩
  have hmM : sInf (𝔽 '' I) ≤ sSup (𝔽 '' I) := csInf_le_csSup hne
    ⟨-1, by rintro _ ⟨y, -, rfl⟩; exact (abs_le.1 (abs_passivityFunction_le y)).1⟩
    ⟨1, by rintro _ ⟨y, -, rfl⟩; exact (abs_le.1 (abs_passivityFunction_le y)).2⟩
  have heb : 1 < Real.exp (l₀ / 2) := Real.one_lt_exp_iff.2 (half_pos hl₀)
  have hm0 : 0 < sInf (𝔽 '' I) := by nlinarith
  have hs : ‖ψ‖ ^ 2 ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left hlow hm0.le, sq_nonneg ‖ψ‖]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hs (sq_nonneg _)))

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
  have hneg := fun p (hp : p ∈ jointSpectrum Ksa _) =>
    neg_mem_jointSpectrum hM hΩ C hC hU hUc hUM hUΩ hp
  refine ⟨fun p hp => show p.1 * p.2 ≤ 0 from not_lt.1 fun hpos => ?_, hneg⟩
  rcases lt_or_gt_of_ne (show p.1 ≠ 0 by rintro h; simp [h] at hpos) with h1 | h1
  · exact not_mem_jointSpectrum_of_pos hM hΩ C hC hU hUc hUM hUΩ hP (neg_pos.2 h1)
      (neg_pos.2 (by nlinarith : p.2 < 0)) (hneg p hp)
  · exact not_mem_jointSpectrum_of_pos hM hΩ C hC hU hUc hUM hUΩ hP h1 (by nlinarith) hp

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
  set μ := spectralMeasure hA
  -- bounded measurable truncations `B S N ↑ S`
  let D : Set ℝ → ℕ → Set ℝ := fun S => disjointed fun n : ℕ => S ∩ Set.Icc (-n : ℝ) n
  let B : Set ℝ → ℕ → Set ℝ := fun S N => ⋃ k ∈ Finset.range N, D S k
  have hDm : ∀ S, MeasurableSet S → ∀ k, MeasurableSet (D S k) := fun S hS =>
    MeasurableSet.disjointed fun n => hS.inter measurableSet_Icc
  have hBm : ∀ S, MeasurableSet S → ∀ N, MeasurableSet (B S N) := fun S hS N =>
    Finset.measurableSet_biUnion _ fun k _ => hDm S hS k
  have hBS : ∀ S N, B S N ⊆ S := fun S N => Set.iUnion₂_subset fun k _ =>
    (disjointed_le _ k).trans Set.inter_subset_left
  have hBb : ∀ S N, Bornology.IsBounded (B S N) := fun S N =>
    (Metric.isBounded_Icc (-N : ℝ) N).subset <| Set.iUnion₂_subset fun k hk =>
      ((disjointed_le _ k).trans Set.inter_subset_right).trans <|
        Set.Icc_subset_Icc (by simp [(Finset.mem_range.1 hk).le]) (by
          exact_mod_cast (Finset.mem_range.1 hk).le)
  have hlim : ∀ S, MeasurableSet S → ∀ ψ : H,
      Tendsto (fun N => μ (B S N) ψ) atTop (𝓝 (μ S ψ)) := fun S hS ψ => by
    have hU : (⋃ k, D S k) = S := by
      rw [iUnion_disjointed, ← Set.inter_iUnion]
      refine Set.inter_eq_left.2 fun x _ => Set.mem_iUnion.2 ?_
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      exact ⟨n, abs_le.1 hn⟩
    have hs := μ.hasSum_apply (D S) (hDm S hS) (disjoint_disjointed _) ψ
    rw [hU] at hs
    refine hs.tendsto_sum_nat.congr fun N => ?_
    exact (apply_biUnion_eq_sum μ (D S) (hDm S hS) (disjoint_disjointed _) N ψ).symm
  have hsep : ∀ {S T S' T'}, IsSpectrallySeparated C S T → S' ⊆ S → T' ⊆ T →
      IsSpectrallySeparated C S' T' := fun ⟨δ, hδ, hST⟩ hS hT =>
    ⟨δ, hδ, fun t ht s hs c hc => hST t (hT ht) s (hS hs) c hc⟩
  -- first remove the boundedness of `S`, then of `T`
  have h1 : ∀ S T, MeasurableSet S → MeasurableSet T → Bornology.IsBounded T →
      IsSpectrallySeparated C S T → μ T * Q * μ S = 0 := fun S T hS hT hTb hST => by
    ext ψ
    refine tendsto_nhds_unique (((μ T * Q).continuous.tendsto _).comp (hlim S hS ψ) |>.congr
      fun N => ?_) tendsto_const_nhds
    simpa using congrArg (· ψ) (h _ T (hBm S hS N) hT (hBb S N) hTb (hsep hST (hBS S N) le_rfl))
  intro S T hS hT hST
  ext ψ
  refine tendsto_nhds_unique ((hlim T hT (Q (μ S ψ))).congr fun N => ?_) tendsto_const_nhds
  simpa using congrArg (· ψ) (h1 S _ hS (hBm T hT N) (hBb T N) (hsep hST le_rfl (hBS T N)))

open scoped FourierTransform in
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
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  set c : ℝ := -(2 * Real.pi)⁻¹ with hc
  have hc0 : c ≠ 0 := by simp [hc]
  -- `ℱ[f] x = 𝓕 f (c x)` with `c = -1/2π`
  have key : ∀ (f : ℝ → ℂ) (x : ℝ),
      ∫ t : ℝ, f t * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) = 𝓕 f (c * x) := by
    intro f x
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [smul_eq_mul, hc]
    rw [mul_comm]
    congr 2
    push_cast
    field_simp
  have neg : ∀ (f : ℝ → ℂ) (y : ℝ),
      ∫ a : ℝ, f a * Complex.exp (-(Complex.I * (y : ℂ) * (a : ℂ))) = 𝓕 f (c * -y) := by
    intro f y
    rw [← key]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    congr 2
    push_cast
    ring
  -- dilation
  have scale : ∀ (F : ℝ → ℂ) (d w : ℝ), d ≠ 0 →
      𝓕 (fun v => F (d * v)) w = |d⁻¹| • 𝓕 F (d⁻¹ * w) := by
    intro F d w hd
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← Measure.integral_comp_mul_left (fun u => Complex.exp (↑(-2 * Real.pi * u * (d⁻¹ * w)) *
        Complex.I) • F u) d]
    congr 1
    ext v
    congr 4
    field_simp
  have inv : ∀ ψ : SchwartzMap ℝ ℂ, ∀ y, 𝓕 ⇑(𝓕 ψ : SchwartzMap ℝ ℂ) (-y) = ψ y := fun ψ y => by
    rw [SchwartzMap.fourier_coe, ← Real.fourierInv_eq_fourier_neg,
      ψ.continuous.fourierInv_fourier_eq ψ.integrable
        (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 ψ).integrable)]
  have h2π : |c⁻¹| = 2 * Real.pi := by simp [hc, abs_of_pos Real.pi_pos]
  refine ⟨fun h => ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc0)) (𝓕 h), ?_, fun y => ?_⟩,
    fun φ => ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (-c) (neg_ne_zero.2 hc0)))
      ((((2 * Real.pi : ℝ) : ℂ)⁻¹) • 𝓕 φ), fun y => ?_, ?_⟩⟩
  · funext x
    rw [key]
    simp [SchwartzMap.fourier_coe, mul_comm]
  · rw [neg, show ℱ[h] = fun a => 𝓕 h (c * a) from funext (key h), scale _ _ _ hc0,
      inv_mul_cancel_left₀ hc0, inv, h2π, Complex.real_smul]
    push_cast
    field_simp
  · rw [neg]
    simp [SchwartzMap.fourier_coe, mul_comm]
  · funext x
    rw [key, show ⇑(SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (-c) (neg_ne_zero.2 hc0)))
      ((((2 * Real.pi : ℝ) : ℂ)⁻¹) • 𝓕 φ)) =
        fun v => ((((2 * Real.pi : ℝ) : ℂ)⁻¹) • 𝓕 φ) (-c * v)
      from funext fun v => by simp [mul_comm], scale _ _ _ (neg_ne_zero.2 hc0),
      ← SchwartzMap.fourier_coe, FourierTransform.fourier_smul, inv_neg, neg_mul,
      inv_mul_cancel_left₀ hc0, smul_apply, SchwartzMap.fourier_coe, inv,
      abs_neg, h2π, Complex.real_smul, smul_eq_mul]
    push_cast
    field_simp

/-- **Smooth bumps.** For compact `S ⊆ ℝ` and `δ > 0` there is a smooth `φ : ℝ → [0, 1]` with
`φ = 1` on `S`, `φ = 0` off the `δ`-thickening `S^δ`, and compact support.

Blueprint: lmm:smooth-bump -/
theorem _root_.Hilbert6.exists_contDiff_bump_thickening {S : Set ℝ} (hS : IsCompact S) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ S, φ x = 1) ∧ (∀ x ∉ Metric.thickening δ S, φ x = 0) ∧ HasCompactSupport φ := by
  obtain ⟨f, hf0, hf1, hf01⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed (modelWithCornersSelf ℝ ℝ) (n := ⊤)
      Metric.isOpen_thickening.isClosed_compl hS.isClosed
      (Set.disjoint_compl_left_iff_subset.2 (Metric.self_subset_thickening hδ S))
  exact ⟨f, contMDiff_iff_contDiff.1 f.contMDiff, hf01, fun x hx => hf1 hx, fun x hx => hf0 hx,
    HasCompactSupport.intro' hS.cthickening Metric.isClosed_cthickening
      fun x hx => hf0 fun h => hx (Metric.thickening_subset_cthickening _ _ h)⟩

/-- **Smooth bumps are Fourier transforms of Schwartz functions.** For compact `S ⊆ ℝ` and
`δ > 0` there is a Schwartz `g` with `ĝ` real, `0 ≤ ĝ ≤ 1`, `ĝ = 1` on `S` and `ĝ = 0` off `S^δ`.

Blueprint: lmm:smooth-bump-fourier -/
theorem _root_.Hilbert6.exists_schwartz_fourierAverage_bump {S : Set ℝ} (hS : IsCompact S)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : SchwartzMap ℝ ℂ, (∀ x, (((ℱ[g] x).re : ℝ) : ℂ) = ℱ[g] x) ∧
      (∀ x, 0 ≤ (ℱ[g] x).re ∧ (ℱ[g] x).re ≤ 1) ∧ (∀ x ∈ S, ℱ[g] x = 1) ∧
      ∀ x ∉ Metric.thickening δ S, ℱ[g] x = 0 := by
  obtain ⟨φ, hφs, hφ01, hφ1, hφ0, hφc⟩ := Hilbert6.exists_contDiff_bump_thickening hS hδ
  obtain ⟨g, -, hg⟩ := Hilbert6.fourierAverage_inversion.2
    ((hφc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφs))
  have e : ∀ x, ℱ[g] x = (φ x : ℂ) := fun x => congrFun hg x
  exact ⟨g, fun x => by rw [e, Complex.ofReal_re], fun x => by simpa [e] using hφ01 x,
    fun x hx => by simp [e, hφ1 x hx], fun x hx => by simp [e, hφ0 x hx]⟩

/-- **The Fourier kernel as a double integral.** For Schwartz `f, g, h`, the kernel
`κ(u, w) = ∫ h(u - x) f(x) g(x + w) dx` equals
`(4π²)⁻¹ ∬ ĥ(a) ĝ(b) f̂(a - b) e^{-i(ua + wb)} da db`.

Blueprint: lmm:fourier-kernel-integral -/
theorem _root_.Hilbert6.integral_fourierKernel_eq (f g h : SchwartzMap ℝ ℂ) (u w : ℝ) :
    ∫ x : ℝ, h (u - x) * f x * g (x + w) =
      ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ a : ℝ, ∫ b : ℝ,
        ℱ[h] a * ℱ[g] b * ℱ[f] (a - b) *
          Complex.exp (-(Complex.I * ((u : ℂ) * (a : ℂ) + (w : ℂ) * (b : ℂ)))) := by
  obtain ⟨hh, hhe, hinv⟩ := Hilbert6.fourierAverage_inversion.1 h
  obtain ⟨gg, gge, ginv⟩ := Hilbert6.fourierAverage_inversion.1 g
  have eh : ∀ a, ℱ[h] a = hh a := fun a => (congrFun hhe a).symm
  have eg : ∀ a, ℱ[g] a = gg a := fun a => (congrFun gge a).symm
  simp only [eh, eg] at hinv ginv ⊢
  set c : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹
  have hc : ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ = c * c := by
    simp only [c, ← mul_inv]; push_cast; ring
  set K : ℝ → ℝ × ℝ → ℂ := fun x p =>
    hh p.1 * Complex.exp (-(Complex.I * ((u - x : ℝ) : ℂ) * (p.1 : ℂ))) *
      (gg p.2 * Complex.exp (-(Complex.I * ((x + w : ℝ) : ℂ) * (p.2 : ℂ)))) * f x
  have step1 : ∀ x, h (u - x) * f x * g (x + w) = c * c * ∫ p, K x p := fun x => by
    rw [hinv, ginv, Measure.volume_eq_prod, integral_mul_const,
      integral_prod_mul (fun a : ℝ => hh a * Complex.exp (-(Complex.I * ((u - x : ℝ) : ℂ) * a)))
        (fun b : ℝ => gg b * Complex.exp (-(Complex.I * ((x + w : ℝ) : ℂ) * b)))]
    ring
  have hK : Integrable (Function.uncurry K) (volume.prod volume) := by
    refine Integrable.mono' (f.integrable.norm.mul_prod
      (hh.integrable.norm.mul_prod gg.integrable.norm)) ?_ (Eventually.of_forall fun q => ?_)
    · have := hh.continuous; have := gg.continuous; have := f.continuous
      exact (by fun_prop : Continuous (Function.uncurry K)).aestronglyMeasurable
    · obtain ⟨x, a, b⟩ := q
      simp only [K, Function.uncurry_apply_pair, norm_mul, Complex.norm_exp, Complex.neg_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
      exact le_of_eq (by ring)
  have step3 : ∀ p : ℝ × ℝ, ∫ x, K x p = hh p.1 * gg p.2 *
      (∫ t : ℝ, f t * Complex.exp (Complex.I * ↑t * ↑(p.1 - p.2))) *
        Complex.exp (-(Complex.I * (↑u * ↑p.1 + ↑w * ↑p.2))) := fun p => by
    rw [mul_right_comm, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have e : Complex.exp (-(Complex.I * ((u - x : ℝ) : ℂ) * p.1)) *
        Complex.exp (-(Complex.I * ((x + w : ℝ) : ℂ) * p.2)) =
        Complex.exp (-(Complex.I * (u * p.1 + w * p.2))) *
          Complex.exp (Complex.I * x * ((p.1 - p.2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; push_cast; ring_nf
    linear_combination hh p.1 * gg p.2 * f x * e
  rw [integral_congr_ae (Eventually.of_forall step1), integral_const_mul, ← hc,
    integral_integral_swap hK, integral_congr_ae (Eventually.of_forall step3),
    Measure.volume_eq_prod, integral_prod _ (hK.integral_prod_right.congr
      (Eventually.of_forall step3))]

/-- **A vanishing Fourier kernel.** For Schwartz `f, g, h` with `ĥ(a) ĝ(b) f̂(a - b) = 0` for all
`a, b`, the kernel `κ(u, w) = ∫ h(u - x) f(x) g(x + w) dx` vanishes identically.

Blueprint: lmm:fourier-kernel-vanishes -/
theorem _root_.Hilbert6.integral_fourierKernel_eq_zero {f g h : SchwartzMap ℝ ℂ}
    (hfgh : ∀ a b : ℝ, ℱ[h] a * ℱ[g] b * ℱ[f] (a - b) = 0) (u w : ℝ) :
    ∫ x : ℝ, h (u - x) * f x * g (x + w) = 0 := by
  simp only [Hilbert6.integral_fourierKernel_eq, hfgh, zero_mul, integral_zero, mul_zero]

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
  by_contra hne
  simp only [mul_ne_zero_iff] at hne
  obtain ⟨⟨ha, hb⟩, hc⟩ := hne
  have hT := not_not.1 (mt (hh a) ha)
  have hS := not_not.1 (mt (hg b) hb)
  rw [Metric.thickening_closure, Metric.mem_thickening_iff] at hT hS
  obtain ⟨t, ht, hat⟩ := hT
  obtain ⟨s, hs, hbs⟩ := hS
  have := hST t ht s hs _ (not_not.1 (mt (hf _) hc))
  rw [Real.dist_eq] at hat hbs
  obtain ⟨h1, h2⟩ := abs_sub_lt_iff.1 hat
  obtain ⟨h3, h4⟩ := abs_sub_lt_iff.1 hbs
  exact (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩).not_ge this

omit [CompleteSpace H] in
/-- **The sandwich integrand is integrable.** For a strongly continuous one-parameter unitary
group `V`, a bounded `Q`, Schwartz `f, g, h` and `ξ ∈ H`, the map
`(x, y, z) ↦ h(y) f(x) g(z) V(x + y) Q V(z - x) ξ` is Bochner integrable on `ℝ³`.

Blueprint: lmm:flow-smoothing-triple-integrable -/
theorem integrable_flowSmoothing_sandwich {V : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hVc : IsStronglyContinuous V) (Q : H →L[ℂ] H)
    (f g h : SchwartzMap ℝ ℂ) (ξ : H) :
    Integrable fun p : ℝ × ℝ × ℝ =>
      (h p.2.1 * f p.1 * g p.2.2) • V (p.1 + p.2.1) (Q (V (p.2.2 - p.1) ξ)) := by
  have hcont : ∀ {X : Type} [TopologicalSpace X] {a : X → ℝ} {b : X → H}, Continuous a →
      Continuous b → Continuous fun p => V (a p) (b p) := fun {X _ a b} ha hb => by
    refine continuous_iff_continuousAt.2 fun p₀ => ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_)
      (g := fun p => ‖b p - b p₀‖ + ‖V (a p) (b p₀) - V (a p₀) (b p₀)‖) ?_
    · calc ‖V (a p) (b p) - V (a p₀) (b p₀)‖
          = ‖V (a p) (b p - b p₀) + (V (a p) (b p₀) - V (a p₀) (b p₀))‖ := by
            rw [map_sub]; abel_nf
        _ ≤ _ := (norm_add_le _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
    · simpa using (((hb.tendsto p₀).sub_const (b p₀)).norm.add
        ((((hVc (b p₀)).comp ha).tendsto p₀).sub_const (V (a p₀) (b p₀))).norm)
  have hc : Continuous fun p : ℝ × ℝ × ℝ => V (p.1 + p.2.1) (Q (V (p.2.2 - p.1) ξ)) :=
    hcont (by fun_prop) (Q.continuous.comp (hcont (by fun_prop) continuous_const))
  refine Integrable.mono' ((f.integrable.norm.mul_prod
    (h.integrable.norm.mul_prod g.integrable.norm)).mul_const (‖Q‖ * ‖ξ‖))
    (((h.continuous.comp (by fun_prop)).mul (f.continuous.comp continuous_fst) |>.mul
      (g.continuous.comp (by fun_prop))).smul hc).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [norm_smul, LinearIsometryEquiv.norm_map, norm_mul, norm_mul]
  calc _ ≤ ‖h p.2.1‖ * ‖f p.1‖ * ‖g p.2.2‖ * (‖Q‖ * ‖ξ‖) := by
        gcongr
        exact (Q.le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
    _ = _ := by ring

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
  have hV := isOneParameterUnitaryGroup_expUnitary hA
  have hVc := isStronglyContinuous_expUnitary hA
  have hW : ∀ (W : H ≃ₗᵢ[ℂ] H) (φ : ℝ → H), ∫ t, W (φ t) = W (∫ t, φ t) := fun W φ =>
    W.toLinearIsometry.integral_comp_comm φ
  have hI := integrable_flowSmoothing_sandwich hVc Q f g h ξ
  rw [Measure.volume_eq_prod] at hI ⊢
  rw [integral_prod _ hI, ← integral_smul_expUnitary hA g.integrable,
    (flowSmoothing_bounded hV hVc Q f.integrable).1, ← ContinuousLinearMap.integral_comp_comm _
      (integrable_flowSmoothing_integrand hV hVc Q f.integrable _)]
  refine integral_congr_ae (hI.prod_right_ae.mono fun x hx => ?_)
  have hgi : Integrable fun z => g z • expUnitary hA (z - x) ξ :=
    (g.integrable.norm.mul_const ‖ξ‖).mono' (g.continuous.smul
      ((hVc ξ).comp (continuous_sub_right x))).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [norm_smul, LinearIsometryEquiv.norm_map])
  simp only at hx ⊢
  rw [Measure.volume_eq_prod, integral_prod _ hx, ← integral_smul_expUnitary hA h.integrable]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have e : ∀ z, (expUnitary hA x).symm (g z • expUnitary hA z ξ) =
      g z • expUnitary hA (z - x) ξ := fun z => by
    rw [map_smul, symm_apply_eq_neg hV, ← hV.map_add, neg_add_eq_sub]
  simp only [← hW, e]
  rw [← Q.integral_comp_comm hgi, ← hW, ← integral_smul, ← hW, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [map_smul, smul_smul, add_comm x y, hV.map_add y x]
  ring_nf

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
  have hI := integrable_flowSmoothing_sandwich
    (isStronglyContinuous_expUnitary hA) Q f g h ξ
  set F : ℝ × ℝ × ℝ → H := fun p =>
    (h p.2.1 * f p.1 * g p.2.2) • expUnitary hA (p.1 + p.2.1) (Q (expUnitary hA (p.2.2 - p.1) ξ))
  have hΦ : MeasurePreserving (fun p : ℝ × ℝ × ℝ => (p.1, (p.2.1 - p.1, p.1 + p.2.2))) := by
    rw [Measure.volume_eq_prod]
    refine (MeasurePreserving.id volume).skew_product (g := fun x (q : ℝ × ℝ) => (q.1 - x, x + q.2))
      (by fun_prop : Measurable fun p : ℝ × ℝ × ℝ => (p.2.1 - p.1, p.1 + p.2.2))
      (ae_of_all _ fun x => ?_)
    convert (measurePreserving_add_right volume ((-x, x) : ℝ × ℝ)).map_eq using 2
    ext q <;> simp [sub_eq_add_neg, add_comm]
  rw [← integral_flowSmoothing_sandwich, ← hΦ.map_eq,
    integral_map hΦ.measurable.aemeasurable (by rw [hΦ.map_eq]; exact hI.aestronglyMeasurable)]
  have hJ := ((hΦ.integrable_comp hI.aestronglyMeasurable).2 hI).swap
  rw [Measure.volume_eq_prod] at hJ ⊢
  rw [← integral_prod_swap]
  refine (integral_prod _ hJ).trans (integral_congr_ae (Eventually.of_forall fun q => ?_))
  simp only [Function.comp_apply, Prod.swap_prod_mk, ← integral_smul_const]
  simp [F]

/-- **Smoothings are spectrally localized.** For `V(t) = e^{itA}` and a Schwartz `f` with
`f̂ = 0` off `C`, every smoothing `Q^V_f` has `A`-spectral support in `C`.

Blueprint: lmm:flow-smoothing-spectral-support -/
theorem hasSpectralSupportIn_flowSmoothing {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f : SchwartzMap ℝ ℂ} {C : Set ℝ} (hf : ∀ x ∉ C, ℱ[f] x = 0)
    (Q : H →L[ℂ] H) :
    HasSpectralSupportIn hA C (flowSmoothing (expUnitary hA) Q f) := by
  set μ := spectralMeasure hA
  have hbdd : ∀ k : SchwartzMap ℝ ℂ, (∀ x, (((ℱ[k] x).re : ℝ) : ℂ) = ℱ[k] x) →
      (∀ x, 0 ≤ (ℱ[k] x).re ∧ (ℱ[k] x).re ≤ 1) → ℱ[k] ∈ Spectral.BddMeasurable ℝ := by
    intro k hr h01
    obtain ⟨kk, hkk, -⟩ := Hilbert6.fourierAverage_inversion.1 k
    refine ⟨hkk ▸ kk.continuous.measurable, 1, fun x => ?_⟩
    rw [← hr x, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(h01 x).1], (h01 x).2⟩
  have hind : ∀ {B : Set ℝ}, MeasurableSet B → B.indicator (1 : ℝ → ℂ) ∈ Spectral.BddMeasurable ℝ :=
    fun hB => ⟨measurable_const.indicator hB, 1, fun x =>
      (norm_indicator_le_norm_self (1 : ℝ → ℂ) x).trans (by simp)⟩
  refine hasSpectralSupportIn_of_isBounded hA fun S T hS hT hSb hTb ⟨δ, hδ, hST⟩ => ?_
  obtain ⟨g, hgr, hg01, hg1, hg0⟩ :=
    Hilbert6.exists_schwartz_fourierAverage_bump hSb.isCompact_closure (by positivity : 0 < δ / 3)
  obtain ⟨h, hhr, hh01, hh1, hh0⟩ :=
    Hilbert6.exists_schwartz_fourierAverage_bump hTb.isCompact_closure (by positivity : 0 < δ / 3)
  have hk := Hilbert6.integral_fourierKernel_eq_zero
    (Hilbert6.fourierAverage_mul_eq_zero_of_separated hδ hST hg0 hh0 hf)
  have eS : μ.integral ℱ[g] * μ S = μ S := by
    rw [← μ.integral_indicator hS, ← μ.integral_mul (hbdd g hgr hg01) (hind hS)]
    congr 1; funext x
    by_cases hx : x ∈ S
    · simp [hx, hg1 x (subset_closure hx)]
    · simp [hx]
  have eT : μ T * μ.integral ℱ[h] = μ T := by
    rw [← μ.integral_indicator hT, ← μ.integral_mul (hind hT) (hbdd h hhr hh01)]
    congr 1; funext x
    by_cases hx : x ∈ T
    · simp [hx, hh1 x (subset_closure hx)]
    · simp [hx]
  have h0 : μ.integral ℱ[h] * flowSmoothing (expUnitary hA) Q f * μ.integral ℱ[g] = 0 := by
    ext ξ
    change μ.integral ℱ[h] (flowSmoothing (expUnitary hA) Q f (μ.integral ℱ[g] ξ)) = 0
    rw [fourierAverage_flowSmoothing_eq_integral_kernel]
    simp [hk]
  rw [← eS, ← eT]
  calc _ = μ T * (μ.integral ℱ[h] * flowSmoothing (expUnitary hA) Q f * μ.integral ℱ[g]) * μ S := by
        simp only [mul_assoc]
    _ = 0 := by rw [h0, mul_zero, zero_mul]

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
  have hz : ∀ S T, MeasurableSet S → MeasurableSet T → IsSpectrallySeparated C S T → ∀ φ,
      spectralMeasure hA T (Q (spectralMeasure hA S φ)) = 0 := fun S T hS hT hST φ =>
    congrArg (· φ) (hQ S T hS hT hST)
  refine ⟨fun t S T hS hT hST => ?_, fun f hf S T hS hT hST => ?_⟩
  · ext ψ
    have e : (V t).symm (spectralMeasure hA S ψ) = spectralMeasure hA S ((V t).symm ψ) :=
      (V t).symm_apply_eq.2 (by rw [hVA, LinearIsometryEquiv.apply_symm_apply])
    change spectralMeasure hA T (V t (Q ((V t).symm (spectralMeasure hA S ψ)))) = 0
    rw [← hVA, e, hz S T hS hT hST, map_zero]
  · have h := (flowSmoothing_comm hV hVc Q hf).1 (spectralMeasure hA T) (spectralMeasure hA S)
      (fun t ψ => (hVA t T ψ).symm) (fun t ψ => (hVA t S ψ).symm)
    have h0 : spectralMeasure hA T ∘L Q ∘L spectralMeasure hA S = 0 := hQ S T hS hT hST
    rw [h0] at h
    refine h.trans (ContinuousLinearMap.ext fun ψ => ?_)
    simp [(flowSmoothing_bounded hV hVc 0 hf).1]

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
  have hK : ∀ (t : ℝ) (B : Set ℝ) (ψ : H), U t (μK B ψ) = μK B (U t ψ) := fun t B ψ => by
    by_cases hB : MeasurableSet B
    · have hi : B.indicator (1 : ℝ → ℂ) ∈ Spectral.BddMeasurable ℝ :=
        ⟨measurable_const.indicator hB, 1, fun x =>
          (norm_indicator_le_norm_self (1 : ℝ → ℂ) x).trans (by simp)⟩
      rw [← (μK).integral_indicator hB, (stone hU hUc).2.2.1, expUnitary_apply]
      change ((μK).integral (expFun t) * (μK).integral _) ψ =
        ((μK).integral _ * (μK).integral (expFun t)) ψ
      rw [← (μK).integral_mul (expFun_mem_bddMeasurable t) hi,
        ← (μK).integral_mul hi (expFun_mem_bddMeasurable t), mul_comm]
    · simp [(μK).apply_of_not_measurableSet hB]
  exact ⟨(hQ₁.conj_flowSmoothing hU hUc hK).1 t, (hQ₂.conj_flowSmoothing hU hUc
    (implementedFlow_groups_commute_fc hM hΩ C hC hU hUc hUM hUΩ).2.2.1).1 t⟩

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
  by_contra hne
  push Not at hne
  refine hp a b c d hab hcd (ContinuousLinearMap.ext fun ψ => congrFun
    ((μK (Set.Ioo a b) * μL (Set.Ioo c d)).continuous.ext_on hΩ.1 continuous_const
      (by rintro _ ⟨Q, hQ, rfl⟩; exact hne Q hQ)) ψ)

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
  obtain ⟨hΔ, hΔc, hΔs⟩ := modularUnitaryGroup_properties hM hΩ C hC
  have hΔM : ∀ t, ∀ a ∈ M, (conj[modularUnitaryGroup hM hΩ C hC t] a) ∈ M := fun t a ha => by
    rw [(hΔs t).2]; exact modularUnitaryGroup_conj_mem_of_mem hM hΩ C hC t ha
  refine ⟨flowSmoothing_mem hM hU hUc (fun t a ha => by rw [← hUM t]; exact ⟨a, ha, rfl⟩)
    (flowSmoothing_mem hM hΔ hΔc hΔM hQ₀ hf₂) hf₁, ?_⟩
  have h1 := flowSmoothing_expUnitary_apply_vector Ksa
    (fun t => by rw [← (stone hU hUc).2.2.1]; exact hUΩ t)
    (flowSmoothing (modularUnitaryGroup hM hΩ C hC) Q₀ f₂) hf₁
  have h2 : flowSmoothing (modularUnitaryGroup hM hΩ C hC) Q₀ f₂ Ω = _ :=
    flowSmoothing_expUnitary_apply_vector _ (modularUnitaryGroup_apply_self hM hΩ C hC) Q₀ hf₂
  rw [← funext (stone hU hUc).2.2.1] at h1
  rw [h1, h2]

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
  have cut : ∀ (μ : Spectral.ProjectionValuedMeasure ℝ H) {B : Set ℝ} {h : ℝ → ℂ},
      h ∈ Spectral.BddMeasurable ℝ → (∀ x ∈ B, h x = 1) → μ B * μ.integral h = μ B := by
    intro μ B h hh hB
    by_cases hBm : MeasurableSet B
    · rw [← μ.integral_indicator hBm, ← μ.integral_mul (indicator_one_mem_bddMeasurable hBm) hh]
      congr 1; funext x
      by_cases hx : x ∈ B <;> simp [hx, hB]
    · simp [μ.apply_of_not_measurableSet hBm]
  rw [mul_assoc (μK I), (spectralMeasure_generator_comm_log hM hΩ C hC hU hUc hUM hUΩ).2 J' h₁ hh₁,
    ← mul_assoc, cut _ hh₁ h₁I, mul_assoc, cut _ hh₂ h₂J']

/-- **The support of the double smoothing.** For a bounded `Q₀` (in the blueprint, `Q₀ ∈ M`) and
Schwartz `f₁, f₂` with `f̂₁ = 0` off a compact `C₁` and `f̂₂ = 0` off a compact `C₂`, the double
smoothing `Q = ((Q₀)^Δ_{f₂})^U_{f₁}` has `Sp Q ⊆ C₁ × C₂`.

Blueprint: lmm:arveson-a-support -/
theorem hasSpectralSupportIn_flowSmoothing_flowSmoothing {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U) (hUM : ∀ t, (fun a => conj[U t] a) '' M = M)
    (hUΩ : ∀ t, U t Ω = Ω) (Q₀ : H →L[ℂ] H) {f₁ f₂ : SchwartzMap ℝ ℂ}
    {C₁ C₂ : Set ℝ} (hf₁ : ∀ x ∉ C₁, ℱ[f₁] x = 0)
    (hf₂ : ∀ x ∉ C₂, ℱ[f₂] x = 0) :
    HasSpectralSupportIn Ksa C₁
        (flowSmoothing U (flowSmoothing (modularUnitaryGroup hM hΩ C hC) Q₀ f₂) f₁) ∧
      HasSpectralSupportIn (isSelfAdjoint_modularOperator_log hM hΩ C hC) C₂
        (flowSmoothing U (flowSmoothing (modularUnitaryGroup hM hΩ C hC) Q₀ f₂) f₁) := by
  have h1 := hasSpectralSupportIn_flowSmoothing Ksa hf₁
    (flowSmoothing (modularUnitaryGroup hM hΩ C hC) Q₀ f₂)
  rw [← funext (stone hU hUc).2.2.1] at h1
  have h2 : HasSpectralSupportIn (isSelfAdjoint_modularOperator_log hM hΩ C hC) C₂
      (flowSmoothing (modularUnitaryGroup hM hΩ C hC) Q₀ f₂) :=
    hasSpectralSupportIn_flowSmoothing _ hf₂ Q₀
  exact ⟨h1, (h2.conj_flowSmoothing hU hUc
    (implementedFlow_groups_commute_fc hM hΩ C hC hU hUc hUM hUΩ).2.2.1).2 f₁ f₁.integrable⟩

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
  obtain ⟨δ, hδ, h1, h2, h3, h4⟩ : ∃ δ > 0, a + δ < ε₀ ∧ ε₀ < b - δ ∧ c + δ < l₀ ∧ l₀ < d - δ := by
    set m := min (min (ε₀ - a) (b - ε₀)) (min (l₀ - c) (d - l₀))
    have hm : 0 < m := lt_min (lt_min (by linarith [hab.1]) (by linarith [hab.2]))
      (lt_min (by linarith [hcd.1]) (by linarith [hcd.2]))
    have := min_le_left (min (ε₀ - a) (b - ε₀)) (min (l₀ - c) (d - l₀))
    have := min_le_right (min (ε₀ - a) (b - ε₀)) (min (l₀ - c) (d - l₀))
    have := min_le_left (ε₀ - a) (b - ε₀); have := min_le_right (ε₀ - a) (b - ε₀)
    have := min_le_left (l₀ - c) (d - l₀); have := min_le_right (l₀ - c) (d - l₀)
    exact ⟨m / 2, half_pos hm, by linarith, by linarith, by linarith, by linarith⟩
  have hth : ∀ {p q : ℝ} (x : ℝ), x ∈ Metric.thickening δ (Set.Icc (p + δ) (q - δ)) →
      x ∈ Set.Icc p q := fun x hx => by
    obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.1 hx
    rw [Real.dist_eq, abs_sub_lt_iff] at hxz
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hbdd : ∀ k : SchwartzMap ℝ ℂ, (∀ x, (((ℱ[k] x).re : ℝ) : ℂ) = ℱ[k] x) →
      (∀ x, 0 ≤ (ℱ[k] x).re ∧ (ℱ[k] x).re ≤ 1) → ℱ[k] ∈ Spectral.BddMeasurable ℝ := by
    intro k hr h01
    obtain ⟨kk, hkk, -⟩ := Hilbert6.fourierAverage_inversion.1 k
    refine ⟨hkk ▸ kk.continuous.measurable, 1, fun x => ?_⟩
    rw [← hr x, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(h01 x).1], (h01 x).2⟩
  obtain ⟨g, hgr, hg01, hg1, hg0⟩ :=
    Hilbert6.exists_schwartz_fourierAverage_bump (isCompact_Icc (a := a + δ) (b := b - δ)) hδ
  obtain ⟨k, hkr, hk01, hk1, hk0⟩ :=
    Hilbert6.exists_schwartz_fourierAverage_bump (isCompact_Icc (a := c + δ) (b := d - δ)) hδ
  obtain ⟨Q₀, hQ₀, hne⟩ := exists_mem_spectralMeasure_apply_ne_zero hM hΩ C hC hU hUc hp
    (show ε₀ ∈ Set.Ioo (a + δ) (b - δ) from ⟨h1, h2⟩)
    (show l₀ ∈ Set.Ioo (c + δ) (d - δ) from ⟨h3, h4⟩)
  obtain ⟨hQ, hQΩ⟩ := flowSmoothing_flowSmoothing_mem_apply hM hΩ C hC hU hUc hUM hUΩ hQ₀
    g.integrable k.integrable
  obtain ⟨hs1, hs2⟩ := hasSpectralSupportIn_flowSmoothing_flowSmoothing hM hΩ C hC hU hUc hUM hUΩ
    Q₀ (fun x hx => hg0 x (mt (hth x) hx))
    (fun x hx => hk0 x (mt (hth x) hx))
  refine ⟨_, hQ, hs1, hs2, fun h0 => hne ?_⟩
  have e : μK _ (μL _ ((μK).integral ℱ[g] ((μL).integral ℱ[k] (Q₀ Ω)))) = μK _ (μL _ (Q₀ Ω)) :=
    congrArg (· (Q₀ Ω)) (spectralMeasure_mul_integral_eq_of_eqOn_one hM hΩ C hC hU hUc hUM hUΩ
      (hbdd g hgr hg01) (hbdd k hkr hk01) (fun x hx => hg1 x (Set.Ioo_subset_Icc_self hx))
      (fun x hx => hk1 x (Set.Ioo_subset_Icc_self hx)))
  rw [← e, ← hQΩ, h0, map_zero, map_zero]

/-- `E(R) + E(Rᶜ) = 1` for a projection-valued measure on `ℝ` and a measurable `R`. -/
private lemma pvm_apply_add_apply_compl (μ : Spectral.ProjectionValuedMeasure ℝ H) {R : Set ℝ}
    (hR : MeasurableSet R) : μ R + μ Rᶜ = 1 := by
  have h := pvm_apply_iUnion_fin μ ![R, Rᶜ] (fun i => by fin_cases i <;> simp [hR, hR.compl])
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp_all [disjoint_compl_right, disjoint_compl_left])
  rwa [show (⋃ i, ![R, Rᶜ] i) = Set.univ by ext x; simp [Fin.exists_fin_two, em],
    μ.apply_univ, Fin.sum_univ_two, eq_comm] at h

/-- **Fact (B): spectral supports add under products.** If `Q` has `A`-spectral support in `C`
and `Q'` in `C'`, then `QQ'` has `A`-spectral support in `C + C'`; applied
to `K` and to `log Δ`, `Sp Q ⊆ C₁ × C₂` and `Sp Q' ⊆ C₁' × C₂'` give
`Sp (QQ') ⊆ (C₁ + C₁') × (C₂ + C₂')`.

Blueprint: lmm:arveson-fact-b -/
theorem HasSpectralSupportIn.mul {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {C C' : Set ℝ}
    {Q Q' : H →L[ℂ] H}
    (hQ : HasSpectralSupportIn hA C Q) (hQ' : HasSpectralSupportIn hA C' Q') :
    HasSpectralSupportIn hA (C + C') (Q * Q') := by
  intro S T hS hT ⟨δ, hδ, h⟩
  set μ := spectralMeasure hA
  set R := Metric.thickening (δ / 2) (S + C')
  have hR : MeasurableSet R := Metric.isOpen_thickening.measurableSet
  have h1 : μ Rᶜ * Q' * μ S = 0 := hQ' S Rᶜ hS hR.compl ⟨δ / 2, half_pos hδ,
    fun r hr s hs c' hc' => not_lt.1 fun hlt => hr (Metric.mem_thickening_iff.2
      ⟨s + c', Set.add_mem_add hs hc', by rw [Real.dist_eq, ← sub_sub]; exact hlt⟩)⟩
  have h2 : μ T * Q * μ R = 0 := hQ R T hR hT ⟨δ / 2, half_pos hδ, fun t ht r hr c hc => by
    obtain ⟨_, ⟨s, hs, c', hc', rfl⟩, hz⟩ := Metric.mem_thickening_iff.1 hr
    rw [Real.dist_eq] at hz
    have e : t - r - c = (t - s - (c + c')) - (r - (s + c')) := by ring
    rw [e]
    linarith [h t ht s hs (c + c') (Set.add_mem_add hc hc'),
      abs_sub_abs_le_abs_sub (t - s - (c + c')) (r - (s + c'))]⟩
  calc μ T * (Q * Q') * μ S = μ T * Q * (μ R + μ Rᶜ) * Q' * μ S := by
        rw [pvm_apply_add_apply_compl μ hR, mul_one]; simp only [mul_assoc]
    _ = 0 := by
        rw [mul_add, add_mul, add_mul, h2, mul_assoc (μ T * Q) (μ Rᶜ), mul_assoc (μ T * Q), h1]
        simp

/-- **A localized operator maps `Ω` into its spectral subspace.** If `Q` has `A`-spectral support
in a compact `C` and `Ω = E_A({0})Ω`, then `QΩ = E_A(C) QΩ`.

Blueprint: lmm:support-vacuum-localization -/
theorem HasSpectralSupportIn.apply_eq_spectralMeasure {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {C : Set ℝ} (hC : IsCompact C) {Q : H →L[ℂ] H} (hQ : HasSpectralSupportIn hA C Q) {Ω : H}
    (hΩ : spectralMeasure hA {0} Ω = Ω) :
    Q Ω = spectralMeasure hA C (Q Ω) := by
  set μ := spectralMeasure hA
  have hCm : MeasurableSet C := hC.isClosed.measurableSet
  set T : ℕ → Set ℝ := fun n => (Metric.thickening (1 / ((n : ℝ) + 1)) C)ᶜ
  have hTm : ∀ n, MeasurableSet (T n) := fun n => Metric.isOpen_thickening.measurableSet.compl
  have hT0 : ∀ n, μ (T n) (Q Ω) = 0 := fun n => by
    have := hQ {0} (T n) (measurableSet_singleton 0) (hTm n) ⟨1 / ((n : ℝ) + 1), by positivity,
      fun t ht s hs c hc => by
        rw [Set.mem_singleton_iff.1 hs, sub_zero]
        exact not_lt.1 fun hlt => ht (Metric.mem_thickening_iff.2 ⟨c, hc, by
          rw [Real.dist_eq]; exact hlt⟩)⟩
    have e := congrArg (· Ω) this
    simp only [mul_apply_eq_comp, IsZeroApply.zero_apply] at e
    rwa [show spectralMeasure hA {0} Ω = Ω from hΩ] at e
  have hU : (⋃ n, T n) = Cᶜ := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun n x hx hxC => hx
      (Metric.self_subset_thickening (by positivity) C hxC)) fun x hx => ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hC.isClosed.isOpen_compl x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine Set.mem_iUnion.2 ⟨n, fun hxn => ?_⟩
    obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.1 hxn
    exact hball (Metric.mem_ball'.2 (hxz.trans hn)) hz
  have hD : ∀ k, μ (disjointed T k) (Q Ω) = 0 := fun k => by
    rw [← Set.inter_eq_left.2 (disjointed_le T k),
      μ.apply_inter (MeasurableSet.disjointed hTm k) (hTm k), mul_apply_eq_comp,
      hT0, map_zero]
  have hs := μ.hasSum_apply _ (MeasurableSet.disjointed hTm) (disjoint_disjointed T) (Q Ω)
  rw [iUnion_disjointed, hU, funext hD] at hs
  have e := congrArg (· (Q Ω)) (pvm_apply_add_apply_compl μ hCm)
  simp only [IsAddApply.add_apply, ← hasSum_zero.unique hs, add_zero,
    IsOneApplyEqSelf.one_apply_eq_self] at e
  exact e.symm

/-- **Fact (C): localized vectors meet `Σ`.** If `C₁, C₂` are compact, `Sp Q ⊆ C₁ × C₂` and
`QΩ ≠ 0`, then `(C₁ × C₂) ∩ Σ ≠ ∅`.

Blueprint: lmm:arveson-fact-c -/
theorem inter_jointSpectrum_nonempty_of_hasSpectralSupportIn {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1) {U : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hU : IsOneParameterUnitaryGroup U) (hUc : IsStronglyContinuous U)
    (hUΩ : ∀ t, U t Ω = Ω) {C₁ C₂ : Set ℝ}
    (hC₁ : IsCompact C₁) (hC₂ : IsCompact C₂) {Q : H →L[ℂ] H}
    (hQ₁ : HasSpectralSupportIn Ksa C₁ Q)
    (hQ₂ : HasSpectralSupportIn (isSelfAdjoint_modularOperator_log hM hΩ C hC) C₂ Q)
    (hQΩ : Q Ω ≠ 0) :
    (C₁ ×ˢ C₂ ∩ jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC)).Nonempty := by
  obtain ⟨h1, h2, -⟩ := spectralMeasure_zero_apply_vector hM hΩ C hC hΩ1 hU hUc hUΩ
  refine Set.ne_empty_iff_nonempty.1 fun he => hQΩ ?_
  have e := congrArg (· (Q Ω)) (spectralMeasure_mul_eq_zero_of_disjoint_jointSpectrum hM hΩ C hC
    hU hUc hC₁ hC₂ he)
  simp only [mul_apply_eq_comp, IsZeroApply.zero_apply,
    ← hQ₂.apply_eq_spectralMeasure hC₂ h2, ← hQ₁.apply_eq_spectralMeasure hC₁ h1] at e
  exact e

/-! ### Semi-additivity and the theorem of Pusz and Woronowicz -/

/-- **The Gaussian damping tends to the projection onto `ker K`.** For self-adjoint `K` and every
`φ`, `γ_b(K)φ → E_K({0})φ` as `b → 0⁺`, with `γ_b(λ) = e^{-λ²/4b}`.

Blueprint: lmm:gaussian-damping-limit -/
theorem _root_.Hilbert6.Spectral.Unbounded.tendsto_integral_gaussianDamping {K : H →ₗ.[ℂ] H}
    (hK : IsSelfAdjoint K) (φ : H) :
    Tendsto (fun b : ℝ =>
        (spectralMeasure hK).integral (fun x : ℝ => ((gaussianDamping b x : ℝ) : ℂ)) φ)
      (𝓝[>] 0) (𝓝 (spectralMeasure hK {0} φ)) := by
  set μ := spectralMeasure hK
  set ind : ℝ → ℂ := ({0} : Set ℝ).indicator 1
  have hindm : Measurable ind := measurable_const.indicator (measurableSet_singleton 0)
  have hind : ind ∈ Spectral.BddMeasurable ℝ :=
    ⟨hindm, 1, fun x => by by_cases hx : x = 0 <;> simp [ind, hx]⟩
  have hγm : ∀ b, Measurable fun x : ℝ => ((gaussianDamping b x : ℝ) : ℂ) := fun b => by
    unfold gaussianDamping; fun_prop
  have hle : ∀ b, 0 < b → ∀ x, ‖((gaussianDamping b x : ℝ) : ℂ) - ind x‖ ≤ 1 := fun b hb x => by
    obtain ⟨⟨h0, h1⟩, -⟩ := gaussianDamping_bounds_tendsto hb x
    by_cases hx : x = 0
    · simp [ind, hx, gaussianDamping]
    · simpa [ind, hx, abs_of_pos h0] using h1
  have hγ : ∀ b, 0 < b →
      (fun x : ℝ => ((gaussianDamping b x : ℝ) : ℂ)) ∈ Spectral.BddMeasurable ℝ :=
    fun b hb => ⟨hγm b, 1, fun x => by
      obtain ⟨⟨h0, h1⟩, -⟩ := gaussianDamping_bounds_tendsto hb x
      simpa [abs_of_pos h0] using h1⟩
  have key : ∀ b, 0 < b →
      ‖μ.integral (fun x : ℝ => ((gaussianDamping b x : ℝ) : ℂ)) φ - μ {0} φ‖ ^ 2 =
        ∫ x, ‖((gaussianDamping b x : ℝ) : ℂ) - ind x‖ ^ 2 ∂(μ.assoc φ) := fun b hb => by
    have e := μ.integral_add ((Spectral.BddMeasurable ℝ).sub_mem (hγ b hb) hind) hind
    rw [sub_add_cancel] at e
    rw [← μ.integral_indicator (measurableSet_singleton 0), e, IsAddApply.add_apply,
      add_sub_cancel_right,
      norm_sq_integral_apply μ ((Spectral.BddMeasurable ℝ).sub_mem (hγ b hb) hind)]
    rfl
  have hlim := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
    (μ := μ.assoc φ) (F := fun b x => ‖((gaussianDamping b x : ℝ) : ℂ) - ind x‖ ^ 2)
    (f := fun _ => 0) (fun _ => 1)
    (.of_forall fun b => (((hγm b).sub hindm).norm.pow_const 2).aestronglyMeasurable)
    (eventually_mem_nhdsWithin.mono fun b hb => ae_of_all _ fun x => by
      rw [norm_pow, norm_norm]
      exact pow_le_one₀ (norm_nonneg _) (hle b hb x))
    (integrable_const 1) (ae_of_all _ fun x => by
      by_cases hx : x = 0
      · simp [ind, hx, gaussianDamping]
      have h0 : Tendsto (fun b : ℝ => gaussianDamping b x) (𝓝[>] 0) (𝓝 0) := by
        have := tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg
          (show -x ^ 2 / 4 < 0 by have := pow_pos (abs_pos.2 hx) 2; rw [sq_abs] at this; linarith)
        refine (Real.tendsto_exp_atBot.comp this).congr fun b => ?_
        simp only [Function.comp_apply, gaussianDamping]
        congr 1; ring
      simpa [ind, hx] using ((Complex.continuous_ofReal.tendsto 0).comp h0).norm.pow 2)
  simp only [integral_zero] at hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq := hlim.congr' (eventually_mem_nhdsWithin.mono fun b hb => (key b hb).symm)
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

/-- For the generator `K` of `U`, `E_K({0})Ω = Ω` when `U(t)Ω = Ω`; if moreover `Ω` is a unit
vector and the unique invariant vector of `U`, then `E_K({0})φ = ⟪Ω, φ⟫ Ω` for every `φ`. This is
the `K`-part of `spectralMeasure_zero_apply_vector`, without modular data.

Blueprint: lmm:pw-vacuum-spectral -/
theorem spectralMeasure_generator_zero_apply {Ω : H} {U : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hU : IsOneParameterUnitaryGroup U) (hUc : IsStronglyContinuous U) (hUΩ : ∀ t, U t Ω = Ω) :
    μK {0} Ω = Ω ∧
      (‖Ω‖ = 1 → IsUniqueInvariantVector U Ω → ∀ φ : H, μK {0} φ = ⟪Ω, φ⟫_ℂ • Ω) :=
  spectralMeasure_generator_zero_apply_aux hU hUc hUΩ

/-- **The mean ergodic step.** If `Ω` is the unique invariant vector of `U` and
`⟪ψ, U(t)φ⟫ = 0` for all `t`, then `⟪ψ, Ω⟫ ⟪Ω, φ⟫ = 0` ((4.3) of Pusz–Woronowicz, p. 288, for
`G = ℝ`).

Blueprint: lmm:pw-ergodic-mean -/
theorem inner_mul_inner_eq_zero_of_forall_inner_eq_zero {Ω : H} (hΩ1 : ‖Ω‖ = 1)
    {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U) (hUc : IsStronglyContinuous U)
    (hUΩ : ∀ t, U t Ω = Ω) (hUniq : IsUniqueInvariantVector U Ω) {ψ φ : H}
    (h : ∀ t : ℝ, ⟪ψ, U t φ⟫_ℂ = 0) :
    ⟪ψ, Ω⟫_ℂ * ⟪Ω, φ⟫_ℂ = 0 := by
  have h0 : ∀ b : ℝ, 0 < b →
      ⟪ψ, (μK).integral (fun x : ℝ => ((gaussianDamping b x : ℝ) : ℂ)) φ⟫_ℂ = 0 := fun b hb => by
    rw [← integral_gaussianKernel_smul_expUnitary Ksa hb,
      ← integral_inner ((integrable_gaussianKernel_smul_expUnitary Ksa hb).1 φ)]
    simp [← (stone hU hUc).2.2.1, ← Complex.coe_smul, inner_smul_right, h]
  have hlim := ((tendsto_const_nhds (x := ψ)).inner (tendsto_integral_gaussianDamping Ksa φ)).congr'
    (eventually_mem_nhdsWithin.mono fun b hb => h0 b hb)
  rw [(spectralMeasure_generator_zero_apply hU hUc hUΩ).2 hΩ1 hUniq φ, inner_smul_right] at hlim
  rw [mul_comm]
  exact tendsto_nhds_unique hlim tendsto_const_nhds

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
  obtain ⟨S, hS⟩ := (isVonNeumannSet_centralizer hM).2.2.1
  have hsep := (isSeparatingVector_of_isCyclicSeparatingVector hΩ).1
  by_contra! hne
  have hz : ∀ t x, Q' (U t (Q'' x)) = 0 := fun t x => by
    have hm : Q' * (conj[U t] Q'') ∈ M := by
      have h2 : (conj[U t] Q'') ∈ M := (hUM t).le ⟨Q'', hQ'', rfl⟩
      rw [← hS] at hQ' h2 ⊢; exact S.mul_mem hQ' h2
    simpa using congrArg (· (U t x)) (hsep _ hm (hne t))
  have key := inner_mul_inner_eq_zero_of_forall_inner_eq_zero hΩ1 hU hUc hUΩ hUniq
    (ψ := star Q' (Q' Ω)) (φ := Q'' (star Q'' Ω)) fun t => by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, hz,
        inner_zero_right]
  have e1 : ⟪star Q' (Q' Ω), Ω⟫_ℂ = ⟪Q' Ω, Q' Ω⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have e2 : ⟪Ω, Q'' (star Q'' Ω)⟫_ℂ = ⟪star Q'' Ω, star Q'' Ω⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rw [e1, e2, mul_eq_zero, inner_self_eq_zero, inner_self_eq_zero] at key
  exact hQ''0 (star_eq_zero.1 (key.resolve_left hQ'Ω |> hsep _ (hM.1 _ hQ'')))

/-- **Choosing intervals with a given sum.** If an open interval `(a, b)` contains `x' + x''`,
there are compact intervals `C' = [c', d'] ∋ x'` and `C'' = [c'', d''] ∋ x''`, with `x'` and
`x''` interior, such that `C' + C'' ⊆ (a, b)`.

Blueprint: lmm:interval-sum-choice -/
theorem _root_.Hilbert6.exists_Icc_add_Icc_subset_Ioo {x' x'' a b : ℝ}
    (h : x' + x'' ∈ Set.Ioo a b) :
    ∃ c' d' c'' d'' : ℝ, x' ∈ Set.Ioo c' d' ∧ x'' ∈ Set.Ioo c'' d'' ∧
      Set.Icc c' d' + Set.Icc c'' d'' ⊆ Set.Ioo a b := by
  set η := min (x' + x'' - a) (b - (x' + x''))
  have hη : 0 < η := lt_min (by linarith [h.1]) (by linarith [h.2])
  have h1 := min_le_left (x' + x'' - a) (b - (x' + x''))
  have h2 := min_le_right (x' + x'' - a) (b - (x' + x''))
  refine ⟨x' - η / 4, x' + η / 4, x'' - η / 4, x'' + η / 4, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ?_⟩
  rintro _ ⟨u, ⟨hu1, hu2⟩, v, ⟨hv1, hv2⟩, rfl⟩
  exact ⟨by linarith, by linarith⟩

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
  intro a b c d hab hcd
  obtain ⟨a', b', a'', b'', h1', h1'', hI⟩ := Hilbert6.exists_Icc_add_Icc_subset_Ioo hab
  obtain ⟨c', d', c'', d'', h2', h2'', hJ⟩ := Hilbert6.exists_Icc_add_Icc_subset_Ioo hcd
  obtain ⟨Q', hQ'M, hQ'1, hQ'2, hQ'Ω⟩ :=
    exists_mem_hasSpectralSupportIn_apply_ne_zero hM hΩ C hC hU hUc hUM hUΩ hp' h1' h2'
  obtain ⟨Q'', hQ''M, hQ''1, hQ''2, hQ''Ω⟩ :=
    exists_mem_hasSpectralSupportIn_apply_ne_zero hM hΩ C hC hU hUc hUM hUΩ hp'' h1'' h2''
  obtain ⟨t, ht⟩ := exists_apply_conj_apply_ne_zero hM hΩ hΩ1 hU hUc hUM hUΩ hUniq hQ'M hQ''M
    hQ'Ω fun h => hQ''Ω (by simp [h])
  obtain ⟨hT1, hT2⟩ :=
    hasSpectralSupportIn_conj_implementedFlow hM hΩ C hC hU hUc hUM hUΩ hQ''1 hQ''2 t
  obtain ⟨q, ⟨hq1, hq2⟩, hq⟩ := inter_jointSpectrum_nonempty_of_hasSpectralSupportIn hM hΩ C hC
    hΩ1 hU hUc hUΩ (isCompact_Icc.add isCompact_Icc) (isCompact_Icc.add isCompact_Icc)
    (hQ'1.mul hT1) (hQ'2.mul hT2) ht
  exact hq a b c d (hI hq1) (hJ hq2)

/-- **Lattices meet the open first quadrant.** If `p, q ∈ ℝ²` are linearly independent, there
are `n, m ∈ ℤ` with both coordinates of `np + mq` positive.

Blueprint: lmm:lattice-open-quadrant -/
theorem _root_.Hilbert6.exists_int_smul_add_int_smul_pos {p q : ℝ × ℝ}
    (hpq : LinearIndependent ℝ ![p, q]) :
    ∃ n m : ℤ, 0 < ((n : ℝ) • p + (m : ℝ) • q).1 ∧ 0 < ((n : ℝ) • p + (m : ℝ) • q).2 := by
  rw [LinearIndependent.pair_iff] at hpq
  have hD : p.1 * q.2 - p.2 * q.1 ≠ 0 := fun hD => by
    have h1 := hpq q.2 (-p.2) (Prod.ext (by simp; linarith) (by simp; ring))
    have h2 := hpq q.1 (-p.1) (Prod.ext (by simp; ring) (by simp; linarith))
    exact one_ne_zero (hpq 1 0 (Prod.ext (by simp; linarith) (by simp; linarith))).1
  set x := (q.2 - q.1) / (p.1 * q.2 - p.2 * q.1)
  set y := (p.1 - p.2) / (p.1 * q.2 - p.2 * q.1)
  have hx1 : x * p.1 + y * q.1 = 1 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hD]; ring
  have hx2 : x * p.2 + y * q.2 = 1 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hD]; ring
  obtain ⟨N, hN⟩ := exists_nat_gt (|p.1| + |q.1| + |p.2| + |q.2|)
  refine ⟨⌊N * x⌋, ⌊N * y⌋, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  all_goals
    have a1 := Int.floor_le ((N : ℝ) * x); have a2 := Int.lt_floor_add_one ((N : ℝ) * x)
    have b1 := Int.floor_le ((N : ℝ) * y); have b2 := Int.lt_floor_add_one ((N : ℝ) * y)
    have := abs_nonneg p.1; have := abs_nonneg p.2; have := abs_nonneg q.1; have := abs_nonneg q.2
  · nlinarith [le_abs_self p.1, neg_abs_le p.1, le_abs_self q.1, neg_abs_le q.1]
  · nlinarith [le_abs_self p.2, neg_abs_le p.2, le_abs_self q.2, neg_abs_le q.2]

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
  set S := jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC)
  have hadd : ∀ p ∈ S, ∀ q ∈ S, p + q ∈ S := fun _ hp _ hq =>
    add_mem_jointSpectrum hM hΩ C hC hΩ1 hU hUc hUM hUΩ hUniq hp hq
  have hz : ∀ r ∈ S, ∀ n : ℤ, n ≠ 0 → (n : ℝ) • r ∈ S := fun r hr n hn => by
    have hk : ∀ k : ℕ, 1 ≤ k → (k : ℝ) • r ∈ S := fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => simpa using hr
      | succ k _ ih => simpa [add_smul] using hadd _ ih _ hr
    rcases Int.natAbs_eq n with h | h <;> rw [h] <;>
      have h1 : 1 ≤ n.natAbs := Int.natAbs_pos.2 hn
    · exact_mod_cast hk _ h1
    · simpa [neg_smul] using neg_mem_jointSpectrum hM hΩ C hC hU hUc hUM hUΩ (hk _ h1)
  by_cases hn : n = 0
  · simpa [hn] using hz q hq m (by tauto)
  by_cases hm : m = 0
  · simpa [hm] using hz p hp n hn
  exact hadd _ (hz p hp n hn) _ (hz q hq m hm)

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
    ¬LinearIndependent ℝ ![p, q] := fun hpq => by
  obtain ⟨n, m, h1, h2⟩ := Hilbert6.exists_int_smul_add_int_smul_pos hpq
  have hnm : ¬(n = 0 ∧ m = 0) := by rintro ⟨rfl, rfl⟩; simp at h1
  have := (jointSpectrum_subset_passive hM hΩ C hC hU hUc hUM hUΩ hP).1
    (int_smul_add_int_smul_mem_jointSpectrum hM hΩ C hC hΩ1 hU hUc hUM hUΩ hUniq hp hq hnm)
  exact (mul_pos h1 h2).not_ge this

/-- **Pairwise dependent passive sets lie on a line.** If `P ⊆ {ελ ≤ 0}` has pairwise linearly
dependent points, then `P ⊆ {0} × ℝ`, or `P ⊆ {(ε, -βε)}` for some `β ≥ 0`.

Blueprint: lmm:dependent-passive-line -/
theorem _root_.Hilbert6.subset_line_of_not_linearIndependent {P : Set (ℝ × ℝ)}
    (hP : P ⊆ {p : ℝ × ℝ | p.1 * p.2 ≤ 0})
    (hdep : ∀ p ∈ P, ∀ q ∈ P, ¬LinearIndependent ℝ ![p, q]) :
    P ⊆ {p : ℝ × ℝ | p.1 = 0} ∨ ∃ β : ℝ, 0 ≤ β ∧ P ⊆ {p : ℝ × ℝ | p.2 = -(β * p.1)} := by
  by_cases h : ∃ p ∈ P, p.1 ≠ 0
  · obtain ⟨p, hp, h1⟩ := h
    refine Or.inr ⟨-p.2 / p.1, ?_, fun q hq => ?_⟩
    · have : p.1 * p.2 ≤ 0 := hP hp
      rw [neg_div, neg_nonneg, div_nonpos_iff]
      rcases lt_or_gt_of_ne h1 with h | h
      · exact Or.inl ⟨by nlinarith, h.le⟩
      · exact Or.inr ⟨by nlinarith, h.le⟩
    have := hdep p hp q hq
    rw [LinearIndependent.pair_iff] at this
    push Not at this
    obtain ⟨s, t, hst, hne⟩ := this
    have e1 : s * p.1 + t * q.1 = 0 := by simpa using congrArg Prod.fst hst
    have e2 : s * p.2 + t * q.2 = 0 := by simpa using congrArg Prod.snd hst
    have hD : p.1 * q.2 - p.2 * q.1 = 0 := by
      by_cases hs : s = 0
      · have ht := hne hs
        subst hs
        exact mul_left_cancel₀ ht (by linear_combination p.1 * e2 - p.2 * e1 :
          t * (p.1 * q.2 - p.2 * q.1) = t * 0)
      · exact mul_left_cancel₀ hs (by linear_combination q.2 * e1 - q.1 * e2 :
          s * (p.1 * q.2 - p.2 * q.1) = s * 0)
    change q.2 = -(-p.2 / p.1 * q.1)
    field_simp
    linear_combination hD
  · push Not at h
    exact Or.inl h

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
        {p : ℝ × ℝ | p.2 = -(β * p.1)} :=
  Hilbert6.subset_line_of_not_linearIndependent
    (jointSpectrum_subset_passive hM hΩ C hC hU hUc hUM hUΩ hP).1 fun _ hp _ hq =>
      not_linearIndependent_of_mem_jointSpectrum hM hΩ C hC hΩ1 hU hUc hUM hUΩ hP hUniq hp hq

/-- **A vertical joint spectrum gives a trivial flow.** If `Σ ⊆ {0} × ℝ`, then `U(t) = 1` for
every `t`.

Blueprint: lmm:pw-joint-spectrum-vertical -/
theorem eq_refl_of_jointSpectrum_subset_vertical {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hUc : IsStronglyContinuous U)
    (hJS : jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC) ⊆
      {p : ℝ × ℝ | p.1 = 0}) (t : ℝ) :
    U t = LinearIsometryEquiv.refl ℂ H := by
  have hz : ∀ {A B C₁ C₂ : Set ℝ}, MeasurableSet A → MeasurableSet B → IsCompact C₁ →
      IsCompact C₂ → (0 : ℝ) ∉ C₁ → A ⊆ C₁ → B ⊆ C₂ → μK A * μL B = 0 := by
    intro A B C₁ C₂ hA hB h1 h2 h0 hAC hBC
    have e0 := spectralMeasure_mul_eq_zero_of_disjoint_jointSpectrum hM hΩ C hC hU hUc
      h1 h2 (Set.eq_empty_of_forall_notMem fun p ⟨⟨hp1, _⟩, hp⟩ =>
        h0 (by rw [← (hJS hp : p.1 = 0)]; exact hp1))
    rw [← Set.inter_eq_left.2 hAC, ← Set.inter_eq_right.2 hBC,
      (μK).apply_inter hA h1.isClosed.measurableSet, (μL).apply_inter h2.isClosed.measurableSet hB,
      mul_assoc, ← mul_assoc (μK C₁), e0, zero_mul, mul_zero]
  set G : ℕ → Set ℝ := fun k => abs ⁻¹' Set.Icc (1 / (k + 1)) (k + 1)
  set B : ℕ → Set ℝ := fun n => Set.Icc (-(n : ℝ)) n
  have hGc : ∀ k, IsCompact (G k) := fun k =>
    Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.preimage continuous_abs)
      ((Metric.isBounded_Icc (-((k : ℝ) + 1)) (k + 1)).subset fun x hx => abs_le.1 hx.2)
  have hB : ∀ ψ, HasSum (fun n => μL (disjointed B n) ψ) ψ := fun ψ =>
    hasSum_apply_of_partition _ _ (MeasurableSet.disjointed fun _ => measurableSet_Icc)
      (disjoint_disjointed B) (by
        rw [iUnion_disjointed]
        exact Set.iUnion_eq_univ_iff.2 fun x => ⟨⌈|x|⌉₊, abs_le.1 (Nat.le_ceil _)⟩) ψ
  have hF : ∀ k ψ, μK (disjointed G k) ψ = 0 := fun k ψ => by
    have h := (hB ψ).mapL (μK (disjointed G k))
    have h0 : ∀ n, μK (disjointed G k) (μL (disjointed B n) ψ) = 0 := fun n => by
      change (_ * _ : H →L[ℂ] H) _ = 0
      rw [hz ((MeasurableSet.disjointed fun _ =>
        (hGc _).isClosed.measurableSet) k) (MeasurableSet.disjointed (fun _ => measurableSet_Icc) n)
        (hGc k) isCompact_Icc
        (fun h => (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity).not_ge
          (by simpa [G] using h.1)) (disjointed_subset G k)
        (disjointed_subset B n)]
      rfl
    simp only [h0] at h
    exact h.unique hasSum_zero
  have hGU : (⋃ k, G k) = {0}ᶜ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_Icc, Set.mem_compl_iff,
      Set.mem_singleton_iff, G]
    refine ⟨fun ⟨k, h1, _⟩ hx => (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity).not_ge
      (by simpa [hx] using h1), fun hx => ?_⟩
    have hx0 := abs_pos.2 hx
    refine ⟨⌈|x|⌉₊ + ⌈|x|⁻¹⌉₊, ?_, ?_⟩
    · rw [one_div_le (by positivity) hx0, one_div]
      push_cast
      linarith [Nat.le_ceil (|x|⁻¹), (Nat.cast_nonneg ⌈|x|⌉₊ : (0:ℝ) ≤ _)]
    · push_cast
      linarith [Nat.le_ceil |x|, (Nat.cast_nonneg ⌈|x|⁻¹⌉₊ : (0:ℝ) ≤ _)]
  have hc : μK {0}ᶜ = 0 := by
    ext ψ
    have h := (μK).hasSum_apply _ (MeasurableSet.disjointed fun _ =>
      (hGc _).isClosed.measurableSet) (disjoint_disjointed G) ψ
    rw [iUnion_disjointed, hGU] at h
    simp only [hF] at h
    exact h.unique hasSum_zero
  have h1 : μK {0} = 1 := by
    simpa [hc] using pvm_apply_add_apply_compl (μK) (measurableSet_singleton (0 : ℝ))
  have hind : ({0} : Set ℝ).indicator (1 : ℝ → ℂ) ∈ Spectral.BddMeasurable ℝ :=
    ⟨measurable_const.indicator (measurableSet_singleton 0), 1, fun x => by
      by_cases hx : x = 0 <;> simp [hx]⟩
  have he : (μK).integral (expFun t) = 1 := by
    rw [← mul_one ((μK).integral _), ← h1, ← (μK).integral_indicator (measurableSet_singleton 0),
      ← (μK).integral_mul (expFun_mem_bddMeasurable t) hind]
    congr 1; funext x
    by_cases hx : x = 0 <;> simp [hx, expFun]
  ext ψ
  rw [(stone hU hUc).2.2.1 t, expUnitary_apply, he]
  rfl

/-- **Approximate eigenvectors.** For self-adjoint `A`, `c ∈ ℝ`, `δ > 0` and `ψ = E_A(I)ψ` with
`I ⊆ [c - δ, c + δ]` Borel, `‖e^{itA}ψ - e^{itc}ψ‖ ≤ |t| δ ‖ψ‖` for every `t`.

Blueprint: lmm:approximate-eigenvector -/
theorem _root_.Hilbert6.Spectral.Unbounded.norm_expUnitary_sub_le {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {c δ : ℝ} (hδ : 0 < δ) {I : Set ℝ} (hI : MeasurableSet I)
    (hIc : I ⊆ Set.Icc (c - δ) (c + δ)) {ψ : H} (hψ : spectralMeasure hA I ψ = ψ) (t : ℝ) :
    ‖expUnitary hA t ψ - Complex.exp (Complex.I * (t : ℂ) * (c : ℂ)) • ψ‖ ≤
      |t| * δ * ‖ψ‖ := by
  set μ := spectralMeasure hA
  set e := Complex.exp (Complex.I * (t : ℂ) * (c : ℂ))
  have hind : I.indicator (1 : ℝ → ℂ) ∈ Spectral.BddMeasurable ℝ :=
    ⟨measurable_const.indicator hI, 1, fun x => by by_cases hx : x ∈ I <;> simp [hx]⟩
  have hexp := expFun_mem_bddMeasurable t
  have hpm : expFun t * I.indicator 1 ∈ Spectral.BddMeasurable ℝ :=
    ⟨hexp.1.mul hind.1, 1, fun x => by
      rw [Pi.mul_apply, norm_mul, expFun, Complex.norm_exp_I_mul_ofReal, one_mul]
      by_cases hx : x ∈ I <;> simp [hx]⟩
  have hb : ∀ x, ‖(expFun t * I.indicator 1 + (-e) • I.indicator 1 : ℝ → ℂ) x‖ ≤ |t| * δ :=
    fun x => by
    by_cases hx : x ∈ I
    · obtain ⟨hx1, hx2⟩ := hIc hx
      have hxc : |x - c| ≤ δ := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
      have hf : expFun t x - e =
          Complex.exp (Complex.I * ((t * c : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((t * (x - c) : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, ← Complex.exp_add, mul_one, expFun,
          show e = Complex.exp (Complex.I * ((t * c : ℝ) : ℂ)) by simp only [e]; push_cast; ring_nf]
        congr 2; push_cast; ring
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Set.indicator_of_mem hx,
        Pi.one_apply, mul_one, smul_eq_mul, ← sub_eq_add_neg]
      rw [hf, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left hxc (abs_nonneg t)
    · simpa [hx] using (by positivity : (0 : ℝ) ≤ |t| * δ)
  have hgm : (expFun t * I.indicator 1 + (-e) • I.indicator 1 : ℝ → ℂ) ∈
      Spectral.BddMeasurable ℝ := ⟨(hpm.1.add (hind.1.const_smul _)), _, hb⟩
  have heq : μ.integral (expFun t * I.indicator 1 + (-e) • I.indicator 1) ψ =
      expUnitary hA t ψ - e • ψ := by
    rw [μ.integral_add hpm ((Spectral.BddMeasurable ℝ).smul_mem _ hind), μ.integral_smul _ hind,
      μ.integral_mul hexp hind, μ.integral_indicator hI]
    simp [hψ, expUnitary_apply, sub_eq_add_neg, μ]
  rw [← heq]
  exact (μ.integral _).le_opNorm ψ |>.trans
    (mul_le_mul_of_nonneg_right ((μ.norm_integral_le hgm).trans (ciSup_le hb)) (norm_nonneg _))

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
  have hcomm := (spectralMeasure_generator_comm_log hM hΩ C hC hU hUc hUM hUΩ).1
  have hK : μK (Set.Ico a (a + δ)) ψ = ψ := by
    rw [← hψ]
    change (μK _ * μK _) _ = _
    rw [((μK).isStarProjection_apply _).isIdempotentElem.eq]
  have hL : μL (Set.Ico c (c + δ)) ψ = ψ := by
    rw [← hψ]
    change (μL (Set.Ico c (c + δ)) * μK (Set.Ico a (a + δ)) * μL (Set.Ico c (c + δ))) ψ =
      (μK (Set.Ico a (a + δ)) * μL (Set.Ico c (c + δ))) ψ
    rw [← hcomm, mul_assoc, ((μL).isStarProjection_apply _).isIdempotentElem.eq]
  by_cases hne : ∃ p ∈ jointSpectrum Ksa (isSelfAdjoint_modularOperator_log hM hΩ C hC),
      p.1 ∈ Set.Icc a (a + δ) ∧ p.2 ∈ Set.Icc c (c + δ)
  · obtain ⟨p, hp, h1, h2⟩ := hne
    have hp2 : p.2 = -(β * p.1) := hJS hp
    have eK := norm_expUnitary_sub_le Ksa hδ measurableSet_Ico (c := p.1)
      (fun x hx => ⟨by linarith [hx.1, h1.2], by linarith [hx.2, h1.1]⟩) hK (-(β * τ))
    have eL := norm_expUnitary_sub_le (isSelfAdjoint_modularOperator_log hM hΩ C hC) hδ
      measurableSet_Ico (c := p.2)
      (fun x hx => ⟨by linarith [hx.1, h2.2], by linarith [hx.2, h2.1]⟩) hL τ
    rw [← (stone hU hUc).2.2.1, show Complex.exp (Complex.I * ((-(β * τ) : ℝ) : ℂ) * (p.1 : ℂ)) =
      Complex.exp (Complex.I * (τ : ℂ) * (p.2 : ℂ)) by rw [hp2]; push_cast; ring_nf] at eK
    calc ‖Δit[τ] ψ - U (-(β * τ)) ψ‖
        = ‖(Δit[τ] ψ - Complex.exp (Complex.I * (τ : ℂ) * (p.2 : ℂ)) • ψ) -
            (U (-(β * τ)) ψ - Complex.exp (Complex.I * (τ : ℂ) * (p.2 : ℂ)) • ψ)‖ := by
          congr 1; abel
      _ ≤ |τ| * δ * ‖ψ‖ + |-(β * τ)| * δ * ‖ψ‖ := (norm_sub_le _ _).trans (add_le_add eL eK)
      _ = (1 + β) * |τ| * δ * ‖ψ‖ := by rw [abs_neg, abs_mul, abs_of_nonneg hβ]; ring
  · have e0 := spectralMeasure_mul_eq_zero_of_disjoint_jointSpectrum hM hΩ C hC hU hUc
      isCompact_Icc isCompact_Icc (Set.eq_empty_of_forall_notMem fun p ⟨⟨h1, h2⟩, hp⟩ =>
        hne ⟨p, hp, h1, h2⟩)
    have hψ0 : ψ = 0 := by
      rw [← hψ,
        ← Set.inter_eq_left.2 (Set.Ico_subset_Icc_self : Set.Ico a (a + δ) ⊆ Set.Icc a (a + δ)),
        ← Set.inter_eq_right.2 (Set.Ico_subset_Icc_self : Set.Ico c (c + δ) ⊆ Set.Icc c (c + δ)),
        (μK).apply_inter measurableSet_Ico measurableSet_Icc,
        (μL).apply_inter measurableSet_Icc measurableSet_Ico]
      change (μK (Set.Ico a (a + δ)) * μK (Set.Icc a (a + δ)) *
        (μL (Set.Icc c (c + δ)) * μL (Set.Ico c (c + δ)))) ψ = 0
      rw [mul_assoc, ← mul_assoc (μK (Set.Icc a (a + δ))), e0, zero_mul, mul_zero]
      rfl
    simp [hψ0]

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
  have hcomm := (spectralMeasure_generator_comm_log hM hΩ C hC hU hUc hUM hUΩ).1
  have hKL : ∀ I J' v, μK I (μL J' v) = μL J' (μK I v) := fun I J' v =>
    congrArg (· v) (hcomm I J')
  set δ : ℝ := (n : ℝ)⁻¹
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hδ : 0 < δ := inv_pos.2 hn0
  have hnδ : (n : ℝ) * δ = 1 := mul_inv_cancel₀ hn0.ne'
  set m := 2 * N * n
  set P : Fin m → Set ℝ := fun i => Set.Ico (-(N : ℝ) + i * δ) (-(N : ℝ) + i * δ + δ)
  have hlt : ∀ i j : ℕ, i < j → (i : ℝ) * δ + δ ≤ j * δ := fun i j h => by
    have : ((i : ℝ) + 1) ≤ j := by exact_mod_cast h
    nlinarith
  have hPd : Pairwise fun i j => Disjoint (P i) (P j) := fun i j hij => by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · have := hlt _ _ h
      exact Set.disjoint_left.2 fun x hx hy => by simp only [P, Set.mem_Ico] at hx hy; linarith
    · have := hlt _ _ h
      exact Set.disjoint_left.2 fun x hx hy => by simp only [P, Set.mem_Ico] at hx hy; linarith
  have hPU : (⋃ i, P i) = Set.Ico (-(N : ℝ)) N := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ico, P]
    constructor
    · rintro ⟨i, h1, h2⟩
      have hi : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
      have : (m : ℝ) * δ = 2 * N := by simp only [m, δ]; push_cast; field_simp
      constructor <;> nlinarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ _)]
    · rintro ⟨h1, h2⟩
      have h0 : 0 ≤ (x + N) * n := by nlinarith
      have hm : ⌊(x + N) * n⌋₊ < m := by
        rw [Nat.floor_lt h0]; simp only [m]; push_cast; nlinarith
      refine ⟨⟨_, hm⟩, ?_, ?_⟩
      · have := Nat.floor_le h0
        have e : ((⌊(x + N) * n⌋₊ : ℕ) : ℝ) * δ ≤ x + N := by
          have := mul_le_mul_of_nonneg_right this hδ.le
          rwa [mul_assoc, hnδ, mul_one] at this
        simp only; linarith
      · have := Nat.lt_floor_add_one ((x + N) * n)
        have e : x + N < ((⌊(x + N) * n⌋₊ : ℕ) : ℝ) * δ + δ := by
          have := mul_lt_mul_of_pos_right this hδ
          rwa [mul_assoc, hnδ, mul_one, add_one_mul] at this
        simp only; linarith
  have hidem : ∀ (μ : Spectral.ProjectionValuedMeasure ℝ H) S v, μ S (μ S v) = μ S v :=
    fun μ S v => congrArg (· v) (μ.isStarProjection_apply S).isIdempotentElem.eq
  have hsq : ∀ (μ : Spectral.ProjectionValuedMeasure ℝ H) S v,
      ‖μ S v‖ ^ 2 = (⟪v, μ S v⟫_ℂ).re := fun μ S v => by
    have hP := μ.isStarProjection_apply S
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, hP.isSelfAdjoint.star_eq,
      hidem]
    rfl
  have hpart : ∀ (μ : Spectral.ProjectionValuedMeasure ℝ H) v,
      ‖μ (Set.Ico (-(N : ℝ)) N) v‖ ^ 2 = ∑ i, ‖μ (P i) v‖ ^ 2 := fun μ v => by
    rw [hsq, ← hPU, pvm_apply_iUnion_fin μ P (fun _ => measurableSet_Ico) hPd]
    simp [hsq, inner_sum]
  have hF : ∀ v, ‖μK (Set.Ico (-(N : ℝ)) N) (μL (Set.Ico (-(N : ℝ)) N) v)‖ ^ 2 =
      ∑ i, ∑ k, ‖μL (P k) (μK (P i) v)‖ ^ 2 := fun v => by
    rw [hpart]
    exact Finset.sum_congr rfl fun i _ => by rw [hKL, hpart]
  have hφ := Spectral.norm_apply_le_of_isStarProjection ((μK).isStarProjection_apply
    (Set.Ico (-(N : ℝ)) N)) (μL (Set.Ico (-(N : ℝ)) N) φ) |>.trans
    (Spectral.norm_apply_le_of_isStarProjection ((μL).isStarProjection_apply _) φ)
  have hcδ : 0 ≤ c * δ := mul_nonneg hc hδ.le
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, hXK, hXL, hF]
  calc ∑ i, ∑ k, ‖μL (P k) (μK (P i) (X φ))‖ ^ 2
      ≤ ∑ i, ∑ k, (c * δ) ^ 2 * ‖μL (P k) (μK (P i) φ)‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        rw [← hXK, ← hXL, ← mul_pow]
        refine pow_le_pow_left₀ (norm_nonneg _)
          (hcell (-(N : ℝ) + (i : ℕ) * δ) (-(N : ℝ) + (k : ℕ) * δ) _ ?_) 2
        rw [hidem, ← hKL, hidem]
    _ = (c * δ) ^ 2 * ‖μK (Set.Ico (-(N : ℝ)) N) (μL (Set.Ico (-(N : ℝ)) N) φ)‖ ^ 2 := by
        rw [hF, Finset.mul_sum]; simp only [Finset.mul_sum]
    _ ≤ (c * δ * ‖φ‖) ^ 2 := by
        rw [mul_pow (c * δ)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hφ 2) (by positivity)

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
  set X : H →L[ℂ] H := (Δit[τ]).toLinearIsometry.toContinuousLinearMap -
    (U (-(β * τ))).toLinearIsometry.toContinuousLinearMap
  have hfc := implementedFlow_groups_commute_fc hM hΩ C hC hU hUc hUM hUΩ
  have hKL : ∀ I J' v, μK I (μL J' v) = μL J' (μK I v) := fun I J' v =>
    congrArg (· v) ((spectralMeasure_generator_comm_log hM hΩ C hC hU hUc hUM hUΩ).1 I J')
  have hown : ∀ {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (t : ℝ) (S : Set ℝ) (ψ : H),
      expUnitary hA t (spectralMeasure hA S ψ) = spectralMeasure hA S (expUnitary hA t ψ) := by
    intro A hA t S ψ
    by_cases hS : MeasurableSet S
    · have hind : S.indicator (1 : ℝ → ℂ) ∈ Spectral.BddMeasurable ℝ :=
        ⟨measurable_const.indicator hS, 1, fun x => by by_cases hx : x ∈ S <;> simp [hx]⟩
      rw [expUnitary_apply, expUnitary_apply, ← (spectralMeasure hA).integral_indicator hS]
      change ((spectralMeasure hA).integral _ * (spectralMeasure hA).integral _) ψ =
        ((spectralMeasure hA).integral _ * (spectralMeasure hA).integral _) ψ
      rw [← (spectralMeasure hA).integral_mul (expFun_mem_bddMeasurable t) hind,
        ← (spectralMeasure hA).integral_mul hind (expFun_mem_bddMeasurable t), mul_comm]
    · simp [(spectralMeasure hA).apply_of_not_measurableSet hS]
  have hUe := (stone hU hUc).2.2.1
  have hXa : ∀ ψ, X ψ = Δit[τ] ψ - U (-(β * τ)) ψ := fun ψ => rfl
  have hXK : ∀ I ψ, X (μK I ψ) = μK I (X ψ) := fun I ψ => by
    rw [hXa, hXa, map_sub, hfc.2.2.2, hUe, hown]
  have hXL : ∀ J' ψ, X (μL J' ψ) = μL J' (X ψ) := fun J' ψ => by
    rw [hXa, hXa, map_sub, hfc.2.2.1, modularUnitaryGroup, hown]
  have hkey : ∀ N : ℕ, 1 ≤ N → ∀ φ,
      X (μK (Set.Ico (-(N : ℝ)) N) (μL (Set.Ico (-(N : ℝ)) N) φ)) = 0 := fun N hN φ => by
    have ht : Tendsto (fun n : ℕ => (1 + β) * |τ| * (n : ℝ)⁻¹ * ‖φ‖) atTop (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        ((1 + β) * |τ|)).mul_const ‖φ‖
    refine norm_le_zero_iff.1 (ge_of_tendsto ht (eventually_atTop.2 ⟨1, fun n hn =>
      norm_apply_spectralMeasure_Ico_le hM hΩ C hC hU hUc hUM hUΩ hXK hXL (by positivity) hn
        (fun a b ψ hψ => ?_) hN φ⟩))
    rw [hXa]
    exact norm_modularUnitaryGroup_sub_le_of_mem_cell hM hΩ C hC hU hUc hUM hUΩ hβ hJS τ
      (inv_pos.2 (by exact_mod_cast hn)) hψ
  set B : ℕ → Set ℝ := fun k => Set.Ico (-(k : ℝ)) k
  have hBm : ∀ k, MeasurableSet (disjointed B k) :=
    MeasurableSet.disjointed fun _ => measurableSet_Ico
  have hcov : (⋃ k, disjointed B k) = Set.univ := by
    rw [iUnion_disjointed]
    exact Set.iUnion_eq_univ_iff.2 fun x => ⟨⌈|x|⌉₊ + 1, by
      have := Nat.le_ceil |x|
      constructor <;> push_cast <;> linarith [neg_abs_le x, le_abs_self x]⟩
  have hsub : ∀ (μ : Spectral.ProjectionValuedMeasure ℝ H) (i N : ℕ), i ≤ N → ∀ v,
      μ (disjointed B i) v = μ (Set.Ico (-(N : ℝ)) N) (μ (disjointed B i) v) := by
    intro μ i N h v
    have hs : disjointed B i ⊆ Set.Ico (-(N : ℝ)) N := (disjointed_subset B i).trans
      (Set.Ico_subset_Ico (neg_le_neg (by exact_mod_cast h)) (by exact_mod_cast h))
    change _ = (μ _ * μ _) v
    rw [← μ.apply_inter measurableSet_Ico (hBm i), Set.inter_eq_right.2 hs]
  ext φ
  rw [← sub_eq_zero]
  change X φ = 0
  have h0 : ∀ k, μL (disjointed B k) (X φ) = 0 := fun k => by
    refine ((hasSum_apply_of_partition (μK) _ hBm (disjoint_disjointed B) hcov
      (μL (disjointed B k) (X φ))).unique ?_)
    convert hasSum_zero with i
    rw [← hXL, ← hXK, hsub (μK) i (i + k + 1) (by omega), hsub (μL) k (i + k + 1) (by omega),
      hKL (disjointed B i), hkey _ (by omega)]
  exact ((hasSum_apply_of_partition (μL) _ hBm (disjoint_disjointed B) hcov (X φ)).unique
    (by simpa only [h0] using hasSum_zero))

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
  exact (jointSpectrum_subset_line hM hΩ C hC hΩ1 hU hUc hUM hUΩ hP hUniq).imp
    (fun h => eq_refl_of_jointSpectrum_subset_vertical hM hΩ C hC hU hUc h)
    fun ⟨β, hβ, h⟩ =>
      ⟨β, hβ, modularUnitaryGroup_eq_of_jointSpectrum_subset_line hM hΩ C hC hU hUc hUM hUΩ hβ h⟩

/-- **Speeding up a KMS flow.** For a family `γ` of `*`-automorphisms of a
C*-algebra, a state `ω`, a real `β` and `c > 0`: if `ω` is KMS at `β` for `γ`, then it is KMS at
`β / c` for `t ↦ γ_{ct}`.

Blueprint: lmm:kms-rescale-one-way -/
theorem _root_.Hilbert6.AQFT.IsKMSState.comp_mul {A : Type*} [CStarAlgebra A]
    {γ : ℝ → (A ≃⋆ₐ[ℂ] A)} {ω : Hilbert6.GNS.State A}
    {β c : ℝ} (hc : 0 < c) (h : Hilbert6.AQFT.IsKMSState γ β ω) :
    Hilbert6.AQFT.IsKMSState (fun t => γ (c * t)) (β / c) ω := by
  intro a b
  obtain ⟨F, hFc, hFd, ⟨B, hB⟩, hlo, hhi⟩ := h a b
  have him : ∀ z : ℂ, ((c : ℂ) * z).im = c * z.im := fun z => by simp
  have hS : Set.MapsTo (fun z : ℂ => (c : ℂ) * z) (Hilbert6.AQFT.kmsStrip (β / c))
      (Hilbert6.AQFT.kmsStrip β) := fun z ⟨h1, h2⟩ =>
    ⟨by rw [him]; positivity, by rw [him]; exact (le_div_iff₀' hc).1 h2⟩
  have hI : Set.MapsTo (fun z : ℂ => (c : ℂ) * z) (Hilbert6.AQFT.kmsStripInterior (β / c))
      (Hilbert6.AQFT.kmsStripInterior β) := fun z ⟨h1, h2⟩ =>
    ⟨by rw [him]; positivity, by rw [him]; exact (lt_div_iff₀' hc).1 h2⟩
  refine ⟨fun z => F (c * z), hFc.comp (by fun_prop) hS, hFd.comp (by fun_prop) hI,
    ⟨B, fun z hz => hB _ (hS hz)⟩, fun t => ?_, fun t => ?_⟩
  · simp only [← Complex.ofReal_mul, hlo]
  · have e : (c : ℂ) * (t + ((β / c : ℝ) : ℂ) * Complex.I) = ((c * t : ℝ) : ℂ) + β * Complex.I := by
      push_cast; field_simp
    simp only [e, hhi]

/-- **Rescaling the KMS condition.** For a family `γ` of `*`-automorphisms of a
C*-algebra, a state `ω` and `β > 0`, `ω` is KMS at `β` for `γ` if and only if it is KMS at `1`
for `t ↦ γ_{βt}`.

Blueprint: lmm:kms-time-rescaling -/
theorem _root_.Hilbert6.AQFT.isKMSState_iff_comp_mul {A : Type*} [CStarAlgebra A]
    {γ : ℝ → (A ≃⋆ₐ[ℂ] A)} (ω : Hilbert6.GNS.State A)
    {β : ℝ} (hβ : 0 < β) :
    Hilbert6.AQFT.IsKMSState γ β ω ↔ Hilbert6.AQFT.IsKMSState (fun t => γ (β * t)) 1 ω := by
  refine ⟨fun h => by simpa [hβ.ne'] using h.comp_mul hβ, fun h => ?_⟩
  have h' := h.comp_mul (c := β⁻¹) (inv_pos.2 hβ)
  simpa [hβ.ne'] using h'

/-- **`Δ^{iτ} = U(-βτ)` gives KMS at `β`.** If `β > 0` and `Δ^{iτ} = U(-βτ)` for all `τ`, then
the vector state `ω_Ω` on the modular algebra is KMS at `β` for the flow `α`.

Blueprint: lmm:pw-kms-of-line -/
theorem isKMSState_implementedFlow_of_modularUnitaryGroup_eq {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1) {U : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hU : IsOneParameterUnitaryGroup U)
    (hUM : ∀ t, (fun a => conj[U t] a) '' M = M) {β : ℝ} (hβ : 0 < β)
    (hline : ∀ τ : ℝ, Δit[τ] = U (-(β * τ))) :
    Hilbert6.AQFT.IsKMSState (implementedFlow hM hUM) β
      (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1) := by
  rw [Hilbert6.AQFT.isKMSState_iff_comp_mul _ hβ]
  convert isKMSState_modularAutomorphism hM hΩ C hC hΩ1 using 1
  funext t
  ext x v
  simp [hline, symm_apply_eq_neg hU]

/-- **A trivial modular group gives a trace.** If `Δ^{iτ} = 1` for all `τ`, then
`ω_Ω(xy) = ω_Ω(yx)` for all `x, y` in the modular algebra.

Blueprint: lmm:trivial-modular-trace -/
theorem vectorState_mul_comm_of_modularUnitaryGroup_eq_refl {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1)
    (htriv : ∀ τ : ℝ, Δit[τ] = LinearIsometryEquiv.refl ℂ H) (x y : modularAlgebra M) :
    Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1 (x * y) =
      Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1 (y * x) := by
  obtain ⟨F, hFc, hFd, -, hlo, hhi⟩ := isKMSState_modularAutomorphism hM hΩ C hC hΩ1 x y
  have hσ : ∀ t : ℝ, modularAutomorphism hM hΩ C hC (-t) y = y := fun t =>
    Subtype.ext (by ext v; simp [htriv])
  have h0 := Hilbert6.eqOn_zero_strip_of_eq_zero_real one_pos
    (h := fun z => F z - Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1 (x * y))
    (hFc.sub continuousOn_const) (hFd.sub_const _) (fun t => by simp [hlo, hσ])
    (x := Complex.I) ⟨by simp, by simp⟩
  have h1 := hhi 0
  simp only [hσ, Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul] at h1
  have h0' : F Complex.I - Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1 (x * y) = 0 := h0
  rw [← h1]
  exact (sub_eq_zero.1 h0').symm

/-- **`Δ^{1/2} = 1` gives a trivial modular group.** If `Δ^{1/2}` is the identity, then
`Δ^{it} = 1` for every `t`.

Blueprint: lmm:modular-sqrt-one-trivial -/
theorem modularUnitaryGroup_eq_refl_of_modularOperatorSqrt_eq_id {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (h : Δs = (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤) (t : ℝ) :
    Δit[t] = LinearIsometryEquiv.refl ℂ H := by
  have hS : IsSelfAdjoint Δs := (absoluteValue_closed _ _).2.1
  have hf : (expFun (-t) ∘ fun y : ℝ => -2 * Real.log y) ∈ Spectral.BddMeasurable ℝ :=
    ⟨(expFun_mem_bddMeasurable (-t)).1.comp (by fun_prop),
      (expFun_mem_bddMeasurable (-t)).2.imp fun _ hc x => hc _⟩
  have key : ∀ (P : H →ₗ.[ℂ] H) (hP : IsSelfAdjoint P),
      P = (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤ → ∀ ψ : H,
        (spectralMeasure hP).integral (expFun (-t) ∘ fun y : ℝ => -2 * Real.log y) ψ = ψ := by
    rintro P hP rfl ψ
    rw [spectralMeasure_integral_apply_of_eigenvector hP (c := 1) Submodule.mem_top (by simp) hf]
    simp [expFun]
  have e := functionalCalculus_modularOperatorSqrt_eq_modularUnitaryGroup hM hΩ C hC hS (-t)
  rw [neg_neg, (functionalCalculus_of_bddMeasurable hS hf).2] at e
  obtain ⟨-, hext⟩ := LinearPMap.ext_iff.mp e
  ext ψ
  exact (@hext ψ Submodule.mem_top Submodule.mem_top).symm.trans (key _ hS h ψ)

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
  set Q := (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤
  obtain ⟨hPpos, hPsa, -⟩ := absoluteValue_closed
    (linearizedTomita_closure_polar_hyps hM hΩ C hC).1
    (linearizedTomita_closure_polar_hyps hM hΩ C hC).2.1
  have hQsa : IsSelfAdjoint Q := by
    rw [LinearPMap.isSelfAdjoint_def]
    exact (ContinuousLinearMap.id ℂ H).toPMap_adjoint_eq_adjoint_toPMap_of_dense (by simp) |>.trans
      (by simp [Q])
  have hQpos : IsPositive Q := (isPositive_toPMap_iff (1 : H →L[ℂ] H)).2
    ContinuousLinearMap.isPositive_one
  have hDQ : Q.HasCore (tomitaPreDomain M Ω) := by
    have hc := hQsa.isClosed.isClosable.leIsClosable
      (show Q.domRestrict (tomitaPreDomain M Ω) ≤ Q from LinearPMap.domRestrict_le)
    refine ⟨le_top, LinearPMap.eq_of_eq_graph ?_⟩
    rw [← hc.graph_closure_eq_closure_graph]
    refine le_antisymm (Submodule.topologicalClosure_minimal _
      (LinearPMap.le_graph_of_le LinearPMap.domRestrict_le) hQsa.isClosed) fun ⟨a, b⟩ hp => ?_
    obtain ⟨⟨χ, -⟩, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 hp
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine map_mem_closure (f := fun v : H => (v, v)) (by fun_prop)
      ((tomitaPre_dense_involutive hM hΩ).1 χ) fun v hv => ?_
    exact (LinearPMap.mem_graph_iff _).2 ⟨⟨v, hv, trivial⟩, rfl, rfl⟩
  have h : Δs = Q := by
    refine eq_of_hasCore_norm_eq hPsa hPpos hQsa hQpos (hasCore_modularOperatorSqrt hM hΩ C hC)
      hDQ fun ξ hξP _ hξ => ?_
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 hξ
    have haM : a ∈ M := (span_eq_of_isVonNeumannSet hM).subset ha
    have hx : a ∈ modularAlgebra M := by
      simpa only [← SetLike.mem_coe, coe_modularAlgebra hM] using haM
    obtain ⟨h₂, e⟩ := modularOperatorSqrt_apply_of_mem hM hΩ C hC haM
    have htr' := htr ⟨a, hx⟩ (star ⟨a, hx⟩)
    change ⟪Ω, a (star a Ω)⟫_ℂ = ⟪Ω, star a (a Ω)⟫_ℂ at htr'
    change ‖Δs ⟨_, h₂⟩‖ = ‖a Ω‖
    rw [e, LinearIsometryEquiv.norm_map]
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      inner_self_eq_norm_sq_to_K, ← ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint,
      inner_self_eq_norm_sq_to_K] at htr'
    exact_mod_cast htr'
  exact ⟨h, modularUnitaryGroup_eq_refl_of_modularOperatorSqrt_eq_id hM hΩ C hC h⟩

/-- **A trace is KMS at `β = 0`.** If `ω_Ω(xy) = ω_Ω(yx)` for all `x, y` in the modular
algebra, then `ω_Ω` is KMS at inverse temperature `0` for the flow `α`.

Blueprint: lmm:trace-kms-zero -/
theorem isKMSState_zero_implementedFlow_of_vectorState_mul_comm {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ1 : ‖Ω‖ = 1) {U : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hUc : IsStronglyContinuous U)
    (hUM : ∀ t, (fun a => conj[U t] a) '' M = M) (hUΩ : ∀ t, U t Ω = Ω)
    (htr : ∀ x y : modularAlgebra M, Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1 (x * y) =
      Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1 (y * x)) :
    Hilbert6.AQFT.IsKMSState (implementedFlow hM hUM) 0
      (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1) := by
  intro a b
  have hlo : ∀ t : ℝ, Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1
      (a * implementedFlow hM hUM t b) = ⟪star (a : H →L[ℂ] H) Ω, U t ((b : H →L[ℂ] H) Ω)⟫_ℂ :=
    fun t => by
      have hs : (U t).symm Ω = Ω := (U t).symm_apply_eq.2 (hUΩ t).symm
      change ⟪Ω, (a : H →L[ℂ] H) (U t ((b : H →L[ℂ] H) ((U t).symm Ω)))⟫_ℂ = _
      rw [hs, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  refine ⟨fun z => ⟪star (a : H →L[ℂ] H) Ω, U z.re ((b : H →L[ℂ] H) Ω)⟫_ℂ,
    (continuous_const.inner ((hUc _).comp Complex.continuous_re)).continuousOn,
    fun z hz => absurd (hz.1.trans hz.2) (lt_irrefl _),
    ⟨‖star (a : H →L[ℂ] H) Ω‖ * ‖(b : H →L[ℂ] H) Ω‖, fun z _ =>
      (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])⟩,
    fun t => by simp [hlo], fun t => by simp [← htr, hlo]⟩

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
  rcases eq_refl_or_modularUnitaryGroup_eq_of_isInfinitesimallyPassive hM hΩ C hC hΩ1 hU hUc hUM
    hUΩ hP hUniq with h | ⟨β, hβ, hline⟩
  · exact .inr ⟨h, fun ψ => hUniq ψ fun t => by rw [h t]; rfl⟩
  rcases hβ.eq_or_lt with rfl | hβ'
  · refine .inl ⟨0, le_rfl, isKMSState_zero_implementedFlow_of_vectorState_mul_comm hM hΩ1 hUc
      hUM hUΩ (vectorState_mul_comm_of_modularUnitaryGroup_eq_refl hM hΩ C hC hΩ1 fun τ => ?_)⟩
    rw [hline, zero_mul, neg_zero]
    exact LinearIsometryEquiv.ext hU.map_zero
  · exact .inl ⟨β, hβ, isKMSState_implementedFlow_of_modularUnitaryGroup_eq hM hΩ C hC hΩ1 hU
      hUM hβ' hline⟩

end Hilbert6.Modular
