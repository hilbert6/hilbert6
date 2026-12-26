/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.AQFT.HaagKastler.BisognanoWichmann
import Hilbert6.Operators.Modular.Passive

/-!
# Exact Bisognano–Wichmann from passivity

For a covariant vacuum representation `(π, Ω, U)` with a unique vacuum (`HasUniqueVacuum`) that is
infinitesimally passive for the boosts of the right wedge (`HaagKastlerNet.IsWedgePassive`), the
modular unitary group of `(R(W_R), Ω)` is the boost group, `Δ_{W_R}^{it} = U(b(-2πt))`
(`HaagKastlerNet.IsCovariantVacuumRep.exactBisognanoWichmann`). Modular covariance is not assumed.

The proof applies the theorem of Pusz and Woronowicz to `(R(W_R), Ω, t ↦ U(b(t)))`; the unique
invariant vector of the boosts comes from the unique vacuum by a Mautner argument, the trivial
alternatives are excluded unless `H = ℂΩ`, Takesaki's uniqueness theorem identifies the modular
group with the boosts, and Borchers' theorem fixes the temperature `β = 2π`.

Conventions:
* `l₊ = (1, 1, 0, 0)`, `l₋ = (1, -1, 0, 0)` and `e₀ = (1, 0, 0, 0)` (local notation); `e_k` is
  `EuclideanSpace.single k 1`.
* For `a ∈ ℝ⁴`, `U(a)` is `U (translationSub a)`; `V_b(t) = U(b(t))` with `b = wedgeBoost`.
* `V T V⁻¹` for a unitary `V` and a bounded operator `T` is written `conj[V] T` (local notation).
* For the binders `N π U hΩ C hC` in scope, `ΔR[t]` is the unitary `Δ_{W_R}^{it}` and `Δ[t]` the
  same operator as a bounded operator. For the binders `N π h` in scope, `αb` is the flow
  `α^b_t = Ad U(b(t))` on the modular algebra of `R(W_R)`; with `hΩ1` in scope, `ωΩ` is the vector
  state of `Ω` on that algebra.
* The blueprint assumes `π` weakly additive in the von Neumann sense. It enters only through the
  standardness proof `hΩ` of `(R(W_R), Ω)`, which
  `IsCovariantVacuumRep.wedge_isCyclicSeparatingVector` supplies, as in
  `Hilbert6.AQFT.HaagKastler.BisognanoWichmann`.
-/

open scoped InnerProductSpace

/-- The conjugate `V a V⁻¹` of a bounded operator `a` by a unitary `V`. -/
local notation "conj[" V "] " a =>
  ContinuousLinearMap.comp (LinearIsometry.toContinuousLinearMap
    (LinearIsometryEquiv.toLinearIsometry V))
    (ContinuousLinearMap.comp a (LinearIsometry.toContinuousLinearMap
      (LinearIsometryEquiv.toLinearIsometry (LinearIsometryEquiv.symm V))))

namespace Hilbert6

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Elementary lemmas -/

omit [CompleteSpace H] in
/-- A unitary `X` with `⟪ψ, Xψ⟫ = ‖ψ‖²` fixes `ψ`.

Blueprint: lmm:invariant-of-inner-eq-norm -/
theorem eq_of_inner_apply_eq_norm_sq (X : H ≃ₗᵢ[ℂ] H) {ψ : H}
    (h : ⟪ψ, X ψ⟫_ℂ = ((‖ψ‖ ^ 2 : ℝ) : ℂ)) : X ψ = ψ := by
  sorry

/-- A function `f : ℝ → X` into a Hausdorff space, continuous at `0`, with `f(a) = f(eˢa)` for
every `s`, satisfies `f(a) = f(0)`.

Blueprint: lmm:dilation-invariant-limit -/
theorem apply_eq_apply_zero_of_dilation_invariant {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : ℝ → X} (hf : ContinuousAt f 0) {a : ℝ} (ha : ∀ s : ℝ, f a = f (Real.exp s * a)) :
    f a = f 0 := by
  sorry

/-- **Gluing across the real axis.** Let `F, G : ℂ → ℂ` be continuous and bounded on the closed
upper half-plane and holomorphic on the open one, with `F(t) = G(-t)` for real `t`. Then
`H(w) = F(w)` for `Im w ≥ 0`, `H(w) = G(-w)` for `Im w < 0`, is entire and bounded.

Blueprint: lmm:half-plane-glue-entire -/
theorem differentiable_bounded_halfPlaneGlue {F G : ℂ → ℂ}
    (hFc : ContinuousOn F {w | 0 ≤ w.im}) (hFd : DifferentiableOn ℂ F {w | 0 < w.im})
    (hFb : ∃ B : ℝ, ∀ w : ℂ, 0 ≤ w.im → ‖F w‖ ≤ B)
    (hGc : ContinuousOn G {w | 0 ≤ w.im}) (hGd : DifferentiableOn ℂ G {w | 0 < w.im})
    (hGb : ∃ B : ℝ, ∀ w : ℂ, 0 ≤ w.im → ‖G w‖ ≤ B)
    (hFG : ∀ t : ℝ, F t = G (-t)) :
    Differentiable ℂ (fun w : ℂ => if 0 ≤ w.im then F w else G (-w)) ∧
      ∃ B : ℝ, ∀ w : ℂ, ‖if 0 ≤ w.im then F w else G (-w)‖ ≤ B := by
  sorry

/-- **A Liouville lemma for two half-planes.** Under the hypotheses of
`differentiable_bounded_halfPlaneGlue`, `F(t) = F(0)` for every real `t`.

Blueprint: lmm:half-plane-liouville -/
theorem halfPlane_liouville {F G : ℂ → ℂ}
    (hFc : ContinuousOn F {w | 0 ≤ w.im}) (hFd : DifferentiableOn ℂ F {w | 0 < w.im})
    (hFb : ∃ B : ℝ, ∀ w : ℂ, 0 ≤ w.im → ‖F w‖ ≤ B)
    (hGc : ContinuousOn G {w | 0 ≤ w.im}) (hGd : DifferentiableOn ℂ G {w | 0 < w.im})
    (hGb : ∃ B : ℝ, ∀ w : ℂ, 0 ≤ w.im → ‖G w‖ ≤ B)
    (hFG : ∀ t : ℝ, F t = G (-t)) (t : ℝ) :
    F t = F 0 := by
  sorry

/-- **Reflected positive-energy orbits are trivial.** If `V₁` and `V₂` have positive energy and
`V₁(t)ψ = V₂(-t)ψ` for every `t`, then `V₁(t)ψ = ψ` for every `t`.

Blueprint: lmm:positive-energy-reflected-invariant -/
theorem AQFT.IsPositiveEnergy.apply_eq_self_of_apply_eq_apply_neg {V₁ V₂ : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hV₁ : AQFT.IsPositiveEnergy V₁) (hV₂ : AQFT.IsPositiveEnergy V₂) {ψ : H}
    (h : ∀ t : ℝ, V₁ t ψ = V₂ (-t) ψ) (t : ℝ) : V₁ t ψ = ψ := by
  sorry

namespace Modular

omit [CompleteSpace H] in
/-- An operator `X` in the commutant `M'` with `XΩ = Ω`, for `Ω` cyclic for `M`, is the identity.

Blueprint: lmm:commutant-fixing-vacuum-trivial -/
theorem eq_one_of_mem_centralizer_of_apply_eq {M : Set (H →L[ℂ] H)} {Ω : H}
    (hcyc : Dense ((fun a => a Ω) '' M)) {X : H →L[ℂ] H} (hX : X ∈ Set.centralizer M)
    (hXΩ : X Ω = Ω) : X = 1 := by
  sorry

end Modular

namespace AQFT
namespace HaagKastler

open Hilbert6.Modular
open Hilbert6.Spectral.Stone (IsOneParameterUnitaryGroup IsStronglyContinuous)

/-- The lightlike vector `l₊ = (1, 1, 0, 0)`. -/
local notation "l₊" => (!₂[1, 1, 0, 0] : SpacetimeModel)

/-- The lightlike vector `l₋ = (1, -1, 0, 0)`. -/
local notation "l₋" => (!₂[1, -1, 0, 0] : SpacetimeModel)

/-- The time direction `e₀ = (1, 0, 0, 0)`. -/
local notation "e₀" => (EuclideanSpace.single 0 (1 : ℝ) : SpacetimeModel)

/-- **Unique vacuum.** Every vector `ψ` with `U(translationSub a)ψ = ψ` for all `a ∈ ℝ⁴` is a
scalar multiple of `Ω`. It involves only `U` and `Ω`; it is not irreducibility of `π`.

Blueprint: def:unique-vacuum -/
def HasUniqueVacuum (U : InhomogeneousLorentzGroup → (H ≃ₗᵢ[ℂ] H)) (Ω : H) : Prop :=
  ∀ ψ : H, (∀ a : SpacetimeModel, U (translationSub a) ψ = ψ) → ∃ c : ℂ, ψ = c • Ω

namespace HaagKastlerNet

/-- **Wedge passivity.** `(π, Ω, U)` is passive for the right wedge if
`(R(W_R), Ω, t ↦ U(b(t)))` is infinitesimally passive: `⟪AΩ, K_b AΩ⟫ ≥ 0` for every self-adjoint
`A ∈ R(W_R)` smooth for the boost flow, with `K_b` the generator of `t ↦ U(b(t))`.

Blueprint: def:wedge-passivity -/
def IsWedgePassive (N : HaagKastlerNet) (π : N.quasilocal.carrier →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H)
    (U : InhomogeneousLorentzGroup → (H ≃ₗᵢ[ℂ] H)) : Prop :=
  IsInfinitesimallyPassive (N.regionVonNeumann π rightWedge) Ω fun t => U (wedgeBoost t)

variable {N : HaagKastlerNet} {π : N.quasilocal.carrier →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H}
  {U : InhomogeneousLorentzGroup → (H ≃ₗᵢ[ℂ] H)}

/-- The boosts preserve the right wedge algebra: `U(b(t)) R(W_R) U(b(t))⁻¹ = R(W_R)` for every
`t`.

Blueprint: lmm:boost-flow-setting -/
theorem IsCovariantVacuumRep.conj_image_wedgeBoost_rightWedge (h : N.IsCovariantVacuumRep π Ω U)
    (t : ℝ) :
    (fun a => conj[U (wedgeBoost t)] a) '' N.regionVonNeumann π rightWedge =
      N.regionVonNeumann π rightWedge := by
  rw [h.conj_image_regionVonNeumann, (wedgeBoost_smul_wedge t).1]

set_option hygiene false in
/-- `Δ_{W_R}^{it}` as a unitary, for the binders `N π hΩ C hC` in scope. -/
local notation "ΔR[" t "]" =>
  modularUnitaryGroup (N.regionVonNeumann_isVonNeumannSet π rightWedge).2 hΩ C hC t

set_option hygiene false in
/-- `Δ_{W_R}^{it}` as a bounded operator, for the binders `N π hΩ C hC` in scope. -/
local notation "Δ[" t "]" =>
  (modularUnitaryGroup (N.regionVonNeumann_isVonNeumannSet π rightWedge).2 hΩ C hC
    t).toLinearIsometry.toContinuousLinearMap

set_option hygiene false in
/-- The boost flow `α^b_t = Ad U(b(t))` on the modular algebra of `R(W_R)`, for the binders
`N π h` in scope. -/
local notation "αb" =>
  implementedFlow (N.regionVonNeumann_isVonNeumannSet π rightWedge).2
    h.conj_image_wedgeBoost_rightWedge

set_option hygiene false in
/-- The vector state `ω_Ω` on the modular algebra of `R(W_R)`, for the binders `N π hΩ1` in
scope. -/
local notation "ωΩ" =>
  GNS.vectorState (modularAlgebra (N.regionVonNeumann π rightWedge)) Ω hΩ1

/-- **The boosts as a flow on the wedge algebra.** `V_b(t) = U(b(t))` is a strongly continuous
one-parameter unitary group with `V_b(t) R(W_R) V_b(t)* = R(W_R)` and `V_b(t)Ω = Ω`; if `π` is
weakly additive in the von Neumann sense, `R(W_R)` is a von Neumann algebra for which `Ω` is
cyclic and separating. So `(R(W_R), Ω, V_b)` is in the setting of the passive-states chapter.

Blueprint: lmm:boost-flow-setting -/
theorem IsCovariantVacuumRep.boostFlow_setting (h : N.IsCovariantVacuumRep π Ω U)
    (hwa : N.IsWeaklyAdditiveVonNeumann π) :
    IsOneParameterUnitaryGroup (fun t => U (wedgeBoost t)) ∧
      IsStronglyContinuous (fun t => U (wedgeBoost t)) ∧
      (∀ t : ℝ, (fun a => conj[U (wedgeBoost t)] a) '' N.regionVonNeumann π rightWedge =
        N.regionVonNeumann π rightWedge) ∧
      (∀ t : ℝ, U (wedgeBoost t) Ω = Ω) ∧
      IsVonNeumannSet (N.regionVonNeumann π rightWedge) ∧
      IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω := by
  sorry

/-! ### Boost-invariant vectors -/

/-- **Lightlike correlations of a boost-invariant vector.** If `U(b(s))ψ = ψ` for all `s`, then
`⟪ψ, U(a l₊)ψ⟫ = ⟪ψ, U(e^{-s} a l₊)ψ⟫` and `⟪ψ, U(a l₋)ψ⟫ = ⟪ψ, U(eˢ a l₋)ψ⟫` for all real
`a`, `s`.

Blueprint: lmm:boost-invariant-lightlike-correlation -/
theorem IsCovariantVacuumRep.inner_lightlike_of_boost_invariant
    (h : N.IsCovariantVacuumRep π Ω U) {ψ : H} (hψ : ∀ s : ℝ, U (wedgeBoost s) ψ = ψ)
    (a s : ℝ) :
    ⟪ψ, U (translationSub (a • l₊)) ψ⟫_ℂ =
        ⟪ψ, U (translationSub ((Real.exp (-s) * a) • l₊)) ψ⟫_ℂ ∧
      ⟪ψ, U (translationSub (a • l₋)) ψ⟫_ℂ =
        ⟪ψ, U (translationSub ((Real.exp s * a) • l₋)) ψ⟫_ℂ := by
  sorry

/-- **Mautner: boost-invariant vectors are lightlike-invariant.** If `U(b(s))ψ = ψ` for all `s`,
then `U(a l₊)ψ = U(a l₋)ψ = ψ` for every real `a`.

Blueprint: lmm:mautner-lightlike -/
theorem IsCovariantVacuumRep.lightlike_invariant_of_boost_invariant
    (h : N.IsCovariantVacuumRep π Ω U) {ψ : H} (hψ : ∀ s : ℝ, U (wedgeBoost s) ψ = ψ)
    (a : ℝ) :
    U (translationSub (a • l₊)) ψ = ψ ∧ U (translationSub (a • l₋)) ψ = ψ := by
  sorry

/-- **Transverse lightlike orbits of a time-invariant vector.** Let `n = e₀ + e_k` and
`m = e₀ - e_k`. If `U(t e₀)ψ = ψ` for all `t`, then `U(t n)ψ = U(-t m)ψ` for all `t`. The
blueprint takes `k ∈ {2, 3}`; the identity `t n = -t m + 2t e₀` holds for every `k`.

Blueprint: lmm:transverse-translation-reflection -/
theorem IsCovariantVacuumRep.transverse_translation_reflection
    (h : N.IsCovariantVacuumRep π Ω U) (k : Fin 4) {ψ : H}
    (hψ : ∀ t : ℝ, U (translationSub (t • e₀)) ψ = ψ) (t : ℝ) :
    U (translationSub (t • (e₀ + EuclideanSpace.single k (1 : ℝ)))) ψ =
      U (translationSub ((-t) • (e₀ - EuclideanSpace.single k (1 : ℝ)))) ψ := by
  sorry

/-- **Time-invariant vectors are invariant under transverse translations.** If `U(t e₀)ψ = ψ` for
all `t`, then `U(t e₂)ψ = U(t e₃)ψ = ψ` for all `t`.

Blueprint: lmm:time-invariant-transverse -/
theorem IsCovariantVacuumRep.transverse_invariant_of_time_invariant
    (h : N.IsCovariantVacuumRep π Ω U) {ψ : H}
    (hψ : ∀ t : ℝ, U (translationSub (t • e₀)) ψ = ψ) (t : ℝ) :
    U (translationSub (t • EuclideanSpace.single 2 (1 : ℝ))) ψ = ψ ∧
      U (translationSub (t • EuclideanSpace.single 3 (1 : ℝ))) ψ = ψ := by
  sorry

/-- **Lightlike-invariant vectors are translation-invariant.** If `U(a l₊)ψ = U(a l₋)ψ = ψ` for
every real `a`, then `U(x)ψ = ψ` for every `x ∈ ℝ⁴`.

Blueprint: lmm:lightlike-invariant-translation-invariant -/
theorem IsCovariantVacuumRep.translation_invariant_of_lightlike_invariant
    (h : N.IsCovariantVacuumRep π Ω U) {ψ : H}
    (hψ : ∀ a : ℝ, U (translationSub (a • l₊)) ψ = ψ ∧ U (translationSub (a • l₋)) ψ = ψ)
    (x : SpacetimeModel) :
    U (translationSub x) ψ = ψ := by
  sorry

/-- **The vacuum is the only boost-invariant vector.** With a unique vacuum, `Ω` is the unique
invariant vector of `t ↦ U(b(t))`.

Blueprint: lmm:boost-unique-invariant -/
theorem IsCovariantVacuumRep.isUniqueInvariantVector_wedgeBoost
    (h : N.IsCovariantVacuumRep π Ω U) (hvac : HasUniqueVacuum U Ω) :
    IsUniqueInvariantVector (fun t => U (wedgeBoost t)) Ω := by
  sorry

/-- **Trivial lightlike translations force `H = ℂΩ`.** With a unique vacuum, if
`U(t l₊) = U(t l₋) = 1` for all `t`, then every vector is a multiple of `Ω`.

Blueprint: lmm:trivial-lightlike-trivial-space -/
theorem IsCovariantVacuumRep.eq_smul_of_lightlike_trivial (h : N.IsCovariantVacuumRep π Ω U)
    (hvac : HasUniqueVacuum U Ω)
    (htriv : ∀ t : ℝ, U (translationSub (t • l₊)) = LinearIsometryEquiv.refl ℂ H ∧
      U (translationSub (t • l₋)) = LinearIsometryEquiv.refl ℂ H) (ψ : H) :
    ∃ c : ℂ, ψ = c • Ω := by
  sorry

/-! ### The trivial case and the exclusion of traces -/

/-- **The trivial case `H = ℂΩ`.** If every vector is a multiple of `Ω`, then `U(g) = 1` for
every `g` and `Δ_{W_R}^{it} = 1` for every `t`; in particular `Δ_{W_R}^{it} = U(b(-2πt))`.

Blueprint: lmm:trivial-space-trivial-modular -/
theorem IsCovariantVacuumRep.trivial_of_eq_smul (h : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x) (htriv : ∀ ψ : H, ∃ c : ℂ, ψ = c • Ω) :
    (∀ g : InhomogeneousLorentzGroup, U g = LinearIsometryEquiv.refl ℂ H) ∧
      (∀ t : ℝ, ΔR[t] = LinearIsometryEquiv.refl ℂ H) ∧
      ∀ t : ℝ, ΔR[t] = U (wedgeBoost (-(2 * Real.pi * t))) := by
  sorry

/-- **A trivial modular group trivializes the lightlike translations.** If `Δ_{W_R}^{is} = 1` for
all `s`, then `U(t l₊) = U(t l₋) = 1` for all `t`.

Blueprint: lmm:trivial-modular-trivial-lightlike -/
theorem IsCovariantVacuumRep.lightlike_trivial_of_modular_trivial
    (h : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x)
    (htriv : ∀ s : ℝ, ΔR[s] = LinearIsometryEquiv.refl ℂ H) (t : ℝ) :
    U (translationSub (t • l₊)) = LinearIsometryEquiv.refl ℂ H ∧
      U (translationSub (t • l₋)) = LinearIsometryEquiv.refl ℂ H := by
  sorry

/-- **The vacuum is not KMS at `β = 0` for the boosts.** With a unique vacuum and `H ≠ ℂΩ`, the
vector state `ω_Ω` on the modular algebra of `R(W_R)` is not KMS at inverse temperature `0` for
the boost flow `α^b`.

The reference conjugation `C` does not enter the statement; the proof forms the modular objects
of `(R(W_R), Ω)` with it.

Blueprint: lmm:wedge-kms-zero-excluded -/
theorem IsCovariantVacuumRep.not_isKMSState_zero_wedgeBoost (h : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1) (hvac : HasUniqueVacuum U Ω)
    (hne : ¬∀ ψ : H, ∃ c : ℂ, ψ = c • Ω) :
    ¬IsKMSState αb 0 ωΩ := by
  sorry

/-! ### From KMS to the boosts, and the temperature -/

/-- **Takesaki's uniqueness for the boosts.** If `β > 0` and `ω_Ω` is KMS at `β` for the boost
flow `α^b`, then `U(b(βt)) x U(b(βt))* = Δ^{-it} x Δ^{it}` for every `x ∈ R(W_R)` and real `t`.

Blueprint: lmm:wedge-kms-takesaki -/
theorem IsCovariantVacuumRep.conj_wedgeBoost_eq_of_isKMSState (h : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1) {β : ℝ} (hβ : 0 < β)
    (hKMS : IsKMSState αb β ωΩ) (t : ℝ) {x : H →L[ℂ] H}
    (hx : x ∈ N.regionVonNeumann π rightWedge) :
    (conj[U (wedgeBoost (β * t))] x) = Δ[-t] ∘L x ∘L Δ[t] := by
  sorry

/-- **KMS for the boosts identifies the modular group.** If `β > 0` and `ω_Ω` is KMS at `β` for
the boost flow `α^b`, then `Δ_{W_R}^{it} = U(b(-βt))` for every `t`.

Blueprint: lmm:wedge-kms-boost -/
theorem IsCovariantVacuumRep.modularUnitaryGroup_eq_wedgeBoost_of_isKMSState
    (h : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1) {β : ℝ} (hβ : 0 < β)
    (hKMS : IsKMSState αb β ωΩ) (t : ℝ) :
    ΔR[t] = U (wedgeBoost (-(β * t))) := by
  sorry

/-- **Translations trivial on an interval are trivial.** If `c₀ ≠ 0` and `U(c l) = 1` for every
`c` between `0` and `c₀`, then `U(c l) = 1` for every real `c`.

Blueprint: lmm:lightlike-trivial-of-interval -/
theorem IsCovariantVacuumRep.translation_eq_refl_of_uIcc (h : N.IsCovariantVacuumRep π Ω U)
    (l : SpacetimeModel) {c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    (hint : ∀ c ∈ Set.uIcc 0 c₀, U (translationSub (c • l)) = LinearIsometryEquiv.refl ℂ H)
    (c : ℝ) :
    U (translationSub (c • l)) = LinearIsometryEquiv.refl ℂ H := by
  sorry

/-- **A wrong temperature trivializes the lightlike directions.** If `β > 0`, `β ≠ 2π` and
`Δ_{W_R}^{it} = U(b(-βt))` for every `t`, then `U(c l₊) = U(c l₋) = 1` for every real `c`.

Blueprint: lmm:wedge-temperature-direction -/
theorem IsCovariantVacuumRep.lightlike_trivial_of_temperature_ne
    (h : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x) {β : ℝ} (hβ : 0 < β) (hβ2 : β ≠ 2 * Real.pi)
    (hline : ∀ t : ℝ, ΔR[t] = U (wedgeBoost (-(β * t)))) (c : ℝ) :
    U (translationSub (c • l₊)) = LinearIsometryEquiv.refl ℂ H ∧
      U (translationSub (c • l₋)) = LinearIsometryEquiv.refl ℂ H := by
  sorry

/-- **The temperature is `β = 2π`.** With a unique vacuum and `H ≠ ℂΩ`, if `β > 0` and
`Δ_{W_R}^{it} = U(b(-βt))` for every `t`, then `β = 2π`.

Blueprint: lmm:wedge-temperature -/
theorem IsCovariantVacuumRep.temperature_eq_two_pi (h : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x) (hvac : HasUniqueVacuum U Ω)
    (hne : ¬∀ ψ : H, ∃ c : ℂ, ψ = c • Ω) {β : ℝ} (hβ : 0 < β)
    (hline : ∀ t : ℝ, ΔR[t] = U (wedgeBoost (-(β * t)))) :
    β = 2 * Real.pi := by
  sorry

/-- **Exact Bisognano–Wichmann from passivity.** For a covariant vacuum representation with
`‖Ω‖ = 1`, a unique vacuum, and passive for the right wedge, the modular unitary group of
`(R(W_R), Ω)` is `Δ_{W_R}^{it} = U(b(-2πt))` for every `t`, and `ω_Ω` is KMS at inverse
temperature `2π` for the boost flow `α^b`. The converse, that in any covariant vacuum
representation KMS at `2π` for `α^b` implies `Δ_{W_R}^{it} = U(b(-2πt))`, is
`IsCovariantVacuumRep.modularUnitaryGroup_eq_wedgeBoost_of_isKMSState` at `β = 2π`.

**Extension:** Kuckert's Proposition 6.1 assumes passivity of the vacuum for one wedge; here only
its second-order consequence (P) for the boosts of `W_R` is assumed (`IsWedgePassive`). That
passivity implies (P) is Pusz–Woronowicz's Theorem 2.1 and (3.1)–(3.4) in their norm-continuous
setting, which is not formalized.

Blueprint: thrm:exact-bw-passivity -/
theorem IsCovariantVacuumRep.exactBisognanoWichmann (h : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1) (hvac : HasUniqueVacuum U Ω)
    (hP : N.IsWedgePassive π Ω U) :
    (∀ t : ℝ, ΔR[t] = U (wedgeBoost (-(2 * Real.pi * t)))) ∧
      IsKMSState αb (2 * Real.pi) ωΩ := by
  sorry

/-- **Passivity trivializes the wedge modular defect.** Under the hypotheses of
`IsCovariantVacuumRep.exactBisognanoWichmann`, for every antiunitary `C` with `C(Cφ) = φ`, the
wedge modular defect `Z(t) = Δ^{it} U(b(2πt))` formed with `C` is `1` for every `t`.

Blueprint: crllr:exact-bw-defect-trivial -/
theorem IsCovariantVacuumRep.wedgeModularDefect_eq_refl_of_isWedgePassive
    (h : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω) (hΩ1 : ‖Ω‖ = 1)
    (hvac : HasUniqueVacuum U Ω) (hP : N.IsWedgePassive π Ω U) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (t : ℝ) :
    N.wedgeModularDefect π U hΩ C hC t = LinearIsometryEquiv.refl ℂ H := by
  sorry

end HaagKastlerNet

end HaagKastler
end AQFT
end Hilbert6
