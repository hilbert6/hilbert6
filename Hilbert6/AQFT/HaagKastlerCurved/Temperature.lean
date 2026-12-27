/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.AQFT.HaagKastlerCurved.ExactBisognanoWichmann
import Hilbert6.AQFT.HaagKastlerCurved.Concrete
import Hilbert6.AQFT.HaagKastler.ExactBisognanoWichmann

/-!
# The temperature of exact Bisognano–Wichmann in curved spacetime

Let `L` be a geometric Lorentzian spacetime and `φ` a one-parameter family of isometries of `L` in
the oriented identity component. At a point `p`, a linear isomorphism `e : T_pL → ℝ⁴` transports
the differential `dφ_t|_p` to the linear map `e ∘ dφ_t|_p ∘ e⁻¹` of `ℝ⁴`
(`transportedDifferential`). A *surface-gravity frame* (`IsSurfaceGravityFrame`) fixes `p`, is an
isometry `(T_pL, g_p) → (ℝ⁴, η)`, and transports `dφ_t|_p` to the boost `Λ(κt)`; `φ` *has surface
gravity `κ` at `p`* (`HasSurfaceGravity`) if such a frame exists.

The scaling limit at `p` enters as an interface hypothesis (`IsTangentVacuumKMS`): a Minkowski
covariant vacuum representation with a unique vacuum, whose vacuum is KMS at `β` for the flow of the
transported differential. For a surface-gravity frame this forces `β = 2π/κ`
(`IsTangentVacuumKMS.temperature_eq`), and with the stage-1 theorem
`NetRepresentation.IsFlowCovariant.exactBisognanoWichmann` it gives `Δ_W^{it} = V(-(2π/κ) t)`
(`NetRepresentation.IsFlowCovariant.exactBisognanoWichmann_surfaceGravity`).

## Implementation notes

* Every tangent space `TangentSpace L.toSpacetime.model x` is definitionally the model space
  `SpacetimeModel = ℝ⁴`, so `e ∘ dφ_t|_p ∘ e⁻¹` is well typed for every `p` and `t`, without the
  fixed-point property; the fixed-point property is what makes it the transported differential.
* The frame `e` is a `LinearEquiv` `T_pL ≃ₗ[ℝ] ℝ⁴`. Linear maps of finite-dimensional real spaces
  are continuous, so nothing is lost against `≃L[ℝ]`, and the type matches `boostMatrix` and the
  linear part of `InhomogeneousLorentzGroup`. The differential is Mathlib's `mfderiv`.

## Notation

* `conj[V] a` is `V a V⁻¹` for a unitary `V`, as in `Hilbert6.Operators.Modular.Passive`.
-/

open scoped InnerProductSpace Pointwise

/-- The conjugate `V a V⁻¹` of a bounded operator `a` by a unitary `V`. -/
local notation "conj[" V "] " a =>
  ContinuousLinearMap.comp (LinearIsometry.toContinuousLinearMap
    (LinearIsometryEquiv.toLinearIsometry V))
    (ContinuousLinearMap.comp a (LinearIsometry.toContinuousLinearMap
      (LinearIsometryEquiv.toLinearIsometry (LinearIsometryEquiv.symm V))))

namespace Hilbert6
namespace AQFT
namespace HaagKastlerCurved

open Hilbert6.Modular
open Hilbert6.AQFT.HaagKastler (InhomogeneousLorentzGroup wedgeBoost boostMatrix rightWedge
  HasUniqueVacuum)

variable {L : Hilbert6.Spacetime.LorentzianSpacetime}

/-- The differential of `φ_t` at `p` transported by `e`: the linear map `e ∘ dφ_t|_p ∘ e⁻¹` of
`ℝ⁴`, with `dφ_t|_p = mfderiv` of the diffeomorphism of the isometry `φ_t`. Every tangent space of
`L` is the model space `ℝ⁴`, so the composite is defined for every `p`; when `φ_t(p) = p` it is the
differential `T_pL → T_pL` read in the frame `e`.

Blueprint: def:surface-gravity -/
noncomputable def transportedDifferential (φ : ℝ → L.toAbstractIdentityComponent.Isom)
    (p : L.Carrier) (e : TangentSpace L.toSpacetime.model p ≃ₗ[ℝ] SpacetimeModel) (t : ℝ) :
    SpacetimeModel →ₗ[ℝ] SpacetimeModel :=
  e.toLinearMap ∘ₗ
    (mfderiv L.toSpacetime.model L.toSpacetime.model
      (Subtype.val (φ t) : Hilbert6.Spacetime.Isometry L.toSpacetime).toDiffeo p).toLinearMap ∘ₗ
    e.symm.toLinearMap

/-- A *surface-gravity frame* for `(φ, p, κ)`: a linear isomorphism `e : T_pL → ℝ⁴` such that
1. `φ_t(p) = p` for every `t` (fixed point);
2. `η(ev, ew) = g_p(v, w)` for all `v, w ∈ T_pL`, so that `e` is a linear isometry
   `(T_pL, g_p) → (ℝ⁴, η)`;
3. `e ∘ dφ_t|_p ∘ e⁻¹ = Λ(κt)` for every `t` (boost form).

The sign of `κ` is not part of the definition.

Blueprint: def:surface-gravity -/
structure IsSurfaceGravityFrame (φ : ℝ → L.toAbstractIdentityComponent.Isom) (p : L.Carrier)
    (κ : ℝ) (e : TangentSpace L.toSpacetime.model p ≃ₗ[ℝ] SpacetimeModel) : Prop where
  /-- `φ_t(p) = p` for every `t`. -/
  fixed : ∀ t : ℝ, (Subtype.val (φ t) : Hilbert6.Spacetime.Isometry L.toSpacetime) • p = p
  /-- `e` is an isometry from `g_p` to the Minkowski form: `η(ev, ew) = g_p(v, w)`. -/
  isometry : ∀ v w : TangentSpace L.toSpacetime.model p,
    minkowskiForm (e v) (e w) = L.toSpacetime.val p v w
  /-- The boost form: `e ∘ dφ_t|_p ∘ e⁻¹ = Λ(κt)` for every `t`. -/
  boost : ∀ t : ℝ, transportedDifferential φ p e t = (boostMatrix (κ * t)).toLinearMap

/-- The flow `φ` *has surface gravity `κ` at `p`* if a surface-gravity frame for `(φ, p, κ)`
exists. No frame is chosen.

Blueprint: def:surface-gravity -/
def HasSurfaceGravity (φ : ℝ → L.toAbstractIdentityComponent.Isom) (p : L.Carrier) (κ : ℝ) :
    Prop :=
  ∃ e : TangentSpace L.toSpacetime.model p ≃ₗ[ℝ] SpacetimeModel, IsSurfaceGravityFrame φ p κ e

/-- **The boost realises the transported differential.** If `e ∘ dφ_t|_p ∘ e⁻¹ = Λ(κt)` (the boost
form of a surface-gravity frame at `t`), then the wedge boost `b(κt)` is an element of the
inhomogeneous Lorentz group with linear part `e ∘ dφ_t|_p ∘ e⁻¹` and translation `0`.

Blueprint: lmm:surface-gravity-transported-boost -/
theorem wedgeBoost_linear_eq_transportedDifferential
    {φ : ℝ → L.toAbstractIdentityComponent.Isom} {p : L.Carrier} {κ : ℝ}
    {e : TangentSpace L.toSpacetime.model p ≃ₗ[ℝ] SpacetimeModel} {t : ℝ}
    (hboost : transportedDifferential φ p e t = (boostMatrix (κ * t)).toLinearMap) :
    (wedgeBoost (κ * t)).linear.toLinearMap = transportedDifferential φ p e t ∧
      (wedgeBoost (κ * t)).translation = 0 :=
  ⟨hboost.symm, rfl⟩

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]

/-- `(π₀, Ω₀, U₀)` is a *tangent vacuum at `p`, KMS at `β` for the differential of `φ` in the
frame `e`*, for a Haag–Kastler net `𝔘₀` in Minkowski spacetime, if
1. `(π₀, Ω₀, U₀)` is a covariant vacuum representation of `𝔘₀`;
2. it has a unique vacuum;
3. `H₀ ≠ ℂΩ₀`;
4. `‖Ω₀‖ = 1`, and `Ω₀` is cyclic and separating for the right wedge algebra `R₀(W_R)`;
5. for every `t ↦ g_t` in the inhomogeneous Lorentz group with linear part `e ∘ dφ_t|_p ∘ e⁻¹`,
   translation `0` and `U₀(g_t) R₀(W_R) U₀(g_t)⁻¹ = R₀(W_R)` for every `t`, the vector state `ω₀`
   of `Ω₀` on the modular algebra of `R₀(W_R)` is KMS at `β` for the implemented flow
   `t ↦ Ad U₀(g_t)`.

The predicate is meant for a surface-gravity frame `e`, but does not assume the fixed point or the
isometry property, since no clause uses them. It involves neither a region of `L` nor the curved
net.

**Restriction:** the hypothesis is the conclusion of the scaling-limit argument; the intended form
assumes local stability at a point of the bifurcation surface, in a curved-spacetime scaling
algebra carrying the Killing flow, and derives this, and is waiting on that scaling algebra.

Blueprint: def:tangent-vacuum-kms -/
structure IsTangentVacuumKMS (φ : ℝ → L.toAbstractIdentityComponent.Isom) (p : L.Carrier)
    (e : TangentSpace L.toSpacetime.model p ≃ₗ[ℝ] SpacetimeModel) (β : ℝ)
    (N₀ : HaagKastler.HaagKastlerNet)
    (π₀ : N₀.quasilocal.carrier →⋆ₐ[ℂ] (H₀ →L[ℂ] H₀)) (Ω₀ : H₀)
    (U₀ : InhomogeneousLorentzGroup → (H₀ ≃ₗᵢ[ℂ] H₀)) : Prop where
  /-- `(π₀, Ω₀, U₀)` is a covariant vacuum representation of `𝔘₀`. -/
  covariantVacuumRep : N₀.IsCovariantVacuumRep π₀ Ω₀ U₀
  /-- The vacuum is unique. -/
  uniqueVacuum : HasUniqueVacuum U₀ Ω₀
  /-- `H₀ ≠ ℂΩ₀`: some vector is not a multiple of `Ω₀`. -/
  ne_span : ¬∀ ψ : H₀, ∃ c : ℂ, ψ = c • Ω₀
  /-- `‖Ω₀‖ = 1`. -/
  norm_eq_one : ‖Ω₀‖ = 1
  /-- `Ω₀` is cyclic and separating for `R₀(W_R)`. -/
  cyclicSeparating : IsCyclicSeparatingVector (N₀.regionVonNeumann π₀ rightWedge) Ω₀
  /-- KMS at `β` for the flow of the transported differential. -/
  isKMSState : ∀ g : ℝ → InhomogeneousLorentzGroup,
    (∀ t : ℝ, (g t).linear.toLinearMap = transportedDifferential φ p e t) →
    (∀ t : ℝ, (g t).translation = 0) →
    ∀ hinv : ∀ t : ℝ, (fun a => conj[U₀ (g t)] a) '' N₀.regionVonNeumann π₀ rightWedge =
      N₀.regionVonNeumann π₀ rightWedge,
    Hilbert6.AQFT.IsKMSState
      (implementedFlow (N₀.regionVonNeumann_isVonNeumannSet π₀ rightWedge).2 hinv) β
      (Hilbert6.GNS.vectorState (modularAlgebra (N₀.regionVonNeumann π₀ rightWedge)) Ω₀
        norm_eq_one)

namespace IsTangentVacuumKMS

variable {φ : ℝ → L.toAbstractIdentityComponent.Isom} {p : L.Carrier} {κ : ℝ}
  {e : TangentSpace L.toSpacetime.model p ≃ₗ[ℝ] SpacetimeModel} {β : ℝ}
  {N₀ : HaagKastler.HaagKastlerNet} {π₀ : N₀.quasilocal.carrier →⋆ₐ[ℂ] (H₀ →L[ℂ] H₀)} {Ω₀ : H₀}
  {U₀ : InhomogeneousLorentzGroup → (H₀ ≃ₗᵢ[ℂ] H₀)}

/-- **KMS for the unit boosts.** If `κ > 0`, `e` is a surface-gravity frame for `(φ, p, κ)` and
`(π₀, Ω₀, U₀)` is a tangent vacuum at `p`, KMS at `β` for the differential of `φ` in the frame
`e`, then `ω₀` is KMS at inverse temperature `βκ` for the boost flow `α^b_t = Ad U₀(b(t))` on the
modular algebra of `R₀(W_R)`.

Blueprint: lmm:tangent-vacuum-kms-unit-boosts -/
theorem isKMSState_wedgeBoost (hκ : 0 < κ) (he : IsSurfaceGravityFrame φ p κ e)
    (hT : IsTangentVacuumKMS φ p e β N₀ π₀ Ω₀ U₀) :
    Hilbert6.AQFT.IsKMSState
      (implementedFlow (N₀.regionVonNeumann_isVonNeumannSet π₀ rightWedge).2
        hT.covariantVacuumRep.conj_image_wedgeBoost_rightWedge) (β * κ)
      (Hilbert6.GNS.vectorState (modularAlgebra (N₀.regionVonNeumann π₀ rightWedge)) Ω₀
        hT.norm_eq_one) := by
  have h := (hT.isKMSState (fun t => wedgeBoost (κ * t))
    (fun t => (wedgeBoost_linear_eq_transportedDifferential (he.boost t)).1)
    (fun t => (wedgeBoost_linear_eq_transportedDifferential (he.boost t)).2)
    (fun t => hT.covariantVacuumRep.conj_image_wedgeBoost_rightWedge (κ * t))).comp_mul
    (inv_pos.2 hκ)
  rw [div_inv_eq_mul] at h
  convert h using 2 with t
  ext x
  simp only [implementedFlow, StarAlgEquiv.coe_mk, mul_inv_cancel_left₀ hκ.ne']

/-- **The curved temperature.** If `κ > 0`, `e` is a surface-gravity frame for `(φ, p, κ)`,
`β > 0`, and `(π₀, Ω₀, U₀)` is a tangent vacuum at `p`, KMS at `β` for the differential of `φ` in
the frame `e`, then `β = 2π/κ`.

Blueprint: prpstn:curved-temperature -/
theorem temperature_eq (hκ : 0 < κ) (he : IsSurfaceGravityFrame φ p κ e) (hβ : 0 < β)
    (hT : IsTangentVacuumKMS φ p e β N₀ π₀ Ω₀ U₀) :
    β = 2 * Real.pi / κ := by
  obtain ⟨_, b, _⟩ := exists_hilbertBasis ℂ H₀
  have hC := (referenceConjugation_properties b).1
  have h := hT.covariantVacuumRep
  have h2 := h.temperature_eq_two_pi hT.cyclicSeparating (referenceConjugation b) hC
    hT.uniqueVacuum hT.ne_span
    (h.modularUnitaryGroup_eq_wedgeBoost_of_isKMSState hT.cyclicSeparating _ hC hT.norm_eq_one
      (mul_pos hβ hκ) (hT.isKMSState_wedgeBoost hκ he))
  rw [eq_div_iff hκ.ne', h2]

end IsTangentVacuumKMS

namespace HaagKastlerNet
namespace NetRepresentation

variable {N : HaagKastlerNet L.toAbstractIdentityComponent}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {π : N.NetRepresentation H}

/-- **Exact Bisognano–Wichmann in curved spacetime, with the temperature.** Let `φ` be a
one-parameter subgroup of the isometries of `L` in the oriented identity component, `(π, Ω, V)` a
representation of the net over `L` covariant for `φ` with `‖Ω‖ = 1`, and `W` a region with
`φ_t W = W` for every `t`, such that `Ω` is cyclic and separating for `R(W)`, `(R(W), Ω, V)` is
infinitesimally passive, `Ω` is the unique invariant vector of `V`, and `R(W)` is not finite. Let
`κ > 0`, `e` a surface-gravity frame for `(φ, p, κ)`, and `(π₀, Ω₀, U₀)` a triple for a Minkowski
Haag–Kastler net `𝔘₀` such that

(T) for every `β > 0` at which `ω_Ω` is KMS for the implemented flow `α_t = Ad V(t)` on the modular
algebra of `R(W)`, `(π₀, Ω₀, U₀)` is a tangent vacuum at `p`, KMS at `β` for the differential of
`φ` in the frame `e`.

Then the modular unitary group of `(R(W), Ω)` is `Δ_W^{it} = V(-(2π/κ) t)` for every `t`, and
`ω_Ω` is KMS at inverse temperature `2π/κ` for `α`.

The group laws `_hφ0` and `_hφ` make `φ` a one-parameter subgroup, the reading of `φ` as a Killing
flow; as in `IsFlowCovariant.exactBisognanoWichmann`, they are not used. Of the frame, the proof
uses only the boost form; the fixed point and the isometry property carry the meaning of `κ` as
the rapidity of a boost of `(T_pL, g_p)`. The fixed point `p` and the region `W` are linked only
through (T). The modular objects are formed with a reference conjugation `C`, on which
`Δ_W^{it}` does not depend.

**Restriction:** the hypothesis is the conclusion of the scaling-limit argument; the intended form
assumes local stability at a point of the bifurcation surface, in a curved-spacetime scaling
algebra carrying the Killing flow, and derives this, and is waiting on that scaling algebra.

**Extension:** Pusz–Woronowicz's Theorem 1.3, applied to the Killing flow on `R(W)`, assumes
passivity of `ω_Ω` (their Definition 1.1); here only its second-order consequence (P) for the flow
is assumed (`IsInfinitesimallyPassive`). That passivity implies (P) is their Theorem 2.1 and
expansion (3.1)–(3.4) in their norm-continuous setting, which is not formalized.

Blueprint: thrm:exact-bw-curved-temperature -/
@[nolint unusedArguments]
theorem IsFlowCovariant.exactBisognanoWichmann_surfaceGravity
    {φ : ℝ → L.toAbstractIdentityComponent.Isom} (_hφ0 : φ 0 = 1)
    (_hφ : ∀ s t : ℝ, φ (s + t) = φ s * φ t) {Ω : H} {V : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (h : π.IsFlowCovariant φ Ω V) (hΩ1 : ‖Ω‖ = 1) {W : Set L.toAbstractIdentityComponent.Carrier}
    (hW : ∀ t : ℝ, φ t • W = W) (hΩ : IsCyclicSeparatingVector (π.regionVonNeumann W) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x)
    (hP : IsInfinitesimallyPassive (π.regionVonNeumann W) Ω V)
    (hU : IsUniqueInvariantVector V Ω) (hnf : IsNotFinite (π.regionVonNeumann W))
    {p : L.Carrier} {κ : ℝ} (hκ : 0 < κ)
    {e : TangentSpace L.toSpacetime.model p ≃ₗ[ℝ] SpacetimeModel}
    (he : IsSurfaceGravityFrame φ p κ e)
    {N₀ : HaagKastler.HaagKastlerNet} {π₀ : N₀.quasilocal.carrier →⋆ₐ[ℂ] (H₀ →L[ℂ] H₀)}
    {Ω₀ : H₀} {U₀ : InhomogeneousLorentzGroup → (H₀ ≃ₗᵢ[ℂ] H₀)}
    (hT : ∀ β : ℝ, 0 < β →
      Hilbert6.AQFT.IsKMSState
        (implementedFlow (π.regionVonNeumann_isVonNeumannSet W).2
          (π.regionVonNeumann_flow_invariant φ V h.covariant hW).2) β
        (Hilbert6.GNS.vectorState (modularAlgebra (π.regionVonNeumann W)) Ω hΩ1) →
      IsTangentVacuumKMS φ p e β N₀ π₀ Ω₀ U₀) :
    (∀ t : ℝ, modularUnitaryGroup (π.regionVonNeumann_isVonNeumannSet W).2 hΩ C hC t =
        V (-(2 * Real.pi / κ * t))) ∧
      Hilbert6.AQFT.IsKMSState
        (implementedFlow (π.regionVonNeumann_isVonNeumannSet W).2
          (π.regionVonNeumann_flow_invariant φ V h.covariant hW).2) (2 * Real.pi / κ)
        (Hilbert6.GNS.vectorState (modularAlgebra (π.regionVonNeumann W)) Ω hΩ1) := by
  obtain ⟨β, hβ, hline, hKMS⟩ := h.exactBisognanoWichmann _hφ0 _hφ hΩ1 hW hΩ C hC hP hU hnf
  obtain rfl := (hT β hβ hKMS).temperature_eq hκ he hβ
  exact ⟨hline, hKMS⟩

end NetRepresentation
end HaagKastlerNet

end HaagKastlerCurved
end AQFT
end Hilbert6
