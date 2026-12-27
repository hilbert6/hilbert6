/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.AQFT.HaagKastlerCurved.NetRepresentation
import Hilbert6.Operators.Modular.Passive

/-!
# Exact Bisognano–Wichmann in curved spacetime, up to scale

Let `(π, Ω, V)` be a representation of a curved net covariant for a one-parameter subgroup `φ` of
the isometries (`NetRepresentation.IsFlowCovariant`), and `W` a region with `φ_t W = W`. If `Ω` is
cyclic and separating for `R(W)`, `(R(W), Ω, V)` is infinitesimally passive, `Ω` is the unique
invariant vector of `V`, and `R(W)` is not finite (`Hilbert6.Modular.IsNotFinite`), then there is
`β > 0` with `Δ_W^{it} = V(-βt)`, and `ω_Ω` is KMS at `β` for the flow `Ad V`
(`NetRepresentation.IsFlowCovariant.exactBisognanoWichmann`). The value of `β` is not determined.

The operator-algebraic part involves no spacetime: a von Neumann algebra with a proper isometry
excludes both the trivial flow and the trace at `β = 0` in the theorem of Pusz and Woronowicz
(`Hilbert6.Modular.exists_pos_modularUnitaryGroup_eq_of_isNotFinite`).

## Notation

* `conj[V] a` is `V a V⁻¹` for a unitary `V`, as in `Hilbert6.Operators.Modular.Passive`.
* For the binders `hM hΩ C hC` in scope, `Δit[τ]` is `Δ^{iτ}`.
-/

open scoped InnerProductSpace Pointwise

/-- The conjugate `V a V⁻¹` of a bounded operator `a` by a unitary `V`. -/
local notation "conj[" V "] " a =>
  ContinuousLinearMap.comp (LinearIsometry.toContinuousLinearMap
    (LinearIsometryEquiv.toLinearIsometry V))
    (ContinuousLinearMap.comp a (LinearIsometry.toContinuousLinearMap
      (LinearIsometryEquiv.toLinearIsometry (LinearIsometryEquiv.symm V))))

set_option hygiene false in
/-- `Δ^{iτ}`, for the binders `hM hΩ C hC` in scope. -/
local notation "Δit[" τ "]" => Hilbert6.Modular.modularUnitaryGroup hM hΩ C hC τ

namespace Hilbert6.Modular

open Hilbert6.Spectral.Stone (IsOneParameterUnitaryGroup IsStronglyContinuous)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Von Neumann algebras that are not finite -/

/-- A set `M` of bounded operators, read as a von Neumann algebra, is *not finite* if it contains
a proper isometry: some `v ∈ M` with `v* v = 1` and `v v* ≠ 1`.

A von Neumann algebra is finite when every isometry in it is unitary, so this is the negation of
finiteness. It holds for `B(H)` with `H` infinite-dimensional and for every properly infinite
algebra, in particular every type III algebra; it fails for `ℂ1` and for every algebra with a
faithful tracial vector state (`isometry_unitary_of_vectorState_mul_comm`). No type classification
is used.

Blueprint: def:not-finite-von-neumann-algebra -/
def IsNotFinite (M : Set (H →L[ℂ] H)) : Prop :=
  ∃ v ∈ M, star v * v = 1 ∧ v * star v ≠ 1

/-- The defect of an isometry in a vector state: if `v* v = 1`, then
`‖(1 - v v*) Ω‖² = ⟪Ω, v* v Ω⟫ - ⟪Ω, v v* Ω⟫`.

Blueprint: lmm:isometry-defect-vector-state -/
theorem norm_one_sub_mul_star_apply_sq {v : H →L[ℂ] H} (hv : star v * v = 1) (Ω : H) :
    ((‖(1 - v * star v) Ω‖ ^ 2 : ℝ) : ℂ) =
      ⟪Ω, (star v * v) Ω⟫_ℂ - ⟪Ω, (v * star v) Ω⟫_ℂ := by
  have hp : star (1 - v * star v) * (1 - v * star v) = 1 - v * star v := by
    rw [star_sub, star_one, star_mul, star_star, sub_mul, mul_sub, mul_sub, one_mul, one_mul,
      mul_one, mul_assoc, ← mul_assoc (star v), hv, one_mul]
    abel
  calc ((‖(1 - v * star v) Ω‖ ^ 2 : ℝ) : ℂ)
      = ⟪(1 - v * star v) Ω, (1 - v * star v) Ω⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    _ = ⟪Ω, (star (1 - v * star v) * (1 - v * star v)) Ω⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint]
        exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = _ := by rw [hp, hv]; simp [inner_sub_right]

/-- A faithful tracial vector state forces finiteness: if `A` is a unital `*`-subalgebra of
`B(H)`, `Ω` is separating for `A` and `⟪Ω, xy Ω⟫ = ⟪Ω, yx Ω⟫` for all `x, y ∈ A`, then every
isometry in `A` is unitary, so `A` is not *not finite*. Only the unital `*`-subalgebra structure
is used (`v* ∈ A` and `1 - v v* ∈ A`); a von Neumann algebra `M` enters as its modular algebra.

Blueprint: lmm:tracial-vector-state-finite -/
theorem isometry_unitary_of_vectorState_mul_comm {A : StarSubalgebra ℂ (H →L[ℂ] H)} {Ω : H}
    (hΩ : IsSeparatingVector (A : Set (H →L[ℂ] H)) Ω)
    (htr : ∀ x ∈ A, ∀ y ∈ A, ⟪Ω, (x * y) Ω⟫_ℂ = ⟪Ω, (y * x) Ω⟫_ℂ) :
    (∀ v ∈ A, star v * v = 1 → v * star v = 1) ∧ ¬ IsNotFinite (A : Set (H →L[ℂ] H)) := by
  have h1 : ∀ v ∈ A, star v * v = 1 → v * star v = 1 := by
    intro v hvA hv
    have h0 := norm_one_sub_mul_star_apply_sq hv Ω
    rw [htr _ (star_mem hvA) _ hvA, sub_self] at h0
    have h0' : (1 - v * star v) Ω = 0 :=
      norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by exact_mod_cast h0))
    exact (sub_eq_zero.mp (hΩ _ (sub_mem (one_mem _) (mul_mem hvA (star_mem hvA))) h0')).symm
  exact ⟨h1, fun ⟨v, hvA, hv, hv'⟩ => hv' (h1 v hvA hv)⟩

/-- On `ℂΩ` every isometry is unitary: if every vector is a scalar multiple of `Ω`, then every
bounded `v` with `v* v = 1` has `v v* = 1`.

Blueprint: lmm:scalar-space-isometry-unitary -/
theorem mul_star_eq_one_of_forall_eq_smul {Ω : H} (h : ∀ ψ : H, ∃ c : ℂ, ψ = c • Ω)
    {v : H →L[ℂ] H} (hv : star v * v = 1) : v * star v = 1 := by
  obtain ⟨a, ha⟩ := h (v Ω)
  obtain ⟨b, hb⟩ := h (star v Ω)
  have hΩ' : (v * star v) Ω = Ω := by
    have h1 : star v (v Ω) = Ω := congrArg (· Ω) hv
    change v (star v Ω) = Ω
    rw [ha, map_smul, hb, smul_smul] at h1
    rwa [hb, map_smul, ha, smul_smul, mul_comm]
  ext ψ
  obtain ⟨c, rfl⟩ := h ψ
  simp [hΩ']

/-- A proper isometry excludes the trivial flow: if `v` is a proper isometry on `H` and `Ω` is
the unique invariant vector of a unitary family `V`, then `V(t) ≠ 1` for some `t`.

Blueprint: lmm:not-finite-flow-nontrivial -/
theorem exists_ne_refl_of_isUniqueInvariantVector {v : H →L[ℂ] H} (hv : star v * v = 1)
    (hv' : v * star v ≠ 1) {V : ℝ → (H ≃ₗᵢ[ℂ] H)} {Ω : H}
    (hU : IsUniqueInvariantVector V Ω) :
    ∃ t : ℝ, V t ≠ LinearIsometryEquiv.refl ℂ H := by
  by_contra hne
  push Not at hne
  exact hv' (mul_star_eq_one_of_forall_eq_smul (fun ψ => hU ψ fun t => by rw [hne t]; rfl) hv)

/-- A not finite algebra excludes a trivial modular group: if `Ω` is a cyclic and separating unit
vector for the von Neumann algebra `M` and `M` is not finite, then `Δ^{iτ} ≠ 1` for some `τ`; in
particular, for every unitary family `V` with `V(0) = 1`, `Δ^{iτ} = V(-0 · τ)` fails for some `τ`.

Blueprint: lmm:not-finite-modular-nontrivial -/
theorem exists_modularUnitaryGroup_ne_of_isNotFinite {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1) (hnf : IsNotFinite M) :
    (∃ τ : ℝ, Δit[τ] ≠ LinearIsometryEquiv.refl ℂ H) ∧
      ∀ V : ℝ → (H ≃ₗᵢ[ℂ] H), V 0 = LinearIsometryEquiv.refl ℂ H →
        ∃ τ : ℝ, Δit[τ] ≠ V (-(0 * τ)) := by
  have h1 : ∃ τ : ℝ, Δit[τ] ≠ LinearIsometryEquiv.refl ℂ H := by
    by_contra hne
    push Not at hne
    refine (isometry_unitary_of_vectorState_mul_comm (A := modularAlgebra M) ?_
      (fun x hx y hy => vectorState_mul_comm_of_modularUnitaryGroup_eq_refl hM hΩ C hC hΩ1 hne
        ⟨x, hx⟩ ⟨y, hy⟩)).2 ?_ <;> rw [coe_modularAlgebra hM]
    exacts [(isSeparatingVector_of_isCyclicSeparatingVector hΩ).1, hnf]
  exact ⟨h1, fun V hV0 => by simpa [hV0] using h1⟩

/-- **Passivity and a not finite algebra give a positive temperature.** Let `Ω` be a cyclic and
separating unit vector for the von Neumann algebra `M`, and `V` a strongly continuous
one-parameter unitary group with `V(t) M V(t)⁻¹ = M` and `V(t) Ω = Ω`. If `(M, Ω, V)` is
infinitesimally passive, `Ω` is the unique invariant vector of `V`, and `M` is not finite, then
there is `β > 0` with `Δ^{iτ} = V(-βτ)` for every `τ`, and the vector state `ω_Ω` on the modular
algebra is KMS at inverse temperature `β` for the flow `α_t = Ad V(t)`.

Blueprint: prpstn:passive-not-finite-kms -/
theorem exists_pos_modularUnitaryGroup_eq_of_isNotFinite {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1) {V : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hV : IsOneParameterUnitaryGroup V) (hVc : IsStronglyContinuous V)
    (hVM : ∀ t, (fun a => conj[V t] a) '' M = M) (hVΩ : ∀ t, V t Ω = Ω)
    (hP : IsInfinitesimallyPassive M Ω V) (hU : IsUniqueInvariantVector V Ω)
    (hnf : IsNotFinite M) :
    ∃ β : ℝ, 0 < β ∧ (∀ τ : ℝ, Δit[τ] = V (-(β * τ))) ∧
      Hilbert6.AQFT.IsKMSState (implementedFlow hM hVM) β
        (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1) := by
  obtain ⟨v, -, hv, hv'⟩ := id hnf
  rcases eq_refl_or_modularUnitaryGroup_eq_of_isInfinitesimallyPassive hM hΩ C hC hΩ1 hV hVc hVM
    hVΩ hP hU with h | ⟨β, hβ, hline⟩
  · obtain ⟨t, ht⟩ := exists_ne_refl_of_isUniqueInvariantVector hv hv' hU
    exact absurd (h t) ht
  rcases hβ.eq_or_lt with rfl | hβ
  · obtain ⟨τ, hτ⟩ := (exists_modularUnitaryGroup_ne_of_isNotFinite hM hΩ C hC hΩ1 hnf).2 V
      (LinearIsometryEquiv.ext hV.map_zero)
    exact absurd (hline τ) hτ
  exact ⟨β, hβ, hline, isKMSState_implementedFlow_of_modularUnitaryGroup_eq hM hΩ C hC hΩ1 hV hVM
    hβ hline⟩

end Hilbert6.Modular

namespace Hilbert6
namespace AQFT
namespace HaagKastlerCurved
namespace HaagKastlerNet
namespace NetRepresentation

open Hilbert6.Modular

variable {M : LorentzianSpacetime} {N : HaagKastlerNet M}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {π : N.NetRepresentation H}

/-- **Exact Bisognano–Wichmann in curved spacetime, up to scale.** Let `φ` be a one-parameter
subgroup of the isometries, `(π, Ω, V)` a representation of the net covariant for `φ` with
`‖Ω‖ = 1`, and `W` a region with `φ_t W = W` for every `t`. If `Ω` is cyclic and separating for
`R(W)`, `(R(W), Ω, V)` is infinitesimally passive, `Ω` is the unique invariant vector of `V`, and
`R(W)` is not finite, then there is `β > 0` such that the modular unitary group of `(R(W), Ω)` is
`Δ_W^{it} = V(-βt)` for every `t`, and the vector state `ω_Ω` on the modular algebra of `R(W)` is
KMS at inverse temperature `β` for the implemented flow `α_t = Ad V(t)`.

The group laws `_hφ0` and `_hφ` make `φ` a one-parameter subgroup, the reading of `φ` as a Killing
flow; the proof uses about `φ` only `φ_t W = W` and the covariance clause of `h`, so they are not
used. The modular objects are formed with a reference conjugation `C`, on which `Δ_W^{it}` does not
depend.

**Extension:** Pusz–Woronowicz's Theorem 1.3, applied to the Killing flow on `R(W)`, assumes
passivity of `ω_Ω` (their Definition 1.1); here only its second-order consequence (P) for the flow
is assumed (`IsInfinitesimallyPassive`). That passivity implies (P) is their Theorem 2.1 and
expansion (3.1)–(3.4) in their norm-continuous setting, which is not formalized.

Blueprint: thrm:exact-bw-curved -/
@[nolint unusedArguments]
theorem IsFlowCovariant.exactBisognanoWichmann {φ : ℝ → M.Isom} (_hφ0 : φ 0 = 1)
    (_hφ : ∀ s t : ℝ, φ (s + t) = φ s * φ t) {Ω : H} {V : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (h : π.IsFlowCovariant φ Ω V) (hΩ1 : ‖Ω‖ = 1) {W : Set M.Carrier}
    (hW : ∀ t : ℝ, φ t • W = W) (hΩ : IsCyclicSeparatingVector (π.regionVonNeumann W) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x)
    (hP : IsInfinitesimallyPassive (π.regionVonNeumann W) Ω V)
    (hU : IsUniqueInvariantVector V Ω) (hnf : IsNotFinite (π.regionVonNeumann W)) :
    ∃ β : ℝ, 0 < β ∧
      (∀ t : ℝ, modularUnitaryGroup (π.regionVonNeumann_isVonNeumannSet W).2 hΩ C hC t =
        V (-(β * t))) ∧
      Hilbert6.AQFT.IsKMSState
        (implementedFlow (π.regionVonNeumann_isVonNeumannSet W).2
          (π.regionVonNeumann_flow_invariant φ V h.covariant hW).2) β
        (Hilbert6.GNS.vectorState (modularAlgebra (π.regionVonNeumann W)) Ω hΩ1) := by
  exact exists_pos_modularUnitaryGroup_eq_of_isNotFinite _ hΩ C hC hΩ1
    h.isOneParameterUnitaryGroup h.isStronglyContinuous _ h.invariant hP hU hnf

end NetRepresentation
end HaagKastlerNet
end HaagKastlerCurved
end AQFT
end Hilbert6
