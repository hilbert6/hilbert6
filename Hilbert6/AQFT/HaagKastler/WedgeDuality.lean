/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.AQFT.HaagKastler.ExactBisognanoWichmann
import Hilbert6.Operators.Modular.InvariantSubalgebra

/-!
# Wedge duality

For a covariant vacuum representation `(π, Ω, U)` in which `Ω` is cyclic and separating for
`R(W_R)` and modular covariance (MC) for the right wedge holds (`IsWedgeModularCovariant`), the
algebras of the right and left wedges are each other's commutants,
`R(W_R)' = R(W_L)` (`HaagKastlerNet.IsCovariantVacuumRep.wedgeDuality`) and `R(W_L)' = R(W_R)`
(`HaagKastlerNet.IsCovariantVacuumRep.wedgeDuality_left`), and the same holds for every wedge
`g W_R` and its opposite wedge `g W_L` (`HaagKastlerNet.IsCovariantVacuumRep.wedgeDuality_smul`).
Exact Bisognano–Wichmann implies (MC), so wedge duality also holds under the passivity hypotheses
of `HaagKastlerNet.IsCovariantVacuumRep.exactBisognanoWichmann`
(`HaagKastlerNet.IsCovariantVacuumRep.wedgeDuality_of_isWedgePassive`). Weak additivity is not
assumed.

The proof applies Takesaki's theorem for an invariant subalgebra with a cyclic vector
(`Hilbert6.Modular.eq_of_modularUnitaryGroup_invariant`) to `M = R(W_R)'` and `N = R(W_L)`.

Conventions:
* `V T V⁻¹` for a unitary `V` and a bounded operator `T` is written `conj[V] T` (local notation),
  and `V M V⁻¹` for a set `M` of bounded operators is `(fun a => conj[V] a) '' M`, as in
  `Hilbert6.AQFT.HaagKastler.CovariantVacuum`.
* For the binders `N π hΩ C hC` in scope, `ΔR[t]` is the unitary `Δ_{W_R}^{it}`, `Δ[t]` the same
  operator as a bounded operator, and `ΔM[t]` is the modular unitary group `Δ_{M}^{it}` of
  `M = R(W_R)'` as a bounded operator. `Δ^{it} T Δ^{-it}` is written `Δ[t] ∘L T ∘L Δ[-t]`, as in
  `Hilbert6.Modular.tomita_theorem`.
-/

open scoped InnerProductSpace

/-- The conjugate `V a V⁻¹` of a bounded operator `a` by a unitary `V`. -/
local notation "conj[" V "] " a =>
  ContinuousLinearMap.comp (LinearIsometry.toContinuousLinearMap
    (LinearIsometryEquiv.toLinearIsometry V))
    (ContinuousLinearMap.comp a (LinearIsometry.toContinuousLinearMap
      (LinearIsometryEquiv.toLinearIsometry (LinearIsometryEquiv.symm V))))

namespace Hilbert6
namespace AQFT
namespace HaagKastler

open scoped Pointwise
open Hilbert6.Modular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace HaagKastlerNet

variable {N : HaagKastlerNet} {π : N.quasilocal.carrier →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H}
  {U : InhomogeneousLorentzGroup → (H ≃ₗᵢ[ℂ] H)}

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
/-- `Δ_M^{it}` for `M = R(W_R)'` as a bounded operator, for the binders `N π hΩ C hC` in scope. -/
local notation "ΔM[" t "]" =>
  (modularUnitaryGroup
    (isCyclicSeparatingVector_centralizer (N.regionVonNeumann_isVonNeumannSet π rightWedge).2
      hΩ).1
    (isCyclicSeparatingVector_centralizer (N.regionVonNeumann_isVonNeumannSet π rightWedge).2
      hΩ).2 C hC t).toLinearIsometry.toContinuousLinearMap

/-! ### Cyclicity for the left wedge -/

/-- **Covariance transports cyclicity.** In a covariant vacuum representation,
`R(g O)Ω = U(g)(R(O)Ω)` for every `g` and every `O ⊆ ℝ⁴`; in particular, if `R(O)Ω` is dense,
so is `R(g O)Ω`.

Blueprint: lmm:region-cyclic-covariance -/
theorem IsCovariantVacuumRep.image_vacuum_regionVonNeumann_smul
    (h : N.IsCovariantVacuumRep π Ω U) (g : InhomogeneousLorentzGroup)
    (O : Set StandardMinkowskiSpacetime.Carrier) :
    (fun T => T Ω) '' N.regionVonNeumann π (g • O) =
        U g '' ((fun T => T Ω) '' N.regionVonNeumann π O) ∧
      (Dense ((fun T => T Ω) '' N.regionVonNeumann π O) →
        Dense ((fun T => T Ω) '' N.regionVonNeumann π (g • O))) := by
  have himg : (fun T => T Ω) '' N.regionVonNeumann π (g • O) =
      U g '' ((fun T => T Ω) '' N.regionVonNeumann π O) := by
    rw [← h.conj_image_regionVonNeumann g O, Set.image_image, Set.image_image]
    refine Set.image_congr fun a _ => ?_
    simp [(U g).symm_apply_eq.2 (h.invariant g).symm]
  exact ⟨himg, fun hd => himg ▸ (U g).surjective.denseRange.dense_image (U g).continuous hd⟩

/-- In a covariant vacuum representation, if `R(W_R)Ω` is dense, then `R(W_L)Ω` is dense.

Blueprint: lmm:left-wedge-cyclic -/
theorem IsCovariantVacuumRep.dense_leftWedge_of_dense_rightWedge
    (h : N.IsCovariantVacuumRep π Ω U)
    (hR : Dense ((fun T => T Ω) '' N.regionVonNeumann π rightWedge)) :
    Dense ((fun T => T Ω) '' N.regionVonNeumann π leftWedge) := by
  obtain ⟨r, hr⟩ := leftWedge_isWedge.2.1
  exact hr ▸ (h.image_vacuum_regionVonNeumann_smul r rightWedge).2 hR

/-! ### Unitaries moving the local algebras -/

/-- A unitary `X` with `X R(B) X⁻¹ = R(g B)` for every diamond `B` moves the generating sets:
`X S(O) X⁻¹ = S(g O)` for every `O ⊆ ℝ⁴`.

Blueprint: lmm:unitary-moves-generating-sets -/
theorem conj_image_regionGeneratingSet_smul_of_conj_image_localVonNeumann
    (π : N.quasilocal.carrier →⋆ₐ[ℂ] (H →L[ℂ] H)) (g : InhomogeneousLorentzGroup)
    (X : H ≃ₗᵢ[ℂ] H)
    (hX : ∀ (B : Set StandardMinkowskiSpacetime.Carrier) (hB : IsAlexandrovBasisSet B),
      (fun a => conj[X] a) '' N.localVonNeumann π hB =
        N.localVonNeumann π (isAlexandrovBasisSet_smul g hB))
    (O : Set StandardMinkowskiSpacetime.Carrier) :
    (fun a => conj[X] a) '' N.regionGeneratingSet π O = N.regionGeneratingSet π (g • O) := by
  rw [← N.regionGeneratingSet_smul π g O, regionGeneratingSet]
  simp only [Set.image_iUnion]
  exact Set.iUnion_congr fun B => Set.iUnion_congr fun hB => Set.iUnion_congr fun _ => hX B hB

/-- A unitary `X` with `X R(B) X⁻¹ = R(g B)` for every diamond `B` moves the region algebras:
`X R(O) X⁻¹ = R(g O)` for every `O ⊆ ℝ⁴`.

Blueprint: lmm:unitary-moves-region-algebras -/
theorem conj_image_regionVonNeumann_smul_of_conj_image_localVonNeumann
    (π : N.quasilocal.carrier →⋆ₐ[ℂ] (H →L[ℂ] H)) (g : InhomogeneousLorentzGroup)
    (X : H ≃ₗᵢ[ℂ] H)
    (hX : ∀ (B : Set StandardMinkowskiSpacetime.Carrier) (hB : IsAlexandrovBasisSet B),
      (fun a => conj[X] a) '' N.localVonNeumann π hB =
        N.localVonNeumann π (isAlexandrovBasisSet_smul g hB))
    (O : Set StandardMinkowskiSpacetime.Carrier) :
    (fun a => conj[X] a) '' N.regionVonNeumann π O = N.regionVonNeumann π (g • O) := by
  have hfun : (fun a => conj[X] a) = Hilbert6.lieConj X := by
    funext a; ext x; simp
  rw [regionVonNeumann, regionVonNeumann,
    ← conj_image_regionGeneratingSet_smul_of_conj_image_localVonNeumann π g X hX O, hfun,
    (Hilbert6.lieConj X).image_centralizer_centralizer]

/-! ### Invariance of the left wedge under the modular group -/

/-- **Under (MC) the modular group moves the region algebras as the boosts do.** If `Ω` is cyclic
and separating for `R(W_R)` and `(π, Ω)` satisfies (MC) for `C`, then
`Δ^{it} R(O) Δ^{-it} = R(b(-2πt) O)` for every real `t` and every `O ⊆ ℝ⁴`, with `Δ^{it}` the
modular unitary group of `(R(W_R), Ω)` formed with `C`; in particular
`Δ^{it} R(W_L) Δ^{-it} = R(W_L)`.

Blueprint: lmm:modular-covariance-regions -/
theorem IsWedgeModularCovariant.modularUnitaryGroup_conj_image_regionVonNeumann
    {hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω}
    {C : H ≃ₗᵢ⋆[ℂ] H} {hC : ∀ x, C (C x) = x} (hMC : N.IsWedgeModularCovariant π hΩ C hC) :
    (∀ (t : ℝ) (O : Set StandardMinkowskiSpacetime.Carrier),
      (fun x => Δ[t] ∘L x ∘L Δ[-t]) '' N.regionVonNeumann π O =
        N.regionVonNeumann π (wedgeBoost (-(2 * Real.pi * t)) • O)) ∧
      ∀ t : ℝ, (fun x => Δ[t] ∘L x ∘L Δ[-t]) '' N.regionVonNeumann π leftWedge =
        N.regionVonNeumann π leftWedge := by
  have hO : ∀ (t : ℝ) (O : Set StandardMinkowskiSpacetime.Carrier),
      (fun x => Δ[t] ∘L x ∘L Δ[-t]) '' N.regionVonNeumann π O =
        N.regionVonNeumann π (wedgeBoost (-(2 * Real.pi * t)) • O) := fun t O => by
    rw [← ((modularUnitaryGroup_properties _ hΩ C hC).2.2 t).2]
    exact conj_image_regionVonNeumann_smul_of_conj_image_localVonNeumann π _ _ (hMC t) O
  exact ⟨hO, fun t => by rw [hO, (wedgeBoost_smul_wedge _).2]⟩

/-- **`R(W_L)` is invariant under the modular group of `R(W_R)'`.** If `Ω` is cyclic and
separating for `R(W_R)` and `(π, Ω)` satisfies (MC) for `C`, then
`Δ_M^{it} R(W_L) Δ_M^{-it} = R(W_L)` for every real `t`, with `Δ_M^{it}` the modular unitary
group of `(M, Ω)`, `M = R(W_R)'`, formed with `C`.

Blueprint: lmm:wedge-commutant-modular-invariance -/
theorem IsWedgeModularCovariant.centralizer_modularUnitaryGroup_conj_image_leftWedge
    {hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω}
    {C : H ≃ₗᵢ⋆[ℂ] H} {hC : ∀ x, C (C x) = x} (hMC : N.IsWedgeModularCovariant π hΩ C hC)
    (t : ℝ) :
    (fun x => ΔM[t] ∘L x ∘L ΔM[-t]) '' N.regionVonNeumann π leftWedge =
      N.regionVonNeumann π leftWedge := by
  have hM := (commutant_modularUnitaryGroup
    (N.regionVonNeumann_isVonNeumannSet π rightWedge).2 hΩ C hC).2.1
  have h := hMC.modularUnitaryGroup_conj_image_regionVonNeumann.2 (-t)
  rw [neg_neg] at h
  rw [hM, hM, neg_neg]
  exact h

/-! ### Wedge duality from modular covariance -/

/-- **Wedge duality.** Let `(π, Ω, U)` be a covariant vacuum representation with `Ω` cyclic and
separating for `R(W_R)`, and assume that, for an antiunitary involution `C`, `(π, Ω)` satisfies
modular covariance for the right wedge (MC) with the modular unitary group of `(R(W_R), Ω)`
formed with `C`. Then `R(W_R)' = R(W_L)`.

Blueprint: thrm:wedge-duality -/
theorem IsCovariantVacuumRep.wedgeDuality (h : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x) (hMC : N.IsWedgeModularCovariant π hΩ C hC) :
    Set.centralizer (N.regionVonNeumann π rightWedge) = N.regionVonNeumann π leftWedge := by
  have hc := isCyclicSeparatingVector_centralizer
    (N.regionVonNeumann_isVonNeumannSet π rightWedge).2 hΩ
  refine (eq_of_modularUnitaryGroup_invariant hc.1 hc.2 C hC
    (N.regionVonNeumann_isVonNeumannSet π leftWedge).2 ?_ ?_ ?_).symm
  · simpa only [one_smul] using ((N.regionVonNeumann_oppositeWedge_subset_centralizer π).1 1).2
  · exact h.dense_leftWedge_of_dense_rightWedge hΩ.1
  · intro t x hx
    rw [← hMC.centralizer_modularUnitaryGroup_conj_image_leftWedge t]
    exact Set.mem_image_of_mem _ hx

/-- **Wedge duality for the left wedge.** Under the hypotheses of
`IsCovariantVacuumRep.wedgeDuality`, `R(W_L)' = R(W_R)`.

Blueprint: crllr:wedge-duality-left -/
theorem IsCovariantVacuumRep.wedgeDuality_left (h : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x) (hMC : N.IsWedgeModularCovariant π hΩ C hC) :
    Set.centralizer (N.regionVonNeumann π leftWedge) = N.regionVonNeumann π rightWedge := by
  rw [← h.wedgeDuality hΩ C hC hMC, (N.regionVonNeumann_isVonNeumannSet π rightWedge).2.2]

/-- **Wedge duality for every wedge.** Under the hypotheses of
`IsCovariantVacuumRep.wedgeDuality`, `R(g W_R)' = R(g W_L)` and `R(g W_L)' = R(g W_R)` for every
`g` in the inhomogeneous Lorentz group.

Blueprint: crllr:wedge-duality-all-wedges -/
theorem IsCovariantVacuumRep.wedgeDuality_smul (h : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x) (hMC : N.IsWedgeModularCovariant π hΩ C hC)
    (g : InhomogeneousLorentzGroup) :
    Set.centralizer (N.regionVonNeumann π (g • rightWedge)) =
        N.regionVonNeumann π (g • leftWedge) ∧
      Set.centralizer (N.regionVonNeumann π (g • leftWedge)) =
        N.regionVonNeumann π (g • rightWedge) := by
  have hφ : ∀ O, Hilbert6.lieConj (U g) '' N.regionVonNeumann π O = N.regionVonNeumann π (g • O) :=
    fun O => by
      have hfun : (fun a => conj[U g] a) = Hilbert6.lieConj (U g) := by funext a; ext x; simp
      rw [← hfun]; exact h.conj_image_regionVonNeumann g O
  refine ⟨?_, ?_⟩
  · rw [← hφ, ← hφ, ← MulEquiv.image_centralizer, h.wedgeDuality hΩ C hC hMC]
  · rw [← hφ, ← hφ, ← MulEquiv.image_centralizer, h.wedgeDuality_left hΩ C hC hMC]

/-! ### Wedge duality from passivity -/

/-- **Exact Bisognano–Wichmann implies (MC).** Let `(π, Ω, U)` be a covariant vacuum
representation with `Ω` cyclic and separating for `R(W_R)`, and `C` an antiunitary involution. If
the modular unitary group of `(R(W_R), Ω)` formed with `C` is `Δ^{it} = U(b(-2πt))` for every
real `t`, then `(π, Ω)` satisfies (MC) for `C`.

Blueprint: lmm:exact-bw-modular-covariance -/
theorem IsCovariantVacuumRep.isWedgeModularCovariant_of_modularUnitaryGroup_eq
    (h : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x)
    (hBW : ∀ t : ℝ, ΔR[t] = U (wedgeBoost (-(2 * Real.pi * t)))) :
    N.IsWedgeModularCovariant π hΩ C hC := by
  intro t B hB
  have hfun : (fun a => conj[U (wedgeBoost (-(2 * Real.pi * t)))] a) =
      Hilbert6.lieConj (U (wedgeBoost (-(2 * Real.pi * t)))) := by
    funext a; ext x; simp
  rw [hBW t, hfun]
  exact lieConj_image_localVonNeumann N π _ _ hB (h.covariant _)

/-- **Wedge duality from passivity.** Let `(π, Ω, U)` be a covariant vacuum representation with
`Ω` cyclic and separating for `R(W_R)` and `‖Ω‖ = 1`, with a unique vacuum and passive for the
right wedge. Then `R(g W_R)' = R(g W_L)` and `R(g W_L)' = R(g W_R)` for every `g` in the
inhomogeneous Lorentz group; in particular `R(W_R)' = R(W_L)` and `R(W_L)' = R(W_R)`.

The hypotheses are those of `IsCovariantVacuumRep.exactBisognanoWichmann` without the
antiunitary involution, which the proof fixes as a reference conjugation.

Blueprint: crllr:wedge-duality-passivity -/
theorem IsCovariantVacuumRep.wedgeDuality_of_isWedgePassive (h : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω) (hΩ1 : ‖Ω‖ = 1)
    (hvac : HasUniqueVacuum U Ω) (hP : N.IsWedgePassive π Ω U) :
    (∀ g : InhomogeneousLorentzGroup,
      Set.centralizer (N.regionVonNeumann π (g • rightWedge)) =
          N.regionVonNeumann π (g • leftWedge) ∧
        Set.centralizer (N.regionVonNeumann π (g • leftWedge)) =
          N.regionVonNeumann π (g • rightWedge)) ∧
      Set.centralizer (N.regionVonNeumann π rightWedge) = N.regionVonNeumann π leftWedge ∧
      Set.centralizer (N.regionVonNeumann π leftWedge) = N.regionVonNeumann π rightWedge := by
  obtain ⟨_, b, _⟩ := exists_hilbertBasis ℂ H
  have hC := (referenceConjugation_properties b).1
  have hall := h.wedgeDuality_smul hΩ _ hC (h.isWedgeModularCovariant_of_modularUnitaryGroup_eq hΩ
    _ hC (h.exactBisognanoWichmann hΩ _ hC hΩ1 hvac hP).1)
  simpa only [one_smul] using And.intro hall (hall 1)

end HaagKastlerNet

end HaagKastler
end AQFT
end Hilbert6
