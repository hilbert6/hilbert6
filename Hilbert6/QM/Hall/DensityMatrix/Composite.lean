/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.QM.Hall.DensityMatrix.Dynamics
import Hilbert6.Spectral.Stone.TensorSum

/-!
# Composite systems in Hall's density-matrix axioms

This file states Hall's Axioms 9 and 10 for composite systems (Section 19.5 of Hall,
*Quantum Theory for Mathematicians*, GTM 267) in the state form of the density-matrix axioms,
together with the reduced states of a state on H₁ ⊗̂ H₂ (Theorem 19.13 and formulas (19.6),
(19.7) in state form) and the reduced dynamics of a non-interacting composite.

## Main definitions

* `ExpectationFamily.transport` (`lmm:transport-expectation-family`): the transport
  Φ^W(T) = Φ(W⁻¹TW) of a state along a linear isometric equivalence W.
* `HallComposite` (`def:hall-composite`): a Hall density-matrix system on K together with
  Axiom 9, a linear isometric equivalence `iso : K ≃ₗᵢ[ℂ] H₁ ⊗̂ H₂` (`def:hall-axiom-9`).
* `HallComposite.IsNoninteracting` (`def:hall-axiom-10`): Axiom 10, the Hamiltonian of the
  composite is the generator of t ↦ W⁻¹(e^{itĤ₁} ⊗ e^{itĤ₂})W.
* `ExpectationFamily.reduced₁`, `ExpectationFamily.reduced₂` (`lmm:hall-reduced-state`): the
  reduced states Φ⁽¹⁾(A) = Φ(A ⊗ I) and Φ⁽²⁾(B) = Φ(I ⊗ B).

## Main statements

* `existsUnique_reduced` (`thrm:hall-19.13`), `reduced_eq_of_product`
  (`crllr:hall-reduced-state-product`).
* `hasSum_reduced₁_rankOne`, `hasSum_reduced₂_rankOne` (`thrm:reduced-state-basis-sum`).
* `HallComposite.IsNoninteracting.reduced₁_evolution`,
  `HallComposite.IsNoninteracting.reduced₂_evolution`
  (`thrm:hall-noninteracting-reduced-evolution`).
-/

namespace Hilbert6
namespace QM
namespace Hall
namespace DensityMatrix

open scoped InnerProductSpace ComplexOrder Topology Hilbert6
open Filter Spectral Spectral.Unbounded Spectral.Stone

variable {H₁ H₂ K L : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [TopologicalSpace.SeparableSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [TopologicalSpace.SeparableSpace H₂]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [TopologicalSpace.SeparableSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [TopologicalSpace.SeparableSpace L]

/-! ### Transport along a unitary -/

namespace ExpectationFamily

/--
The transported functional T ↦ Φ(W⁻¹TW) on the bounded operators of L, as a complex-linear map,
for a state Φ on K and a linear isometric equivalence W : K → L.

Blueprint: lmm:transport-expectation-family
-/
noncomputable def transportLinearMap (Φ : ExpectationFamily K) (W : K ≃ₗᵢ[ℂ] L) :
    (L →L[ℂ] L) →ₗ[ℂ] ℂ :=
  Φ.toLinearMap ∘ₗ
    { toFun := fun T => ((W.symm : L ≃L[ℂ] K) : L →L[ℂ] K) ∘L T ∘L ((W : K ≃L[ℂ] L) : K →L[ℂ] L)
      map_add' := fun T T' => by
        simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      map_smul' := fun c T => by
        simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
          RingHom.id_apply] }

omit [CompleteSpace L] [TopologicalSpace.SeparableSpace L] in
/--
The transported functional is normalised: Φ(W⁻¹𝟙W) = 1.

Blueprint: lmm:transport-expectation-family
-/
theorem transportLinearMap_map_one (Φ : ExpectationFamily K) (W : K ≃ₗᵢ[ℂ] L) :
    transportLinearMap Φ W 1 = 1 := by
  have h : ((W.symm : L ≃L[ℂ] K) : L →L[ℂ] K) ∘L (1 : L →L[ℂ] L) ∘L
      ((W : K ≃L[ℂ] L) : K →L[ℂ] L) = 1 := by
    ext x; simp
  change Φ.toLinearMap (((W.symm : L ≃L[ℂ] K) : L →L[ℂ] K) ∘L (1 : L →L[ℂ] L) ∘L
      ((W : K ≃L[ℂ] L) : K →L[ℂ] L)) = 1
  rw [h]; exact Φ.map_one

omit [TopologicalSpace.SeparableSpace L] in
/--
The transported functional is non-negative on non-negative operators.

Blueprint: lmm:transport-expectation-family
-/
theorem transportLinearMap_nonneg (Φ : ExpectationFamily K) (W : K ≃ₗᵢ[ℂ] L) (T : L →L[ℂ] L)
    (hT : 0 ≤ T) : 0 ≤ transportLinearMap Φ W T := by
  refine Φ.nonneg _ ?_
  have h := (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).adjoint_conj
    ((W : K ≃L[ℂ] L) : K →L[ℂ] L)
  rw [W.adjoint_eq_symm] at h
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr h

omit [CompleteSpace L] [TopologicalSpace.SeparableSpace L] in
/--
The transported functional is strongly sequentially continuous.

Blueprint: lmm:transport-expectation-family
-/
theorem transportLinearMap_tendsto (Φ : ExpectationFamily K) (W : K ≃ₗᵢ[ℂ] L)
    (T : ℕ → L →L[ℂ] L) (T₀ : L →L[ℂ] L)
    (hT : ∀ χ : L, Tendsto (fun n => T n χ) atTop (𝓝 (T₀ χ))) :
    Tendsto (fun n => transportLinearMap Φ W (T n)) atTop (𝓝 (transportLinearMap Φ W T₀)) := by
  exact Φ.tendsto _ _ fun χ =>
    ((W.symm : L ≃L[ℂ] K) : L →L[ℂ] K).continuous.continuousAt.tendsto.comp (hT (W χ))

/--
The transport Φ^W(T) = Φ(W⁻¹TW) of a state Φ on K along a linear isometric equivalence
W : K → L, a family of expectation values on L. Its values are `transport_apply`.

Blueprint: lmm:transport-expectation-family
-/
noncomputable def transport (Φ : ExpectationFamily K) (W : K ≃ₗᵢ[ℂ] L) :
    ExpectationFamily L where
  toLinearMap := transportLinearMap Φ W
  map_one := transportLinearMap_map_one Φ W
  nonneg := transportLinearMap_nonneg Φ W
  tendsto := transportLinearMap_tendsto Φ W

/--
The values of the transported state: Φ^W(T) = Φ(W⁻¹TW).

Blueprint: lmm:transport-expectation-family
-/
theorem transport_apply (Φ : ExpectationFamily K) (W : K ≃ₗᵢ[ℂ] L) (T : L →L[ℂ] L) :
    Φ.transport W T =
      Φ (((W.symm : L ≃L[ℂ] K) : L →L[ℂ] K) ∘L T ∘L ((W : K ≃L[ℂ] L) : K →L[ℂ] L)) :=
  rfl

end ExpectationFamily

omit [CompleteSpace K] [TopologicalSpace.SeparableSpace K] [CompleteSpace L]
  [TopologicalSpace.SeparableSpace L] in
/--
Transporting a one-parameter unitary group U on L along a linear isometric equivalence
W : K → L gives a one-parameter unitary group V(t) = W⁻¹U(t)W on K.

Blueprint: lmm:transport-unitary-group
-/
theorem isOneParameterUnitaryGroup_transport {U : ℝ → (L ≃ₗᵢ[ℂ] L)}
    (hU : IsOneParameterUnitaryGroup U) (W : K ≃ₗᵢ[ℂ] L) :
    IsOneParameterUnitaryGroup fun t => W.trans ((U t).trans W.symm) :=
  ⟨fun ψ => by simp [hU.map_zero], fun s t ψ => by simp [hU.map_add]⟩

omit [CompleteSpace K] [TopologicalSpace.SeparableSpace K] [CompleteSpace L]
  [TopologicalSpace.SeparableSpace L] in
/--
Transporting a strongly continuous family U on L along a linear isometric equivalence
W : K → L gives a strongly continuous family V(t) = W⁻¹U(t)W on K.

Blueprint: lmm:transport-unitary-group
-/
theorem isStronglyContinuous_transport {U : ℝ → (L ≃ₗᵢ[ℂ] L)} (hU : IsStronglyContinuous U)
    (W : K ≃ₗᵢ[ℂ] L) : IsStronglyContinuous fun t => W.trans ((U t).trans W.symm) :=
  fun ψ => W.symm.continuous.comp (hU (W ψ))

/-! ### Axioms 9 and 10 -/

/--
A composite of the Hall density-matrix systems S₁ on H₁ and S₂ on H₂, on the separable Hilbert
space K: a Hall density-matrix system on K together with Hall's Axiom 9, a tensor-product
identification W : K → H₁ ⊗̂ H₂.

The subsystems enter only as parameters: the structure places no condition relating the system
on K to S₁ and S₂ beyond Axiom 9. The states of the subsystems, for a state Φ of the composite,
are the reduced states of the transport of Φ along W (`ExpectationFamily.transport`,
`ExpectationFamily.reduced₁`, `ExpectationFamily.reduced₂`).

Blueprint: def:hall-composite
-/
structure HallComposite (S₁ : HallDensityMatrix H₁) (S₂ : HallDensityMatrix H₂) (K : Type*)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] where
  /-- The Hall density-matrix system S on the Hilbert space K of the composite. -/
  system : HallDensityMatrix K
  /--
  Axiom 9 of the composite: the Hilbert space K of a composite system is H₁ ⊗̂ H₂, up to
  unitary equivalence, through the linear isometric equivalence W : K → H₁ ⊗̂ H₂.

  Blueprint: def:hall-axiom-9
  -/
  iso : K ≃ₗᵢ[ℂ] H₁ ⊗̂ H₂

namespace HallComposite

variable {S₁ : HallDensityMatrix H₁} {S₂ : HallDensityMatrix H₂}

/--
Hall's Axiom 10 for a composite C: the composite is non-interacting, its Hamiltonian Ĥ being the
infinitesimal generator of the transported group t ↦ W⁻¹(e^{itĤ₁} ⊗ e^{itĤ₂})W, that is, Hall's
Ĥ₁ ⊗ I + I ⊗ Ĥ₂ carried to K by W. The equality is one of unbounded operators and includes
equality of domains. An interacting composite is a composite that does not satisfy this
predicate.

Blueprint: def:hall-axiom-10
-/
structure IsNoninteracting (C : HallComposite S₁ S₂ K) : Prop where
  /-- Axiom 10 of the composite: Ĥ is the generator of t ↦ W⁻¹(e^{itĤ₁} ⊗ e^{itĤ₂})W. -/
  hamiltonian_eq : C.system.hamiltonian = generator fun t =>
    C.iso.trans
      ((tensorExpGroup S₁.hamiltonian_isSelfAdjoint S₂.hamiltonian_isSelfAdjoint t).trans
        C.iso.symm)

/--
Axiom 10 in terms of the evolution groups: a composite is non-interacting if and only if
e^{itĤ} = W⁻¹(e^{itĤ₁} ⊗ e^{itĤ₂})W for every real t.

Blueprint: lmm:hall-axiom-10-evolution
-/
theorem isNoninteracting_iff (C : HallComposite S₁ S₂ K) :
    C.IsNoninteracting ↔ ∀ t : ℝ,
      expUnitary C.system.hamiltonian_isSelfAdjoint t =
        C.iso.trans
          ((tensorExpGroup S₁.hamiltonian_isSelfAdjoint S₂.hamiltonian_isSelfAdjoint t).trans
            C.iso.symm) := by
  have hV := isOneParameterUnitaryGroup_transport
    (isOneParameterUnitaryGroup_tensorExpGroup S₁.hamiltonian_isSelfAdjoint
      S₂.hamiltonian_isSelfAdjoint) C.iso
  have hcV := isStronglyContinuous_transport
    (isStronglyContinuous_tensorExpGroup S₁.hamiltonian_isSelfAdjoint
      S₂.hamiltonian_isSelfAdjoint) C.iso
  constructor
  · intro hC t
    obtain ⟨hA, -, hVt, -⟩ := stone hV hcV
    have hcongr : ∀ {A B : K →ₗ.[ℂ] K} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B), A = B →
        expUnitary hA = expUnitary hB := by
      rintro A B hA hB rfl; rfl
    exact (congrFun (hcongr _ hA hC.hamiltonian_eq) t).trans (hVt t).symm
  · intro h
    refine ⟨?_⟩
    rw [← funext h]
    exact (generator_expUnitary C.system.hamiltonian_isSelfAdjoint).2.2.symm

/--
Conjugation by the evolution of a non-interacting composite: with
U(t) = e^{itĤ₁} ⊗ e^{itĤ₂}, e^{itĤ}(W⁻¹TW)e^{−itĤ} = W⁻¹(U(t) T U(−t))W for every bounded
operator T on H₁ ⊗̂ H₂.

Blueprint: lmm:hall-noninteracting-conj
-/
theorem IsNoninteracting.expUnitary_conj {C : HallComposite S₁ S₂ K} (hC : C.IsNoninteracting)
    (t : ℝ) (T : H₁ ⊗̂ H₂ →L[ℂ] H₁ ⊗̂ H₂) :
    ((expUnitary C.system.hamiltonian_isSelfAdjoint t : K ≃L[ℂ] K) : K →L[ℂ] K) ∘L
        (((C.iso.symm : H₁ ⊗̂ H₂ ≃L[ℂ] K) : H₁ ⊗̂ H₂ →L[ℂ] K) ∘L T ∘L
          ((C.iso : K ≃L[ℂ] H₁ ⊗̂ H₂) : K →L[ℂ] H₁ ⊗̂ H₂)) ∘L
        ((expUnitary C.system.hamiltonian_isSelfAdjoint (-t) : K ≃L[ℂ] K) : K →L[ℂ] K) =
      ((C.iso.symm : H₁ ⊗̂ H₂ ≃L[ℂ] K) : H₁ ⊗̂ H₂ →L[ℂ] K) ∘L
        (((tensorExpGroup S₁.hamiltonian_isSelfAdjoint S₂.hamiltonian_isSelfAdjoint t :
              H₁ ⊗̂ H₂ ≃L[ℂ] H₁ ⊗̂ H₂) : H₁ ⊗̂ H₂ →L[ℂ] H₁ ⊗̂ H₂) ∘L T ∘L
          ((tensorExpGroup S₁.hamiltonian_isSelfAdjoint S₂.hamiltonian_isSelfAdjoint (-t) :
              H₁ ⊗̂ H₂ ≃L[ℂ] H₁ ⊗̂ H₂) : H₁ ⊗̂ H₂ →L[ℂ] H₁ ⊗̂ H₂)) ∘L
        ((C.iso : K ≃L[ℂ] H₁ ⊗̂ H₂) : K →L[ℂ] H₁ ⊗̂ H₂) := by
  have h := (isNoninteracting_iff C).mp hC
  ext ψ
  simp [h t, h (-t)]

end HallComposite

/-! ### Reduced states -/

namespace ExpectationFamily

/--
The functional A ↦ Φ(A ⊗ I) on the bounded operators of H₁, as a complex-linear map.

Blueprint: lmm:hall-reduced-state
-/
noncomputable def reduced₁LinearMap (Φ : ExpectationFamily (H₁ ⊗̂ H₂)) :
    (H₁ →L[ℂ] H₁) →ₗ[ℂ] ℂ :=
  Φ.toLinearMap ∘ₗ
    { toFun := fun A => HilbertTensor.map A (1 : H₂ →L[ℂ] H₂)
      map_add' := fun A A' => HilbertTensor.map_add_left A A' 1
      map_smul' := fun c A => HilbertTensor.map_smul_left c A 1 }

/--
The functional B ↦ Φ(I ⊗ B) on the bounded operators of H₂, as a complex-linear map.

Blueprint: lmm:hall-reduced-state
-/
noncomputable def reduced₂LinearMap (Φ : ExpectationFamily (H₁ ⊗̂ H₂)) :
    (H₂ →L[ℂ] H₂) →ₗ[ℂ] ℂ :=
  Φ.toLinearMap ∘ₗ
    { toFun := fun B => HilbertTensor.map (1 : H₁ →L[ℂ] H₁) B
      map_add' := fun B B' => HilbertTensor.map_add_right 1 B B'
      map_smul' := fun c B => HilbertTensor.map_smul_right c 1 B }

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/--
The first reduced functional is normalised: Φ(𝟙 ⊗ 𝟙) = 1.

Blueprint: lmm:hall-reduced-state
-/
theorem reduced₁LinearMap_map_one (Φ : ExpectationFamily (H₁ ⊗̂ H₂)) :
    reduced₁LinearMap Φ 1 = 1 :=
  (congrArg Φ.toLinearMap HilbertTensor.map_one_one).trans Φ.map_one

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/--
The second reduced functional is normalised: Φ(𝟙 ⊗ 𝟙) = 1.

Blueprint: lmm:hall-reduced-state
-/
theorem reduced₂LinearMap_map_one (Φ : ExpectationFamily (H₁ ⊗̂ H₂)) :
    reduced₂LinearMap Φ 1 = 1 :=
  (congrArg Φ.toLinearMap HilbertTensor.map_one_one).trans Φ.map_one

/--
The first reduced functional is non-negative on non-negative operators.

Blueprint: lmm:hall-reduced-state
-/
theorem reduced₁LinearMap_nonneg (Φ : ExpectationFamily (H₁ ⊗̂ H₂)) (A : H₁ →L[ℂ] H₁)
    (hA : 0 ≤ A) : 0 ≤ reduced₁LinearMap Φ A :=
  Φ.nonneg _ (HilbertTensor.map_one_nonneg hA)

/--
The second reduced functional is non-negative on non-negative operators.

Blueprint: lmm:hall-reduced-state
-/
theorem reduced₂LinearMap_nonneg (Φ : ExpectationFamily (H₁ ⊗̂ H₂)) (B : H₂ →L[ℂ] H₂)
    (hB : 0 ≤ B) : 0 ≤ reduced₂LinearMap Φ B :=
  Φ.nonneg _ (HilbertTensor.one_map_nonneg hB)

omit [CompleteSpace H₂] in
/--
The first reduced functional is strongly sequentially continuous.

Blueprint: lmm:hall-reduced-state
-/
theorem reduced₁LinearMap_tendsto (Φ : ExpectationFamily (H₁ ⊗̂ H₂)) (A : ℕ → H₁ →L[ℂ] H₁)
    (A₀ : H₁ →L[ℂ] H₁) (hA : ∀ ψ : H₁, Tendsto (fun n => A n ψ) atTop (𝓝 (A₀ ψ))) :
    Tendsto (fun n => reduced₁LinearMap Φ (A n)) atTop (𝓝 (reduced₁LinearMap Φ A₀)) :=
  Φ.tendsto _ _ (HilbertTensor.tendsto_map_one hA)

omit [CompleteSpace H₁] in
/--
The second reduced functional is strongly sequentially continuous.

Blueprint: lmm:hall-reduced-state
-/
theorem reduced₂LinearMap_tendsto (Φ : ExpectationFamily (H₁ ⊗̂ H₂)) (B : ℕ → H₂ →L[ℂ] H₂)
    (B₀ : H₂ →L[ℂ] H₂) (hB : ∀ ψ : H₂, Tendsto (fun n => B n ψ) atTop (𝓝 (B₀ ψ))) :
    Tendsto (fun n => reduced₂LinearMap Φ (B n)) atTop (𝓝 (reduced₂LinearMap Φ B₀)) :=
  Φ.tendsto _ _ (HilbertTensor.tendsto_one_map hB)

/--
The reduced state Φ⁽¹⁾(A) = Φ(A ⊗ I) of a state Φ on H₁ ⊗̂ H₂, a family of expectation values
on H₁: the state of the first subsystem. Its values are `reduced₁_apply`.

Blueprint: lmm:hall-reduced-state
-/
noncomputable def reduced₁ (Φ : ExpectationFamily (H₁ ⊗̂ H₂)) : ExpectationFamily H₁ where
  toLinearMap := reduced₁LinearMap Φ
  map_one := reduced₁LinearMap_map_one Φ
  nonneg := reduced₁LinearMap_nonneg Φ
  tendsto := reduced₁LinearMap_tendsto Φ

/--
The reduced state Φ⁽²⁾(B) = Φ(I ⊗ B) of a state Φ on H₁ ⊗̂ H₂, a family of expectation values
on H₂: the state of the second subsystem. Its values are `reduced₂_apply`.

Blueprint: lmm:hall-reduced-state
-/
noncomputable def reduced₂ (Φ : ExpectationFamily (H₁ ⊗̂ H₂)) : ExpectationFamily H₂ where
  toLinearMap := reduced₂LinearMap Φ
  map_one := reduced₂LinearMap_map_one Φ
  nonneg := reduced₂LinearMap_nonneg Φ
  tendsto := reduced₂LinearMap_tendsto Φ

/--
The values of the first reduced state: Φ⁽¹⁾(A) = Φ(A ⊗ I).

Blueprint: lmm:hall-reduced-state
-/
theorem reduced₁_apply (Φ : ExpectationFamily (H₁ ⊗̂ H₂)) (A : H₁ →L[ℂ] H₁) :
    Φ.reduced₁ A = Φ (HilbertTensor.map A (1 : H₂ →L[ℂ] H₂)) :=
  rfl

/--
The values of the second reduced state: Φ⁽²⁾(B) = Φ(I ⊗ B).

Blueprint: lmm:hall-reduced-state
-/
theorem reduced₂_apply (Φ : ExpectationFamily (H₁ ⊗̂ H₂)) (B : H₂ →L[ℂ] H₂) :
    Φ.reduced₂ B = Φ (HilbertTensor.map (1 : H₁ →L[ℂ] H₁) B) :=
  rfl

end ExpectationFamily

/--
Hall's Theorem 19.13 in state form: for a state Φ on H₁ ⊗̂ H₂ there is a unique state Φ⁽¹⁾ on
H₁ with Φ⁽¹⁾(A) = Φ(A ⊗ I) for every bounded A, and a unique state Φ⁽²⁾ on H₂ with
Φ⁽²⁾(B) = Φ(I ⊗ B) for every bounded B.

**Restriction:** Hall's Theorem 19.13 gives the reduced density matrix ρ⁽¹⁾, the partial trace of
ρ; the intended form identifies Φ⁽¹⁾ with A ↦ trace(ρ⁽¹⁾A), and is waiting on a theory of
trace-class operators (Hall's Theorem 19.9).

Blueprint: thrm:hall-19.13
-/
theorem existsUnique_reduced (Φ : ExpectationFamily (H₁ ⊗̂ H₂)) :
    (∃! Φ₁ : ExpectationFamily H₁, ∀ A : H₁ →L[ℂ] H₁,
        Φ₁ A = Φ (HilbertTensor.map A (1 : H₂ →L[ℂ] H₂))) ∧
      ∃! Φ₂ : ExpectationFamily H₂, ∀ B : H₂ →L[ℂ] H₂,
        Φ₂ B = Φ (HilbertTensor.map (1 : H₁ →L[ℂ] H₁) B) :=
  ⟨⟨Φ.reduced₁, Φ.reduced₁_apply, fun _ h => ExpectationFamily.ext fun A => h A⟩,
    ⟨Φ.reduced₂, Φ.reduced₂_apply, fun _ h => ExpectationFamily.ext fun B => h B⟩⟩

/--
The reduced states of a product state: if Φ(A ⊗ B) = Φ₁(A)Φ₂(B) for all bounded A and B, then
Φ⁽¹⁾ = Φ₁ and Φ⁽²⁾ = Φ₂. This is Hall's remark that ρ⁽¹⁾ = ρ₁ and ρ⁽²⁾ = ρ₂ for
ρ = ρ₁ ⊗ ρ₂, with the product property as a hypothesis on Φ.

Blueprint: crllr:hall-reduced-state-product
-/
theorem reduced_eq_of_product (Φ : ExpectationFamily (H₁ ⊗̂ H₂)) (Φ₁ : ExpectationFamily H₁)
    (Φ₂ : ExpectationFamily H₂)
    (h : ∀ (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂), Φ (HilbertTensor.map A B) = Φ₁ A * Φ₂ B) :
    Φ.reduced₁ = Φ₁ ∧ Φ.reduced₂ = Φ₂ := by
  have h₁ : Φ₁ 1 = 1 := Φ₁.map_one
  have h₂ : Φ₂ 1 = 1 := Φ₂.map_one
  exact ⟨ExpectationFamily.ext fun A => by rw [Φ.reduced₁_apply, h, h₂, mul_one],
    ExpectationFamily.ext fun B => by rw [Φ.reduced₂_apply, h, h₁, one_mul]⟩

/-! ### Hall's formulas (19.6) and (19.7) -/

omit [CompleteSpace H₁] [TopologicalSpace.SeparableSpace H₁] [CompleteSpace H₂]
  [TopologicalSpace.SeparableSpace H₂] in
/--
The tensor product of rank-one operators is rank-one:
|ψ⟩⟨φ| ⊗ |χ⟩⟨χ'| = |ψ ⊗ χ⟩⟨φ ⊗ χ'|.

Blueprint: lmm:rank-one-tensor
-/
theorem map_rankOne_rankOne (ψ φ : H₁) (χ χ' : H₂) :
    HilbertTensor.map (InnerProductSpace.rankOne ℂ ψ φ) (InnerProductSpace.rankOne ℂ χ χ') =
      InnerProductSpace.rankOne ℂ (HilbertTensor.tmul ψ χ) (HilbertTensor.tmul φ χ') := by
  refine HilbertTensor.ext_tmul fun a b => ?_
  simp only [HilbertTensor.map_tmul, InnerProductSpace.rankOne_apply, HilbertTensor.inner_tmul]
  simp only [← HilbertTensor.tmulL_apply, map_smul, smul_apply, smul_smul, mul_comm]

omit [CompleteSpace L] [TopologicalSpace.SeparableSpace L] in
/--
The partial sums P_s = ∑_{k ∈ s} |f_k⟩⟨f_k| of a Hilbert basis converge strongly to the
identity along the finite subsets s of the index type.

Blueprint: lmm:hilbert-basis-partial-sums
-/
theorem tendsto_sum_rankOne_hilbertBasis {ι : Type*} (f : HilbertBasis ι ℂ L) (χ : L) :
    Tendsto (fun s : Finset ι => (∑ k ∈ s, InnerProductSpace.rankOne ℂ (f k) (f k)) χ) atTop
      (𝓝 χ) := by
  simp only [FunLike.coe_sum, Finset.sum_apply, InnerProductSpace.rankOne_apply,
    ← f.repr_apply_apply]
  exact f.hasSum_repr χ

omit [CompleteSpace H₁] [TopologicalSpace.SeparableSpace H₁] [CompleteSpace H₂]
  [TopologicalSpace.SeparableSpace H₂] in
/--
The partial-trace sums over a Hilbert basis {f_k} of H₂ as products:
∑_{k ∈ s} |ψ ⊗ f_k⟩⟨φ ⊗ f_k| = (|ψ⟩⟨φ| ⊗ I)(I ⊗ P_s).

Blueprint: lmm:partial-trace-operator-identity
-/
theorem sum_rankOne_tmul_right {ι : Type*} (ψ φ : H₁) (f : HilbertBasis ι ℂ H₂)
    (s : Finset ι) :
    ∑ k ∈ s, InnerProductSpace.rankOne ℂ (HilbertTensor.tmul ψ (f k))
        (HilbertTensor.tmul φ (f k)) =
      HilbertTensor.map (InnerProductSpace.rankOne ℂ ψ φ) (1 : H₂ →L[ℂ] H₂) *
        HilbertTensor.map (1 : H₁ →L[ℂ] H₁) (∑ k ∈ s, InnerProductSpace.rankOne ℂ (f k) (f k)) := by
  rw [HilbertTensor.map_mul_map, mul_one, one_mul, ← HilbertTensor.sum_map_right]
  simp only [map_rankOne_rankOne]

omit [CompleteSpace H₁] [TopologicalSpace.SeparableSpace H₁] [CompleteSpace H₂]
  [TopologicalSpace.SeparableSpace H₂] in
/--
The partial-trace sums over a Hilbert basis {e_j} of H₁ as products:
∑_{j ∈ s} |e_j ⊗ ψ⟩⟨e_j ⊗ φ| = (P_s ⊗ I)(I ⊗ |ψ⟩⟨φ|).

Blueprint: lmm:partial-trace-operator-identity
-/
theorem sum_rankOne_tmul_left {ι : Type*} (ψ φ : H₂) (e : HilbertBasis ι ℂ H₁)
    (s : Finset ι) :
    ∑ j ∈ s, InnerProductSpace.rankOne ℂ (HilbertTensor.tmul (e j) ψ)
        (HilbertTensor.tmul (e j) φ) =
      HilbertTensor.map (∑ j ∈ s, InnerProductSpace.rankOne ℂ (e j) (e j)) (1 : H₂ →L[ℂ] H₂) *
        HilbertTensor.map (1 : H₁ →L[ℂ] H₁) (InnerProductSpace.rankOne ℂ ψ φ) := by
  rw [HilbertTensor.map_mul_map, mul_one, one_mul, ← HilbertTensor.sum_map_left]
  simp only [map_rankOne_rankOne]

omit [CompleteSpace H₁] [TopologicalSpace.SeparableSpace H₁] [TopologicalSpace.SeparableSpace H₂] in
/--
The partial-trace sums over a Hilbert basis {f_k} of H₂ converge strongly to |ψ⟩⟨φ| ⊗ I along
every sequence of finite sets s_n → atTop.

Blueprint: lmm:partial-trace-operator-sums
-/
theorem tendsto_sum_rankOne_tmul_right {ι : Type*} (ψ φ : H₁) (f : HilbertBasis ι ℂ H₂)
    {s : ℕ → Finset ι} (hs : Tendsto s atTop atTop) (x : H₁ ⊗̂ H₂) :
    Tendsto (fun n => (∑ k ∈ s n, InnerProductSpace.rankOne ℂ (HilbertTensor.tmul ψ (f k))
        (HilbertTensor.tmul φ (f k))) x) atTop
      (𝓝 (HilbertTensor.map (InnerProductSpace.rankOne ℂ ψ φ) (1 : H₂ →L[ℂ] H₂) x)) := by
  simp_rw [sum_rankOne_tmul_right, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have h := HilbertTensor.tendsto_one_map (H₁ := H₁) (B₀ := 1)
    (fun y => (tendsto_sum_rankOne_hilbertBasis f y).comp hs) x
  rw [HilbertTensor.map_one_one] at h
  exact ((HilbertTensor.map (InnerProductSpace.rankOne ℂ ψ φ) 1).continuous.tendsto _).comp h

omit [TopologicalSpace.SeparableSpace H₁] [CompleteSpace H₂] [TopologicalSpace.SeparableSpace H₂] in
/--
The partial-trace sums over a Hilbert basis {e_j} of H₁ converge strongly to I ⊗ |ψ⟩⟨φ| along
every sequence of finite sets s_n → atTop.

Blueprint: lmm:partial-trace-operator-sums
-/
theorem tendsto_sum_rankOne_tmul_left {ι : Type*} (ψ φ : H₂) (e : HilbertBasis ι ℂ H₁)
    {s : ℕ → Finset ι} (hs : Tendsto s atTop atTop) (x : H₁ ⊗̂ H₂) :
    Tendsto (fun n => (∑ j ∈ s n, InnerProductSpace.rankOne ℂ (HilbertTensor.tmul (e j) ψ)
        (HilbertTensor.tmul (e j) φ)) x) atTop
      (𝓝 (HilbertTensor.map (1 : H₁ →L[ℂ] H₁) (InnerProductSpace.rankOne ℂ ψ φ) x)) := by
  simp_rw [sum_rankOne_tmul_left, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have h := HilbertTensor.tendsto_map_one (H₂ := H₂) (A₀ := 1)
    (fun y => (tendsto_sum_rankOne_hilbertBasis e y).comp hs)
    (HilbertTensor.map (1 : H₁ →L[ℂ] H₁) (InnerProductSpace.rankOne ℂ ψ φ) x)
  rwa [HilbertTensor.map_one_one] at h

/--
Hall's formula (19.6) in state form: for ψ, φ ∈ H₁ and a Hilbert basis {f_k} of H₂ indexed by a
countable type, Φ⁽¹⁾(|ψ⟩⟨φ|) = ∑_k Φ(|ψ ⊗ f_k⟩⟨φ ⊗ f_k|), the series converging
unconditionally.

Blueprint: thrm:reduced-state-basis-sum
-/
theorem hasSum_reduced₁_rankOne {ι : Type*} [Countable ι] (Φ : ExpectationFamily (H₁ ⊗̂ H₂))
    (ψ φ : H₁) (f : HilbertBasis ι ℂ H₂) :
    HasSum (fun k => Φ (InnerProductSpace.rankOne ℂ (HilbertTensor.tmul ψ (f k))
        (HilbertTensor.tmul φ (f k))))
      (Φ.reduced₁ (InnerProductSpace.rankOne ℂ ψ φ)) := by
  refine tendsto_iff_seq_tendsto.2 fun s hs => ?_
  simp_rw [Function.comp_def, ← map_sum]
  exact Φ.tendsto _ _ (tendsto_sum_rankOne_tmul_right ψ φ f hs)

/--
Hall's formula (19.7) in state form: for ψ, φ ∈ H₂ and a Hilbert basis {e_j} of H₁ indexed by a
countable type, Φ⁽²⁾(|ψ⟩⟨φ|) = ∑_j Φ(|e_j ⊗ ψ⟩⟨e_j ⊗ φ|), the series converging
unconditionally.

Blueprint: thrm:reduced-state-basis-sum
-/
theorem hasSum_reduced₂_rankOne {ι : Type*} [Countable ι] (Φ : ExpectationFamily (H₁ ⊗̂ H₂))
    (ψ φ : H₂) (e : HilbertBasis ι ℂ H₁) :
    HasSum (fun j => Φ (InnerProductSpace.rankOne ℂ (HilbertTensor.tmul (e j) ψ)
        (HilbertTensor.tmul (e j) φ)))
      (Φ.reduced₂ (InnerProductSpace.rankOne ℂ ψ φ)) := by
  refine tendsto_iff_seq_tendsto.2 fun s hs => ?_
  simp_rw [Function.comp_def, ← map_sum]
  exact Φ.tendsto _ _ (tendsto_sum_rankOne_tmul_left ψ φ e hs)

/-! ### Dynamics of a non-interacting composite -/

section TensorExpGroup

variable {A : H₁ →ₗ.[ℂ] H₁} {B : H₂ →ₗ.[ℂ] H₂}

omit [TopologicalSpace.SeparableSpace H₁] [TopologicalSpace.SeparableSpace H₂] in
/--
Conjugating A' ⊗ I by the tensor product group U_{A,B}(t) = e^{itA} ⊗ e^{itB}:
U_{A,B}(t)(A' ⊗ I)U_{A,B}(−t) = e^{itA}A'e^{−itA} ⊗ I.

Blueprint: lmm:tensor-exp-group-conj
-/
theorem tensorExpGroup_conj_map_one (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (A' : H₁ →L[ℂ] H₁) (t : ℝ) :
    ((tensorExpGroup hA hB t : H₁ ⊗̂ H₂ ≃L[ℂ] H₁ ⊗̂ H₂) : H₁ ⊗̂ H₂ →L[ℂ] H₁ ⊗̂ H₂) ∘L
        HilbertTensor.map A' (1 : H₂ →L[ℂ] H₂) ∘L
        ((tensorExpGroup hA hB (-t) : H₁ ⊗̂ H₂ ≃L[ℂ] H₁ ⊗̂ H₂) : H₁ ⊗̂ H₂ →L[ℂ] H₁ ⊗̂ H₂) =
      HilbertTensor.map
        (((expUnitary hA t : H₁ ≃L[ℂ] H₁) : H₁ →L[ℂ] H₁) ∘L A' ∘L
          ((expUnitary hA (-t) : H₁ ≃L[ℂ] H₁) : H₁ →L[ℂ] H₁))
        (1 : H₂ →L[ℂ] H₂) := by
  have h := isOneParameterUnitaryGroup_expUnitary hB
  refine HilbertTensor.ext_tmul fun φ ψ => ?_
  simp [tensorExpGroup, HilbertTensor.coe_mapLIE, HilbertTensor.map_tmul, ← h.map_add, h.map_zero]

omit [TopologicalSpace.SeparableSpace H₁] [TopologicalSpace.SeparableSpace H₂] in
/--
Conjugating I ⊗ B' by the tensor product group U_{A,B}(t) = e^{itA} ⊗ e^{itB}:
U_{A,B}(t)(I ⊗ B')U_{A,B}(−t) = I ⊗ e^{itB}B'e^{−itB}.

Blueprint: lmm:tensor-exp-group-conj
-/
theorem tensorExpGroup_conj_one_map (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (B' : H₂ →L[ℂ] H₂) (t : ℝ) :
    ((tensorExpGroup hA hB t : H₁ ⊗̂ H₂ ≃L[ℂ] H₁ ⊗̂ H₂) : H₁ ⊗̂ H₂ →L[ℂ] H₁ ⊗̂ H₂) ∘L
        HilbertTensor.map (1 : H₁ →L[ℂ] H₁) B' ∘L
        ((tensorExpGroup hA hB (-t) : H₁ ⊗̂ H₂ ≃L[ℂ] H₁ ⊗̂ H₂) : H₁ ⊗̂ H₂ →L[ℂ] H₁ ⊗̂ H₂) =
      HilbertTensor.map (1 : H₁ →L[ℂ] H₁)
        (((expUnitary hB t : H₂ ≃L[ℂ] H₂) : H₂ →L[ℂ] H₂) ∘L B' ∘L
          ((expUnitary hB (-t) : H₂ ≃L[ℂ] H₂) : H₂ →L[ℂ] H₂)) := by
  have h := isOneParameterUnitaryGroup_expUnitary hA
  refine HilbertTensor.ext_tmul fun φ ψ => ?_
  simp [tensorExpGroup, HilbertTensor.coe_mapLIE, HilbertTensor.map_tmul, ← h.map_add, h.map_zero]

end TensorExpGroup

namespace HallComposite

variable {S₁ : HallDensityMatrix H₁} {S₂ : HallDensityMatrix H₂}

/--
Reduced dynamics of a non-interacting composite, first subsystem: for a state Φ of the
composite and every real t, ((S.Φ_t)^W)⁽¹⁾ = S₁.((Φ^W)⁽¹⁾)_t. The first subsystem evolves by its
own Hamiltonian Ĥ₁.

Blueprint: thrm:hall-noninteracting-reduced-evolution
-/
theorem IsNoninteracting.reduced₁_evolution {C : HallComposite S₁ S₂ K}
    (hC : C.IsNoninteracting) (Φ : ExpectationFamily K) (t : ℝ) :
    ((C.system.evolution t Φ).transport C.iso).reduced₁ =
      S₁.evolution t (Φ.transport C.iso).reduced₁ := by
  ext A
  rw [ExpectationFamily.reduced₁_apply, ExpectationFamily.transport_apply,
    C.system.evolution_apply, hC.expUnitary_conj, tensorExpGroup_conj_map_one,
    S₁.evolution_apply, ExpectationFamily.reduced₁_apply, ExpectationFamily.transport_apply]

/--
Reduced dynamics of a non-interacting composite, second subsystem: for a state Φ of the
composite and every real t, ((S.Φ_t)^W)⁽²⁾ = S₂.((Φ^W)⁽²⁾)_t. The second subsystem evolves by its
own Hamiltonian Ĥ₂.

Blueprint: thrm:hall-noninteracting-reduced-evolution
-/
theorem IsNoninteracting.reduced₂_evolution {C : HallComposite S₁ S₂ K}
    (hC : C.IsNoninteracting) (Φ : ExpectationFamily K) (t : ℝ) :
    ((C.system.evolution t Φ).transport C.iso).reduced₂ =
      S₂.evolution t (Φ.transport C.iso).reduced₂ := by
  ext B
  rw [ExpectationFamily.reduced₂_apply, ExpectationFamily.transport_apply,
    C.system.evolution_apply, hC.expUnitary_conj, tensorExpGroup_conj_one_map,
    S₂.evolution_apply, ExpectationFamily.reduced₂_apply, ExpectationFamily.transport_apply]

end HallComposite

end DensityMatrix
end Hall
end QM
end Hilbert6
