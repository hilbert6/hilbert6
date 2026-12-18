/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.QM.Hall.DensityMatrix.Axioms

/-!
# Dynamics in Hall's density-matrix axioms

This file derives the consequences of Axiom 8 of Section 19.4 of Hall, *Quantum Theory for
Mathematicians* (GTM 267), in state form with ℏ = 1: the evolved state Φ_t is Φ conjugated by
the unitary U(t) = e^{itĤ}, the evolution is a one-parameter group, and Hall's differential form
(19.3), dρ/dt = −(1/i)[ρ, Ĥ], holds in the state form d/dt Φ_t(A) = Φ_t(i[Ĥ, A]) for bounded A
whose commutator with Ĥ extends to a bounded operator.

## Main definitions

* `CommutatorHypothesis`: A maps Dom(Ĥ) into Dom(Ĥ), and i[Ĥ, A] on Dom(Ĥ) extends to the
  bounded operator C.
* `heisenbergQuotient`: the difference quotient D_h = (U(h) A U(−h) − A)/h.

## Main statements

* `HallDensityMatrix.evolution_eq` (`lmm:hall-evolution-eq`).
* `HallDensityMatrix.evolution_zero`, `HallDensityMatrix.evolution_evolution`
  (`thrm:hall-evolution-group`).
* `HallDensityMatrix.hasDerivAt_evolution_apply` (`thrm:hall-19.3-state-form`): Hall's
  equation (19.3) in state form.

## Implementation notes

The lemmas about U(t) alone are stated for an arbitrary self-adjoint operator `Hm` with proof
`hH`; they apply to a Hall density-matrix system S through `S.hamiltonian_isSelfAdjoint`. The
bounded operator U(t) is written `((expUnitary hH t : H ≃L[ℂ] H) : H →L[ℂ] H)`, as in
`HallDensityMatrix.evolution_apply`.
-/

namespace Hilbert6
namespace QM
namespace Hall
namespace DensityMatrix

open scoped InnerProductSpace Topology
open Filter MeasureTheory Spectral Spectral.Unbounded Spectral.Stone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-! ### The unitary group and the evolved state -/

omit [TopologicalSpace.SeparableSpace H] in
/--
For a self-adjoint Ĥ and t ∈ ℝ, U(t) = e^{itĤ} is a unitary bounded operator.

Blueprint: lmm:hall-unitary-adjoint
-/
theorem expUnitary_mem_unitary {Hm : H →ₗ.[ℂ] H} (hH : IsSelfAdjoint Hm) (t : ℝ) :
    ((expUnitary hH t : H ≃L[ℂ] H) : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H) :=
  (Unitary.linearIsometryEquiv.symm (expUnitary hH t)).2

omit [TopologicalSpace.SeparableSpace H] in
/--
For a self-adjoint Ĥ and t ∈ ℝ, the adjoint of U(t) = e^{itĤ} is U(−t).

Blueprint: lmm:hall-unitary-adjoint
-/
theorem adjoint_expUnitary {Hm : H →ₗ.[ℂ] H} (hH : IsSelfAdjoint Hm) (t : ℝ) :
    ContinuousLinearMap.adjoint ((expUnitary hH t : H ≃L[ℂ] H) : H →L[ℂ] H) =
      ((expUnitary hH (-t) : H ≃L[ℂ] H) : H →L[ℂ] H) := by
  have hU := isOneParameterUnitaryGroup_expUnitary hH
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
  have h := (hU.map_add (-t) t y).symm
  rw [neg_add_cancel, hU.map_zero] at h
  change ⟪expUnitary hH (-t) x, y⟫_ℂ = ⟪x, expUnitary hH t y⟫_ℂ
  rw [← (expUnitary hH (-t)).inner_map_map x (expUnitary hH t y), h]

namespace HallDensityMatrix

/--
The evolved state Φ_t of Axiom 8 is the state A ↦ Φ(U(t) A U(t)*) of Φ conjugated by the
unitary U(t) = e^{itĤ}.

Blueprint: lmm:hall-evolution-eq
-/
theorem evolution_eq (S : HallDensityMatrix H) (t : ℝ) (Φ : ExpectationFamily H) :
    S.evolution t Φ =
      Φ.conjugate ((expUnitary S.hamiltonian_isSelfAdjoint t : H ≃L[ℂ] H) : H →L[ℂ] H)
        (expUnitary_mem_unitary S.hamiltonian_isSelfAdjoint t) := by
  ext A
  rw [S.evolution_apply, ExpectationFamily.conjugate_apply, adjoint_expUnitary]

/--
The evolution at time 0 is the identity: Φ_0 = Φ.

Blueprint: thrm:hall-evolution-group
-/
theorem evolution_zero (S : HallDensityMatrix H) (Φ : ExpectationFamily H) :
    S.evolution 0 Φ = Φ := by
  have hU := isOneParameterUnitaryGroup_expUnitary S.hamiltonian_isSelfAdjoint
  refine ExpectationFamily.ext fun A => ?_
  rw [S.evolution_apply]
  congr 1
  refine ContinuousLinearMap.ext fun x => ?_
  change expUnitary _ 0 (A (expUnitary _ (-0) x)) = A x
  rw [neg_zero, hU.map_zero, hU.map_zero]

/--
The evolution is a one-parameter group: (Φ_s)_t = Φ_{s+t}.

Blueprint: thrm:hall-evolution-group
-/
theorem evolution_evolution (S : HallDensityMatrix H) (s t : ℝ) (Φ : ExpectationFamily H) :
    S.evolution t (S.evolution s Φ) = S.evolution (s + t) Φ := by
  have hU := isOneParameterUnitaryGroup_expUnitary S.hamiltonian_isSelfAdjoint
  refine ExpectationFamily.ext fun A => ?_
  rw [S.evolution_apply, S.evolution_apply, S.evolution_apply]
  congr 1
  refine ContinuousLinearMap.ext fun x => ?_
  change expUnitary _ s (expUnitary _ t (A (expUnitary _ (-t) (expUnitary _ (-s) x)))) =
    expUnitary _ (s + t) (A (expUnitary _ (-(s + t)) x))
  rw [neg_add_rev, hU.map_add, hU.map_add]

end HallDensityMatrix

/-! ### The Heisenberg difference quotient -/

omit [TopologicalSpace.SeparableSpace H] in
/--
If x_h → x as h → 0, h ≠ 0, then U(h) x_h → x, for U(h) = e^{ihĤ}.

Blueprint: lmm:unitary-group-apply-tendsto
-/
theorem tendsto_expUnitary_apply {Hm : H →ₗ.[ℂ] H} (hH : IsSelfAdjoint Hm) {x : ℝ → H}
    {x₀ : H} (hx : Tendsto x (𝓝[≠] 0) (𝓝 x₀)) :
    Tendsto (fun h : ℝ => expUnitary hH h (x h)) (𝓝[≠] 0) (𝓝 x₀) := by
  have hc : Tendsto (fun h : ℝ => expUnitary hH h x₀) (𝓝[≠] 0) (𝓝 x₀) := by
    have := ((isStronglyContinuous_expUnitary hH x₀).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    rwa [(isOneParameterUnitaryGroup_expUnitary hH).map_zero] at this
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun h => ?_) (by simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 hx).add
      (tendsto_iff_norm_sub_tendsto_zero.1 hc))))
  calc ‖expUnitary hH h (x h) - x₀‖
      = ‖expUnitary hH h (x h - x₀) + (expUnitary hH h x₀ - x₀)‖ := by
        rw [map_sub]; congr 1; abel
    _ ≤ ‖x h - x₀‖ + ‖expUnitary hH h x₀ - x₀‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [LinearIsometryEquiv.norm_map]

/--
The commutator hypothesis for a self-adjoint Ĥ and bounded operators A and C: A maps Dom(Ĥ)
into Dom(Ĥ), and Cψ = i(ĤAψ − AĤψ) for every ψ ∈ Dom(Ĥ), that is, the commutator i[Ĥ, A],
defined on Dom(Ĥ), extends to the bounded operator C.

Blueprint: thrm:hall-19.3-state-form
-/
structure CommutatorHypothesis (Hm : H →ₗ.[ℂ] H) (A C : H →L[ℂ] H) : Prop where
  /-- A maps Dom(Ĥ) into Dom(Ĥ). -/
  mapsTo : ∀ ψ : Hm.domain, A ψ ∈ Hm.domain
  /-- On Dom(Ĥ), C agrees with i[Ĥ, A]: Cψ = i(ĤAψ − AĤψ). -/
  apply_eq : ∀ ψ : Hm.domain, C ψ = Complex.I • (Hm ⟨A ψ, mapsTo ψ⟩ - A (Hm ψ))

/--
The Heisenberg difference quotient D_h = (U(h) A U(−h) − A)/h, with U(h) = e^{ihĤ}; at h = 0
it is 0.

Blueprint: lmm:heisenberg-quotient-on-domain
-/
noncomputable def heisenbergQuotient {Hm : H →ₗ.[ℂ] H} (hH : IsSelfAdjoint Hm)
    (A : H →L[ℂ] H) (h : ℝ) : H →L[ℂ] H :=
  (h : ℂ)⁻¹ • (((expUnitary hH h : H ≃L[ℂ] H) : H →L[ℂ] H) ∘L A ∘L
    ((expUnitary hH (-h) : H ≃L[ℂ] H) : H →L[ℂ] H) - A)

omit [TopologicalSpace.SeparableSpace H] in
/--
Under the commutator hypothesis, D_h ψ → Cψ as h → 0, h ≠ 0, for every ψ ∈ Dom(Ĥ).

Blueprint: lmm:heisenberg-quotient-on-domain
-/
theorem tendsto_heisenbergQuotient_apply_domain {Hm : H →ₗ.[ℂ] H} (hH : IsSelfAdjoint Hm)
    {A C : H →L[ℂ] H} (hAC : CommutatorHypothesis Hm A C) (ψ : Hm.domain) :
    Tendsto (fun h : ℝ => heisenbergQuotient hH A h ψ) (𝓝[≠] 0) (𝓝 (C ψ)) := by
  -- (U(t)φ − φ)/t → iĤφ for φ ∈ Dom(Ĥ)
  have hq : ∀ φ : Hm.domain, Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (expUnitary hH t φ - φ))
      (𝓝[≠] 0) (𝓝 (Complex.I • Hm φ)) := fun φ => by
    refine ((tendsto_generatorQuotient_expUnitary hH φ).const_smul Complex.I).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [generatorQuotient, smul_smul, mul_inv_rev]
    rw [mul_left_comm, mul_inv_cancel₀ Complex.I_ne_zero, mul_one]
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_neg (G := ℝ)).tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with t ht using neg_ne_zero.2 ht)
  have h1 : Tendsto (fun t : ℝ => expUnitary hH t (A (-((((-t : ℝ)) : ℂ)⁻¹ •
      (expUnitary hH (-t) ψ - ψ))))) (𝓝[≠] 0) (𝓝 (A (-(Complex.I • Hm ψ)))) :=
    tendsto_expUnitary_apply hH ((A.continuous.tendsto _).comp ((hq ψ).comp hneg).neg)
  have h2 := hq ⟨A ψ, hAC.mapsTo ψ⟩
  have hlim : A (-(Complex.I • Hm ψ)) + Complex.I • Hm ⟨A ψ, hAC.mapsTo ψ⟩ = C ψ := by
    rw [hAC.apply_eq, map_neg, map_smul, smul_sub]; abel
  rw [← hlim]
  refine (h1.add h2).congr' (Eventually.of_forall fun t => ?_)
  simp only [heisenbergQuotient, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, Complex.ofReal_neg, inv_neg, neg_smul, smul_sub, neg_sub_neg,
    neg_sub]
  rw [A.map_sub, A.map_smul, A.map_smul, LinearIsometryEquiv.map_sub,
    LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul, sub_add_sub_cancel]
  rfl

omit [TopologicalSpace.SeparableSpace H] in
/--
Under the commutator hypothesis, for ψ ∈ Dom(Ĥ) the curve g(s) = U(s) A U(−s) ψ has derivative
g'(s) = U(s) C U(−s) ψ at every s ∈ ℝ, and ‖g'(s)‖ ≤ ‖C‖ ‖ψ‖.

Blueprint: lmm:heisenberg-orbit-derivative
-/
theorem hasDerivAt_heisenberg_orbit {Hm : H →ₗ.[ℂ] H} (hH : IsSelfAdjoint Hm)
    {A C : H →L[ℂ] H} (hAC : CommutatorHypothesis Hm A C) (ψ : Hm.domain) (s : ℝ) :
    HasDerivAt (fun s : ℝ => expUnitary hH s (A (expUnitary hH (-s) ψ)))
        (expUnitary hH s (C (expUnitary hH (-s) ψ))) s ∧
      ‖expUnitary hH s (C (expUnitary hH (-s) ψ))‖ ≤ ‖C‖ * ‖(ψ : H)‖ := by
  obtain ⟨hU, -, hgen⟩ := generator_expUnitary hH
  have hdom : expUnitary hH (-s) ψ ∈ Hm.domain := by
    obtain ⟨h, -⟩ := hU.generator_apply_comm ⟨ψ, hgen.symm ▸ ψ.2⟩ (-s)
    change expUnitary hH (-s) (ψ : H) ∈ (generator (expUnitary hH)).domain at h
    rwa [hgen] at h
  set φ : Hm.domain := ⟨expUnitary hH (-s) ψ, hdom⟩
  refine ⟨hasDerivAt_iff_tendsto_slope_zero.2 ?_, ?_⟩
  · have hq := ((expUnitary hH s).continuous.tendsto _).comp
      (tendsto_heisenbergQuotient_apply_domain hH hAC φ)
    refine hq.congr' (Eventually.of_forall fun t => ?_)
    simp only [Function.comp_apply, heisenbergQuotient, φ, smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, map_smul, map_sub]
    rw [neg_add_rev, hU.map_add s t, hU.map_add (-t) (-s), ← Complex.coe_smul,
      Complex.ofReal_inv]
    rfl
  · rw [LinearIsometryEquiv.norm_map]
    refine (C.le_opNorm _).trans ?_
    rw [LinearIsometryEquiv.norm_map]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/--
An operator-norm bound from a dense subset: if ‖Tψ‖ ≤ M‖ψ‖ for every ψ in a dense set D and
M ≥ 0, then ‖T‖ ≤ M.

Blueprint: lmm:opnorm-bound-of-dense
-/
theorem opNorm_le_of_dense {T : H →L[ℂ] H} {M : ℝ} (hM : 0 ≤ M) {D : Set H} (hD : Dense D)
    (hT : ∀ ψ ∈ D, ‖T ψ‖ ≤ M * ‖ψ‖) : ‖T‖ ≤ M := by
  have hC : IsClosed {x : H | ‖T x‖ ≤ M * ‖x‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine T.opNorm_le_bound hM fun x => ?_
  have : closure D ⊆ {x : H | ‖T x‖ ≤ M * ‖x‖} := closure_minimal hT hC
  exact this (hD.closure_eq ▸ Set.mem_univ x)

omit [TopologicalSpace.SeparableSpace H] in
/--
Under the commutator hypothesis, ‖U(h) A U(−h) − A‖ ≤ |h| ‖C‖ for every h ∈ ℝ; equivalently
‖D_h‖ ≤ ‖C‖ for h ≠ 0.

Blueprint: lmm:heisenberg-quotient-bound
-/
theorem norm_heisenbergQuotient_le {Hm : H →ₗ.[ℂ] H} (hH : IsSelfAdjoint Hm)
    {A C : H →L[ℂ] H} (hAC : CommutatorHypothesis Hm A C) (h : ℝ) :
    ‖((expUnitary hH h : H ≃L[ℂ] H) : H →L[ℂ] H) ∘L A ∘L
        ((expUnitary hH (-h) : H ≃L[ℂ] H) : H →L[ℂ] H) - A‖ ≤ |h| * ‖C‖ ∧
      (h ≠ 0 → ‖heisenbergQuotient hH A h‖ ≤ ‖C‖) := by
  have hU := isOneParameterUnitaryGroup_expUnitary hH
  have hbound : ‖((expUnitary hH h : H ≃L[ℂ] H) : H →L[ℂ] H) ∘L A ∘L
      ((expUnitary hH (-h) : H ≃L[ℂ] H) : H →L[ℂ] H) - A‖ ≤ |h| * ‖C‖ := by
    refine opNorm_le_of_dense (by positivity) hH.dense_domain fun ψ hψ => ?_
    have hmv := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s : ℝ => expUnitary hH s (A (expUnitary hH (-s) ψ)))
      (fun s _ => (hasDerivAt_heisenberg_orbit hH hAC ⟨ψ, hψ⟩ s).1.hasDerivWithinAt)
      (fun s _ => (hasDerivAt_heisenberg_orbit hH hAC ⟨ψ, hψ⟩ s).2)
      (Set.mem_univ 0) (Set.mem_univ h)
    simp only [neg_zero, hU.map_zero, sub_zero, Real.norm_eq_abs] at hmv
    calc _ = ‖expUnitary hH h (A (expUnitary hH (-h) ψ)) - A ψ‖ := rfl
      _ ≤ _ := hmv.trans_eq (by ring)
  refine ⟨hbound, fun hh => ?_⟩
  rw [heisenbergQuotient, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  calc |h|⁻¹ * _ ≤ |h|⁻¹ * (|h| * ‖C‖) := by gcongr
    _ = ‖C‖ := by field_simp

omit [TopologicalSpace.SeparableSpace H] in
/--
Under the commutator hypothesis, D_h χ → Cχ as h → 0, h ≠ 0, for every χ ∈ H.

Blueprint: lmm:heisenberg-quotient-strong
-/
theorem tendsto_heisenbergQuotient_apply {Hm : H →ₗ.[ℂ] H} (hH : IsSelfAdjoint Hm)
    {A C : H →L[ℂ] H} (hAC : CommutatorHypothesis Hm A C) (χ : H) :
    Tendsto (fun h : ℝ => heisenbergQuotient hH A h χ) (𝓝[≠] 0) (𝓝 (C χ)) := by
  have hbd : ∀ h : ℝ, ‖heisenbergQuotient hH A h‖ ≤ ‖C‖ := fun h => by
    rcases eq_or_ne h 0 with rfl | hh
    · simp [heisenbergQuotient]
    · exact (norm_heisenbergQuotient_le hH hAC h).2 hh
  have htfae := (NormedSpace.equicontinuous_tfae (heisenbergQuotient hH A)).out 6 2
  have heq := htfae.1 ⟨‖C‖, hbd⟩
  have hcl := heq.isClosed_setOfPred_tendsto (l := 𝓝[≠] (0 : ℝ)) C.continuous
  have hsub : (Hm.domain : Set H) ⊆ {x | Tendsto (fun h => heisenbergQuotient hH A h x)
      (𝓝[≠] 0) (𝓝 (C x))} := fun ψ hψ =>
    tendsto_heisenbergQuotient_apply_domain hH hAC ⟨ψ, hψ⟩
  have := closure_minimal hsub hcl
  exact this (hH.dense_domain.closure_eq ▸ Set.mem_univ χ)

/-! ### Hall's equation (19.3) -/

namespace HallDensityMatrix

/--
Hall's equation (19.3) in state form: if A maps Dom(Ĥ) into Dom(Ĥ) and i[Ĥ, A], defined on
Dom(Ĥ), extends to the bounded operator C, then t ↦ Φ_t(A) is differentiable on ℝ with
d/dt Φ_t(A) = Φ_t(C).

For a density matrix ρ(t) this is the state form of dρ/dt = −(1/i)[ρ, Ĥ] (ℏ = 1).

Blueprint: thrm:hall-19.3-state-form
-/
theorem hasDerivAt_evolution_apply (S : HallDensityMatrix H) {A C : H →L[ℂ] H}
    (hAC : CommutatorHypothesis S.hamiltonian A C) (Φ : ExpectationFamily H) (t : ℝ) :
    HasDerivAt (fun t : ℝ => S.evolution t Φ A) (S.evolution t Φ C) t := by
  set Ψ := S.evolution t Φ
  have hslope : ∀ h : ℝ, h⁻¹ • (S.evolution (t + h) Φ A - S.evolution t Φ A) =
      Ψ (heisenbergQuotient S.hamiltonian_isSelfAdjoint A h) := fun h => by
    rw [← evolution_evolution, S.evolution_apply (t := h), heisenbergQuotient, map_smul,
      map_sub, ← Complex.coe_smul, Complex.ofReal_inv]
  refine hasDerivAt_iff_tendsto_slope_zero.2 ?_
  simp_rw [hslope]
  refine tendsto_iff_seq_tendsto.2 fun x hx => ?_
  exact Ψ.tendsto _ _ fun χ =>
    (tendsto_heisenbergQuotient_apply S.hamiltonian_isSelfAdjoint hAC χ).comp hx

end HallDensityMatrix

end DensityMatrix
end Hall
end QM
end Hilbert6
