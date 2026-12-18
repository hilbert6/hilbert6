/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.QM.Hall.DensityMatrix.Axioms

/-!
# Consequences of Hall's density-matrix axioms

This file derives the basic consequences of the density-matrix axioms of Section 19.4 of Hall,
*Quantum Theory for Mathematicians* (GTM 267), stated in `HallDensityMatrix`: the distributions
of Axiom 6 are the measures ν^A_Φ of `spectralStateMeasure`, hence probability measures; they
give the expectation values of Hall's Axiom 6, which for a bounded observable A is Φ(A); the
distribution of a vector state is the scalar spectral measure of its vector; and the
post-measurement state of Axiom 7 is the Lüders state, with Hall's eigenvalue form of Axiom 7
as a corollary.

## Main definitions

* `HallDensityMatrix.HasFiniteExpectation`, `HallDensityMatrix.expectation`
  (`def:hall-expectation`): the expectation value ∫ λ dμ^A_Φ(λ) of a self-adjoint A in Φ.

## Main statements

* `HallDensityMatrix.distribution_eq` (`lmm:hall-distribution-eq`): μ^A_Φ = ν^A_Φ.
* `HallDensityMatrix.isProbabilityMeasure_distribution`
  (`thrm:distribution-probability-measure`).
* `HallDensityMatrix.expectation_toPMap` (`lmm:hall-expectation-bounded`): E_Φ(A) = Φ(A) for
  bounded self-adjoint A.
* `HallDensityMatrix.distribution_vectorState` (`lmm:hall-vector-state-distribution`).
* `HallDensityMatrix.collapse_singleton` (`crllr:hall-axiom-7`): Hall's Axiom 7.
* `HallDensityMatrix.collapse_eq` (`lmm:hall-collapse-eq`): the post-measurement state is the
  Lüders state.
-/

namespace Hilbert6
namespace QM
namespace Hall
namespace DensityMatrix

open scoped InnerProductSpace ComplexOrder
open MeasureTheory Spectral Spectral.Unbounded

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

namespace HallDensityMatrix

/-! ### Distributions and expectation values -/

/--
The distribution of Axiom 6 is the measure of the state: μ^A_Φ = ν^A_Φ, the measure of
`spectralStateMeasure`.

Blueprint: lmm:hall-distribution-eq
-/
theorem distribution_eq (S : HallDensityMatrix H) (Φ : ExpectationFamily H) (A : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) : S.distribution Φ A hA = spectralStateMeasure Φ hA :=
  Measure.ext fun E hE => by
    rw [S.distribution_apply Φ A hA E hE, spectralStateMeasure_apply Φ hA hE]

/--
The distribution μ^A_Φ of Axiom 6 is a probability measure on ℝ. That it equals the measure
ν^A_Φ is `distribution_eq`.

Blueprint: thrm:distribution-probability-measure
-/
instance isProbabilityMeasure_distribution (S : HallDensityMatrix H) (Φ : ExpectationFamily H)
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) : IsProbabilityMeasure (S.distribution Φ A hA) := by
  rw [distribution_eq]
  exact isProbabilityMeasure_spectralStateMeasure Φ hA

/--
A self-adjoint operator A has finite expectation in the state Φ if λ ↦ λ is integrable for
the distribution μ^A_Φ, that is, ∫ |λ| dμ^A_Φ(λ) < ∞.

Blueprint: def:hall-expectation
-/
def HasFiniteExpectation (S : HallDensityMatrix H) (Φ : ExpectationFamily H) (A : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) : Prop :=
  Integrable (fun x : ℝ => x) (S.distribution Φ A hA)

/--
The expectation value E_Φ(A) = ∫ λ dμ^A_Φ(λ) of a self-adjoint operator A in the state Φ,
Hall's Axiom 6 for unbounded A.

Implementation note: the definition is total; when λ ↦ λ is not integrable the Bochner
integral is 0, and results about E_Φ(A) carry the hypothesis `HasFiniteExpectation`.

Blueprint: def:hall-expectation
-/
noncomputable def expectation (S : HallDensityMatrix H) (Φ : ExpectationFamily H)
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) : ℝ :=
  ∫ x, x ∂(S.distribution Φ A hA)

/--
A bounded self-adjoint operator A, regarded as an unbounded operator with domain H, has finite
expectation in every state Φ, and E_Φ(A) = Φ(A), the real number E_Φ(A) regarded as complex.

Blueprint: lmm:hall-expectation-bounded
-/
theorem expectation_toPMap (S : HallDensityMatrix H) (Φ : ExpectationFamily H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    S.HasFiniteExpectation Φ (A.toPMap ⊤) (isSelfAdjoint_toPMap hA) ∧
      (S.expectation Φ (A.toPMap ⊤) (isSelfAdjoint_toPMap hA) : ℂ) = Φ A := by
  refine ⟨?_, ?_⟩
  · rw [HasFiniteExpectation, distribution_eq]
    exact integrable_id_spectralStateMeasure Φ hA
  · have hg : (fun x : ℝ => (((Set.Icc (-‖A‖) ‖A‖).indicator id x : ℝ) : ℂ)) ∈
        Spectral.BddMeasurable ℝ := by
      refine ⟨(Complex.measurable_ofReal.comp (measurable_id.indicator measurableSet_Icc)),
        ‖A‖, fun x => ?_⟩
      dsimp only
      by_cases hx : x ∈ Set.Icc (-‖A‖) ‖A‖
      · rw [Set.indicator_of_mem hx, Complex.norm_real, id, Real.norm_eq_abs]
        exact abs_le.2 hx
      · rw [Set.indicator_of_notMem hx]
        simp
    rw [expectation, distribution_eq, integral_id_eq_integral_truncation Φ hA,
      ← integral_complex_ofReal,
      ← apply_integral_spectralMeasure Φ _ hg, integral_truncation_spectralMeasure_toPMap hA]

/-! ### Pure states -/

/--
The distribution of a vector state: μ^A_{Φ_ψ} = μ^A_ψ, the scalar measure E ↦ ⟪ψ, μ^A(E)ψ⟫ of
the spectral measure of A.

Blueprint: lmm:hall-vector-state-distribution
-/
theorem distribution_vectorState (S : HallDensityMatrix H) {ψ : H} (hψ : ‖ψ‖ = 1)
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    S.distribution (vectorState ψ hψ) A hA = (spectralMeasure hA).assoc ψ :=
  Measure.ext fun E hE => by
    rw [S.distribution_apply _ A hA E hE, vectorState_apply,
      ← ProjectionValuedMeasure.assoc_apply _ ψ hE, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-! ### Collapse -/

/--
Hall's Axiom 7: if the outcome c ∈ ℝ has positive probability μ^A_Φ({c}) > 0, then c is an
eigenvalue of A, Z = Φ(P_c) is a positive real (in the order of `ComplexOrder`), and the state
after the measurement is Φ'(B) = Φ(P_c B P_c)/Z, with P_c the eigenvalue projection.

Hall assumes that c is an eigenvalue; here it is a conclusion.

Blueprint: crllr:hall-axiom-7
-/
theorem collapse_singleton (S : HallDensityMatrix H) (Φ : ExpectationFamily H)
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {c : ℝ}
    (hpos : 0 < S.distribution Φ A hA {c}) :
    (∃ ψ : H, ψ ≠ 0 ∧ ∃ h : ψ ∈ A.domain, A ⟨ψ, h⟩ = (c : ℂ) • ψ) ∧
      0 < Φ (eigenvalueProjection hA c) ∧
      ∀ B : H →L[ℂ] H, S.collapse Φ A hA {c} (measurableSet_singleton c) hpos B =
        Φ (eigenvalueProjection hA c ∘L B ∘L eigenvalueProjection hA c) /
          Φ (eigenvalueProjection hA c) := by
  have hre : 0 < (Φ (eigenvalueProjection hA c)).re :=
    ENNReal.ofReal_pos.1 (S.distribution_apply Φ A hA {c} (measurableSet_singleton c) ▸ hpos)
  refine ⟨(eigenvalueProjection_ne_zero_iff hA c).1 fun h0 => ?_, ?_,
    S.collapse_apply Φ A hA {c} (measurableSet_singleton c) hpos⟩
  · rw [h0, map_zero, Complex.zero_re] at hre
    exact lt_irrefl _ hre
  · exact Complex.lt_def.2 ⟨hre, ((Φ.apply_spectralMeasure hA {c}).1).symm⟩

/--
The post-measurement state: if μ^A_Φ(Δ) > 0 for a Borel set Δ, then Re Φ(μ^A(Δ)) > 0, and
the state after the measurement is the Lüders state Φ_{μ^A(Δ)}.

Blueprint: lmm:hall-collapse-eq
-/
theorem collapse_eq (S : HallDensityMatrix H) (Φ : ExpectationFamily H) (A : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) (Δ : Set ℝ) (hΔ : MeasurableSet Δ)
    (hpos : 0 < S.distribution Φ A hA Δ) :
    ∃ h : 0 < (Φ (spectralMeasure hA Δ)).re,
      S.collapse Φ A hA Δ hΔ hpos =
        Φ.luders (spectralMeasure hA Δ) ((spectralMeasure hA).isStarProjection_apply Δ) h :=
  ⟨ENNReal.ofReal_pos.1 (S.distribution_apply Φ A hA Δ hΔ ▸ hpos), ExpectationFamily.ext fun B => by
    rw [S.collapse_apply, ExpectationFamily.luders_apply]⟩

end HallDensityMatrix

end DensityMatrix
end Hall
end QM
end Hilbert6
