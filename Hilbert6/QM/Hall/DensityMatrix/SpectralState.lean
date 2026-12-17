/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily
import Hilbert6.Spectral.Unbounded.Eigenvector

/-!
# The measure of a state and a self-adjoint operator

A state Φ (a family of expectation values, Hall, *Quantum Theory for Mathematicians*, GTM 267,
Definition 19.6) and a self-adjoint operator A with spectral measure μ^A determine a probability
measure ν^A_Φ on ℝ, with ν^A_Φ(E) = Φ(μ^A(E)). This is the measure that Hall's Axiom 6 asserts
to be the distribution of the outcomes of a measurement of A in the state Φ. This file
constructs it, relates it to the bounded functional calculus of A, and collects the facts about
spectral projections used for the expectation values of bounded observables and for Hall's
eigenvalue form of Axiom 7.

## Main definitions

* `Hilbert6.QM.Hall.DensityMatrix.spectralStateMeasure` (`lmm:spectral-state-measure`): the
  measure ν^A_Φ.
* `Hilbert6.QM.Hall.DensityMatrix.eigenvalueProjection` (`def:eigenvalue-projection`): the
  spectral projection P_λ = μ^A({λ}).

## Main statements

* `hasSum_re_apply_spectralMeasure` — countable additivity of Φ on spectral projections.
* `isProbabilityMeasure_spectralStateMeasure` — ν^A_Φ is a probability measure.
* `apply_integral_spectralMeasure` — Φ(∫ f dμ^A) = ∫ f dν^A_Φ for bounded Borel f.
* `integral_truncation_spectralMeasure` — a bounded self-adjoint A is the integral of the
  truncated identity against its spectral measure.
* `range_eigenvalueProjection` — the range of P_λ is the λ-eigenspace of A.

## Implementation notes

A bounded operator `A : H →L[ℂ] H` is regarded as an unbounded operator with domain H as
`A.toPMap ⊤`; for self-adjoint A its spectral measure is
`spectralMeasure (isSelfAdjoint_toPMap hA)`.
-/

namespace Hilbert6
namespace QM
namespace Hall
namespace DensityMatrix

open scoped InnerProductSpace ComplexOrder Topology
open Filter MeasureTheory Spectral Spectral.Unbounded

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-! ### The measure of a state -/

/--
A state is countably additive on spectral projections: for pairwise disjoint Borel sets E_j with
union E, the non-negative reals Re Φ(μ^A(E_j)) sum to Re Φ(μ^A(E)).

Blueprint: lmm:spectral-state-countably-additive
-/
theorem hasSum_re_apply_spectralMeasure (Φ : ExpectationFamily H) {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (E : ℕ → Set ℝ) (hE : ∀ j, MeasurableSet (E j))
    (hdisj : Pairwise (fun i j => Disjoint (E i) (E j))) :
    HasSum (fun j => (Φ (spectralMeasure hA (E j))).re)
      (Φ (spectralMeasure hA (⋃ j, E j))).re := by
  sorry

/--
There is a unique measure ν on the Borel sets of ℝ with ν(E) = Re Φ(μ^A(E)) for every Borel E,
the right-hand side sent into [0, ∞] by `ENNReal.ofReal`.

Blueprint: lmm:spectral-state-measure
-/
theorem existsUnique_spectralStateMeasure (Φ : ExpectationFamily H) {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) :
    ∃! ν : Measure ℝ, ∀ E : Set ℝ, MeasurableSet E →
      ν E = ENNReal.ofReal (Φ (spectralMeasure hA E)).re := by
  sorry

/--
The measure ν^A_Φ of a state Φ and a self-adjoint operator A: the measure on ℝ with
ν^A_Φ(E) = Φ(μ^A(E)) for every Borel set E.

It is the distribution of the outcomes of a measurement of A in the state Φ that Hall's Axiom 6
asserts; it is a probability measure (`isProbabilityMeasure_spectralStateMeasure`). Its values
are `spectralStateMeasure_apply`.

Implementation note: the measure is extracted with `Exists.choose` from
`existsUnique_spectralStateMeasure`; by uniqueness no choice is involved in its value.

Blueprint: lmm:spectral-state-measure
-/
noncomputable def spectralStateMeasure (Φ : ExpectationFamily H) {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) : Measure ℝ :=
  (existsUnique_spectralStateMeasure Φ hA).exists.choose

/--
The values of ν^A_Φ on Borel sets: ν^A_Φ(E) = Re Φ(μ^A(E)), as an element of [0, ∞].

Blueprint: lmm:spectral-state-measure
-/
theorem spectralStateMeasure_apply (Φ : ExpectationFamily H) {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {E : Set ℝ} (hE : MeasurableSet E) :
    spectralStateMeasure Φ hA E = ENNReal.ofReal (Φ (spectralMeasure hA E)).re :=
  (existsUnique_spectralStateMeasure Φ hA).exists.choose_spec E hE

/--
The measure ν^A_Φ is a probability measure.

Blueprint: lmm:spectral-state-measure-probability
-/
theorem isProbabilityMeasure_spectralStateMeasure (Φ : ExpectationFamily H)
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    IsProbabilityMeasure (spectralStateMeasure Φ hA) := by
  sorry

/--
A Borel set Δ has positive ν^A_Φ-measure exactly when Re Φ(μ^A(Δ)) > 0.

Blueprint: lmm:spectral-state-measure-pos
-/
theorem spectralStateMeasure_pos_iff (Φ : ExpectationFamily H) {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {Δ : Set ℝ} (hΔ : MeasurableSet Δ) :
    0 < spectralStateMeasure Φ hA Δ ↔ 0 < (Φ (spectralMeasure hA Δ)).re := by
  sorry

/-! ### Bounded self-adjoint operators -/

/--
A bounded self-adjoint operator A, regarded as an unbounded operator with domain H, is
self-adjoint.

Blueprint: lmm:bounded-self-adjoint-is-self-adjoint
-/
theorem isSelfAdjoint_toPMap {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (A.toPMap ⊤) := by
  sorry

/--
The zero operator, with domain H, is self-adjoint.

Blueprint: lmm:bounded-self-adjoint-is-self-adjoint
-/
theorem isSelfAdjoint_zero_linearPMap : IsSelfAdjoint (0 : H →ₗ.[ℂ] H) := by
  sorry

/--
If μ^A(E)ψ = ψ for a Borel set E, then λ ∈ E for μ^A_ψ-almost every λ.

Blueprint: lmm:spectral-range-ae-mem
-/
theorem ae_mem_of_spectralMeasure_apply_eq {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {E : Set ℝ} {ψ : H} (hψ : spectralMeasure hA E ψ = ψ) :
    ∀ᵐ x ∂((spectralMeasure hA).assoc ψ), x ∈ E := by
  sorry

/--
A non-zero vector ψ ∈ Dom(A) in the range of μ^A(E), for a Borel set E ⊆ (c, ∞), satisfies
Re⟪ψ, Aψ⟫ > c‖ψ‖².

Blueprint: lmm:spectral-range-above
-/
theorem lt_re_inner_of_spectralMeasure_apply_eq {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {c : ℝ} {E : Set ℝ} (hEc : E ⊆ Set.Ioi c) {ψ : H}
    (hψA : ψ ∈ A.domain) (hψ0 : ψ ≠ 0) (hψ : spectralMeasure hA E ψ = ψ) :
    c * ‖ψ‖ ^ 2 < (⟪ψ, A ⟨ψ, hψA⟩⟫_ℂ).re := by
  sorry

/--
A non-zero vector ψ ∈ Dom(A) in the range of μ^A(E), for a Borel set E ⊆ (−∞, c), satisfies
Re⟪ψ, Aψ⟫ < c‖ψ‖².

Blueprint: lmm:spectral-range-below
-/
theorem re_inner_lt_of_spectralMeasure_apply_eq {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {c : ℝ} {E : Set ℝ} (hEc : E ⊆ Set.Iio c) {ψ : H}
    (hψA : ψ ∈ A.domain) (hψ0 : ψ ≠ 0) (hψ : spectralMeasure hA E ψ = ψ) :
    (⟪ψ, A ⟨ψ, hψA⟩⟫_ℂ).re < c * ‖ψ‖ ^ 2 := by
  sorry

/--
A bounded self-adjoint operator A has no spectrum beyond its norm c = ‖A‖:
μ^A((c, ∞)) = 0 and μ^A((−∞, −c)) = 0.

Blueprint: lmm:bounded-spectral-tails
-/
theorem spectralMeasure_toPMap_Ioi_Iio {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    spectralMeasure (isSelfAdjoint_toPMap hA) (Set.Ioi ‖A‖) = 0 ∧
      spectralMeasure (isSelfAdjoint_toPMap hA) (Set.Iio (-‖A‖)) = 0 := by
  sorry

/--
The spectral measure of a bounded self-adjoint operator A vanishes on {λ : |λ| > ‖A‖}.

Blueprint: lmm:bounded-spectral-support
-/
theorem spectralMeasure_toPMap_norm_lt_abs {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    spectralMeasure (isSelfAdjoint_toPMap hA) {x : ℝ | ‖A‖ < |x|} = 0 := by
  sorry

/-! ### A state on the bounded functional calculus -/

/--
For a complex-valued simple function s on ℝ, Φ(∫ s dμ^A) = ∫ s dν^A_Φ.

Blueprint: lmm:state-simple-integral
-/
theorem apply_integral_spectralMeasure_simpleFunc (Φ : ExpectationFamily H)
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (s : SimpleFunc ℝ ℂ) :
    Φ ((spectralMeasure hA).integral s) = ∫ x, s x ∂(spectralStateMeasure Φ hA) := by
  sorry

/--
For a bounded Borel function f : ℝ → ℂ, Φ(∫ f dμ^A) = ∫ f dν^A_Φ.

Blueprint: lmm:state-bounded-integral
-/
theorem apply_integral_spectralMeasure (Φ : ExpectationFamily H) {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {f : ℝ → ℂ} (hf : f ∈ BddMeasurable ℝ) :
    Φ ((spectralMeasure hA).integral f) = ∫ x, f x ∂(spectralStateMeasure Φ hA) := by
  sorry

/--
A bounded self-adjoint operator A is the bounded integral of the truncated identity
g(λ) = λ·1_{[−‖A‖, ‖A‖]}(λ), regarded as complex-valued, against its spectral measure.

Blueprint: lmm:bounded-truncated-integral
-/
theorem integral_truncation_spectralMeasure_toPMap {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    (spectralMeasure (isSelfAdjoint_toPMap hA)).integral
        (fun x : ℝ => (((Set.Icc (-‖A‖) ‖A‖).indicator id x : ℝ) : ℂ)) = A := by
  sorry

/--
For a bounded self-adjoint operator A, the identity λ ↦ λ agrees ν^A_Φ-almost everywhere with
its truncation g(λ) = λ·1_{[−‖A‖, ‖A‖]}(λ).

Blueprint: lmm:identity-ae-truncation
-/
theorem id_ae_eq_truncation_spectralStateMeasure (Φ : ExpectationFamily H) {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) :
    (fun x : ℝ => x) =ᵐ[spectralStateMeasure Φ (isSelfAdjoint_toPMap hA)]
      (Set.Icc (-‖A‖) ‖A‖).indicator id := by
  sorry

/--
For a bounded self-adjoint operator A, the identity λ ↦ λ is ν^A_Φ-integrable.

Blueprint: lmm:identity-ae-truncation
-/
theorem integrable_id_spectralStateMeasure (Φ : ExpectationFamily H) {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) :
    Integrable (fun x : ℝ => x) (spectralStateMeasure Φ (isSelfAdjoint_toPMap hA)) := by
  sorry

/--
For a bounded self-adjoint operator A, ∫ λ dν^A_Φ = ∫ g dν^A_Φ, where g is the truncation
λ·1_{[−‖A‖, ‖A‖]}(λ).

Blueprint: lmm:identity-ae-truncation
-/
theorem integral_id_eq_integral_truncation (Φ : ExpectationFamily H) {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) :
    ∫ x, x ∂(spectralStateMeasure Φ (isSelfAdjoint_toPMap hA)) =
      ∫ x, (Set.Icc (-‖A‖) ‖A‖).indicator id x
        ∂(spectralStateMeasure Φ (isSelfAdjoint_toPMap hA)) := by
  sorry

/-! ### Eigenvalue projections -/

/--
The eigenvalue projection P_c = μ^A({c}) of a self-adjoint operator A at c ∈ ℝ.

Its range is the c-eigenspace {ψ ∈ Dom(A) : Aψ = cψ} (`range_eigenvalueProjection`), so it is
Hall's projection onto the eigenspace in Axiom 7; defining it through the spectral measure
avoids a separate proof that the eigenspace is closed.

Blueprint: def:eigenvalue-projection
-/
noncomputable def eigenvalueProjection {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (c : ℝ) :
    H →L[ℂ] H :=
  spectralMeasure hA {c}

/--
A vector ψ with μ^A({c})ψ = ψ lies in Dom(A) and satisfies Aψ = cψ.

Blueprint: lmm:spectral-projection-range-eigenspace
-/
theorem exists_mem_domain_of_spectralMeasure_singleton_apply_eq {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {c : ℝ} {ψ : H} (hψ : spectralMeasure hA {c} ψ = ψ) :
    ∃ h : ψ ∈ A.domain, A ⟨ψ, h⟩ = (c : ℂ) • ψ := by
  sorry

/--
The range of the eigenvalue projection P_c is the c-eigenspace {ψ ∈ Dom(A) : Aψ = cψ}.

Blueprint: lmm:eigenvalue-spectral-projection
-/
theorem range_eigenvalueProjection {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (c : ℝ) :
    Set.range (eigenvalueProjection hA c) =
      {ψ : H | ∃ h : ψ ∈ A.domain, A ⟨ψ, h⟩ = (c : ℂ) • ψ} := by
  sorry

/--
The eigenvalue projection P_c is non-zero exactly when c is an eigenvalue of A.

Blueprint: lmm:eigenvalue-spectral-projection
-/
theorem eigenvalueProjection_ne_zero_iff {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (c : ℝ) :
    eigenvalueProjection hA c ≠ 0 ↔
      ∃ ψ : H, ψ ≠ 0 ∧ ∃ h : ψ ∈ A.domain, A ⟨ψ, h⟩ = (c : ℂ) • ψ := by
  sorry

end DensityMatrix
end Hall
end QM
end Hilbert6
