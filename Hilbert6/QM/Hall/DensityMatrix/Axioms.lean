/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.QM.Hall.DensityMatrix.SpectralState
import Hilbert6.Spectral.Stone.Exponential

/-!
# Hall's density-matrix axioms

This file states the axioms of quantum mechanics in the density-matrix form of Section 19.4 of
Hall, *Quantum Theory for Mathematicians* (GTM 267), in state form: a state is a family of
expectation values Φ (Hall, Definition 19.6; `ExpectationFamily`) rather than a density matrix ρ,
the two being related by Φ(A) = trace(ρ A). Units are chosen with ℏ = 1.

## Main definitions

* `Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix` (`def:hall-density-matrix`): a
  Hamiltonian together with the data of Axioms 6, 7 and 8, each with its characterising
  equation:
  - `distribution`, `distribution_apply` (`def:hall-axiom-6`, the Born rule);
  - `collapse`, `collapse_apply` (`def:hall-axiom-7`, collapse to a Lüders state);
  - `evolution`, `evolution_apply` (`def:hall-axiom-8`, dynamics by conjugation with e^{itĤ}).
* `Hilbert6.QM.Hall.DensityMatrix.HallObservableCorrespondence` (`def:hall-axiom-2`): Hall's
  Axiom 2, the assignment of self-adjoint operators to classical observables, as a bridge
  structure over a fixed system.

## Modelling notes

* **Axioms are data with equations.** Each axiom contributes a field of data and a field fixing
  it in terms of the spectral measure or the Hamiltonian; the data are therefore determined by
  the Hamiltonian.
* **Self-adjoint operators carry their proof.** A self-adjoint operator is an unbounded operator
  `A : H →ₗ.[ℂ] H` together with `hA : IsSelfAdjoint A`, taken as separate arguments; μ^A is
  `Spectral.Unbounded.spectralMeasure hA`.
* **The bridge principle is not formalised.** That `distribution Φ A hA E` is the probability
  that a measurement of A in the state Φ yields a value in E is the physical reading of the
  distribution field, not a field.
-/

namespace Hilbert6
namespace QM
namespace Hall
namespace DensityMatrix

open scoped InnerProductSpace
open MeasureTheory Spectral Spectral.Unbounded Spectral.Stone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/--
A Hall density-matrix system on H: a self-adjoint Hamiltonian Ĥ together with the data of Hall's
density-matrix Axioms 6, 7 and 8 (Section 19.4), each subject to its axiom.

The states are the families of expectation values (`ExpectationFamily`), Hall's identification
of states with density matrices (Theorem 19.9) in state form. Axiom 6 gives the distribution
μ^A_Φ of every self-adjoint A in every state Φ; Axiom 7 the state after a measurement of A with
outcome in a Borel set Δ of positive probability; Axiom 8 the evolved state Φ_t. Every field
other than the Hamiltonian is determined by its axiom.

Blueprint: def:hall-density-matrix
-/
structure HallDensityMatrix (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] where
  /-- The Hamiltonian Ĥ, an unbounded operator on H. -/
  hamiltonian : H →ₗ.[ℂ] H
  /-- The Hamiltonian is self-adjoint. -/
  hamiltonian_isSelfAdjoint : IsSelfAdjoint hamiltonian
  /--
  Axiom 6 (the Born rule), data: the distribution μ^A_Φ, a measure on the Borel sets of ℝ, of a
  self-adjoint operator A in a state Φ.

  Blueprint: def:hall-axiom-6
  -/
  distribution : ExpectationFamily H → (A : H →ₗ.[ℂ] H) → IsSelfAdjoint A → Measure ℝ
  /--
  Axiom 6 (the Born rule), Hall's μ^A_ρ(E) = trace(ρ 1_E(A)) in state form:
  μ^A_Φ(E) = Φ(μ^A(E)) for every Borel set E, with μ^A the spectral measure of A and Φ(μ^A(E))
  a real number in [0, 1] sent into [0, ∞] by `ENNReal.ofReal`.

  Blueprint: def:hall-axiom-6
  -/
  distribution_apply : ∀ (Φ : ExpectationFamily H) (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (E : Set ℝ), MeasurableSet E →
      distribution Φ A hA E = ENNReal.ofReal (Φ (spectralMeasure hA E)).re
  /--
  Axiom 7 (collapse), data: the state of the system immediately after a measurement of the
  self-adjoint operator A in the state Φ whose outcome lies in the Borel set Δ, for Δ of
  positive probability μ^A_Φ(Δ) > 0.

  Blueprint: def:hall-axiom-7
  -/
  collapse : (Φ : ExpectationFamily H) → (A : H →ₗ.[ℂ] H) → (hA : IsSelfAdjoint A) →
    (Δ : Set ℝ) → MeasurableSet Δ → 0 < distribution Φ A hA Δ → ExpectationFamily H
  /--
  Axiom 7 (collapse): the post-measurement state is the Lüders compression
  Φ'(B) = Φ(μ^A(Δ) B μ^A(Δ)) / Φ(μ^A(Δ)).

  **Extension:** Hall's Axiom 7 is stated for an eigenvalue λ of an operator with point
  spectrum; this form allows any Borel outcome set Δ with positive probability, and reduces to
  Axiom 7 for Δ = {λ} (corollary hall-axiom-7).

  Blueprint: def:hall-axiom-7
  -/
  collapse_apply : ∀ (Φ : ExpectationFamily H) (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (Δ : Set ℝ) (hΔ : MeasurableSet Δ) (hpos : 0 < distribution Φ A hA Δ) (B : H →L[ℂ] H),
      collapse Φ A hA Δ hΔ hpos B =
        Φ (spectralMeasure hA Δ ∘L B ∘L spectralMeasure hA Δ) / Φ (spectralMeasure hA Δ)
  /--
  Axiom 8 (dynamics), data: the state Φ_t at time t of a system in the state Φ at time 0.

  Blueprint: def:hall-axiom-8
  -/
  evolution : ℝ → ExpectationFamily H → ExpectationFamily H
  /--
  Axiom 8 (dynamics), Hall's ρ(t) = e^{−itĤ} ρ e^{itĤ} (equation (19.4), ℏ = 1) in state form:
  Φ_t(A) = Φ(U(t) A U(−t)) with U(t) = e^{itĤ} the exp-unitary group of the Hamiltonian.

  Blueprint: def:hall-axiom-8
  -/
  evolution_apply : ∀ (t : ℝ) (Φ : ExpectationFamily H) (A : H →L[ℂ] H),
    evolution t Φ A =
      Φ (((expUnitary hamiltonian_isSelfAdjoint t : H ≃L[ℂ] H) : H →L[ℂ] H) ∘L A ∘L
        ((expUnitary hamiltonian_isSelfAdjoint (-t) : H ≃L[ℂ] H) : H →L[ℂ] H))

/--
An observable correspondence for a Hall density-matrix system S (Hall's Axiom 2): a type of
labels of classical observables, a self-adjoint operator f̂ for each label f, and a label for
the energy, quantized by the Hamiltonian of S.

It is kept out of `HallDensityMatrix`, since nothing in Axioms 6–8 depends on how operators are
labelled by classical observables. The correspondence is data: it does not say which operator
quantizes which classical observable, beyond the energy link.

Blueprint: def:hall-axiom-2
-/
structure HallObservableCorrespondence (S : HallDensityMatrix H) where
  /-- The labels of the classical observables. -/
  Obs : Type*
  /-- The operator f̂ quantizing the classical observable f. -/
  quantize : Obs → H →ₗ.[ℂ] H
  /-- Every quantized observable is self-adjoint. -/
  quantize_isSelfAdjoint : ∀ f : Obs, IsSelfAdjoint (quantize f)
  /-- The label of the energy. -/
  energy : Obs
  /-- The energy link: the energy is quantized by the Hamiltonian, domains included. -/
  quantize_energy : quantize energy = S.hamiltonian

end DensityMatrix
end Hall
end QM
end Hilbert6
