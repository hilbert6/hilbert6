/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.QM.Hall.DensityMatrix.Consequences
import Hilbert6.QM.Hall.DensityMatrix.Dynamics

/-!
# Uniqueness and existence of Hall density-matrix systems

A Hall density-matrix system (the axioms of Section 19.4 of Hall, *Quantum Theory for
Mathematicians*, GTM 267, in state form, `HallDensityMatrix`) is determined by its Hamiltonian,
and exists for every self-adjoint Hamiltonian: S ↦ S.hamiltonian is a bijection from Hall
density-matrix systems onto self-adjoint operators. The inverse is built from the canonical
fields: the measure ν^A_Φ of the state for Axiom 6, the Lüders state for Axiom 7, and the state
conjugated by U(t) = e^{itĤ} for Axiom 8.

## Main definitions

* `canonicalDistribution`, `canonicalCollapse`, `canonicalEvolution`
  (`def:hall-canonical-fields`).
* `HallDensityMatrix.canonical`: the Hall density-matrix system of a self-adjoint Hamiltonian.

## Main statements

* `canonicalDistribution_apply`, `canonicalCollapse_apply`, `canonicalEvolution_apply`
  (`lmm:hall-canonical-fields-axioms`).
* `HallDensityMatrix.ext` (`thrm:hall-density-matrix-ext`).
* `HallDensityMatrix.exists_hamiltonian_eq`, `HallDensityMatrix.instNonempty`
  (`thrm:nonempty-hall-density-matrix`).
-/

namespace Hilbert6
namespace QM
namespace Hall
namespace DensityMatrix

open MeasureTheory Spectral Spectral.Unbounded Spectral.Stone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-! ### The canonical fields -/

/--
The canonical distribution (Φ, A, h_A) ↦ ν^A_Φ, the measure of `spectralStateMeasure`.

Blueprint: def:hall-canonical-fields
-/
noncomputable def canonicalDistribution (Φ : ExpectationFamily H) (A : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) : Measure ℝ :=
  spectralStateMeasure Φ hA

/--
The canonical collapse: for a Borel set Δ with ν^A_Φ(Δ) > 0, the Lüders state Φ_{μ^A(Δ)},
whose hypothesis Re Φ(μ^A(Δ)) > 0 is supplied by `spectralStateMeasure_pos_iff`.

Blueprint: def:hall-canonical-fields
-/
noncomputable def canonicalCollapse (Φ : ExpectationFamily H) (A : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) (Δ : Set ℝ) (hΔ : MeasurableSet Δ)
    (hpos : 0 < canonicalDistribution Φ A hA Δ) : ExpectationFamily H :=
  Φ.luders (spectralMeasure hA Δ) ((spectralMeasure hA).isStarProjection_apply Δ)
    ((spectralStateMeasure_pos_iff Φ hA hΔ).1 hpos)

/--
The canonical evolution of a self-adjoint Ĥ: (t, Φ) ↦ (A ↦ Φ(U(t) A U(t)*)), the state Φ
conjugated by the unitary U(t) = e^{itĤ}.

Blueprint: def:hall-canonical-fields
-/
noncomputable def canonicalEvolution {Hm : H →ₗ.[ℂ] H} (hH : IsSelfAdjoint Hm) (t : ℝ)
    (Φ : ExpectationFamily H) : ExpectationFamily H :=
  Φ.conjugate ((expUnitary hH t : H ≃L[ℂ] H) : H →L[ℂ] H) (expUnitary_mem_unitary hH t)

/--
The canonical distribution satisfies Axiom 6: ν^A_Φ(E) = Re Φ(μ^A(E)) for every Borel set E.

Blueprint: lmm:hall-canonical-fields-axioms
-/
theorem canonicalDistribution_apply (Φ : ExpectationFamily H) (A : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) (E : Set ℝ) (hE : MeasurableSet E) :
    canonicalDistribution Φ A hA E = ENNReal.ofReal (Φ (spectralMeasure hA E)).re :=
  spectralStateMeasure_apply Φ hA hE

/--
The canonical collapse satisfies Axiom 7: its value at B is Φ(μ^A(Δ) B μ^A(Δ))/Φ(μ^A(Δ)).

Blueprint: lmm:hall-canonical-fields-axioms
-/
theorem canonicalCollapse_apply (Φ : ExpectationFamily H) (A : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) (Δ : Set ℝ) (hΔ : MeasurableSet Δ)
    (hpos : 0 < canonicalDistribution Φ A hA Δ) (B : H →L[ℂ] H) :
    canonicalCollapse Φ A hA Δ hΔ hpos B =
      Φ (spectralMeasure hA Δ ∘L B ∘L spectralMeasure hA Δ) / Φ (spectralMeasure hA Δ) :=
  ExpectationFamily.luders_apply _ _ _ _ B

/--
The canonical evolution satisfies Axiom 8: its value at A is Φ(U(t) A U(−t)).

Blueprint: lmm:hall-canonical-fields-axioms
-/
theorem canonicalEvolution_apply {Hm : H →ₗ.[ℂ] H} (hH : IsSelfAdjoint Hm) (t : ℝ)
    (Φ : ExpectationFamily H) (A : H →L[ℂ] H) :
    canonicalEvolution hH t Φ A =
      Φ (((expUnitary hH t : H ≃L[ℂ] H) : H →L[ℂ] H) ∘L A ∘L
        ((expUnitary hH (-t) : H ≃L[ℂ] H) : H →L[ℂ] H)) := by
  rw [canonicalEvolution, ExpectationFamily.conjugate_apply, adjoint_expUnitary]

namespace HallDensityMatrix

/--
The Hall density-matrix system of a self-adjoint Hamiltonian Ĥ, built from the canonical
fields.

Blueprint: thrm:nonempty-hall-density-matrix
-/
noncomputable def canonical {Hm : H →ₗ.[ℂ] H} (hH : IsSelfAdjoint Hm) : HallDensityMatrix H where
  hamiltonian := Hm
  hamiltonian_isSelfAdjoint := hH
  distribution := canonicalDistribution
  distribution_apply := canonicalDistribution_apply
  collapse := canonicalCollapse
  collapse_apply := canonicalCollapse_apply
  evolution := canonicalEvolution hH
  evolution_apply := canonicalEvolution_apply hH

/--
A Hall density-matrix system is determined by its Hamiltonian: if S.hamiltonian =
S'.hamiltonian then S = S'.

Blueprint: thrm:hall-density-matrix-ext
-/
theorem ext {S S' : HallDensityMatrix H} (h : S.hamiltonian = S'.hamiltonian) : S = S' := by
  obtain ⟨H₁, hs₁, d₁, da₁, c₁, ca₁, e₁, ea₁⟩ := S
  obtain ⟨H₂, hs₂, d₂, da₂, c₂, ca₂, e₂, ea₂⟩ := S'
  subst h
  obtain rfl : d₁ = d₂ := by
    funext Φ A hA
    ext E hE
    rw [da₁ _ _ _ _ hE, da₂ _ _ _ _ hE]
  obtain rfl : c₁ = c₂ := by
    funext Φ A hA Δ hΔ hpos
    exact ExpectationFamily.ext fun B => by rw [ca₁, ca₂]
  obtain rfl : e₁ = e₂ := by
    funext t Φ
    exact ExpectationFamily.ext fun B => by rw [ea₁, ea₂]
  rfl

/--
For every self-adjoint operator Ĥ there is a Hall density-matrix system with Hamiltonian Ĥ.

Blueprint: thrm:nonempty-hall-density-matrix
-/
theorem exists_hamiltonian_eq {Hm : H →ₗ.[ℂ] H} (hH : IsSelfAdjoint Hm) :
    ∃ S : HallDensityMatrix H, S.hamiltonian = Hm :=
  ⟨canonical hH, rfl⟩

/--
Hall density-matrix systems exist, for instance with Hamiltonian Ĥ = 0.

Blueprint: thrm:nonempty-hall-density-matrix
-/
instance instNonempty : Nonempty (HallDensityMatrix H) :=
  ⟨canonical isSelfAdjoint_zero_linearPMap⟩

end HallDensityMatrix

end DensityMatrix
end Hall
end QM
end Hilbert6
