/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.Spectral.Unbounded.FunctionalCalculus

/-!
# Families of expectation values

This file formalises the states of the density-matrix axioms of Section 19.4 of Hall,
*Quantum Theory for Mathematicians* (GTM 267): Hall's *families of expectation values*
(Definition 19.6), the vector states of unit vectors (Proposition 19.10), pure and mixed states
(Definition 19.11), and the compressions of a state by a bounded operator, of which the
post-measurement state of Axiom 7 (the Lüders state) and the evolved state of Axiom 8 (the
state conjugated by a unitary) are instances.

A state is a functional `Φ : 𝓑(H) → ℂ` rather than a density matrix `ρ`; Hall's Proposition 19.8
and Theorem 19.9 identify the two through `Φ(A) = trace(ρ A)`
(`Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily.equivDensityMatrix`, in
`Hilbert6/QM/Hall/DensityMatrix/DensityMatrix.lean`).

## Main definitions

* `Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily` (`def:hall-19.6`): a family of
  expectation values, the states of the axioms.
* `Hilbert6.QM.Hall.DensityMatrix.vectorState` (`def:hall-vector-state`): the state
  `A ↦ ⟪ψ, Aψ⟫` of a unit vector `ψ`.
* `Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily.IsPure`,
  `Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily.IsMixed` (`def:hall-19.11`).
* `Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily.compress`
  (`lmm:compressed-expectation-family`): the state `B ↦ Φ(VBV*)/Φ(VV*)`.
* `Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily.luders`
  (`lmm:luders-expectation-family`): the state `B ↦ Φ(EBE)/Φ(E)` of a projection `E`.
* `Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily.conjugate`
  (`lmm:conjugated-expectation-family`): the state `A ↦ Φ(VAV*)` of a unitary `V`.

## Implementation notes

* Positivity (Hall's condition (3)) is stated as `0 ≤ A → 0 ≤ Φ A`, with the Loewner order on
  `H →L[ℂ] H` (`0 ≤ A` iff `A` is positive, `ContinuousLinearMap.nonneg_iff_isPositive`) and the
  partial order of `ComplexOrder` on `ℂ` (`0 ≤ z` iff `z` is real and non-negative).
* The constructions `vectorState` and `compress` have genuine bodies; the proofs that they
  satisfy the axioms of a family of expectation values are separate lemmas.
-/

namespace Hilbert6
namespace QM
namespace Hall
namespace DensityMatrix

open scoped InnerProductSpace ComplexOrder Topology
open Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/--
A family of expectation values on H (Hall, Definition 19.6): a complex-linear functional Φ on the
bounded operators with Φ(𝟙) = 1, non-negative on non-negative self-adjoint operators, and
sequentially continuous for strong operator convergence.

These are the states of Hall's density-matrix axioms: Φ(A) is the expectation value of the
bounded observable A. They are Hall's conditions (1), (3) and (4); Hall's condition (2), that
Φ(A) is real for self-adjoint A, follows (`ExpectationFamily.apply_isSelfAdjoint`). Two states
are equal exactly when their values agree (`ExpectationFamily.ext`).

Implementation note: the order on `H →L[ℂ] H` is the Loewner order, for which `0 ≤ A` means
that A is self-adjoint and non-negative, and the order on `ℂ` is that of `ComplexOrder`, for
which `0 ≤ z` means that z is real and non-negative. The separability of H is part of the
setting of the axioms; no field uses it.

Blueprint: def:hall-19.6
-/
structure ExpectationFamily (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] where
  /-- The underlying complex-linear functional Φ on the bounded operators. -/
  toLinearMap : (H →L[ℂ] H) →ₗ[ℂ] ℂ
  /-- Normalisation: Φ(𝟙) = 1. -/
  map_one : toLinearMap 1 = 1
  /-- Positivity: Φ(A) is real and non-negative for every non-negative self-adjoint A. -/
  nonneg : ∀ A : H →L[ℂ] H, 0 ≤ A → 0 ≤ toLinearMap A
  /-- Strong sequential continuity: if A_n ψ → B ψ for every ψ, then Φ(A_n) → Φ(B). -/
  tendsto : ∀ (A : ℕ → H →L[ℂ] H) (B : H →L[ℂ] H),
    (∀ ψ : H, Tendsto (fun n => A n ψ) atTop (𝓝 (B ψ))) →
      Tendsto (fun n => toLinearMap (A n)) atTop (𝓝 (toLinearMap B))

namespace ExpectationFamily

/-- A family of expectation values is applied to a bounded operator as a function.

Blueprint: def:hall-19.6 -/
instance instFunLike : FunLike (ExpectationFamily H) (H →L[ℂ] H) ℂ where
  coe Φ := Φ.toLinearMap
  coe_injective Φ Ψ h := by
    cases Φ; cases Ψ; congr; exact LinearMap.ext (congrFun h)

/-- A family of expectation values is a complex-linear map on bounded operators.

Blueprint: def:hall-19.6 -/
instance instLinearMapClass : LinearMapClass (ExpectationFamily H) ℂ (H →L[ℂ] H) ℂ where
  map_add Φ := Φ.toLinearMap.map_add
  map_smulₛₗ Φ := Φ.toLinearMap.map_smul

/-- The underlying linear map of a family of expectation values has the same values.

Blueprint: def:hall-19.6 -/
@[simp]
theorem coe_toLinearMap (Φ : ExpectationFamily H) : ⇑Φ.toLinearMap = Φ := rfl

/-- Two states are equal exactly when they take the same value on every bounded operator. -/
@[ext]
theorem ext {Φ Ψ : ExpectationFamily H} (h : ∀ A : H →L[ℂ] H, Φ A = Ψ A) : Φ = Ψ :=
  DFunLike.ext _ _ h

/--
A state is real on self-adjoint operators and bounded there by the norm:
Im Φ(A) = 0 and −‖A‖ ≤ Re Φ(A) ≤ ‖A‖.

This is Hall's condition (2) of Definition 19.6, which follows from linearity and positivity.

Blueprint: lmm:hall-19.6-real
-/
theorem apply_isSelfAdjoint (Φ : ExpectationFamily H) {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    (Φ A).im = 0 ∧ -‖A‖ ≤ (Φ A).re ∧ (Φ A).re ≤ ‖A‖ := by
  have hc : Φ (algebraMap ℝ (H →L[ℂ] H) ‖A‖) = ‖A‖ := by
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, map_smul, ← coe_toLinearMap,
      Φ.map_one, smul_eq_mul, mul_one]
  have h1 := Φ.nonneg _ (sub_nonneg.2 (hA.le_algebraMap_norm_self A))
  have h2 := Φ.nonneg _ (sub_nonneg.2 (hA.neg_algebraMap_norm_le_self A))
  rw [coe_toLinearMap, map_sub, hc, Complex.nonneg_iff] at h1
  rw [coe_toLinearMap, sub_neg_eq_add, map_add, hc, Complex.nonneg_iff] at h2
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im] at h1 h2
  exact ⟨by linarith, by linarith, by linarith⟩

/--
A state takes values in [0, 1] on orthogonal projections: Φ(P) is real and 0 ≤ Φ(P) ≤ 1.

Implementation note: the conclusion is stated in the order of `ComplexOrder`, in which
0 ≤ z ≤ 1 says that z is a real number in [0, 1].

Blueprint: lmm:hall-19.6-projection
-/
theorem apply_isStarProjection (Φ : ExpectationFamily H) {P : H →L[ℂ] H}
    (hP : IsStarProjection P) : 0 ≤ Φ P ∧ Φ P ≤ 1 :=
  ⟨Φ.nonneg P hP.nonneg, sub_nonneg.mp <| by
    simpa [map_sub, Φ.map_one] using Φ.nonneg _ hP.one_sub.nonneg⟩

/--
On a spectral projection μ^A(E) of a self-adjoint operator A, a state is real with real part in
[0, 1].

This is the final sentence of the blueprint lemma, the case P = μ^A(E) of
`apply_isStarProjection`.

Blueprint: lmm:hall-19.6-projection
-/
theorem apply_spectralMeasure (Φ : ExpectationFamily H) {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (E : Set ℝ) :
    (Φ (Spectral.Unbounded.spectralMeasure hA E)).im = 0 ∧
      (Φ (Spectral.Unbounded.spectralMeasure hA E)).re ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := Φ.apply_isStarProjection
    ((Spectral.Unbounded.spectralMeasure hA).isStarProjection_apply E)
  rw [Complex.nonneg_iff] at h0
  rw [Complex.le_def] at h1
  exact ⟨h0.2.symm, h0.1, by simpa using h1.1⟩

/--
A state is continuous along sequences converging in operator norm: if ‖B_n − B‖ → 0 then
Φ(B_n) → Φ(B).

Blueprint: lmm:state-norm-continuous
-/
theorem tendsto_of_tendsto_norm (Φ : ExpectationFamily H) {B : ℕ → H →L[ℂ] H}
    {B₀ : H →L[ℂ] H} (hB : Tendsto B atTop (𝓝 B₀)) :
    Tendsto (fun n => Φ (B n)) atTop (𝓝 (Φ B₀)) :=
  Φ.tendsto B B₀ fun ψ => ((continuous_eval_const ψ).tendsto B₀).comp hB

end ExpectationFamily

/-! ### Vector states -/

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/--
For a unit vector ψ, the vector-state functional satisfies Φ_ψ(𝟙) = ⟪ψ, ψ⟫ = 1.

Blueprint: prpstn:hall-19.10
-/
theorem vectorState_map_one {ψ : H} (hψ : ‖ψ‖ = 1) :
    ⟪ψ, (1 : H →L[ℂ] H) ψ⟫_ℂ = 1 := by
  simp [inner_self_eq_norm_sq_to_K, hψ]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/--
The vector-state functional is non-negative on non-negative operators: 0 ≤ ⟪ψ, Aψ⟫.

Blueprint: prpstn:hall-19.10
-/
theorem vectorState_nonneg (ψ : H) (A : H →L[ℂ] H) (hA : 0 ≤ A) : 0 ≤ ⟪ψ, A ψ⟫_ℂ :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).inner_nonneg_right ψ

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/--
The vector-state functional is strongly sequentially continuous: if A_n φ → B φ for every φ,
then ⟪ψ, A_n ψ⟫ → ⟪ψ, B ψ⟫.

Blueprint: prpstn:hall-19.10
-/
theorem vectorState_tendsto (ψ : H) (A : ℕ → H →L[ℂ] H) (B : H →L[ℂ] H)
    (hA : ∀ φ : H, Tendsto (fun n => A n φ) atTop (𝓝 (B φ))) :
    Tendsto (fun n => ⟪ψ, A n ψ⟫_ℂ) atTop (𝓝 ⟪ψ, B ψ⟫_ℂ) :=
  tendsto_const_nhds.inner (hA ψ)

/--
The vector state Φ_ψ(A) = ⟪ψ, Aψ⟫ of a unit vector ψ.

It is the state form of the density matrix |ψ⟩⟨ψ|, by Hall's Proposition 19.10
(trace(|ψ⟩⟨ψ| A) = ⟪ψ, Aψ⟫). That it is a family of expectation values is
`vectorState_map_one`, `vectorState_nonneg` and `vectorState_tendsto`.

Implementation note: the functional is the composite of evaluation at ψ,
`ContinuousLinearMap.apply`, with `innerSL ℂ ψ`, so its linearity is definitional.

Blueprint: def:hall-vector-state
-/
noncomputable def vectorState (ψ : H) (hψ : ‖ψ‖ = 1) : ExpectationFamily H where
  toLinearMap := (innerSL ℂ ψ).toLinearMap ∘ₗ (ContinuousLinearMap.apply ℂ H ψ).toLinearMap
  map_one := vectorState_map_one hψ
  nonneg := vectorState_nonneg ψ
  tendsto := vectorState_tendsto ψ

/-- The vector state of `ψ` takes the value `⟪ψ, A ψ⟫` at `A`.

Blueprint: def:hall-vector-state -/
@[simp]
theorem vectorState_apply (ψ : H) (hψ : ‖ψ‖ = 1) (A : H →L[ℂ] H) :
    vectorState ψ hψ A = ⟪ψ, A ψ⟫_ℂ := rfl

/--
A vector state ignores the phase: for a unit vector ψ and θ ∈ ℝ, e^{iθ}ψ is a unit vector and
Φ_{e^{iθ}ψ} = Φ_ψ.

Blueprint: lmm:vector-state-phase
-/
theorem vectorState_exp_smul {ψ : H} (hψ : ‖ψ‖ = 1) (θ : ℝ) :
    ∃ h : ‖Complex.exp (θ * Complex.I) • ψ‖ = 1,
      vectorState (Complex.exp (θ * Complex.I) • ψ) h = vectorState ψ hψ := by
  refine ⟨by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, hψ], ?_⟩
  ext A
  simp only [vectorState_apply, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
    Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]
  simp

namespace ExpectationFamily

/--
A state is pure if it is the vector state Φ_ψ of some unit vector ψ (Hall, Definition 19.11).

Hall's other characterisations, as the extreme points of the convex set of states and as the
density matrices with ρ² = ρ, are not formalised; the density matrix of a vector state is
`|ψ⟩⟨ψ|` (`toOperator_densityMatrix_vectorState`).

Blueprint: def:hall-19.11
-/
def IsPure (Φ : ExpectationFamily H) : Prop :=
  ∃ (ψ : H) (hψ : ‖ψ‖ = 1), Φ = vectorState ψ hψ

/--
A state is mixed if it is not pure (Hall, Definition 19.11).

Blueprint: def:hall-19.11
-/
def IsMixed (Φ : ExpectationFamily H) : Prop :=
  ¬Φ.IsPure

/-! ### Compressed states -/

/--
Conjugating by a bounded operator V preserves positivity: if 0 ≤ B then Φ(VBV*) is real and
non-negative; in particular so is Φ(VV*).

Blueprint: lmm:conjugation-positive-continuous
-/
theorem nonneg_apply_conj (Φ : ExpectationFamily H) (V : H →L[ℂ] H) {B : H →L[ℂ] H}
    (hB : 0 ≤ B) : 0 ≤ Φ (V ∘L B ∘L ContinuousLinearMap.adjoint V) :=
  Φ.nonneg _ <| ContinuousLinearMap.nonneg_iff_isPositive.mpr <|
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hB).conj_adjoint V

/--
For a bounded operator V, Φ(VV*) is real and non-negative.

Blueprint: lmm:conjugation-positive-continuous
-/
theorem nonneg_apply_comp_adjoint (Φ : ExpectationFamily H) (V : H →L[ℂ] H) :
    0 ≤ Φ (V ∘L ContinuousLinearMap.adjoint V) := by
  simpa [ContinuousLinearMap.one_def] using Φ.nonneg_apply_conj V (zero_le_one' (H →L[ℂ] H))

/--
Conjugating by a bounded operator V preserves strong sequential continuity: if B_n ψ → B ψ for
every ψ, then Φ(VB_nV*) → Φ(VBV*).

Blueprint: lmm:conjugation-positive-continuous
-/
theorem tendsto_apply_conj (Φ : ExpectationFamily H) (V : H →L[ℂ] H) (B : ℕ → H →L[ℂ] H)
    (B₀ : H →L[ℂ] H) (hB : ∀ ψ : H, Tendsto (fun n => B n ψ) atTop (𝓝 (B₀ ψ))) :
    Tendsto (fun n => Φ (V ∘L B n ∘L ContinuousLinearMap.adjoint V)) atTop
      (𝓝 (Φ (V ∘L B₀ ∘L ContinuousLinearMap.adjoint V))) :=
  Φ.tendsto _ _ fun _ => (V.continuous.tendsto _).comp (hB _)

/--
The compressed functional B ↦ Φ(VBV*)/Φ(VV*) as a complex-linear map.

Implementation note: B ↦ VBV* is `LinearMap.mulRight ℂ V* ∘ₗ LinearMap.mulLeft ℂ V`, and the
division by Φ(VV*) is multiplication on the right by its inverse, so linearity is definitional.

Blueprint: lmm:compressed-expectation-family
-/
noncomputable def compressLinearMap (Φ : ExpectationFamily H) (V : H →L[ℂ] H) :
    (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
  LinearMap.mulRight ℂ (Φ (V ∘L ContinuousLinearMap.adjoint V))⁻¹ ∘ₗ Φ.toLinearMap ∘ₗ
    LinearMap.mulRight ℂ (ContinuousLinearMap.adjoint V) ∘ₗ LinearMap.mulLeft ℂ V

/-- The compression of `Φ` by `V` takes the value `Φ (V B V†) / Φ (V V†)` at `B`.

Blueprint: lmm:compressed-expectation-family -/
theorem compressLinearMap_apply (Φ : ExpectationFamily H) (V B : H →L[ℂ] H) :
    compressLinearMap Φ V B =
      Φ (V ∘L B ∘L ContinuousLinearMap.adjoint V) / Φ (V ∘L ContinuousLinearMap.adjoint V) := by
  rw [div_eq_mul_inv]
  rfl

/--
The compressed functional is normalised: Φ^V(𝟙) = 1 when Re Φ(VV*) > 0.

Blueprint: lmm:compressed-expectation-family
-/
theorem compressLinearMap_map_one (Φ : ExpectationFamily H) {V : H →L[ℂ] H}
    (hV : 0 < (Φ (V ∘L ContinuousLinearMap.adjoint V)).re) :
    compressLinearMap Φ V 1 = 1 := by
  rw [compressLinearMap_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  exact div_self fun h => by simp [h] at hV

/--
The compressed functional is non-negative on non-negative operators when Re Φ(VV*) > 0.

The hypothesis Re Φ(VV*) > 0 is not needed for non-negativity; it is kept so that the three
conditions of `compress` take the same hypotheses.

Blueprint: lmm:compressed-expectation-family
-/
@[nolint unusedArguments]
theorem compressLinearMap_nonneg (Φ : ExpectationFamily H) {V : H →L[ℂ] H}
    (hV : 0 < (Φ (V ∘L ContinuousLinearMap.adjoint V)).re) (B : H →L[ℂ] H) (hB : 0 ≤ B) :
    0 ≤ compressLinearMap Φ V B := by
  rw [compressLinearMap_apply]
  exact div_nonneg (Φ.nonneg_apply_conj V hB) (Φ.nonneg_apply_comp_adjoint V)

/--
The compressed functional is strongly sequentially continuous.

Blueprint: lmm:compressed-expectation-family
-/
theorem compressLinearMap_tendsto (Φ : ExpectationFamily H) (V : H →L[ℂ] H)
    (B : ℕ → H →L[ℂ] H) (B₀ : H →L[ℂ] H)
    (hB : ∀ ψ : H, Tendsto (fun n => B n ψ) atTop (𝓝 (B₀ ψ))) :
    Tendsto (fun n => compressLinearMap Φ V (B n)) atTop (𝓝 (compressLinearMap Φ V B₀)) := by
  simpa only [compressLinearMap_apply] using (Φ.tendsto_apply_conj V B B₀ hB).div_const _

/--
The compression Φ^V(B) = Φ(VBV*)/Φ(VV*) of a state Φ by a bounded operator V with
Re Φ(VV*) > 0, a family of expectation values.

The post-measurement state of Axiom 7 (`luders`) and the evolved state of Axiom 8
(`conjugate`) are both compressions. That it is a state is `compressLinearMap_map_one`,
`compressLinearMap_nonneg` and `compressLinearMap_tendsto`; its values are `compress_apply`.

Blueprint: lmm:compressed-expectation-family
-/
noncomputable def compress (Φ : ExpectationFamily H) (V : H →L[ℂ] H)
    (hV : 0 < (Φ (V ∘L ContinuousLinearMap.adjoint V)).re) : ExpectationFamily H where
  toLinearMap := compressLinearMap Φ V
  map_one := compressLinearMap_map_one Φ hV
  nonneg := compressLinearMap_nonneg Φ hV
  tendsto := compressLinearMap_tendsto Φ V

/--
The values of the compressed state: Φ^V(B) = Φ(VBV*)/Φ(VV*).

Blueprint: lmm:compressed-expectation-family
-/
theorem compress_apply (Φ : ExpectationFamily H) (V : H →L[ℂ] H)
    (hV : 0 < (Φ (V ∘L ContinuousLinearMap.adjoint V)).re) (B : H →L[ℂ] H) :
    compress Φ V hV B =
      Φ (V ∘L B ∘L ContinuousLinearMap.adjoint V) / Φ (V ∘L ContinuousLinearMap.adjoint V) :=
  compressLinearMap_apply Φ V B

/-! ### The Lüders state -/

/--
For an orthogonal projection E with Re Φ(E) > 0, also Re Φ(EE*) > 0, since EE* = E.

Blueprint: lmm:luders-expectation-family
-/
theorem re_apply_comp_adjoint_pos_of_isStarProjection (Φ : ExpectationFamily H)
    {E : H →L[ℂ] H} (hE : IsStarProjection E) (hpos : 0 < (Φ E).re) :
    0 < (Φ (E ∘L ContinuousLinearMap.adjoint E)).re := by
  have hadj : ContinuousLinearMap.adjoint E = E := hE.isSelfAdjoint
  rwa [hadj, ← ContinuousLinearMap.mul_def, hE.isIdempotentElem.eq]

/--
The Lüders state Φ_E(B) = Φ(EBE)/Φ(E) of a state Φ and an orthogonal projection E with
Re Φ(E) > 0: the state after a measurement whose outcome corresponds to E.

It is the compression of Φ by V = E (`compress`); its values are `luders_apply`.

Blueprint: lmm:luders-expectation-family
-/
noncomputable def luders (Φ : ExpectationFamily H) (E : H →L[ℂ] H) (hE : IsStarProjection E)
    (hpos : 0 < (Φ E).re) : ExpectationFamily H :=
  compress Φ E (re_apply_comp_adjoint_pos_of_isStarProjection Φ hE hpos)

/--
The values of the Lüders state: Φ_E(B) = Φ(EBE)/Φ(E).

Blueprint: lmm:luders-expectation-family
-/
theorem luders_apply (Φ : ExpectationFamily H) (E : H →L[ℂ] H) (hE : IsStarProjection E)
    (hpos : 0 < (Φ E).re) (B : H →L[ℂ] H) :
    luders Φ E hE hpos B = Φ (E ∘L B ∘L E) / Φ E := by
  have hadj : ContinuousLinearMap.adjoint E = E := hE.isSelfAdjoint
  simp only [luders, compress_apply, hadj, ← ContinuousLinearMap.mul_def,
    hE.isIdempotentElem.eq]

/-! ### Conjugation by a unitary -/

/--
For a unitary V, Re Φ(VV*) = Re Φ(𝟙) = 1 > 0.

Blueprint: lmm:conjugated-expectation-family
-/
theorem re_apply_comp_adjoint_pos_of_mem_unitary (Φ : ExpectationFamily H) {V : H →L[ℂ] H}
    (hV : V ∈ unitary (H →L[ℂ] H)) : 0 < (Φ (V ∘L ContinuousLinearMap.adjoint V)).re := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def,
    Unitary.mul_star_self_of_mem hV, ← coe_toLinearMap, Φ.map_one, Complex.one_re]
  exact one_pos

/--
The state A ↦ Φ(VAV*) obtained by conjugating a state Φ with a unitary V.

It is the compression of Φ by V (`compress`), whose normalisation Φ(VV*) = 1; its values are
`conjugate_apply`. The evolved state of Axiom 8 is the case V = e^{itĤ}.

Blueprint: lmm:conjugated-expectation-family
-/
noncomputable def conjugate (Φ : ExpectationFamily H) (V : H →L[ℂ] H)
    (hV : V ∈ unitary (H →L[ℂ] H)) : ExpectationFamily H :=
  compress Φ V (re_apply_comp_adjoint_pos_of_mem_unitary Φ hV)

/--
The values of the conjugated state: A ↦ Φ(VAV*).

Blueprint: lmm:conjugated-expectation-family
-/
theorem conjugate_apply (Φ : ExpectationFamily H) (V : H →L[ℂ] H)
    (hV : V ∈ unitary (H →L[ℂ] H)) (A : H →L[ℂ] H) :
    conjugate Φ V hV A = Φ (V ∘L A ∘L ContinuousLinearMap.adjoint V) := by
  rw [conjugate, compress_apply, ← ContinuousLinearMap.star_eq_adjoint,
    ← ContinuousLinearMap.mul_def V (star V), Unitary.mul_star_self_of_mem hV,
    ← coe_toLinearMap, Φ.map_one, div_one]

end ExpectationFamily

end DensityMatrix
end Hall
end QM
end Hilbert6
