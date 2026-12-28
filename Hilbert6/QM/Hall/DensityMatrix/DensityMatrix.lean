/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.Operators.TraceClass
import Hilbert6.QM.Hall.DensityMatrix.Axioms
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Density matrices

This file formalises the density matrices of Section 19.3 of Hall, *Quantum Theory for
Mathematicians* (GTM 267), and their identification with the families of expectation values of
Section 19.4 (Proposition 19.8 and Theorem 19.9).

A density matrix is a non-negative operator `ρ` with `tr⁺(ρ) = 1`. Its state is the family of
expectation values `Φ_ρ(A) = tr(ρ A)`. Conversely, the density matrix `ρ_Φ` of a family of
expectation values `Φ` on a separable space is the operator with matrix elements
`⟪ψ, ρ_Φ φ⟫ = Φ(|φ⟩⟨ψ|)`, and the two constructions are mutually inverse.

## Main definitions

* `Hilbert6.DensityMatrix` (`def:hall-19.7`): a density matrix.
* `Hilbert6.DensityMatrix.state` (`def:density-matrix-state`): the state `Φ_ρ` of `ρ`.
* `Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily.densityMatrix`
  (`def:state-density-matrix`): the density matrix `ρ_Φ` of a state `Φ`.
* `Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily.equivDensityMatrix` (`def:hall-19.9`): the
  density-matrix correspondence `𝒮(H) ≃ 𝒟(H)`.

## Main statements

* `Hilbert6.DensityMatrix.hall_19_8` (`prpstn:hall-19.8`).
* `Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily.hall_19_9` (`thrm:hall-19.9`).
* `Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.distribution_eq_trace`
  (`crllr:born-rule-density-matrix`).

## Implementation notes

* Hall's `|φ⟩⟨ψ|` is `InnerProductSpace.rankOne ℂ φ ψ`, the operator `χ ↦ ⟪ψ, χ⟫ φ`, linear in
  `φ` and conjugate-linear in `ψ`.
* Non-negativity of an operator is `ContinuousLinearMap.IsPositive`, as in
  `Hilbert6.Operators.TraceClass`; the positivity field of `ExpectationFamily` uses the Loewner
  order `0 ≤ A`, and the two agree by `ContinuousLinearMap.nonneg_iff_isPositive`.
-/

namespace Hilbert6

open scoped InnerProductSpace InnerProduct ENNReal ComplexOrder Topology
open Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {J : Type*}

/-- A **density matrix** on `H` (Hall, Definition 19.7): a non-negative operator `ρ` with
`tr⁺(ρ) = 1`. Such an operator is self-adjoint, and trace class with `tr(ρ) = 1`
(`DensityMatrix.isTraceClass_and_trace_eq_one`). If `H = {0}`, no density matrix exists.

Blueprint: def:hall-19.7 -/
structure DensityMatrix (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The operator `ρ`. -/
  toOperator : H →L[ℂ] H
  /-- Non-negativity: `ρ ≥ 0`. -/
  isPositive : toOperator.IsPositive
  /-- Normalisation: `tr⁺(ρ) = 1` in `[0, ∞]`. -/
  traceNonneg_eq_one : traceNonneg toOperator = 1

/-! ### Traces against rank-one operators -/

/-- **The trace of a rank-one operator.** `tr(|φ⟩⟨ψ|) = ⟪ψ, φ⟫`.

Blueprint: lmm:trace-rank-one -/
theorem trace_rankOne (φ ψ : H) :
    trace (InnerProductSpace.rankOne ℂ φ ψ) = ⟪ψ, φ⟫_ℂ := by
  simp only [trace, InnerProductSpace.rankOne_apply, inner_smul_right]
  exact (traceBasis H).tsum_inner_mul_inner ψ φ

/-- **Hall's Exercise 2, left factor.** `tr(T |φ⟩⟨ψ|) = ⟪ψ, T φ⟫`.

Blueprint: lmm:trace-mul-rank-one -/
theorem trace_comp_rankOne (T : H →L[ℂ] H) (φ ψ : H) :
    trace (T ∘L InnerProductSpace.rankOne ℂ φ ψ) = ⟪ψ, T φ⟫_ℂ := by
  rw [InnerProductSpace.comp_rankOne, trace_rankOne]

/-- **Hall's Exercise 2, right factor.** `tr(|φ⟩⟨ψ| T) = ⟪ψ, T φ⟫`.

Blueprint: lmm:trace-mul-rank-one -/
theorem trace_rankOne_comp (T : H →L[ℂ] H) (φ ψ : H) :
    trace (InnerProductSpace.rankOne ℂ φ ψ ∘L T) = ⟪ψ, T φ⟫_ℂ := by
  rw [InnerProductSpace.rankOne_comp, trace_rankOne, ContinuousLinearMap.adjoint_inner_left]

/-- **Hall's Proposition 19.10, trace form.** `tr(|ψ⟩⟨ψ| A) = ⟪ψ, A ψ⟫` for every `ψ` and
every bounded `A`.

Blueprint: prpstn:hall-19.10-trace -/
theorem trace_rankOne_self_comp (ψ : H) (A : H →L[ℂ] H) :
    trace (InnerProductSpace.rankOne ℂ ψ ψ ∘L A) = ⟪ψ, A ψ⟫_ℂ :=
  trace_rankOne_comp A ψ ψ

/-! ### Operators of finite trace -/

/-- **The square root of an operator of finite trace.** If `ρ ≥ 0` and `tr⁺(ρ) < ∞`, then for
every Hilbert basis `{e_j}`, `√ρ` has finite Hilbert–Schmidt sum in `{e_j}`, and
`∑_j ‖√ρ e_j‖² = (tr⁺ ρ).toReal` as a convergent real series.

Blueprint: lmm:sqrt-finite-trace-hs -/
theorem hasSum_norm_sq_sqrt_apply {ρ : H →L[ℂ] H} (hρ : ρ.IsPositive)
    (hfin : traceNonneg ρ < ∞) (e : HilbertBasis J ℂ H) :
    ∑' j, ‖CFC.sqrt ρ (e j)‖ₑ ^ 2 < ∞ ∧
      HasSum (fun j => ‖CFC.sqrt ρ (e j)‖ ^ 2) (traceNonneg ρ).toReal := by
  have h := (traceNonneg_eq_tsum hρ e).2
  have hlt : ∑' j, ‖CFC.sqrt ρ (e j)‖ₑ ^ 2 < ∞ := h ▸ hfin
  obtain ⟨hs, heq⟩ := summable_norm_sq_of_tsum_enorm_sq_lt_top e hlt
  exact ⟨hlt, h ▸ heq ▸ hs.hasSum⟩

/-- **The square-root pairing.** If `ρ ≥ 0` and `tr⁺(ρ) < ∞`, then for every Hilbert basis
`{e_j}` and every bounded `A`, `tr(ρ A) = ∑_j ⟪√ρ e_j, A √ρ e_j⟫`.

Blueprint: lmm:trace-density-mul-sqrt -/
theorem trace_comp_eq_tsum_inner_sqrt {ρ : H →L[ℂ] H} (hρ : ρ.IsPositive)
    (hfin : traceNonneg ρ < ∞) (e : HilbertBasis J ℂ H) (A : H →L[ℂ] H) :
    trace (ρ ∘L A) = ∑' j, ⟪CFC.sqrt ρ (e j), A (CFC.sqrt ρ (e j))⟫_ℂ := by
  obtain ⟨-, hadj, hsq, -⟩ := sqrt_inner_eq_norm_sq hρ
  have hX := (hasSum_norm_sq_sqrt_apply hρ hfin e).1
  have hY : ∑' j, ‖(CFC.sqrt ρ ∘L A) (e j)‖ₑ ^ 2 < ∞ :=
    (tsum_enorm_sq_comp_right_le e A (CFC.sqrt ρ)).trans_lt
      (ENNReal.mul_lt_top (by simp) hX)
  have hρA : ρ ∘L A = (CFC.sqrt ρ)† ∘L (CFC.sqrt ρ ∘L A) := by
    rw [← ContinuousLinearMap.comp_assoc, hsq]
  obtain ⟨-, h1, h2, -⟩ := trace_adjoint_comp e e hX hY
  rw [hρA, h1, h2, tsum_inner_apply_apply_eq_adjoint e e hX hY]
  refine tsum_congr fun j => ?_
  rw [ContinuousLinearMap.adjoint_comp, hadj, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left]

omit [CompleteSpace H] in
/-- **Diagonal matrix elements are bounded by the norm.** `|⟪x, B x⟫| ≤ ‖B‖ ‖x‖²`.

Blueprint: lmm:inner-apply-self-le -/
theorem norm_inner_apply_self_le (B : H →L[ℂ] H) (x : H) :
    ‖⟪x, B x⟫_ℂ‖ ≤ ‖B‖ * ‖x‖ ^ 2 :=
  (norm_inner_le_norm x (B x)).trans <| by
    nlinarith [B.le_opNorm x, norm_nonneg x]

omit [CompleteSpace H] in
/-- **An operator is determined by its matrix elements.** If `⟪ψ, ρ φ⟫ = ⟪ψ, σ φ⟫` for all
`φ, ψ`, then `ρ = σ`; in particular the operator of
`ExpectationFamily.exists_operator_inner_apply` is unique.

Blueprint: lmm:state-operator-unique -/
theorem ext_inner_apply {ρ σ : H →L[ℂ] H} (h : ∀ φ ψ : H, ⟪ψ, ρ φ⟫_ℂ = ⟪ψ, σ φ⟫_ℂ) :
    ρ = σ :=
  ContinuousLinearMap.ext fun φ => ext_inner_left ℂ fun ψ => h φ ψ

/-! ### Orthonormal families -/

section Orthonormal

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Orthonormal vectors are uniformly separated.** For an orthonormal family `{v_i}` and
`i ≠ j`, `‖v_i − v_j‖² = 2`, so `1 ≤ ‖v_i − v_j‖`.

Blueprint: lmm:orthonormal-dist -/
theorem norm_sub_sq_eq_two_of_orthonormal {v : ι → E} (hv : Orthonormal 𝕜 v) {i j : ι}
    (hij : i ≠ j) : ‖v i - v j‖ ^ 2 = 2 ∧ 1 ≤ ‖v i - v j‖ := by
  have h := @norm_sub_sq 𝕜 E _ _ _ (v i) (v j)
  rw [hv.1 i, hv.1 j, hv.2 hij, map_zero] at h
  have h2 : ‖v i - v j‖ ^ 2 = 2 := by rw [h]; norm_num
  exact ⟨h2, by nlinarith [norm_nonneg (v i - v j)]⟩

/-- **An orthonormal family in a separable space is countable.** If `E` is separable and
`{v_i}_{i ∈ ι}` is orthonormal, then `ι` is countable; in particular so is the index type of
every Hilbert basis of `E`.

Blueprint: lmm:orthonormal-countable -/
theorem countable_of_orthonormal [TopologicalSpace.SeparableSpace E] {v : ι → E}
    (hv : Orthonormal 𝕜 v) : Countable ι :=
  Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (v i) (1 / 2))
    (fun _ _ hij => Metric.ball_disjoint_ball <| by
      rw [dist_eq_norm]; linarith [(norm_sub_sq_eq_two_of_orthonormal hv hij).2])
    (fun _ => Metric.isOpen_ball) (fun _ => Metric.nonempty_ball.2 one_half_pos)

end Orthonormal

/-! ### Density matrices -/

namespace DensityMatrix

/-- **Density matrices are determined by their operators.**

Blueprint: lmm:density-matrix-ext -/
@[ext]
theorem ext {ρ σ : DensityMatrix H} (h : ρ.toOperator = σ.toOperator) : ρ = σ := by
  cases ρ; cases σ; cases h; rfl

/-- **A density matrix is trace class with trace one.**

Blueprint: lmm:density-matrix-trace-one -/
theorem isTraceClass_and_trace_eq_one (ρ : DensityMatrix H) :
    IsTraceClass ρ.toOperator ∧ trace ρ.toOperator = 1 := by
  obtain ⟨hTC, -, htr⟩ := trace_eq_traceNonneg ρ.isPositive
    (ρ.traceNonneg_eq_one ▸ ENNReal.one_lt_top)
  exact ⟨hTC, by rw [htr, ρ.traceNonneg_eq_one, ENNReal.toReal_one, Complex.ofReal_one]⟩

/-- **The Hilbert–Schmidt sum of the square root of a density matrix.** For every Hilbert basis
`{e_j}`, `∑_j ‖√ρ e_j‖² = 1`.

Blueprint: lmm:sqrt-finite-trace-hs -/
theorem hasSum_norm_sq_sqrt_toOperator_apply (ρ : DensityMatrix H) (e : HilbertBasis J ℂ H) :
    HasSum (fun j => ‖CFC.sqrt ρ.toOperator (e j)‖ ^ 2) 1 := by
  simpa [ρ.traceNonneg_eq_one] using
    (hasSum_norm_sq_sqrt_apply ρ.isPositive (by simp [ρ.traceNonneg_eq_one]) e).2

/-- **Traces against a density matrix commute.** For every bounded `A`, `ρ A` and `A ρ` are
trace class and `tr(ρ A) = tr(A ρ)`.

Blueprint: lmm:density-trace-mul -/
theorem isTraceClass_comp (ρ : DensityMatrix H) (A : H →L[ℂ] H) :
    IsTraceClass (ρ.toOperator ∘L A) ∧ IsTraceClass (A ∘L ρ.toOperator) ∧
      trace (ρ.toOperator ∘L A) = trace (A ∘L ρ.toOperator) := by
  have h := (isTraceClass_and_trace_eq_one ρ).1
  exact ⟨h.comp_right A, h.comp_left A, h.trace_comp_comm A⟩

/-- **The trace against a density matrix is linear.**
`tr(ρ(cA + B)) = c tr(ρ A) + tr(ρ B)`.

Blueprint: lmm:density-trace-mul -/
theorem trace_comp_smul_add (ρ : DensityMatrix H) (c : ℂ) (A B : H →L[ℂ] H) :
    trace (ρ.toOperator ∘L (c • A + B)) =
      c * trace (ρ.toOperator ∘L A) + trace (ρ.toOperator ∘L B) := by
  have h := (isTraceClass_and_trace_eq_one ρ).1
  rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
    trace_add (((h.comp_right A).smul c).trace_eq_tsum (traceBasis H)).1.of_norm
      ((h.comp_right B).trace_eq_tsum (traceBasis H)).1.of_norm, trace_smul]

/-- **The trace against a density matrix is additive.** `tr(ρ(A + B)) = tr(ρ A) + tr(ρ B)`.

Blueprint: lmm:density-trace-mul -/
theorem trace_comp_add (ρ : DensityMatrix H) (A B : H →L[ℂ] H) :
    trace (ρ.toOperator ∘L (A + B)) = trace (ρ.toOperator ∘L A) + trace (ρ.toOperator ∘L B) := by
  simpa using trace_comp_smul_add ρ 1 A B

/-- **The trace against a density matrix is homogeneous.** `tr(ρ(cA)) = c tr(ρ A)`.

Blueprint: lmm:density-trace-mul -/
theorem trace_comp_smul (ρ : DensityMatrix H) (c : ℂ) (A : H →L[ℂ] H) :
    trace (ρ.toOperator ∘L (c • A)) = c * trace (ρ.toOperator ∘L A) := by
  simpa [trace] using trace_comp_smul_add ρ c A 0

/-- **The state of a density matrix is normalised.** `tr(ρ 𝟙) = 1`.

Blueprint: lmm:density-state-map-one -/
theorem trace_comp_one (ρ : DensityMatrix H) : trace (ρ.toOperator ∘L 1) = 1 := by
  exact (isTraceClass_and_trace_eq_one ρ).2

/-- **The state of a density matrix is positive.** If `A ≥ 0`, then `tr(ρ A)` is real and
non-negative, in the order of `ComplexOrder`.

Blueprint: lmm:density-state-nonneg -/
theorem trace_comp_nonneg (ρ : DensityMatrix H) {A : H →L[ℂ] H} (hA : A.IsPositive) :
    0 ≤ trace (ρ.toOperator ∘L A) := by
  rw [trace_comp_eq_tsum_inner_sqrt ρ.isPositive (by simp [ρ.traceNonneg_eq_one])
    (traceBasis H) A]
  exact tsum_nonneg fun j => hA.inner_nonneg_right _

/-- **The state of a density matrix is strongly sequentially continuous.** If `A_n χ → A χ`
for every `χ`, then `tr(ρ A_n) → tr(ρ A)`.

Blueprint: lmm:density-state-tendsto -/
theorem tendsto_trace_comp (ρ : DensityMatrix H) (A : ℕ → H →L[ℂ] H) (B : H →L[ℂ] H)
    (hA : ∀ χ : H, Tendsto (fun n => A n χ) atTop (𝓝 (B χ))) :
    Tendsto (fun n => trace (ρ.toOperator ∘L A n)) atTop (𝓝 (trace (ρ.toOperator ∘L B))) := by
  have hfin : traceNonneg ρ.toOperator < ∞ := by rw [ρ.traceNonneg_eq_one]; exact ENNReal.one_lt_top
  obtain ⟨C, hC⟩ : ∃ C, ∀ n, ‖A n‖ ≤ C := banach_steinhaus fun x => by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ (hA x))
    exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
  simp only [trace_comp_eq_tsum_inner_sqrt ρ.isPositive hfin (traceBasis H)]
  refine tendsto_tsum_of_dominated_convergence
    ((ρ.hasSum_norm_sq_sqrt_toOperator_apply (traceBasis H)).summable.mul_left C)
    (fun j => tendsto_const_nhds.inner (hA _)) (Eventually.of_forall fun n j => ?_)
  exact (norm_inner_apply_self_le _ _).trans
    (mul_le_mul_of_nonneg_right (hC n) (sq_nonneg _))

variable [TopologicalSpace.SeparableSpace H]

/-- The **state of a density matrix**: the family of expectation values
`Φ_ρ(A) = tr(ρ A)` (Hall, Proposition 19.8). Its normalisation, positivity and strong
sequential continuity are `trace_comp_one`, `trace_comp_nonneg` and `tendsto_trace_comp`.

Blueprint: def:density-matrix-state -/
noncomputable def state (ρ : DensityMatrix H) : QM.Hall.DensityMatrix.ExpectationFamily H where
  toLinearMap :=
    { toFun := fun A => trace (ρ.toOperator ∘L A)
      map_add' := ρ.trace_comp_add
      map_smul' := ρ.trace_comp_smul }
  map_one := ρ.trace_comp_one
  nonneg _ hA := ρ.trace_comp_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.1 hA)
  tendsto := ρ.tendsto_trace_comp

/-- The state of `ρ` takes the value `tr(ρ A)` at `A`.

Blueprint: def:density-matrix-state -/
@[simp]
theorem state_apply (ρ : DensityMatrix H) (A : H →L[ℂ] H) :
    ρ.state A = trace (ρ.toOperator ∘L A) :=
  rfl

/-- **Hall's Proposition 19.8.** `A ↦ tr(ρ A) = tr(A ρ)` is a family of expectation values.

Blueprint: prpstn:hall-19.8 -/
theorem hall_19_8 (ρ : DensityMatrix H) :
    ∃ Φ : QM.Hall.DensityMatrix.ExpectationFamily H, ∀ A : H →L[ℂ] H,
      Φ A = trace (ρ.toOperator ∘L A) ∧ Φ A = trace (A ∘L ρ.toOperator) :=
  ⟨ρ.state, fun A => ⟨rfl, (ρ.isTraceClass_comp A).2.2⟩⟩

/-- **The state of a density matrix on rank-one operators.** `Φ_ρ(|φ⟩⟨ψ|) = ⟪ψ, ρ φ⟫`.

Blueprint: lmm:density-state-rank-one -/
theorem state_rankOne (ρ : DensityMatrix H) (φ ψ : H) :
    ρ.state (InnerProductSpace.rankOne ℂ φ ψ) = ⟪ψ, ρ.toOperator φ⟫_ℂ :=
  trace_comp_rankOne _ φ ψ

/-- **A density matrix is determined by its state.** `Φ_ρ = Φ_σ` implies `ρ = σ`.

Blueprint: lmm:density-state-injective -/
theorem state_injective :
    Function.Injective (state : DensityMatrix H → QM.Hall.DensityMatrix.ExpectationFamily H) :=
  fun ρ σ h => ext <| ext_inner_apply fun φ ψ => by
    rw [← state_rankOne, ← state_rankOne, h]

end DensityMatrix

end Hilbert6

namespace Hilbert6
namespace QM
namespace Hall
namespace DensityMatrix

open scoped InnerProductSpace InnerProduct ENNReal ComplexOrder Topology
open Filter MeasureTheory Spectral.Unbounded

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

namespace ExpectationFamily

/-- **The basis expansion of a state.** For every Hilbert basis `{e_j}` and every bounded `A`,
`∑_j Φ(|e_j⟩⟨e_j| A) = Φ(A)` as an unconditional sum.

Blueprint: lmm:state-basis-sum -/
theorem hasSum_rankOne_comp (Φ : ExpectationFamily H) {ι : Type*}
    (e : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) :
    HasSum (fun j => Φ (InnerProductSpace.rankOne ℂ (e j) (e j) ∘L A)) (Φ A) := by
  have := countable_of_orthonormal e.orthonormal
  refine tendsto_iff_seq_tendsto.2 fun s hs => ?_
  simp_rw [Function.comp_def, ← map_sum]
  refine Φ.tendsto _ _ fun ψ => ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.rankOne_apply, ← e.repr_apply_apply]
  exact (e.hasSum_repr (A ψ)).comp hs

/-- **The basis expansion of a state at the identity.** For every Hilbert basis `{e_j}`,
`∑_j Φ(|e_j⟩⟨e_j|) = 1`.

Blueprint: lmm:state-basis-sum -/
theorem hasSum_rankOne (Φ : ExpectationFamily H) {ι : Type*}
    (e : HilbertBasis ι ℂ H) :
    HasSum (fun j => Φ (InnerProductSpace.rankOne ℂ (e j) (e j))) 1 := by
  simpa [← Φ.map_one, ← ContinuousLinearMap.mul_def] using Φ.hasSum_rankOne_comp e 1

/-- **A state is determined by its values on rank-one operators.**

Blueprint: lmm:state-ext-rank-one -/
theorem ext_rankOne {Φ Ψ : ExpectationFamily H}
    (h : ∀ φ ψ : H, Φ (InnerProductSpace.rankOne ℂ φ ψ) = Ψ (InnerProductSpace.rankOne ℂ φ ψ)) :
    Φ = Ψ := by
  obtain ⟨ι, e, -⟩ := exists_hilbertBasis ℂ H
  refine ExpectationFamily.ext fun A => (Φ.hasSum_rankOne_comp e A).unique ?_
  simp_rw [InnerProductSpace.rankOne_comp, h]
  simpa [InnerProductSpace.rankOne_comp] using Ψ.hasSum_rankOne_comp e A

/-- **A state is a bounded linear functional.** There is `C ≥ 0` with `|Φ(A)| ≤ C ‖A‖` for
every bounded `A`, and `Φ` is the underlying map of a continuous linear functional on `𝓑(H)`.

Blueprint: lmm:state-norm-le -/
theorem exists_norm_apply_le (Φ : ExpectationFamily H) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ A : H →L[ℂ] H, ‖Φ A‖ ≤ C * ‖A‖) ∧
      ∃ Φc : (H →L[ℂ] H) →L[ℂ] ℂ, ∀ A : H →L[ℂ] H, Φc A = Φ A := by
  let f : (H →L[ℂ] H) →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ Φ.toLinearMap Φ.nonneg
  obtain ⟨C, hC⟩ := f.exists_norm_apply_le
  exact ⟨⟨C, C.coe_nonneg, hC⟩, f.toContinuousLinearMap, fun _ => rfl⟩

/-- **The sesquilinear form of a state.** There is a bounded sesquilinear form `L_Φ`,
conjugate-linear in its first argument, with `L_Φ ψ φ = Φ(|φ⟩⟨ψ|)`.

Blueprint: lmm:state-sesquilinear-form -/
theorem exists_sesqForm (Φ : ExpectationFamily H) :
    ∃ L : H →L⋆[ℂ] H →L[ℂ] ℂ, ∀ φ ψ : H, L ψ φ = Φ (InnerProductSpace.rankOne ℂ φ ψ) := by
  obtain ⟨Φc, hΦc⟩ := Φ.exists_norm_apply_le.2
  exact ⟨(ContinuousLinearMap.compL ℂ H (H →L[ℂ] H) ℂ Φc).comp
    (InnerProductSpace.rankOne ℂ (E := H) (F := H)).flip, fun φ ψ => hΦc _⟩

/-- **The operator of a state.** There is a bounded `ρ` with `⟪ψ, ρ φ⟫ = Φ(|φ⟩⟨ψ|)` for all
`φ, ψ`; it is unique by `Hilbert6.ext_inner_apply`.

Blueprint: lmm:state-operator-exists -/
theorem exists_operator_inner_apply (Φ : ExpectationFamily H) :
    ∃ ρ : H →L[ℂ] H, ∀ φ ψ : H, ⟪ψ, ρ φ⟫_ℂ = Φ (InnerProductSpace.rankOne ℂ φ ψ) := by
  obtain ⟨L, hL⟩ := Φ.exists_sesqForm
  refine ⟨ContinuousLinearMap.adjoint (InnerProductSpace.continuousLinearMapOfBilin L),
    fun φ ψ => ?_⟩
  rw [ContinuousLinearMap.adjoint_inner_right, InnerProductSpace.continuousLinearMapOfBilin_apply,
    hL]

/-- **The operator of a state is non-negative.** If `⟪ψ, ρ φ⟫ = Φ(|φ⟩⟨ψ|)` for all `φ, ψ`,
then `ρ ≥ 0`.

Blueprint: lmm:state-operator-nonneg -/
theorem isPositive_of_inner_apply (Φ : ExpectationFamily H) {ρ : H →L[ℂ] H}
    (hρ : ∀ φ ψ : H, ⟪ψ, ρ φ⟫_ℂ = Φ (InnerProductSpace.rankOne ℂ φ ψ)) : ρ.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have hz := Φ.nonneg _ (ContinuousLinearMap.nonneg_iff_isPositive |>.mpr
    (InnerProductSpace.isPositive_rankOne_self (𝕜 := ℂ) x))
  rw [coe_toLinearMap, ← hρ, Complex.nonneg_iff] at hz
  rw [← inner_conj_symm]
  generalize ⟪x, ρ x⟫_ℂ = z at hz ⊢
  exact ⟨Complex.ext (by simp) (by simp [← hz.2]), by simpa using hz.1⟩

/-- **A state sums to one over a Hilbert basis.** For every Hilbert basis `{e_j}`,
`∑_j ofReal (Re Φ(|e_j⟩⟨e_j|)) = 1` in `[0, ∞]`.

Blueprint: lmm:state-basis-projections-sum -/
theorem tsum_ofReal_re_rankOne (Φ : ExpectationFamily H) {ι : Type*}
    (e : HilbertBasis ι ℂ H) :
    ∑' j, ENNReal.ofReal (Φ (InnerProductSpace.rankOne ℂ (e j) (e j))).re = 1 := by
  have h := Complex.hasSum_re (Φ.hasSum_rankOne e)
  have hnn : ∀ j, 0 ≤ (Φ (InnerProductSpace.rankOne ℂ (e j) (e j))).re := fun j =>
    (Complex.nonneg_iff.1 (Φ.nonneg _ (InnerProductSpace.isPositive_rankOne_self (e j)).nonneg)).1
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn h.summable, h.tsum_eq, Complex.one_re,
    ENNReal.ofReal_one]

/-- **The operator of a state has trace one.** If `⟪ψ, ρ φ⟫ = Φ(|φ⟩⟨ψ|)` for all `φ, ψ`,
then `tr⁺(ρ) = 1`.

Blueprint: lmm:state-operator-trace -/
theorem traceNonneg_eq_one_of_inner_apply (Φ : ExpectationFamily H) {ρ : H →L[ℂ] H}
    (hρ : ∀ φ ψ : H, ⟪ψ, ρ φ⟫_ℂ = Φ (InnerProductSpace.rankOne ℂ φ ψ)) :
    traceNonneg ρ = 1 := by
  obtain ⟨ι, e, -⟩ := exists_hilbertBasis ℂ H
  have := countable_of_orthonormal e.orthonormal
  rw [(traceNonneg_eq_tsum (Φ.isPositive_of_inner_apply hρ) e).1, ← Φ.tsum_ofReal_re_rankOne e]
  simp_rw [hρ]

/-- The **density matrix of a state** `ρ_Φ`: its operator is the operator `ρ` with
`⟪ψ, ρ φ⟫ = Φ(|φ⟩⟨ψ|)` chosen from `exists_operator_inner_apply`, unique by
`Hilbert6.ext_inner_apply`. Its positivity and trace are `isPositive_of_inner_apply` and
`traceNonneg_eq_one_of_inner_apply`.

Blueprint: def:state-density-matrix -/
noncomputable def densityMatrix (Φ : ExpectationFamily H) : Hilbert6.DensityMatrix H where
  toOperator := Classical.choose Φ.exists_operator_inner_apply
  isPositive := Φ.isPositive_of_inner_apply (Classical.choose_spec Φ.exists_operator_inner_apply)
  traceNonneg_eq_one :=
    Φ.traceNonneg_eq_one_of_inner_apply (Classical.choose_spec Φ.exists_operator_inner_apply)

/-- **Matrix elements of the density matrix of a state.** `⟪ψ, ρ_Φ φ⟫ = Φ(|φ⟩⟨ψ|)`.

Blueprint: lmm:state-density-matrix-inner -/
theorem inner_densityMatrix_apply (Φ : ExpectationFamily H) (φ ψ : H) :
    ⟪ψ, Φ.densityMatrix.toOperator φ⟫_ℂ = Φ (InnerProductSpace.rankOne ℂ φ ψ) :=
  Classical.choose_spec Φ.exists_operator_inner_apply φ ψ

/-- **The state of the density matrix of a state.** `Φ_{ρ_Φ} = Φ`, that is,
`Φ(A) = tr(ρ_Φ A)` for every bounded `A`.

Blueprint: lmm:density-state-of-state -/
theorem state_densityMatrix (Φ : ExpectationFamily H) : Φ.densityMatrix.state = Φ :=
  ext_rankOne fun φ ψ => by
    rw [Hilbert6.DensityMatrix.state_rankOne, inner_densityMatrix_apply]

end ExpectationFamily

/-- **The density matrix of the state of a density matrix.** `ρ_{Φ_ρ} = ρ`.

Blueprint: lmm:density-matrix-of-density-state -/
theorem _root_.Hilbert6.DensityMatrix.densityMatrix_state (ρ : Hilbert6.DensityMatrix H) :
    ρ.state.densityMatrix = ρ :=
  Hilbert6.DensityMatrix.ext <| ext_inner_apply fun φ ψ => by
    rw [ExpectationFamily.inner_densityMatrix_apply, Hilbert6.DensityMatrix.state_rankOne]

namespace ExpectationFamily

/-- **Hall's Theorem 19.9, as a bijection**: the density-matrix correspondence
`𝒮(H) ≃ 𝒟(H)`, `Φ ↦ ρ_Φ`, `ρ ↦ Φ_ρ`, on a separable space.

Blueprint: def:hall-19.9 -/
noncomputable def equivDensityMatrix : ExpectationFamily H ≃ Hilbert6.DensityMatrix H where
  toFun := densityMatrix
  invFun := Hilbert6.DensityMatrix.state
  left_inv := state_densityMatrix
  right_inv := Hilbert6.DensityMatrix.densityMatrix_state

/-- **Hall's Theorem 19.9.** For every family of expectation values `Φ` on a separable space
there is a unique density matrix `ρ` with `Φ(A) = tr(ρ A)` for all bounded `A`.

Blueprint: thrm:hall-19.9 -/
theorem hall_19_9 (Φ : ExpectationFamily H) :
    ∃! ρ : Hilbert6.DensityMatrix H, ∀ A : H →L[ℂ] H, Φ A = trace (ρ.toOperator ∘L A) := by
  refine ⟨Φ.densityMatrix, fun A => ?_, fun σ hσ => Hilbert6.DensityMatrix.state_injective ?_⟩
  · rw [← Hilbert6.DensityMatrix.state_apply, state_densityMatrix]
  · rw [state_densityMatrix]
    ext A
    rw [Hilbert6.DensityMatrix.state_apply, hσ]

end ExpectationFamily

/-- **The density matrix of a vector state.** For a unit vector `ψ`, the operator of
`ρ_{Φ_ψ}` is `|ψ⟩⟨ψ|`.

Blueprint: crllr:vector-state-density-matrix -/
theorem toOperator_densityMatrix_vectorState (ψ : H) (hψ : ‖ψ‖ = 1) :
    (vectorState ψ hψ).densityMatrix.toOperator = InnerProductSpace.rankOne ℂ ψ ψ :=
  ext_inner_apply fun φ χ => by
    rw [ExpectationFamily.inner_densityMatrix_apply, vectorState_apply,
      InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, inner_smul_right,
      inner_smul_right, mul_comm]

/-- **Hall's Proposition 19.10 in density-matrix form**, item 2: for a unit vector `ψ`, the
density matrix `ρ_{Φ_ψ}` has operator `|ψ⟩⟨ψ|` and state `Φ_{ρ_{Φ_ψ}} = Φ_ψ`. Item 1,
`tr(|ψ⟩⟨ψ| A) = ⟪ψ, A ψ⟫`, is `Hilbert6.trace_rankOne_self_comp`, which needs no separability.

Blueprint: prpstn:hall-19.10-trace -/
theorem hall_19_10_trace (ψ : H) (hψ : ‖ψ‖ = 1) :
    (vectorState ψ hψ).densityMatrix.toOperator = InnerProductSpace.rankOne ℂ ψ ψ ∧
      (vectorState ψ hψ).densityMatrix.state = vectorState ψ hψ :=
  ⟨toOperator_densityMatrix_vectorState ψ hψ, ExpectationFamily.state_densityMatrix _⟩

/-- **The Born rule for density matrices** (Hall's form of Axiom 6,
`μ^A_ρ(E) = trace(ρ 1_E(A))`, with `μ^A(E) = 1_E(A)`). Let `A` be self-adjoint and `E` Borel.
1. For every density matrix `ρ`, `tr(ρ μ^A(E))` is a real number in `[0, 1]` and
   `μ^A_{Φ_ρ}(E) = ofReal (Re tr(ρ μ^A(E)))`.
2. For every state `Φ`, `μ^A_Φ(E) = ofReal (Re tr(ρ_Φ μ^A(E)))`.

Blueprint: crllr:born-rule-density-matrix -/
theorem HallDensityMatrix.distribution_eq_trace (S : HallDensityMatrix H) {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {E : Set ℝ} (hE : MeasurableSet E) :
    (∀ ρ : Hilbert6.DensityMatrix H,
      (trace (ρ.toOperator ∘L spectralMeasure hA E)).im = 0 ∧
        (trace (ρ.toOperator ∘L spectralMeasure hA E)).re ∈ Set.Icc (0 : ℝ) 1 ∧
        S.distribution ρ.state A hA E =
          ENNReal.ofReal (trace (ρ.toOperator ∘L spectralMeasure hA E)).re) ∧
      ∀ Φ : ExpectationFamily H, S.distribution Φ A hA E =
        ENNReal.ofReal (trace (Φ.densityMatrix.toOperator ∘L spectralMeasure hA E)).re := by
  have h1 : ∀ ρ : Hilbert6.DensityMatrix H,
      (trace (ρ.toOperator ∘L spectralMeasure hA E)).im = 0 ∧
        (trace (ρ.toOperator ∘L spectralMeasure hA E)).re ∈ Set.Icc (0 : ℝ) 1 ∧
        S.distribution ρ.state A hA E =
          ENNReal.ofReal (trace (ρ.toOperator ∘L spectralMeasure hA E)).re := fun ρ => by
    rw [← Hilbert6.DensityMatrix.state_apply, S.distribution_apply _ A hA E hE]
    exact ⟨(ρ.state.apply_spectralMeasure hA E).1, (ρ.state.apply_spectralMeasure hA E).2, rfl⟩
  refine ⟨h1, fun Φ => ?_⟩
  rw [← (h1 Φ.densityMatrix).2.2, ExpectationFamily.state_densityMatrix]

end DensityMatrix
end Hall
end QM
end Hilbert6
