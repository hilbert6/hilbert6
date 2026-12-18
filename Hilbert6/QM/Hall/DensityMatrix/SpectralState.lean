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
  have hT : Tendsto (fun n => Φ (∑ j ∈ Finset.range n, spectralMeasure hA (E j))) atTop
      (𝓝 (Φ (spectralMeasure hA (⋃ j, E j)))) :=
    Φ.tendsto _ _ fun ψ => by
      simpa [sum_apply] using
        ((spectralMeasure hA).hasSum_apply E hE hdisj ψ).tendsto_sum_nat
  refine (hasSum_iff_tendsto_nat_of_nonneg
    (fun j => (Φ.apply_spectralMeasure hA (E j)).2.1) _).2 ?_
  simpa [Function.comp_def, map_sum, Complex.re_sum] using
    (Complex.continuous_re.tendsto _).comp hT

/--
There is a unique measure ν on the Borel sets of ℝ with ν(E) = Re Φ(μ^A(E)) for every Borel E,
the right-hand side sent into [0, ∞] by `ENNReal.ofReal`.

Blueprint: lmm:spectral-state-measure
-/
theorem existsUnique_spectralStateMeasure (Φ : ExpectationFamily H) {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) :
    ∃! ν : Measure ℝ, ∀ E : Set ℝ, MeasurableSet E →
      ν E = ENNReal.ofReal (Φ (spectralMeasure hA E)).re := by
  have h0 : (Φ (spectralMeasure hA ∅)).re = 0 := by
    have h := hasSum_re_apply_spectralMeasure Φ hA (fun _ => ∅) (fun _ => .empty)
      (fun _ _ _ => disjoint_bot_left)
    simp only [Set.iUnion_empty] at h
    exact summable_const_iff _ |>.mp h.summable
  refine ⟨Measure.ofMeasurable (fun E _ => ENNReal.ofReal (Φ (spectralMeasure hA E)).re)
    (by simp [h0]) fun E hE hdisj => ?_, fun E hE => Measure.ofMeasurable_apply E hE,
    fun ν hν => Measure.ext fun E hE => by rw [hν E hE, Measure.ofMeasurable_apply E hE]⟩
  have h := hasSum_re_apply_spectralMeasure Φ hA E hE hdisj
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun j => (Φ.apply_spectralMeasure hA (E j)).2.1) h.summable]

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
    IsProbabilityMeasure (spectralStateMeasure Φ hA) :=
  ⟨by rw [spectralStateMeasure_apply Φ hA .univ, ProjectionValuedMeasure.apply_univ,
    ← ExpectationFamily.coe_toLinearMap, Φ.map_one, Complex.one_re, ENNReal.ofReal_one]⟩

/--
A Borel set Δ has positive ν^A_Φ-measure exactly when Re Φ(μ^A(Δ)) > 0.

Blueprint: lmm:spectral-state-measure-pos
-/
theorem spectralStateMeasure_pos_iff (Φ : ExpectationFamily H) {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {Δ : Set ℝ} (hΔ : MeasurableSet Δ) :
    0 < spectralStateMeasure Φ hA Δ ↔ 0 < (Φ (spectralMeasure hA Δ)).re := by
  rw [spectralStateMeasure_apply Φ hA hΔ, ENNReal.ofReal_pos]

/-! ### Bounded self-adjoint operators -/

omit [TopologicalSpace.SeparableSpace H] in
/--
A bounded self-adjoint operator A, regarded as an unbounded operator with domain H, is
self-adjoint.

Blueprint: lmm:bounded-self-adjoint-is-self-adjoint
-/
theorem isSelfAdjoint_toPMap {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (A.toPMap ⊤) := by
  rw [LinearPMap.isSelfAdjoint_def, A.toPMap_adjoint_eq_adjoint_toPMap_of_dense (by simp),
    hA.adjoint_eq]

omit [TopologicalSpace.SeparableSpace H] in
/--
The zero operator, with domain H, is self-adjoint.

Blueprint: lmm:bounded-self-adjoint-is-self-adjoint
-/
theorem isSelfAdjoint_zero_linearPMap : IsSelfAdjoint (0 : H →ₗ.[ℂ] H) := by
  have h : (0 : H →ₗ.[ℂ] H) = (0 : H →L[ℂ] H).toPMap ⊤ := by
    ext x y hxy
    · simp
    · simp
  exact h ▸ isSelfAdjoint_toPMap (IsSelfAdjoint.zero _)

omit [TopologicalSpace.SeparableSpace H] in
/--
If μ^A(E)ψ = ψ for a Borel set E, then λ ∈ E for μ^A_ψ-almost every λ.

Blueprint: lmm:spectral-range-ae-mem
-/
theorem ae_mem_of_spectralMeasure_apply_eq {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {E : Set ℝ} {ψ : H} (hψ : spectralMeasure hA E ψ = ψ) :
    ∀ᵐ x ∂((spectralMeasure hA).assoc ψ), x ∈ E := by
  by_cases hE : MeasurableSet E
  · exact ae_iff.mpr
      (Hilbert6.Spectral.Unbounded.assoc_compl_eq_zero (spectralMeasure hA) hE ⟨ψ, hψ⟩)
  · rw [(spectralMeasure hA).apply_of_not_measurableSet hE] at hψ
    rw [← hψ, zero_apply, Hilbert6.Spectral.Unbounded.assoc_zero]
    exact ae_zero ▸ Filter.eventually_bot

omit [TopologicalSpace.SeparableSpace H] in
/--
A non-zero vector ψ ∈ Dom(A) in the range of μ^A(E), for a Borel set E ⊆ (c, ∞), satisfies
Re⟪ψ, Aψ⟫ > c‖ψ‖².

Blueprint: lmm:spectral-range-above
-/
theorem lt_re_inner_of_spectralMeasure_apply_eq {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {c : ℝ} {E : Set ℝ} (hEc : E ⊆ Set.Ioi c) {ψ : H}
    (hψA : ψ ∈ A.domain) (hψ0 : ψ ≠ 0) (hψ : spectralMeasure hA E ψ = ψ) :
    c * ‖ψ‖ ^ 2 < (⟪ψ, A ⟨ψ, hψA⟩⟫_ℂ).re := by
  set ν := (spectralMeasure hA).assoc ψ
  have hf : Measurable (fun x : ℝ => (x : ℂ)) := Complex.measurable_ofReal
  have hD : ψ ∈ integralDomain (spectralMeasure hA) (fun x : ℝ => (x : ℂ)) :=
    domain_eq_integralDomain_spectralMeasure hA ▸ hψA
  have key : ∀ (B : H →ₗ.[ℂ] H) (_ : B = A) (h : ψ ∈ B.domain), B ⟨ψ, h⟩ = A ⟨ψ, hψA⟩ := by
    rintro _ rfl _; rfl
  have hI : ⟪ψ, A ⟨ψ, hψA⟩⟫_ℂ = ∫ x : ℝ, (x : ℂ) ∂ν := by
    rw [← key _ (pmapIntegral_spectralMeasure hA) hD]
    exact inner_self_pmapIntegral (spectralMeasure hA) hf ⟨ψ, hD⟩
  have hint : Integrable (fun x : ℝ => x) ν := by
    simpa using (((mem_integralDomain _).1 hD).integrable one_le_two).re
  have hre : (⟪ψ, A ⟨ψ, hψA⟩⟫_ℂ).re = ∫ x, x ∂ν := by
    rw [hI, integral_complex_ofReal]; rfl
  have hν : ν.real Set.univ = ‖ψ‖ ^ 2 := by
    rw [measureReal_def, assoc_univ_eq, ENNReal.toReal_ofReal (by positivity)]
  have hae := ae_mem_of_spectralMeasure_apply_eq hA hψ
  have hpos : 0 < ∫ x, (x - c) ∂ν := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (hae.mono fun x hx => sub_nonneg.2 (hEc hx).le) (hint.sub (integrable_const c))]
    refine pos_iff_ne_zero.2 fun h0 => hψ0 ?_
    have hfalse : ∀ᵐ x ∂ν, False := by
      filter_upwards [hae, measure_eq_zero_iff_ae_notMem.1 h0] with x hx hx'
      exact hx' (sub_ne_zero.2 (hEc hx).ne')
    have hν0 : ν = 0 := ae_eq_bot.1 (eventually_false_iff_eq_bot.1 hfalse)
    rw [← norm_eq_zero, ← sq_eq_zero_iff, ← hν, hν0]
    simp
  rw [integral_sub hint (integrable_const c), integral_const, smul_eq_mul, hν] at hpos
  rw [hre]; linarith

omit [TopologicalSpace.SeparableSpace H] in
/--
A non-zero vector ψ ∈ Dom(A) in the range of μ^A(E), for a Borel set E ⊆ (−∞, c), satisfies
Re⟪ψ, Aψ⟫ < c‖ψ‖².

Blueprint: lmm:spectral-range-below
-/
theorem re_inner_lt_of_spectralMeasure_apply_eq {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {c : ℝ} {E : Set ℝ} (hEc : E ⊆ Set.Iio c) {ψ : H}
    (hψA : ψ ∈ A.domain) (hψ0 : ψ ≠ 0) (hψ : spectralMeasure hA E ψ = ψ) :
    (⟪ψ, A ⟨ψ, hψA⟩⟫_ℂ).re < c * ‖ψ‖ ^ 2 := by
  set ν := (spectralMeasure hA).assoc ψ
  have hf : Measurable (fun x : ℝ => (x : ℂ)) := Complex.measurable_ofReal
  have hD : ψ ∈ integralDomain (spectralMeasure hA) (fun x : ℝ => (x : ℂ)) :=
    domain_eq_integralDomain_spectralMeasure hA ▸ hψA
  have key : ∀ (B : H →ₗ.[ℂ] H) (_ : B = A) (h : ψ ∈ B.domain), B ⟨ψ, h⟩ = A ⟨ψ, hψA⟩ := by
    rintro _ rfl _; rfl
  have hI : ⟪ψ, A ⟨ψ, hψA⟩⟫_ℂ = ∫ x : ℝ, (x : ℂ) ∂ν := by
    rw [← key _ (pmapIntegral_spectralMeasure hA) hD]
    exact inner_self_pmapIntegral (spectralMeasure hA) hf ⟨ψ, hD⟩
  have hint : Integrable (fun x : ℝ => x) ν := by
    simpa using (((mem_integralDomain _).1 hD).integrable one_le_two).re
  have hre : (⟪ψ, A ⟨ψ, hψA⟩⟫_ℂ).re = ∫ x, x ∂ν := by
    rw [hI, integral_complex_ofReal]; rfl
  have hν : ν.real Set.univ = ‖ψ‖ ^ 2 := by
    rw [measureReal_def, assoc_univ_eq, ENNReal.toReal_ofReal (by positivity)]
  have hae := ae_mem_of_spectralMeasure_apply_eq hA hψ
  have hpos : 0 < ∫ x, (c - x) ∂ν := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (hae.mono fun x hx => sub_nonneg.2 (hEc hx).le) ((integrable_const c).sub hint)]
    refine pos_iff_ne_zero.2 fun h0 => hψ0 ?_
    have hfalse : ∀ᵐ x ∂ν, False := by
      filter_upwards [hae, measure_eq_zero_iff_ae_notMem.1 h0] with x hx hx'
      exact hx' (sub_ne_zero.2 (hEc hx).ne')
    have hν0 : ν = 0 := ae_eq_bot.1 (eventually_false_iff_eq_bot.1 hfalse)
    rw [← norm_eq_zero, ← sq_eq_zero_iff, ← hν, hν0]
    simp
  rw [integral_sub (integrable_const c) hint, integral_const, smul_eq_mul, hν] at hpos
  rw [hre]; linarith

omit [TopologicalSpace.SeparableSpace H] in
/--
A bounded self-adjoint operator A has no spectrum beyond its norm c = ‖A‖:
μ^A((c, ∞)) = 0 and μ^A((−∞, −c)) = 0.

Blueprint: lmm:bounded-spectral-tails
-/
theorem spectralMeasure_toPMap_Ioi_Iio {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    spectralMeasure (isSelfAdjoint_toPMap hA) (Set.Ioi ‖A‖) = 0 ∧
      spectralMeasure (isSelfAdjoint_toPMap hA) (Set.Iio (-‖A‖)) = 0 := by
  set μ := spectralMeasure (isSelfAdjoint_toPMap hA)
  have hidem : ∀ E φ, μ E (μ E φ) = μ E φ := fun E φ =>
    congrArg (· φ) (μ.isStarProjection_apply E).isIdempotentElem.eq
  have hle : ∀ ψ : H, |(⟪ψ, A ψ⟫_ℂ).re| ≤ ‖A‖ * ‖ψ‖ ^ 2 := fun ψ =>
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by
      nlinarith [A.le_opNorm ψ, norm_nonneg ψ]))
  refine ⟨ContinuousLinearMap.ext fun φ => by_contra fun h => ?_,
    ContinuousLinearMap.ext fun φ => by_contra fun h => ?_⟩
  · exact (lt_re_inner_of_spectralMeasure_apply_eq (isSelfAdjoint_toPMap hA) le_rfl
      Submodule.mem_top h (hidem _ φ)).not_ge ((le_abs_self _).trans (hle _))
  · exact (re_inner_lt_of_spectralMeasure_apply_eq (isSelfAdjoint_toPMap hA) le_rfl
      Submodule.mem_top h (hidem _ φ)).not_ge (by
        rw [neg_mul]; exact neg_le_of_abs_le (hle _))

omit [TopologicalSpace.SeparableSpace H] in
/--
The spectral measure of a bounded self-adjoint operator A vanishes on {λ : |λ| > ‖A‖}.

Blueprint: lmm:bounded-spectral-support
-/
theorem spectralMeasure_toPMap_norm_lt_abs {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    spectralMeasure (isSelfAdjoint_toPMap hA) {x : ℝ | ‖A‖ < |x|} = 0 := by
  set μ := spectralMeasure (isSelfAdjoint_toPMap hA)
  have hN : {x : ℝ | ‖A‖ < |x|} = Set.Ioi ‖A‖ ∪ Set.Iio (-‖A‖) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs, lt_neg]
  have h0 : ∀ ψ, ∀ E : Set ℝ, MeasurableSet E → μ E = 0 → μ.assoc ψ E = 0 := fun ψ E hE h => by
    rw [(Hilbert6.Spectral.Unbounded.projectionValuedMeasure_apply_of_assoc_eq_zero μ ψ hE).1, h]
    simp
  have hm : MeasurableSet (Set.Ioi ‖A‖ ∪ Set.Iio (-‖A‖)) :=
    measurableSet_Ioi.union measurableSet_Iio
  rw [hN]
  ext1 ψ
  refine ((Hilbert6.Spectral.Unbounded.projectionValuedMeasure_apply_of_assoc_eq_zero μ ψ hm).2
    (measure_union_null (h0 ψ _ measurableSet_Ioi (spectralMeasure_toPMap_Ioi_Iio hA).1)
      (h0 ψ _ measurableSet_Iio (spectralMeasure_toPMap_Ioi_Iio hA).2))).1

/-! ### A state on the bounded functional calculus -/

/--
For a complex-valued simple function s on ℝ, Φ(∫ s dμ^A) = ∫ s dν^A_Φ.

Blueprint: lmm:state-simple-integral
-/
theorem apply_integral_spectralMeasure_simpleFunc (Φ : ExpectationFamily H)
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (s : SimpleFunc ℝ ℂ) :
    Φ ((spectralMeasure hA).integral s) = ∫ x, s x ∂(spectralStateMeasure Φ hA) := by
  classical
  have := isProbabilityMeasure_spectralStateMeasure Φ hA
  set μ := spectralMeasure hA
  set ν := spectralStateMeasure Φ hA
  let i : ℂ → ℝ → ℂ := fun c => (s ⁻¹' {c}).indicator (1 : ℝ → ℂ)
  have hi : ∀ c, i c ∈ BddMeasurable ℝ := fun c => by
    rw [mem_bddMeasurable]
    refine ⟨measurable_const.indicator (s.measurableSet_fiber c), ⟨1, fun x => ?_⟩⟩
    by_cases hx : x ∈ s ⁻¹' {c} <;> simp [i, hx]
  have hsum : ∀ (u : Finset ℂ) (a : ℂ → ℝ → ℂ), (∀ c ∈ u, a c ∈ BddMeasurable ℝ) →
      μ.integral (fun x => ∑ c ∈ u, a c x) = ∑ c ∈ u, μ.integral (a c) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
        intro a _
        have hone : (1 : ℝ → ℂ) ∈ BddMeasurable ℝ := by
          rw [mem_bddMeasurable]
          exact ⟨measurable_const, ⟨1, by intro x; simp⟩⟩
        exact (by simpa using μ.integral_smul (0 : ℂ) hone : μ.integral 0 = 0)
    | insert c t hct ih =>
        intro a ha
        have hg : (fun x : ℝ => ∑ d ∈ t, a d x) ∈ BddMeasurable ℝ := by
          rw [show (fun x : ℝ => ∑ d ∈ t, a d x) = ∑ d ∈ t, a d from
            funext fun x => (Finset.sum_apply x t a).symm]
          exact (BddMeasurable ℝ).sum_mem (fun d hd => ha d (Finset.mem_insert_of_mem hd))
        simp_rw [Finset.sum_insert hct]
        change μ.integral (a c + fun x : ℝ => ∑ d ∈ t, a d x) = _
        rw [μ.integral_add (ha c (Finset.mem_insert_self c t)) hg,
          ih a (fun d hd => ha d (Finset.mem_insert_of_mem hd))]
  have hs : (⇑s) = fun x => ∑ c ∈ s.range, (c • i c) x := by
    funext x
    rw [Finset.sum_eq_single (s x)]
    · simp [i]
    · intro c _ hc
      simp [i, Ne.symm hc]
    · intro h
      exact (h (SimpleFunc.mem_range_self s x)).elim
  have hreal : ∀ c, Φ (μ (s ⁻¹' {c})) = ((ν.real (s ⁻¹' {c}) : ℝ) : ℂ) := by
    intro c
    obtain ⟨him, hre, -⟩ := Φ.apply_spectralMeasure hA (s ⁻¹' {c})
    rw [measureReal_def, spectralStateMeasure_apply Φ hA (s.measurableSet_fiber c),
      ENNReal.toReal_ofReal hre]
    exact Complex.ext rfl (by simpa using him)
  rw [← SimpleFunc.integral_eq_integral s (SimpleFunc.integrable_of_isFiniteMeasure s),
    SimpleFunc.integral_eq, show μ.integral s = μ.integral _ from congrArg _ hs,
    hsum _ _ (fun c _ => (BddMeasurable ℝ).smul_mem c (hi c)), map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [μ.integral_smul c (hi c), μ.integral_indicator (s.measurableSet_fiber c), map_smul, hreal,
    smul_eq_mul, Complex.real_smul, mul_comm]

/--
For a bounded Borel function f : ℝ → ℂ, Φ(∫ f dμ^A) = ∫ f dν^A_Φ.

Blueprint: lmm:state-bounded-integral
-/
theorem apply_integral_spectralMeasure (Φ : ExpectationFamily H) {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {f : ℝ → ℂ} (hf : f ∈ BddMeasurable ℝ) :
    Φ ((spectralMeasure hA).integral f) = ∫ x, f x ∂(spectralStateMeasure Φ hA) := by
  have := isProbabilityMeasure_spectralStateMeasure Φ hA
  obtain ⟨s, hs⟩ := Spectral.exists_simpleFunc_tendstoUniformly hf
  obtain ⟨C, hC⟩ := hf.2
  have h1 := Φ.tendsto_of_tendsto_norm
    ((spectralMeasure hA).tendsto_integral_of_tendstoUniformly hf hs)
  simp_rw [apply_integral_spectralMeasure_simpleFunc Φ hA] at h1
  refine tendsto_nhds_unique h1
    (tendsto_integral_filter_of_dominated_convergence (fun _ => C + 1)
      (Eventually.of_forall fun n => (s n).aestronglyMeasurable) ?_ (integrable_const _)
      (Eventually.of_forall fun x => hs.tendsto_at x))
  filter_upwards [Metric.tendstoUniformly_iff.mp hs 1 one_pos] with n hn
  refine Eventually.of_forall fun x => ?_
  have := hn x
  rw [dist_comm, dist_eq_norm] at this
  calc ‖s n x‖ = ‖f x + (s n x - f x)‖ := by rw [add_sub_cancel]
    _ ≤ ‖f x‖ + ‖s n x - f x‖ := norm_add_le _ _
    _ ≤ C + 1 := add_le_add (hC x) this.le

omit [TopologicalSpace.SeparableSpace H] in
/--
A bounded self-adjoint operator A is the bounded integral of the truncated identity
g(λ) = λ·1_{[−‖A‖, ‖A‖]}(λ), regarded as complex-valued, against its spectral measure.

Blueprint: lmm:bounded-truncated-integral
-/
theorem integral_truncation_spectralMeasure_toPMap {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    (spectralMeasure (isSelfAdjoint_toPMap hA)).integral
        (fun x : ℝ => (((Set.Icc (-‖A‖) ‖A‖).indicator id x : ℝ) : ℂ)) = A := by
  set μ := spectralMeasure (isSelfAdjoint_toPMap hA)
  set g : ℝ → ℂ := fun x => (((Set.Icc (-‖A‖) ‖A‖).indicator id x : ℝ) : ℂ)
  have hgm : Measurable g :=
    Complex.measurable_ofReal.comp (measurable_id.indicator measurableSet_Icc)
  have hg : g ∈ BddMeasurable ℝ := ⟨hgm, ‖A‖, fun x => by
    by_cases hx : x ∈ Set.Icc (-‖A‖) ‖A‖
    · simpa [g, hx, Set.indicator_of_mem] using abs_le.2 hx
    · simp [g, hx]⟩
  have hN : MeasurableSet {x : ℝ | ‖A‖ < |x|} :=
    measurableSet_lt measurable_const measurable_id.norm
  have hfg : ∀ x ∉ {x : ℝ | ‖A‖ < |x|}, g x = (x : ℂ) := fun x hx => by
    have hx' : x ∈ Set.Icc (-‖A‖) ‖A‖ := abs_le.1 (not_lt.1 hx)
    simp [g, Set.indicator_of_mem hx']
  have key := (pmapIntegral_of_bddMeasurable μ hg).symm.trans
    ((pmapIntegral_congr_of_null μ hgm Complex.measurable_ofReal hN
      (spectralMeasure_toPMap_norm_lt_abs hA) hfg).trans (pmapIntegral_spectralMeasure _))
  ext ψ
  simpa using (LinearPMap.ext_iff.1 key).2 (x := ψ) (hf := Submodule.mem_top)
    (hg := Submodule.mem_top)

/--
For a bounded self-adjoint operator A, the identity λ ↦ λ agrees ν^A_Φ-almost everywhere with
its truncation g(λ) = λ·1_{[−‖A‖, ‖A‖]}(λ).

Blueprint: lmm:identity-ae-truncation
-/
theorem id_ae_eq_truncation_spectralStateMeasure (Φ : ExpectationFamily H) {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) :
    (fun x : ℝ => x) =ᵐ[spectralStateMeasure Φ (isSelfAdjoint_toPMap hA)]
      (Set.Icc (-‖A‖) ‖A‖).indicator id := by
  have hN : spectralStateMeasure Φ (isSelfAdjoint_toPMap hA) {x : ℝ | ‖A‖ < |x|} = 0 := by
    rw [spectralStateMeasure_apply Φ _
        (measurableSet_lt measurable_const continuous_abs.measurable),
      spectralMeasure_toPMap_norm_lt_abs hA, ← ExpectationFamily.coe_toLinearMap, map_zero,
      Complex.zero_re, ENNReal.ofReal_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with x hx
  exact (Set.indicator_of_mem (abs_le.1 (not_lt.1 hx)) id).symm

/--
For a bounded self-adjoint operator A, the identity λ ↦ λ is ν^A_Φ-integrable.

Blueprint: lmm:identity-ae-truncation
-/
theorem integrable_id_spectralStateMeasure (Φ : ExpectationFamily H) {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) :
    Integrable (fun x : ℝ => x) (spectralStateMeasure Φ (isSelfAdjoint_toPMap hA)) := by
  have := isProbabilityMeasure_spectralStateMeasure Φ (isSelfAdjoint_toPMap hA)
  refine (Integrable.of_bound (measurable_id.indicator measurableSet_Icc).aestronglyMeasurable
    ‖A‖ (Eventually.of_forall fun x => ?_)).congr
    (id_ae_eq_truncation_spectralStateMeasure Φ hA).symm
  by_cases hx : x ∈ Set.Icc (-‖A‖) ‖A‖
  · rw [Set.indicator_of_mem hx, id, Real.norm_eq_abs]
    exact abs_le.2 hx
  · rw [Set.indicator_of_notMem hx, norm_zero]
    exact norm_nonneg A

/--
For a bounded self-adjoint operator A, ∫ λ dν^A_Φ = ∫ g dν^A_Φ, where g is the truncation
λ·1_{[−‖A‖, ‖A‖]}(λ).

Blueprint: lmm:identity-ae-truncation
-/
theorem integral_id_eq_integral_truncation (Φ : ExpectationFamily H) {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) :
    ∫ x, x ∂(spectralStateMeasure Φ (isSelfAdjoint_toPMap hA)) =
      ∫ x, (Set.Icc (-‖A‖) ‖A‖).indicator id x
        ∂(spectralStateMeasure Φ (isSelfAdjoint_toPMap hA)) :=
  integral_congr_ae (id_ae_eq_truncation_spectralStateMeasure Φ hA)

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

omit [TopologicalSpace.SeparableSpace H] in
/--
A vector ψ with μ^A({c})ψ = ψ lies in Dom(A) and satisfies Aψ = cψ.

Blueprint: lmm:spectral-projection-range-eigenspace
-/
theorem exists_mem_domain_of_spectralMeasure_singleton_apply_eq {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {c : ℝ} {ψ : H} (hψ : spectralMeasure hA {c} ψ = ψ) :
    ∃ h : ψ ∈ A.domain, A ⟨ψ, h⟩ = (c : ℂ) • ψ := by
  have hae := ae_mem_of_spectralMeasure_apply_eq hA hψ
  have hdom : ψ ∈ A.domain := by
    rw [domain_eq_integralDomain_spectralMeasure hA, mem_integralDomain]
    exact (memLp_const (c : ℂ)).ae_eq (hae.mono fun x hx => by rw [Set.mem_singleton_iff.1 hx])
  obtain ⟨-, heq⟩ := spectralMeasure_variance hA c hdom
  refine ⟨hdom, sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_))⟩
  rw [← heq]
  exact integral_eq_zero_of_ae (hae.mono fun x hx => by simp [Set.mem_singleton_iff.1 hx])

omit [TopologicalSpace.SeparableSpace H] in
/--
The range of the eigenvalue projection P_c is the c-eigenspace {ψ ∈ Dom(A) : Aψ = cψ}.

Blueprint: lmm:eigenvalue-spectral-projection
-/
theorem range_eigenvalueProjection {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (c : ℝ) :
    Set.range (eigenvalueProjection hA c) =
      {ψ : H | ∃ h : ψ ∈ A.domain, A ⟨ψ, h⟩ = (c : ℂ) • ψ} := by
  ext ψ
  rw [eigenvalueProjection, mem_range_iff_apply_eq ((spectralMeasure hA).isStarProjection_apply _)]
  exact ⟨exists_mem_domain_of_spectralMeasure_singleton_apply_eq hA,
    fun ⟨h, e⟩ => spectralMeasure_singleton_apply_of_eigenvector hA h e⟩

omit [TopologicalSpace.SeparableSpace H] in
/--
The eigenvalue projection P_c is non-zero exactly when c is an eigenvalue of A.

Blueprint: lmm:eigenvalue-spectral-projection
-/
theorem eigenvalueProjection_ne_zero_iff {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (c : ℝ) :
    eigenvalueProjection hA c ≠ 0 ↔
      ∃ ψ : H, ψ ≠ 0 ∧ ∃ h : ψ ∈ A.domain, A ⟨ψ, h⟩ = (c : ℂ) • ψ := by
  have hR := Set.ext_iff.1 (range_eigenvalueProjection hA c)
  refine ⟨fun hP => ?_, fun ⟨ψ, hψ, he⟩ hP => ?_⟩
  · obtain ⟨x, hx⟩ := not_forall.1 fun h => hP (ContinuousLinearMap.ext h)
    exact ⟨_, hx, (hR _).1 (Set.mem_range_self x)⟩
  · obtain ⟨x, rfl⟩ := (hR ψ).2 he
    exact hψ (by simp [hP])

end DensityMatrix
end Hall
end QM
end Hilbert6
