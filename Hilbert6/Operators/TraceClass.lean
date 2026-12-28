/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Mathlib.Analysis.InnerProductSpace.Abs
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Trace-class operators

This file develops the trace of a non-negative operator and of a trace-class operator on a
complex Hilbert space `H`, after Section 19.2 of Hall, *Quantum Theory for Mathematicians*
(GTM 267). No separability is assumed: Hilbert bases have arbitrary index types.

Throughout, an operator `S : H →L[ℂ] H` has *finite Hilbert–Schmidt sum* in a Hilbert basis
`e : HilbertBasis J ℂ H` when `∑' j, ‖S (e j)‖ₑ ^ 2 < ∞`; this condition is written inline.
Non-negativity of an operator is `ContinuousLinearMap.IsPositive`, the form used by Mathlib's
`ContinuousLinearMap.abs` API; it is equivalent to `0 ≤ A` in the Loewner order
(`ContinuousLinearMap.nonneg_iff_isPositive`).

The definitions `traceNonneg` and `trace` sum over one fixed Hilbert basis `{b_w}_{w ∈ W}` of
`H`, `traceBasis H`, given by `exists_hilbertBasis` through `Classical.choose`; the
basis-independence results show that every Hilbert basis gives the same value.

## Main definitions

* `Hilbert6.traceBasisIndex`, `Hilbert6.traceBasis` (`def:hall-19.2`): the fixed Hilbert basis.
* `Hilbert6.traceNonneg` (`def:hall-19.2`): tr⁺(A) = ∑_w Re⟨b_w, A b_w⟩ in `[0, ∞]`.
* `Hilbert6.IsTraceClass` (`def:hall-trace-class`): tr⁺|A| < ∞.
* `Hilbert6.trace` (`def:hall-trace`): tr(A) = ∑_w ⟨b_w, A b_w⟩ in `ℂ`.

## Main statements

* `tsum_ofReal_re_inner_apply_eq` (`prpstn:hall-19.1`).
* `exists_polar_decomposition` (`lmm:polar-decomposition`).
* `hall_19_3` (`prpstn:hall-19.3`), `isTraceClass_ideal` (`crllr:trace-class-ideal`).
-/

namespace Hilbert6

open scoped InnerProductSpace InnerProduct ENNReal ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {J K : Type*}

variable (H) in
/-- The index set `W ⊆ H` of the fixed Hilbert basis `{b_w}_{w ∈ W}` of `H` used by the trace
of Hall's Definition 19.2, chosen once from `exists_hilbertBasis`.

Blueprint: def:hall-19.2 -/
noncomputable def traceBasisIndex : Set H :=
  Classical.choose (exists_hilbertBasis ℂ H)

variable (H) in
/-- The fixed Hilbert basis `{b_w}_{w ∈ W}` of `H` used by the trace of Hall's Definition 19.2,
indexed by `traceBasisIndex H` and chosen once from `exists_hilbertBasis`.

Blueprint: def:hall-19.2 -/
noncomputable def traceBasis : HilbertBasis (traceBasisIndex H) ℂ H :=
  Classical.choose (Classical.choose_spec (exists_hilbertBasis ℂ H))

/-- The closure `M` of the range of `|A|`. -/
local notation "𝓜 " A:max =>
  Submodule.topologicalClosure (LinearMap.range (ContinuousLinearMap.abs A : H →ₗ[ℂ] H))

/-! ### Hilbert–Schmidt sums -/

omit [CompleteSpace H] in
/-- **A finite Hilbert–Schmidt sum is a real series.** If `∑ ‖S e_j‖ₑ² < ∞`, then
`j ↦ ‖S e_j‖²` is summable in `ℝ` with sum the real part of the `[0, ∞]` sum.

Blueprint: lmm:hs-sum-finite-summable -/
theorem summable_norm_sq_of_tsum_enorm_sq_lt_top (e : HilbertBasis J ℂ H) {S : H →L[ℂ] H}
    (hS : ∑' j, ‖S (e j)‖ₑ ^ 2 < ∞) :
    Summable (fun j => ‖S (e j)‖ ^ 2) ∧
      ∑' j, ‖S (e j)‖ ^ 2 = (∑' j, ‖S (e j)‖ₑ ^ 2).toReal := by
  have h2 : ∀ j, (‖S (e j)‖ₑ ^ 2).toReal = ‖S (e j)‖ ^ 2 := fun j => by
    rw [ENNReal.toReal_pow, toReal_eNorm]
  refine ⟨?_, ?_⟩
  · simpa only [h2] using ENNReal.summable_toReal hS.ne
  · rw [ENNReal.tsum_toReal_eq (fun j => by finiteness)]
    simp only [h2]

/-- **Hilbert–Schmidt sums of an operator and its adjoint.** For Hilbert bases `{e_j}`, `{f_k}`,
`∑_j ‖S e_j‖² = ∑_k ‖S* f_k‖²` in `[0, ∞]`.

Blueprint: lmm:hs-sum-adjoint-swap -/
theorem tsum_enorm_sq_apply_eq_tsum_adjoint (e : HilbertBasis J ℂ H) (f : HilbertBasis K ℂ H)
    (S : H →L[ℂ] H) :
    ∑' j, ‖S (e j)‖ₑ ^ 2 = ∑' k, ‖(S†) (f k)‖ₑ ^ 2 := by
  calc ∑' j, ‖S (e j)‖ₑ ^ 2 = ∑' j, ∑' k, ‖⟪f k, S (e j)⟫_ℂ‖ₑ ^ 2 := by
        simp_rw [f.tsum_eNorm_inner_sq]
    _ = ∑' k, ∑' j, ‖⟪e j, (S†) (f k)⟫_ℂ‖ₑ ^ 2 := by
        rw [tsum_comm]
        congr 1; ext k; congr 1; ext j
        rw [← ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm, RCLike.eNorm_conj]
    _ = ∑' k, ‖(S†) (f k)‖ₑ ^ 2 := by simp_rw [e.tsum_eNorm_inner_sq]

/-- **Hilbert–Schmidt sums are basis-independent.** For Hilbert bases `{e_j}`, `{f_k}`,
`∑_j ‖S e_j‖² = ∑_k ‖S f_k‖² = ∑_j ‖S* e_j‖²` in `[0, ∞]`.

Blueprint: lmm:hs-sum-basis-independent -/
theorem tsum_enorm_sq_apply_eq (e : HilbertBasis J ℂ H) (f : HilbertBasis K ℂ H)
    (S : H →L[ℂ] H) :
    ∑' j, ‖S (e j)‖ₑ ^ 2 = ∑' k, ‖S (f k)‖ₑ ^ 2 ∧
      ∑' j, ‖S (e j)‖ₑ ^ 2 = ∑' j, ‖(S†) (e j)‖ₑ ^ 2 := by
  refine ⟨?_, tsum_enorm_sq_apply_eq_tsum_adjoint e e S⟩
  rw [tsum_enorm_sq_apply_eq_tsum_adjoint e f S, tsum_enorm_sq_apply_eq_tsum_adjoint f f (S†),
    ContinuousLinearMap.adjoint_adjoint]

omit [CompleteSpace H] in
/-- **Hilbert–Schmidt sums under left composition.**
`∑_j ‖B S e_j‖² ≤ ‖B‖² ∑_j ‖S e_j‖²` in `[0, ∞]`.

Blueprint: lmm:hs-sum-comp-left -/
theorem tsum_enorm_sq_comp_left_le (e : HilbertBasis J ℂ H) (B S : H →L[ℂ] H) :
    ∑' j, ‖B (S (e j))‖ₑ ^ 2 ≤ ‖B‖ₑ ^ 2 * ∑' j, ‖S (e j)‖ₑ ^ 2 := by
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun j => ?_
  rw [← mul_pow]
  gcongr
  exact B.le_opENorm _

/-- **Hilbert–Schmidt sums under right composition.**
`∑_j ‖S B e_j‖² ≤ ‖B‖² ∑_j ‖S e_j‖²` in `[0, ∞]`.

Blueprint: lmm:hs-sum-comp-right -/
theorem tsum_enorm_sq_comp_right_le (e : HilbertBasis J ℂ H) (B S : H →L[ℂ] H) :
    ∑' j, ‖S (B (e j))‖ₑ ^ 2 ≤ ‖B‖ₑ ^ 2 * ∑' j, ‖S (e j)‖ₑ ^ 2 := by
  have h := tsum_enorm_sq_comp_left_le e (B†) (S†)
  rw [LinearIsometryEquiv.eNorm_map, ← (tsum_enorm_sq_apply_eq e e S).2] at h
  calc ∑' j, ‖S (B (e j))‖ₑ ^ 2 = ∑' j, ‖(S ∘L B) (e j)‖ₑ ^ 2 := rfl
    _ = ∑' j, ‖((S ∘L B)†) (e j)‖ₑ ^ 2 := (tsum_enorm_sq_apply_eq e e _).2
    _ ≤ _ := by rw [ContinuousLinearMap.adjoint_comp]; exact h

omit [CompleteSpace H] in
/-- **The Hilbert–Schmidt pairing converges absolutely.** If `X` and `Y` have finite
Hilbert–Schmidt sums in `{e_j}`, then `j ↦ |⟨X e_j, Y e_j⟩|` is summable and
`∑_j |⟨X e_j, Y e_j⟩| ≤ ½ (∑_j ‖X e_j‖² + ∑_j ‖Y e_j‖²)`.

Blueprint: lmm:hs-pairing-summable -/
theorem summable_norm_inner_apply_apply (e : HilbertBasis J ℂ H) {X Y : H →L[ℂ] H}
    (hX : ∑' j, ‖X (e j)‖ₑ ^ 2 < ∞) (hY : ∑' j, ‖Y (e j)‖ₑ ^ 2 < ∞) :
    Summable (fun j => ‖⟪X (e j), Y (e j)⟫_ℂ‖) ∧
      ∑' j, ‖⟪X (e j), Y (e j)⟫_ℂ‖ ≤
        1 / 2 * (∑' j, ‖X (e j)‖ ^ 2 + ∑' j, ‖Y (e j)‖ ^ 2) := by
  have hXs := (summable_norm_sq_of_tsum_enorm_sq_lt_top e hX).1
  have hYs := (summable_norm_sq_of_tsum_enorm_sq_lt_top e hY).1
  have hb : ∀ j, ‖⟪X (e j), Y (e j)⟫_ℂ‖ ≤ 1 / 2 * (‖X (e j)‖ ^ 2 + ‖Y (e j)‖ ^ 2) := fun j =>
    (norm_inner_le_norm _ _).trans (by nlinarith [two_mul_le_add_sq ‖X (e j)‖ ‖Y (e j)‖])
  have hs := (hXs.add hYs).mul_left (1 / 2)
  refine ⟨hs.of_nonneg_of_le (fun _ => norm_nonneg _) hb, ?_⟩
  rw [← hXs.tsum_add hYs, ← tsum_mul_left]
  exact (hs.of_nonneg_of_le (fun _ => norm_nonneg _) hb).tsum_le_tsum hb hs

omit [CompleteSpace H] in
/-- **Squared coefficients are summable over two bases.** If `S` has finite Hilbert–Schmidt sum
in `{e_j}` and `{f_k}` is a Hilbert basis, then `(j, k) ↦ |⟨f_k, S e_j⟩|²` is summable over
`J × K`.

Blueprint: lmm:hs-coefficients-summable -/
theorem summable_norm_inner_sq_prod (e : HilbertBasis J ℂ H) (f : HilbertBasis K ℂ H)
    {S : H →L[ℂ] H} (hS : ∑' j, ‖S (e j)‖ₑ ^ 2 < ∞) :
    Summable (fun p : J × K => ‖⟪f p.2, S (e p.1)⟫_ℂ‖ ^ 2) := by
  refine (summable_prod_of_nonneg fun p => sq_nonneg ‖⟪f p.2, S (e p.1)⟫_ℂ‖).2
    ⟨fun j => f.summable_norm_inner_sq (S (e j)), ?_⟩
  have h : ∀ j, ∑' k, ‖⟪f k, S (e j)⟫_ℂ‖ ^ 2 = ‖S (e j)‖ ^ 2 := fun j =>
    f.tsum_norm_inner_sq (S (e j))
  exact (summable_congr h).2 (summable_norm_sq_of_tsum_enorm_sq_lt_top e hS).1

omit [CompleteSpace H] in
/-- **A summable double family.** If `X` and `Y` have finite Hilbert–Schmidt sums in `{e_j}` and
`{f_k}` is a Hilbert basis, then `(j, k) ↦ ⟨X e_j, f_k⟩⟨f_k, Y e_j⟩` is summable over `J × K`,
and so is its norm.

Blueprint: lmm:hs-double-sum-summable -/
theorem summable_inner_mul_inner_prod (e : HilbertBasis J ℂ H) (f : HilbertBasis K ℂ H)
    {X Y : H →L[ℂ] H} (hX : ∑' j, ‖X (e j)‖ₑ ^ 2 < ∞) (hY : ∑' j, ‖Y (e j)‖ₑ ^ 2 < ∞) :
    Summable (fun p : J × K => ⟪X (e p.1), f p.2⟫_ℂ * ⟪f p.2, Y (e p.1)⟫_ℂ) ∧
      Summable (fun p : J × K => ‖⟪X (e p.1), f p.2⟫_ℂ * ⟪f p.2, Y (e p.1)⟫_ℂ‖) := by
  have hs := ((summable_norm_inner_sq_prod e f hX).add
    (summable_norm_inner_sq_prod e f hY)).mul_left (1 / 2)
  have hb : ∀ p : J × K, ‖⟪X (e p.1), f p.2⟫_ℂ * ⟪f p.2, Y (e p.1)⟫_ℂ‖ ≤
      1 / 2 * (‖⟪f p.2, X (e p.1)⟫_ℂ‖ ^ 2 + ‖⟪f p.2, Y (e p.1)⟫_ℂ‖ ^ 2) := fun p => by
    rw [norm_mul, norm_inner_symm]
    nlinarith [two_mul_le_add_sq ‖⟪f p.2, X (e p.1)⟫_ℂ‖ ‖⟪f p.2, Y (e p.1)⟫_ℂ‖]
  have hn := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  exact ⟨hn.of_norm, hn⟩

/-- **Rearranging the terms of the pairing.**
`⟨X e_j, f_k⟩⟨f_k, Y e_j⟩ = ⟨Y* f_k, e_j⟩⟨e_j, X* f_k⟩`, with row sums
`∑_k ⟨X e_j, f_k⟩⟨f_k, Y e_j⟩ = ⟨X e_j, Y e_j⟩` and column sums
`∑_j ⟨Y* f_k, e_j⟩⟨e_j, X* f_k⟩ = ⟨Y* f_k, X* f_k⟩`.

Blueprint: lmm:hs-pairing-swap-term -/
theorem inner_mul_inner_swap (e : HilbertBasis J ℂ H) (f : HilbertBasis K ℂ H)
    (X Y : H →L[ℂ] H) :
    (∀ j k, ⟪X (e j), f k⟫_ℂ * ⟪f k, Y (e j)⟫_ℂ = ⟪(Y†) (f k), e j⟫_ℂ * ⟪e j, (X†) (f k)⟫_ℂ) ∧
      (∀ j, ∑' k, ⟪X (e j), f k⟫_ℂ * ⟪f k, Y (e j)⟫_ℂ = ⟪X (e j), Y (e j)⟫_ℂ) ∧
      (∀ k, ∑' j, ⟪(Y†) (f k), e j⟫_ℂ * ⟪e j, (X†) (f k)⟫_ℂ = ⟪(Y†) (f k), (X†) (f k)⟫_ℂ) :=
  ⟨fun j k => by
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right, mul_comm],
    fun j => f.tsum_inner_mul_inner _ _, fun k => e.tsum_inner_mul_inner _ _⟩

/-- **Exchanging the Hilbert–Schmidt pairing.** If `X` and `Y` have finite Hilbert–Schmidt sums
in `{e_j}` and `{f_k}` is a Hilbert basis, then `∑_j ⟨X e_j, Y e_j⟩ = ∑_k ⟨Y* f_k, X* f_k⟩`.

Blueprint: lmm:hs-pairing-swap -/
theorem tsum_inner_apply_apply_eq_adjoint (e : HilbertBasis J ℂ H) (f : HilbertBasis K ℂ H)
    {X Y : H →L[ℂ] H} (hX : ∑' j, ‖X (e j)‖ₑ ^ 2 < ∞) (hY : ∑' j, ‖Y (e j)‖ₑ ^ 2 < ∞) :
    ∑' j, ⟪X (e j), Y (e j)⟫_ℂ = ∑' k, ⟪(Y†) (f k), (X†) (f k)⟫_ℂ := by
  obtain ⟨h1, h2, h3⟩ := inner_mul_inner_swap e f X Y
  calc ∑' j, ⟪X (e j), Y (e j)⟫_ℂ = ∑' j, ∑' k, ⟪X (e j), f k⟫_ℂ * ⟪f k, Y (e j)⟫_ℂ :=
        tsum_congr fun j => (h2 j).symm
    _ = ∑' k, ∑' j, ⟪X (e j), f k⟫_ℂ * ⟪f k, Y (e j)⟫_ℂ :=
        ((summable_inner_mul_inner_prod e f hX hY).1.tsum_comm).symm
    _ = ∑' k, ⟪(Y†) (f k), (X†) (f k)⟫_ℂ := by simp_rw [h1, h3]

/-- **The Hilbert–Schmidt pairing is basis-independent.** If `X` and `Y` have finite
Hilbert–Schmidt sums in `{e_j}`, then `∑_j ⟨X e_j, Y e_j⟩ = ∑_k ⟨X f_k, Y f_k⟩` for every Hilbert
basis `{f_k}`.

Blueprint: lmm:hs-pairing-basis-independent -/
theorem tsum_inner_apply_apply_eq (e : HilbertBasis J ℂ H) (f : HilbertBasis K ℂ H)
    {X Y : H →L[ℂ] H} (hX : ∑' j, ‖X (e j)‖ₑ ^ 2 < ∞) (hY : ∑' j, ‖Y (e j)‖ₑ ^ 2 < ∞) :
    ∑' j, ⟪X (e j), Y (e j)⟫_ℂ = ∑' k, ⟪X (f k), Y (f k)⟫_ℂ := by
  have hX' := tsum_enorm_sq_apply_eq_tsum_adjoint e f X ▸ hX
  have hY' := tsum_enorm_sq_apply_eq_tsum_adjoint e f Y ▸ hY
  rw [tsum_inner_apply_apply_eq_adjoint e f hX hY, tsum_inner_apply_apply_eq_adjoint f f hY' hX']
  simp only [ContinuousLinearMap.adjoint_adjoint]

/-! ### The trace of a non-negative operator -/

/-- **Diagonal matrix elements of a non-negative operator.** If `A ≥ 0`, then `√A ≥ 0`,
`√A* = √A`, `√A* √A = A`, and `Re⟨ψ, Aψ⟩ = ⟨ψ, Aψ⟩ = ‖√A ψ‖²` for every `ψ`.

Blueprint: lmm:sqrt-inner-eq-norm-sq -/
theorem sqrt_inner_eq_norm_sq {A : H →L[ℂ] H} (hA : A.IsPositive) :
    (CFC.sqrt A).IsPositive ∧ (CFC.sqrt A)† = CFC.sqrt A ∧ (CFC.sqrt A)† ∘L CFC.sqrt A = A ∧
      ∀ ψ : H, ((⟪ψ, A ψ⟫_ℂ).re : ℂ) = ⟪ψ, A ψ⟫_ℂ ∧
        ⟪ψ, A ψ⟫_ℂ = ((‖CFC.sqrt A ψ‖ ^ 2 : ℝ) : ℂ) := by
  have h0 : 0 ≤ A := ContinuousLinearMap.nonneg_iff_isPositive.2 hA
  have hs0 : 0 ≤ CFC.sqrt A := CFC.sqrt_nonneg A
  have hsa : (CFC.sqrt A)† = CFC.sqrt A := hs0.isSelfAdjoint
  have hmul : (CFC.sqrt A)† ∘L CFC.sqrt A = A := by
    rw [hsa]; exact CFC.sqrt_mul_sqrt_self A h0
  refine ⟨ContinuousLinearMap.nonneg_iff_isPositive.1 hs0, hsa, hmul, fun ψ => ?_⟩
  have h2 : ⟪ψ, A ψ⟫_ℂ = ((‖CFC.sqrt A ψ‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [← hmul]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  exact ⟨by rw [h2, Complex.ofReal_re], h2⟩

/-- **Hall's Proposition 19.1.** If `A ≥ 0`, then for any two Hilbert bases `{e_j}`, `{f_k}`,
`∑_j ⟨e_j, A e_j⟩ = ∑_k ⟨f_k, A f_k⟩` in `[0, ∞]`, each term read as `ofReal (Re ⟨e_j, A e_j⟩)`.

Blueprint: prpstn:hall-19.1 -/
theorem tsum_ofReal_re_inner_apply_eq {A : H →L[ℂ] H} (hA : A.IsPositive)
    (e : HilbertBasis J ℂ H) (f : HilbertBasis K ℂ H) :
    ∑' j, ENNReal.ofReal (⟪e j, A (e j)⟫_ℂ).re = ∑' k, ENNReal.ofReal (⟪f k, A (f k)⟫_ℂ).re := by
  have key : ∀ x : H, ENNReal.ofReal (⟪x, A x⟫_ℂ).re = ‖CFC.sqrt A x‖ₑ ^ 2 := fun x => by
    rw [((sqrt_inner_eq_norm_sq hA).2.2.2 x).2, Complex.ofReal_re,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [key]
  exact (tsum_enorm_sq_apply_eq e f _).1

/-- The **trace** `tr⁺(A) = ∑_w Re⟨b_w, A b_w⟩ ∈ [0, ∞]` of an operator `A`, summed over the
fixed Hilbert basis `{b_w}_{w ∈ W}` of `H` given by `exists_hilbertBasis`. It is meant for
non-negative `A`, where every Hilbert basis gives the same value (`traceNonneg_eq_tsum`). This
is Hall's trace of Definition 19.2 for non-negative self-adjoint operators.

Blueprint: def:hall-19.2 -/
noncomputable def traceNonneg (A : H →L[ℂ] H) : ℝ≥0∞ :=
  ∑' w, ENNReal.ofReal (⟪traceBasis H w, A (traceBasis H w)⟫_ℂ).re

/-- **The trace of a non-negative operator in any basis.** If `A ≥ 0` and `{e_j}` is a Hilbert
basis, then `tr⁺(A) = ∑_j Re⟨e_j, A e_j⟩ = ∑_j ‖√A e_j‖²` in `[0, ∞]`.

Blueprint: lmm:trace-nonneg-eq-tsum -/
theorem traceNonneg_eq_tsum {A : H →L[ℂ] H} (hA : A.IsPositive) (e : HilbertBasis J ℂ H) :
    traceNonneg A = ∑' j, ENNReal.ofReal (⟪e j, A (e j)⟫_ℂ).re ∧
      traceNonneg A = ∑' j, ‖CFC.sqrt A (e j)‖ₑ ^ 2 := by
  have h := tsum_ofReal_re_inner_apply_eq hA (traceBasis H) e
  refine ⟨h, h.trans ?_⟩
  congr 1; ext j
  rw [((sqrt_inner_eq_norm_sq hA).2.2.2 (e j)).2, Complex.ofReal_re,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **A summable diagonal bounds the trace.** If `j ↦ |⟨e_j, T e_j⟩|` is summable, then
`∑_j ofReal (Re⟨e_j, T e_j⟩) < ∞`, and if moreover `T ≥ 0`, then `tr⁺(T) < ∞`.

Blueprint: lmm:trace-finite-of-summable-diagonal -/
theorem traceNonneg_lt_top_of_summable (e : HilbertBasis J ℂ H) {T : H →L[ℂ] H}
    (hT : Summable (fun j => ‖⟪e j, T (e j)⟫_ℂ‖)) :
    ∑' j, ENNReal.ofReal (⟪e j, T (e j)⟫_ℂ).re < ∞ ∧ (T.IsPositive → traceNonneg T < ∞) := by
  have h1 : ∑' j, ENNReal.ofReal (⟪e j, T (e j)⟫_ℂ).re < ∞ := by
    calc ∑' j, ENNReal.ofReal (⟪e j, T (e j)⟫_ℂ).re
        ≤ ∑' j, ENNReal.ofReal ‖⟪e j, T (e j)⟫_ℂ‖ :=
          tsum_le_tsum fun _ => ENNReal.ofReal_le_ofReal (Complex.re_le_norm _)
      _ = ENNReal.ofReal (∑' j, ‖⟪e j, T (e j)⟫_ℂ‖) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hT).symm
      _ < ∞ := ENNReal.ofReal_lt_top
  exact ⟨h1, fun hTp => (traceNonneg_eq_tsum hTp e).1 ▸ h1⟩

/-! ### Trace-class operators -/

/-- An operator `A` is **trace class** if `tr⁺|A| < ∞`, where `|A| = √(A*A)` is
`ContinuousLinearMap.abs A`. This is Hall's Definition 19.2 for general `A`.

Blueprint: def:hall-trace-class -/
def IsTraceClass (A : H →L[ℂ] H) : Prop :=
  traceNonneg A.abs < ∞

/-- **Non-negative trace-class operators.** If `A ≥ 0`, then `|A| = A`, so `A` is trace class
if and only if `tr⁺(A) < ∞`.

Blueprint: lmm:trace-class-of-nonneg -/
theorem isTraceClass_iff_of_isPositive {A : H →L[ℂ] H} (hA : A.IsPositive) :
    A.abs = A ∧ (IsTraceClass A ↔ traceNonneg A < ∞) := by
  have h := hA.abs_eq_self
  exact ⟨h, by rw [IsTraceClass, h]⟩

/-! ### Polar decomposition -/

/-- **The corestriction of `|A|` has dense range.** The corestriction `ι : H → M`,
`x ↦ |A|x`, of `|A|` to the closure `M` of its range has dense range in `M`.

Blueprint: lmm:abs-corestrict-dense-range -/
theorem denseRange_abs_codRestrict (A : H →L[ℂ] H) :
    DenseRange (LinearMap.codRestrict (𝓜 A) (A.abs : H →ₗ[ℂ] H)
      (fun x => Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x))) := by
  rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
  intro y hy
  rw [Submodule.topologicalClosure_coe] at hy
  exact hy

/-- **`|A|x ↦ Ax` extends to an isometry.** There is a linear isometry `V : M → H` on the
closure `M` of the range of `|A|` with `V(|A|x) = Ax` for every `x`.

Blueprint: lmm:abs-isometry-extension -/
theorem exists_linearIsometry_abs_apply (A : H →L[ℂ] H) :
    ∃ V : (𝓜 A) →ₗᵢ[ℂ] H, ∀ x : H,
      V ⟨A.abs x, Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x)⟩ = A x :=
  ⟨(A : H →ₗ[ℂ] H).extendOfIsometry (denseRange_abs_codRestrict A)
      (fun x => (A.norm_abs_apply x).symm),
    fun x => LinearMap.extendOfIsometry_eq _ (denseRange_abs_codRestrict A)
      (fun x => (A.norm_abs_apply x).symm) x⟩

/-- **An isometry after a projection is a contraction.** For every linear isometry
`V : M → H` on the closure `M` of the range of `|A|`, `‖V ∘ P_M‖ ≤ 1`.

Blueprint: lmm:isometry-comp-projection-norm -/
theorem norm_linearIsometry_comp_orthogonalProjectionOnto_le (A : H →L[ℂ] H)
    (V : (𝓜 A) →ₗᵢ[ℂ] H) :
    ‖V.toContinuousLinearMap ∘L (𝓜 A).orthogonalProjectionOnto‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
    simpa using mul_le_mul V.norm_toContinuousLinearMap_le
      ((𝓜 A).orthogonalProjectionOnto_norm_le) (norm_nonneg _) zero_le_one

/-- **A partial isometry for `A`.** There is `U` with `‖U‖ ≤ 1`, `U|A| = A`, and
`⟨U y, U|A|x⟩ = ⟨y, |A|x⟩` for all `x, y`.

Blueprint: lmm:polar-partial-isometry -/
theorem exists_partialIsometry_abs (A : H →L[ℂ] H) :
    ∃ U : H →L[ℂ] H, ‖U‖ ≤ 1 ∧ U ∘L A.abs = A ∧
      ∀ x y : H, ⟪U y, U (A.abs x)⟫_ℂ = ⟪y, A.abs x⟫_ℂ := by
  obtain ⟨V, hV⟩ := exists_linearIsometry_abs_apply A
  have hP : ∀ x, (𝓜 A).orthogonalProjectionOnto (A.abs x) =
      ⟨A.abs x, Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x)⟩ :=
    fun x => Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨A.abs x, Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x)⟩ : 𝓜 A)
  refine ⟨V.toContinuousLinearMap ∘L (𝓜 A).orthogonalProjectionOnto,
    norm_linearIsometry_comp_orthogonalProjectionOnto_le A V, ?_, fun x y => ?_⟩
  · ext x
    simp [hP, hV]
  · simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, hP,
      LinearIsometry.inner_map_map]
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ _

/-- **Polar decomposition of a bounded operator.** For every `A` there is `U` with `‖U‖ ≤ 1`,
`A = U|A|` and `|A| = U*A`.

Blueprint: lmm:polar-decomposition -/
theorem exists_polar_decomposition (A : H →L[ℂ] H) :
    ∃ U : H →L[ℂ] H, ‖U‖ ≤ 1 ∧ A = U ∘L A.abs ∧ A.abs = U† ∘L A := by
  obtain ⟨U, hU, hUA, hinner⟩ := exists_partialIsometry_abs A
  refine ⟨U, hU, hUA.symm, ?_⟩
  ext x
  refine ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, ← hinner x y,
    ← ContinuousLinearMap.comp_apply U A.abs, hUA]

/-! ### Hilbert–Schmidt factorisations -/

/-- **The Hilbert–Schmidt sum of `√|A|`.** For every Hilbert basis `{e_j}`, `√|A|* = √|A|`,
`√|A| √|A| = |A|` and `∑_j ‖√|A| e_j‖² = tr⁺|A|`; in particular `√|A|` has finite
Hilbert–Schmidt sum when `A` is trace class.

Blueprint: lmm:sqrt-abs-hs-sum -/
theorem sqrt_abs_tsum_enorm_sq (A : H →L[ℂ] H) (e : HilbertBasis J ℂ H) :
    (CFC.sqrt A.abs)† = CFC.sqrt A.abs ∧ CFC.sqrt A.abs ∘L CFC.sqrt A.abs = A.abs ∧
      ∑' j, ‖CFC.sqrt A.abs (e j)‖ₑ ^ 2 = traceNonneg A.abs ∧
      (IsTraceClass A → ∑' j, ‖CFC.sqrt A.abs (e j)‖ₑ ^ 2 < ∞) := by
  obtain ⟨-, h1, h2, -⟩ := sqrt_inner_eq_norm_sq A.isPositive_abs
  have h3 := (traceNonneg_eq_tsum A.isPositive_abs e).2
  exact ⟨h1, by rwa [h1] at h2, h3.symm, fun h => h3 ▸ h⟩

/-- **The square-root factorisation of `A`.** If `A = U|A|` and `R = √|A|`, then
`(R U*)* R = (U R) R = A`.

Blueprint: lmm:polar-sqrt-factorisation -/
theorem sqrt_abs_factorisation {A U : H →L[ℂ] H} (hU : A = U ∘L A.abs) :
    (CFC.sqrt A.abs ∘L U†)† ∘L CFC.sqrt A.abs = (U ∘L CFC.sqrt A.abs) ∘L CFC.sqrt A.abs ∧
      (U ∘L CFC.sqrt A.abs) ∘L CFC.sqrt A.abs = A := by
  obtain ⟨h1, h2, -⟩ := sqrt_abs_tsum_enorm_sq A (traceBasis H)
  refine ⟨by rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, h1], ?_⟩
  rw [ContinuousLinearMap.comp_assoc, h2, ← hU]

/-- **A trace-class operator has a Hilbert–Schmidt factorisation.** If `A` is trace class,
there are `X, Y` with `A = X* Y` such that `X` and `Y` have finite Hilbert–Schmidt sums in every
Hilbert basis.

Blueprint: lmm:trace-class-hs-factorisation -/
theorem IsTraceClass.exists_hs_factorisation {A : H →L[ℂ] H} (hA : IsTraceClass A) :
    ∃ X Y : H →L[ℂ] H, A = X† ∘L Y ∧
      ∀ {ι : Type*} (e : HilbertBasis ι ℂ H),
        ∑' i, ‖X (e i)‖ₑ ^ 2 < ∞ ∧ ∑' i, ‖Y (e i)‖ₑ ^ 2 < ∞ := by
  obtain ⟨U, -, hU, -⟩ := exists_polar_decomposition A
  refine ⟨CFC.sqrt A.abs ∘L U†, CFC.sqrt A.abs, ?_, fun e => ?_⟩
  · rw [(sqrt_abs_factorisation hU).1, (sqrt_abs_factorisation hU).2]
  have hR := (sqrt_abs_tsum_enorm_sq A e).2.2.2 hA
  exact ⟨lt_of_le_of_lt (tsum_enorm_sq_comp_right_le e (U†) _)
    (ENNReal.mul_lt_top (by simp) hR), hR⟩

/-- **The diagonal of a Hilbert–Schmidt factorisation.** If `X` and `Y` have finite
Hilbert–Schmidt sums in `{e_j}`, then `⟨e_j, X*Y e_j⟩ = ⟨X e_j, Y e_j⟩` for every `j`, and
`j ↦ |⟨e_j, X*Y e_j⟩|` is summable.

Blueprint: lmm:hs-factorisation-diagonal-summable -/
theorem summable_norm_inner_adjoint_comp (e : HilbertBasis J ℂ H) {X Y : H →L[ℂ] H}
    (hX : ∑' j, ‖X (e j)‖ₑ ^ 2 < ∞) (hY : ∑' j, ‖Y (e j)‖ₑ ^ 2 < ∞) :
    (∀ j, ⟪e j, (X† ∘L Y) (e j)⟫_ℂ = ⟪X (e j), Y (e j)⟫_ℂ) ∧
      Summable (fun j => ‖⟪e j, (X† ∘L Y) (e j)⟫_ℂ‖) := by
  have h : ∀ j, ⟪e j, (X† ∘L Y) (e j)⟫_ℂ = ⟪X (e j), Y (e j)⟫_ℂ := fun j =>
    ContinuousLinearMap.adjoint_inner_right X (e j) (Y (e j))
  exact ⟨h, by simpa only [h] using (summable_norm_inner_apply_apply e hX hY).1⟩

/-- **An operator with a Hilbert–Schmidt factorisation is trace class.** If `X` and `Y` have
finite Hilbert–Schmidt sums in `{e_j}`, then `X* Y` is trace class.

Blueprint: lmm:hs-factorisation-trace-class -/
theorem isTraceClass_adjoint_comp (e : HilbertBasis J ℂ H) {X Y : H →L[ℂ] H}
    (hX : ∑' j, ‖X (e j)‖ₑ ^ 2 < ∞) (hY : ∑' j, ‖Y (e j)‖ₑ ^ 2 < ∞) :
    IsTraceClass (X† ∘L Y) := by
  obtain ⟨W, -, -, habs⟩ := exists_polar_decomposition (X† ∘L Y)
  have hXW : ∑' j, ‖(X ∘L W) (e j)‖ₑ ^ 2 < ∞ :=
    lt_of_le_of_lt (tsum_enorm_sq_comp_right_le e W X) (ENNReal.mul_lt_top (by simp) hX)
  have habs' : (X† ∘L Y).abs = (X ∘L W)† ∘L Y := by
    rw [habs, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
  have hs := (summable_norm_inner_adjoint_comp e hXW hY).2
  rw [← habs'] at hs
  exact (traceNonneg_lt_top_of_summable e hs).2 (ContinuousLinearMap.isPositive_abs _)

/-! ### The trace of a trace-class operator -/

/-- The **trace** `tr(A) = ∑_w ⟨b_w, A b_w⟩ ∈ ℂ` of an operator `A`, an unconditional sum over
the fixed Hilbert basis `{b_w}_{w ∈ W}` of `traceNonneg`; it is `0` when the family is not
summable. It is meant for trace-class `A`, for which the sum converges absolutely and every
Hilbert basis gives the same value (`IsTraceClass.trace_eq_tsum`). This is Hall's trace of
Proposition 19.3.

Blueprint: def:hall-trace -/
noncomputable def trace (A : H →L[ℂ] H) : ℂ :=
  ∑' w, ⟪traceBasis H w, A (traceBasis H w)⟫_ℂ

/-- **The trace through a Hilbert–Schmidt factorisation.** If `X` and `Y` have finite
Hilbert–Schmidt sums in `{e_j}` and `A = X* Y`, then for every Hilbert basis `{f_k}` the sum
`∑_k ⟨f_k, A f_k⟩` converges absolutely and
`tr(A) = ∑_k ⟨f_k, A f_k⟩ = ∑_k ⟨X f_k, Y f_k⟩ = ∑_j ⟨X e_j, Y e_j⟩`.

Blueprint: lmm:trace-hs-factorisation -/
theorem trace_adjoint_comp (e : HilbertBasis J ℂ H) (f : HilbertBasis K ℂ H)
    {X Y : H →L[ℂ] H} (hX : ∑' j, ‖X (e j)‖ₑ ^ 2 < ∞) (hY : ∑' j, ‖Y (e j)‖ₑ ^ 2 < ∞) :
    Summable (fun k => ‖⟪f k, (X† ∘L Y) (f k)⟫_ℂ‖) ∧
      trace (X† ∘L Y) = ∑' k, ⟪f k, (X† ∘L Y) (f k)⟫_ℂ ∧
      ∑' k, ⟪f k, (X† ∘L Y) (f k)⟫_ℂ = ∑' k, ⟪X (f k), Y (f k)⟫_ℂ ∧
      ∑' k, ⟪X (f k), Y (f k)⟫_ℂ = ∑' j, ⟪X (e j), Y (e j)⟫_ℂ := by
  have hXf := ((tsum_enorm_sq_apply_eq e f X).1 ▸ hX)
  have hYf := ((tsum_enorm_sq_apply_eq e f Y).1 ▸ hY)
  have hXb := ((tsum_enorm_sq_apply_eq e (traceBasis H) X).1 ▸ hX)
  have hYb := ((tsum_enorm_sq_apply_eq e (traceBasis H) Y).1 ▸ hY)
  have hf := summable_norm_inner_adjoint_comp f hXf hYf
  have hb := summable_norm_inner_adjoint_comp (traceBasis H) hXb hYb
  have h1 : ∑' k, ⟪f k, (X† ∘L Y) (f k)⟫_ℂ = ∑' k, ⟪X (f k), Y (f k)⟫_ℂ :=
    tsum_congr hf.1
  have h2 : ∑' k, ⟪X (f k), Y (f k)⟫_ℂ = ∑' j, ⟪X (e j), Y (e j)⟫_ℂ :=
    (tsum_inner_apply_apply_eq e f hX hY).symm
  refine ⟨hf.2, ?_, h1, h2⟩
  rw [h1, h2, trace, tsum_congr hb.1, tsum_inner_apply_apply_eq e (traceBasis H) hX hY]

/-- **The trace in any basis.** If `A` is trace class and `{e_j}` is a Hilbert basis, then
`j ↦ |⟨e_j, A e_j⟩|` is summable and `tr(A) = ∑_j ⟨e_j, A e_j⟩`.

Blueprint: lmm:trace-class-tsum -/
theorem IsTraceClass.trace_eq_tsum {A : H →L[ℂ] H} (hA : IsTraceClass A)
    (e : HilbertBasis J ℂ H) :
    Summable (fun j => ‖⟪e j, A (e j)⟫_ℂ‖) ∧ trace A = ∑' j, ⟪e j, A (e j)⟫_ℂ := by
  obtain ⟨X, Y, rfl, h⟩ := hA.exists_hs_factorisation
  obtain ⟨h1, h2, -, -⟩ := trace_adjoint_comp e e (h e).1 (h e).2
  exact ⟨h1, h2⟩

/-- **The trace of the adjoint.** `tr(A*) = conj tr(A)` for every `A`.

Blueprint: lmm:trace-adjoint -/
theorem trace_adjoint (A : H →L[ℂ] H) : trace (A†) = conj (trace A) := by
  rw [trace, trace, Complex.conj_tsum]
  refine tsum_congr fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

/-- **The adjoint of a trace-class operator** is trace class.

Blueprint: lmm:trace-class-adjoint -/
theorem IsTraceClass.adjoint {A : H →L[ℂ] H} (hA : IsTraceClass A) : IsTraceClass (A†) := by
  obtain ⟨X, Y, rfl, h⟩ := hA.exists_hs_factorisation
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  exact isTraceClass_adjoint_comp (traceBasis H) (h _).2 (h _).1

/-- **Hilbert–Schmidt factorisations absorb bounded factors.** If `X` and `Y` have finite
Hilbert–Schmidt sums in `{e_j}`, then `(X*Y)B = X*(YB)` and `B(X*Y) = (XB*)*Y`, where `YB` and
`XB*` have finite Hilbert–Schmidt sums in `{e_j}`.

Blueprint: lmm:trace-class-mul -/
theorem adjoint_comp_comp_hs_factorisation (e : HilbertBasis J ℂ H) {X Y : H →L[ℂ] H}
    (hX : ∑' j, ‖X (e j)‖ₑ ^ 2 < ∞) (hY : ∑' j, ‖Y (e j)‖ₑ ^ 2 < ∞) (B : H →L[ℂ] H) :
    (X† ∘L Y) ∘L B = X† ∘L (Y ∘L B) ∧ B ∘L (X† ∘L Y) = (X ∘L B†)† ∘L Y ∧
      ∑' j, ‖(Y ∘L B) (e j)‖ₑ ^ 2 < ∞ ∧ ∑' j, ‖(X ∘L B†) (e j)‖ₑ ^ 2 < ∞ := by
  refine ⟨rfl, ?_, (tsum_enorm_sq_comp_right_le e B Y).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top eNorm_lt_top) hY),
    (tsum_enorm_sq_comp_right_le e (B†) X).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top eNorm_lt_top) hX)⟩
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  rfl

/-- **Trace-class operators absorb bounded factors on the right.** If `A` is trace class, then
`AB` is trace class.

Blueprint: lmm:trace-class-mul -/
theorem IsTraceClass.comp_right {A : H →L[ℂ] H} (hA : IsTraceClass A) (B : H →L[ℂ] H) :
    IsTraceClass (A ∘L B) := by
  obtain ⟨X, Y, rfl, h⟩ := hA.exists_hs_factorisation
  obtain ⟨hX, hY⟩ := h (traceBasis H)
  have hf := adjoint_comp_comp_hs_factorisation (traceBasis H) hX hY B
  rw [hf.1]
  exact isTraceClass_adjoint_comp (traceBasis H) hX hf.2.2.1

/-- **Trace-class operators absorb bounded factors on the left.** If `A` is trace class, then
`BA` is trace class.

Blueprint: lmm:trace-class-mul -/
theorem IsTraceClass.comp_left {A : H →L[ℂ] H} (hA : IsTraceClass A) (B : H →L[ℂ] H) :
    IsTraceClass (B ∘L A) := by
  obtain ⟨X, Y, rfl, h⟩ := hA.exists_hs_factorisation
  obtain ⟨hX, hY⟩ := h (traceBasis H)
  have hf := adjoint_comp_comp_hs_factorisation (traceBasis H) hX hY B
  rw [hf.2.1]
  exact isTraceClass_adjoint_comp (traceBasis H) hf.2.2.2 hY

/-- **Moving a bounded factor across the pairing.** If `X` and `Y` have finite Hilbert–Schmidt
sums in `{e_j}`, then `∑_j ⟨X e_j, Y B e_j⟩ = ∑_j ⟨X B* e_j, Y e_j⟩`.

Blueprint: lmm:hs-pairing-mul-swap -/
theorem tsum_inner_apply_comp_eq (e : HilbertBasis J ℂ H) {X Y : H →L[ℂ] H}
    (hX : ∑' j, ‖X (e j)‖ₑ ^ 2 < ∞) (hY : ∑' j, ‖Y (e j)‖ₑ ^ 2 < ∞) (B : H →L[ℂ] H) :
    ∑' j, ⟪X (e j), Y (B (e j))⟫_ℂ = ∑' j, ⟪X ((B†) (e j)), Y (e j)⟫_ℂ := by
  have hf := adjoint_comp_comp_hs_factorisation e hX hY B
  have h1 := tsum_inner_apply_apply_eq_adjoint e e hX hf.2.2.1
  have h2 := tsum_inner_apply_apply_eq_adjoint e e hf.2.2.2 hY
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left] at h1 h2
  exact h1.trans h2.symm

/-- **Cyclicity of the trace.** If `A` is trace class, then `tr(AB) = tr(BA)` for every `B`.

Blueprint: lmm:trace-mul-comm -/
theorem IsTraceClass.trace_comp_comm {A : H →L[ℂ] H} (hA : IsTraceClass A) (B : H →L[ℂ] H) :
    trace (A ∘L B) = trace (B ∘L A) := by
  obtain ⟨X, Y, rfl, h⟩ := hA.exists_hs_factorisation
  obtain ⟨hX, hY⟩ := h (traceBasis H)
  have hf := adjoint_comp_comp_hs_factorisation (traceBasis H) hX hY B
  have h1 := trace_adjoint_comp (traceBasis H) (traceBasis H) hX hf.2.2.1
  have h2 := trace_adjoint_comp (traceBasis H) (traceBasis H) hf.2.2.2 hY
  rw [hf.1, hf.2.1, h1.2.1, h1.2.2.1, h2.2.1, h2.2.2.1]
  exact tsum_inner_apply_comp_eq (traceBasis H) hX hY B

/-- **The trace of a scalar multiple.** `tr(cA) = c tr(A)` for every `A` and `c ∈ ℂ`.

Blueprint: lmm:trace-smul -/
theorem trace_smul (c : ℂ) (A : H →L[ℂ] H) : trace (c • A) = c * trace A := by
  rw [trace, trace, ← tsum_mul_left]
  exact tsum_congr fun w => inner_smul_right _ _ _

/-- **Scalar multiples of trace-class operators** are trace class.

Blueprint: lmm:trace-class-smul -/
theorem IsTraceClass.smul {A : H →L[ℂ] H} (hA : IsTraceClass A) (c : ℂ) :
    IsTraceClass (c • A) := by
  obtain ⟨X, Y, rfl, h⟩ := hA.exists_hs_factorisation
  have hc : ∑' j, ‖(c • Y) (traceBasis H j)‖ₑ ^ 2 < ∞ := by
    have : ∀ j, ‖(c • Y) (traceBasis H j)‖ₑ ^ 2 = ‖c‖ₑ ^ 2 * ‖Y (traceBasis H j)‖ₑ ^ 2 :=
      fun j => by rw [← mul_pow, ← eNorm_smul]; rfl
    rw [tsum_congr this, ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (by simp) (h _).2
  rw [← ContinuousLinearMap.comp_smul]
  exact isTraceClass_adjoint_comp (traceBasis H) (h _).1 hc

/-- **Sums of trace-class operators** are trace class.

Blueprint: lmm:trace-class-add -/
theorem IsTraceClass.add {A B : H →L[ℂ] H} (hA : IsTraceClass A) (hB : IsTraceClass B) :
    IsTraceClass (A + B) := by
  obtain ⟨U, -, -, hU⟩ := exists_polar_decomposition (A + B)
  have h1 := ((hA.comp_left (U†)).trace_eq_tsum (traceBasis H)).1
  have h2 := ((hB.comp_left (U†)).trace_eq_tsum (traceBasis H)).1
  refine (traceNonneg_lt_top_of_summable (traceBasis H) (T := (A + B).abs) ?_).2
    (A + B).isPositive_abs
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => ?_) (h1.add h2)
  rw [hU]
  simpa only [ContinuousLinearMap.comp_apply, add_apply, map_add,
    inner_add_right] using norm_add_le _ _

/-- **Additivity of the trace.** If the diagonals `w ↦ ⟨b_w, A b_w⟩` and `w ↦ ⟨b_w, B b_w⟩` in
the fixed basis of `trace` are summable (for instance, for trace-class `A` and `B`), then
`tr(A + B) = tr(A) + tr(B)`.

Blueprint: lmm:trace-add -/
theorem trace_add {A B : H →L[ℂ] H}
    (hA : Summable (fun w => ⟪traceBasis H w, A (traceBasis H w)⟫_ℂ))
    (hB : Summable (fun w => ⟪traceBasis H w, B (traceBasis H w)⟫_ℂ)) :
    trace (A + B) = trace A + trace B := by
  simpa only [trace, add_apply, inner_add_right] using hA.tsum_add hB

/-- **The two traces of a non-negative trace-class operator agree.** If `A ≥ 0` and
`tr⁺(A) < ∞`, then `A` is trace class, `tr(A)` is real, and `tr(A) = tr⁺(A)`.

Blueprint: lmm:trace-eq-of-nonneg -/
theorem trace_eq_traceNonneg {A : H →L[ℂ] H} (hA : A.IsPositive) (hfin : traceNonneg A < ∞) :
    IsTraceClass A ∧ (trace A).im = 0 ∧ trace A = ((traceNonneg A).toReal : ℂ) := by
  have hTC := (isTraceClass_iff_of_isPositive hA).2.2 hfin
  have hre : ∀ ψ : H, ((⟪ψ, A ψ⟫_ℂ).re : ℂ) = ⟪ψ, A ψ⟫_ℂ := fun ψ =>
    ((sqrt_inner_eq_norm_sq hA).2.2.2 ψ).1
  have key : trace A = ((traceNonneg A).toReal : ℂ) := by
    rw [traceNonneg, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), trace,
      Complex.ofReal_tsum]
    exact tsum_congr fun w => by
      rw [ENNReal.toReal_ofReal (by exact hA.re_inner_nonneg_right (traceBasis H w)), hre]
  exact ⟨hTC, by rw [key, Complex.ofReal_im], key⟩

/-- **Hall's Proposition 19.3.** Let `A` be trace class.
1. For every Hilbert basis `{e_j}`, `∑_j ⟨e_j, A e_j⟩` converges absolutely, with value `tr(A)`
   independent of the basis.
2. `A*` is trace class and `tr(A*) = conj tr(A)`.
3. For every `B`, `AB` and `BA` are trace class and `tr(AB) = tr(BA)`.

Blueprint: prpstn:hall-19.3 -/
theorem hall_19_3 {A : H →L[ℂ] H} (hA : IsTraceClass A) :
    (∀ {ι : Type*} (e : HilbertBasis ι ℂ H),
        Summable (fun i => ‖⟪e i, A (e i)⟫_ℂ‖) ∧ ∑' i, ⟪e i, A (e i)⟫_ℂ = trace A) ∧
      (IsTraceClass (A†) ∧ trace (A†) = conj (trace A)) ∧
      ∀ B : H →L[ℂ] H, IsTraceClass (A ∘L B) ∧ IsTraceClass (B ∘L A) ∧
        trace (A ∘L B) = trace (B ∘L A) :=
  ⟨fun e => ⟨(hA.trace_eq_tsum e).1, (hA.trace_eq_tsum e).2.symm⟩,
    ⟨hA.adjoint, trace_adjoint A⟩,
    fun B => ⟨hA.comp_right B, hA.comp_left B, hA.trace_comp_comm B⟩⟩

/-- **Trace-class operators form a two-sided `*`-ideal.** The trace-class operators contain `0`
and are closed under sums, scalar multiples, adjoints, and composition on either side with
bounded operators; and `tr(cA + B) = c tr(A) + tr(B)` for trace-class `A`, `B`.

Blueprint: crllr:trace-class-ideal -/
theorem isTraceClass_ideal :
    IsTraceClass (0 : H →L[ℂ] H) ∧
      (∀ A B : H →L[ℂ] H, IsTraceClass A → IsTraceClass B → IsTraceClass (A + B)) ∧
      (∀ (c : ℂ) (A : H →L[ℂ] H), IsTraceClass A → IsTraceClass (c • A)) ∧
      (∀ A : H →L[ℂ] H, IsTraceClass A → IsTraceClass (A†)) ∧
      (∀ A B : H →L[ℂ] H, IsTraceClass A → IsTraceClass (A ∘L B) ∧ IsTraceClass (B ∘L A)) ∧
      ∀ (c : ℂ) (A B : H →L[ℂ] H), IsTraceClass A → IsTraceClass B →
        trace (c • A + B) = c * trace A + trace B := by
  refine ⟨?_, fun A B hA hB => hA.add hB, fun c A hA => hA.smul c, fun A hA => hA.adjoint,
    fun A B hA => ⟨hA.comp_right B, hA.comp_left B⟩, fun c A B hA hB => ?_⟩
  · simp [IsTraceClass, traceNonneg]
  · rw [trace_add ((hA.smul c).trace_eq_tsum (traceBasis H)).1.of_norm
      (hB.trace_eq_tsum (traceBasis H)).1.of_norm, trace_smul]

end Hilbert6
