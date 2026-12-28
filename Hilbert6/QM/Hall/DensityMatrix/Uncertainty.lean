/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.QM.Hall.DensityMatrix.Consequences
import Mathlib.Probability.Moments.Variance
import Hilbert6.GNS.CauchySchwarz

/-!
# The uncertainty principle in Hall's density-matrix axioms

This file states the uncertainty principle of Chapter 12 of Hall, *Quantum Theory for
Mathematicians* (GTM 267), in the state form of the density-matrix axioms, with ℏ = 1: the
variance Var_Φ(A) and uncertainty Δ_Φ(A) = √Var_Φ(A) of a self-adjoint A in a state Φ, Hall's
Proposition 12.3 (zero uncertainty means an eigenvector), the uncertainty principle for bounded
observables in every state, Hall's Theorem 12.4 and Corollary 12.5 in vector states, and Hall's
Theorem 12.8 under the semi-exponentiated commutation relation (12.22).

## Main definitions

* `HallDensityMatrix.variance`, `HallDensityMatrix.uncertainty` (`def:hall-variance`).

## Main statements

* `HallDensityMatrix.uncertainty_vectorState_eq_zero_iff` (`prpstn:hall-12.3`).
* `HallDensityMatrix.uncertainty_bounded` (`thrm:hall-uncertainty-bounded`).
* `HallDensityMatrix.variance_mul_variance_vectorState_ge` (`thrm:hall-12.4`).
* `HallDensityMatrix.uncertainty_mul_uncertainty_vectorState_ge_of_commutator`
  (`crllr:hall-12.5`).
* `HallDensityMatrix.uncertainty_mul_uncertainty_ge_of_semiexponentiated` (`thrm:hall-12.8`).

## Implementation notes

Symmetry of an unbounded operator is `Spectral.Unbounded.IsSymmetric`. The domain
Dom(AB) ∩ Dom(BA) is expressed pointwise: ψ ∈ Dom(A) ∩ Dom(B) with Bψ ∈ Dom(A) and
Aψ ∈ Dom(B); no product operator is formed, and [A, B]ψ is A(Bψ) − B(Aψ). A bounded
observable A : H →L[ℂ] H enters the axioms as the unbounded operator `A.toPMap ⊤`, as in
`HallDensityMatrix.expectation_toPMap`. The unitary group of a self-adjoint B is
U(a) = `expUnitary hB a`, and the difference quotient q(a) = (ia)⁻¹(U(a)ψ − ψ) is
`generatorQuotient (expUnitary hB) ψ a`.
-/

namespace Hilbert6
namespace QM
namespace Hall
namespace DensityMatrix

open scoped InnerProductSpace ComplexOrder Topology ComplexConjugate
open Filter MeasureTheory Spectral Spectral.Unbounded Spectral.Stone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-! ### Hilbert-space lemmas -/

omit [TopologicalSpace.SeparableSpace H] in
/--
Every self-adjoint operator is symmetric: ⟪φ, Aψ⟫ = ⟪Aφ, ψ⟫ for all φ, ψ ∈ Dom(A).

Blueprint: lmm:self-adjoint-is-symmetric
-/
theorem isSymmetric_of_isSelfAdjoint {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    IsSymmetric A := by
  have h := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hA] at h
  exact isSymmetric_iff_isFormalAdjoint.mpr h

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/--
Subtracting the mean from a vector: for a unit vector ψ and c = Re⟪ψ, v⟫,
‖v − cψ‖² = ‖v‖² − c².

Blueprint: lmm:norm-sub-re-inner-smul
-/
theorem norm_sub_re_inner_smul_sq (v : H) {ψ : H} (hψ : ‖ψ‖ = 1) :
    ‖v - ((⟪ψ, v⟫_ℂ).re : ℂ) • ψ‖ ^ 2 = ‖v‖ ^ 2 - (⟪ψ, v⟫_ℂ).re ^ 2 := by
  have hs : (⟪v, ψ⟫_ℂ).re = (⟪ψ, v⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) v ψ
  rw [@norm_sub_sq ℂ, inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul, hs,
    norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hψ]
  ring

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/--
An eigenvalue is the expectation value: if A is symmetric, ψ ∈ Dom(A) is a unit vector and
Aψ = λψ, then λ = Re⟪ψ, Aψ⟫ as complex numbers.

Blueprint: lmm:eigenvalue-eq-re-inner
-/
theorem eigenvalue_eq_re_inner {A : H →ₗ.[ℂ] H} (hA : IsSymmetric A) {ψ : H}
    (hψ1 : ‖ψ‖ = 1) (hψ : ψ ∈ A.domain) {c : ℂ} (hc : A ⟨ψ, hψ⟩ = c • ψ) :
    c = ((⟪ψ, A ⟨ψ, hψ⟩⟫_ℂ).re : ℂ) := by
  have h1 : ⟪ψ, A ⟨ψ, hψ⟩⟫_ℂ = c := by
    rw [hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ1]; simp
  have h2 : conj ⟪ψ, A ⟨ψ, hψ⟩⟫_ℂ = ⟪ψ, A ⟨ψ, hψ⟩⟫_ℂ := by
    rw [inner_conj_symm]; exact (hA ⟨ψ, hψ⟩ ⟨ψ, hψ⟩).symm
  rw [Complex.conj_eq_iff_re.mp h2, h1]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/--
Hall's Proposition 12.3 for symmetric operators: for a symmetric A, a unit vector ψ ∈ Dom(A)
and c = Re⟪ψ, Aψ⟫, ‖Aψ − cψ‖ = 0 if and only if Aψ = λψ for some λ ∈ ℂ.

Blueprint: prpstn:hall-12.3-vector
-/
theorem norm_sub_re_inner_smul_eq_zero_iff {A : H →ₗ.[ℂ] H} (hA : IsSymmetric A) {ψ : H}
    (hψ1 : ‖ψ‖ = 1) (hψ : ψ ∈ A.domain) :
    ‖A ⟨ψ, hψ⟩ - ((⟪ψ, A ⟨ψ, hψ⟩⟫_ℂ).re : ℂ) • ψ‖ = 0 ↔ ∃ c : ℂ, A ⟨ψ, hψ⟩ = c • ψ := by
  rw [norm_eq_zero, sub_eq_zero]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨c, hc⟩ => eigenvalue_eq_re_inner hA hψ1 hψ hc ▸ hc⟩

/--
For every z ∈ ℂ, |z − z̄|² ≤ 4|z|².

Blueprint: lmm:abs-sub-conj-le
-/
theorem norm_sub_conj_sq_le (z : ℂ) : ‖z - conj z‖ ^ 2 ≤ 4 * ‖z‖ ^ 2 := by
  rw [Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_two, mul_pow, ← sq_abs (‖z‖), abs_norm]
  have := Complex.abs_im_le_norm z
  gcongr
  norm_num

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/--
The commutator inequality for vectors: |⟪u, v⟫ − ⟪v, u⟫|² ≤ 4‖u‖²‖v‖².

Blueprint: lmm:inner-commutator-bound
-/
theorem norm_inner_sub_inner_sq_le (u v : H) :
    ‖⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ‖ ^ 2 ≤ 4 * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [← inner_conj_symm v u, mul_assoc, ← mul_pow]
  exact (norm_sub_conj_sq_le ⟪u, v⟫_ℂ).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm u v) 2)
      (by norm_num))

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/--
Shifting by real constants: for symmetric A and B, ψ ∈ Dom(A) ∩ Dom(B) and α, β ∈ ℝ,
⟪A'ψ, B'ψ⟫ − ⟪B'ψ, A'ψ⟫ = ⟪Aψ, Bψ⟫ − ⟪Bψ, Aψ⟫, where A'ψ = Aψ − αψ and B'ψ = Bψ − βψ.

Blueprint: lmm:inner-commutator-shift
-/
theorem inner_commutator_shift {A B : H →ₗ.[ℂ] H} (hA : IsSymmetric A) (hB : IsSymmetric B)
    {ψ : H} (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) (α β : ℝ) :
    ⟪A ⟨ψ, hψA⟩ - (α : ℂ) • ψ, B ⟨ψ, hψB⟩ - (β : ℂ) • ψ⟫_ℂ -
        ⟪B ⟨ψ, hψB⟩ - (β : ℂ) • ψ, A ⟨ψ, hψA⟩ - (α : ℂ) • ψ⟫_ℂ =
      ⟪A ⟨ψ, hψA⟩, B ⟨ψ, hψB⟩⟫_ℂ - ⟪B ⟨ψ, hψB⟩, A ⟨ψ, hψA⟩⟫_ℂ := by
  have h1 : ⟪ψ, A ⟨ψ, hψA⟩⟫_ℂ = ⟪A ⟨ψ, hψA⟩, ψ⟫_ℂ := hA ⟨ψ, hψA⟩ ⟨ψ, hψA⟩
  have h2 : ⟪ψ, B ⟨ψ, hψB⟩⟫_ℂ = ⟪B ⟨ψ, hψB⟩, ψ⟫_ℂ := hB ⟨ψ, hψB⟩ ⟨ψ, hψB⟩
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, h1, h2]
  ring

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/--
Robertson's inequality for vectors: for symmetric A and B, ψ ∈ Dom(A) ∩ Dom(B) and
α, β ∈ ℝ, |⟪Aψ, Bψ⟫ − ⟪Bψ, Aψ⟫|² ≤ 4‖Aψ − αψ‖²‖Bψ − βψ‖².

Blueprint: lmm:robertson-vector
-/
theorem robertson_vector {A B : H →ₗ.[ℂ] H} (hA : IsSymmetric A) (hB : IsSymmetric B)
    {ψ : H} (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) (α β : ℝ) :
    ‖⟪A ⟨ψ, hψA⟩, B ⟨ψ, hψB⟩⟫_ℂ - ⟪B ⟨ψ, hψB⟩, A ⟨ψ, hψA⟩⟫_ℂ‖ ^ 2 ≤
      4 * ‖A ⟨ψ, hψA⟩ - (α : ℂ) • ψ‖ ^ 2 * ‖B ⟨ψ, hψB⟩ - (β : ℂ) • ψ‖ ^ 2 := by
  rw [← inner_commutator_shift hA hB hψA hψB α β]
  exact norm_inner_sub_inner_sq_le _ _

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/--
`ψ` lies in the domain Dom(AB) ∩ Dom(BA) of the commutator of two operators `A` and `B` (Hall's
Definition 12.1): ψ ∈ Dom(A) ∩ Dom(B), Bψ ∈ Dom(A) and Aψ ∈ Dom(B). No product operator is formed;
the commutator at ψ is `MemCommutatorDomain.commutator`.

Blueprint: def:commutator-domain
-/
structure MemCommutatorDomain (A B : H →ₗ.[ℂ] H) (ψ : H) : Prop where
  /-- ψ ∈ Dom(A). -/
  memA : ψ ∈ A.domain
  /-- ψ ∈ Dom(B). -/
  memB : ψ ∈ B.domain
  /-- Bψ ∈ Dom(A), so ψ ∈ Dom(AB). -/
  memBA : B ⟨ψ, memB⟩ ∈ A.domain
  /-- Aψ ∈ Dom(B), so ψ ∈ Dom(BA). -/
  memAB : A ⟨ψ, memA⟩ ∈ B.domain

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- The commutator `[A, B]ψ = A(Bψ) − B(Aψ)` at a vector ψ of Dom(AB) ∩ Dom(BA).

Blueprint: def:commutator-domain -/
def MemCommutatorDomain.commutator {A B : H →ₗ.[ℂ] H} {ψ : H} (h : MemCommutatorDomain A B ψ) :
    H :=
  A ⟨B ⟨ψ, h.memB⟩, h.memBA⟩ - B ⟨A ⟨ψ, h.memA⟩, h.memAB⟩

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/--
The commutator on Dom(AB) ∩ Dom(BA): for symmetric A and B and ψ ∈ Dom(A) ∩ Dom(B) with
Bψ ∈ Dom(A) and Aψ ∈ Dom(B), ⟪Aψ, Bψ⟫ − ⟪Bψ, Aψ⟫ = ⟪ψ, [A, B]ψ⟫ with
[A, B]ψ = A(Bψ) − B(Aψ).

Blueprint: lmm:inner-commutator-domain
-/
theorem inner_commutator_domain {A B : H →ₗ.[ℂ] H} (hA : IsSymmetric A) (hB : IsSymmetric B)
    {ψ : H} (h : MemCommutatorDomain A B ψ) :
    ⟪A ⟨ψ, h.memA⟩, B ⟨ψ, h.memB⟩⟫_ℂ - ⟪B ⟨ψ, h.memB⟩, A ⟨ψ, h.memA⟩⟫_ℂ =
      ⟪ψ, h.commutator⟫_ℂ := by
  rw [MemCommutatorDomain.commutator, inner_sub_right, hA ⟨ψ, h.memA⟩ ⟨_, h.memBA⟩,
    hB ⟨ψ, h.memB⟩ ⟨_, h.memAB⟩]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/--
Hall's Theorem 12.4 for symmetric operators: for symmetric A and B, ψ ∈ Dom(AB) ∩ Dom(BA)
and α, β ∈ ℝ, ‖Aψ − αψ‖²‖Bψ − βψ‖² ≥ ¼|⟪ψ, [A, B]ψ⟫|².

Blueprint: prpstn:hall-12.4-vector
-/
theorem hall_12_4_vector {A B : H →ₗ.[ℂ] H} (hA : IsSymmetric A) (hB : IsSymmetric B)
    {ψ : H} (h : MemCommutatorDomain A B ψ) (α β : ℝ) :
    1 / 4 * ‖⟪ψ, h.commutator⟫_ℂ‖ ^ 2 ≤
      ‖A ⟨ψ, h.memA⟩ - (α : ℂ) • ψ‖ ^ 2 * ‖B ⟨ψ, h.memB⟩ - (β : ℂ) • ψ‖ ^ 2 := by
  have h1 := robertson_vector hA hB h.memA h.memB α β
  rw [inner_commutator_domain hA hB h] at h1
  linarith

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/--
Hall's Corollary 12.5 for symmetric operators, with ℏ = 1: for symmetric A and B and a unit
vector ψ ∈ Dom(AB) ∩ Dom(BA) with [A, B]ψ = iψ, and α = Re⟪ψ, Aψ⟫, β = Re⟪ψ, Bψ⟫,
‖Aψ − αψ‖‖Bψ − βψ‖ ≥ ½.

Blueprint: crllr:hall-12.5-vector
-/
theorem hall_12_5_vector {A B : H →ₗ.[ℂ] H} (hA : IsSymmetric A) (hB : IsSymmetric B)
    {ψ : H} (hψ1 : ‖ψ‖ = 1) (h : MemCommutatorDomain A B ψ)
    (hcomm : h.commutator = Complex.I • ψ) :
    1 / 2 ≤ ‖A ⟨ψ, h.memA⟩ - ((⟪ψ, A ⟨ψ, h.memA⟩⟫_ℂ).re : ℂ) • ψ‖ *
      ‖B ⟨ψ, h.memB⟩ - ((⟪ψ, B ⟨ψ, h.memB⟩⟫_ℂ).re : ℂ) • ψ‖ := by
  have h4 := hall_12_4_vector hA hB h (⟪ψ, A ⟨ψ, h.memA⟩⟫_ℂ).re (⟪ψ, B ⟨ψ, h.memB⟩⟫_ℂ).re
  have h1 : ‖⟪ψ, h.commutator⟫_ℂ‖ = 1 := by
    rw [hcomm, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ1]; simp
  rw [h1, ← mul_pow] at h4
  exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) two_ne_zero).1 (by linarith)

/-! ### Hall's Theorem 12.8: Hilbert-space lemmas -/

omit [TopologicalSpace.SeparableSpace H] in
/--
Limits of the difference quotient and the orbit: for self-adjoint B, ψ ∈ Dom(B) and
U(a) = e^{iaB}, as a → 0 with a ≠ 0, q(a) → Bψ, q(−a) → Bψ and U(a)ψ → ψ, where
q(a) = (ia)⁻¹(U(a)ψ − ψ).

Blueprint: lmm:hall-12.8-limits
-/
theorem hall_12_8_limits {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) (ψ : B.domain) :
    Tendsto (generatorQuotient (expUnitary hB) ψ) (𝓝[≠] 0) (𝓝 (B ψ)) ∧
      Tendsto (fun a : ℝ => generatorQuotient (expUnitary hB) ψ (-a)) (𝓝[≠] 0) (𝓝 (B ψ)) ∧
      Tendsto (fun a : ℝ => expUnitary hB a ψ) (𝓝[≠] 0) (𝓝 (ψ : H)) := by
  have hq := tendsto_generatorQuotient_expUnitary hB ψ
  refine ⟨hq, hq.comp ?_, ?_⟩
  · exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun x hx => neg_ne_zero.2 hx)
  · have h := ((isStronglyContinuous_expUnitary hB ψ).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    rwa [(isOneParameterUnitaryGroup_expUnitary hB).map_zero] at h

omit [TopologicalSpace.SeparableSpace H] in
/--
The covariance relation in inner-product form: let A be symmetric, B self-adjoint with
U(a) = e^{iaB}, and ψ ∈ Dom(A) such that (12.22) holds at ψ, that is, U(a)ψ ∈ Dom(A) and
A U(a)ψ = U(a)Aψ − a U(a)ψ for every a ∈ ℝ. Then for every a ∈ ℝ,
⟪Aψ, U(a)ψ − ψ⟫ = ⟪U(−a)ψ − ψ, Aψ⟫ − a⟪ψ, U(a)ψ⟫.

Blueprint: lmm:hall-12.8-covariance
-/
theorem hall_12_8_covariance {A B : H →ₗ.[ℂ] H} (hA : IsSymmetric A) (hB : IsSelfAdjoint B)
    {ψ : H} (hψA : ψ ∈ A.domain)
    (hcov : ∀ a : ℝ, ∃ h : expUnitary hB a ψ ∈ A.domain,
      A ⟨expUnitary hB a ψ, h⟩ = expUnitary hB a (A ⟨ψ, hψA⟩) - (a : ℂ) • expUnitary hB a ψ)
    (a : ℝ) :
    ⟪A ⟨ψ, hψA⟩, expUnitary hB a ψ - ψ⟫_ℂ =
      ⟪expUnitary hB (-a) ψ - ψ, A ⟨ψ, hψA⟩⟫_ℂ - (a : ℂ) * ⟪ψ, expUnitary hB a ψ⟫_ℂ := by
  obtain ⟨h, hAU⟩ := hcov a
  have h1 := hA ⟨ψ, hψA⟩ ⟨_, h⟩
  have h2 := hA ⟨ψ, hψA⟩ ⟨ψ, hψA⟩
  have h3 := (isOneParameterUnitaryGroup_expUnitary hB).inner_apply a ψ (A ⟨ψ, hψA⟩)
  simp only [hAU, inner_sub_right, inner_smul_right] at h1
  rw [inner_sub_right, inner_sub_left, ← h1, ← h2, h3]
  ring

omit [TopologicalSpace.SeparableSpace H] in
/--
The covariance relation for the difference quotient: under the hypotheses of
`hall_12_8_covariance`, for every a ≠ 0, ⟪Aψ, q(a)⟫ = ⟪q(−a), Aψ⟫ + i⟪ψ, U(a)ψ⟫, where
q(a) = (ia)⁻¹(U(a)ψ − ψ).

Blueprint: lmm:hall-12.8-quotient
-/
theorem hall_12_8_quotient {A B : H →ₗ.[ℂ] H} (hA : IsSymmetric A) (hB : IsSelfAdjoint B)
    {ψ : H} (hψA : ψ ∈ A.domain)
    (hcov : ∀ a : ℝ, ∃ h : expUnitary hB a ψ ∈ A.domain,
      A ⟨expUnitary hB a ψ, h⟩ = expUnitary hB a (A ⟨ψ, hψA⟩) - (a : ℂ) • expUnitary hB a ψ)
    {a : ℝ} (ha : a ≠ 0) :
    ⟪A ⟨ψ, hψA⟩, generatorQuotient (expUnitary hB) ψ a⟫_ℂ =
      ⟪generatorQuotient (expUnitary hB) ψ (-a), A ⟨ψ, hψA⟩⟫_ℂ +
        Complex.I * ⟪ψ, expUnitary hB a ψ⟫_ℂ := by
  have h := hall_12_8_covariance hA hB hψA hcov a
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
  simp only [generatorQuotient, inner_smul_right, inner_smul_left, h, map_inv₀, map_mul,
    Complex.conj_I, Complex.ofReal_neg, map_neg, Complex.conj_ofReal]
  field_simp
  rw [Complex.I_sq]
  ring

omit [TopologicalSpace.SeparableSpace H] in
/--
The commutation relation in inner-product form, Hall's (12.19) for A and B: let A be
symmetric, B self-adjoint with U(a) = e^{iaB}, and ψ ∈ Dom(A) ∩ Dom(B) such that (12.22)
holds at ψ. Then ⟪Aψ, Bψ⟫ − ⟪Bψ, Aψ⟫ = i‖ψ‖².

Blueprint: lmm:hall-12.8-commutator
-/
theorem hall_12_8_commutator {A B : H →ₗ.[ℂ] H} (hA : IsSymmetric A) (hB : IsSelfAdjoint B)
    {ψ : H} (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain)
    (hcov : ∀ a : ℝ, ∃ h : expUnitary hB a ψ ∈ A.domain,
      A ⟨expUnitary hB a ψ, h⟩ = expUnitary hB a (A ⟨ψ, hψA⟩) - (a : ℂ) • expUnitary hB a ψ) :
    ⟪A ⟨ψ, hψA⟩, B ⟨ψ, hψB⟩⟫_ℂ - ⟪B ⟨ψ, hψB⟩, A ⟨ψ, hψA⟩⟫_ℂ =
      Complex.I * ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨hq, hq', hU⟩ := hall_12_8_limits hB ⟨ψ, hψB⟩
  have hL := (tendsto_const_nhds (x := A ⟨ψ, hψA⟩)).inner (𝕜 := ℂ) hq
  have hR := (hq'.inner (𝕜 := ℂ) (tendsto_const_nhds (x := A ⟨ψ, hψA⟩))).add
    (((tendsto_const_nhds (x := ψ)).inner (𝕜 := ℂ) hU).const_mul Complex.I)
  have heq : ⟪A ⟨ψ, hψA⟩, B ⟨ψ, hψB⟩⟫_ℂ =
      ⟪B ⟨ψ, hψB⟩, A ⟨ψ, hψA⟩⟫_ℂ + Complex.I * ⟪ψ, ψ⟫_ℂ :=
    tendsto_nhds_unique hL (hR.congr' (eventually_nhdsWithin_of_forall fun a ha =>
      (hall_12_8_quotient hA hB hψA hcov ha).symm))
  rw [heq, add_sub_cancel_left, inner_self_eq_norm_sq_to_K]
  norm_cast

/-! ### Bounded observables: Hilbert-space and state lemmas -/

/--
For a bounded self-adjoint A, λ ↦ λ² is ν^A_Φ-integrable and ∫ λ² dν^A_Φ = ∫ g² dν^A_Φ, where
g(λ) = λ·1_{[−‖A‖, ‖A‖]}(λ) is the truncated identity.

Blueprint: lmm:square-ae-truncation
-/
theorem integral_sq_eq_integral_truncation_sq (Φ : ExpectationFamily H) {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) :
    Integrable (fun x : ℝ => x ^ 2) (spectralStateMeasure Φ (isSelfAdjoint_toPMap hA)) ∧
      ∫ x, x ^ 2 ∂(spectralStateMeasure Φ (isSelfAdjoint_toPMap hA)) =
        ∫ x, ((Set.Icc (-‖A‖) ‖A‖).indicator id x) ^ 2
          ∂(spectralStateMeasure Φ (isSelfAdjoint_toPMap hA)) := by
  have := isProbabilityMeasure_spectralStateMeasure Φ (isSelfAdjoint_toPMap hA)
  have hae : (fun x : ℝ => x ^ 2) =ᵐ[spectralStateMeasure Φ (isSelfAdjoint_toPMap hA)]
      fun x => ((Set.Icc (-‖A‖) ‖A‖).indicator id x) ^ 2 :=
    (id_ae_eq_truncation_spectralStateMeasure Φ hA).mono fun x hx => congrArg (· ^ 2) hx
  refine ⟨(Integrable.of_bound
    ((measurable_id.indicator measurableSet_Icc).pow_const 2).aestronglyMeasurable
    (‖A‖ ^ 2) (Eventually.of_forall fun x => ?_)).congr hae.symm, integral_congr_ae hae⟩
  by_cases hx : x ∈ Set.Icc (-‖A‖) ‖A‖
  · rw [Set.indicator_of_mem hx, id, norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.2 hx) 2
  · rw [Set.indicator_of_notMem hx]
    simp

omit [TopologicalSpace.SeparableSpace H] in
/--
For a bounded self-adjoint A, the bounded integral of g², regarded as complex-valued, against
the spectral measure μ^A is A², where g(λ) = λ·1_{[−‖A‖, ‖A‖]}(λ) is the truncated identity.

Blueprint: lmm:bounded-truncated-integral-sq
-/
theorem integral_truncation_sq_spectralMeasure_toPMap {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    (spectralMeasure (isSelfAdjoint_toPMap hA)).integral
        (fun x : ℝ => ((((Set.Icc (-‖A‖) ‖A‖).indicator id x : ℝ) ^ 2 : ℝ) : ℂ)) = A ^ 2 := by
  have hg : (fun x : ℝ => (((Set.Icc (-‖A‖) ‖A‖).indicator id x : ℝ) : ℂ)) ∈
      Spectral.BddMeasurable ℝ := by
    refine ⟨(Complex.measurable_ofReal.comp (measurable_id.indicator measurableSet_Icc)),
      ‖A‖, fun x => ?_⟩
    dsimp only
    by_cases hx : x ∈ Set.Icc (-‖A‖) ‖A‖
    · rw [Set.indicator_of_mem hx, Complex.norm_real, id, Real.norm_eq_abs]
      exact abs_le.2 hx
    · rw [Set.indicator_of_notMem hx]
      simp
  have h := (spectralMeasure (isSelfAdjoint_toPMap hA)).integral_mul hg hg
  rw [integral_truncation_spectralMeasure_toPMap hA] at h
  rw [pow_two, ← h]
  congr 1
  ext x
  simp [pow_two]

namespace ExpectationFamily

/--
A state on a shifted square: if Φ(A) = m with m ∈ ℝ, then Φ((A − m1)²) = Φ(A²) − Φ(A)².

Blueprint: lmm:state-shifted-square
-/
theorem apply_sub_smul_one_sq (Φ : ExpectationFamily H) (A : H →L[ℂ] H) {m : ℝ}
    (hm : Φ A = m) : Φ ((A - (m : ℂ) • (1 : H →L[ℂ] H)) ^ 2) = Φ (A ^ 2) - Φ A ^ 2 := by
  have h1 : Φ 1 = 1 := Φ.map_one
  have e : (A - (m : ℂ) • (1 : H →L[ℂ] H)) ^ 2 =
      A ^ 2 - (2 * (m : ℂ)) • A + ((m : ℂ) ^ 2) • (1 : H →L[ℂ] H) := by
    rw [sq, sq, sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, smul_smul, sq, two_mul, add_smul]
    abel
  rw [e, map_add, map_sub, map_smul, map_smul, h1, hm]
  simp only [smul_eq_mul]
  ring

/--
A commutator bound for a state: for bounded self-adjoint a and b, Φ(a²) and Φ(b²) are real
and |Φ(ab − ba)|² ≤ 4 Re Φ(a²) Re Φ(b²).

Blueprint: lmm:state-commutator-bound
-/
theorem norm_apply_commutator_sq_le (Φ : ExpectationFamily H) {a b : H →L[ℂ] H}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    (Φ (a ^ 2)).im = 0 ∧ (Φ (b ^ 2)).im = 0 ∧
      ‖Φ (a * b - b * a)‖ ^ 2 ≤ 4 * (Φ (a ^ 2)).re * (Φ (b ^ 2)).re := by
  have hω : ∀ x : H →L[ℂ] H, 0 ≤ Φ.toLinearMap (star x * x) := fun x =>
    Φ.nonneg _ (star_mul_self_nonneg x)
  have hcs := Hilbert6.GNS.cauchy_schwarz_inequality Φ.toLinearMap hω a b
  have hsw := Hilbert6.GNS.omega_star_swap_conj Φ.toLinearMap hω a b
  simp only [coe_toLinearMap, ha.star_eq, hb.star_eq] at hcs hsw
  rw [← sq, ← sq] at hcs
  refine ⟨(Φ.apply_isSelfAdjoint (ha.pow 2)).1, (Φ.apply_isSelfAdjoint (hb.pow 2)).1, ?_⟩
  have hba : Φ (b * a) = conj (Φ (a * b)) := by rw [hsw, Complex.star_def, Complex.conj_conj]
  rw [map_sub, hba, Complex.sub_conj, Complex.sq_norm, Complex.normSq_mul, Complex.normSq_I,
    Complex.normSq_ofReal]
  rw [Complex.normSq_apply] at hcs
  nlinarith [mul_self_nonneg (Φ (a * b)).re]

end ExpectationFamily

omit [TopologicalSpace.SeparableSpace H] in
/--
Shifting bounded observables by real constants: for bounded self-adjoint A and B and
α, β ∈ ℝ, A − α1 and B − β1 are self-adjoint and
(A − α1)(B − β1) − (B − β1)(A − α1) = AB − BA.

Blueprint: lmm:bounded-shift-commutator
-/
theorem bounded_shift_commutator {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (α β : ℝ) :
    IsSelfAdjoint (A - (α : ℂ) • (1 : H →L[ℂ] H)) ∧
      IsSelfAdjoint (B - (β : ℂ) • (1 : H →L[ℂ] H)) ∧
      (A - (α : ℂ) • (1 : H →L[ℂ] H)) * (B - (β : ℂ) • (1 : H →L[ℂ] H)) -
          (B - (β : ℂ) • (1 : H →L[ℂ] H)) * (A - (α : ℂ) • (1 : H →L[ℂ] H)) =
        A * B - B * A := by
  have hs : ∀ r : ℝ, IsSelfAdjoint ((r : ℂ) • (1 : H →L[ℂ] H)) := fun r =>
    by rw [isSelfAdjoint_iff, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
  refine ⟨hA.sub (hs α), hB.sub (hs β), ?_⟩
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub]
  rw [smul_comm (β : ℂ) (α : ℂ)]
  abel

namespace HallDensityMatrix

/-! ### Variance and uncertainty -/

/--
The variance Var_Φ(A) of a self-adjoint operator A in the state Φ: the variance of the
identity λ ↦ λ under the distribution μ^A_Φ of Axiom 6, which is
∫ (λ − E_Φ(A))² dμ^A_Φ(λ) (`variance_eq_integral`).

Implementation note: the definition is total; when λ ↦ λ is not square-integrable for μ^A_Φ
the variance is 0 (`ProbabilityTheory.variance_of_not_memLp`, μ^A_Φ being a probability
measure by `isProbabilityMeasure_distribution`), and results about Var_Φ(A) carry a hypothesis
under which it is finite.

**Extension:** Hall's Definition 12.2 defines Δ_ψ A only for a unit vector ψ ∈ Dom(A); this
definition applies to every state, and for self-adjoint A it reduces to Definition 12.2 for the
vector state Φ_ψ (lemma lmm:hall-variance-vector-state).

Blueprint: def:hall-variance
-/
noncomputable def variance (S : HallDensityMatrix H) (Φ : ExpectationFamily H)
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) : ℝ :=
  ProbabilityTheory.variance (fun x : ℝ => x) (S.distribution Φ A hA)

/--
The uncertainty Δ_Φ(A) = √Var_Φ(A) of a self-adjoint operator A in the state Φ.

Blueprint: def:hall-variance
-/
noncomputable def uncertainty (S : HallDensityMatrix H) (Φ : ExpectationFamily H)
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) : ℝ :=
  √(S.variance Φ A hA)

/--
The variance as an integral: Var_Φ(A) = ∫ (λ − E_Φ(A))² dμ^A_Φ(λ), with no integrability
hypothesis, both sides being 0 when λ ↦ λ is not square-integrable.

Blueprint: lmm:hall-variance-eq-integral
-/
theorem variance_eq_integral (S : HallDensityMatrix H) (Φ : ExpectationFamily H)
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    S.variance Φ A hA = ∫ x, (x - S.expectation Φ A hA) ^ 2 ∂(S.distribution Φ A hA) := by
  exact ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable

/--
The variance is non-negative: Var_Φ(A) ≥ 0, Δ_Φ(A)² = Var_Φ(A), and Δ_Φ(A) = 0 if and only
if Var_Φ(A) = 0.

Blueprint: lmm:hall-variance-nonneg
-/
theorem variance_nonneg (S : HallDensityMatrix H) (Φ : ExpectationFamily H)
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    0 ≤ S.variance Φ A hA ∧ S.uncertainty Φ A hA ^ 2 = S.variance Φ A hA ∧
      (S.uncertainty Φ A hA = 0 ↔ S.variance Φ A hA = 0) := by
  have h0 : 0 ≤ S.variance Φ A hA := ProbabilityTheory.variance_nonneg _ _
  exact ⟨h0, Real.sq_sqrt h0, Real.sqrt_eq_zero h0⟩

/--
From variances to uncertainties: if c ≥ 0 and c² ≤ Var_Φ(A) Var_Φ(B), then
c ≤ Δ_Φ(A) Δ_Φ(B).

Blueprint: lmm:hall-uncertainty-product
-/
theorem le_uncertainty_mul_uncertainty (S : HallDensityMatrix H) (Φ : ExpectationFamily H)
    {A B : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {c : ℝ} (hc : 0 ≤ c)
    (h : c ^ 2 ≤ S.variance Φ A hA * S.variance Φ B hB) :
    c ≤ S.uncertainty Φ A hA * S.uncertainty Φ B hB := by
  rw [uncertainty, uncertainty, ← Real.sqrt_mul (S.variance_nonneg Φ A hA).1]
  exact (Real.le_sqrt hc
    (mul_nonneg (S.variance_nonneg Φ A hA).1 (S.variance_nonneg Φ B hB).1)).2 h

/-! ### Vector states -/

/--
The expectation value in a vector state: for self-adjoint A and a unit vector ψ ∈ Dom(A),
⟪ψ, Aψ⟫ is real, A has finite expectation in Φ_ψ, and E_{Φ_ψ}(A) = Re⟪ψ, Aψ⟫.

Blueprint: lmm:hall-expectation-vector-state
-/
theorem expectation_vectorState (S : HallDensityMatrix H) {ψ : H} (hψ1 : ‖ψ‖ = 1)
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hψ : ψ ∈ A.domain) :
    (⟪ψ, A ⟨ψ, hψ⟩⟫_ℂ).im = 0 ∧ S.HasFiniteExpectation (vectorState ψ hψ1) A hA ∧
      S.expectation (vectorState ψ hψ1) A hA = (⟪ψ, A ⟨ψ, hψ⟩⟫_ℂ).re := by
  obtain ⟨-, hx, -, -, him, hre, -⟩ := spectralMeasure_moments hA hψ
  rw [HasFiniteExpectation, expectation, distribution_vectorState]
  exact ⟨him, hx, hre⟩

/--
The variance in a vector state: for self-adjoint A, a unit vector ψ ∈ Dom(A) and
c = Re⟪ψ, Aψ⟫, λ ↦ (λ − c)² is μ^A_{Φ_ψ}-integrable and
Var_{Φ_ψ}(A) = ‖Aψ − cψ‖² = ‖Aψ‖² − c², Hall's Definition 12.2.

Blueprint: lmm:hall-variance-vector-state
-/
theorem variance_vectorState (S : HallDensityMatrix H) {ψ : H} (hψ1 : ‖ψ‖ = 1)
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hψ : ψ ∈ A.domain) :
    Integrable (fun x : ℝ => (x - (⟪ψ, A ⟨ψ, hψ⟩⟫_ℂ).re) ^ 2)
        (S.distribution (vectorState ψ hψ1) A hA) ∧
      S.variance (vectorState ψ hψ1) A hA =
        ‖A ⟨ψ, hψ⟩ - ((⟪ψ, A ⟨ψ, hψ⟩⟫_ℂ).re : ℂ) • ψ‖ ^ 2 ∧
      ‖A ⟨ψ, hψ⟩ - ((⟪ψ, A ⟨ψ, hψ⟩⟫_ℂ).re : ℂ) • ψ‖ ^ 2 =
        ‖A ⟨ψ, hψ⟩‖ ^ 2 - (⟪ψ, A ⟨ψ, hψ⟩⟫_ℂ).re ^ 2 := by
  obtain ⟨hi, heq⟩ := spectralMeasure_variance hA (⟪ψ, A ⟨ψ, hψ⟩⟫_ℂ).re hψ
  refine ⟨by rwa [distribution_vectorState], ?_, norm_sub_re_inner_smul_sq _ hψ1⟩
  rw [variance_eq_integral, (S.expectation_vectorState hψ1 hA hψ).2.2, distribution_vectorState,
    heq]

/--
Hall's Proposition 12.3 in state form: for self-adjoint A and a unit vector ψ ∈ Dom(A),
Δ_{Φ_ψ}(A) = 0 if and only if ψ is an eigenvector of A, that is, Aψ = λψ for some λ ∈ ℂ.

Blueprint: prpstn:hall-12.3
-/
theorem uncertainty_vectorState_eq_zero_iff (S : HallDensityMatrix H) {ψ : H} (hψ1 : ‖ψ‖ = 1)
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hψ : ψ ∈ A.domain) :
    S.uncertainty (vectorState ψ hψ1) A hA = 0 ↔ ∃ c : ℂ, A ⟨ψ, hψ⟩ = c • ψ := by
  rw [(S.variance_nonneg _ A hA).2.2, (S.variance_vectorState hψ1 hA hψ).2.1,
    pow_eq_zero_iff two_ne_zero]
  exact norm_sub_re_inner_smul_eq_zero_iff (isSymmetric_of_isSelfAdjoint hA) hψ1 hψ

/-! ### Bounded observables -/

/--
The second moment of a bounded observable: for bounded self-adjoint A, λ ↦ λ² is
μ^A_Φ-integrable and ∫ λ² dμ^A_Φ(λ) = Φ(A²), the real number on the left regarded as complex.

Blueprint: lmm:hall-second-moment-bounded
-/
theorem integral_sq_distribution_toPMap (S : HallDensityMatrix H) (Φ : ExpectationFamily H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    Integrable (fun x : ℝ => x ^ 2) (S.distribution Φ (A.toPMap ⊤) (isSelfAdjoint_toPMap hA)) ∧
      ((∫ x, x ^ 2 ∂(S.distribution Φ (A.toPMap ⊤) (isSelfAdjoint_toPMap hA)) : ℝ) : ℂ) =
        Φ (A ^ 2) := by
  obtain ⟨hi, he⟩ := integral_sq_eq_integral_truncation_sq Φ hA
  have hg : (fun x : ℝ => ((((Set.Icc (-‖A‖) ‖A‖).indicator id x : ℝ) ^ 2 : ℝ) : ℂ)) ∈
      Spectral.BddMeasurable ℝ := by
    refine ⟨Complex.measurable_ofReal.comp
      ((measurable_id.indicator measurableSet_Icc).pow_const 2), ‖A‖ ^ 2, fun x => ?_⟩
    dsimp only
    by_cases hx : x ∈ Set.Icc (-‖A‖) ‖A‖
    · rw [Set.indicator_of_mem hx, Complex.norm_real, id, norm_pow, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.2 hx) 2
    · rw [Set.indicator_of_notMem hx]
      simp
  rw [S.distribution_eq]
  refine ⟨hi, ?_⟩
  rw [he, ← integral_complex_ofReal, ← apply_integral_spectralMeasure Φ _ hg,
    integral_truncation_sq_spectralMeasure_toPMap hA]

/--
The variance of a bounded observable: for bounded self-adjoint A and m = E_Φ(A),
λ ↦ (λ − m)² is μ^A_Φ-integrable and, as complex numbers,
Var_Φ(A) = Φ(A²) − Φ(A)² = Φ((A − m1)²).

Blueprint: lmm:hall-variance-bounded
-/
theorem variance_toPMap (S : HallDensityMatrix H) (Φ : ExpectationFamily H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    Integrable (fun x : ℝ => (x - S.expectation Φ (A.toPMap ⊤) (isSelfAdjoint_toPMap hA)) ^ 2)
        (S.distribution Φ (A.toPMap ⊤) (isSelfAdjoint_toPMap hA)) ∧
      (S.variance Φ (A.toPMap ⊤) (isSelfAdjoint_toPMap hA) : ℂ) = Φ (A ^ 2) - Φ A ^ 2 ∧
      (S.variance Φ (A.toPMap ⊤) (isSelfAdjoint_toPMap hA) : ℂ) =
        Φ ((A - (S.expectation Φ (A.toPMap ⊤) (isSelfAdjoint_toPMap hA) : ℂ) •
          (1 : H →L[ℂ] H)) ^ 2) := by
  obtain ⟨hsq, hint⟩ := S.integral_sq_distribution_toPMap Φ hA
  obtain ⟨-, hE⟩ := S.expectation_toPMap Φ hA
  have hL : MemLp (fun x : ℝ => x) 2 (S.distribution Φ (A.toPMap ⊤) (isSelfAdjoint_toPMap hA)) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hsq
  have hV : (S.variance Φ (A.toPMap ⊤) (isSelfAdjoint_toPMap hA) : ℂ) = Φ (A ^ 2) - Φ A ^ 2 := by
    rw [variance, ProbabilityTheory.variance_eq_sub hL, ← hint, ← hE]
    push_cast
    rfl
  refine ⟨(memLp_two_iff_integrable_sq (by fun_prop)).1 (hL.sub (memLp_const _)), hV, ?_⟩
  rw [hV, ExpectationFamily.apply_sub_smul_one_sq Φ A hE.symm]

/--
The uncertainty principle for bounded observables: for bounded self-adjoint A and B and every
state Φ, Var_Φ(A) Var_Φ(B) ≥ ¼|Φ(AB − BA)|² and Δ_Φ(A) Δ_Φ(B) ≥ ½|Φ(AB − BA)|.

**Extension:** Hall's Theorem 12.4 is stated for vector states; for bounded A and B this form
holds in every state, mixed states included, and reduces to Theorem 12.4 for Φ = Φ_ψ (lemma
lmm:hall-variance-vector-state).

Blueprint: thrm:hall-uncertainty-bounded
-/
theorem uncertainty_bounded (S : HallDensityMatrix H) (Φ : ExpectationFamily H)
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    1 / 4 * ‖Φ (A * B - B * A)‖ ^ 2 ≤
        S.variance Φ (A.toPMap ⊤) (isSelfAdjoint_toPMap hA) *
          S.variance Φ (B.toPMap ⊤) (isSelfAdjoint_toPMap hB) ∧
      1 / 2 * ‖Φ (A * B - B * A)‖ ≤
        S.uncertainty Φ (A.toPMap ⊤) (isSelfAdjoint_toPMap hA) *
          S.uncertainty Φ (B.toPMap ⊤) (isSelfAdjoint_toPMap hB) := by
  obtain ⟨hA', hB', hcomm⟩ := bounded_shift_commutator hA hB
    (S.expectation Φ (A.toPMap ⊤) (isSelfAdjoint_toPMap hA))
    (S.expectation Φ (B.toPMap ⊤) (isSelfAdjoint_toPMap hB))
  obtain ⟨-, -, hle⟩ := Φ.norm_apply_commutator_sq_le hA' hB'
  rw [hcomm, ← (S.variance_toPMap Φ hA).2.2, ← (S.variance_toPMap Φ hB).2.2,
    Complex.ofReal_re, Complex.ofReal_re] at hle
  have h1 : 1 / 4 * ‖Φ (A * B - B * A)‖ ^ 2 ≤
      S.variance Φ (A.toPMap ⊤) (isSelfAdjoint_toPMap hA) *
        S.variance Φ (B.toPMap ⊤) (isSelfAdjoint_toPMap hB) := by linarith
  exact ⟨h1, S.le_uncertainty_mul_uncertainty Φ _ _ (by positivity) (by rw [mul_pow]; linarith)⟩

/-! ### Hall's Theorem 12.4, Corollary 12.5 and Theorem 12.8 in state form -/

/--
Hall's Theorem 12.4 in state form: for self-adjoint A and B and a unit vector
ψ ∈ Dom(AB) ∩ Dom(BA), Var_{Φ_ψ}(A) Var_{Φ_ψ}(B) ≥ ¼|⟪ψ, [A, B]ψ⟫|², with
[A, B]ψ = A(Bψ) − B(Aψ).

Blueprint: thrm:hall-12.4
-/
theorem variance_mul_variance_vectorState_ge (S : HallDensityMatrix H) {ψ : H}
    (hψ1 : ‖ψ‖ = 1) {A B : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (h : MemCommutatorDomain A B ψ) :
    1 / 4 * ‖⟪ψ, h.commutator⟫_ℂ‖ ^ 2 ≤
      S.variance (vectorState ψ hψ1) A hA * S.variance (vectorState ψ hψ1) B hB := by
  rw [(S.variance_vectorState hψ1 hA h.memA).2.1, (S.variance_vectorState hψ1 hB h.memB).2.1]
  exact hall_12_4_vector (isSymmetric_of_isSelfAdjoint hA) (isSymmetric_of_isSelfAdjoint hB) h _ _

/--
Hall's Corollary 12.5 in state form, with ℏ = 1: for self-adjoint A and B and a unit vector
ψ ∈ Dom(AB) ∩ Dom(BA) with [A, B]ψ = iψ, Δ_{Φ_ψ}(A) Δ_{Φ_ψ}(B) ≥ ½.

Blueprint: crllr:hall-12.5
-/
theorem uncertainty_mul_uncertainty_vectorState_ge_of_commutator (S : HallDensityMatrix H)
    {ψ : H} (hψ1 : ‖ψ‖ = 1) {A B : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (h : MemCommutatorDomain A B ψ) (hcomm : h.commutator = Complex.I • ψ) :
    1 / 2 ≤ S.uncertainty (vectorState ψ hψ1) A hA * S.uncertainty (vectorState ψ hψ1) B hB := by
  rw [uncertainty, uncertainty, (S.variance_vectorState hψ1 hA h.memA).2.1,
    (S.variance_vectorState hψ1 hB h.memB).2.1, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  exact hall_12_5_vector (isSymmetric_of_isSelfAdjoint hA) (isSymmetric_of_isSelfAdjoint hB)
    hψ1 h hcomm

/--
Hall's Theorem 12.8 in state form, with ℏ = 1: let A and B be self-adjoint, U(a) = e^{iaB},
and suppose that for all a ∈ ℝ and ψ ∈ Dom(A), U(a)ψ ∈ Dom(A) and
A U(a)ψ = U(a)Aψ − a U(a)ψ (Hall's (12.22)). Then Δ_{Φ_ψ}(A) Δ_{Φ_ψ}(B) ≥ ½ for every unit
vector ψ ∈ Dom(A) ∩ Dom(B).

Blueprint: thrm:hall-12.8
-/
theorem uncertainty_mul_uncertainty_ge_of_semiexponentiated (S : HallDensityMatrix H)
    {A B : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hcov : ∀ (a : ℝ) (φ : H) (hφ : φ ∈ A.domain), ∃ h : expUnitary hB a φ ∈ A.domain,
      A ⟨expUnitary hB a φ, h⟩ = expUnitary hB a (A ⟨φ, hφ⟩) - (a : ℂ) • expUnitary hB a φ)
    {ψ : H} (hψ1 : ‖ψ‖ = 1) (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) :
    1 / 2 ≤ S.uncertainty (vectorState ψ hψ1) A hA * S.uncertainty (vectorState ψ hψ1) B hB := by
  have hr := robertson_vector (isSymmetric_of_isSelfAdjoint hA) (isSymmetric_of_isSelfAdjoint hB)
    hψA hψB (⟪ψ, A ⟨ψ, hψA⟩⟫_ℂ).re (⟪ψ, B ⟨ψ, hψB⟩⟫_ℂ).re
  rw [hall_12_8_commutator (isSymmetric_of_isSelfAdjoint hA) hB hψA hψB (hcov · ψ hψA), hψ1,
    ← (S.variance_vectorState hψ1 hA hψA).2.1, ← (S.variance_vectorState hψ1 hB hψB).2.1] at hr
  refine S.le_uncertainty_mul_uncertainty _ hA hB (by norm_num) ?_
  norm_num at hr
  linarith

end HallDensityMatrix

end DensityMatrix
end Hall
end QM
end Hilbert6
