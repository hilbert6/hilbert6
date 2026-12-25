/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.Analysis.StripRealBoundary
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian smoothing on a strip

For `b > 0` this file uses the Gaussian kernel `k_b(s) = √(b/π) e^{-bs²}` and its Fourier
transform `γ_b(λ) = e^{-λ²/(4b)}`. Averaging a function `F` that is continuous and bounded on
the closed strip `Σ_β = {0 ≤ Im z ≤ β}` and holomorphic on `Σ°_β = {0 < Im z < β}` against
`k_b` along horizontal lines gives the mollifier `F_b(z) = ∫ F(z + s) k_b(s) ds`. When `F` is the
Fourier–Stieltjes transform `∫ e^{itλ} dμ(λ)` of a finite positive Borel measure `μ` on the real
axis, `F_b` agrees on `Σ_β` with the entire function `G^μ_b(z) = ∫ e^{izλ} γ_b(λ) dμ(λ)`, and
letting `b → ∞` gives `F(iβ) = ∫ e^{-βλ} dμ(λ)` (`fourierStieltjes_strip`).

## Main definitions

* `Hilbert6.gaussianKernel b`: the Gaussian kernel `k_b`.
* `Hilbert6.gaussianDamping b`: the Gaussian damping factor `γ_b`.
* `Hilbert6.stripMollifier F b`: the Gaussian mollifier `F_b`.

## Notation

`Σ[β]` and `Σ°[β]` are the strips `{0 ≤ Im z ≤ β}` and `{0 < Im z < β}`, written literally as
`AQFT.kmsStrip β` and `AQFT.kmsStripInterior β` are; `Φ[h]` is the Schwarz reflection of `h`
across the real axis, as in `Hilbert6.Analysis.StripRealBoundary`. The function `G^μ_b` is
written out as the integral `∫ x, cexp (I * z * x) * γ_b x ∂μ`.
-/

namespace Hilbert6

open MeasureTheory Filter Topology Complex

/-- The closed strip `{z | 0 ≤ Im z ≤ β}`. -/
local notation "Σ[" β "]" => Set.ofPred fun z : ℂ => 0 ≤ Complex.im z ∧ Complex.im z ≤ β

/-- The open strip `{z | 0 < Im z < β}`. -/
local notation "Σ°[" β "]" => Set.ofPred fun z : ℂ => 0 < Complex.im z ∧ Complex.im z < β

/-- The Schwarz reflection `Φ_h` of `h` across the real axis. -/
local notation "Φ[" f "]" =>
  fun z : ℂ => ite (Complex.im z < 0) (starRingEnd ℂ (f (starRingEnd ℂ z))) (f z)

/-- The Gaussian kernel `k_b(s) = √(b/π) e^{-bs²}`.

Blueprint: lmm:gaussian-kernel -/
noncomputable def gaussianKernel (b s : ℝ) : ℝ :=
  Real.sqrt (b / Real.pi) * Real.exp (-b * s ^ 2)

/-- The Gaussian damping factor `γ_b(λ) = e^{-λ²/(4b)}`, the Fourier transform of `k_b`.

Blueprint: lmm:gaussian-kernel-fourier -/
noncomputable def gaussianDamping (b x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (4 * b))

/-- The Gaussian mollifier `F_b(z) = ∫ F(z + s) k_b(s) ds` of `F : ℂ → ℂ`.

Blueprint: lmm:strip-mollifier-bounded -/
noncomputable def stripMollifier (F : ℂ → ℂ) (b : ℝ) (z : ℂ) : ℂ :=
  ∫ s : ℝ, F (z + s) * gaussianKernel b s

/-- For `b > 0`, the Gaussian kernel `k_b` is continuous, nonnegative and integrable, with
integral `1`.

Blueprint: lmm:gaussian-kernel -/
theorem gaussianKernel_properties {b : ℝ} (hb : 0 < b) :
    Continuous (gaussianKernel b) ∧ (∀ s, 0 ≤ gaussianKernel b s) ∧
      Integrable (gaussianKernel b) ∧ ∫ s, gaussianKernel b s = 1 := by
  sorry

/-- For `b > 0`, the Fourier transform of `k_b` is `γ_b`: `∫ e^{iλs} k_b(s) ds = γ_b(λ)`.

Blueprint: lmm:gaussian-kernel-fourier -/
theorem integral_cexp_mul_gaussianKernel {b : ℝ} (hb : 0 < b) (x : ℝ) :
    ∫ s : ℝ, cexp (I * x * s) * gaussianKernel b s = gaussianDamping b x := by
  sorry

/-- For `b > 0`, `0 < γ_b(λ) ≤ 1`, and `γ_n(λ) → 1` as `n → ∞`.

Blueprint: lmm:gaussian-damping-factor -/
theorem gaussianDamping_bounds_tendsto {b : ℝ} (hb : 0 < b) (x : ℝ) :
    (0 < gaussianDamping b x ∧ gaussianDamping b x ≤ 1) ∧
      Tendsto (fun n : ℕ => gaussianDamping n x) atTop (𝓝 1) := by
  sorry

/-- For `b > 0` and `c ≥ 0`, the Gaussian `γ_b` damps the weight `(1 + |λ|) e^{c|λ|}`:
`(1 + |λ|) e^{c|λ|} γ_b(λ) ≤ e^{b(c+1)²}`.

Blueprint: lmm:gaussian-weight-bound -/
theorem one_add_abs_mul_exp_mul_gaussianDamping_le {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (x : ℝ) :
    (1 + |x|) * Real.exp (c * |x|) * gaussianDamping b x ≤ Real.exp (b * (c + 1) ^ 2) := by
  sorry

/-- For a finite measure `μ`, `b > 0` and real `t`, `(s, λ) ↦ k_b(s) e^{i(t+s)λ}` is integrable
for the product of Lebesgue measure and `μ`.

Blueprint: lmm:gaussian-fubini-integrable -/
theorem integrable_gaussianKernel_mul_cexp_prod (μ : Measure ℝ) [IsFiniteMeasure μ]
    {b : ℝ} (hb : 0 < b) (t : ℝ) :
    Integrable (fun p : ℝ × ℝ => (gaussianKernel b p.1 : ℂ) * cexp (I * ↑(t + p.1) * p.2))
      (volume.prod μ) := by
  sorry

/-- For a finite measure `μ`, `b > 0` and real `t`, the `k_b`-average of the Fourier–Stieltjes
transform of `μ` is the `γ_b`-damped transform:
`∫ k_b(s) (∫ e^{i(t+s)λ} dμ(λ)) ds = ∫ e^{itλ} γ_b(λ) dμ(λ)`.

Blueprint: lmm:gaussian-fubini -/
theorem integral_gaussianKernel_mul_integral_cexp (μ : Measure ℝ) [IsFiniteMeasure μ]
    {b : ℝ} (hb : 0 < b) (t : ℝ) :
    ∫ s : ℝ, (gaussianKernel b s : ℂ) * ∫ x, cexp (I * ↑(t + s) * x) ∂μ =
      ∫ x, cexp (I * t * x) * gaussianDamping b x ∂μ := by
  sorry

/-- For `b > 0`, `z₀ ∈ ℂ` and `c = |Im z₀| + 1`, if `|z - z₀| < 1` then
`|e^{izλ} γ_b(λ)|` and `|λ e^{izλ} γ_b(λ)|` are at most `e^{b(c+1)²}`.

Blueprint: lmm:gaussian-laplace-local-bound -/
theorem norm_cexp_mul_gaussianDamping_le {b : ℝ} (hb : 0 < b) (z₀ : ℂ) {z : ℂ}
    (hz : ‖z - z₀‖ < 1) (x : ℝ) :
    ‖cexp (I * z * x) * gaussianDamping b x‖ ≤ Real.exp (b * (|z₀.im| + 1 + 1) ^ 2) ∧
      ‖(x : ℂ) * cexp (I * z * x) * gaussianDamping b x‖ ≤
        Real.exp (b * (|z₀.im| + 1 + 1) ^ 2) := by
  sorry

/-- For a finite measure `μ` and `b > 0`, `λ ↦ e^{izλ} γ_b(λ)` is `μ`-integrable for every
`z ∈ ℂ`, and `G^μ_b(z) = ∫ e^{izλ} γ_b(λ) dμ(λ)` is entire, hence continuous.

Blueprint: lmm:gaussian-laplace-entire -/
theorem differentiable_integral_cexp_mul_gaussianDamping (μ : Measure ℝ) [IsFiniteMeasure μ]
    {b : ℝ} (hb : 0 < b) :
    (∀ z : ℂ, Integrable (fun x : ℝ => cexp (I * z * x) * gaussianDamping b x) μ) ∧
      Differentiable ℂ (fun z : ℂ => ∫ x, cexp (I * z * x) * gaussianDamping b x ∂μ) ∧
      Continuous (fun z : ℂ => ∫ x, cexp (I * z * x) * gaussianDamping b x ∂μ) := by
  sorry

/-- If `β > 0` and `h` is continuous on `Σ_β`, holomorphic on `Σ°_β` and zero on the real axis,
its Schwarz reflection `Φ_h` vanishes on `{-β < Im z < β}`.

Blueprint: lmm:strip-reflection-vanishes -/
theorem stripReflection_eqOn_zero {β : ℝ} (hβ : 0 < β) {h : ℂ → ℂ}
    (hc : ContinuousOn h (Σ[β])) (hd : DifferentiableOn ℂ h (Σ°[β]))
    (h0 : ∀ t : ℝ, h t = 0) :
    Set.EqOn Φ[h] 0 {z : ℂ | -β < z.im ∧ z.im < β} := by
  sorry

/-- If `β > 0` and `h` is continuous on `Σ_β`, holomorphic on `Σ°_β` and zero on the real axis,
then `h` vanishes on `Σ_β`.

Blueprint: lmm:strip-edge-vanishing -/
theorem eqOn_zero_strip_of_eq_zero_real {β : ℝ} (hβ : 0 < β) {h : ℂ → ℂ}
    (hc : ContinuousOn h (Σ[β])) (hd : DifferentiableOn ℂ h (Σ°[β]))
    (h0 : ∀ t : ℝ, h t = 0) :
    Set.EqOn h 0 (Σ[β]) := by
  sorry

/-- Cauchy estimate on a strip: if `F` is continuous on `Σ_β`, holomorphic on `Σ°_β` and bounded
by `M` on `Σ_β`, then `|F'(w)| ≤ M/r` whenever `r > 0` and `r ≤ Im w ≤ β - r`.

Blueprint: lmm:strip-cauchy-derivative-bound -/
theorem norm_deriv_le_of_strip {β M : ℝ} (hβ : 0 < β) (hM : 0 ≤ M) {F : ℂ → ℂ}
    (hFc : ContinuousOn F (Σ[β])) (hFd : DifferentiableOn ℂ F (Σ°[β]))
    (hFM : ∀ z ∈ Σ[β], ‖F z‖ ≤ M) {r : ℝ} (hr : 0 < r) {w : ℂ} (hw₁ : r ≤ w.im)
    (hw₂ : w.im ≤ β - r) :
    ‖deriv F w‖ ≤ M / r := by
  sorry

/-- If `F` is continuous on `Σ_β` and bounded by `M` there and `b > 0`, then for `z ∈ Σ_β` the
integrand `s ↦ F(z + s) k_b(s)` is integrable and `|F_b(z)| ≤ M`.

Blueprint: lmm:strip-mollifier-bounded -/
theorem stripMollifier_integrable_norm_le {β M b : ℝ} (hβ : 0 ≤ β) (hM : 0 ≤ M) (hb : 0 < b)
    {F : ℂ → ℂ} (hFc : ContinuousOn F (Σ[β])) (hFM : ∀ z ∈ Σ[β], ‖F z‖ ≤ M)
    {z : ℂ} (hz : z ∈ Σ[β]) :
    Integrable (fun s : ℝ => F (z + s) * gaussianKernel b s) ∧
      ‖stripMollifier F b z‖ ≤ M := by
  sorry

/-- If `F` is continuous on `Σ_β` and bounded by `M` there and `b > 0`, then `F_b` is continuous
on `Σ_β`.

Blueprint: lmm:strip-mollifier-continuous -/
theorem continuousOn_stripMollifier {β M b : ℝ} (hβ : 0 ≤ β) (hM : 0 ≤ M) (hb : 0 < b)
    {F : ℂ → ℂ} (hFc : ContinuousOn F (Σ[β])) (hFM : ∀ z ∈ Σ[β], ‖F z‖ ≤ M) :
    ContinuousOn (stripMollifier F b) (Σ[β]) := by
  sorry

/-- Let `F` be continuous on `Σ_β`, holomorphic on `Σ°_β` and bounded by `M` on `Σ_β`, let
`z₀ ∈ Σ°_β` and `r = min(Im z₀, β - Im z₀)/2`. For `z` in the ball of radius `r` about `z₀` and
real `s`, `z ↦ F(z + s) k_b(s)` has derivative `F'(z + s) k_b(s)` at `z`, and
`|F'(z + s) k_b(s)| ≤ (M/r) k_b(s)`.

Blueprint: lmm:strip-mollifier-integrand-derivative -/
theorem hasDerivAt_stripMollifier_integrand {β M b : ℝ} (hβ : 0 < β) (hM : 0 ≤ M)
    (hb : 0 < b) {F : ℂ → ℂ} (hFc : ContinuousOn F (Σ[β]))
    (hFd : DifferentiableOn ℂ F (Σ°[β])) (hFM : ∀ z ∈ Σ[β], ‖F z‖ ≤ M)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Σ°[β]) {r : ℝ} (hr : r = min z₀.im (β - z₀.im) / 2)
    {z : ℂ} (hz : z ∈ Metric.ball z₀ r) (s : ℝ) :
    HasDerivAt (fun w : ℂ => F (w + s) * gaussianKernel b s)
        (deriv F (z + s) * gaussianKernel b s) z ∧
      ‖deriv F (z + s) * gaussianKernel b s‖ ≤ M / r * gaussianKernel b s := by
  sorry

/-- If `F` is continuous on `Σ_β`, holomorphic on `Σ°_β` and bounded by `M` on `Σ_β`, and
`z₀ ∈ Σ°_β`, then `F_b` is complex differentiable at `z₀`; hence `F_b` is holomorphic on
`Σ°_β`.

Blueprint: lmm:strip-mollifier-holomorphic -/
theorem differentiableOn_stripMollifier {β M b : ℝ} (hβ : 0 < β) (hM : 0 ≤ M) (hb : 0 < b)
    {F : ℂ → ℂ} (hFc : ContinuousOn F (Σ[β])) (hFd : DifferentiableOn ℂ F (Σ°[β]))
    (hFM : ∀ z ∈ Σ[β], ‖F z‖ ≤ M) {z₀ : ℂ} (hz₀ : z₀ ∈ Σ°[β]) :
    DifferentiableAt ℂ (stripMollifier F b) z₀ ∧
      DifferentiableOn ℂ (stripMollifier F b) (Σ°[β]) := by
  sorry

/-- For `φ : ℝ → ℂ` and `n ≥ 1`, `∫ φ(s) k_n(s) ds = ∫ φ(u/√n) k_1(u) du`.

Blueprint: lmm:gaussian-kernel-rescaling -/
theorem integral_mul_gaussianKernel_natCast (φ : ℝ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ s, φ s * gaussianKernel n s = ∫ u, φ (u / Real.sqrt n) * gaussianKernel 1 u := by
  sorry

/-- The kernels `k_n` form an approximate identity: if `φ : ℝ → ℂ` is measurable, bounded by
`M` and continuous at `0`, then `∫ φ(s) k_n(s) ds → φ(0)`.

Blueprint: lmm:gaussian-approximate-identity -/
theorem tendsto_integral_mul_gaussianKernel {φ : ℝ → ℂ} {M : ℝ} (hφm : Measurable φ)
    (hφM : ∀ s, ‖φ s‖ ≤ M) (hφ0 : ContinuousAt φ 0) :
    Tendsto (fun n : ℕ => ∫ s, φ s * gaussianKernel n s) atTop (𝓝 (φ 0)) := by
  sorry

/-- Let `μ` be a finite measure and `F` continuous on `Σ_β`, holomorphic on `Σ°_β`, bounded by
`M` on `Σ_β`, with `F(t) = ∫ e^{itλ} dμ(λ)` for real `t`. For `b > 0`, `F_b = G^μ_b` on `Σ_β`.

Blueprint: lmm:strip-mollified-agrees -/
theorem stripMollifier_eqOn_integral (μ : Measure ℝ) [IsFiniteMeasure μ] {β M : ℝ}
    (hβ : 0 < β) (hM : 0 ≤ M) {F : ℂ → ℂ} (hFc : ContinuousOn F (Σ[β]))
    (hFd : DifferentiableOn ℂ F (Σ°[β])) (hFM : ∀ z ∈ Σ[β], ‖F z‖ ≤ M)
    (hF : ∀ t : ℝ, F t = ∫ x, cexp (I * t * x) ∂μ) {b : ℝ} (hb : 0 < b) :
    Set.EqOn (stripMollifier F b)
      (fun z : ℂ => ∫ x, cexp (I * z * x) * gaussianDamping b x ∂μ) (Σ[β]) := by
  sorry

/-- Under the hypotheses of `stripMollifier_eqOn_integral`, for `b > 0` the function
`λ ↦ e^{-βλ} γ_b(λ)` is `μ`-integrable, its integral is `F_b(iβ)`, and that integral is at
most `M`.

Blueprint: lmm:strip-mollified-transform-identity -/
theorem integral_exp_mul_gaussianDamping_eq_stripMollifier (μ : Measure ℝ) [IsFiniteMeasure μ]
    {β M : ℝ} (hβ : 0 < β) (hM : 0 ≤ M) {F : ℂ → ℂ} (hFc : ContinuousOn F (Σ[β]))
    (hFd : DifferentiableOn ℂ F (Σ°[β])) (hFM : ∀ z ∈ Σ[β], ‖F z‖ ≤ M)
    (hF : ∀ t : ℝ, F t = ∫ x, cexp (I * t * x) ∂μ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => Real.exp (-β * x) * gaussianDamping b x) μ ∧
      ((∫ x, Real.exp (-β * x) * gaussianDamping b x ∂μ : ℝ) : ℂ) =
        stripMollifier F b (β * I) ∧
      ∫ x, Real.exp (-β * x) * gaussianDamping b x ∂μ ≤ M := by
  sorry

/-- Under the hypotheses of `stripMollifier_eqOn_integral`, for every `n ≥ 1` the Lebesgue
integral of `λ ↦ e^{-βλ} γ_n(λ)` against `μ` is at most `M`.

Blueprint: lmm:gaussian-damped-lintegral-bound -/
theorem lintegral_exp_mul_gaussianDamping_le (μ : Measure ℝ) [IsFiniteMeasure μ]
    {β M : ℝ} (hβ : 0 < β) (hM : 0 ≤ M) {F : ℂ → ℂ} (hFc : ContinuousOn F (Σ[β]))
    (hFd : DifferentiableOn ℂ F (Σ°[β])) (hFM : ∀ z ∈ Σ[β], ‖F z‖ ≤ M)
    (hF : ∀ t : ℝ, F t = ∫ x, cexp (I * t * x) ∂μ) {n : ℕ} (hn : 1 ≤ n) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-β * x) * gaussianDamping n x) ∂μ ≤
      ENNReal.ofReal M := by
  sorry

/-- Under the hypotheses of `stripMollifier_eqOn_integral`, `λ ↦ e^{-βλ}` is `μ`-integrable
with `∫ e^{-βλ} dμ(λ) ≤ M`.

Blueprint: lmm:fourier-stieltjes-strip-integrable -/
theorem integrable_exp_neg_mul_of_strip (μ : Measure ℝ) [IsFiniteMeasure μ]
    {β M : ℝ} (hβ : 0 < β) (hM : 0 ≤ M) {F : ℂ → ℂ} (hFc : ContinuousOn F (Σ[β]))
    (hFd : DifferentiableOn ℂ F (Σ°[β])) (hFM : ∀ z ∈ Σ[β], ‖F z‖ ≤ M)
    (hF : ∀ t : ℝ, F t = ∫ x, cexp (I * t * x) ∂μ) :
    Integrable (fun x : ℝ => Real.exp (-β * x)) μ ∧ ∫ x, Real.exp (-β * x) ∂μ ≤ M := by
  sorry

/-- Under the hypotheses of `stripMollifier_eqOn_integral`,
`∫ e^{-βλ} γ_n(λ) dμ(λ) → ∫ e^{-βλ} dμ(λ)` as `n → ∞`.

Blueprint: lmm:gaussian-damped-exponential-limit -/
theorem tendsto_integral_exp_mul_gaussianDamping (μ : Measure ℝ) [IsFiniteMeasure μ]
    {β M : ℝ} (hβ : 0 < β) (hM : 0 ≤ M) {F : ℂ → ℂ} (hFc : ContinuousOn F (Σ[β]))
    (hFd : DifferentiableOn ℂ F (Σ°[β])) (hFM : ∀ z ∈ Σ[β], ‖F z‖ ≤ M)
    (hF : ∀ t : ℝ, F t = ∫ x, cexp (I * t * x) ∂μ) :
    Tendsto (fun n : ℕ => ∫ x, Real.exp (-β * x) * gaussianDamping n x ∂μ) atTop
      (𝓝 (∫ x, Real.exp (-β * x) ∂μ)) := by
  sorry

/-- Analytic continuation of a Fourier–Stieltjes transform to a strip: if `μ` is a finite
measure and `F` is continuous on `Σ_β`, holomorphic on `Σ°_β`, bounded by `M` on `Σ_β`, with
`F(t) = ∫ e^{itλ} dμ(λ)` for real `t`, then `λ ↦ e^{-βλ}` is `μ`-integrable and
`F(iβ) = ∫ e^{-βλ} dμ(λ)`.

Blueprint: lmm:fourier-stieltjes-strip -/
theorem fourierStieltjes_strip (μ : Measure ℝ) [IsFiniteMeasure μ]
    {β M : ℝ} (hβ : 0 < β) (hM : 0 ≤ M) {F : ℂ → ℂ} (hFc : ContinuousOn F (Σ[β]))
    (hFd : DifferentiableOn ℂ F (Σ°[β])) (hFM : ∀ z ∈ Σ[β], ‖F z‖ ≤ M)
    (hF : ∀ t : ℝ, F t = ∫ x, cexp (I * t * x) ∂μ) :
    Integrable (fun x : ℝ => Real.exp (-β * x)) μ ∧
      F (β * I) = ((∫ x, Real.exp (-β * x) ∂μ : ℝ) : ℂ) := by
  sorry

/-- In a real Banach space `E`, if `C` is closed and convex, `b > 0`, and `g : ℝ → E` is
continuous and bounded with values in `C`, then the Gaussian average `∫ k_b(t) g(t) dt` lies
in `C`.

Blueprint: lmm:gaussian-average-closed-convex -/
theorem integral_gaussianKernel_smul_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {C : Set E} (hCc : IsClosed C) (hCv : Convex ℝ C) {b : ℝ} (hb : 0 < b)
    {g : ℝ → E} (hg : Continuous g) (hgb : ∃ K : ℝ, ∀ t, ‖g t‖ ≤ K) (hgC : ∀ t, g t ∈ C) :
    ∫ t, gaussianKernel b t • g t ∈ C := by
  sorry

end Hilbert6
