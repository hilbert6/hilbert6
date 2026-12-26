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
  have hint : Integrable (fun s : ℝ => Real.exp (-b * s ^ 2)) := integrable_exp_neg_mul_sq hb
  refine ⟨by unfold gaussianKernel; fun_prop,
    fun s => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le, hint.const_mul _, ?_⟩
  have h : b / Real.pi * (Real.pi / b) = 1 := by field_simp
  simp only [gaussianKernel]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_mul (div_pos hb Real.pi_pos).le, h,
    Real.sqrt_one]

/-- For `b > 0`, the Fourier transform of `k_b` is `γ_b`: `∫ e^{iλs} k_b(s) ds = γ_b(λ)`.

Blueprint: lmm:gaussian-kernel-fourier -/
theorem integral_cexp_mul_gaussianKernel {b : ℝ} (hb : 0 < b) (x : ℝ) :
    ∫ s : ℝ, cexp (I * x * s) * gaussianKernel b s = gaussianDamping b x := by
  have h := fourierIntegral_gaussian (b := (b : ℂ)) (by simpa using hb) (x : ℂ)
  have hs : ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / b) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (div_pos Real.pi_pos hb).le]; push_cast; rfl
  have h1 : (Real.sqrt (b / Real.pi) : ℂ) * Real.sqrt (Real.pi / b) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (div_pos hb Real.pi_pos).le]
    field_simp; simp
  simp only [gaussianKernel, gaussianDamping]
  push_cast
  calc ∫ s : ℝ, cexp (I * x * s) * (↑(Real.sqrt (b / Real.pi)) * cexp (-b * s ^ 2))
      = ↑(Real.sqrt (b / Real.pi)) * ∫ s : ℝ, cexp (I * x * s) * cexp (-b * s ^ 2) := by
        rw [← integral_const_mul]; congr 1; ext; ring
    _ = _ := by rw [h, hs, ← mul_assoc, h1, one_mul]

/-- For `b > 0`, `0 < γ_b(λ) ≤ 1`, and `γ_n(λ) → 1` as `n → ∞`.

Blueprint: lmm:gaussian-damping-factor -/
theorem gaussianDamping_bounds_tendsto {b : ℝ} (hb : 0 < b) (x : ℝ) :
    (0 < gaussianDamping b x ∧ gaussianDamping b x ≤ 1) ∧
      Tendsto (fun n : ℕ => gaussianDamping n x) atTop (𝓝 1) := by
  refine ⟨⟨Real.exp_pos _, Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg x)) (by positivity))⟩, ?_⟩
  have : Tendsto (fun n : ℕ => -x ^ 2 / (4 * (n : ℝ))) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (-x ^ 2 / 4)).congr fun n => by ring
  rw [← Real.exp_zero]
  exact (Real.continuous_exp.tendsto 0).comp this

/-- For `b > 0` and `c ≥ 0`, the Gaussian `γ_b` damps the weight `(1 + |λ|) e^{c|λ|}`:
`(1 + |λ|) e^{c|λ|} γ_b(λ) ≤ e^{b(c+1)²}`.

The hypothesis `0 ≤ c` is the blueprint's; the proof does not need it.

Blueprint: lmm:gaussian-weight-bound -/
@[nolint unusedArguments]
theorem one_add_abs_mul_exp_mul_gaussianDamping_le {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (x : ℝ) :
    (1 + |x|) * Real.exp (c * |x|) * gaussianDamping b x ≤ Real.exp (b * (c + 1) ^ 2) := by
  unfold gaussianDamping
  have h1 : 1 + |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
  calc _ ≤ Real.exp |x| * Real.exp (c * |x|) * Real.exp (-x ^ 2 / (4 * b)) := by gcongr
    _ = Real.exp (|x| + c * |x| + -x ^ 2 / (4 * b)) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 ?_
  have h2 : 0 ≤ (|x| - 2 * b * (c + 1)) ^ 2 / (4 * b) := by positivity
  have e : b * (c + 1) ^ 2 - (|x| + c * |x| + -x ^ 2 / (4 * b)) =
      (|x| - 2 * b * (c + 1)) ^ 2 / (4 * b) := by
    rw [← sq_abs x]; field_simp; ring
  linarith

/-- For a finite measure `μ`, `b > 0` and real `t`, `(s, λ) ↦ k_b(s) e^{i(t+s)λ}` is integrable
for the product of Lebesgue measure and `μ`.

Blueprint: lmm:gaussian-fubini-integrable -/
theorem integrable_gaussianKernel_mul_cexp_prod (μ : Measure ℝ) [IsFiniteMeasure μ]
    {b : ℝ} (hb : 0 < b) (t : ℝ) :
    Integrable (fun p : ℝ × ℝ => (gaussianKernel b p.1 : ℂ) * cexp (I * ↑(t + p.1) * p.2))
      (volume.prod μ) := by
  obtain ⟨hc, hk, hi, -⟩ := gaussianKernel_properties hb
  refine (hi.mul_prod (integrable_const (1 : ℝ) (μ := μ))).mono' (by fun_prop)
    (.of_forall fun p => ?_)
  have e : I * ↑(t + p.1) * (p.2 : ℂ) = ↑((t + p.1) * p.2) * I := by push_cast; ring
  rw [norm_mul, e, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg (hk _)]

/-- For a finite measure `μ`, `b > 0` and real `t`, the `k_b`-average of the Fourier–Stieltjes
transform of `μ` is the `γ_b`-damped transform:
`∫ k_b(s) (∫ e^{i(t+s)λ} dμ(λ)) ds = ∫ e^{itλ} γ_b(λ) dμ(λ)`.

Blueprint: lmm:gaussian-fubini -/
theorem integral_gaussianKernel_mul_integral_cexp (μ : Measure ℝ) [IsFiniteMeasure μ]
    {b : ℝ} (hb : 0 < b) (t : ℝ) :
    ∫ s : ℝ, (gaussianKernel b s : ℂ) * ∫ x, cexp (I * ↑(t + s) * x) ∂μ =
      ∫ x, cexp (I * t * x) * gaussianDamping b x ∂μ := by
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap
    (f := fun s x : ℝ => (gaussianKernel b s : ℂ) * cexp (I * ↑(t + s) * (x : ℂ)))
    (integrable_gaussianKernel_mul_cexp_prod μ hb t)]
  congr 1; ext x
  rw [← integral_cexp_mul_gaussianKernel hb x, ← integral_const_mul]
  congr 1; ext s
  rw [show I * ↑(t + s) * (x : ℂ) = I * t * x + I * x * s by push_cast; ring, Complex.exp_add]
  ring

/-- For `b > 0`, `z₀ ∈ ℂ` and `c = |Im z₀| + 1`, if `|z - z₀| < 1` then
`|e^{izλ} γ_b(λ)|` and `|λ e^{izλ} γ_b(λ)|` are at most `e^{b(c+1)²}`.

Blueprint: lmm:gaussian-laplace-local-bound -/
theorem norm_cexp_mul_gaussianDamping_le {b : ℝ} (hb : 0 < b) (z₀ : ℂ) {z : ℂ}
    (hz : ‖z - z₀‖ < 1) (x : ℝ) :
    ‖cexp (I * z * x) * gaussianDamping b x‖ ≤ Real.exp (b * (|z₀.im| + 1 + 1) ^ 2) ∧
      ‖(x : ℂ) * cexp (I * z * x) * gaussianDamping b x‖ ≤
        Real.exp (b * (|z₀.im| + 1 + 1) ^ 2) := by
  have hγ := (gaussianDamping_bounds_tendsto hb x).1.1.le
  have hW := one_add_abs_mul_exp_mul_gaussianDamping_le hb (c := |z₀.im| + 1) (by positivity) x
  have hE : ‖cexp (I * z * x)‖ ≤ Real.exp ((|z₀.im| + 1) * |x|) := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    have h1 : |z.im - z₀.im| ≤ 1 := by
      simpa using (abs_im_le_norm (z - z₀)).trans hz.le
    have h2 := abs_sub_abs_le_abs_sub z.im z₀.im
    have h3 : (I * z * x).re = -(z.im * x) := by simp
    rw [h3]
    calc -(z.im * x) ≤ |z.im| * |x| := (neg_le_abs _).trans (abs_mul _ _).le
      _ ≤ _ := by gcongr; linarith
  have hP : 0 ≤ Real.exp ((|z₀.im| + 1) * |x|) * gaussianDamping b x := by positivity
  have hn : ‖((gaussianDamping b x : ℝ) : ℂ)‖ = gaussianDamping b x := by
    rw [Complex.norm_real, Real.norm_of_nonneg hγ]
  constructor
  · rw [norm_mul, hn]
    calc _ ≤ Real.exp ((|z₀.im| + 1) * |x|) * gaussianDamping b x := by gcongr
      _ ≤ _ := by nlinarith [abs_nonneg x]
  · rw [norm_mul, norm_mul, hn, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ |x| * Real.exp ((|z₀.im| + 1) * |x|) * gaussianDamping b x := by gcongr
      _ ≤ _ := by nlinarith [abs_nonneg x]

/-- For a finite measure `μ` and `b > 0`, `λ ↦ e^{izλ} γ_b(λ)` is `μ`-integrable for every
`z ∈ ℂ`, and `G^μ_b(z) = ∫ e^{izλ} γ_b(λ) dμ(λ)` is entire, hence continuous.

Blueprint: lmm:gaussian-laplace-entire -/
theorem differentiable_integral_cexp_mul_gaussianDamping (μ : Measure ℝ) [IsFiniteMeasure μ]
    {b : ℝ} (hb : 0 < b) :
    (∀ z : ℂ, Integrable (fun x : ℝ => cexp (I * z * x) * gaussianDamping b x) μ) ∧
      Differentiable ℂ (fun z : ℂ => ∫ x, cexp (I * z * x) * gaussianDamping b x ∂μ) ∧
      Continuous (fun z : ℂ => ∫ x, cexp (I * z * x) * gaussianDamping b x ∂μ) := by
  have hc : ∀ z : ℂ, Continuous (fun x : ℝ => cexp (I * z * x) * gaussianDamping b x) :=
    fun z => by unfold gaussianDamping; fun_prop
  have hint : ∀ z : ℂ, Integrable (fun x : ℝ => cexp (I * z * x) * gaussianDamping b x) μ :=
    fun z => (integrable_const (Real.exp (b * (|z.im| + 1 + 1) ^ 2))).mono'
      (hc z).aestronglyMeasurable
      (.of_forall fun x => (norm_cexp_mul_gaussianDamping_le hb z (by simp) x).1)
  have hderiv : ∀ (x : ℝ) (z : ℂ),
      HasDerivAt (fun z : ℂ => cexp (I * z * x) * gaussianDamping b x)
        (I * (x * cexp (I * z * x) * gaussianDamping b x)) z := fun x z => by
    convert (((hasDerivAt_id' z).const_mul I).mul_const (x : ℂ)).cexp.mul_const
      (gaussianDamping b x : ℂ) using 1
    ring
  have hd : Differentiable ℂ (fun z : ℂ => ∫ x, cexp (I * z * x) * gaussianDamping b x ∂μ) := by
    intro z₀
    have hm : Continuous (fun x : ℝ => I * (x * cexp (I * z₀ * x) * gaussianDamping b x)) := by
      unfold gaussianDamping; fun_prop
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ one_pos)
      (.of_forall fun z => (hint z).aestronglyMeasurable) (hint z₀) hm.aestronglyMeasurable
      (ae_of_all _ fun x z hz => by
        rw [norm_mul, Complex.norm_I, one_mul]
        exact (norm_cexp_mul_gaussianDamping_le hb z₀ (by simpa [dist_eq_norm] using hz) x).2)
      (integrable_const (Real.exp (b * (|z₀.im| + 1 + 1) ^ 2)))
      (ae_of_all _ fun x z _ => hderiv x z)).2.differentiableAt
  exact ⟨hint, hd, hd.continuous⟩

/-- If `β > 0` and `h` is continuous on `Σ_β`, holomorphic on `Σ°_β` and zero on the real axis,
its Schwarz reflection `Φ_h` vanishes on `{-β < Im z < β}`.

Blueprint: lmm:strip-reflection-vanishes -/
theorem stripReflection_eqOn_zero {β : ℝ} (hβ : 0 < β) {h : ℂ → ℂ}
    (hc : ContinuousOn h (Σ[β])) (hd : DifferentiableOn ℂ h (Σ°[β]))
    (h0 : ∀ t : ℝ, h t = 0) :
    Set.EqOn Φ[h] 0 {z : ℂ | -β < z.im ∧ z.im < β} := by
  have hU : IsOpen {z : ℂ | -β < z.im ∧ z.im < β} :=
    (isOpen_lt continuous_const Complex.continuous_im).and
      (isOpen_lt Complex.continuous_im continuous_const)
  have hconv : Convex ℝ {z : ℂ | -β < z.im ∧ z.im < β} :=
    (convex_halfSpace_im_gt (-β)).inter (convex_halfSpace_im_lt β)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), Φ[h] z = 0 :=
    (Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun t (ht : t ≠ 0) => by simpa using ht) : Tendsto (fun t : ℝ => (t : ℂ))
        (𝓝[≠] 0) (𝓝[≠] 0)).frequently (Frequently.of_forall fun t => by simp [h0])
  exact ((differentiableOn_stripReflection hc hd (fun t => by simp [h0])).analyticOnNhd
    hU).eqOn_zero_of_preconnected_of_frequently_eq_zero hconv.isPreconnected
    (by simp [hβ]) hfreq

/-- If `β > 0` and `h` is continuous on `Σ_β`, holomorphic on `Σ°_β` and zero on the real axis,
then `h` vanishes on `Σ_β`.

Blueprint: lmm:strip-edge-vanishing -/
theorem eqOn_zero_strip_of_eq_zero_real {β : ℝ} (hβ : 0 < β) {h : ℂ → ℂ}
    (hc : ContinuousOn h (Σ[β])) (hd : DifferentiableOn ℂ h (Σ°[β]))
    (h0 : ∀ t : ℝ, h t = 0) :
    Set.EqOn h 0 (Σ[β]) := by
  refine Set.EqOn.of_subset_closure (s := Σ°[β]) (fun z hz => ?_) hc continuousOn_const
    (fun z hz => ⟨hz.1.le, hz.2.le⟩) ?_
  · have := stripReflection_eqOn_zero hβ hc hd h0 (x := z) ⟨by linarith [hz.1], hz.2⟩
    simpa [not_lt.2 hz.1.le] using this
  · change _ ⊆ closure (Complex.im ⁻¹' Set.Ioo 0 β)
    rw [Complex.closure_preimage_im, closure_Ioo hβ.ne]
    exact fun z hz => hz

/-- Cauchy estimate on a strip: if `F` is continuous on `Σ_β`, holomorphic on `Σ°_β` and bounded
by `M` on `Σ_β`, then `|F'(w)| ≤ M/r` whenever `r > 0` and `r ≤ Im w ≤ β - r`.

The hypotheses `0 < β` and `0 ≤ M` are the blueprint's; they follow from the others.

Blueprint: lmm:strip-cauchy-derivative-bound -/
@[nolint unusedArguments]
theorem norm_deriv_le_of_strip {β M : ℝ} (hβ : 0 < β) (hM : 0 ≤ M) {F : ℂ → ℂ}
    (hFc : ContinuousOn F (Σ[β])) (hFd : DifferentiableOn ℂ F (Σ°[β]))
    (hFM : ∀ z ∈ Σ[β], ‖F z‖ ≤ M) {r : ℝ} (hr : 0 < r) {w : ℂ} (hw₁ : r ≤ w.im)
    (hw₂ : w.im ≤ β - r) :
    ‖deriv F w‖ ≤ M / r := by
  have hsub : Metric.closedBall w r ⊆ Σ[β] := fun z hz => by
    have := (abs_im_le_norm (z - w)).trans (mem_closedBall_iff_norm.1 hz)
    rw [sub_im, abs_le] at this
    exact ⟨by linarith, by linarith⟩
  have hsub' : Metric.ball w r ⊆ Σ°[β] := fun z hz => by
    have := (abs_im_le_norm (z - w)).trans_lt (mem_ball_iff_norm.1 hz)
    rw [sub_im, abs_lt] at this
    exact ⟨by linarith, by linarith⟩
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    ⟨hFd.mono hsub', ?_⟩ fun z hz => hFM z (hsub (Metric.sphere_subset_closedBall hz))
  rw [closure_ball w hr.ne']
  exact hFc.mono hsub

/-- If `F` is continuous on `Σ_β` and bounded by `M` there and `b > 0`, then for `z ∈ Σ_β` the
integrand `s ↦ F(z + s) k_b(s)` is integrable and `|F_b(z)| ≤ M`.

The hypotheses `0 ≤ β` and `0 ≤ M` are the blueprint's; they follow from the others.

Blueprint: lmm:strip-mollifier-bounded -/
@[nolint unusedArguments]
theorem stripMollifier_integrable_norm_le {β M b : ℝ} (hβ : 0 ≤ β) (hM : 0 ≤ M) (hb : 0 < b)
    {F : ℂ → ℂ} (hFc : ContinuousOn F (Σ[β])) (hFM : ∀ z ∈ Σ[β], ‖F z‖ ≤ M)
    {z : ℂ} (hz : z ∈ Σ[β]) :
    Integrable (fun s : ℝ => F (z + s) * gaussianKernel b s) ∧
      ‖stripMollifier F b z‖ ≤ M := by
  obtain ⟨hkc, hk0, hki, hk1⟩ := gaussianKernel_properties hb
  have hmem : ∀ s : ℝ, z + s ∈ Σ[β] := fun s => by simpa using hz
  have hbd : ∀ s : ℝ, ‖F (z + s) * gaussianKernel b s‖ ≤ M * gaussianKernel b s := fun s => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hk0 s)]
    exact mul_le_mul_of_nonneg_right (hFM _ (hmem s)) (hk0 s)
  refine ⟨(hki.const_mul M).mono' ((hFc.comp_continuous (by fun_prop) hmem).mul
    (by fun_prop)).aestronglyMeasurable (ae_of_all _ hbd), ?_⟩
  exact (norm_integral_le_of_norm_le (hki.const_mul M) (ae_of_all _ hbd)).trans_eq
    (by rw [integral_const_mul, hk1, mul_one])

/-- If `F` is continuous on `Σ_β` and bounded by `M` there and `b > 0`, then `F_b` is continuous
on `Σ_β`.

Blueprint: lmm:strip-mollifier-continuous -/
theorem continuousOn_stripMollifier {β M b : ℝ} (hβ : 0 ≤ β) (hM : 0 ≤ M) (hb : 0 < b)
    {F : ℂ → ℂ} (hFc : ContinuousOn F (Σ[β])) (hFM : ∀ z ∈ Σ[β], ‖F z‖ ≤ M) :
    ContinuousOn (stripMollifier F b) (Σ[β]) := by
  obtain ⟨-, hk0, hki, -⟩ := gaussianKernel_properties hb
  have hmem : ∀ z ∈ Σ[β], ∀ s : ℝ, z + s ∈ Σ[β] := fun z hz s => by simpa using hz
  refine continuousOn_of_dominated (bound := fun s => M * gaussianKernel b s)
    (fun z hz => (stripMollifier_integrable_norm_le hβ hM hb hFc hFM hz).1.aestronglyMeasurable)
    (fun z hz => ae_of_all _ fun s => ?_) (hki.const_mul M) (ae_of_all _ fun s =>
      (hFc.comp (by fun_prop) fun z hz => hmem z hz s).mul continuousOn_const)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hk0 s)]
  exact mul_le_mul_of_nonneg_right (hFM _ (hmem z hz s)) (hk0 s)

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
  obtain ⟨h1, h2⟩ := hz₀
  have hr0 : 0 < r := by rw [hr]; exact half_pos (lt_min h1 (by linarith))
  have hd := (abs_im_le_norm (z - z₀)).trans_lt (mem_ball_iff_norm.1 hz)
  rw [sub_im, abs_lt] at hd
  have hm1 : 2 * r ≤ z₀.im := by rw [hr]; linarith [min_le_left z₀.im (β - z₀.im)]
  have hm2 : 2 * r ≤ β - z₀.im := by rw [hr]; linarith [min_le_right z₀.im (β - z₀.im)]
  have hw₁ : r ≤ (z + s).im := by simp; linarith
  have hw₂ : (z + s).im ≤ β - r := by simp; linarith
  have hU : IsOpen (Σ°[β]) :=
    (isOpen_lt continuous_const Complex.continuous_im).and
      (isOpen_lt Complex.continuous_im continuous_const)
  have hdiff := hFd.differentiableAt (hU.mem_nhds ⟨by linarith, by linarith⟩)
  refine ⟨(hdiff.hasDerivAt.comp_add_const z (s : ℂ)).mul_const _, ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((gaussianKernel_properties hb).2.1 s)]
  exact mul_le_mul_of_nonneg_right (norm_deriv_le_of_strip hβ hM hFc hFd hFM hr0 hw₁ hw₂)
    ((gaussianKernel_properties hb).2.1 s)

/-- If `F` is continuous on `Σ_β`, holomorphic on `Σ°_β` and bounded by `M` on `Σ_β`, and
`z₀ ∈ Σ°_β`, then `F_b` is complex differentiable at `z₀`; hence `F_b` is holomorphic on
`Σ°_β`.

Blueprint: lmm:strip-mollifier-holomorphic -/
theorem differentiableOn_stripMollifier {β M b : ℝ} (hβ : 0 < β) (hM : 0 ≤ M) (hb : 0 < b)
    {F : ℂ → ℂ} (hFc : ContinuousOn F (Σ[β])) (hFd : DifferentiableOn ℂ F (Σ°[β]))
    (hFM : ∀ z ∈ Σ[β], ‖F z‖ ≤ M) {z₀ : ℂ} (hz₀ : z₀ ∈ Σ°[β]) :
    DifferentiableAt ℂ (stripMollifier F b) z₀ ∧
      DifferentiableOn ℂ (stripMollifier F b) (Σ°[β]) := by
  have hU : IsOpen (Σ°[β]) :=
    (isOpen_lt continuous_const Complex.continuous_im).and
      (isOpen_lt Complex.continuous_im continuous_const)
  have key : ∀ z₀ ∈ Σ°[β], DifferentiableAt ℂ (stripMollifier F b) z₀ := by
    intro z₀ hz₀
    have hr0 : 0 < min z₀.im (β - z₀.im) / 2 := half_pos (lt_min hz₀.1 (by linarith [hz₀.2]))
    have hI := fun z (hz : z ∈ Σ°[β]) =>
      (stripMollifier_integrable_norm_le hβ.le hM hb hFc hFM (z := z) ⟨hz.1.le, hz.2.le⟩).1
    have hk := (gaussianKernel_properties hb).1.measurable
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr0)
      (eventually_of_mem (hU.mem_nhds hz₀) fun z hz => (hI z hz).aestronglyMeasurable) (hI z₀ hz₀)
      (F' := fun (z : ℂ) (s : ℝ) => deriv F (z + s) * gaussianKernel b s)
      (((measurable_deriv F).comp (by fun_prop)).mul
        (Complex.measurable_ofReal.comp hk)).aestronglyMeasurable
      (ae_of_all _ fun (s : ℝ) z hz =>
        (hasDerivAt_stripMollifier_integrand hβ hM hb hFc hFd hFM hz₀ rfl hz s).2)
      ((gaussianKernel_properties hb).2.2.1.const_mul _)
      (ae_of_all _ fun (s : ℝ) z hz =>
        (hasDerivAt_stripMollifier_integrand hβ hM hb hFc hFd hFM hz₀ rfl hz s).1)
      ).2.differentiableAt
  exact ⟨key z₀ hz₀, fun z hz => (key z hz).differentiableWithinAt⟩

/-- For `φ : ℝ → ℂ` and `n ≥ 1`, `∫ φ(s) k_n(s) ds = ∫ φ(u/√n) k_1(u) du`.

Blueprint: lmm:gaussian-kernel-rescaling -/
theorem integral_mul_gaussianKernel_natCast (φ : ℝ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ s, φ s * gaussianKernel n s = ∫ u, φ (u / Real.sqrt n) * gaussianKernel 1 u := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hk : ∀ u, gaussianKernel n ((Real.sqrt n)⁻¹ * u) = Real.sqrt n * gaussianKernel 1 u := by
    intro u
    simp only [gaussianKernel]
    rw [mul_pow, inv_pow, Real.sq_sqrt hn0.le, ← mul_assoc, ← mul_assoc,
      ← Real.sqrt_mul hn0.le, mul_one_div, neg_mul, mul_inv_cancel₀ hn0.ne']
  have h := Measure.integral_comp_mul_left (fun s => φ s * (gaussianKernel n s : ℂ))
    (Real.sqrt n)⁻¹
  simp only [inv_inv, abs_of_pos hs, hk] at h
  rw [← inv_smul_smul₀ hs.ne' (∫ s, φ s * (gaussianKernel n s : ℂ)), ← h, ← integral_smul]
  congr 1; ext u
  rw [div_eq_inv_mul, Complex.real_smul]; push_cast
  field_simp

/-- The kernels `k_n` form an approximate identity: if `φ : ℝ → ℂ` is measurable, bounded by
`M` and continuous at `0`, then `∫ φ(s) k_n(s) ds → φ(0)`.

Blueprint: lmm:gaussian-approximate-identity -/
theorem tendsto_integral_mul_gaussianKernel {φ : ℝ → ℂ} {M : ℝ} (hφm : Measurable φ)
    (hφM : ∀ s, ‖φ s‖ ≤ M) (hφ0 : ContinuousAt φ 0) :
    Tendsto (fun n : ℕ => ∫ s, φ s * gaussianKernel n s) atTop (𝓝 (φ 0)) := by
  obtain ⟨hkc, hk0, hki, hk1⟩ := gaussianKernel_properties one_pos
  have hlim : ∫ u, φ 0 * gaussianKernel 1 u = φ 0 := by
    rw [integral_const_mul, integral_complex_ofReal, hk1, Complex.ofReal_one, mul_one]
  refine Tendsto.congr' (eventually_atTop.2 ⟨1, fun n hn =>
    (integral_mul_gaussianKernel_natCast φ hn).symm⟩) (hlim ▸ ?_)
  refine tendsto_integral_of_dominated_convergence (fun u => M * gaussianKernel 1 u)
    (fun n => ((hφm.comp (measurable_id.div_const _)).mul
      (Complex.measurable_ofReal.comp hkc.measurable)).aestronglyMeasurable)
    (hki.const_mul M) (fun n => ae_of_all _ fun u => ?_) (ae_of_all _ fun u => ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hk0 u)]
    exact mul_le_mul_of_nonneg_right (hφM _) (hk0 u)
  · exact (hφ0.tendsto.comp (tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))).mul_const _

/-- Let `μ` be a finite measure and `F` continuous on `Σ_β`, holomorphic on `Σ°_β`, bounded by
`M` on `Σ_β`, with `F(t) = ∫ e^{itλ} dμ(λ)` for real `t`. For `b > 0`, `F_b = G^μ_b` on `Σ_β`.

Blueprint: lmm:strip-mollified-agrees -/
theorem stripMollifier_eqOn_integral (μ : Measure ℝ) [IsFiniteMeasure μ] {β M : ℝ}
    (hβ : 0 < β) (hM : 0 ≤ M) {F : ℂ → ℂ} (hFc : ContinuousOn F (Σ[β]))
    (hFd : DifferentiableOn ℂ F (Σ°[β])) (hFM : ∀ z ∈ Σ[β], ‖F z‖ ≤ M)
    (hF : ∀ t : ℝ, F t = ∫ x, cexp (I * t * x) ∂μ) {b : ℝ} (hb : 0 < b) :
    Set.EqOn (stripMollifier F b)
      (fun z : ℂ => ∫ x, cexp (I * z * x) * gaussianDamping b x ∂μ) (Σ[β]) := by
  obtain ⟨-, hGd, hGc⟩ := differentiable_integral_cexp_mul_gaussianDamping μ hb
  refine fun z hz => sub_eq_zero.1 (eqOn_zero_strip_of_eq_zero_real hβ
    ((continuousOn_stripMollifier hβ.le hM hb hFc hFM).sub hGc.continuousOn)
    (fun w hw => ((differentiableOn_stripMollifier hβ hM hb hFc hFd hFM hw).1.sub
      (hGd w)).differentiableWithinAt) (fun t => ?_) hz)
  rw [Pi.sub_apply, sub_eq_zero, stripMollifier, ← integral_gaussianKernel_mul_integral_cexp μ hb t]
  congr 1; ext s
  rw [← Complex.ofReal_add, hF, mul_comm]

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
  have hmem : (β * I : ℂ) ∈ Σ[β] := ⟨by simp [hβ.le], by simp⟩
  have hkey : ∀ x : ℝ, cexp (I * (β * I) * x) * gaussianDamping b x =
      ((Real.exp (-β * x) * gaussianDamping b x : ℝ) : ℂ) := fun x => by
    rw [show I * (β * I) * x = ((-β * x : ℝ) : ℂ) by push_cast; ring_nf; rw [I_sq]; ring]
    push_cast; rfl
  have hI := ((differentiable_integral_cexp_mul_gaussianDamping μ hb).1 (β * I)).congr
    (ae_of_all _ hkey)
  have heq : ((∫ x, Real.exp (-β * x) * gaussianDamping b x ∂μ : ℝ) : ℂ) =
      stripMollifier F b (β * I) := by
    rw [← integral_complex_ofReal, stripMollifier_eqOn_integral μ hβ hM hFc hFd hFM hF hb hmem]
    exact integral_congr_ae (ae_of_all _ fun x => (hkey x).symm)
  refine ⟨hI.re.congr (ae_of_all _ fun x => Complex.ofReal_re _), heq, ?_⟩
  have := (stripMollifier_integrable_norm_le hβ.le hM hb hFc hFM hmem).2
  rw [← heq, Complex.norm_real, Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

/-- Under the hypotheses of `stripMollifier_eqOn_integral`, for every `n ≥ 1` the Lebesgue
integral of `λ ↦ e^{-βλ} γ_n(λ)` against `μ` is at most `M`.

Blueprint: lmm:gaussian-damped-lintegral-bound -/
theorem lintegral_exp_mul_gaussianDamping_le (μ : Measure ℝ) [IsFiniteMeasure μ]
    {β M : ℝ} (hβ : 0 < β) (hM : 0 ≤ M) {F : ℂ → ℂ} (hFc : ContinuousOn F (Σ[β]))
    (hFd : DifferentiableOn ℂ F (Σ°[β])) (hFM : ∀ z ∈ Σ[β], ‖F z‖ ≤ M)
    (hF : ∀ t : ℝ, F t = ∫ x, cexp (I * t * x) ∂μ) {n : ℕ} (hn : 1 ≤ n) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-β * x) * gaussianDamping n x) ∂μ ≤
      ENNReal.ofReal M := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hI, -, hle⟩ :=
    integral_exp_mul_gaussianDamping_eq_stripMollifier μ hβ hM hFc hFd hFM hF hn0
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x =>
    mul_nonneg (Real.exp_pos _).le (gaussianDamping_bounds_tendsto hn0 x).1.1.le)]
  exact ENNReal.ofReal_le_ofReal hle

/-- Under the hypotheses of `stripMollifier_eqOn_integral`, `λ ↦ e^{-βλ}` is `μ`-integrable
with `∫ e^{-βλ} dμ(λ) ≤ M`.

Blueprint: lmm:fourier-stieltjes-strip-integrable -/
theorem integrable_exp_neg_mul_of_strip (μ : Measure ℝ) [IsFiniteMeasure μ]
    {β M : ℝ} (hβ : 0 < β) (hM : 0 ≤ M) {F : ℂ → ℂ} (hFc : ContinuousOn F (Σ[β]))
    (hFd : DifferentiableOn ℂ F (Σ°[β])) (hFM : ∀ z ∈ Σ[β], ‖F z‖ ≤ M)
    (hF : ∀ t : ℝ, F t = ∫ x, cexp (I * t * x) ∂μ) :
    Integrable (fun x : ℝ => Real.exp (-β * x)) μ ∧ ∫ x, Real.exp (-β * x) ∂μ ≤ M := by
  have hm : Measurable fun x : ℝ => Real.exp (-β * x) := by fun_prop
  have h0 : 0 ≤ᵐ[μ] fun x : ℝ => Real.exp (-β * x) := ae_of_all _ fun x => (Real.exp_pos _).le
  have hlim : ∀ x : ℝ, Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-β * x) *
      gaussianDamping n x)) atTop (𝓝 (ENNReal.ofReal (Real.exp (-β * x)))) := fun x =>
    (ENNReal.continuous_ofReal.tendsto _).comp (by
      simpa using (gaussianDamping_bounds_tendsto one_pos x).2.const_mul (Real.exp (-β * x)))
  have hlint : ∫⁻ x, ENNReal.ofReal (Real.exp (-β * x)) ∂μ ≤ ENNReal.ofReal M :=
    calc _ = ∫⁻ x, liminf (fun n : ℕ => ENNReal.ofReal (Real.exp (-β * x) *
          gaussianDamping n x)) atTop ∂μ := lintegral_congr fun x => (hlim x).liminf_eq.symm
      _ ≤ liminf (fun n : ℕ => ∫⁻ x, ENNReal.ofReal (Real.exp (-β * x) *
          gaussianDamping n x) ∂μ) atTop :=
        lintegral_liminf_le fun n => by unfold gaussianDamping; fun_prop
      _ ≤ _ := liminf_le_of_frequently_le' (eventually_atTop.2 ⟨1, fun n hn =>
        lintegral_exp_mul_gaussianDamping_le μ hβ hM hFc hFd hFM hF hn⟩).frequently
  have hI : Integrable (fun x : ℝ => Real.exp (-β * x)) μ :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal h0).2
      (hlint.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hI, (ENNReal.ofReal_le_ofReal_iff hM).1 ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hI h0]

/-- Under the hypotheses of `stripMollifier_eqOn_integral`,
`∫ e^{-βλ} γ_n(λ) dμ(λ) → ∫ e^{-βλ} dμ(λ)` as `n → ∞`.

Blueprint: lmm:gaussian-damped-exponential-limit -/
theorem tendsto_integral_exp_mul_gaussianDamping (μ : Measure ℝ) [IsFiniteMeasure μ]
    {β M : ℝ} (hβ : 0 < β) (hM : 0 ≤ M) {F : ℂ → ℂ} (hFc : ContinuousOn F (Σ[β]))
    (hFd : DifferentiableOn ℂ F (Σ°[β])) (hFM : ∀ z ∈ Σ[β], ‖F z‖ ≤ M)
    (hF : ∀ t : ℝ, F t = ∫ x, cexp (I * t * x) ∂μ) :
    Tendsto (fun n : ℕ => ∫ x, Real.exp (-β * x) * gaussianDamping n x ∂μ) atTop
      (𝓝 (∫ x, Real.exp (-β * x) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (by unfold gaussianDamping; fun_prop : Measurable _).aestronglyMeasurable)
    (integrable_exp_neg_mul_of_strip μ hβ hM hFc hFd hFM hF).1 (fun n => ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => by
      simpa using (gaussianDamping_bounds_tendsto one_pos x).2.const_mul (Real.exp (-β * x)))
  unfold gaussianDamping
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg x)) (by positivity)))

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
  refine ⟨(integrable_exp_neg_mul_of_strip μ hβ hM hFc hFd hFM hF).1, ?_⟩
  have hφ : Continuous fun s : ℝ => F (β * I + s) :=
    hFc.comp_continuous (by fun_prop) fun s => ⟨by simp [hβ.le], by simp⟩
  have h1 := tendsto_integral_mul_gaussianKernel hφ.measurable
    (fun s => hFM _ ⟨by simp [hβ.le], by simp⟩) hφ.continuousAt
  rw [Complex.ofReal_zero, add_zero] at h1
  refine tendsto_nhds_unique h1 (((Complex.continuous_ofReal.tendsto _).comp
    (tendsto_integral_exp_mul_gaussianDamping μ hβ hM hFc hFd hFM hF)).congr'
    (eventually_atTop.2 ⟨1, fun n hn => ?_⟩))
  exact (integral_exp_mul_gaussianDamping_eq_stripMollifier μ hβ hM hFc hFd hFM hF
    (by exact_mod_cast hn : (0 : ℝ) < n)).2.1

/-- In a real Banach space `E`, if `C` is closed and convex, `b > 0`, and `g : ℝ → E` is
continuous and bounded with values in `C`, then the Gaussian average `∫ k_b(t) g(t) dt` lies
in `C`.

Blueprint: lmm:gaussian-average-closed-convex -/
theorem integral_gaussianKernel_smul_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {C : Set E} (hCc : IsClosed C) (hCv : Convex ℝ C) {b : ℝ} (hb : 0 < b)
    {g : ℝ → E} (hg : Continuous g) (hgb : ∃ K : ℝ, ∀ t, ‖g t‖ ≤ K) (hgC : ∀ t, g t ∈ C) :
    ∫ t, gaussianKernel b t • g t ∈ C := by
  obtain ⟨hkc, hk0, hki, hk1⟩ := gaussianKernel_properties hb
  obtain ⟨K, hK⟩ := hgb
  have hf : Measurable fun t => (gaussianKernel b t).toNNReal := hkc.measurable.real_toNNReal
  have : IsProbabilityMeasure
      (volume.withDensity fun t => ((gaussianKernel b t).toNNReal : ENNReal)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change ∫⁻ t, ENNReal.ofReal (gaussianKernel b t) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal hki (ae_of_all _ hk0), hk1, ENNReal.ofReal_one]⟩
  have he : ∫ t, gaussianKernel b t • g t = ∫ t, (gaussianKernel b t).toNNReal • g t :=
    integral_congr_ae (ae_of_all _ fun t => by
      dsimp only; rw [NNReal.smul_def, Real.coe_toNNReal _ (hk0 t)])
  rw [he, ← integral_withDensity_eq_integral_smul hf]
  exact Convex.integral_mem hCv hCc (ae_of_all _ hgC)
    (Integrable.of_bound hg.aestronglyMeasurable K (ae_of_all _ hK))

end Hilbert6
