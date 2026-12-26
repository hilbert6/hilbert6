/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.Operators.Modular.TakesakiKMS
import Hilbert6.Analysis.GaussianStrip
import Hilbert6.Analysis.StrongContinuity
import Hilbert6.Spectral.Stone.Theorem

/-!
# Takesaki's uniqueness theorem

For a von Neumann algebra `M` with a cyclic and separating unit vector `Ω`, the vector state
`ω_Ω` is a KMS state at inverse temperature `1` for the reversed modular flow `t ↦ σ_{-t}`
(`isKMSState_modularAutomorphism`). This file states the converse: a one-parameter group of
`*`-automorphisms `α` of the modular algebra, not assumed continuous, for which `ω_Ω` is
`(α, 1)`-KMS, is the reversed modular flow (`eq_modularAutomorphism_of_isKMSState`).

The route implements `α` by a unitary group `V(t)` (`kmsUnitaryGroup`), writes `V(t) = e^{itK}`
by Stone's theorem, shows `‖e^{-K/2} bΩ‖ = ‖Δ^{1/2} bΩ‖` for `b ∈ M` with the Gaussian smoothing
of `Hilbert6.Analysis.GaussianStrip`, and concludes `e^{-K/2} = Δ^{1/2}` because `MΩ` is a core
for both operators.

## Main definitions

* `Hilbert6.Modular.kmsUnitaryGroup`: the unitary group `V(t)` implementing a KMS flow on `MΩ`.

## Notation

* `ρ[hA]` is `e^{-A/2} = ρ(A)` for `ρ(λ) = e^{-λ/2}`, a functional calculus of `A`.
* `γ[hA, b]` is the bounded operator `γ_b(A)` for the Gaussian damping `γ_b`, written as the
  bounded integral of `γ_b` against the spectral measure of `A`.
* `V[t]` is `kmsUnitaryGroup hM hΩ hΩ1 hα hKMS t`, for the binders in scope.

The generator of `V` is written `K` (the blueprint's `H`), since `H` is the Hilbert space.
-/

namespace Hilbert6

open scoped InnerProductSpace
open MeasureTheory Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The operator `e^{-A/2} = ρ(A)`, with `ρ(λ) = e^{-λ/2}`. -/
local notation "ρ[" hA "]" =>
  Spectral.Unbounded.functionalCalculus hA fun x : ℝ => ((Real.exp (-x / 2) : ℝ) : ℂ)

/-- The bounded operator `γ_b(A)`, the bounded integral of the Gaussian damping `γ_b`. -/
local notation "γ[" hA ", " b "]" =>
  Spectral.ProjectionValuedMeasure.integral (Spectral.Unbounded.spectralMeasure hA)
    fun x : ℝ => ((gaussianDamping b x : ℝ) : ℂ)

namespace Spectral.Unbounded

open Hilbert6.Spectral.Stone

variable {A : H →ₗ.[ℂ] H}

/-! ### Functional calculus and cores -/

/-- For a measurable `f : ℝ → ℝ` with `f ≥ 0`, `f(A)` is a positive self-adjoint operator.

Blueprint: lmm:fc-nonneg-positive -/
theorem isPositive_functionalCalculus_of_nonneg (hA : IsSelfAdjoint A) {f : ℝ → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) :
    IsPositive (functionalCalculus hA fun x => (f x : ℂ)) ∧
      IsSelfAdjoint (functionalCalculus hA fun x => (f x : ℂ)) := by
  have hf' : Measurable fun x => (f x : ℂ) := Complex.measurable_ofReal.comp hf
  refine ⟨⟨isSymmetric_pmapIntegral_of_real _ hf' fun x => Complex.ofReal_im _, fun ψ => ?_⟩,
    (isSelfAdjoint_functionalCalculus_of_real hA hf).1⟩
  change 0 ≤ (⟪(ψ : H), pmapIntegral (spectralMeasure hA) _ ψ⟫_ℂ).re
  rw [inner_self_pmapIntegral (spectralMeasure hA) hf' ψ, integral_complex_ofReal,
    Complex.ofReal_re]
  exact integral_nonneg hf0

/-- For measurable `f`, bounded measurable `g` and `ψ ∈ W_f`, `g(A)ψ ∈ W_f` and
`f(A) g(A) ψ = g(A) f(A) ψ`; here `g(A)` is the bounded integral of `g`.

Blueprint: lmm:fc-bounded-commutes -/
theorem functionalCalculus_integral_apply_comm (hA : IsSelfAdjoint A) {f g : ℝ → ℂ}
    (hf : Measurable f) (hg : g ∈ BddMeasurable ℝ) {ψ : H}
    (hψ : ψ ∈ (functionalCalculus hA f).domain) :
    ∃ h : (spectralMeasure hA).integral g ψ ∈ (functionalCalculus hA f).domain,
      functionalCalculus hA f ⟨_, h⟩ =
        (spectralMeasure hA).integral g (functionalCalculus hA f ⟨ψ, hψ⟩) := by
  set μ := spectralMeasure hA
  have hψg : ψ ∈ integralDomain μ g := by
    rw [integralDomain_eq_top_of_bddMeasurable μ hg]; trivial
  have hgψ : pmapIntegral μ g ⟨ψ, hψg⟩ = μ.integral g ψ := by
    obtain ⟨-, hext⟩ := LinearPMap.ext_iff.mp (pmapIntegral_of_bddMeasurable μ hg)
    rw [@hext ψ hψg Submodule.mem_top]; rfl
  obtain ⟨hgf, hl⟩ := integral_apply_pmapIntegral μ hg hf ⟨ψ, hψ⟩
  have hfg : ψ ∈ integralDomain μ (f * g) := mul_comm f g ▸ hgf
  have hy := (pmapIntegral_mem_integralDomain_iff μ hf hg.1 ⟨ψ, hψg⟩).2 hfg
  obtain ⟨hfg', hc⟩ := (pmapIntegral_comp μ hf hg.1).2 ⟨ψ, hψg⟩ hy
  have pt : ∀ {F F' : ℝ → ℂ} {x x' : H}, F = F' → x = x' → ∀ hx hx',
      pmapIntegral μ F ⟨x, hx⟩ = pmapIntegral μ F' ⟨x', hx'⟩ := by
    intro F F' x x' e e' _ _; subst e e'; rfl
  exact ⟨hgψ ▸ hy, (pt rfl hgψ.symm _ hy).trans
    (hc.symm.trans ((pt (mul_comm f g) rfl _ hgf).trans hl.symm))⟩

/-- For `b > 0` and every `ψ`, `t ↦ k_b(t) e^{itA}ψ` is Bochner integrable, and
`ψ ↦ ∫ k_b(t) e^{itA}ψ dt` is a linear map `T_b` of `H`.

Blueprint: lmm:gaussian-average-linear -/
theorem integrable_gaussianKernel_smul_expUnitary (hA : IsSelfAdjoint A) {b : ℝ} (hb : 0 < b) :
    (∀ ψ : H, Integrable fun t : ℝ => gaussianKernel b t • expUnitary hA t ψ) ∧
      ∃ T : H →ₗ[ℂ] H, ∀ ψ : H, T ψ = ∫ t : ℝ, gaussianKernel b t • expUnitary hA t ψ := by
  obtain ⟨hkc, hk0, hki, -⟩ := gaussianKernel_properties hb
  have hi : ∀ ψ : H, Integrable fun t : ℝ => gaussianKernel b t • expUnitary hA t ψ := fun ψ =>
    (hki.mul_const ‖ψ‖).mono'
      (hkc.smul (isStronglyContinuous_expUnitary hA ψ)).aestronglyMeasurable
      (ae_of_all _ fun t => by
        rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (hk0 t)])
  refine ⟨hi, ⟨⟨fun ψ => ∫ t : ℝ, gaussianKernel b t • expUnitary hA t ψ, fun ψ φ => ?_⟩,
    fun c ψ => ?_⟩, fun ψ => rfl⟩
  · simp only [map_add, smul_add]
    exact integral_add (hi ψ) (hi φ)
  · simp only [map_smul, RingHom.id_apply, ← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun t => smul_comm _ _ _)

/-- For `b > 0`, the Gaussian damping `γ_b` is bounded and measurable. -/
private theorem gaussianDamping_mem_bddMeasurable {b : ℝ} (hb : 0 < b) :
    (fun x : ℝ => ((gaussianDamping b x : ℝ) : ℂ)) ∈ BddMeasurable ℝ :=
  ⟨by unfold gaussianDamping; fun_prop, 1, fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (gaussianDamping_bounds_tendsto hb x).1.1.le]
    exact (gaussianDamping_bounds_tendsto hb x).1.2⟩

/-- For `b > 0`, `⟪ψ, T_b ψ⟫ = ∫ γ_b dμ^A_ψ = ⟪ψ, γ_b(A) ψ⟫`.

Blueprint: lmm:gaussian-average-quadratic-form -/
theorem inner_integral_gaussianKernel_smul_expUnitary (hA : IsSelfAdjoint A) {b : ℝ}
    (hb : 0 < b) (ψ : H) :
    ⟪ψ, ∫ t : ℝ, gaussianKernel b t • expUnitary hA t ψ⟫_ℂ =
        ∫ x, ((gaussianDamping b x : ℝ) : ℂ) ∂(spectralMeasure hA).assoc ψ ∧
      ∫ x, ((gaussianDamping b x : ℝ) : ℂ) ∂(spectralMeasure hA).assoc ψ =
        ⟪ψ, γ[hA, b] ψ⟫_ℂ := by
  refine ⟨?_, (ProjectionValuedMeasure.inner_integral _ (gaussianDamping_mem_bddMeasurable hb)
    ψ).symm⟩
  rw [← integral_inner ((integrable_gaussianKernel_smul_expUnitary hA hb).1 ψ)]
  have h := integral_gaussianKernel_mul_integral_cexp ((spectralMeasure hA).assoc ψ) hb 0
  simp only [zero_add, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [← Complex.coe_smul, inner_smul_right, expUnitary_apply,
    ProjectionValuedMeasure.inner_integral _ (expFun_mem_bddMeasurable t)]
  simp only [expFun]
  congr 2; ext x; push_cast; ring_nf

/-- For `b > 0`, the Gaussian average of the unitary group is `γ_b(A)`:
`∫ k_b(t) e^{itA}ψ dt = γ_b(A)ψ`.

Blueprint: lmm:gaussian-average-fc -/
theorem integral_gaussianKernel_smul_expUnitary (hA : IsSelfAdjoint A) {b : ℝ} (hb : 0 < b)
    (ψ : H) :
    ∫ t : ℝ, gaussianKernel b t • expUnitary hA t ψ = γ[hA, b] ψ := by
  obtain ⟨-, T, hT⟩ := integrable_gaussianKernel_smul_expUnitary hA hb
  have := (ext_inner_map T (γ[hA, b] : H →ₗ[ℂ] H)).1 fun φ => by
    rw [← inner_conj_symm, hT, (inner_integral_gaussianKernel_smul_expUnitary hA hb φ).1,
      (inner_integral_gaussianKernel_smul_expUnitary hA hb φ).2, inner_conj_symm]; rfl
  rw [← hT, this]; rfl

/-- Let `D ⊆ Dom(e^{-A/2})` be a subspace invariant under every `e^{itA}`. For `η ∈ D` and
`b > 0`, `γ_b(A)η ∈ Dom(e^{-A/2})` and `(γ_b(A)η, e^{-A/2}γ_b(A)η)` lies in the closure of the
graph of `e^{-A/2}` restricted to `D`.

Blueprint: lmm:gaussian-average-graph-closure -/
theorem gaussianDamping_mem_closure_graph (hA : IsSelfAdjoint A) {D : Submodule ℂ H}
    (hD : D ≤ ρ[hA].domain) (hinv : ∀ t : ℝ, ∀ η ∈ D, expUnitary hA t η ∈ D) {b : ℝ}
    (hb : 0 < b) {η : H} (hη : η ∈ D) :
    ∃ h : γ[hA, b] η ∈ ρ[hA].domain,
      (γ[hA, b] η, ρ[hA] ⟨_, h⟩) ∈ closure ((ρ[hA].domRestrict D).graph : Set (H × H)) := by
  have hρ : Measurable fun x : ℝ => ((Real.exp (-x / 2) : ℝ) : ℂ) := by fun_prop
  obtain ⟨h, hγ⟩ :=
    functionalCalculus_integral_apply_comm hA hρ (gaussianDamping_mem_bddMeasurable hb) (hD hη)
  refine ⟨h, ?_⟩
  have hi := (integrable_gaussianKernel_smul_expUnitary hA hb).1
  rw [hγ, ← integral_gaussianKernel_smul_expUnitary hA hb,
    ← integral_gaussianKernel_smul_expUnitary hA hb, ← integral_pair (hi _) (hi _)]
  simp_rw [← Prod.smul_mk]
  refine integral_gaussianKernel_smul_mem isClosed_closure
    (((ρ[hA].domRestrict D).graph.restrictScalars ℝ).convex.closure) hb
    ((isStronglyContinuous_expUnitary hA _).prodMk (isStronglyContinuous_expUnitary hA _))
    ⟨max ‖η‖ ‖ρ[hA] ⟨η, hD hη⟩‖, fun t => by simp [Prod.norm_def]⟩ fun t => subset_closure ?_
  obtain ⟨hU, hUe⟩ :=
    functionalCalculus_integral_apply_comm hA hρ (expFun_mem_bddMeasurable t) (hD hη)
  refine (LinearPMap.mem_graph_iff _).2 ⟨⟨_, hinv t η hη, hU⟩, rfl, ?_⟩
  exact (LinearPMap.domRestrict_apply (y := ⟨_, hU⟩) rfl).trans hUe

/-- For `b > 0`, `ρ γ_b` is bounded and measurable, and `e^{-A/2} γ_b(A) = (ρ γ_b)(A)`, a
bounded operator defined on all of `H`.

Blueprint: lmm:gaussian-damped-exp-half-bounded -/
theorem pmapMul_expHalf_gaussianDamping (hA : IsSelfAdjoint A) {b : ℝ} (hb : 0 < b) :
    (fun x : ℝ => ((Real.exp (-x / 2) * gaussianDamping b x : ℝ) : ℂ)) ∈ BddMeasurable ℝ ∧
      pmapMul ρ[hA] (functionalCalculus hA fun x : ℝ => ((gaussianDamping b x : ℝ) : ℂ)) =
        (((spectralMeasure hA).integral
          fun x : ℝ => ((Real.exp (-x / 2) * gaussianDamping b x : ℝ) : ℂ) : H →L[ℂ] H) :
            H →ₗ[ℂ] H).toPMap ⊤ := by
  set μ := spectralMeasure hA
  have hρ : Measurable fun x : ℝ => ((Real.exp (-x / 2) : ℝ) : ℂ) := by fun_prop
  have hγ := gaussianDamping_mem_bddMeasurable hb
  have hργ : (fun x : ℝ => ((Real.exp (-x / 2) * gaussianDamping b x : ℝ) : ℂ)) ∈
      BddMeasurable ℝ := by
    refine ⟨by unfold gaussianDamping; fun_prop, Real.exp (b * (1 / 2 + 1) ^ 2), fun x => ?_⟩
    have hd := (gaussianDamping_bounds_tendsto hb x).1.1
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine le_trans ?_ (one_add_abs_mul_exp_mul_gaussianDamping_le hb (by norm_num) x)
    have h1 : Real.exp (-x / 2) ≤ Real.exp (1 / 2 * |x|) :=
      Real.exp_le_exp.2 (by linarith [neg_abs_le x])
    have h2 : Real.exp (1 / 2 * |x|) ≤ (1 + |x|) * Real.exp (1 / 2 * |x|) :=
      le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [abs_nonneg x])
    exact mul_le_mul_of_nonneg_right (h1.trans h2) hd.le
  have hmul : ((fun x : ℝ => ((Real.exp (-x / 2) : ℝ) : ℂ)) *
      fun x : ℝ => ((gaussianDamping b x : ℝ) : ℂ)) =
      fun x : ℝ => ((Real.exp (-x / 2) * gaussianDamping b x : ℝ) : ℂ) := by
    funext x; simp
  have hcomp := pmapIntegral_comp μ hρ hγ.1
  rw [hmul] at hcomp
  refine ⟨hργ, ?_⟩
  rw [← (functionalCalculus_of_bddMeasurable hA hργ).2]
  refine LinearPMap.ext ?_ ?_
  · ext ψ
    have h1 : ψ ∈ integralDomain μ (fun x : ℝ => ((gaussianDamping b x : ℝ) : ℂ)) := by
      rw [integralDomain_eq_top_of_bddMeasurable μ hγ]; trivial
    have h2 : ψ ∈ integralDomain μ
        (fun x : ℝ => ((Real.exp (-x / 2) * gaussianDamping b x : ℝ) : ℂ)) := by
      rw [integralDomain_eq_top_of_bddMeasurable μ hργ]; trivial
    exact iff_of_true ((mem_domain_pmapMul_iff _ _ _).2 ((Set.ext_iff.1 hcomp.1 ψ).2 ⟨h1, h2⟩)) h2
  · intro ψ h1 h2
    obtain ⟨hx, hy⟩ := (mem_domain_pmapMul_iff _ _ _).1 h1
    rw [pmapMul_apply _ _ ⟨ψ, h1⟩ hy]
    exact (hcomp.2 ⟨ψ, hx⟩ hy).2.symm

/-- Let `D ⊆ Dom(e^{-A/2})` be a dense subspace invariant under every `e^{itA}`. For
`χ ∈ Dom(e^{-A/2})` and `b > 0`, `γ_b(A)χ ∈ Dom(e^{-A/2})` and `(γ_b(A)χ, e^{-A/2}γ_b(A)χ)` lies
in the closure of the graph of `e^{-A/2}` restricted to `D`.

Blueprint: lmm:gaussian-average-graph-closure-domain -/
theorem gaussianDamping_mem_closure_graph_of_mem_domain (hA : IsSelfAdjoint A)
    {D : Submodule ℂ H} (hD : D ≤ ρ[hA].domain) (hdense : Dense (D : Set H))
    (hinv : ∀ t : ℝ, ∀ η ∈ D, expUnitary hA t η ∈ D) {b : ℝ} (hb : 0 < b) {χ : H}
    (hχ : χ ∈ ρ[hA].domain) :
    ∃ h : γ[hA, b] χ ∈ ρ[hA].domain,
      (γ[hA, b] χ, ρ[hA] ⟨_, h⟩) ∈ closure ((ρ[hA].domRestrict D).graph : Set (H × H)) := by
  set B := (spectralMeasure hA).integral
    fun x : ℝ => ((Real.exp (-x / 2) * gaussianDamping b x : ℝ) : ℂ)
  have hγ := gaussianDamping_mem_bddMeasurable hb
  have pt : ∀ {a a' : H}, a = a' → ∀ ha ha', ρ[hA] ⟨a, ha⟩ = ρ[hA] ⟨a', ha'⟩ := by
    intro a a' e _ _; subst e; rfl
  have key : ∀ x (hx : γ[hA, b] x ∈ ρ[hA].domain), ρ[hA] ⟨_, hx⟩ = B x := by
    intro x hx
    obtain ⟨-, he⟩ := pmapMul_expHalf_gaussianDamping hA hb
    obtain ⟨hdom, hext⟩ := LinearPMap.ext_iff.mp he
    obtain ⟨-, hext'⟩ := LinearPMap.ext_iff.mp (functionalCalculus_of_bddMeasurable hA hγ).2
    have hxd : x ∈ (pmapMul ρ[hA] (functionalCalculus hA
        fun x : ℝ => ((gaussianDamping b x : ℝ) : ℂ))).domain := by rw [hdom]; trivial
    have hfc : functionalCalculus hA (fun x : ℝ => ((gaussianDamping b x : ℝ) : ℂ))
        ⟨x, pmapMul_domain_le _ _ hxd⟩ = γ[hA, b] x :=
      @hext' x (pmapMul_domain_le _ _ hxd) Submodule.mem_top
    have h' := hfc ▸ hx
    exact (pt hfc.symm hx h').trans ((pmapMul_apply _ _ ⟨x, hxd⟩ h').symm.trans
      (@hext x hxd Submodule.mem_top))
  have hρ : Measurable fun x : ℝ => ((Real.exp (-x / 2) : ℝ) : ℂ) := by fun_prop
  obtain ⟨h, -⟩ := functionalCalculus_integral_apply_comm hA hρ hγ hχ
  refine ⟨h, ?_⟩
  rw [key χ h]
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (hdense χ)
  refine isClosed_closure.mem_of_tendsto
    ((((γ[hA, b]).continuous.prodMk B.continuous).tendsto χ).comp hlim)
    (Eventually.of_forall fun k => ?_)
  obtain ⟨hk, hmem⟩ := gaussianDamping_mem_closure_graph hA hD hinv hb (hu k)
  rwa [key _ hk] at hmem

/-- For `χ ∈ Dom(e^{-A/2})`, `γ_n(A)χ → χ` and `e^{-A/2}γ_n(A)χ → e^{-A/2}χ` as `n → ∞`.

Blueprint: lmm:gaussian-average-converges -/
theorem tendsto_gaussianDamping_apply (hA : IsSelfAdjoint A) {χ : H}
    (hχ : χ ∈ ρ[hA].domain) :
    Tendsto (fun n : ℕ => γ[hA, (n : ℝ)] χ) atTop (𝓝 χ) ∧
      ∃ h : ∀ n : ℕ, γ[hA, (n : ℝ)] χ ∈ ρ[hA].domain,
        Tendsto (fun n : ℕ => ρ[hA] ⟨_, h n⟩) atTop (𝓝 (ρ[hA] ⟨χ, hχ⟩)) := by
  set μ := spectralMeasure hA
  have hle : ∀ (n : ℕ) (x : ℝ), ‖((gaussianDamping n x : ℝ) : ℂ)‖ ≤ ‖(1 : ℝ → ℂ) x‖ :=
    fun n x => by
      rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ gaussianDamping n x from
        (Real.exp_pos _).le), Pi.one_apply, norm_one]
      exact Real.exp_le_one_iff.2
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg x)) (by positivity))
  have hγ : ∀ n : ℕ, (fun x : ℝ => ((gaussianDamping n x : ℝ) : ℂ)) ∈ BddMeasurable ℝ :=
    fun n => ⟨by unfold gaussianDamping; fun_prop, 1, fun x => by simpa using hle n x⟩
  have h1 : (1 : ℝ → ℂ) ∈ BddMeasurable ℝ := ⟨measurable_const, 1, fun x => by simp⟩
  have conv : ∀ φ : H, Tendsto (fun n : ℕ => γ[hA, (n : ℝ)] φ) atTop (𝓝 φ) := fun φ => by
    have hφ : φ ∈ integralDomain μ 1 := by
      rw [integralDomain_eq_top_of_bddMeasurable μ h1]; trivial
    have hlim : ∀ x : ℝ, Tendsto (fun n : ℕ => ((gaussianDamping n x : ℝ) : ℂ)) atTop
        (𝓝 ((1 : ℝ → ℂ) x)) := fun x => by
      have := (Complex.continuous_ofReal.tendsto 1).comp
        (gaussianDamping_bounds_tendsto one_pos x).2
      rw [Complex.ofReal_one] at this
      exact this
    have := tendsto_integral_apply_of_dominated μ (h := 1) measurable_const ⟨φ, hφ⟩ hγ hlim hle
    obtain ⟨-, hext⟩ := LinearPMap.ext_iff.mp (pmapIntegral_of_bddMeasurable μ h1)
    have e : pmapIntegral μ 1 ⟨φ, hφ⟩ = φ := (@hext φ hφ Submodule.mem_top).trans
      (by simp [ProjectionValuedMeasure.integral_one])
    convert this using 2
    exact e.symm
  have hρ : Measurable fun x : ℝ => ((Real.exp (-x / 2) : ℝ) : ℂ) := by fun_prop
  have comm := fun n => functionalCalculus_integral_apply_comm hA hρ (hγ n) hχ
  exact ⟨conv χ, fun n => (comm n).1, (conv _).congr fun n => (comm n).2.symm⟩

/-- A dense subspace `D ⊆ Dom(e^{-A/2})` invariant under every `e^{itA}` is a core for
`e^{-A/2}`.

Blueprint: lmm:invariant-subspace-core -/
theorem hasCore_expHalf_of_invariant (hA : IsSelfAdjoint A) {D : Submodule ℂ H}
    (hD : D ≤ ρ[hA].domain) (hdense : Dense (D : Set H))
    (hinv : ∀ t : ℝ, ∀ η ∈ D, expUnitary hA t η ∈ D) :
    ρ[hA].HasCore D := by
  have hcl : ρ[hA].IsClosed :=
    (isSelfAdjoint_functionalCalculus_of_real hA (f := fun x : ℝ => Real.exp (-x / 2))
      (by fun_prop)).1.isClosed
  have hc := hcl.isClosable.leIsClosable
    (show ρ[hA].domRestrict D ≤ ρ[hA] from LinearPMap.domRestrict_le)
  refine ⟨hD, LinearPMap.eq_of_eq_graph ?_⟩
  rw [← hc.graph_closure_eq_closure_graph]
  refine le_antisymm (Submodule.topologicalClosure_minimal _
    (LinearPMap.le_graph_of_le LinearPMap.domRestrict_le) hcl) fun ⟨_, _⟩ hp => ?_
  obtain ⟨⟨χ, hχ⟩, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 hp
  obtain ⟨h1, h, h2⟩ := tendsto_gaussianDamping_apply hA hχ
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  refine isClosed_closure.mem_of_tendsto (h1.prodMk_nhds h2)
    ((eventually_ge_atTop 1).mono fun n hn => ?_)
  exact (gaussianDamping_mem_closure_graph_of_mem_domain hA hD hdense hinv
    (by exact_mod_cast hn) hχ).2

omit [CompleteSpace H] in
/-- If `Dom P = Dom Q` and `‖Pψ‖ = ‖Qψ‖` on the common domain, then
`⟪Pφ, Pψ⟫ = ⟪Qφ, Qψ⟫` there.

The hypothesis on the domains is the blueprint's; the norm hypothesis already supplies the
memberships.

Blueprint: lmm:equal-norms-equal-inner -/
@[nolint unusedArguments]
theorem inner_map_eq_of_norm_eq {P Q : H →ₗ.[ℂ] H} (hdom : P.domain = Q.domain)
    (hnorm : ∀ (ψ : H) (hψP : ψ ∈ P.domain) (hψQ : ψ ∈ Q.domain),
      ‖P ⟨ψ, hψP⟩‖ = ‖Q ⟨ψ, hψQ⟩‖)
    (φ ψ : H) (hφP : φ ∈ P.domain) (hφQ : φ ∈ Q.domain) (hψP : ψ ∈ P.domain)
    (hψQ : ψ ∈ Q.domain) :
    ⟪P ⟨φ, hφP⟩, P ⟨ψ, hψP⟩⟫_ℂ = ⟪Q ⟨φ, hφQ⟩, Q ⟨ψ, hψQ⟩⟫_ℂ := by
  have key : ∀ (x : P.domain) (y : Q.domain), (x : H) = y → ‖P x‖ = ‖Q y‖ := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ (rfl : x = y)
    exact hnorm x hx hy
  rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four, ← P.map_add, ← P.map_sub,
    ← P.map_smul, ← P.map_add, ← P.map_sub, ← Q.map_add, ← Q.map_sub, ← Q.map_smul,
    ← Q.map_add, ← Q.map_sub, key (⟨φ, hφP⟩ + ⟨ψ, hψP⟩) (⟨φ, hφQ⟩ + ⟨ψ, hψQ⟩) rfl,
    key (⟨φ, hφP⟩ - ⟨ψ, hψP⟩) (⟨φ, hφQ⟩ - ⟨ψ, hψQ⟩) rfl,
    key (⟨φ, hφP⟩ + (RCLike.I : ℂ) • ⟨ψ, hψP⟩) (⟨φ, hφQ⟩ + (RCLike.I : ℂ) • ⟨ψ, hψQ⟩) rfl,
    key (⟨φ, hφP⟩ - (RCLike.I : ℂ) • ⟨ψ, hψP⟩) (⟨φ, hφQ⟩ - (RCLike.I : ℂ) • ⟨ψ, hψQ⟩) rfl]

/-- For densely defined `P`, `Q` with `Dom P = Dom Q` and `‖Pψ‖ = ‖Qψ‖` there, `P†P = Q†Q`.

Blueprint: lmm:adjoint-product-equal-norms -/
theorem adjointMulSelf_eq_of_norm_eq {P Q : H →ₗ.[ℂ] H} (hP : HasDenseDomain P)
    (hQ : HasDenseDomain Q) (hdom : P.domain = Q.domain)
    (hnorm : ∀ (ψ : H) (hψP : ψ ∈ P.domain) (hψQ : ψ ∈ Q.domain),
      ‖P ⟨ψ, hψP⟩‖ = ‖Q ⟨ψ, hψQ⟩‖) :
    adjointMulSelf P = adjointMulSelf Q := by
  suffices h : ∀ P Q : H →ₗ.[ℂ] H, HasDenseDomain P → HasDenseDomain Q → P.domain = Q.domain →
      (∀ (ψ : H) (hψP : ψ ∈ P.domain) (hψQ : ψ ∈ Q.domain), ‖P ⟨ψ, hψP⟩‖ = ‖Q ⟨ψ, hψQ⟩‖) →
      adjointMulSelf P ≤ adjointMulSelf Q from
    le_antisymm (h P Q hP hQ hdom hnorm)
      (h Q P hQ hP hdom.symm fun ψ hψQ hψP => (hnorm ψ hψP hψQ).symm)
  intro P Q hP hQ hdom hnorm
  refine LinearPMap.le_of_le_graph fun ⟨x, z⟩ h => ?_
  obtain ⟨w, hxw, hwz⟩ := (mem_graph_pmapMul_iff _ _ x z).mp h
  obtain ⟨⟨x, hxP⟩, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).mp hxw
  obtain ⟨⟨w, hw⟩, hw', rfl⟩ := (LinearPMap.mem_graph_iff _).mp hwz
  simp only at hw'
  subst hw'
  have hxQ : x ∈ Q.domain := hdom.le hxP
  have hinner : ∀ χ : Q.domain, ⟪Q ⟨x, hxQ⟩, Q χ⟫_ℂ = ⟪P.adjoint ⟨_, hw⟩, (χ : H)⟫_ℂ := fun χ => by
    rw [← inner_map_eq_of_norm_eq hdom hnorm x χ hxP hxQ (hdom.ge χ.property) χ.property]
    exact (LinearPMap.adjoint_isFormalAdjoint hP ⟨_, hw⟩ ⟨χ, hdom.ge χ.property⟩).symm
  have hQx := (mem_adjoint_domain_iff_exists hQ _).mpr ⟨_, hinner⟩
  refine (mem_graph_pmapMul_iff _ _ x _).mpr ⟨Q ⟨x, hxQ⟩, ?_, ?_⟩
  · exact (LinearPMap.mem_graph_iff _).mpr ⟨⟨x, hxQ⟩, rfl, rfl⟩
  · exact (LinearPMap.mem_graph_iff _).mpr
      ⟨⟨_, hQx⟩, rfl, adjoint_apply_eq_of_forall_inner hQ hQx hinner⟩

/-- Positive self-adjoint operators `P`, `Q` with a common core `D` on which
`‖Pξ‖ = ‖Qξ‖` are equal.

Blueprint: lmm:positive-equal-on-core -/
theorem eq_of_hasCore_norm_eq {P Q : H →ₗ.[ℂ] H} (hPsa : IsSelfAdjoint P) (hPpos : IsPositive P)
    (hQsa : IsSelfAdjoint Q) (hQpos : IsPositive Q) {D : Submodule ℂ H} (hDP : P.HasCore D)
    (hDQ : Q.HasCore D)
    (hnorm : ∀ (ξ : H) (hξP : ξ ∈ P.domain) (hξQ : ξ ∈ Q.domain), ξ ∈ D →
      ‖P ⟨ξ, hξP⟩‖ = ‖Q ⟨ξ, hξQ⟩‖) :
    P = Q := by
  obtain ⟨hdom, hnorm'⟩ := domain_eq_of_hasCore_norm_eq hPsa.isClosed hQsa.isClosed hDP hDQ hnorm
  have h := adjointMulSelf_eq_of_norm_eq hPsa.dense_domain hQsa.dense_domain hdom hnorm'
  rw [adjointMulSelf, adjointMulSelf, LinearPMap.isSelfAdjoint_def.mp hPsa,
    LinearPMap.isSelfAdjoint_def.mp hQsa] at h
  obtain ⟨hPP, e1⟩ := sqrt_pmapMul_self hPsa hPpos
  obtain ⟨hQQ, e2⟩ := sqrt_pmapMul_self hQsa hQpos
  rw [← e1, ← e2]
  congr 1

/-- `e^{itA} = (f_t ∘ ℓ₂)(e^{-A/2})` for `f_t(λ) = e^{itλ}` and `ℓ₂(λ) = -2 log λ`.

Blueprint: lmm:exp-group-via-exp-half -/
theorem expUnitary_eq_functionalCalculus_expHalf (hA : IsSelfAdjoint A)
    (hX : IsSelfAdjoint ρ[hA]) (t : ℝ) :
    (expUnitary hA t).toLinearIsometry.toLinearMap.toPMap ⊤ =
      functionalCalculus hX (expFun t ∘ fun y : ℝ => -2 * Real.log y) := by
  obtain ⟨_, _, hc⟩ := functionalCalculus_functionalCalculus hA
    (f := fun x : ℝ => Real.exp (-x / 2)) (by fun_prop)
  refine (functionalCalculus_expFun hA t).symm.trans
    (Eq.trans ?_ (hc _ ((expFun_mem_bddMeasurable t).1.comp (by fun_prop))).symm)
  congr 1
  funext x
  simp [Real.log_exp]
  ring_nf

end Spectral.Unbounded

namespace Modular

open Hilbert6.Spectral.Unbounded Hilbert6.Spectral.Stone

/-! ### The unitary implementation of a KMS flow -/

/-- A KMS flow is isometric on `MΩ`: `‖α_t(x)Ω‖ = ‖xΩ‖`.

Blueprint: lmm:kms-vector-isometry -/
theorem norm_apply_vector_eq_of_isKMSState {M : Set (H →L[ℂ] H)} {Ω : H} (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1))
    (t : ℝ) (x : modularAlgebra M) :
    ‖((α t x : modularAlgebra M) : H →L[ℂ] H) Ω‖ = ‖(x : H →L[ℂ] H) Ω‖ := by
  have q : ∀ y : modularAlgebra M, (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1
      (star y * y) : ℂ) = ((‖(y : H →L[ℂ] H) Ω‖ ^ 2 : ℝ) : ℂ) := fun y => by
    rw [Hilbert6.GNS.vectorState_apply]
    change ⟪Ω, star (y : H →L[ℂ] H) ((y : H →L[ℂ] H) Ω)⟫_ℂ = _
    rw [ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have h := hKMS.invariant_of_pos hα one_pos (star x * x) t
  rw [map_mul, map_star, q, q] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (Complex.ofReal_injective h)

/-- For every `t` there is a unique unitary `V(t)` with `V(t) xΩ = α_t(x) Ω` for every `x ∈ M`.

Blueprint: lmm:kms-unitary-implementation -/
theorem existsUnique_kmsUnitary {M : Set (H →L[ℂ] H)} {Ω : H} (hM : IsVonNeumannSet M)
    (hΩ : IsCyclicSeparatingVector M Ω) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1))
    (t : ℝ) :
    ∃! V : H ≃ₗᵢ[ℂ] H, ∀ x : modularAlgebra M,
      V ((x : H →L[ℂ] H) Ω) = ((α t x : modularAlgebra M) : H →L[ℂ] H) Ω := by
  let e : modularAlgebra M →ₗ[ℂ] H :=
    { toFun := fun x => (x : H →L[ℂ] H) Ω
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hd : DenseRange e := by
    have := hΩ.1; rwa [← coe_modularAlgebra hM, Set.image_eq_range] at this
  refine ⟨(α t).toAlgEquiv.toLinearEquiv.extendOfIsometry e e hd hd
    (norm_apply_vector_eq_of_isKMSState hΩ1 hα hKMS t),
    LinearEquiv.extendOfIsometry_eq _ _ _ hd hd _, fun W hW => ?_⟩
  refine LinearIsometryEquiv.ext fun ψ => congrFun (Continuous.ext_on hd W.continuous
    (LinearIsometryEquiv.continuous _) ?_) ψ
  rintro _ ⟨x, rfl⟩
  exact (hW x).trans ((α t).toAlgEquiv.toLinearEquiv.extendOfIsometry_eq e e hd hd _ x).symm

/-- The unitary `V(t)` implementing a KMS flow `α` on `MΩ`: the unique unitary with
`V(t) xΩ = α_t(x) Ω` for `x ∈ M` (`existsUnique_kmsUnitary`).

Blueprint: lmm:kms-unitary-implementation -/
noncomputable def kmsUnitaryGroup {M : Set (H →L[ℂ] H)} {Ω : H} (hM : IsVonNeumannSet M)
    (hΩ : IsCyclicSeparatingVector M Ω) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1))
    (t : ℝ) : H ≃ₗᵢ[ℂ] H :=
  (existsUnique_kmsUnitary hM hΩ hΩ1 hα hKMS t).exists.choose

/-- `V(t) xΩ = α_t(x) Ω` for `x ∈ M`.

Blueprint: lmm:kms-unitary-implementation -/
theorem kmsUnitaryGroup_apply_mul_vector {M : Set (H →L[ℂ] H)} {Ω : H} (hM : IsVonNeumannSet M)
    (hΩ : IsCyclicSeparatingVector M Ω) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1))
    (t : ℝ) (x : modularAlgebra M) :
    kmsUnitaryGroup hM hΩ hΩ1 hα hKMS t ((x : H →L[ℂ] H) Ω) =
      ((α t x : modularAlgebra M) : H →L[ℂ] H) Ω :=
  (existsUnique_kmsUnitary hM hΩ hΩ1 hα hKMS t).exists.choose_spec x

set_option hygiene false in
/-- `V(t)`, for the binders `hM hΩ hΩ1 hα hKMS` in scope. -/
local notation "V[" t "]" => kmsUnitaryGroup hM hΩ hΩ1 hα hKMS t

/-- `V(0) = 𝟙` and `V(s + t) = V(s) V(t)`.

Blueprint: lmm:kms-unitary-group -/
theorem isOneParameterUnitaryGroup_kmsUnitaryGroup {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1)) :
    IsOneParameterUnitaryGroup (kmsUnitaryGroup hM hΩ hΩ1 hα hKMS) := by
  have hV := kmsUnitaryGroup_apply_mul_vector hM hΩ hΩ1 hα hKMS
  refine ⟨fun ψ => ?_, fun s t ψ => ?_⟩
  · rw [(existsUnique_kmsUnitary hM hΩ hΩ1 hα hKMS 0).unique (hV 0)
      (y₂ := LinearIsometryEquiv.refl ℂ H) fun x => by simp [hα.1]]; rfl
  · rw [(existsUnique_kmsUnitary hM hΩ hΩ1 hα hKMS (s + t)).unique (hV (s + t))
      (y₂ := (V[t]).trans V[s]) fun x => by simp [hV, hα.2]]; rfl

/-- `V(t) Ω = Ω` for every `t`.

Blueprint: lmm:kms-unitary-fixes-omega -/
theorem kmsUnitaryGroup_apply_vector {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1))
    (t : ℝ) :
    V[t] Ω = Ω := by
  simpa using kmsUnitaryGroup_apply_mul_vector hM hΩ hΩ1 hα hKMS t 1

/-- `V(t) x = α_t(x) V(t)`, that is, `V(t) x V(t)* = α_t(x)`, for `x ∈ M`.

Blueprint: lmm:kms-unitary-covariance -/
theorem kmsUnitaryGroup_covariance {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1))
    (t : ℝ) (x : modularAlgebra M) :
    V[t].toLinearIsometry.toContinuousLinearMap ∘L (x : H →L[ℂ] H) =
        ((α t x : modularAlgebra M) : H →L[ℂ] H) ∘L V[t].toLinearIsometry.toContinuousLinearMap ∧
      V[t].toLinearIsometry.toContinuousLinearMap ∘L (x : H →L[ℂ] H) ∘L
          ContinuousLinearMap.adjoint V[t].toLinearIsometry.toContinuousLinearMap =
        ((α t x : modularAlgebra M) : H →L[ℂ] H) := by
  have hV := kmsUnitaryGroup_apply_mul_vector hM hΩ hΩ1 hα hKMS t
  have hd : DenseRange fun y : modularAlgebra M => (y : H →L[ℂ] H) Ω := by
    have := hΩ.1; rwa [← coe_modularAlgebra hM, Set.image_eq_range] at this
  have h1 : V[t].toLinearIsometry.toContinuousLinearMap ∘L (x : H →L[ℂ] H) =
      ((α t x : modularAlgebra M) : H →L[ℂ] H) ∘L V[t].toLinearIsometry.toContinuousLinearMap := by
    refine DFunLike.coe_injective (Continuous.ext_on hd (ContinuousLinearMap.continuous _)
      (ContinuousLinearMap.continuous _) ?_)
    rintro _ ⟨y, rfl⟩
    have := hV (x * y)
    rw [map_mul] at this
    simpa [hV] using this
  refine ⟨h1, ?_⟩
  ext ψ
  have hadj : ContinuousLinearMap.adjoint V[t].toLinearIsometry.toContinuousLinearMap ψ =
      V[t].symm ψ := DFunLike.congr_fun (LinearIsometryEquiv.adjoint_eq_symm V[t]) ψ
  simpa [hadj] using congrArg (fun T => T (V[t].symm ψ)) h1

/-- `t ↦ V(t)ψ` is continuous for every `ψ`.

Blueprint: lmm:kms-unitary-continuous -/
theorem isStronglyContinuous_kmsUnitaryGroup {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1)) :
    IsStronglyContinuous (kmsUnitaryGroup hM hΩ hΩ1 hα hKMS) := by
  have hd : DenseRange fun y : modularAlgebra M => (y : H →L[ℂ] H) Ω := by
    have := hΩ.1; rwa [← coe_modularAlgebra hM, Set.image_eq_range] at this
  refine strongContinuous_of_weak _ hd ?_
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  obtain ⟨F, hF, -, -, hFt, -⟩ := hKMS (star a) b
  refine (hF.comp_continuous Complex.continuous_ofReal fun t => by
    simp [Hilbert6.AQFT.kmsStrip]).congr fun t => ?_
  simp only [Function.comp_apply, hFt, kmsUnitaryGroup_apply_mul_vector,
    Hilbert6.GNS.vectorState_apply]
  change ⟪Ω, star (a : H →L[ℂ] H) (((α t b : modularAlgebra M) : H →L[ℂ] H) Ω)⟫_ℂ = _
  rw [ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

/-- There is a self-adjoint `K` with `V(t) = e^{itK}` for every `t`.

Blueprint: lmm:kms-generator -/
theorem exists_kmsUnitaryGroup_eq_expUnitary {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1)) :
    ∃ (K : H →ₗ.[ℂ] H) (hK : IsSelfAdjoint K), ∀ t : ℝ, V[t] = expUnitary hK t := by
  obtain ⟨hK, -, hU, -⟩ := stone (isOneParameterUnitaryGroup_kmsUnitaryGroup hM hΩ hΩ1 hα hKMS)
    (isStronglyContinuous_kmsUnitaryGroup hM hΩ hΩ1 hα hKMS)
  exact ⟨_, hK, hU⟩

/-! ### The norm identity and the cores -/

/-- Let `V(t) = e^{itK}`, `b ∈ M` and `ψ = bΩ`. If `F(t) = ω_Ω(b* α_t(b))` for real `t` (the
lower boundary condition of a KMS function of `(b*, b)`), then
`F(t) = ∫ e^{itλ} dμ^K_ψ(λ)` for real `t`.

Blueprint: lmm:kms-correlation-spectral -/
theorem kmsFunction_eq_integral_spectralMeasure {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1))
    {K : H →ₗ.[ℂ] H} (hK : IsSelfAdjoint K) (hVK : ∀ t : ℝ, V[t] = expUnitary hK t)
    (b : modularAlgebra M) {F : ℂ → ℂ}
    (hF : ∀ t : ℝ, F (t : ℂ) =
      (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1 (star b * α t b) : ℂ))
    (t : ℝ) :
    F (t : ℂ) =
      ∫ x, Complex.exp (Complex.I * t * x) ∂(spectralMeasure hK).assoc ((b : H →L[ℂ] H) Ω) := by
  rw [hF t, Hilbert6.GNS.vectorState_apply]
  change ⟪Ω, star (b : H →L[ℂ] H) (((α t b : modularAlgebra M) : H →L[ℂ] H) Ω)⟫_ℂ = _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← kmsUnitaryGroup_apply_mul_vector hM hΩ hΩ1 hα hKMS, hVK, expUnitary_apply,
    Spectral.ProjectionValuedMeasure.inner_integral _ (expFun_mem_bddMeasurable t)]
  simp only [expFun]
  congr 1; ext x; push_cast; ring_nf

/-- Let `b ∈ M`. If `F(t + i) = ω_Ω(α_t(b) b*)` for real `t` (the upper boundary condition of a
KMS function of `(b*, b)`), then `F(i) = ‖b*Ω‖²`.

Blueprint: lmm:kms-correlation-upper -/
theorem kmsFunction_I_eq_norm_sq {M : Set (H →L[ℂ] H)} {Ω : H} (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (b : modularAlgebra M) {F : ℂ → ℂ}
    (hF : ∀ t : ℝ, F ((t : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) =
      (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1 (α t b * star b) : ℂ)) :
    F Complex.I = ((‖((star b : modularAlgebra M) : H →L[ℂ] H) Ω‖ ^ 2 : ℝ) : ℂ) := by
  have h := hF 0
  rw [hα.1, Complex.ofReal_zero, zero_add, Complex.ofReal_one, one_mul,
    Hilbert6.GNS.vectorState_apply] at h
  rw [h]
  change ⟪Ω, (b : H →L[ℂ] H) (star (b : H →L[ℂ] H) Ω)⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    inner_self_eq_norm_sq_to_K]
  push_cast; rfl

/-- Let `V(t) = e^{itK}`. For `b ∈ M`, `bΩ ∈ Dom(e^{-K/2}) ∩ Dom(Δ^{1/2})` and
`‖e^{-K/2} bΩ‖ = ‖Δ^{1/2} bΩ‖`.

Blueprint: lmm:kms-norm-identity -/
theorem norm_expHalf_eq_norm_modularOperatorSqrt {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1))
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x)
    {K : H →ₗ.[ℂ] H} (hK : IsSelfAdjoint K) (hVK : ∀ t : ℝ, V[t] = expUnitary hK t)
    (b : modularAlgebra M) :
    ∃ (h₁ : (b : H →L[ℂ] H) Ω ∈ ρ[hK].domain)
      (h₂ : (b : H →L[ℂ] H) Ω ∈ (modularOperatorSqrt hM hΩ C hC).domain),
      ‖ρ[hK] ⟨_, h₁⟩‖ = ‖modularOperatorSqrt hM hΩ C hC ⟨_, h₂⟩‖ := by
  obtain ⟨F, hFc, hFd, ⟨B, hB⟩, hFt, hFu⟩ := hKMS (star b) b
  set μ := (spectralMeasure hK).assoc ((b : H →L[ℂ] H) Ω)
  obtain ⟨hint, hFI⟩ := fourierStieltjes_strip μ one_pos (le_max_right B 0) hFc hFd
    (fun z hz => (hB z hz).trans (le_max_left B 0))
    (kmsFunction_eq_integral_spectralMeasure hM hΩ hΩ1 hα hKMS hK hVK b hFt)
  rw [Complex.ofReal_one, one_mul, kmsFunction_I_eq_norm_sq hΩ1 hα b hFu] at hFI
  have hρ : Measurable fun x : ℝ => ((Real.exp (-x / 2) : ℝ) : ℂ) := by fun_prop
  have hsq : ∀ x : ℝ, ‖((Real.exp (-x / 2) : ℝ) : ℂ)‖ ^ 2 = Real.exp (-1 * x) := fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    ring_nf
  have h₁ : (b : H →L[ℂ] H) Ω ∈ ρ[hK].domain :=
    (memLp_two_iff_integrable_sq_norm hρ.aestronglyMeasurable).2 (by simpa only [hsq] using hint)
  obtain ⟨h₂, e⟩ := modularOperatorSqrt_apply_of_mem hM hΩ C hC
    ((coe_modularAlgebra hM).subset b.property)
  refine ⟨h₁, h₂, ?_⟩
  rw [e, LinearIsometryEquiv.norm_map]
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  refine (norm_sq_pmapIntegral (spectralMeasure hK) hρ ⟨_, h₁⟩).trans ?_
  simp only [hsq]
  exact (Complex.ofReal_injective hFI).symm

/-- `MΩ` is a core for `Δ^{1/2}`.

Blueprint: lmm:algebra-core-modular-sqrt -/
theorem hasCore_modularOperatorSqrt {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) :
    (modularOperatorSqrt hM hΩ C hC).HasCore (tomitaPreDomain M Ω) := by
  obtain ⟨hdom, hS⟩ := tomitaOperator_eq_modularConjugation_sqrt hM hΩ C hC
  have hD : tomitaPreDomain M Ω ≤ (modularOperatorSqrt hM hΩ C hC).domain := by
    rw [← hdom, ← linearizedTomitaPre_domain M Ω C]
    exact (linearizedTomitaPre M Ω C).le_closure.1
  have hcl : (modularOperatorSqrt hM hΩ C hC).IsClosed := (absoluteValue_closed _ _).2.2.1
  have hc := hcl.isClosable.leIsClosable (show (modularOperatorSqrt hM hΩ C hC).domRestrict
    (tomitaPreDomain M Ω) ≤ _ from LinearPMap.domRestrict_le)
  refine ⟨hD, LinearPMap.eq_of_eq_graph ?_⟩
  rw [← hc.graph_closure_eq_closure_graph]
  refine le_antisymm (Submodule.topologicalClosure_minimal _
    (LinearPMap.le_graph_of_le LinearPMap.domRestrict_le) hcl) fun ⟨_, _⟩ hp => ?_
  obtain ⟨⟨χ, hχ⟩, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 hp
  obtain ⟨x, hxM, h1, h2⟩ := tomitaOperator_exists_seq_tendsto hM hΩ C hC ⟨χ, hdom ▸ hχ⟩
  have hJ := ((modularConjugation hM hΩ C hC).continuous.tendsto _).comp h2
  rw [hS χ _ hχ, (modularConjugation_involution hM hΩ C hC).1] at hJ
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  refine isClosed_closure.mem_of_tendsto (h1.prodMk_nhds hJ)
    (Eventually.of_forall fun n => subset_closure ?_)
  obtain ⟨hn, e⟩ := modularOperatorSqrt_apply_of_mem hM hΩ C hC (hxM n)
  refine (LinearPMap.mem_graph_iff _).2
    ⟨⟨x n Ω, Submodule.mem_map_of_mem (Submodule.subset_span (hxM n)), hn⟩, rfl, ?_⟩
  exact (LinearPMap.domRestrict_apply rfl).trans e

/-- Let `V(t) = e^{itK}`. Then `MΩ` is a core for `e^{-K/2}`.

Blueprint: lmm:kms-algebra-core-generator -/
theorem hasCore_expHalf_kmsGenerator {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1))
    {K : H →ₗ.[ℂ] H} (hK : IsSelfAdjoint K) (hVK : ∀ t : ℝ, V[t] = expUnitary hK t) :
    ρ[hK].HasCore (tomitaPreDomain M Ω) := by
  have hrep : ∀ η ∈ tomitaPreDomain M Ω, ∃ b : modularAlgebra M, (b : H →L[ℂ] H) Ω = η := by
    intro η hη
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 hη
    exact ⟨⟨a, by simpa only [← SetLike.mem_coe, coe_modularAlgebra hM] using
      (span_eq_of_isVonNeumannSet hM).subset ha⟩, rfl⟩
  have hmem : ∀ b : modularAlgebra M, (b : H →L[ℂ] H) Ω ∈ tomitaPreDomain M Ω := fun b =>
    Submodule.mem_map_of_mem (Submodule.subset_span
      (by simpa only [← SetLike.mem_coe, coe_modularAlgebra hM] using b.property))
  refine hasCore_expHalf_of_invariant hK (fun η hη => ?_) (tomitaPre_dense_involutive hM hΩ).1
    fun t η hη => ?_
  · obtain ⟨b, rfl⟩ := hrep η hη
    obtain ⟨F, hFc, hFd, ⟨B, hB⟩, hFt, -⟩ := hKMS (star b) b
    obtain ⟨hint, -⟩ := fourierStieltjes_strip ((spectralMeasure hK).assoc ((b : H →L[ℂ] H) Ω))
      one_pos (le_max_right B 0) hFc hFd (fun z hz => (hB z hz).trans (le_max_left B 0))
      (kmsFunction_eq_integral_spectralMeasure hM hΩ hΩ1 hα hKMS hK hVK b hFt)
    have hsq : ∀ x : ℝ, ‖((Real.exp (-x / 2) : ℝ) : ℂ)‖ ^ 2 = Real.exp (-1 * x) := fun x => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_natCast_mul]
      ring_nf
    exact (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 (by simpa only [hsq] using hint)
  · obtain ⟨b, rfl⟩ := hrep η hη
    rw [← hVK, kmsUnitaryGroup_apply_mul_vector]
    exact hmem _

/-! ### The theorem -/

/-- Let `V(t) = e^{itK}`. Then `e^{-K/2} = Δ^{1/2}`, including equality of domains.

Blueprint: lmm:kms-exp-half-eq-modular-sqrt -/
theorem expHalf_eq_modularOperatorSqrt {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1))
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x)
    {K : H →ₗ.[ℂ] H} (hK : IsSelfAdjoint K) (hVK : ∀ t : ℝ, V[t] = expUnitary hK t) :
    ρ[hK] = modularOperatorSqrt hM hΩ C hC := by
  obtain ⟨hPpos, hPsa⟩ := isPositive_functionalCalculus_of_nonneg hK
    (f := fun x => Real.exp (-x / 2)) (by fun_prop) fun x => (Real.exp_pos _).le
  obtain ⟨hQpos, hQsa, -⟩ := absoluteValue_closed
    (linearizedTomita_closure_polar_hyps hM hΩ C hC).1
    (linearizedTomita_closure_polar_hyps hM hΩ C hC).2.1
  refine eq_of_hasCore_norm_eq hPsa hPpos hQsa hQpos
    (hasCore_expHalf_kmsGenerator hM hΩ hΩ1 hα hKMS hK hVK)
    (hasCore_modularOperatorSqrt hM hΩ C hC) fun ξ _ _ hξ => ?_
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 hξ
  obtain ⟨_, _, e⟩ := norm_expHalf_eq_norm_modularOperatorSqrt hM hΩ hΩ1 hα hKMS C hC hK hVK
    ⟨a, by simpa only [← SetLike.mem_coe, coe_modularAlgebra hM] using
      (span_eq_of_isVonNeumannSet hM).subset ha⟩
  exact e

/-- `(f_t ∘ ℓ₂)(Δ^{1/2}) = Δ^{-it}` for `f_t(λ) = e^{itλ}` and `ℓ₂(λ) = -2 log λ`.

Blueprint: lmm:modular-unitary-group-via-sqrt -/
theorem functionalCalculus_modularOperatorSqrt_eq_modularUnitaryGroup {M : Set (H →L[ℂ] H)}
    {Ω : H} (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hS : IsSelfAdjoint (modularOperatorSqrt hM hΩ C hC)) (t : ℝ) :
    functionalCalculus hS (expFun t ∘ fun y : ℝ => -2 * Real.log y) =
      (modularUnitaryGroup hM hΩ C hC (-t)).toLinearIsometry.toLinearMap.toPMap ⊤ := by
  obtain ⟨_, _, hc⟩ := functionalCalculus_functionalCalculus
    (modularOperator_isSelfAdjoint hM hΩ C hC) Real.continuous_sqrt.measurable
  obtain ⟨he, -, hU, -⟩ := modularUnitaryGroup_eq_functionalCalculus hM hΩ C hC (-t)
  have hmeas : Measurable (expFun t ∘ fun y : ℝ => -2 * Real.log y) :=
    (expFun_mem_bddMeasurable t).1.comp (by fun_prop)
  refine (hc _ hmeas).trans (Eq.trans ?_ hU)
  refine (modularOperator_functionalCalculus_congr_pos hM hΩ C hC
    (hmeas.comp Real.continuous_sqrt.measurable) he fun x hx => ?_).2
  simp only [Function.comp_apply, expFun, Real.log_sqrt hx.le]
  push_cast
  ring_nf

/-- The unitary group implementing a KMS flow is `V(t) = Δ^{-it}`.

Blueprint: lmm:kms-unitary-group-modular -/
theorem kmsUnitaryGroup_eq_modularUnitaryGroup {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1))
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x) (t : ℝ) :
    V[t] = modularUnitaryGroup hM hΩ C hC (-t) := by
  obtain ⟨K, hK, hVK⟩ := exists_kmsUnitaryGroup_eq_expUnitary hM hΩ hΩ1 hα hKMS
  have hX := (isPositive_functionalCalculus_of_nonneg hK (f := fun x => Real.exp (-x / 2))
    (by fun_prop) fun x => (Real.exp_pos _).le).2
  have fc : ∀ {P Q : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q), P = Q →
      ∀ g, functionalCalculus hP g = functionalCalculus hQ g := by
    rintro P Q hP hQ rfl g; rfl
  have e := (expUnitary_eq_functionalCalculus_expHalf hK hX t).trans
    ((fc hX (absoluteValue_closed _ _).2.1
      (expHalf_eq_modularOperatorSqrt hM hΩ hΩ1 hα hKMS C hC hK hVK) _).trans
      (functionalCalculus_modularOperatorSqrt_eq_modularUnitaryGroup hM hΩ C hC _ t))
  obtain ⟨-, hext⟩ := LinearPMap.ext_iff.mp e
  ext ψ
  rw [hVK]
  exact @hext ψ Submodule.mem_top Submodule.mem_top

/-- **Takesaki's uniqueness theorem.** For a von Neumann algebra `M` with a cyclic and
separating unit vector `Ω`, a one-parameter group `α` of `*`-automorphisms of the modular
algebra, not assumed continuous, for which `ω_Ω` is a KMS state at inverse temperature `1`, is
the reversed modular flow: `α_t = σ_{-t}` for every `t`.

Blueprint: thrm:takesaki-kms-uniqueness -/
theorem eq_modularAutomorphism_of_isKMSState {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : Hilbert6.AQFT.IsOneParameterAut α)
    (hKMS : Hilbert6.AQFT.IsKMSState α 1 (Hilbert6.GNS.vectorState (modularAlgebra M) Ω hΩ1)) :
    α = fun t => modularAutomorphism hM hΩ C hC (-t) := by
  funext t
  refine StarAlgEquiv.ext fun x => Subtype.ext ?_
  have h := (kmsUnitaryGroup_covariance hM hΩ hΩ1 hα hKMS t x).2
  rw [kmsUnitaryGroup_eq_modularUnitaryGroup hM hΩ hΩ1 hα hKMS C hC,
    ((modularUnitaryGroup_properties hM hΩ C hC).2.2 (-t)).1] at h
  rw [← h, coe_modularAutomorphism_apply]

end Modular

end Hilbert6
