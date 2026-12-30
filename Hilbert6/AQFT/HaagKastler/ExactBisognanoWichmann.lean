/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.AQFT.HaagKastler.BisognanoWichmann
import Hilbert6.Operators.Modular.Passive

/-!
# Exact Bisognano–Wichmann from passivity

For a covariant vacuum representation `(π, Ω, U)` with a unique vacuum (`HasUniqueVacuum`) that is
infinitesimally passive for the boosts of the right wedge (`HaagKastlerNet.IsWedgePassive`), the
modular unitary group of `(R(W_R), Ω)` is the boost group, `Δ_{W_R}^{it} = U(b(-2πt))`
(`HaagKastlerNet.IsCovariantVacuumRep.exactBisognanoWichmann`). Modular covariance is not assumed.

The proof applies the theorem of Pusz and Woronowicz to `(R(W_R), Ω, t ↦ U(b(t)))`; the unique
invariant vector of the boosts comes from the unique vacuum by a Mautner argument, the trivial
alternatives are excluded unless `H = ℂΩ`, Takesaki's uniqueness theorem identifies the modular
group with the boosts, and Borchers' theorem fixes the temperature `β = 2π`.

Conventions:
* `l₊ = (1, 1, 0, 0)`, `l₋ = (1, -1, 0, 0)` and `e₀ = (1, 0, 0, 0)` (local notation); `e_k` is
  `EuclideanSpace.single k 1`.
* For `a ∈ ℝ⁴`, `U(a)` is `U (translationSub a)`; `V_b(t) = U(b(t))` with `b = wedgeBoost`.
* `V T V⁻¹` for a unitary `V` and a bounded operator `T` is written `conj[V] T` (local notation).
* For the binders `N π U hΩ C hC` in scope, `ΔR[t]` is the unitary `Δ_{W_R}^{it}` and `Δ[t]` the
  same operator as a bounded operator. For the binders `N π h` in scope, `αb` is the flow
  `α^b_t = Ad U(b(t))` on the modular algebra of `R(W_R)`; with `hΩ1` in scope, `ωΩ` is the vector
  state of `Ω` on that algebra.
* The blueprint assumes `π` weakly additive in the von Neumann sense. It enters only through the
  standardness proof `hΩ` of `(R(W_R), Ω)`, which
  `IsCovariantVacuumRep.wedge_isCyclicSeparatingVector` supplies, as in
  `Hilbert6.AQFT.HaagKastler.BisognanoWichmann`.
-/

open scoped InnerProductSpace

/-- The conjugate `V a V⁻¹` of a bounded operator `a` by a unitary `V`. -/
local notation "conj[" V "] " a =>
  ContinuousLinearMap.comp (LinearIsometry.toContinuousLinearMap
    (LinearIsometryEquiv.toLinearIsometry V))
    (ContinuousLinearMap.comp a (LinearIsometry.toContinuousLinearMap
      (LinearIsometryEquiv.toLinearIsometry (LinearIsometryEquiv.symm V))))

namespace Hilbert6

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Elementary lemmas -/

omit [CompleteSpace H] in
/-- A unitary `X` with `⟪ψ, Xψ⟫ = ‖ψ‖²` fixes `ψ`.

Blueprint: lmm:invariant-of-inner-eq-norm -/
theorem eq_of_inner_apply_eq_norm_sq (X : H ≃ₗᵢ[ℂ] H) {ψ : H}
    (h : ⟪ψ, X ψ⟫_ℂ = ((‖ψ‖ ^ 2 : ℝ) : ℂ)) : X ψ = ψ := by
  have h1 : ‖X ψ - ψ‖ ^ 2 = 0 := by
    rw [@norm_sub_sq ℂ, ← inner_conj_symm, h, X.norm_map]
    simp only [Complex.conj_ofReal, RCLike.re_to_complex, Complex.ofReal_re]
    ring
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))

/-- A function `f : ℝ → X` into a Hausdorff space, continuous at `0`, with `f(a) = f(eˢa)` for
every `s`, satisfies `f(a) = f(0)`.

Blueprint: lmm:dilation-invariant-limit -/
theorem apply_eq_apply_zero_of_dilation_invariant {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : ℝ → X} (hf : ContinuousAt f 0) {a : ℝ} (ha : ∀ s : ℝ, f a = f (Real.exp s * a)) :
    f a = f 0 := by
  have h1 : Filter.Tendsto (fun s => f (Real.exp s * a)) Filter.atBot (nhds (f 0)) :=
    hf.tendsto.comp (by simpa using Real.tendsto_exp_atBot.mul_const a)
  exact tendsto_nhds_unique tendsto_const_nhds
    ((Filter.tendsto_congr fun s => (ha s).symm).1 h1)

/-- **Gluing across the real axis.** Let `F, G : ℂ → ℂ` be continuous and bounded on the closed
upper half-plane and holomorphic on the open one, with `F(t) = G(-t)` for real `t`. Then
`H(w) = F(w)` for `Im w ≥ 0`, `H(w) = G(-w)` for `Im w < 0`, is entire and bounded.

Blueprint: lmm:half-plane-glue-entire -/
theorem differentiable_bounded_halfPlaneGlue {F G : ℂ → ℂ}
    (hFc : ContinuousOn F {w | 0 ≤ w.im}) (hFd : DifferentiableOn ℂ F {w | 0 < w.im})
    (hFb : ∃ B : ℝ, ∀ w : ℂ, 0 ≤ w.im → ‖F w‖ ≤ B)
    (hGc : ContinuousOn G {w | 0 ≤ w.im}) (hGd : DifferentiableOn ℂ G {w | 0 < w.im})
    (hGb : ∃ B : ℝ, ∀ w : ℂ, 0 ≤ w.im → ‖G w‖ ≤ B)
    (hFG : ∀ t : ℝ, F t = G (-t)) :
    Differentiable ℂ (fun w : ℂ => if 0 ≤ w.im then F w else G (-w)) ∧
      ∃ B : ℝ, ∀ w : ℂ, ‖if 0 ≤ w.im then F w else G (-w)‖ ≤ B := by
  have hc : Continuous (fun w : ℂ => if 0 ≤ w.im then F w else G (-w)) :=
    continuous_if_le continuous_const Complex.continuous_im hFc
      (hGc.comp continuous_neg.continuousOn fun w (hw : w.im ≤ 0) => by simpa using hw)
      fun w hw => by
        rw [show w = (w.re : ℂ) from Complex.ext rfl (by simp [← hw]), hFG]
  refine ⟨?_, ?_⟩
  · rw [← differentiableOn_univ]
    refine differentiableOn_of_continuousOn_off_horizontal_line isOpen_univ 0 _
      hc.continuousOn fun z hz => DifferentiableAt.differentiableWithinAt ?_
    rcases (show z.im ≠ 0 from hz.2).lt_or_gt with h | h
    · refine DifferentiableAt.congr_of_eventuallyEq ((hGd.differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
          (show -z ∈ {w : ℂ | 0 < w.im} by simp [h]))).comp z
          (differentiableAt_id.neg : DifferentiableAt ℂ (fun w : ℂ => -w) z)) ?_
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds h] with w hw
      simp [not_le.2 (show w.im < 0 from hw)]
    · refine DifferentiableAt.congr_of_eventuallyEq (hFd.differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
          (show z ∈ {w : ℂ | 0 < w.im} from h))) ?_
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        (show z ∈ {w : ℂ | 0 < w.im} from h)] with w hw
      simp [(show 0 < w.im from hw).le]
  · obtain ⟨B₁, hB₁⟩ := hFb
    obtain ⟨B₂, hB₂⟩ := hGb
    refine ⟨max B₁ B₂, fun w => ?_⟩
    split_ifs with hw
    · exact (hB₁ w hw).trans (le_max_left _ _)
    · exact (hB₂ (-w) (by simp; linarith)).trans (le_max_right _ _)

/-- **A Liouville lemma for two half-planes.** Under the hypotheses of
`differentiable_bounded_halfPlaneGlue`, `F(t) = F(0)` for every real `t`.

Blueprint: lmm:half-plane-liouville -/
theorem halfPlane_liouville {F G : ℂ → ℂ}
    (hFc : ContinuousOn F {w | 0 ≤ w.im}) (hFd : DifferentiableOn ℂ F {w | 0 < w.im})
    (hFb : ∃ B : ℝ, ∀ w : ℂ, 0 ≤ w.im → ‖F w‖ ≤ B)
    (hGc : ContinuousOn G {w | 0 ≤ w.im}) (hGd : DifferentiableOn ℂ G {w | 0 < w.im})
    (hGb : ∃ B : ℝ, ∀ w : ℂ, 0 ≤ w.im → ‖G w‖ ≤ B)
    (hFG : ∀ t : ℝ, F t = G (-t)) (t : ℝ) :
    F t = F 0 := by
  obtain ⟨hd, B, hB⟩ := differentiable_bounded_halfPlaneGlue hFc hFd hFb hGc hGd hGb hFG
  simpa using hd.apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.2 ⟨B, by rintro _ ⟨w, rfl⟩; exact hB w⟩) (t : ℂ) 0

/-- **Reflected positive-energy orbits are trivial.** If `V₁` and `V₂` have positive energy and
`V₁(t)ψ = V₂(-t)ψ` for every `t`, then `V₁(t)ψ = ψ` for every `t`.

Blueprint: lmm:positive-energy-reflected-invariant -/
theorem AQFT.IsPositiveEnergy.apply_eq_self_of_apply_eq_apply_neg {V₁ V₂ : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (hV₁ : AQFT.IsPositiveEnergy V₁) (hV₂ : AQFT.IsPositiveEnergy V₂) {ψ : H}
    (h : ∀ t : ℝ, V₁ t ψ = V₂ (-t) ψ) (t : ℝ) : V₁ t ψ = ψ := by
  have key : ∀ V : ℝ → (H ≃ₗᵢ[ℂ] H), AQFT.IsPositiveEnergy V → ∃ F : ℂ → ℂ,
      ContinuousOn F {w | 0 ≤ w.im} ∧ DifferentiableOn ℂ F {w | 0 < w.im} ∧
      (∃ B : ℝ, ∀ w : ℂ, 0 ≤ w.im → ‖F w‖ ≤ B) ∧ ∀ t : ℝ, F t = ⟪ψ, V t ψ⟫_ℂ := by
    intro V hV
    have hop := AQFT.positiveEnergyExtension_operators hV
    refine ⟨fun w => ⟪ψ, (Spectral.Unbounded.spectralMeasure (Spectral.Stone.stone
      hV.isOneParameterUnitaryGroup hV.isStronglyContinuous).fst).integral
      (Set.indicator (Set.Ici (0 : ℝ)) fun x : ℝ =>
        Complex.exp (Complex.I * (w : ℂ) * (x : ℂ))) ψ⟫_ℂ,
      continuousOn_const.inner (AQFT.continuousOn_positiveEnergyExtension_apply hV ψ),
      fun w hw => ((innerSL ℂ ψ).differentiableAt.comp w
        ((AQFT.hasDerivAt_positiveEnergyExtension hV hw).differentiableAt.clm_apply
          (differentiableAt_const ψ))).differentiableWithinAt,
      ⟨‖ψ‖ * ‖ψ‖, fun w hw => (norm_inner_le_norm _ _).trans ?_⟩, fun t => by
        simp only [hop.2 t]; rfl⟩
    gcongr
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) ((hop.1 w hw).1)))
  obtain ⟨F₁, hF₁c, hF₁d, hF₁b, hF₁⟩ := key V₁ hV₁
  obtain ⟨F₂, hF₂c, hF₂d, hF₂b, hF₂⟩ := key V₂ hV₂
  have hL := halfPlane_liouville hF₁c hF₁d hF₁b hF₂c hF₂d hF₂b
    (fun t => by rw [hF₁, h, ← hF₂]; push_cast; rfl) t
  rw [hF₁, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, hF₁, hV₁.isOneParameterUnitaryGroup.map_zero,
    inner_self_eq_norm_sq_to_K] at hL
  exact eq_of_inner_apply_eq_norm_sq _ (by rw [hL]; push_cast; rfl)

namespace Modular

omit [CompleteSpace H] in
/-- An operator `X` in the commutant `M'` with `XΩ = Ω`, for `Ω` cyclic for `M`, is the identity.

Blueprint: lmm:commutant-fixing-vacuum-trivial -/
theorem eq_one_of_mem_centralizer_of_apply_eq {M : Set (H →L[ℂ] H)} {Ω : H}
    (hcyc : Dense ((fun a => a Ω) '' M)) {X : H →L[ℂ] H} (hX : X ∈ Set.centralizer M)
    (hXΩ : X Ω = Ω) : X = 1 := by
  refine DFunLike.coe_injective (Continuous.ext_on hcyc X.continuous continuous_id ?_)
  rintro _ ⟨a, ha, rfl⟩
  change (X * a) Ω = a Ω
  rw [← hX a ha]
  exact congrArg a hXΩ

end Modular

namespace AQFT
namespace HaagKastler

open Hilbert6.Modular
open Hilbert6.Spectral.Stone (IsOneParameterUnitaryGroup IsStronglyContinuous)

/-- The lightlike vector `l₊ = (1, 1, 0, 0)`. -/
local notation "l₊" => (!₂[1, 1, 0, 0] : SpacetimeModel)

/-- The lightlike vector `l₋ = (1, -1, 0, 0)`. -/
local notation "l₋" => (!₂[1, -1, 0, 0] : SpacetimeModel)

/-- The time direction `e₀ = (1, 0, 0, 0)`. -/
local notation "e₀" => (EuclideanSpace.single 0 (1 : ℝ) : SpacetimeModel)

/-- **Unique vacuum.** Every vector `ψ` with `U(translationSub a)ψ = ψ` for all `a ∈ ℝ⁴` is a
scalar multiple of `Ω`. It involves only `U` and `Ω`; it is not irreducibility of `π`.

Blueprint: def:unique-vacuum -/
def HasUniqueVacuum (U : InhomogeneousLorentzGroup → (H ≃ₗᵢ[ℂ] H)) (Ω : H) : Prop :=
  ∀ ψ : H, (∀ a : SpacetimeModel, U (translationSub a) ψ = ψ) → ∃ c : ℂ, ψ = c • Ω

namespace HaagKastlerNet

/-- **Wedge passivity.** `(π, Ω, U)` is passive for the right wedge if
`(R(W_R), Ω, t ↦ U(b(t)))` is infinitesimally passive: `⟪AΩ, K_b AΩ⟫ ≥ 0` for every self-adjoint
`A ∈ R(W_R)` smooth for the boost flow, with `K_b` the generator of `t ↦ U(b(t))`.

Blueprint: def:wedge-passivity -/
def IsWedgePassive (N : HaagKastlerNet) (π : N.quasilocal.carrier →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H)
    (U : InhomogeneousLorentzGroup → (H ≃ₗᵢ[ℂ] H)) : Prop :=
  IsInfinitesimallyPassive (N.regionVonNeumann π rightWedge) Ω fun t => U (wedgeBoost t)

variable {N : HaagKastlerNet} {π : N.quasilocal.carrier →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H}
  {U : InhomogeneousLorentzGroup → (H ≃ₗᵢ[ℂ] H)}

/-- The boosts preserve the right wedge algebra: `U(b(t)) R(W_R) U(b(t))⁻¹ = R(W_R)` for every
`t`.

Blueprint: lmm:boost-flow-setting -/
theorem IsCovariantVacuumRep.conj_image_wedgeBoost_rightWedge (h : N.IsCovariantVacuumRep π Ω U)
    (t : ℝ) :
    (fun a => conj[U (wedgeBoost t)] a) '' N.regionVonNeumann π rightWedge =
      N.regionVonNeumann π rightWedge := by
  rw [h.conj_image_regionVonNeumann, (wedgeBoost_smul_wedge t).1]

set_option hygiene false in
/-- `Δ_{W_R}^{it}` as a unitary, for the binders `N π hΩ C hC` in scope. -/
local notation "ΔR[" t "]" =>
  modularUnitaryGroup (N.regionVonNeumann_isVonNeumannSet π rightWedge).2 hΩ C hC t

set_option hygiene false in
/-- `Δ_{W_R}^{it}` as a bounded operator, for the binders `N π hΩ C hC` in scope. -/
local notation "Δ[" t "]" =>
  (modularUnitaryGroup (N.regionVonNeumann_isVonNeumannSet π rightWedge).2 hΩ C hC
    t).toLinearIsometry.toContinuousLinearMap

set_option hygiene false in
/-- The boost flow `α^b_t = Ad U(b(t))` on the modular algebra of `R(W_R)`, for the binders
`N π h` in scope. -/
local notation "αb" =>
  implementedFlow (N.regionVonNeumann_isVonNeumannSet π rightWedge).2
    h.conj_image_wedgeBoost_rightWedge

set_option hygiene false in
/-- The vector state `ω_Ω` on the modular algebra of `R(W_R)`, for the binders `N π hΩ1` in
scope. -/
local notation "ωΩ" =>
  GNS.vectorState (modularAlgebra (N.regionVonNeumann π rightWedge)) Ω hΩ1

/-- **The boosts as a flow on the wedge algebra.** `V_b(t) = U(b(t))` is a strongly continuous
one-parameter unitary group with `V_b(t) R(W_R) V_b(t)* = R(W_R)` and `V_b(t)Ω = Ω`, and `R(W_R)`
is a von Neumann algebra; if `Ω` is cyclic and separating for `R(W_R)` (which holds when `π` is
weakly additive in the von Neumann sense, `wedge_isCyclicSeparatingVector`), `(R(W_R), Ω, V_b)` is
in the setting of the passive-states chapter.

Blueprint: lmm:boost-flow-setting -/
theorem IsCovariantVacuumRep.boostFlow_setting (h : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω) :
    IsOneParameterUnitaryGroup (fun t => U (wedgeBoost t)) ∧
      IsStronglyContinuous (fun t => U (wedgeBoost t)) ∧
      (∀ t : ℝ, (fun a => conj[U (wedgeBoost t)] a) '' N.regionVonNeumann π rightWedge =
        N.regionVonNeumann π rightWedge) ∧
      (∀ t : ℝ, U (wedgeBoost t) Ω = Ω) ∧
      IsVonNeumannSet (N.regionVonNeumann π rightWedge) ∧
      IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω :=
  ⟨⟨fun ψ => by rw [wedgeBoost_groupLaw.1, h.map_one]; rfl, fun s t ψ => by
      rw [wedgeBoost_groupLaw.2 s t, h.map_mul]; rfl⟩,
    h.continuous_apply _ isContinuousOneParameterSubgroup_wedgeBoost,
    h.conj_image_wedgeBoost_rightWedge, fun t => h.invariant _,
    (N.regionVonNeumann_isVonNeumannSet π rightWedge).2, hΩ⟩

/-! ### Boost-invariant vectors -/

/-- **Lightlike correlations of a boost-invariant vector.** If `U(b(s))ψ = ψ` for all `s`, then
`⟪ψ, U(a l₊)ψ⟫ = ⟪ψ, U(e^{-s} a l₊)ψ⟫` and `⟪ψ, U(a l₋)ψ⟫ = ⟪ψ, U(eˢ a l₋)ψ⟫` for all real
`a`, `s`.

Blueprint: lmm:boost-invariant-lightlike-correlation -/
theorem IsCovariantVacuumRep.inner_lightlike_of_boost_invariant
    (h : N.IsCovariantVacuumRep π Ω U) {ψ : H} (hψ : ∀ s : ℝ, U (wedgeBoost s) ψ = ψ)
    (a s : ℝ) :
    ⟪ψ, U (translationSub (a • l₊)) ψ⟫_ℂ =
        ⟪ψ, U (translationSub ((Real.exp (-s) * a) • l₊)) ψ⟫_ℂ ∧
      ⟪ψ, U (translationSub (a • l₋)) ψ⟫_ℂ =
        ⟪ψ, U (translationSub ((Real.exp s * a) • l₋)) ψ⟫_ℂ := by
  have key : ∀ (r : ℝ) (x : SpacetimeModel), ⟪ψ, U (translationSub x) ψ⟫_ℂ =
      ⟪ψ, U (translationSub (boostMatrix r x)) ψ⟫_ℂ := fun r x => by
    rw [← h.translation_unitaries.2.2.2.2.2.2 r x ψ, (U _).symm_apply_eq.2 (hψ r).symm,
      ← LinearIsometryEquiv.inner_map_map (U (wedgeBoost r)), hψ r]
  refine ⟨(key (-s) _).trans ?_, (key (-s) _).trans ?_⟩
  · rw [map_smul, (boostMatrix_lightCone _).2.1, smul_smul, mul_comm]
  · rw [map_smul, (boostMatrix_lightCone _).2.2, smul_smul, mul_comm, neg_neg]

/-- **Mautner: boost-invariant vectors are lightlike-invariant.** If `U(b(s))ψ = ψ` for all `s`,
then `U(a l₊)ψ = U(a l₋)ψ = ψ` for every real `a`.

Blueprint: lmm:mautner-lightlike -/
theorem IsCovariantVacuumRep.lightlike_invariant_of_boost_invariant
    (h : N.IsCovariantVacuumRep π Ω U) {ψ : H} (hψ : ∀ s : ℝ, U (wedgeBoost s) ψ = ψ)
    (a : ℝ) :
    U (translationSub (a • l₊)) ψ = ψ ∧ U (translationSub (a • l₋)) ψ = ψ := by
  have key : ∀ l : SpacetimeModel, (∀ a s : ℝ, ⟪ψ, U (translationSub (a • l)) ψ⟫_ℂ =
      ⟪ψ, U (translationSub ((Real.exp s * a) • l)) ψ⟫_ℂ) → U (translationSub (a • l)) ψ = ψ :=
    fun l hl => eq_of_inner_apply_eq_norm_sq _ <|
      (apply_eq_apply_zero_of_dilation_invariant (continuous_const.inner (h.continuous_apply _
        (isContinuousOneParameterSubgroup_translationFlow l) ψ)).continuousAt (hl a)).trans
        (by
        rw [(isOneParameterSubgroup_translationFlow l).1, h.map_one]
        simp [inner_self_eq_norm_sq_to_K])
  exact ⟨key _ fun a s => by
    rw [← neg_neg s]; exact (h.inner_lightlike_of_boost_invariant hψ a (-s)).1,
    key _ fun a s => (h.inner_lightlike_of_boost_invariant hψ a s).2⟩

/-- **Transverse lightlike orbits of a time-invariant vector.** Let `n = e₀ + e_k` and
`m = e₀ - e_k`. If `U(t e₀)ψ = ψ` for all `t`, then `U(t n)ψ = U(-t m)ψ` for all `t`. The
blueprint takes `k ∈ {2, 3}`; the identity `t n = -t m + 2t e₀` holds for every `k`.

Blueprint: lmm:transverse-translation-reflection -/
theorem IsCovariantVacuumRep.transverse_translation_reflection
    (h : N.IsCovariantVacuumRep π Ω U) (k : Fin 4) {ψ : H}
    (hψ : ∀ t : ℝ, U (translationSub (t • e₀)) ψ = ψ) (t : ℝ) :
    U (translationSub (t • (e₀ + EuclideanSpace.single k (1 : ℝ)))) ψ =
      U (translationSub ((-t) • (e₀ - EuclideanSpace.single k (1 : ℝ)))) ψ := by
  rw [show t • (e₀ + EuclideanSpace.single k (1 : ℝ)) =
    (-t) • (e₀ - EuclideanSpace.single k (1 : ℝ)) + (2 * t) • e₀ by module,
    h.translation_unitaries.2.2.1, LinearIsometryEquiv.trans_apply, hψ]

/-- **Time-invariant vectors are invariant under transverse translations.** If `U(t e₀)ψ = ψ` for
all `t`, then `U(t e₂)ψ = U(t e₃)ψ = ψ` for all `t`.

Blueprint: lmm:time-invariant-transverse -/
theorem IsCovariantVacuumRep.transverse_invariant_of_time_invariant
    (h : N.IsCovariantVacuumRep π Ω U) {ψ : H}
    (hψ : ∀ t : ℝ, U (translationSub (t • e₀)) ψ = ψ) (t : ℝ) :
    U (translationSub (t • EuclideanSpace.single 2 (1 : ℝ))) ψ = ψ ∧
      U (translationSub (t • EuclideanSpace.single 3 (1 : ℝ))) ψ = ψ := by
  have key : ∀ k : Fin 4, k = 2 ∨ k = 3 →
      U (translationSub (t • EuclideanSpace.single k (1 : ℝ))) ψ = ψ := by
    intro k hk
    have hpe : ∀ c : ℝ, c ^ 2 = 1 → IsPositiveEnergy fun t : ℝ =>
        U (translationFlow (e₀ + c • EuclideanSpace.single k (1 : ℝ)) t) := fun c hc =>
      h.positiveEnergy _ (by rcases hk with rfl | rfl <;> simp [← sq, hc])
        (by rcases hk with rfl | rfl <;> simp)
        (fun h0 => by rcases hk with rfl | rfl <;> simpa using congrArg (· 0) h0)
    have h1 := (hpe 1 (by norm_num)).apply_eq_self_of_apply_eq_apply_neg (hpe (-1) (by norm_num))
      (ψ := ψ) (fun t => by
        simp only [translationFlow, one_smul, neg_one_smul, ← sub_eq_add_neg]
        exact h.transverse_translation_reflection k hψ t) t
    rw [show t • EuclideanSpace.single k (1 : ℝ) =
      t • (e₀ + (1 : ℝ) • EuclideanSpace.single k (1 : ℝ)) + (-t) • e₀ by module,
      h.translation_unitaries.2.2.1, LinearIsometryEquiv.trans_apply, hψ]
    exact h1
  exact ⟨key 2 (.inl rfl), key 3 (.inr rfl)⟩

/-- **Lightlike-invariant vectors are translation-invariant.** If `U(a l₊)ψ = U(a l₋)ψ = ψ` for
every real `a`, then `U(x)ψ = ψ` for every `x ∈ ℝ⁴`.

Blueprint: lmm:lightlike-invariant-translation-invariant -/
theorem IsCovariantVacuumRep.translation_invariant_of_lightlike_invariant
    (h : N.IsCovariantVacuumRep π Ω U) {ψ : H}
    (hψ : ∀ a : ℝ, U (translationSub (a • l₊)) ψ = ψ ∧ U (translationSub (a • l₋)) ψ = ψ)
    (x : SpacetimeModel) :
    U (translationSub x) ψ = ψ := by
  have hadd := h.translation_unitaries.2.2.1
  have he : ∀ t : ℝ, U (translationSub (t • e₀)) ψ = ψ := fun t => by
    rw [show t • e₀ = (t / 2) • l₊ + (t / 2) • l₋ by ext i; fin_cases i <;> simp,
      hadd, LinearIsometryEquiv.trans_apply, (hψ _).2, (hψ _).1]
  have htr := h.transverse_invariant_of_time_invariant he
  rw [h.translation_lightCone_factorisation x ψ, show (!₂[0, 0, x 2, x 3] : SpacetimeModel) =
    x 2 • EuclideanSpace.single 2 (1 : ℝ) + x 3 • EuclideanSpace.single 3 (1 : ℝ) by
      ext i; fin_cases i <;> simp,
    hadd, LinearIsometryEquiv.trans_apply, (htr _).2, (htr _).1, (hψ _).2, (hψ _).1]

/-- **The vacuum is the only boost-invariant vector.** With a unique vacuum, `Ω` is the unique
invariant vector of `t ↦ U(b(t))`.

Blueprint: lmm:boost-unique-invariant -/
theorem IsCovariantVacuumRep.isUniqueInvariantVector_wedgeBoost
    (h : N.IsCovariantVacuumRep π Ω U) (hvac : HasUniqueVacuum U Ω) :
    IsUniqueInvariantVector (fun t => U (wedgeBoost t)) Ω := fun ψ hψ =>
  hvac ψ (h.translation_invariant_of_lightlike_invariant
    (h.lightlike_invariant_of_boost_invariant hψ))

/-- **Trivial lightlike translations force `H = ℂΩ`.** With a unique vacuum, if
`U(t l₊) = U(t l₋) = 1` for all `t`, then every vector is a multiple of `Ω`.

Blueprint: lmm:trivial-lightlike-trivial-space -/
theorem IsCovariantVacuumRep.eq_smul_of_lightlike_trivial (h : N.IsCovariantVacuumRep π Ω U)
    (hvac : HasUniqueVacuum U Ω)
    (htriv : ∀ t : ℝ, U (translationSub (t • l₊)) = LinearIsometryEquiv.refl ℂ H ∧
      U (translationSub (t • l₋)) = LinearIsometryEquiv.refl ℂ H) (ψ : H) :
    ∃ c : ℂ, ψ = c • Ω :=
  hvac ψ (h.translation_invariant_of_lightlike_invariant fun a => by
    rw [(htriv a).1, (htriv a).2]; exact ⟨rfl, rfl⟩)

/-! ### The trivial case and the exclusion of traces -/

/-- **The trivial case `H = ℂΩ`.** If every vector is a multiple of `Ω`, then `U(g) = 1` for
every `g` and `Δ_{W_R}^{it} = 1` for every `t`; in particular `Δ_{W_R}^{it} = U(b(-2πt))`.

Blueprint: lmm:trivial-space-trivial-modular -/
theorem IsCovariantVacuumRep.trivial_of_eq_smul (h : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x) (htriv : ∀ ψ : H, ∃ c : ℂ, ψ = c • Ω) :
    (∀ g : InhomogeneousLorentzGroup, U g = LinearIsometryEquiv.refl ℂ H) ∧
      (∀ t : ℝ, ΔR[t] = LinearIsometryEquiv.refl ℂ H) ∧
      ∀ t : ℝ, ΔR[t] = U (wedgeBoost (-(2 * Real.pi * t))) := by
  have key : ∀ X : H ≃ₗᵢ[ℂ] H, X Ω = Ω → X = LinearIsometryEquiv.refl ℂ H := fun X hX => by
    ext ψ
    obtain ⟨c, rfl⟩ := htriv ψ
    simp [hX]
  have hU : ∀ g, U g = LinearIsometryEquiv.refl ℂ H := fun g => key _ (h.invariant g)
  have hΔ : ∀ t : ℝ, ΔR[t] = LinearIsometryEquiv.refl ℂ H := fun t =>
    key _ (modularUnitaryGroup_apply_self _ hΩ C hC t)
  exact ⟨hU, hΔ, fun t => by rw [hΔ, hU]⟩

/-- **A trivial modular group trivializes the lightlike translations.** If `Δ_{W_R}^{is} = 1` for
all `s`, then `U(t l₊) = U(t l₋) = 1` for all `t`.

Blueprint: lmm:trivial-modular-trivial-lightlike -/
theorem IsCovariantVacuumRep.lightlike_trivial_of_modular_trivial
    (h : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x)
    (htriv : ∀ s : ℝ, ΔR[s] = LinearIsometryEquiv.refl ℂ H) (t : ℝ) :
    U (translationSub (t • l₊)) = LinearIsometryEquiv.refl ℂ H ∧
      U (translationSub (t • l₋)) = LinearIsometryEquiv.refl ℂ H := by
  have key : ∀ l : SpacetimeModel, (∀ r : ℝ, ∀ ψ : H, U (translationSub (t • l)) ψ =
      U (translationSub ((Real.exp r * t) • l)) ψ) →
      U (translationSub (t • l)) = LinearIsometryEquiv.refl ℂ H := fun l hl => by
    ext ψ
    refine (apply_eq_apply_zero_of_dilation_invariant (f := fun c : ℝ =>
      U (translationSub (c • l)) ψ) (h.continuous_apply _
        (isContinuousOneParameterSubgroup_translationFlow l) ψ).continuousAt
        (fun r => hl r ψ)).trans ?_
    change U (translationFlow l 0) ψ = ψ
    rw [(isOneParameterSubgroup_translationFlow l).1, h.map_one]
    rfl
  have hΔ : ∀ s : ℝ, Δ[s] = ContinuousLinearMap.id ℂ H := fun s => by rw [htriv]; rfl
  have hp := (h.wedge_modular_plus hΩ C hC).1
  have hm := (h.wedge_modular_minus hΩ C hC).1
  simp only [hΔ, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] at hp hm
  refine ⟨key _ fun r ψ => ?_, key _ fun r ψ => ?_⟩
  · rw [show r = -(2 * Real.pi * -(r / (2 * Real.pi))) by field_simp]
    exact DFunLike.congr_fun (hp _ t) ψ
  · rw [show r = 2 * Real.pi * (r / (2 * Real.pi)) by field_simp]
    exact DFunLike.congr_fun (hm _ t) ψ

/-- **The vacuum is not KMS at `β = 0` for the boosts.** With a unique vacuum and `H ≠ ℂΩ`, the
vector state `ω_Ω` on the modular algebra of `R(W_R)` is not KMS at inverse temperature `0` for
the boost flow `α^b`.

The reference conjugation `C` does not enter the statement; the proof forms the modular objects
of `(R(W_R), Ω)` with it.

Blueprint: lmm:wedge-kms-zero-excluded -/
theorem IsCovariantVacuumRep.not_isKMSState_zero_wedgeBoost (h : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1) (hvac : HasUniqueVacuum U Ω)
    (hne : ¬∀ ψ : H, ∃ c : ℂ, ψ = c • Ω) :
    ¬IsKMSState αb 0 ωΩ := by
  intro hK
  have hU : IsOneParameterUnitaryGroup fun t => U (wedgeBoost t) :=
    ⟨fun ψ => by rw [wedgeBoost_groupLaw.1, h.map_one]; rfl, fun s t ψ => by
      rw [wedgeBoost_groupLaw.2 s t, h.map_mul]; rfl⟩
  have h0 := (isOneParameterAut_implementedFlow (N.regionVonNeumann_isVonNeumannSet π
    rightWedge).2 hU h.conj_image_wedgeBoost_rightWedge).1.1
  have htr : ∀ x y : modularAlgebra (N.regionVonNeumann π rightWedge), ωΩ (x * y) = ωΩ (y * x) :=
    fun x y => by
      obtain ⟨F, -, -, -, hlo, hhi⟩ := hK x y
      have e1 := hlo 0
      have e2 := hhi 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero, h0] at e1 e2
      exact_mod_cast e1.symm.trans e2
  exact hne (h.eq_smul_of_lightlike_trivial hvac (h.lightlike_trivial_of_modular_trivial hΩ C hC
    (modularOperatorSqrt_eq_id_of_vectorState_mul_comm _ hΩ C hC hΩ1 htr).2))

/-! ### From KMS to the boosts, and the temperature -/

/-- **Takesaki's uniqueness for the boosts.** If `β > 0` and `ω_Ω` is KMS at `β` for the boost
flow `α^b`, then `U(b(βt)) x U(b(βt))* = Δ^{-it} x Δ^{it}` for every `x ∈ R(W_R)` and real `t`.

Blueprint: lmm:wedge-kms-takesaki -/
theorem IsCovariantVacuumRep.conj_wedgeBoost_eq_of_isKMSState (h : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1) {β : ℝ} (hβ : 0 < β)
    (hKMS : IsKMSState αb β ωΩ) (t : ℝ) {x : H →L[ℂ] H}
    (hx : x ∈ N.regionVonNeumann π rightWedge) :
    (conj[U (wedgeBoost (β * t))] x) = Δ[-t] ∘L x ∘L Δ[t] := by
  have hU : IsOneParameterUnitaryGroup fun t => U (wedgeBoost t) :=
    ⟨fun ψ => by rw [wedgeBoost_groupLaw.1, h.map_one]; rfl, fun s t ψ => by
      rw [wedgeBoost_groupLaw.2 s t, h.map_mul]; rfl⟩
  have hM := (N.regionVonNeumann_isVonNeumannSet π rightWedge).2
  have hα := isOneParameterAut_implementedFlow hM hU h.conj_image_wedgeBoost_rightWedge
  have e := eq_modularAutomorphism_of_isKMSState hM hΩ C hC hΩ1 (hα.2 β)
    ((isKMSState_iff_comp_mul _ hβ).1 hKMS)
  have hxm : x ∈ modularAlgebra (N.regionVonNeumann π rightWedge) := by
    rw [← SetLike.mem_coe, coe_modularAlgebra hM]
    exact hx
  have := congrArg (fun f => ((f t ⟨x, hxm⟩ : modularAlgebra _) : H →L[ℂ] H)) e
  simpa [coe_modularAutomorphism_apply] using this

/-- **KMS for the boosts identifies the modular group.** If `β > 0` and `ω_Ω` is KMS at `β` for
the boost flow `α^b`, then `Δ_{W_R}^{it} = U(b(-βt))` for every `t`.

Blueprint: lmm:wedge-kms-boost -/
theorem IsCovariantVacuumRep.modularUnitaryGroup_eq_wedgeBoost_of_isKMSState
    (h : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1) {β : ℝ} (hβ : 0 < β)
    (hKMS : IsKMSState αb β ωΩ) (t : ℝ) :
    ΔR[t] = U (wedgeBoost (-(β * t))) := by
  have hU : IsOneParameterUnitaryGroup fun t => U (wedgeBoost t) :=
    ⟨fun ψ => by rw [wedgeBoost_groupLaw.1, h.map_one]; rfl, fun s t ψ => by
      rw [wedgeBoost_groupLaw.2 s t, h.map_mul]; rfl⟩
  set Δ := modularUnitaryGroup (N.regionVonNeumann_isVonNeumannSet π rightWedge).2 hΩ C hC
  set V := U (wedgeBoost (β * t))
  have hgrp := (modularUnitaryGroup_properties
    (N.regionVonNeumann_isVonNeumannSet π rightWedge).2 hΩ C hC).1
  have hX := eq_one_of_mem_centralizer_of_apply_eq hΩ.1
    (X := (Δ t).toLinearIsometry.toContinuousLinearMap ∘L V.toLinearIsometry.toContinuousLinearMap)
    (fun x hx => by
      ext ψ
      have e := DFunLike.congr_fun
        (h.conj_wedgeBoost_eq_of_isKMSState hΩ C hC hΩ1 hβ hKMS t hx) (V ψ)
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry] at e
      change V (x (V.symm (V ψ))) = Δ (-t) (x (Δ t (V ψ))) at e
      change x (Δ t (V ψ)) = Δ t (V (x ψ))
      rw [V.symm_apply_apply] at e
      rw [e, ← hgrp.map_add, add_neg_cancel, hgrp.map_zero])
    (by simp [V, Δ, h.invariant, modularUnitaryGroup_apply_self])
  ext ψ
  have e := DFunLike.congr_fun hX (V.symm ψ)
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply] at e
  change Δ t ψ = V.symm ψ at e
  rw [e, V.symm_apply_eq, ← hU.map_add, add_neg_cancel, hU.map_zero]

/-- **Translations trivial on an interval are trivial.** If `c₀ ≠ 0` and `U(c l) = 1` for every
`c` between `0` and `c₀`, then `U(c l) = 1` for every real `c`.

Blueprint: lmm:lightlike-trivial-of-interval -/
theorem IsCovariantVacuumRep.translation_eq_refl_of_uIcc (h : N.IsCovariantVacuumRep π Ω U)
    (l : SpacetimeModel) {c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    (hint : ∀ c ∈ Set.uIcc 0 c₀, U (translationSub (c • l)) = LinearIsometryEquiv.refl ℂ H)
    (c : ℝ) :
    U (translationSub (c • l)) = LinearIsometryEquiv.refl ℂ H := by
  let G : AddSubgroup ℝ :=
    { carrier := {c | U (translationSub (c • l)) = LinearIsometryEquiv.refl ℂ H}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, add_smul] at *
        rw [h.translation_unitaries.2.2.1, ha, hb]; rfl
      zero_mem' := by
        change U (translationSub ((0 : ℝ) • l)) = _
        rw [zero_smul]; exact h.translation_unitaries.2.1
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, neg_smul] at *
        rw [← h.translation_unitaries.2.2.2.1, ha]; rfl }
  have hc₀' := abs_pos.2 hc₀
  have hn : (G : Set ℝ) ∈ nhds (0 : ℝ) := by
    refine Filter.mem_of_superset (Icc_mem_nhds (neg_lt_zero.2 hc₀') hc₀') fun c hc => ?_
    have hc := abs_le.2 hc
    have key : c ∈ Set.uIcc 0 c₀ ∨ -c ∈ Set.uIcc 0 c₀ := by
      simp only [Set.mem_uIcc]
      rcases le_total 0 c with h1 | h1 <;> rcases le_total 0 c₀ with h2 | h2 <;>
        simp only [abs_of_nonneg, abs_of_nonpos, h1, h2] at hc <;>
        first
        | exact .inl (.inl ⟨h1, hc⟩) | exact .inl (.inr ⟨by linarith, h1⟩)
        | exact .inr (.inl ⟨by linarith, by linarith⟩)
        | exact .inr (.inr ⟨by linarith, by linarith⟩)
    rcases key with hk | hk
    · exact hint c hk
    · exact neg_neg c ▸ G.neg_mem (hint _ hk)
  have hG := (show IsClopen (G : Set ℝ) from ⟨G.isClosed_of_isOpen (G.isOpen_of_mem_nhds hn),
    G.isOpen_of_mem_nhds hn⟩).eq_univ ⟨0, G.zero_mem⟩
  exact (hG ▸ Set.mem_univ c : c ∈ (G : Set ℝ))

/-- **A wrong temperature trivializes the lightlike directions.** If `β ≠ 2π` and
`Δ_{W_R}^{it} = U(b(-βt))` for every `t`, then `U(c l₊) = U(c l₋) = 1` for every real `c`.

Blueprint: lmm:wedge-temperature-direction -/
theorem IsCovariantVacuumRep.lightlike_trivial_of_temperature_ne
    (h : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x) {β : ℝ} (hβ2 : β ≠ 2 * Real.pi)
    (hline : ∀ t : ℝ, ΔR[t] = U (wedgeBoost (-(β * t)))) (c : ℝ) :
    U (translationSub (c • l₊)) = LinearIsometryEquiv.refl ℂ H ∧
      U (translationSub (c • l₋)) = LinearIsometryEquiv.refl ℂ H := by
  have hb : ∀ (s : ℝ) (x : SpacetimeModel),
      U (translationSub (boostMatrix (-(2 * Real.pi * s)) x)) =
        U (translationSub (boostMatrix (-(β * s)) x)) := fun s x => by
    have hsymm := ((modularUnitaryGroup_properties
      (N.regionVonNeumann_isVonNeumannSet π rightWedge).2 hΩ C hC).2.2 s).2
    ext ψ
    refine (DFunLike.congr_fun (h.wedge_modularUnitaryGroup_translations hΩ C hC x s) ψ).symm.trans
      ?_
    change ΔR[s] (U (translationSub x) (ΔR[-s] ψ)) = _
    rw [← hsymm, hline]
    exact h.translation_unitaries.2.2.2.2.2.2 _ x ψ
  have key : ∀ (l : SpacetimeModel) (a b : ℝ), a ≠ b → (∀ s : ℝ,
      U (translationSub (Real.exp (a * s) • l)) = U (translationSub (Real.exp (b * s) • l))) →
      U (translationSub (c • l)) = LinearIsometryEquiv.refl ℂ H := by
    intro l a b hab hl
    have hf : Continuous fun s : ℝ => Real.exp (a * s) - Real.exp (b * s) := by fun_prop
    have h1 : Real.exp (a * 1) - Real.exp (b * 1) ≠ 0 := by
      rw [sub_ne_zero, mul_one, mul_one]
      exact fun e => hab (Real.exp_injective e)
    have h0 : Real.exp (a * 0) - Real.exp (b * 0) = 0 := by simp
    refine h.translation_eq_refl_of_uIcc l h1 (fun c' hc' => ?_) c
    obtain ⟨s, -, rfl⟩ := intermediate_value_uIcc hf.continuousOn
      (show c' ∈ Set.uIcc (Real.exp (a * 0) - Real.exp (b * 0))
        (Real.exp (a * 1) - Real.exp (b * 1)) by rwa [h0])
    rw [sub_smul, sub_eq_add_neg, h.translation_unitaries.2.2.1,
      ← h.translation_unitaries.2.2.2.1, hl]
    exact LinearIsometryEquiv.symm_trans_self _
  refine ⟨key _ (-(2 * Real.pi)) (-β) (fun e => hβ2 (by linarith)) fun s => ?_,
    key _ (2 * Real.pi) β (fun e => hβ2 e.symm) fun s => ?_⟩
  · simpa only [(boostMatrix_lightCone _).2.1, neg_mul] using hb s l₊
  · simpa only [(boostMatrix_lightCone _).2.2, neg_neg] using hb s l₋

/-- **The temperature is `β = 2π`.** With a unique vacuum and `H ≠ ℂΩ`, if
`Δ_{W_R}^{it} = U(b(-βt))` for every `t`, then `β = 2π`.

Blueprint: lmm:wedge-temperature -/
theorem IsCovariantVacuumRep.temperature_eq_two_pi (h : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x) (hvac : HasUniqueVacuum U Ω)
    (hne : ¬∀ ψ : H, ∃ c : ℂ, ψ = c • Ω) {β : ℝ}
    (hline : ∀ t : ℝ, ΔR[t] = U (wedgeBoost (-(β * t)))) :
    β = 2 * Real.pi := by
  by_contra hβ2
  exact hne (h.eq_smul_of_lightlike_trivial hvac (h.lightlike_trivial_of_temperature_ne hΩ C hC
    hβ2 hline))

/-- **Exact Bisognano–Wichmann from passivity.** For a covariant vacuum representation with
`‖Ω‖ = 1`, a unique vacuum, and passive for the right wedge, the modular unitary group of
`(R(W_R), Ω)` is `Δ_{W_R}^{it} = U(b(-2πt))` for every `t`, and `ω_Ω` is KMS at inverse
temperature `2π` for the boost flow `α^b`. The converse, that in any covariant vacuum
representation KMS at `2π` for `α^b` implies `Δ_{W_R}^{it} = U(b(-2πt))`, is
`IsCovariantVacuumRep.modularUnitaryGroup_eq_wedgeBoost_of_isKMSState` at `β = 2π`.

**Extension:** Kuckert's Proposition 6.1 assumes passivity of the vacuum for one wedge; here only
its second-order consequence (P) for the boosts of `W_R` is assumed (`IsWedgePassive`). That
passivity implies (P) is Pusz–Woronowicz's Theorem 2.1 and (3.1)–(3.4) in their norm-continuous
setting, which is not formalized.

Blueprint: thrm:exact-bw-passivity -/
theorem IsCovariantVacuumRep.exactBisognanoWichmann (h : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1) (hvac : HasUniqueVacuum U Ω)
    (hP : N.IsWedgePassive π Ω U) :
    (∀ t : ℝ, ΔR[t] = U (wedgeBoost (-(2 * Real.pi * t)))) ∧
      IsKMSState αb (2 * Real.pi) ωΩ := by
  have hM := (N.regionVonNeumann_isVonNeumannSet π rightWedge).2
  have hU : IsOneParameterUnitaryGroup fun t => U (wedgeBoost t) :=
    ⟨fun ψ => by rw [wedgeBoost_groupLaw.1, h.map_one]; rfl, fun s t ψ => by
      rw [wedgeBoost_groupLaw.2 s t, h.map_mul]; rfl⟩
  have hUc := h.continuous_apply _ isContinuousOneParameterSubgroup_wedgeBoost
  have hUΩ : ∀ t, U (wedgeBoost t) Ω = Ω := fun t => h.invariant _
  have huniq := h.isUniqueInvariantVector_wedgeBoost hvac
  have hline : ∀ t : ℝ, ΔR[t] = U (wedgeBoost (-(2 * Real.pi * t))) := by
    by_cases hne : ∀ ψ : H, ∃ c : ℂ, ψ = c • Ω
    · exact (h.trivial_of_eq_smul hΩ C hC hne).2.2
    rcases eq_refl_or_modularUnitaryGroup_eq_of_isInfinitesimallyPassive hM hΩ C hC hΩ1 hU hUc
      h.conj_image_wedgeBoost_rightWedge hUΩ hP huniq with h1 | ⟨β, hβ, hl⟩
    · exact absurd (fun ψ => huniq ψ fun t => by simp only [h1 t]; rfl) hne
    rcases hβ.eq_or_lt with rfl | hβ'
    · refine absurd (h.eq_smul_of_lightlike_trivial hvac
        (h.lightlike_trivial_of_modular_trivial hΩ C hC fun s => ?_)) hne
      rw [hl, zero_mul, neg_zero]
      exact LinearIsometryEquiv.ext hU.map_zero
    · intro t
      rw [hl, h.temperature_eq_two_pi hΩ C hC hvac hne hl]
  exact ⟨hline, isKMSState_implementedFlow_of_modularUnitaryGroup_eq hM hΩ C hC hΩ1 hU
    h.conj_image_wedgeBoost_rightWedge Real.two_pi_pos hline⟩

/-- **Passivity trivializes the wedge modular defect.** Under the hypotheses of
`IsCovariantVacuumRep.exactBisognanoWichmann`, for every antiunitary `C` with `C(Cφ) = φ`, the
wedge modular defect `Z(t) = Δ^{it} U(b(2πt))` formed with `C` is `1` for every `t`.

Blueprint: crllr:exact-bw-defect-trivial -/
theorem IsCovariantVacuumRep.wedgeModularDefect_eq_refl_of_isWedgePassive
    (h : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω) (hΩ1 : ‖Ω‖ = 1)
    (hvac : HasUniqueVacuum U Ω) (hP : N.IsWedgePassive π Ω U) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x, C (C x) = x) (t : ℝ) :
    N.wedgeModularDefect π U hΩ C hC t = LinearIsometryEquiv.refl ℂ H := by
  have hU : IsOneParameterUnitaryGroup fun t => U (wedgeBoost t) :=
    ⟨fun ψ => by rw [wedgeBoost_groupLaw.1, h.map_one]; rfl, fun s t ψ => by
      rw [wedgeBoost_groupLaw.2 s t, h.map_mul]; rfl⟩
  ext ψ
  change ΔR[t] (U (wedgeBoost (2 * Real.pi * t)) ψ) = ψ
  rw [(h.exactBisognanoWichmann hΩ C hC hΩ1 hvac hP).1 t, ← hU.map_add, neg_add_cancel,
    hU.map_zero]

end HaagKastlerNet

end HaagKastler
end AQFT
end Hilbert6
