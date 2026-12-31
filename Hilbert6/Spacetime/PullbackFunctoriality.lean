/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.Spacetime.Pullback

/-!
# Functoriality of the pullback and closure of the orientation hypothesis

This file proves that the pullback of a spacetime along a diffeomorphism is
functorial, `id^*M = M` and `(ψ₁ ∘ ψ₂)^*M = ψ₂^*(ψ₁^*M)`, and that an isometry
pulls a spacetime back to itself. It also proves that the two-sided orientation
hypothesis `PreservesFutureOrientationTwoSided` holds for the identity and is
closed under composites and inverses. These are the facts behind the groupoid
laws of relabellings (`sbsctn:relabellings`).

## Modelling notes

In a composite, `ψ₂ : Diffeo M M` is read as a diffeomorphism of the manifold of
`M.pullback ψ₁`, which is the manifold of `M`: `pullback` changes only the
metric field, so the two types `Diffeo M M` and
`Diffeo (M.pullback ψ₁) (M.pullback ψ₁)` are definitionally equal and `ψ₂` is
used at the second type without conversion, as in `pullbackDiffeo`.
-/

namespace Hilbert6

namespace Spacetime

open scoped Manifold ContDiff

/-! ### Functoriality of the pullback -/

/-- **Pullback of a metric along a composite**: (ψ₁ ∘ ψ₂)^*g = ψ₂^*(ψ₁^*g) pointwise, with ψ₂
read as a diffeomorphism of the manifold of ψ₁^*M.

Blueprint: lmm:pullback-metric-trans -/
theorem pullbackVal_trans (M : Spacetime) (ψ₁ ψ₂ : Diffeo M M) (x : M.Carrier)
    (v w : TangentSpace M.model x) :
    M.pullbackVal (ψ₂.trans ψ₁) x v w = (M.pullback ψ₁).pullbackVal ψ₂ x v w := by
  have h := mfderiv_comp_apply (I := M.model) (I' := M.model) (I'' := M.model)
    (f := (ψ₂ : M.Carrier → M.Carrier)) (g := (ψ₁ : M.Carrier → M.Carrier)) (x := x)
    (ψ₁.mdifferentiable (by simp) (ψ₂ x)) (ψ₂.mdifferentiable (by simp) x)
  rw [← Diffeomorph.coe_trans] at h
  rw [pullbackVal_apply, h v, h w]
  rfl

/-- **Spacetimes differing only in the metric**: two spacetimes with the manifold data of M and
metrics v₁, v₂ (each satisfying the metric conditions of a spacetime) are equal if and only if
the metrics agree pointwise.

The signature carries the four metric conditions for each metric because they are the
remaining fields of the two structures `{ M with val := vᵢ, … }` being compared.

Blueprint: lmm:spacetime-eq-of-val -/
theorem with_val_eq_with_val_iff (M : Spacetime)
    (v₁ v₂ : ∀ x : M.Carrier, TangentSpace M.model x →L[ℝ] TangentSpace M.model x →L[ℝ] ℝ)
    (hs₁ : ∀ (x : M.Carrier) (v w : TangentSpace M.model x), v₁ x v w = v₁ x w v)
    (hn₁ : ∀ (x : M.Carrier) (v : TangentSpace M.model x),
      (∀ w : TangentSpace M.model x, v₁ x v w = 0) → v = 0)
    (hl₁ : ∀ x : M.Carrier, LorentzianAt (fun v w : TangentSpace M.model x => v₁ x v w))
    (hc₁ : ContMDiff M.model
      (M.model.prod 𝓘(ℝ, SpacetimeModel →L[ℝ] SpacetimeModel →L[ℝ] ℝ)) ∞
      (fun x ↦ Bundle.TotalSpace.mk'
        (SpacetimeModel →L[ℝ] SpacetimeModel →L[ℝ] ℝ)
        (E := fun x ↦ TangentSpace M.model x →L[ℝ] TangentSpace M.model x →L[ℝ] ℝ)
        x (v₁ x)))
    (hs₂ : ∀ (x : M.Carrier) (v w : TangentSpace M.model x), v₂ x v w = v₂ x w v)
    (hn₂ : ∀ (x : M.Carrier) (v : TangentSpace M.model x),
      (∀ w : TangentSpace M.model x, v₂ x v w = 0) → v = 0)
    (hl₂ : ∀ x : M.Carrier, LorentzianAt (fun v w : TangentSpace M.model x => v₂ x v w))
    (hc₂ : ContMDiff M.model
      (M.model.prod 𝓘(ℝ, SpacetimeModel →L[ℝ] SpacetimeModel →L[ℝ] ℝ)) ∞
      (fun x ↦ Bundle.TotalSpace.mk'
        (SpacetimeModel →L[ℝ] SpacetimeModel →L[ℝ] ℝ)
        (E := fun x ↦ TangentSpace M.model x →L[ℝ] TangentSpace M.model x →L[ℝ] ℝ)
        x (v₂ x))) :
    ({ M with
        val := v₁, symm := hs₁, nondegenerate := hn₁, lorentzian := hl₁, contMDiff := hc₁ } :
        Spacetime) =
      ({ M with
        val := v₂, symm := hs₂, nondegenerate := hn₂, lorentzian := hl₂, contMDiff := hc₂ } :
        Spacetime) ↔
    ∀ (x : M.Carrier) (v w : TangentSpace M.model x), v₁ x v w = v₂ x v w := by
  constructor
  · intro h
    simp only [Spacetime.mk.injEq, heq_eq_eq, true_and] at h
    intro x v w
    rw [h]
  · intro h
    obtain rfl : v₁ = v₂ := funext fun x =>
      ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => h x v w
    rfl

/-- **An isometry pulls a spacetime back to itself**: if the diffeomorphism φ of M satisfies
g_{φ(x)}(dφ_x v, dφ_x w) = g_x(v, w), then φ^*M = M.

Blueprint: lmm:isometry-pullback-spacetime -/
theorem pullback_eq_self_of_preserves (M : Spacetime) (φ : Diffeo M M)
    (hφ : ∀ (x : M.Carrier) (v w : TangentSpace M.model x),
      M.val (φ x) (mfderiv M.model M.model φ x v) (mfderiv M.model M.model φ x w)
        = M.val x v w) :
    M.pullback φ = M := by
  exact (with_val_eq_with_val_iff M (M.pullbackVal φ) M.val (M.pullbackVal_symm φ)
    (fun x v h => M.pullbackVal_nondegenerate φ x v h) (M.pullbackVal_lorentzian φ)
    (M.pullbackVal_contMDiff φ) M.symm M.nondegenerate M.lorentzian M.contMDiff).2
    fun x v w => by rw [pullbackVal_apply]; exact hφ x v w

/-- **Pullback along the identity**: id^*M = M.

Blueprint: lmm:spacetime-pullback-refl -/
theorem pullback_refl (M : Spacetime) :
    M.pullback (Diffeomorph.refl M.model M.Carrier ∞) = M := by
  refine M.pullback_eq_self_of_preserves _ fun x v w => ?_
  rw [Diffeomorph.coe_refl, mfderiv_id]
  rfl

/-- **Pullback along a composite**: (ψ₁ ∘ ψ₂)^*M = ψ₂^*(ψ₁^*M), with ψ₂ read as a
diffeomorphism of the manifold of ψ₁^*M.

Blueprint: lmm:spacetime-pullback-trans -/
theorem pullback_trans (M : Spacetime) (ψ₁ ψ₂ : Diffeo M M) :
    M.pullback (ψ₂.trans ψ₁) = (M.pullback ψ₁).pullback ψ₂ := by
  rw [show (M.pullback ψ₁).pullback ψ₂ = ({ M with
      val := (M.pullback ψ₁).pullbackVal ψ₂
      symm := (M.pullback ψ₁).pullbackVal_symm ψ₂
      nondegenerate := fun x v h => (M.pullback ψ₁).pullbackVal_nondegenerate ψ₂ x v h
      lorentzian := (M.pullback ψ₁).pullbackVal_lorentzian ψ₂
      contMDiff := (M.pullback ψ₁).pullbackVal_contMDiff ψ₂ } : Spacetime) from rfl]
  exact (with_val_eq_with_val_iff M _ _ _ _ _ _ _ _ _ _).2 (pullbackVal_trans M ψ₁ ψ₂)

/-! ### Closure of the orientation hypothesis -/

/-- **The identity preserves future cones**: if the time orientations t and t' of M have the
same future-pointing vectors, the identity satisfies the two-sided orientation hypothesis from
(g, t') to (g, t).

Blueprint: lmm:preserves-future-orientation-refl -/
theorem preservesFutureOrientationTwoSided_refl (M : Spacetime) {t t' : M.TimeOrientation}
    (h : ∀ (x : M.Carrier) (v : TangentSpace M.model x),
      M.IsFuturePointing t' v ↔ M.IsFuturePointing t v) :
    PreservesFutureOrientationTwoSided (Diffeomorph.refl M.model M.Carrier ∞) t' t := by
  have hid : ∀ (x : M.Carrier) (v : TangentSpace M.model x),
      mfderiv M.model M.model (Diffeomorph.refl M.model M.Carrier ∞) x v = v := by
    intro x v
    rw [Diffeomorph.coe_refl, mfderiv_id]; rfl
  refine ⟨fun x v hv => ?_, fun x v hv => ?_⟩
  · rw [hid]; exact (h x v).1 hv
  · rw [Diffeomorph.symm_refl, hid]; exact (h x v).2 hv

/-- The identity satisfies the two-sided orientation hypothesis from (g, t) to (g, t).

Blueprint: lmm:preserves-future-orientation-refl -/
theorem preservesFutureOrientationTwoSided_refl_self (M : Spacetime) (t : M.TimeOrientation) :
    PreservesFutureOrientationTwoSided (Diffeomorph.refl M.model M.Carrier ∞) t t :=
  preservesFutureOrientationTwoSided_refl M fun _ _ => Iff.rfl

/-- **Composites preserve the future orientation**: if ψ : M₁ → M₂ preserves it from (g₁, t₁)
to (g₂, t₂) and χ : M₂ → M₃ from (g₂, t₂) to (g₃, t₃), then χ ∘ ψ preserves it from (g₁, t₁)
to (g₃, t₃).

Blueprint: lmm:preserves-future-orientation-comp -/
theorem PreservesFutureOrientation.trans {M₁ M₂ M₃ : Spacetime} {t₁ : M₁.TimeOrientation}
    {t₂ : M₂.TimeOrientation} {t₃ : M₃.TimeOrientation} {ψ : Diffeo M₁ M₂} {χ : Diffeo M₂ M₃}
    (hψ : PreservesFutureOrientation ψ t₁ t₂) (hχ : PreservesFutureOrientation χ t₂ t₃) :
    PreservesFutureOrientation (ψ.trans χ) t₁ t₃ := by
  intro x v hv
  have hcomp := mfderiv_comp_apply (I := M₁.model) (I' := M₂.model) (I'' := M₃.model)
    (f := (ψ : M₁.Carrier → M₂.Carrier)) (g := (χ : M₂.Carrier → M₃.Carrier)) (x := x)
    ((χ.mdifferentiable (by simp)) (ψ x)) ((ψ.mdifferentiable (by simp)) x) v
  rw [← Diffeomorph.coe_trans] at hcomp
  rw [hcomp]
  exact hχ (ψ x) _ (hψ x v hv)

/-- **Composites preserve future cones**: the two-sided orientation hypothesis for
ψ : M₁ → M₂ and χ : M₂ → M₃ gives it for χ ∘ ψ.

Blueprint: lmm:preserves-future-orientation-trans -/
theorem PreservesFutureOrientationTwoSided.trans {M₁ M₂ M₃ : Spacetime}
    {t₁ : M₁.TimeOrientation} {t₂ : M₂.TimeOrientation} {t₃ : M₃.TimeOrientation}
    {ψ : Diffeo M₁ M₂} {χ : Diffeo M₂ M₃}
    (hψ : PreservesFutureOrientationTwoSided ψ t₁ t₂)
    (hχ : PreservesFutureOrientationTwoSided χ t₂ t₃) :
    PreservesFutureOrientationTwoSided (ψ.trans χ) t₁ t₃ := by
  refine ⟨hψ.1.trans hχ.1, ?_⟩
  rw [Diffeomorph.symm_trans']
  exact hχ.2.trans hψ.2

/-- **Inverses preserve future cones**: the two-sided orientation hypothesis for ψ from
(g₁, t₁) to (g₂, t₂) gives it for ψ⁻¹ from (g₂, t₂) to (g₁, t₁).

Blueprint: lmm:preserves-future-orientation-symm -/
theorem PreservesFutureOrientationTwoSided.symm {M₁ M₂ : Spacetime}
    {t₁ : M₁.TimeOrientation} {t₂ : M₂.TimeOrientation} {ψ : Diffeo M₁ M₂}
    (hψ : PreservesFutureOrientationTwoSided ψ t₁ t₂) :
    PreservesFutureOrientationTwoSided ψ.symm t₂ t₁ :=
  ⟨hψ.2, hψ.1⟩

end Spacetime

end Hilbert6
