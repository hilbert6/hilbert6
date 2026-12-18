/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# The Hilbert tensor product

The Hilbert tensor product H₁ ⊗̂ H₂ of two complex inner product spaces is the completion of
Mathlib's algebraic tensor product `H₁ ⊗[ℂ] H₂` with its inner product (Hall, *Quantum Theory for
Mathematicians*, Appendix A.4.5). This file builds the elementary tensors, Hilbert bases of
products, the tensor product A ⊗ B of bounded operators, the tensor product of linear isometric
equivalences, and Hall's Lemma 19.14 on strong convergence of A_n ⊗ I.

## Main definitions

* `Hilbert6.HilbertTensor H₁ H₂`, with scoped notation `H₁ ⊗̂ H₂` (`open scoped Hilbert6`).
* `Hilbert6.HilbertTensor.tmul φ ψ` — the elementary tensor φ ⊗ ψ; `tmulL` is the bounded
  bilinear map (φ, ψ) ↦ φ ⊗ ψ.
* `Hilbert6.HilbertTensor.hilbertBasis` — the Hilbert basis {e_j ⊗ f_k}.
* `Hilbert6.HilbertTensor.map A B` — the bounded operator A ⊗ B.
* `Hilbert6.HilbertTensor.mapLIE U V` — U ⊗ V for linear isometric equivalences U and V.

## Main statements

* `Hilbert6.HilbertTensor.dense_span_tmul`, `Hilbert6.HilbertTensor.ext_tmul`.
* `Hilbert6.HilbertTensor.instSeparableSpace`.
* `Hilbert6.HilbertTensor.tendsto_map_one`, `Hilbert6.HilbertTensor.tendsto_one_map` — Hall's
  Lemma 19.14.
-/

namespace Hilbert6

open scoped InnerProductSpace TensorProduct Topology
open Filter

/--
The Hilbert tensor product H₁ ⊗̂ H₂ of two complex inner product spaces: the completion of the
algebraic tensor product H₁ ⊗_ℂ H₂ with the inner product ⟨φ ⊗ ψ, φ' ⊗ ψ'⟩ = ⟨φ, φ'⟩⟨ψ, ψ'⟩.

The completion of an inner product space is a complete inner product space, so H₁ ⊗̂ H₂ is a
complex Hilbert space. This is Hall's Hilbert tensor product (Appendix A.4.5), the Hilbert space
of a composite system (Axiom 9).

Implementation note: an `abbrev` for `UniformSpace.Completion (H₁ ⊗[ℂ] H₂)`, so that the
normed, inner-product and completeness instances of the completion
(`UniformSpace.Completion.innerProductSpace`, `UniformSpace.Completion.completeSpace`) apply
directly; the inner product on `H₁ ⊗[ℂ] H₂` is `TensorProduct.instInnerProductSpace`. The
scoped notation `H₁ ⊗̂ H₂` is available after `open scoped Hilbert6`.

Blueprint: def:hilbert-tensor
-/
abbrev HilbertTensor (H₁ H₂ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] : Type _ :=
  UniformSpace.Completion (H₁ ⊗[ℂ] H₂)

@[inherit_doc] scoped[Hilbert6] infixl:100 " ⊗̂ " => HilbertTensor

namespace HilbertTensor

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/--
The elementary-tensor map (φ, ψ) ↦ φ ⊗ ψ into H₁ ⊗̂ H₂, as a bounded bilinear map: the canonical
bilinear map `TensorProduct.mkL` into the algebraic tensor product, followed by the embedding
`UniformSpace.Completion.toComplL` into the completion.

Blueprint: def:hilbert-tensor
-/
noncomputable def tmulL : H₁ →L[ℂ] H₂ →L[ℂ] H₁ ⊗̂ H₂ :=
  ContinuousLinearMap.compL ℂ H₂ (H₁ ⊗[ℂ] H₂) (H₁ ⊗̂ H₂) UniformSpace.Completion.toComplL ∘L
    TensorProduct.mkL ℂ H₁ H₂

/--
The elementary tensor φ ⊗ ψ ∈ H₁ ⊗̂ H₂: the image of φ ⊗_ℂ ψ under the embedding of the
algebraic tensor product into its completion.

Blueprint: def:hilbert-tensor
-/
noncomputable def tmul (φ : H₁) (ψ : H₂) : H₁ ⊗̂ H₂ :=
  tmulL φ ψ

theorem tmulL_apply (φ : H₁) (ψ : H₂) : tmulL φ ψ = tmul φ ψ :=
  rfl

theorem tmul_def (φ : H₁) (ψ : H₂) :
    tmul φ ψ = ((φ ⊗ₜ[ℂ] ψ : H₁ ⊗[ℂ] H₂) : H₁ ⊗̂ H₂) :=
  rfl

/--
The inner product of elementary tensors factorises: ⟨φ ⊗ ψ, φ' ⊗ ψ'⟩ = ⟨φ, φ'⟩⟨ψ, ψ'⟩.

Bilinearity of (φ, ψ) ↦ φ ⊗ ψ is carried by `tmulL` (`tmulL_apply`).

Blueprint: lmm:hilbert-tensor-tmul
-/
theorem inner_tmul (φ φ' : H₁) (ψ ψ' : H₂) :
    ⟪tmul φ ψ, tmul φ' ψ'⟫_ℂ = ⟪φ, φ'⟫_ℂ * ⟪ψ, ψ'⟫_ℂ := by
  rw [tmul_def, tmul_def, UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul]

/--
The norm of an elementary tensor is the product of the norms: ‖φ ⊗ ψ‖ = ‖φ‖‖ψ‖.

Blueprint: lmm:hilbert-tensor-tmul
-/
theorem norm_tmul (φ : H₁) (ψ : H₂) : ‖tmul φ ψ‖ = ‖φ‖ * ‖ψ‖ := by
  rw [tmul_def, UniformSpace.Completion.norm_coe, TensorProduct.norm_tmul]

/--
The elementary-tensor map (φ, ψ) ↦ φ ⊗ ψ is jointly continuous.

Blueprint: lmm:hilbert-tensor-tmul
-/
theorem continuous_tmul : Continuous fun p : H₁ × H₂ => tmul p.1 p.2 :=
  (tmulL : H₁ →L[ℂ] H₂ →L[ℂ] H₁ ⊗̂ H₂).continuous₂

/--
The elementary tensors φ ⊗ ψ span a dense subspace of H₁ ⊗̂ H₂.

Blueprint: lmm:hilbert-tensor-dense-span
-/
theorem dense_span_tmul :
    Dense (Submodule.span ℂ (Set.range fun p : H₁ × H₂ => tmul p.1 p.2) : Set (H₁ ⊗̂ H₂)) := by
  let L : H₁ ⊗[ℂ] H₂ →L[ℂ] H₁ ⊗̂ H₂ := UniformSpace.Completion.toComplL
  have hr : (Set.range fun p : H₁ × H₂ => tmul p.1 p.2) =
      (L : H₁ ⊗[ℂ] H₂ →ₗ[ℂ] H₁ ⊗̂ H₂) '' {t | ∃ m n, m ⊗ₜ n = t} := by
    ext x
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨m, n, rfl⟩; exact ⟨_, ⟨m, n, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨m, n, rfl⟩, rfl⟩; exact ⟨m, n, rfl⟩
  rw [hr, Submodule.span_image, TensorProduct.span_tmul_eq_top, Submodule.map_top]
  exact UniformSpace.Completion.denseRange_coe

/--
Two bounded operators from H₁ ⊗̂ H₂ to a normed space that agree on every elementary tensor are
equal.

Blueprint: lmm:hilbert-tensor-dense-span
-/
theorem ext_tmul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {S T : H₁ ⊗̂ H₂ →L[ℂ] F}
    (h : ∀ (φ : H₁) (ψ : H₂), S (tmul φ ψ) = T (tmul φ ψ)) : S = T :=
  ContinuousLinearMap.ext_on dense_span_tmul (by rintro _ ⟨p, rfl⟩; exact h p.1 p.2)

/--
The Hilbert tensor product of separable spaces is separable. As an instance it makes
`ExpectationFamily (H₁ ⊗̂ H₂)`, and with it the states on the composite, available.

Blueprint: lmm:hilbert-tensor-separable
-/
instance instSeparableSpace [TopologicalSpace.SeparableSpace H₁]
    [TopologicalSpace.SeparableSpace H₂] : TopologicalSpace.SeparableSpace (H₁ ⊗̂ H₂) := by
  have h := ((TopologicalSpace.isSeparable_range
    (continuous_tmul (H₁ := H₁) (H₂ := H₂))).span (R := ℂ)).closure
  rw [dense_span_tmul.closure_eq] at h
  exact TopologicalSpace.isSeparable_univ_iff.mp h

section HilbertBasis

variable {J K : Type*}

/--
Products of orthonormal families are orthonormal: for Hilbert bases {e_j} of H₁ and {f_k} of
H₂, the family {e_j ⊗ f_k}_{(j,k) ∈ J × K} is orthonormal in H₁ ⊗̂ H₂.

Blueprint: lmm:hilbert-tensor-orthonormal
-/
theorem orthonormal_tmul (e : HilbertBasis J ℂ H₁) (f : HilbertBasis K ℂ H₂) :
    Orthonormal ℂ fun p : J × K => tmul (e p.1) (f p.2) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨j, k⟩ ⟨j', k'⟩
  rw [inner_tmul, orthonormal_iff_ite.mp e.orthonormal, orthonormal_iff_ite.mp f.orthonormal]
  split_ifs <;> simp_all

/--
Let C be a closed subspace of H₁ ⊗̂ H₂ containing e_j ⊗ f_k for all j, k, where {e_j} and {f_k}
are Hilbert bases of H₁ and H₂. Then C contains every elementary tensor φ ⊗ ψ.

Blueprint: lmm:hilbert-tensor-basis-tmul-mem
-/
theorem tmul_mem_of_basis (e : HilbertBasis J ℂ H₁) (f : HilbertBasis K ℂ H₂)
    {C : Submodule ℂ (H₁ ⊗̂ H₂)} (hC : IsClosed (C : Set (H₁ ⊗̂ H₂)))
    (h : ∀ j k, tmul (e j) (f k) ∈ C) (φ : H₁) (ψ : H₂) : tmul φ ψ ∈ C := by
  let L : H₁ →L[ℂ] H₂ →L[ℂ] H₁ ⊗̂ H₂ := tmulL
  have h₁ : ∀ k (φ : H₁), tmul φ (f k) ∈ C := fun k φ => by
    have hle : Submodule.span ℂ (Set.range e) ≤ C.comap (L.flip (f k) : H₁ →ₗ[ℂ] H₁ ⊗̂ H₂) :=
      Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact h j k)
    exact closure_minimal (fun y hy => hle hy) (hC.preimage (L.flip (f k)).continuous)
      ((Submodule.dense_iff_topologicalClosure_eq_top.mpr e.dense_span).closure_eq ▸
        Set.mem_univ φ)
  have hle : Submodule.span ℂ (Set.range f) ≤ C.comap (L φ : H₂ →ₗ[ℂ] H₁ ⊗̂ H₂) :=
    Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact h₁ k φ)
  exact closure_minimal (fun y hy => hle hy) (hC.preimage (L φ).continuous)
    ((Submodule.dense_iff_topologicalClosure_eq_top.mpr f.dense_span).closure_eq ▸ Set.mem_univ ψ)

/--
The products e_j ⊗ f_k of Hilbert-basis vectors span a dense subspace of H₁ ⊗̂ H₂, in the form
required by `HilbertBasis.mk`.

Blueprint: lmm:hilbert-tensor-hilbert-basis
-/
theorem top_le_span_tmul (e : HilbertBasis J ℂ H₁) (f : HilbertBasis K ℂ H₂) :
    ⊤ ≤ (Submodule.span ℂ (Set.range fun p : J × K => tmul (e p.1) (f p.2))).topologicalClosure
    := by
  set C := (Submodule.span ℂ (Set.range fun p : J × K => tmul (e p.1) (f p.2))).topologicalClosure
  have hle : Submodule.span ℂ (Set.range fun p : H₁ × H₂ => tmul p.1 p.2) ≤ C :=
    Submodule.span_le.mpr <| by
      rintro _ ⟨p, rfl⟩
      exact tmul_mem_of_basis e f (Submodule.isClosed_topologicalClosure _)
        (fun j k => Submodule.le_topologicalClosure _ (Submodule.subset_span
          (Set.mem_range_self (f := fun p : J × K => tmul (e p.1) (f p.2)) (j, k)))) p.1 p.2
  intro x _
  exact closure_minimal (fun y hy => hle hy) (Submodule.isClosed_topologicalClosure _)
    ((dense_span_tmul (H₁ := H₁) (H₂ := H₂)).closure_eq ▸ Set.mem_univ x)

/--
For Hilbert bases {e_j} of H₁ and {f_k} of H₂, the family {e_j ⊗ f_k}_{(j,k) ∈ J × K} is a
Hilbert basis of H₁ ⊗̂ H₂ (`coe_hilbertBasis`). In finite dimensions this is Mathlib's
`OrthonormalBasis.tensorProduct`.

Blueprint: lmm:hilbert-tensor-hilbert-basis
-/
noncomputable def hilbertBasis (e : HilbertBasis J ℂ H₁) (f : HilbertBasis K ℂ H₂) :
    HilbertBasis (J × K) ℂ (H₁ ⊗̂ H₂) :=
  HilbertBasis.mk (orthonormal_tmul e f) (top_le_span_tmul e f)

/--
The vectors of the Hilbert basis `hilbertBasis e f` are the products e_j ⊗ f_k.

Blueprint: lmm:hilbert-tensor-hilbert-basis
-/
theorem coe_hilbertBasis (e : HilbertBasis J ℂ H₁) (f : HilbertBasis K ℂ H₂) :
    ⇑(hilbertBasis e f) = fun p : J × K => tmul (e p.1) (f p.2) :=
  HilbertBasis.coe_mk _ _

end HilbertBasis

/-! ### Tensor products of bounded operators -/

/--
The tensor product A ⊗ B ∈ 𝓑(H₁ ⊗̂ H₂) of bounded operators A on H₁ and B on H₂: the extension to
the completion of the bounded operator `TensorProduct.mapL A B` on the algebraic tensor product.

The extension exists because ‖mapL A B‖ ≤ ‖A‖‖B‖ (`TensorProduct.norm_mapL_le`), so `mapL A B` is
uniformly continuous. On elementary tensors (A ⊗ B)(φ ⊗ ψ) = Aφ ⊗ Bψ (`map_tmul`). Hall's A ⊗ I
and I ⊗ B are `map A 1` and `map 1 B`.

Blueprint: def:hilbert-tensor-map
-/
noncomputable def map (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) : H₁ ⊗̂ H₂ →L[ℂ] H₁ ⊗̂ H₂ :=
  (TensorProduct.mapL A B).completion

/--
(A ⊗ B)(φ ⊗ ψ) = Aφ ⊗ Bψ.

Blueprint: lmm:hilbert-tensor-map-tmul
-/
theorem map_tmul (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) (φ : H₁) (ψ : H₂) :
    map A B (tmul φ ψ) = tmul (A φ) (B ψ) := by
  rw [map, tmul_def, tmul_def, ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul]

/--
A bounded operator T on H₁ ⊗̂ H₂ with T(φ ⊗ ψ) = Aφ ⊗ Bψ for all φ, ψ equals A ⊗ B.

Blueprint: lmm:hilbert-tensor-map-tmul
-/
theorem eq_map_of_tmul {A : H₁ →L[ℂ] H₁} {B : H₂ →L[ℂ] H₂} {T : H₁ ⊗̂ H₂ →L[ℂ] H₁ ⊗̂ H₂}
    (h : ∀ (φ : H₁) (ψ : H₂), T (tmul φ ψ) = tmul (A φ) (B ψ)) : T = map A B :=
  ext_tmul fun φ ψ => (h φ ψ).trans (map_tmul A B φ ψ).symm

/--
‖A ⊗ B‖ ≤ ‖A‖‖B‖.

Blueprint: lmm:hilbert-tensor-map-norm
-/
theorem norm_map_le (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) : ‖map A B‖ ≤ ‖A‖ * ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (map A B).continuous.norm (continuous_const.mul continuous_norm)
  | ih t =>
    rw [map, ContinuousLinearMap.completion_apply_coe, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe]
    exact ((TensorProduct.mapL A B).le_opNorm t).trans
      (mul_le_mul_of_nonneg_right (TensorProduct.norm_mapL_le A B) (norm_nonneg t))

/-- (A + A') ⊗ B = A ⊗ B + A' ⊗ B.

Blueprint: lmm:hilbert-tensor-map-linear -/
theorem map_add_left (A A' : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) :
    map (A + A') B = map A B + map A' B := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (map_continuous _) (map_continuous _)
  | ih a =>
    rw [add_apply, map, map, map, ContinuousLinearMap.completion_apply_coe,
      ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
      TensorProduct.mapL_add_left, add_apply, UniformSpace.Completion.coe_add]

/-- A ⊗ (B + B') = A ⊗ B + A ⊗ B'.

Blueprint: lmm:hilbert-tensor-map-linear -/
theorem map_add_right (A : H₁ →L[ℂ] H₁) (B B' : H₂ →L[ℂ] H₂) :
    map A (B + B') = map A B + map A B' := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (map_continuous _) (map_continuous _)
  | ih a =>
    rw [add_apply, map, map, map, ContinuousLinearMap.completion_apply_coe,
      ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
      TensorProduct.mapL_add_right, add_apply, UniformSpace.Completion.coe_add]

/-- (cA) ⊗ B = c(A ⊗ B).

Blueprint: lmm:hilbert-tensor-map-linear -/
theorem map_smul_left (c : ℂ) (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) :
    map (c • A) B = c • map A B := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (map_continuous _) (map_continuous _)
  | ih a =>
    rw [smul_apply, map, map, ContinuousLinearMap.completion_apply_coe,
      ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_smul_left, smul_apply,
      UniformSpace.Completion.coe_smul]

/-- A ⊗ (cB) = c(A ⊗ B).

Blueprint: lmm:hilbert-tensor-map-linear -/
theorem map_smul_right (c : ℂ) (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) :
    map A (c • B) = c • map A B := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (map_continuous _) (map_continuous _)
  | ih a =>
    rw [smul_apply, map, map, ContinuousLinearMap.completion_apply_coe,
      ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_smul_right, smul_apply,
      UniformSpace.Completion.coe_smul]

/-- ∑_{k ∈ s} A_k ⊗ B = (∑_{k ∈ s} A_k) ⊗ B for a finite family.

Blueprint: lmm:hilbert-tensor-map-linear -/
theorem sum_map_left {ι : Type*} (s : Finset ι) (A : ι → H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) :
    ∑ k ∈ s, map (A k) B = map (∑ k ∈ s, A k) B := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    ext x
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (map_continuous _) (map_continuous _)
    | ih a => simp [map, ContinuousLinearMap.completion_apply_coe]
  | cons k s hk ih => rw [Finset.sum_cons, Finset.sum_cons, ih, map_add_left]

/-- ∑_{k ∈ s} A ⊗ B_k = A ⊗ ∑_{k ∈ s} B_k for a finite family.

Blueprint: lmm:hilbert-tensor-map-linear -/
theorem sum_map_right {ι : Type*} (s : Finset ι) (A : H₁ →L[ℂ] H₁) (B : ι → H₂ →L[ℂ] H₂) :
    ∑ k ∈ s, map A (B k) = map A (∑ k ∈ s, B k) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    ext x
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (map_continuous _) (map_continuous _)
    | ih a => simp [map, ContinuousLinearMap.completion_apply_coe]
  | cons k s hk ih => rw [Finset.sum_cons, Finset.sum_cons, ih, map_add_right]

/-- (A ⊗ B)(A' ⊗ B') = AA' ⊗ BB'.

Blueprint: lmm:hilbert-tensor-map-mul -/
theorem map_mul_map (A A' : H₁ →L[ℂ] H₁) (B B' : H₂ →L[ℂ] H₂) :
    map A B * map A' B' = map (A * A') (B * B') :=
  ext_tmul fun φ ψ => ((congrArg (map A B) (map_tmul A' B' φ ψ)).trans (map_tmul _ _ _ _)).trans
    (map_tmul (A * A') (B * B') φ ψ).symm

/-- 𝟙 ⊗ 𝟙 = 𝟙.

Blueprint: lmm:hilbert-tensor-map-mul -/
theorem map_one_one : map (1 : H₁ →L[ℂ] H₁) (1 : H₂ →L[ℂ] H₂) = 1 :=
  ext_tmul fun φ ψ => by rw [map_tmul]; rfl

/--
A vector of H₁ ⊗̂ H₂ is determined by its inner products with the elementary tensors.

Blueprint: lmm:hilbert-tensor-ext-inner
-/
theorem ext_inner_tmul {u v : H₁ ⊗̂ H₂}
    (h : ∀ (φ : H₁) (ψ : H₂), ⟪u, tmul φ ψ⟫_ℂ = ⟪v, tmul φ ψ⟫_ℂ) : u = v :=
  ext_inner_right ℂ fun z => by
    simpa using congrArg (· z) (ext_tmul (F := ℂ) (S := innerSL ℂ u) (T := innerSL ℂ v)
      fun φ ψ => by simpa using h φ ψ)

section Complete

variable [CompleteSpace H₁] [CompleteSpace H₂]

/-- (A ⊗ B)* = A* ⊗ B*.

Blueprint: lmm:hilbert-tensor-map-adjoint -/
theorem adjoint_map (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) :
    ContinuousLinearMap.adjoint (map A B) =
      map (ContinuousLinearMap.adjoint A) (ContinuousLinearMap.adjoint B) := by
  refine ext_tmul fun φ ψ => ext_inner_tmul fun φ' ψ' => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, map_tmul, map_tmul, inner_tmul, inner_tmul,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]

/--
If A is non-negative (in the Loewner order: self-adjoint with ⟨φ, Aφ⟩ ≥ 0), so is A ⊗ I.

Blueprint: lmm:hilbert-tensor-map-nonneg
-/
theorem map_one_nonneg {A : H₁ →L[ℂ] H₁} (hA : 0 ≤ A) : 0 ≤ map A (1 : H₂ →L[ℂ] H₂) := by
  set R := CFC.sqrt A
  have hR : star R = R := (CFC.sqrt_nonneg A).isSelfAdjoint
  have h : map A (1 : H₂ →L[ℂ] H₂) = star (map R 1) * map R 1 := by
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_map, ← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.star_eq_adjoint, hR, star_one, map_mul_map, mul_one,
      CFC.sqrt_mul_sqrt_self A hA]
  rw [h]
  exact star_mul_self_nonneg _

/--
If B is non-negative (in the Loewner order: self-adjoint with ⟨ψ, Bψ⟩ ≥ 0), so is I ⊗ B.

Blueprint: lmm:hilbert-tensor-map-nonneg
-/
theorem one_map_nonneg {B : H₂ →L[ℂ] H₂} (hB : 0 ≤ B) : 0 ≤ map (1 : H₁ →L[ℂ] H₁) B := by
  set R := CFC.sqrt B
  have hR : star R = R := (CFC.sqrt_nonneg B).isSelfAdjoint
  have h : map (1 : H₁ →L[ℂ] H₁) B = star (map 1 R) * map 1 R := by
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_map, ← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.star_eq_adjoint, hR, star_one, map_mul_map, mul_one,
      CFC.sqrt_mul_sqrt_self B hB]
  rw [h]
  exact star_mul_self_nonneg _

/--
The tensor product of unitary operators is unitary: membership in Mathlib's `unitary`
submonoid of 𝓑(H₁ ⊗̂ H₂).

Blueprint: lmm:hilbert-tensor-map-unitary
-/
theorem map_mem_unitary {U : H₁ →L[ℂ] H₁} {V : H₂ →L[ℂ] H₂}
    (hU : U ∈ unitary (H₁ →L[ℂ] H₁)) (hV : V ∈ unitary (H₂ →L[ℂ] H₂)) :
    map U V ∈ unitary (H₁ ⊗̂ H₂ →L[ℂ] H₁ ⊗̂ H₂) := by
  rw [Unitary.mem_iff] at hU hV ⊢
  simp only [ContinuousLinearMap.star_eq_adjoint] at hU hV ⊢
  rw [adjoint_map, map_mul_map, map_mul_map, hU.1, hU.2, hV.1, hV.2, map_one_one]
  exact ⟨rfl, rfl⟩

/--
The tensor product U ⊗ V of linear isometric equivalences U of H₁ and V of H₂, a linear isometric
equivalence of H₁ ⊗̂ H₂: the unitary `map U V` (`map_mem_unitary`), with U and V regarded as
bounded operators, turned into a linear isometric equivalence by `Unitary.linearIsometryEquiv`.
Its underlying bounded operator is `map U V` (`coe_mapLIE`).

Blueprint: def:hilbert-tensor-map-lie
-/
noncomputable def mapLIE (U : H₁ ≃ₗᵢ[ℂ] H₁) (V : H₂ ≃ₗᵢ[ℂ] H₂) : H₁ ⊗̂ H₂ ≃ₗᵢ[ℂ] H₁ ⊗̂ H₂ :=
  Unitary.linearIsometryEquiv
    ⟨map (U : H₁ →L[ℂ] H₁) (V : H₂ →L[ℂ] H₂),
      map_mem_unitary (Unitary.linearIsometryEquiv.symm U).2
        (Unitary.linearIsometryEquiv.symm V).2⟩

/--
The bounded operator underlying the linear isometric equivalence U ⊗ V is the tensor product
`map U V` of the bounded operators U and V.

Blueprint: lmm:hilbert-tensor-map-lie-coe
-/
theorem coe_mapLIE (U : H₁ ≃ₗᵢ[ℂ] H₁) (V : H₂ ≃ₗᵢ[ℂ] H₂) :
    ((mapLIE U V : H₁ ⊗̂ H₂ ≃ₗᵢ[ℂ] H₁ ⊗̂ H₂) : H₁ ⊗̂ H₂ →L[ℂ] H₁ ⊗̂ H₂) =
      map (U : H₁ →L[ℂ] H₁) (V : H₂ →L[ℂ] H₂) :=
  Unitary.coe_linearIsometryEquiv_apply _

end Complete

end HilbertTensor

/-! ### Strong convergence -/

section StrongConvergence

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/--
A bounded linear map T : E → F that sends a set D with dense linear span into a closed subspace C
sends all of E into C.

Blueprint: lmm:map-dense-span-mem-closed
-/
theorem map_mem_of_dense_span (T : E →L[𝕜] F) {D : Set E}
    (hD : Dense (Submodule.span 𝕜 D : Set E)) {C : Submodule 𝕜 F} (hC : IsClosed (C : Set F))
    (h : ∀ x ∈ D, T x ∈ C) (x : E) : T x ∈ C := by
  have hle : Submodule.span 𝕜 D ≤ C.comap (T : E →ₗ[𝕜] F) := Submodule.span_le.mpr h
  exact closure_minimal (fun y hy => hle hy) (hC.preimage T.continuous)
    (hD.closure_eq ▸ Set.mem_univ x)

/--
Let T_i, T be bounded linear maps from E to F, indexed by i along a filter l, with ‖T_i‖ ≤ C for
all i, and let D ⊆ E have dense linear span. If T_i x → T x for every x ∈ D, then T_i x → T x for
every x ∈ E.

Blueprint: lmm:tendsto-of-bounded-dense-span
-/
theorem tendsto_of_bounded_of_dense_span {ι : Type*} {l : Filter ι} {T : ι → E →L[𝕜] F}
    {T₀ : E →L[𝕜] F} {C : ℝ} (hC : ∀ i, ‖T i‖ ≤ C) {D : Set E}
    (hD : Dense (Submodule.span 𝕜 D : Set E))
    (h : ∀ x ∈ D, Tendsto (fun i => T i x) l (𝓝 (T₀ x))) (x : E) :
    Tendsto (fun i => T i x) l (𝓝 (T₀ x)) := by
  have heq := ((NormedSpace.equicontinuous_tfae T).out 6 2).1 (⟨C, hC⟩ : ∃ C, ∀ i, ‖T i‖ ≤ C)
  let S : Submodule 𝕜 E :=
    { carrier := {x | Tendsto (fun i => T i x) l (𝓝 (T₀ x))}
      add_mem' := fun {a b} ha hb => by simpa using ha.add hb
      zero_mem' := by simpa using tendsto_const_nhds
      smul_mem' := fun c a ha => by simpa using ha.const_smul c }
  have hS : Submodule.span 𝕜 D ≤ S := Submodule.span_le.2 h
  have hcl : IsClosed (S : Set E) := heq.isClosed_setOfPred_tendsto T₀.continuous
  exact closure_minimal hS hcl (hD.closure_eq ▸ Set.mem_univ x)

/--
A strongly convergent sequence of bounded operators on a Banach space is bounded in norm: if
A_n x → A x for every x, then ‖A_n‖ ≤ C for some C and all n (Banach–Steinhaus).

Blueprint: lmm:strong-convergence-bounded
-/
theorem exists_norm_le_of_tendsto [CompleteSpace E] {A : ℕ → E →L[𝕜] F} {A₀ : E →L[𝕜] F}
    (h : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (A₀ x))) : ∃ C, ∀ n, ‖A n‖ ≤ C :=
  banach_steinhaus fun x => by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ (h x))
    exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩

end StrongConvergence

namespace HilbertTensor

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/--
Lemma 19.14 on elementary tensors, first factor: if A_nφ → Aφ for every φ, then
(A_n ⊗ I)(φ ⊗ ψ) → (A ⊗ I)(φ ⊗ ψ).

Blueprint: lmm:hall-19.14-tmul
-/
theorem tendsto_map_one_tmul {A : ℕ → H₁ →L[ℂ] H₁} {A₀ : H₁ →L[ℂ] H₁}
    (h : ∀ φ, Tendsto (fun n => A n φ) atTop (𝓝 (A₀ φ))) (φ : H₁) (ψ : H₂) :
    Tendsto (fun n => map (A n) (1 : H₂ →L[ℂ] H₂) (tmul φ ψ)) atTop
      (𝓝 (map A₀ (1 : H₂ →L[ℂ] H₂) (tmul φ ψ))) := by
  simp only [map_tmul]
  exact ((tmulL (H₁ := H₁) (H₂ := H₂)).flip ψ).continuous.tendsto _ |>.comp (h φ)

/--
Lemma 19.14 on elementary tensors, second factor: if B_nψ → Bψ for every ψ, then
(I ⊗ B_n)(φ ⊗ ψ) → (I ⊗ B)(φ ⊗ ψ).

Blueprint: lmm:hall-19.14-tmul
-/
theorem tendsto_one_map_tmul {B : ℕ → H₂ →L[ℂ] H₂} {B₀ : H₂ →L[ℂ] H₂}
    (h : ∀ ψ, Tendsto (fun n => B n ψ) atTop (𝓝 (B₀ ψ))) (φ : H₁) (ψ : H₂) :
    Tendsto (fun n => map (1 : H₁ →L[ℂ] H₁) (B n) (tmul φ ψ)) atTop
      (𝓝 (map (1 : H₁ →L[ℂ] H₁) B₀ (tmul φ ψ))) := by
  simp only [map_tmul]
  exact ((tmulL (H₁ := H₁) (H₂ := H₂)) φ).continuous.tendsto _ |>.comp (h ψ)

variable [CompleteSpace H₁] [CompleteSpace H₂]

omit [CompleteSpace H₂] in
/--
Hall's Lemma 19.14, first factor: if A_n → A strongly on H₁, then A_n ⊗ I → A ⊗ I strongly on
H₁ ⊗̂ H₂.

Blueprint: lmm:hall-19.14
-/
theorem tendsto_map_one {A : ℕ → H₁ →L[ℂ] H₁} {A₀ : H₁ →L[ℂ] H₁}
    (h : ∀ φ, Tendsto (fun n => A n φ) atTop (𝓝 (A₀ φ))) (χ : H₁ ⊗̂ H₂) :
    Tendsto (fun n => map (A n) (1 : H₂ →L[ℂ] H₂) χ) atTop
      (𝓝 (map A₀ (1 : H₂ →L[ℂ] H₂) χ)) := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_tendsto h
  refine tendsto_of_bounded_of_dense_span (C := C) (fun n => (norm_map_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans (hC n)))
    dense_span_tmul ?_ χ
  rintro _ ⟨p, rfl⟩
  exact tendsto_map_one_tmul h p.1 p.2

omit [CompleteSpace H₁] in
/--
Hall's Lemma 19.14, second factor: if B_n → B strongly on H₂, then I ⊗ B_n → I ⊗ B strongly on
H₁ ⊗̂ H₂.

Blueprint: lmm:hall-19.14
-/
theorem tendsto_one_map {B : ℕ → H₂ →L[ℂ] H₂} {B₀ : H₂ →L[ℂ] H₂}
    (h : ∀ ψ, Tendsto (fun n => B n ψ) atTop (𝓝 (B₀ ψ))) (χ : H₁ ⊗̂ H₂) :
    Tendsto (fun n => map (1 : H₁ →L[ℂ] H₁) (B n) χ) atTop
      (𝓝 (map (1 : H₁ →L[ℂ] H₁) B₀ χ)) := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_tendsto h
  refine tendsto_of_bounded_of_dense_span (C := C) (fun n => (norm_map_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans (hC n)))
    dense_span_tmul ?_ χ
  rintro _ ⟨p, rfl⟩
  exact tendsto_one_map_tmul h p.1 p.2

end HilbertTensor

end Hilbert6
