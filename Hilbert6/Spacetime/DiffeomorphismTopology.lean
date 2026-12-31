/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.Spacetime.IsometryCausality

/-!
# The diffeomorphism group of a spacetime and its identity component

This file makes the `C^∞` diffeomorphisms of the manifold of a spacetime `M` a
**topological group** `DiffeoGroup M`, and carves out the **identity component**
`DiffeoGroup.identityComponent M`, the diffeomorphisms "connected to the
identity" over which general covariance ranges
(`def:general-covariance-in-curved-spacetime`).

## Main definitions / results

* `Hilbert6.Spacetime.DiffeoGroup`: a type synonym of `Diffeo M M`, with the
  identity conversions `DiffeoGroup.toDiffeo` and `DiffeoGroup.ofDiffeo`.
* `Group (DiffeoGroup M)`: product `ψ₁ * ψ₂ = ψ₁ ∘ ψ₂`, unit the identity,
  inverse `Diffeomorph.symm`.
* `TopologicalSpace (DiffeoGroup M)`: the topology induced from the inclusion
  `ψ ↦ (ψ, ψ⁻¹)` into `C(M, M) × C(M, M)`, and `IsTopologicalGroup`.
* `Hilbert6.Spacetime.DiffeoGroup.identityComponent`: the identity-component
  subgroup `Subgroup.connectedComponentOfOne (DiffeoGroup M)`.
* `Hilbert6.Spacetime.Isometry.toDiffeoGroup`: the inclusion of the isometry
  group as a continuous group homomorphism.

## Modelling notes

The group and its topology live on the separate type `DiffeoGroup M`, declared
as a `def` rather than an abbreviation, so that no instance is placed on
`Spacetime.Diffeo M M`, which is Mathlib's `Diffeomorph` and is used as the
type of maps (for pullbacks, among others). The topology mirrors that of the
isometry group in `Hilbert6/Spacetime/IsometryTopology.lean`.
-/

namespace Hilbert6

namespace Spacetime

open scoped ContDiff

/--
The diffeomorphism group Diff(M): the `C^∞` diffeomorphisms ψ : M → M of the manifold of the
spacetime M, as a type synonym of `Diffeo M M`.

It is a group with product ψ₁ ψ₂ = ψ₁ ∘ ψ₂, unit the identity and inverse ψ⁻¹, the convention of
Mathlib's group of self-homeomorphisms and of the isometry group. The group depends only on the
manifold of M, so `DiffeoGroup (M.pullback ψ)` and `DiffeoGroup M` are definitionally equal.

Implementation note: the synonym is a `def`, not an abbreviation, so that the group and its
topology are carried by `DiffeoGroup M` and not by `Diffeo M M`; the conversions are
`DiffeoGroup.toDiffeo` and `DiffeoGroup.ofDiffeo`, both the identity.

Blueprint: def:diffeomorphism-group
-/
def DiffeoGroup (M : Spacetime) : Type _ :=
  Diffeo M M

namespace DiffeoGroup

variable {M : Spacetime}

/-- An element of the diffeomorphism group as a diffeomorphism of M (the identity map).

Blueprint: def:diffeomorphism-group -/
def toDiffeo (ψ : DiffeoGroup M) : Diffeo M M :=
  ψ

/-- A diffeomorphism of M as an element of the diffeomorphism group (the identity map).

Blueprint: def:diffeomorphism-group -/
def ofDiffeo (ψ : Diffeo M M) : DiffeoGroup M :=
  ψ

/-- The group structure of Diff(M): ψ₁ * ψ₂ = ψ₂.trans ψ₁ = ψ₁ ∘ ψ₂, 1 = id, ψ⁻¹ = ψ.symm.

Blueprint: def:diffeomorphism-group -/
noncomputable instance instGroup : Group (DiffeoGroup M) where
  mul ψ₁ ψ₂ := ofDiffeo (ψ₂.toDiffeo.trans ψ₁.toDiffeo)
  one := ofDiffeo (Diffeomorph.refl M.model M.Carrier ∞)
  inv ψ := ofDiffeo ψ.toDiffeo.symm
  mul_assoc _ _ _ := Diffeomorph.ext fun _ => rfl
  one_mul _ := Diffeomorph.ext fun _ => rfl
  mul_one _ := Diffeomorph.ext fun _ => rfl
  inv_mul_cancel ψ := Diffeomorph.ext fun x => (toDiffeo ψ).symm_apply_apply x

/-! ### Bookkeeping -/

/-- `toDiffeo ∘ ofDiffeo = id`.

Blueprint: lmm:diffeomorphism-group-api -/
@[simp] theorem toDiffeo_ofDiffeo (ψ : Diffeo M M) : toDiffeo (ofDiffeo ψ) = ψ :=
  rfl

/-- `ofDiffeo ∘ toDiffeo = id`.

Blueprint: lmm:diffeomorphism-group-api -/
@[simp] theorem ofDiffeo_toDiffeo (ψ : DiffeoGroup M) : ofDiffeo (toDiffeo ψ) = ψ :=
  rfl

/-- Two elements of Diff(M) are equal if they agree at every point.

Blueprint: lmm:diffeomorphism-group-api -/
@[ext] theorem ext {ψ₁ ψ₂ : DiffeoGroup M}
    (h : ∀ x : M.Carrier, ψ₁.toDiffeo x = ψ₂.toDiffeo x) : ψ₁ = ψ₂ :=
  Diffeomorph.ext h

/-- (ψ₁ ψ₂)(x) = ψ₁(ψ₂(x)).

Blueprint: lmm:diffeomorphism-group-api -/
@[simp] theorem mul_apply (ψ₁ ψ₂ : DiffeoGroup M) (x : M.Carrier) :
    (ψ₁ * ψ₂).toDiffeo x = ψ₁.toDiffeo (ψ₂.toDiffeo x) :=
  rfl

/-- 1(x) = x.

Blueprint: lmm:diffeomorphism-group-api -/
@[simp] theorem one_apply (x : M.Carrier) : (1 : DiffeoGroup M).toDiffeo x = x :=
  rfl

/-- ψ⁻¹(x) = (toDiffeo ψ).symm x.

Blueprint: lmm:diffeomorphism-group-api -/
@[simp] theorem inv_apply (ψ : DiffeoGroup M) (x : M.Carrier) :
    ψ⁻¹.toDiffeo x = ψ.toDiffeo.symm x :=
  rfl

/-- toDiffeo (ψ₁ ψ₂) = (toDiffeo ψ₂).trans (toDiffeo ψ₁).

Blueprint: lmm:diffeomorphism-group-api -/
theorem toDiffeo_mul (ψ₁ ψ₂ : DiffeoGroup M) :
    (ψ₁ * ψ₂).toDiffeo = ψ₂.toDiffeo.trans ψ₁.toDiffeo :=
  rfl

/-- toDiffeo 1 = Diffeomorph.refl.

Blueprint: lmm:diffeomorphism-group-api -/
theorem toDiffeo_one :
    (1 : DiffeoGroup M).toDiffeo = Diffeomorph.refl M.model M.Carrier ∞ :=
  rfl

/-- toDiffeo ψ⁻¹ = (toDiffeo ψ).symm.

Blueprint: lmm:diffeomorphism-group-api -/
theorem toDiffeo_inv (ψ : DiffeoGroup M) : ψ⁻¹.toDiffeo = ψ.toDiffeo.symm :=
  rfl

/-! ### The topology -/

/-- An element of Diff(M) as a continuous self-map of M. -/
noncomputable def toContinuousMap (ψ : DiffeoGroup M) : C(M.Carrier, M.Carrier) :=
  ⟨(ψ.toDiffeo : M.Carrier → M.Carrier), ψ.toDiffeo.continuous⟩

/-- An element ψ of Diff(M) as the pair (ψ, ψ⁻¹) of continuous self-maps of M. The group
topology is induced from this injection into C(M, M) × C(M, M).

Blueprint: def:diffeomorphism-group-topology -/
noncomputable def toProd (ψ : DiffeoGroup M) :
    C(M.Carrier, M.Carrier) × C(M.Carrier, M.Carrier) :=
  (toContinuousMap ψ, toContinuousMap ψ⁻¹)

/--
The topology on Diff(M): the topology induced by ψ ↦ (ψ, ψ⁻¹) ∈ C(M, M) × C(M, M), with the
compact-open topology on each factor, i.e. the coarsest topology for which ψ ↦ ψ and ψ ↦ ψ⁻¹ are
continuous into C(M, M). This is the topology of the isometry group of Axiom 5.

Blueprint: def:diffeomorphism-group-topology
-/
noncomputable instance instTopologicalSpace : TopologicalSpace (DiffeoGroup M) :=
  TopologicalSpace.induced toProd inferInstance

/-- **Inversion of diffeomorphisms is continuous** for the topology of Diff(M).

Blueprint: lmm:diffeomorphism-inversion-continuous -/
protected theorem continuous_inv : Continuous (fun ψ : DiffeoGroup M => ψ⁻¹) := by
  rw [continuous_induced_rng]
  have h : toProd ∘ (fun ψ : DiffeoGroup M => ψ⁻¹) = Prod.swap ∘ toProd := by
    funext ψ
    simp only [Function.comp_apply, toProd, Prod.swap_prod_mk, inv_inv]
  rw [h]
  exact continuous_swap.comp continuous_induced_dom

noncomputable instance instContinuousInv : ContinuousInv (DiffeoGroup M) :=
  ⟨DiffeoGroup.continuous_inv⟩

/-- **The pair of a product.** Under ψ ↦ (ψ, ψ⁻¹), the product ψ₁ ψ₂ goes to
(ψ₁ ∘ ψ₂, ψ₂⁻¹ ∘ ψ₁⁻¹), the compositions taken in C(M, M).

Blueprint: lmm:diffeomorphism-pair-mul -/
theorem toProd_mul (ψ₁ ψ₂ : DiffeoGroup M) :
    toProd (ψ₁ * ψ₂) =
      ((toContinuousMap ψ₁).comp (toContinuousMap ψ₂),
        (toContinuousMap ψ₂⁻¹).comp (toContinuousMap ψ₁⁻¹)) :=
  rfl

/-- **Composition of diffeomorphisms is continuous**: (ψ₁, ψ₂) ↦ ψ₁ ψ₂ is continuous from
Diff(M) × Diff(M) to Diff(M).

Blueprint: lmm:diffeomorphism-multiplication-continuous -/
protected theorem continuous_mul :
    Continuous (fun p : DiffeoGroup M × DiffeoGroup M => p.1 * p.2) := by
  have hc : Continuous (toContinuousMap : DiffeoGroup M → _) :=
    continuous_fst.comp (continuous_induced_dom (f := toProd))
  have hc' : Continuous (fun ψ : DiffeoGroup M => toContinuousMap ψ⁻¹) :=
    continuous_snd.comp (continuous_induced_dom (f := toProd))
  rw [continuous_induced_rng, show (toProd ∘ fun p : DiffeoGroup M × DiffeoGroup M => p.1 * p.2)
      = fun p => ((toContinuousMap p.1).comp (toContinuousMap p.2),
        (toContinuousMap p.2⁻¹).comp (toContinuousMap p.1⁻¹)) from
    funext fun p => toProd_mul p.1 p.2]
  exact (ContinuousMap.continuous_comp'.comp ((hc.comp continuous_snd).prodMk
    (hc.comp continuous_fst))).prodMk (ContinuousMap.continuous_comp'.comp
      ((hc'.comp continuous_fst).prodMk (hc'.comp continuous_snd)))

noncomputable instance instContinuousMul : ContinuousMul (DiffeoGroup M) :=
  ⟨DiffeoGroup.continuous_mul⟩

/-- **Diff(M) is a topological group**, for the topology induced by ψ ↦ (ψ, ψ⁻¹).

Blueprint: lmm:diffeomorphism-identity-component-subgroup -/
instance instIsTopologicalGroup : IsTopologicalGroup (DiffeoGroup M) := ⟨⟩

/-- The connected component of the identity in Diff(M) contains the identity.

Blueprint: lmm:diffeomorphism-identity-component-subgroup -/
protected theorem one_mem_connectedComponent_one :
    (1 : DiffeoGroup M) ∈ connectedComponent (1 : DiffeoGroup M) := by
  exact mem_connectedComponent

/-- The connected component of the identity in Diff(M) is closed under composition.

Blueprint: lmm:diffeomorphism-identity-component-subgroup -/
protected theorem mul_mem_connectedComponent_one {ψ₁ ψ₂ : DiffeoGroup M}
    (h₁ : ψ₁ ∈ connectedComponent (1 : DiffeoGroup M))
    (h₂ : ψ₂ ∈ connectedComponent (1 : DiffeoGroup M)) :
    ψ₁ * ψ₂ ∈ connectedComponent (1 : DiffeoGroup M) := by
  exact _root_.mul_mem_connectedComponent_one h₁ h₂

/-- The connected component of the identity in Diff(M) is closed under inverses.

Blueprint: lmm:diffeomorphism-identity-component-subgroup -/
protected theorem inv_mem_connectedComponent_one {ψ : DiffeoGroup M}
    (h : ψ ∈ connectedComponent (1 : DiffeoGroup M)) :
    ψ⁻¹ ∈ connectedComponent (1 : DiffeoGroup M) := by
  exact _root_.inv_mem_connectedComponent_one h

/--
The identity component Diff₀(M): the connected component of the identity in Diff(M), with the
topology induced by ψ ↦ (ψ, ψ⁻¹), as a subgroup.

A diffeomorphism ψ of M is connected to the identity when `ofDiffeo ψ ∈ identityComponent M`.
Like Diff(M), the subgroup depends only on the manifold, so `identityComponent (M.pullback ψ)`
and `identityComponent M` are definitionally equal.

Blueprint: def:diffeomorphism-identity-component
-/
noncomputable def identityComponent (M : Spacetime) : Subgroup (DiffeoGroup M) :=
  Subgroup.connectedComponentOfOne (DiffeoGroup M)

end DiffeoGroup

/-! ### The isometry group inside the diffeomorphism group -/

namespace Isometry

variable {M : Spacetime}

/-- The inclusion ι : Isom(M) → Diff(M), φ ↦ `ofDiffeo φ.toDiffeo`, sending an isometry to its
underlying diffeomorphism, as a group homomorphism.

Blueprint: lmm:isometry-inclusion-continuous -/
noncomputable def toDiffeoGroup : Isometry M →* DiffeoGroup M :=
  MonoidHom.mk' (fun φ => DiffeoGroup.ofDiffeo φ.toDiffeo) fun _ _ => rfl

/-- The inclusion ι sends φ to `ofDiffeo φ.toDiffeo`.

Blueprint: lmm:isometry-inclusion-continuous -/
theorem toDiffeoGroup_apply (φ : Isometry M) :
    toDiffeoGroup φ = DiffeoGroup.ofDiffeo φ.toDiffeo := by
  rfl

/-- **The inclusion of isometries is continuous**, from the topology of Axiom 5 on Isom(M) to
the topology of Diff(M), both induced by g ↦ (g, g⁻¹) ∈ C(M, M) × C(M, M).

Blueprint: lmm:isometry-inclusion-continuous -/
theorem continuous_toDiffeoGroup : Continuous (toDiffeoGroup : Isometry M → DiffeoGroup M) := by
  exact continuous_induced_rng.2 continuous_toProd

/-- **Isometries in the identity component are connected to the identity**: for φ in the
identity component of Isom(M), `ofDiffeo φ.toDiffeo ∈ Diff₀(M)`.

Blueprint: lmm:isometry-identity-component-in-diffeomorphism-identity-component -/
theorem ofDiffeo_mem_identityComponent {φ : Isometry M} (hφ : φ ∈ identityComponent M) :
    DiffeoGroup.ofDiffeo φ.toDiffeo ∈ DiffeoGroup.identityComponent M := by
  have h := continuous_toDiffeoGroup.image_connectedComponent_subset (1 : Isometry M)
  rw [map_one] at h
  exact h ⟨φ, hφ, rfl⟩

/-- **Axiom 5's isometries are connected to the identity**: for φ in the oriented identity
component of Isom(M) for the time orientation t, `ofDiffeo φ.toDiffeo ∈ Diff₀(M)`.

Blueprint: lmm:isometry-identity-component-in-diffeomorphism-identity-component -/
theorem ofDiffeo_mem_identityComponent_of_mem_orientedIdentityComponent
    {t : M.TimeOrientation} {φ : Isometry M} (hφ : φ ∈ orientedIdentityComponent M t) :
    DiffeoGroup.ofDiffeo φ.toDiffeo ∈ DiffeoGroup.identityComponent M := by
  exact ofDiffeo_mem_identityComponent (inf_le_left (a := identityComponent M) hφ)

end Isometry

end Spacetime

end Hilbert6
