/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.AQFT.HaagKastlerCurved.GeneralCovariance
import Hilbert6.Spacetime.DiffeomorphismTopology
import Hilbert6.Spacetime.PullbackFunctoriality

/-!
# General covariance: relabellings, covariance structures and their laws

This file formalises the net-level part of general covariance in curved spacetime
(`sections/sec10/general-covariance-laws`, `sections/sec10/general-covariance-consistency` and
`def:general-covariance-in-curved-spacetime` of the blueprint).

## Main definitions

* `HaagKastlerNet.regionTransport`: the unital *-isomorphism 𝔘(B) → 𝔘(B') between the algebras
  of equal regions B = B'.
* `NetEquivalence.refl` and `NetEquivalence.trans`: the identity equivalence of a net and the
  composite of two equivalences of nets.
* `Spacetime.relabellingIsometry`: a diffeomorphism ψ of M₂ read as a cross-metric isometry
  M₁ → M₂, given an equality ψ\*M₂ = M₁.
* `Spacetime.LorentzianSpacetime.IsRelabelling`: a bijection of carriers that is a diffeomorphism
  connected to the identity, an isometry of the metrics and carries future cones onto future
  cones.
* `GeneralCovarianceStructure`: a chosen equivalence of nets along every relabelling, with
  identity and composition laws.
* `IsGenerallyCovariant`: a net theory is generally covariant when it has a general covariance
  structure.
* `trivialNetTheory`, `NetEquivalence.trivial`: the trivial net theory and the identity
  equivalences of trivial nets, which show that general covariance is consistent.
* `GeneralCovarianceStructure.axiom5Family`: the Axiom 5 family that a general covariance
  structure induces on each net of the theory.

## Modelling notes

* **Equivalences are indexed by relabellings.** The spacetimes (ψ₁ ∘ ψ₂)\*M and ψ₂\*(ψ₁\*M) are
  equal but not definitionally equal, so a law indexed by a spacetime and a diffeomorphism would
  have to transport nets along an equality of spacetimes. Indexing by a pair of Lorentzian
  spacetimes and a bijection carrying the proposition `IsRelabelling` makes both sides of each
  law equivalences between the same two nets along the same bijection. The only transports left
  are `regionTransport`s between the algebras of equal regions.
* **Time orientations enter only through their future cones.** A relabelling is required to carry
  future cones onto future cones (`PreservesFutureOrientationTwoSided`), not to pull one
  time-orientation field back to the other.
-/

namespace Hilbert6

open scoped Pointwise ContDiff

/-! ### Region transport and the groupoid of net equivalences -/

namespace AQFT

namespace HaagKastlerCurved

namespace HaagKastlerNet

variable {M : LorentzianSpacetime} (N : HaagKastlerNet M)

/--
The region transport τ_(B,B') : 𝔘(B) → 𝔘(B') between the algebras of equal regions B = B'.

It is the identity of 𝔘(B) transported along the equality, so its underlying map is the cast
`(congrArg N.algebra h).mp` (`regionTransport_apply`), the form in which Axiom 5 states its
identity and composition laws, and it is the identity for a reflexivity proof
(`regionTransport_rfl`).

Blueprint: def:net-region-transport
-/
noncomputable def regionTransport {B B' : Set M.Carrier} (h : B = B') :
    StarAlgEquiv ℂ (N.algebra B) (N.algebra B') :=
  Eq.rec (motive := fun B' _ => StarAlgEquiv ℂ (N.algebra B) (N.algebra B'))
    (StarAlgEquiv.refl ℂ (N.algebra B)) h

/-- The underlying map of the region transport is the cast along the equality of regions.

Blueprint: def:net-region-transport -/
theorem regionTransport_apply {B B' : Set M.Carrier} (h : B = B') (a : N.algebra B) :
    N.regionTransport h a = (congrArg N.algebra h).mp a := by
  subst h; rfl

/-- The region transport along a reflexivity proof is the identity.

Blueprint: def:net-region-transport -/
@[simp] theorem regionTransport_rfl {B : Set M.Carrier} (a : N.algebra B) :
    N.regionTransport (rfl : B = B) a = a :=
  rfl

/-- **Region transport is isotony.** For basis sets B = B', the region transport τ_(B,B') is the
isotony embedding i(B, B').

Blueprint: lmm:net-region-transport-isotony -/
theorem regionTransport_eq_commIsotony {B B' : Set M.Carrier} (h : B = B')
    (hB : M.IsBasisSet B) (hB' : M.IsBasisSet B') (a : N.algebra B) :
    N.regionTransport h a = N.commIsotony hB hB' h.subset a := by
  subst h; exact (DFunLike.congr_fun (N.commIsotony_self hB) a).symm

/-- **Region transport commutes with isotony.** For basis sets B₁ ⊆ B₂ and B₁' ⊆ B₂' with
B₁ = B₁' and B₂ = B₂', τ_(B₂,B₂') ∘ i(B₁, B₂) = i(B₁', B₂') ∘ τ_(B₁,B₁').

The basis-set proofs hB₁', hB₂' and the inclusion h' are binders, not derived from e₁ and e₂, so
that the lemma applies to whatever proofs the caller holds, as in `NetEquivalence.refl`, without
`▸` casts in the statement.

Blueprint: lmm:net-region-transport-isotony -/
theorem regionTransport_commIsotony {B₁ B₂ B₁' B₂' : Set M.Carrier}
    (e₁ : B₁ = B₁') (e₂ : B₂ = B₂')
    (hB₁ : M.IsBasisSet B₁) (hB₂ : M.IsBasisSet B₂)
    (hB₁' : M.IsBasisSet B₁') (hB₂' : M.IsBasisSet B₂')
    (h : B₁ ⊆ B₂) (h' : B₁' ⊆ B₂') (a : N.algebra B₁) :
    N.regionTransport e₂ (N.commIsotony hB₁ hB₂ h a)
      = N.commIsotony hB₁' hB₂' h' (N.regionTransport e₁ a) := by
  subst e₁ e₂; rfl

/-- **Region transports compose**: τ_(B',B'') ∘ τ_(B,B') = τ_(B,B''). Since the transport
depends on the equality only through a proof, any two composites of region transports from 𝔘(B)
to 𝔘(B'') agree.

Blueprint: lmm:net-region-transport-trans -/
theorem regionTransport_trans {B B' B'' : Set M.Carrier} (h : B = B') (h' : B' = B'')
    (a : N.algebra B) :
    N.regionTransport h' (N.regionTransport h a) = N.regionTransport (h.trans h') a := by
  subst h h'; rfl

end HaagKastlerNet

namespace NetEquivalence

variable {M₁ M₂ M₃ : LorentzianSpacetime}

/-- **Extensionality of net equivalences**: two equivalences of nets along the same bijection
are equal if their components agree on every element of every basis-set algebra.

Blueprint: lmm:net-equivalence-ext -/
@[ext] theorem ext {e : M₁.Carrier ≃ M₂.Carrier}
    {he : ∀ ⦃B : Set M₁.Carrier⦄, M₁.IsBasisSet B → M₂.IsBasisSet (⇑e '' B)}
    {N₁ : HaagKastlerNet M₁} {N₂ : HaagKastlerNet M₂} {Θ Θ' : NetEquivalence e he N₁ N₂}
    (h : ∀ ⦃B : Set M₁.Carrier⦄ (hB : M₁.IsBasisSet B) (a : N₁.algebra B),
      Θ.theta hB a = Θ'.theta hB a) :
    Θ = Θ' := by
  cases Θ; cases Θ'
  congr
  funext B hB
  exact StarAlgEquiv.ext (h hB)

/-- **Net equivalences commute with region transport**: for an equivalence Θ along e and basis
sets B = B', Θ_(B') ∘ τ_(B,B') = τ_(e(B),e(B')) ∘ Θ_B.

Blueprint: lmm:net-equivalence-region-transport -/
theorem theta_regionTransport {e : M₁.Carrier ≃ M₂.Carrier}
    {he : ∀ ⦃B : Set M₁.Carrier⦄, M₁.IsBasisSet B → M₂.IsBasisSet (⇑e '' B)}
    {N₁ : HaagKastlerNet M₁} {N₂ : HaagKastlerNet M₂} (Θ : NetEquivalence e he N₁ N₂)
    {B B' : Set M₁.Carrier} (h : B = B') (hB : M₁.IsBasisSet B) (hB' : M₁.IsBasisSet B')
    (a : N₁.algebra B) :
    Θ.theta hB' (N₁.regionTransport h a)
      = N₂.regionTransport (congrArg (⇑e '' ·) h) (Θ.theta hB a) := by
  subst h; rfl

/-- The identity bijection carries basis sets to basis sets. -/
theorem isBasisSet_image_refl ⦃B : Set M₁.Carrier⦄ (hB : M₁.IsBasisSet B) :
    M₁.IsBasisSet (⇑(Equiv.refl M₁.Carrier) '' B) := by
  rwa [Equiv.coe_refl, Set.image_id]

/--
The identity equivalence id_N of a net N with itself, along the identity bijection.

Its component at a basis set B is the region transport τ_(B, id(B)) along id(B) = B
(`Set.image_id`), and its naturality square is `HaagKastlerNet.regionTransport_commIsotony`.

Blueprint: def:net-equivalence-refl
-/
noncomputable def refl (N : HaagKastlerNet M₁) :
    NetEquivalence (Equiv.refl M₁.Carrier) isBasisSet_image_refl N N where
  theta := fun B _ => N.regionTransport (Set.image_id B).symm
  naturality := fun _ _ h₁ h₂ h a =>
    N.regionTransport_commIsotony _ _ h₁ h₂ (isBasisSet_image_refl h₁)
      (isBasisSet_image_refl h₂) h (Set.image_mono h) a

/-- A composite of basis-set-preserving bijections carries basis sets to basis sets. -/
theorem isBasisSet_image_trans {e₁₂ : M₁.Carrier ≃ M₂.Carrier} {e₂₃ : M₂.Carrier ≃ M₃.Carrier}
    (he₁₂ : ∀ ⦃B : Set M₁.Carrier⦄, M₁.IsBasisSet B → M₂.IsBasisSet (⇑e₁₂ '' B))
    (he₂₃ : ∀ ⦃B : Set M₂.Carrier⦄, M₂.IsBasisSet B → M₃.IsBasisSet (⇑e₂₃ '' B))
    ⦃B : Set M₁.Carrier⦄ (hB : M₁.IsBasisSet B) :
    M₃.IsBasisSet (⇑(e₁₂.trans e₂₃) '' B) := by
  rw [Equiv.coe_trans, Set.image_comp]
  exact he₂₃ (he₁₂ hB)

variable {e₁₂ : M₁.Carrier ≃ M₂.Carrier} {e₂₃ : M₂.Carrier ≃ M₃.Carrier}
  {he₁₂ : ∀ ⦃B : Set M₁.Carrier⦄, M₁.IsBasisSet B → M₂.IsBasisSet (⇑e₁₂ '' B)}
  {he₂₃ : ∀ ⦃B : Set M₂.Carrier⦄, M₂.IsBasisSet B → M₃.IsBasisSet (⇑e₂₃ '' B)}
  {N₁ : HaagKastlerNet M₁} {N₂ : HaagKastlerNet M₂} {N₃ : HaagKastlerNet M₃}

/-- **Naturality of the composite equivalence.** With Θ_B = τ_B ∘ (Θ₂₃)_(e₁₂(B)) ∘ (Θ₁₂)_B,
τ_B the region transport of N₃ along e₂₃(e₁₂(B)) = (e₂₃ ∘ e₁₂)(B), for basis sets B₁ ⊆ B₂,
Θ_(B₂) ∘ i₁(B₁, B₂) = i₃((e₂₃ ∘ e₁₂)(B₁), (e₂₃ ∘ e₁₂)(B₂)) ∘ Θ_(B₁).

The implicit binders are the indices fixed by Θ₁₂ and Θ₂₃; the remaining binders are exactly those
of the `naturality` field of `NetEquivalence` that this lemma fills in `NetEquivalence.trans`.

Blueprint: lmm:net-equivalence-trans-naturality -/
theorem trans_naturality (Θ₁₂ : NetEquivalence e₁₂ he₁₂ N₁ N₂)
    (Θ₂₃ : NetEquivalence e₂₃ he₂₃ N₂ N₃)
    ⦃B₁ B₂ : Set M₁.Carrier⦄ (h₁ : M₁.IsBasisSet B₁) (h₂ : M₁.IsBasisSet B₂) (h : B₁ ⊆ B₂)
    (a : N₁.algebra B₁) :
    N₃.regionTransport (Set.image_comp e₂₃ e₁₂ B₂).symm
        (Θ₂₃.theta (he₁₂ h₂) (Θ₁₂.theta h₂ (N₁.commIsotony h₁ h₂ h a)))
      = N₃.commIsotony (isBasisSet_image_trans he₁₂ he₂₃ h₁) (isBasisSet_image_trans he₁₂ he₂₃ h₂)
          (Set.image_mono h)
          (N₃.regionTransport (Set.image_comp e₂₃ e₁₂ B₁).symm
            (Θ₂₃.theta (he₁₂ h₁) (Θ₁₂.theta h₁ a))) := by
  rw [Θ₁₂.naturality h₁ h₂ h, Θ₂₃.naturality (he₁₂ h₁) (he₁₂ h₂) (Set.image_mono h)]
  exact N₃.regionTransport_commIsotony _ _ _ _ _ _ _ _ _

/--
The composite Θ₂₃ ∘ Θ₁₂ of an equivalence Θ₁₂ of N₁ with N₂ along e₁₂ and an equivalence Θ₂₃ of
N₂ with N₃ along e₂₃: the equivalence of N₁ with N₃ along e₂₃ ∘ e₁₂ (`Equiv.trans`, with e₁₂
first) whose component at a basis set B is τ_B ∘ (Θ₂₃)_(e₁₂(B)) ∘ (Θ₁₂)_B, with τ_B the region
transport of N₃ along e₂₃(e₁₂(B)) = (e₂₃ ∘ e₁₂)(B).

Blueprint: def:net-equivalence-trans
-/
noncomputable def trans (Θ₁₂ : NetEquivalence e₁₂ he₁₂ N₁ N₂)
    (Θ₂₃ : NetEquivalence e₂₃ he₂₃ N₂ N₃) :
    NetEquivalence (e₁₂.trans e₂₃) (isBasisSet_image_trans he₁₂ he₂₃) N₁ N₃ where
  theta := fun B hB =>
    ((Θ₁₂.theta hB).trans (Θ₂₃.theta (he₁₂ hB))).trans
      (N₃.regionTransport (Set.image_comp e₂₃ e₁₂ B).symm)
  naturality := fun _ _ h₁ h₂ h a => trans_naturality Θ₁₂ Θ₂₃ h₁ h₂ h a

end NetEquivalence

end HaagKastlerCurved

end AQFT

/-! ### Relabellings -/

namespace Spacetime

/--
The isometry Ψ_(ψ,h) : M₁ → M₂ of a relabelling: a diffeomorphism ψ of the manifold of M₂, read
as a cross-metric isometry from M₁ to M₂, given an equality h : ψ\*M₂ = M₁ of spacetimes.

It is the tautological isometry ψ : ψ\*M₂ → M₂ (`pullbackCrossIsometry`) transported along h, so
pointwise it is ψ (`relabellingIsometry_apply`).

Blueprint: def:relabelling-isometry
-/
noncomputable def relabellingIsometry {M₁ M₂ : Spacetime} (ψ : Diffeo M₂ M₂)
    (h : M₂.pullback ψ = M₁) : CrossIsometry M₁ M₂ :=
  Eq.rec (motive := fun X _ => CrossIsometry X M₂) (pullbackCrossIsometry M₂ ψ) h

/-- **The isometry of a relabelling, pointwise**: Ψ_(ψ,h)(x) = ψ(x̄), where x̄ is x transported
to the carrier of ψ\*M₂ along h.

Blueprint: lmm:relabelling-isometry-apply -/
theorem relabellingIsometry_apply {M₁ M₂ : Spacetime} (ψ : Diffeo M₂ M₂)
    (h : M₂.pullback ψ = M₁) (x : M₁.Carrier) :
    (relabellingIsometry ψ h).toDiffeo x = ψ (cast (congrArg Spacetime.Carrier h).symm x) := by
  subst h; rfl

/-- **The isometry of a self-relabelling**: for h : ψ\*M = M, Ψ_(ψ,h) = ψ as diffeomorphisms
of M.

Blueprint: lmm:relabelling-isometry-self -/
theorem relabellingIsometry_self {M : Spacetime} (ψ : Diffeo M M) (h : M.pullback ψ = M) :
    (relabellingIsometry ψ h).toDiffeo = ψ :=
  Diffeomorph.ext fun x => (relabellingIsometry_apply ψ h x).trans (congrArg ψ (cast_eq _ x))

namespace LorentzianSpacetime

/--
A relabelling from L₁ to L₂: a bijection e of carriers that is a diffeomorphism of the manifold
of L₂ connected to the identity, is an isometry from the metric of L₁ to that of L₂, and carries
the future cones of L₁ onto those of L₂.

Precisely, there are ψ in the identity component Diff₀(M₂) (`DiffeoGroup.identityComponent`) and
an equality h : ψ\*M₂ = M₁ of the underlying spacetimes such that e(x) = Ψ_(ψ,h)(x) for every x
(`relabellingIsometry`), and Ψ_(ψ,h) satisfies the two-sided orientation hypothesis from (g₁, t₁)
to (g₂, t₂) (`PreservesFutureOrientationTwoSided`). The time orientation t₁ is not required to be
ψ\*t₂, only to have the same future cones.

Blueprint: def:relabelling
-/
def IsRelabelling (L₁ L₂ : LorentzianSpacetime) (e : L₁.Carrier ≃ L₂.Carrier) : Prop :=
  ∃ ψ ∈ DiffeoGroup.identityComponent L₂.toSpacetime,
    ∃ h : L₂.toSpacetime.pullback ψ.toDiffeo = L₁.toSpacetime,
      (∀ x : L₁.Carrier, e x = (relabellingIsometry ψ.toDiffeo h).toDiffeo x) ∧
        PreservesFutureOrientationTwoSided (relabellingIsometry ψ.toDiffeo h).toDiffeo
          L₁.timeOrientation L₂.timeOrientation

variable {L L₁ L₂ L₃ : LorentzianSpacetime}

/-- **Relabellings preserve basis sets**: a relabelling e from L₁ to L₂ carries the causal
diamonds of L₁ to causal diamonds of L₂. This is the basis-set hypothesis of `NetEquivalence`
for the interfaces `toAbstractIdentityComponent` of L₁ and L₂.

Blueprint: lmm:relabelling-basis-sets -/
theorem IsRelabelling.isBasisSet_image {e : L₁.Carrier ≃ L₂.Carrier}
    (he : IsRelabelling L₁ L₂ e) :
    ∀ ⦃B : Set L₁.toAbstractIdentityComponent.Carrier⦄,
      L₁.toAbstractIdentityComponent.IsBasisSet B →
        L₂.toAbstractIdentityComponent.IsBasisSet (⇑e '' B) := by
  obtain ⟨ψ, -, h, he, hor⟩ := he
  intro B hB
  have hEq : (⇑e '' B : Set L₂.Carrier) = (relabellingIsometry ψ.toDiffeo h).toDiffeo '' B :=
    Set.image_congr fun x _ => he x
  have key := CrossIsometry.alexandrovBasis_image _ L₁.timeOrientation L₂.timeOrientation hor hB
  rw [← hEq] at key
  exact key

/-- **The pullback bijection is a relabelling**: for ψ ∈ Diff₀(M), the diffeomorphism ψ, read as
a bijection from the carrier of ψ\*L to that of L (`pullbackCarrierEquiv`), is a relabelling from
ψ\*L to L.

Blueprint: lmm:relabelling-pullback -/
theorem isRelabelling_pullback (L : LorentzianSpacetime) {ψ : DiffeoGroup L.toSpacetime}
    (hψ : ψ ∈ DiffeoGroup.identityComponent L.toSpacetime) :
    IsRelabelling (L.pullback ψ.toDiffeo) L (L.pullbackCarrierEquiv ψ.toDiffeo) :=
  ⟨ψ, hψ, rfl, fun _ => rfl,
    pullback_preservesFutureOrientationTwoSided L.toSpacetime ψ.toDiffeo L.timeOrientation⟩

/-- **Identities are relabellings**: the identity bijection of the carrier of L is a relabelling
from L to L.

Blueprint: lmm:relabelling-refl -/
theorem isRelabelling_refl (L : LorentzianSpacetime) :
    IsRelabelling L L (Equiv.refl L.Carrier) := by
  have h : L.toSpacetime.pullback (1 : DiffeoGroup L.toSpacetime).toDiffeo = L.toSpacetime :=
    pullback_refl L.toSpacetime
  refine ⟨1, one_mem _, h, fun x => ?_, ?_⟩
  · exact (congrArg (fun f => f x) (relabellingIsometry_self _ h)).symm
  · rw [relabellingIsometry_self]
    exact preservesFutureOrientationTwoSided_refl_self _ _

/-- **Composites of relabellings**: if e₁₂ is a relabelling from L₁ to L₂ and e₂₃ one from L₂
to L₃, then e₂₃ ∘ e₁₂ is a relabelling from L₁ to L₃.

Blueprint: lmm:relabelling-trans -/
theorem IsRelabelling.trans {e₁₂ : L₁.Carrier ≃ L₂.Carrier} {e₂₃ : L₂.Carrier ≃ L₃.Carrier}
    (h₁₂ : IsRelabelling L₁ L₂ e₁₂) (h₂₃ : IsRelabelling L₂ L₃ e₂₃) :
    IsRelabelling L₁ L₃ (e₁₂.trans e₂₃) := by
  obtain ⟨M₁, t₁, a₁⟩ := L₁
  obtain ⟨M₂, t₂, a₂⟩ := L₂
  obtain ⟨ψ₂, hψ₂, h₂, he₂, hor₂⟩ := h₂₃
  dsimp only at h₂
  subst h₂
  obtain ⟨ψ₁, hψ₁, h₁, he₁, hor₁⟩ := h₁₂
  dsimp only at h₁
  subst h₁
  let φ : DiffeoGroup L₃.toSpacetime := ψ₁
  have hφ : φ ∈ DiffeoGroup.identityComponent L₃.toSpacetime := hψ₁
  have h : L₃.toSpacetime.pullback (ψ₂ * φ).toDiffeo
      = (L₃.toSpacetime.pullback ψ₂.toDiffeo).pullback ψ₁.toDiffeo :=
    pullback_trans L₃.toSpacetime ψ₂.toDiffeo φ.toDiffeo
  refine ⟨ψ₂ * φ, mul_mem hψ₂ hφ, h, ?_⟩
  have hΨ : (relabellingIsometry (ψ₂ * φ).toDiffeo h).toDiffeo
      = (relabellingIsometry ψ₁.toDiffeo rfl).toDiffeo.trans
          (relabellingIsometry ψ₂.toDiffeo rfl).toDiffeo :=
    Diffeomorph.ext fun x =>
      (relabellingIsometry_apply _ h x).trans (congrArg _ (cast_eq _ _))
  refine ⟨fun x => ?_, hΨ ▸ hor₁.trans hor₂⟩
  rw [hΨ, Equiv.trans_apply, he₁, he₂]
  rfl

/-- **Inverses of relabellings**: if e is a relabelling from L₁ to L₂, then e⁻¹ is a relabelling
from L₂ to L₁.

Blueprint: lmm:relabelling-symm -/
theorem IsRelabelling.symm {e : L₁.Carrier ≃ L₂.Carrier} (h : IsRelabelling L₁ L₂ e) :
    IsRelabelling L₂ L₁ e.symm := by
  obtain ⟨M₁, t₁, a₁⟩ := L₁
  obtain ⟨ψ, hψ, h, he, hor⟩ := h
  dsimp only at h
  subst h
  let φ : DiffeoGroup (L₂.toSpacetime.pullback ψ.toDiffeo) := ψ⁻¹
  have hφ : φ ∈ DiffeoGroup.identityComponent (L₂.toSpacetime.pullback ψ.toDiffeo) :=
    inv_mem hψ
  have h' : (L₂.toSpacetime.pullback ψ.toDiffeo).pullback φ.toDiffeo = L₂.toSpacetime :=
    (pullback_trans L₂.toSpacetime ψ.toDiffeo ψ⁻¹.toDiffeo).symm.trans (by
      rw [DiffeoGroup.toDiffeo_inv, Diffeomorph.symm_trans_self, pullback_refl])
  refine ⟨φ, hφ, h', ?_⟩
  have hΨ : (relabellingIsometry φ.toDiffeo h').toDiffeo
      = (relabellingIsometry ψ.toDiffeo rfl).toDiffeo.symm :=
    Diffeomorph.ext fun x =>
      (relabellingIsometry_apply _ h' x).trans (congrArg _ (cast_eq _ _))
  refine ⟨fun x => ?_, hΨ ▸ hor.symm⟩
  rw [hΨ, Equiv.symm_apply_eq, he]
  exact ((relabellingIsometry ψ.toDiffeo rfl).toDiffeo.apply_symm_apply x).symm

/-- **Isometries preserving the future cones are self-relabellings**: if ψ ∈ Diff₀(M) is an
isometry of the metric g of L and satisfies the two-sided orientation hypothesis from (g, t) to
(g, t), then ψ is a relabelling from L to L.

Blueprint: lmm:relabelling-self -/
theorem isRelabelling_self (L : LorentzianSpacetime) {ψ : DiffeoGroup L.toSpacetime}
    (hψ : ψ ∈ DiffeoGroup.identityComponent L.toSpacetime)
    (hiso : ∀ (x : L.Carrier) (v w : TangentSpace L.toSpacetime.model x),
      L.toSpacetime.val (ψ.toDiffeo x)
          (mfderiv L.toSpacetime.model L.toSpacetime.model ψ.toDiffeo x v)
          (mfderiv L.toSpacetime.model L.toSpacetime.model ψ.toDiffeo x w)
        = L.toSpacetime.val x v w)
    (hor : PreservesFutureOrientationTwoSided ψ.toDiffeo L.timeOrientation L.timeOrientation) :
    IsRelabelling L L ψ.toDiffeo.toEquiv := by
  refine ⟨ψ, hψ, L.toSpacetime.pullback_eq_self_of_preserves ψ.toDiffeo hiso, ?_⟩
  rw [relabellingIsometry_self]
  exact ⟨fun _ => rfl, hor⟩

/-- **Isometries of Axiom 5 are relabellings**: the underlying diffeomorphism of an isometry φ in
the oriented identity component (the group of Axiom 5), as a bijection L → L, is a relabelling
from L to L.

Blueprint: lmm:axiom-5-isometry-relabelling -/
theorem isRelabelling_of_mem_orientedIdentityComponent (L : LorentzianSpacetime)
    {φ : Isometry L.toSpacetime}
    (hφ : φ ∈ Isometry.orientedIdentityComponent L.toSpacetime L.timeOrientation) :
    IsRelabelling L L φ.toDiffeo.toEquiv := by
  have hor := Isometry.mem_futureOrientationPreserving.mp hφ.2
  exact isRelabelling_self L (ψ := DiffeoGroup.ofDiffeo φ.toDiffeo)
    (Isometry.ofDiffeo_mem_identityComponent_of_mem_orientedIdentityComponent hφ) φ.preserves
    ⟨hor.1, hor.2⟩

/-- The underlying isometry of an element φ of the group of Axiom 5 of
`toAbstractIdentityComponent`, the oriented identity component.

Blueprint: def:general-covariance-axiom-5-family -/
abbrev isometryOfIsom (L : LorentzianSpacetime) (φ : L.toAbstractIdentityComponent.Isom) :
    Isometry L.toSpacetime :=
  Subtype.val (p := (· ∈ Isometry.orientedIdentityComponent L.toSpacetime L.timeOrientation)) φ

/-- The image of a region under the underlying bijection of an element φ of the group of Axiom 5
is its image φ • B under the action of the interface.

Blueprint: def:general-covariance-axiom-5-family -/
theorem image_isometryOfIsom_eq_smul (L : LorentzianSpacetime)
    (φ : L.toAbstractIdentityComponent.Isom) (B : Set L.toAbstractIdentityComponent.Carrier) :
    ⇑(L.isometryOfIsom φ).toDiffeo.toEquiv '' B = φ • B :=
  (Isometry.smul_set_eq_image (L.isometryOfIsom φ) B).symm

end LorentzianSpacetime

end Spacetime

/-! ### General covariance structures -/

namespace AQFT

namespace HaagKastlerCurved

open Spacetime.LorentzianSpacetime

/-- **Axiom 5's isometries preserve exactly the basis sets**: φ • B is a basis set if and only if
B is.

Blueprint: lmm:isom-smul-basis-set-iff -/
theorem LorentzianSpacetime.isBasisSet_smul_iff (M : LorentzianSpacetime) (φ : M.Isom)
    (B : Set M.Carrier) :
    M.IsBasisSet (φ • B) ↔ M.IsBasisSet B :=
  ⟨fun h => inv_smul_smul φ B ▸ M.isBasisSet_smul φ⁻¹ h, M.isBasisSet_smul φ⟩

/--
A general covariance structure for a net theory 𝔘: a chosen equivalence of nets Θ_e of 𝔘_(L₁)
with 𝔘_(L₂) along every relabelling e from L₁ to L₂, with an identity law and a composition law.

The basis-set hypothesis of each Θ_e is `IsRelabelling.isBasisSet_image`. The laws say that
Θ_id is the identity equivalence (`NetEquivalence.refl`) and Θ_(e₂₃ ∘ e₁₂) = Θ_(e₂₃) ∘ Θ_(e₁₂)
(`NetEquivalence.trans`). Both are equations between equivalences of the same two nets along the
same bijection. By Leibniz equivalence a relabelling of the background is a gauge redundancy, and
the laws make the equivalences a coherent action of the relabellings on the theory.

**Restriction:** general covariance relates nets only along diffeomorphisms of one manifold
connected to the identity; the intended general form asks for an equivalence along every isometry
between spacetimes on possibly different manifolds, including large diffeomorphisms, that
preserves a spatial orientation and the time orientation, and is waiting on orientation as data
in `Spacetime.LorentzianSpacetime`.

Blueprint: def:general-covariance-structure
-/
structure GeneralCovarianceStructure (𝔘 : NetTheory) where
  /-- The chosen equivalence Θ_e of 𝔘_(L₁) with 𝔘_(L₂) along a relabelling e from L₁ to L₂. -/
  equiv : ∀ {L₁ L₂ : Spacetime.LorentzianSpacetime} (e : L₁.Carrier ≃ L₂.Carrier)
    (he : IsRelabelling L₁ L₂ e), NetEquivalence e he.isBasisSet_image (𝔘 L₁) (𝔘 L₂)
  /-- Identity law: Θ_id is the identity equivalence of 𝔘_L. -/
  equiv_refl : ∀ L : Spacetime.LorentzianSpacetime,
    equiv (Equiv.refl L.Carrier) (isRelabelling_refl L) = NetEquivalence.refl (𝔘 L)
  /-- Composition law: Θ_(e₂₃ ∘ e₁₂) = Θ_(e₂₃) ∘ Θ_(e₁₂). -/
  equiv_trans : ∀ {L₁ L₂ L₃ : Spacetime.LorentzianSpacetime} (e₁₂ : L₁.Carrier ≃ L₂.Carrier)
    (e₂₃ : L₂.Carrier ≃ L₃.Carrier) (h₁₂ : IsRelabelling L₁ L₂ e₁₂)
    (h₂₃ : IsRelabelling L₂ L₃ e₂₃),
    equiv (e₁₂.trans e₂₃) (h₁₂.trans h₂₃) = (equiv e₁₂ h₁₂).trans (equiv e₂₃ h₂₃)

/--
General covariance: a net theory assigns equivalent nets to backgrounds related by a relabelling,
coherently.

A net theory 𝔘 is generally covariant when it admits a general covariance structure
(`GeneralCovarianceStructure`): for all Lorentzian spacetimes L₁, L₂ and every relabelling ψ from
L₁ to L₂ (`IsRelabelling`), a diffeomorphism of the manifold connected to the identity that is an
isometry from the metric of L₁ to that of L₂ and carries future cones onto future cones, a chosen
equivalence Θ_ψ of 𝔘_(L₁) with 𝔘_(L₂) along ψ, with Θ_id the identity and
Θ_(ψ₁ ∘ ψ₂) = Θ_(ψ₁) ∘ Θ_(ψ₂). The basic case is the pullback: ψ is a relabelling from ψ\*L to L
(`isRelabelling_pullback`), so the structure gives an equivalence of 𝔘_(ψ\*L) with 𝔘_L along ψ.

This is a postulate, not a consequence of the axioms of a net, which each constrain a single net
over a single spacetime. It encodes Leibniz equivalence, the resolution of the hole argument. It is
a property of the theory L ↦ 𝔘_L, not an extra field of `HaagKastlerNet`.

**Restriction:** general covariance relates nets only along diffeomorphisms of one manifold
connected to the identity; the intended general form relates isometric spacetimes on different
manifolds and under large diffeomorphisms, along isometries preserving a spatial orientation and
the time orientation, and is waiting on orientation as data in `Spacetime.LorentzianSpacetime`.

Blueprint: def:general-covariance-in-curved-spacetime
-/
def IsGenerallyCovariant (𝔘 : NetTheory) : Prop :=
  Nonempty (GeneralCovarianceStructure 𝔘)

/-! ### Consistency -/

/-- The trivial net theory: the trivial net (ℂ for every region, identity maps throughout) over
the interface of every Lorentzian spacetime.

Blueprint: def:trivial-net-theory -/
noncomputable def trivialNetTheory : NetTheory :=
  fun L => trivialHaagKastlerNet L.toAbstractIdentityComponent

/-- The identity equivalence of trivial nets along a basis-set-preserving bijection e: every
component is the identity of ℂ. Its naturality square commutes because the isotony embeddings of
trivial nets are identities.

Blueprint: def:trivial-net-equivalence -/
noncomputable def NetEquivalence.trivial {M₁ M₂ : LorentzianSpacetime}
    (e : M₁.Carrier ≃ M₂.Carrier)
    (he : ∀ ⦃B : Set M₁.Carrier⦄, M₁.IsBasisSet B → M₂.IsBasisSet (⇑e '' B)) :
    NetEquivalence e he (trivialHaagKastlerNet M₁) (trivialHaagKastlerNet M₂) where
  theta := fun _ _ => StarAlgEquiv.refl ℂ ℂ
  naturality := fun _ _ _ _ _ _ => rfl

/-- **Equivalences of trivial nets are unique**: any two equivalences of the trivial net over M₁
with the trivial net over M₂ along e are equal.

Blueprint: lmm:trivial-net-equivalence-unique -/
theorem NetEquivalence.eq_of_trivialHaagKastlerNet {M₁ M₂ : LorentzianSpacetime}
    {e : M₁.Carrier ≃ M₂.Carrier}
    {he : ∀ ⦃B : Set M₁.Carrier⦄, M₁.IsBasisSet B → M₂.IsBasisSet (⇑e '' B)}
    (Θ Θ' : NetEquivalence e he (trivialHaagKastlerNet M₁) (trivialHaagKastlerNet M₂)) :
    Θ = Θ' := by
  refine NetEquivalence.ext fun B hB a => ?_
  have key : ∀ (f : StarAlgEquiv ℂ ℂ ℂ) (z : ℂ), f z = z := fun f z =>
    AlgHomClass.commutes f z
  exact (key (Θ.theta hB) a).trans (key (Θ'.theta hB) a).symm

/-- **The trivial net theory has a general covariance structure** in which every Θ_e is the
identity equivalence of trivial nets along e.

Blueprint: thrm:trivial-net-theory-generally-covariant -/
theorem exists_generalCovarianceStructure_trivialNetTheory :
    ∃ Θ : GeneralCovarianceStructure trivialNetTheory,
      ∀ (L₁ L₂ : Spacetime.LorentzianSpacetime) (e : L₁.Carrier ≃ L₂.Carrier)
        (he : IsRelabelling L₁ L₂ e),
        Θ.equiv e he = NetEquivalence.trivial (M₁ := L₁.toAbstractIdentityComponent)
          (M₂ := L₂.toAbstractIdentityComponent) e he.isBasisSet_image := by
  refine ⟨⟨fun {L₁ L₂} e he => NetEquivalence.trivial (M₁ := L₁.toAbstractIdentityComponent)
      (M₂ := L₂.toAbstractIdentityComponent) e he.isBasisSet_image,
    fun _ => NetEquivalence.eq_of_trivialHaagKastlerNet _ _,
    fun _ _ _ _ => NetEquivalence.eq_of_trivialHaagKastlerNet _ _⟩,
    fun _ _ _ _ => NetEquivalence.eq_of_trivialHaagKastlerNet _ _⟩

/-- **The trivial net theory is generally covariant.**

Blueprint: thrm:trivial-net-theory-generally-covariant -/
theorem isGenerallyCovariant_trivialNetTheory : IsGenerallyCovariant trivialNetTheory :=
  exists_generalCovarianceStructure_trivialNetTheory.elim fun Θ _ => ⟨Θ⟩

namespace GeneralCovarianceStructure

variable {𝔘 : NetTheory} (Θ : GeneralCovarianceStructure 𝔘) (L : Spacetime.LorentzianSpacetime)

/-- **Relabellings of a spacetime act on its net, identity**: α_id(B)(a) = τ_(B, id(B))(a), with
α_ψ = Θ_ψ for ψ ∈ Diff(M) a relabelling from L to L.

Blueprint: thrm:general-covariance-self-action -/
theorem selfAction_one {B : Set L.Carrier} (hB : L.toAbstractIdentityComponent.IsBasisSet B)
    (a : (𝔘 L).algebra B) :
    (Θ.equiv (1 : Spacetime.DiffeoGroup L.toSpacetime).toDiffeo.toEquiv
        (isRelabelling_refl L)).theta hB a
      = (𝔘 L).regionTransport (Set.image_id B).symm a :=
  congrArg (fun Φ => NetEquivalence.theta Φ hB a) (Θ.equiv_refl L)

/-- **Relabellings of a spacetime act on its net, composition**:
α_(ψ₁ψ₂)(B)(a) = τ(α_(ψ₁)(ψ₂(B))(α_(ψ₂)(B)(a))), with τ the region transport along
ψ₁(ψ₂(B)) = (ψ₁ ∘ ψ₂)(B).

Blueprint: thrm:general-covariance-self-action -/
theorem selfAction_mul {ψ₁ ψ₂ : Spacetime.DiffeoGroup L.toSpacetime}
    (hψ₁ : IsRelabelling L L ψ₁.toDiffeo.toEquiv) (hψ₂ : IsRelabelling L L ψ₂.toDiffeo.toEquiv)
    {B : Set L.Carrier} (hB : L.toAbstractIdentityComponent.IsBasisSet B)
    (a : (𝔘 L).algebra B) :
    (Θ.equiv (ψ₁ * ψ₂).toDiffeo.toEquiv (hψ₂.trans hψ₁)).theta hB a
      = (𝔘 L).regionTransport (Set.image_comp ψ₁.toDiffeo.toEquiv ψ₂.toDiffeo.toEquiv B).symm
          ((Θ.equiv ψ₁.toDiffeo.toEquiv hψ₁).theta (hψ₂.isBasisSet_image hB)
            ((Θ.equiv ψ₂.toDiffeo.toEquiv hψ₂).theta hB a)) :=
  congrArg (fun Φ => NetEquivalence.theta Φ hB a)
    (Θ.equiv_trans ψ₂.toDiffeo.toEquiv ψ₁.toDiffeo.toEquiv hψ₂ hψ₁)

/-- **Relabellings of a spacetime act on its net, isotony**:
α_ψ(B₂)(i(B₁, B₂)(b)) = i(ψ(B₁), ψ(B₂))(α_ψ(B₁)(b)).

Blueprint: thrm:general-covariance-self-action -/
theorem selfAction_commIsotony {ψ : Spacetime.DiffeoGroup L.toSpacetime}
    (hψ : IsRelabelling L L ψ.toDiffeo.toEquiv) {B₁ B₂ : Set L.Carrier}
    (hB₁ : L.toAbstractIdentityComponent.IsBasisSet B₁)
    (hB₂ : L.toAbstractIdentityComponent.IsBasisSet B₂) (h : B₁ ⊆ B₂)
    (b : (𝔘 L).algebra B₁) :
    (Θ.equiv ψ.toDiffeo.toEquiv hψ).theta hB₂ ((𝔘 L).commIsotony hB₁ hB₂ h b)
      = (𝔘 L).commIsotony (hψ.isBasisSet_image hB₁) (hψ.isBasisSet_image hB₂)
          (Set.image_mono h) ((Θ.equiv ψ.toDiffeo.toEquiv hψ).theta hB₁ b) :=
  (Θ.equiv ψ.toDiffeo.toEquiv hψ).naturality hB₁ hB₂ h b

open Classical in
/--
The Axiom 5 family α of a general covariance structure Θ on the net 𝔘_L.

For φ in the group of Axiom 5, with underlying bijection e_φ, a relabelling from L to L
(`isRelabelling_of_mem_orientedIdentityComponent`), and a region B,
α_φ(B) = τ_(e_φ(B), φ • B) ∘ Θ_(e_φ)(B) if B is a basis set and α_φ(B) = `covEquiv φ B`, the
net's own choice of Axiom 5 maps, otherwise. Axiom 5 asks for a map at every region, while Θ_(e_φ)
has components only at basis sets.

Blueprint: def:general-covariance-axiom-5-family
-/
noncomputable def axiom5Family (φ : L.toAbstractIdentityComponent.Isom)
    (B : Set L.toAbstractIdentityComponent.Carrier) :
    StarAlgEquiv ℂ ((𝔘 L).algebra B) ((𝔘 L).algebra (φ • B)) :=
  if hB : L.toAbstractIdentityComponent.IsBasisSet B then
    ((Θ.equiv (L.isometryOfIsom φ).toDiffeo.toEquiv
        (isRelabelling_of_mem_orientedIdentityComponent L φ.property)).theta hB).trans
      ((𝔘 L).regionTransport (L.image_isometryOfIsom_eq_smul φ B))
  else (𝔘 L).covEquiv φ B

/-- **The Axiom 5 family, identity**: α_1(B)(a) = τ_(B, 1 • B)(a), the transport along
`one_smul`. This is condition (1) of Axiom 5.

Blueprint: lmm:general-covariance-axiom-5-one -/
theorem axiom5Family_one (B : Set L.toAbstractIdentityComponent.Carrier)
    (a : (𝔘 L).algebra B) :
    Θ.axiom5Family L 1 B a = (𝔘 L).regionTransport (one_smul _ B).symm a := by
  by_cases hB : L.toAbstractIdentityComponent.IsBasisSet B
  · simp only [axiom5Family, hB, ↓reduceDIte, StarAlgEquiv.trans_apply]
    have h := congrArg (fun T => NetEquivalence.theta T hB a) (Θ.equiv_refl L)
    exact (congrArg ((𝔘 L).regionTransport _) h).trans ((𝔘 L).regionTransport_trans _ _ a)
  · simp only [axiom5Family, hB, ↓reduceDIte]
    exact ((𝔘 L).covEquiv_one B a).trans ((𝔘 L).regionTransport_apply _ a).symm

/-- **The Axiom 5 family, composition**: α_(φ'φ)(B)(a) = τ(α_(φ')(φ • B)(α_φ(B)(a))), with τ the
transport along `mul_smul`. This is condition (2) of Axiom 5.

Blueprint: lmm:general-covariance-axiom-5-mul -/
theorem axiom5Family_mul (φ φ' : L.toAbstractIdentityComponent.Isom)
    (B : Set L.toAbstractIdentityComponent.Carrier)
    (a : (𝔘 L).algebra B) :
    Θ.axiom5Family L (φ' * φ) B a
      = (𝔘 L).regionTransport (mul_smul φ' φ B).symm
          (Θ.axiom5Family L φ' (φ • B) (Θ.axiom5Family L φ B a)) := by
  by_cases hB : L.toAbstractIdentityComponent.IsBasisSet B
  · have hφB := L.toAbstractIdentityComponent.isBasisSet_smul φ hB
    simp only [axiom5Family, hB, hφB, ↓reduceDIte, StarAlgEquiv.trans_apply]
    have hφ : IsRelabelling L L (L.isometryOfIsom φ).toDiffeo.toEquiv :=
      isRelabelling_of_mem_orientedIdentityComponent L φ.property
    have hφ' : IsRelabelling L L (L.isometryOfIsom φ').toDiffeo.toEquiv :=
      isRelabelling_of_mem_orientedIdentityComponent L φ'.property
    have h : (Θ.equiv (L.isometryOfIsom (φ' * φ)).toDiffeo.toEquiv
          (isRelabelling_of_mem_orientedIdentityComponent L (φ' * φ).property)).theta hB a
        = (𝔘 L).regionTransport (Set.image_comp _ _ B).symm
            ((Θ.equiv _ hφ').theta (hφ.isBasisSet_image hB) ((Θ.equiv _ hφ).theta hB a)) :=
      congrArg (fun T => NetEquivalence.theta T hB a) (Θ.equiv_trans _ _ hφ hφ')
    have h2 := (Θ.equiv _ hφ').theta_regionTransport (L.image_isometryOfIsom_eq_smul φ B)
      (hφ.isBasisSet_image hB) hφB ((Θ.equiv _ hφ).theta hB a)
    exact (congrArg ((𝔘 L).regionTransport _) h).trans (((𝔘 L).regionTransport_trans _ _ _).trans
      ((congrArg ((𝔘 L).regionTransport _) ((congrArg ((𝔘 L).regionTransport _) h2).trans
        ((𝔘 L).regionTransport_trans _ _ _))).trans ((𝔘 L).regionTransport_trans _ _ _)).symm)
  · have hφB : ¬ L.toAbstractIdentityComponent.IsBasisSet (φ • B) := fun h =>
      hB ((HaagKastlerCurved.LorentzianSpacetime.isBasisSet_smul_iff _ φ B).mp h)
    simp only [axiom5Family, hB, hφB, ↓reduceDIte]
    rw [(𝔘 L).covEquiv_mul φ φ' B a, (𝔘 L).regionTransport_apply]

/-- **The Axiom 5 family, isotony**: for basis sets B₁ ⊆ B₂,
α_φ(B₂)(i(B₁, B₂)(b)) = i(φ • B₁, φ • B₂)(α_φ(B₁)(b)). This is condition (3) of Axiom 5.

Blueprint: lmm:general-covariance-axiom-5-isotony -/
theorem axiom5Family_commIsotony (φ : L.toAbstractIdentityComponent.Isom)
    {B₁ B₂ : Set L.toAbstractIdentityComponent.Carrier}
    (hB₁ : L.toAbstractIdentityComponent.IsBasisSet B₁)
    (hB₂ : L.toAbstractIdentityComponent.IsBasisSet B₂) (h : B₁ ⊆ B₂)
    (b : (𝔘 L).algebra B₁) :
    Θ.axiom5Family L φ B₂ ((𝔘 L).commIsotony hB₁ hB₂ h b)
      = (𝔘 L).commIsotony (L.toAbstractIdentityComponent.isBasisSet_smul φ hB₁)
          (L.toAbstractIdentityComponent.isBasisSet_smul φ hB₂) (Set.smul_set_mono h)
          (Θ.axiom5Family L φ B₁ b) := by
  have hφ : IsRelabelling L L (L.isometryOfIsom φ).toDiffeo.toEquiv :=
    isRelabelling_of_mem_orientedIdentityComponent L φ.property
  simp only [axiom5Family, hB₁, hB₂, ↓reduceDIte, StarAlgEquiv.trans_apply]
  exact (congrArg ((𝔘 L).regionTransport _) ((Θ.equiv _ hφ).naturality hB₁ hB₂ h b)).trans
    ((𝔘 L).regionTransport_commIsotony _ _ _ _ _ _ _ _ _)

/-- **General covariance gives Axiom 5**: the Axiom 5 family α of Θ witnesses Axiom 5 for the
net 𝔘_L, its local algebras and isotony embeddings, for the whole group of Axiom 5.

The statement is the body of `IsometricCovariance (𝔘 L).U (𝔘 L).isotony` at the witness
α = `Θ.axiom5Family L`, with the transports along `one_smul` and `mul_smul` written as the casts
`(congrArg (𝔘 L).U.algebra …).mp` of Axiom 5, so that `⟨Θ.axiom5Family L, this⟩` is a proof of
Axiom 5. The bare statement `IsometricCovariance (𝔘 L).U (𝔘 L).isotony` would not mention Θ, since
every net satisfies Axiom 5 by its field `isometricCovariance`.

Blueprint: thrm:general-covariance-isometric-covariance -/
theorem axiom5Family_isometricCovariance :
    (∀ (B : Set L.toAbstractIdentityComponent.Carrier) (a : (𝔘 L).U.algebra B),
        Θ.axiom5Family L 1 B a
          = (congrArg (𝔘 L).U.algebra (one_smul L.toAbstractIdentityComponent.Isom B).symm).mp
              a) ∧
      (∀ (φ φ' : L.toAbstractIdentityComponent.Isom)
          (B : Set L.toAbstractIdentityComponent.Carrier) (a : (𝔘 L).U.algebra B),
        Θ.axiom5Family L (φ' * φ) B a
          = (congrArg (𝔘 L).U.algebra (mul_smul φ' φ B).symm).mp
              (Θ.axiom5Family L φ' (φ • B) (Θ.axiom5Family L φ B a))) ∧
      ∀ (φ : L.toAbstractIdentityComponent.Isom)
        ⦃B₁ B₂ : Set L.toAbstractIdentityComponent.Carrier⦄
        (hB₁ : L.toAbstractIdentityComponent.IsBasisSet B₁)
        (hB₂ : L.toAbstractIdentityComponent.IsBasisSet B₂) (h : B₁ ⊆ B₂)
        (a : (𝔘 L).U.algebra B₁),
        Θ.axiom5Family L φ B₂ ((𝔘 L).isotony.map hB₁ hB₂ h a)
          = (𝔘 L).isotony.map (L.toAbstractIdentityComponent.isBasisSet_smul φ hB₁)
              (L.toAbstractIdentityComponent.isBasisSet_smul φ hB₂) (Set.smul_set_mono h)
              (Θ.axiom5Family L φ B₁ a) := by
  refine ⟨fun B a => ?_, fun φ φ' B a => ?_, fun φ _ _ hB₁ hB₂ h a =>
    Θ.axiom5Family_commIsotony L φ hB₁ hB₂ h a⟩
  · rw [Θ.axiom5Family_one L B a, HaagKastlerNet.regionTransport_apply]
  · rw [Θ.axiom5Family_mul L φ φ' B a, HaagKastlerNet.regionTransport_apply]

/-- On a basis set B the Axiom 5 family of Θ is the component Θ_(e_φ)(B), read in 𝔘_L(φ • B).

Blueprint: thrm:general-covariance-isometric-covariance -/
theorem axiom5Family_of_isBasisSet (φ : L.toAbstractIdentityComponent.Isom)
    {B : Set L.toAbstractIdentityComponent.Carrier}
    (hB : L.toAbstractIdentityComponent.IsBasisSet B) (a : (𝔘 L).algebra B) :
    Θ.axiom5Family L φ B a
      = (𝔘 L).regionTransport (L.image_isometryOfIsom_eq_smul φ B)
          ((Θ.equiv (L.isometryOfIsom φ).toDiffeo.toEquiv
            (isRelabelling_of_mem_orientedIdentityComponent L φ.property)).theta hB a) := by
  simp only [axiom5Family, hB, ↓reduceDIte]
  rfl

end GeneralCovarianceStructure

end HaagKastlerCurved

end AQFT

end Hilbert6
