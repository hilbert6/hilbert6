/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.AQFT.HaagKastlerCurved.GeneralCovarianceLaws
import Hilbert6.AQFT.HaagKastlerCurved.LocalVonNeumann
import Hilbert6.Spacetime.DiffeoHomogeneity

/-!
# No gauge-invariant local observables

This file formalises the net-level part of the section "No Gauge-Invariant Local Observables" of
the AQFT-in-Lean blueprint (`sections/sec10/no-local-invariant-observables`): in a representation
in which the local von Neumann algebra of a diamond O is a factor, a gauge-invariant observable
localised in O is represented by a scalar operator. The geometric input, the diffeomorphism
connected to the identity that moves an isotopically small set into an open set, is
`Hilbert6.Spacetime.IsIsotopicallySmall.exists_mem_identityComponent_image_subset`
(`Hilbert6/Spacetime/DiffeoHomogeneity.lean`).

## Main definitions

* `Hilbert6.AQFT.HaagKastlerCurved.HaagKastlerNet.IsLocalised` and
  `Hilbert6.AQFT.HaagKastlerCurved.HaagKastlerNet.LocalisedObservable`: an observable localised in
  a set S of points, a family of representatives in the algebras of the basis sets containing S,
  compatible with the isotony embeddings.
* `Hilbert6.AQFT.HaagKastlerCurved.GeneralCovarianceStructure.Corresponds`: two localised
  observables over backgrounds related by a relabelling e correspond under Θ_e.
* `Hilbert6.AQFT.HaagKastlerCurved.GeneralCovarianceStructure.IsGaugeInvariant`: a localised
  observable is gauge invariant when it has a corresponding description over every pullback
  background ψ\*L, ψ ∈ Diff₀(M).

## Main results

* `Hilbert6.AQFT.HaagKastlerCurved.HaagKastlerNet.exists_eq_smul_one_of_commIsotony_eq`
  (`lmm:commuting-partner-scalar`): an element shared with a completely spacelike partner is a
  scalar in a factor representation.
* `Hilbert6.AQFT.HaagKastlerCurved.GeneralCovarianceStructure.IsGaugeInvariant.exists_eq_smul_one`
  (`thrm:no-local-gauge-invariant-observables`).
-/

namespace Hilbert6

open Set

namespace AQFT

namespace HaagKastlerCurved

namespace HaagKastlerNet

variable {M : LorentzianSpacetime} (N : HaagKastlerNet M)

/-! ### Observables localised through containing diamonds -/

/--
A family a = (a_D) of representatives a_D ∈ N(D), indexed by the basis sets D containing a set S
of points, is localised in S when it is compatible with the isotony embeddings along nested pairs:
i(D₁, D₂)(a_(D₁)) = a_(D₂) for all basis sets D₁ ⊆ D₂ with S ⊆ D₁.

The condition compares two representatives only along an inclusion, where the isotony map exists,
so it needs no common containing diamond. `isLocalised_iff_commIsotony_eq` gives the equivalent
form that compares two representatives inside a common containing diamond.

Blueprint: def:localised-observable
-/
def IsLocalised (S : Set M.Carrier)
    (a : ∀ ⦃D : Set M.Carrier⦄, M.IsBasisSet D → S ⊆ D → N.algebra D) : Prop :=
  ∀ ⦃D₁ D₂ : Set M.Carrier⦄ (h₁ : M.IsBasisSet D₁) (h₂ : M.IsBasisSet D₂) (h₁₂ : D₁ ⊆ D₂)
    (hS : S ⊆ D₁), N.commIsotony h₁ h₂ h₁₂ (a h₁ hS) = a h₂ (hS.trans h₁₂)

/--
An observable localised in a set S of points of M: a family a = (a_D) of representatives
a_D ∈ N(D), indexed by the basis sets D with S ⊆ D, such that i(D₁, D₂)(a_(D₁)) = a_(D₂) for all
basis sets D₁ ⊆ D₂ with S ⊆ D₁ (`IsLocalised`).

The element a_D is the representative of a in D. Diamonds remain the only regions in which a
measurement is made; S is only what a measurement diamond must contain, and it need not be a basis
set itself. For a Lorentzian spacetime h and a net theory 𝔘, an observable localised in S in the
background h is a `(𝔘 h).LocalisedObservable S`, for the net 𝔘_h over
`h.toAbstractIdentityComponent`, whose basis sets are the diamonds of h.

No self-adjointness is imposed: the results of this file hold for every such family, and the
observables of Axiom 4 are the families whose representatives are self-adjoint.

Blueprint: def:localised-observable
-/
structure LocalisedObservable (S : Set M.Carrier) where
  /-- The representative a_D ∈ N(D) of the observable in a basis set D containing S. -/
  rep : ∀ ⦃D : Set M.Carrier⦄, M.IsBasisSet D → S ⊆ D → N.algebra D
  /-- The representatives are compatible with the isotony embeddings along nested pairs. -/
  isLocalised : N.IsLocalised S rep

/-- **Representatives agree in a common diamond**: a family a = (a_D), indexed by the basis sets
containing S, is localised in S if and only if i(D₁, D₃)(a_(D₁)) = i(D₂, D₃)(a_(D₂)) for all basis
sets D₁, D₂ containing S and every basis set D₃ with D₁ ∪ D₂ ⊆ D₃ (stated as the two inclusions
D₁ ⊆ D₃ and D₂ ⊆ D₃, the form the isotony embeddings take).

Blueprint: lmm:localised-observable-common-diamond -/
theorem isLocalised_iff_commIsotony_eq (S : Set M.Carrier)
    (a : ∀ ⦃D : Set M.Carrier⦄, M.IsBasisSet D → S ⊆ D → N.algebra D) :
    N.IsLocalised S a ↔
      ∀ ⦃D₁ D₂ D₃ : Set M.Carrier⦄ (h₁ : M.IsBasisSet D₁) (h₂ : M.IsBasisSet D₂)
        (h₃ : M.IsBasisSet D₃) (hS₁ : S ⊆ D₁) (hS₂ : S ⊆ D₂) (h₁₃ : D₁ ⊆ D₃) (h₂₃ : D₂ ⊆ D₃),
        N.commIsotony h₁ h₃ h₁₃ (a h₁ hS₁) = N.commIsotony h₂ h₃ h₂₃ (a h₂ hS₂) := by
  refine ⟨fun h _ _ _ h₁ h₂ h₃ hS₁ hS₂ h₁₃ h₂₃ => by rw [h h₁ h₃ h₁₃ hS₁, h h₂ h₃ h₂₃ hS₂],
    fun h _ _ h₁ h₂ h₁₂ hS => ?_⟩
  rw [h h₁ h₂ h₂ hS (hS.trans h₁₂) h₁₂ subset_rfl, commIsotony_self]
  rfl

namespace LocalisedObservable

variable {N}

/-- The observable localised in a basis set O given by an element x ∈ N(O): its representative in
a basis set D ⊇ O is a_D = i(O, D)(x). Compatibility is the composition law of Axiom 2.

Blueprint: lmm:localised-observable-in-diamond -/
noncomputable def ofDiamond {O : Set M.Carrier} (hO : M.IsBasisSet O) (x : N.algebra O) :
    N.LocalisedObservable O where
  rep _ hD hOD := N.commIsotony hO hD hOD x
  isLocalised _ _ h₁ h₂ h₁₂ hS := DFunLike.congr_fun (N.commIsotony_comp hO h₁ h₂ hS h₁₂) x

/-- **Observables localised in a diamond, part (1)**: the observable `ofDiamond` of x ∈ N(O) has
representative a_O = x in O.

Blueprint: lmm:localised-observable-in-diamond -/
theorem ofDiamond_rep_self {O : Set M.Carrier} (hO : M.IsBasisSet O) (x : N.algebra O) :
    (ofDiamond hO x).rep hO subset_rfl = x :=
  DFunLike.congr_fun (N.commIsotony_self hO) x

/-- **Observables localised in a diamond, part (2)**: every observable a localised in a basis set
O is determined by its representative in O: a_D = i(O, D)(a_O) for every basis set D ⊇ O.

Blueprint: lmm:localised-observable-in-diamond -/
theorem rep_eq_commIsotony {O : Set M.Carrier} (a : N.LocalisedObservable O)
    (hO : M.IsBasisSet O) {D : Set M.Carrier} (hD : M.IsBasisSet D) (hOD : O ⊆ D) :
    a.rep hD hOD = N.commIsotony hO hD hOD (a.rep hO subset_rfl) :=
  (a.isLocalised hO hD hOD subset_rfl).symm

end LocalisedObservable

/-! ### The algebraic core -/

section Core

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **An element shared with a spacelike partner is central**: for basis sets O, D' ⊆ B with O
and D' completely spacelike, a *-representation π of N(B), and x ∈ N(O), y ∈ N(D') with
i(O, B)(x) = i(D', B)(y), the operator π(i(O, B)(x)) lies in the centre R(O) ∩ R(O)' of the local
von Neumann algebra R(O) = π(N(O))''.

Blueprint: lmm:commuting-partner-central -/
theorem mem_localVonNeumann_inter_centralizer_of_commIsotony_eq
    {B O D' : Set M.Carrier} (hB : M.IsBasisSet B) (hO : M.IsBasisSet O)
    (hD' : M.IsBasisSet D') (hOB : O ⊆ B) (hD'B : D' ⊆ B)
    (hs : M.IsCompletelySpacelike O D') (π : N.algebra B →⋆ₐ[ℂ] (H →L[ℂ] H))
    {x : N.algebra O} {y : N.algebra D'}
    (hxy : N.commIsotony hO hB hOB x = N.commIsotony hD' hB hD'B y) :
    π (N.commIsotony hO hB hOB x) ∈
      N.localVonNeumann π hO hB hOB ∩ Set.centralizer (N.localVonNeumann π hO hB hOB) := by
  refine ⟨Set.subset_centralizer_centralizer ⟨x, rfl⟩, Set.mem_centralizer_iff.mpr fun z hz => ?_⟩
  have hy : π (N.commIsotony hD' hB hD'B y) ∈ N.localVonNeumann π hD' hB hD'B :=
    Set.subset_centralizer_centralizer ⟨y, rfl⟩
  rw [hxy]
  exact (Set.mem_centralizer_iff.mp
    (N.localVonNeumann_subset_centralizer hB π hO hD' hs hOB hD'B hz) _ hy).symm

/-- **In a factor it is a scalar**: for basis sets O, D' ⊆ B with O and D' completely spacelike, a
*-representation π of N(B) in which R(O) = π(N(O))'' is a factor, and x ∈ N(O), y ∈ N(D') with
i(O, B)(x) = i(D', B)(y), π(i(O, B)(x)) = λ · 1 for some λ ∈ ℂ.

Blueprint: lmm:commuting-partner-scalar -/
theorem exists_eq_smul_one_of_commIsotony_eq
    {B O D' : Set M.Carrier} (hB : M.IsBasisSet B) (hO : M.IsBasisSet O)
    (hD' : M.IsBasisSet D') (hOB : O ⊆ B) (hD'B : D' ⊆ B)
    (hs : M.IsCompletelySpacelike O D') (π : N.algebra B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hfac : IsFactor (N.localVonNeumann π hO hB hOB))
    {x : N.algebra O} {y : N.algebra D'}
    (hxy : N.commIsotony hO hB hOB x = N.commIsotony hD' hB hD'B y) :
    ∃ c : ℂ, π (N.commIsotony hO hB hOB x) = c • (1 : H →L[ℂ] H) := by
  have h := N.mem_localVonNeumann_inter_centralizer_of_commIsotony_eq hB hO hD' hOB hD'B hs π hxy
  rw [hfac] at h
  exact h

namespace LocalisedObservable

variable {N}

/-- **The same scalar in every intermediate diamond**: for basis sets O ⊆ D ⊆ B, a
*-representation π of N(B), and an observable a localised in O with π(i(O, B)(a_O)) = λ · 1,
also π(i(D, B)(a_D)) = λ · 1.

Blueprint: crllr:localised-observable-scalar-every-diamond -/
theorem map_commIsotony_rep_eq_smul_one {O D B : Set M.Carrier} (a : N.LocalisedObservable O)
    (hO : M.IsBasisSet O) (hD : M.IsBasisSet D) (hB : M.IsBasisSet B) (hOD : O ⊆ D)
    (hDB : D ⊆ B) (π : N.algebra B →⋆ₐ[ℂ] (H →L[ℂ] H)) {c : ℂ}
    (hc : π (N.commIsotony hO hB (hOD.trans hDB) (a.rep hO subset_rfl)) = c • 1) :
    π (N.commIsotony hD hB hDB (a.rep hD hOD)) = c • 1 := by
  rw [a.rep_eq_commIsotony hO hD hOD, ← StarAlgHom.comp_apply (N.commIsotony hD hB hDB),
    N.commIsotony_comp, hc]

/-- **In a faithful representation the observable is a scalar**: for basis sets O ⊆ B, an
injective *-representation π of N(B), and an observable a localised in O with
π(i(O, B)(a_O)) = λ · 1, the representative is a_O = λ · 1 in N(O).

Blueprint: crllr:localised-observable-scalar-faithful -/
theorem rep_self_eq_smul_one_of_injective {O B : Set M.Carrier} (a : N.LocalisedObservable O)
    (hO : M.IsBasisSet O) (hB : M.IsBasisSet B) (hOB : O ⊆ B)
    (π : N.algebra B →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : Function.Injective π) {c : ℂ}
    (hc : π (N.commIsotony hO hB hOB (a.rep hO subset_rfl)) = c • 1) :
    a.rep hO subset_rfl = c • 1 := by
  refine N.commIsotony_injective hO hB hOB (hπ ?_)
  rw [hc, map_smul, map_one, map_smul, map_one]

end LocalisedObservable

end Core

end HaagKastlerNet

end HaagKastlerCurved

end AQFT

/-! ### The preimage of a diamond under a relabelling -/

namespace Spacetime

namespace LorentzianSpacetime

/-- **The preimage of a diamond under a relabelling**: for a relabelling e from L₁ to L₂, a
diamond D' of L₂ and a set S₁ of points of L₁ with e(S₁) ⊆ D', the preimage E = e⁻¹(D') is a
diamond of L₁, S₁ ⊆ E, and e(E) ⊆ D'.

Blueprint: lmm:relabelling-preimage-diamond -/
theorem IsRelabelling.isBasisSet_preimage {L₁ L₂ : LorentzianSpacetime}
    {e : L₁.Carrier ≃ L₂.Carrier} (he : IsRelabelling L₁ L₂ e)
    {D' : Set L₂.toAbstractIdentityComponent.Carrier}
    (hD' : L₂.toAbstractIdentityComponent.IsBasisSet D')
    {S₁ : Set L₁.toAbstractIdentityComponent.Carrier}
    (hS₁ : ⇑e '' S₁ ⊆ D') :
    L₁.toAbstractIdentityComponent.IsBasisSet (⇑e ⁻¹' D') ∧ S₁ ⊆ ⇑e ⁻¹' D' ∧
      ⇑e '' (⇑e ⁻¹' D') ⊆ D' := by
  refine ⟨?_, Set.image_subset_iff.mp hS₁, Set.image_preimage_subset _ _⟩
  exact e.image_symm_eq_preimage D' ▸ he.symm.isBasisSet_image hD'

end LorentzianSpacetime

end Spacetime

/-! ### Correspondence and gauge invariance of localised observables -/

namespace AQFT

namespace HaagKastlerCurved

namespace GeneralCovarianceStructure

open Spacetime.LorentzianSpacetime

variable {𝔘 : NetTheory} (Θ : GeneralCovarianceStructure 𝔘)

/--
Two localised observables over backgrounds related by a relabelling correspond under the
covariance structure Θ.

Let e be a relabelling from L₁ to L₂, with chosen equivalence of nets Θ_e, whose components are
Θ_e(E) : 𝔘_(L₁)(E) → 𝔘_(L₂)(e(E)) for the diamonds E of L₁. Observables a¹ localised in S₁ in the
background L₁ and a² localised in S₂ in the background L₂ correspond under Θ_e when

i(e(E), B)(Θ_e(E)(a¹_E)) = i(D, B)(a²_D) in 𝔘_(L₂)(B)

for every diamond E of L₁ with S₁ ⊆ E, every diamond D of L₂ with S₂ ⊆ D, and every diamond B of L₂
with e(E) ∪ D ⊆ B, i being the isotony embeddings of 𝔘_(L₂). In words: a¹, carried from L₁ to L₂
by Θ_e, coincides with a² in every algebra of L₂ that contains both. A triple with no common
diamond imposes nothing.

Implementation note: the inclusion e(E) ∪ D ⊆ B is stated as the two inclusions e(E) ⊆ B and
D ⊆ B. The sets of points are typed over the carrier of the interface
`toAbstractIdentityComponent`, the index type of the local algebras of 𝔘_L; it is definitionally
the carrier of L.

Blueprint: def:localised-observable-correspondence
-/
def Corresponds {L₁ L₂ : Spacetime.LorentzianSpacetime} {e : L₁.Carrier ≃ L₂.Carrier}
    (he : IsRelabelling L₁ L₂ e) {S₁ : Set L₁.toAbstractIdentityComponent.Carrier}
    {S₂ : Set L₂.toAbstractIdentityComponent.Carrier}
    (a₁ : (𝔘 L₁).LocalisedObservable S₁) (a₂ : (𝔘 L₂).LocalisedObservable S₂) : Prop :=
  ∀ ⦃E : Set L₁.toAbstractIdentityComponent.Carrier⦄
    ⦃D B : Set L₂.toAbstractIdentityComponent.Carrier⦄
    (hE : L₁.toAbstractIdentityComponent.IsBasisSet E) (hS₁E : S₁ ⊆ E)
    (hD : L₂.toAbstractIdentityComponent.IsBasisSet D) (hS₂D : S₂ ⊆ D)
    (hB : L₂.toAbstractIdentityComponent.IsBasisSet B) (hEB : ⇑e '' E ⊆ B) (hDB : D ⊆ B),
    (𝔘 L₂).commIsotony (he.isBasisSet_image hE) hB hEB
        ((Θ.equiv e he).theta hE (a₁.rep hE hS₁E)) =
      (𝔘 L₂).commIsotony hD hB hDB (a₂.rep hD hS₂D)

/--
A localised observable is gauge invariant for Θ: it has a corresponding description over every
pullback background ψ\*L with ψ connected to the identity.

Let L be a Lorentzian spacetime with underlying manifold M, S a set of points of L, and a an
observable localised in S in the background L. For ψ ∈ Diff₀(M) the pullback ψ\*L has the same
points as L, so S is also a set of points of ψ\*L, and ψ is a relabelling from ψ\*L to L
(`isRelabelling_pullback`). The observable a is gauge invariant when for every ψ ∈ Diff₀(M) there
is an observable a^ψ localised in S in the background ψ\*L that corresponds to a under Θ_ψ
(`Corresponds`).

Carried to L by Θ_ψ, the description a^ψ is measured near ψ(S), so gauge invariance says that a
is also measurable near ψ(S), for every ψ connected to the identity.

Blueprint: def:gauge-invariant-localised-observable
-/
def IsGaugeInvariant {L : Spacetime.LorentzianSpacetime}
    {S : Set L.toAbstractIdentityComponent.Carrier}
    (a : (𝔘 L).LocalisedObservable S) : Prop :=
  ∀ (ψ : Spacetime.DiffeoGroup L.toSpacetime)
    (hψ : ψ ∈ Spacetime.DiffeoGroup.identityComponent L.toSpacetime),
    ∃ aψ : (𝔘 (L.pullback ψ.toDiffeo)).LocalisedObservable S,
      Θ.Corresponds (isRelabelling_pullback L hψ) aψ a

/-! ### Moving the observable into the spacelike partner -/

namespace Corresponds

variable {Θ}

/-- **A corresponding observable lies in the partner's algebra**: for a relabelling e from L₁ to
L, diamonds O, D', B of L with O ∪ D' ⊆ B, a set S₁ of points of L₁ with e(S₁) ⊆ D', and
observables a¹ localised in S₁ in the background L₁ and a localised in O in the background L that
correspond under Θ_e, there is y ∈ 𝔘_L(D') with i(O, B)(a_O) = i(D', B)(y) in 𝔘_L(B).

Blueprint: lmm:correspondence-image-in-partner -/
theorem exists_commIsotony_eq {L₁ L : Spacetime.LorentzianSpacetime}
    {e : L₁.Carrier ≃ L.Carrier} {he : IsRelabelling L₁ L e}
    {S₁ : Set L₁.toAbstractIdentityComponent.Carrier}
    {O D' B : Set L.toAbstractIdentityComponent.Carrier}
    (hO : L.toAbstractIdentityComponent.IsBasisSet O)
    (hD' : L.toAbstractIdentityComponent.IsBasisSet D')
    (hB : L.toAbstractIdentityComponent.IsBasisSet B) (hOB : O ⊆ B) (hD'B : D' ⊆ B)
    (hS₁ : ⇑e '' S₁ ⊆ D') {a₁ : (𝔘 L₁).LocalisedObservable S₁}
    {a : (𝔘 L).LocalisedObservable O} (hcorr : Θ.Corresponds he a₁ a) :
    ∃ y : (𝔘 L).algebra D',
      (𝔘 L).commIsotony hO hB hOB (a.rep hO subset_rfl) = (𝔘 L).commIsotony hD' hB hD'B y := by
  obtain ⟨hE, hS₁E, heE⟩ := he.isBasisSet_preimage hD' hS₁
  refine ⟨(𝔘 L).commIsotony (he.isBasisSet_image hE) hD' heE
    ((Θ.equiv e he).theta hE (a₁.rep hE hS₁E)), ?_⟩
  rw [← hcorr hE hS₁E hO subset_rfl hB (heE.trans hD'B) hOB]
  exact (DFunLike.congr_fun ((𝔘 L).commIsotony_comp _ hD' hB heE hD'B) _).symm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **A relabelling into a spacelike partner forces a scalar**: for a relabelling e from L₁ to L,
a diamond O of L, a diamond D' of L completely spacelike to O, a diamond B of L with O ∪ D' ⊆ B, a
set S₁ of points of L₁ with e(S₁) ⊆ D', a *-representation π of 𝔘_L(B) in which
R(O) = π(𝔘_L(O))'' is a factor, and observables a¹ localised in S₁ in the background L₁ and a
localised in O in the background L that correspond under Θ_e, π(i(O, B)(a_O)) = λ · 1 for some
λ ∈ ℂ.

Blueprint: thrm:localised-observable-scalar-of-relabelling -/
theorem exists_eq_smul_one {L₁ L : Spacetime.LorentzianSpacetime}
    {e : L₁.Carrier ≃ L.Carrier} {he : IsRelabelling L₁ L e}
    {S₁ : Set L₁.toAbstractIdentityComponent.Carrier}
    {O D' B : Set L.toAbstractIdentityComponent.Carrier}
    (hO : L.toAbstractIdentityComponent.IsBasisSet O)
    (hD' : L.toAbstractIdentityComponent.IsBasisSet D')
    (hB : L.toAbstractIdentityComponent.IsBasisSet B)
    (hs : L.toAbstractIdentityComponent.IsCompletelySpacelike O D') (hOB : O ⊆ B)
    (hD'B : D' ⊆ B) (hS₁ : ⇑e '' S₁ ⊆ D')
    (π : (𝔘 L).algebra B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hfac : IsFactor ((𝔘 L).localVonNeumann π hO hB hOB))
    {a₁ : (𝔘 L₁).LocalisedObservable S₁} {a : (𝔘 L).LocalisedObservable O}
    (hcorr : Θ.Corresponds he a₁ a) :
    ∃ c : ℂ, π ((𝔘 L).commIsotony hO hB hOB (a.rep hO subset_rfl)) = c • (1 : H →L[ℂ] H) := by
  obtain ⟨y, hy⟩ := hcorr.exists_commIsotony_eq hO hD' hB hOB hD'B hS₁
  exact (𝔘 L).exists_eq_smul_one_of_commIsotony_eq hB hO hD' hOB hD'B hs π hfac hy

/-- **Isometries moving a diamond into a spacelike partner**: for a diamond O of L, a diamond D'
of L completely spacelike to O, a diamond B of L with O ∪ D' ⊆ B, a *-representation π of 𝔘_L(B)
in which R(O) is a factor, an isometry φ of L in the group of Axiom 5 (the oriented identity
component) with φ(O) ⊆ D', and an observable a localised in O in the background L that corresponds
to itself under Θ_(e_φ), e_φ the underlying bijection of φ (a relabelling from L to L by
`isRelabelling_of_mem_orientedIdentityComponent`), π(i(O, B)(a_O)) = λ · 1 for some λ ∈ ℂ.

No smallness condition on O and no interior condition on D' are needed: the isometry takes the
place of the constructed diffeomorphism.

Blueprint: crllr:no-local-invariant-observables-isometry -/
theorem exists_eq_smul_one_of_isometry {L : Spacetime.LorentzianSpacetime}
    {O D' B : Set L.toAbstractIdentityComponent.Carrier}
    (hO : L.toAbstractIdentityComponent.IsBasisSet O)
    (hD' : L.toAbstractIdentityComponent.IsBasisSet D')
    (hB : L.toAbstractIdentityComponent.IsBasisSet B)
    (hs : L.toAbstractIdentityComponent.IsCompletelySpacelike O D') (hOB : O ⊆ B)
    (hD'B : D' ⊆ B) (π : (𝔘 L).algebra B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hfac : IsFactor ((𝔘 L).localVonNeumann π hO hB hOB))
    {φ : Spacetime.Isometry L.toSpacetime}
    (hφ : φ ∈ Spacetime.Isometry.orientedIdentityComponent L.toSpacetime L.timeOrientation)
    (hφO : ⇑φ.toDiffeo '' O ⊆ D') {a : (𝔘 L).LocalisedObservable O}
    (hcorr : Θ.Corresponds (isRelabelling_of_mem_orientedIdentityComponent L hφ) a a) :
    ∃ c : ℂ, π ((𝔘 L).commIsotony hO hB hOB (a.rep hO subset_rfl)) = c • (1 : H →L[ℂ] H) :=
  hcorr.exists_eq_smul_one hO hD' hB hs hOB hD'B hφO π hfac

end Corresponds

/-! ### The theorem -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **No gauge-invariant observables localised in an isotopically small diamond**: let L be a
Lorentzian spacetime with underlying manifold M, O a diamond of L whose closure in the manifold
topology is isotopically small, D' a diamond of L completely spacelike to O whose interior in the
manifold topology is nonempty, B a diamond of L with O ∪ D' ⊆ B, and π a *-representation of
𝔘_L(B) in which R(O) = π(𝔘_L(O))'' is a factor. Then every observable a localised in O in the
background L that is gauge invariant for Θ has π(i(O, B)(a_O)) = λ · 1 for some λ ∈ ℂ.

The moving diffeomorphism ψ ∈ Diff₀(M), which carries O into the interior of D', is constructed in
the proof (`IsIsotopicallySmall.exists_mem_identityComponent_image_subset`), not assumed. Closure
and interior are taken in the manifold topology of L, named by `(X := L.Carrier)`.

**Restriction:** the smallness hypothesis is that the closure of O is isotopically small, which is
sufficient but not necessary in general; it is necessary for the method whenever the closure of O
is compact and the closure of D' lies in a smooth coordinate cell. The intended general form asks
only that the closure of O be carried into some completely spacelike partner by an element of
Diff₀(M); that cannot be taken as a hypothesis without assuming the moving diffeomorphism, and
deriving it from topological conditions is waiting on isotopy theory for regions with corners in
dimension four.

**Restriction:** the completely spacelike partner D', the common diamond B and the nonempty
interior of D' are hypotheses. The intended form derives them for every sufficiently small
diamond, together with the isotopic smallness of the closure of O, and asks only that D' be
nonempty; this is waiting on the local-causal-structure foundation (exponential map, normal and
causally convex neighbourhoods, openness of chronological futures in the manifold topology).

Blueprint: thrm:no-local-gauge-invariant-observables -/
theorem IsGaugeInvariant.exists_eq_smul_one {L : Spacetime.LorentzianSpacetime}
    {O D' B : Set L.toAbstractIdentityComponent.Carrier}
    (hO : L.toAbstractIdentityComponent.IsBasisSet O)
    (hsmall : L.toSpacetime.IsIsotopicallySmall (closure (X := L.Carrier) O))
    (hD' : L.toAbstractIdentityComponent.IsBasisSet D')
    (hs : L.toAbstractIdentityComponent.IsCompletelySpacelike O D')
    (hint : (interior (X := L.Carrier) D').Nonempty)
    (hB : L.toAbstractIdentityComponent.IsBasisSet B) (hOB : O ⊆ B) (hD'B : D' ⊆ B)
    (π : (𝔘 L).algebra B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hfac : IsFactor ((𝔘 L).localVonNeumann π hO hB hOB))
    {a : (𝔘 L).LocalisedObservable O} (ha : Θ.IsGaugeInvariant a) :
    ∃ c : ℂ, π ((𝔘 L).commIsotony hO hB hOB (a.rep hO subset_rfl)) = c • (1 : H →L[ℂ] H) := by
  obtain ⟨ψ, hψ, hψO⟩ :=
    hsmall.exists_mem_identityComponent_image_subset isOpen_interior hint
  obtain ⟨aψ, hcorr⟩ := ha ψ hψ
  refine hcorr.exists_eq_smul_one hO hD' hB hs hOB hD'B ?_ π hfac
  exact (Set.image_mono subset_closure).trans (hψO.trans interior_subset)

end GeneralCovarianceStructure

end HaagKastlerCurved

end AQFT

end Hilbert6
