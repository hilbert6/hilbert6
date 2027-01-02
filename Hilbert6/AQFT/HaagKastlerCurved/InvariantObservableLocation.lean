/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.AQFT.HaagKastlerCurved.NoLocalInvariantObservables

/-!
# Where a gauge-invariant observable can be localised

This file formalises the subsection "Where a Gauge-Invariant Observable Can Be Localised" of the
AQFT-in-Lean blueprint (`sections/sec10/no-local-invariant-observables-location`). It has two
parts.

The first is a dichotomy: a gauge-invariant observable localised in a diamond O is central in
every representation of the algebra of a diamond B ⊇ O, unless O is not spacelike-movable within
B. Two criteria locate the branches: an isotopically small diamond with a partner is movable, and
a set O with empty spacelike complement O⊥, every point being causally related to some point of
O, is not.

The second part uses no local commutativity and no factor: an observable that is gauge invariant
under the diffeomorphisms supported in an open, preconnected set W has no location inside W, and
an invariant observable with a smallest localisation region inside W is a scalar.

## Main definitions

* `Hilbert6.Spacetime.LorentzianSpacetime.IsSpacelikeMovableWithin`: a set O is carried by some
  ψ ∈ Diff₀(M) into a diamond D' ⊆ B completely spacelike to O.
* `Hilbert6.AQFT.HaagKastlerCurved.HaagKastlerNet.LocalisedObservable.Agrees`: two localised
  observables of one net agree in every common containing diamond.
* `Hilbert6.AQFT.HaagKastlerCurved.HaagKastlerNet.LocalisedObservable.IsMeasurableIn`: some
  observable localised in a set T agrees with a given observable.
* `Hilbert6.AQFT.HaagKastlerCurved.HaagKastlerNet.LocalisedObservable.restrict`: the restriction
  of an observable localised in S to a larger set T.
* `Hilbert6.AQFT.HaagKastlerCurved.GeneralCovarianceStructure.transport`: the transport of a
  localised observable along a relabelling.
* `Hilbert6.AQFT.HaagKastlerCurved.GeneralCovarianceStructure.IsGaugeInvariantWithin`: gauge
  invariance under the diffeomorphisms connected to the identity supported in a set W.

## Main results

In the namespace `Hilbert6.AQFT.HaagKastlerCurved.GeneralCovarianceStructure`:

* `IsGaugeInvariant.mem_localVonNeumann_inter_centralizer`
  (`thrm:gauge-invariant-central-or-unmovable`).
* `IsGaugeInvariantWithin.exists_notMem_image_agrees` (`thrm:gauge-invariant-no-location`).
* `IsGaugeInvariantWithin.exists_rep_eq_smul_one` (`crllr:smallest-measurement-region-scalar`).
-/

namespace Hilbert6

open Set

/-! ### Spacelike-movable sets -/

namespace Spacetime

namespace LorentzianSpacetime

/--
A set O of points of a Lorentzian spacetime L, with underlying manifold M, is spacelike-movable
within a set B when there are ψ ∈ Diff₀(M) and a diamond D' of L (a basis set of
`L.toAbstractIdentityComponent`) such that D' ⊆ B, O and D' are completely spacelike for L, and
ψ(O) ⊆ D'.

It is a property of the background alone and mentions no observable. The set B is fixed rather
than existential, because the dichotomy
`GeneralCovarianceStructure.IsGaugeInvariant.mem_localVonNeumann_inter_centralizer` is a statement
about a representation of 𝔘_L(B).

Blueprint: def:spacelike-movable
-/
def IsSpacelikeMovableWithin (L : LorentzianSpacetime)
    (O B : Set L.toAbstractIdentityComponent.Carrier) : Prop :=
  ∃ ψ ∈ DiffeoGroup.identityComponent L.toSpacetime,
    ∃ D' : Set L.toAbstractIdentityComponent.Carrier,
      L.toAbstractIdentityComponent.IsBasisSet D' ∧ D' ⊆ B ∧
        L.toAbstractIdentityComponent.IsCompletelySpacelike O D' ∧ ⇑ψ.toDiffeo '' O ⊆ D'

/-- **Isotopically small sets with a partner are movable**: let O and B be sets of points of L and
D' a diamond of L with D' ⊆ B, O and D' completely spacelike, and nonempty interior of D' in the
manifold topology. If the closure of O in the manifold topology is isotopically small, then O is
spacelike-movable within B.

Closure and interior are taken in the manifold topology of L, named by `(X := L.Carrier)`.

**Restriction:** the nonempty manifold interior of D' is a hypothesis. The intended form asks only
that D' be nonempty, and is waiting on the local-causal-structure foundation (openness of
chronological futures in the manifold topology; diamonds are proved open only in the Alexandrov
topology). The smallness hypothesis is the one of
`GeneralCovarianceStructure.IsGaugeInvariant.exists_eq_smul_one`, with the Restriction recorded
there.

Blueprint: lmm:spacelike-movable-of-isotopically-small -/
theorem isSpacelikeMovableWithin_of_isIsotopicallySmall {L : LorentzianSpacetime}
    {O B D' : Set L.toAbstractIdentityComponent.Carrier}
    (hsmall : L.toSpacetime.IsIsotopicallySmall (closure (X := L.Carrier) O))
    (hD' : L.toAbstractIdentityComponent.IsBasisSet D') (hD'B : D' ⊆ B)
    (hs : L.toAbstractIdentityComponent.IsCompletelySpacelike O D')
    (hint : (interior (X := L.Carrier) D').Nonempty) :
    L.IsSpacelikeMovableWithin O B := by
  obtain ⟨ψ, hψ, hψO⟩ := hsmall.exists_mem_identityComponent_image_subset isOpen_interior hint
  exact ⟨ψ, hψ, D', hD', hD'B, hs,
    (Set.image_mono subset_closure).trans (hψO.trans interior_subset)⟩

/-- **Nothing is spacelike to a set with empty spacelike complement**: let O be a set of points
of L with O⊥ = ∅ (`spacelikeComplement`), that is, every point of L is causally related to some
point of O. Then every set T of points of L such that O and T are completely spacelike is empty.

Blueprint: lmm:causally-total-completely-spacelike-empty -/
theorem eq_empty_of_isCompletelySpacelike_of_spacelikeComplement_eq_empty
    {L : LorentzianSpacetime} {O T : Set L.toAbstractIdentityComponent.Carrier}
    (hO : L.spacelikeComplement O = ∅)
    (hs : L.toAbstractIdentityComponent.IsCompletelySpacelike O T) : T = ∅ := by
  have h : T ⊆ L.spacelikeComplement O :=
    L.subset_spacelikeComplement_iff.mpr (L.isCompletelySpacelike_comm.mp hs)
  rw [hO] at h
  exact Set.subset_empty_iff.mp h

/-- **Sets with empty spacelike complement are unmovable**: a set O of points of L with O⊥ = ∅
(`spacelikeComplement`), that is, every point of L is causally related to some point of O, is not
spacelike-movable within any set B.

Blueprint: crllr:causally-total-not-spacelike-movable -/
theorem not_isSpacelikeMovableWithin_of_spacelikeComplement_eq_empty {L : LorentzianSpacetime}
    {O : Set L.toAbstractIdentityComponent.Carrier} (hO : L.spacelikeComplement O = ∅)
    (B : Set L.toAbstractIdentityComponent.Carrier) :
    ¬ L.IsSpacelikeMovableWithin O B := by
  rintro ⟨ψ, -, D', hD', -, hs, hψO⟩
  obtain ⟨p, -, -⟩ := hD'
  have hD'e := eq_empty_of_isCompletelySpacelike_of_spacelikeComplement_eq_empty hO hs
  have hp : p ∈ L.spacelikeComplement O := fun _ _ q hq => by
    have := hψO (Set.mem_image_of_mem _ hq)
    rw [hD'e] at this
    exact absurd this (Set.notMem_empty _)
  rw [hO] at hp
  exact Set.notMem_empty p hp

/-- **The empty set is a diamond at a chronology-respecting point**: if a point p of L satisfies
p ∉ I⁺(p), that is, not p ≪ p, for the time orientation of L, then I⁺(p) ∩ I⁻(p) = ∅, so ∅ is a
diamond of L.

Blueprint: lmm:empty-diamond-of-chronology-at-point -/
theorem isBasisSet_empty_of_notMem_chronologicalFuture {L : LorentzianSpacetime} {p : L.Carrier}
    (hp : p ∉ chronologicalFuture L.toSpacetime L.timeOrientation p) :
    chronologicalFuture L.toSpacetime L.timeOrientation p ∩
        chronologicalPast L.toSpacetime L.timeOrientation p = ∅ ∧
      L.IsBasisSet ∅ := by
  have h : chronologicalFuture L.toSpacetime L.timeOrientation p ∩
      chronologicalPast L.toSpacetime L.timeOrientation p = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx =>
      hp (chronologicallyPrecedes_trans L.toSpacetime L.timeOrientation hx.1 hx.2)
  exact ⟨h, p, p, h.symm⟩

end LorentzianSpacetime

end Spacetime

namespace AQFT

namespace HaagKastlerCurved

/-! ### Agreement and restriction of localised observables -/

namespace HaagKastlerNet

namespace LocalisedObservable

variable {M : LorentzianSpacetime} {N : HaagKastlerNet M}

/--
Two localised observables of one net agree: for a Haag–Kastler net N, an observable a localised
in S and an observable b localised in T agree when

i(D₁, D₃)(a_(D₁)) = i(D₂, D₃)(b_(D₂))

for all basis sets D₁ ⊇ S, D₂ ⊇ T and D₃ ⊇ D₁ ∪ D₂. For a net theory 𝔘 and a Lorentzian spacetime
L, observables in the background L agree when they do for the net 𝔘_L.

This is the condition of `GeneralCovarianceStructure.Corresponds` for two observables of one net,
with no equivalence applied. It is not transitive in general: if T lies in no basis set, an
observable localised in T is an empty family and agrees with every observable. "The same
observable" is therefore expressed by agreement itself, never by an equivalence class.

Implementation note: the inclusion D₁ ∪ D₂ ⊆ D₃ is stated as the two inclusions D₁ ⊆ D₃ and
D₂ ⊆ D₃, the form the isotony embeddings take.

Blueprint: def:localised-observable-agreement
-/
def Agrees {S T : Set M.Carrier} (a : N.LocalisedObservable S) (b : N.LocalisedObservable T) :
    Prop :=
  ∀ ⦃D₁ D₂ D₃ : Set M.Carrier⦄ (h₁ : M.IsBasisSet D₁) (h₂ : M.IsBasisSet D₂)
    (h₃ : M.IsBasisSet D₃) (hS : S ⊆ D₁) (hT : T ⊆ D₂) (h₁₃ : D₁ ⊆ D₃) (h₂₃ : D₂ ⊆ D₃),
    N.commIsotony h₁ h₃ h₁₃ (a.rep h₁ hS) = N.commIsotony h₂ h₃ h₂₃ (b.rep h₂ hT)

/--
An observable a localised in S is measurable in a set T when some observable b localised in T
agrees with a (`Agrees`).

The condition is vacuous when no basis set contains T: the empty family is then localised in T
and agrees with every observable, so every observable is measurable in such a T. Statements that
use it therefore restrict T, for example to subsets of a set W lying in a diamond, where
non-vacuity matters.

Blueprint: def:localised-observable-measurable-in
-/
def IsMeasurableIn {S : Set M.Carrier} (a : N.LocalisedObservable S) (T : Set M.Carrier) : Prop :=
  ∃ b : N.LocalisedObservable T, b.Agrees a

/-- **Agreement is reflexive**: every localised observable agrees with itself.

Blueprint: lmm:localised-observable-agreement-refl-symm -/
theorem Agrees.refl {S : Set M.Carrier} (a : N.LocalisedObservable S) : a.Agrees a :=
  (N.isLocalised_iff_commIsotony_eq S a.rep).1 a.isLocalised

/-- **Agreement is symmetric**: if a and b agree, so do b and a.

Blueprint: lmm:localised-observable-agreement-refl-symm -/
theorem Agrees.symm {S T : Set M.Carrier} {a : N.LocalisedObservable S}
    {b : N.LocalisedObservable T} (h : a.Agrees b) : b.Agrees a :=
  fun _ _ _ h₁ h₂ h₃ hS hT h₁₃ h₂₃ => (h h₂ h₁ h₃ hT hS h₂₃ h₁₃).symm

/-- **Agreeing observables have equal representatives**: if an observable a localised in S and
an observable b localised in T agree, then a_D = b_D in N(D) for every basis set D with
S ∪ T ⊆ D (stated as the two inclusions S ⊆ D and T ⊆ D).

Blueprint: lmm:localised-observable-agreement-rep-eq -/
theorem Agrees.rep_eq {S T : Set M.Carrier} {a : N.LocalisedObservable S}
    {b : N.LocalisedObservable T} (h : a.Agrees b) {D : Set M.Carrier} (hD : M.IsBasisSet D)
    (hSD : S ⊆ D) (hTD : T ⊆ D) : a.rep hD hSD = b.rep hD hTD := by
  simpa only [commIsotony_self, StarAlgHom.coe_id, id_eq] using
    h hD hD hD hSD hTD subset_rfl subset_rfl

/-- The restriction a|_T of an observable a localised in S to a set T ⊇ S: the observable
localised in T with (a|_T)_D = a_D for every basis set D ⊇ T, which contains S. Its
compatibility condition is that of a, for the pairs D₁ ⊆ D₂ with T ⊆ D₁.

Blueprint: def:localised-observable-restriction -/
def restrict {S T : Set M.Carrier} (a : N.LocalisedObservable S) (hST : S ⊆ T) :
    N.LocalisedObservable T where
  rep _ hD hTD := a.rep hD (hST.trans hTD)
  isLocalised _ _ h₁ h₂ h₁₂ hT := a.isLocalised h₁ h₂ h₁₂ (hST.trans hT)

/-- **Restriction preserves agreement, part (1)**: for S ⊆ T, if an observable c localised in S
agrees with an observable a localised in S', then the restriction c|_T agrees with a.

Blueprint: lmm:localised-observable-restriction-agrees -/
theorem Agrees.restrict {S T S' : Set M.Carrier} {c : N.LocalisedObservable S}
    {a : N.LocalisedObservable S'} (h : c.Agrees a) (hST : S ⊆ T) :
    (c.restrict hST).Agrees a :=
  fun _ _ _ h₁ h₂ h₃ hS hT h₁₃ h₂₃ => h h₁ h₂ h₃ (hST.trans hS) hT h₁₃ h₂₃

/-- **Restriction preserves agreement, part (2)**: for S ⊆ T, the restriction c|_T of an
observable c localised in S agrees with c.

Blueprint: lmm:localised-observable-restriction-agrees -/
theorem restrict_agrees {S T : Set M.Carrier} (c : N.LocalisedObservable S) (hST : S ⊆ T) :
    (c.restrict hST).Agrees c :=
  (Agrees.refl c).restrict hST

/-- **Agreement with an observable localised in the empty set**: for a net N for which ∅ is a
basis set and an observable a localised in S that is measurable in ∅, there is c ∈ ℂ with
a_D = c · 1 in N(D) for every basis set D ⊇ S.

Blueprint: lmm:agrees-with-empty-localised-scalar -/
theorem IsMeasurableIn.exists_rep_eq_smul_one (hempty : M.IsBasisSet ∅) {S : Set M.Carrier}
    {a : N.LocalisedObservable S} (h : a.IsMeasurableIn ∅) :
    ∃ c : ℂ, ∀ ⦃D : Set M.Carrier⦄ (hD : M.IsBasisSet D) (hSD : S ⊆ D),
      a.rep hD hSD = c • 1 := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨c, hc⟩ : ∃ c : ℂ, b.rep hempty subset_rfl = c • 1 :=
    ⟨_, N.emptyEquivComplex.injective (by rw [map_smul, map_one, smul_eq_mul, mul_one])⟩
  refine ⟨c, fun D hD hSD => ?_⟩
  rw [← hb.rep_eq hD (empty_subset D) hSD, b.rep_eq_commIsotony hempty hD, hc, map_smul, map_one]

end LocalisedObservable

end HaagKastlerNet

namespace GeneralCovarianceStructure

open Spacetime Spacetime.LorentzianSpacetime

variable {𝔘 : NetTheory} (Θ : GeneralCovarianceStructure 𝔘)

/-! ### The dichotomy -/

section Dichotomy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **A gauge-invariant observable is central or its diamond is unmovable**: let L be a
Lorentzian spacetime, O ⊆ B diamonds of L, π a *-representation of 𝔘_L(B) with local von Neumann
algebra R(O) = π(𝔘_L(O))'', and a an observable localised in O in the background L that is gauge
invariant for Θ. If O is spacelike-movable within B, then π(i(O, B)(a_O)) ∈ R(O) ∩ R(O)'.

Read as a dichotomy: either the operator of a lies in the centre of R(O), or O is not
spacelike-movable within B. No factor is assumed; the scalar form is
`IsGaugeInvariant.exists_eq_smul_one_of_isSpacelikeMovableWithin`.

Blueprint: thrm:gauge-invariant-central-or-unmovable -/
theorem IsGaugeInvariant.mem_localVonNeumann_inter_centralizer
    {L : Spacetime.LorentzianSpacetime} {O B : Set L.toAbstractIdentityComponent.Carrier}
    (hO : L.toAbstractIdentityComponent.IsBasisSet O)
    (hB : L.toAbstractIdentityComponent.IsBasisSet B) (hOB : O ⊆ B)
    (π : (𝔘 L).algebra B →⋆ₐ[ℂ] (H →L[ℂ] H))
    {a : (𝔘 L).LocalisedObservable O} (ha : Θ.IsGaugeInvariant a)
    (hmov : L.IsSpacelikeMovableWithin O B) :
    π ((𝔘 L).commIsotony hO hB hOB (a.rep hO subset_rfl)) ∈
      (𝔘 L).localVonNeumann π hO hB hOB ∩
        Set.centralizer ((𝔘 L).localVonNeumann π hO hB hOB) := by
  obtain ⟨ψ, hψ, D', hD', hD'B, hs, hψO⟩ := hmov
  obtain ⟨aψ, hcorr⟩ := ha ψ hψ
  obtain ⟨y, hy⟩ := hcorr.exists_commIsotony_eq hO hD' hB hOB hD'B (by exact hψO)
  exact (𝔘 L).mem_localVonNeumann_inter_centralizer_of_commIsotony_eq hB hO hD' hOB hD'B hs π hy

/-- **In a factor: scalar or unmovable**: let L be a Lorentzian spacetime, O ⊆ B diamonds of L,
π a *-representation of 𝔘_L(B) in which R(O) = π(𝔘_L(O))'' is a factor, and a an observable
localised in O in the background L that is gauge invariant for Θ. If O is spacelike-movable within
B, then π(i(O, B)(a_O)) = λ · 1 for some λ ∈ ℂ. So either the operator is a scalar or O is not
spacelike-movable within B.

Blueprint: crllr:gauge-invariant-scalar-or-unmovable -/
theorem IsGaugeInvariant.exists_eq_smul_one_of_isSpacelikeMovableWithin
    {L : Spacetime.LorentzianSpacetime} {O B : Set L.toAbstractIdentityComponent.Carrier}
    (hO : L.toAbstractIdentityComponent.IsBasisSet O)
    (hB : L.toAbstractIdentityComponent.IsBasisSet B) (hOB : O ⊆ B)
    (π : (𝔘 L).algebra B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hfac : IsFactor ((𝔘 L).localVonNeumann π hO hB hOB))
    {a : (𝔘 L).LocalisedObservable O} (ha : Θ.IsGaugeInvariant a)
    (hmov : L.IsSpacelikeMovableWithin O B) :
    ∃ c : ℂ, π ((𝔘 L).commIsotony hO hB hOB (a.rep hO subset_rfl)) = c • (1 : H →L[ℂ] H) := by
  have h := IsGaugeInvariant.mem_localVonNeumann_inter_centralizer Θ hO hB hOB π ha hmov
  rw [hfac] at h
  exact h

end Dichotomy

/-! ### Transport of a localised observable along a relabelling -/

/-- The transported family b = (b_D): for a relabelling e from L₁ to L, a set S₁ of points of L₁
and an observable a¹ localised in S₁ in the background L₁, its representative in a diamond D of
L with e(S₁) ⊆ D is

b_D = i(e(E_D), D)(Θ_e(E_D)(a¹_(E_D))) ∈ 𝔘_L(D), with E_D = e⁻¹(D),

a diamond of L₁ containing S₁ with e(E_D) ⊆ D (`IsRelabelling.isBasisSet_preimage`), and i the
isotony embeddings of 𝔘_L. `isLocalised_transportRep` shows that it is compatible, and
`transport` is the resulting localised observable.

Blueprint: lmm:localised-observable-transport-compatible -/
noncomputable def transportRep {L₁ L : Spacetime.LorentzianSpacetime}
    {e : L₁.Carrier ≃ L.Carrier} (he : IsRelabelling L₁ L e)
    {S₁ : Set L₁.toAbstractIdentityComponent.Carrier}
    (a₁ : (𝔘 L₁).LocalisedObservable S₁) :
    ∀ ⦃D : Set L.toAbstractIdentityComponent.Carrier⦄,
      L.toAbstractIdentityComponent.IsBasisSet D → ⇑e '' S₁ ⊆ D → (𝔘 L).algebra D :=
  fun _ hD hSD =>
    (𝔘 L).commIsotony (he.isBasisSet_image (he.isBasisSet_preimage hD hSD).1) hD
      (he.isBasisSet_preimage hD hSD).2.2
      ((Θ.equiv e he).theta (he.isBasisSet_preimage hD hSD).1
        (a₁.rep (he.isBasisSet_preimage hD hSD).1 (he.isBasisSet_preimage hD hSD).2.1))

/-- **The transported family is compatible**: for a relabelling e from L₁ to L and an observable
a¹ localised in S₁ in the background L₁, the family b = `transportRep` satisfies
i(D₁, D₂)(b_(D₁)) = b_(D₂) for all diamonds D₁ ⊆ D₂ of L with e(S₁) ⊆ D₁, so b is an observable
localised in e(S₁) in the background L.

Blueprint: lmm:localised-observable-transport-compatible -/
theorem isLocalised_transportRep {L₁ L : Spacetime.LorentzianSpacetime}
    {e : L₁.Carrier ≃ L.Carrier} (he : IsRelabelling L₁ L e)
    {S₁ : Set L₁.toAbstractIdentityComponent.Carrier}
    (a₁ : (𝔘 L₁).LocalisedObservable S₁) :
    (𝔘 L).IsLocalised (⇑e '' S₁) (Θ.transportRep he a₁) := by
  intro D₁ D₂ h₁ h₂ h₁₂ hS
  obtain ⟨hE₁, hS₁, heE₁⟩ := he.isBasisSet_preimage h₁ hS
  obtain ⟨hE₂, -, heE₂⟩ := he.isBasisSet_preimage h₂ (hS.trans h₁₂)
  change (𝔘 L).commIsotony h₁ h₂ h₁₂ ((𝔘 L).commIsotony (he.isBasisSet_image hE₁) h₁ heE₁
      ((Θ.equiv e he).theta hE₁ (a₁.rep hE₁ hS₁))) =
    (𝔘 L).commIsotony (he.isBasisSet_image hE₂) h₂ heE₂
      ((Θ.equiv e he).theta hE₂ (a₁.rep hE₂ (hS₁.trans (preimage_mono h₁₂))))
  rw [← a₁.isLocalised hE₁ hE₂ (preimage_mono h₁₂) hS₁, (Θ.equiv e he).naturality]
  exact (DFunLike.congr_fun ((𝔘 L).commIsotony_comp _ h₁ h₂ heE₁ h₁₂) _).trans
    (DFunLike.congr_fun ((𝔘 L).commIsotony_comp _ _ h₂ (image_mono (preimage_mono h₁₂)) heE₂)
      _).symm

/-- The transport e_*a¹ of an observable a¹ localised in S₁ in the background L₁ along a
relabelling e from L₁ to L: the observable localised in e(S₁) in the background L whose
representative in a diamond D ⊇ e(S₁) of L is b_D = i(e(E_D), D)(Θ_e(E_D)(a¹_(E_D))), with
E_D = e⁻¹(D) (`transportRep`). For ψ ∈ Diff₀(M) and the relabelling ψ from ψ\*L to L
(`isRelabelling_pullback`), an observable localised in S in the background ψ\*L has transport
localised in ψ(S) in the background L (`pullbackCarrierEquiv_apply`).

No diamond containing e(S₁) is required: if there is none, e_*a¹ is the empty family.

Blueprint: def:localised-observable-transport -/
noncomputable def transport {L₁ L : Spacetime.LorentzianSpacetime}
    {e : L₁.Carrier ≃ L.Carrier} (he : IsRelabelling L₁ L e)
    {S₁ : Set L₁.toAbstractIdentityComponent.Carrier}
    (a₁ : (𝔘 L₁).LocalisedObservable S₁) : (𝔘 L).LocalisedObservable (⇑e '' S₁) where
  rep := Θ.transportRep he a₁
  isLocalised := Θ.isLocalised_transportRep he a₁

variable {Θ}

/-- **A transported correspondent agrees with the observable**: for a relabelling e from L₁ to L,
an observable a¹ localised in S₁ in the background L₁ and an observable a localised in S in the
background L that correspond under Θ_e, the transport e_*a¹, localised in e(S₁), and a agree.

Blueprint: lmm:localised-observable-transport-agrees -/
theorem Corresponds.transport_agrees {L₁ L : Spacetime.LorentzianSpacetime}
    {e : L₁.Carrier ≃ L.Carrier} {he : IsRelabelling L₁ L e}
    {S₁ : Set L₁.toAbstractIdentityComponent.Carrier}
    {S : Set L.toAbstractIdentityComponent.Carrier}
    {a₁ : (𝔘 L₁).LocalisedObservable S₁} {a : (𝔘 L).LocalisedObservable S}
    (h : Θ.Corresponds he a₁ a) : (Θ.transport he a₁).Agrees a := by
  intro D₁ D₂ D₃ h₁ h₂ h₃ hS hT h₁₃ h₂₃
  obtain ⟨hE, hS₁E, heE⟩ := he.isBasisSet_preimage h₁ hS
  exact (DFunLike.congr_fun ((𝔘 L).commIsotony_comp _ h₁ h₃ heE h₁₃) _).trans
    (h hE hS₁E h₂ hT h₃ (heE.trans h₁₃) h₂₃)

variable (Θ)

/-! ### Gauge invariance within a set -/

/--
A localised observable is gauge invariant within a set W for Θ: it has a corresponding
description over every pullback background ψ\*L with ψ connected to the identity and supported in
W.

Let L be a Lorentzian spacetime with underlying manifold M, W a set of points of M, S a set of
points of L, and a an observable localised in S in the background L. The observable a is gauge
invariant within W when for every ψ ∈ Diff₀(M) supported in W (`DiffeoGroup.IsSupportedIn`) there
is an observable a^ψ localised in S in the background ψ\*L that corresponds to a under Θ_ψ, ψ being
the relabelling from ψ\*L to L (`isRelabelling_pullback`, `Corresponds`).

This is gauge invariance (`IsGaugeInvariant`) restricted to the diffeomorphisms connected to the
identity that are trivial outside a compact subset of W. It is the form that survives restricting
the gauge group to diffeomorphisms trivial near infinity.

Blueprint: def:gauge-invariant-within
-/
def IsGaugeInvariantWithin {L : Spacetime.LorentzianSpacetime} (W : Set L.Carrier)
    {S : Set L.toAbstractIdentityComponent.Carrier} (a : (𝔘 L).LocalisedObservable S) : Prop :=
  ∀ (ψ : DiffeoGroup L.toSpacetime)
    (hψ : ψ ∈ DiffeoGroup.identityComponent L.toSpacetime), ψ.IsSupportedIn W →
    ∃ aψ : (𝔘 (L.pullback ψ.toDiffeo)).LocalisedObservable S,
      Θ.Corresponds (isRelabelling_pullback L hψ) aψ a

variable {Θ}

/-- **Gauge invariance implies gauge invariance within every set**: an observable that is gauge
invariant for Θ is gauge invariant within W for every set W of points of the underlying manifold.

Blueprint: lmm:gauge-invariant-within-of-gauge-invariant -/
theorem IsGaugeInvariant.isGaugeInvariantWithin {L : Spacetime.LorentzianSpacetime}
    {S : Set L.toAbstractIdentityComponent.Carrier} {a : (𝔘 L).LocalisedObservable S}
    (ha : Θ.IsGaugeInvariant a) (W : Set L.Carrier) : Θ.IsGaugeInvariantWithin W a :=
  fun ψ hψ _ => ha ψ hψ

/-- **Transport along a supported diffeomorphism**: if an observable a localised in S in the
background L is gauge invariant within W for Θ, then for every ψ ∈ Diff₀(M) supported in W the
observable a is measurable in ψ(S): some observable localised in ψ(S) in the background L agrees
with a.

Blueprint: lmm:gauge-invariant-within-transport -/
theorem IsGaugeInvariantWithin.isMeasurableIn_image {L : Spacetime.LorentzianSpacetime}
    {W : Set L.Carrier} {S : Set L.toAbstractIdentityComponent.Carrier}
    {a : (𝔘 L).LocalisedObservable S} (ha : Θ.IsGaugeInvariantWithin W a)
    {ψ : DiffeoGroup L.toSpacetime} (hψ : ψ ∈ DiffeoGroup.identityComponent L.toSpacetime)
    (hψW : ψ.IsSupportedIn W) :
    a.IsMeasurableIn (⇑ψ.toDiffeo '' S) := by
  obtain ⟨aψ, hcorr⟩ := ha ψ hψ hψW
  exact ⟨Θ.transport (isRelabelling_pullback L hψ) aψ, hcorr.transport_agrees⟩

/-! ### No location -/

/-- **A gauge-invariant observable has no location**: let L be a Lorentzian spacetime with
underlying manifold M, W a set of points of M that is open and preconnected in the manifold
topology, S ⊊ W, and a an observable localised in S in the background L that is gauge invariant
within W for Θ. Then for every point x of M there are ψ ∈ Diff₀(M) and an observable b localised
in ψ(S) in the background L such that
(1) ψ is supported in W, and ψ(S) ⊆ W;
(2) x ∉ ψ(S);
(3) a and b agree; in particular a_D = b_D in 𝔘_L(D) for every diamond D ⊇ W of L.

When W lies in a diamond D, the last clause shows that the conclusion is not vacuous: a and b both
have representatives in D, and they are equal. Neither local commutativity (Axiom 3) nor a factor
is used. The set W is a hypothesis, open and preconnected in the manifold topology; diamonds are
proved open only in the Alexandrov topology.

Blueprint: thrm:gauge-invariant-no-location -/
theorem IsGaugeInvariantWithin.exists_notMem_image_agrees {L : Spacetime.LorentzianSpacetime}
    {W : Set L.Carrier} (hW : IsOpen W) (hWc : IsPreconnected W)
    {S : Set L.toAbstractIdentityComponent.Carrier} (hSW : S ⊂ W)
    {a : (𝔘 L).LocalisedObservable S} (ha : Θ.IsGaugeInvariantWithin W a) (x : L.Carrier) :
    ∃ ψ ∈ DiffeoGroup.identityComponent L.toSpacetime, ψ.IsSupportedIn W ∧
      ∃ hψS : ⇑ψ.toDiffeo '' S ⊆ W, x ∉ ⇑ψ.toDiffeo '' S ∧
        ∃ b : (𝔘 L).LocalisedObservable (⇑ψ.toDiffeo '' S), a.Agrees b ∧
          ∀ ⦃D : Set L.toAbstractIdentityComponent.Carrier⦄
            (hD : L.toAbstractIdentityComponent.IsBasisSet D) (hWD : W ⊆ D),
            a.rep hD (hSW.subset.trans hWD) = b.rep hD (hψS.trans hWD) := by
  obtain ⟨ψ, hψ, hψW, hψS, hx⟩ := Spacetime.exists_isSupportedIn_notMem_image hW hWc hSW x
  obtain ⟨b, hba⟩ := ha.isMeasurableIn_image hψ hψW
  exact ⟨ψ, hψ, hψW, hψS, hx, b, hba.symm, fun D hD hWD => hba.symm.rep_eq hD _ _⟩

/-- **No point lies in every measurement region**: let W be a set of points of the underlying
manifold that is open and preconnected in the manifold topology, S ⊊ W, and a an observable
localised in S in the background L that is gauge invariant within W for Θ. Then for every point x
there is a set T ⊆ W with x ∉ T in which a is measurable. Equivalently, the intersection of all
sets T ⊆ W in which a is measurable is empty.

Blueprint: crllr:no-point-in-every-measurement-region -/
theorem IsGaugeInvariantWithin.exists_notMem_isMeasurableIn {L : Spacetime.LorentzianSpacetime}
    {W : Set L.Carrier} (hW : IsOpen W) (hWc : IsPreconnected W)
    {S : Set L.toAbstractIdentityComponent.Carrier} (hSW : S ⊂ W)
    {a : (𝔘 L).LocalisedObservable S} (ha : Θ.IsGaugeInvariantWithin W a) (x : L.Carrier) :
    ∃ T : Set L.toAbstractIdentityComponent.Carrier, T ⊆ W ∧ x ∉ T ∧ a.IsMeasurableIn T := by
  obtain ⟨ψ, -, -, hψS, hx, b, hab, -⟩ := ha.exists_notMem_image_agrees hW hWc hSW x
  exact ⟨_, hψS, hx, b, hab.symm⟩

/-- **A smallest measurement region is empty**: let W be a set of points of the underlying
manifold that is open and preconnected in the manifold topology, S ⊊ W, and a an observable
localised in S in the background L that is gauge invariant within W for Θ. If T₀ is a set of
points of L with T₀ ⊆ T for every set T ⊆ W in which a is measurable, then T₀ = ∅.

Blueprint: crllr:smallest-measurement-region-empty -/
theorem IsGaugeInvariantWithin.eq_empty_of_forall_subset {L : Spacetime.LorentzianSpacetime}
    {W : Set L.Carrier} (hW : IsOpen W) (hWc : IsPreconnected W)
    {S : Set L.toAbstractIdentityComponent.Carrier} (hSW : S ⊂ W)
    {a : (𝔘 L).LocalisedObservable S} (ha : Θ.IsGaugeInvariantWithin W a)
    {T₀ : Set L.toAbstractIdentityComponent.Carrier}
    (hT₀ : ∀ T : Set L.toAbstractIdentityComponent.Carrier, T ⊆ W → a.IsMeasurableIn T →
      T₀ ⊆ T) :
    T₀ = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨T, hTW, hxT, hT⟩ := ha.exists_notMem_isMeasurableIn hW hWc hSW x
  exact hxT (hT₀ T hTW hT hx)

/-- **An invariant observable with a smallest region is a scalar**: let L be a Lorentzian
spacetime containing a point p with p ∉ I⁺(p), W a set of points of the underlying manifold that
is open and preconnected in the manifold topology, S ⊊ W, and a an observable localised in S in
the background L that is gauge invariant within W for Θ. Let T₀ be a set of points of L such that
a is measurable in T₀, and T₀ ⊆ T for every set T ⊆ W in which a is measurable. Then there is
c ∈ ℂ with a_D = c · 1 in 𝔘_L(D) for every diamond D ⊇ S of L.

**Restriction:** the point p with p ∉ I⁺(p) is a hypothesis. It follows from the Hausdorff
property of the Alexandrov topology that every Lorentzian spacetime carries (`alexandrov_t2`): a
closed timelike trip through p passes through some q ≠ p with p ≪ q ≪ p, and then every diamond
containing p contains q. Removing the hypothesis is waiting on splitting a timelike trip at an
interior point.

Blueprint: crllr:smallest-measurement-region-scalar -/
theorem IsGaugeInvariantWithin.exists_rep_eq_smul_one {L : Spacetime.LorentzianSpacetime}
    {p : L.Carrier} (hp : p ∉ chronologicalFuture L.toSpacetime L.timeOrientation p)
    {W : Set L.Carrier} (hW : IsOpen W) (hWc : IsPreconnected W)
    {S : Set L.toAbstractIdentityComponent.Carrier} (hSW : S ⊂ W)
    {a : (𝔘 L).LocalisedObservable S} (ha : Θ.IsGaugeInvariantWithin W a)
    {T₀ : Set L.toAbstractIdentityComponent.Carrier}
    (hb : a.IsMeasurableIn T₀)
    (hT₀ : ∀ T : Set L.toAbstractIdentityComponent.Carrier, T ⊆ W → a.IsMeasurableIn T →
      T₀ ⊆ T) :
    ∃ c : ℂ, ∀ ⦃D : Set L.toAbstractIdentityComponent.Carrier⦄
      (hD : L.toAbstractIdentityComponent.IsBasisSet D) (hSD : S ⊆ D),
      a.rep hD hSD = c • 1 := by
  obtain rfl := ha.eq_empty_of_forall_subset hW hWc hSW hT₀
  exact hb.exists_rep_eq_smul_one (isBasisSet_empty_of_notMem_chronologicalFuture hp).2

end GeneralCovarianceStructure

end HaagKastlerCurved

end AQFT

end Hilbert6
