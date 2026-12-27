/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.AQFT.HaagKastlerCurved.LocalVonNeumann
import Hilbert6.Operators.Modular.Tomita
import Hilbert6.Spectral.Stone.Basic

/-!
# Representations of the curved net and the algebras of regions

A curved Haag–Kastler net has no quasilocal algebra. A *representation of the net*
(`HaagKastlerNet.NetRepresentation`) is a family of unital `*`-homomorphisms
`π_B : 𝔘(B) → B(H)`, one for every basis set `B`, compatible with the isotony embeddings of
Axiom 2. In such a representation the von Neumann algebra of an arbitrary region `O` is
`R(O) = S(O)''`, where `S(O)` is the union of the images `π_B(𝔘(B))` of the basis sets `B ⊆ O`
(`NetRepresentation.regionVonNeumann`). It agrees with the local von Neumann algebra on basis
sets, is monotone in `O`, and is carried to `R(g O)` by any unitary implementing an isometry `g`
on the net.

A representation is *covariant for a flow* `φ : ℝ → Isom(M)` (`NetRepresentation.IsFlowCovariant`)
when a strongly continuous one-parameter unitary group `V` implements `φ` on the net and fixes a
vector `Ω`. On a region `W` with `φ_t W = W`, `V(t)` then preserves `R(W)`.

## Notation

* `conj[V] a` is `V a V⁻¹` for a unitary `V : H ≃ₗᵢ[ℂ] H`, as in
  `Hilbert6.AQFT.HaagKastler.CovariantVacuum`.

Commutants are `Set.centralizer` in the bounded operators on `H`.
-/

open scoped Pointwise

/-- The conjugate `V a V⁻¹` of a bounded operator `a` by a unitary `V`. -/
local notation "conj[" V "] " a =>
  ContinuousLinearMap.comp (LinearIsometry.toContinuousLinearMap
    (LinearIsometryEquiv.toLinearIsometry V))
    (ContinuousLinearMap.comp a (LinearIsometry.toContinuousLinearMap
      (LinearIsometryEquiv.toLinearIsometry (LinearIsometryEquiv.symm V))))

namespace Hilbert6
namespace AQFT
namespace HaagKastlerCurved

open Hilbert6.Modular
open Hilbert6.Spectral.Stone (IsOneParameterUnitaryGroup IsStronglyContinuous)

namespace LorentzianSpacetime

variable (M : LorentzianSpacetime)

/-- Translating the basis sets of a region: for an isometry `g` and a region `O`, every basis set
`B ⊆ O` gives a basis set `g B ⊆ g O`, and every basis set `B' ⊆ g O` is `g B` for the basis set
`B = g⁻¹ B' ⊆ O`.

Blueprint: lmm:basis-set-translate-in-curved-spacetime -/
theorem isBasisSet_translate (g : M.Isom) (O : Set M.Carrier) :
    (∀ B : Set M.Carrier, M.IsBasisSet B → B ⊆ O → M.IsBasisSet (g • B) ∧ g • B ⊆ g • O) ∧
      ∀ B' : Set M.Carrier, M.IsBasisSet B' → B' ⊆ g • O →
        M.IsBasisSet (g⁻¹ • B') ∧ g⁻¹ • B' ⊆ O ∧ g • (g⁻¹ • B') = B' := by
  refine ⟨fun B hB hBO => ⟨M.isBasisSet_smul g hB, Set.smul_set_mono hBO⟩,
    fun B' hB' hB'O => ⟨M.isBasisSet_smul g⁻¹ hB', ?_, smul_inv_smul g B'⟩⟩
  simpa using Set.smul_set_mono (a := g⁻¹) hB'O

end LorentzianSpacetime

namespace HaagKastlerNet

variable {M : LorentzianSpacetime} (N : HaagKastlerNet M)

/-- A representation `π` of the curved net on a Hilbert space `H`: a unital `*`-homomorphism
`π_B : 𝔘(B) → B(H)` for every basis set `B` of `M`, compatible with the isotony embeddings
`i(B₁, B₂)` of Axiom 2 (`commIsotony`): `π_{B₂}(i(B₁, B₂)(a)) = π_{B₁}(a)` for all basis sets
`B₁ ⊆ B₂` and all `a ∈ 𝔘(B₁)`.

Curved spacetime has no quasilocal algebra, so a representation of the whole net is a compatible
family of representations of the local algebras. Each `π_B` is relative to a proof that `B` is a
basis set, as for `localOperators`; by proof irrelevance it depends only on `B`.

Blueprint: def:net-representation-in-curved-spacetime -/
structure NetRepresentation (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The unital `*`-homomorphism `π_B : 𝔘(B) → B(H)` of a basis set `B`. -/
  rep : ∀ ⦃B : Set M.Carrier⦄, M.IsBasisSet B → (N.algebra B →⋆ₐ[ℂ] (H →L[ℂ] H))
  /-- Compatibility with isotony: `π_{B₂}(i(B₁, B₂)(a)) = π_{B₁}(a)` for basis sets `B₁ ⊆ B₂`. -/
  rep_commIsotony : ∀ ⦃B₁ B₂ : Set M.Carrier⦄ (h₁ : M.IsBasisSet B₁) (h₂ : M.IsBasisSet B₂)
    (h : B₁ ⊆ B₂) (a : N.algebra B₁), rep h₂ (N.commIsotony h₁ h₂ h a) = rep h₁ a

namespace NetRepresentation

variable {N}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (π : N.NetRepresentation H)

/-- The generating set `S(O) = ⋃ {π_B(𝔘(B)) | B a basis set, B ⊆ O}` of the algebra of a region
`O`, the union of the images of the local algebras of the basis sets contained in `O`.

Blueprint: def:region-algebra-in-curved-spacetime -/
def regionGeneratingSet (O : Set M.Carrier) : Set (H →L[ℂ] H) :=
  ⋃ (B : Set M.Carrier) (hB : M.IsBasisSet B) (_ : B ⊆ O), Set.range (π.rep hB)

/-- The von Neumann algebra `R(O) = S(O)''` of an arbitrary region `O` in the representation `π`.

It is a derived object, not part of the net axioms, and exists only in a representation. The
inclusion `B ⊆ O` of basis sets is plain inclusion. The generating set is the union of the images
`π_B(𝔘(B))`, not of their bicommutants; the two unions have the same bicommutant. A region
containing no nonempty basis set has `R(O) = ℂ1`.

Blueprint: def:region-algebra-in-curved-spacetime -/
def regionVonNeumann (O : Set M.Carrier) : Set (H →L[ℂ] H) :=
  Set.centralizer (Set.centralizer (π.regionGeneratingSet O))

/-- The generating set `S(O)` is self-adjoint and `R(O)` is a von Neumann algebra.

Blueprint: lmm:region-algebra-von-neumann-in-curved-spacetime -/
theorem regionVonNeumann_isVonNeumannSet (O : Set M.Carrier) :
    (∀ a ∈ π.regionGeneratingSet O, star a ∈ π.regionGeneratingSet O) ∧
      IsVonNeumannSet (π.regionVonNeumann O) := by
  have hcent : ∀ {S : Set (H →L[ℂ] H)}, (∀ a ∈ S, star a ∈ S) →
      (∀ a ∈ Set.centralizer S, star a ∈ Set.centralizer S) := fun {S} hS a ha => by
    have hA : (StarSubalgebra.centralizer ℂ S : Set (H →L[ℂ] H)) = Set.centralizer S := by
      rw [StarSubalgebra.coe_centralizer,
        Set.union_eq_left.mpr fun b hb => by simpa using hS _ hb]
    rw [← hA] at ha ⊢
    exact star_mem ha
  have hS : ∀ a ∈ π.regionGeneratingSet O, star a ∈ π.regionGeneratingSet O := by
    simp only [regionGeneratingSet, Set.mem_iUnion]
    rintro _ ⟨B, hB, hBO, a, rfl⟩
    exact ⟨B, hB, hBO, star a, map_star _ _⟩
  exact ⟨hS, hcent (hcent hS), Set.centralizer_centralizer_centralizer _⟩

/-- Isotony of region algebras: if `O₁ ⊆ O₂`, then `S(O₁) ⊆ S(O₂)` and `R(O₁) ⊆ R(O₂)`.

Blueprint: lmm:region-algebra-mono-in-curved-spacetime -/
theorem regionVonNeumann_mono {O₁ O₂ : Set M.Carrier} (h : O₁ ⊆ O₂) :
    π.regionGeneratingSet O₁ ⊆ π.regionGeneratingSet O₂ ∧
      π.regionVonNeumann O₁ ⊆ π.regionVonNeumann O₂ := by
  have hS : π.regionGeneratingSet O₁ ⊆ π.regionGeneratingSet O₂ := fun x hx => by
    simp only [regionGeneratingSet, Set.mem_iUnion] at hx ⊢
    obtain ⟨B, hB, hBO, hx⟩ := hx
    exact ⟨B, hB, hBO.trans h, hx⟩
  exact ⟨hS, Set.centralizer_subset (Set.centralizer_subset hS)⟩

/-- Local operators lie in the region algebra: if `B ⊆ O` is a basis set, then
`π_B(𝔘(B)) ⊆ S(O) ⊆ R(O)`.

Blueprint: lmm:region-algebra-contains-local-in-curved-spacetime -/
theorem range_rep_subset_regionVonNeumann {B O : Set M.Carrier} (hB : M.IsBasisSet B)
    (hBO : B ⊆ O) :
    Set.range (π.rep hB) ⊆ π.regionGeneratingSet O ∧
      π.regionGeneratingSet O ⊆ π.regionVonNeumann O :=
  ⟨fun _ hx => Set.mem_iUnion₂.2 ⟨B, hB, Set.mem_iUnion.2 ⟨hBO, hx⟩⟩,
    Set.subset_centralizer_centralizer⟩

/-- On a basis set `B`, the generating set is the image of its local algebra:
`S(B) = π_B(𝔘(B))`.

Blueprint: lmm:region-generating-set-basis-set-in-curved-spacetime -/
theorem regionGeneratingSet_of_isBasisSet {B : Set M.Carrier} (hB : M.IsBasisSet B) :
    π.regionGeneratingSet B = Set.range (π.rep hB) := by
  refine subset_antisymm ?_ (π.range_rep_subset_regionVonNeumann hB subset_rfl).1
  simp only [regionGeneratingSet, Set.iUnion_subset_iff]
  rintro C hC hCB _ ⟨a, rfl⟩
  exact ⟨_, π.rep_commIsotony hC hB hCB a⟩

/-- On a basis set `B`, the algebra of the region `B` is the local von Neumann algebra
`π_B(𝔘(B))''` of the subregion `B ⊆ B` for the representation `π_B` of `𝔘(B)`.

Blueprint: lmm:region-algebra-basis-set-in-curved-spacetime -/
theorem regionVonNeumann_of_isBasisSet {B : Set M.Carrier} (hB : M.IsBasisSet B) :
    π.regionVonNeumann B = N.localVonNeumann (π.rep hB) hB hB subset_rfl := by
  rw [regionVonNeumann, π.regionGeneratingSet_of_isBasisSet hB]
  simp only [localVonNeumann, localOperators, π.rep_commIsotony]

/-- Covariance of the generating sets: if a unitary `X` implements an isometry `g` on the net,
`X π_B(a) X⁻¹ = π_{g B}(α_g(a))` for every basis set `B` and every `a ∈ 𝔘(B)`, then
`X S(O) X⁻¹ = S(g O)` for every region `O`.

Blueprint: lmm:region-generating-set-covariance-in-curved-spacetime -/
theorem conj_image_regionGeneratingSet (g : M.Isom) (X : H ≃ₗᵢ[ℂ] H)
    (hX : ∀ ⦃B : Set M.Carrier⦄ (hB : M.IsBasisSet B) (a : N.algebra B),
      (conj[X] (π.rep hB a)) = π.rep (M.isBasisSet_smul g hB) (N.covEquiv g B a))
    (O : Set M.Carrier) :
    (fun a => conj[X] a) '' π.regionGeneratingSet O = π.regionGeneratingSet (g • O) := by
  apply subset_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    simp only [regionGeneratingSet, Set.mem_iUnion, Set.mem_range] at hy
    obtain ⟨B, hB, hBO, a, rfl⟩ := hy
    beta_reduce; rw [hX hB a]
    exact (π.range_rep_subset_regionVonNeumann _ (Set.smul_set_mono hBO)).1 ⟨_, rfl⟩
  · intro y hy
    simp only [regionGeneratingSet, Set.mem_iUnion, Set.mem_range] at hy
    obtain ⟨B', hB', hB'O, a, rfl⟩ := hy
    obtain ⟨B, rfl⟩ : ∃ B, B' = g • B := ⟨g⁻¹ • B', (smul_inv_smul g B').symm⟩
    have hB : M.IsBasisSet B := by simpa using M.isBasisSet_smul g⁻¹ hB'
    refine ⟨π.rep hB ((N.covEquiv g B).symm a),
      (π.range_rep_subset_regionVonNeumann hB ?_).1 ⟨_, rfl⟩, ?_⟩
    · simpa using Set.smul_set_mono (a := g⁻¹) hB'O
    · beta_reduce; rw [hX hB, StarAlgEquiv.apply_symm_apply]

/-- Covariance of region algebras: if a unitary `X` implements an isometry `g` on the net,
`X π_B(a) X⁻¹ = π_{g B}(α_g(a))` for every basis set `B` and every `a ∈ 𝔘(B)`, then
`X R(O) X⁻¹ = R(g O)` for every region `O`.

Blueprint: thrm:region-algebra-covariance-in-curved-spacetime -/
theorem conj_image_regionVonNeumann (g : M.Isom) (X : H ≃ₗᵢ[ℂ] H)
    (hX : ∀ ⦃B : Set M.Carrier⦄ (hB : M.IsBasisSet B) (a : N.algebra B),
      (conj[X] (π.rep hB a)) = π.rep (M.isBasisSet_smul g hB) (N.covEquiv g B a))
    (O : Set M.Carrier) :
    (fun a => conj[X] a) '' π.regionVonNeumann O = π.regionVonNeumann (g • O) := by
  have hfun : (fun a => conj[X] a) = Hilbert6.lieConj X := by
    funext a; ext x; simp
  rw [regionVonNeumann, regionVonNeumann, ← π.conj_image_regionGeneratingSet g X hX O, hfun,
    (Hilbert6.lieConj X).image_centralizer_centralizer]

/-- A representation `π`, a vector `Ω` and a unitary family `V` are covariant for a flow
`φ : ℝ → Isom(M)`: `V` is a strongly continuous one-parameter unitary group, it implements the flow
on the net, `V(t) π_B(a) V(t)⁻¹ = π_{φ_t B}(α_{φ_t}(a))` for every `t`, every basis set `B` and
every `a ∈ 𝔘(B)`, and it fixes `Ω`. Here `φ_t B` is a basis set by `isBasisSet_smul`, and
`α_{φ_t} = covEquiv (φ t) B` is the covariance isomorphism of Axiom 5.

Only the one flow is implemented, and `Ω` is invariant only under it; there is no spectrum
condition and no cyclicity for the whole net. The group laws `φ 0 = 1` and
`φ (s + t) = φ s * φ t` of the flow are hypotheses of the theorems that use this predicate, not
clauses of it.

Blueprint: def:flow-covariant-representation-in-curved-spacetime -/
structure IsFlowCovariant (φ : ℝ → M.Isom) (Ω : H) (V : ℝ → (H ≃ₗᵢ[ℂ] H)) : Prop where
  /-- Group law: `V` is a one-parameter unitary group. -/
  isOneParameterUnitaryGroup : IsOneParameterUnitaryGroup V
  /-- Continuity: `V` is strongly continuous. -/
  isStronglyContinuous : IsStronglyContinuous V
  /-- Covariance: `V(t) π_B(a) V(t)⁻¹ = π_{φ_t B}(α_{φ_t}(a))`. -/
  covariant : ∀ (t : ℝ) ⦃B : Set M.Carrier⦄ (hB : M.IsBasisSet B) (a : N.algebra B),
    (conj[V t] (π.rep hB a)) = π.rep (M.isBasisSet_smul (φ t) hB) (N.covEquiv (φ t) B a)
  /-- Invariance: `V(t) Ω = Ω` for every `t`. -/
  invariant : ∀ t : ℝ, V t Ω = Ω

/-- The flow on an invariant region: if a unitary family `V` implements a flow `φ` on the net,
`V(t) π_B(a) V(t)⁻¹ = π_{φ_t B}(α_{φ_t}(a))` for every `t`, and `φ_t W = W` for every `t`, then
`R(W)` is a von Neumann algebra and `V(t) R(W) V(t)⁻¹ = R(W)` for every `t`.

Blueprint: crllr:invariant-region-flow-setting-in-curved-spacetime -/
theorem regionVonNeumann_flow_invariant (φ : ℝ → M.Isom) (V : ℝ → (H ≃ₗᵢ[ℂ] H))
    (hcov : ∀ (t : ℝ) ⦃B : Set M.Carrier⦄ (hB : M.IsBasisSet B) (a : N.algebra B),
      (conj[V t] (π.rep hB a)) = π.rep (M.isBasisSet_smul (φ t) hB) (N.covEquiv (φ t) B a))
    {W : Set M.Carrier} (hW : ∀ t : ℝ, φ t • W = W) :
    IsVonNeumannSet (π.regionVonNeumann W) ∧
      ∀ t : ℝ, (fun a => conj[V t] a) '' π.regionVonNeumann W = π.regionVonNeumann W :=
  ⟨(π.regionVonNeumann_isVonNeumannSet W).2, fun t => by
    rw [π.conj_image_regionVonNeumann (φ t) (V t) (hcov t) W, hW t]⟩

end NetRepresentation

end HaagKastlerNet

end HaagKastlerCurved
end AQFT
end Hilbert6
