/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
import Hilbert6.AQFT.HaagKastlerCurved.LocalAlgebra

/-!
# Axiom 4 in curved spacetime as a bridge principle

This file encodes the blueprint declaration `def:local-completeness-in-curved-spacetime`
(Axiom 4 of the Haag–Kastler axioms on a Lorentzian spacetime):

> All "observables" are local observables.

As in Minkowski spacetime (`Hilbert6.AQFT.HaagKastler.ObservableCorrespondence`), the axiom
relates the formalism to the world: a physical observable is a quantity that can be measured, not
a mathematical object. The encoding takes the physical observables as an uninterpreted type, and
the axiom is the assertion that each of them is answered by a self-adjoint element of a local
algebra. A curved spacetime has no quasilocal algebra, so each observable carries the basis set in
which it is measured, and its answer lies in the local algebra of that basis set. An observable
measured in `B` is measured in every larger basis set through isotony, so one region per
observable suffices.

## Main definitions

* `Hilbert6.AQFT.HaagKastlerCurved.ObservableCorrespondence`: the physical observables, the region
  of each, and the self-adjoint element of its local algebra that answers it.

## Main results

* `ObservableCorrespondence.isLocalObservable_measure`: the answer of an observable is a local
  observable in every representation of the local algebra of its region.
* `ObservableCorrespondence.maximal`: the correspondence is inhabited.

## Notes

The structure has no mathematical consumers, and `HaagKastlerNet` does not contain it. The
correspondence runs one way: nothing measurable lies outside the local algebras, but not every
self-adjoint local element need be measured, so the structure is cheaply inhabited
(`ObservableCorrespondence.maximal`, or `Observable := Empty`). The local reading of the axiom,
that every self-adjoint operator in the range of a local representation is a local observable,
holds for every net and is the theorem `localAlgebra_of`.
-/

namespace Hilbert6
namespace AQFT
namespace HaagKastlerCurved

universe u v w

variable {M : LorentzianSpacetime.{u}}

/--
Axiom 4 in curved spacetime (local completeness): every physical observable is a local observable.

The physical observables form an uninterpreted type `Observable`. Each observable `o` is measured
in a basis set `region o`, and `measure o` is the element of the local algebra 𝔘(region o) that
answers it; the axiom asks that every such element be self-adjoint. Then `π (measure o)` is a local
observable in every representation π of 𝔘(region o) (`isLocalObservable_measure`).

The inclusion runs one way only: nothing measurable lies outside the local algebras, but not every
self-adjoint element of a local algebra need be measured. Accordingly the structure is easy to
inhabit (`ObservableCorrespondence.maximal`), no theorem about nets uses it, and `HaagKastlerNet`
does not contain it.

Blueprint: def:local-completeness-in-curved-spacetime
-/
structure ObservableCorrespondence (U : LocalNet.{u, v} M) where
  /-- The physical observables, an uninterpreted type. -/
  Observable : Type w
  /-- The basis set in which each observable is measured. -/
  region : Observable → Set M.Carrier
  /-- The region of each observable is a basis set. -/
  isBasisSet_region : ∀ o, M.IsBasisSet (region o)
  /-- The element of the local algebra of its region that answers each observable. -/
  measure : ∀ o, U.algebra (region o)
  /-- The axiom: every physical observable corresponds to a self-adjoint element of the local
  algebra of its region, and hence to a local observable in every representation of that algebra
  (`isLocalObservable_measure`). -/
  isSelfAdjoint_measure : ∀ o, IsSelfAdjoint (measure o)

namespace ObservableCorrespondence

/-- **The answer of an observable is a local observable in every representation.** For every
representation π of the local algebra 𝔘(region o), `π (measure o)` is a local observable: the
self-adjoint element `measure o` is the witness.

Blueprint: def:local-completeness-in-curved-spacetime -/
theorem isLocalObservable_measure {U : LocalNet.{u, v} M} (C : ObservableCorrespondence.{u, v, w} U)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (o : C.Observable) (π : U.algebra (C.region o) →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    IsLocalObservable π (π (C.measure o)) :=
  ⟨C.measure o, C.isSelfAdjoint_measure o, rfl⟩

/-- **The correspondence is inhabited.** The observables are the pairs of a basis set `B` and a
self-adjoint element of 𝔘(B), each measured in `B` by itself. This shows that
`ObservableCorrespondence` is not empty; it is not a claim that every self-adjoint local element is
measured.

Blueprint: def:local-completeness-in-curved-spacetime -/
def maximal (U : LocalNet.{u, v} M) : ObservableCorrespondence.{u, v, max u v} U where
  Observable :=
    Σ B : {B : Set M.Carrier // M.IsBasisSet B}, {a : U.algebra B.val // IsSelfAdjoint a}
  region o := o.fst.val
  isBasisSet_region o := o.fst.property
  measure o := o.snd.val
  isSelfAdjoint_measure o := o.snd.property

end ObservableCorrespondence

end HaagKastlerCurved
end AQFT
end Hilbert6
