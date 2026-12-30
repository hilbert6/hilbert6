# Proposal: Axiom 4 in curved spacetime as an observable correspondence

Status: proposal accepted; the five decisions are recorded in §4. The net structures are user
design decisions; the user accepted all five recommendations. Nothing in the code has been changed
yet.

## 1. The problem

The two Haag–Kastler net structures treat Axiom 4 differently.

- **Minkowski** (`Hilbert6.AQFT.HaagKastler.HaagKastlerNet`, `HaagKastler/Net.lean`). Axiom 4,
  quasilocal completeness, is not a field.
  - The quasilocal algebra is constructed (`HaagKastlerNet.quasilocal`).
  - "Every physical observable is a quasilocal observable" is the separate structure
    `ObservableCorrespondence` (`HaagKastler/ObservableBridge.lean`, blueprint
    `def:quasilocal-completeness`). It has an uninterpreted type `Observable`, a map `measure` into
    the quasilocal algebra, and `isSelfAdjoint_measure`.
  - No theorem about nets uses it, and it is easy to inhabit (`ObservableCorrespondence.maximal`).
- **Curved** (`Hilbert6.AQFT.HaagKastlerCurved.HaagKastlerNet`, `HaagKastlerCurved/Net.lean`).
  Axiom 4 is the field `localAlgebra : LocalAlgebra U`.
  - `LocalAlgebra` (`HaagKastlerCurved/LocalAlgebra.lean:134`) reads the axiom locally: for every
    basis set `B`, every representation `π` of `𝔘(B)` and every self-adjoint `T ∈ range π`,
    `T = π(a)` for a self-adjoint `a`.
  - `localAlgebra_of` (`LocalAlgebra.lean:145`) proves this for every local net, by taking the
    self-adjoint part of `b`.

The curved field is therefore a theorem stored as an axiom.
- It constrains nothing. The only construction, `trivialHaagKastlerNet` (`Net.lean:416`), fills it
  with `localAlgebra_of`.
- Its only use, `isLocalObservable_of_isSelfAdjoint` (`Net.lean:288`), could call
  `localAlgebra_of` directly.
- The blueprint axiom it formalises (`def:local-completeness-in-curved-spacetime`, "All
  'observables' are local observables", following `sec9/axiom-4-local-algebra.tex`) is a claim about
  physical observables, as the Minkowski one is. The local reading keeps the form and loses that
  content.

## 2. Proposal

1. **Remove the field `localAlgebra` from the curved `HaagKastlerNet`.** The structure then bundles
   Axioms 1, 2, 3 and 5, as the Minkowski one does, and its docstring says why Axiom 4 is not a
   field.
2. **Keep `LocalAlgebra` and `localAlgebra_of`** as a definition and a theorem: every self-adjoint
   operator in the range of a local representation is a local observable. This is a true and
   occasionally useful fact, but not the axiom.
3. **Add a curved observable correspondence,** parallel to the Minkowski structure:

   ```lean
   /-- Axiom 4 in curved spacetime: every physical observable is a local observable. -/
   structure ObservableCorrespondence (U : LocalNet.{u, v} M) where
     /-- The physical observables, an uninterpreted type. -/
     Observable : Type w
     /-- The region in which each observable is measured. -/
     region : Observable → Set M.Carrier
     isBasisSet_region : ∀ o, M.IsBasisSet (region o)
     /-- The element of the local algebra of its region that answers each observable. -/
     measure : ∀ o, U.algebra (region o)
     /-- The axiom: each answer is self-adjoint. -/
     isSelfAdjoint_measure : ∀ o, IsSelfAdjoint (measure o)
   ```

   It comes with two companions, as in Minkowski:
   - `isLocalObservable_measure`: in every representation `π` of `𝔘(region o)`, `π (measure o)` is
     a local observable;
   - `ObservableCorrespondence.maximal`: `Observable` is the type of pairs of a basis set `B` and a
     self-adjoint element of `𝔘(B)`.

   No theorem about nets uses the structure, and `HaagKastlerNet` does not contain it.

The "experimentally indistinguishable" remark of `sec9/axiom-4-local-algebra.tex` has the same
status as in Minkowski. The axiom says nothing measurable lies outside the local algebras, not that
every self-adjoint local element is measured.

## 3. What changes

- **`HaagKastlerCurved/Net.lean`:**
  - drop the field and the Axiom 4 sentence of the structure docstring;
  - `isLocalObservable_of_isSelfAdjoint` uses `localAlgebra_of`, with an unchanged statement;
  - drop `localAlgebra := …` from `trivialHaagKastlerNet`, and drop the helper
    `trivialLocalNet_localAlgebra` or keep it as a theorem.

  No other file constructs a curved `HaagKastlerNet` or reads the field (checked by grep), so the
  curved Bisognano–Wichmann files are unaffected.
- **`HaagKastlerCurved/LocalAlgebra.lean`** (or a new `HaagKastlerCurved/ObservableBridge.lean`,
  mirroring Minkowski):
  - the new structure and its two companions;
  - `LocalAlgebra`'s docstring stops calling itself the axiom.
- **Blueprint, `sec10/haag-kastler-axioms-in-curved-spacetime.tex`:**
  - `def:haag-kastler-net-in-curved-spacetime` lists Axioms 1, 2, 3 and 5 and drops
    `def:local-completeness-in-curved-spacetime` from its `\uses`;
  - Axiom 4 is retargeted as in §4, decision 2.
  - Chapter 9 is context and does not change.
- **Manual, `web/Manual/Curved.lean`:**
  - line 66 (the overview bullet), lines 194–198 ("It is a field of `HaagKastlerNet`, unlike the
    Minkowski Axiom 4"), line 316 (the `LocalAlgebra` docstring) and lines 614–615 ("Where to
    look");
  - plus a docstring of the new structure.
- **CHANGELOG.**

Size: about 5–8 declarations added or changed, all short.

**Guard:** the structure change in `Net.lean` and the new structure each need approval for their
file.

## 4. Decisions

1. **Decided: remove the field `localAlgebra`** from the curved `HaagKastlerNet`, which then bundles
   Axioms 1, 2, 3 and 5, as the Minkowski structure does. Its docstring says why Axiom 4 is not a
   field. `LocalAlgebra` and `localAlgebra_of` stay, as a definition and a theorem.
2. **Decided: the blueprint's Axiom 4 label points to the new structure.**
   `def:local-completeness-in-curved-spacetime` is retargeted to `ObservableCorrespondence`, and
   `localAlgebra_of` gets a new lemma label ("the local reading holds for every net"). This mirrors
   Minkowski, where `def:quasilocal-completeness` points to `ObservableCorrespondence`.
3. **Decided: one region per observable (S1).** The structure has `Observable`, `region`,
   `isBasisSet_region`, `measure : ∀ o, U.algebra (region o)` and `isSelfAdjoint_measure`, with the
   companions `isLocalObservable_measure` and `ObservableCorrespondence.maximal`. An observable
   measurable in `B` is measurable in every larger basis set through isotony, so one region
   suffices.
4. **Decided: name and file.** The name is `Hilbert6.AQFT.HaagKastlerCurved.ObservableCorrespondence`,
   in a new file `Hilbert6/AQFT/HaagKastlerCurved/ObservableBridge.lean`, mirroring Minkowski.
   `LocalAlgebra.lean` stays about local observables.
5. **Decided: `Observable` lives in a free universe `w`,** independent of the net's universes, as in
   Minkowski.

Guard approval is needed for `HaagKastlerCurved/Net.lean` (the structure change) and for the new
`HaagKastlerCurved/ObservableBridge.lean`.
