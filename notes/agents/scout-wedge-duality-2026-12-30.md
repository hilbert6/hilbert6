# Scout memo: wedge duality from Bisognano–Wichmann

Status: findings; the eight design decisions are recorded in §5. Target: wedge duality
`R(W_R)′ = R(W_L)` for a Minkowski covariant vacuum representation, with Takesaki's
invariant-subalgebra theorem as the new ingredient.

The blueprint already asserts the result in prose: the Yngvason remark in
`sec10/borchers-wedges.tex` (after BW-a) says some of his nets "violate essential duality and hence
wedge duality, which holds whenever Bisognano–Wichmann does". Nothing formal backs this yet.

## 1. The argument

Write `M = R(W_R)′`, `N = R(W_L)`, and `Δ^{it}` for the modular group of `(R(W_R), Ω)`.

1. **Locality:** `N ⊆ M`. This is `regionVonNeumann_oppositeWedge_subset_centralizer`.
2. **Ω is cyclic for `N`.** The rotation `R_π` by `π` in the `(x¹, x²)`-plane maps `W_R` onto
   `W_L`. With `U(R_π)Ω = Ω` and `U(R_π) R(W_R) U(R_π)⁻¹ = R(W_L)`, cyclicity for `R(W_R)`
   transfers to `R(W_L)`.
3. **`N` is invariant under the modular group of `M`.** Here
   `Δ_M^{it} = Δ_{R(W_R)}^{-it}` (commutant). Under modular covariance (MC) for the right wedge,
   `Δ^{it} R(B) Δ^{-it} = R(b(−2πt)B)` for every diamond `B`. The boosts preserve `W_L`, so
   `Δ^{it} R(W_L) Δ^{-it} = R(W_L)`.
   - Exact Bisognano–Wichmann gives `Δ^{it} = U(b(−2πt))`, which implies (MC) by covariance.
   - BW-a (up to an internal symmetry `Z`) also gives (MC), and its theorem assumes (MC).
4. **Takesaki's theorem, cyclic case.** Let `M` be a von Neumann algebra with `Ω` cyclic and
   separating, and `N ⊆ M` a von Neumann subalgebra with `Ω` cyclic for `N` and
   `Δ_M^{it} N Δ_M^{-it} = N`. Then `N = M`. Hence `R(W_L) = R(W_R)′`.

### A proof of step 4 that fits the library
- **`S_N ⊆ S_M`.** `NΩ ⊆ MΩ` and both send `xΩ ↦ x*Ω`.
- **`NΩ` is a core.** `NΩ` is dense (Ω is cyclic for `N`), lies in `dom Δ_M^{1/2}`, and is
  invariant under `Δ_M^{it}`, since `Δ_M^{it} x Ω = (Δ_M^{it} x Δ_M^{-it})Ω`. The repository's
  `hasCore_expHalf_of_invariant` (`Operators/Modular/TakesakiUniqueness.lean`, built for
  Takesaki uniqueness) says such a subspace is a core for `Δ_M^{1/2}`. Since `J_M` is isometric,
  it is also a core for `S̄_M = J_M Δ_M^{1/2}`.
- **Equal closures.** So `S̄_N = closure(S_M|_{NΩ}) = S̄_M`. Hence `Δ_N = Δ_M` and `J_N = J_M`:
  the modular objects are functions of the closure.
- **Tomita.** `tomita_theorem` gives `J N J = N′` and `J M J = M′`. From `N ⊆ M` this gives
  `N′ ⊆ M′`, and with `M′ ⊆ N′` we get `N′ = M′`. Bicommutants give `N = M`.

This route needs no KMS restriction and no conditional expectation.

## 2. What exists

- **Modular theory** (`Hilbert6/Operators/Modular/`):
  - `tomita_theorem` (VanDaele.lean): `J M J = M′`, `Δ^{it}MΔ^{-it} = M`;
  - `commutant_modular_objects` and `modularOperatorSqrt_modularConjugation_centralizer`
    (TomitaAdjoint.lean): `Δ_{M′}^{1/2} = Δ^{−1/2}`, `J_{M′} = J`;
  - `linearizedTomitaPre`, `tomitaOperator`, `modularOperatorSqrt`, `modularConjugation`
    (Modular.lean), all defined from the closure `(linearizedTomitaPre M Ω C).closure`;
  - `hasCore_expHalf_of_invariant`, `functionalCalculus_modularOperatorSqrt_eq_modularUnitaryGroup`,
    `eq_of_hasCore_norm_eq` (TakesakiUniqueness.lean);
  - Takesaki uniqueness `eq_modularAutomorphism_of_isKMSState`, for route T1 below.
- **Minkowski wedges** (`Hilbert6/AQFT/HaagKastler/`):
  - `rightWedge`, `leftWedge`, `wedgeBoost_smul_wedge` (boosts preserve both wedges);
  - `exists_rotationPi_lorentz`, and the lemma that `W_L` is the rotated `W_R` (Wedges.lean ~188);
  - `regionVonNeumann_oppositeWedge_subset_centralizer`, including the `g •` versions for every
    wedge pair;
  - `IsCovariantVacuumRep.conj_image_regionVonNeumann` (covariance of region algebras);
  - `wedge_isCyclicSeparatingVector`, which assumes weak additivity.
- **Hypotheses available:**
  - `IsWedgeModularCovariant` (MC), and `bisognanoWichmann_internal` (BW-a);
  - `IsCovariantVacuumRep.exactBisognanoWichmann` (passivity and a unique vacuum).
- **Missing:**
  - Takesaki's theorem, in any form;
  - wedge or Haag duality;
  - a lemma that the modular objects of nested algebras coincide when their closures do.

## 3. Out of scope

- **Haag duality for diamonds** `R(B)′ = R(B′)`. It does not follow from wedge duality without
  further hypotheses (essential duality gives the dual net, which may differ from the net).
- **Takesaki's general theorem**: existence of a normal conditional expectation `E : M → N` with
  `ω ∘ E = ω` iff `N` is invariant, without cyclicity of `Ω` for `N`.

## 4. Proposed decomposition

### Takesaki, cyclic case (new `Operators/Modular/InvariantSubalgebra.lean`)
1. `S_N ≤ S_M`, as an inclusion of graphs of `linearizedTomitaPre`.
2. `NΩ` is a core for `Δ_M^{1/2}`, via `hasCore_expHalf_of_invariant`.
3. Hence `NΩ` is a core for `S̄_M`, and `S̄_N = S̄_M`.
4. Equal closures give equal `modularOperatorSqrt` and `modularConjugation`.
5. `N′ = M′`, by Tomita.
6. **Theorem:** `N = M`.

### Wedge duality (new `AQFT/HaagKastler/WedgeDuality.lean`)
7. Ω is cyclic for `R(W_L)`, by rotation covariance.
8. Under (MC), `Δ^{it}R(W_L)Δ^{-it} = R(W_L)`.
9. **Theorem:** under (MC), `R(W_R)′ = R(W_L)`, and symmetrically `R(W_L)′ = R(W_R)`.
10. Exact BW gives (MC).
11. **Corollary:** under passivity and a unique vacuum, wedge duality holds.
12. **Corollary:** `R(gW_R)′ = R(gW_L)` for every `g`, by covariance.

## 5. Decisions

1. **Decided: modular covariance (MC) as the headline hypothesis,** the hypothesis of BW-a and the
   weakest physical one, so the theorem also covers the BW-a setting, where the modular group is
   geometric only up to `Z`. Wedge duality under passivity with a unique vacuum, via exact BW, is a
   corollary. The abstract invariance `Δ^{it}R(W_L)Δ^{-it} = R(W_L)` is the intermediate lemma.
2. **Decided: Takesaki's theorem in the cyclic case,** `N = M`, stated abstractly for von Neumann
   sets. The general theorem with a normal conditional expectation is not a target. Neither is a
   direct comparison of the two wedges' modular groups, which is less reusable and needs exact BW.
3. **Decided: proof T2,** the core argument of §1: `NΩ` is a core for `Δ_M^{1/2}` by
   `hasCore_expHalf_of_invariant`, so `S̄_N = S̄_M`, `J_N = J_M`, and Tomita gives `N = M`. The
   KMS route T1 (restriction to `N` and Takesaki uniqueness) is not used.
4. **Decided: Ω is cyclic for `R(W_L)` by rotation covariance** from `R(W_R)`, with no new
   hypothesis, so the headline has exactly the hypotheses of BW-a. Weak additivity is not
   assumed.
5. **Decided: both scopes:** the standard pair `W_R`, `W_L`, and the corollary for every `gW_R` and
   its opposite wedge `gW_L`, via `conj_image_regionVonNeumann`.
6. **Decided: both statements:**
   `Set.centralizer (N.regionVonNeumann π rightWedge) = N.regionVonNeumann π leftWedge`, and the
   symmetric `R(W_L)′ = R(W_R)` as a one-line corollary from bicommutants.
7. **Decided: files.**
   - Lean: new `Hilbert6/Operators/Modular/InvariantSubalgebra.lean` and
     `Hilbert6/AQFT/HaagKastler/WedgeDuality.lean`. There are no new definitions, so the guard needs
     no approval.
   - Blueprint: a new `sec10/wedge-duality.tex` after `exact-bisognano-wichmann.tex`.
   - The Yngvason remark in `borchers-wedges.tex` cites the theorem, a one-line edit.
8. **Decided: docs after the proofs:** a manual section in the Haag–Kastler chapter, a
   Minkowski-tab card ("Wedge duality"), and the CHANGELOG.

## 6. Risks

- **Dependent types.** `modularConjugation hM hΩ C hC` takes proofs for its own algebra. Comparing
  the objects of `N` and `M` means rewriting along an equality of closures that live in different
  `linearizedTomitaPre` instances. A lemma "the modular objects depend only on the closure" should
  absorb this.
- **The core lemma's exact form.** `hasCore_expHalf_of_invariant` is stated for `exp(K/2)` with `K`
  a generator. Linking it to `modularOperatorSqrt` goes through
  `functionalCalculus_modularOperatorSqrt_eq_modularUnitaryGroup`; to check before formalizing.
- **The cores of `S̄_M` and `Δ_M^{1/2}`:** the closure of `J Δ^{1/2}` restricted to a core of `Δ^{1/2}`
  is `J Δ^{1/2}`. The repository has the polar decomposition of `S̄`
  (`linearizedTomita_closure_polar_hyps`), but this exact lemma may be missing.
- **Rotation covariance of `R(W_L)`:** needs `U(R_π)Ω = Ω`, from the vacuum invariance in
  `IsCovariantVacuumRep`, and the set equation `(R_π, 0) • W_R = W_L`, which Wedges.lean appears to
  have.

## 7. Size

About 25–45 declarations:
- the Takesaki cyclic case: 15–25, in modular theory, reusable;
- wedge duality and its corollaries: 10–20.

The new mathematics is the core argument of §1. Everything else is assembly of existing results.
