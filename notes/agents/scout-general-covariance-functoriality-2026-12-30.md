# Scout memo: composition laws for general covariance

Status: findings; the design decisions in §5 are open. `NetTheory`, `NetEquivalence` and
`IsGenerallyCovariant` are user design decisions, so this memo only proposes.

## 1. What the repository states

`Hilbert6/AQFT/HaagKastlerCurved/GeneralCovariance.lean` (blueprint §10.8,
`sec10/general-covariance-in-curved-spacetime.tex`) has three definitions.

- **`NetEquivalence e he N₁ N₂`**: chosen unital \*-isomorphisms `Θ_B : 𝔘₁(B) ≃ 𝔘₂(e(B))`,
  natural for isotony, along a bijection `e` that carries basis sets to basis sets.
- **`NetTheory`**: a function `L ↦ 𝔘_L` from geometric Lorentzian spacetimes to nets over
  `toAbstractIdentityComponent L`.
- **`IsGenerallyCovariant 𝔘`**: for every `L` and every self-diffeomorphism `ψ` of its manifold,
  `Nonempty (NetEquivalence ψ … (𝔘 (ψ*L)) (𝔘 L))`.

The equivalence for each `ψ` is only asserted to exist. Two consequences follow.

- **Nothing relates the equivalences.** The equivalences for `ψ₁`, `ψ₂` and `ψ₁ ∘ ψ₂` are chosen
  independently, so "act by `ψ₂`, then by `ψ₁`" need not agree with "act by `ψ₁ ∘ ψ₂`". Nor need the
  equivalence for `id` be the identity.
- **The definition has no consumers.** Apart from documentation (`web/Manual/Curved.lean`,
  `Conventions.lean`) and the blueprint, nothing uses `IsGenerallyCovariant`, `NetEquivalence` or
  `NetTheory`. No theorem has it as a hypothesis, and no theory is shown to satisfy it.
- **It forces parity invariance.** `LorentzianSpacetime` carries a time orientation but no spatial
  orientation. "Oriented" in `Isometry.orientedIdentityComponent` means time-oriented.
  - `IsGenerallyCovariant` ranges over every diffeomorphism `ψ`, and `ψ*L` pulls back only the
    metric and the time orientation.
  - For Minkowski spacetime and the spatial reflection `ψ = P`, both the metric and `∂_t` are
    `P`-invariant, so `P*L = L`. The definition then gives a net equivalence of `𝔘 L` with itself
    along `P`: an automorphism with `α(𝔘(B)) = 𝔘(PB)`, a parity symmetry. Composing it with an
    internal symmetry such as charge conjugation does not help; the result still covers `P`.
  - Parity and CP are violated in nature (Wu et al. 1957; Christenson, Cronin, Fitch and Turlay
    1964). So a Standard-Model-like theory cannot be generally covariant in the repository's sense.
  - Time reversal is handled correctly. The time orientation is pulled back, so `T*L` carries the
    reversed time orientation and is a different background, and no `T`-automorphism follows.

  This is independent of the composition laws, and decision 7 (§5) addresses it.

## 2. What Dimock does

J. Dimock, "Algebras of local observables on a manifold", *Commun. Math. Phys.* 77 (1980)
219–228, doi:10.1007/BF01269921. His covariance axiom is roughly as follows.
- For an isometry `κ` from one spacetime `(M, g)` to another `(M′, g′)`, there is an isomorphism
  `α_κ : 𝔄(M, g) → 𝔄(M′, g′)` with `α_κ(𝔄(O)) = 𝔄(κO)`.
- `α_id = id`, and `α_{κ₁ ∘ κ₂} = α_{κ₁} ∘ α_{κ₂}`.

This is one axiom that covers both isometries of a single spacetime (the repository's Axiom 5) and
isometries between different spacetimes (general covariance), with the group law built in. The
OCR'd text available online is garbled at the composition formula, so its exact form (the order of
composition, and whether it is stated for embeddings) should be checked against the published PDF.

The same structure, functoriality, is the starting point of Brunetti–Fredenhagen–Verch's locally
covariant QFT. There `𝔄` is a functor from spacetimes with isometric embeddings to C\*-algebras.

## 3. Two ways to add the laws

### G1: keep pullbacks, choose the equivalences, add the laws

Replace `Nonempty` by chosen data `Θ_{L,ψ} : NetEquivalence ψ (𝔘 (ψ*L)) (𝔘 L)`, with:
- **Identity:** `Θ_{L,id} = id`, transported along `id*L = L`.
- **Composition:** `Θ_{L,ψ₁∘ψ₂} = Θ_{L,ψ₁} ∘ Θ_{ψ₁*L,ψ₂}`, transported along `(ψ₁∘ψ₂)*L = ψ₂*(ψ₁*L)`.

What it needs:
- **Pullback functoriality, as equalities of `LorentzianSpacetime`.** `id*L = L` and
  `(ψ₁ ∘ ψ₂)*L = ψ₂*(ψ₁*L)`:
  - the metric needs the chain rule for `mfderiv`;
  - the time orientation needs composition of `VectorField.mpullback`;
  - the remaining fields are unchanged.

  Neither equality exists in the repository.
- **Transport of nets and algebras along those equalities.** `𝔘 (ψ₁∘ψ₂)*L` and `𝔘 ψ₂*(ψ₁*L)` are
  nets over propositionally, not definitionally, equal spacetimes. Their algebras live in different
  types, so the law needs `cast` or `Eq.rec` across `𝔘`. This is the dependent-type pattern the
  repository avoids elsewhere (`pullback_Carrier` is deliberately not `@[simp]` for this reason).
- **Transport of regions** along `ψ₁ '' (ψ₂ '' B) = (ψ₁ ∘ ψ₂) '' B` (`Set.image_comp`).
  `IsometricCovariance` already handles this with `(congrArg U.algebra …).mp`, and
  `HaagKastlerNet.cast_commIsotony` is a precedent.

Estimate: 25–40 declarations. The risk is mostly the transports across `𝔘`.

### G2: index the equivalences by isometries between spacetimes (Dimock's form)

For every pair of geometric spacetimes `L₁`, `L₂` and every cross-metric isometry `Ψ : L₁ → L₂`
that preserves the time orientations, choose `Θ_Ψ : NetEquivalence Ψ (𝔘 L₁) (𝔘 L₂)`, with:
- **Identity:** `Θ_{id_L} = id`.
- **Composition:** `Θ_{Ψ₁ ∘ Ψ₂} = Θ_{Ψ₁} ∘ Θ_{Ψ₂}` for `Ψ₂ : L₁ → L₂` and `Ψ₁ : L₂ → L₃`.

Both sides of each law are maps between the same nets `𝔘 L₁` and `𝔘 L₃`. So no equality of
spacetimes is needed, and only the region transport along `Set.image_comp` remains. The pullback
form is the special case `Ψ = ψ : ψ*L → L` (`pullbackCrossIsometry`).

What exists:
- `Spacetime.CrossIsometry M N` (`Hilbert6/Spacetime/CrossMetricIsometry.lean`), with
  `CrossIsometry.symm` and `pullbackCrossIsometry`;
- `CrossIsometry.alexandrovBasis_image`: a cross isometry with
  `PreservesFutureOrientationTwoSided` maps diamonds onto diamonds, which is exactly the `he`
  hypothesis of `NetEquivalence`;
- `Isometry.toCrossIsometry`.

What is missing:
- `CrossIsometry.refl` and `CrossIsometry.trans`. These need the chain rule; `Isometry.lean` has
  the same argument as the private `mfderiv_trans_apply`.
- Composition and identity of `PreservesFutureOrientationTwoSided`.
- `NetEquivalence.refl` and `NetEquivalence.trans`, with naturality preserved. The composite's
  algebra index is `Ψ₁ '' (Ψ₂ '' B)`, so a region cast is needed.
- The structure carrying `Θ` and the two laws.

Estimate: 20–35 declarations, of which 4–6 are definitions.

## 4. What is gained

1. **Fidelity to Dimock and to the standard formulation.** Diffeomorphism invariance becomes an
   action of the isometry groupoid of spacetimes on the theory, not a list of unrelated
   isomorphisms. Leibniz equivalence is a gauge redundancy, and a gauge redundancy acts coherently.
2. **Axiom 5 as a consequence.** Restricted to the isometries `L → L`, G2's data is an action of the
   isometry group on `𝔘 L` by net automorphisms, with the identity and composition laws of
   `IsometricCovariance`. Two theorems become available:
   - **(a)** a functorially covariant theory gives each net `𝔘 L` an isometric covariance in the
     sense of Axiom 5. It covers the oriented identity component and the further isometries the
     morphisms allow, which Axiom 5 does not cover. Which further isometries those are depends on
     decision 7: under option O2 or O3 they are the proper orthochronous isometries (preserving
     both orientations), and under O1 the isometries connected to the identity through
     diffeomorphisms. An earlier draft said "every time-orientation-preserving isometry". That
     would include spatial reflections, and so would demand parity invariance (§1);
   - **(b)** optionally, a compatibility law that this action is the net's own Axiom 5 action, which
     would make that field redundant for nets coming from a covariant theory.

   Neither can be stated now. `IsGenerallyCovariant` gives no equivalence for `ψ` with `ψ*L = L`
   beyond bare existence, and no group law.
3. **A consistency witness.** The trivial theory `L ↦ trivialHaagKastlerNet` with `Θ = id`
   satisfies the laws. No theory is currently shown to satisfy even the existing
   `IsGenerallyCovariant`.
4. **A route towards locally covariant QFT.** Brunetti–Fredenhagen–Verch's framework (isometric
   embeddings with causally convex images, a functor to C\*-algebras) is G2 with embeddings instead
   of isometries. G2 is the natural first step. The full framework is much larger: it needs global
   hyperbolicity, causal convexity and the category of spacetimes.

Nothing in the library proves a result that depends on the new laws, so the gain is in what can
be stated and derived next (point 2), not in existing theorems.

## 5. Decisions

1. **Formulation.**
   - (G1) Pullbacks, with transports along equalities of pulled-back spacetimes.
   - (G2) Isometries between spacetimes, as in Dimock, with the pullback form as a corollary.

   *Recommended:* G2. It matches the source, avoids equalities of spacetimes and casts across `𝔘`,
   and reuses `CrossIsometry` and `alexandrovBasis_image`.
2. **Data or existence.** The laws relate chosen maps, so the equivalences must be data, as `Θ` is
   inside `NetEquivalence`.
   - (a) A structure `CovariantNetTheory` (or a structure on a `NetTheory`), with the predicate
     `∃ structure` for statements.
   - (b) Replace `IsGenerallyCovariant` by the stronger predicate.

   *Recommended:* (a). Keep `IsGenerallyCovariant` as the weak form, and add the theorem that a
   covariant structure implies it.
3. **Isometries or embeddings.** G2 with isometries (Dimock), or with isometric embeddings onto
   causally convex regions (Brunetti–Fredenhagen–Verch). *Recommended:* isometries now. Embeddings
   need causal convexity and nets on open subsets of a spacetime, which the library does not have.
4. **Relation to Axiom 5.**
   - (a) Prove theorem 2(a) only.
   - (b) Also add the compatibility law 2(b) as an optional predicate.
   - (c) Remove `isometricCovariance` from nets and derive it.

   *Recommended:* (a) first, with (b) as a follow-up. (c) would change the curved axioms, which are
   the blueprint's, and the user's to change.
5. **Time orientation.** Require the isometries to preserve the time orientation, which is needed
   for `alexandrovBasis_image`. Allowing time-reversing ones would need equivalences that reverse
   the causal order. *Recommended:* preserve it, as the pullback form does through
   `pullback_preservesFutureOrientationTwoSided`. Spatial orientation is decision 7.
6. **Composition order and the source check.** Verify Dimock's exact statement (order of
   composition, isometries or embeddings, and whether `α_κ` is also asked to respect the region
   inclusions) against the published paper before drafting the blueprint. Also check whether he
   requires spacetimes, and the isometries between them, to be oriented.
7. **Parity: which diffeomorphisms general covariance ranges over.** The present
   `IsGenerallyCovariant` forces parity invariance (§1). This affects both the existing definition
   and G1/G2. Three ways out:
   - **(O1) Diffeomorphisms connected to the identity.** Restrict `ψ` to the identity component of
     the diffeomorphism group, defined for example by a smooth isotopy: `H : ℝ × M → M` smooth,
     `H(0,·) = id`, `H(1,·) = ψ`, every `H(t,·)` a diffeomorphism.
     - *Parity:* solved. An identity-component diffeomorphism preserves every local orientation
       along the deformation, so `P` (a linear map with determinant −1) is excluded.
     - *Physics:* it removes too much. It also drops the "large" diffeomorphisms that preserve
       orientation and time orientation, for example elements of the mapping class group `SL(3, ℤ)`
       of the torus in `ℝ × T³` (Dehn twists, a 90° rotation of the torus). These are not parity
       transformations, and classically Leibniz equivalence applies to them. Whether they are gauge
       in quantum gravity (θ-sectors) is a real question, so leaving them out is defensible, but
       the parity problem does not require it. The derived symmetries of one spacetime are the
       isometries connected to the identity through diffeomorphisms, which lie between Axiom 5's
       group and the proper orthochronous isometries.
     - *Other:* works on non-orientable spacetimes, and mirrors Axiom 5's restriction to the
       identity component.
     - *Lean:* the cheapest option. One new predicate (Mathlib has neither isotopies nor a topology
       on the diffeomorphism group), added as a hypothesis on `ψ`. Pullbacks, `NetEquivalence` and
       the spacetime structures are unchanged. Under G2 the identity component is closed under
       composition and contains the identity, so the laws restrict cleanly.
   - **(O2) Orientation as data.** Add a spatial (equivalently space-time) orientation field to
     `LorentzianSpacetime`, pull it back with the metric and the time orientation, and let the
     morphisms of G2 preserve both orientations. This is the Brunetti–Fredenhagen–Verch choice.
     - *Parity:* solved. `P*L` carries the opposite orientation, so it is a different background. A
       chiral theory may assign it a net that is not equivalent to `𝔘 L` along the identity, and
       no parity automorphism of a single net follows.
     - *Physics:* excludes exactly the parity-like maps and nothing more. General covariance keeps
       its "relabel everything" reading, and large orientation-preserving diffeomorphisms stay
       covered. The derived symmetries of one spacetime are the proper orthochronous isometries.
       In Minkowski that group is connected and equals the identity component, so nothing beyond
       the present Axiom 5 follows there.
     - *Other:* matches the literature. Non-orientable spacetimes are excluded, which the
       literature accepts.
     - *Lean:* the largest change. It changes `LorentzianSpacetime`, a definition (the user's
       decision). Every constructed spacetime (Minkowski, the concrete spacetimes) needs an
       orientation, the pullback must carry it, and the identity component of the isometries must
       be shown to preserve it. Mathlib has orientations of modules (`Module.Oriented`,
       `Orientation`) but no orientable manifolds, so the orientation itself is new geometry: for
       example a locally constant choice of `Orientation ℝ (T_xM) (Fin 4)`, or one built from the
       frames of `LorentzianAt`.
   - **(O3) Orientation-preserving diffeomorphisms.** Keep `LorentzianSpacetime` as it is, add an
     orientability hypothesis, and restrict `ψ` (and the morphisms of G2) to diffeomorphisms that
     preserve orientation and time orientation.
     - *Parity:* solved, and it excludes the same maps as O2.
     - *Physics:* the same derived symmetries as O2. But orientation is a property of a
       diffeomorphism relative to a chosen orientation, not part of the background, so a theory
       cannot assign different nets to the two orientations of one manifold. Chirality enters
       through which maps are allowed, not through the background.
     - *Lean:* keeps the spacetime structures, but needs a notion of orientation-preserving
       diffeomorphism, which is as much new geometry as O2's orientation field.

   *Not yet recommended:* this is a modelling choice the user has to make.
   - O1 is the minimal parity-safe fix.
   - O2 is the faithful one, and the natural pairing with G2.
   - O3 is a middle ground without O2's structural change.

   Whichever is chosen, blueprint §10.8 and the manual's curved chapter should record that the
   present formulation forces parity invariance, until it is replaced.

## 6. Risks

- **Region casts.** Every composition law compares algebras of `Ψ₁ '' (Ψ₂ '' B)` and
  `(Ψ₁ ∘ Ψ₂) '' B`. The repository's pattern (`IsometricCovariance`, `cast_commIsotony`) works, but
  each proof has a cast.
- **Universes.** `NetTheory` quantifies over spacetimes with points in `Type`, and one universe for
  the algebras. Pairs of spacetimes in G2 stay in the same universes, so there is no new issue.
- **The chain rule for `CrossIsometry.trans`** at manifold level: `mfderiv_comp` with the
  base-point bookkeeping, as in the private `mfderiv_trans_apply` of `Isometry.lean`.
- **Docs.** The manual's curved chapter (lines 75–77, 241–245, 588–599, 657) and §10.8 of the
  blueprint describe general covariance as it is, and would gain a section.

## 7. Size

- G2 with decisions as recommended: about 20–35 declarations, 600–1000 lines, in one new file next
  to `GeneralCovariance.lean`.
- Theorem 2(a): a further 10–15 declarations.
- G1: about 25–40 declarations, with a higher risk from the transports.
