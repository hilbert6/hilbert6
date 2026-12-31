# Scout memo: composition laws for general covariance

Status: findings; all eight design decisions (§5) are decided: the recommendations for decisions
1–6 and 8 are accepted, and decision 7 is O1. `NetTheory`, `NetEquivalence` and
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

1. **Coherence.** Diffeomorphism invariance becomes a coherent action on the theory, not a list of
   unrelated isomorphisms. Leibniz equivalence is a gauge redundancy, and relabelling by `ψ₂` and
   then by `ψ₁` must identify observables exactly as relabelling by `ψ₁ ∘ ψ₂` does; otherwise the
   identification of observables between backgrounds depends on the route taken. Dimock and
   Brunetti–Fredenhagen–Verch impose the same law, but the reason for adopting it is this one, not
   agreement with them.
2. **Axiom 5 as a consequence.** Restricted to the isometries of `L` that are connected to the
   identity (through diffeomorphisms, decision 7), the theory's equivalences form an action on `𝔘 L`
   by net automorphisms, with the identity and composition laws of `IsometricCovariance`.
   - This gives the consistency theorem of decision 4(a): `Θ` is a witness of Axiom 5 for `𝔘 L`.
     With decision 8(i) the group includes Axiom 5's oriented identity component, and possibly
     further isometries that are connected to the identity only through non-isometric
     diffeomorphisms.
   - It does not include spatial reflections. An earlier draft said "every
     time-orientation-preserving isometry", which would include them and so demand parity
     invariance (§1).
   - A law that `Θ` agrees with the net's own Axiom 5 action is not statable as things are, since
     `IsometricCovariance` is an existence statement (decision 4(b)).

   None of this can be stated now. `IsGenerallyCovariant` gives no equivalence for `ψ` with
   `ψ*L = L` beyond bare existence, and no group law.
3. **A consistency witness.** The trivial theory `L ↦ trivialHaagKastlerNet` with `Θ = id`
   satisfies the laws. No theory is currently shown to satisfy even the existing
   `IsGenerallyCovariant`.
4. **A step towards locally covariant QFT, but only a step.** Brunetti–Fredenhagen–Verch's framework
   (isometric embeddings with causally convex images, a functor to C\*-algebras) needs morphisms
   between different spacetimes, so it needs orientation as data (O2) in place of O1, together with
   global hyperbolicity, causal convexity and the category of spacetimes. The coherence laws and
   the net-equivalence compositions built here carry over.

Nothing in the library proves a result that depends on the new laws, so the gain is in what can
be stated and derived next (point 2), not in existing theorems.

## 5. Decisions

The criterion is the right formulation on the merits, not agreement with Dimock or
Brunetti–Fredenhagen–Verch, who are cited as related work. Decision 7 (O1, diffeomorphisms
connected to the identity) is decided and constrains the others.

1. **Formulation.**
   - (G1) Pullbacks: `Θ_{L,ψ} : 𝔘(ψ*L) → 𝔘(L)` for `ψ` connected to the identity. The laws are
     transported along `id*L = L` and `(ψ₁ ∘ ψ₂)*L = ψ₂*(ψ₁*L)`.
   - (G2) Isometries `Ψ : L₁ → L₂` between arbitrary spacetimes.

   *Decided: G1.*
   - Under O1 the symmetries are self-diffeomorphisms of one manifold in the identity component.
     "Connected to the identity" has no meaning for a map between two different manifolds, so G2's
     cross-manifold morphisms are not available without giving up O1. G1 is the faithful
     expression of O1: a background relabelled by a small diffeomorphism.
   - The cost is G1's transports. A way to keep the casts out of the statements is to index the
     equivalences by an equality proof, for example `Θ (h : ψ*L₂ = L₁)`. The composite then needs
     `(ψ₁∘ψ₂)*L₃ = L₁`, which is a proof built from `pullback_trans`, not a cast in the statement.
     The formalizer should try this first.
   - **Limitation inherited from O1, recorded rather than fixed.** Isometric spacetimes on
     different manifolds, or related by a large diffeomorphism, are not required to have equivalent
     nets. Doing so without forcing parity needs orientation as data (O2); if that is ever wanted,
     decision 7 is the one to revisit.
2. **One notion or two.** The laws relate chosen maps, so the covariance must be data: a structure
   carrying `Θ` and the laws.
   - (a) Add the structure and keep the present `IsGenerallyCovariant` beside it, as a weak form.
   - (b) Redefine `IsGenerallyCovariant 𝔘` as `Nonempty` of the structure, so the library has one
     notion of general covariance.

   *Decided: (b).* The present predicate is incoherent (no laws) and must change under O1
   anyway. Keeping it alongside would leave a weaker notion that no result needs. This is a
   definition change, so it is the user's decision.
3. **Diffeomorphisms or embeddings.** Isometric embeddings onto causally convex regions (local
   covariance) are physically the stronger notion: the observables of a region would then depend
   only on that region's geometry. But embeddings run between different spacetimes, which O1 does
   not allow, and they need global hyperbolicity, causal convexity and nets on open subsets, none
   of which the library has.

   *Decided: diffeomorphisms of one manifold now.* Local covariance is a separate, larger
   project, and would come with O2.
4. **Relation to Axiom 5.**
   - (a) Prove that the theory's `Θ`, restricted to isometries of `L` in the identity component,
     is a witness of `IsometricCovariance` for `𝔘 L`. This is a consistency theorem.
   - (b) A compatibility law ("`Θ` agrees with the net's own Axiom 5 action") cannot be stated as
     things are. `IsometricCovariance` is `∃ α, …`, so the net has no chosen action to compare
     with. Stating it would need Axiom 5 to carry `α` as data, a definition change.
   - (c) Remove `isometricCovariance` from nets and derive it from the theory. A single net on a
     single background must still satisfy Axiom 5 independently of any theory, so this would lose
     content.

   *Decided: (a).* (b) and (c) are not taken; (b) would need Axiom 5's action to be data.
5. **Time orientation.** Under G1 this needs no decision. `ψ*L` carries the pulled-back time
   orientation, so `ψ : ψ*L → L` preserves time orientations by construction, whatever `ψ` is.
   *Decided: resolved by decision 1,* with no extra hypothesis.
6. **The Dimock check.** This is not a gate any more, since agreement with Dimock is not a goal.
   *Decided:* cite Dimock (1980) and Brunetti–Fredenhagen–Verch (2003) in a blueprint remark as
   related work, noting where the formulation differs: one manifold, small diffeomorphisms, no
   embeddings. Check the paper only for that remark.
7. **Decided: O1, diffeomorphisms connected to the identity,** because it mirrors Axiom 5, which is
   stated for the identity component of the isometries. The options considered follow.

   **Parity: which diffeomorphisms general covariance ranges over.** The present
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

   *Decided: O1.* It mirrors Axiom 5 and is the minimal parity-safe fix.
   - O2 and O3 are not taken. Their orientation geometry is not formalised.
   - Consequences:
     - `IsGenerallyCovariant` (and the G2 morphisms, if G2 is adopted) range over
       identity-component diffeomorphisms (respectively isometries), defined through a smooth
       isotopy;
     - large orientation-preserving diffeomorphisms are not covered, and the docstring and
       blueprint should say so;
     - the derived symmetries of one spacetime under G2 are the isometries connected to the
       identity through diffeomorphisms.
   - Until the change is made, blueprint §10.8 and the manual's curved chapter should record that
     the present formulation forces parity invariance.

8. **How "connected to the identity" is defined (implementing decision 7).**
   - (i) The connected component of the identity in the diffeomorphism group, with the topology
     induced by `g ↦ (g, g⁻¹) ∈ C(M, M) × C(M, M)`. This is exactly the topology
     `IsometryTopology.lean` puts on the isometry group to define Axiom 5's `identityComponent`.
   - (ii) Smooth isotopy: `H : ℝ × M → M` smooth, `H(0,·) = id`, `H(1,·) = ψ`, every `H(t,·)` a
     diffeomorphism.

   *Decided: (i).* It makes "mirrors Axiom 5" literal. The inclusion of the isometry group into
   the diffeomorphism group is continuous for these topologies, so Axiom 5's group lies in the new
   identity component at once, which theorem 4(a) needs. Under (ii) the same inclusion would need
   an isometry in the topological identity component to be smoothly isotopic to the identity
   (Myers–Steenrod: the isometry group is a Lie group), which the library does not have. Spatial
   reflections lie outside either component, since the local orientation is locally constant
   along a continuous family of diffeomorphisms.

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

- G1 with the decisions as recommended: about 25–40 declarations, 700–1200 lines, in one new file
  next to `GeneralCovariance.lean`:
  - the identity component of the diffeomorphism group (decision 8(i));
  - pullback functoriality (`id*L = L`, `(ψ₁ ∘ ψ₂)*L = ψ₂*(ψ₁*L)`);
  - `NetEquivalence.refl` and `trans`;
  - the structure, and the redefined `IsGenerallyCovariant`;
  - the trivial theory as a witness.
- The consistency theorem 4(a): a further 10–15 declarations.
- The risk is mostly the transports along pullback equalities; the equality-indexed form of
  decision 1 is meant to contain it.
- G2 would have been about 20–35 declarations, but it is not available under O1.
