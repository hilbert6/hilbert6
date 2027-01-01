# Scout memo: no nontrivial gauge-invariant observables localised in a diamond

Status: findings; all eleven design decisions (§7) are decided.

Source: K. J. Davis, *Observables in gravity* (v4.4), §II.11 "There is no Haag–Kastler net of
spacetime regions in quantum gravity", Supplement S1 and Proposition S1 (pp. 67–69).

**Goal.** Prove, from the library's Haag–Kastler axioms in curved spacetime, that non-trivial
gauge-invariant observables cannot be associated with a diamond. The construction of the
diffeomorphism that moves the diamond is part of the proof, not a hypothesis.

## 1. What §II.11 proves

**Proposition S1 (p. 68).**
- *Setting:* a kinematical net on a Cauchy surface Σ (no metric), with compactly supported
  diffeomorphisms acting.
- *Hypotheses:*
  - (K1) disjoint regions commute;
  - (K2) trivial centres;
  - some φ ∈ Diff_c(Σ) moves O off itself. φ is a hypothesis of the proposition.
- *Claim:* the invariant elements of 𝔄(O) are scalars.

**First proof.** An invariant element lies in 𝔄(φ(O)), which commutes with 𝔄(O), so it is central,
hence scalar.

**The paper's remarks (p. 69).**
- If the closure of O lies in a chart domain U ≅ ℝ³, flowing O along a compactly supported vector
  field moves it off itself, "so the hypothesis holds for all sufficiently small regions". This is
  a sketch, not a proof.
- On spacetime, "disjoint" becomes "spacelike separated", which depends on the metric. This is why
  the paper's clean statement is on Σ.

## 2. Routes considered

- **(C) Proposition S1 on a Cauchy surface: not acceptable.** The library does not assume that a
  spacetime admits a Cauchy surface.
- **(B) Index the nets by general regions: not acceptable.** The library indexes by diamonds
  because they are the regions in which a measurement can be made.
- **Minkowski space only: not wanted.** The result is wanted for curved spacetime.
- **(A) Keep the original reading of localisation and construct ψ with ψ(O) *onto* a diamond of
  the same metric: deferred.** This needs an isotopy-extension argument for regions with corners
  and null boundaries, with real uncertainty that it is tractable.
- **(D) Localisation through containing diamonds: the chosen route.** §3 describes it.

## 3. Route D

**Localisation through containing diamonds.** In a background h, an observable is localised in a
set O when it can be measured in every h-diamond that contains O. Its representatives in the
algebras of those diamonds are tied together by the isotony maps. Diamonds remain the only
measurement regions. O is a diamond of the original background L, and in a relabelled background
it is only the set that a measurement diamond must contain.

**Gauge invariance.**
- Let Θ be a general covariance structure (`GeneralCovarianceStructure`) and ψ a relabelling
  ψ : ψ\*L → L, a diffeomorphism connected to the identity.
- The same observable, taken in ψ\*L and carried to L by Θ_ψ, coincides with its value in L
  inside a common algebra of L.

**Why ψ need only map O *into* a diamond.**
- Let D′ be a diamond of L, completely spacelike to O, and B a diamond of L containing O ∪ D′.
- If ψ(O) ⊆ D′, then E := ψ⁻¹(D′) is a diamond of ψ\*L (since ψ(E) = D′ is a diamond of L) and
  contains O.
- So the observable over ψ\*L can be taken in 𝔘_{ψ\*L}(E), and Θ_ψ carries it into 𝔘_L(D′).
- Gauge invariance then places a_L ∈ 𝔘_L(O) in the image of 𝔘_L(D′) inside 𝔘_L(B).
- By Axiom 3 (completely spacelike diamonds commute inside B) and Axiom 2 (isotony is
  injective), a_L is central in 𝔘_L(O). Under trivial centre it is a scalar.
- ψ(O) need not be a diamond.

**Constructing ψ.** It takes two steps, and D′ may lie anywhere in the spacetime.
1. **Homogeneity lemma.** On a connected manifold, any point can be carried to any other by a
   diffeomorphism connected to the identity. Proof:
   - call x ~ y if some diffeomorphism connected to the identity maps x to y;
   - this is an equivalence relation, because the identity component (`DiffeoGroup.identityComponent`)
     is a group;
   - its classes are open, since inside a chart a compactly supported shear moves a point anywhere
     in a small ball;
   - a connected space has only one open class. The library's spacetimes are connected by
     definition.

   Pick c ∈ O and y ∈ D′, and take χ connected to the identity with χ(c) = y. Then χ⁻¹(D′) is an
   open neighbourhood of c.
2. **Contraction.** If the closure of O is compact and lies in a coordinate ball of one chart, a
   compactly supported radial contraction in that chart, connected to the identity, shrinks O into
   a ball around c inside χ⁻¹(D′). Then ψ = χ ∘ (contraction) maps O into D′.

   The building blocks, all from Mathlib's bump functions:
   - a compactly supported radial contraction;
   - a compactly supported shear x ↦ x + f(x)v, a diffeomorphism when ‖df‖·‖v‖ < 1. It is
     injective because x − y would be parallel to v with ‖x − y‖ < ‖x − y‖; it is surjective by
     monotonicity along lines parallel to v; its smooth inverse comes from the inverse function
     theorem;
   - an isotopy t ↦ ψ_t through diffeomorphisms for each, continuous in the library's topology on
     diffeomorphisms;
   - extension of a chart diffeomorphism that is the identity outside a compact set to all of M.

**The hypotheses of the headline.**
- **The spacelike partner:** a diamond D′ completely spacelike to O, and a diamond B containing
  O ∪ D′. There is no chart condition on D′.
- **Smallness of O:** the closure of O is compact and lies in a coordinate ball.
- **Factor:** in a representation, the local von Neumann algebra R(O) is a factor (`IsFactor`).

**Why these hypotheses are not the result in disguise.**
- The spacelike-partner hypothesis is a property of the background alone, about neither ψ nor
  observables. It is also exactly what gives Axiom 3 any content for O: without a completely
  spacelike partner, locality constrains nothing at O.
- The coordinate-ball condition is a smallness condition on O, satisfied by every sufficiently
  small diamond.

**The true constraint of the method, and why the coordinate-ball condition is only sufficient.**
- ψ is connected to the identity, hence homotopic to it, so a loop γ in O is carried to a loop in
  D′ freely homotopic to γ in the spacetime.
- So the method needs O̅ to be *isotopic into* a spacelike partner D′, which requires O's
  topology, as seen in the spacetime, to fit inside D′.
- D′ need not be contractible. For example, in ℝ × S¹ × ℝ² with a small S¹, two diamonds that both
  wrap the S¹ and lie far apart in the ℝ² directions can be completely spacelike, and a translation
  along ℝ² maps one onto the other.
- The coordinate-ball condition is sufficient, because a contracted O fits in any partner, but it
  is not necessary.
- Taking the true constraint itself as the hypothesis would assume the existence of ψ. Deriving it
  from homotopy-level conditions would need homotopy-to-isotopy results for regions with corners
  in dimension 4, which is harder than route (A). Neither is pursued. The true constraint is
  stated in prose only.

**Corollary for symmetric backgrounds (large diamonds).**
- If an isometry of L connected to the identity maps O into a spacelike partner D′, then ψ can be
  taken to be that isometry, with no smallness condition on O.
- This covers large, topologically non-trivial diamonds in spacetimes with suitable symmetries, as
  in the ℝ × S¹ × ℝ² example.
- The isometry is a relabelling of L to itself (`isRelabelling_of_mem_orientedIdentityComponent`,
  for the oriented identity component), so the corollary costs a few declarations.

**Further extension, deferred.** Sliding O along a product factor or a flow, which needs flows of
vector fields.

## 4. Comparison with Proposition S1

| | Proposition S1, with its remark | Route D |
|---|---|---|
| Where | Cauchy surface Σ, no metric | Curved spacetime diamonds, under the library's axioms; no Cauchy surface |
| The moving diffeomorphism | A hypothesis; construction sketched for regions small in a chart | Constructed and proved, for O small in a coordinate ball; an isometry in symmetric cases |
| Separation | Disjointness, automatic once φ moves O off itself | A spacelike partner diamond D′, a hypothesis on the background |
| Centres | (K2) assumed | Trivial centre of 𝔘_L(O) assumed |
| Observables | Invariant elements of 𝔄(O) | Gauge-invariant observables localised through containing diamonds |
| Gauge group | Compactly supported diffeomorphisms of Σ | Diffeomorphisms connected to the identity, acting between backgrounds through the covariance structure |

Route D is S1's content transplanted to spacetime diamonds, with the diffeomorphism actually
constructed, plus one extra hypothesis: the spacelike partner.

**Where it is weaker.**
- **Containing-diamond localisation** is a modelling choice, not the paper's notion. It is what
  makes the construction possible.
- **Large diamonds** are covered only in symmetric cases. S1's sketch is also only for small
  regions.
- **The setting is background-covariant.** The paper's caveat about superpositions of geometries
  concerns the full quantum-gravitational algebra, which no Haag–Kastler axiom system reaches.

## 5. Parity: the local-causal-structure foundation

**What it needs:**
- the exponential map and normal neighbourhoods;
- causally convex neighbourhoods, from strong causality (the library's `alexandrov_t2`, stated as
  equivalent to strong causality but not formalised);
- local control of the light cones.

**What it would prove:** every sufficiently small diamond near any point of any spacetime
- lies in a coordinate ball with compact closure, and
- has a completely spacelike partner diamond, with a common diamond.

**The result with the foundation:** in every curved spacetime, no sufficiently small diamond
carries a non-trivial gauge-invariant observable. This matches S1's "all sufficiently small
regions", now as a theorem about spacetime diamonds, with every geometric step proved, which S1
itself does not do. The foundation is a separate, reusable project, and route (A) would need it too.

## 6. What exists and what is missing

**Exists:**
- `HaagKastlerCurved.HaagKastlerNet`, with `commIsotony`, `commIsotony_injective`, and Axiom 3
  (`LocalCommutativity`, `commute_of_spacelike`);
- `GeneralCovarianceStructure`, `IsRelabelling`, `isRelabelling_pullback`,
  `isRelabelling_of_mem_orientedIdentityComponent`, the `NetEquivalence` components,
  `toAbstractIdentityComponent_pullback_isBasisSet`;
- `DiffeoGroup`, its topology and `DiffeoGroup.identityComponent`;
- `LorentzianSpacetime.IsBasisSet` and `IsCompletelySpacelike`; connectedness of spacetimes;
- in Mathlib: bump functions (`ContDiffBump`, `SmoothBumpFunction`), charts (`extChartAt`), the
  inverse function theorem, and connectedness arguments for open equivalence classes.

**Missing, to be built:**
1. **Containing-diamond localisation and gauge invariance,** with isotony compatibility of the
   representatives.
2. **The homogeneity lemma** (the connectedness argument with the local shear).
3. **The contraction and the shear,** their inverses and isotopies, and extension by the identity
   off a chart.
4. **The algebraic core:** an element of 𝔘(O) whose image in 𝔘(B) lies in the image of 𝔘(D′), for
   D′ completely spacelike to O inside B, is central; with trivial centre, it is a scalar.
5. **Bookkeeping:** E = ψ⁻¹(D′) is a diamond of ψ\*L containing O, and Θ_ψ's component at E.
6. **The headline and the isometry corollary.**

## 7. Decisions

1. **Decided: curved spacetime, route D.** Routes C and B are excluded and route A is deferred,
   for the reasons in §2.
2. **Decided: localisation through containing diamonds.**
3. **Decided: ψ is constructed in the proof,** by the homogeneity lemma and a radial contraction
   in a chart, connected to the identity through explicit isotopies.
4. **Decided: hypotheses.** The headline assumes:
   - a completely spacelike partner diamond D′, with nonempty interior in the manifold topology,
     and a common diamond (no chart condition on D′);
   - that O̅ is *isotopically small*: compact, and carried into a smooth coordinate cell by a
     diffeomorphism connected to the identity (decision 9);
   - that the local von Neumann algebra R(O) is a factor (decision 8).

   The isotopic-smallness condition is sufficient, not necessary in general. It is necessary for
   the method whenever O̅ is compact and the closure of the partner lies in a cell, the generic
   case, since small diamonds are cells. It is strictly stronger only when the partners carry
   topology that O̅ needs (the ℝ × S¹ × ℝ² example); there the isometry corollary applies in
   symmetric backgrounds.

   The general necessary condition, "O̅ is carried into some spacelike partner by a diffeomorphism
   connected to the identity", is neither assumed (that would assume ψ) nor derived (that needs
   isotopy theory in dimension 4). It appears in prose only.

   **Why some condition is necessary for the theorem itself, not only for the method.** Davis
   §II.11 (p. 69, "Relation to Torre's theorem") notes that invariant functionals spread over all
   of Σ, such as integrals of scalar densities, survive Proposition S1.
   - In a closed universe a large diamond can contain an entire compact spatial slice. If the
     theory contains a non-scalar gauge-invariant observable of that kind localised in such a
     diamond, the theorem must exclude it.
   - Isotopic smallness excludes it. In ℝ × Σ with Σ closed, a compact set containing a slice
     {t} × Σ is never isotopically small: a diffeomorphism connected to the identity is homotopic
     to the identity, a map into a cell is null-homotopic, and the slice inclusion is a homotopy
     equivalence while Σ is not contractible (H₃(Σ; ℤ/2) ≅ ℤ/2 for every closed connected
     3-manifold, orientable or not). This includes Σ = S³: S³ embeds in ℝ⁴, but not through a
     diffeomorphism connected to the identity.
   - In a general background, the exclusion applies whenever the slice inclusion is not
     null-homotopic.
5. **Decided: isometry corollary** for symmetric backgrounds, covering large diamonds when an
   isometry connected to the identity maps O into a spacelike partner.
6. **Decided: local causal structure is the later foundation** that brings the result to parity
   with S1 (§5).
7. **Decided: (a), localisation as a definition.** How localisation and invariance are encoded:
   - (a) A definition of "observable localised in O, in background h" (a compatible family of
     representatives over the h-diamonds containing O), with gauge invariance as a predicate. This
     needs guard approval.
   - (b) Written out as hypotheses of the headline.

   The notion is new, is used in several statements, and the proof needs the isotony
   compatibility. The definition needs guard approval for its file.
8. **Decided: the factor version,** in a representation, with the existing `IsFactor`, as the
   better-known condition. In a representation π of the containing algebra 𝔘_L(B), if the local
   von Neumann algebra R(O) = π(𝔘_L(O))'' is a factor, the observable is represented by a scalar
   operator. The proof is the same: its image lies in R(O) and, through R(D′), in R(O)′, so in the
   centre R(O) ∩ R(O)′, which is the scalars. The C\*-level trivial-centre form is not stated.
9. **Decided: isotopic smallness, atlas-independent.** This replaces an earlier coordinate-ball
   condition, which tied the closure of O to a Euclidean ball in one of the atlas's own charts.
   - A *smooth coordinate cell* is a smooth partial diffeomorphism (Mathlib's `PartialDiffeomorph`,
     smoothness ∞) from a Euclidean ball of ℝ⁴ onto an open subset of the spacetime. It refers to
     the smooth structure, not to the atlas's charts.
   - K is *isotopically small* if K is compact and some diffeomorphism connected to the identity
     carries K into a smooth coordinate cell.
   - The construction of ψ is ψ = χ ∘ (radial contraction inside the cell) ∘ ψ₀, with χ from the
     homogeneity theorem. Homogeneity uses atlas charts internally, through the lemma that an
     atlas chart restricted to a ball is a cell.
10. **Decided: scope.** `.claude/CLAUDE.md` restricts formalisation to chapters 10 and 11, so the
    material becomes a new chapter 10 section after general covariance, "No gauge-invariant local
    observables". It would cite §II.11, state the limits (containing-diamond localisation, the
    spacelike-partner and smallness hypotheses, the background-covariant setting), and give the
    comparison with Proposition S1.
11. **Decided: Proposition S1 is not stated,** not even as an abstract corollary of the core
    lemma.

## 8. Risks

- **The ψ construction is the bulk of the work.** Smooth inverses of the contraction and the
  shear, continuity of the isotopies in the compact-open pair topology, extension by the identity
  off a chart, and the homogeneity argument all need care in Lean's manifold library.
- **Isotony compatibility in the localisation definition.** The invariance equation compares
  algebras of different diamonds inside a common one, as in `IsometricCovariance` and the region
  transports of `GeneralCovarianceLaws.lean`.
- **Fidelity.** The blueprint must say that this is the background-covariant version, with
  diffeomorphisms treated as gauge through the covariance structure, not the statement about the
  quantum-gravitational algebra.
- **Reach before the foundation.** Until the local-causal-structure foundation exists, the theorem
  applies to diamonds for which the spacelike partner and the coordinate-ball condition are
  supplied, or to symmetric backgrounds through the isometry corollary.

## 9. Size

- The homogeneity lemma: 15–30 declarations.
- The contraction, the shear, the isotopies and the extension: 40–80.
- Localisation, invariance, the core lemma and the bookkeeping: 15–30.
- The headline, the isometry corollary and the blueprint section: 5–10.
- Total: about 75–150 declarations.
- The local-causal-structure foundation is a separate, larger project.
