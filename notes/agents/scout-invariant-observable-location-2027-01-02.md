# Scout memo: where a gauge-invariant observable can be localised

Status: findings; all eleven design decisions (§9) are decided, each as recommended.

**Goal.** Make a headline result of this informal argument:

> Gauge invariance says that an observable localised in S is also measurable near ψ(S), for
> every ψ in Diff₀. So if an invariant observable had a smallest localisation region, that region
> would have to be mapped to itself by all of Diff₀. Diff₀ acts transitively on the points of a
> connected spacetime (`exists_mem_identityComponent_apply_eq`), so the only subsets of M it maps
> to themselves are ∅ and M. Inside the manifold, an invariant observable is therefore either a
> scalar or "localised" only in the whole spacetime.

The last sentence is false as a general statement (§1). The faithful version, which is as strong
as the physics allows, is a dichotomy:

> A gauge-invariant observable is either central, and so a scalar in every representation whose
> local von Neumann algebra is a factor, or it is localised only in regions that no
> diffeomorphism connected to the identity moves into a completely spacelike partner.

The "global" branch is "regions too large to be moved off themselves", not "the whole spacetime".
A locality-free companion theorem gives the kinematic core: without Axiom 3, gauge invariance
alone gives "no location" (§5).

## 1. Why "scalar or localised only in the whole spacetime" is false

In a diamond-indexed net, "localised only in the whole spacetime" means "measurable in no
diamond". The strong sentence would therefore say: every gauge-invariant observable measurable in
some diamond is a scalar. A counterexample needs a diamond that contains a Cauchy slice.

**The counterexample.**
- *Setting:* a globally hyperbolic spacetime with compact Cauchy slices, a conserved current J,
  and a diamond B that contains a Cauchy slice Σ.
- *The observable:* the charge Q = ∫_Σ J⁰, or bounded functions of it such as e^{iθQ}, or its
  spectral projections in a representation. It is measurable in B.
- *Gauge invariance:* moving Σ by a diffeomorphism changes Q by a boundary term, and a closed
  slice has no boundary.
- *Not a scalar:* for a charged field, in states of different charge.
- *No smallest region:* Q is measurable near every Cauchy slice, and no one slice is forced.

This is the Torre-type example of the §10.9 remarks. The library constructs no net with a
conserved charge, so the counterexample is mathematical physics, not a Lean statement.

**Σ must be Cauchy.** In a globally hyperbolic spacetime with compact Cauchy slices, a compact
achronal spacelike hypersurface without boundary is a Cauchy surface (Budic, Isenberg, Lindblom
and Yasskin, Commun. Math. Phys. 61 (1978) 87–95). So a "whole compact spatial slice" in a closed
universe is a Cauchy slice.

## 2. Which closed universes have a diamond containing a Cauchy slice

**Setting.** Take a conformally static closed universe, g = Ω²(−dη² + h) with η ∈ (η₋, η₊) and
(S, h) a compact Riemannian 3-manifold with distance d. The conformal factor does not change the
causal structure. Define

  m(a, b) = max_{y ∈ S} [d(a, y) + d(y, b)],  m_min = min_{a, b ∈ S} m(a, b).

**Criterion.** Some diamond I⁺(p) ∩ I⁻(q) contains a Cauchy slice if and only if the conformal
lifetime η₊ − η₋ exceeds m_min.
- *Necessity:*
  - A Cauchy slice Σ meets each worldline {y} × ℝ once, at η = f(y).
  - With p = (η_p, a) and q = (η_q, b), the inclusion Σ ⊆ I⁺(p) ∩ I⁻(q) says
    η_p + d(a, y) < f(y) < η_q − d(b, y) for every y.
  - Hence η_q − η_p > m(a, b) ≥ m_min, with η_p and η_q inside (η₋, η₊).
- *Sufficiency:*
  - Choose a and b with m(a, b) = m_min, and η_p < η_q in the lifetime with η_q − η_p > m_min.
  - The lower bound L(y) = η_p + d(a, y) and the upper bound U(y) = η_q − d(b, y) are both
    1-Lipschitz, and U − L ≥ η_q − η_p − m_min > 0.
  - Their average, shrunk slightly towards a constant, is strictly Lipschitz below 1 and lies
    strictly between them. After mollification its graph is a smooth spacelike Cauchy slice
    inside the diamond.

**The round 3-sphere.** For antipodal a and ā, d(a, y) + d(y, ā) = π for every y. So m_min = π,
the diameter. The optimal diamond has p and q at antipodal spatial points, and the slice is tilted
and nearly null.

**The cases.**
- **Einstein static universe** ℝ × S³ of radius R: the lifetime is infinite, so diamonds
  containing a Cauchy slice exist.
  - *Untilted slice:* with p and q at the same spatial point, {t₀} × S³ lies in I⁺(p) ∩ I⁻(q)
    once p and q are more than πR before and after t₀.
  - *Tilted slice:* with antipodal p and q, a time separation greater than πR suffices.
  - *Counterexample:* yes.
- **Static flat torus** ℝ × T³: the lifetime is infinite and m_min is finite, so such diamonds
  exist. *Counterexample:* yes.
- **Dust-filled closed FRW** (a ∝ 1 − cos η): the lifetime is 2π > π, so such diamonds exist.
  - *Example:* p = (0.2π, a), q = (1.8π, ā), and the slice η = 0.5π + 0.9 d(a, y), smoothed at
    a and ā.
  - *What fails:* untilted slices with p and q at the same spatial point would need
    η_q − η_p > 2π, which is impossible.
  - *Counterexample:* yes.
- **Radiation-filled closed FRW** (a ∝ sin η): the lifetime is π, not greater than π. No diamond
  contains a Cauchy slice. *Open case.*
- **Global de Sitter** (conformal to a portion of height π of the Einstein static universe): the
  lifetime is π, not greater than π. No diamond contains a Cauchy slice. *Open case.*

**The open cases.** In a closed universe whose conformal lifetime is at most m_min, such as
radiation-dominated closed FRW and de Sitter, the counterexample does not apply. A conserved charge
is measurable in no diamond, and so is not an observable of the net. Whether every gauge-invariant
observable measurable in a diamond is then a scalar is open.
- *Topology is probably not the obstruction:* a diamond there typically misses a whole worldline,
  so its closure lies in ℝ × (S³ minus a point), which is diffeomorphic to ℝ⁴. It is then likely
  isotopically small; this is to be checked against `SmoothCoordinateCell`.
- *The spacelike partner is:* a large diamond may have no completely spacelike partner inside any
  common diamond. So the open question is about the §10.9 hypothesis of a spacelike partner and a
  common diamond.
- *What it needs:* a result of the form "if no diamond contains a Cauchy slice, every
  gauge-invariant observable measurable in a diamond is a scalar" would need at least the
  local-causal-structure foundation. It is not proposed here.

## 3. The proposed headline: the dichotomy

**Notation.** 𝔘 is a net theory, Θ a covariance structure, and L a background. O ⊆ B are
diamonds of L, and π is a \*-representation of 𝔘_L(B), with R(O) = π(𝔘_L(O))''. The observable a
is localised in O and gauge invariant.

**Definition (spacelike-movable within B).** O is spacelike-movable within B when there are
ψ ∈ Diff₀ and a diamond D′ ⊆ B with O and D′ completely spacelike and ψ(O) ⊆ D′.

**Headline (dichotomy).** Either π(i(O, B)(a_O)) lies in the centre R(O) ∩ R(O)′, or O is not
spacelike-movable within B.
- *Proof:* if O is movable, take ψ and D′, and let aψ be the description of a over ψ\*L.
  `Corresponds.exists_commIsotony_eq` gives y ∈ 𝔘_L(D′) with i(O, B)(a_O) = i(D′, B)(y). Then
  `mem_localVonNeumann_inter_centralizer_of_commIsotony_eq` puts the operator in the centre.

**Corollary (scalar).** If R(O) is a factor, either π(i(O, B)(a_O)) = λ·1 or O is not
spacelike-movable within B.

**The movable branch contains the small diamonds.** If the closure of O is isotopically small and
B contains a diamond D′, completely spacelike to O, with nonempty interior in the manifold
topology, then O is spacelike-movable within B. This is
`IsIsotopicallySmall.exists_mem_identityComponent_image_subset` applied as in the §10.9 proof.

**The unmovable branch contains the causally total diamonds.** If every point of M is causally
related to some point of O, then no nonempty set is completely spacelike to O. So a nonempty O is
not spacelike-movable within any B.
- *Proof:* this is immediate from `IsCompletelySpacelike` and `IsSpacelikeRelated`.
- *When it applies:* a diamond containing a Cauchy slice is causally total, because every point
  lies on an inextendible timelike curve, which meets the slice. This is a remark, not a Lean
  statement, since the library has no Cauchy surfaces.
- *No topology needed:* this route needs no homology. The Torre-type homology argument of the
  §10.9 remarks concerns isotopic smallness, which is a different property.

**Between the branches.** Which diamonds are movable, beyond these two criteria, is open. This is
the same gap as the isotopy-theory and local-causal-structure Restrictions on the §10.9 theorem.

**Honest size of the headline.** The dichotomy is largely §10.9 read as a dichotomy. What it adds
is:
- the central form, with no factor assumed;
- the predicate naming the branch;
- the two criteria locating the branches.

The Lean work for it is small. The more substantial new Lean content is the locality-free theorem
of §5.

## 4. How the dichotomy answers the original question

An invariant observable is a scalar, in factor representations, unless every region in which it
can be measured is too large to be moved spacelike off itself.
- *Where the unmovable branch is populated:* in closed universes whose conformal lifetime exceeds
  m_min (Einstein static, the static torus, dust closed FRW), it contains genuinely non-scalar
  invariant observables, namely conserved charges.
- *Where it is open:* closed universes with shorter lifetime (radiation closed FRW, de Sitter).
- *Spacetimes that are not closed:* there are no compact Cauchy slices to make a region
  unmovable. Whether large diamonds there can still be unmovable for lack of a spacelike partner
  inside a common diamond is open.

## 5. The locality-free companion: "no location"

This part uses only isotony and the covariance structure, with no Axiom 3. It formalises the
first half of the original argument.

**What the argument needs.**
1. **"The same observable" must be defined.** Two localised observables *agree* when their
   representatives coincide in every diamond that contains both representatives' diamonds. This
   is the relation `Corresponds` uses, inside one background.
2. **Vacuous localisations.** An observable localised in a set that lies in no diamond is an
   empty family, and agrees with everything. So the argument uses only ψ supported in a compact
   subset of a connected open set W inside a diamond B. Such ψ map W onto W, so ψ(S) stays in B.
3. **Homogeneity inside W.** For x, z ∈ W, some ψ ∈ Diff₀ supported in a compact subset of W has
   ψ(z) = x. The proof of `exists_mem_identityComponent_apply_eq` adapts: its translations are
   supported in small chart balls, and `IsPreconnected.induction₂'` replaces
   `PreconnectedSpace.induction₂'`.

**Transport lemma.** Suppose a, localised in S, is gauge invariant, and ψ ∈ Diff₀ has ψ(S) inside
a diamond. Then there is an observable localised in ψ(S) that agrees with a.
- *Construction:* for a diamond D ⊇ ψ(S), put
  b_D = i(ψ(ψ⁻¹D), D)(Θ_ψ(ψ⁻¹D)(aψ_(ψ⁻¹D))), with ψ⁻¹D a diamond of ψ\*L by
  `IsRelabelling.isBasisSet_preimage`.
- *Compatibility:* from `NetEquivalence.naturality` and the composition law.
- *Agreement:* from `Corresponds`.

**Theorem (no location).** Take S ⊊ W ⊆ B, with W open and connected in the manifold topology, and
a gauge invariant under ψ supported in compact subsets of W. Then for every point x there are:
- a ψ ∈ Diff₀ supported in W, with ψ(S) ⊆ W and x ∉ ψ(S);
- an observable localised in ψ(S) that agrees with a.
- *Proof:* if x ∉ S, take ψ = id. Otherwise pick z ∈ W \ S, use homogeneity inside W to get
  ψ(z) = x, and apply the transport lemma.

**Corollaries.**
- No point lies in every region, inside W, in which a can be measured.
- A smallest such region is empty.
- If ∅ is a diamond and a agrees with an observable localised in ∅, then a_D = c·1 for every
  D ⊇ S (`emptyEquivComplex`).
- ∅ is a diamond as soon as some point p lies on no closed timelike curve: a point of
  I⁺(p) ∩ I⁻(p) would give p ≪ p by `chronologicallyPrecedes_trans`.

**Relation to §1.** "No location" is consistent with §1. The charge Q has no smallest region,
and the theorem says exactly that. The original argument went wrong only in assuming that a
smallest region exists.

**Restricted gauge groups.** Gauge invariance is used only for compactly supported ψ. So the
theorem survives restricting the gauge group to diffeomorphisms trivial near infinity, the right
gauge group when there is an asymptotic boundary.

## 6. What exists and what is missing

**Exists.**
- From §10.9 (NoLocalInvariantObservables.lean): `LocalisedObservable`,
  `isLocalised_iff_commIsotony_eq`, `Corresponds`, `IsGaugeInvariant`,
  `Corresponds.exists_commIsotony_eq`,
  `mem_localVonNeumann_inter_centralizer_of_commIsotony_eq`,
  `IsRelabelling.isBasisSet_preimage`.
- From the homogeneity work (DiffeoHomogeneity.lean): `IsIsotopicallySmall`,
  `IsIsotopicallySmall.exists_mem_identityComponent_image_subset`, `exists_translate`,
  `transport_basic`, `isCompact_image_of_subset_ball`, `exists_smoothCoordinateCell_extChartAt`,
  `exists_mem_identityComponent_apply_eq`.
- Elsewhere: `NetEquivalence.naturality`, `isRelabelling_pullback`, `commIsotony_comp`,
  `commIsotony_self`, `LocalNet.emptyEquivComplex`, `IsCompletelySpacelike`,
  `IsSpacelikeRelated`, `chronologicallyPrecedes_trans`, and Mathlib's
  `IsPreconnected.induction₂'`.

**Missing: the dichotomy (§3).** All small.
- The predicate "spacelike-movable within B".
- The dichotomy and its scalar corollary.
- The movable-branch lemma, extracted from the §10.9 proof.
- The causally-total lemma.

**Missing: no location (§5).**
- *Supported in W:* the predicate and its closure lemmas. Small.
- *Translation with support:* `exists_translate` with its support recorded, as a new lemma.
  Small.
- *Local step within W.* Small to medium.
- *Homogeneity inside W.* Small.
- *Agreement:* its reflexivity and symmetry. Small.
- *Restriction:* of an observable to a larger set. Small.
- *Transport:* the transported observable and the transport lemma. Medium.
- *Theorem and corollaries:* the headline, the corollaries, the "∅ is a diamond" lemma and the
  scalar branch. Small.

## 7. What is not formalised

- **The counterexample (§1).** No net with a conserved charge is constructed. It is recorded as a
  blueprint remark.
- **The criterion of §2.** It needs Cauchy surfaces, conformally static metrics and their causal
  structure, none of which the library has. It is recorded as a remark with the computation.
- **The open cases.** Radiation closed FRW and de Sitter are recorded as open; no conjecture is
  stated.

## 8. Risks

1. **The headline is thin on its own.** Without §5 the dichotomy is close to a restatement of
   §10.9. Keeping §5 gives the section its locality-free content.
2. **Support tracking** through chart transport in the homogeneity-inside-W lemma. Stating
   support as "the identity outside some compact K ⊆ W" keeps products easy (K₁ ∪ K₂).
3. **Agreement is not transitive in general.** The plan never composes agreements. Do not define
   localisability through an equivalence class.
4. **Manifold-topology hypotheses.** W, and the interior of D′ in the movable-branch lemma, are
   hypotheses, because diamonds are proved open only in the Alexandrov topology. This is the same
   gap §10.9 records as a Restriction.

## 9. Decisions

All eleven decisions are decided as recommended (2027-01-02).

1. **The headline.**
   - (a) The dichotomy of §3, with the no-location theorem of §5 as its locality-free companion.
   - (b) No location as the headline, without the dichotomy.
   - (c) The dichotomy alone.

   *Decided: (a).* (as recommended) The dichotomy is the faithful form of the original sentence; no
   location is the part that needs no locality.
2. **The dichotomy's conclusion.**
   - (a) Central, with the scalar form a corollary for factors.
   - (b) Scalar, assuming a factor.

   *Decided: (a).* (as recommended) It is the weakest hypothesis, and §10.9 already has the factor form.
3. **Spacelike-movable: relative to B or not.**
   - (a) Within a fixed common diamond B (D′ ⊆ B).
   - (b) Any D′, with the common diamond existential.

   *Decided: (a).* (as recommended) The conclusion is about a representation of 𝔘_L(B), so B must be
   fixed.
4. **The unmovable-branch criterion.**
   - (a) "Every point of M is causally related to some point of O", in the library's own causal
     predicates.
   - (b) Define Cauchy surfaces and state "O contains a Cauchy slice".

   *Decided: (a).* (as recommended) It is weaker and needs no new geometry. (b) is left to the
   local-causal-structure foundation.
5. **"The same observable"** (for §5).
   - (a) Agreement in every common containing diamond.
   - (b) Agreement in some common diamond.
   - (c) The equivalence relation generated by (a).

   *Decided: (a),* (as recommended) for the reasons in §5 and risk 3.
6. **The hypothesis excluding the global branch in §5.**
   - (a) S ⊊ W ⊆ B, with W open and connected in the manifold topology.
   - (b) W is the manifold interior of B.
   - (c) The closure of S is compact in W.

   *Decided: (a).* (as recommended) It is the weakest, and it is what homogeneity inside W needs.

   *Refined (2027-01-02, blueprint review):* the diamond B is dropped. W need only be open and
   preconnected with S ⊊ W. B was used only for the clause b_B = a_B, which becomes the
   hypothesis-free "a_D = b_D for every diamond D ⊇ W"; this clause is what makes the theorem
   non-vacuous when W lies in a diamond. Preconnected suffices for `IsPreconnected.induction₂'`,
   and S ⊊ W makes W nonempty.
7. **How much gauge invariance §5 assumes.**
   - (a) Full `IsGaugeInvariant`.
   - (b) A new predicate: invariance under ψ supported in compact subsets of W, with (a) ⇒ (b).
   - (c) As (b), written inline.

   *Decided: (b),* (as recommended) the weakest hypothesis the proof uses, and the one that survives a
   restricted gauge group.
8. **"Supported in W" for diffeomorphisms.**
   - (a) A new definition, with its closure lemmas.
   - (b) Inline.

   *Decided: (a).* (as recommended) It recurs throughout §5 and is what a restricted gauge group would use.
9. **The hypothesis of the scalar branch in §5.**
   - (a) ∅ is a diamond.
   - (b) Some point lies on no closed timelike curve.
   - (c) (a) in the corollary, with a lemma from (b) to (a).

   *Decided: (c).* (as recommended)
10. **A scalar conclusion in §5 without a smallest region**, through an intersection property of
    localisation.
    - (a) Defer.
    - (b) Add as a corollary with the property as a hypothesis.

    *Decided: (a).* (as recommended) The intersection property is delicate, and the dichotomy already gives
    the scalar conclusion under locality.
11. **Placement.**
    - *Blueprint:* a new subsection of §10.9, "Where a Gauge-Invariant Observable Can Be
      Localised", in a new file `no-local-invariant-observables-location.tex`, input before the
      remarks. A subsection avoids renumbering §10.10–10.16. The remarks gain the counterexample
      of §1, the criterion of §2 and the open cases.
    - *Lean:*
      - the §5 geometry in `Hilbert6/Spacetime/DiffeoHomogeneity.lean`;
      - the rest in a new `Hilbert6/AQFT/HaagKastlerCurved/InvariantObservableLocation.lean`.
    - *Guard:* the new definitions (decisions 3, 5, 7, 8, and the restriction and transport of
      observables) need guard approval for both files.

    *Decided: as stated.* (as recommended)

## 10. Size

About 25 declarations: six definitions and about nineteen lemmas, theorems and corollaries.
- *The dichotomy (§3):* about five small declarations.
- *No location (§5):* about twenty, with homogeneity inside W the only non-routine proof.
- *Blueprint:* one subsection and three remarks.

Roughly a quarter to a third of the §10.9 effort.
