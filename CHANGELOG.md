# Changelog

All notable changes to this project — the Lean formalization, the blueprint and the project web
page — are recorded in this file. The documentation itself describes the project as it is; this
file is where its history lives.

## Unreleased

The first release, 1.0, is in preparation.

- Section 10.9 of the blueprint has a subsection "Where a Gauge-Invariant Observable Can Be
  Localised". A gauge-invariant observable localised in a diamond is central in its local von
  Neumann algebra, or the diamond cannot be moved by a diffeomorphism connected to the identity
  into a completely spacelike partner; small diamonds can be moved, and diamonds to which every
  point is causally related cannot. Without local commutativity, a gauge-invariant observable has
  no location: every point is avoided by some region in which it can be measured, and a smallest
  such region is empty, which makes the observable a scalar. The remarks show, with a conserved
  charge, that "scalar or localised only in the whole spacetime" is false, give the
  conformal-lifetime criterion for a diamond to contain a Cauchy slice, and record closed
  radiation-filled FRW and de Sitter spacetime as open cases. The subsection is formalised and
  proved in `Hilbert6.AQFT.HaagKastlerCurved.InvariantObservableLocation`, with homogeneity
  within a connected open set in `Hilbert6.Spacetime.DiffeoHomogeneity`.
- The manual's curved chapter describes where a gauge-invariant observable can be localised: the
  dichotomy between central observables and unmovable diamonds, the conserved-charge
  counterexample, the conformal-lifetime criterion and the locality-free no-location theorem. Its
  account of why some smallness condition is needed names the conserved charge instead of an
  integral of a scalar density. The appendix of results not proved lists which diamonds are
  movable, the open closed-universe cases, and the chronology hypothesis of the scalar corollary.
  The landing page's card for Section 10.9 says that a diffeomorphism-invariant observable has no
  location, and in a small diamond is a multiple of the identity.

- The blueprint has a Chapter 10 section "No Gauge-Invariant Local Observables", after
  general covariance, following Section II.11 of K. J. Davis, *Observables in gravity*. In a
  generally covariant net theory, an observable localised in a diamond, in the sense of being
  measurable in every diamond containing it, and invariant under the covariance structure, is
  represented by a scalar operator wherever the diamond's local von Neumann algebra is a factor,
  given a completely spacelike partner diamond and that the closure of the diamond is compact and
  can be carried into a smooth coordinate cell by a diffeomorphism connected to the identity. The
  diffeomorphism moving the diamond into its partner is constructed in the proof: small
  perturbations of the identity, contractions in a coordinate cell, and transitivity of the
  diffeomorphisms connected to the identity on a connected spacetime. The section is formalised
  and proved in `Hilbert6.AQFT.HaagKastlerCurved.NoLocalInvariantObservables`, with the
  diffeomorphism construction in `Hilbert6.Spacetime.DiffeoHomogeneity`.
- The manual's curved chapter describes the no-gauge-invariant-local-observables theorem, its
  design choices and its restrictions, the appendix of results not proved lists the
  local-causal-structure and isotopy-theory steps it leaves open, and the landing page's curved
  tab has a card for it. The new section is Section 10.9 of the blueprint, so the sections from
  Reeh–Schlieder to exact Bisognano–Wichmann in curved spacetime are Sections 10.10 to 10.16, and
  the manual and the landing page cite them so.
- The blueprint states general covariance in curved spacetime with composition laws: a general
  covariance structure chooses a net equivalence for every relabelling (a diffeomorphism connected
  to the identity that carries the metric and the future cones), with identity and composition
  laws, and general covariance is the existence of such a structure. The restriction to
  diffeomorphisms connected to the identity, in the topology Axiom 5 uses for isometries, excludes
  spatial reflections: covariance under every diffeomorphism would force parity invariance. A
  covariance structure gives each net a witness of Axiom 5, and the trivial net theory admits one.
  Net theories have their own blueprint definition. In Lean, `IsGenerallyCovariant` is the
  existence of a `GeneralCovarianceStructure` (`Hilbert6/AQFT/HaagKastlerCurved/GeneralCovarianceLaws.lean`),
  on the diffeomorphism group `DiffeoGroup` (`Hilbert6/Spacetime/DiffeomorphismTopology.lean`) and
  the pullback lemmas of `Hilbert6/Spacetime/PullbackFunctoriality.lean`; all its declarations are
  proved, with no `sorry`. The reference manual's curved chapter and its appendix of results not
  proved describe the new form.
- Axiom 4 in curved spacetime is the structure `HaagKastlerCurved.ObservableCorrespondence`
  (`Hilbert6/AQFT/HaagKastlerCurved/ObservableBridge.lean`), as in Minkowski spacetime: every
  physical observable is measured in a basis set and answered by a self-adjoint element of its local
  algebra. `HaagKastlerCurved.HaagKastlerNet` bundles Axioms 1, 2, 3 and 5 and has no field
  `localAlgebra`; the local reading of the axiom, which holds for every net, is the predicate
  `LocalAlgebra` with the theorem `localAlgebra_of` (blueprint
  `lmm:local-completeness-local-reading`).
- The project builds against Lean and Mathlib `v4.37.1` (doc-gen4 `v4.37.1`); the website builds
  with Verso and verso-web-components `v4.37.0` on the same toolchain. Proofs follow Mathlib API
  changes:
  - `spectrum.isCompact`, `spectrum.isClosed`, `isOpen_resolventSet` and
    `spectralRadius_le_nnNorm` take the field explicitly;
  - `MemLp` unfolds to `inhmgELpNorm`, so the `L²` domain proofs rewrite with
    `inhmgELpNorm_eq_eLpNorm` or use `memLp_iff_eLpNorm_of_ne_zero`;
  - `LinearPMap.inverse_apply_eq` takes its vector and domain proofs explicitly;
  - a compact-space `C(X, ℝ)` becomes a compactly supported map through
    `CompactlySupportedContinuousMap.continuousMapEquiv`;
  - renamed lemmas (`measurable_subtypeVal`, `continuous_subtypeVal`,
    `LinearEquiv.coe_toLinearMap` and others).

  `mem_resolventSet_of_norm_lt`, `spectralMeasure_singleton_one_eq_zero`,
  `pmapIntegral_cayleyInv_eq` and `pmapIntegral_cayleyPVM_id` drop their `Nontrivial H` hypothesis,
  which the new Mathlib no longer needs. Both lakefiles set `allowNonModules`, since the library
  imports module-system code from non-module files.

- Chapter 10 derives the exact Bisognano–Wichmann theorem in Minkowski space from wedge passivity
  ("Route P"):
  - Takesaki's uniqueness theorem (a KMS flow is the reversed modular flow) in
    `Hilbert6/Operators/Modular/TakesakiUniqueness.lean`, with the Gaussian strip mollifier in
    `Hilbert6/Analysis/GaussianStrip.lean`;
  - the Pusz–Woronowicz theorem (an infinitesimally passive state with a unique invariant vector
    is KMS or trivial) in `Hilbert6/Operators/Modular/Passive.lean`;
  - `IsCovariantVacuumRep.exactBisognanoWichmann` (Δ^{it} = U(b(−2πt)) and KMS at 2π) in
    `Hilbert6/AQFT/HaagKastler/ExactBisognanoWichmann.lean`.

  All declarations are proved, with no `sorry`; hypotheses the proofs do not use are dropped from
  both the Lean statements and the blueprint.
- The blueprint statement of the exact Bisognano–Wichmann theorem assumes, as its Lean statement
  does, that `Ω` is cyclic and separating for `R(W_R)`, in place of weak additivity, which implies
  it. `IsCovariantVacuumRep.boostFlow_setting` takes the same hypothesis.
- Chapter 10 has a section "Wedge Duality": Takesaki's theorem on invariant subalgebras in the
  cyclic case (a von Neumann subalgebra invariant under the modular group, with `Ω` cyclic for
  it, is the whole algebra), and wedge duality `R(W_R)′ = R(W_L)` for every wedge under modular
  covariance, hence under wedge passivity with a unique vacuum. The declarations are proved in
  Lean, with no `sorry`, in `Hilbert6/Operators/Modular/InvariantSubalgebra.lean` and
  `Hilbert6/AQFT/HaagKastler/WedgeDuality.lean`.
  The reference manual's chapter on passive states has a section on wedge duality, and the
  landing page's Minkowski tab has a card for it. The blueprint numbers it Section 10.14, so the
  curved Bisognano–Wichmann section is Section 10.15, and the manual and the landing page cite it
  so.
- The blueprint has a Section 10.14, "Exact Bisognano–Wichmann in Curved Spacetime", stating stage 1
  of curved-spacetime Route P: representations of the curved net and their region algebras,
  covariance for a Killing flow, algebras that are not finite, and exact Bisognano–Wichmann up to
  scale, `Δ_W^{it} = V(−βt)` for some `β > 0`, for a passive vacuum on any flow-invariant region.
  Its 20 declarations are proved in Lean, with no `sorry`, in
  `Hilbert6/AQFT/HaagKastlerCurved/NetRepresentation.lean` and
  `Hilbert6/AQFT/HaagKastlerCurved/ExactBisognanoWichmann.lean`.
  The reference manual's chapter "Passive states and exact Bisognano–Wichmann" has a section on
  the curved theorem and its temperature `β = 2π/κ`, and its appendix lists the derivation of the
  interface hypothesis from local stability as not proved. The landing-page card for exact
  Bisognano–Wichmann covers §10.14.
  Section 10.14 has a subsection, "The Temperature", stating stage 2: the surface gravity `κ` of
  a Killing flow at a fixed point, defined through its differential, an interface hypothesis on
  the tangent Minkowski theory, and `β = 2π/κ`. Its six declarations are proved in Lean, with no
  `sorry`, in `Hilbert6/AQFT/HaagKastlerCurved/Temperature.lean`.
- Section 10.11 of the blueprint ends with a subsection, "Why Exact Bisognano–Wichmann Needs a
  Further Hypothesis", with three unformalized remarks: the twisting argument, which shows that the
  axioms with modular covariance cannot force the defect `Z` to be trivial; its exclusion under the
  split property (Doplicher–Longo); and Yngvason's examples, in which modular covariance fails.
- Chapter 11 has a section "Gibbs States" (Hall, Section 19.5): for a Hamiltonian with
  `e^{−βĤ}` trace class, an orthonormal eigenbasis of the Hamiltonian, the Gibbs state
  `tr(e^{−βĤ}A)/Z`, and the theorem that it is a KMS state at inverse temperature `β` for the
  dynamics `Ad e^{itĤ}`, linking Hall's quantum mechanics to the KMS states of Chapter 10.
  Its declarations are proved in Lean, with no `sorry`, in
  `Hilbert6/QM/Hall/DensityMatrix/Gibbs.lean`.
  The reference manual's quantum mechanics chapter has a section on Gibbs states, and the
  landing page's Quantum mechanics tab has a card for them.
- The Gibbs-state section of Chapter 11 has a subsection "Uniqueness of the Gibbs KMS State":
  under the same trace-class hypothesis and `β > 0`, a density matrix whose state is KMS at `β`
  for `Ad e^{itĤ}` is the Gibbs density matrix, so exactly one density matrix is KMS. A general
  lemma for any C*-dynamical system, `ω(ba) = e^{−βλ}ω(ab)` when `α_t(b) = e^{iλt}b`, carries
  the argument. Uniqueness among singular states of `B(H)` is not stated. The declarations are
  proved in Lean, with no `sorry`: the general lemmas in `Hilbert6/AQFT/KMS.lean`, the rest in
  `Hilbert6/QM/Hall/DensityMatrix/GibbsUniqueness.lean`.
- Chapter 11 has a section "The Partial Trace" (Hall, Section 19.5): the partial traces of a
  density matrix on a composite system, Hall's Theorem 19.13 in density-matrix form, and his
  basis formulas (19.6) and (19.7). Its declarations are proved in Lean, with no `sorry`, in
  `Hilbert6/QM/Hall/DensityMatrix/PartialTrace.lean`, and the state-form Theorem 19.13 in
  `Composite.lean` points to the density-matrix form.
  The reference manual's quantum mechanics chapter covers Sections 11.5 to 11.7, and the landing
  page's Quantum mechanics tab has cards for density matrices with the partial trace and for
  trace-class operators.
- Chapter 11 has a section "Density Matrices" (Hall, Section 19.3): density matrices, the state
  of a density matrix (Proposition 19.8), the density matrix of a state and the correspondence of
  Theorem 19.9, Proposition 19.10 in trace form, and the Born rule as a trace. Its declarations
  are proved in Lean, with no `sorry`, in `Hilbert6/QM/Hall/DensityMatrix/DensityMatrix.lean`.
- Chapter 11 has a section "Trace-Class Operators" (Hall, Section 19.2): the trace of a
  non-negative operator and its basis independence (Proposition 19.1), trace-class operators
  (Definition 19.2), the polar decomposition of a bounded operator, Hilbert–Schmidt
  factorisations, and Hall's Proposition 19.3. Its declarations are proved in Lean, with no
  `sorry`, in `Hilbert6/Operators/TraceClass.lean`.
- Chapter 11 has a section "The Uncertainty Principle" (Hall, Chapter 12): the variance of an
  observable in a state, Robertson's inequality for bounded observables in every state and, for
  vector states, Hall's Theorem 12.4, Corollary 12.5 and Theorem 12.8. Its declarations are proved
  in Lean, with no `sorry`, in `Hilbert6/QM/Hall/DensityMatrix/Uncertainty.lean`.
  The reference manual's quantum mechanics chapter has a section on it, and the landing page's
  Quantum mechanics tab has a card for it. Composite systems are Section 11.4 of the blueprint.
- The landing page's "What is currently formalised" section has one tab per axiom system:
  Haag–Kastler in Minkowski spacetime (selected by default), Haag–Kastler in curved spacetime, and
  quantum mechanics. Each tab has a row of axioms and headline theorems and a row of the
  mathematical foundations it uses, and a link to a tab's anchor opens that tab. Exact
  Bisognano–Wichmann has one card in Minkowski spacetime and one in curved spacetime. The
  "Checked by Lean" gallery has four examples: exact Bisognano–Wichmann, the horizon temperature
  `2π/κ`, the Born rule for a pure state, and Tomita's theorem.
- The reference manual has a chapter "Passive states and exact Bisognano–Wichmann" for Sections
  10.12 and 10.13, and the Tomita–Takesaki chapter covers Takesaki's uniqueness theorem. The
  landing page's "Structural theorems" rail has a card for exact Bisognano–Wichmann from
  passivity.
- The blueprint has a Chapter 11, "Quantum Mechanics Axioms", stating the density-matrix axioms of
  Hall's *Quantum Theory for Mathematicians* (Section 19.4) in state form, with ħ = 1:
  - states are Hall's families of expectation values (Definition 19.6);
  - Axioms 6, 7 and 8 are data-and-equation fields of the structure `HallDensityMatrix H`, with
    Axiom 7 extended to Borel outcome sets (Lüders);
  - Axiom 2 is the separate bridge structure `HallObservableCorrespondence`.

  The chapter's 55 declarations are formalized and proved in Lean, with no `sorry`, in
  `Hilbert6/QM/Hall/DensityMatrix/`.
- Chapter 11 has a section on Hall's Section 19.5, composite systems:
  - the Hilbert tensor product `HilbertTensor` (H₁ ⊗̂ H₂), with bounded operators A ⊗ B, in
    `Hilbert6/Analysis/HilbertTensor.lean`;
  - Hall's Definition 19.15 (A ⊗ I + I ⊗ B as a generator) in
    `Hilbert6/Spectral/Stone/TensorSum.lean`;
  - Axiom 9 as the field `iso` of `HallComposite`, and Axiom 10 as the predicate
    `IsNoninteracting`;
  - reduced states and Theorem 19.13 in state form.

  Its 47 declarations are formalized and proved in Lean, with no `sorry`.
- The reference manual has a chapter "The quantum mechanics axioms" for Chapter 11 of the
  blueprint, and its appendix lists what Chapter 11 does not prove.
- The landing page has a "Quantum mechanics" rail with a card for the density-matrix axioms,
  illustrated by the Bloch ball, linking to that chapter.
- The blueprint is titled "hilbert6: Solving Hilbert's 6th problem in Lean 4", and its abstract
  describes the project's aims beyond algebraic quantum field theory.
- The project is renamed from physicslib4 to hilbert6, after Hilbert's sixth problem, and moves to
  its own organisation and domain:
  - The repository moves from `physicslib/physicslib4` to `hilbert6/hilbert6` on GitHub. GitHub
    redirects the old repository address, including `git clone`, fetch and push.
  - The Lean library `Physicslib4` is renamed `Hilbert6`: the directory `Hilbert6/`, the root module
    `Hilbert6.lean`, every namespace and declaration name, and the blueprint's `\lean{}` tags. The
    Lake packages are `hilbert6` and `hilbert6-web`; a project that requires `physicslib4` from git
    requires `hilbert6` instead.
  - The website, tutorial, reference manual, blueprint and API docs are served from the root of
    https://hilbert6.org/ instead of https://physicslib.github.io/physicslib4/. The repository
    `physicslib/physicslib.github.io` redirects every old address to the same path on hilbert6.org,
    and renames API-doc paths and fragments (`Physicslib4…` to `Hilbert6…`) and the manual's and
    tutorial's anchors (`physicslib4-…` to `hilbert6-…`) on the way.
  - The display name is "hilbert6" throughout. The "6" of the wordmark is a rose
    (`--color-six`) opposite the teal accent, and the icons are an "h6" tile drawn by
    `scripts/gen_favicon.py`.

- The blueprint has a section on the Reeh–Schlieder theorem (§10.9): a main theorem with no additivity
  hypothesis, and corollaries under cyclicity for the translation-generated algebras, the von Neumann
  form of weak additivity, and weak additivity. All of it is formalized and proved in Lean
  (`Hilbert6/AQFT/HaagKastler/ReehSchlieder/`, with the analytic lemmas in
  `Hilbert6/AQFT/PositiveEnergyHolomorphic.lean` and `Hilbert6/Analysis/EdgeVanishing.lean`),
  and the reference manual has a chapter on it.

- The blueprint has a section on Tomita–Takesaki theory (§10.10): the Tomita operator S, the
  modular operator Δ and modular conjugation J from the polar decomposition S = JΔ^{1/2}, Takesaki's
  lemma with a bounded-operator proof after Rieffel–van Daele, the identity S* = F̄₀, the strip formula
  with Fourier uniqueness, and Tomita's theorem, JMJ = M′ and Δ^{it}MΔ^{-it} = M, by van Daele's proof
  as presented in Jones's notes, Ch. 13. It ends with Takesaki's theorem: the vector state of a unit
  cyclic and separating vector is a KMS state at inverse temperature 1 for the reversed modular flow,
  stated with the modular algebra, the modular automorphism group and the vector state
  (`Hilbert6/GNS/VectorState.lean`). The antilinear Tomita operator is handled through a reference
  conjugation C, on which Δ and J do not depend. All of it is formalized and proved in Lean
  (`Hilbert6/Operators/Modular/`, with the unbounded-operator results in
  `Hilbert6/Spectral/Unbounded/Composition.lean`, `Polar.lean` and `Commuting.lean`, and the strip
  formula in `Hilbert6/Analysis/StripFormula.lean`),
  and the reference manual has a chapter on it.

- The blueprint has a section on Borchers' theorem and the wedge modular group (§10.11). It proves
  Borchers' theorem (for a half-sided translation V of a standard pair, Δ^{is}V(t)Δ^{-is} = V(e^{-2πs}t)
  and JV(t)J = V(-t)) by Florig's argument, the wedge corollary (the wedge modular group and
  conjugation act on all translations as the boosts and the wedge reflection), and the
  Bisognano–Wichmann theorem up to an internal symmetry: under modular covariance for the right wedge,
  Δ^{it} = Z(t)U(b(-2πt)) with Z(t) an internal symmetry commuting with the translations. Wedges and the
  algebra R(O) of a region are derived from the diamond algebras, and the vacuum representation is a
  hypothesis structure, `IsCovariantVacuumRep`. All of it is formalized and proved in Lean
  (`Hilbert6/AQFT/Borchers.lean`, `Hilbert6/AQFT/HaagKastler/Wedges.lean`, `RegionAlgebra.lean`,
  `CovariantVacuum.lean` and `BisognanoWichmann.lean`, with supporting results in
  `Hilbert6/Spacetime/MinkowskiCausalCone.lean`, `Hilbert6/Spectral/Unbounded/UnitaryConjugation.lean`,
  `Hilbert6/Operators/Modular/Intertwining.lean`, `Hilbert6/Analysis/StripRealBoundary.lean` and
  `Hilbert6/AQFT/PositiveEnergyHalfPlane.lean`), and the reference manual has a chapter on it.

- The website has About, Roadmap and Get Involved pages, and the header on every page links to them.
- The home page's picture of axiom 3 is three-dimensional and turns: in 2+1 dimensions the diamonds
  B, B₁ and B₂ are translucent double cones, B₁'s light cones are dashed, and the picture and its
  t, x and y axes turn about the time axis of B. It is an SVG animation in the colours of the light
  and dark themes (`web/static_files/axiom3-spin-light.svg`, `axiom3-spin-dark.svg`), written by
  `scripts/gen_axiom3_spin.py`; the caption is unchanged. The repository's
  `README.md` shows the same picture, and the flat copies `axiom3-diagram-light.svg` and
  `axiom3-diagram-dark.svg` it showed are removed.
- The website has a Papers page, at `papers/`, linked from the header of every page (website, books,
  blueprint, API docs and 404 page) after API docs. An introduction under its title stands beside
  the landing page's causal-diamond diagram and its caption, to the right. It lists "h6: A Lean 4
  formalisation of axiomatic physical theories" (2026), whose PDF is published at
  `papers/hilbert6.pdf`, and three papers in preparation: on the Haag–Kastler axioms in Minkowski
  and curved spacetime, on the bounded and unbounded spectral theorems, and on Tomita–Takesaki
  theory.

- The home page's "What is currently formalised" section has eleven illustrated cards in four
  horizontally scrolling rails (operator algebra and spectral theory, spacetime and axioms, modular
  theory, structural theorems), with previous and next buttons: the bounded and the unbounded
  spectral theorems have a card each, and the Reeh–Schlieder theorem, Tomita–Takesaki theory,
  Borchers' theorem with the wedge modular group, and Bisognano–Wichmann up to an internal symmetry
  have cards of their own. The hero has a background of boost orbits and the light cone, and the
  "Checked by Lean" gallery has seven tabs: Lorentz invariance, consistent axioms, Reeh–Schlieder,
  Tomita–Takesaki, Takesaki KMS, Borchers and Bisognano–Wichmann. The illustrations are written by
  `scripts/gen_hero_background.py`.

- The Jekyll home page is retired: the Verso website is served at the root, with redirects from the
  old page URLs, and the Lean and Mathlib versions are stated in `README.md` alone. The blueprint's
  text column and the API docs' welcome page are centred as in the books, and the web blueprint's
  title block appears once.

- Causal precedence `≺` is reflexive, as in Hawking–Ellis: `CausallyPrecedes` is the reflexive-transitive
  closure of causal segment precedence, so `p ≺ p` and `p ∈ J^±(p)`. `IsCausalTrip` is the strict relation,
  `NoClosedCausalCurve` excludes causal trips from a point to itself, and `isCausalTrip_asymm` replaces
  `causallyPrecedes_asymm`. No point is spacelike-related to itself, and the lattice of causally complete
  regions is orthocomplemented (`inf_causalComplement`, `sup_causalComplement`).

- The project builds against Lean and Mathlib `v4.35.0` (doc-gen4 `v4.35.0`). Two proofs follow
  Mathlib API changes: `isCovariantDerivativeOn_fderiv` (`mvfderiv_eq_fderiv`) and
  `isAbelian_iff_le_commutant` (`IsConcreteLE.le_iff` replaces `SetLike.le_def`).

- The web blueprint has the header, fonts, colours, deep-teal accent and light and dark theme of
  the website, tutorial and reference manual: a local plasTeX package (`blueprint/src/webtheme/`)
  replaces the page layouts and the dependency graph template, and `extra_styles.css` restyles the
  pages, theorem boxes, table of contents and dependency graph page. The PDF is unchanged.

- The API docs have the header, fonts, colours and light and dark theme of the rest of the site:
  `scripts/restyle_api_docs.py`, run in the publishing workflow, puts the shared header on every
  doc-gen4 page with doc-gen4's search in it, and links the stylesheet and theme script in
  `web/docs-theme/`. doc-gen4's colour scheme follows the site's theme switch.

## Pre-1.0 development notes

The project started in June 2026. The notes below summarise the changes made before the first
release that a reader of earlier drafts of the blueprint or of the web page may want to know
about. Blueprint labels (e.g. `def:local-commutativity`) and Lean names identify the current
declarations.

### The Haag–Kastler axioms (Minkowski and curved spacetime)

- **Axiom 2 (Isotony) supplies its embeddings as data.** Isotony was at first stated with strict
  inclusion ⊂ and only asserted the existence of embeddings; the embeddings used downstream were
  witnesses chosen existentially inside Axiom 3, with no composition law. Axiom 2 now fixes a
  family of unital \*-monomorphisms `i_{B₁B₂}` for `B₁ ⊆ B₂`, with identity and composition laws,
  in both the Minkowski and the curved setting (`def:isotony`, `def:isotony-in-curved-spacetime`).
- **Axiom 3 (Local Commutativity) consumes the Axiom 2 family.** It previously introduced its own
  isotony family and injectivity. In curved spacetime this removed the coherence hypotheses that
  three-fold inclusion results (von Neumann isotony, the von Neumann net, net equivalence) used to
  carry; `commIsotony` is now the Axiom 2 family, so `commIsotony_comp` holds for every net.
- **Minkowski Axiom 3 is stated in a common containing diamond.** It was previously stated as
  commutation of the images `ι_B` in some quasilocal algebra. It now requires completely spacelike
  local algebras to commute in every local algebra `𝔘(B)` containing both, exactly as the curved
  axiom does; the former statement is the equivalent `lmm:local-commutativity-iff-quasilocal`
  (`localCommutativity_iff_exists_commute_ι`). Chapter 5's discussion of where commutation takes
  place was revised accordingly.
- **Axiom 4 was split.** It previously carried `QuasilocalCompleteness`, a mathematical existence
  claim (`Nonempty (QuasilocalAlgebra U i)`), which `HaagKastlerNet` bundled as a field. The
  existence claim became the theorem `thrm:quasilocal-algebra-exists` (`exists_quasilocalAlgebra`),
  proved from the net alone; Axiom 4 is now the bridge principle `ObservableCorrespondence`, and the
  net carries no quasilocal-completeness field.
- **Axiom 5 (Lorentz covariance) and curved isometric covariance** restate their coherence
  condition for the Axiom 2 family. The abstract curved `LorentzianSpacetime` interface gained the
  field `isBasisSet_smul`, so basis-set preservation is no longer a hypothesis of the curved
  geometric-covariance results.
- **Positive energy uses an unbounded generator.** `IsPositiveEnergy` was first stated with a
  bounded positive generator, `V(t) = exp(itP)`, and carried a `**Restriction:**` note waiting on
  Stone's theorem. With Stone's theorem formalized it is stated through the infinitesimal
  generator, which must be a positive (unbounded) operator; the bounded case is the lemma
  `isPositiveEnergy_exp`. The project records no remaining restrictions.
- The blueprint label `thrm:vacuum-no-stone` was renamed `thrm:vacuum-invariance-consequences`.
- General covariance (`def:general-covariance-in-curved-spacetime`) was added as a property of the
  assignment of nets to spacetimes, not as a sixth axiom.

### The quasilocal algebra

- **Construction route.** The quasilocal algebra is constructed from the net as the directed colimit
  of the local algebras followed by completion. The alternative of realising it as a closed
  \*-subalgebra of an ambient C\*-algebra (`StarSubalgebra.cstarAlgebra`) was considered and
  rejected, because it assumes the ambient algebra. The dense-extension results
  (`dense_adjoin_iUnion_range_ι`, `exists_starAlgHom_extend_of_dense`) remained valid as consumers.
- **`QuasilocalAlgebra` is parametrised by the Axiom 2 isotony datum.** It formerly carried its own
  `inclusion` family, duplicating Axiom 2's; `trivialQuasilocalAlgebra` was re-indexed accordingly.
- **Universe fixes.** The existence theorem was at one point not provable as stated, because the
  embeddings `ι` were indexed over all subsets (now Alexandrov-basis sets only) and the carrier was
  pinned to `Type 0` (now `Type u`, the net's universe; a free `Type*` did not elaborate). A third
  universe pin was removed by making `HaagKastlerNet` universe-polymorphic.
- **Supporting results promoted.** The facts behind the quasilocal-algebra definition (directedness
  of the diamonds, the colimit as a normed \*-algebra, its completion as a C\*-algebra) were promoted
  from the informal discussion of Chapter 6 to blueprint declarations, and
  `lmm:quasilocal-colimit-union-of-insertions` was split out of the existence proof.
- **Retractions.** The quasilocal-completion node once also claimed uniqueness of the complete
  C\*-norm, citing `StarAlgEquiv.norm_map`, which does not support it; the clause was dropped. An
  earlier draft claimed that any two C\*-norms on a \*-algebra coincide, which is false (ℂ[F₂]
  carries distinct full and reduced norms). The `StarModule ℂ` field was missing from an earlier
  statement of `lmm:completion-of-cstar-normed-star-algebra`.

### Operator theory

- **Stone's theorem** (§10.4, `thrm:hall-10.15`, Lean `Hilbert6.Spectral.Stone.stone`) was added,
  together with the §10.3 nodes it uses: a self-adjoint operator has no proper symmetric extension
  (`lmm:self-adjoint-maximally-symmetric`), the spectral measure of a self-adjoint operator
  (`def:spectral-measure`), its functional calculus (`def:hall-10.5`) and its agreement with the
  bounded calculus (`lmm:functional-calculus-bounded`). The chapter-10 sections after §10.3 were
  renumbered by one.
- Positivity of unbounded operators (`def:positive-unbounded-operator`) was added for the
  positive-energy condition.
- **The von Neumann density theorem** (`thrm:quasilocal-strongly-dense`) was proved locally, with
  the supporting results of §10.6.2 (reducing subspaces, finite amplification, the strong
  neighbourhood basis), following Murphy, Lemma 4.1.4.
- `def:identity-and-indicator` was split into `def:identity-operator` and
  `def:indicator-function`; the old label is kept as a compound reference. Hall's Theorem A.52 was
  promoted to the citable `thrm:hall-a.52`.
- The strip-Liouville principle in `KMS.lean` was first an explicit hypothesis; it is proved for
  `β > 0` (`stripLiouville_of_pos`), which makes KMS invariance unconditional.

### Spacetime geometry

- **The Levi-Civita connection and geodesics** (§10.5): a pseudo-Riemannian layer was added
  (`def:pseudo-riemannian-metric`, existence and uniqueness of the Levi-Civita connection), and
  geodesics are defined through it, chart-free and affinely parametrised. Spacetimes were required to
  be modelled without boundary.
- **Smoothness fields in bundle-section form.** The metric smoothness field of `Spacetime` and the
  smoothness field of `TimeOrientation` were moved from a chart-local `ContDiffWithinAt` form to
  Mathlib's bundle-section (`ContMDiff` section) idiom. The blueprint label
  `lmm:pullback-metric-smooth-in-charts` keeps its earlier name because other nodes cite it.
- The Mathlib route to smoothness of `x ↦ dψ_x` for pullback metrics was settled via
  `ContMDiffAt.mfderiv_const` and `clm_precomp`/`clm_comp`; an earlier note wrongly claimed that
  `ContMDiff.clm_comp` was Mathlib's only precomposition lemma.
- The `mfderiv`/`symm` round-trip cancellation was split out as `lmm:mfderiv-symm-cancel-left` and
  `-right`, and `lmm:cross-metric-isometry-symm` was added to make the reverse inclusions of the
  chronological-future/past image lemmas explicit.
- Endpoints of curves were defined for arbitrary paths, `PathEquiv` was relaxed, and smoothness of
  the inverse musical isomorphism (`lmm:musical-inverse-smooth`), the last unformalised node of
  Chapter 10, was proved.

### Toolchain

- The project moved from Lean/Mathlib `v4.31.0-rc1` to `v4.34.1`. Documentation remarks about what
  Mathlib does or does not provide were written against the earlier version and have been restated
  for the current one.

### Documentation and web page

- The landing page was split into a guide, an axioms page and one page per Chapter 10 section,
  with collapsible item lists; MathJax moved from the retired `cdn.mathjax.org` to jsDelivr.
- Item links on the section pages use absolute URLs, so they resolve on the deployed site.
- Long Lean names in the blueprint PDF wrap instead of overflowing the margin.
