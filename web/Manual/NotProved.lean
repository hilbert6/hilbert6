import VersoManual
import Book.Meta

open Verso.Genre Manual
open Book

#doc (Manual) "Appendix: what the library does not prove" =>

%%%
tag := "not-proved"
file := "What-the-library-does-not-prove"
%%%

The chapters mark, where they arise, the standard facts that the library takes as hypotheses,
mentions in prose without proof, or leaves out. This appendix collects them in one list, so that it
is clear where the library stops. Each item links to the place where it matters. The list
describes the library as it is, and it changes as results are formalised. None of these facts is
assumed silently: where a theorem depends on one, it is a hypothesis of that theorem or, for the
group of the curved-spacetime Axiom 5, part of a definition.

# Operator algebras and spectral theory
%%%
tag := "not-proved-operators"
%%%

* _The existence of pure states._ By the Krein–Milman theorem every C\*-algebra has pure states.
  The library has the compact, convex state space in the weak-\* topology, but not the theorem:
  among the missing pieces, Mathlib has no instance `LocallyConvexSpace ℝ (WeakDual ℂ A)`, which
  its Krein–Milman theorem needs
  ([GNS chapter](The-GNS-construction/#hilbert6-reference-manual--The-GNS-construction--Design--Irreducibility___-purity-and-the-commutant)).
* _A representation is quasi-equivalent to its amplifications._ The proof needs the commutant of
  an amplification,
  $`(\pi(A) \otimes \mathbf{1})' = \pi(A)' \mathbin{\bar\otimes} B(\ell^2(\iota))`, which Mathlib
  does not provide
  ([GNS chapter](The-GNS-construction/#hilbert6-reference-manual--The-GNS-construction--Design--Disjointness___-quasi-equivalence-and-superselection)).
* _The spectral theorem for unbounded normal operators._ The library proves the spectral theorem
  for unbounded self-adjoint and for bounded normal operators; the unbounded normal case is neither
  stated in the blueprint nor proved
  ({ref "unbounded-overview"}[unbounded chapter]).
* _The Kaplansky density theorem._ The von Neumann density theorem is proved; Kaplansky's
  refinement, which would also make the approximants self-adjoint, is not, and the library does
  not need it
  ([Haag–Kastler chapter](Haag-Kastler-axioms-in-Minkowski-spacetime/#hilbert6-reference-manual--The-Haag___Kastler-axioms-in-Minkowski-spacetime--Main-definitions-and-theorems--Representations-and-local-von-Neumann-algebras)).

# Spacetime
%%%
tag := "not-proved-spacetime"
%%%

* _The intersection property of diamonds in a general spacetime._ In the standard theory every
  point in the intersection of two diamonds lies in a diamond inside the intersection, since
  chronological futures are open in the manifold topology. The library proves this for standard
  Minkowski space only; for a general Lorentzian spacetime the basis theorem takes it as the
  hypothesis `hdir`
  ([Spacetime chapter](Spacetime-and-geometry/#hilbert6-reference-manual--Spacetime-and-geometry--Design--Diamonds___-and-when-they-form-a-basis)).
* _The geodesic equation at the endpoints._ A geodesic satisfies
  $`\nabla_{\dot\mu}\dot\mu = 0` at interior parameters by definition; that it holds at the
  endpoints too, by continuity, is not proved
  ([Spacetime chapter](Spacetime-and-geometry/#hilbert6-reference-manual--Spacetime-and-geometry--Design--The-pseudo-Riemannian-layer)).
* _Isometries connected to the identity preserve the time orientation._ So the oriented identity
  component, the group of the curved-spacetime Axiom 5, is the whole identity component. The proof
  needs a Myers–Steenrod-type rigidity theorem, which Mathlib does not provide; the library builds
  orientation preservation into the definition instead
  ([Spacetime chapter](Spacetime-and-geometry/#hilbert6-reference-manual--Spacetime-and-geometry--Design--Symmetries);
  {ref "conventions-implementation"}[conventions chapter]).
* _The isometries of Minkowski space connected to the identity are the proper orthochronous
  Poincaré transformations._ This standard fact, with parity and time reversal in other
  components, is not formalised; the Minkowski axioms use the proper orthochronous group
  `InhomogeneousLorentzGroup` directly
  ([Spacetime chapter](Spacetime-and-geometry/#hilbert6-reference-manual--Spacetime-and-geometry--Main-definitions-and-theorems--The-Lorentz-group-and-isometries)).

# The axioms in Minkowski spacetime
%%%
tag := "not-proved-minkowski"
%%%

* _The quasilocal algebra is unique up to isomorphism._ It is, since injective \*-homomorphisms of
  C\*-algebras are isometric; the library constructs one and states its results for every
  quasilocal algebra, but does not prove uniqueness
  ([Haag–Kastler chapter](Haag-Kastler-axioms-in-Minkowski-spacetime/#hilbert6-reference-manual--The-Haag___Kastler-axioms-in-Minkowski-spacetime--Design--The-quasilocal-algebra-is-constructed)).
* _The Reeh–Schlieder theorem in curved spacetime._ The library proves the Reeh–Schlieder theorem
  in Minkowski spacetime ({ref "reeh-schlieder"}[The Reeh–Schlieder theorem]). In curved spacetime,
  where the axioms carry no spectrum condition, it does not, so the curved Schlieder property takes
  cyclicity as a hypothesis
  ([curved chapter](The-axioms-in-curved-spacetime-and-general-covariance/)).
* _The Bisognano–Wichmann theorem._ For a theory generated by Wightman fields, the modular
  unitary group of a wedge algebra and the vacuum consists of the boosts preserving the wedge, and
  the modular conjugation is the CPT operator composed with a rotation. For general Haag–Kastler
  nets the identification is false. The library proves Borchers' theorem, the action of the wedge
  modular objects on the translations, and, under modular covariance of the right wedge, the
  theorem up to an internal symmetry: $`\Delta_{W_R}^{it} = Z(t)\,U(b(-2\pi t))` with $`Z(t)` a
  unitary that fixes the vacuum and maps every local algebra onto itself
  ({ref "borchers-wedges"}[chapter on Borchers' theorem]), and exact Bisognano–Wichmann,
  $`Z \equiv \mathbf{1}`, for a unique vacuum that is passive for the wedge boosts
  ({ref "passivity-bw"}[chapter on passive states]). It does not prove exact Bisognano–Wichmann
  for the representation of the Poincaré cover generated by the wedge modular groups (Brunetti,
  Guido and Longo, Theorem 2.3), which rests on measurable group cohomology, nor the
  identification of the wedge modular conjugation with the CPT operator composed with a rotation.
* _Passivity implies its second-order form._ The library assumes passivity in the second-order
  form (P), $`\langle A\Omega, KA\Omega\rangle \ge 0` for smooth self-adjoint $`A`. That
  passivity in the sense of Pusz and Woronowicz implies (P), their Theorem 2.1, needs a
  norm-continuous flow and is not formalised ({ref "passivity-bw-design"}[chapter on passive
  states]).
* _The spectrum condition in its joint-spectrum form._ The library states the spectrum condition
  as positive energy along every future-timelike translation. Its equivalence with the textbook
  form, that the joint spectrum of the energy-momentum operators lies in the closed forward cone,
  needs a joint spectral measure for commuting unbounded operators and is not formalised
  ([Haag–Kastler chapter](Haag-Kastler-axioms-in-Minkowski-spacetime/#hilbert6-reference-manual--The-Haag___Kastler-axioms-in-Minkowski-spacetime--Main-definitions-and-theorems--Symmetry-and-states)).
* _Vacuum states of nontrivial nets._ The library defines vacuum states and proves their
  consequences that do not use the spectrum condition, but constructs no vacuum state of a
  nontrivial net
  ([Haag–Kastler chapter](Haag-Kastler-axioms-in-Minkowski-spacetime/#hilbert6-reference-manual--The-Haag___Kastler-axioms-in-Minkowski-spacetime--Main-definitions-and-theorems--Symmetry-and-states)).

# Curved spacetime and general covariance
%%%
tag := "not-proved-curved"
%%%

* _A quasilocal algebra need not exist._ The blueprint argues, with two diamonds in a
  Schwarzschild black hole that lie in no common diamond, that the construction of a quasilocal
  algebra fails in curved spacetime. The argument is informal, and the library does not formalise
  it
  ([curved chapter](The-axioms-in-curved-spacetime-and-general-covariance/#hilbert6-reference-manual--The-axioms-in-curved-spacetime-and-general-covariance--Design--Local-commutativity-without-a-quasilocal-algebra)).
* _The Hartle–Hawking and Bunch–Davies states are KMS states._ The library constructs no net on
  Schwarzschild or de Sitter spacetime. Their Killing-flow regions are not diamonds, so these
  examples motivate the definitions of KMS and ground states for a flow but are not instances of
  them
  ([curved chapter](The-axioms-in-curved-spacetime-and-general-covariance/#hilbert6-reference-manual--The-axioms-in-curved-spacetime-and-general-covariance--Main-definitions-and-theorems--Stabilisers___-covariant-states-and-KMS-states)).
* _The Hawking temperature from local stability._ The library proves that a passive vacuum with a
  unique invariant vector on a Killing-flow-invariant region whose algebra is not finite satisfies
  $`\Delta_W^{it} = V(-\beta t)` for some $`\beta > 0`, and that $`\beta = 2\pi/\kappa` for the
  surface gravity $`\kappa` under an interface hypothesis: the tangent Minkowski theory at a fixed
  point of the flow is a vacuum theory, KMS at $`\beta` for the differential of the flow. It does
  not derive that hypothesis from local stability, which needs scaling algebras in curved
  spacetime, and it defines $`\kappa` through the differential of the flow rather than through a
  Killing vector field on a bifurcate horizon, which needs flows of vector fields
  ({ref "passivity-bw-curved-temperature"}[chapter on passive states]).
* _General covariance beyond diffeomorphisms connected to the identity._ General covariance is
  stated for relabellings by diffeomorphisms of one manifold that are connected to the identity.
  Isometric spacetimes on different manifolds, or related by a diffeomorphism that is not
  connected to the identity, are not required to have equivalent nets: requiring it without
  forcing parity invariance needs an orientation as part of the spacetime data, which the library
  does not have. The locally covariant framework, with isometric embeddings of globally hyperbolic
  spacetimes, is not formalised either
  ([curved chapter](The-axioms-in-curved-spacetime-and-general-covariance/#hilbert6-reference-manual--The-axioms-in-curved-spacetime-and-general-covariance--Design--General-covariance-relates-nets-over-different-spacetimes)).
* _No gauge-invariant observables in every sufficiently small diamond._ The library proves that a
  gauge-invariant observable localised in a diamond $`\mathbf{O}` is a scalar when the closure of
  $`\mathbf{O}` is isotopically small and $`\mathbf{O}` has a completely spacelike partner diamond
  $`\mathbf{D}'` with nonempty interior in the manifold topology, inside a common diamond. It does
  not derive the partner, the common diamond, the interior or the isotopic smallness for every
  small enough diamond, which needs the local causal structure of a Lorentzian manifold: normal and
  causally convex neighbourhoods, and chronological futures that are open in the manifold topology.
  Nor does it prove the theorem under the weakest condition the method allows, that the closure of
  $`\mathbf{O}` can be moved into a spacelike partner, which needs isotopy theory for regions with
  corners in dimension four
  ({ref "curved-no-local-observables-design"}[curved chapter]).
* _Which diamonds can be moved into a spacelike partner._ The library proves that a gauge-invariant
  observable localised in a diamond $`\mathbf{O}` is central in $`R(\mathbf{O})` when $`\mathbf{O}`
  can be moved by a diffeomorphism connected to the identity into a completely spacelike partner,
  that isotopically small diamonds with a partner can, and that diamonds with empty spacelike
  complement cannot. Which other diamonds can be moved is not settled. The counterexample to
  "scalar or localised only in the whole spacetime", a conserved charge in a diamond containing a
  Cauchy slice, is not formalised, since the library constructs no net with a conserved charge; nor
  is the conformal-lifetime criterion for a diamond to contain a Cauchy slice, which needs Cauchy
  surfaces. In closed universes whose conformal lifetime is too short for that, such as the
  radiation-filled closed Friedmann universe and de Sitter spacetime, whether every gauge-invariant
  observable of a diamond is a scalar is open
  ({ref "curved-invariant-location-design"}[curved chapter]).
* _Chronology at a point from the Hausdorff Alexandrov topology._ The corollary that an invariant
  observable with a smallest localisation region is a scalar assumes a point $`p` on no closed
  timelike curve, so that the empty set is a diamond. This follows from the Hausdorff property of
  the Alexandrov topology, a structure field of every spacetime: a closed timelike trip through
  $`p` passes through a point $`q \ne p` with $`p \ll q \ll p`, and every diamond containing $`p`
  then contains $`q`. The derivation needs a timelike trip to be split at an interior point, which
  the library does not provide
  ({ref "curved-invariant-location"}[curved chapter]).

# Quantum mechanics
%%%
tag := "not-proved-qm"
%%%

* _Pure states as density matrices._ Hall's characterisations of pure states as the extreme points
  of the convex set of states and as the density matrices with $`\rho^2 = \rho` are not formalised;
  the library proves that the density matrix of a vector state is $`|\psi\rangle\langle\psi|`
  ({ref "qm-density-matrices"}[quantum mechanics chapter]).
* _Uniqueness of the Gibbs KMS state among all states._ The library proves that the Gibbs state
  $`\operatorname{trace}(e^{-\beta\hat H}A)/Z` is the only density matrix whose state is KMS at
  $`\beta` for the dynamics $`e^{it\hat H} \cdot e^{-it\hat H}`, but not that no singular state of
  $`\mathcal{B}(H)`, one vanishing on the compact operators, is KMS
  ({ref "qm-gibbs"}[quantum mechanics chapter]).
* _Existence of a KMS density matrix forces a trace-class Gibbs operator._ The uniqueness theorem
  assumes that $`e^{-\beta\hat H}` is trace class; the converse, that a density matrix whose state
  is KMS at $`\beta > 0` exists only if $`e^{-\beta\hat H}` is trace class, is not formalised
  ({ref "qm-gibbs"}[quantum mechanics chapter]).
* _Product states._ The product $`\Phi_1 \otimes \Phi_2` of two states, as a state on all of
  $`\mathcal{B}(H_1 \mathbin{\hat\otimes} H_2)`, needs the tensor product $`\rho_1 \otimes \rho_2` of density matrices, which is not defined;
  the theorem on the reduced
  states of a product state takes the product property as a hypothesis
  ([quantum mechanics chapter](The-quantum-mechanics-axioms/#hilbert6-reference-manual--The-quantum-mechanics-axioms--Main-definitions-and-theorems--Reduced-states)).
* _Tensor products of $`L^2` spaces._ Hall's Proposition 19.12,
  $`L^2(X_1) \mathbin{\hat\otimes} L^2(X_2) \cong L^2(X_1 \times X_2)`, which motivates Axiom 9 for
  particles in $`\mathbb{R}^3`, is not formalised. Axiom 9 identifies
  the space of a composite with the tensor product through a unitary that is part of the data, so
  no result depends on it
  ([quantum mechanics chapter](The-quantum-mechanics-axioms/#hilbert6-reference-manual--The-quantum-mechanics-axioms--Design--Axiom-9-is-an-identification___-Axiom-10-a-predicate)).
