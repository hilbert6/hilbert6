import VersoManual
import Book.Meta
import Hilbert6.QM.Hall.DensityMatrix.Composite
import Hilbert6.QM.Hall.DensityMatrix.Consequences
import Hilbert6.QM.Hall.DensityMatrix.Existence
import Hilbert6.QM.Hall.DensityMatrix.Gibbs
import Hilbert6.QM.Hall.DensityMatrix.GibbsUniqueness
import Hilbert6.QM.Hall.DensityMatrix.PartialTrace
import Hilbert6.QM.Hall.DensityMatrix.Uncertainty

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Book
-- Docstring code spans are elaborated in this scope; these namespaces let the names they mention,
-- written relative to the library's namespaces, resolve and link. `Hilbert6` also opens the
-- scoped notation `H₁ ⊗̂ H₂`.
open Hilbert6 Hilbert6.QM.Hall.DensityMatrix Hilbert6.Spectral.Stone Hilbert6.Spectral.Unbounded

#doc (Manual) "The quantum mechanics axioms" =>

%%%
tag := "qm"
file := "The-quantum-mechanics-axioms"
%%%

This chapter describes how the library encodes the axioms of quantum mechanics in the
density-matrix form of Hall's
[_Quantum Theory for Mathematicians_](https://doi.org/10.1007/978-1-4614-7116-5), Sections 19.4
and 19.5, and which of their consequences it proves, among them the uncertainty principle of
Hall's Chapter 12. It corresponds to
[Chapter 11](https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html) of the blueprint:
[Section 11.1][qm-s1] states the axioms, [Section 11.2][qm-s2] derives their consequences,
[Section 11.3][qm-s-unc] proves the uncertainty principle, [Section 11.4][qm-s3] adds composite
systems, Sections 11.5 to 11.7 develop trace-class operators, density matrices and the partial
trace, and Section 11.8 proves that the Gibbs state is a KMS state and the only KMS density
matrix. It builds on the
{ref "unbounded"}[unbounded chapter], whose spectral measure gives the probabilities of the axioms,
and on {ref "stone"}[Stone's theorem], whose unitary group $`e^{itA}` gives their dynamics.

[qm-s1]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#sctn:hall-density-matrix-axioms
[qm-s2]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#sctn:hall-density-matrix-consequences
[qm-s-unc]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#sctn:hall-uncertainty
[qm-s3]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#sctn:hall-composite-systems

# Overview
%%%
tag := "qm-overview"
%%%

As you will recall, a quantum system is described by a separable Hilbert space $`H`, its
observables by self-adjoint operators on $`H`, and its time evolution by a self-adjoint
Hamiltonian $`\hat H`. In the textbook form a state is a unit vector $`\psi`, and a measurement of
$`A` gives an outcome in a Borel set $`E` with probability
$`\langle \psi, \mu^A(E)\psi \rangle`, where $`\mu^A` is the spectral measure of $`A`. A state
that is only partly known, a statistical mixture of vector states, is a _density matrix_: a
positive trace-class operator $`\rho` of trace one, with expectation values
$`A \mapsto \operatorname{trace}(\rho A)`. Hall's Section 19.4 restates the axioms for density
matrices, and identifies the density matrices with the _families of expectation values_ of his
Definition 19.6: the linear functionals $`\Phi` on the bounded operators that are normalised,
positive and continuous along strongly convergent sequences.

The library takes the second description as primary. A state is a family of expectation values
$`\Phi`, and Hall's density-matrix axioms are restated for it, with $`\hbar = 1`:

* _Axiom 6 (the Born rule)._ A measurement of a self-adjoint $`A` in the state $`\Phi` has
  outcome distribution $`\mu^A_\Phi(E) = \Phi(\mu^A(E))`, for every Borel set $`E \subseteq
  \mathbb{R}`.
* _Axiom 7 (collapse)._ After a measurement of $`A` with outcome in $`\Delta`, of positive
  probability, the state is the Lüders state
  $`\Phi'(B) = \Phi(\mu^A(\Delta) B \mu^A(\Delta)) / \Phi(\mu^A(\Delta))`.
* _Axiom 8 (dynamics)._ The state at time $`t` is
  $`\Phi_t(A) = \Phi(e^{it\hat H} A e^{-it\hat H})`, the state form of
  $`\rho(t) = e^{-it\hat H}\rho e^{it\hat H}`.
* _Axiom 2._ Classical observables $`f` are quantized by self-adjoint operators $`\hat f`, and the
  energy by the Hamiltonian.
* _Axioms 9 and 10 (composite systems)._ The Hilbert space of a system composed of two subsystems
  is the Hilbert tensor product $`H_1 \mathbin{\hat\otimes} H_2`; if the subsystems do not
  interact, the Hamiltonian is $`\hat H_1 \otimes I + I \otimes \hat H_2`.

The chapter is formalised in these parts:

* _States._ Families of expectation values; the vector state $`A \mapsto \langle \psi, A\psi
  \rangle` of a unit vector; pure and mixed states; and the compressed states
  $`B \mapsto \Phi(VBV^*)/\Phi(VV^*)`, of which the Lüders state and the evolved state are cases.
* _The measure of a state and an observable._ The probability measure
  $`\nu^A_\Phi(E) = \Phi(\mu^A(E))` on $`\mathbb{R}`, and the identity
  $`\Phi(f(A)) = \int f \, d\nu^A_\Phi` for bounded Borel $`f`.
* _The axioms._ The structure of a Hall density-matrix system, with Axioms 6, 7 and 8 as fields,
  and Axiom 2 as a separate structure over it.
* _Consequences._ The distributions are probability measures; the expectation value of a bounded
  observable $`A` is $`\Phi(A)`; the distribution of a vector state is the scalar spectral measure
  of its vector; Hall's eigenvalue form of Axiom 7; the evolution is a one-parameter group; and
  Hall's equation (19.3) in state form, $`\frac{d}{dt}\Phi_t(A) = \Phi_t(i[\hat H, A])`.
* _Uniqueness and existence._ A system is determined by its Hamiltonian, and every self-adjoint
  operator is the Hamiltonian of a system.
* _The uncertainty principle._ The variance $`\mathrm{Var}_\Phi(A)` of an observable in a state;
  Robertson's inequality $`\mathrm{Var}_\Phi(A)\,\mathrm{Var}_\Phi(B) \ge \frac14|\Phi([A,B])|^2`
  for bounded observables in every state; and for vector states Hall's Theorem 12.4 with the
  domain $`\mathrm{Dom}(AB) \cap \mathrm{Dom}(BA)`, his Corollary 12.5,
  $`\Delta A\,\Delta B \ge \frac12` when $`[A,B]\psi = i\psi`, and his Theorem 12.8, the same bound
  from the exponentiated commutation relation.
* _Trace-class operators and density matrices._ The trace of a non-negative operator and its basis
  independence (Hall's Proposition 19.1), trace-class operators and their trace (Definition 19.2,
  Proposition 19.3), density matrices, the state $`\Phi_\rho(A) = \operatorname{trace}(\rho A)`
  of a density matrix (Proposition 19.8), and the equivalence of states and density matrices
  (Theorem 19.9).
* _The Hilbert tensor product._ $`H_1 \mathbin{\hat\otimes} H_2`, its elementary tensors and
  Hilbert bases, the tensor product $`A \otimes B` of bounded operators, Hall's Lemma 19.14 on
  strong convergence, and Hall's Definition 19.15 of $`A \otimes I + I \otimes B` as a generator.
* _Composite systems._ Axioms 9 and 10, the reduced states
  $`\Phi^{(1)}(A) = \Phi(A \otimes I)` and $`\Phi^{(2)}(B) = \Phi(I \otimes B)` (Hall's
  Theorem 19.13 in state form, with his basis formulas (19.6) and (19.7)), and the reduced
  dynamics of a non-interacting composite: each subsystem evolves by its own Hamiltonian.
* _The partial trace._ The partial traces $`\rho^{(1)}` and $`\rho^{(2)}` of a density matrix on a
  composite, Hall's Theorem 19.13 in density-matrix form, and his formulas (19.6) and (19.7).
* _Gibbs states._ For $`e^{-\beta\hat H}` trace class, an orthonormal eigenbasis of $`\hat H`, the
  Gibbs state $`\operatorname{trace}(e^{-\beta\hat H}A)/Z`, and the theorem that it is a KMS state
  at inverse temperature $`\beta` for the dynamics $`e^{it\hat H} \cdot e^{-it\hat H}`, and
  that no other density matrix is.

Every statement of the chapter is proved in Lean, with no `sorry`. The setting assumes $`H`
complete and separable, as Hall does; the tensor-product constructions assume completeness only.
The declarations are in the namespace `Hilbert6.QM.Hall.DensityMatrix`, the trace, trace-class
operators and density matrices in `Hilbert6`, the Hilbert tensor product in `Hilbert6.HilbertTensor`, and Hall's Definition 19.15 in `Hilbert6.Spectral.Stone`, beside
the rest of Stone's theorem.

# Design
%%%
tag := "qm-design"
%%%

The units, $`\hbar = 1`, and the sign convention $`U(t) = e^{itA}` for the unitary group of a
generator are those of the {ref "conventions-signs"}[conventions chapter]. The conventions of the
{ref "unbounded-design"}[unbounded chapter] carry over: an unbounded operator is a partial linear
map `H →ₗ.[ℂ] H`, equality of operators includes equality of domains, and self-adjointness is
Mathlib's `IsSelfAdjoint`.

## States are families of expectation values

A family of expectation values needs only the bounded operators; a density matrix needs the
trace-class operators and the trace, which Mathlib does not have and the library develops in
Section 11.5. The library states the axioms for $`\Phi`, and Hall's Proposition 19.8 and
Theorem 19.9, which identify each family of expectation values with a unique density matrix
through $`\Phi(A) = \operatorname{trace}(\rho A)`, are proved as an equivalence
({ref "qm-density-matrices"}[below]). Every result of Hall's Section 19.4 that is stated for
$`\rho` is stated for $`\Phi`, and reads as Hall's under that identification.

`ExpectationFamily H` has a linear functional on `H →L[ℂ] H` and three conditions, Hall's (1),
(3) and (4). Positivity is `0 ≤ A → 0 ≤ Φ A`, in the Loewner order on operators and the order of
`ComplexOrder` on $`\mathbb{C}`, in which $`0 \le z` means that $`z` is real and non-negative.
Hall's condition (2), that $`\Phi(A)` is real for self-adjoint $`A`, follows
({apiDocs Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily.apply_isSelfAdjoint}[`ExpectationFamily.apply_isSelfAdjoint`]).
Condition (4) is Hall's, word for word: if $`A_n\psi \to A\psi` for every $`\psi`, then
$`\Phi(A_n) \to \Phi(A)`. It is sequential, and is weaker than continuity in the strong operator
topology.
A state is applied as a function, `Φ A`, and two states are equal when their values are
({apiDocs Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily.ext}[`ExpectationFamily.ext`]), so
every identity of states in the chapter is proved operator by operator.

A state is _pure_ when it is the vector state of a unit vector, Hall's Definition 19.11 in the
form that needs no density matrices. His other characterisations, as the extreme points of the
convex set of states and as the density matrices with $`\rho^2 = \rho`, are not formalised.

## The axioms are fields with equations

{apiDocs Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix}[`HallDensityMatrix H`] is a structure,
as the Haag–Kastler axioms are in the {ref "conventions-axioms"}[axiom structures]. Its first two
fields are a Hamiltonian and the proof that it is self-adjoint. Each of Axioms 6, 7 and 8 then
contributes two fields: the data the axiom speaks of (`distribution`, `collapse`, `evolution`) and
an equation that fixes it (`distribution_apply`, `collapse_apply`, `evolution_apply`). The data
are functions, so the axioms are stated for every state and every observable at once, and the
equations determine them from the Hamiltonian; the uniqueness theorem below makes this precise.

What the axioms say about measurement, that $`\mu^A_\Phi(E)` is the probability that a
measurement of $`A` gives a value in $`E`, is the physical reading of the `distribution` field and
is not itself formalised. The distribution is a `Measure ℝ`, with values in $`[0, \infty]`, and its
equation sends the real number $`\mathrm{Re}\,\Phi(\mu^A(E))` there with `ENNReal.ofReal`; that
the result is a probability measure is a theorem.

A self-adjoint operator is passed as two arguments, `A : H →ₗ.[ℂ] H` and
`hA : IsSelfAdjoint A`, because the spectral measure `spectralMeasure hA` of the
{ref "unbounded"}[unbounded chapter] needs the proof. The same holds for the unitary group
`expUnitary hA t` of {ref "stone"}[Stone's theorem], which Axiom 8 uses for $`e^{it\hat H}`.

## Collapse is extended to Borel outcome sets

Hall states Axiom 7 for an eigenvalue $`\lambda` of an operator with point spectrum: after a
measurement with outcome $`\lambda`, the state is the normalised projection onto the eigenspace.
An observable with continuous spectrum has no eigenvalues, and a measurement of it with outcome in
a set $`\Delta` should still have a post-measurement state. The library states the axiom for every
Borel set $`\Delta` of positive probability, with the Lüders state
$`\Phi(\mu^A(\Delta) B \mu^A(\Delta)) / \Phi(\mu^A(\Delta))` of the spectral projection
$`\mu^A(\Delta)`. The docstring of `collapse_apply` records this as an extension of Hall's axiom.
Hall's form is a corollary
({apiDocs Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.collapse_singleton}[`HallDensityMatrix.collapse_singleton`]),
in which the hypothesis that $`\lambda` is an eigenvalue becomes a conclusion: an outcome of
positive probability is an eigenvalue, because $`\mu^A(\{\lambda\})` is the projection onto the
$`\lambda`-eigenspace.

## Axiom 2 is a separate structure

Axiom 2 assigns to each classical observable $`f` a self-adjoint operator $`\hat f`. Nothing in
Axioms 6, 7 and 8 depends on how operators are labelled by classical observables, so the axiom is
the structure
{apiDocs Hilbert6.QM.Hall.DensityMatrix.HallObservableCorrespondence}[`HallObservableCorrespondence S`],
over a fixed system `S`, rather than a field of `HallDensityMatrix`. It has a type of labels, the
quantization map, and a label for the energy, which is quantized by the Hamiltonian of `S`,
domains included. It does not say which operator quantizes which classical observable: that is
the subject of quantization, not of the axioms.

## The Hilbert tensor product is a completion

Mathlib has the algebraic tensor product `H₁ ⊗[ℂ] H₂` of inner product spaces, with its inner
product, but not its completion as a named object. The library defines
{apiDocs Hilbert6.HilbertTensor}[`HilbertTensor H₁ H₂`], written `H₁ ⊗̂ H₂` after
`open scoped Hilbert6`, as Mathlib's `UniformSpace.Completion` of the algebraic tensor product,
so that it is a Hilbert space with no further work (Hall's Appendix A.4.5). It is an `abbrev`,
and the instances of the completion apply to it directly. The elementary tensor $`\varphi \otimes
\psi` is `HilbertTensor.tmul φ ψ`; the span of the elementary tensors is dense, so two bounded
operators that agree on them are equal
({apiDocs Hilbert6.HilbertTensor.ext_tmul}[`HilbertTensor.ext_tmul`]), which is how most
identities of the section are proved. Products of Hilbert bases are Hilbert bases
({apiDocs Hilbert6.HilbertTensor.hilbertBasis}[`HilbertTensor.hilbertBasis`]), and the product of
separable spaces is separable, so a composite system again satisfies the standing hypotheses.

For bounded $`A` and $`B`, Mathlib's `TensorProduct.mapL A B` is bounded with norm at most
$`\|A\|\|B\|`, hence uniformly continuous, and
{apiDocs Hilbert6.HilbertTensor.map}[`HilbertTensor.map A B`] is its extension to the completion.
Hall's $`A \otimes I` and $`I \otimes B` are `map A 1` and `map 1 B`. A unitary is a linear
isometry equivalence, as everywhere in the library, so the tensor product of two of them,
{apiDocs Hilbert6.HilbertTensor.mapLIE}[`HilbertTensor.mapLIE`], is built from `map` and the proof
that `map U V` is unitary.

## A ⊗ I + I ⊗ B is a generator, not a sum

For unbounded self-adjoint $`A` and $`B`, the sum $`A \otimes I + I \otimes B` cannot be formed
directly: neither summand is defined yet, and a sum of unbounded operators need not be
self-adjoint. Hall's Definition 19.15 defines it instead as the generator of the strongly
continuous one-parameter unitary group $`t \mapsto e^{itA} \otimes e^{itB}`. The library follows
him:
{apiDocs Hilbert6.Spectral.Stone.tensorSum}[`tensorSum hA hB`] is the
{apiDocs Hilbert6.Spectral.Stone.generator}[`generator`] of
{apiDocs Hilbert6.Spectral.Stone.tensorExpGroup}[`tensorExpGroup hA hB`]. Stone's theorem makes it
self-adjoint and densely defined, with $`e^{it(A \otimes I + I \otimes B)} = e^{itA} \otimes
e^{itB}`. On elementary tensors of the domains it acts as $`A\psi \otimes \chi + \psi \otimes
B\chi`, which is the formula that motivates the name. The name is a name: the operator is not
defined as a sum.

## Axiom 9 is an identification, Axiom 10 a predicate

"The Hilbert space of the composite system is $`H_1 \mathbin{\hat\otimes} H_2`" is a statement
about a type, and a structure cannot have a field asserting that two types are equal. The library
gives the composite its own separable Hilbert space $`K` and makes Axiom 9 a field of data:
{apiDocs Hilbert6.QM.Hall.DensityMatrix.HallComposite}[`HallComposite S₁ S₂ K`] has a system on
$`K` and a linear isometric equivalence `iso : K ≃ₗᵢ[ℂ] H₁ ⊗̂ H₂`. A space that is a tensor
product only up to a unitary, such as $`L^2(\mathbb{R}^6) \cong L^2(\mathbb{R}^3)
\mathbin{\hat\otimes} L^2(\mathbb{R}^3)` (Hall's Proposition 19.12), is covered by choosing the
unitary. The subsystems `S₁` and `S₂` are parameters: the structure relates them to the composite
through nothing but Axiom 9.

Axiom 10 is not a field. Hall allows interacting composites, with
$`\hat H = \hat H_1 \otimes I + I \otimes \hat H_2 + \hat H_{\mathrm{int}}`, and a field would
make every composite non-interacting. It is the predicate
{apiDocs Hilbert6.QM.Hall.DensityMatrix.HallComposite.IsNoninteracting}[`HallComposite.IsNoninteracting`],
a structure with one field: the Hamiltonian of the composite is the generator of the group
$`t \mapsto W^{-1}(e^{it\hat H_1} \otimes e^{it\hat H_2})W`, that is, Hall's
$`\hat H_1 \otimes I + I \otimes \hat H_2` carried to $`K` by `iso`, here $`W`. Since equality of
operators includes domains, the predicate holds exactly when the two evolution groups agree
({apiDocs Hilbert6.QM.Hall.DensityMatrix.HallComposite.isNoninteracting_iff}[`HallComposite.isNoninteracting_iff`]).

## The variance is the variance of the distribution

Hall defines the uncertainty only for vector states (his Definition 12.2,
$`(\Delta_\psi A)^2 = \|(A - \langle A\rangle_\psi)\psi\|^2`). The library defines it for every state
as the variance of the outcome distribution of Axiom 6, Mathlib's
`ProbabilityTheory.variance` of $`\mu^A_\Phi`, so that the uncertainty principle is a statement
about measurement statistics; for a vector state it reduces to Hall's definition
({apiDocs Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.variance_vectorState}[`HallDensityMatrix.variance_vectorState`]).
Mathlib's variance is $`0` when the outcome has no finite second moment, so every result that
concludes something about a variance assumes a finite one: $`\psi \in \mathrm{Dom}(A)` for a vector
state, or $`A` bounded. The inequalities are proved first for symmetric operators, in Hall's
generality, and then in state form for self-adjoint ones, which is what Axiom 6 needs. The domain
$`\mathrm{Dom}(AB) \cap \mathrm{Dom}(BA)` of the commutator is a predicate on the vector, not a
product of unbounded operators:

{docstring Hilbert6.QM.Hall.DensityMatrix.MemCommutatorDomain}

## The trace is a sum over a fixed Hilbert basis

The trace of a non-negative operator is defined as the sum $`\sum_j \langle e_j, A e_j\rangle` over
one Hilbert basis chosen once, `traceBasis H`, and Hall's Proposition 19.1 shows that every other
basis gives the same value; the choice is invisible to the results. A general operator is trace
class when $`|A| = \sqrt{A^*A}` has finite trace, Hall's Definition 19.2, with Mathlib's
`ContinuousLinearMap.abs`. Hilbert–Schmidt operators appear only in lemmas. A density matrix is a
structure, an operator with a positivity proof and trace one, and Theorem 19.9 is an equivalence of
types. The density matrix of a state is chosen from an existence lemma; it is unique, so the choice
does not matter. Hall's Hilbert spaces are separable, and the library proves what Mathlib lacks:
every orthonormal family in a separable space is countable
({apiDocs Hilbert6.countable_of_orthonormal}[`countable_of_orthonormal`]), so no statement needs a
countable Hilbert basis.

## Reduced states replace the partial trace

Hall's Theorem 19.13 gives, for a density matrix $`\rho` on $`H_1 \mathbin{\hat\otimes} H_2`, the
reduced density matrix $`\rho^{(1)}` with $`\operatorname{trace}(\rho^{(1)}A) =
\operatorname{trace}(\rho(A \otimes I))`, the partial trace of $`\rho`. For a family of
expectation values the same object is a composition: $`\Phi^{(1)}(A) = \Phi(A \otimes I)`. That
it is again a family of expectation values uses three facts about $`A \otimes I`: it is linear in
$`A`, it is non-negative when $`A` is, and it converges strongly when $`A` does (Hall's
Lemma 19.14, {apiDocs Hilbert6.HilbertTensor.tendsto_map_one}[`HilbertTensor.tendsto_map_one`]).
Uniqueness, which for density matrices is the content of the theorem, is immediate, since a state
is determined by its values. The density-matrix form, the partial trace $`\rho^{(1)}` with
$`\operatorname{trace}(\rho^{(1)}A) = \operatorname{trace}(\rho(A \otimes I))`, is
`Hilbert6.DensityMatrix.eq_partialTrace₁_iff`, built on trace-class operators and Hall's
Theorem 19.9.

The states of the subsystems of a composite on $`K` are the reduced states of the transport
$`\Phi^W(T) = \Phi(W^{-1}TW)` of its state to $`H_1 \mathbin{\hat\otimes} H_2`
({apiDocs Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily.transport}[`ExpectationFamily.transport`]).

# Main definitions and theorems
%%%
tag := "qm-main"
%%%

Definitions are shown with their docstrings, which give the mathematics and the blueprint entry;
theorems with their statements, as Lean prints them, and a line or two of explanation. Each
subsection opens with the blueprint entries it covers. In the printed statements, `H →L[ℂ] H` is
the type of bounded operators, `H →ₗ.[ℂ] H` that of unbounded operators, `H ≃ₗᵢ[ℂ] H` that of
unitaries, and `↑` is a coercion. Names are relative to the opened namespaces: `ExpectationFamily`,
`HallDensityMatrix` and `HallComposite` are in `Hilbert6.QM.Hall.DensityMatrix`, and `expUnitary`,
`tensorExpGroup` and `tensorSum` in `Hilbert6.Spectral.Stone`. For the declarations not shown here,
see the
[API documentation](https://hilbert6.org/docs/Hilbert6/QM/Hall/DensityMatrix/Axioms.html)
and the files listed at the end of the chapter.

## States

Blueprint: [def:hall-19.6][qm-196], [lmm:hall-19.6-real][qm-196r],
[lmm:hall-19.6-projection][qm-196p], [def:hall-vector-state][qm-vs], [prpstn:hall-19.10][qm-1910],
[lmm:vector-state-phase][qm-vsp], [def:hall-19.11][qm-1911],
[lmm:conjugation-positive-continuous][qm-cpc], [lmm:compressed-expectation-family][qm-cef].

{docstring Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily}

The vector state of a unit vector $`\psi` is
{apiDocs Hilbert6.QM.Hall.DensityMatrix.vectorState}[`vectorState ψ hψ`], with values
$`\langle \psi, A\psi \rangle` (Hall's Proposition 19.10), and unit vectors that differ by a phase
give the same state
({apiDocs Hilbert6.QM.Hall.DensityMatrix.vectorState_exp_smul}[`vectorState_exp_smul`]). Pure and
mixed states are
{apiDocs Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily.IsPure}[`ExpectationFamily.IsPure`] and
{apiDocs Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily.IsMixed}[`ExpectationFamily.IsMixed`].
For a bounded $`V` with $`\mathrm{Re}\,\Phi(VV^*) > 0`, the compressed state
$`B \mapsto \Phi(VBV^*)/\Phi(VV^*)` is
{apiDocs Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily.compress}[`ExpectationFamily.compress`];
the Lüders state of a projection
({apiDocs Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily.luders}[`ExpectationFamily.luders`]) and
the state conjugated by a unitary
({apiDocs Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily.conjugate}[`ExpectationFamily.conjugate`])
are its two cases.

[qm-196]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#def:hall-19.6
[qm-196r]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:hall-19.6-real
[qm-196p]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:hall-19.6-projection
[qm-vs]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#def:hall-vector-state
[qm-1910]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#prpstn:hall-19.10
[qm-vsp]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:vector-state-phase
[qm-1911]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#def:hall-19.11
[qm-cpc]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:conjugation-positive-continuous
[qm-cef]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:compressed-expectation-family

## The axioms

Blueprint: [lmm:spectral-state-countably-additive][qm-sca], [lmm:spectral-state-measure][qm-ssm],
[lmm:spectral-state-measure-probability][qm-ssp], [lmm:spectral-state-measure-pos][qm-sspos],
[def:hall-axiom-6][qm-a6], [def:hall-axiom-7][qm-a7], [def:hall-axiom-8][qm-a8],
[def:hall-density-matrix][qm-hdm], [def:hall-axiom-2][qm-a2].

{docstring Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix}

{docstring Hilbert6.QM.Hall.DensityMatrix.HallObservableCorrespondence}

The measure $`\nu^A_\Phi(E) = \mathrm{Re}\,\Phi(\mu^A(E))` that Axiom 6 asserts to be the
distribution is
{apiDocs Hilbert6.QM.Hall.DensityMatrix.spectralStateMeasure}[`spectralStateMeasure Φ hA`]. It is
a measure because a state is countably additive on spectral projections
({apiDocs Hilbert6.QM.Hall.DensityMatrix.hasSum_re_apply_spectralMeasure}[`hasSum_re_apply_spectralMeasure`]),
by condition (4), and a probability measure because $`\mu^A(\mathbb{R}) = \mathbf{1}`.

[qm-sca]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:spectral-state-countably-additive
[qm-ssm]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:spectral-state-measure
[qm-ssp]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:spectral-state-measure-probability
[qm-sspos]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:spectral-state-measure-pos
[qm-a6]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#def:hall-axiom-6
[qm-a7]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#def:hall-axiom-7
[qm-a8]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#def:hall-axiom-8
[qm-hdm]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#def:hall-density-matrix
[qm-a2]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#def:hall-axiom-2

## Distributions and expectation values

Blueprint: [lmm:hall-distribution-eq][qm-de], [thrm:distribution-probability-measure][qm-dpm],
[def:hall-expectation][qm-he], [lmm:state-bounded-integral][qm-sbi],
[lmm:hall-expectation-bounded][qm-heb], [lmm:hall-vector-state-distribution][qm-vsd].

The distribution of every system is the measure of the state, whatever the system:

```lean (name := checkDistEq)
open Hilbert6 QM Hall DensityMatrix in
#check HallDensityMatrix.distribution_eq
```

```leanOutput checkDistEq
Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.distribution_eq.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (S : HallDensityMatrix H)
  (Φ : ExpectationFamily H) (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) : S.distribution Φ A hA = spectralStateMeasure Φ hA
```

So it is a probability measure
({apiDocs Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.isProbabilityMeasure_distribution}[`HallDensityMatrix.isProbabilityMeasure_distribution`]).
The expectation value of $`A` in $`\Phi`, Hall's $`\int \lambda \, d\mu^A_\Phi(\lambda)`, is
{apiDocs Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.expectation}[`HallDensityMatrix.expectation`],
defined when the identity is integrable
({apiDocs Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.HasFiniteExpectation}[`HallDensityMatrix.HasFiniteExpectation`]).
For a bounded self-adjoint $`A` it is always defined and equals $`\Phi(A)`
({apiDocs Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.expectation_toPMap}[`HallDensityMatrix.expectation_toPMap`]),
which is why a family of expectation values deserves its name. The proof goes through
$`\Phi(f(A)) = \int f \, d\nu^A_\Phi` for bounded Borel $`f`
({apiDocs Hilbert6.QM.Hall.DensityMatrix.apply_integral_spectralMeasure}[`apply_integral_spectralMeasure`]).
For a vector state, the distribution is the scalar spectral measure
$`E \mapsto \langle \psi, \mu^A(E)\psi \rangle` of the textbook Born rule
({apiDocs Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.distribution_vectorState}[`HallDensityMatrix.distribution_vectorState`]).

[qm-de]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:hall-distribution-eq
[qm-dpm]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#thrm:distribution-probability-measure
[qm-he]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#def:hall-expectation
[qm-sbi]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:state-bounded-integral
[qm-heb]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:hall-expectation-bounded
[qm-vsd]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:hall-vector-state-distribution

## Collapse

Blueprint: [lmm:luders-expectation-family][qm-lef], [def:eigenvalue-projection][qm-ep],
[lmm:spectral-projection-range-eigenspace][qm-pre], [lmm:eigenvalue-spectral-projection][qm-esp],
[lmm:hall-collapse-eq][qm-ce], [crllr:hall-axiom-7][qm-c7].

The post-measurement state of every system is the Lüders state
({apiDocs Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.collapse_eq}[`HallDensityMatrix.collapse_eq`]).
Hall's Axiom 7, for a single outcome $`c`:

```lean (name := checkCollapse)
open Hilbert6 QM Hall DensityMatrix in
#check HallDensityMatrix.collapse_singleton
```

```leanOutput checkCollapse
Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.collapse_singleton.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (S : HallDensityMatrix H)
  (Φ : ExpectationFamily H) {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {c : ℝ} (hpos : 0 < (S.distribution Φ A hA) {c}) :
  (∃ ψ, ψ ≠ 0 ∧ ∃ (h : ψ ∈ A.domain), ↑A ⟨ψ, h⟩ = ↑c • ψ) ∧
    0 < Φ (eigenvalueProjection hA c) ∧
      ∀ (B : H →L[ℂ] H),
        (S.collapse Φ A hA {c} ⋯ hpos) B =
          Φ (eigenvalueProjection hA c ∘SL B ∘SL eigenvalueProjection hA c) / Φ (eigenvalueProjection hA c)
```

If the outcome $`c` has positive probability, then $`c` is an eigenvalue of $`A`,
$`\Phi(P_c)` is positive, and the state after the measurement is
$`\Phi(P_c B P_c)/\Phi(P_c)`, with
{apiDocs Hilbert6.QM.Hall.DensityMatrix.eigenvalueProjection}[`eigenvalueProjection hA c`] the
projection $`P_c = \mu^A(\{c\})` onto the $`c`-eigenspace
({apiDocs Hilbert6.QM.Hall.DensityMatrix.range_eigenvalueProjection}[`range_eigenvalueProjection`]).
The `⋯` is the proof that $`\{c\}` is measurable.

[qm-lef]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:luders-expectation-family
[qm-ep]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#def:eigenvalue-projection
[qm-pre]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:spectral-projection-range-eigenspace
[qm-esp]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:eigenvalue-spectral-projection
[qm-ce]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:hall-collapse-eq
[qm-c7]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#crllr:hall-axiom-7

## Dynamics

Blueprint: [lmm:conjugated-expectation-family][qm-cjf], [lmm:hall-unitary-adjoint][qm-hua],
[lmm:hall-evolution-eq][qm-hee], [thrm:hall-evolution-group][qm-heg],
[lmm:heisenberg-quotient-on-domain][qm-hqd], [lmm:heisenberg-orbit-derivative][qm-hod],
[lmm:heisenberg-quotient-bound][qm-hqb], [lmm:heisenberg-quotient-strong][qm-hqs],
[thrm:hall-19.3-state-form][qm-193].

The evolved state is the state conjugated by $`e^{it\hat H}`
({apiDocs Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.evolution_eq}[`HallDensityMatrix.evolution_eq`]),
and the evolution is a one-parameter group:
$`\Phi_0 = \Phi`
({apiDocs Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.evolution_zero}[`HallDensityMatrix.evolution_zero`])
and $`(\Phi_s)_t = \Phi_{s+t}`
({apiDocs Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.evolution_evolution}[`HallDensityMatrix.evolution_evolution`]).
Hall's equation (19.3), $`d\rho/dt = -(1/i)[\rho, \hat H]`, in state form:

```lean (name := checkDeriv)
open Hilbert6 QM Hall DensityMatrix in
#check HallDensityMatrix.hasDerivAt_evolution_apply
```

```leanOutput checkDeriv
Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.hasDerivAt_evolution_apply.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (S : HallDensityMatrix H)
  {A C : H →L[ℂ] H} (hAC : CommutatorHypothesis S.hamiltonian A C) (Φ : ExpectationFamily H) (t : ℝ) :
  HasDerivAt (fun t => (S.evolution t Φ) A) ((S.evolution t Φ) C) t
```

{apiDocs Hilbert6.QM.Hall.DensityMatrix.CommutatorHypothesis}[`CommutatorHypothesis Ĥ A C`] says
that $`A` maps $`\mathrm{Dom}(\hat H)` into itself and that $`i[\hat H, A]`, defined on
$`\mathrm{Dom}(\hat H)`, extends to the bounded operator $`C`. Then
$`\frac{d}{dt}\Phi_t(A) = \Phi_t(C)`. For unbounded $`\hat H` the commutator is not a bounded
operator in general, and the hypothesis is what makes the right-hand side meaningful. The proof
differentiates $`e^{ih\hat H}Ae^{-ih\hat H}` at $`h = 0` on $`\mathrm{Dom}(\hat H)`, bounds the
difference quotients uniformly, and passes to the limit in $`\Phi` with condition (4).

[qm-cjf]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:conjugated-expectation-family
[qm-hua]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:hall-unitary-adjoint
[qm-hee]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:hall-evolution-eq
[qm-heg]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#thrm:hall-evolution-group
[qm-hqd]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:heisenberg-quotient-on-domain
[qm-hod]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:heisenberg-orbit-derivative
[qm-hqb]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:heisenberg-quotient-bound
[qm-hqs]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:heisenberg-quotient-strong
[qm-193]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#thrm:hall-19.3-state-form

## Uniqueness and existence

Blueprint: [def:hall-canonical-fields][qm-cf], [lmm:hall-canonical-fields-axioms][qm-cfa],
[thrm:hall-density-matrix-ext][qm-ext], [thrm:nonempty-hall-density-matrix][qm-ne].

A system is determined by its Hamiltonian:

```lean (name := checkExt)
open Hilbert6 QM Hall DensityMatrix in
#check HallDensityMatrix.ext
```

```leanOutput checkExt
Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.ext.{u_1} {H : Type u_1} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {S S' : HallDensityMatrix H}
  (h : S.hamiltonian = S'.hamiltonian) : S = S'
```

and every self-adjoint operator is the Hamiltonian of a system:

```lean (name := checkExists)
open Hilbert6 QM Hall DensityMatrix in
#check HallDensityMatrix.exists_hamiltonian_eq
```

```leanOutput checkExists
Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.exists_hamiltonian_eq.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {Hm : H →ₗ.[ℂ] H}
  (hH : IsSelfAdjoint Hm) : ∃ S, S.hamiltonian = Hm
```

So $`S \mapsto` `S.hamiltonian` is a bijection from the Hall density-matrix systems on $`H` onto
the self-adjoint operators on $`H`, and the axioms are consistent. The system of a Hamiltonian is
{apiDocs Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.canonical}[`HallDensityMatrix.canonical`],
built from the measure of the state, the Lüders state and the conjugated state.

[qm-cf]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#def:hall-canonical-fields
[qm-cfa]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:hall-canonical-fields-axioms
[qm-ext]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#thrm:hall-density-matrix-ext
[qm-ne]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#thrm:nonempty-hall-density-matrix

## The uncertainty principle
%%%
tag := "qm-uncertainty"
%%%

Blueprint: [Section 11.3][qm-s-unc].

{docstring Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.variance}

For bounded observables the uncertainty principle holds in every state. Its proof is the
Cauchy–Schwarz inequality for the positive functional $`\Phi`, applied to $`A` and $`B` shifted by
their expectation values; the docstring records, in an `**Extension:**` line, that Hall states it
for vector states only.

```lean (name := checkUncBounded)
open Hilbert6 QM Hall DensityMatrix in
#check HallDensityMatrix.uncertainty_bounded
```

```leanOutput checkUncBounded
Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.uncertainty_bounded.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (S : HallDensityMatrix H)
  (Φ : ExpectationFamily H) {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
  1 / 4 * ‖Φ (A * B - B * A)‖ ^ 2 ≤ S.variance Φ ((↑A).toPMap ⊤) ⋯ * S.variance Φ ((↑B).toPMap ⊤) ⋯ ∧
    1 / 2 * ‖Φ (A * B - B * A)‖ ≤ S.uncertainty Φ ((↑A).toPMap ⊤) ⋯ * S.uncertainty Φ ((↑B).toPMap ⊤) ⋯
```

For unbounded observables, Hall's Theorem 12.4 holds for vector states on the domain of the
commutator, and his Theorem 12.8 replaces the commutator by the exponentiated relation
$`Ae^{iaB}\psi = e^{iaB}A\psi - a\,e^{iaB}\psi`, which the position and momentum operators satisfy.
Hall leaves the proof of Theorem 12.8 as an exercise; the library differentiates the relation at
$`a = 0` with the generator of $`e^{iaB}`, which gives
$`\langle A\psi, B\psi\rangle - \langle B\psi, A\psi\rangle = i\|\psi\|^2`, and concludes with
Robertson's inequality.

```lean (name := checkUnc128)
open Hilbert6 QM Hall DensityMatrix in
#check HallDensityMatrix.uncertainty_mul_uncertainty_ge_of_semiexponentiated
```

```leanOutput checkUnc128
Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.uncertainty_mul_uncertainty_ge_of_semiexponentiated.{u_1}
  {H : Type u_1} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  (S : HallDensityMatrix H) {A B : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
  (hcov :
    ∀ (a : ℝ) (φ : H) (hφ : φ ∈ A.domain),
      ∃ (h : (expUnitary hB a) φ ∈ A.domain),
        ↑A ⟨(expUnitary hB a) φ, h⟩ = (expUnitary hB a) (↑A ⟨φ, hφ⟩) - ↑a • (expUnitary hB a) φ)
  {ψ : H} (hψ1 : ‖ψ‖ = 1) (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) :
  1 / 2 ≤ S.uncertainty (vectorState ψ hψ1) A hA * S.uncertainty (vectorState ψ hψ1) B hB
```

Theorem 12.4 is
{apiDocs Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.variance_mul_variance_vectorState_ge}[`HallDensityMatrix.variance_mul_variance_vectorState_ge`],
Corollary 12.5 is
{apiDocs Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.uncertainty_mul_uncertainty_vectorState_ge_of_commutator}[`HallDensityMatrix.uncertainty_mul_uncertainty_vectorState_ge_of_commutator`],
and zero uncertainty characterises eigenvectors (Hall's Proposition 12.3,
{apiDocs Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.uncertainty_vectorState_eq_zero_iff}[`HallDensityMatrix.uncertainty_vectorState_eq_zero_iff`]).
Hall's Theorem 12.7 for the position and momentum operators on $`L^2(\mathbb{R})`, and the
Gaussian states of minimal uncertainty, need the Schrödinger representation, which the library does
not have.

## The Hilbert tensor product

Blueprint: [def:hilbert-tensor][qm-ht], [lmm:hilbert-tensor-tmul][qm-htt],
[lmm:hilbert-tensor-dense-span][qm-htd], [lmm:hilbert-tensor-separable][qm-hts],
[lmm:hilbert-tensor-hilbert-basis][qm-htb], [def:hilbert-tensor-map][qm-htm],
[lmm:hilbert-tensor-map-adjoint][qm-htma], [lmm:hilbert-tensor-map-nonneg][qm-htmn],
[def:hilbert-tensor-map-lie][qm-html], [lmm:hall-19.14][qm-1914].

{docstring Hilbert6.HilbertTensor}

{docstring Hilbert6.HilbertTensor.map}

On elementary tensors $`(A \otimes B)(\varphi \otimes \psi) = A\varphi \otimes B\psi`
({apiDocs Hilbert6.HilbertTensor.map_tmul}[`HilbertTensor.map_tmul`]). The map is multiplicative
({apiDocs Hilbert6.HilbertTensor.map_mul_map}[`HilbertTensor.map_mul_map`]), respects adjoints
({apiDocs Hilbert6.HilbertTensor.adjoint_map}[`HilbertTensor.adjoint_map`]), and sends a
non-negative $`A` to a non-negative $`A \otimes I`
({apiDocs Hilbert6.HilbertTensor.map_one_nonneg}[`HilbertTensor.map_one_nonneg`]). Hall's
Lemma 19.14:

```lean (name := checkLemma1914)
open Hilbert6 HilbertTensor in
#check tendsto_map_one
```

```leanOutput checkLemma1914
Hilbert6.HilbertTensor.tendsto_map_one.{u_1, u_2} {H₁ : Type u_1} {H₂ : Type u_2} [NormedAddCommGroup H₁]
  [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₁] {A : ℕ → H₁ →L[ℂ] H₁}
  {A₀ : H₁ →L[ℂ] H₁} (h : ∀ (φ : H₁), Filter.Tendsto (fun n => (A n) φ) Filter.atTop (nhds (A₀ φ))) (χ : H₁ ⊗̂ H₂) :
  Filter.Tendsto (fun n => (map (A n) 1) χ) Filter.atTop (nhds ((map A₀ 1) χ))
```

The proof bounds $`\|A_n\|` uniformly, by the Banach–Steinhaus theorem, and then extends the
convergence from the elementary tensors to their dense span. The same holds for $`I \otimes B_n`
({apiDocs Hilbert6.HilbertTensor.tendsto_one_map}[`HilbertTensor.tendsto_one_map`]).

[qm-ht]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#def:hilbert-tensor
[qm-htt]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:hilbert-tensor-tmul
[qm-htd]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:hilbert-tensor-dense-span
[qm-hts]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:hilbert-tensor-separable
[qm-htb]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:hilbert-tensor-hilbert-basis
[qm-htm]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#def:hilbert-tensor-map
[qm-htma]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:hilbert-tensor-map-adjoint
[qm-htmn]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:hilbert-tensor-map-nonneg
[qm-html]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#def:hilbert-tensor-map-lie
[qm-1914]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:hall-19.14

## The operator A ⊗ I + I ⊗ B

Blueprint: [def:tensor-exp-group][qm-teg], [lmm:tensor-exp-group-law][qm-tegl],
[lmm:tensor-exp-strongly-continuous][qm-tesc], [def:hall-19.15][qm-1915],
[lmm:hall-19.15-self-adjoint][qm-1915s], [lmm:tensor-exp-group-quotient][qm-tegq],
[lmm:hall-19.15-tmul][qm-1915t].

{docstring Hilbert6.Spectral.Stone.tensorSum}

It is self-adjoint and densely defined
({apiDocs Hilbert6.Spectral.Stone.isSelfAdjoint_tensorSum}[`isSelfAdjoint_tensorSum`],
{apiDocs Hilbert6.Spectral.Stone.hasDenseDomain_tensorSum}[`hasDenseDomain_tensorSum`]), its
unitary group is $`e^{itA} \otimes e^{itB}`
({apiDocs Hilbert6.Spectral.Stone.expUnitary_tensorSum}[`expUnitary_tensorSum`]), and on
elementary tensors of the domains it is the sum its name suggests:

```lean (name := checkTensorSum)
open Hilbert6 Spectral Stone in
#check tensorSum_apply_tmul
```

```leanOutput checkTensorSum
Hilbert6.Spectral.Stone.tensorSum_apply_tmul.{u_1, u_2} {H₁ : Type u_1} {H₂ : Type u_2} [NormedAddCommGroup H₁]
  [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  {A : H₁ →ₗ.[ℂ] H₁} {B : H₂ →ₗ.[ℂ] H₂} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (ψ : ↥A.domain) (χ : ↥B.domain) :
  ↑(tensorSum hA hB) ⟨HilbertTensor.tmul ↑ψ ↑χ, ⋯⟩ = HilbertTensor.tmul (↑A ψ) ↑χ + HilbertTensor.tmul (↑ψ) (↑B χ)
```

The `⋯` is the proof that $`\psi \otimes \chi` is in the domain
({apiDocs Hilbert6.Spectral.Stone.tmul_mem_tensorSum_domain}[`tmul_mem_tensorSum_domain`]). The
difference quotient of $`e^{itA} \otimes e^{itB}` at $`\psi \otimes \chi` splits as
$`q_A(t)\psi \otimes e^{itB}\chi + \psi \otimes q_B(t)\chi`, and each term converges.

[qm-teg]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#def:tensor-exp-group
[qm-tegl]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:tensor-exp-group-law
[qm-tesc]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:tensor-exp-strongly-continuous
[qm-1915]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#def:hall-19.15
[qm-1915s]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:hall-19.15-self-adjoint
[qm-tegq]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:tensor-exp-group-quotient
[qm-1915t]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:hall-19.15-tmul

## Axioms 9 and 10

Blueprint: [lmm:transport-expectation-family][qm-tef], [lmm:transport-unitary-group][qm-tug],
[def:hall-axiom-9][qm-a9], [def:hall-composite][qm-hc], [def:hall-axiom-10][qm-a10],
[lmm:hall-axiom-10-evolution][qm-a10e], [lmm:hall-noninteracting-conj][qm-nic].

{docstring Hilbert6.QM.Hall.DensityMatrix.HallComposite}

{docstring Hilbert6.QM.Hall.DensityMatrix.HallComposite.IsNoninteracting}

A non-interacting composite has evolution group
$`e^{it\hat H} = W^{-1}(e^{it\hat H_1} \otimes e^{it\hat H_2})W`, and conversely
({apiDocs Hilbert6.QM.Hall.DensityMatrix.HallComposite.isNoninteracting_iff}[`HallComposite.isNoninteracting_iff`]),
by the uniqueness in Stone's theorem.

[qm-tef]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:transport-expectation-family
[qm-tug]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:transport-unitary-group
[qm-a9]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#def:hall-axiom-9
[qm-hc]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#def:hall-composite
[qm-a10]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#def:hall-axiom-10
[qm-a10e]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:hall-axiom-10-evolution
[qm-nic]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:hall-noninteracting-conj

## Reduced states

Blueprint: [lmm:hall-reduced-state][qm-rs], [thrm:hall-19.13][qm-1913],
[crllr:hall-reduced-state-product][qm-rsp], [lmm:rank-one-tensor][qm-r1],
[lmm:hilbert-basis-partial-sums][qm-hbp], [lmm:partial-trace-operator-identity][qm-pti],
[lmm:partial-trace-operator-sums][qm-pts], [thrm:reduced-state-basis-sum][qm-rbs].

{docstring Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily.reduced₁}

Hall's Theorem 19.13 in state form:

```lean (name := checkReduced)
open Hilbert6 QM Hall DensityMatrix in
#check existsUnique_reduced
```

```leanOutput checkReduced
Hilbert6.QM.Hall.DensityMatrix.existsUnique_reduced.{u_1, u_2} {H₁ : Type u_1} {H₂ : Type u_2} [NormedAddCommGroup H₁]
  [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [TopologicalSpace.SeparableSpace H₁] [NormedAddCommGroup H₂]
  [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [TopologicalSpace.SeparableSpace H₂] (Φ : ExpectationFamily (H₁ ⊗̂ H₂)) :
  (∃! Φ₁, ∀ (A : H₁ →L[ℂ] H₁), Φ₁ A = Φ (HilbertTensor.map A 1)) ∧
    ∃! Φ₂, ∀ (B : H₂ →L[ℂ] H₂), Φ₂ B = Φ (HilbertTensor.map 1 B)
```

For a product state, $`\Phi(A \otimes B) = \Phi_1(A)\Phi_2(B)`, the reduced states are the factors
({apiDocs Hilbert6.QM.Hall.DensityMatrix.reduced_eq_of_product}[`reduced_eq_of_product`]); the
product property is a hypothesis, since building the product state $`\Phi_1 \otimes \Phi_2` on all
of $`\mathcal{B}(H_1 \mathbin{\hat\otimes} H_2)` needs density matrices. Hall's basis formula
(19.6) for the partial trace becomes a series of values of $`\Phi`:

```lean (name := checkBasisSum)
open Hilbert6 QM Hall DensityMatrix in
#check hasSum_reduced₁_rankOne
```

```leanOutput checkBasisSum
Hilbert6.QM.Hall.DensityMatrix.hasSum_reduced₁_rankOne.{u_1, u_2, u_5} {H₁ : Type u_1} {H₂ : Type u_2}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [TopologicalSpace.SeparableSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [TopologicalSpace.SeparableSpace H₂]
  {ι : Type u_5} [Countable ι] (Φ : ExpectationFamily (H₁ ⊗̂ H₂)) (ψ φ : H₁) (f : HilbertBasis ι ℂ H₂) :
  HasSum (fun k => Φ (((InnerProductSpace.rankOne ℂ) (HilbertTensor.tmul ψ (f k))) (HilbertTensor.tmul φ (f k))))
    (Φ.reduced₁ (((InnerProductSpace.rankOne ℂ) ψ) φ))
```

`InnerProductSpace.rankOne ℂ ψ φ` is the rank-one operator $`|\psi\rangle\langle\varphi|`, so the
statement reads
$`\Phi^{(1)}(|\psi\rangle\langle\varphi|) = \sum_k \Phi(|\psi \otimes f_k\rangle\langle\varphi
\otimes f_k|)`, the series converging unconditionally. The partial sums are $`\Phi` of
$`(|\psi\rangle\langle\varphi| \otimes I)(I \otimes P_s)`, with $`P_s` the projection onto the
span of finitely many $`f_k`, and they converge by Lemma 19.14 and condition (4). Formula (19.7)
for $`\Phi^{(2)}` is
{apiDocs Hilbert6.QM.Hall.DensityMatrix.hasSum_reduced₂_rankOne}[`hasSum_reduced₂_rankOne`].

[qm-rs]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:hall-reduced-state
[qm-1913]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#thrm:hall-19.13
[qm-rsp]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#crllr:hall-reduced-state-product
[qm-r1]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:rank-one-tensor
[qm-hbp]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:hilbert-basis-partial-sums
[qm-pti]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:partial-trace-operator-identity
[qm-pts]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:partial-trace-operator-sums
[qm-rbs]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#thrm:reduced-state-basis-sum

## Dynamics of a non-interacting composite

Blueprint: [lmm:tensor-exp-group-conj][qm-tgc],
[thrm:hall-noninteracting-reduced-evolution][qm-nre].

```lean (name := checkReducedEvolution)
open Hilbert6 QM Hall DensityMatrix in
#check HallComposite.IsNoninteracting.reduced₁_evolution
```

```leanOutput checkReducedEvolution
Hilbert6.QM.Hall.DensityMatrix.HallComposite.IsNoninteracting.reduced₁_evolution.{u_1, u_2, u_3} {H₁ : Type u_1}
  {H₂ : Type u_2} {K : Type u_3} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [TopologicalSpace.SeparableSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [TopologicalSpace.SeparableSpace H₂] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [TopologicalSpace.SeparableSpace K] {S₁ : HallDensityMatrix H₁} {S₂ : HallDensityMatrix H₂}
  {C : HallComposite S₁ S₂ K} (hC : C.IsNoninteracting) (Φ : ExpectationFamily K) (t : ℝ) :
  ((C.system.evolution t Φ).transport C.iso).reduced₁ = S₁.evolution t (Φ.transport C.iso).reduced₁
```

Evolving the composite and then reducing to the first subsystem gives the same state as reducing
and then evolving by the first subsystem's own Hamiltonian $`\hat H_1`: in a non-interacting
composite, a subsystem does not feel the other. The proof is the identity
$`(e^{it\hat H_1} \otimes e^{it\hat H_2})(A \otimes I)(e^{-it\hat H_1} \otimes e^{-it\hat H_2}) =
e^{it\hat H_1}Ae^{-it\hat H_1} \otimes I`
({apiDocs Hilbert6.QM.Hall.DensityMatrix.tensorExpGroup_conj_map_one}[`tensorExpGroup_conj_map_one`]),
checked on elementary tensors. The second subsystem is
{apiDocs Hilbert6.QM.Hall.DensityMatrix.HallComposite.IsNoninteracting.reduced₂_evolution}[`HallComposite.IsNoninteracting.reduced₂_evolution`].

[qm-tgc]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#lmm:tensor-exp-group-conj
[qm-nre]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#thrm:hall-noninteracting-reduced-evolution

## Trace-class operators
%%%
tag := "qm-trace-class"
%%%

Blueprint: [Section 11.5][qm-s-tc].

The trace of a non-negative operator is a sum over the fixed Hilbert basis `traceBasis H`, in
$`[0, \infty]`; Hall's Proposition 19.1, that the sum is the same in every Hilbert basis, is
{apiDocs Hilbert6.tsum_ofReal_re_inner_apply_eq}[`tsum_ofReal_re_inner_apply_eq`].

{docstring Hilbert6.traceNonneg}

{docstring Hilbert6.IsTraceClass}

{docstring Hilbert6.trace}

Hall's Proposition 19.3: the trace of a trace-class operator is an absolutely convergent sum in
every Hilbert basis, $`\operatorname{trace}(A^*) = \overline{\operatorname{trace}(A)}`, and the
trace-class operators form an ideal on which the trace is cyclic.

```lean (name := checkHall193)
#check Hilbert6.hall_19_3
```

```leanOutput checkHall193
Hilbert6.hall_19_3.{u_1, u_4} {H : Type u_1} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →L[ℂ] H} (hA : IsTraceClass A) :
  (∀ {ι : Type u_4} (e : HilbertBasis ι ℂ H),
      (Summable fun i => ‖inner ℂ (e i) (A (e i))‖) ∧ ∑' (i : ι), inner ℂ (e i) (A (e i)) = trace A) ∧
    (IsTraceClass (ContinuousLinearMap.adjoint A) ∧ trace (ContinuousLinearMap.adjoint A) = (starRingEnd ℂ) (trace A)) ∧
      ∀ (B : H →L[ℂ] H), IsTraceClass (A ∘SL B) ∧ IsTraceClass (B ∘SL A) ∧ trace (A ∘SL B) = trace (B ∘SL A)
```

Hall states these facts without proof. The library proves them through the polar decomposition
$`A = U|A|`, built directly as a partial isometry
({apiDocs Hilbert6.exists_polar_decomposition}[`exists_polar_decomposition`]), and the
factorisation of a trace-class operator as a product of two Hilbert–Schmidt operators
({apiDocs Hilbert6.IsTraceClass.exists_hs_factorisation}[`IsTraceClass.exists_hs_factorisation`]),
whose trace is a basis-independent pairing. The ideal property is
{apiDocs Hilbert6.isTraceClass_ideal}[`isTraceClass_ideal`].

## Density matrices
%%%
tag := "qm-density-matrices"
%%%

Blueprint: [Section 11.6][qm-s-dm].

{docstring Hilbert6.DensityMatrix}

The state $`\Phi_\rho(A) = \operatorname{trace}(\rho A)` of a density matrix is a family of
expectation values (Hall's Proposition 19.8,
{apiDocs Hilbert6.DensityMatrix.hall_19_8}[`DensityMatrix.hall_19_8`]). Conversely, every family of
expectation values is the state of exactly one density matrix, Hall's Theorem 19.9:

```lean (name := checkHall199)
open Hilbert6 QM Hall DensityMatrix in
#check ExpectationFamily.hall_19_9
```

```leanOutput checkHall199
Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily.hall_19_9.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (Φ : ExpectationFamily H) :
  ∃! ρ, ∀ (A : H →L[ℂ] H), Φ A = trace (ρ.toOperator ∘SL A)
```

The density matrix of a state $`\Phi` is built from the bounded sesquilinear form
$`(\varphi, \psi) \mapsto \Phi(|\varphi\rangle\langle\psi|)`, with
$`\langle \psi, \rho_\Phi \varphi \rangle = \Phi(|\varphi\rangle\langle\psi|)`
({apiDocs Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily.inner_densityMatrix_apply}[`ExpectationFamily.inner_densityMatrix_apply`]);
its trace is one by condition (4) along a Hilbert basis. Together the two directions are an
equivalence, {apiDocs Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily.equivDensityMatrix}[`ExpectationFamily.equivDensityMatrix`],
so the axioms stated for families of expectation values are Hall's density-matrix axioms. The
Born rule reads $`\mu^A_\Phi(E) = \operatorname{trace}(\rho_\Phi\,\mu^A(E))`
({apiDocs Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.distribution_eq_trace}[`HallDensityMatrix.distribution_eq_trace`]),
and the density matrix of a vector state is $`|\psi\rangle\langle\psi|`
({apiDocs Hilbert6.QM.Hall.DensityMatrix.toOperator_densityMatrix_vectorState}[`toOperator_densityMatrix_vectorState`]).

## The partial trace
%%%
tag := "qm-partial-trace"
%%%

Blueprint: [Section 11.7][qm-s-pt].

The partial trace $`\rho^{(1)}` of a density matrix $`\rho` on $`H_1 \mathbin{\hat\otimes} H_2` is
the density matrix of the reduced state of $`\Phi_\rho`
({apiDocs Hilbert6.DensityMatrix.partialTrace₁}[`DensityMatrix.partialTrace₁`]). Hall's
Theorem 19.13 in density-matrix form characterises it:

```lean (name := checkHall1913)
#check Hilbert6.DensityMatrix.eq_partialTrace₁_iff
```

```leanOutput checkHall1913
Hilbert6.DensityMatrix.eq_partialTrace₁_iff.{u_1, u_2} {H₁ : Type u_1} {H₂ : Type u_2} [NormedAddCommGroup H₁]
  [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [TopologicalSpace.SeparableSpace H₁] [NormedAddCommGroup H₂]
  [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [TopologicalSpace.SeparableSpace H₂] (ρ : DensityMatrix (H₁ ⊗̂ H₂))
  (σ : DensityMatrix H₁) :
  σ = ρ.partialTrace₁ ↔ ∀ (A : H₁ →L[ℂ] H₁), trace (σ.toOperator ∘SL A) = trace (ρ.toOperator ∘SL HilbertTensor.map A 1)
```

Hall's basis formula (19.6),
$`\langle \varphi, \rho^{(1)}\psi \rangle = \sum_k \langle \varphi \otimes f_k, \rho(\psi \otimes f_k)\rangle`,
holds for every Hilbert basis $`\{f_k\}` of $`H_2`
({apiDocs Hilbert6.DensityMatrix.hasSum_inner_partialTrace₁_apply}[`DensityMatrix.hasSum_inner_partialTrace₁_apply`]),
and $`\rho^{(2)}` is symmetric.

[qm-s-tc]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#sctn:hall-trace-class
[qm-s-dm]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#sctn:hall-density-matrices
[qm-s-pt]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#sctn:hall-partial-trace

## Gibbs states
%%%
tag := "qm-gibbs"
%%%

Blueprint: [Section 11.8][qm-s-gibbs].

A system in thermal equilibrium at inverse temperature $`\beta > 0` is in the Gibbs state
$`\rho = e^{-\beta\hat H}/Z` with $`Z = \operatorname{trace} e^{-\beta\hat H}`, provided
$`e^{-\beta\hat H}` is trace class (Hall, Section 19.5). Hall states no theorem about it; the
library proves that it is a KMS state, the notion of thermal equilibrium of the
{ref "tomita-takesaki-kms"}[modular theory] and of the Unruh and Hawking temperatures of
{ref "passivity-bw"}[exact Bisognano–Wichmann]. The hypothesis is Hall's, literally: the operator
$`e^{-\beta\hat H}` of the unbounded functional calculus is a bounded operator $`G`, defined on all
of $`H`, and $`G` is trace class.

{docstring Hilbert6.DensityMatrix.gibbs}

A trace-class positive operator is compact, so $`G` has an orthonormal eigenbasis, and since
$`x \mapsto e^{-\beta x}` is injective its eigenvectors are eigenvectors of $`\hat H`:

{docstring Hilbert6.QM.Hall.DensityMatrix.IsGibbsEigenbasis}

The dynamics is $`\alpha_t(A) = e^{it\hat H} A e^{-it\hat H}`, the flow of Hall's Axiom 8
({apiDocs Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.evolution_apply_eq_heisenbergFlow}[`HallDensityMatrix.evolution_apply_eq_heisenbergFlow`]),
and the KMS condition is stated for states in the sense of the GNS construction, to which a
family of expectation values passes through
{apiDocs Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily.toState}[`ExpectationFamily.toState`].

```lean (name := checkGibbsKMS)
#check Hilbert6.QM.Hall.DensityMatrix.gibbs_isKMSState
```

```leanOutput checkGibbsKMS
Hilbert6.QM.Hall.DensityMatrix.gibbs_isKMSState.{u_1} {H : Type u_1} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [Nontrivial H] {Ĥ : H →ₗ.[ℂ] H} (hĤ : IsSelfAdjoint Ĥ) {β : ℝ}
  (hβ : 0 < β) {G : H →L[ℂ] H} (hG : (functionalCalculus hĤ fun x => ↑(Real.exp (-β * x))) = (↑G).toPMap ⊤)
  (hGtr : IsTraceClass G) :
  AQFT.IsOneParameterAut (heisenbergFlow hĤ) ∧
    AQFT.IsKMSState (heisenbergFlow hĤ) β (DensityMatrix.gibbs hĤ hG hGtr).state.toState
```

In the eigenbasis, $`\alpha_t` multiplies the matrix element $`b_{kj}` by $`e^{it(E_k - E_j)}`, and the
KMS function of $`a` and $`b` is the double series
$`F(z) = Z^{-1}\sum_{j,k} e^{-\beta E_j} a_{jk} b_{kj} e^{iz(E_k - E_j)}`. On the strip
$`0 \le \operatorname{Im} z \le \beta` each weight is at most $`e^{-\beta E_j} + e^{-\beta E_k}`, which
gives a summable majorant uniform on the strip; continuity, holomorphy and boundedness follow, and
the upper edge turns the weight $`e^{-\beta E_j}` into $`e^{-\beta E_k}`, which is
$`\omega(\alpha_t(b)a)`.

Conversely, the Gibbs state is the only density matrix whose state is KMS at $`\beta` for the
flow:

```lean (name := checkGibbsUnique)
#check Hilbert6.QM.Hall.DensityMatrix.existsUnique_isKMSState
```

```leanOutput checkGibbsUnique
Hilbert6.QM.Hall.DensityMatrix.existsUnique_isKMSState.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [Nontrivial H] {Ĥ : H →ₗ.[ℂ] H}
  (hĤ : IsSelfAdjoint Ĥ) {β : ℝ} (hβ : 0 < β) {G : H →L[ℂ] H}
  (hG : (functionalCalculus hĤ fun x => ↑(Real.exp (-β * x))) = (↑G).toPMap ⊤) (hGtr : IsTraceClass G) :
  ∃! ρ, AQFT.IsKMSState (heisenbergFlow hĤ) β ρ.state.toState
```

The argument rests on a lemma that holds for any C\*-algebra and any family of automorphisms: if
$`\alpha_t(b) = e^{it\nu} b` for all $`t`, then every KMS state at $`\beta > 0` satisfies
$`\omega(ba) = e^{-\beta\nu}\omega(ab)`
({apiDocs Hilbert6.AQFT.IsKMSState.apply_mul_eq_of_eigenoperator}[`IsKMSState.apply_mul_eq_of_eigenoperator`]).
Its proof twists the KMS function by $`e^{-i\nu z}`, which makes it constant on each edge of the
strip, and the two constants agree by the strip-reflection principle. In the eigenbasis, the matrix
units $`|e_l\rangle\langle e_k|` satisfy this with $`\nu = E_l - E_k`. Applied to the products of
matrix units, the lemma gives
$`[j = k]\,\langle e_l, \rho e_l\rangle = e^{-\beta(E_l - E_k)}\langle e_k, \rho e_j\rangle`, so
$`\rho` is diagonal with weights proportional to $`e^{-\beta E_j}`, and trace one fixes the
constant as $`1/Z`. The same holds for families of expectation values
({apiDocs Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily.eq_gibbs_state_of_isKMSState}[`ExpectationFamily.eq_gibbs_state_of_isKMSState`]).
The theorem is about normal states, those given by a density matrix, as in the
literature: a singular state of $`\mathcal{B}(H)` vanishes on every compact operator, so the
matrix units do not see it.

[qm-s-gibbs]: https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html#sctn:hall-gibbs-states

# Where to look
%%%
tag := "qm-files"
%%%

Chapter 11 is formalised in `Hilbert6/QM/Hall/DensityMatrix/`, in twelve files, by topic, and in
three general files outside it. Each entry links to the API documentation of a representative
declaration, from which the rest of the file can be browsed.

* `ExpectationFamily.lean`: families of expectation values, vector states, pure and mixed states,
  and compressed, Lüders and conjugated states,
  {apiDocs Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily}[`ExpectationFamily`].
* `SpectralState.lean`: the measure of a state and a self-adjoint operator, the state on the
  bounded functional calculus, and eigenvalue projections,
  {apiDocs Hilbert6.QM.Hall.DensityMatrix.spectralStateMeasure}[`spectralStateMeasure`].
* `Axioms.lean`: the axioms,
  {apiDocs Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix}[`HallDensityMatrix`] and
  {apiDocs Hilbert6.QM.Hall.DensityMatrix.HallObservableCorrespondence}[`HallObservableCorrespondence`].
* `Consequences.lean`: distributions, expectation values and collapse,
  {apiDocs Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.collapse_singleton}[`HallDensityMatrix.collapse_singleton`].
* `Dynamics.lean`: the evolution group and Hall's equation (19.3),
  {apiDocs Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.hasDerivAt_evolution_apply}[`HallDensityMatrix.hasDerivAt_evolution_apply`].
* `Existence.lean`: uniqueness and existence of systems,
  {apiDocs Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.ext}[`HallDensityMatrix.ext`].
* `Uncertainty.lean`: variance and uncertainty, Robertson's inequality and Hall's Chapter 12,
  {apiDocs Hilbert6.QM.Hall.DensityMatrix.HallDensityMatrix.uncertainty_mul_uncertainty_ge_of_semiexponentiated}[`HallDensityMatrix.uncertainty_mul_uncertainty_ge_of_semiexponentiated`].
* `Composite.lean`: transport, Axioms 9 and 10, reduced states and the reduced dynamics,
  {apiDocs Hilbert6.QM.Hall.DensityMatrix.HallComposite}[`HallComposite`].
* `DensityMatrix.lean`: density matrices, the state of a density matrix, the density matrix of a
  state and Hall's Theorem 19.9,
  {apiDocs Hilbert6.QM.Hall.DensityMatrix.ExpectationFamily.equivDensityMatrix}[`ExpectationFamily.equivDensityMatrix`].
* `PartialTrace.lean`: the partial trace and Hall's Theorem 19.13 in density-matrix form,
  {apiDocs Hilbert6.DensityMatrix.eq_partialTrace₁_iff}[`DensityMatrix.eq_partialTrace₁_iff`].
* `Gibbs.lean`: compact operators of finite trace and their eigenbases, the Gibbs state, the
  Heisenberg flow, the passage to GNS states, and the KMS theorem,
  {apiDocs Hilbert6.QM.Hall.DensityMatrix.gibbs_isKMSState}[`gibbs_isKMSState`].
* `GibbsUniqueness.lean`: matrix units, the diagonal form of a KMS density matrix, and uniqueness
  of the Gibbs KMS state,
  {apiDocs Hilbert6.QM.Hall.DensityMatrix.existsUnique_isKMSState}[`existsUnique_isKMSState`].

The three general files are independent of quantum mechanics:

* `Hilbert6/Operators/TraceClass.lean`: the trace, trace-class operators, the polar decomposition
  and Hall's Proposition 19.3, {apiDocs Hilbert6.hall_19_3}[`hall_19_3`].
* `Hilbert6/Analysis/HilbertTensor.lean`: the Hilbert tensor product, tensor products of bounded
  operators and of unitaries, and Hall's Lemma 19.14,
  {apiDocs Hilbert6.HilbertTensor.map}[`HilbertTensor.map`].
* `Hilbert6/Spectral/Stone/TensorSum.lean`: the group $`e^{itA} \otimes e^{itB}` and Hall's
  Definition 19.15, {apiDocs Hilbert6.Spectral.Stone.tensorSum}[`tensorSum`].

The spectral measure and the unitary groups these files use are described in the
{ref "unbounded-files"}[unbounded chapter] and in the {ref "stone-files"}[chapter on Stone's
theorem]. The blueprint chapter is
[Chapter 11](https://hilbert6.org/blueprint/chptr-quantum-mechanics-axioms.html), and each entry
there links to the Lean declarations that formalise it.
