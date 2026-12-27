import VersoManual
import Book.Meta
import Hilbert6.AQFT.HaagKastler.ExactBisognanoWichmann

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Book
-- Docstring code spans are elaborated in this scope; these namespaces let the names they mention,
-- written relative to the library's namespaces, resolve and link.
open Hilbert6 Hilbert6.Modular Hilbert6.AQFT Hilbert6.AQFT.HaagKastler
open Hilbert6.AQFT.HaagKastler.HaagKastlerNet Hilbert6.Spectral.Unbounded

#doc (Manual) "Passive states and exact Bisognano–Wichmann" =>

%%%
tag := "passivity-bw"
file := "Passive-states-and-exact-Bisognano-Wichmann"
%%%

This chapter describes how the library proves the theorem of Pusz and Woronowicz on passive states
and, from it, the exact Bisognano–Wichmann theorem for a vacuum that is passive for the boosts of
a wedge. It corresponds to
[Section 10.12](https://hilbert6.org/blueprint/chptr-haag-kastler-axioms-blueprint.html#sctn:passive-states)
and
[Section 10.13](https://hilbert6.org/blueprint/chptr-haag-kastler-axioms-blueprint.html#sctn:exact-bw-passivity)
of the blueprint. It builds on the {ref "tomita-takesaki"}[Tomita–Takesaki chapter], which supplies
the modular objects, Takesaki's KMS theorem and its converse, Takesaki's
{ref "tomita-takesaki-uniqueness"}[uniqueness theorem], and on the
{ref "borchers-wedges"}[chapter on Borchers' theorem], which supplies the action of the wedge
modular group on the translations. The setting is Minkowski spacetime only.

# Overview
%%%
tag := "passivity-bw-overview"
%%%

A state is _passive_ for a dynamics if no cyclic process, an operation switched on and off again,
extracts work from it: the second law of thermodynamics in the form of Kelvin and Planck. Pusz and
Woronowicz proved that a passive state describing a pure thermodynamical phase is a KMS state at
some inverse temperature or a ground state (W. Pusz and S. L. Woronowicz, "Passive states and KMS
states for general quantum systems", _Commun. Math. Phys._ 58 (1978) 273–290, Theorem 1.3).
Passivity is a physical, operational hypothesis, and the theorem turns it into the analytic KMS
condition.

Kuckert applied this to the vacuum seen by a uniformly accelerated observer (B. Kuckert,
"Covariant thermodynamics of quantum systems: passivity, semipassivity, and the Unruh effect",
_Ann. Phys._ 295 (2002) 216–229, Proposition 6.1). Such an observer moves along the orbits of the
boosts of a wedge, and the boost generator is their energy. If the vacuum is passive for these
boosts, it is KMS for them, Takesaki's uniqueness theorem identifies the boosts with the modular
group of the wedge algebra, and Borchers' theorem fixes the temperature at $`2\pi`: the Unruh
effect, derived rather than assumed. The library carries this out in two steps.

* _The theorem of Pusz and Woronowicz._ For a von Neumann algebra $`\mathcal{M}` with a cyclic and
  separating unit vector $`\Omega` and a strongly continuous unitary group $`U(t) = e^{itK}` with
  $`U(t)\mathcal{M}U(t)^{*} = \mathcal{M}` and $`U(t)\Omega = \Omega`, suppose
  $$`\langle A\Omega, K A\Omega\rangle \ge 0 \qquad \text{(P)}`
  for every self-adjoint smooth $`A \in \mathcal{M}`, and that $`\Omega` is the only invariant
  vector of $`U` up to scalars. Then $`\omega_\Omega` is a KMS state for $`\alpha_t = \mathrm{Ad}\,U(t)`
  at some $`\beta \in [0, \infty)`, or $`U` is trivial and the Hilbert space is $`\mathbb{C}\Omega`.
* _Exact Bisognano–Wichmann from passivity._ For a covariant vacuum representation
  $`(\pi, \Omega, U)` with a unique vacuum whose vacuum satisfies (P) for the boosts $`U(b(t))` of
  the right wedge $`W_R`,
  $$`\Delta_{W_R}^{it} = U(b(-2\pi t)) \quad (t \in \mathbb{R}),`
  and $`\omega_\Omega` is KMS at $`\beta = 2\pi` for the boost flow. Modular covariance is not
  assumed, and the defect $`Z(t)` of the {ref "borchers-wedges-bw-internal"}[BW-a theorem] is
  $`\mathbf{1}`.

Exact Bisognano–Wichmann is false for general Haag–Kastler nets (Yngvason's counterexample, cited
in the {ref "borchers-wedges-overview"}[previous chapter]), so some hypothesis beyond the axioms is
needed. Here it is wedge passivity, together with uniqueness of the vacuum.

Every statement of Sections 10.12 and 10.13 is proved in Lean, with no `sorry`. The theorem of
Pusz and Woronowicz is in the namespace `Hilbert6.Modular`, and the wedge theorem in
`Hilbert6.AQFT.HaagKastler`.

# Design
%%%
tag := "passivity-bw-design"
%%%

## The algebra is a von Neumann algebra and the flow is unitarily implemented

Pusz and Woronowicz work with a C\*-algebra and a norm-continuous flow. The library works with the
modular algebra of a von Neumann algebra $`\mathcal{M}` with a cyclic and separating vector, the
setting of Tomita–Takesaki theory, and with a flow implemented by a strongly continuous unitary
group, which is what a covariant vacuum representation provides for the boosts. The flow need not
be norm continuous, and for the boosts of a wedge algebra it is not. Norm-smooth elements of $`\mathcal{M}`,
those with $`t \mapsto U(t)AU(t)^{*}` differentiable in norm, serve only as test elements of (P).

{docstring Hilbert6.Modular.implementedFlow}

{docstring Hilbert6.Modular.IsFlowSmooth}

## Passivity in its second-order form

Pusz and Woronowicz define passivity as $`\omega(W^*HW) \ge \omega(H)` for every unitary $`W` in the
identity component of the unitary group, and show that it implies the second-order inequality
(P). The library assumes (P), the weakest form that gives the theorem. The step from passivity to
(P), their Theorem 2.1, needs a norm-continuous flow and is not formalized; the main theorems record
this in an `**Extension:**` line.

{docstring Hilbert6.Modular.IsInfinitesimallyPassive}

## Uniqueness of the invariant vector, and of the vacuum

Pusz and Woronowicz assume weak clustering for a group of automorphisms commuting with the flow.
The library uses the simplest instance, uniqueness of the invariant vector for the flow itself,
with a `**Restriction:**` line naming the general form:

{docstring Hilbert6.Modular.IsUniqueInvariantVector}

For a net, the natural hypothesis is the standard uniqueness of the vacuum under translations. It
is a separate predicate, not a field of `IsCovariantVacuumRep`, so that the results that do not use
it, BW-a, Reeh–Schlieder and the standardness of wedge algebras, keep their hypotheses.

{docstring Hilbert6.AQFT.HaagKastler.HasUniqueVacuum}

{docstring Hilbert6.AQFT.HaagKastler.HaagKastlerNet.IsWedgePassive}

## Spectral supports replace Arveson spectral theory

The proof of Pusz and Woronowicz uses the Arveson spectrum of the $`\mathbb{R}^2`-action
$`(t, \tau) \mapsto \mathrm{Ad}(U(t)\Delta^{i\tau})` and the joint spectral measure of the
commuting self-adjoint operators $`K` and $`L = \log\Delta`. The library has neither. The joint
spectrum is defined through products of commuting spectral projections, and spectral supports are
taken with respect to the two one-parameter groups separately.

{docstring Hilbert6.Modular.jointSpectrum}

{docstring Hilbert6.Modular.HasSpectralSupportIn}

# Main theorems
%%%
tag := "passivity-bw-main"
%%%

## The theorem of Pusz and Woronowicz

The theorem
([thrm:pusz-woronowicz](https://hilbert6.org/blueprint/chptr-haag-kastler-axioms-blueprint.html#thrm:pusz-woronowicz))
assumes (P) as `hP` and uniqueness of the invariant vector as `hUniq`. In the KMS alternative
$`\beta` may be $`0`, a trace; the ground-state alternative of Pusz and Woronowicz reduces, under
uniqueness of the invariant vector, to a trivial flow on $`\mathbb{C}\Omega`.

```lean (name := checkPW)
open Hilbert6 Modular in
#check isKMSState_or_trivial_of_isInfinitesimallyPassive
```

```leanOutput checkPW
Hilbert6.Modular.isKMSState_or_trivial_of_isInfinitesimallyPassive.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {M : Set (H →L[ℂ] H)} {Ω : H} (hM : IsVonNeumannSet M)
  (hΩ : IsCyclicSeparatingVector M Ω) (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ (x : H), C (C x) = x) (hΩ1 : ‖Ω‖ = 1)
  {U : ℝ → H ≃ₗᵢ[ℂ] H} (hU : Spectral.Stone.IsOneParameterUnitaryGroup U) (hUc : Spectral.Stone.IsStronglyContinuous U)
  (hUM :
    ∀ (t : ℝ),
      (fun a =>
            (U t).toLinearIsometry.toContinuousLinearMap ∘SL a ∘SL (U t).symm.toLinearIsometry.toContinuousLinearMap) ''
          M =
        M)
  (hUΩ : ∀ (t : ℝ), (U t) Ω = Ω) (hP : IsInfinitesimallyPassive M Ω U) (hUniq : IsUniqueInvariantVector U Ω) :
  (∃ β, 0 ≤ β ∧ IsKMSState (implementedFlow hM hUM) β (GNS.vectorState (modularAlgebra M) Ω hΩ1)) ∨
    (∀ (t : ℝ), U t = LinearIsometryEquiv.refl ℂ H) ∧ ∀ (ψ : H), ∃ c, ψ = c • Ω
```

The proof goes through a dichotomy, `eq_refl_or_modularUnitaryGroup_eq_of_isInfinitesimallyPassive`:
either $`U` is trivial or $`\Delta^{i\tau} = U(-\beta\tau)` for some $`\beta \ge 0`, from which the
KMS condition follows by rescaling time in Takesaki's theorem.

## Exact Bisognano–Wichmann

The theorem
([thrm:exact-bw-passivity](https://hilbert6.org/blueprint/chptr-haag-kastler-axioms-blueprint.html#thrm:exact-bw-passivity))
assumes a unique vacuum as `hvac` and wedge passivity as `hP`, and concludes the identification of
the wedge modular group with the boosts and the KMS condition at $`2\pi`.

```lean (name := checkExactBW)
open Hilbert6 AQFT HaagKastler HaagKastlerNet in
#check IsCovariantVacuumRep.exactBisognanoWichmann
```

```leanOutput checkExactBW
Hilbert6.AQFT.HaagKastler.HaagKastlerNet.IsCovariantVacuumRep.exactBisognanoWichmann.{u_1, u_2} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {N : HaagKastlerNet}
  {π : N.quasilocal.carrier →⋆ₐ[ℂ] H →L[ℂ] H} {Ω : H} {U : InhomogeneousLorentzGroup → H ≃ₗᵢ[ℂ] H}
  (h : N.IsCovariantVacuumRep π Ω U) (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
  (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ (x : H), C (C x) = x) (hΩ1 : ‖Ω‖ = 1) (hvac : HasUniqueVacuum U Ω)
  (hP : N.IsWedgePassive π Ω U) :
  (∀ (t : ℝ), modularUnitaryGroup ⋯ hΩ C hC t = U (wedgeBoost (-(2 * Real.pi * t)))) ∧
    IsKMSState (implementedFlow ⋯ ⋯) (2 * Real.pi)
      (GNS.vectorState (modularAlgebra (N.regionVonNeumann π rightWedge)) Ω hΩ1)
```

The corollary `IsCovariantVacuumRep.wedgeModularDefect_eq_refl_of_isWedgePassive` restates the
first conclusion as $`Z(t) = \mathbf{1}` for the defect of BW-a. Conversely, in every covariant
vacuum representation, KMS at $`2\pi` for the boost flow gives $`\Delta_{W_R}^{it} = U(b(-2\pi t))`
(`IsCovariantVacuumRep.modularUnitaryGroup_eq_wedgeBoost_of_isKMSState`).

# A tour of the proof
%%%
tag := "passivity-bw-tour"
%%%

_The spectral inclusion._ Smoothing an element $`Q \in \mathcal{M}` along $`U` with a Gaussian
(`flowSmoothing`) extends (P) from smooth elements to the whole algebra in the form
$`\langle Q\Omega, F(K)Q\Omega\rangle + \langle Q^*\Omega, F(K)Q^*\Omega\rangle \ge 0` with
$`F(\lambda) = \lambda e^{-\lambda^2/2}`. Since $`U` preserves $`\mathcal{M}` and fixes $`\Omega`,
it commutes with $`\Delta` and $`J`, so $`K` and $`L = \log\Delta` commute, and
$`\|Q^*\Omega\| = \|\Delta^{1/2}Q\Omega\|` relates the two terms. Localizing $`Q\Omega` in small
cells of the $`(\varepsilon, \lambda)`-plane, the spectrum of $`(K, L)`, shows that the joint
spectrum $`\Sigma` lies in $`\{\varepsilon\lambda \le 0\}`
(`jointSpectrum_subset_passive`, Pusz–Woronowicz Theorem 3.1).

_Semi-additivity and the line._ Products of elements with spectral supports in $`C` and $`C'`
have support in $`C + C'`, and with this Pusz and Woronowicz's Lemma 4.1 shows that $`\Sigma` is
closed under addition (`add_mem_jointSpectrum`). With uniqueness of the invariant vector, this
confines $`\Sigma` either to the axis $`\{0\} \times \mathbb{R}` or to a line
$`\lambda = -\beta\varepsilon` with $`\beta \ge 0` (`jointSpectrum_subset_line`, case 1 of Lemma
4.1 of Pusz–Woronowicz). On the axis, countable additivity of the spectral measure of $`K` gives
$`U \equiv \mathbf{1}`; on a line, a grid estimate on the spectral measure gives
$`\Delta^{i\tau} = U(-\beta\tau)`.

_Boost-invariant vectors._ To apply the theorem to the boosts of $`W_R`, the unique vacuum must
give a unique boost-invariant vector. For a boost-invariant $`\psi`, the function
$`t \mapsto \langle\psi, U(t\,l_\pm)\psi\rangle` is invariant under the dilations
$`t \mapsto e^{\pm s}t`, hence, being continuous at $`0`, constant and equal to $`\|\psi\|^2`; so
$`\psi` is invariant under the lightlike translations
(`lightlike_invariant_of_boost_invariant`), and hence under the time translations. For the
transverse directions, with $`n = e_0 + e_k` and $`m = e_0 - e_k`, time invariance gives
$`U(t\,n)\psi = U(-t\,m)\psi`. Both groups have positive energy and continue to the upper
half-plane, so the orbit continues to the lower half-plane as well; a Liouville argument on the glued
function makes it constant (`AQFT.IsPositiveEnergy.apply_eq_self_of_apply_eq_apply_neg`). So
$`\psi` is translation invariant and, by uniqueness of the vacuum, a multiple of $`\Omega`.

_Excluding the trivial cases._ If $`U(b(t)) \equiv \mathbf{1}`, or if $`\beta = 0` so that
$`\omega_\Omega` is a trace and $`\Delta = \mathbf{1}`, the wedge corollary of Borchers' theorem
forces the lightlike translations to be trivial, and with a unique vacuum the Hilbert space is
$`\mathbb{C}\Omega`, where the conclusion holds for every $`\beta`.

_The temperature._ For $`\beta > 0`, $`\Delta^{it} = U(b(-\beta t))`. The wedge corollary gives
$`\Delta^{is}U(t\,l_+)\Delta^{-is} = U(e^{-2\pi s}t\,l_+)`, while boost covariance gives the factor
$`e^{-\beta s}`. If $`\beta \neq 2\pi` the two factors differ, so the translations along $`l_\pm` are
invariant under a nontrivial dilation, hence trivial, and the Hilbert space is again $`\mathbb{C}\Omega`
(`lightlike_trivial_of_temperature_ne`). So $`\beta = 2\pi` (`temperature_eq_two_pi`).

# Where to look
%%%
tag := "passivity-bw-files"
%%%

The two sections are formalised in two files. Each entry links to the API documentation of a
representative declaration.

* `Hilbert6/Operators/Modular/Passive.lean`: the implemented flow, smooth elements, (P) and the
  unique invariant vector, smoothing along a unitary group, the joint spectrum and the spectral
  inclusion, spectral supports and semi-additivity, and the theorem of Pusz and Woronowicz,
  {apiDocs Hilbert6.Modular.isKMSState_or_trivial_of_isInfinitesimallyPassive}[`isKMSState_or_trivial_of_isInfinitesimallyPassive`].
* `Hilbert6/AQFT/HaagKastler/ExactBisognanoWichmann.lean`: the unique vacuum, wedge passivity,
  boost-invariant vectors, the exclusion of the trivial cases, the temperature and exact
  Bisognano–Wichmann,
  {apiDocs Hilbert6.AQFT.HaagKastler.HaagKastlerNet.IsCovariantVacuumRep.exactBisognanoWichmann}[`exactBisognanoWichmann`].

Takesaki's uniqueness theorem, on which both rest, is in
`Hilbert6/Operators/Modular/TakesakiUniqueness.lean` ({ref "tomita-takesaki-uniqueness"}[Tomita–Takesaki
chapter]).

The blueprint sections are
[Section 10.12](https://hilbert6.org/blueprint/chptr-haag-kastler-axioms-blueprint.html#sctn:passive-states)
and
[Section 10.13](https://hilbert6.org/blueprint/chptr-haag-kastler-axioms-blueprint.html#sctn:exact-bw-passivity),
and each entry there links to the Lean declarations that formalise it.
