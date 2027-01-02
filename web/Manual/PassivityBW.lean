import VersoManual
import Book.Meta
import Hilbert6.AQFT.HaagKastler.ExactBisognanoWichmann
import Hilbert6.AQFT.HaagKastler.WedgeDuality
import Hilbert6.AQFT.HaagKastlerCurved.Temperature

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
a wedge, in Minkowski spacetime and, up to the temperature, in curved spacetime, together with its
consequence, wedge duality. It corresponds to
[Section 10.13](https://hilbert6.org/blueprint/chptr-haag-kastler-axioms-blueprint.html#sctn:passive-states),
[Section 10.14](https://hilbert6.org/blueprint/chptr-haag-kastler-axioms-blueprint.html#sctn:exact-bw-passivity),
[Section 10.15](https://hilbert6.org/blueprint/chptr-haag-kastler-axioms-blueprint.html#sctn:wedge-duality)
and
[Section 10.16](https://hilbert6.org/blueprint/chptr-haag-kastler-axioms-blueprint.html#sctn:exact-bw-curved)
of the blueprint. It builds on the {ref "tomita-takesaki"}[Tomita–Takesaki chapter], which supplies
the modular objects, Takesaki's KMS theorem and its converse, Takesaki's
{ref "tomita-takesaki-uniqueness"}[uniqueness theorem], on the
{ref "borchers-wedges"}[chapter on Borchers' theorem], which supplies the action of the wedge
modular group on the translations, and, for the curved case, on the
{ref "curved"}[chapter on curved spacetime].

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

A geometric modular group has a structural consequence: _wedge duality_, $`R(W_R)' = R(W_L)`, the
algebra of the right wedge is exactly the commutant of the algebra of the left wedge, and likewise
for every wedge ({ref "passivity-bw-wedge-duality"}[below]). The library proves it under modular
covariance, the hypothesis of BW-a, and hence under wedge passivity, through Takesaki's theorem on
subalgebras invariant under the modular group.

In curved spacetime there are no translations, so neither the uniqueness of the boost-invariant
vector nor the temperature $`2\pi` comes for free. The library proves the curved theorem in two
stages ({ref "passivity-bw-curved"}[below]). First, for a Killing flow $`\varphi_t` preserving a
region $`W`, a passive vacuum with a unique invariant vector, and a wedge algebra that is not
finite, $`\Delta_W^{it} = V(-\beta t)` for some $`\beta > 0`. Second, $`\beta = 2\pi/\kappa`, with
$`\kappa` the surface gravity, defined through the differential of the flow at a fixed point,
under an interface hypothesis that records the outcome of the scaling-limit argument at that
point.

Every statement of Sections 10.13 to 10.16 is proved in Lean, with no `sorry`. The theorems of
Pusz and Woronowicz and of Takesaki on invariant subalgebras are in the namespace
`Hilbert6.Modular`, the Minkowski wedge theorems in `Hilbert6.AQFT.HaagKastler`, and the curved
theorem in `Hilbert6.AQFT.HaagKastlerCurved`.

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

# Wedge duality
%%%
tag := "passivity-bw-wedge-duality"
%%%

Blueprint: [Section 10.15](https://hilbert6.org/blueprint/chptr-haag-kastler-axioms-blueprint.html#sctn:wedge-duality).

Locality gives one inclusion for free: the left wedge $`W_L` is the causal complement of $`W_R`,
so $`R(W_L) \subseteq R(W_R)'`. Wedge duality is the statement that nothing else commutes with
$`R(W_R)`:

```lean (name := checkWedgeDuality)
open Hilbert6 AQFT HaagKastler HaagKastlerNet in
#check IsCovariantVacuumRep.wedgeDuality
```

```leanOutput checkWedgeDuality
Hilbert6.AQFT.HaagKastler.HaagKastlerNet.IsCovariantVacuumRep.wedgeDuality.{u_1, u_2} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {N : HaagKastlerNet}
  {π : N.quasilocal.carrier →⋆ₐ[ℂ] H →L[ℂ] H} {Ω : H} {U : InhomogeneousLorentzGroup → H ≃ₗᵢ[ℂ] H}
  (h : N.IsCovariantVacuumRep π Ω U) (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
  (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ (x : H), C (C x) = x) (hMC : N.IsWedgeModularCovariant π hΩ C hC) :
  (N.regionVonNeumann π rightWedge).centralizer = N.regionVonNeumann π leftWedge
```

The hypothesis `hMC` is modular covariance (MC) for the right wedge, the hypothesis of the
{ref "borchers-wedges-bw-internal"}[BW-a theorem], under which the modular group is geometric up to
an internal symmetry. The vacuum need not be unique and $`\pi` need not be weakly additive.
`wedgeDuality_left` gives $`R(W_L)' = R(W_R)`, and `wedgeDuality_smul` the same for every wedge
$`gW_R` and its opposite $`gW_L`. Under the hypotheses of exact Bisognano–Wichmann the modular group
is the boost group, which implies (MC), so wedge duality holds for every wedge of a passive vacuum
with a unique vacuum (`wedgeDuality_of_isWedgePassive`).

The new ingredient is the cyclic case of Takesaki's theorem on invariant subalgebras
(M. Takesaki, "Conditional expectations in von Neumann algebras", _J. Funct. Anal._ 9 (1972)
306–321): if $`\mathcal{N} \subseteq \mathcal{M}` are von Neumann algebras, $`\Omega` is cyclic and
separating for $`\mathcal{M}` and cyclic for $`\mathcal{N}`, and the modular group of
$`\mathcal{M}` maps $`\mathcal{N}` into itself, then $`\mathcal{N} = \mathcal{M}`
({apiDocs Hilbert6.Modular.eq_of_modularUnitaryGroup_invariant}[`eq_of_modularUnitaryGroup_invariant`]).
The proof needs neither conditional expectations nor the KMS condition. The dense subspace
$`\mathcal{N}\Omega` lies in the domain of $`\Delta_{\mathcal{M}}^{1/2}` and is invariant under
$`\Delta_{\mathcal{M}}^{it}`, so it is a core for $`\Delta_{\mathcal{M}}^{1/2}`, the lemma behind
Takesaki's uniqueness theorem. On this core the Tomita operators of $`\mathcal{N}` and
$`\mathcal{M}` agree and have the same norm, so their closures coincide, and with them the modular
conjugations. Tomita's theorem then gives $`\mathcal{N}' = J\mathcal{N}J \subseteq J\mathcal{M}J =
\mathcal{M}'`, so $`\mathcal{N}' = \mathcal{M}'` and $`\mathcal{N} = \mathcal{M}`.

Wedge duality is the case $`\mathcal{M} = R(W_R)'`, $`\mathcal{N} = R(W_L)`. The modular group of
$`R(W_R)'` is $`\Delta_{W_R}^{-it}`, and under (MC) it acts on $`R(W_L)` by boosts, which preserve
$`W_L`. The vacuum is cyclic for $`R(W_L)` because a rotation by $`\pi` maps $`W_R` onto $`W_L` and
fixes $`\Omega`. Some of Yngvason's nets violate wedge duality; by the theorem they violate (MC),
and hence exact Bisognano–Wichmann. Haag duality for diamonds, $`R(\mathbf{B})' = R(\mathbf{B}')`,
does not follow and is not formalised.

# Exact Bisognano–Wichmann in curved spacetime
%%%
tag := "passivity-bw-curved"
%%%

The curved Haag–Kastler axioms ({ref "curved"}[chapter on curved spacetime]) attach algebras to
diamonds only and have no quasilocal algebra, and no diamond contains a wedge. The algebra of a
wedge therefore comes from a representation of the whole net: a unital `*`-representation of each
diamond algebra, compatible with isotony.

{docstring Hilbert6.AQFT.HaagKastlerCurved.HaagKastlerNet.NetRepresentation}

The algebra of a region $`O` is generated by the diamonds inside it, as in Minkowski spacetime:

{docstring Hilbert6.AQFT.HaagKastlerCurved.HaagKastlerNet.NetRepresentation.regionVonNeumann}

The design choices are the weakest that give the theorem. The Killing flow is any one-parameter
subgroup $`\varphi` of the isometries, with no topology on the isometry group: continuity enters
only through the strongly continuous unitary group $`V` implementing it. Only the flow is
implemented, and the vacuum is required to be invariant only under it. The wedge is any region
$`W` with $`\varphi_t W = W`; nothing about its causal structure or its horizon is used, so
Rindler wedges, de Sitter static patches and Schwarzschild exteriors are all covered. That
$`\Omega` is cyclic and separating for $`R(W)` is a hypothesis, since the library has no curved
Reeh–Schlieder theorem.

{docstring Hilbert6.AQFT.HaagKastlerCurved.HaagKastlerNet.NetRepresentation.IsFlowCovariant}

Without the translations, the trace $`\beta = 0` and the trivial flow are excluded by a hypothesis
on the algebra: $`R(W)` contains a proper isometry $`v`. If $`\omega_\Omega` were a trace,
$`\|(1 - vv^{*})\Omega\|^2 = \omega(v^{*}v) - \omega(vv^{*}) = 0`, and $`\Omega` separating would
give $`vv^{*} = 1`. The hypothesis holds for the type III algebras of quantum field theory, and
needs no type classification.

{docstring Hilbert6.Modular.IsNotFinite}

The theorem
([thrm:exact-bw-curved](https://hilbert6.org/blueprint/chptr-haag-kastler-axioms-blueprint.html#thrm:exact-bw-curved))
concludes exact Bisognano–Wichmann up to the scale $`\beta`. Its proof applies the dichotomy of
Pusz and Woronowicz to $`(R(W), \Omega, V)`, after the covariance of region algebras
(`NetRepresentation.conj_image_regionVonNeumann`) shows that $`V(t)` preserves $`R(W)`. The group
laws of $`\varphi`, which make it a Killing flow, are not used by the proof.

```lean (name := checkCurvedBW)
open Hilbert6.AQFT.HaagKastlerCurved.HaagKastlerNet.NetRepresentation in
#check IsFlowCovariant.exactBisognanoWichmann
```

```leanOutput checkCurvedBW
Hilbert6.AQFT.HaagKastlerCurved.HaagKastlerNet.NetRepresentation.IsFlowCovariant.exactBisognanoWichmann.{u_1, u_2, u_3}
  {M : HaagKastlerCurved.LorentzianSpacetime} {N : HaagKastlerCurved.HaagKastlerNet M} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {π : N.NetRepresentation H} {φ : ℝ → M.Isom}
  (_hφ0 : φ 0 = 1) (_hφ : ∀ (s t : ℝ), φ (s + t) = φ s * φ t) {Ω : H} {V : ℝ → H ≃ₗᵢ[ℂ] H} (h : π.IsFlowCovariant φ Ω V)
  (hΩ1 : ‖Ω‖ = 1) {W : Set M.Carrier} (hW : ∀ (t : ℝ), φ t • W = W)
  (hΩ : IsCyclicSeparatingVector (π.regionVonNeumann W) Ω) (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ (x : H), C (C x) = x)
  (hP : IsInfinitesimallyPassive (π.regionVonNeumann W) Ω V) (hU : IsUniqueInvariantVector V Ω)
  (hnf : IsNotFinite (π.regionVonNeumann W)) :
  ∃ β,
    0 < β ∧
      (∀ (t : ℝ), modularUnitaryGroup ⋯ hΩ C hC t = V (-(β * t))) ∧
        IsKMSState (implementedFlow ⋯ ⋯) β (GNS.vectorState (modularAlgebra (π.regionVonNeumann W)) Ω hΩ1)
```

The scale is not fixed by the first stage: rescaling the flow, $`\varphi_t \mapsto \varphi_{ct}`
with $`c > 0`, changes $`\beta` to $`\beta/c`. The second stage fixes it.

## The temperature
%%%
tag := "passivity-bw-curved-temperature"
%%%

The temperature is fixed at a point $`p` of the bifurcation surface of the horizon, where the
Killing flow fixes $`p` and its differential acts on the tangent space as a Lorentz boost. The
library defines the surface gravity $`\kappa` through that differential, not through a Killing
vector field: in a Lorentz frame $`e` of $`T_pM`, $`e \circ d\varphi_t|_p \circ e^{-1}` is the boost
of rapidity $`\kappa t`. This needs only the derivative of an isometry, which the library has; the
Killing-field form, with $`\nabla_a \xi_b = \kappa\,\varepsilon_{ab}` at $`p`, needs flows of vector
fields, which neither the library nor Mathlib has.

{docstring Hilbert6.AQFT.HaagKastlerCurved.IsSurfaceGravityFrame}

The link between the curved state and the boosts at $`p` is the scaling limit: at short distances
around $`p`, a state satisfying local stability looks like a Minkowski vacuum, and the limit of the
Killing flow is its differential. The library takes the outcome of that argument as an interface
hypothesis on a Minkowski vacuum representation, the tangent theory at $`p`; its docstring
records, in a `**Restriction:**` line, that the intended form derives it from local stability in a
curved-spacetime scaling algebra, which the library does not have.

{docstring Hilbert6.AQFT.HaagKastlerCurved.IsTangentVacuumKMS}

With a surface-gravity frame, the transported differential is the boost `wedgeBoost (κ * t)`, so
the tangent vacuum is KMS at $`\beta` for the boosts run at speed $`\kappa`, hence KMS at
$`\beta\kappa` for the unit boosts by rescaling time. The Minkowski temperature lemma of
{ref "passivity-bw-main"}[exact Bisognano–Wichmann] then gives $`\beta\kappa = 2\pi`. The theorem
([thrm:exact-bw-curved-temperature](https://hilbert6.org/blueprint/chptr-haag-kastler-axioms-blueprint.html#thrm:exact-bw-curved-temperature))
combines this with the first stage:

```lean (name := checkCurvedTemperature)
open Hilbert6.AQFT.HaagKastlerCurved.HaagKastlerNet.NetRepresentation in
#check IsFlowCovariant.exactBisognanoWichmann_surfaceGravity
```

```leanOutput checkCurvedTemperature
Hilbert6.AQFT.HaagKastlerCurved.HaagKastlerNet.NetRepresentation.IsFlowCovariant.exactBisognanoWichmann_surfaceGravity.{u_1,
    u_2, u_3, u_4}
  {L : Spacetime.LorentzianSpacetime} {H₀ : Type u_1} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
  [CompleteSpace H₀] {N : HaagKastlerCurved.HaagKastlerNet L.toAbstractIdentityComponent} {H : Type u_2}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {π : N.NetRepresentation H}
  {φ : ℝ → L.toAbstractIdentityComponent.Isom} (_hφ0 : φ 0 = 1) (_hφ : ∀ (s t : ℝ), φ (s + t) = φ s * φ t) {Ω : H}
  {V : ℝ → H ≃ₗᵢ[ℂ] H} (h : π.IsFlowCovariant φ Ω V) (hΩ1 : ‖Ω‖ = 1) {W : Set L.toAbstractIdentityComponent.Carrier}
  (hW : ∀ (t : ℝ), φ t • W = W) (hΩ : IsCyclicSeparatingVector (π.regionVonNeumann W) Ω) (C : H ≃ₗᵢ⋆[ℂ] H)
  (hC : ∀ (x : H), C (C x) = x) (hP : IsInfinitesimallyPassive (π.regionVonNeumann W) Ω V)
  (hU : IsUniqueInvariantVector V Ω) (hnf : IsNotFinite (π.regionVonNeumann W)) {p : L.Carrier} {κ : ℝ} (hκ : 0 < κ)
  {e : TangentSpace L.toSpacetime.model p ≃ₗ[ℝ] SpacetimeModel} (he : HaagKastlerCurved.IsSurfaceGravityFrame φ p κ e)
  {N₀ : HaagKastlerNet} {π₀ : N₀.quasilocal.carrier →⋆ₐ[ℂ] H₀ →L[ℂ] H₀} {Ω₀ : H₀}
  {U₀ : InhomogeneousLorentzGroup → H₀ ≃ₗᵢ[ℂ] H₀}
  (hT :
    ∀ (β : ℝ),
      0 < β →
        IsKMSState (implementedFlow ⋯ ⋯) β (GNS.vectorState (modularAlgebra (π.regionVonNeumann W)) Ω hΩ1) →
          HaagKastlerCurved.IsTangentVacuumKMS φ p e β N₀ π₀ Ω₀ U₀) :
  (∀ (t : ℝ), modularUnitaryGroup ⋯ hΩ C hC t = V (-(2 * Real.pi / κ * t))) ∧
    IsKMSState (implementedFlow ⋯ ⋯) (2 * Real.pi / κ) (GNS.vectorState (modularAlgebra (π.regionVonNeumann W)) Ω hΩ1)
```

For Minkowski space with $`\kappa = 1` this is the Unruh temperature $`2\pi`; for a Schwarzschild
black hole of mass $`m`, $`\kappa = 1/(4m)` gives the Hawking value $`8\pi m`, and for de Sitter
space of radius $`R`, $`\kappa = 1/R` gives the Gibbons–Hawking value $`2\pi R`. The library
constructs none of these nets; the examples show what the theorem says.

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

The four sections are formalised in seven files. Each entry links to the API documentation of a
representative declaration.

* `Hilbert6/Operators/Modular/Passive.lean`: the implemented flow, smooth elements, (P) and the
  unique invariant vector, smoothing along a unitary group, the joint spectrum and the spectral
  inclusion, spectral supports and semi-additivity, and the theorem of Pusz and Woronowicz,
  {apiDocs Hilbert6.Modular.isKMSState_or_trivial_of_isInfinitesimallyPassive}[`isKMSState_or_trivial_of_isInfinitesimallyPassive`].
* `Hilbert6/AQFT/HaagKastler/ExactBisognanoWichmann.lean`: the unique vacuum, wedge passivity,
  boost-invariant vectors, the exclusion of the trivial cases, the temperature and exact
  Bisognano–Wichmann,
  {apiDocs Hilbert6.AQFT.HaagKastler.HaagKastlerNet.IsCovariantVacuumRep.exactBisognanoWichmann}[`exactBisognanoWichmann`].
* `Hilbert6/Operators/Modular/InvariantSubalgebra.lean`: the Tomita operator of a subalgebra, the
  core argument, modular objects determined by the closure, and Takesaki's theorem in the cyclic
  case,
  {apiDocs Hilbert6.Modular.eq_of_modularUnitaryGroup_invariant}[`eq_of_modularUnitaryGroup_invariant`].
* `Hilbert6/AQFT/HaagKastler/WedgeDuality.lean`: cyclicity for the left wedge, modular covariance
  of region algebras, and wedge duality,
  {apiDocs Hilbert6.AQFT.HaagKastler.HaagKastlerNet.IsCovariantVacuumRep.wedgeDuality}[`wedgeDuality`].
* `Hilbert6/AQFT/HaagKastlerCurved/NetRepresentation.lean`: representations of the curved net,
  their region algebras and the covariance of region algebras under an isometry,
  {apiDocs Hilbert6.AQFT.HaagKastlerCurved.HaagKastlerNet.NetRepresentation.conj_image_regionVonNeumann}[`conj_image_regionVonNeumann`].
* `Hilbert6/AQFT/HaagKastlerCurved/ExactBisognanoWichmann.lean`: algebras that are not finite,
  the exclusion of the trace and the trivial flow, and exact Bisognano–Wichmann up to scale,
  {apiDocs Hilbert6.AQFT.HaagKastlerCurved.HaagKastlerNet.NetRepresentation.IsFlowCovariant.exactBisognanoWichmann}[`IsFlowCovariant.exactBisognanoWichmann`].
* `Hilbert6/AQFT/HaagKastlerCurved/Temperature.lean`: surface-gravity frames, the tangent vacuum
  interface and the temperature $`2\pi/\kappa`,
  {apiDocs Hilbert6.AQFT.HaagKastlerCurved.HaagKastlerNet.NetRepresentation.IsFlowCovariant.exactBisognanoWichmann_surfaceGravity}[`exactBisognanoWichmann_surfaceGravity`].

Takesaki's uniqueness theorem, on which both rest, is in
`Hilbert6/Operators/Modular/TakesakiUniqueness.lean` ({ref "tomita-takesaki-uniqueness"}[Tomita–Takesaki
chapter]).

The blueprint sections are
[Section 10.13](https://hilbert6.org/blueprint/chptr-haag-kastler-axioms-blueprint.html#sctn:passive-states),
[Section 10.14](https://hilbert6.org/blueprint/chptr-haag-kastler-axioms-blueprint.html#sctn:exact-bw-passivity),
[Section 10.15](https://hilbert6.org/blueprint/chptr-haag-kastler-axioms-blueprint.html#sctn:wedge-duality)
and
[Section 10.16](https://hilbert6.org/blueprint/chptr-haag-kastler-axioms-blueprint.html#sctn:exact-bw-curved),
and each entry there links to the Lean declarations that formalise it.
