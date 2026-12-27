# Design memo: exact Bisognano–Wichmann in curved spacetime (Route P, stages 1 and 2)

Status: decisions A1, B1, C1 and D1 recorded (§8); question 5 open. Builds on the Route P scout memo
(`scout-route-p-passivity-bw-2026-12-25.md`, decisions 1–5) and on the Minkowski theorem
`IsCovariantVacuumRep.exactBisognanoWichmann` (blueprint §10.13, merged in PR #78).

## 1. What carries over and what does not

**Carries over unchanged.** Everything in `Hilbert6/Operators/Modular/Passive.lean` and
`TakesakiUniqueness.lean` involves no spacetime. For a von Neumann algebra `M` with a cyclic and
separating unit vector `Ω`, a strongly continuous unitary group `V` with `V(t) M V(t)* = M` and
`V(t)Ω = Ω`, condition (P) (`IsInfinitesimallyPassive M Ω V`) and (U)
(`IsUniqueInvariantVector V Ω`), the library already proves:

- `eq_refl_or_modularUnitaryGroup_eq_of_isInfinitesimallyPassive`: `V ≡ 1`, or
  `Δ^{iτ} = V(-βτ)` for some `β ≥ 0`;
- `isKMSState_implementedFlow_of_modularUnitaryGroup_eq`: KMS at `β` for `Ad V` when `β > 0`;
- `isKMSState_or_trivial_of_isInfinitesimallyPassive`: the Pusz–Woronowicz theorem.

No new definition is needed for (P) or (U): the curved theorem applies these predicates to
`M = R(W)` and `V(t) = U(φ_t)`.

**Does not carry over.** The Minkowski proof uses the global translations three times, and a
curved spacetime has none:

1. (U) for the boosts from uniqueness of the translation vacuum (Mautner plus positive energy).
   In curved spacetime (U) becomes a hypothesis on the Killing flow itself, as the scout memo
   records.
2. Excluding `β = 0` (Borchers' wedge corollary forces the lightlike translations to be trivial).
   Curved spacetime needs another argument; see §5.
3. Fixing `β = 2π` (Borchers). Curved spacetime gets `β = 2π/κ` only from (LS) in stage 2.

**What the curved library has.** `HaagKastlerCurved.LorentzianSpacetime` is an abstract
interface: points, basis sets (diamonds), complete spacelike separation, the group `M.Isom` and its
action. It has no metric, no topology on `M.Isom` and no quasilocal algebra. Representations are
of single local algebras (`localOperators`, `localVonNeumann` take `π : 𝔘(B) →⋆ₐ B(H)` for one
basis set `B`). `StabilizerKMS.lean` has `flowAut B flow` for `flow : ℝ → Stab(B)` and
`IsKMSStateForFlow`; `StabilizerAction.lean` has GNS unitary implementations of stabilisers. The
geometric spacetime `Hilbert6.Spacetime.LorentzianSpacetime` (manifold, metric, Levi-Civita
connection) instantiates the interface through `toAbstractIdentityComponent`, but nothing on
Killing vector fields exists.

## 2. Decision A: the Killing flow

- **A1 (recommended for stage 1). A one-parameter subgroup of `M.Isom`, no continuity.**
  `φ : ℝ → M.Isom` with `φ 0 = 1` and `φ (s + t) = φ s * φ t` (or `Multiplicative ℝ →* M.Isom`).
  Continuity enters only through the representation: the hypothesis that `t ↦ U(φ_t)` is
  strongly continuous, which Pusz–Woronowicz needs anyway. This fits the abstract interface,
  which has no topology on `M.Isom`, and matches `flowAut`, whose group laws are already
  hypotheses. Weakest.
- **A2. A continuous one-parameter subgroup for a topology on `M.Isom`.** Uses
  `[TopologicalSpace M.Isom]`, as `exists_gns_unitary_stabilizer_strongContinuous` does. Strong
  continuity of `U ∘ φ` still has to be assumed or derived from continuity of matrix
  coefficients, so A2 adds a hypothesis without removing one.
- **A3. The flow of a Killing vector field on the geometric spacetime.** Needs Killing vector
  fields (`ℒ_ξ g = 0`) and their flows, none of which exist. Required only for the surface
  gravity `κ` in stage 2, where it can be connected to A1 by a bridge lemma.

## 3. Decision B: the Killing wedge

- **B1 (recommended for stage 1). Any region fixed by the flow.** `W : Set M.Carrier` with
  `φ_t • W = W` for all `t`, and `Ω` cyclic and separating for `R(W)` as a hypothesis. Stage 1
  uses nothing else about `W`, so this is the weakest form; the theorem then covers Rindler
  wedges, de Sitter static patches and Schwarzschild exteriors alike, and also regions where (P)
  is false (Kerr ergoregions), where the hypothesis (P) simply fails.
- **B2. B1 plus causal conditions.** For example `W` causally complete, or `W` a union of
  diamonds on which the flow is future-directed timelike. These fix the physical direction of the
  flow (passivity for the reversed flow selects the opposite wedge), but no stage 1 step uses
  them; they would be documentation hypotheses.
- **B3. A wedge bounded by a bifurcate Killing horizon.** A connected component of the region
  where the Killing field is future timelike, bounded by a bifurcate Killing horizon with
  bifurcation surface `Σ`. Needed in stage 2 to define `κ` and the point `p ∈ Σ` of (LS). Requires
  A3 and the geometry of horizons.

## 4. Decision C: the representation and the region algebra

The curved net has no quasilocal algebra and no diamond contains a wedge, so `R(W)` cannot be
the bicommutant of the image of one local algebra, as `localVonNeumann` is.

- **C1 (recommended). A representation of the net.** A new structure: a Hilbert space `H`, a
  family `π_B : 𝔘(B) →⋆ₐ B(H)` for the basis sets `B`, compatible with isotony,
  `π_{B₂} ∘ i(B₁, B₂) = π_{B₁}`. The region algebra is then defined as in Minkowski
  (`regionVonNeumann`):
  `R(O) = (⋃ {π_B(𝔘(B)) | B basis set, B ⊆ O})''`. Locality, isotony and covariance of `R(O)`
  follow as in `RegionAlgebra.lean`. The covariance data is a unitary group `V : ℝ → U(H)` with
  `V(t) π_B(a) V(t)* = π_{φ_t B}(α_{φ_t} a)` and `V(t)Ω = Ω`, for the flow only; no
  implementation of all of `M.Isom` and no global invariance of `Ω` is assumed. This is the
  curved analogue of `IsCovariantVacuumRep`, restricted to what stage 1 uses. It needs guard
  approval for a new file (proposed `Hilbert6/AQFT/HaagKastlerCurved/NetRepresentation.lean`).
- **C2. Full isometric covariance.** As C1, but `U : M.Isom → U(H)` implementing every isometry
  connected to the identity, with `U(φ)Ω = Ω`. Closer to the Minkowski structure, but a curved
  spacetime with a horizon need not admit an `M.Isom`-invariant state (Kay–Wald), so this
  hypothesis would exclude the intended examples. Not recommended.
- **C3. Abstract.** State stage 1 for an arbitrary von Neumann algebra `R(W)` with `V(t)`
  preserving it. This is just `Passive.lean` and loses the link to the net; it is not a curved
  theorem.

Under C1, `Ω` cyclic and separating for `R(W)` stays a hypothesis: the curved Reeh–Schlieder
theorem (Strohmaier–Verch–Wollenberg) needs the analytic microlocal spectrum condition and is
out of scope. The docstring needs no `**Restriction:**` line, since the hypothesis is the
standard input of every modular argument.

## 5. Decision D: excluding β = 0

Pusz–Woronowicz with (P) and (U) gives: `V ≡ 1` and `H = ℂΩ`, or `Δ^{iτ} = V(-βτ)` with
`β ≥ 0`. For `β = 0`, `Δ = 1` and `ω_Ω` is a trace on `R(W)`. The trivial branch also has
`R(W) = ℂ`. Options:

- **D1 (recommended). `R(W)` is not finite.** Hypothesis: there is an isometry `v ∈ R(W)` with
  `v*v = 1` and `vv* ≠ 1`. Proof that it excludes `β = 0`: a tracial `ω_Ω` gives
  `‖(1 - vv*)Ω‖² = ω(1 - vv*) = ω(v*v) - ω(vv*) = 0`, so `(1 - vv*)Ω = 0`, and `Ω` separating
  gives `vv* = 1`. It excludes the trivial branch too, since `ℂ` has no proper isometry. The
  hypothesis is elementary (no type theory), and it holds in every physically relevant case:
  local and wedge algebras in quantum field theory are type III, hence properly infinite. A short
  self-contained lemma, about 3–5 declarations.
- **D2. `R(W)` is a type III factor.** The physically standard statement, but the library and
  Mathlib have no type classification of von Neumann algebras. Much larger, and stronger than
  needed.
- **D3. `ω_Ω` is not a trace on `R(W)`.** Restates the excluded case. Weakest in form, but it
  names the conclusion's obstacle instead of a property of the algebra. Not recommended.
- **D4. Derive it from (LS).** In stage 2 the scaling limit at `p ∈ Σ` is a Minkowski vacuum
  theory, whose wedge algebras are not finite; with the interface form of decision 4 this could
  replace D1 there. It does not help stage 1, which has no (LS).

## 6. The two theorems

**Stage 1, exact Bisognano–Wichmann up to scale.** Under C1, A1 and B1: a representation of the
net with `Ω` a unit vector, `V(t) = U(φ_t)` strongly continuous and implementing the flow, `Ω`
cyclic and separating for `R(W)`, (P) for `V` on `R(W)`, (U) for `V`, and D1. Conclusion: there is
`β > 0` with `Δ_W^{it} = V(-βt)` for all `t`, and `ω_Ω` is KMS at `β` for `Ad V` on `R(W)`.
Proof: the covariance of `R(W)` under `V` (from `φ_t • W = W`), then the dichotomy lemma of
`Passive.lean`, D1 for the two degenerate branches, and
`isKMSState_implementedFlow_of_modularUnitaryGroup_eq`. Estimate: 20–35 declarations, almost all
on the net representation and the region algebra.

**Stage 2, the temperature `β = 2π/κ`.** Needs A3, B3, the surface gravity and decision 4's
interface hypothesis (the scaling limit at `p ∈ Σ` is a Minkowski theory whose vacuum is KMS at
`βκ` for the unit boosts of the tangent wedge), with its neutral `**Restriction:**` line. The
Minkowski results now close the interface step: if the limit theory is a covariant vacuum
representation, `IsCovariantVacuumRep.modularUnitaryGroup_eq_wedgeBoost_of_isKMSState` and the
temperature lemma `temperature_eq_two_pi` give `βκ = 2π`, so the interface hypothesis can be
weakened to "the limit theory is a passive vacuum representation with a unique vacuum". The
scaling-algebra form stays deferred (decision 5). Stage 2 is large mainly because of Killing
vector fields, horizons and `κ` on the geometric spacetime.

## 7. Summary of the recommendations

| Decision | Recommended | Alternatives |
|---|---|---|
| A Killing flow | A1: one-parameter subgroup of `M.Isom`, continuity via `V` | A2 topological; A3 Killing field (stage 2) |
| B Killing wedge | B1: any flow-invariant region, `Ω` cyclic and separating assumed | B2 causal conditions; B3 bifurcate horizon (stage 2) |
| C Region algebra | C1: net representation, `R(O)` generated by diamonds in `O`, covariance for the flow only | C2 full `M.Isom` covariance; C3 abstract |
| D β = 0 | D1: `R(W)` not finite (a proper isometry) | D2 type III; D3 not tracial; D4 from (LS) |

New definitions under these choices: the net representation structure and its region algebra
(C1), the flow-covariance predicate, and possibly a `IsNotFinite` predicate for D1 (it can also
be an explicit hypothesis). Proposed files, each needing guard approval:
`Hilbert6/AQFT/HaagKastlerCurved/NetRepresentation.lean` and
`Hilbert6/AQFT/HaagKastlerCurved/ExactBisognanoWichmann.lean`; blueprint section
`sec10/exact-bisognano-wichmann-curved.tex` (§10.14).

## 8. Decisions

1. **Decided: A1.** The Killing flow of stage 1 is a one-parameter subgroup of `M.Isom`, with the
   group laws as hypotheses and continuity only through strong continuity of `t ↦ U(φ_t)`.
2. **Decided: B1.** The wedge of stage 1 is any region `W` with `φ_t • W = W`, with `Ω` cyclic and
   separating for `R(W)` as a hypothesis.
3. **Decided: C1.** A representation of the net (a family `π_B` compatible with isotony), the
   region algebra `R(O)` generated by the diamonds in `O`, and covariance for the flow only.
4. **Decided: D1.** `β = 0` and the trivial branch are excluded by the hypothesis that `R(W)` is
   not finite: an isometry `v ∈ R(W)` with `v*v = 1` and `vv* ≠ 1`.
5. **Open:** whether stage 1 is done before the Killing-field geometry of stage 2 is scouted.

**Why A1 and B1 rather than A3 and B3, although stage 2 needs A3 and B3.** A1 and B1 are
hypotheses in the theorem statement, not definitions, so they cost nothing that stage 2 discards.
The theorem under A1 and B1 contains the one under A3 and B3: a wedge bounded by a bifurcate Killing
horizon is invariant under its Killing flow, and the flow of a complete Killing field is a
one-parameter subgroup of the isometries. A1 and B1 keep stage 1 on the abstract
`HaagKastlerCurved.LorentzianSpacetime` interface, at the level of the curved axioms, instead of
the geometric spacetime. And stage 1 does not wait on Killing fields, horizons and `κ`, which
neither the library nor Mathlib has, and whose exact form depends on how (LS) is stated in stage 2.

**Stage 2 corollary.** When A3 and B3 exist, stage 2 adds two bridge lemmas, that the flow of a
complete Killing field is an A1 subgroup and that a bifurcate-horizon wedge is B1-invariant
under it, and a corollary stating stage 1 for Killing wedges in the A3/B3 form. The temperature
theorem `β = 2π/κ` is stated in that form.
