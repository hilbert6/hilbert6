# Scout memo: is KMS for the Killing flow a theorem for free fields? (Kay–Wald and successors, 2026-11-25)

Follow-up to `scout-glrv-bkh-modular-2026-11-25.md`. Exploration only: no blueprint, Lean or
website changes.

**Sources read**, through a fetch agent:
- **Sanders:** C. Sanders, "On the construction of Hartle–Hawking–Israel states across a static
  bifurcate Killing horizon", Lett. Math. Phys. 105 (2015) 575–640, arXiv:1310.5537. Introduction
  and §2 read; §5, which holds the existence proof, was not.
- **Gérard:** C. Gérard, "The Hartle–Hawking–Israel state on stationary black hole spacetimes",
  arXiv:1806.07645 (v2 2021). Introduction and Theorem 1.1 read verbatim; proofs not read.

**Not accessed:**
- Kay–Wald, Phys. Rep. 207 (1991) 49–136, which is not on arXiv. Its content below is as Sanders
  and Gérard restate it, marked *(KW via S/G)*.
- Kay's original Hartle–Hawking–Israel (HHI) construction.
- The de Sitter literature: Bros–Moschella, Borchers–Buchholz.

## 1. Kay–Wald 1991 *(KW via S/G)*

**Setting:**
- (M, g) globally hyperbolic with a complete Killing field ξ.
- The bifurcation surface B = {ξ = 0} is a connected codimension-2 submanifold lying in a Cauchy
  surface.
- A **wedge reflection** I: a time-orientation-reversing isometry of all of M, fixing B
  pointwise, with I² = id and I*ξ = ξ.
- The field is the linear Klein–Gordon field.

**Uniqueness.** There is at most one quasifree state that is invariant under the Killing flow and
Hadamard near the horizon. The statement is only for a certain large subalgebra, defined through
the characteristic (Goursat) problem on the horizon. Sanders notes that the Goursat solutions may
fail to be smooth across the horizon, so the precise subalgebra statement needs care.

**Thermal property.** If such a state exists and the spacetime has a wedge reflection, its
restriction to the exterior wedge algebra is KMS for the Killing flow at the Hawking temperature
T_H = κ/2π.

**Non-existence.** There is no invariant state, KMS or not, that is Hadamard near the horizon in
suitable regions of:
- Schwarzschild–de Sitter, which has two horizons with different surface gravities;
- Kerr, given an unproved hypothesis on superradiant solutions.

Also, by Kay–Wald §6.2 as cited by Gérard, if ξ is not everywhere timelike in the exterior there is
no associated KMS state there.

**Status: a conditional theorem.** Kay–Wald alone do **not** prove existence. Their thermal
statement is "if a Killing-invariant Hadamard state exists, it is KMS at T_H on the wedge".

## 2. Existence: KMS for the Killing flow is a theorem for free massive fields on static and stationary horizons

- **Kay (1980s):** the first rigorous HHI construction on Kruskal, in the exterior or double-wedge
  region; the two sources disagree on which.
- **Sanders 2015, static horizons:** "Under suitable conditions (e.g. positive mass) we prove the
  existence of a pure Hadamard state which is quasi-free, invariant under the Killing flow and
  restricts to a double β_H-KMS state." This is the first global construction.
- **Gérard 2018/2021, stationary horizons, Theorem 1.1.** The setting:
  - globally hyperbolic (M, g, V) with a stationary bifurcate Killing horizon and a wedge
    reflection;
  - P = −□_g + V, with V invariant;
  - mass bounded below, m(x) ≥ m₀² > 0;
  - a Cauchy surface satisfying (H1)–(H4), where (H1ii) requires the bifurcation surface to be
    compact and connected.

  The conclusion, in three parts:
  1. ω_HHI is a pure Hadamard state on M.
  2. Its restriction to the double wedge M⁺ ∪ M⁻ is the double β-KMS state at T_H = κ/2π.
  3. It is the unique extension of that double KMS state with continuous covariances. It is "the
     unique Hadamard state which is equal to the double T_H⁻¹-KMS state in the double wedge."
- **Scope of Gérard's theorem:**
  - It excludes Minkowski with boosts, because the bifurcation surface is non-compact.
  - It excludes Schwarzschild–de Sitter, because of the two-component bifurcation surface.
  - It does not conflict with the Kerr non-existence result, since the Killing field there becomes
    spacelike at infinity.
- **Interacting fields:** open. Sanders: "unclear whether our existence proof extends to
  (perturbatively) interacting theories."
- **de Sitter:** not read. The Bunch–Davies/Euclidean vacuum is expected to be the standard example
  (Bros–Moschella; Borchers–Buchholz) *(check)*.

## 3. From KMS to exact Bisognano–Wichmann: one short step, not stated in these papers

Neither Sanders nor Gérard states "the modular group of the wedge algebra equals the Killing flow".
They state KMS. The step from one to the other is general operator algebra:
1. In the GNS representation of ω_HHI, the Killing flow is implemented by a unitary group U(s) with
   UΩ = Ω, because the state is invariant. The KMS property of ω on the wedge C*-algebra A^R
   extends to M = π(A^R)″.
2. A KMS state is faithful on M, so Ω is separating for M. If Ω is also cyclic for M, Takesaki's
   theorem (the KMS condition determines the modular group of a faithful normal state) gives
   **Ad Δ^{it} = Ad U(−2πt/κ) on M, element by element**.
   - Cyclicity: a Reeh–Schlieder property for the wedge in the HHI state. It is plausible from the
     double-KMS (thermofield) structure and from Reeh–Schlieder results for Hadamard states
     *(check; otherwise work on the subspace generated from Ω by M)*.
3. Then X = Δ^{it}U(2πt/κ) fixes Ω and commutes with M. So X aΩ = aΩ for all a ∈ M, and X = 1 on
   the closure of MΩ: **Δ^{it} = U(−2πt/κ) exactly, with no internal-symmetry factor.**

Library status:
- It has Takesaki's theorem in the direction "Ω is KMS for the modular flow"
  (`isKMSState_modularAutomorphism`).
- It does **not** have the uniqueness direction: a KMS flow equals the modular flow. That is
  Takesaki's theorem proper; the standard proof goes through the analytic continuation of
  correlation functions, much of which the library has (strip functions, `kms_correlation_unique`
  for C*-flows) *(scope to check)*.

## 4. Answer to the design question

- **For free (massive) fields, the KMS-for-the-Killing-flow hypothesis is a theorem, and so is
  exact BW in curved spacetime.** It holds for the HHI state on globally hyperbolic spacetimes with
  a static (Sanders) or stationary (Gérard) bifurcate Killing horizon, a wedge reflection, positive
  mass, and a compact connected bifurcation surface (Gérard). Schwarzschild–Kruskal is the main
  example. Exact BW follows by the short Takesaki argument in §3.
- **It is not a theorem in general:**
  - for interacting theories (open);
  - where no invariant Hadamard state exists (Schwarzschild–de Sitter, Kerr: Kay–Wald
    non-existence);
  - in the massless case, at least not in Gérard's theorem.
- **Against the other route** (MC + split or modular nuclearity + Doplicher–Longo + essential
  duality):

  | | KMS for the Killing flow | MC + modular nuclearity (DL route) |
  |---|---|---|
  | Free fields, static/stationary horizons (e.g. Kruskal) | theorem (Sanders, Gérard) | fails: isometry group has compact SO(3) factors |
  | de Sitter | expected to hold (Bunch–Davies) *(check)* | works: SO₀(1,4), plus Lechner–Sanders nuclearity |
  | Minkowski | equivalent to exact BW, so not a weaker hypothesis | works with one split or nuclear pair |
  | Interacting theories | open | as a hypothesis: modular nuclearity is a statement about the net and state |
  | Library cost | Takesaki uniqueness (KMS ⇒ modular flow) plus a few lemmas | DL Thms. 3.1/10.4 (or as a hypothesis), essential duality |

- **Recommendation.** In curved spacetime, **KMS for the Killing flow** is the hypothesis backed by
  theorems for the physically central examples (black holes). The modular nuclearity route covers
  only symmetric spacetimes such as de Sitter. A curved-spacetime BW theorem could reasonably assume
  KMS (Hawking–Unruh) and cite Kay–Wald, Sanders and Gérard as the model-level justification. A
  **Restriction:** line would record that the hypothesis is proved there for free massive fields.

## 5. Possible next steps

- Read Sanders §5 and Gérard §9–10 for the exact Hadamard and cyclicity statements, especially
  whether Ω_HHI is cyclic for the exterior wedge algebra (needed in §3 step 2).
- Read Borchers–Buchholz 1999 and Bros–Moschella for de Sitter, to fill that row of the table.
- Scope Takesaki's uniqueness theorem (a KMS flow equals the modular flow) against the library's
  existing KMS and strip machinery.

## Addendum: Kay–Wald read from the original (attached PDF, Phys. Rep. 207 (1991) 49–136)

This corrects §1 above, which relied on secondary sources.

- **Conditions** (end of §2, p. 66):
  - (i) a bifurcate Killing horizon with bifurcation surface Σ;
  - (ii) global hyperbolicity, with a Cauchy surface containing Σ;
  - (iii) for the KMS part, a "wedge reversal" isometry that commutes with the flow, leaves Σ
    invariant and reflects the horizon generators about Σ.

  The paper notes that the reversal exists locally in the analytic case (Prop. 2.4), and that
  Einstein's equations are never assumed.
- **Theorem 4.2:** "the restriction of any quasifree τ_t-invariant Hadamard state to 𝒜_ℋ is unique
  (if it exists at all) and pure". With (iii), "this state – if it exists – must, when restricted to
  𝒜_R, be a regular KMS state ... at the Hawking temperature T = κ/2π". The Hadamard condition is
  needed only near the horizon.
  - Here 𝒜_ℋ and 𝒜_R are the **large subalgebras** generated by observables determined by data on
    compact parts of the horizon. They are **not** the full wedge algebras.
- **Introduction, p. 52:** "We have not succeeded in showing that the state – if it exists – must be
  thermal with respect to all observables in the appropriate 'left and right wedges' ..., but we
  conjecture that this is the case."
- **Theorem 5.1:** uniqueness extends to the domain of determinacy 𝒜_E, assuming condition 5.1 (no
  zero modes). The paper says it "remains an open question as to whether the KMS and purity
  properties ... also must extend to 𝒜_E".
- **Examples** (§2, p. 66, and the introduction): Minkowski with boosts, extended Schwarzschild, and
  de Sitter. For these, the domain of determinacy is the whole spacetime. For de Sitter, Kay–Wald
  sharpen Allen's result: Allen showed the Euclidean (Bunch–Davies) vacuum is the only pure
  quasifree de Sitter-invariant state with a Hadamard two-point function. Kay–Wald need invariance
  only under a one-parameter boost subgroup and obtain purity.
- **Non-existence** (Thms. 6.4, 6.5, 6.7, 6.8): Schwarzschild–de Sitter, and Kerr under energy or
  one-particle-norm superradiance properties.

**Consequence for §3–4.**
- Kay–Wald give KMS **only on a horizon-generated subalgebra**. Takesaki's argument then identifies
  the modular group of that subalgebra's weak closure, not of the full wedge algebra.
- The full-wedge KMS statement needed for exact BW is the **double-KMS statement of Gérard's
  Theorem 1.1**, or Sanders' restriction to M⁺ ∪ M⁻, as restated in their introductions. Its
  precise algebra still needs checking in their proofs.
