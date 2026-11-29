# Design note: exact Bisognano–Wichmann, the KMS route vs the modular-nuclearity route (2026-11-25)

Consolidates five scout memos, which keep the full quotations and source details:
- `scout-bw-modular-nuclearity-2026-11-25.md`: modular nuclearity in place of distal split;
- `scout-bw-split-compactness-2026-11-25.md`: Brunetti–Guido–Longo 1993/1995;
- `scout-dl-compactness-lechner-sanders-2026-11-25.md`: Doplicher–Longo 1984, Lechner–Sanders,
  Buchholz–Lechner;
- `scout-glrv-bkh-modular-2026-11-25.md`: Guido–Longo–Roberts–Verch;
- `scout-kay-wald-kms-2026-11-25.md` and `scout-de-sitter-kms-nuclearity-2026-11-25.md`: Kay–Wald,
  Sanders, Gérard; Borchers–Buchholz, Bros–Moschella, Bros–Epstein–Moschella.

Exploration and design only. Every new hypothesis below is a definition or axiom-structure field,
which is a design decision for the user. Items marked *(check)* rest on secondary citations or on
partial reading.

## 1. Starting point in the library

`Hilbert6/AQFT/HaagKastler/BisognanoWichmann.lean` proves BW-a
(`IsCovariantVacuumRep.bisognanoWichmann_internal`):
- **Hypothesis:** modular covariance for the right wedge (`IsWedgeModularCovariant`). It is
  **region-level**: Δ^{it} R(B) Δ^{−it} = R(b(−2πt)B) as sets, for every diamond B.
- **Conclusion:** Δ_{W_R}^{it} = Z(t) U(b(−2πt)), where Z is a strongly continuous one-parameter
  group with `IsInternalSymmetry` (it fixes Ω and normalizes R(B) for every diamond B). Z commutes
  with the translations, the boosts of W_R and all wedge modular objects.
- **Where each part comes from:**
  - Z ∈ G_max, Z a group, and Z commuting with the boosts all follow from MC plus covariance alone.
  - **Borchers' theorem contributes only the commutation of Z with the translations**, which
    neither route below needs.

Unconditional exact BW is false for Haag–Kastler nets (Yngvason 1994). Every route adds a
hypothesis.

## 2. The two routes

### Route K (KMS)

**Hypothesis.** Ω is KMS for the geometric flow (boosts, Killing flow) **on the full wedge von
Neumann algebra** R(W), at inverse temperature 2π/κ (κ = 1 for Minkowski boosts in rapidity units).
This is an **element-level** statement, ω(a α_{iβ}(b)) = ω(ba), not a region-level one.

**Argument:**
1. Takesaki's uniqueness theorem (a KMS flow on a faithful normal state is the modular flow) gives
   Ad Δ^{it} = Ad U(flow(−2πt/κ)) on R(W), element by element. It needs Ω cyclic and separating
   for R(W); separation is automatic from KMS.
2. X = Δ^{it}U(flow(2πt/κ)) fixes Ω and commutes with R(W). Since Ω is cyclic for R(W), X = 1.
3. Hence **Δ^{it} = U(flow(−2πt/κ)) exactly**. There is no Z, no split, no duality and no symmetry
   group condition.

**What it adds to the library:**
- **Hypothesis (design decision):** `IsWedgeKMS`, the vacuum state is KMS for t ↦ Ad U(b(t)) on
  R(W_R) at β = 2π. The library's `IsKMSState` is for C*-flows, so this needs a von Neumann or
  vector-state version.
- **Theorem to prove:** Takesaki's uniqueness, KMS flow = modular flow. The library has only the
  converse (`isKMSState_modularAutomorphism`, the vector state is KMS for the modular flow). The
  strip and correlation machinery exists (`IsKMSState.correlation_eqOn` for C*-flows, strip functions);
  scope to check. Moderate size.
- **Not needed:** BW-a, Borchers, essential duality, split.
- **Caveat:** in Minkowski, wedge KMS for boosts is **equivalent** to exact BW, by the library's
  Takesaki direction plus the uniqueness above. So Route K there is a reformulation, not a
  weakening. Its value is in curved spacetime, where KMS (Hawking–Unruh) is the hypothesis that
  model-level theorems establish.

### Route N (modular covariance + modular nuclearity, via Doplicher–Longo)

**Hypotheses:**
- (MC) region-level modular covariance for a wedge-like region W relative to the geometric flow;
- (N) **one** inclusion of local algebras that is modularly nuclear, or split;
- (G) the symmetry representation U is continuous on a connected locally compact group H with
  **no non-trivial finite-dimensional unitary representations**, and H contains an element r mapping
  W onto its causal complement W′ while conjugating the flow to its inverse;
- (D) essential duality, R(W)′ = R(W′).

**Argument:**
1. (MC) and covariance make Z(t) = Δ_W^{it}U(flow(2πt/κ)) an internal symmetry and a one-parameter
   group. This is BW-a without Borchers, and it works verbatim with a Killing flow.
2. (N) gives compactness of G_max:
   - Modular nuclearity of A ↦ Δ_{O₂}^{1/4}AΩ on R(O₁) implies that the inclusion
     (R(O₁), R(O₂), Ω) is split (Buchholz–D'Antoni–Longo 1990 Thm. 3.3 as cited by Buchholz–Lechner,
     for factors). It is **standard**: Ω is cyclic and separating for R(O₁), R(O₂) and
     R(O₁)′ ∧ R(O₂) (Buchholz–Lechner Prop. 2.2).
   - Doplicher–Longo Thm. 3.1: Aut(Λ) of one standard split inclusion is compact and metrizable.
     G_max embeds as a closed subgroup, because Ω is cyclic for R(O₂).
3. (G): Doplicher–Longo Thm. 10.4 and footnote 7 say G_max commutes elementwise with U(H). The
   proof: the centre of G_max″ is atomic, U acts on each finite block by a finite-dimensional
   unitary representation of H, and these are trivial. So U(r)Z(t)U(r)* = Z(t).
4. (D) gives Δ_{W′}^{it} = Δ_W^{−it}, so Z(t) = U(r)Z(t)U(r)* = Z(−t). Then Z(2t) = Z(t)Z(−t) = 1,
   **so Z ≡ 1**.

This bypasses Brunetti–Guido–Longo 1995's Moore cohomology and the universal cover entirely.
Brunetti–Guido–Longo 1993 Lemma 3.2 and Theorem 3.1 use the same Doplicher–Longo mechanism.

**What it adds to the library:**
- **Hypotheses (design decisions), one of:**
  - **(N-split):** "some diamond inclusion is standard split". Needs type I factors, which neither
    Mathlib nor the library has.
  - **(N-nuc):** "some diamond inclusion is modularly nuclear". Needs nuclear maps between Banach
    spaces (Mathlib has little) and Δ^{1/4}, available through the library's functional calculus.
    Easier to state.
  - **(N-DL), the cheapest honest form:** a hypothesis structure "G_max is compact and commutes
    elementwise with U", with a **Restriction:** line citing Doplicher–Longo Thms. 3.1 and 10.4
    under a standard split, or modularly nuclear, pair.
- **Theorems to prove:**
  - essential duality for the wedge from (MC). Brunetti–Guido–Longo 1993 Thm. 2.3(i); also a theorem
    in de Sitter (Borchers–Buchholz Prop. 6.1). Moderate. Or assume (D).
  - With (N-DL): the four-step argument above. Small, on top of BW-a.
  - With (N-split) or (N-nuc): Doplicher–Longo Thm. 3.1 (canonical type I factor, compactness), Thm.
    10.4 (compact group structure, atomic centre, P₊↑ having no finite-dimensional unitary
    representations), and Buchholz–D'Antoni–Longo nuclear ⇒ split. Each is large;
    research-programme scale.

## 3. Comparison by spacetime

### Minkowski (the library's current setting)

| | Route K | Route N |
|---|---|---|
| Physical status | Wedge KMS ⇔ exact BW; holds for Wightman theories (Bisognano–Wichmann 1975) | One split or modularly nuclear pair holds for free fields and is standard physics (Buchholz; Buchholz–Wichmann nuclearity ⇒ split) |
| Symmetry condition (G) | not needed | P₊↑ qualifies (connected, no non-trivial finite-dimensional unitary representations); r = rotation by π |
| Builds on BW-a | no | yes |
| New hypothesis | `IsWedgeKMS` | (N-DL), or (N-nuc) / (N-split) |
| New theorems | Takesaki uniqueness | essential duality (or assume it) + four short lemmas |
| Verdict | a reformulation of the goal | genuinely weaker hypotheses; recommended if exact BW is wanted in Minkowski |

### de Sitter (SO₀(1,4), wedges bounded by bifurcate Killing horizons)

| | Route K | Route N |
|---|---|---|
| Physical status | Bunch–Davies KMS for each wedge at the Gibbons–Hawking temperature (Bros–Moschella for free fields; Bros–Epstein–Moschella under a weak spectral condition *(check on which algebra)*). Borchers–Buchholz: geodesic KMS on wedge algebras ⇒ exact BW, J_W = reflection, wedge duality, β = 2π | Lechner–Sanders: modular nuclearity holds for every quasifree Hadamard free scalar state on any globally hyperbolic spacetime, hence for Bunch–Davies *(by specialization; check the mass range)* |
| Symmetry condition (G) | not needed | SO₀(1,4) qualifies; rotations swap opposite wedges |
| Essential duality | a theorem (Borchers–Buchholz Prop. 6.1) | needed; Borchers–Buchholz supply it under KMS, else assume |
| Library prerequisite | a de Sitter spacetime, wedges, an SO₀(1,4) net and covariance. **None exist** (`HaagKastlerCurved` has no modular structure or Killing wedges) | same |
| Verdict | what the literature proves | the model case where modular nuclearity does real work; suits general, non-free nets |

### Black-hole spacetimes (Schwarzschild–Kruskal; static or stationary bifurcate Killing horizons)

| | Route K | Route N |
|---|---|---|
| Physical status | **Theorem for free massive fields**: Hartle–Hawking–Israel state, Hadamard, restricts to a double KMS state at T = κ/2π on the two exterior wedges (Sanders 2015 static; Gérard Thm. 1.1 stationary, with a wedge reflection, mass ≥ m₀² > 0, compact connected bifurcation surface). **Kay–Wald 1991 alone gives KMS only on a horizon-generated subalgebra** (Thm. 4.2) and conjecture the full wedge. Interacting fields: open | Modular nuclearity holds for free Hadamard states (Lechner–Sanders) |
| Symmetry condition (G) | not needed | **fails**: the isometry group ℝ × SO(3) has non-trivial finite-dimensional unitary representations (GLRV §5 note this), and the Kruskal wedge swap is not time-orientation preserving |
| Non-existence | Kay–Wald Thms. 6.4–6.8: no Killing-invariant Hadamard state on Schwarzschild–de Sitter or on Kerr (under superradiance hypotheses) | n/a |
| Verdict | the only route found | does not apply |

**Generic spacetimes** have no isometries, hence no BW statement.

**Guido–Longo–Roberts–Verch** (bifurcate Killing horizons):
- They assume region-level geometric modular action **on horizon algebras only**, motivated by KMS
  at the Hawking temperature.
- They derive positive-energy horizon translations from it (Wiesbrock), the reverse of Borchers.
- They never consider an internal-symmetry factor. Their framework fits Route K's hypothesis
  restricted to the horizon; it does not supply the "up to Z" step, which needs no Borchers
  analogue anyway (§1).

## 4. Recommendation

1. **Minkowski, next step if exact BW is wanted:**
   - Route N with the (N-DL) hypothesis structure, plus either essential duality as a hypothesis or
     its derivation from (MC).
   - It reuses BW-a, adds one clearly cited hypothesis with a **Restriction:** line, and stays
     small.
   - Later work could replace (N-DL) by (N-nuc), proving Doplicher–Longo and Buchholz–D'Antoni–Longo,
     if the library wants modular nuclearity as the primitive.
2. **Route K as a separate theorem:** worth having (Takesaki uniqueness is independently useful),
   but in Minkowski it should be presented as the equivalence "wedge KMS ⇔ exact BW", not as a
   weaker hypothesis.
3. **Curved spacetime:** blocked first on infrastructure (Killing flows, wedges, modular objects in
   `HaagKastlerCurved`). When that exists:
   - de Sitter supports both routes; Route N is where modular nuclearity is natural.
   - Black holes support only Route K, justified at the model level by Sanders and Gérard, not by
     Kay–Wald alone.
4. **Design decisions for the user:**
   - (N-DL) vs (N-nuc) vs (N-split) as the Route N primitive;
   - essential duality as a hypothesis or a theorem;
   - the form of `IsWedgeKMS` (a von Neumann-algebra KMS predicate);
   - whether curved-spacetime BW is in scope at all.

## 5. Open checks

- Buchholz–D'Antoni–Longo 1990 Thm. 3.3: whether the factor hypothesis is needed for
  nuclear ⇒ split.
- Lechner–Sanders §5: the mass range, and its specialization to Bunch–Davies.
- Bros–Epstein–Moschella Thm. 2 and §5, and Bros–Moschella: whether KMS and BW are proved on wedge
  von Neumann algebras or only on polynomial algebras.
- Gérard §9–10 and Sanders §5: the precise algebra of the double-KMS statement, and cyclicity of
  Ω_HHI for an exterior wedge algebra (needed in Route K step 2).
- The library's `IsKMSState.correlation_eqOn` and strip lemmas against what Takesaki's uniqueness
  theorem needs.
