# Scout memo: internal symmetries from one split or modularly nuclear pair (2026-11-25)

Follow-up to `scout-bw-split-compactness-2026-11-25.md`. Exploration only: no blueprint, Lean or
website changes.

**Sources:**
- **DL:** Doplicher–Longo, "Standard and split inclusions of von Neumann algebras", Invent. Math.
  75 (1984) 493–536. Read from the attached PDF; the volume is 75, not 73.
- **LS:** Lechner–Sanders, "Modular nuclearity: a generally covariant perspective", Axioms 5 (2016) 5,
  arXiv:1511.09027 v1. Read through a fetch agent; §6 and the references could not be read.
- **BL:** Buchholz–Lechner, "Modular nuclearity and localization", Ann. Henri Poincaré 5 (2004)
  1065–1080, arXiv:math-ph/0402072.
- **BDL:** Buchholz–D'Antoni–Longo, CMP 129 (1990) 115–138. Not accessed; cited through BL.

## 1. Doplicher–Longo: the exact statements

**Definitions (DL §1).**
- A W*-inclusion (A, B) with vector Ω is **standard** if Ω is cyclic and separating for A, B
  and the relative commutant A′ ∧ B (Def. 1.1).
- It is **split** if there is a type I factor N with A ⊂ N ⊂ B (Def. 1.4).
- **Aut(Λ)** is the group of automorphisms of B that leave A globally stable and the state
  ω = (·Ω, Ω) invariant (§2). Its topology is strong convergence on the predual, equivalently the
  strong operator topology on the standard implementing unitaries.

**Theorem 3.1.** "Let Λ be a standard split W*-inclusion. Aut(Λ) is compact and metrizable."
- This is a statement about **one** inclusion.
- The proof restricts Aut_{ω}(N_Λ) of the canonical type I factor N_Λ (Theorem 2.1) and uses
  Lemma 3.2: the ω-preserving automorphisms of a type I factor form a compact group.

**§10, setting of Theorem 10.4** (verbatim in substance, DL p. 531):
- An inclusion-preserving map O ↦ 𝔉(O) from double cones to von Neumann algebras on H.
- A continuous unitary representation U of the covering group 𝒫̃ of the Poincaré group, and a unit
  vector Ω, such that:
  1. U(L)Ω = Ω;
  2. U(L)𝔉(O)U(L)⁻¹ = 𝔉(LO);
  3. "for **some** O₁, O₂ ∈ 𝒦, O₁ ⊂ O₂, Λ = (𝔉(O₁), 𝔉(O₂), Ω) is a standard split W*-inclusion."
- G_max is the group of all unitaries U on H with UΩ = Ω and U𝔉(O)U⁻¹ = 𝔉(O) for every
  double cone O (eq. 10.12).

**Theorem 10.4.** "With the assumptions above, the gauge group G_max commutes elementwise with the
Poincaré transformations U(𝒫̃)." The proof:
1. G_max is identified with a closed subgroup of Aut(Λ), so it is compact in the strong operator
   topology (Theorem 3.1).
2. The centre Z of G_max″ is purely atomic.
3. Each U(L) induces an automorphism of G_max, hence of Z. Since L ↦ U(L) is continuous and 𝒫̃ is
   connected, the action on the atomic Z is trivial.
4. For a minimal projection P in Z, P G_max″ is a full matrix algebra B(H_P) with H_P
   finite-dimensional. U(L) then induces a finite-dimensional unitary representation of 𝒫̃.
5. 𝒫̃ "does not have non trivial finite dimensional unitary representations", so the action is
   trivial and U(L) ∈ G_max′.

**Footnote 7, the abstract principle:** "if G is a connected locally compact group which admits no
nontrivial finite dimensional unitary representation, and K is a compact group, there is no
nontrivial action of G on K". (Ignore the "Compare also [15, Th. 2.1]" pointer.)

**What this settles:**
- **One standard split pair suffices.** Nothing is assumed about other pairs, about distal
  separation, or about duality.
- **"Standard" is essential:** Ω must also be cyclic and separating for the relative commutant
  𝔉(O₁)′ ∧ 𝔉(O₂).
- **Compactness of G_max** needs only the one pair. G_max embeds into Aut(Λ) because an element
  trivial on 𝔉(O₂) and fixing Ω is 1, by cyclicity of Ω for 𝔉(O₂) (Reeh–Schlieder).
- **Commutation is a property of the symmetry group:** it must be connected, locally compact,
  continuously represented, and without non-trivial finite-dimensional unitary representations.
  Compactness of G_max is necessary for the argument but not sufficient on its own.
- **The library's `IsInternalSymmetry`** (fixes Ω, normalizes R(B) for every diamond B) is
  exactly membership in G_max. So BW-a's Z(t) ∈ G_max.

**Consequence for Minkowski (sharpening the previous memo).** Exact BW follows from BW-a under:
- one standard split pair of diamonds;
- U strongly continuous on P₊↑ (P₊↑ itself is connected with no non-trivial finite-dimensional
  unitary representations, so the cover is not needed);
- essential duality for the right wedge.

Then U(r)Z(t)U(r)* = Z(t) by Theorem 10.4, Z(t) = Z(−t) by duality, so Z ≡ 1. Standardness of the
pair is automatic in a covariant vacuum representation:
- Ω is cyclic and separating for diamond algebras by Reeh–Schlieder, which the library has.
- The relative commutant contains R(O₃) for a diamond O₃ ⊂ O₂ spacelike to O₁ (locality), so Ω is
  cyclic for it. It is separating because the relative commutant is contained in R(O₂).

The only genuinely new hypothesis is "the inclusion is split".

## 2. Lechner–Sanders and Buchholz–Lechner: modular nuclearity

**Original condition (BDL, as restated by LS §1 and BL §2).** For Õ ⊂ O, with Ω cyclic and
separating for M(O), the map Ξ: M(Õ) → H, A ↦ Δ_O^{1/4} A Ω, is nuclear: a norm limit of a
summable series of rank-one maps. This is a condition on **one pair**.

**Nuclear ⇒ split.**
- BL cite BDL 1990 Thm. 3.3: modular nuclearity implies that the inclusion is split. Their
  hypotheses are Ω cyclic and separating and both algebras factors.
- BL Prop. 2.2 also show that the split inclusion is **standard**, with Ω cyclic and separating for
  the relative commutant, which is the hyperfinite III₁ factor in their setting.
- Conversely, split implies only that Ξ is compact. So nuclearity is strictly the stronger
  condition *(check BDL for whether the factor hypothesis can be dropped)*.

**LS's generally covariant version.**
- **Framework:** Brunetti–Fredenhagen–Verch locally covariant QFT, with the time-slice axiom.
- **The condition** is defined per state ω, with Δ_ω^α for α ∈ (0, ½).
- **The norm** is the ℓ^p quasi-norm of approximation numbers, for all p > 0.
- **Quantified over all compact inclusions Õ ⊂ O** (Definition 2.4, the "modular ℓ^p-condition"),
  which is stronger than the one-pair BDL condition.
- **Lemma 2.5:** the condition is stable under pullback by morphisms.
- **Thm. 2.13:** it transfers between spacetimes with diffeomorphic Cauchy surfaces by spacetime
  deformation, for states related by the induced isomorphism.
- **Main result (Thm. 5.1):** every quasi-free Hadamard state of the real free scalar field, with
  arbitrary potential, on any globally hyperbolic spacetime satisfies the modular ℓ^p-condition.
  - The proof deforms to an ultrastatic spacetime and uses Verch's energy nuclearity there.
  - Some non-Hadamard states satisfy it too, so the condition is not equivalent to Hadamard.
- **The point of the condition:** energy nuclearity "cannot be used on general curved spacetimes
  because of the appearance of the Hamiltonian", while modular nuclearity involves only objects
  defined for any state and region.
- Neither LS nor BL discuss internal symmetries or gauge groups.

## 3. The chain for curved spacetime

For a theory on a spacetime M with isometry group G_iso, a state ω with GNS (H, π, Ω), and a
continuous unitary representation U of a connected subgroup H ⊂ G_iso implementing the isometries
and fixing Ω:
1. **One modularly nuclear pair** Õ ⊂ O, available for free scalar Hadamard states by LS Thm. 5.1.
   - BDL gives a split pair, provided the local algebras are factors (true for free fields in
     these states *(check)*).
   - BL-type arguments make the pair standard, provided Ω is cyclic for the relevant local algebras
     *(Reeh–Schlieder in curved spacetime holds for analytic states and some Hadamard states;
     check, e.g. Strohmaier–Verch–Wollenberg, Sanders)*.
2. **DL Thm. 3.1:** G_max(ω), the unitaries fixing Ω and normalizing every local algebra, is compact.
3. **DL Thm. 10.4 with footnote 7:** G_max commutes with U(H), **provided H is connected, locally
   compact, continuously represented, and has no non-trivial finite-dimensional unitary
   representations.** DL's proof uses nothing about Minkowski space beyond these properties.
4. **Killing Z**, the curved analogue of BW-a: if the modular group of a wedge-like region W equals
   Z(t)·(Killing flow) with Z ∈ G_max, and some r ∈ H maps W to its causal complement, conjugating
   the flow to its inverse, then essential duality gives Z ≡ 1.

**Where this works and where it does not.**
- **De Sitter.** H = SO₀(1,4) is connected, non-compact, simple, with no non-trivial
  finite-dimensional unitary representations. Wedges are bounded by bifurcate Killing horizons, and
  rotations swap opposite wedges. Steps 1–4 look available, given modular covariance for step 4's
  premise and essential duality.
- **Anti-de Sitter.** Similar, with the usual caveats about global hyperbolicity.
- **Schwarzschild/Kruskal and static spherically symmetric spacetimes.** H is at most ℝ × SO(3)
  and has non-trivial finite-dimensional unitary representations (characters of ℝ, all of SO(3)).
  Theorem 10.4 does not apply. Moreover, the wedge-swapping map of Kruskal is not a
  time-orientation-preserving isometry. Exact BW there needs a different argument: Kay–Wald
  uniqueness, or a direct KMS characterization.
- **Generic spacetimes** have no isometries, so there is no Bisognano–Wichmann statement to make.

**The "up to Z" step remains the main gap in curved spacetime.** Borchers' theorem uses lightlike
translations with positive energy. Without them, the BW-a analogue must come from a modular
covariance hypothesis with respect to the Killing flow, as in Guido–Longo–Roberts–Verch, RMP 13
(2001) 125, which was not read *(check)*. Modular nuclearity does not help with that step; it only
supplies compactness of G_max and thus, through DL, the commutation in step 3.

## 4. Answers

1. **Hypotheses for compactness (DL Thm. 3.1 applied to G_max):** one inclusion
   (R(O₁), R(O₂), Ω) that is split and standard, i.e. Ω cyclic and separating for R(O₁), R(O₂) and
   R(O₁)′ ∧ R(O₂). G_max embeds closed in Aut(Λ) by cyclicity of Ω for R(O₂).
2. **Hypotheses for commutation (DL Thm. 10.4):**
   - the above;
   - a continuous unitary representation of a connected locally compact symmetry group, fixing Ω
     and covariant for the net;
   - that group has no non-trivial finite-dimensional unitary representations.
3. **Modular nuclearity of one pair** gives split for that pair (BDL Thm. 3.3, for factors), and
   the split inclusion is standard (BL Prop. 2.2). So one modularly nuclear pair can replace one
   split pair. LS establish the condition for all compact pairs, for free scalar Hadamard states on
   every globally hyperbolic spacetime.

## 5. If this is ever formalized (Minkowski first)

- **New hypothesis (a design decision):** either "some diamond inclusion is split", which needs type
  I factors, or "some diamond inclusion is modularly nuclear", which needs nuclear maps and Δ^{1/4}
  from the library's functional calculus.
- **Developments:**
  - **Theorem 3.1:** compactness of Aut(Λ). It needs the canonical type I factor (Theorem 2.1) and
    standard implementations; large.
  - **Theorem 10.4 / footnote 7:** compact group structure (Peter–Weyl, atomic centre), P₊↑ having
    no finite-dimensional unitary representations; large.
  - **BDL nuclear ⇒ split:** large.
  - **Essential duality from (MC):** moderate.
- **The cheapest honest form:** state "G_max is compact and commutes with U(P₊↑)" as a hypothesis
  structure, with a docstring citing DL Thms. 3.1 and 10.4. Then Z ≡ 1 follows from BW-a plus
  essential duality in a few lemmas. A **Restriction** line would record that the hypothesis is
  the conclusion of DL under a standard split, or modularly nuclear, pair.
