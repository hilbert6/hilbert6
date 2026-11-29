# Scout memo: exact Bisognano–Wichmann from modular nuclearity instead of distal split (2026-11-25)

Exploration only: no blueprint, Lean or website changes. Literature claims marked *(check)* are from
memory or from secondary citations and need verifying against the originals before any blueprint work.

## Question

The Restriction on `thrm:bisognano-wichmann-internal` (BW-a) says exact Bisognano–Wichmann (BW),
Δ_{W_R}^{it} = U(b(−2πt)), is Brunetti–Guido–Longo (BGL, Rev. Math. Phys. 7 (1995) 57–71)
Theorem 2.3 with Corollary 2.8 under the distal split property. Can the modular nuclearity
condition take the place of distal split?

## Short answer

Yes as a hypothesis, no as a shortcut.

- **Modular nuclearity implies split.** Buchholz–D'Antoni–Longo (BDL, CMP 129 (1990) 115,
  Propositions 1.1 and 2.3, as cited by BDL 2007 and Buchholz–Lechner 2004): if, for O₁ ⊂⊂ O₂,
  the map Θ: R(O₁) → H, A ↦ Δ_{O₂}^{1/4} A Ω, is nuclear, then R(O₁) ⊂ R(O₂) is split.
  - Modular nuclearity for all sufficiently distant pairs therefore gives distal split.
  - BGL Corollary 2.8 then applies unchanged, and with Theorem 2.3 it gives exact BW for the given U.
- **It does not shorten the proof.** Modular nuclearity enters only through split, so the dominant
  cost stays exactly where it is:
  - BGL Corollary 1.8, Moore's measurable cohomology of Polish group extensions;
  - the universal cover P̃ and the Lie-group facts of BGL Lemmas 2.5–2.6.

  It adds one theorem, nuclearity ⇒ split, on top.
- **Strength of the assumption.** Modular nuclearity is at least as strong as distal split. The
  converse is not known in general *(check)*.
  - Both hold in free massive theories.
  - Modular nuclearity is the condition used in Buchholz–Lechner and Lechner's constructions of
    two-dimensional models, so it is physically well motivated.
  - Choosing it over distal split costs generality, not plausibility.

## Where split is used, and what a nuclearity route would have to supply

BGL Corollary 2.8 is proved as BGL 1993 (CMP 156) Theorem 3.1 *(check)*. The mechanism, as I
understand it:
1. Split (Doplicher–Longo, Invent. Math. 73 (1984)) makes the group of internal symmetries (unitaries
   fixing Ω and normalizing every R(O)) compact in the strong topology *(check exact hypotheses)*.
2. For two covariant representations U and U_mod of P̃, g ↦ U_mod(g)U(g)* is a continuous homomorphism
   of P̃ into that compact group.
3. P̃ has no non-trivial continuous homomorphisms into compact groups, so U = U_mod.

So the property really needed is **compactness of the internal symmetry group**. A nuclearity route
could try to get it directly, skipping split and type I factors:
- an internal symmetry V commutes with the wedge and diamond modular objects, so V Θ(A) = Θ(V A V*);
- a nuclear Θ is compact, so the internal symmetries act equicontinuously on a dense set;
- that suggests strong compactness.

This is speculation, an argument in the style of Buchholz–Doplicher–Longo's Noether paper, and it
needs a dedicated pass.

## A possible cheaper target relative to the given U

BW-a already gives Z(t) = Δ_{W_R}^{it} U(b(2πt)), a strongly continuous internal one-parameter group
commuting with the translations, the boosts of W_R and all wedge modular objects. Three facts would
give Z ≡ 1 without constructing U_mod:
- With r the rotation by π that maps W_R to W_L = W_R′, essential duality R(W_R)′ = R(W_L) gives
  Δ_{W_L}^{it} = Δ_{W_R}^{−it}, and b_{W_L}(s) = b_{W_R}(−s), so Z_{W_L}(t) = Z_{W_R}(−t).
- Covariance gives Z_{W_L}(t) = U(r) Z_{W_R}(t) U(r)*.
- So **if Z commutes with U(r)**, then Z(t) = Z(−t), hence Z(2t) = Z(t)Z(−t) = 1 and Z ≡ 1.

The open step is Z commuting with the Lorentz part of U (beyond the W_R boosts).
- This is where BGL use the group cohomology.
- Whether compactness, from split or nuclearity, gives that commutation directly, without
  Corollary 1.8, is the question to scout next. If it does, exact BW would cost:
  - essential duality, which BGL get from (MC) through BGL 1993 Theorem 2.3(i);
  - compactness of the internal symmetries;
  - a short argument;

  and not Moore cohomology.
- Caution: a compact group has non-trivial one-parameter subgroups (a U(1) gauge group), so
  compactness alone does not kill Z. The Lorentz commutation, or something equivalent, must come
  from somewhere.

## Formalization cost compared

| Hypothesis | Statable with the library today? | Extra theory to reach BGL Cor. 2.8 |
|---|---|---|
| Distal split | No: needs type I factors and intermediate factors, absent from Mathlib and the library | Split ⇒ compact internal symmetries (Doplicher–Longo), or the BGL 1993 argument |
| Modular nuclearity | Nearly: Δ^{1/4} exists through the library's functional calculus; needs nuclear maps between Banach spaces (Mathlib has little) | BDL 1990 nuclearity ⇒ split (normal product states, Buchholz–D'Antoni–Fredenhagen), then as for split; or a direct nuclearity ⇒ compactness argument |

Modular nuclearity is easier to *state* in this library than split, because it lives entirely in
the modular theory already formalized. It is not easier to *use* unless the direct compactness
argument works.

## Recommendation

1. Modular nuclearity is a legitimate replacement for distal split; it implies it.
2. Either way, the BGL route stays research-scale because of Corollary 1.8.
3. Before choosing, scout two things:
   - BGL 1993 Theorem 3.1 and Doplicher–Longo 1984, for the exact hypotheses of "split ⇒ compact
     internal symmetries";
   - whether compactness plus (MC) gives Z commuting with U(r), the cheaper target above.

   If that works, modular nuclearity becomes attractive: it is statable with existing modular
   objects and may lead to compactness directly.
4. Candidate hypothesis bundle for an exact BW theorem:
   - (MC) for the right wedge, which is already in BW-a;
   - modular nuclearity for distant double-cone pairs, as a new definition, which is a design
     decision for the user;
   - essential duality, either as a hypothesis or derived from (MC).

## Sources

- BDL 1990: Buchholz, D'Antoni, Longo, "Nuclear maps and modular structures II", CMP 129 (1990)
  115–138.
- BDL 2007: Buchholz, D'Antoni, Longo, "Nuclearity and thermal states in conformal field theory",
  arXiv:math-ph/0603083.
- Buchholz, Lechner, "Modular nuclearity and localization", arXiv:math-ph/0402072.
- Brunetti, Guido, Longo, Rev. Math. Phys. 7 (1995) 57–71, arXiv:funct-an/9401002; and CMP 156
  (1993) 201–219.
- Doplicher, Longo, "Standard and split inclusions of von Neumann algebras", Invent. Math. 75
  (1984) 493–536 *(check: the design memo cites volume 73)*.
- Morinelli, "An algebraic condition for the Bisognano–Wichmann property", arXiv:1604.04750; and
  arXiv:1703.06831.
- Yngvason, Lett. Math. Phys. 31 (1994) 127–141 (counterexamples to unconditional BW).
