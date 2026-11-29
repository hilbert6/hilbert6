# Scout memo: does compactness of the internal symmetries force Z to commute with U? (2026-11-25)

Follow-up to `scout-bw-modular-nuclearity-2026-11-25.md`. Exploration only: no blueprint, Lean or
website changes.

Sources read: the arXiv v1 texts (LaTeXML HTML) of Brunetti–Guido–Longo (BGL), "Modular structure
and duality in conformal QFT", CMP 156 (1993), arXiv:funct-an/9302008; and BGL, "Group
cohomology, modular theory and space-time symmetries", arXiv:funct-an/9401002. Doplicher–Longo
(DL), Invent. Math. 75 (1984) 493–536, was **not** accessible; its content below is as BGL and
Fewster (arXiv:1601.06936) cite it. Claims marked *(check)* rest on such citations or on my own
reconstruction.

## 1. What BGL 1993 Theorem 3.1 actually does

- **Hypothesis (b), "distal split":** there are regions O₁ ⊂ O₂′ such that R(O₁) and R(O₂)
  generate a W*-tensor product. As BGL state it, this is **one pair of regions**, not all distant
  pairs *(check against the journal version)*.
- **Statement:** there is only one covariant unitary representation of P₊↑ on H fixing Ω.
- **Proof, in four sentences:**
  1. Distal split implies that the internal symmetry group 𝒢 is **compact and commutes with any
     action of P₊↑ by automorphisms**, citing DL 1984 with no further argument.
  2. For covariant U and V, ad U(g)V(g)* lies in 𝒢, so it defines an action of P₊↑ on 𝒢.
  3. P₊↑ has no non-trivial finite-dimensional representations and 𝒢 is compact, so that action
     is trivial.
  4. So U(g)V(g)* is a one-dimensional representation of P₊↑, hence 1.
- **Lemma 3.2 of the same paper** uses the same imported fact directly: "assumption (b) implies
  that the internal symmetries commute with any action of P₊↑ by automorphisms [DL]". It also uses
  that the wedge unitaries z_t^W implement internal symmetries, which comes from modular covariance.
- **BGL 1995 Corollary 2.8** is "identical to Theorem 3.1 in [1993]", lifted to the universal
  cover P̃. Theorem 2.3 there gets z ≡ 1 by the same device: z(t) is central and independent of W,
  and essential duality gives z(t) = z(−t).

## 2. The answer: yes, and it bypasses the group cohomology

The library's BW-a gives Z(t) = Δ_{W_R}^{it} U(b(2πt)), a strongly continuous one-parameter group
with `IsInternalSymmetry` (it fixes Ω and normalizes every region algebra). Then:

1. **(DL, via split) Internal symmetries commute with the Poincaré action.** For every g, the
   automorphism ad U(g) ∘ ad Z(t) ∘ ad U(g)⁻¹ is again an internal symmetry, and by DL it equals
   ad Z(t). Both U(g)Z(t)U(g)* and Z(t) fix Ω and implement the same automorphism; since Ω is
   cyclic, the implementer is unique. Hence **U(g) Z(t) U(g)* = Z(t) for all g**, in particular
   for the rotation r by π that maps W_R onto W_L = W_R′.
2. **Essential duality**, R(W_R)′ = R(W_L), gives Δ_{W_L}^{it} = Δ_{W_R}^{−it}. Together with
   b_{W_L}(s) = b_{W_R}(−s) and covariance under r, this gives Z(t) = U(r)Z(t)U(r)* = Z(−t).
3. Hence Z(2t) = Z(t)Z(−t) = 1, so **Z ≡ 1**: exact Bisognano–Wichmann for the given U.

This route needs **no Moore cohomology, no universal cover and no U_mod**. The hypotheses are:
- (MC) for the right wedge, as in BW-a;
- essential duality for the wedge, which BGL 1993 Theorem 2.3(i) derives from (MC) and the
  library does not have yet;
- the DL fact: split implies that internal symmetries form a compact group commuting with the
  spacetime symmetries.

**Why the DL fact should hold** (my reconstruction, *check against DL 1984*):
- P₊↑ acts on the compact group 𝒢 continuously by automorphisms.
- For a compact group, the identity component of its automorphism group acts by inner
  automorphisms on the connected part (finite products of compact simple Lie factors, tori whose
  automorphism groups are discrete) *(check)*.
- So a connected group P that admits no non-trivial continuous homomorphism into a compact group
  acts trivially. P₊↑ is connected and simple modulo translations, with no non-trivial
  finite-dimensional unitary representations.
- The property used is therefore a property of the **symmetry group**: no non-trivial continuous
  homomorphism into a compact group. Compactness of 𝒢 alone is not enough.

**Compactness is where split, or nuclearity, enters.** Modular nuclearity for the pair (O₁, O₂)
implies split for that pair (BDL 1990), so in BGL's single-pair form of (b), **modular nuclearity
for one suitable pair would suffice** *(check that DL's compactness needs only one split pair plus
Reeh–Schlieder)*.

## 3. Transfer to curved spacetime: what carries over and what does not

The argument above has three ingredients. Each has to be re-examined for a region O (playing W_R)
in a spacetime M with isometry group G acting by U.

| Ingredient | Minkowski | Curved spacetime |
|---|---|---|
| A. BW-a: Δ_O^{it} = Z(t)·(geometric flow), with Z an internal symmetry | Borchers' theorem, from lightlike translations with positive energy | **Main obstacle.** Generic M has no translations and no positive energy. For a bifurcate Killing horizon the natural flow is the Killing boost, but Borchers' half-sided translations do not exist in general. A replacement is modular covariance as a hypothesis, as Guido–Longo–Roberts–Verch (RMP 13 (2001) 125) do in curved spacetimes with bifurcate Killing horizons *(check)*. Then Z is defined relative to the Killing flow and the question is only whether it is trivial. |
| B. Compactness of internal symmetries, and commutation with the geometric action | DL from distal split | **Compactness:** modular nuclearity needs no Hamiltonian, only Ω cyclic and separating for R(O₂). This is why it is the natural condition here (Lechner–Sanders, "Modular nuclearity: a generally covariant perspective", Axioms 5 (2016) 5). Energy nuclearity, and the usual route to split, need a Hamiltonian, available only in ultrastatic spacetimes (Verch 1993; Fewster 2016 reduces to that case). **Commutation:** holds only if G, or the subgroup used, has **no non-trivial continuous homomorphism into a compact group**. This fails for many isometry groups: SO(3) in Schwarzschild or static spherically symmetric spacetimes; ℝ × SO(3) has compact factors. It holds for de Sitter SO₀(1,4) and anti-de Sitter (non-compact simple). |
| C. Essential duality and a symmetry mapping O to its causal complement | rotation r by π; duality from (MC) | Needs an isometry (or at least a covariance unitary) mapping O onto O′ (or a region with algebra R(O)′), conjugating the flow of O to its inverse. In Schwarzschild–Kruskal the wedge reflection is not a time-orientation-preserving isometry. In de Sitter, rotations swap opposite wedges. Essential duality has to be assumed or derived from (MC) as in BGL. |

**Weaker sufficient condition.** Step 2 only needs Z to commute with **one** unitary U(r) that
conjugates the flow of O into the inverse flow of the complement. So the requirement on G can be
relaxed:
- it is enough that U(r) lies in a connected subgroup H with no non-trivial homomorphism into a
  compact group;
- or that the commutation of 𝒢 with ad U(r) is known for some other reason, e.g. if r has order 2
  and acts on a finite or abelian 𝒢 *(this would need its own argument; order-2 automorphisms of a
  compact group need not be trivial)*.

**Consequence for de Sitter** (SO₀(1,4) acting, wedges = regions bounded by bifurcate Killing
horizons, Bunch–Davies-like vacuum):
- A, B and C all look available.
- Borchers' step A is the gap; there are no translations.
- The established result there is Borchers–Buchholz (CMP 1999), who obtain the modular flow from a
  geodesic KMS condition *(check)*.
- An "MC + modular nuclearity ⇒ exact BW" theorem looks plausible for de Sitter. For Schwarzschild
  it fails at B, because of the compact SO(3).

## 4. Summary

1. **Yes, for Minkowski.** Compactness of the internal symmetry group, together with the DL fact
   that internal symmetries commute with any action of a group like P₊↑ by automorphisms, forces Z
   to commute with U. With essential duality, Z ≡ 1. This is BGL 1993 Lemma 3.2 and Theorem 3.1's
   mechanism, and it avoids BGL 1995's cohomology.
2. **Modular nuclearity can supply the compactness**, through nuclearity ⇒ split (BDL 1990), and
   possibly for a single pair of regions.
3. **The commutation is not about compactness alone.** It needs the spacetime symmetry group (at
   least the part containing the duality-flipping element) to have no non-trivial homomorphisms
   into compact groups. In curved spacetime this is a real restriction: fine for de Sitter, not for
   spacetimes with compact isometry factors.
4. **In curved spacetime, the harder gap is A.** Without translations, Borchers' theorem is
   unavailable, so the "up to an internal symmetry" statement itself must come from a hypothesis
   (modular covariance with respect to a Killing flow) rather than from positive energy.

## 5. Suggested next steps (scouting only)

- Read DL 1984 (Invent. Math. 75, §10 or wherever the gauge-group results are) for the exact
  hypotheses of "split ⇒ 𝒢 compact and commuting with spacetime automorphisms": one split pair or
  many; Ω cyclic and separating for which algebras; separability.
- Read Lechner–Sanders 2016 for modular nuclearity in a generally covariant setting, and whether it
  gives split for a single pair without a Hamiltonian.
- Read Guido–Longo–Roberts–Verch 2001 for modular covariance in curved spacetimes with bifurcate
  Killing horizons, the closest existing analogue of (MC) plus split there.
- For a Minkowski formalization: essential duality from (MC) (BGL 1993 Theorem 2.3(i)) is the one
  missing piece on the library side, besides DL's compactness and commutation, which would be a
  stated hypothesis or a substantial separate development.
