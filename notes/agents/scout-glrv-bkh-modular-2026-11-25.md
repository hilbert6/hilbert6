# Scout memo: Guido–Longo–Roberts–Verch on modular covariance at bifurcate Killing horizons (2026-11-25)

Follow-up to `scout-dl-compactness-lechner-sanders-2026-11-25.md`. Exploration only: no blueprint,
Lean or website changes.

**Source:** D. Guido, R. Longo, J. E. Roberts, R. Verch, "Charged sectors, spin and statistics in
quantum field theory on curved spacetimes", arXiv:math-ph/9906019 v1 (1999); Rev. Math. Phys. 13
(2001) 125–198. Chapters 1, 2, 4 and §5.1–5.2 were read in full from the arXiv PDF (text
extraction). The library's `BisognanoWichmann.lean` was read for comparison.

## 1. What GLRV assume and prove

**Setting (§4.1).**
- A spacetime with a bifurcate Killing horizon (bKh), after Kay–Wald: a four-dimensional globally
  hyperbolic (M, g) with a Killing flow τ_t, whose fixed set Σ is a two-dimensional acausal
  surface.
- The horizon is h = h_A ∪ h_B, with surface gravity κ: τ_t acts on h_A as U ↦ e^{κt}U (Eq. 4.2).
- The standing assumption is M = F ∪ P ∪ L ∪ R. Regions R and L are the right and left wedges.
  R_a, L_{−a} are wedges shifted along h_A (Eqs. 4.11, 4.14), and τ_t(R_a) = R_{e^{κt}a}
  (Lemma 4.1).
- Examples: Minkowski with boosts; de Sitter; Schwarzschild–Kruskal; Schwarzschild–de Sitter;
  parts of Kerr–Newman.

**Net assumptions (§4.2, Lemma 4.3):**
- (I) irreducibility;
- (II) additivity;
- (III) Haag duality, A(O⊥) = A(O)′ for diamonds.

Under these, the **horizon algebras** are intersections of wedge algebras (Lemma 4.3):
B^R_A(a, b) = A(R_a) ∩ A(R_b)′.

**The modular hypotheses** are stated **for the horizon algebras only**, as geometric actions on
the algebras, not as identities of unitaries:
- **(IV) Geometric modular group on the horizon:** (B^R_A(0,∞), Ω) is a standard pair and
  "Δ^{it}_{R,Ω} B^R_A(a,∞) Δ^{−it}_{R,Ω} = B^R_A(e^{−2πt/κ}a, ∞)" for all a > 0 and real t; the
  same holds for L with the opposite sign (Eqs. 4.22–4.23).
- **(V) Geometric modular conjugation on the horizon:** J_R B^R_A(a,∞) J_R = B^L_A(−∞,−a)
  (Eq. 4.24).

**Direction of the argument: the reverse of Borchers.**
- From (IV), (B^R_A(1,∞) ⊂ B^R_A(0,∞), Ω) is a half-sided modular inclusion.
- **Wiesbrock's theorem then constructs** unitary groups U^R(a) with positive spectrum, the
  lightlike translations along the horizon, satisfying Δ_R^{−it}U^R(a)Δ_R^{it} = U^R(e^{2πt}a)
  and J_R U^R(a) J_R = U^R(−a).
- Corollary 4.4: the horizon nets extend to conformal nets on S¹.
- Theorem 4.5: the conformal spin–statistics relation for horizon-localizable sectors.
- So in curved spacetime, positive-energy translations are an **output** of modular theory on the
  horizon, not an input. In Minkowski, Borchers goes the other way: translations in, modular
  action out.

**Where (IV) comes from (§4.2, p. 46):** "if Ω induces a KMS-state for the Killing flow at the
Hawking temperature on A(R), then (IV,i) follows by Lemma 4.3."
- (IV) is described as "a weak form of the Hawking–Unruh effect".
- The Hartle–Hawking state on Schwarzschild–Kruskal "should also satisfy all the assumptions"
  (citing Kay–Wald and Kay); Haag duality is not checked in full generality.

**§5, spacetimes with rotation symmetry:**
- assumptions (VI) Reeh–Schlieder for wedges, (VII) geometric modular conjugation
  J_W A(O) J_W = A(j_W O), and (VIII) covariance under the isometry group G↑₊, with
  J_W U(g) J_W = U(j_W g j_W);
- (IX) equality of local and global intertwiners.

They remark that in de Sitter-type examples "G↑₊ has no non-trivial finite dimensional
representations", "modular covariance makes sense", and geometric modular conjugation follows from
modular covariance. For spherically symmetric black holes (Schwarzschild-like, X × Sⁿ), "the group
admits one-dimensional representations and the wedges do not separate points".

**Absent from GLRV:**
- any statement of the form Δ^{it} = Z(t)·U(τ);
- any discussion of internal symmetries acting on the wedge modular group;
- any use of the split property or nuclearity.

Their gauge groups (§3.5) are compact groups of a field net, used for superselection theory.

## 2. Does it supply the "up to an internal symmetry" step? It is not needed

Checking the library shows that the "up to Z" step does **not** come from Borchers' theorem:
- `IsWedgeModularCovariant` (MC) is region-level: Δ_{W_R}^{it} R(B) Δ_{W_R}^{−it} = R(b(−2πt)B)
  for every diamond B.
- With a covariant U fixing Ω, Z(t) = Δ^{it} U(b(2πt)) then fixes Ω and normalizes every R(B)
  **directly from MC and covariance**, so it is an internal symmetry.
- It is a one-parameter group commuting with the boosts because U(b(s)) normalizes R(W_R) and fixes
  Ω, hence commutes with Δ^{it}.
- **Borchers' theorem contributes only one property: Z commutes with the translations**
  (`wedgeModularDefect_translations`).
- The route to exact BW from the previous memo (DL Thm. 10.4 for commutation with U(r), essential
  duality for Z(t) = Z(−t)) **does not use that property**.

So, in a bKh spacetime with a continuous unitary representation U of the isometries implementing
the Killing flow τ and fixing Ω, the analogue needs no Borchers-type theorem:
1. **Hypothesis MC_τ:** Δ_R^{it} A(O) Δ_R^{−it} = A(τ_{−2πt/κ} O) for all diamonds O. This is
   GLRV's (IV) lifted from horizon algebras to all regions; the Killing flow is a global isometry,
   so τ O is defined for every O.
2. Z(t) = Δ_R^{it} U(τ_{2πt/κ}) is then an internal symmetry and a one-parameter group, as above.
3. To get Z ≡ 1:
   - Z commutes with U(r) for an isometry r mapping R onto L, conjugating τ to its inverse. This
     comes from DL Thm. 10.4, given one standard split or modularly nuclear pair and a connected
     isometry subgroup containing r with no non-trivial finite-dimensional unitary representations.
   - Essential duality A(R)′ = A(L) gives Z(t) = Z(−t).

**The stronger hypothesis removes Z altogether.** If Ω is a KMS state at the Hawking temperature
for the Killing flow on A(R), the setting of Sewell and Kay–Wald, which GLRV use to motivate (IV):
- Takesaki's uniqueness theorem gives Ad U(τ_{−2πt/κ}) = σ_t = Ad Δ^{it} **elementwise** on A(R),
  not just region by region.
- Then Δ^{it}U(τ_{2πt/κ}) fixes Ω and commutes with every a ∈ A(R). Since Ω is cyclic for A(R),
  it is 1.
- So **exact BW is immediate**, with no split, no nuclearity and no duality.

The internal-symmetry ambiguity is an artefact of MC being a **region-level** (Ad on sets)
hypothesis, as opposed to the **element-level** KMS hypothesis.

## 3. Consequences for the design question

| Hypothesis on the wedge modular group | Conclusion | Extra assumptions for exact BW |
|---|---|---|
| KMS for the Killing flow / boosts on A(R) (element-level) | exact BW, Δ^{it} = U(τ_{−2πt/κ}) | none beyond Ω cyclic for A(R) |
| MC_τ (region-level geometric action, as in BGL; GLRV's (IV) on horizons) | BW up to Z ∈ G_max | DL route: one standard split or modularly nuclear pair; an isometry subgroup without finite-dimensional unitary representations containing a wedge-swapping r; essential duality |
| Positive energy only (Minkowski, no MC) | not enough: Yngvason's counterexamples | MC or KMS needed |

**In Minkowski, KMS for boosts and exact BW are equivalent** by Takesaki's theorem, which the
library has in one direction (`isKMSState_modularAutomorphism`). So "KMS for the boosts" assumes
exact BW, and is not a weaker substitute. In curved spacetime the KMS form (Hawking–Unruh,
Kay–Wald) is the physically standard hypothesis, and it is proved for free fields in the
Hartle–Hawking-type states that Kay–Wald construct and characterize *(check: Kay–Wald 1991 Phys.
Rep. 207)*.

**Where modular nuclearity fits.** It matters only on the MC_τ route, where it supplies compactness
of G_max through DL. That route works for:
- de Sitter: SO₀(1,4) has no non-trivial finite-dimensional unitary representations, and rotations
  swap opposite wedges;
- anti-de Sitter, similarly.

It does not work for spherically symmetric black holes: GLRV note that the group admits
one-dimensional representations, and the Kruskal wedge swap is not a time-orientation-preserving
isometry. There the KMS (Hartle–Hawking) hypothesis is the only route found.

**Wiesbrock as the curved analogue of Borchers.** In Minkowski, Borchers turns positive-energy
translations into modular dilation relations. In curved spacetime, GLRV use Wiesbrock's converse to
turn the modular action (IV) on the horizon into positive-energy horizon translations. A curved
version of the library's `wedgeModularDefect_translations` would state "Z commutes with the
Wiesbrock horizon translations". That is not needed for exact BW.

## 4. Summary

1. GLRV **assume** geometric modular action. It is region-level, on the horizon algebras only, and
   motivated by KMS at the Hawking temperature. They derive positive-energy horizon translations
   from it (Wiesbrock), but say nothing about an internal-symmetry factor.
2. The "up to an internal symmetry" step needs **no Borchers analogue**. In the library, Z ∈ G_max
   follows from MC plus covariance alone; Borchers only adds commutation with translations, which
   the exact-BW route does not use. In curved spacetime the same step works verbatim with the
   Killing flow in place of the boosts.
3. Killing Z in curved spacetime then needs: one standard split or modularly nuclear pair (from
   Lechner–Sanders for free scalar Hadamard states), a suitable isometry subgroup (DL Thm. 10.4),
   and essential duality. Alternatively, it needs nothing if the state is assumed KMS for the
   Killing flow on the wedge algebra.

## 5. Possible next steps

- Kay–Wald 1991 (Phys. Rep. 207, 49–136): uniqueness and the KMS property of Killing-invariant
  Hadamard states on bKh spacetimes, i.e. whether the KMS hypothesis is a theorem for free fields.
- Borchers–Buchholz 1999 (CMP 205) on de Sitter: what they derive about wedge modular groups from
  a geodesic KMS condition. This is the de Sitter case of the table above.
- For the library, a decision on which hypothesis an exact-BW theorem should use:
  - (a) MC plus a stated DL-type hypothesis (G_max compact and commuting with U), keeping BW-a as
    the first step;
  - (b) the KMS-for-boosts hypothesis, under which exact BW is short but close to the conclusion.
