# Scout memo: de Sitter: is the Bunch–Davies state KMS for each wedge, and is modular nuclearity known? (2026-11-25)

Follow-up to `scout-kay-wald-kms-2026-11-25.md`. Exploration only: no blueprint, Lean or website
changes.

**Sources**, read through a fetch agent from the arXiv HTML; papers 2–4 only partly:
- **BB:** Borchers–Buchholz, "Global properties of vacuum states in de Sitter space", Ann. Inst.
  H. Poincaré 70 (1999) 23–40, arXiv:gr-qc/9803036. Read in full.
- **BM:** Bros–Moschella, "Two-point functions and quantum fields in de Sitter universe", Rev. Math.
  Phys. 8 (1996) 327–391, arXiv:gr-qc/9511019. About 40% read verbatim.
- **BEM:** Bros–Epstein–Moschella, "Analyticity properties and thermal effects for general quantum
  field theory on de Sitter space-time", CMP 196 (1998) 535–570, arXiv:gr-qc/9801099. About 45%
  read verbatim.
- **LS:** Lechner–Sanders, arXiv:1511.09027. About 24% read.
- **BJM:** Barata–Jäkel–Mund, "The P(φ)₂ model on de Sitter space", arXiv:1311.2905. Front matter
  only.
- **KW:** Kay–Wald, Phys. Rep. 207 (1991), from the attached PDF.

## 1. Is the Bunch–Davies state KMS for each wedge? Yes, and BW holds

**Free fields.**
- KW (introduction; Allen's theorem): the Euclidean/Bunch–Davies vacuum is the unique pure quasifree
  de Sitter-invariant Hadamard state. KW Theorem 4.2 applies, since de Sitter satisfies (i)–(iii)
  and its domain of determinacy is all of spacetime. That gives uniqueness among boost-invariant
  Hadamard states, and KMS at T = κ/2π, but only on the horizon-generated subalgebra 𝒜_R.
- BM Prop. 2.3, the "geometrical KMS condition", for generalized free fields satisfying positivity,
  locality, covariance and normal analyticity (a tuboid condition met by the Euclidean vacua): for
  regions in an observer's wedge, the correlations "enjoy a KMS condition with respect to the
  time-translation group" of the geodesic observer, at temperature 1/(2πR).
  - This is stated for bounded regions and polynomial algebras. The passage to the wedge von
    Neumann algebra was not seen *(check)*.
  - Existence (BM Thm. 4.1, from summary): for every m ≥ 0 there is such a field, covering the
    principal and complementary series.

**General QFT.**
- BEM: under locality, covariance and the **weak spectral condition** (analyticity of the Wightman
  functions in a tuboid), "a geodesical observer will detect ... a blackbody radiation at
  temperature" 1/(2πR).
- BEM also prove "the analogues of the PCT, Reeh-Schlieder and Bisognano-Wichmann theorems". The
  precise operator-algebraic form of BW there was seen only in a summary *(check BEM Thm. 2 and §5)*.

**Borchers–Buchholz: the cleanest algebraic statement.**
- *Hypotheses:* a general local net on dS covariant under SO₀(1,n); a dS-invariant vector Ω cyclic
  for the global algebra; and the **geodesic KMS property**, i.e. Ω is KMS for the boosts of each
  wedge at some inverse temperature β, **on the wedge von Neumann algebra**.
- *Derived results:*
  - Reeh–Schlieder (Thm. 3.4);
  - the wedge modular group is the boost flow, rescaled by β (§4);
  - wedge algebras are type III₁;
  - **wedge duality** A(W)′ = A(W′) (Prop. 6.1);
  - **β = 2π**, the Gibbons–Hawking value (Thm. 6.2), "without any further 'stability
    assumptions'";
  - J_W is an antiunitary representer of the wedge reflection (Thm. 6.3).
- **This is exact BW in de Sitter** (modular group = boosts, J = reflection), derived from geodesic
  KMS by the Takesaki argument of the previous memo. Duality comes out as a theorem rather than an
  assumption.

**Answer to (A).** Yes:
- for free fields, the Bunch–Davies state is KMS for each wedge's boosts at the Gibbons–Hawking
  temperature (BM; KW on the horizon subalgebra);
- for general theories satisfying the weak spectral condition, this holds by BEM;
- given geodesic KMS on wedge algebras, BB derive exact BW, wedge duality and the temperature.
- De Sitter is the one curved spacetime where both routes are available: KMS, and MC plus a
  symmetry group with no non-trivial finite-dimensional unitary representations.

## 2. Is modular nuclearity, or split, known in de Sitter?

- **No paper read states it for de Sitter by name.** BB, BM, BEM and the parts of BJM read do not
  mention nuclearity or split.
- **It follows for free fields from Lechner–Sanders by specialization.** LS prove the modular
  ℓᵖ-condition for every quasi-free Hadamard state of the free scalar field on every globally
  hyperbolic spacetime, with arbitrary mass and potential. De Sitter is globally hyperbolic, and the
  Bunch–Davies state is quasifree and Hadamard (Allen, KW). So the **Bunch–Davies state satisfies
  modular nuclearity, in LS's strengthened form, for all compact region pairs**. That gives standard
  split pairs (BDL 1990 via Buchholz–Lechner, for factors).
  - This is an inference from LS's general theorem; LS do not name de Sitter in the parts read.
  - The mass range should be checked against LS's hypotheses, because of the complementary series
    and light masses.
- **Interacting theories:** BJM construct P(φ)₂ on two-dimensional de Sitter with Haag–Kastler and
  time-slice axioms. Split or nuclearity was not seen in the front matter. Open as far as this
  scout found.

## 3. The de Sitter picture for the Bisognano–Wichmann design question

For the free scalar field in the Bunch–Davies state (n = 4, SO₀(1,4)), both routes close:

**Route 1: KMS.**
- Geodesic KMS on wedge algebras (BM / BEM / KW) together with BB give:
  - exact BW, Δ_W^{it} = U(boost_W(−2πt));
  - J_W = U(reflection);
  - wedge duality.
- No split or nuclearity is needed.

**Route 2: MC + modular nuclearity.**
- MC relative to the boosts makes Z(t) = Δ_W^{it}U(boost(2πt)) an internal symmetry, as in
  Minkowski without Borchers.
- LS modular nuclearity gives one standard split pair, so by DL Thm. 3.1 the group G_max is compact.
- SO₀(1,4) is connected with no non-trivial finite-dimensional unitary representations, so by DL
  Thm. 10.4 G_max commutes with U, including the rotation r that swaps opposite wedges.
- Wedge duality (BB Prop. 6.1, or assumed) gives Z(t) = Z(−t), hence Z ≡ 1.
- Route 2 needs MC only at the region level, so it is the natural shape for a **general** (not
  necessarily free) de Sitter net: modular nuclearity replaces the analyticity, spectral or KMS
  input.

**Comparison.**
- Route 1 is shorter and is what the literature proves.
- Route 2 is the one where modular nuclearity does real work, and where de Sitter is the model
  case: it has the right symmetry group, a wedge-swapping isometry, and nuclearity for free fields.

## 4. Open points

- BEM Thm. 2 and §5: the exact algebra on which KMS and BW are proved (polynomial algebras or wedge
  von Neumann algebras), and whether weak-spectral-condition theories satisfy BB's geodesic KMS
  hypothesis on wedge von Neumann algebras.
- The LS mass and curvature hypotheses against the Bunch–Davies complementary-series and light-mass
  cases.
- Whether the de Sitter local algebras are factors (needed for BDL nuclearity ⇒ split): wedge
  algebras are III₁ by BB; double-cone algebras of free fields are expected to be factors too
  *(check)*.
