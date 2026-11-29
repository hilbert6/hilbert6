# Scout memo: an "algebraic quantum gravity" formulation motivated by Chandrasekaran's null-cone quantization (2026-11-29)

Exploration only: no blueprint, Lean or website changes. This memo proposes how the content of the
paper could be organised as an axiomatic **algebraic quantum gravity (AQG)**: motivated by, but
distinct from, algebraic QFT (Haag–Kastler), AQFT in curved spacetime, and locally covariant QFT
(Brunetti–Fredenhagen–Verch).

**Source.** V. Chandrasekaran, "An algebraic quantization of gravity from the null cone",
arXiv:2611.34924 v1 (submitted 25 Nov 2026; hep-th, cross-listed gr-qc and math-ph; 54 pages plus
appendices A–E).
- **Read in full** from the PDF text (pdftotext): §1–§6, Appendices A–E, the reference list.
- **Checked:** every equation reference in this memo against the text.
- **Limitation:** extraction garbles some displayed formulas, such as fractions and exponents. Where
  a formula is quoted, its form was cross-checked against the surrounding text (for example, the
  area bound (5.21d) against s* in (5.30a)).

Equation numbers are the paper's. The Euclidean axioms cited in Appendix E are reference **[36]**,
Colafranceschi–Dong–Marolf–Wang, JHEP 10 (2024) 063, arXiv:2310.02189.

**Revision history of this memo**
- **First version:** written from roughly 60% of the HTML and Appendix E.
- **Second version:** written from the full paper except Appendix D, which was only skimmed. It
  revised the index category (AQG0), the role of
  dynamics in the algebra (AQG1), the corner structure (AQG3), and how regions of bounded size
  enter (they are clock projections, not index objects). It adds the corner-boost weight (AQG7), the
  null-state quotient and topology (AQG8), and a note on rigour.
- **Third version:** after a full review including Appendix D. Corrections:
  - the attribution of the log-correction coefficient (it uses the heat-kernel coefficient of [71];
    App. D.3 supplies the cancellation of smooth contributions and an independent one-loop
    finiteness check);
  - the conditions for two-boundary factorization;
  - which App. E condition mentions corner rapidity;
  - AQG6's wording (E.1 does not state descent);
  - AQG7, now marked explicitly as an interpretation.

  Added: App. D's results (the Schwinger–Keldysh semiclassical equations, the excitation-cost bound in
  the finiteness argument, the one-loop state count, and R(2) > 0).
- **Fourth version:** a further check of the proposed axioms against the paper. Corrections:
  - AQG0: a diamond is a fixed smooth cobordism carrying a dynamical metric, and its embedding and
    frames into spacetime are dynamical edge modes. "No ambient manifold" was wrong.
  - AQG0′: "corner variables" (K(y), λ) and (Y^i, p_i). Y^i is an angular identification, not a
    charge.
  - AQG2: marked as my interpretation. The paper states no generation or time-slice theorem.
  - AQG5: the paper's entangling product J_t acts on states. The algebra-level gluing is marked as
    my extrapolation.
  - AQG11: the paper shows one-loop agreement with constrained GR (DeWitt [80]). The LCQFT limit is
    marked as a proposal.
- **Fifth version:** a further check against the paper. Corrections:
  - AQG1 and §1: U_M ∈ 𝒜 holds when I₀ + V_M is an admissible deformation; the condition is now
    stated.
  - AQG3 and §1: the paper's area grading is a statement on boundary states (4.12–4.14). The
    automorphism grading of 𝒜 is marked as my extrapolation.
  - AQG8 and §1 (E.2): the equivalence with [36], and so the type I structure with integer weights,
    does not need a finite cylinder trace. A finite cylinder trace is needed only to close the
    cylinder without an energy restriction. The conditions for two-boundary factorization are now
    stated in AQG8.
  - AQG6: lists reality, adjoints, disjoint unions and pairings from E.1.
  - Finiteness: the JT counterexample is JT gravity coupled to a matter field.
- **Sixth version:** a further check against the paper. Corrections:
  - AQG0: the paper chooses the cover separately for each solution (3.31). Reading descent as a
    sheaf or stack on a fixed site of regions is marked as my extrapolation, and open point 1 now
    notes that the site itself needs a definition.
  - AQG0′: the corner pairs are cited from App. A (A.12, A.16), not App. B, and the combined pair
    (K(y), λ − γ) of (A.28) is stated, consistent with §1.
  - §1: the symplectic-area bound runs to (D.55).
- **Seventh version:** a further check against the paper. Corrections:
  - AQG3: the C*-algebra contains the corner observables as unitaries (relative boosts, Weyl
    unitaries of corner variables). The unbounded K = A/8πG_N is not an element of 𝒜.
  - §1: M_A = B(K_A) cites App. C.3, the section, not equation (C.3).
  - §1, rigour: the acknowledgements say several of the calculations and proofs, not all, were
    developed with an AI system.
- **Eighth version:** a further check against the paper. Corrections:
  - AQG0: the cobordism of a diamond is fixed in the introduction to §3, before §3.1.
  - §3 table: amplitudes form a separate layer from which cut Hilbert spaces and traces are
    recovered (App. E). They are not "primary"; the paper defines the algebra first (§4.1).
  - §3, what survives: the paper chooses a Gaussian reference state with free centre and width.
    Treating Gaussian extensions as a regularity class like Hadamard states is marked as my
    proposal.
- **Ninth version:** a further check against the paper. Corrections:
  - §1, entropy: the marginally trapped condition (5.51) is imposed on S to identify the area term
    with the Bekenstein–Hawking entropy. It does not define the diamond.
  - §1, gluing: caustics are handled with a second, overlapping diamond in Figs. 10 and 12. Fig. 8
    shows the cap cut, not a caustic, and is no longer cited.
- **Tenth version:** a further check against the paper. Corrections:
  - Open point 4 asked whether the corner boost is the modular flow of the fixed-area algebra.
    That was the wrong question: Â is constant at fixed area, so the flow is trivial there. On
    B(H_D) the modular group of ρ_D = e^{−Â/4G_Nℏ}/Z_{D,1} is the corner boost at η = −2πt, by
    (5.39a) and (5.22). AQG7 now states this as my elementary observation, and open point 4 now
    lists what remains open.

## 1. What the paper does

**Classical layer (§3, Appendices A–B)**
- **Theory and regions.**
  - First-order (Plebański) vacuum gravity, with tetrad from the simplicity constraint (3.3–3.4).
  - The basic region is a causal diamond D with its tips cut off by small spacelike caps Σ₀, Σ₁, so
    that D is a **cobordism** D : Σ₀ → Σ₁. The null cones H_p, H_q meet transversely at the corner
    S (Fig. 7).
  - The boundary action includes null, cap and joint terms (3.15).
- **Reduced phase space** P(D) (3.19): vacuum solutions on D modulo diffeomorphisms and local
  Lorentz transformations acting on the bulk fields and the boundary frames together.
  - The free data are the conformal metric on the incoming null cone and the corner data.
  - The area follows from the Raychaudhuri constraint (3.25–3.26).
- **Gravitational clock** ū* (3.27–3.28): the area-weighted average of the affine parameter at S,
  normalised at the cap. Shear only increases it, since Ξ ≥ 0.
- **Edge modes and the symplectic form** (3.32–3.44, A.14–A.16). At each point of S there are three
  corner canonical pairs:
  - the boost-charge density K(y) = ϱ_S(y)²/(8πG_N), conjugate to a relative rapidity λ − γ;
  - the angular identification Y^i with momentum p_i.

  The total boost generator is K = A/(8πG_N) (3.43). Bulk observables are dressed to the corner
  frame by geodesics launched from S (§3.5, (3.58)), so that δσ_f[h] = 0 under diffeomorphisms
  (3.59).
- **Gluing.**
  - **In time, along a cap Σ** (3.29): P(M_j ∘_Σ M_i) ≅ (P(M_i) × P(M_j))|_{h_{Σ,i} = h_{Σ,j}}/∼.
  - **In space, along a corner S** (3.61–3.66): matching qAB, K^(ℓ), K^(n) and ϖ. A simultaneous
    boost of both sides has zero charge and is gauge; the relative boost γ, conjugate to K(y),
    remains physical.
  - **On overlaps O_ij** (3.30): tetrads and spin connections are matched throughout.
  - **Globally** (3.31): P(M) ≅ (⊔ over covers {D_i} of {(z_i, L_ij) : e_i = L_ij e_j,
    L_ij L_jk = L_ik})/∼. This is a **descent (Čech) description** of the phase space of a globally
    hyperbolic vacuum spacetime by causal diamonds with Lorentz cocycles, independent of the cover.
    Caustics are handled by passing to a second, overlapping diamond (Figs. 10, 12).
- **Hamiltonian** (§3.4, App. B). On the constraint surface the Hamiltonian is a surface charge
  (3.47, 3.54). The lapse depends on the shear through the same integral as the clock (3.55). The
  canonical form is (3.53).

**Quantum layer (§4, App. C)**
- **Observables (§4.1).** Source operators S_I(F) = U_I† U_{I+F} (4.1), for admissible deformations
  F of the reduced action I. They obey the Buchholz–Fredenhagen relations (4.2a–e), [57]:
  - (4.2d): invariance under field shifts, which gives the Schwinger–Dyson equations;
  - (4.2e): causal factorization.

  The universal C*-completion is 𝒜, defined before any state.
- **Dynamics as elements of the algebra.** U_M = S_{I₀}(V_M), with V_M = −∫ H_c dt (4.4), and
  U_{M₂ ∘ M₁} = U_{M₂} U_{M₁} from causal factorization (§4.4). When I₀ + V_M defines an action on
  the same reduced phase space as I₀, with its boundary terms and the constraints S = T = 0, U_M is a
  unitary in 𝒜 (before (4.18)), not an external automorphism.
- **Relative S-matrices and changes of reference action.** R_V(F) = S_I(V)⁻¹ S_I(V + F) (4.3)
  identifies the algebras for I and I + V, by an isomorphism β_{I,V} (C.4–C.6). Changes of boundary
  variables act by unitaries V_ji(t), which cancel at internal cuts (C.1–C.3).
- **Representations (§4.2).**
  - At fixed corner area A, a Gaussian state |Ω_A⟩ for each canonical pair (4.7) gives a Fock space
    K_A (4.10). The incoming fixed-area subalgebra generates M_A = B(K_A) (4.11; App. C.3).
  - Conjugation by the corner boost e^{iηÂ/8πG_Nℏ} gives boosted insertions α_η(a) (4.12a, 5.22).
    An insertion of definite boost frequency k shifts the area, Â a|i⟩ = (A_i + 8πG_Nℏk) a|i⟩
    (4.12b), and smearing over η selects an area interval in norm (4.13–4.14). These are statements
    on boundary states, not a grading defined on 𝒜 itself.
  - A Kadison–Singer **pure extension** ω of the Gaussian state to 𝒜 gives the GNS space H_ω, an
    irreducible representation, π_ω(𝒜)″ = B(H_ω) (4.16–4.17). The type I factor is therefore
    automatic once a pure state is chosen.
  - **Open (footnote 20):** whether different choices of ω give unitarily equivalent
    representations.
  - Time evolution is exactly unitary in every GNS representation (4.18).
- **Clock operator (§4.3).** Weyl-quantised (4.20), Ξ̂ ≥ 0 (4.22), ū̂* a positive self-adjoint
  operator via a closed quadratic form (4.26–4.27). The clock commutes with Â.
- **Composition and finiteness (§4.4).**
  - **Spatial gluing:** the entangling product J_t joins states with matching corner data that are
    invariant under simultaneous surface symmetries, and requires A₊ = A₋.
  - **Temporal gluing:** a sum over an orthonormal basis on the cut (4.29), absolutely convergent by
    Cauchy–Schwarz at finite G_N (4.30–4.31).
  - **Example:** the graviton-pair two-point function is finite at finite G_N, Li₂(e^{−2i/s})/(2s²)
    (4.33). Expanding in G_N first gives a log divergence (4.34).

**Regions of bounded size, entropy, topology (§5)**
- **Causal diamonds of bounded size are clock projections.**
  - H_D = P_D H_ω, with P_D = 1_{[0,ℓ(D)]}(ū̂*) (5.1–5.2), and P_D π_ω(𝒜)″ P_D = B(H_D) (5.20).
  - Existence of states, ‖P_D Ω_A‖ → 1 as ℓ(D) → ∞ (5.19), is argued at finite G_N and ℏ. It is
    called "strong evidence" and uses a heuristic step (footnote 18).
- **Finite dimension (§5.2).**
  - The bound A ≤ 4πℓ(D)²/(1 − ϵ)² comes from the clock (5.21).
  - The **corner-boost weight:** continuing the boost to imaginary rapidity iπ and gluing the future
    half of D to its time reflection gives C_D† C_D = P_D e^{−A/4G_Nℏ} P_D (5.23).
  - **The finiteness argument.** Suppose dim H_D = ∞. Then infinitely many states lie in a narrow area
    band, where a relative boost acts by nearly one phase. But a relative boost changes the graviton
    two-point function across S, computed in the freely falling vacuum of a smooth background in the
    regime ℓ_P ≪ Δu ≪ d ≪ b ≪ R_c (5.26–5.29, D.19).
  - The argument uses the bounded observable sin(j_L σ̂_fL) sin(j_R σ̂_fR) (5.33). Suppressing its boost
    dependence on a finite set of states costs focusing, ∫ g²⟨:σ̂⊥²:⟩ ≳ c_f/d. The uncut preparation
    has only O(c_f B/b²) (5.36, D.26–D.36).
  - The sum over states on the cut is organised into permutation cycles (Figs. 28b, 29; (D.24)–(D.25)).
    The cut amplitudes are ≤ 0 while the uncut one is > 0 (5.38). Closing the cut at S must reproduce
    the uncut amplitude (diffeomorphism invariance), which gives the contradiction.
  - So dim H_D < ∞ (5.39c), the area spectrum is discrete (5.40), and ρ_D = e^{−A/4G_Nℏ}/Z_{D,1}.
- **AdS boundary sector (5.42–5.49).**
  - Finiteness of the thermal trace, Z_β < ∞ (5.45), is derived by closing a joint cut with a
    thermal cylinder and an area measurement on D, which has two distinct area eigenvalues (5.41).
  - Each energy interval then has finitely many states (5.46).
  - The boundary algebra is B(H_∂) (5.47–5.48), and the Hartle–Hawking state is KMS on it (5.49).
- **Entropy (§5.3).**
  - S(ρ_D) = ⟨A⟩/4G_Nℏ + log Z_{D,1} (5.50).
  - To identify the area term with the Bekenstein–Hawking entropy, the corner S is taken to be
    marginally trapped (5.51), as a local notion of a black hole that does not depend on the exterior.
  - The log correction has two parts:
    - **from the clock statistics,** a coefficient q/(2(1 − q)) (5.56–5.65);
    - **from one loop, q itself** (5.66–5.68). This uses the logarithmic heat-kernel term
      proportional to the bulk curvature integral, with coefficient 53/45 (reference [71]). It
      reduces by Gauss–Bonnet to the corner term (5.67), after the smooth contributions cancel
      between cyclic and separate gluing (App. D.3, Fig. 33).
  - Changing variables to fixed mass gives Sen's coefficient (5.69).
- **Topology and null states (§5.4).**
  - Fillings with different interior topology span a Gram matrix of rank ≤ d_D (5.70).
  - For two boundaries, the Hilbert space factorizes, K_Σ ≅ H_Σ ⊗ H_Σ* (5.71–5.74). This assumes
    the boundary sources generate B(H_Σ), as shown for the cap Hilbert space. At an AdS boundary it
    also needs the energy restriction that makes Tr(N_M† N_M) finite (App. E.3).
  - Connected fillings then differ from superpositions of product states by **null states** (5.73).
    So spatial topology is not a superselection sector.

**Semiclassical limit (§6, App. D.1)**
- Coherent states follow Hamilton's equations (6.1). Field-shift invariance (4.2d) gives the vacuum
  Einstein equations (6.3–6.4).
- At one loop: backreaction from the symmetrized graviton two-point function (6.13–6.16).
- In App. D.1:
  - the one-loop generating functional is computed on the Schwinger–Keldysh contour (D.1–D.2);
  - the reduced measure is the Liouville measure, including the corner pairs (D.7);
  - stationarity of the effective action reproduces the semiclassical Einstein equations;
  - the generating functional agrees with that of constrained GR.

**One-loop checks (App. D.2–D.3)**
- **D.2:** the boost-deformation and focusing bounds used in §5.2 (above).
- **D.3, an independent one-loop check of finiteness:**
  - focusing at fixed corner area bounds the number of graviton states (D.38–D.46);
  - the second Rényi ratio of the diamond trace is positive, R(2) > 0 (D.47–D.49);
  - shear confined to a small area cannot enclose symplectic area ℏ (D.50–D.55).

**Amplitude axioms (App. E)**
- **E.1, five conditions on closed-configuration amplitudes ζ_L:**
  1. diffeomorphism and cut invariance, associativity, adjoints, disjoint unions and all pairings;
  2. reality and Lorentzian reflection positivity (E.1);
  3. factorization (E.2);
  4. continuous unitary boundary evolution, a one-parameter unitary group at each cut (E.3);
  5. spectrum and finiteness: energy-smeared closures equal ∫ g*h dν_Σ, with ν_Σ positive and
     bounded below (E.4–E.5). Here (t, E) is time and energy, or rapidity and boost charge at a
     corner.
- **E.2.** A Hilbert algebra, giving a faithful normal semifinite trace (E.6–E.7). Equivalent to the
  Euclidean axioms of [36] (type I sums with positive integer weights) (E.8–E.14). The isometry
  identifies the traces "including for infinite trace" (E.14c). A finite cylinder trace is needed
  only to close the Euclidean cylinder without an energy restriction (after (E.9)), as at a
  reflecting AdS boundary (5.45).
- **E.3.** In first-order gravity the amplitudes are traces over H_D or H_∂ (E.15–E.18).

**Rigour.**
- Several steps are explicitly heuristic or perturbative:
  - the existence of states (§5.1: "strong evidence", with a heuristic step in footnote 18);
  - the perturbative, smooth-background input to the finiteness contradiction (§5.2, App. D.2);
  - the one-loop log coefficient (§5.3, using [71] and App. D.3);
  - the one-loop finiteness check (App. D.3).
- The finiteness argument itself is non-perturbative in structure (cycles, positivity, invariance
  under closing a cut), but it needs these perturbative estimates as input.
- The acknowledgements state that several of the calculations and proofs were developed in
  collaboration with an AI system.
- So treat the results as claims to be checked, not established theorems.

## 2. The AQG axioms, revised

AQG has **three layers**:
- a classical layer, which motivates the rest and fixes the index structure;
- an algebraic layer;
- an amplitude layer.

Linking axioms connect the last two.

### Classical and kinematic layer

- **AQG0, boundary configurations and their gluing.**
  - **Objects:** null-bounded cobordisms D : Σ₀ → Σ₁: a fixed smooth cobordism (a manifold with
    corners, with spacelike caps Σ₀, Σ₁ and truncated null cones H_p, H_q meeting transversely at
    the corner S; §3, before §3.1) carrying a **dynamical** metric. No background metric is fixed. The
    embedding X and local Lorentz frame e_Σ of each boundary component into the spacetime M are
    dynamical edge modes, not fixed data.
  - **Morphisms:** three kinds of gluing:
    - **temporal**, along a cap (3.29), which is cobordism composition;
    - **spatial**, along a corner (3.64–3.66), a monoidal-type product with corner data matched
      and the relative boost kept;
    - **overlap**, on O_ij (3.30), with Lorentz cocycles L_ij L_jk = L_ik.
  - **Descent, in the paper** (3.31): for a globally hyperbolic vacuum spacetime the cover by
    diamonds is chosen **separately for each solution** (before (3.31), footnote 10), since the
    diamonds' embedded images depend on the metric. P(M) is a quotient of the disjoint union over
    covers of cocycle data (z_i, L_ij), and the quotient identifies descriptions from different
    covers.
  - **Descent as a sheaf or stack (my extrapolation):** reading D ↦ P(D) as a sheaf or stack of
    symplectic phase spaces on a site of null-bounded regions. The paper has no fixed site: its
    covers are solution-dependent, so such a site would have to be built from cobordism types with
    dynamical embeddings, not from regions of a fixed manifold.
  - Revision: AQG0 is now a cobordism-plus-descent structure, not just a category of inclusions.
- **AQG0′, intrinsic relational structure.**
  - Each object carries its clock functional ū* (3.27) and corner variables: the canonical pairs
    (K(y), λ) and (Y^i, p_i) (A.12, A.16; App. A). On the two intersecting null cones the two corner
    boost terms combine into the single pair (K(y), λ − γ) (A.28). K(y) is a charge density; Y^i is the angular identification
    of the two copies of S (3.62), conjugate to p_i, not a charge.
  - Region "size" is not part of the kinematics. It enters only through the clock (AQG4).

### Algebraic layer

- **AQG1, dynamical algebras with internal dynamics.**
  - For each D and reference action I there is a unital C*-algebra 𝒜_I(D). It is generated by
    unitaries S_I(F), for admissible deformations F of the reduced action, subject to:
    - S(0) = 1, with phases for constant shifts;
    - (4.2d), field-shift invariance;
    - (4.2e), causal factorization relative to the intrinsic order of the cobordism (the later
      source acts on the state prepared by the earlier one).
  - It is the universal C*-completion.
  - **Dynamics is internal:** for each cobordism M whose deformation V_M is admissible (I₀ + V_M an
    action on the same reduced phase space, with S = T = 0), U_M = S_{I₀}(V_M) ∈ 𝒜, and composition
    gives U_{M₂ ∘ M₁} = U_{M₂} U_{M₁}.
  - **Independence of the reference action:** β_{I,V} : 𝒜_{I+V} ≅ 𝒜_I via relative S-matrices.
  - **Boundary-variable changes** act by unitaries that cancel at internal cuts.

  This is Buchholz–Fredenhagen's dynamical C*-algebra, transplanted from spacetime test functions to
  reduced gravitational phase space.
- **AQG2, null time-slice (my interpretation).** The paper defines 𝒜(D) through S_I(F) for
  deformations of the reduced action, whose canonical coordinates are the incoming null-cone data
  and the corner variables, with the constraints solved on the null cone (§3.2, §4.1). It does not
  state a generation or time-slice theorem. Reading this as "𝒜(D) is generated by observables of
  the incoming characteristic data and the corner", a null analogue of the time-slice axiom, is my
  proposal.
- **AQG3, corner algebra and boost grading.**
  - 𝒜(D) contains the corner observables as unitaries: relative boosts at S, and Weyl unitaries of
    the independent corner variables (§4.2). The boost generator K = A/8πG_N, the boost-charge
    density and the angular identification are unbounded, so they are not elements of the
    C*-algebra; in a representation they are self-adjoint operators (Â in (4.12)).
  - **Gauge:** simultaneous boosts and angular reparametrizations at an internal corner have zero
    charge.
  - **Grading (my extrapolation):** in the paper, conjugation by the corner boost gives boosted
    insertions α_η(a), and an insertion of boost frequency k shifts the area by 8πG_Nℏk on boundary
    states (4.12–4.14). Promoting this to an automorphism group α_η of 𝒜 that grades 𝒜 by area
    change (a spectral decomposition in the sense of Arveson) is my proposal. The fixed-area
    incoming subalgebra generates B(K_A) in the Gaussian representation (4.11), and insertions
    outside it connect different areas.
  - Revision: this grading is new, and it is the structural replacement for a spacetime symmetry
    group.
- **AQG4, regions of bounded size as clock projections.**
  - In a representation π, the subspace of a causal diamond with clock range ≤ ℓ is
    H_D = 1_{[0,ℓ]}(ū̂*) H_π, with algebra P_D π(𝒜)″ P_D.
  - Locality of "bounded size" is therefore **operational and diffeomorphism-invariant**: it is a
    spectral projection of a relational observable, not a region of an index set.
  - Revision: this is new, and has no counterpart in AQFT, where regions index the net.
- **AQG5, gluing as an entangling product.**
  - **Spatial gluing, in the paper:** a map J_t on **states** (§4.4). It sends matched states at
    time t (fields matched at S, states related by a simultaneous change of frame identified, and
    A₊ = A₋ for uniform boosts) to states on D₁ ∪_S D₂. On boundary Hilbert spaces this restricts
    the tensor product to states annihilated by the sum of the two surface charges (§1, [12]).
  - **Spatial gluing, algebra level (my extrapolation):** the joint algebra of D₁ ∪_S D₂ as the
    corresponding reduction of the two algebras. The paper does not define this.
  - **Temporal gluing:** composition of U's.

  In the proposed formulation this replaces isotony and additivity.

### Amplitude layer

- **AQG6, Lorentzian amplitude axioms.** The five conditions of App. E.1 for ζ_L on closed
  configurations of AQG0: invariance under diffeomorphisms and changes of cut, associativity of
  gluing, adjoints, disjoint unions and all pairings; reality and Lorentzian reflection positivity;
  factorization; continuous unitary boundary evolution in time or corner rapidity; spectrum and
  finiteness.
- **AQG7, corner-boost (modular) weight.**
  - Gluing the future half of a diamond to its time reflection, with the corner boost continued to
    imaginary rapidity iπ, gives C_D† C_D = P_D e^{−A/4G_Nℏ} P_D.
  - So closed amplitudes assign weight e^{−A/4G_Nℏ}. The paper states KMS only for the AdS
    Hartle–Hawking state (5.49).
  - My observation, not stated in the paper: on the finite-dimensional H_D, with
    ρ_D = e^{−Â/4G_Nℏ}/Z_{D,1} (5.39a) and Â commuting with P_D, the modular group of ρ_D on B(H_D)
    is Ad ρ_D^{it} = Ad e^{−2πitK̂/ℏ}, the corner boost α_η of (5.22) at η = −2πt. So ρ_D is KMS
    for the corner boost at β = 2π. This is elementary once (5.39a) holds.
  - Revision: this is new. It is the AQG counterpart of the Bisognano–Wichmann / KMS identification
    explored in the library's scout memos, here **at the corner** and by construction.
- **AQG8, derived Hilbert spaces, traces and null states.**
  - Hilbert spaces on cuts, boundary algebras and their faithful normal semifinite trace are derived
    from the amplitudes (E.6–E.7), after quotienting by **null states**.
  - Different fillings, including different spatial topologies, may differ by null states (§5.4).
    So topology is not a superselection label. Two-boundary spaces factorize, K_Σ ≅ H_Σ ⊗ H_Σ*
    (5.74), when boundary sources generate B(H_Σ) and, at an AdS boundary, with boundary energies
    restricted to bounded intervals.
  - Through the equivalence with the Euclidean axioms of [36] (E.8–E.14), the boundary algebras are
    sums of type I factors with positive integer weights in the trace. This does not require a
    finite cylinder trace.

### Linking axioms

- **AQG9, compatibility.** Closing cuts of the algebraic layer reproduces the amplitude layer:
  ζ_L(cl_Σ a) = Tr_{H_Σ} π(a) (E.15). Temporal gluing gives the absolutely convergent composition
  law (4.29–4.31).
- **AQG10, states.**
  - States are positive functionals. Pure extensions of Gaussian states give irreducible, type I
    representations.
  - Whether the physics depends on the choice of extension (unitary equivalence) is left open; a
    candidate further axiom or theorem.
- **AQG11, correspondence.**
  - Coherent states follow classical Hamiltonian flow, and (4.2d) yields the vacuum Einstein
    equations.
  - At one loop, backreaction comes from the symmetrized graviton two-point function.
  - What the paper shows (§6, App. D.1): with the reduced measure and the same boundary conditions,
    the one-loop generating functional agrees with that of constrained general relativity
    (DeWitt [80]).
  - Proposed, not shown in the paper: expanding about g₀ recovers perturbative LCQFT of gravitons
    on (M, g₀) as a limit. This would be a theorem to prove, not an axiom.

### Properties of models, not axioms

- **Finiteness of bounded regions.** dim H_D < ∞, with a discrete area spectrum, for 4D vacuum
  gravity (5.39c). It relies on the shear–clock coupling. **It fails in JT gravity coupled to a
  matter field** (§2), where the diamond algebra B(H_D) is type I∞ with Tr W = ∞ (2.17b). So finiteness must stay a model property.
- **Entropy:** S = ⟨A⟩/4G_Nℏ + log Z with the Sen correction. The finite AdS thermal trace and the
  Hartle–Hawking state being KMS on B(H_∂).

## 3. Comparison with AQFT, AQFT in curved spacetime and LCQFT

| | AQFT (Haag–Kastler) | AQFT on curved spacetime | LCQFT (BFV) | AQG (proposed) |
|---|---|---|---|---|
| Index | regions of fixed Minkowski space | regions of fixed (M, g) | category of globally hyperbolic spacetimes | null-bounded cobordisms; temporal, spatial and overlap gluing; descent with Lorentz cocycles |
| What is a "region" | index object | index object | index object (spacetime) | kinematic object; bounded size = spectral projection of the clock operator |
| Symmetry | Poincaré covariance | isometries, if any | covariance under embeddings | diffeomorphisms and simultaneous boosts are gauge; relative corner boost shifts area (grading of 𝒜 proposed) |
| Dynamics | time-slice axiom; automorphisms | time-slice axiom | time-slice axiom | null time-slice (proposed); time evolution operators are elements U_M of 𝒜 |
| Locality | commutation at spacelike separation | same | same | causal factorization of S-matrices relative to intrinsic order; entangling-product gluing |
| Local algebra type | III₁ | III₁ (typically) | III₁ (typically) | type I (pure-state reps); diamonds finite-dimensional in 4D (model property) |
| Thermal structure | Bisognano–Wichmann (theorem or hypothesis) | KMS for Killing flows (models) | — | corner-boost weight e^{−A/4G_Nℏ} built into gluing |
| Amplitudes | not part of the framework | not part | not part | a separate layer: Lorentzian Segal-type axioms (App. E), from which cut Hilbert spaces and traces are recovered; the algebra is defined first (§4.1) |
| Topology change | — | — | — | allowed in fillings; differences are null states |

**What survives:**
- From AQFT: algebras before states, locality as relations, states as positive functionals.
- From AQFT in curved spacetime: no preferred vacuum. The paper chooses a Gaussian reference state
  for each canonical pair, with free centre and width (§4.2). Using Gaussian extensions as a
  regularity class, an analogue of Hadamard states, is my proposal.
- From LCQFT: functoriality and the time-slice idea, over intrinsic dressed regions.
- From the AQFT perturbative programme: Buchholz–Fredenhagen dynamics, relative S-matrices and
  Schwinger–Dyson equations.

## 4. Open points for the formulation

1. **Intrinsic causal order.** (4.2e) uses the order within one cobordism. A global intrinsic order
   on the proposed site of AQG0 (overlapping diamonds, different covers) needs a definition, as
   does the site itself, since the paper's covers are chosen per solution. The descent property
   (3.31) suggests the order can be inherited cover by cover.
2. **State independence.** Unitary equivalence of the representations from different pure
   extensions (footnote 20). This decides whether AQG10 needs a selection criterion, an analogue of
   the Hadamard or spectrum condition.
3. **C*- versus von Neumann level.** The entangling-product reduction (AQG5) and clock projections
   (AQG4) are von Neumann-level operations. Whether AQG should be stated for W*-algebras, as the
   amplitude layer naturally is.
4. **Corner modular structure.** On B(H_D) the corner boost is the modular flow of ρ_D (AQG7).
   On a fixed-area subspace Â is constant, so that flow is trivial there; the modular content lies
   in how the full diamond algebra connects different areas. What remains open:
   - the infinite-dimensional cases, such as JT gravity coupled to matter, where Tr W = ∞ (2.17b)
     and ρ_D is a weight, not a normal state;
   - whether, in a semiclassical limit, this flow reduces to a Bisognano–Wichmann-type geometric
     boost of the graviton algebra.
5. **Rigour.** The finiteness proof's one-loop inputs and the existence-of-states estimate would have
   to become hypotheses or theorems before any formalization.
6. **Matter, other dimensions, Λ ≠ 0.** The paper is 4D vacuum, with Λ entering only mildly. JT shows
   the framework must tolerate type I∞.

## 5. Relevance to this library (no action proposed)

- **Operator-algebra overlap:**
  - type I factors, Fock/CCR representations;
  - traces, Hilbert algebras, faithful normal semifinite traces;
  - spectral projections of unbounded operators (the clock), which the library's unbounded
    functional calculus already supports;
  - KMS structure at the corner (AQG7), related to the Takesaki uniqueness proposal and the
    Bisognano–Wichmann memos.
- **New design decisions:** the classical and kinematic layer (AQG0 descent), the gluing (AQG5) and
  the amplitude axioms (AQG6). They are outside the current Chapter 10 scope.
