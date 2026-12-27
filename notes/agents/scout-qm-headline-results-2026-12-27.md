# Scout memo: next quantum-mechanics headline results

Status: findings; the nine design decisions are recorded in §F. Covers three candidate results for
Chapter 11 (Hall's *Quantum Theory for Mathematicians*, GTM 267): the uncertainty principle
(Hall Ch. 12), the Stone–von Neumann theorem (Hall Ch. 14), and Gibbs states as KMS states (not in
Hall). Page numbers are Hall's book pages. The library uses ℏ = 1 and, in Chapter 11, states in
state form (families of expectation values, `ExpectationFamily`, Hall Definition 19.6).

## 0. What the library already has

- **States and axioms** (`Hilbert6/QM/Hall/DensityMatrix/`): `ExpectationFamily` (positive,
  normalised, strongly sequentially continuous linear functional on `B(H)`, `H` separable),
  `vectorState ψ hψ` with `vectorState_apply : … = ⟪ψ, A ψ⟫`; `HallDensityMatrix` with the Born
  rule (`distribution`, `distribution_apply`), collapse and dynamics (`evolution_apply`:
  `Φ_t(A) = Φ(U(t) A U(-t))`); `expectation`, `HasFiniteExpectation`, `expectation_toPMap`,
  `distribution_vectorState`, `spectralStateMeasure`, `apply_integral_spectralMeasure`.
- **Ehrenfest in state form:** `hasDerivAt_evolution_apply` (`Dynamics.lean`):
  `d/dt Φ_t(A) = Φ_t(C)` under `CommutatorHypothesis Ĥ A C` (`C = i[Ĥ, A]` on `Dom Ĥ`), for
  bounded `A`.
- **Spectral and Stone:** `spectralMeasure`, `functionalCalculus`, `spectralMeasure_moments`
  (first and second moments of `μ^A_ψ` for `ψ ∈ Dom A`), `spectralMeasure_variance`
  (`∫ (x − c)² dμ^A_ψ = ‖(A − c)ψ‖²`), Stone's theorem (`stone`), `expUnitary`, `generator`,
  conjugation of unitary groups by a unitary (`IsOneParameterUnitaryGroup.conj`,
  `generator_conj_apply`), the reducing-subspace lemma `commute_starProjection_of_invariant`,
  Cauchy–Schwarz for positive functionals (`GNS.cauchy_schwarz_inequality`).
- **KMS:** `IsKMSState α β ω` (`Hilbert6/AQFT/KMS.lean`) for a `GNS.State` on a C*-algebra and a
  family of automorphisms (no continuity assumed), `IsKMSState.correlation_eqOn`, the modular
  examples in `TakesakiKMS.lean` and `TakesakiUniqueness.lean`.
- **Mathlib:** the L² Fourier transform (`MeasureTheory.Lp.fourierTransformₗᵢ`, Plancherel),
  Gaussian integrals and the Fourier transform of a Gaussian (`fourierIntegral_gaussian`,
  `integral_cexp_quadratic`), Fourier inversion, Schwartz functions dense in L², translations as
  L² isometries (`Lp.compMeasurePreservingₗᵢ`), Bochner integrals commuting with bounded maps,
  von Neumann algebras and commutants, `ProbabilityTheory.variance`.
- **Missing everywhere:** a named variance, position and momentum operators on L²(ℝⁿ), the
  Schrödinger representation, Weyl relations, the Heisenberg group, irreducible representations,
  trace-class and Hilbert–Schmidt operators and an infinite-dimensional trace (Mathlib has only the
  finite-dimensional trace), density matrices as operators (Hall Theorem 19.9 is not formalised),
  Gibbs states.

## A. The uncertainty principle (Hall Ch. 12, pp. 239–251)

**Hall's statements.**
- Def 12.2 (p. 241): for symmetric `A` and a unit `ψ ∈ Dom A`,
  `(Δ_ψ A)² = ‖(A − ⟨A⟩_ψ)ψ‖² = ‖Aψ‖² − ⟨ψ, Aψ⟩²` (only `Dom A` needed).
- Prop 12.3: `Δ_ψ A = 0` iff `ψ` is an eigenvector of `A`.
- Thm 12.4 (p. 242), Robertson: for symmetric `A, B` and a unit `ψ ∈ Dom(AB) ∩ Dom(BA)`,
  `(Δ_ψ A)²(Δ_ψ B)² ≥ ¼ |⟨ψ, [A, B]ψ⟩|²`. Proof: Cauchy–Schwarz for `(A − ⟨A⟩)ψ`, `(B − ⟨B⟩)ψ`,
  then `|z| ≥ |Im z|` and `Im ⟨A'ψ, B'ψ⟩ = (1/2i)⟨ψ, [A', B']ψ⟩`.
- Cor 12.5: if `[A, B] = iI` on `Dom(AB) ∩ Dom(BA)`, then `Δ_ψ A · Δ_ψ B ≥ ½`.
- Prop 12.6: the equality cases.
- §12.2: the periodic counterexample (`ψ_n ∉ Dom(BA)`), showing the domain condition matters.
- Thm 12.7 (p. 246), Heisenberg: `Δ_ψ X · Δ_ψ P ≥ ½` for every unit `ψ ∈ Dom X ∩ Dom P` on L²(ℝ),
  proved from `P` generating translations.
- Thm 12.8 (p. 247), the abstract form: self-adjoint `A, B` with `e^{iaB} Dom A ⊆ Dom A` and
  `A e^{iaB}ψ = e^{iaB}Aψ − a e^{iaB}ψ`; then `Δ_ψ A · Δ_ψ B ≥ ½` for every unit
  `ψ ∈ Dom A ∩ Dom B` (proof left to Exercise 5). Cor 12.9: the same for `X_j, P_j` on L²(ℝⁿ).
- §12.4 (pp. 249–250): equality iff `(X + iδP)ψ = λψ` for real `δ > 0`, and the minimum-uncertainty
  states are the Gaussians (Props 12.10, 12.11).

**State form.** Hall's Ch. 19 defines no variance for density matrices. The natural definition is
`Var_Φ(A) = ∫ (x − E_Φ(A))² dμ^A_Φ(x)` with `μ^A_Φ = S.distribution Φ A hA` and `E_Φ(A)` the
existing `expectation`; for a vector state it equals Hall's `(Δ_ψ A)²` by `distribution_vectorState`
and `spectralMeasure_variance`. Two tiers:
- **Bounded observables, any state.** `Var_Φ(A) · Var_Φ(B) ≥ ¼ |Φ([A, B])|²` for bounded
  self-adjoint `A, B` and every `ExpectationFamily` `Φ`, from Cauchy–Schwarz for the positive
  functional `Φ` and `Var_Φ(A) = Φ(A²) − Φ(A)²`. Domain-free.
- **Unbounded observables, vector states.** Thm 12.4, Thm 12.8 and Cor 12.5 for `vectorState ψ`,
  where domains make sense. A mixed-state unbounded version needs density matrices as operators
  (Hall Theorem 19.9, not formalised) and is better deferred.

**Plan and size.**
1. Variance (definition), its vector-state form, Prop 12.3 (from `spectralMeasure_variance` and
   the eigenvector lemmas in `Eigenvector.lean`).
2. The Robertson inequality, Thm 12.4 and Cor 12.5, and the bounded-state version: inner-product
   API and `GNS.cauchy_schwarz_inequality`.
3. Thm 12.8, the abstract Heisenberg form, from the generator of `e^{iaB}` (Stone,
   `generator_expUnitary`). This gives the `ΔX·ΔP ≥ ½` content without L²(ℝ).
4. Optional: `X`, `P` on L²(ℝⁿ), Thm 12.7, Cor 12.9, the Gaussian minimisers (Props 12.10, 12.11);
   these need the L²(ℝⁿ) layer of B.

Estimate: 10–15 declarations for 1–3 (low risk); about 15 more for 4 (shared with B).
Main risk: domain bookkeeping for `Dom(AB) ∩ Dom(BA)` with `LinearPMap`, which has no composition
API in Mathlib (the repository's unbounded products, `Spectral/Unbounded`, may serve; to check).
Thm 12.8 avoids products altogether, which is a reason to prefer it as the headline form.

## B. The Stone–von Neumann theorem (Hall Ch. 14, pp. 279–304)

**Hall's statements.**
- Def 14.2 (p. 284): self-adjoint `A_1, …, A_n, B_1, …, B_n` satisfy the exponentiated
  commutation relations if the unitary groups `e^{isA_j}` commute among themselves, the
  `e^{itB_k}` commute among themselves, and `e^{isA_j} e^{itB_k} = e^{−istδ_jk} e^{itB_k} e^{isA_j}`.
- Notation 14.3 and (14.10): the Weyl operators `W(a, b) = e^{i(a·A + b·B)}`, with the product law
  `W(a, b) W(a', b') = e^{−i(a·b' − b·a')/2} W(a + a', b + b')`.
- Def 14.6: irreducibility, no nontrivial closed subspace invariant under all `e^{itA_j}`,
  `e^{itB_j}`. Prop 14.7: `X`, `P` act irreducibly on L²(ℝⁿ).
- Thm 14.8 (p. 286): if `A, B` satisfy Def 14.2 then `H = ⊕_ℓ V_ℓ`, orthogonal closed invariant
  subspaces, with unitaries `U_ℓ : V_ℓ → L²(ℝⁿ)` intertwining `e^{itA_j}`, `e^{itB_j}` with
  `e^{itX_j}`, `e^{itP_j}`; if irreducible, one unitary `U : H → L²(ℝⁿ)`, unique up to a phase.

**Hall's proof.**
1. Def 14.9: `Q(f) = (2π)^{−n} ∫ f̂(a, b) W(a, b) da db` for Schwartz `f` on ℝ²ⁿ.
2. Prop 14.10: `Q(f)` self-adjoint for real `f`; `W(a, b) Q(f)` and `Q(f) W(a, b)` are again of
   the form `Q(·)`; `Q(f)Q(g) = Q(f ⋆ g)` (Moyal product); `Q(f) = 0 ⇒ f = 0`.
3. Lemma 14.11: for the Gaussian `f_0`, `Q(f_0) W(a, b) Q(f_0) = e^{−|a|²/4 − |b|²/4} Q(f_0)`
   (taking σ = 1), so `Q(f_0)` is a projection. Hall computes this in the Schrödinger
   representation, where `Q(f_0) = |φ_0⟩⟨φ_0|` for the Gaussian ground state (Ex. 13.9 and (13.20)).
4. Prop 14.7 from `Q(f_0)` having one-dimensional range in L²(ℝⁿ).
5. Thm 14.8: take an orthonormal basis `ψ^ℓ` of `Range Q(f_0)`; the vectors `W(a, b)ψ^ℓ` have the
   universal Gaussian Gram matrix of Lemma 14.11, so `W(a, b)ψ^ℓ ↦ W_Schr(a, b)φ_0` extends to a
   unitary of the closed span onto L²(ℝⁿ) (Prop 14.7 for surjectivity), intertwining by (14.10);
   the orthogonal complement of `⊕ V_ℓ` is invariant with `Q(f_0)` nonzero on it unless it is 0.
§14.4 (Segal–Bargmann space) is an application and is out of scope.

**Plan and size.**
1. The Schrödinger representation on `L²(ℝⁿ)`: `e^{isX_j}` (multiplication by `e^{isx_j}`) and
   `e^{itP_j}` (translation), unitary and strongly continuous; the relations (Ex. 14.4).
2. The relations as a definition, and the Weyl operators with (14.10).
3. `Q(f)` (only `f_0` and what the proof needs may suffice) and Lemma 14.11.
4. Irreducibility of the Schrödinger representation (Prop 14.7).
5. The theorem, with the direct-sum decomposition and uniqueness up to a phase.

Estimate: 10–15 declarations for 1, 25–40 for 2–5. The largest of the three projects.
Main risks:
- **Integration in `B(H)`.** `(a, b) ↦ W(a, b)` is strongly but not norm continuous, and `B(H)` is
  not separable, so a Bochner integral in `B(H)` is not available in general. The robust route is a
  weak integral: define `Q(f)` through the bounded sesquilinear form
  `(φ, ψ) ↦ ∫ f̂(a, b) ⟨φ, W(a, b)ψ⟩` (Riesz / `ContinuousLinearMap` from a bounded form), or as a
  strong (vector-valued Bochner) integral `ψ ↦ ∫ f̂ W(·)ψ` in `H`, which is separable-free.
- **The Gaussian projection.** Lemma 14.11 via Hall's Ex. 13.9 needs the Weyl calculus of Ch. 13;
  a direct Gaussian-integral computation in L²(ℝⁿ) may be shorter.
- **L²(ℝⁿ) API:** strong continuity of translation and of multiplication by characters is not
  located in Mathlib (to check; Schwartz density gives it).
- **The isometric extension** from the span of `W(a, b)ψ^ℓ` to its closure.

## C. Gibbs states are KMS states

**Not in Hall.** Hall's §19.5 (eqs 19.8–19.9, around p. 431) mentions the thermal state
`ρ = e^{−βĤ}/Z(β)`, `Z(β) = trace e^{−βĤ}`, "provided `e^{−βĤ}` is trace class", with no theorem.

**The standard result** (Bratteli–Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*,
Section 5.3; exact proposition number to verify): for self-adjoint `H` with `e^{−βH}` trace class,
`ω_β(A) = Tr(e^{−βH}A)/Tr(e^{−βH})` is a `(τ, β)`-KMS state on `B(H)` for
`τ_t(A) = e^{itH} A e^{−itH}`, and it is the only one. In the library's convention
(`IsKMSState`: `F(t) = ω(a τ_t(b))`, `F(t + iβ) = ω(τ_t(b) a)`), `F(z) = Tr(e^{−βH} a e^{izH} b e^{−izH})/Z`
satisfies both boundary conditions by cyclicity of the trace, so `β > 0` pairs with `e^{−βH}` as
expected (hand calculation, to be checked in Lean).

**Plan and size.**
1. Scope (decision): finite-dimensional `H`, where Mathlib's `LinearMap.trace` gives the Gibbs state
   directly and `F` is entire; or a Hamiltonian with an orthonormal eigenbasis and
   `∑ e^{−βE_j} < ∞` (discrete spectrum), with the Gibbs state as a basis sum
   `Φ_β(A) = ∑' j, e^{−βE_j}⟨e_j, A e_j⟩ / ∑' j, e^{−βE_j}`, which avoids a general trace-class
   theory; or a trace-class theory (a separate large project, also needed for Hall Theorem 19.9).
2. The Gibbs state as an `ExpectationFamily`, and a bridge `ExpectationFamily H → GNS.State (H →L[ℂ] H)`
   (positivity from `Φ.nonneg`; norm 1 needs `‖Φ(A)‖ ≤ ‖A‖` for all `A`, to check).
3. The dynamics `τ_t = Ad e^{itĤ}` as `ℝ → (B(H) ≃⋆ₐ[ℂ] B(H))` (`conjStarAlgEquiv` of `expUnitary`),
   and its relation to `S.evolution` (which conjugates the other way; a sign check).
4. Gibbs ⇒ KMS: the KMS function as a double spectral sum, uniformly convergent on the strip;
   holomorphy, boundedness, boundary values.
5. Optional: uniqueness and the converse (KMS ⇒ Gibbs).

Estimate: 12–20 declarations for Gibbs ⇒ KMS in the discrete-spectrum or finite-dimensional case.
Risks: the `ExpectationFamily`/`GNS.State` bridge, uniform convergence on the strip, and, if chosen,
the trace-class gap.

## D. Quick wins

- **Robertson for bounded observables in every state** (A, tier 1): a few declarations.
- **Zero variance iff eigenvector** (Prop 12.3): almost present (`spectralMeasure_variance`).
- **Ehrenfest** is already `hasDerivAt_evolution_apply` for bounded observables; a named statement
  for unbounded `X`, `P` waits for the L²(ℝⁿ) layer.

## E. Recommended order

1. **A, tiers 1–3**: the uncertainty principle as Robertson (bounded, any state; unbounded, vector
   states) and Hall's Thm 12.8. Low risk, a headline card on its own.
2. **C in the discrete-spectrum form**: Gibbs ⇒ KMS, which links the quantum-mechanics tab to the
   modular theory of Chapter 10.
3. **B, with the L²(ℝⁿ) layer first** (which also gives A's Thm 12.7, Cor 12.9 and the Gaussian
   minimisers). The largest; it needs the weak-integral decision.

## F. Decisions

1. **Decided: variance in state form.** `Var_Φ(A) = ∫ (x − E_Φ(A))² dμ^A_Φ(x)`, with `μ^A_Φ` the
   distribution of Axiom 6 and `E_Φ(A)` the existing `expectation`. For a vector state it equals
   Hall's `(Δ_ψ A)²` (a lemma, from `distribution_vectorState` and `spectralMeasure_variance`).
   The unbounded Robertson inequality is stated for vector states; the bounded one for every state.
2. **Decided: both headline forms of the uncertainty principle,** Hall's Theorem 12.4 (Robertson,
   with `Dom(AB) ∩ Dom(BA)`) and Theorem 12.8 (the exponentiated form), with Corollary 12.5 and,
   once the Schrödinger representation exists, Theorem 12.7 and Corollary 12.9.
3. **Decided: encoding (a).** The canonical commutation relations are `2n` strongly continuous
   one-parameter unitary groups `e^{isA_j}`, `e^{itB_k}` with Hall's three relations of
   Definition 14.2; Stone's theorem recovers the self-adjoint `A_j`, `B_k`. The Weyl operators
   `W(a, b)` of Notation 14.3 are derived, with the product law (14.10) as a lemma.
4. **Decided: general `n`.**
5. **Decided: the concrete Schrödinger representation** on
   `Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))`: `e^{isX_j}` multiplication by
   `e^{isx_j}`, `e^{itP_j}` translation by `t e_j`. (The alternative, stating the theorem only as
   uniqueness of irreducible representations without L²(ℝⁿ), is not pursued; the proof needs the
   concrete representation for the Gaussian projection anyway.)
6. **Decided: Hall's irreducibility,** Definition 14.6: no closed subspace other than `{0}` and `H`
   is invariant under all `e^{itA_j}` and `e^{itB_j}`. It is the form the proof of Theorem 14.8 uses.
   The equivalence with a trivial commutant (Schur's lemma) is a later lemma if needed.
7. **Decided: `Q(f)` as a strong integral,** `Q(f)ψ = ∫ f̂(a, b) • W(a, b)ψ d(a, b)`, a Bochner
   integral in `H` of a continuous integrand, giving a bounded operator with `‖Q(f)‖ ≤ ‖f̂‖₁`; the
   weak formula `⟨φ, Q(f)ψ⟩ = ∫ f̂(a, b) ⟨φ, W(a, b)ψ⟩` is a lemma. This replaces Hall's Bochner
   integral in `B(H)`, which does not exist in general (`W` is only strongly continuous and `B(H)`
   is not separable). Products and Fubini are computed on matrix elements.
8. **Decided: Gibbs states through a trace-class theory.** The hypothesis is that `e^{−βĤ}` is
   trace class and the Gibbs state is `Φ_β(A) = Tr(e^{−βĤ}A)/Tr(e^{−βĤ})`, as in Hall §19.5. A
   trace-class `e^{−βĤ}` forces pure point spectrum with eigenvalues of finite multiplicity tending to
   `+∞`, so this covers every Gibbs state on `B(H)`; the eigenbasis sum is a lemma, not the
   definition. The theory (trace of positive operators, trace class, cyclicity, `Tr(ρA)` for bounded
   `A`) also serves Hall's Proposition 19.8 and Theorem 19.9 (states and density matrices) and the
   trace-class `**Restriction:**` in `Composite.lean`.
9. **Decided: a bridge `ExpectationFamily H → GNS.State (H →L[ℂ] H)`,** so that the Gibbs theorem
   uses the existing `IsKMSState` and the Chapter 10 API. Positivity comes from `Φ.nonneg`; the
   norm `‖Φ‖ = Φ(1) = 1` for a positive functional on a unital C*-algebra is to be found in Mathlib
   or proved as a short lemma. The theorem then reads: the Gibbs state, as a state, is KMS at `β`
   for `Ad e^{itĤ}`.

Each new definition (variance, the relations, the Weyl operators, the Schrödinger representation,
irreducibility, `Q(f)`, trace class and trace, the Gibbs state, the bridge) needs guard approval
for its file.
