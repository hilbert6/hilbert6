# Scout memo: trace-class operators, Hall's Theorem 19.9, and Gibbs states as KMS states

Status: findings; the ten design decisions are recorded in §5. Follows
`scout-qm-headline-results-2026-12-27.md` (§C; decisions 8 and 9: Gibbs states through a
trace-class theory, and a bridge `ExpectationFamily → GNS.State`). Page numbers are those of Hall,
*Quantum Theory for Mathematicians* (GTM 267). The library uses ℏ = 1 and states in state form
(`ExpectationFamily`, Hall Definition 19.6).

## 1. Hall's statements

**Trace class (§19.2, pp. 421–422), stated without proof** (Hall cites Reed–Simon Vol. I, Ch. VI):
- Prop 19.1: for `A ≥ 0`, `∑_j ⟨e_j, A e_j⟩ ∈ [0, ∞]` does not depend on the orthonormal basis.
- Def 19.2: `trace A` for `A ≥ 0` is that sum; `A ≥ 0` is trace class if `trace A < ∞`; a general
  `A` is trace class if `√(A*A)` is.
- Prop 19.3: for trace-class `A`, `∑ ⟨e_j, A e_j⟩` converges absolutely and is basis-independent;
  `trace A* = conj trace A`; `AB`, `BA` trace class for bounded `B`, and `trace AB = trace BA`.
- Remark: a trace-class self-adjoint operator is compact, with an orthonormal eigenbasis and
  `∑ |λ_j| < ∞`.
- Def 19.4, Prop 19.5: Hilbert–Schmidt operators (`trace A*A < ∞`); products of two are trace
  class, with cyclicity.

**States and density matrices (§19.3, pp. 423–425):**
- Def 19.7: a density matrix is `ρ` self-adjoint, `ρ ≥ 0`, `trace ρ = 1`.
- Prop 19.8: `Φ_ρ(A) = trace(ρA)` is a family of expectation values. Proof: `Φ_ρ(I) = 1`;
  reality on self-adjoint `A`; `trace(ρA) = trace(ρ^{1/2} A ρ^{1/2}) ≥ 0` for `A ≥ 0`; continuity
  along strongly convergent sequences by uniform boundedness and dominated convergence over the
  basis.
- Thm 19.9 (p. 424): every family of expectation values `Φ` is `Φ_ρ` for a unique density matrix
  `ρ`. Proof: `⟨ψ, ρφ⟩ := Φ(|φ⟩⟨ψ|)` is a bounded sesquilinear form, so it defines a bounded `ρ`
  (Prop A.63), positive since `|φ⟩⟨φ| ≥ 0`; `trace ρ = lim Φ(P_N) = Φ(I) = 1` by condition 4
  (`P_N` the projection onto the first `N` basis vectors); `Φ = Φ_ρ` on finite-rank operators,
  then on all `A` since `P_N A → A` strongly; uniqueness from the rank-one values.
  (Hall's step `|Φ(A)| ≤ ‖A‖` is proved in his Exercise 3 only for self-adjoint `A`; for general
  `A` the bound `2‖A‖` suffices for the form.)
- Prop 19.10: `trace(|ψ⟩⟨ψ| A) = ⟨ψ, Aψ⟩`.

**Partial trace (§19.5, pp. 430–431):** Thm 19.13: for a density matrix `ρ` on `H₁ ⊗̂ H₂` there
is a unique density matrix `ρ⁽¹⁾` with `trace(ρ⁽¹⁾ A) = trace(ρ (A ⊗ I))`, and (19.6)
`⟨φ, ρ⁽¹⁾ψ⟩ = ∑_k ⟨φ ⊗ f_k, ρ(ψ ⊗ f_k)⟩`.

**Gibbs (§19.5, p. 433, eqs 19.8–19.9):** the thermal state `ρ = e^{−βĤ}/Z(β)`,
`Z(β) = trace e^{−βĤ}`, "provided `e^{−βĤ}` is trace class". No theorem and no KMS in Hall.

## 2. Gibbs ⇒ KMS in the library's conventions

`IsKMSState α β ω` (`Hilbert6/AQFT/KMS.lean`) asks, for all `a, b`, for `F` continuous and bounded
on `0 ≤ Im z ≤ β`, holomorphic inside, with `F(t) = ω(a α_t(b))` and `F(t + iβ) = ω(α_t(b) a)`;
`ω : GNS.State A`, no continuity of `α` assumed.

For `α_t = Ad e^{itĤ}`, `ρ = e^{−βĤ}`, `ω = Tr(ρ ·)/Z`, and an eigenbasis `Ĥ e_j = E_j e_j` with
`a_{jk} = ⟨e_j, a e_k⟩`:
`F(z) = Z⁻¹ ∑_{j,k} e^{−βE_j} a_{jk} b_{kj} e^{iz(E_k − E_j)}`.
At `z = t` this is `ω(a α_t(b))`; at `z = t + iβ` the weight becomes `e^{−βE_k}` and the sum is
`ω(α_t(b) a)`. So `β > 0` pairs with `e^{−βĤ}` and `α_t = Ad e^{itĤ}`, with no sign flip (hand
calculation, to check in Lean). This `α` is also the library's dynamics:
`HallDensityMatrix.evolution` is `Φ ∘ α_t`.

**A strip majorant without Hölder inequalities.** For `0 ≤ Im z ≤ β`,
`|e^{−βE_j} e^{iz(E_k − E_j)}| ≤ e^{−βE_j} + e^{−βE_k}` (convexity of the exponent), and
`∑_{j,k} e^{−βE_j} |a_{jk}||b_{kj}| ≤ ‖a‖‖b‖ ∑_j e^{−βE_j}` (Cauchy–Schwarz in `k`, Parseval).
The double series is dominated uniformly on the strip by a summable family of entire terms, so
`continuousOn_tsum` and `differentiableOn_tsum_of_summable_norm` give continuity and holomorphy,
and the majorant gives the bound.

The converse (every KMS state on `B(H)` for this flow is the Gibbs state) is not needed for the
headline and is proposed as deferred.

## 3. What exists

- **Mathlib:** no infinite-dimensional trace, trace class, Hilbert–Schmidt or Schatten class
  (only `LinearMap.trace` in finite dimension, with `trace_eq_sum_inner`, `trace_rankOne`).
  Available tools: `HilbertBasis` with Parseval in `ℝ≥0∞` and `hasSum_inner_mul_inner`;
  `exists_hilbertBasis`; `CFC.sqrt` and `ContinuousLinearMap.abs`; the Loewner order on `B(H)`
  (`nonneg_iff_isPositive`, `StarOrderedRing`); `rankOne` (Hall's `|φ⟩⟨ψ|`);
  `continuousLinearMapOfBilin` (Hall Prop A.63 for sesquilinear forms); `banach_steinhaus`;
  `tendsto_tsum_of_dominated_convergence`; `differentiableOn_tsum_of_summable_norm`,
  `continuousOn_tsum`; `LinearIsometryEquiv.conjStarAlgEquiv` (`Ad U` as a `*`-automorphism of
  `B(H)`); the spectral theorem for compact self-adjoint operators in the form
  `orthogonalComplement_iSup_eigenspaces_eq_bot`, but no packaged Hilbert basis of eigenvectors.
- **Repository:**
  - `ExpectationFamily` with `apply_isSelfAdjoint` (Hall's Exercise 3), `vectorState`, `conjugate`.
  - `Composite.lean`: `reduced₁`, `reduced₂` already families of expectation values (Lemma 19.14
    is in effect proved); `existsUnique_reduced` (Thm 19.13 in state form) with the
    `**Restriction:**` line waiting on Theorem 19.9; `hasSum_reduced₁_rankOne`, which becomes
    (19.6) once `Φ(rankOne x y) = ⟨y, ρx⟩`; `tendsto_sum_rankOne_hilbertBasis` (the `P_N → I`
    step), but under `[Countable ι]`.
  - `GNS.State` (a continuous linear functional, positive, of norm 1) and the norm lemma
    `norm_eq_re_apply_one_of_positive` (`GNS/ExtremeState.lean`): `‖φ‖ = re φ(1)` for a positive
    functional. The bridge `ExpectationFamily H → GNS.State (H →L[ℂ] H)` is therefore short.
  - `expUnitary`, `adjoint_expUnitary`, `spectralMeasure_integral_apply_of_eigenvector`
    (`f(Ĥ) e_j = f(E_j) e_j` for bounded Borel `f`), the Hilbert tensor product with its product
    Hilbert basis.

## 4. Proposed decomposition

**A device that avoids the general theory.** For `ρ ≥ 0` with `S = √ρ` (`CFC.sqrt`), define the
trace pairing `Tr_ρ(A) = ∑_j ⟨S e_j, A S e_j⟩`, Hall's `trace(ρ^{1/2} A ρ^{1/2})`. The terms are
bounded by `‖A‖ ‖S e_j‖²`, so absolute summability is immediate once `trace ρ = ∑ ‖S e_j‖² < ∞`.
Prop 19.8 then needs no cyclicity, no polar decomposition and no general trace class.
`Tr_ρ(|φ⟩⟨ψ|) = ⟨ψ, ρφ⟩` is Parseval (Hall's Exercise 2). The usual formula
`Tr_ρ(A) = ∑ ⟨e_j, ρA e_j⟩` is an optional lemma (one Fubini argument).

Stages, each a pull request with its own landing card:

1. **Trace of positive operators** (about 7 declarations): `∑_j ‖S e_j‖²` in `ℝ≥0∞`;
   `∑_j ‖S e_j‖² = ∑_k ‖S* f_k‖²` (Parseval and `ENNReal.tsum_comm`); basis independence
   (Prop 19.1); `trace` and trace class for positive operators; density matrices; `Tr_ρ` with
   `Tr_ρ(I) = trace ρ` and the rank-one formula.
2. **Prop 19.8 and Thm 19.9** (about 8–10 declarations): the state `Φ_ρ` of a density matrix;
   the density matrix `ρ_Φ` of a state (sesquilinear form, positivity, `trace ρ_Φ = 1`); `Φ_{ρ_Φ} = Φ`
   (finite rank, then `P_N A → A`); uniqueness; Theorem 19.9 as an equivalence; Prop 19.10; the Born
   rule as `trace(ρ 1_E(A))`.
3. **Partial trace** (about 4 declarations): `ρ⁽¹⁾`, uniqueness, (19.6) and (19.7) from
   `hasSum_reduced₁_rankOne`; removal of the `**Restriction:**` line in `Composite.lean`.
4. **Gibbs ⇒ KMS** (about 12–16 declarations): the bridge to `GNS.State`; the flow
   `t ↦ Ad e^{itĤ}` and `IsOneParameterAut`; matrix elements of `α_t(b)` in the eigenbasis; the
   Gibbs state; the double-series representation; the strip majorant; continuity, holomorphy,
   boundedness and boundary values; the theorem.

## 5. Decisions

1. **Decided: the trace is a sum over an arbitrary Hilbert basis,** in `ℝ≥0∞` for positive
   operators, with a basis-independence lemma (Hall's Prop 19.1 and Def 19.2).
2. **Decided: general trace class,** following Hall's Def 19.2: `A` is trace class if `|A| = √(A*A)`
   (Mathlib's `ContinuousLinearMap.abs`) has finite trace. This brings Hall's Prop 19.3 into scope:
   for trace-class `A`, `∑_j ⟨e_j, A e_j⟩` converges absolutely and is basis-independent;
   `trace A* = conj trace A`; trace-class operators form a two-sided ideal, `AB` and `BA` are trace
   class for bounded `B`, and `trace AB = trace BA`. Consequences for the plan:
   - Stage 1 grows: the polar decomposition `A = U|A|` of a bounded operator (Mathlib does not appear
     to have it; the repository's `Spectral/Unbounded/Polar.lean` proves it for closed unbounded
     operators and may specialise to bounded ones through `toPMap`, to check), the Hilbert–Schmidt
     factorisation `A = (U|A|^{1/2})|A|^{1/2}`, absolute convergence and basis independence of the
     trace, linearity, the ideal property and cyclicity. Estimate: 25–40 declarations instead of 7.
   - The trace pairing `Tr_ρ(A)` of §4 is no longer needed as a separate device: `trace(ρA)` is defined
     directly, and `trace(ρA) = trace(ρ^{1/2} A ρ^{1/2})` is a lemma (cyclicity). The `Tr_ρ` argument
     remains the convenient proof route for Prop 19.8.
   - No `**Restriction:**` line is needed for trace class.
3. **Decided: Hilbert–Schmidt operators are internal,** used as lemmas in the trace-class theory, with
   no public definition (Hall's Prop 19.5 is not a target).
4. **Decided: density matrices are a structure** (`ρ`, positivity, trace one).
5. **Decided: Theorem 19.9 as an equivalence** `ExpectationFamily H ≃ DensityMatrix H`, with Hall's
   form `∃! ρ, ∀ A, Φ(A) = trace(ρA)` as a corollary.
6. **Decided: the Gibbs hypothesis in form (B),** literally "`e^{−βĤ}` is trace class", as the
   headline statement, with the eigenbasis `Ĥ e_j = E_j e_j`, `∑ e^{−βE_j} < ∞` derived as a lemma
   and used internally (form (A)). This needs `e^{−βĤ}` as a bounded operator (through a lower bound on
   `Ĥ` or a truncation of the function) and the passage from the eigenbasis of the compact operator
   `e^{−βĤ}` to one of `Ĥ`.
7. **Decided: a bridge `ExpectationFamily H → GNS.State (H →L[ℂ] H)` as a definition,** using the
   existing `norm_eq_re_apply_one_of_positive`; it needs guard approval for its file.
8. **Decided: `β > 0` only.**
9. **Decided: the flow `α_t = Ad e^{itĤ}`,** matching `HallDensityMatrix.evolution`, with no sign flip.
10. **Decided: the converse (KMS ⇒ Gibbs) and uniqueness are deferred.**

## 6. Risks

- **A countable Hilbert basis.** `ExpectationFamily.tendsto` is sequential, so the `P_N A → A` step
  needs an exhausting sequence of finite sets of basis vectors. Mathlib appears to lack "a Hilbert
  basis of a separable space has countable index" (to check; distinct orthonormal vectors are
  `√2` apart, so it holds). `Composite.lean` already carries `[Countable ι]` for this reason.
- **Double sums over arbitrary index types:** absolute summability for Fubini in `ℂ`
  (`Summable.tsum_comm`, `tsum_prod'`; names to check).
- **The eigenbasis** in encoding (B): Mathlib has the compact spectral theorem but no packaged Hilbert
  basis of eigenvectors.
- **Domains:** `spectralMeasure_integral_apply_of_eigenvector` needs `e_j ∈ Dom Ĥ` and
  `Ĥ e_j = E_j e_j` as hypotheses; the Gibbs hypothesis should package them.
- **Order instances:** the Loewner order used by `ExpectationFamily.nonneg` and the positivity in
  `GNS.State` should agree through `StarOrderedRing`; a likely place for small friction.

## 7. Size

Stage 1 (with general trace class, decision 2): about 700–1100 lines; Stage 2: 350–500; Stage 3: 100–180; Stage 4: 500–800. Each stage
introduces at most a few definitions (trace, density matrix, `Tr_ρ`, the bridge, the Gibbs state),
each needing guard approval for its file.
