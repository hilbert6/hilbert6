# Scout memo: uniqueness of the Gibbs KMS state

Status: findings; the seven design decisions are recorded in §5. Follows
`scout-trace-class-density-gibbs-2026-12-28.md` (decision 10: "the converse (KMS ⇒ Gibbs) and
uniqueness are deferred") and the proved §11.8 (`Hilbert6/QM/Hall/DensityMatrix/Gibbs.lean`,
headline `gibbs_isKMSState`). Units ℏ = 1; flow `α_t = Ad e^{itĤ}` (`heisenbergFlow`).

## 1. The statement

Hall's book does not treat KMS states, so the source is the standard W*-dynamical form
(Bratteli–Robinson vol. 2, §5.3; exact numbering to check): for `(B(H), Ad e^{itĤ})` with
`e^{−βĤ}` trace class and `β > 0`, the Gibbs state `tr(e^{−βĤ}A)/Z` is the unique **normal**
`(α, β)`-KMS state. Recent papers quote it in that form, e.g. arXiv:2211.01755. The strong form adds
the converse of existence: if some normal state is `(α, β)`-KMS, then `e^{−βĤ}` is trace class.

The library's `IsKMSState α β ω` (`Hilbert6/AQFT/KMS.lean`) is the analytic condition on a
`GNS.State` of a C\*-algebra: for all `a, b` a bounded `F`, continuous on `kmsStrip β`, holomorphic
inside, with `F(t) = ω(a α_t b)` and `F(t + iβ) = ω(α_t b · a)`. It asks for no continuity of `α`.

## 2. The proof in the library's conventions

Fix an eigenbasis from `exists_gibbs_eigenbasis`: `Ĥ e_j = E_j e_j`, `G e_j = g_j e_j`,
`g_j = e^{−βE_j}`, `∑ g_j < ∞` (`IsGibbsEigenbasis`). Write `E_{jk} = rankOne ℂ e_j e_k`, i.e.
`|e_j⟩⟨e_k|`.

1. **Matrix units are eigenoperators of the flow.** `α_t(E_{lk}) = e^{it(E_l − E_k)} E_{lk}`,
   from `expUnitary_apply_of_eigenvector` or `inner_heisenbergFlow_apply_of_eigenvector`.
2. **The eigenoperator form of KMS (general lemma).** If `α_t b = e^{iλt} b` for all `t`, then
   `ω(b a) = e^{−βλ} ω(a b)` for every `a`. Proof: the KMS function of `(a, b)` has
   `F(t) = c₁e^{iλt}` and `F(t + iβ) = c₂e^{iλt}` with `c₁ = ω(ab)` and `c₂ = ω(ba)`. Put
   `G(z) = e^{−iλz}F(z)`, which is bounded on the strip because `|e^{−iλz}| ≤ e^{|λ|β}`. Then
   `G = c₁` on the bottom edge and `G = c₂e^{βλ}` on the top edge. With `d = c₂e^{βλ} − c₁`, the
   function `f = conj(d)·(G − c₁)` is real on both edges, so `eq_of_real_strip_boundary`
   (`Hilbert6/Analysis/StripRealBoundary.lean`, needs `0 < β`) makes it constant. Then
   `f(iβ) = f(0)` gives `|d|² = 0`. No new complex analysis is needed.
3. **Apply it with `a = E_{jl}` and `b = E_{lk}`.** Here `ab = E_{jk}` and `ba = δ_{jk} E_{ll}`. With
   `ω = ρ.state.toState`, `state_rankOne` gives `ω(E_{jk}) = ⟪e_k, ρ e_j⟫`, so
   `δ_{jk} ⟪e_l, ρ e_l⟫ = e^{−β(E_l − E_k)} ⟪e_k, ρ e_j⟫`.
   - `j ≠ k`, taking `l = j`: `⟪e_k, ρ e_j⟫ = 0`, so `ρ` is diagonal in the eigenbasis, even on
     degenerate eigenspaces.
   - `j = k`: `e^{βE_j} ⟪e_j, ρ e_j⟫ = e^{βE_l} ⟪e_l, ρ e_l⟫ =: c` for all `j` and `l`. So
     `ρ e_j = c g_j e_j`.
4. **Normalisation.** `tr ρ = c ∑ g_j = c Z = 1` (`traceNonneg_eq_tsum_of_eigenbasis`), so
   `c = Z⁻¹` and `ρ = Z⁻¹G = gibbs`, since both agree on a Hilbert basis.

Neither the group law of `α` nor invariance (`IsKMSState.invariant_of_pos`) is used. Step 3 needs
only the KMS condition on the finite-rank operators `E_{jl}` and `E_{lk}`.

**Why normality matters.** A singular state on `B(H)` vanishes on every compact operator, so steps
3 and 4 see only the normal part of `ω`. Whether the library's `IsKMSState` excludes singular KMS
states on `B(H)` is not settled:
- For the harmonic oscillator, the shift `S e_j = e_{j+1}` has `α_t S = e^{it} S`. Step 2 with
  `b = S` and `a = S*` gives `1 − ω(|e_0⟩⟨e_0|) = e^{−β}`, which no singular state satisfies.
- For spectra with growing clusters of nearly degenerate levels, which `∑ e^{−βE_j} < ∞` allows,
  such shift tests are inconclusive.
- The literature avoids the question by treating `B(H)` as a W*-system and stating uniqueness among
  normal states.

## 3. What exists

- **KMS and strip analysis:**
  - `IsKMSState`, `IsKMSState.correlation_eqOn` (uniqueness of the KMS function from both edges),
    `IsKMSState.invariant_of_pos`;
  - `Hilbert6.eq_of_real_strip_boundary`, `Hilbert6.eqOn_strip_of_eq_boundary`;
  - `Hilbert6/Analysis/EdgeVanishing.lean`: `eq_zero_of_eq_zero_on_Ioo`, for the half-plane only.
- **Gibbs side (`Gibbs.lean`):** `exists_gibbs_eigenbasis`, `IsGibbsEigenbasis`,
  `gibbs_partitionFunction(_eq_tsum)`, `DensityMatrix.gibbs`, `ExpectationFamily.toState(_apply)`,
  `heisenbergFlow(_apply)`, `inner_heisenbergFlow_apply_of_eigenvector`,
  `traceNonneg_eq_tsum_of_eigenbasis`, `gibbs_isKMSState`,
  `exists_hilbertBasis_eigenvectors_of_isCompactOperator`,
  `eigenvector_of_spectralMeasure_singleton_apply`.
- **Density matrices (`DensityMatrix.lean`):** `state_rankOne`, `ext`, `ext_inner_apply`,
  `ExpectationFamily.ext_rankOne`, `state_injective`, `equivDensityMatrix` (Hall Thm 19.9).
- **Mathlib:** `MeasureTheory.Measure.ext_of_charFun` (Fourier uniqueness, needed only for scope
  S2 below).

## 4. Proposed decomposition (scope S1, under hypothesis (G))

1. `lmm:kms-eigenoperator`: the eigenoperator relation `ω(b a) = e^{−βλ} ω(a b)`, for a general
   C\*-algebra, in `AQFT/KMS.lean`. Split out the strip step "`F = c₁e^{iλt}` and `c₂e^{iλt}` on
   the edges ⇒ `c₂ = e^{−βλ}c₁`" as its own lemma.
2. `lmm:heisenberg-flow-matrix-unit`: `α_t(E_{lk}) = e^{it(E_l − E_k)} E_{lk}`.
3. `lmm:kms-matrix-unit-relation`: the relation of step 3.
4. `lmm:kms-density-diagonal`: `⟪e_k, ρ e_j⟫ = 0` for `j ≠ k`.
5. `lmm:kms-density-weights`: `⟪e_j, ρ e_j⟫ = c g_j`.
6. `lmm:kms-density-constant`: `c = Z⁻¹`.
7. `thrm:gibbs-kms-unique`: a density matrix whose state is KMS equals `gibbs`.
8. `crllr:gibbs-kms-existsUnique`: `∃! ρ : DensityMatrix H, IsKMSState (heisenbergFlow hĤ) β
   ρ.state.toState`, with existence from `gibbs_isKMSState`; plus the `ExpectationFamily` form
   through `equivDensityMatrix`.

No new definitions.

## 5. Decisions

1. **Decided: normal states only,** i.e. density matrices, equivalently Hall's `ExpectationFamily`,
   through `toState`. This is the literature's statement and Hall's notion of state. Uniqueness among
   every `GNS.State (H →L[ℂ] H)`, singular states included, is not a target: as §2 explains, its
   truth is unresolved.
2. **Decided: assume (G) (scope S1),** i.e. `e^{−βĤ}` is trace class, exactly as in
   `gibbs_isKMSState`. The weakest-hypothesis form (S2: a KMS density matrix exists iff (G) holds,
   and it is then `gibbs`) is an optional later stage. Its extra work:
   - invariance `e^{−itĤ}ρe^{itĤ} = ρ`;
   - injectivity of `ρ`, which needs a strip version of `eq_zero_of_eq_zero_on_Ioo`;
   - a joint eigenbasis of `ρ` and `Ĥ`: the finite-dimensional eigenspaces of `ρ` are invariant
     under `e^{itĤ}`, and the restricted unitary group must be diagonalised;
   - `e^{itĤ}f = e^{itE}f ⇒ Ĥf = Ef`, via `ext_of_charFun` on `⟨f, P(·)f⟩` and
     `eigenvector_of_spectralMeasure_singleton_apply`;
   - deriving (G) in its functional-calculus form for the diagonal operator `∑ g_j E_{jj}`, the
     costliest step. S2 may instead conclude the eigenbasis form (`IsGibbsEigenbasis` and
     `∑ g_j < ∞`) and skip it.
3. **Decided: `0 < β`,** as in decision 8 of the trace-class memo.
   - `0 ≤ β` is not taken: at `β = 0`, (G) forces `dim H < ∞`, and the proof would need a case split.
   - `β < 0` must be excluded in any case. `kmsStrip β` is empty then, and `F` may be prescribed
     freely on the two disjoint lines, so every state is "KMS" and uniqueness fails unless
     `dim H = 1`. This is a property of the existing definition, not a proposal to change it.
4. **Decided: both headline forms:** the implication "KMS ⇒ `ρ = gibbs`" and `∃! ρ`, with the
   `ExpectationFamily` version as a corollary through `equivDensityMatrix`. The `∃! ρ` form is the
   landing-card statement.
5. **Decided: the eigenoperator lemma lives in `AQFT/KMS.lean`,** as a general C\*-algebra lemma
   (with its strip step split out), so other KMS computations can reuse it.
6. **Decided: new files.**
   - Lean: `Hilbert6/QM/Hall/DensityMatrix/GibbsUniqueness.lean` (`Gibbs.lean` is 1100 lines).
     There are no new definitions, so the lean-kit guard should not need an approval; the general
     lemma adds a theorem to `AQFT/KMS.lean`.
   - Blueprint: `sec11/hall-gibbs-uniqueness.tex`, holding a subsection of §11.8
     (`hall-gibbs-states.tex` is 684 lines, above the ~500-line target).
7. **Decided: update the not-proved appendix.** Replace the "Uniqueness of the KMS state of a Gibbs
   system" entry in `web/Manual/NotProved.lean` with two entries: uniqueness among all, possibly
   singular, states (decision 1), and the converse of existence, that a KMS density matrix forces
   `e^{−βĤ}` to be trace class (decision 2).

## 6. Risks

- **The basis-agreement step:** two bounded operators that agree on a Hilbert basis are equal.
  This is a small lemma, available through `HilbertBasis` expansions or `ext_inner_apply`.
- **ENNReal and real conversions in `c Z = 1`:** `traceNonneg` lives in `ℝ≥0∞`. The same friction
  as in Stage 4, with the lemmas already there.
- **Matching `ρ.state.toState` to `trace(ρ ∘ A)`:** `toState_apply` and `state_apply` should
  close it.
- **S2 only:** the finite-dimensional diagonalisation of a commuting unitary group, and the
  functional calculus of a diagonal operator. Neither is packaged in the library or in Mathlib, as
  far as checked.

## 7. Size

- S1: 8–12 declarations, 200–350 lines, one module. The analytic core is the half-page argument of
  §2, step 2, on top of `eq_of_real_strip_boundary`.
- S2: a further 15–25 declarations, 400–700 lines.
- Option 1(b): unknown, and needs a mathematical answer first.
