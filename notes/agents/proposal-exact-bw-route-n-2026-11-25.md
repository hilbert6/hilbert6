# Blueprint proposal: exact Bisognano–Wichmann in Minkowski via Route N (2026-11-25)

A **proposal** only: nothing here is in the blueprint or in Lean. It implements Route N of
`design-exact-bisognano-wichmann-2026-11-25.md` on top of BW-a
(`thrm:bisognano-wichmann-internal`).

The entries are written for a new subsection at the end of
`blueprint/src/sections/sec10/borchers-wedges.tex`, after `sbsctn:bw-internal`, in that file's
conventions:
- no `\lean`/`\leanok` (unformalized);
- `\uses` only to existing labels or to labels defined here.

All existing labels cited were checked to exist.

## Design decisions for the user

1. **D1, the Doplicher–Longo hypothesis** (`def:internal-symmetries-commute-covariance`). It is a
   hypothesis structure, not a theorem: "every internal symmetry commutes with U". Its Restriction
   line records that it is the conclusion of Doplicher–Longo Thms. 3.1 and 10.4 under one standard
   split (or modularly nuclear) pair of diamonds.
   - Compactness is **not** part of it. The kill-Z argument uses only commutation; compactness is
     Doplicher–Longo's route to commutation.
   - The argument needs only X = Z(t) and g = r (the rotation by π), so a weaker variant is
     possible. The proposal states the natural general form.
2. **D2, essential duality for the right wedge**, R(W_R)′ = R(W_L). Two options:
   - **(D2-hyp):** a hypothesis `def:wedge-duality`. Small; Stage 1 below.
   - **(D2-thm):** a theorem from (MC), `thrm:wedge-duality-from-mc`. It needs Takesaki's
     uniqueness theorem, the same new ingredient as Route K; Stage 2 below.
3. **Section placement:** a new `\subsection{Exact Bisognano--Wichmann}` after
   `sbsctn:bw-internal`. BW-a's Restriction line would then be revised to point at it. That
   wording change is the user's call.

## Stage 1: killing Z (with duality as a hypothesis)

```latex
\subsection{Exact Bisognano--Wichmann}\label{sbsctn:bw-exact}

Throughout this subsection the setting of Subsection~\ref{sbsctn:bw-internal} is in force: $(\pi, \Omega, U)$ is a covariant vacuum representation with $\pi$ weakly additive in the von Neumann sense, $\Delta^{it} = \Delta_{W_R}^{it}$, and $Z(t) = \Delta^{it}U(b(2\pi t))$ is the wedge modular defect (\ref{def:wedge-modular-defect}). $r = (R, 0)$ is the rotation by $\pi$ of \ref{lmm:rotation-pi-lorentz}, which maps $W_R$ onto $W_L$ (\ref{lmm:left-wedge-is-wedge}). The argument is that of Brunetti, Guido and Longo (\emph{Commun. Math. Phys.} 156 (1993) 201--219, Theorem~2.3 and Lemma~3.2): $Z(t)$ is an internal symmetry by BW-a; if internal symmetries commute with $U(r)$, essential duality forces $Z(t) = Z(-t)$, and a one-parameter group with this property is trivial.

\begin{definition}[Wedge Duality]
    \label{def:wedge-duality}
    \uses{def:region-algebra, def:right-wedge, def:left-wedge, def:von-neumann-algebra-commutant-convention}
    $(\pi, \Omega)$ satisfies \emph{wedge duality} for the right wedge if $R(W_R)' = R(W_L)$, with $R(\cdot)$ the region algebras of \ref{def:region-algebra}.

    The inclusion $R(W_L) \subseteq R(W_R)'$ always holds (\ref{crllr:opposite-wedge-locality}); duality is the reverse inclusion. Under (MC) it is a theorem (Brunetti, Guido and Longo, \emph{Commun. Math. Phys.} 156 (1993), Theorem~2.3(i); see \ref{thrm:wedge-duality-from-mc} if formalized). It can fail without (MC) (Yngvason, \emph{Lett. Math. Phys.} 31 (1994) 127--141).
\end{definition}

\begin{definition}[Internal Symmetries Commute with the Covariance Representation]
    \label{def:internal-symmetries-commute-covariance}
    \uses{def:covariant-vacuum-representation, def:internal-symmetry}
    Let $(\pi, \Omega, U)$ be a covariant vacuum representation (\ref{def:covariant-vacuum-representation}). \emph{Internal symmetries commute with $U$} if $X\,U(g) = U(g)\,X$ for every internal symmetry $X$ of $(\pi, \Omega)$ (\ref{def:internal-symmetry}) and every $g$ in the inhomogeneous Lorentz group.

    This is the conclusion of Doplicher and Longo (\emph{Invent. Math.} 75 (1984) 493--536), Theorem~10.4, under the hypothesis that for \emph{some} diamonds $\mathbf{B}_1 \subseteq \mathbf{B}_2$ the inclusion $(R(\mathbf{B}_1), R(\mathbf{B}_2), \Omega)$ is a standard split $W^*$-inclusion: $\Omega$ is cyclic and separating for $R(\mathbf{B}_1)$, $R(\mathbf{B}_2)$ and $R(\mathbf{B}_1)' \cap R(\mathbf{B}_2)$, and a type~I factor lies between $R(\mathbf{B}_1)$ and $R(\mathbf{B}_2)$. Their proof: the group of internal symmetries is a closed subgroup of the automorphism group of that inclusion, which is compact (their Theorem~3.1); the centre of the von Neumann algebra it generates is atomic; and $U$ induces finite-dimensional unitary representations of the Poincar\'e group on its blocks, which are trivial. By Buchholz, D'Antoni and Longo (\emph{Commun. Math. Phys.} 129 (1990) 115--138) the split hypothesis follows from modular nuclearity of the inclusion: nuclearity of $A \mapsto \Delta_{\mathbf{B}_2}^{1/4}A\Omega$ on $R(\mathbf{B}_1)$.

    \textbf{Restriction:} assumed rather than derived. The intended form derives it from one standard split, or modularly nuclear, pair of diamonds and strong continuity of $U$ on the whole group (which Definition~\ref{def:covariant-vacuum-representation} asks only along one-parameter subgroups), and is waiting on type~I factors or nuclear maps, Doplicher--Longo's Theorems~3.1 and~10.4, and the Buchholz--D'Antoni--Longo implication from modular nuclearity to split.
\end{definition}

\begin{lemma}[The Rotation by $\pi$ Reverses the Boosts]
    \label{lmm:rotation-conjugates-boost}
    \uses{lmm:rotation-pi-lorentz, def:wedge-boost, def:boost-matrix}
    For every $s \in \mathbb{R}$, $r\,b(s)\,r^{-1} = b(-s)$, that is $R\,\Lambda(s)\,R = \Lambda(-s)$.
\end{lemma}
\begin{proof}
    \uses{lmm:boost-matrix-group-law}
    $R^{-1} = R$ (\ref{lmm:rotation-pi-lorentz}). For $x = (x^0, x^1, x^2, x^3)$, $Rx = (x^0, -x^1, -x^2, x^3)$, so $\Lambda(s)Rx = (\cosh s\,x^0 - \sinh s\,x^1,\ \sinh s\,x^0 - \cosh s\,x^1,\ -x^2,\ x^3)$ and $R\Lambda(s)Rx = (\cosh s\,x^0 - \sinh s\,x^1,\ -\sinh s\,x^0 + \cosh s\,x^1,\ x^2,\ x^3) = \Lambda(-s)x$, since $\cosh$ is even and $\sinh$ odd. The translation parts are $0$.
\end{proof}

\begin{lemma}[The Left Wedge Modular Group under Wedge Duality]
    \label{lmm:left-wedge-modular-group}
    \uses{def:wedge-duality, def:modular-unitary-group, thrm:wedge-cyclic-separating}
    Assume wedge duality (\ref{def:wedge-duality}). Then $\Delta_{W_L}^{it} = \Delta_{W_R}^{-it}$ for every $t \in \mathbb{R}$.
\end{lemma}
\begin{proof}
    \uses{lmm:commutant-modular-unitary-group}
    $\Omega$ is cyclic and separating for $R(W_R)$ (\ref{thrm:wedge-cyclic-separating}). By Lemma~\ref{lmm:commutant-modular-unitary-group}, the modular unitary group of $(R(W_R)', \Omega)$ is $t \mapsto \Delta_{W_R}^{-it}$, and $R(W_R)' = R(W_L)$ by hypothesis.
\end{proof}

\begin{lemma}[The Rotation by $\pi$ Reverses the Wedge Modular Defect]
    \label{lmm:wedge-modular-defect-rotation}
    \uses{def:wedge-modular-defect, def:wedge-duality}
    Assume wedge duality (\ref{def:wedge-duality}). Then $U(r)\,Z(t)\,U(r)^{-1} = Z(-t)$ for every $t \in \mathbb{R}$.
\end{lemma}
\begin{proof}
    \uses{crllr:wedge-modular-covariance, lmm:left-wedge-is-wedge, lmm:left-wedge-modular-group, lmm:rotation-conjugates-boost, lmm:translation-unitaries}
    $U(r)Z(t)U(r)^{-1} = \big(U(r)\Delta_{W_R}^{it}U(r)^{-1}\big)\big(U(r)U(b(2\pi t))U(r)^{-1}\big)$. The first factor is $\Delta_{rW_R}^{it} = \Delta_{W_L}^{it}$ (\ref{crllr:wedge-modular-covariance}, \ref{lmm:left-wedge-is-wedge}), which is $\Delta_{W_R}^{-it}$ by \ref{lmm:left-wedge-modular-group}. The second is $U(r\,b(2\pi t)\,r^{-1}) = U(b(-2\pi t))$ by the group law (\ref{lmm:translation-unitaries}) and \ref{lmm:rotation-conjugates-boost}. So the product is $\Delta_{W_R}^{-it}U(b(-2\pi t)) = Z(-t)$.
\end{proof}

\begin{lemma}[An Even One-Parameter Group is Trivial]
    \label{lmm:even-one-parameter-group-trivial}
    Let $t \mapsto V(t)$ be a one-parameter group of unitaries, $V(0) = 1$ and $V(s + t) = V(s)V(t)$, with $V(t) = V(-t)$ for every $t$. Then $V(t) = 1$ for every $t$.
\end{lemma}
\begin{proof}
    For every $t$, $V(2t) = V(t)V(t) = V(t)V(-t) = V(0) = 1$. Every real number is $2t$ for $t$ its half.
\end{proof}

\begin{theorem}[Exact Bisognano--Wichmann for the Right Wedge]
    \label{thrm:bisognano-wichmann-exact}
    \uses{def:covariant-vacuum-representation, def:weak-additivity-von-neumann, def:wedge-modular-covariance, def:wedge-duality, def:internal-symmetries-commute-covariance, def:modular-unitary-group, def:wedge-boost}
    Let $(\pi, \Omega, U)$ be a covariant vacuum representation with $\pi$ weakly additive in the von Neumann sense. Assume modular covariance for the right wedge (\ref{def:wedge-modular-covariance}), wedge duality (\ref{def:wedge-duality}), and that internal symmetries commute with $U$ (\ref{def:internal-symmetries-commute-covariance}). Then for every $t \in \mathbb{R}$,
    \begin{align}
        \Delta_{W_R}^{it} = U(b(-2\pi t)).
    \end{align}
\end{theorem}
\begin{proof}
    \uses{thrm:bisognano-wichmann-internal, crllr:wedge-modular-defect, lmm:wedge-modular-defect-rotation, lmm:even-one-parameter-group-trivial}
    By BW-a (\ref{thrm:bisognano-wichmann-internal}), $Z(t)$ is an internal symmetry and $\Delta_{W_R}^{it} = Z(t)U(b(-2\pi t))$. By hypothesis $Z(t)$ commutes with $U(r)$, so \ref{lmm:wedge-modular-defect-rotation} gives $Z(t) = U(r)Z(t)U(r)^{-1} = Z(-t)$. $Z$ is a one-parameter unitary group (\ref{crllr:wedge-modular-defect}), so $Z \equiv 1$ by \ref{lmm:even-one-parameter-group-trivial}.
\end{proof}

\begin{corollary}[Exact Bisognano--Wichmann for Every Wedge]
    \label{crllr:bisognano-wichmann-exact-all-wedges}
    \uses{thrm:bisognano-wichmann-exact, def:wedge, def:wedge-boost}
    Under the hypotheses of Theorem~\ref{thrm:bisognano-wichmann-exact}, for every $g$ in the inhomogeneous Lorentz group and every $t \in \mathbb{R}$, $\Delta_{gW_R}^{it} = U(b_g(-2\pi t))$, with $b_g(s) = g\,b(s)\,g^{-1}$ (\ref{def:wedge-boost}).
\end{corollary}
\begin{proof}
    \uses{crllr:wedge-modular-covariance, lmm:translation-unitaries}
    $\Delta_{gW_R}^{it} = U(g)\Delta_{W_R}^{it}U(g)^{-1}$ (\ref{crllr:wedge-modular-covariance}) $= U(g)U(b(-2\pi t))U(g)^{-1} = U(g\,b(-2\pi t)\,g^{-1})$ by the group law (\ref{lmm:translation-unitaries}).
\end{proof}
```

**Remark** (prose for after the corollary). Theorem `thrm:bisognano-wichmann-exact` does not use
Borchers' theorem beyond BW-a's factorisation:
- The commutation of Z with the translations is not needed.
- With BW-a's J U(a) J = U(ja), it gives the full modular data of W_R in terms of U, except for
  J_{W_R} itself. J_{W_R} is not U of a group element, because the wedge reflection is not
  orthochronous (`def:wedge-reflection`).

Stage 1 adds 2 definitions (hypotheses), 4 lemmas, 1 theorem and 1 corollary. Every proof is a few
lines on existing results, apart from `lmm:rotation-conjugates-boost`, which is a matrix
computation like `lmm:rotation-pi-lorentz`.

## Stage 2 (optional): wedge duality from (MC)

This replaces the hypothesis `def:wedge-duality` by a theorem. Its one substantial new ingredient
is **Takesaki's uniqueness theorem**: a KMS flow is the modular flow. That is also the core of
Route K, so it serves both routes.

```latex
\begin{theorem}[Takesaki's Uniqueness Theorem]
    \label{thrm:takesaki-kms-uniqueness}
    \uses{def:cyclic-separating-vector, def:modular-algebra, def:vector-state, def:modular-automorphism, def:kms-state}
    Let $\mathcal{M}$ be a von Neumann algebra with a cyclic and separating unit vector $\Omega$, and let $t \mapsto \alpha_t$ be a one-parameter group of $*$-automorphisms of $\mathcal{M}$, implemented by a strongly continuous unitary group fixing $\Omega$, such that the vector state $\omega_\Omega$ is a KMS state at inverse temperature $1$ for $\alpha$ (\ref{def:kms-state}). Then $\alpha_t = \sigma_{-t}$ for every $t$, where $\sigma$ is the modular automorphism group (\ref{def:modular-automorphism}).
\end{theorem}
\begin{proof}
    \uses{thrm:takesaki-kms, thrm:kms-invariance, thrm:strip-uniqueness, thrm:modular-power-holomorphic}
    Takesaki (\emph{Theory of Operator Algebras II}, Theorem~VIII.1.2); Bratteli and Robinson, Theorem~5.3.10. For $x, y \in \mathcal{M}$, the functions $t \mapsto \omega_\Omega(x\alpha_t(y))$ and $t \mapsto \omega_\Omega(x\sigma_{-t}(y))$ both extend to bounded continuous functions on the strip $0 \le \operatorname{Im} z \le 1$, holomorphic inside, with the same boundary relation; the latter by Takesaki's theorem in the direction already formalized (\ref{thrm:takesaki-kms}). The difference vanishes by the strip uniqueness theorem (\ref{thrm:strip-uniqueness}). This is to be split into lemmas when drafted for real; it is the only large node of Stage~2.
\end{proof}

\begin{lemma}[A Modular-Invariant Subalgebra with Cyclic Vector is the Whole Algebra]
    \label{lmm:modular-invariant-subalgebra}
    \uses{def:cyclic-separating-vector, def:modular-unitary-group, def:tomita-operator}
    Let $\mathcal{N} \subseteq \mathcal{M}$ be von Neumann algebras, $\Omega$ cyclic and separating for $\mathcal{M}$ and cyclic for $\mathcal{N}$, with $\Delta_{\mathcal{M}}^{it}\,\mathcal{N}\,\Delta_{\mathcal{M}}^{-it} = \mathcal{N}$ for every $t$. Then $\mathcal{N} = \mathcal{M}$.
\end{lemma}
\begin{proof}
    \uses{thrm:takesaki-kms-uniqueness, thrm:takesaki-kms, thrm:tomita, lmm:exp-generator-unique}
    $\Omega$ is separating for $\mathcal{N} \subseteq \mathcal{M}$, so $(\mathcal{N}, \Omega)$ is standard. The restriction of $\sigma^{\mathcal{M}}$ to $\mathcal{N}$ is a one-parameter automorphism group of $\mathcal{N}$ for which $\omega_\Omega$ is KMS (restrict \ref{thrm:takesaki-kms}), so it is $\sigma^{\mathcal{N}}$ by \ref{thrm:takesaki-kms-uniqueness}. Hence $\Delta_{\mathcal{N}}^{it}$ and $\Delta_{\mathcal{M}}^{it}$ fix $\Omega$ and implement the same automorphism of $\mathcal{N}$; as $\Omega$ is cyclic for $\mathcal{N}$ they are equal, and $\Delta_{\mathcal{N}} = \Delta_{\mathcal{M}}$ (\ref{lmm:exp-generator-unique}). So $S_{\mathcal{N}} \subseteq S_{\mathcal{M}}$ have the same domain $\operatorname{dom}\Delta^{1/2}$, hence are equal, and $J_{\mathcal{N}} = J_{\mathcal{M}}$. By Tomita's theorem (\ref{thrm:tomita}), $\mathcal{N} = J\mathcal{N}'J \supseteq J\mathcal{M}'J = \mathcal{M}$.
\end{proof}

\begin{lemma}[Under (MC) the Right Wedge Modular Group Preserves the Left Wedge Algebra]
    \label{lmm:mc-preserves-left-wedge}
    \uses{def:wedge-modular-covariance, def:region-algebra, def:left-wedge}
    Assume (MC) (\ref{def:wedge-modular-covariance}). Then $\Delta_{W_R}^{it}\,R(W_L)\,\Delta_{W_R}^{-it} = R(W_L)$ for every $t$.
\end{lemma}
\begin{proof}
    \uses{lmm:boost-preserves-wedge, lmm:poincare-diamond-inclusion, lmm:automorphism-commutant}
    For a diamond $\mathbf{B} \subseteq W_L$, $b(-2\pi t)\mathbf{B}$ is a diamond in $b(-2\pi t)W_L = W_L$ (\ref{lmm:boost-preserves-wedge}), and $\mathbf{B} \mapsto b(-2\pi t)\mathbf{B}$ is a bijection of the diamonds in $W_L$ (\ref{lmm:poincare-diamond-inclusion}). By (MC), conjugation by $\Delta_{W_R}^{it}$ maps $\mathcal{S}(W_L)$ onto itself, and it maps bicommutants to bicommutants (\ref{lmm:automorphism-commutant}), as in \ref{lmm:internal-symmetry-normalizes-regions}.
\end{proof}

\begin{theorem}[Wedge Duality from Modular Covariance]
    \label{thrm:wedge-duality-from-mc}
    \uses{def:covariant-vacuum-representation, def:weak-additivity-von-neumann, def:wedge-modular-covariance, def:wedge-duality}
    Under the hypotheses of \ref{thrm:bisognano-wichmann-internal}, $(\pi, \Omega)$ satisfies wedge duality (\ref{def:wedge-duality}): $R(W_R)' = R(W_L)$.
\end{theorem}
\begin{proof}
    \uses{crllr:opposite-wedge-locality, lmm:region-algebra-cyclic, lmm:commutant-modular-unitary-group, lmm:mc-preserves-left-wedge, lmm:modular-invariant-subalgebra, thrm:wedge-cyclic-separating}
    Let $\mathcal{M} = R(W_R)'$, for which $\Omega$ is cyclic and separating (\ref{thrm:wedge-cyclic-separating}) and whose modular group is $\Delta_{W_R}^{-it}$ (\ref{lmm:commutant-modular-unitary-group}). $\mathcal{N} = R(W_L) \subseteq \mathcal{M}$ (\ref{crllr:opposite-wedge-locality}), $\Omega$ is cyclic for $\mathcal{N}$ (\ref{lmm:region-algebra-cyclic}), and $\mathcal{N}$ is invariant under $\Delta_{W_R}^{-it}$ (\ref{lmm:mc-preserves-left-wedge} at $-t$). Lemma~\ref{lmm:modular-invariant-subalgebra} gives $\mathcal{N} = \mathcal{M}$.
\end{proof}
```

With Stage 2, `thrm:bisognano-wichmann-exact` drops the duality hypothesis. It would then use
`thrm:wedge-duality-from-mc` and keep `def:wedge-duality` only as the name of the property.

## Checks before turning this into blueprint text

- **`thrm:takesaki-kms-uniqueness`**:
  - its KMS convention must match `def:kms-state` and the library's `isKMSState_modularAutomorphism`
    (KMS at β = 1 for t ↦ σ_{−t});
  - the hypothesis that α is implemented by a unitary group fixing Ω may be derivable from KMS
    invariance (`thrm:kms-invariance`);
  - it needs a proper decomposition into lemmas. The cited labels `thrm:strip-uniqueness` and
    `thrm:modular-power-holomorphic` exist; how much they cover was not checked.
- **`lmm:modular-invariant-subalgebra`:** restricting a KMS state to an invariant subalgebra must be
  available in the library's KMS predicate. "S_N ⊆ S_M with equal domains ⇒ equal" needs the
  domain of S as dom Δ^{1/2} (polar decomposition, `thrm:polar-decomposition`).
- **`lmm:even-one-parameter-group-trivial`** has no `\uses`; it is elementary.
- **The (MC) sign convention:** Δ^{it}R(B)Δ^{−it} = R(b(−2πt)B), and `def:boost-matrix`. Under this
  convention, `lmm:wedge-modular-defect-rotation` uses r b(s) r⁻¹ = b(−s).
- **D1's Restriction line** mentions strong continuity of U on the whole group. That is also the
  existing restriction of `def:covariant-vacuum-representation`, so the two should be worded
  consistently.
