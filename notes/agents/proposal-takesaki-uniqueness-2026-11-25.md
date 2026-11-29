# Blueprint proposal: Takesaki's uniqueness theorem, a KMS flow is the modular flow (2026-11-25)

A **proposal** only: nothing here is in the blueprint or in Lean. It is Stage S0 of
`scout-type-iii1-crossed-product-2026-11-25.md`, and Stage 2 of
`proposal-exact-bw-route-n-2026-11-25.md` uses it.

**Placement.** The entries are written for the end of
`blueprint/src/sections/sec10/tomita-takesaki.tex`, after Takesaki's theorem
(`thrm:takesaki-kms`), as a subsection `sbsctn:takesaki-uniqueness`.

**Conventions:**
- no `\lean`/`\leanok`;
- every `\uses` target exists in the blueprint or is defined here (checked by grep);
- the KMS sign convention is the library's. `thrm:takesaki-kms` says the vector state is KMS at
  β = 1 for **t ↦ σ_{−t}**, so the converse here concludes α_t = σ_{−t}.

## The statement, in Lean terms

```
theorem eq_modularAutomorphism_of_isKMSState
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (C) (hC) (hΩ1 : ‖Ω‖ = 1)
    {α : ℝ → (modularAlgebra M ≃⋆ₐ[ℂ] modularAlgebra M)} (hα : IsOneParameterAut α)
    (hKMS : IsKMSState α 1 (vectorState (modularAlgebra M) Ω hΩ1)) (t : ℝ) :
    α t = modularAutomorphism hM hΩ C hC (-t)
```

No continuity or normality of α is assumed; both follow from the KMS condition. α is an arbitrary
one-parameter group of *-automorphisms of the modular algebra, the C*-algebra with underlying set M
(`def:modular-algebra`).

## Proof architecture

1. **Implement α.** By invariance (`thrm:kms-invariance`, `thrm:strip-liouville-pos`), α_t is
   implemented by a unitary V(t) with V(t)xΩ = α_t(x)Ω.
2. **Continuity.** V is strongly continuous: its matrix coefficients on MΩ are the boundary values
   of the KMS functions, which are continuous, and `lmm:weak-continuity-implies-strong` does the
   rest.
3. **Generator.** Stone's theorem (`thrm:hall-10.15`) gives V(t) = e^{itH} with H self-adjoint.
4. **The key analytic lemma** (new): if t ↦ ∫ e^{itλ} dμ(λ) extends to a bounded analytic function
   on the strip 0 ≤ Im z ≤ 1, then ∫ e^{−λ} dμ < ∞, and the extension at i equals it.
5. **Norm identity.** KMS for (b*, b) then gives ‖e^{−H/2}bΩ‖ = ‖b*Ω‖ = ‖Δ^{1/2}bΩ‖ for b ∈ M
   (`lmm:modular-sqrt-on-algebra`).
6. **Cores.** MΩ is a core for both Δ^{1/2} (Tomita core) and e^{−H/2} (invariance under V).
7. **Equal operators.** Two positive self-adjoint operators with a common core on which they have
   equal norms are equal. So e^{−H/2} = Δ^{1/2}, hence H = −log Δ, so V(t) = Δ^{−it} and
   α_t = σ_{−t}.

**Reuse:**
- KMS invariance (`IsKMSState.invariant_of_pos`);
- Schwarz reflection (`lmm:schwarz-reflection-zero`, `HorizontalLineRemovable.lean`);
- Stone's theorem;
- the unbounded functional calculus with composition (`crllr:fc-of-fc`) and domains
  (`lmm:fc-associated-measure`);
- the Tomita core and polar decomposition;
- `lmm:positive-square-root-unique`;
- `lmm:weak-continuity-implies-strong`.

**New analysis:** step 4, which is the main node, and step 6 for e^{−H/2}.

## Entries

```latex
\subsection{Takesaki's Uniqueness Theorem}\label{sbsctn:takesaki-uniqueness}

Theorem~\ref{thrm:takesaki-kms} shows that the vector state $\omega_\Omega$ is a KMS state at inverse temperature $1$ for the reversed modular flow $t \mapsto \sigma_{-t}$. This subsection proves the converse: a one-parameter group of $*$-automorphisms of $\mathcal{M}$ for which $\omega_\Omega$ is KMS at inverse temperature $1$ is the reversed modular flow. The KMS condition determines the dynamics. This is Takesaki's theorem in the form of Bratteli and Robinson, \emph{Operator Algebras and Quantum Statistical Mechanics~2}, Theorem~5.3.10, and Takesaki, \emph{Theory of Operator Algebras~II}, Theorem~VIII.1.2. Throughout, $\mathcal{M}$ is a von Neumann algebra on $\mathbf{H}$ with a cyclic and separating unit vector $\Omega$, $\Delta$, $J$ and $\sigma_t = \operatorname{Ad}\Delta^{it}$ are its modular objects, $\omega_\Omega$ is the vector state on the modular algebra (\ref{def:modular-algebra}, \ref{def:vector-state}), and $t \mapsto \alpha_t$ is a one-parameter group of $*$-automorphisms of the modular algebra (\ref{def:one-parameter-aut}) such that $\omega_\Omega$ is $(\alpha, 1)$-KMS (\ref{def:kms-state}). No continuity of $\alpha$ is assumed.

\begin{lemma}[The KMS Dynamics is Unitarily Implemented]
    \label{lmm:kms-unitary-implementation}
    \uses{def:kms-state, def:one-parameter-aut, def:modular-algebra, def:vector-state, def:cyclic-separating-vector, def:unitary-operator}
    For every $t \in \mathbb{R}$ there is a unique unitary $V(t)$ on $\mathbf{H}$ with $V(t)x\Omega = \alpha_t(x)\Omega$ for every $x \in \mathcal{M}$. Moreover $V(t)\Omega = \Omega$, $V(t)\,x\,V(t)^{-1} = \alpha_t(x)$ for $x \in \mathcal{M}$, $V(0) = 1$ and $V(s + t) = V(s)V(t)$.
\end{lemma}
\begin{proof}
    \uses{thrm:kms-invariance, thrm:strip-liouville-pos}
    By invariance (\ref{thrm:kms-invariance} with \ref{thrm:strip-liouville-pos}, $\beta = 1 > 0$), $\|\alpha_t(x)\Omega\|^2 = \omega_\Omega(\alpha_t(x^*x)) = \omega_\Omega(x^*x) = \|x\Omega\|^2$, so $x\Omega \mapsto \alpha_t(x)\Omega$ is a well-defined isometry on $\mathcal{M}\Omega$; well-defined because $\Omega$ is separating. Its domain $\mathcal{M}\Omega$ and its range $\alpha_t(\mathcal{M})\Omega = \mathcal{M}\Omega$ are dense, as $\Omega$ is cyclic, so it extends uniquely to a unitary. $V(t)\Omega = \alpha_t(1)\Omega = \Omega$. For $x, y \in \mathcal{M}$, $V(t)xy\Omega = \alpha_t(x)\alpha_t(y)\Omega = \alpha_t(x)V(t)y\Omega$, which gives $V(t)x = \alpha_t(x)V(t)$ on a dense set, hence everywhere. The group law follows from that of $\alpha$ on $\mathcal{M}\Omega$.
\end{proof}

\begin{lemma}[The Implementing Group is Strongly Continuous]
    \label{lmm:kms-unitary-continuous}
    \uses{lmm:kms-unitary-implementation, def:kms-state}
    $t \mapsto V(t)\psi$ is continuous for every $\psi \in \mathbf{H}$.
\end{lemma}
\begin{proof}
    \uses{lmm:weak-continuity-implies-strong}
    For $a, b \in \mathcal{M}$, $\langle a^*\Omega, V(t)b\Omega\rangle = \omega_\Omega(a\,\alpha_t(b))$, which is the restriction to $\mathbb{R}$ of the KMS function of $(a, b)$, continuous on the closed strip (\ref{def:kms-state}). The vectors $a^*\Omega$ and $b\Omega$ range over the dense set $\mathcal{M}\Omega$, so Lemma~\ref{lmm:weak-continuity-implies-strong} applies.
\end{proof}

\begin{lemma}[Analytic Continuation of a Fourier--Stieltjes Transform to a Strip]
    \label{lmm:fourier-stieltjes-strip}
    \uses{def:kms-state}
    Let $\mu$ be a finite positive Borel measure on $\mathbb{R}$ and $\beta > 0$. Suppose $F : \mathbb{C} \to \mathbb{C}$ is continuous and bounded on the strip $0 \le \operatorname{Im} z \le \beta$, holomorphic on its interior, and $F(t) = \int e^{it\lambda}\,d\mu(\lambda)$ for every real $t$. Then $\int e^{-\beta\lambda}\,d\mu(\lambda) < \infty$ and $F(i\beta) = \int e^{-\beta\lambda}\,d\mu(\lambda)$.
\end{lemma}
\begin{proof}
    \uses{lmm:schwarz-reflection-zero, lmm:half-plane-exp-bounds}
    For $\varepsilon > 0$ let $g_\varepsilon(t) = (4\pi\varepsilon)^{-1/2}e^{-t^2/4\varepsilon}$, whose Fourier transform is $\hat g_\varepsilon(\lambda) = e^{-\varepsilon\lambda^2}$. Put $F_\varepsilon(z) = \int F(z + s)\,g_\varepsilon(s)\,ds$ and $G_\varepsilon(z) = \int e^{iz\lambda}e^{-\varepsilon\lambda^2}\,d\mu(\lambda)$. $G_\varepsilon$ is entire, by the Gaussian factor, and bounded on the strip. $F_\varepsilon$ is continuous and bounded on the strip and holomorphic inside. By Fubini, they agree on $\mathbb{R}$. Their difference vanishes on $\mathbb{R}$, so it is identically $0$ on the strip, by Schwarz reflection across the real axis (\ref{lmm:schwarz-reflection-zero}) and the identity theorem. At $z = i\beta$, $\int e^{-\beta\lambda}e^{-\varepsilon\lambda^2}\,d\mu = F_\varepsilon(i\beta)$, and $|F_\varepsilon(i\beta)| \le \sup_{\text{strip}}|F|$. As $\varepsilon \downarrow 0$, $e^{-\varepsilon\lambda^2} \uparrow 1$, so monotone convergence gives $\int e^{-\beta\lambda}\,d\mu \le \sup|F| < \infty$. Then dominated convergence gives $G_\varepsilon(i\beta) \to \int e^{-\beta\lambda}\,d\mu$, while $F_\varepsilon(i\beta) \to F(i\beta)$ by continuity of $F$ on the line $\operatorname{Im} z = \beta$ and boundedness.
\end{proof}

\begin{lemma}[The KMS Norm Identity]
    \label{lmm:kms-norm-identity}
    \uses{lmm:kms-unitary-implementation, lmm:kms-unitary-continuous, thrm:hall-10.15, def:hall-10.5}
    Let $H$ be the self-adjoint generator of $V$, so that $V(t) = e^{itH}$ (Stone's theorem, \ref{thrm:hall-10.15}). For every $b \in \mathcal{M}$, $b\Omega \in \operatorname{Dom}(e^{-H/2})$ and $\|e^{-H/2}b\Omega\| = \|b^*\Omega\| = \|\Delta^{1/2}b\Omega\|$.
\end{lemma}
\begin{proof}
    \uses{lmm:fourier-stieltjes-strip, lmm:fc-associated-measure, lmm:modular-sqrt-on-algebra, def:spectral-measure}
    Let $\mu$ be the spectral measure of $H$ in the vector $b\Omega$ (\ref{def:spectral-measure}), a finite positive measure. The KMS function $F$ of the pair $(b^*, b)$ satisfies $F(t) = \omega_\Omega(b^*\alpha_t(b)) = \langle b\Omega, e^{itH}b\Omega\rangle = \int e^{it\lambda}\,d\mu$, and $F(t + i) = \omega_\Omega(\alpha_t(b)b^*)$. By Lemma~\ref{lmm:fourier-stieltjes-strip} with $\beta = 1$, $\int e^{-\lambda}\,d\mu = F(i) = \omega_\Omega(\alpha_0(b)b^*) = \|b^*\Omega\|^2$. Since $\int|e^{-\lambda/2}|^2\,d\mu < \infty$, $b\Omega \in \operatorname{Dom}(e^{-H/2})$ and $\|e^{-H/2}b\Omega\|^2 = \int e^{-\lambda}\,d\mu$ (\ref{lmm:fc-associated-measure}). Finally $\Delta^{1/2}b\Omega = Jb^*\Omega$ (\ref{lmm:modular-sqrt-on-algebra}) and $J$ is isometric.
\end{proof}

\begin{lemma}[$\mathcal{M}\Omega$ is a Core for $\Delta^{1/2}$]
    \label{lmm:algebra-core-modular-sqrt}
    \uses{def:modular-operator, thrm:modular-operator-properties}
    For every $\chi \in \operatorname{Dom}(\Delta^{1/2})$ there are $x_n \in \mathcal{M}$ with $x_n\Omega \to \chi$ and $\Delta^{1/2}x_n\Omega \to \Delta^{1/2}\chi$.
\end{lemma}
\begin{proof}
    \uses{lmm:tomita-core, thrm:modular-conjugation-polar, lmm:modular-sqrt-on-algebra}
    $\operatorname{Dom}(\Delta^{1/2}) = \operatorname{Dom}(S)$ (\ref{thrm:modular-conjugation-polar}). By \ref{lmm:tomita-core} there are $x_n$ with $x_n\Omega \to \chi$ and $x_n^*\Omega \to S\chi = J\Delta^{1/2}\chi$. Apply $J$: $\Delta^{1/2}x_n\Omega = Jx_n^*\Omega \to \Delta^{1/2}\chi$, using \ref{lmm:modular-sqrt-on-algebra} and $J^2 = 1$.
\end{proof}

\begin{lemma}[An Invariant Dense Subspace is a Core]
    \label{lmm:invariant-subspace-core}
    \uses{def:hall-10.5, def:exp-unitary-group}
    Let $H$ be self-adjoint, $f : \mathbb{R} \to \mathbb{C}$ continuous, and $D \subseteq \operatorname{Dom}(f(H))$ a dense subspace with $e^{itH}D \subseteq D$ for every $t$. Then $D$ is a core for $f(H)$: for every $\chi \in \operatorname{Dom}(f(H))$ there are $\eta_n \in D$ with $\eta_n \to \chi$ and $f(H)\eta_n \to f(H)\chi$.
\end{lemma}
\begin{proof}
    \uses{lmm:fc-associated-measure, thrm:fourier-uniqueness}
    Let $\overline{D}$ be the closure of $D$ in the graph norm of $f(H)$. It is invariant under $e^{itH}$, which commutes with $f(H)$, and closed under Bochner integrals $\int\varphi(t)e^{itH}\,dt$ for $\varphi \in L^1$. Its graph-orthogonal complement in $\operatorname{Dom}(f(H))$ is a closed $e^{itH}$-invariant subspace $K$. For $\kappa \in K$ and $\eta \in D$, $t \mapsto \langle\kappa, e^{itH}\eta\rangle + \langle f(H)\kappa, e^{itH}f(H)\eta\rangle = 0$. Fourier uniqueness (\ref{thrm:fourier-uniqueness}), applied to the associated measures (\ref{lmm:fc-associated-measure}), gives $(1 + |f|^2)\,d\mu_{\kappa,\eta} = 0$ for $\eta \in D$. Density of $D$ then gives $\kappa = 0$. (Bratteli--Robinson, Corollary~3.1.7, is the case $f(\lambda) = \lambda$; the general case is the same argument.)
\end{proof}

\begin{lemma}[Positive Operators with Equal Norms on a Common Core are Equal]
    \label{lmm:positive-equal-on-core}
    \uses{def:hall-10.5}
    Let $X, Y$ be positive self-adjoint operators and $D$ a subspace that is a core for both, with $\|X\xi\| = \|Y\xi\|$ for every $\xi \in D$. Then $X = Y$.
\end{lemma}
\begin{proof}
    \uses{prpstn:polarization-identity, lmm:positive-square-root-unique}
    Graph closures of $X|_D$ and $Y|_D$ coincide, since the graph norms agree on $D$. So $\operatorname{Dom}X = \operatorname{Dom}Y$ and $\|X\xi\| = \|Y\xi\|$ there. By polarization (\ref{prpstn:polarization-identity}), $\langle X\xi, X\eta\rangle = \langle Y\xi, Y\eta\rangle$ on this domain. For $\eta \in \operatorname{Dom}(X^2)$ and every $\xi \in \operatorname{Dom}Y$, $\langle Y\xi, Y\eta\rangle = \langle\xi, X^2\eta\rangle$. Hence $Y\eta \in \operatorname{Dom}(Y^*) = \operatorname{Dom}Y$ and $Y^2\eta = X^2\eta$, so $X^2 \subseteq Y^2$. Both are self-adjoint, so $X^2 = Y^2$, and $X = (X^2)^{1/2} = (Y^2)^{1/2} = Y$ (\ref{lmm:positive-square-root-unique}).
\end{proof}

\begin{theorem}[Takesaki's Uniqueness Theorem]
    \label{thrm:takesaki-kms-uniqueness}
    \uses{def:kms-state, def:one-parameter-aut, def:modular-algebra, def:vector-state, def:modular-automorphism, def:cyclic-separating-vector}
    Let $\mathcal{M}$ be a von Neumann algebra with a cyclic and separating unit vector $\Omega$, and $\alpha$ a one-parameter group of $*$-automorphisms of the modular algebra such that the vector state $\omega_\Omega$ is a KMS state at inverse temperature $1$ for $\alpha$. Then $\alpha_t = \sigma_{-t}$ for every $t \in \mathbb{R}$. In particular $\alpha$ is $\sigma$-weakly continuous, and the modular group is the only flow for which $\omega_\Omega$ is KMS at inverse temperature $-1$, in the Bratteli--Robinson convention.
\end{theorem}
\begin{proof}
    \uses{lmm:kms-unitary-implementation, lmm:kms-unitary-continuous, lmm:kms-norm-identity, lmm:algebra-core-modular-sqrt, lmm:invariant-subspace-core, lmm:positive-equal-on-core, crllr:fc-of-fc, lmm:modular-unitary-group-fc, lmm:modular-log-self-adjoint}
    Let $V(t) = e^{itH}$ be as in Lemmas~\ref{lmm:kms-unitary-implementation}, \ref{lmm:kms-unitary-continuous} and~\ref{lmm:kms-norm-identity}, and $D = \mathcal{M}\Omega$. $D$ is dense, contained in $\operatorname{Dom}(e^{-H/2})$ (\ref{lmm:kms-norm-identity}), and invariant under $V(t)$, since $V(t)x\Omega = \alpha_t(x)\Omega$. So it is a core for $e^{-H/2}$ (\ref{lmm:invariant-subspace-core}), and it is a core for $\Delta^{1/2}$ (\ref{lmm:algebra-core-modular-sqrt}). By \ref{lmm:kms-norm-identity} and \ref{lmm:positive-equal-on-core}, $e^{-H/2} = \Delta^{1/2}$. Applying $\lambda \mapsto -2\log\lambda$ (\ref{crllr:fc-of-fc}; $\Delta$ is injective, \ref{lmm:modular-log-self-adjoint}) gives $H = -\log\Delta$, so $V(t) = e^{-it\log\Delta} = \Delta^{-it}$ (\ref{lmm:modular-unitary-group-fc}). Hence $\alpha_t(x) = V(t)xV(t)^{-1} = \Delta^{-it}x\Delta^{it} = \sigma_{-t}(x)$.
\end{proof}
```

## Notes and risks

- **`lmm:fourier-stieltjes-strip`** is the main new analysis:
  - Gaussian smoothing, Fubini for vector- or measure-valued integrals, and the reflection identity
    theorem. The library's `PositiveEnergyHolomorphic.lean` and the strip files use similar
    techniques; reuse should be checked when drafting for real.
  - The step "a difference vanishing on ℝ vanishes on the strip" needs `lmm:schwarz-reflection-zero`
    and the identity theorem on the reflected domain. `lmm:edge-vanishing` may already package it.
- **`lmm:invariant-subspace-core`** is stated for continuous f; only f(λ) = e^{−λ/2} is needed.
  Alternative: specialise it to avoid the general graph-orthogonal argument.
- **`lmm:positive-equal-on-core`** is elementary given the library's adjoint and domain API. It
  depends on `lmm:positive-square-root-unique`, which is stated for (PP)^{1/2} = P.
- **Algebra form:** the library's KMS predicate is on the modular algebra (a `CStarAlgebra`), with
  α given as `≃⋆ₐ[ℂ]`. The theorem's Lean statement matches `isKMSState_modularAutomorphism`, so
  the two compose: KMS for α ⟺ α = σ_{−·}.
- **Downstream uses:**
  - wedge duality from (MC), through `lmm:modular-invariant-subalgebra` in the Route N proposal;
  - Route K's exact BW from wedge KMS;
  - the trace property and state-independence arguments of the crossed product (S3).
- **Size:** 7 new lemmas plus 1 theorem. Two lemmas need real analysis
  (`lmm:fourier-stieltjes-strip`, `lmm:invariant-subspace-core`); the rest are short compositions
  of existing results.
