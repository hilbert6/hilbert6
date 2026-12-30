# Scout memo: a curved-spacetime scaling algebra for the temperature 2π/κ

Status: findings; the design decisions in §5 are open, and the project is deferred as too large
for now. This memo is decision 5 of
`design-curved-exact-bw-2026-12-27.md` (deferred there). It follows the stage 2 memo
`scout-curved-bw-stage2-geometry-2026-12-27.md` (decisions 1–5: route (a), an existential
frame with `κ > 0`, `W` tied to `p` later, interface I2, the tangent-space isometry as a lemma).
The mathematics is in the Route P memo `scout-route-p-passivity-bw-2026-12-25.md`, §5.

## 1. The goal

`IsFlowCovariant.exactBisognanoWichmann_surfaceGravity`
(`Hilbert6/AQFT/HaagKastlerCurved/Temperature.lean`) proves `Δ_W^{it} = V(-(2π/κ)t)` from the
stage 1 hypotheses, a surface-gravity frame `e` at a fixed point `p`, and the interface
hypothesis

> (T) for every `β > 0` at which `ω_Ω` is KMS for `Ad V` on `R(W)`, a Minkowski covariant vacuum
> representation `(π₀, Ω₀, U₀)` is a tangent vacuum at `p`, KMS at `β` for the transported
> differential (`IsTangentVacuumKMS`).

Its docstring carries:

> **Restriction:** the hypothesis is the conclusion of the scaling-limit argument; the intended form
> assumes local stability at a point of the bifurcation surface, in a curved-spacetime scaling
> algebra carrying the Killing flow, and derives this, and is waiting on that scaling algebra.

The target is a theorem with (T) replaced by a **local-stability hypothesis (LS) on a scaling
algebra at `p` built from the given net representation**, the KMS property of the limit
**derived**, and the same conclusion.

## 2. The argument, in the library's terms

From Route P §5.2, adapted to the existing statements:

1. **Scaling algebra at `p`.** Fix a chart `u` at `p` with `u(p) = 0` and `du_p = e`. The algebra
   `𝔄` consists of bounded families `λ ↦ A_λ`, `λ ∈ (0, λ₀]`, with:
   - (β′) `A_λ ∈ R(u⁻¹(λO))` for some bounded region `O` of `ℝ⁴`;
   - (δ′) `sup_λ ‖α_t(A_λ) − A_λ‖ → 0` as `t → 0`, where `α_t = Ad V(t)`.

   Then `𝔄` is a C\*-subalgebra of `ℓ^∞((0, λ₀], B(H))` (Mathlib: `lp.inftyCStarRing`).
2. **The lifted Killing flow.** `(α̲_t A)_λ = α_t(A_λ)` is not rescaled with `λ`, because `φ_t`
   fixes `p`. It maps `𝔄(O)` to `𝔄(Λ_{κt}O)` provided `φ_t(u⁻¹(λO)) = u⁻¹(λΛ_{κt}O)`. This needs
   `u ∘ φ_t = boostMatrix(κt) ∘ u` near `p`: the flow is linear in the chart. For normal
   coordinates this is the theorem `φ_t ∘ exp_p = exp_p ∘ dφ_t|_p`. By (δ′), `(𝔄, α̲)` is a
   C\*-dynamical system with norm-continuous dynamics.
3. **The scaled states are KMS.** For `O` with closure in the right wedge `W_R` and `λ` small,
   `u⁻¹(λO) ⊆ W`; the tangent cone of `W` at `p` must contain `W_R` in the frame. Hence
   `A_λ ∈ R(W)`, and stage 1 gives `ω_λ(A) := ω_Ω(A_λ)` KMS at `β` for `α̲` on the wedge part
   `𝔄(W_R)`, for every `λ` small.
4. **KMS passes to the limit** (Bratteli–Robinson Thm. 5.3.30). A scaling-limit state
   `ω₀ = lim_𝒰 ω_λ`, along an ultrafilter `𝒰` finer than `λ → 0⁺`, is KMS at `β` for `α̲` on
   `𝔄(W_R)`. This is Buchholz–Verch 1995 Lemma 6.2, insensitive to the value of `β`.
5. **The limit theory.** On the GNS representation `(π₀, H₀, Ω₀)` of `ω₀`, `α̲_t` acts as the
   boost `Λ_{κt}`. Local stability supplies lightlike translations `U₀(a)` with positive energy,
   `U₀(a)Ω₀ = Ω₀`, which map the limit wedge algebra `R₀(W_R) = π₀(𝔄(W_R))''` into itself for `a`
   in the future boundary of the wedge.
6. **The temperature.** KMS at `β` for `Λ_{κt}` is KMS at `βκ` for the unit boosts
   (`IsKMSState.comp_mul`). Takesaki's uniqueness makes the modular group the boost at scale
   `βκ`, and Borchers' theorem makes it act on lightlike translations by `e^{−2πs}`. A non-trivial
   translation forces `βκ = 2π`.

## 3. What exists

### In the repository
- **Stage 1 and 2 results.**
  - `IsFlowCovariant.exactBisognanoWichmann` gives some `β > 0` with `ω_Ω` KMS on `R(W)`.
  - `IsSurfaceGravityFrame`, `HasSurfaceGravity`, `transportedDifferential`,
    `wedgeBoost_linear_eq_transportedDifferential` and `IsTangentVacuumKMS`, with
    `isKMSState_wedgeBoost` and `temperature_eq`.
- **Modular theory.**
  - `Hilbert6.Modular.borchers` (`AQFT/Borchers.lean`) is abstract: a von Neumann set `M`, a cyclic
    and separating `Ω`, and an `IsHalfSidedTranslation M Ω V` (positive energy, `VΩ = Ω`,
    `V(t)MV(−t) ⊆ M` for `t ≥ 0`). It gives `Δ^{is}V(t)Δ^{−is} = V(e^{−2πs}t)`.
  - Takesaki uniqueness (`Operators/Modular/TakesakiUniqueness.lean`, `existsUnique_kmsUnitary`)
    and `modularUnitaryGroup_eq_wedgeBoost_of_isKMSState` (Minkowski).
  - `IsKMSState.comp_mul`.
- **The Minkowski temperature lemma.** `IsCovariantVacuumRep.temperature_eq_two_pi`
  (`HaagKastler/ExactBisognanoWichmann.lean`) needs a full Poincaré-covariant vacuum
  representation of a Minkowski `HaagKastlerNet`. Its core is `lightlike_trivial_of_temperature_ne`,
  which compares the scalings `e^{−2πs}` and `e^{−βs}` on lightlike translations.
- **KMS machinery.** `IsKMSState`, `IsKMSState.correlation_eqOn` (uniqueness of the KMS function),
  `StripLiouville`, the strip lemmas, `GaussianStrip.lean` (Gaussian mollifier on the strip) and
  `StripFormula.lean`.
- **States and GNS.** `GNS.State`, `gns_construction`, `GNS.vectorState`.
- **The net.**
  - The curved `HaagKastlerNet` has local algebras on basis sets and no quasilocal algebra.
  - `NetRepresentation.regionVonNeumann` gives `R(O)` for every region, with `IsFlowCovariant`
    and `regionVonNeumann_flow_invariant`.
  - Concrete spacetimes (`toAbstractIdentityComponent L`) have charts with model
    `EuclideanSpace ℝ (Fin 4)`.

### In Mathlib
- **ℓ^∞ as a C\*-algebra:** `lp` at `p = ∞` with `lp.inftyNormedRing`, `lp.inftyStarRing`,
  `lp.inftyCStarRing`.
- **Phragmén–Lindelöf on strips** (`PhragmenLindelof.horizontal_strip`, which takes
  `DiffContOnCl ℂ f (im ⁻¹' Ioo a b)`), which gives the uniform bound `|F(z)| ≤ ‖a‖‖b‖` for KMS
  functions.
- **Locally uniform limits of holomorphic functions** (`TendstoLocallyUniformlyOn.differentiableOn`,
  `Mathlib/Analysis/Complex/LocallyUniformLimit.lean`), and Arzelà–Ascoli and equicontinuity
  (`Topology/UniformSpace/Ascoli.lean`).
- **Ultrafilter limits in compact sets** (`isCompact_iff_ultrafilter_le_nhds`) and Banach–Alaoglu
  (`WeakDual.isCompact_polar`).
- **No Montel theorem for holomorphic functions.** `Analysis/LocallyConvex/Montel.lean` is about
  Montel spaces.

### Missing everywhere
- Scaling algebras of any kind, including Buchholz–Verch's Minkowski one.
- KMS under weak-\* limits (BR 5.3.30), and the uniform KMS bound (BR 5.3.7).
- KMS on a C\*-algebra extended to its weak closure in the GNS representation (BR Cor. 5.3.4 or
  similar; to check whether Takesaki uniqueness can take a σ-weakly dense C\*-subalgebra instead).
- The exponential map, normal coordinates and geodesic flows (stage 2 memo §1).
- Verch's "dynamics at `p`" (propagator families for geodesic Cauchy foliations).

## 4. The main technical risk: KMS under limits

The repository's `IsKMSState` asks for one bounded continuous `F` per pair `(a, b)`, holomorphic
inside. A pointwise limit of the `F_λ` need not be holomorphic or continuous without uniform
control. A route that gives that control:

1. **Uniform bound.** On both edges `|F_λ| ≤ ‖a‖‖b‖`, since states have norm 1 and automorphisms are
   isometric. Phragmén–Lindelöf extends this to the strip.
2. **Horizontal equicontinuity.** `z ↦ F_λ(z + s) − F_λ(z)` is the KMS function of
   `(a, α̲_s b − b)`. This needs the group law of `α̲` and uniqueness (`correlation_eqOn`). So
   `|F_λ(z+s) − F_λ(z)| ≤ ‖a‖‖α̲_s b − b‖`, uniformly in `λ` and `z`; it is small by (δ′).
3. **Vertical equicontinuity.** The mollifier `∫ f(s)F_λ(z+s) ds` has derivative
   `−∫ f′(s)F_λ(z+s) ds`, bounded by `‖f′‖₁‖a‖‖b‖`. By step 2 it is uniformly close to `F_λ`. So the
   family is uniformly equicontinuous on the closed strip. `GaussianStrip.lean` has the
   mollifier.
4. **Limit.** An ultrafilter limit of a uniformly bounded, equicontinuous family is continuous,
   and it is uniform on compacts. So it is holomorphic inside
   (`TendstoLocallyUniformlyOn.differentiableOn`). The boundary values are the limits
   `ω₀(a α̲_t b)` and `ω₀(α̲_t b · a)`.

This needs norm continuity of the dynamics only through (δ′) and the group law. The result is
reusable beyond this project: thermodynamic limits, and Buchholz–Verch in Minkowski.

## 5. Decisions

1. **Order of work.**
   - (a) The analytic core first, as a standalone theorem: KMS under ultrafilter limits for a
     norm-continuous one-parameter automorphism group, with the uniform bound (§4).
   - (b) Buchholz–Verch's Minkowski scaling algebra and their Lemma 6.2 first, as a warm-up with
     its own headline.
   - (c) Straight to the curved algebra.

   *Recommended:* (a), then the curved algebra. The Minkowski algebra needs Poincaré continuity
   conditions the curved one lacks, so only the analytic core is shared.
2. **The linearising chart.**
   - (N1) Build the exponential map and prove that isometries fixing `p` are linear in normal
     coordinates. This needs geodesic flows, smooth dependence on initial data and the inverse
     function theorem on manifolds; Mathlib has local integral curves only.
   - (N2) Assume a chart `u` at `p` with `u(p) = 0`, `du_p = e` and `u ∘ φ_t = boostMatrix(κt) ∘ u`
     on its domain, carried by a `**Restriction:**` line naming normal coordinates.

   *Recommended:* N2. A small consistency lemma derives `IsSurfaceGravityFrame`'s boost clause
   from the chart (differentiate at `p`), so `κ` keeps one meaning.
3. **Where the limit translations come from.**
   - (T1) Formalise Verch's dynamics at `p`: propagator families with condition (γ′). The limit
     translations are then derived.
   - (T2) (LS) asserts them, as Verch's own Definition 3.2 does. On the limit GNS space there is a
     strongly continuous positive-energy group of lightlike translations, fixing `Ω₀` and acting
     as half-sided translations on `R₀(W_R)`.

   *Recommended:* T2. Local stability is a definition in the literature, and T1 is a large theory
   whose only output here is these translations. Under T2, (γ′) is not part of the scaling algebra.
4. **The form of the limit theory.**
   - (L1) A full Minkowski `HaagKastlerNet` with `IsCovariantVacuumRep`, as in `IsTangentVacuumKMS`.
     This needs Lorentz covariance and locality of the limit net. Neither follows from a curved
     scaling algebra: Verch's has no Lorentz part, and locality needs causal-geometry estimates in
     the chart. So both would be assumed.
   - (L2) The level Borchers' theorem needs: the limit wedge von Neumann algebra `R₀(W_R)`, `Ω₀`
     cyclic and separating, the half-sided translations of decision 3, and the lifted flow acting
     as the boost. This needs a new temperature lemma at that level, built from `borchers`,
     Takesaki uniqueness and the scale comparison of `lightlike_trivial_of_temperature_ne`.

   *Recommended:* L2. It assumes far less, matches Verch's Definition 3.2, and needs no limit net.
   `IsTangentVacuumKMS` and the present theorem stay as they are.
5. **Which limit.**
   - (U1) An ultrafilter `𝒰 ≥ 𝓝[>] 0`, with `ω₀(A) = lim_𝒰 ω(A_λ)`.
   - (U2) Weak-\* cluster points of `ω_λ`, as Buchholz–Verch do.

   *Recommended:* U1. Limits of bounded complex families along an ultrafilter exist by
   compactness, with no Banach–Alaoglu, and (LS) can say "for some ultrafilter". U1 and U2 give
   the same limit states.
6. **Tying `W` to `p`.**
   - (W1) A tangent-cone hypothesis in the chart: for every bounded `O` with closure in `W_R`,
     eventually `u⁻¹(λO) ⊆ W`.
   - (W2) B3: `W` bounded by the bifurcate Killing horizon through `p`, which needs horizons.

   *Recommended:* W1. This realises decision 3 of the stage 2 memo ("W tied to p later") at no
   geometric cost.
7. **Separating vector and KMS on the weak closure.**
   - (S1) Derive both in the limit: KMS ⇒ `Ω₀` separating (BR Cor. 5.3.9), and KMS extends from
     `π₀(𝔄(W_R))` to `R₀(W_R)` (BR Cor. 5.3.4 or similar).
   - (S2) Put "`Ω₀` cyclic and separating for `R₀(W_R)`" into (LS), and derive only the KMS
     extension.

   *Recommended:* S2 for this project, with S1's separating half as a later improvement. Cyclicity
   of `Ω₀` for `R₀(W_R)` is a Reeh–Schlieder statement in the limit, which also needs more than T2
   provides. This is the same status as `cyclicSeparating` in `IsTangentVacuumKMS`.
8. **Non-triviality and the β = 0 hypothesis.**
   - (LS) includes `H₀ ≠ ℂΩ₀`, Verch's non-degenerate scaling limit; it is needed to force a
     non-trivial translation.
   - D1 (`R(W)` not finite) stays in stage 1. Deriving it from (LS), D4 of the design memo, is not
     needed: stage 1 already gives `β > 0`.
9. **Definitions and files.** Each needs guard approval for its file:
   - the scaling algebra at `p`: a `StarSubalgebra` of `ℓ^∞`, or a structure on families with its
     C\*-algebra instance;
   - the lifted flow;
   - the scaling-limit state;
   - the linearising-chart predicate (N2);
   - the (LS) structure (T2, L2, S2).

   Proposed files:
   - `Hilbert6/AQFT/KMSLimit.lean` for the analytic core, with no new definitions;
   - `Hilbert6/AQFT/HaagKastlerCurved/ScalingAlgebra.lean`;
   - `Hilbert6/AQFT/HaagKastlerCurved/LocalStability.lean`;
   - blueprint `sec10/curved-scaling-algebra.tex`.

## 6. Proposed stages

- **A. KMS under limits** (`KMSLimit.lean`):
  - the uniform bound;
  - horizontal and vertical equicontinuity;
  - the limit theorem for an ultrafilter limit of KMS states for a norm-continuous group;
  - KMS extended to the weak closure in a representation with a cyclic vector.

  25–45 declarations.
- **B. Borchers-level temperature (L2):** the lemma "half-sided lightlike translations, `Ω₀`
  cyclic and separating, KMS at `βκ` for a boost group acting on the translations as `Λ`,
  `H₀ ≠ ℂΩ₀` ⇒ `βκ = 2π`". 10–20 declarations.
- **C. Curved scaling algebra:**
  - families with (β′) and (δ′), and their C\*-algebra structure;
  - the lifted flow and its boost action under N2;
  - the wedge part, and the scaled states KMS under W1.

  30–50 declarations.
- **D. Local stability and assembly:**
  - (LS);
  - the GNS representation of `ω₀` and the boost action in it;
  - KMS in the limit and on `R₀(W_R)`;
  - stage B, and the final theorem without (T).

  25–40 declarations.

Total about 90–155 declarations, the largest single project so far. Stage A stands on its own
and could be merged first.

## 7. Risks

- **Stage A's Lean API:**
  - turning the KMS regularity clauses into `DiffContOnCl` for `PhragmenLindelof.horizontal_strip`;
  - equicontinuity and uniform convergence on compacts along an ultrafilter;
  - differentiating the mollifier under the integral.

  The argument is standard, but each step is a place to stall.
- **Chart domains.** `u⁻¹(λO)` is defined only where `λO` lies in the chart's target, so
  statements need `λ ≤ λ₀(O)` or "eventually" filters throughout.
- **The KMS extension to the weak closure** may need the strong continuity of the implemented
  boost on `H₀`. That continuity follows from (δ′) and invariance of `ω₀`; to check.
- **Consistency.** No model of (LS) is formalised, so, as with (T), the hypothesis could in
  principle be unsatisfiable. The Route P memo (§5.2, step 3) records the open definitional check:
  whether the algebra restricted by (δ′) still has a non-trivial locally stable limit. The
  smoothing `∫ f(t) α̲_t(A) dt` suggests yes when `V` is strongly continuous. This is an
  argument, not a theorem in the literature.
- **The replacement theorem keeps two `**Restriction:**` lines,** for normal coordinates (N2) and
  for Verch's dynamics at `p` (T2). The present line ("waiting on that scaling algebra") is retired.
