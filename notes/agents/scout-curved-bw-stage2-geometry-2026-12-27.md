# Scout memo: geometry for stage 2 of curved exact Bisognano–Wichmann

Status: findings; the five stage 2 decisions are recorded in §5. Follows
`design-curved-exact-bw-2026-12-27.md` (decisions A1, B1, C1, D1; stage 2 in §6) and the Route P
memo `scout-route-p-passivity-bw-2026-12-25.md` (§5: the temperature from local stability).
Stage 1 is proved on branch `curved-exact-bw`
(`IsFlowCovariant.exactBisognanoWichmann`: `Δ_W^{it} = V(-βt)` for some `β > 0`).

Stage 2 is the temperature `β = 2π/κ`, with `κ` the surface gravity of the horizon bounding `W`.
The memo inventories what exists for Killing fields, horizons and `κ`, compares two routes, and
proposes a form of the interface hypothesis of decision 4 in which `κ` does real work.

## 1. Inventory

### Exists in the repository

- **Metric.** `Hilbert6.Geometry.PseudoRiemannianMetric I M` (`Geometry/PseudoRiemannian/Basic.lean`):
  a bundled smooth, symmetric, nondegenerate bilinear form on each tangent space, over any model.
  The geometric spacetime `Hilbert6.Spacetime` (`Spacetime/Basic.lean`) has model space
  `SpacetimeModel = EuclideanSpace ℝ (Fin 4)`, so `TangentSpace M.model x` is definitionally
  `SpacetimeModel`; the field `lorentzian x : LorentzianAt (M.val x)` gives a basis of `T_xM` in
  which the metric is `diag(1, -1, -1, -1)` (`lorentzSignature`). `Spacetime.toPseudoRiemannianMetric`
  bridges to the general API.
- **Levi-Civita connection.** `PseudoRiemannianMetric.leviCivita : CovariantDerivative I E (TangentSpace I)`
  (`LeviCivita.lean`), with `isLeviCivitaFor_leviCivita`, `IsLeviCivitaFor.koszul` and uniqueness.
  It is an `Exists.choose`; its values on non-smooth fields are unspecified.
- **Geodesics,** as a predicate only (`Spacetime.IsGeodesic`, `Causality.lean`), with
  isometry invariance (`IsometryCausality.lean`). No existence, exponential map or normal
  coordinates.
- **Isometries.** `Spacetime.Isometry M` (`Isometry.lean`): a smooth diffeomorphism with
  `preserves : M.val (g x) (dg v) (dg w) = M.val x v w`; group, action, topology
  (`IsometryTopology.lean`), identity component and the oriented identity component.
  The private lemma `mfderiv_trans_apply` (chain rule for the product, which is `b.trans a`)
  shows the base-point bookkeeping works.
- **Differentials.** `Spacetime.mfderivEquiv ψ x : T_xM ≃L[ℝ] T_{ψx}N` (`Diffeo.lean`), with
  inverse lemmas.
- **The bridge to the abstract interface.** `toAbstractIdentityComponent L`
  (`HaagKastlerCurved/Concrete.lean`) has `Isom` the oriented identity component of
  `Isometry L.toSpacetime`, definitionally. So a stage 1 flow `φ : ℝ → M.Isom` on a concrete
  spacetime coerces to isometries, and `dφ_t|_p` is available.
- **The Minkowski side.** `boostMatrix s : SpacetimeModel ≃ₗ[ℝ] SpacetimeModel` with its group
  law, Lorentz, proper and orthochronous lemmas; `wedgeBoost s : InhomogeneousLorentzGroup`
  (a structure of a Lorentz map `linear`, a `translation` and proofs); `minkowskiForm`;
  `IsCovariantVacuumRep.modularUnitaryGroup_eq_wedgeBoost_of_isKMSState`,
  `temperature_eq_two_pi` and `exactBisognanoWichmann`; the KMS rescaling lemmas
  `IsKMSState.comp_mul` (`KMS at β for γ ⇒ KMS at β/c for t ↦ γ(ct)`, `c > 0`) and
  `isKMSState_iff_comp_mul`.

### Exists in Mathlib

- **Integral curves, local only** (`Geometry/Manifold/IntegralCurve/`): `IsMIntegralCurve`,
  local existence (`exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless`), local and interval
  uniqueness, global curves given a uniform time (`UniformTime.lean`), reparametrisation.
- **Differentials and the chain rule:** `mfderiv_comp`, `mfderiv_comp_apply_of_eq` (with the
  base-point equation `f x = y`, which a fixed point supplies), `mfderiv_id`.
- **Covariant derivatives** (`VectorBundle/CovariantDerivative/`), the Lie bracket of vector fields
  (`VectorField.mlieBracket`) and pullbacks.
- **Exponential** in Banach algebras: `exp_add_of_commute`, `hasDerivAt_exp_smul_const`, the
  matrix exponential.

### Missing everywhere

- A flow map `ℝ × M → M` of a vector field, its group law, smoothness in the initial point, and
  completeness. (`Mathlib/Dynamics/Flow.lean` is topological only, with no link to vector fields.)
- The Lie derivative of a tensor, Killing fields, the exponential map, normal coordinates.
- Lorentzian metrics and the Lorentz or indefinite orthogonal group in Mathlib (the repository's
  own definitions fill this). A linear isometry `(T_pM, g_p) ≃ (ℝ⁴, minkowskiForm)` built from
  `LorentzianAt` (no helper exists).
- The classification of continuous one-parameter subgroups of `O(3,1)`, and the theorem that a
  continuous one-parameter group of matrices is `exp(tA)` (not found; not checked in
  `Analysis/ODE`).
- Horizons, bifurcation surfaces, surface gravity.
- Scaling algebras (decision 5, deferred): nothing exists.

## 2. Two routes to κ

**Route (a), recommended: κ from the differential at a fixed point.** On the bifurcation surface
`Σ` the Killing field vanishes, so every `p ∈ Σ` is fixed by the flow, and `dφ_t|_p` acts on
`T_pM` as a boost of rapidity `κt` in the normal plane of `Σ` and as the identity on `T_pΣ`
(Route P memo §5.2, step 2). Define the surface gravity as that rapidity:

> `HasSurfaceGravity φ p κ`: `φ_t • p = p` for all `t`, and there is a linear isometry
> `e : (T_pM, g_p) ≃ (ℝ⁴, minkowskiForm)` with `e ∘ dφ_t|_p ∘ e⁻¹ = boostMatrix (κt)` for all `t`.

This uses only `mfderiv`, `Isometry.preserves`, the fixed-point chain rule and `boostMatrix`. No
connection, Killing field or flow of a vector field is needed. The boost form is part of the
hypothesis, because nothing classifies one-parameter subgroups of `O(3,1)` and stage 1's `φ` has
no continuity. Consistency lemmas (the group law of `t ↦ dφ_t|_p` from A1, that each `dφ_t|_p` is
a linear isometry of `g_p`) come cheaply. Estimate: 10–20 declarations, plus 5–10 for the
`exp(tκB)` form as a lemma if wanted.

**Route (b): κ from ∇ξ.** Needs a Killing field `ξ` (`g(∇_Xξ, Y) + g(X, ∇_Yξ) = 0`), its global
flow (completeness hypothesis; Mathlib has local integral curves only and no flow map or
smoothness in the initial point), the bridge from that flow to an A1 subgroup of the oriented
identity component (isometry from the Killing equation, smoothness, connectedness),
`∇_aξ_b = κ ε_ab` at `p`, and finally `d/dt dφ_t|_p = ∇ξ|_p` to connect with the differential,
which is route (a) again. Estimate: 40 or more declarations, several resting on missing Mathlib
API. Route (b) contains route (a) as a lemma, so (a) can come first and (b) be added as the
Killing-field corollary planned in the design memo (§8, stage 2 corollary).

## 3. The interface hypothesis: making κ do work

Decision 4 states stage 2 first in an interface form: the hypothesis is what the scaling-limit
argument (local stability at `p`) delivers. Two ways to state it:

- **I1, at the level of numbers.** A Minkowski covariant vacuum representation `(π₀, Ω₀, U₀)`
  with a unique vacuum and `H₀ ≠ ℂΩ₀`, whose vacuum is KMS at `βκ` for the unit boosts
  `wedgeBoost`. Then `modularUnitaryGroup_eq_wedgeBoost_of_isKMSState` and
  `temperature_eq_two_pi` give `βκ = 2π`. This is short, but `κ` enters only as a number, so the
  geometric content of `HasSurfaceGravity` is an unused hypothesis, as the group laws of A1 are in
  stage 1.
- **I2, recommended, at the level of the differential.** The same Minkowski representation, with
  the hypothesis that its vacuum is KMS at the curved `β` (from stage 1) for the flow of the
  transported differential `t ↦ e ∘ dφ_t|_p ∘ e⁻¹`, read as Lorentz group elements with zero
  translation. This is the content of the scaling-limit argument: the limit of the Killing flow at
  `p` is its differential (Route P memo §5.2, (3.23)–(3.24)). With `HasSurfaceGravity`, the
  transported differential is `boostMatrix (κt)`, so the flow is `t ↦ wedgeBoost (κt)`;
  `IsKMSState.comp_mul` with `c = 1/κ` gives KMS at `βκ` for the unit boosts, and the Minkowski
  temperature lemma gives `βκ = 2π`. Here `κ` and `dφ_t|_p` are both used.

Under I2 the docstring carries decision 4's neutral line:

> **Restriction:** the hypothesis is the conclusion of the scaling-limit argument; the intended
> form assumes local stability at a point of the bifurcation surface, in a curved-spacetime
> scaling algebra carrying the Killing flow, and derives this, and is waiting on that scaling
> algebra.

Building the Lorentz group element from `e ∘ dφ_t|_p ∘ e⁻¹` needs its Lorentz property (from
`Isometry.preserves` and `e` an isometry) and its proper and orthochronous properties, which
`InhomogeneousLorentzGroup` requires as fields (`isProper`, `isOrthochronous`). For a general
`e` these need `e` orientation- and time-orientation-preserving, an extra condition on the frame;
under `HasSurfaceGravity` it is simply
`wedgeBoost (κt)`, so the hypothesis can also be stated directly with `wedgeBoost (κt)` and
`HasSurfaceGravity` kept as the justification. That variant is between I1 and I2.

## 4. Proposed stage 2 theorem (route (a), I2)

For a concrete Lorentzian spacetime `L`, the curved net over `toAbstractIdentityComponent L`,
the data and hypotheses of stage 1, a point `p` with `HasSurfaceGravity φ p κ` and `κ > 0`, and
the interface hypothesis I2: `β = 2π/κ`, so `Δ_W^{it} = V(-2πt/κ)` and `ω_Ω` is KMS at `2π/κ` for
the Killing flow.

Size: 20–35 declarations, mostly the tangent-space isometry, `HasSurfaceGravity` and its
consistency lemmas, the transported flow, and the assembly. No Killing fields, horizons or flows
of vector fields.

## 5. Decisions

1. **Decided: route (a).** The surface gravity is defined through the differential `dφ_t|_p` of
   the Killing flow at a fixed point `p`, with no Killing field, connection or flow of a vector
   field. Route (b), through a Killing field and `∇ξ`, is a later corollary.
2. **Decided: an existential frame, with `κ > 0` assumed.** `HasSurfaceGravity φ p κ` states that
   `φ_t • p = p` for all `t` and that there exists a linear isometry
   `e : (T_pM, g_p) ≃ (ℝ⁴, minkowskiForm)` with `e ∘ dφ_t|_p ∘ e⁻¹ = boostMatrix (κt)` for all `t`.
   No frame is chosen. `κ > 0` is a separate hypothesis of the theorem, not part of the
   predicate. The sign convention is the Minkowski one: `boostMatrix s` moves the points of the
   right wedge to the future for increasing `s`, so `κ > 0` means the flow is future-directed on
   the wedge that the frame identifies with the right wedge.
3. **Decided: `W` is tied to `p` later.** In stage 2, `W` stays B1 (any flow-invariant region), and
   `W` and `p` are related only through the interface hypothesis. A geometric condition (`p` on
   the boundary of `W`, `W` bounded by the horizon through `p`) comes with B3 in the Killing-wedge
   corollary.
4. **Decided: interface I2.** The hypothesis is a Minkowski covariant vacuum representation with
   a unique vacuum and `H₀ ≠ ℂΩ₀`, whose vacuum is KMS at the curved `β` of stage 1 for the flow of
   the transported differential `t ↦ e ∘ dφ_t|_p ∘ e⁻¹`, read as Lorentz group elements with zero
   translation. Its docstring carries the neutral `**Restriction:**` line of decision 4 (§3).
   With `HasSurfaceGravity` the flow is `t ↦ wedgeBoost (κt)`, and `IsKMSState.comp_mul` and the
   Minkowski temperature lemma give `β = 2π/κ`; `κ` and `dφ_t|_p` are both used.
   Because I2 refers to the frame `e`, the interface hypothesis and `HasSurfaceGravity` share it:
   either the interface is stated for the frame that `HasSurfaceGravity` provides (an existential
   over both), or for every frame with the boost property. The formalizer proposes the form; the
   orientation conditions on `e` (proper, orthochronous) follow from the boost property, since
   `boostMatrix (κt)` is proper and orthochronous.
5. **Decided: the tangent-space isometry is a lemma.** A lemma obtains, from `LorentzianAt (M.val p)`,
   a linear isometry `(T_pM, g_p) ≃ (ℝ⁴, minkowskiForm)`; no new definition is introduced for it.

New definitions under these decisions: `HasSurfaceGravity` and the interface hypothesis (a
predicate or structure on the Minkowski representation and the transported flow), plus whatever
packaging of the transported differential as a flow of `InhomogeneousLorentzGroup` elements the
formalizer needs. Each needs guard approval for its file.

## 6. Risks

- **Base points.** `T_{φ_t p}M` and `T_pM` agree only through the propositional `φ_t • p = p`;
  every chain-rule step needs it (`mfderiv_comp_apply_of_eq`), and dependent-type rewriting can
  fail. The pattern in `Isometry.lean` shows it is manageable.
- **Coercions.** `M.Isom` is a subgroup; reaching `toDiffeo` needs coercions through the oriented
  identity component.
- **No continuity in `t`** of `dφ_t|_p` is available, so the generator cannot be extracted from the
  group law; this is why the boost form is a hypothesis.
- **Frame orientation.** `InhomogeneousLorentzGroup` requires proper and orthochronous Lorentz
  maps, so the frame `e` in `HasSurfaceGravity` must preserve orientation and time orientation
  if the transported differential is to be a group element for every `t` (for a boost form this
  holds automatically, since `boostMatrix (κt)` is proper and orthochronous).
- **Unverified:** the exact name of the isometry-preserves-geodesics theorem; any Mathlib ODE uniqueness lemma
  usable for `exp(tA)`.
