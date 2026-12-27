import VersoBlog
import Site.Components
import Hilbert6.Operators.Modular.VanDaele
import Hilbert6.AQFT.HaagKastler.ExactBisognanoWichmann
import Hilbert6.AQFT.HaagKastlerCurved.Temperature
import Hilbert6.QM.Hall.DensityMatrix.Consequences

open Verso Genre Blog
open Site

#doc (Page) "hilbert6" =>

%%%
showInNav := false
htmlId := some "frontpage"
%%%

:::hero
A Lean 4 formalisation of axiomatic physical theories.
:::

```leanInit hilbert6
```

```lean hilbert6 -show
set_option linter.unusedVariables false

open Hilbert6 Spacetime AQFT HaagKastler Modular
open QM.Hall
open QM.Hall.DensityMatrix (HallDensityMatrix)
open Spectral.Unbounded (spectralMeasure)

/- The Hilbert space `H`, a set `M` of bounded operators with a vector `Ω`, the antiunitary
involution `C` used to build the modular objects, and a Haag–Kastler net `N` with a
representation `π` of its quasilocal algebra and a representation `U` of the Poincaré group; and
a separable Hilbert space `K` for quantum mechanics. -/
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : Set (H →L[ℂ] H)} {Ω : H} (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x)
  {N : HaagKastlerNet} {π : N.quasilocal.carrier →⋆ₐ[ℂ] (H →L[ℂ] H)}
  {U : InhomogeneousLorentzGroup → (H ≃ₗᵢ[ℂ] H)}
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [TopologicalSpace.SeparableSpace K]

/-- The commutant `M′` of a set of bounded operators. -/
local postfix:max "′" => Set.centralizer

set_option hygiene false in
/-- `Δ^{it}`, the modular unitary group of `(M, Ω)`, as a bounded operator. -/
local notation "Δ[" t "]" =>
  (modularUnitaryGroup hM hΩ C hC t).toLinearIsometry.toContinuousLinearMap

set_option hygiene false in
/-- `J T J`, with `J` the modular conjugation of `(M, Ω)`. -/
local notation "J[" T "]" => modularConjugationConj hM hΩ C hC T

set_option hygiene false in
/-- The von Neumann algebra `R(W_R)` of the right wedge. -/
local notation "ℛ(W_R)" => N.regionVonNeumann π rightWedge

set_option hygiene false in
/-- `Δ_{W_R}^{it}`, the modular unitary group of `(R(W_R), Ω)`. -/
local notation "Δ_W[" t "]" =>
  modularUnitaryGroup (N.regionVonNeumann_isVonNeumannSet π rightWedge).2 hΩ C hC t
```

::::::centeredSection "example" "Checked by Lean"

Hover over a name to see its type.

:::::gallery

Bisognano–Wichmann

```lean hilbert6
/-- Exact Bisognano–Wichmann from passivity: in a covariant vacuum representation with a unique
vacuum that is passive for the boosts of the right wedge `W_R`, the modular group of the wedge
algebra is the boost group, `Δ_{W_R}^{it} = U(b(-2πt))`. The vacuum is a thermal state for the
boosts at inverse temperature `2π`, the Unruh effect; no modular covariance is assumed. -/
example (h : N.IsCovariantVacuumRep π Ω U) (hΩ : IsCyclicSeparatingVector ℛ(W_R) Ω)
    (hΩ1 : ‖Ω‖ = 1) (hvac : HasUniqueVacuum U Ω) (hP : N.IsWedgePassive π Ω U) (t : ℝ) :
    Δ_W[t] = U (wedgeBoost (-(2 * Real.pi * t))) :=
  (h.exactBisognanoWichmann hΩ C hC hΩ1 hvac hP).1 t
```

The wedge modular group is the boost group for a passive vacuum: `exactBisognanoWichmann`.

manual/Passive-states-and-exact-Bisognano-Wichmann/

Horizon temperature

```lean hilbert6
/-- The temperature of a Killing horizon: if a Killing flow `φ` fixes a point `p` and acts on
its tangent space as boosts of rapidity `κt` (a surface-gravity frame `e`), and the tangent
Minkowski theory at `p` is a vacuum theory that is KMS at `β` for the differential of the flow,
then `β = 2π/κ`. For a Schwarzschild black hole of mass `m`, `κ = 1/(4m)` gives Hawking's `8πm`. -/
example {L : Spacetime.LorentzianSpacetime} {φ : ℝ → L.toAbstractIdentityComponent.Isom}
    {p : L.Carrier} {κ β : ℝ} {e : TangentSpace L.toSpacetime.model p ≃ₗ[ℝ] SpacetimeModel}
    (hκ : 0 < κ) (he : HaagKastlerCurved.IsSurfaceGravityFrame φ p κ e) (hβ : 0 < β)
    (hT : HaagKastlerCurved.IsTangentVacuumKMS φ p e β N π Ω U) :
    β = 2 * Real.pi / κ :=
  hT.temperature_eq hκ he hβ
```

A Killing horizon of surface gravity κ has temperature 2π/κ: `IsTangentVacuumKMS.temperature_eq`.

manual/Passive-states-and-exact-Bisognano-Wichmann/#passivity-bw-curved-temperature

Born rule

```lean hilbert6
/-- The Born rule for a pure state, from Hall's density-matrix Axiom 6: measuring a self-adjoint
observable `A` in the state of a unit vector `ψ` gives an outcome in a Borel set `E` with
probability `⟪ψ, μ^A(E) ψ⟫`, the measure of `E` under the spectral measure of `A` at `ψ`. -/
example (S : HallDensityMatrix K) {ψ : K} (hψ : ‖ψ‖ = 1) (A : K →ₗ.[ℂ] K)
    (hA : IsSelfAdjoint A) :
    S.distribution (DensityMatrix.vectorState ψ hψ) A hA = (spectralMeasure hA).assoc ψ :=
  S.distribution_vectorState hψ A hA
```

Outcome probabilities in a pure state come from the spectral measure: `distribution_vectorState`.

manual/The-quantum-mechanics-axioms/

Tomita–Takesaki

```lean hilbert6
/-- Tomita's theorem: for a von Neumann algebra `M` with a cyclic and separating vector `Ω`, the
modular conjugation `J` maps `M` onto its commutant, `J M J = M′`, and the modular unitary group
`Δ^{it}` maps `M` onto itself for every real `t`. Here `Δ[t]` is `Δ^{it}` and `J[x]` is `J x J`,
built from the polar decomposition `S = J Δ^{1/2}` of the closure of `x Ω ↦ x* Ω`. -/
example (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) :
    (fun x => J[x]) '' M = M′ ∧ ∀ t : ℝ, (fun x => Δ[t] ∘L x ∘L Δ[-t]) '' M = M :=
  tomita_theorem hM hΩ C hC
```

Tomita's theorem, `J M J = M′` and `Δⁱᵗ M Δ⁻ⁱᵗ = M`: the statement of `tomita_theorem`.

manual/Tomita-Takesaki-theory/

:::::

::::::

::::::centeredSection "contents" "What is currently formalised"

:::features
:::

::::::
