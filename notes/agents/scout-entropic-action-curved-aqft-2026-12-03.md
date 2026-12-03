# Scout memo: an entropic action for AQFT on curved spacetime (2026-12-03)

Exploration only: no blueprint, Lean or website changes.

**The proposal under study.** A new directory `Hilbert6/AQG` would hold Haag–Kastler nets on
curved spacetime with the axioms of `Hilbert6/AQFT/HaagKastlerCurved`, but without the
postulate `IsGenerallyCovariant`. The "action" of a spacetime region is its "entropy". The
programme is to:

- **G1:** derive the semiclassical Einstein equation, G_ab + Λg_ab = 8πG⟨T_ab⟩, from
  extremizing that entropy over metrics;
- **G2:** show the entropy is invariant under diffeomorphisms;
- **G3:** derive a condition like `IsGenerallyCovariant` from more fundamental properties.

The open choices are the entropy, the local algebras, the regions and the boundary terms. This
memo maps the options, the known results, the structural obstacles and a staged plan.

**Literature status.** Items marked † were confirmed by a web search on 2026-12-03. Others are
cited from memory and should be checked before use.

**Revision history**
- **Second version:** responds to four comments from the user. §11 gives the details.
  - Jacobson's result is first order only, so the full equation needs a non-perturbative
    principle.
  - Relative entropy needs a reference state. Which one, and how do results depend on it?
  - Crossed-product entropy is about a horizon and a 3-dimensional region, not an Alexandrov set.
  - What "a scalar can't do it alone" means, and how classical general relativity handles it.
  - How tightly the route to general covariance is tied to Araki relative entropy.

  Main changes:
  - a reference-free candidate entropy, mutual information across a gap (§11.2);
  - a candidate non-perturbative principle, local equilibrium in every state at leading order in
    the diamond size (§11.1);
  - the observation that the route to general covariance is not tied to Araki relative entropy
    (§11.4).

  §0, §2, §6.3 and §7 are updated to match.
- **Third version:** adds §11.5, a literature search on preservers on von Neumann algebras.
  - Leung–Ng–Wong (2016) prove that preservers of the Raggio transition probability, equivalently
    the Petz–Rényi divergence at α = 1/2, are Jordan *-isomorphisms on arbitrary von Neumann
    algebras, type III included.
  - The Uhlmann-fidelity case is open (their Question 3.10). This corrects §11.4.
  - Relative-entropy preservers are characterized only for algebras with a faithful trace (Molnár
    2019). For Araki relative entropy on type III nothing was found.
- **Fourth version:** adds §11.6, a check that the Raggio transition probability equals the
  Petz–Rényi quantity Q_{1/2}, with a proof sketch and a numerical check. The general identity is
  Δ^{1/2}ξ_ω = s^{M′}(ξ_ω)ξ_φ. The sandwiched family at α = 1/2 is Uhlmann fidelity instead.

## 0. Summary

1. **G1 has a precedent.** Jacobson, "Entanglement equilibrium and the Einstein equation"
   (PRL 116 (2016) 201101, arXiv:1505.04753 †), derives the semiclassical Einstein equation from
   a stationarity condition. The entanglement entropy of small causal diamonds (small geodesic
   balls in the published version) must be stationary at fixed volume, under joint first-order
   variations of the metric and the state. This is the user's proposal, at first order and for
   small regions. Its inputs are exactly the unknowns listed:
   - an entropy with an area ("boundary") term of universal density η, so that G = 1/(4ħη);
   - small diamonds, which are Alexandrov basis sets;
   - the "first law" δS = δ⟨K⟩, where K is the modular Hamiltonian;
   - a geometric modular Hamiltonian, proved for conformal fields and only conjectured for
     non-conformal ones.
2. **The entropy and the algebra type are coupled as expected.** Local algebras are type III₁, so
   von Neumann entropy is undefined.
   - The robust choice is **Araki's relative entropy** relative to a reference state.
   - The choice that carries an area term is the **generalized entropy** of a type II crossed
     product (Chandrasekaran–Longo–Penington–Witten; Jensen–Sorce–Speranza, arXiv:2306.01837 †).
     The library's crossed-product memo (`scout-type-iii1-crossed-product-2026-11-25.md`) already
     maps that construction.
3. **G2 and G3 face a circularity.** To vary an entropy over metrics, states and algebras must be
   compared across backgrounds. In locally covariant QFT that comparison is relative Cauchy
   evolution (Brunetti–Fredenhagen–Verch, CMP 237 (2003) 31 †). That structure presupposes
   covariance of the kind G3 wants to derive. Diffeomorphism invariance of a *number* cannot by
   itself produce *isomorphisms* of nets.
4. **G3 has a route.** Strengthen "the entropy is diffeomorphism invariant" to **entropic
   covariance**: along each diffeomorphism, the theory supplies bijections of local state spaces
   that preserve relative entropy for *all pairs of states*. Preserver theorems would then turn
   these bijections into algebra isomorphisms, and so into `NetEquivalence`. In finite dimensions
   such theorems are known: Molnár, unitary or antiunitary implementation †. On von Neumann
   algebras they are open as far as I found. This is the most promising, and the most
   Lean-feasible, part of the programme.
5. **There is a no-go to respect.** Fewster–Verch (arXiv:1106.4785 †) prove that dynamically
   local theories admit no covariant choice of a preferred state in all spacetimes. An entropic
   action needs states, so the state must be extra data or a variable, not a natural choice.

**Second-version amendments** (details in §11):
- **On item 1.**
  - Jacobson's "first order" is a restriction on the *matter state*, not on the geometry: G_ab(p)
    appears exactly, since curvature enters the small-diamond area deficit linearly at leading
    order.
  - A candidate non-perturbative principle is **local equilibrium in every admissible state, at
    leading order in the diamond size ℓ**. Its plausibility rests on short-distance universality:
    every Hadamard state looks like the vacuum in a small enough diamond. This is my conjecture
    (§11.1).
- **On item 2.**
  - Changing the reference state of a relative entropy adds a linear "energy" term, ⟨h⟩_ω, to the
    action. Reference dependence is therefore a source term, possibly the origin of Λ.
  - A reference-free alternative is the **mutual information across a gap**. It is defined for
    type III algebras under the split property, it is UV-finite, and its area law supplies an area
    term (§11.2).
  - The crossed-product area is that of the diamond's edge, which is not necessarily a horizon,
    and the "3-dimensional region" is the diamond's base. The algebra of an Alexandrov set D(Σ) is
    the algebra of its base Σ.
- **On items 3 and 4.**
  - Classical general relativity does not derive covariance from the invariance of a number. It
    builds covariance into the configuration space, since tensor fields pull back, and then
    chooses an action invariant under that given Diff action (§11.3).
  - Entropic covariance is the AQFT analogue: an invariance of a *functional of pairs of states*
    under a given Diff action on state spaces.
  - It is **not** tied to Araki relative entropy. Preserver theorems hold for many divergences and
    for fidelity. They fail for single-state entropies (§11.4).

## 1. Restating the proposal precisely

**Data already in the library.**
- A *net theory* L ↦ 𝔘_L assigns a Haag–Kastler net to each geometric Lorentzian spacetime L
  (`NetTheory`, `GeneralCovariance.lean`). Axioms 1–5 hold for each L: local algebras on
  Alexandrov basis sets, isotony, local commutativity, local algebras, and identity-component
  isometric covariance.
- `IsGenerallyCovariant 𝔘` states that 𝔘_{ψ*L} and 𝔘_L are equivalent (`NetEquivalence`) along
  each diffeomorphism ψ. The library calls this a postulate, not a consequence of Axioms 1–5.

**What an entropic action needs.**
1. **States.** An entropy is a function of a state, and Haag–Kastler nets have none. The theory
   must also supply, for each L, a state ω_L, or a class of admissible states such as Hadamard
   states, together with a reference state.
2. **Regions.** These are the sets on which the entropy is evaluated.
3. **An entropy functional** S_L(D; ω), possibly with a geometric term.
4. **A notion of variation** δ_g S: comparing S at metrics g and g + δg, which lives on different
   nets.

G1–G3 are statements about this enlarged data.

## 2. Which entropy?

The constraint is that local algebras of physical nets are type III₁: proved in Minkowski space
under standard assumptions, and for free fields in curved spacetime. No trace exists, so there
are no density matrices and no von Neumann entropy.

| Entropy | Defined on type III? | Role here |
|---|---|---|
| von Neumann S(ρ) | no (needs a trace) | only after a type II/I reduction, below |
| Araki relative entropy S(ω‖φ) | **yes**: relative modular operator, S = −⟨ξ_ω, log Δ_{φ,ω} ξ_ω⟩ | **primary candidate**. Positive and monotone; its first variation vanishes, which is the rigorous first law behind δS = δ⟨K⟩ |
| Petz Rényi, sandwiched Rényi | yes (relative modular operator; sandwiched via L_p spaces, Berta–Scholz–Tomamichel, Jenčová) | one-parameter families. Useful for second-order, nonlinear extensions; first-order physics agrees with Araki |
| Belavkin–Staszewski | finite dimensions; von Neumann extensions less standard | probably not |
| "Modular entropy", relative modular entropy | depend on definition; via the modular Hamiltonian log Δ | the "action" K = −log Δ appears in the first law anyway |
| Connes–Størmer dynamical entropy | yes, but measures an *automorphism*, not a region | at most for the modular flow; not a region action |
| Entanglement measures via split inclusions (Hollands–Sanders, arXiv:1702.04924) | yes, with a type I intermediate factor and split distance ε | finite, with an **area-law** divergence as ε → 0. A route to an area term from matter alone |
| Generalized entropy, type II crossed product (Witten; CLPW; JSS †) | yes, after adjoining an observer or boost energy | von Neumann entropy on a type II factor equals S_gen = A/4Għ + S_out up to a state-independent constant. **The candidate that contains the boundary term** |

**Recommendation.**
- Use **Araki's relative entropy** S(ω_L|_D ‖ ω_ref|_D) as the mathematically primary object. It
  is defined for every von Neumann algebra and needs no regulator. The library has modular
  theory, unbounded functional calculus and the Tomita machinery, and it lacks only the
  *relative* modular operator.
- Treat **generalized entropy via the crossed product** as the gravitational completion that
  supplies the area term. JSS explicitly connect their type II₁ entropy maximum to Jacobson's
  entanglement equilibrium.

**Second version.** The reference state is a real choice, and changing it adds a linear "energy"
term to the action (§11.2). The reference-free **mutual information across a gap** is now an
equal candidate: it is defined on type III algebras under the split property, and its area law
supplies the area term (§11.2).

## 3. Which local algebras?

- **Kept as they are:** type III₁ algebras on Alexandrov basis sets, used with relative entropy.
  Nothing in the current axioms changes.
- **Enlarged to type II:** the crossed product of 𝔘(D)″ by its modular flow. This is canonical up
  to isomorphism, a theorem of Takesaki, so it adds no choice beyond the state used for the flow.
  The "observer" or boost Hamiltonian is the extra degree of freedom. It is where the area term
  enters, and where gravity is assumed weakly coupled (G_N → 0).
- **Reduced to type I:** split inclusions give type I factors between D and a slightly larger
  diamond D_ε. Entropies are then finite but depend on ε. An ε-dependent area law could play the
  role of the area term, in the spirit of Sakharov's induced gravity.

## 4. Which regions? Boundary terms

- **Small causal diamonds are the natural choice, not large ones.** The Einstein equation is
  local, and Jacobson's argument needs only a small diamond around every point. It is a
  first-order variation about a locally maximally symmetric state. So spacetimes not covered by a
  single Alexandrov set are no obstacle to G1.
- Small diamonds are exactly the library's basis sets, and the regions on which the modular flow
  is approximately geometric: the conformal Killing flow of the diamond (Hislop–Longo for
  conformal fields in Minkowski space).
- **The boundary term.** In Jacobson's derivation the "boundary" contribution is the area term
  η·A(∂Σ) of the diamond's edge. Its variation at fixed volume produces G_ab + Λg_ab. That is the
  entropic counterpart of the Gibbons–Hawking–York term and its corner (Hayward) terms. In
  Euclidean gravity the conical contribution at the edge gives A/4G.
  - In pure AQFT on a fixed background no such term exists. It must be:
    - postulated, as Jacobson's η;
    - derived as an area-law divergence, as with split entropies;
    - or produced by the crossed product, as in CLPW and JSS.
  - Treat this as the central design choice.
- **Large regions and global statements** come from gluing small ones. The boundary contributions
  at joints are where corner terms would enter. A useful guide is the descent and cover structure
  of `scout-algebraic-quantum-gravity-2026-11-29.md`, eq. (3.31) of that paper.

## 5. The expected answers

### G1: the Einstein equation (Jacobson's mechanism, in AQFT language)

1. At a point p, take a small diamond D_ℓ(p) of radius ℓ and a locally maximally symmetric
   reference: the vacuum state on a maximally symmetric background.
2. Vary the metric and the state together. The generalized entropy changes by
   δS = η δA|_V + δS_matter.
3. **First law:** δS_matter = (2π/ħ) δ⟨K⟩, where K is the modular Hamiltonian of D_ℓ. For
   relative entropy this is exact, since S(ω+δω‖ω) = O(δω²).
4. For conformal fields, K is the conformal Killing generator of the diamond, so
   δ⟨K⟩ ∝ ∫ ⟨T_ab⟩ ζ^a dΣ^b.
5. A small-diamond expansion gives the area deficit at fixed volume, proportional to ℓ^d G_00 at
   p (Jacobson's eq. for δA|_V; take the exact prefactor from the paper).
6. Stationarity for all p and all unit timelike directions gives G_ab + Λg_ab = 8πG⟨T_ab⟩, with
   G = 1/(4ħη).
   - Λ enters as an undetermined constant: the scalar part is fixed only up to a constant.
   - In v3 of the paper, the scalar part for non-conformal fields rests on assumption (ii).

**Caveats, all in the original:**
- the result is first order only;
- non-conformal matter needs a conjecture on the variation of entanglement (assumption (ii)
  of v3 †);
- η must be finite and universal, which is a UV assumption;
- ⟨T_ab⟩ must be a renormalized stress tensor (Hollands–Wald), which Haag–Kastler nets do not
  provide.

In BFV's locally covariant setting the stress tensor arises as the metric derivative of relative
Cauchy evolution †. That is the most natural AQFT source of ⟨T_ab⟩, but it needs the covariant
functorial structure (§6.1).

**Alternatives:** Jacobson 1995 (Clausius relation on local Rindler horizons); Faulkner et al.
2014 (first law in holographic CFTs gives linearized Einstein); Bianconi, "Gravity from entropy",
PRD 111 (2025) 066001 † (relative entropy between the spacetime metric and a matter-induced
metric). Bianconi's entropy is between metric-like operators, not AQFT states, so it fits the
programme less directly. It does show that an entropic action can reproduce Einstein gravity with
a dressed cosmological constant.

### G2: diffeomorphism invariance

- If the entropy functional is built from covariant data (areas, volumes, relative entropies of
  states transported along ψ), invariance is automatic.
- Noether's theorem for that invariance gives ∇^a⟨T_ab⟩ = 0, consistent with the Bianchi
  identity. That is a consistency check, not new content.
- The real question is whether invariance can hold **without** assuming that the nets themselves
  are covariant. That is G3.

## 6. The structural obstacles

### 6.1 Varying the metric presupposes comparing nets

δ_g S compares an entropy computed in 𝔘_{L_g} with one computed in 𝔘_{L_{g+δg}}. These are
algebras of different nets. The standard comparison is BFV's relative Cauchy evolution:
1. embed both spacetimes along a common past and future;
2. identify the algebras there through the time-slice axiom.

This needs:
- the theory as a functor, isomorphisms along isometric embeddings;
- the time-slice axiom.

Neither is in the curved Haag–Kastler axioms, and the functor is close kin to the covariance G3
wants to derive. **The programme must either assume a weaker comparison structure, or let the
variation act only through quantities that are comparable without one**, such as the geometric
area and volume terms and relative entropies between states of the *same* net.

### 6.2 States cannot be chosen naturally

Fewster–Verch †: for dynamically local theories, no covariant choice of a preferred state exists
in all spacetimes. So "the" entropy of a region, as a function of the metric alone, is not
available. The state must be either:
- **a variable**, varied together with the metric as in Jacobson. This is the right reading:
  matter and geometry are extremized jointly;
- or **chosen from an admissible class** (Hadamard, or analytic states in the Strohmaier–Witten
  sense), with conclusions required to hold for every admissible choice.

### 6.3 A number cannot reconstruct an isomorphism

`IsGenerallyCovariant` asks for *-isomorphisms of local algebras that are natural for isotony.
Invariance of one scalar, S[ψ*g] = S[g], is far weaker and cannot imply it. Deriving covariance
needs invariance of a *rich enough family* of entropic quantities.

**Second version.** §11.3 compares this with classical general relativity. There, covariance is
kinematic, given by the pullback of tensors, and the action is chosen invariant under a Diff
action that already exists. Invariance of a functional does not construct that action.

## 7. A route to G3: entropic covariance

**Definition (proposal).** A net theory with state spaces is *entropically covariant* if for every
L and diffeomorphism ψ there are bijections β_D between the normal state spaces of 𝔘_{ψ*L}(D)
and 𝔘_L(ψD), for all basis sets D, such that:
- **(a)** S(β_D ω ‖ β_D φ) = S(ω ‖ φ) for all pairs, using Araki relative entropy;
- **(b)** β is compatible with restriction along isotony: β_{D₁}(ω|_{D₁}) = (β_{D₂} ω)|_{ψD₁}
  for D₁ ⊂ D₂.

**Target theorem.** Entropic covariance implies `IsGenerallyCovariant`.
1. **Preserver theorem.** A bijection of normal state spaces preserving relative entropy is
   induced by a Jordan *-isomorphism of the algebras. Known for density operators in finite
   dimensions (Molnár, Umegaki relative entropy, unitary or antiunitary implementation †; also
   Tsallis, Belavkin–Staszewski and others †). **Not found** for Araki relative entropy on general
   von Neumann algebras. This is a research question, and the crux.
2. **Jordan to *-isomorphism.** By Kadison's theorem, a Jordan isomorphism of factors is a
   *-isomorphism or a *-anti-isomorphism. Local commutativity, and the requirement that ψ
   preserves time orientation on basis sets, would exclude the anti-isomorphic branch. This is to
   be checked.
3. **Naturality.** Condition (b) dualizes to naturality of the algebra maps with respect to
   isotony, which is exactly the square in `NetEquivalence`.

**Why this is "more fundamental".** Relative entropy is operational, the optimal asymptotic
distinguishability of states (quantum Stein lemma). Entropic covariance says that diffeomorphic
backgrounds are *informationally indistinguishable*. General covariance then follows as a
reconstruction theorem. That is a precise version of the user's hope that covariance is derived,
not postulated.

**Caveat.** This derives G3 from a stronger *entropic* symmetry postulate. It does not derive it
from stationarity of an action. Stationarity alone (G1) is local and first order, and does not
constrain how nets on different backgrounds relate.

**Second version.** The route is not specific to Araki relative entropy. Any two-state divergence
or fidelity with a Jordan-preserver theorem works, while single-state entropies do not (§11.4).
Fidelity, the α = 1/2 sandwiched Rényi divergence, may be the cleanest choice for step 1.

## 8. Lean feasibility

**In the library:**
- modular theory: Tomita–Takesaki, KMS, Takesaki's theorem;
- unbounded functional calculus, and so log Δ;
- curved Haag–Kastler nets, `NetEquivalence`, `IsGenerallyCovariant`;
- Levi-Civita connections.

**Missing:**
- the relative modular operator and Araki relative entropy;
- crossed products and type theory (mapped in the crossed-product memo);
- the Riemann and Ricci tensors (only the Levi-Civita connection exists);
- areas and volumes of submanifolds, and small-diamond expansions;
- variations of metrics;
- a stress tensor;
- relative Cauchy evolution.

**Stages, cheapest first:**
1. **Finite-dimensional relative entropy:** Umegaki's S(ρ‖σ) = Tr ρ(log ρ − log σ) on matrix
   algebras, with positivity (Klein's inequality) and invariance under unitary and antiunitary
   conjugation. Moderate.
2. **Finite-dimensional preserver theorem:** Molnár's theorem, then the toy G3:
   - define entropic covariance for nets with finite-dimensional (type I_n) local algebras;
   - prove that it implies `NetEquivalence`, so `IsGenerallyCovariant`.

   This is self-contained and demonstrates the idea in Lean. Hard but bounded.
3. **Araki relative entropy:** the relative modular operator Δ_{φ,ω} via the relative Tomita
   operator, with positivity, and agreement with Umegaki's entropy for type I_n. Moderate to hard;
   it reuses the Tomita development.
4. **The von Neumann preserver theorem:** research-level. The question is whether Araki relative
   entropy preservers on a factor are Jordan isomorphisms. A literature search is needed first;
   it may be new mathematics.
5. **G1:**
   - curvature tensors;
   - small-diamond geometry (area deficit at fixed volume);
   - a stress tensor and the conformal-field modular Hamiltonian;
   - Jacobson's first-order theorem.

   A multi-month programme with physics hypotheses (η, the conjecture for non-conformal fields).

## 9. Naming and scope

- **Name collision.** "AQG" is used in `scout-algebraic-quantum-gravity-2026-11-29.md` for a
  formulation of Chandrasekaran's algebraic quantum gravity, a different programme. A distinct
  name avoids confusion, for example `Hilbert6/EntropicAQFT` or `Hilbert6/AQFT/Entropic`. The
  name is the user's decision.
- **Scope.** `CLAUDE.md` restricts formalization to blueprint Chapter 10. A new directory needs a
  blueprint chapter or section first. Its definitions are design decisions for the user:
  - entropic covariance;
  - the state assignment;
  - the entropic action;
  - the area-term postulate.

## 10. Questions for the user

1. **G3 first?** It is the most novel and the most Lean-feasible, starting in finite dimensions.
2. **The state:** a variable extremized jointly with the metric (Jacobson), or a fixed admissible
   class?
3. **The area term:** postulated (η), derived from the area law of a gap-regulated mutual
   information (§11.2), or from the type II crossed product?
4. **G1's scope:** the non-perturbative principle of §11.1, local equilibrium in every admissible
   state at leading order in ℓ, or something else?
5. **The entropy for G3:** the same as the action entropy, or a separate divergence such as
   fidelity, chosen because its preserver theorem is easiest (§11.4)?

## 11. Second version: responses to the user's comments

### 11.1 Where Jacobson's "first order" lives, and a non-perturbative candidate

**Where the first-order restriction sits.** In Jacobson's argument the geometry enters through
the area deficit of a small diamond at fixed volume. At leading order in the diamond size ℓ this
is linear in the curvature at p, *whatever the curvature is*. So G_ab(p) appears exactly, and the
geometric side is already non-perturbative.

The first-order restriction sits on the **matter side**, in the first law δS = δ⟨K⟩:
- It holds because Araki relative entropy is second order: S(ω+δω‖Ω) = O(δω²).
- It uses the *vacuum's* modular Hamiltonian K, which is geometric for conformal fields
  (Hislop–Longo).

For a finite excitation the exact identity has an extra term:

    ΔS = Δ⟨K_Ω⟩ − S(ω‖Ω)        (formally, where all terms are finite)

and the relative-entropy term is what spoils the equation beyond first order.

**Candidate principle (my conjecture, to be checked).** *Local equilibrium in every admissible
state, at leading order in ℓ.* For every point p, every unit timelike direction, and every
admissible state ω (Hadamard, or in the scaling-limit sense of Buchholz–Verch), the generalized
entropy of D_ℓ(p) is stationary at fixed volume, to leading order as ℓ → 0.

**Why it could be exact.**
- Short-distance universality: in a small enough diamond every admissible state looks like the
  vacuum. Formally, in the scaling limit admissible states converge to the vacuum of the scaling
  limit theory.
- If the relative-entropy correction S(ω|D_ℓ ‖ Ω|D_ℓ) vanishes faster as ℓ → 0 than
  Δ⟨K⟩ ~ ℓ^d ⟨T_00⟩(p), then the first law holds *exactly at leading order*.
- The resulting equation G_ab(p) + Λg_ab(p) = 8πG⟨T_ab⟩_ω(p) then holds for every p and every
  admissible ω, with no expansion about a background state: the full semiclassical equation.

**What must be checked.**
- The scaling of S(ω|D_ℓ ‖ Ω|D_ℓ). For coherent states of free fields there are explicit
  formulas (Ciolli–Longo–Ruzzi, "The information in a wave"; Longo), giving a quadratic,
  energy-weighted integral of the classical stress tensor.
- The order of limits: ℓ much larger than the UV and gravitational length scales, and much
  smaller than the curvature radius and the scale of ⟨T⟩.
- Whether the non-conformal case escapes assumption (ii) of Jacobson v3.

So "non-perturbative" here means **exact at a point in every state**, not exact for finite regions.
The latter is probably unreachable, since modular Hamiltonians of finite regions are non-local in
general.

### 11.2 The reference state, its effect, and a reference-free alternative

**Which reference?** There is no natural single choice (Fewster–Verch). Three ways out:
- **(a)** A *class* of references that is covariant even though no single state is: Hadamard
  states. Taking an infimum over the class tends to give 0, so this needs care.
- **(b)** A reference whose modular flow is geometric on the region. That is the vacuum for
  diamonds in conformal Minkowski space, which exists only in special spacetimes.
- **(c)** **No reference at all** (below).

**How does a change of reference change the results?** For a reference changed by a bounded
perturbation h (Araki's perturbation theory, σ ↦ σ^h), Petz's formula gives

    S(ω‖σ^h) = S(ω‖σ) + ω(h) + const(σ, h)        (sign conventions to be fixed)

So changing the reference **adds a linear term ⟨h⟩_ω to the action**: an "energy" or source term
that is linear in the state. Two consequences:
- Under metric variation it contributes ⟨δh/δg⟩, a modification of the effective ⟨T_ab⟩.
- A state-independent constant contributes to Λ. That suggests the cosmological constant may be
  the residue of the reference choice. This is a hypothesis worth testing.

Results are reference-independent only for references differing by a "trivial" perturbation, one
whose metric variation vanishes. For unbounded h, the formula holds only formally, through Connes
cocycles.

**A reference-free entropy: mutual information across a gap.** For a diamond D and the causal
complement D′_ε of a slightly larger diamond D_ε, set

    I_ε(D) = S(ω|_{D ∨ D′_ε} ‖ ω|_D ⊗ ω|_{D′_ε})

- **Reference-free:** it uses only ω.
- **Defined for type III:** under the split property, the product state exists.
- **UV-finite** for ε > 0.
- **Area law:** as ε → 0 it diverges like c·A(∂Σ)/ε^{d−2} plus universal terms (Casini–Huerta
  use it as the regulated entanglement entropy; Hollands–Sanders give bounds for free fields).

This is a natural **area term with a coefficient fixed by the matter theory and ε**, in the spirit
of Sakharov's induced gravity. G is then set by the regulator, so G ~ ε^{d−2} up to field-content
factors. Candidate action entropy: I_ε(D), or I_ε plus an explicit η·A term.

**Crossed-product generalized entropy: what the area is.**
- In CLPW (de Sitter) the area is the horizon's.
- In Jensen–Sorce–Speranza it is the area of the **edge ∂Σ of a general subregion**. They need
  states whose modular flow is geometric near the edge, a conjectural input. For a causal diamond
  the edge is the bifurcation surface of its conformal Killing horizon, so "horizon" and "edge"
  coincide for diamonds.
- **On "3-dimensional region versus Alexandrov set":** an Alexandrov set is the domain of
  dependence D(Σ) of its base Σ. Given the time-slice property, the diamond's algebra is the
  algebra of Σ. So the entropy of Σ is the entropy of the Alexandrov set. The curved Haag–Kastler
  axioms do not assume time-slice, so this identification is an extra, standard hypothesis.

### 11.3 "A scalar can't do it alone", and how classical general relativity avoids the problem

**What it means.**
- `IsGenerallyCovariant` asserts that *isomorphisms exist* between the local algebras of the nets
  over ψ*L and over L: structure-carrying maps.
- "S[ψ*g] = S[g]" asserts that *two numbers are equal*.
- Many inequivalent nets can share all such numbers, and an equality of numbers defines no map
  between algebras. So invariance of a single scalar per metric cannot imply the existence of
  isomorphisms.

**How classical general relativity proceeds.** It does not derive covariance from the invariance
of a number.
1. **Kinematic covariance is built in.** The configuration space consists of tensor fields on M,
   (g, φ). A diffeomorphism ψ acts on it by pullback *before any dynamics*, because tensors are
   geometric objects. The analogue of `IsGenerallyCovariant`, "the matter on ψ*g is the pullback
   of the matter on g", holds automatically.
2. **Dynamical invariance is a choice.** The action S[g, φ] = ∫ (R − 2Λ + L_m)√−g is a
   *functional on configuration space*, chosen invariant under the given Diff action:
   S∘ψ* = S. Invariance is a property of a functional with respect to an action that already
   exists. It does not manufacture that action.
3. **What is derived from invariance:**
   - Noether's second theorem gives the Bianchi identity and conservation of T_ab;
   - with determinism, the hole argument shows that Diff is a *gauge* symmetry (Leibniz
     equivalence).

**The lesson for the entropic programme.**
- **Either** supply kinematic covariance as data, so Diff acts on states and algebras across
  backgrounds (BFV functoriality is the analogue of "fields are tensors"), and *derive* the gauge
  interpretation from an invariant entropic action plus determinism (time-slice).
- **Or** supply a Diff action only on *state spaces*, and *derive* the algebra isomorphisms. That
  is entropic covariance (§7).

The second goes one step beyond general relativity. General relativity never needs to
reconstruct its configuration-space Diff action, because it comes from point maps. Here the
preserver theorem does that reconstruction. **This is the precise sense in which G3 would be a
derivation rather than a postulate.**

### 11.4 How bound is the route to Araki relative entropy?

**Not bound to it; bound to "two-state" quantities.**
- **What the preserver step needs:** a function D(ω, φ) of *pairs* of states whose bijective
  preservers are induced by Jordan *-isomorphisms.
- **Finite dimensions:** this holds for a wide family. Bijective preservers are unitary or
  antiunitary conjugations for:
  - Umegaki relative entropy, and the Tsallis and quadratic relative entropies;
  - Belavkin–Staszewski relative entropy and the Jensen–Shannon divergence;
  - fidelity (Molnár, arXiv:math/0108060 †);
  - the χ²_α-divergences and the quantum f-divergences (arXiv:1602.06942 † and references there).
- **What fails:** single-state entropies such as von Neumann entropy. Preserving S(ρ) for each ρ
  says almost nothing about structure, and such maps can be wild. On type III these entropies are
  undefined anyway.

**Advantages and disadvantages.**
- **Robustness (advantage).** The route to general covariance survives any later choice of a
  divergence-type action entropy (Araki, sandwiched or Petz Rényi, Belavkin–Staszewski).
- **No selection (disadvantage).** It does not single out an entropy. Selection must come from
  G1, from which entropy makes stationarity give Einstein's equation, or from the area term.
- **A split is possible.** The entropy used for covariance need not be the action entropy.
  - The sandwiched Rényi family D_α links them: α = 1/2 is fidelity (−2 log F), whose preserver
    theory is the cleanest, generalizing Wigner's theorem; α → 1 is Araki relative entropy.
  - Requiring preservation for *one* α may imply it for all, since the family is generated by the
    same Jordan structure.
  - On von Neumann algebras, fidelity and Uhlmann transition probability are well defined
    (Alberti; Uhlmann). A von Neumann-algebra Wigner-type theorem for fidelity preservers may
    already exist. Search this first: it would make the von Neumann case of §7 step 1 a citation
    rather than research.
- **Reference-free.** Entropic covariance quantifies over *all pairs* of states, so it needs no
  reference state. That sidesteps §11.2.

### 11.5 Literature search on preservers on von Neumann algebras (2026-12-03)

The question: are bijections of normal state spaces that preserve fidelity, or a relative
entropy, known to be induced by Jordan *-isomorphisms on von Neumann algebras, including type III?

**1. Raggio transition probability: solved for all von Neumann algebras †.** Leung, Ng and Wong,
"Transition probabilities of normal states determine the Jordan structure of a quantum system",
J. Math. Phys. 57 (2016) 015212, arXiv:1510.01487 † (read).
- **Setting:** M₁, M₂ arbitrary von Neumann algebras. No trace, σ-finiteness or type assumption;
  type III is included. Φ : S(M₁) → S(M₂) is a bijection of normal states, assumed neither
  affine nor continuous.
- **Theorem 3.2(b) and Theorem 3.8:** Φ = Θ_*|S(M₁) for a Jordan *-isomorphism Θ : M₂ → M₁
  **if and only if** Φ preserves the **Raggio transition probability**
  P_R(μ, ν) = ⟨ξ_μ, ξ_ν⟩, with ξ_μ, ξ_ν the representatives in the natural cone. Equivalently,
  Φ preserves the "asymmetric" probability P₀(μ, ν) = μ(s_ν).
- **Theorem 3.4:** preserving only the *zero* values of P_U, P_R or P₀ already forces M₁ and M₂
  to be Jordan *-isomorphic.
- **Corollary 3.11:** the normal state space with the norm metric, the Bures metric, or the metric
  of the natural cone is a complete Jordan *-invariant.
- **Open (their Question 3.10):** whether preserving the **Uhlmann** transition probability
  (fidelity) suffices. I found no answer.

**2. Uhlmann fidelity is open on von Neumann algebras.** This corrects §11.4, which said fidelity
has "the cleanest" preserver theory. In finite dimensions it does (Molnár, arXiv:math/0108060 †).
On general von Neumann algebras the Uhlmann case is exactly Question 3.10.

**3. Relative entropies: solved only with a faithful trace †.** Molnár, "Quantum Rényi relative
entropies on density spaces of C*-algebras: their symmetries and their essential difference",
arXiv:1906.10412 † (read; J. Funct. Anal.).
- **Setting:** C*-algebras with *faithful traces*.
- **Result:** surjective maps between the positive invertible density spaces that preserve the
  **Umegaki** (Thm 4), **Belavkin–Staszewski** (Thm 5) or various **α-z-Rényi** relative
  entropies (Thm 1) are exactly of the "standard form": a central positive invertible element
  times a **Jordan *-isomorphism**.
- **Limitation:** this covers finite and type II₁-like algebras with traces. It does **not** cover
  type III, which has no trace, nor states with non-invertible densities.
- **Related:** Łuczak, Podsędkowska and Wieczorek (arXiv:2302.02282 †; semifinite algebras)
  treat *single-state* Rényi entropy invariance under positive unital maps. Their maps are linear
  by assumption, so it is a different question.

**4. Araki relative entropy on type III: not found.** No result characterizes bijections of normal
states preserving Araki relative entropy on general von Neumann algebras. This remains the open
case.

**5. C*-algebras and pure states.** Landsman and Rang, "(No) Wigner theorem for C*-algebras",
arXiv:1911.06635 † (read). For general C*-algebras, transition-probability preservers on pure
states do *not* give a usable implementability theorem. Type III algebras have no normal pure
states, so the normal-state formulation (item 1) is the right one for AQFT.

**Consequence for §7: G3 is already available with a specific divergence.** The Raggio transition
probability is the **Petz–Rényi quasi-entropy at α = 1/2**. §11.6 checks this, with a proof
sketch that covers non-faithful states and a numerical check. In short:
1. Δ_{φ,ω}^{1/2} ξ_ω = s^{M′}(ξ_ω) ξ_φ, which is ξ_φ when ω is faithful.
2. Hence Q_{1/2}(ω‖φ) = ⟨ξ_ω, Δ_{φ,ω}^{1/2} ξ_ω⟩ = ⟨ξ_ω, ξ_φ⟩ = P_R(ω, φ).
3. The divergence D_{1/2}^{Petz} = −2 log P_R is a strictly decreasing function of P_R, so
   preserving one is preserving the other.

Hence:

> **Entropic covariance with the Petz–Rényi divergence D_{1/2}**, on arbitrary von Neumann
> algebras including type III, gives Jordan *-isomorphisms of the local algebras by Leung–Ng–Wong.

The remaining steps of §7 are unchanged:
- Kadison's theorem: for factors, a Jordan isomorphism is a *- or anti-*-isomorphism;
- excluding the anti-isomorphism;
- naturality from compatibility with restriction.

So the crux of G3 is no longer open research for this choice of divergence.

**What this does to the choice of entropy.**
- **Advantages of Petz–Rényi D_{1/2}:**
  - its preserver theorem exists on all von Neumann algebras;
  - it is reference-free as a two-state quantity;
  - it is a member of the Petz–Rényi family, whose α → 1 limit is Araki relative entropy.
- **Two coherent options:**
  - **(i)** Use D_{1/2} for covariance and Araki relative entropy, the α → 1 member of the same
    family, for the action. Both come from the one relative modular operator Δ_{φ,ω}.
  - **(ii)** Use Araki relative entropy for both. That needs a new type III preserver theorem,
    item 4.
- Option (i) makes the relative modular operator the single object behind both covariance and
  dynamics. That is an appealing unification, and also a concrete Lean target: the relative
  modular operator.

**Lean consequence.** Stage 2 of §8 can target the von Neumann case directly. It would follow
Leung–Ng–Wong. Their proof uses:
- the standard form (M, H, P, J) and the natural cone;
- support projections;
- an order-isomorphism theorem: a positive bijection with positive inverse is a Jordan
  *-isomorphism, their reference [15, Cor. 5].

The library has Tomita's J and Δ, but I found no natural cone in `Hilbert6/`. The natural cone
P, and the uniqueness of its vector representatives, are the first new pieces needed.

### 11.6 Check: the Raggio transition probability is the Petz–Rényi quantity at α = 1/2

**Setting and conventions.**
- (M, H, P, J) is a von Neumann algebra in standard form, with natural cone P and canonical
  conjugation J (Haagerup, Math. Scand. 37 (1975)).
- Every normal state ω has a unique representative ξ_ω ∈ P with ω = ⟨ξ_ω, · ξ_ω⟩.
- **Araki's relative Tomita operator** for normal states ω, φ is defined on
  M ξ_ω + (1 − s^{M′}(ξ_ω))H by

      S_{φ,ω} (x ξ_ω + η) = s^M(ξ_ω) x* ξ_φ.

  It is closable, with polar decomposition S̄_{φ,ω} = J_{φ,ω} Δ_{φ,ω}^{1/2}.
- **Araki relative entropy** is S(ω‖φ) = −⟨ξ_ω, log Δ_{φ,ω} ξ_ω⟩.
- **Petz–Rényi quantities** (Petz, Publ. RIMS 21 (1985) 787 †) are

      Q_α(ω‖φ) = ⟨ξ_ω, Δ_{φ,ω}^{1−α} ξ_ω⟩,   D_α(ω‖φ) = (α − 1)^{−1} log Q_α(ω‖φ),   α ∈ (0, 1).

  In matrix algebras Q_α = Tr ρ^α σ^{1−α}, and α → 1 gives Araki relative entropy.
- **Raggio transition probability:** P_R(ω, φ) = ⟨ξ_ω, ξ_φ⟩.

**Claim.** For all normal states ω, φ:

    Q_{1/2}(ω‖φ) = P_R(ω, φ),   hence   D_{1/2}(ω‖φ) = −2 log P_R(ω, φ).

**Proof sketch.**
1. **Faithful states: the relative modular conjugation is J.** Use Connes' 2×2 matrix trick.
   - Let N = M ⊗ M₂(ℂ). It acts in standard form on H ⊗ M₂(ℂ), with conjugation
     J_N[ξ_ij] = [Jξ_ji] and a natural cone P_N containing the diagonal matrices with entries
     in P.
   - So Ξ = ξ_ω ⊗ e₁₁ + ξ_φ ⊗ e₂₂ lies in P_N. For faithful ω and φ it is cyclic and separating
     for N.
   - A cyclic separating vector in the natural cone has modular conjugation equal to the
     canonical one, J_Ξ = J_N (Araki 1974; Haagerup 1975).
   - On the (2,1) block, the Tomita operator S_Ξ sends (x ⊗ e₂₁)Ξ = x ξ_ω ⊗ e₂₁ to
     (x* ⊗ e₁₂)Ξ = x* ξ_φ ⊗ e₁₂. That is S_{φ,ω}, moved from the (2,1) block to the (1,2) block.
   - Comparing polar decompositions block by block gives Δ_Ξ|₂₁ = Δ_{φ,ω} and J_{φ,ω} = J.
2. **Faithful states: the key identity.** Take x = 1 in the definition: S_{φ,ω} ξ_ω = ξ_φ.
   Then J Δ_{φ,ω}^{1/2} ξ_ω = ξ_φ. Since ξ_φ ∈ P is J-invariant, Δ_{φ,ω}^{1/2} ξ_ω = ξ_φ.
   ξ_ω lies in the domain of S, and so of Δ^{1/2}.
3. **Non-faithful states.** With Araki's support-projection definition the identity becomes

       Δ_{φ,ω}^{1/2} ξ_ω = s^{M′}(ξ_ω) ξ_φ.

   This is checked numerically below. For matrix algebras it reads σ^{1/2} ρ^{1/2} ρ^{−1/2} =
   ξ_σ s(ρ), where right multiplication by s(ρ) lies in M′. For general M, reduce to the faithful
   case on the reduced algebras by the support projections; Araki 1977 handles non-faithful
   states. That reduction is not written out here.
4. **Conclusion.**

       Q_{1/2} = ⟨ξ_ω, Δ^{1/2} ξ_ω⟩ = ⟨ξ_ω, s^{M′}(ξ_ω) ξ_φ⟩ = ⟨s^{M′}(ξ_ω) ξ_ω, ξ_φ⟩ = ⟨ξ_ω, ξ_φ⟩ = P_R.

   The third equality uses that the projection s^{M′}(ξ_ω) is self-adjoint. The fourth uses
   s^{M′}(ξ_ω) ξ_ω = ξ_ω.

**Numerical check** (NumPy, M = M₃(ℂ) acting by left multiplication on H = M₃(ℂ) with the
Hilbert–Schmidt inner product, J X = X*, P = positive matrices, ξ_ρ = ρ^{1/2}):
- **Construction:** Δ_{σ,ρ} = L_σ R_{ρ^{−1}}, with generalized inverse. Its quadratic form
  agrees with ‖S_{σ,ρ} Y‖² for Araki's S with the support projection. S = J Δ^{1/2} holds with
  J X = X*.
- **Faithful ρ, σ:** P_R = ⟨ξ_ρ, Δ^{1/2} ξ_ρ⟩ = Tr ρ^{1/2} σ^{1/2} = 0.7190804190.
- **ρ of rank 2:** all three equal 0.8382609793, and ‖Δ^{1/2} ξ_ρ − ξ_σ s(ρ)‖ ≈ 4·10⁻¹⁶.
- **σ of rank 1:** all three equal 0.6257457804.
- **Araki relative entropy:** −⟨ξ_ρ, log Δ ξ_ρ⟩ equals Umegaki's Tr ρ(log ρ − log σ)
  (1.2223615900 in the test).
- **Raggio's inequality** P_U ≤ P_R ≤ P_U^{1/2}, with P_U = F² the Uhlmann transition
  probability, holds in each case. For the faithful pair: F² = 0.565, P_R = 0.719, F = 0.752.

**What the check settles.**
- **Two different α = 1/2 quantities.**
  - **Petz–Rényi at α = 1/2** is the **Raggio** transition probability. Its preservers are
    Jordan *-isomorphisms on all von Neumann algebras (Leung–Ng–Wong, solved).
  - **Sandwiched Rényi at α = 1/2** is −2 log F, the **Uhlmann** fidelity. Whether its
    preservers are Jordan *-isomorphisms is open (Leung–Ng–Wong, Question 3.10).
- **The two families differ at α = 1/2** in general (strictly, by the numbers above), and agree
  only for commuting states.
- So the covariance step should use the **Petz** family. Petz–Rényi D_{1/2} for covariance and
  Araki relative entropy (Petz family, α → 1) for the action both come from one relative modular
  operator Δ_{φ,ω}. The proposal in §11.5 stands, on firmer ground.

**References for this section** (cited from memory unless marked †):
- H. Araki, Pacific J. Math. 50 (1974) 309 (modular conjugation, natural cone);
- H. Araki, Publ. RIMS 13 (1977) 173 † (relative entropy, non-faithful states);
- U. Haagerup, Math. Scand. 37 (1975) 271 (standard form);
- A. Connes, Ann. Sci. ENS 6 (1973) 133 (2×2 matrix trick);
- D. Petz, Publ. RIMS 21 (1985) 787 † (quasi-entropies);
- G.A. Raggio, "Generalized transition probabilities and applications", LNM 1055 (1984), and the
  inequality as quoted in Leung–Ng–Wong eq. (1.6) †.

## References

- T. Jacobson, Phys. Rev. Lett. 116 (2016) 201101, arXiv:1505.04753 †. Also Jacobson, PRL 75
  (1995) 1260.
- K. Jensen, J. Sorce, A. Speranza, JHEP 12 (2023) 020, arXiv:2306.01837 †.
- V. Chandrasekaran, R. Longo, G. Penington, E. Witten, JHEP 02 (2023) 082 (de Sitter, type II₁).
- E. Witten, "Gravity and the crossed product", JHEP 10 (2022) 008.
- R. Brunetti, K. Fredenhagen, R. Verch, Commun. Math. Phys. 237 (2003) 31, math-ph/0112041 †.
- C.J. Fewster, R. Verch, Ann. Henri Poincaré (2012), arXiv:1106.4785 †.
- G. Bianconi, Phys. Rev. D 111 (2025) 066001, arXiv:2408.14391 †.
- C.-W. Leung, C.-K. Ng, N.-C. Wong, J. Math. Phys. 57 (2016) 015212, arXiv:1510.01487 †.
- L. Molnár, "Quantum Rényi relative entropies on density spaces of C*-algebras", arXiv:1906.10412 †.
- A. Łuczak, H. Podsędkowska, R. Wieczorek, arXiv:2302.02282 †.
- K. Landsman, K. Rang, "(No) Wigner theorem for C*-algebras", arXiv:1911.06635 †.
- L. Molnár: preservers of Umegaki relative entropy on states, unitary or antiunitary
  implementation † (J. Math. Phys. 2008, from memory). Related preserver results for other
  divergences: arXiv:1602.06942 † and references there.
- S. Hollands, K. Sanders, *Entanglement Measures and Their Properties in Quantum Field Theory*,
  arXiv:1702.04924.
- H. Araki, "Relative entropy of states of von Neumann algebras" I, II, Publ. RIMS 11 (1976),
  13 (1977).
- P.D. Hislop, R. Longo, Commun. Math. Phys. 84 (1982) 71 (modular structure of double cones in
  conformal theories).
- T. Faulkner, M. Guica, T. Hartman, R. Myers, M. Van Raamsdonk, JHEP 03 (2014) 051.
- S. Hollands, R.M. Wald (renormalized stress tensor in curved spacetime).
