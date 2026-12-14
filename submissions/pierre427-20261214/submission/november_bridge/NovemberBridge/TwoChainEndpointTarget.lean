import NovemberBridge.GroundedCubeSeedTarget
import MathIR.YM.CanonicalStrongCouplingMixing

/-! # Two-chain endpoint: the UV and IR claims as open Props

All seed holes reduce to one statement along an asymptotically free run: at some lattice side
`L` with `L·a` bounded, `cubeDeficit L β ≤ 1/200` (`CoreSeed`). This file splits that statement
into two one-sided inequalities that meet at a **common endpoint quantity**: the cube deficit at
a fixed physical scale `L*`, read once in the bare Wilson theory and once in a blocked
(effective) theory.

## The common endpoint

* Endpoint scale. Along the run, a lattice side `M·n` whose physical size `a·M·n` lies in a fixed
  window `[Llo, Lhi]`. Here `n` is a coarse torus side fixed once for the whole run, and `M` is a
  block factor chosen per cutoff. The window plays the role of `L* ~ 1/Λ`.
* Endpoint quantity. `X_N = cubeDeficit (M·n) (β N)`, the bare finite-size free-energy
  difference `16 log Z(M n) - log Z(2 M n)`. The same quantity for an effective theory with
  translation-invariant local action density `h` on the coarse torus of side `n` is
  `effDeficit h n = 16 log Z_h(n) - log Z_h(2n)`.

`cubeDeficit` is blind to an extensive constant `c·(side)^4` in `log Z`, because
`16·c·n^4 = c·(2n)^4`. So an RG step that reproduces `log Z` up to a vacuum-energy term and a
small error `ε` transports the deficit with error `17 ε` (`TwoChainEndpoint.cubeDeficit_le_effDeficit`).

## The two claims

* `UVClaim` (upper bound on `X_N` through the effective theory). Eventually along the run there
  is a block factor `M` and an effective local density `h` of range `≤ r` such that:
  (i) the endpoint scale lies in the physical window, `Llo ≤ a_N·M·n ≤ Lhi`;
  (ii) `h` is in a Dobrushin-type regime, `dobrushinNorm h ≤ θ`;
  (iii) the bare partition functions on the cubes of side `M·n` and `2·M·n` equal
  `exp(c·side^4)·Z_h` up to `e^{±ε}`, with one vacuum-energy density `c` for both sides.
  Consequence: `X_N ≤ effDeficit h_N n + 17 ε`.
* `IRClaim` (upper bound on the effective deficit). Every local density of range `≤ r` with
  `dobrushinNorm h ≤ θ` has `effDeficit h n ≤ 1/200 - δ`.

`TwoChainEndpoint.coreSeed_of_two_chains`: `UVClaim ∧ IRClaim ∧ 17 ε ≤ δ ⇒ CoreSeed`.

## Status and honesty notes

* `UVClaim` is open. `IRClaim` is proved for `θ < 2` in the eventual form
  `∀ r, ∀ θ < 2, ∀ δ < 1/200, ∃ n₀, ∀ n ≥ n₀, IRClaim r θ δ n`
  (`IRClaimGeneral.irClaim_eventually`, explicit bound `IRClaimGeneral.effDeficit_le_explicit`).
  At a fixed small `n` the Prop below is not claimed. `IRClaimGeneral.uniformGap_of_uvClaim`
  discharges it in the composition, leaving `UVClaim` as the only open hypothesis.
  The original notes follow.
* `IRClaim` is a generalization of `DobrushinCubeSeed.cubeDeficit_le_dobrushin` from the Wilson
  density to an arbitrary finite-range density. The comparison machinery it needs
  (`CanonicalStrongCouplingMixing.dobrushin_comparison_gibbsExp`, `heatBath`, `heatBathTV`,
  `boltzmann_tv_le_tanh_quarter_osc`) is already generic in the action `H` on a finite link set.
  Influence bound: `heatBathTV ≤ tanh(Δ/4) ≤ Δ/4` with `Δ ≤ 2·Σ_x osc_{e'}(h_x)`, so the
  Dobrushin row sums are at most `dobrushinNorm h / 2`. For `θ < 2` and `n ≥ n₀(r, θ, δ)` the
  claim is expected to follow by the same interpolation argument as in `DobrushinCubeSeed`
  (`d/dt effDeficit (t h) = (2n)^4 (E_n[h_0] - E_{2n}[h_0])`, with the finite-size difference
  decaying like `ρ^{n/r}`). This is Dobrushin–Shlosman-type high-temperature mathematics.
  For larger `θ` (effective coupling at moderate strength) the claim is open.
  Crude normalization check: the Wilson density at coupling `β` has 16 links in its support and
  `Σ osc ≤ 48 β`, so `dobrushinNorm ≤ 768 β`. The generic norm is about 20 times more
  conservative than the sharp Wilson threshold `tanh β < 1/18`.
* `UVClaim` carries the whole crossover. Bałaban's renormalization group controls blocked
  actions only while the running coupling is small. A blocked action in a Dobrushin regime is a
  strongly coupled one, so (ii) asks the UV chain to follow the run through the crossover from
  weak to strong effective coupling. No such result exists. In addition, Bałaban's effective
  actions are not finite range, so (iii) also needs a truncation estimate.
  `TwoChainEndpoint.uvClaim_of_coreSeed` shows that `CoreSeed` itself implies `UVClaim` with a
  constant density (`θ = 0`) and `Llo = 0`. Given the easy constant case of `IRClaim`, `UVClaim`
  is equivalent to the core statement. The split is a typed interface for a UV proof; it does not
  make the problem smaller.
* The dial `θ` moves difficulty between the two sides: small `θ` makes `IRClaim` classical and
  `UVClaim` maximally hard; large `θ` leaves `UVClaim` closer to the weak-coupling regime and
  makes `IRClaim` open.

## Non-triviality checks (proved in `TwoChainEndpoint`)

* Not satisfiable at constant strong coupling: a `Run` carries `AsymptoticallyFree β`, so no run
  has a constant schedule (`TwoChainEndpoint.run_not_constant`). This blocks the degenerate witness
  `GroundedCubeSeedTarget.groundedTarget_of_constant_strong`.
* The run hypotheses are consistent: `TwoChainEndpoint.exampleRun` is a run at the exact one-loop
  rate.
* A constant density gives no free lunch: if it represents the bare theory to accuracy `ε`, the
  bare deficit is already at most `17 ε` (`TwoChainEndpoint.cubeDeficit_le_of_const_witness`).
* Small-volume consistency. On the periodic torus, the deficit in a physically tiny box is not
  small (perturbative zero-mode counting gives a positive term growing like `log β`). That is why
  the claim fixes a physical window with `Llo > 0` instead of asserting smallness at small `L`.
  This is not proved in Lean. A UV witness with `a·M·n → 0` would contradict it, so the window
  is meant to be part of the claim. **In Lean the floor is not enforced:** `TwoChainClosure`
  quantifies `∃ Llo`, `coreSeed_of_two_chains` never uses the clause, and for `Llo ≤ 0` the clause
  is automatic (`SmallTorus.uvClaim_iff_of_Llo_nonpos`; `uvClaim_of_coreSeed` uses `Llo = 0`).
  `SmallTorus.UVClaimWindowed` / `TwoChainClosureWindowed` (`NovemberBridge.SmallTorusExclusionsTarget`)
  require `0 < Llo`; the composition still goes through
  (`SmallTorus.coreSeed_of_twoChainClosureWindowed`).

## Sign-flip test: 4D compact U(1)

The Lean objects are SU(2)-specific, so this test is an argument, not a theorem. For compact
U(1) at large `β` (Coulomb phase: Guth 1980, Fröhlich–Spencer 1982) the photon is massless.
The `IRClaim` analog still holds, because the Dobrushin argument does not depend on the group.
The bare deficit at a fixed physical scale does not become small: massless modes give power-law
finite-size corrections, and the toron/zero-mode term grows like `log β`. Since UV and IR
together force `X ≤ 1/200`, the U(1) `UVClaim` must fail, by the deficit route: the
deficit-to-gap argument uses only `Z = tr T^n` with `T ≥ 0` and hypercubic symmetry, so it
applies to U(1) and would give a transfer gap `≥ log 2 / L` on all spatial tori `l ≥ L`, which
contradicts the massless photon (the Coulomb-phase deficit stays bounded below). No locality
statement about block observables is inferred: `Represents` matches only two `log Z` values. The
one-loop clause of `Run` also has no U(1) analog, because `b₀ = 0`: there
is no dimensional transmutation, so the effective coupling never grows into the window.

scope: "exploratory_research". classification: target statements (open Props) + definitions.
what_it_does_not_establish:
- Does NOT prove `UVClaim` or `IRClaim` for any run.
- Does NOT prove the small-volume or U(1) statements above.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.TwoChainEndpoint

open Filter MathIR.YM.SU2WilsonBoxPurity MathIR.YM.CanonicalStrongCouplingMixing
open MathIR.YM.SU2WilsonPhysicalMixingAndGap (Link4D)
open MathIR.Bridge.CompactGroupOSInstantiation

/-- An asymptotically free run at the one-loop rate. `β N` is the Wilson coupling
(`exp(β·½ReTr U_p)`, so `β = 4/g²`) and `a N` the mesh, in units of `1/Λ`. For SU(2),
`b₀ = 11/(24π²)` and `a Λ ≍ exp(-1/(2 b₀ g²)) = exp(-(3π²/11) β)`, up to a power of `β`.
The `oneLoop` field fixes the leading rate: `log a_N = -(3π²/11) β_N + o(β_N)`. -/
structure Run where
  β : ℕ → ℝ
  a : ℕ → ℝ
  a_pos : ∀ N, 0 < a N
  a_tendsto : Tendsto a atTop (nhds 0)
  af : GroundedCubeSeedTarget.AsymptoticallyFree β
  oneLoop : Tendsto (fun N => (Real.log (a N) + (3 * Real.pi ^ 2 / 11) * β N) / β N) atTop (nhds 0)

/-- **Core statement** (cube-seed form): there is a physical length `Lphys` such that,
eventually along the run, some lattice side `L ≥ 2` with `a_N L ≤ Lphys` has
`cubeDeficit L β_N ≤ 1/200`. Through `physicalGap_of_cubeDeficit_sharp` this gives a physical
gap `≥ log 2 / Lphys` uniform in the cutoff (`TwoChainEndpoint.uniformGap_of_coreSeed`). -/
def CoreSeed (R : Run) : Prop :=
  ∃ Lphys : ℝ, 0 < Lphys ∧ ∀ᶠ N in atTop, ∃ L : ℕ, 2 ≤ L ∧ R.a N * (L : ℝ) ≤ Lphys ∧
    cubeDeficit L (R.β N) ≤ 1/200

/-- Reduction of an integer coordinate modulo `n`. -/
def intToFin (n : ℕ) [NeZero n] (z : ℤ) : Fin n :=
  ⟨(z % (n : ℤ)).toNat, by
    have h0 : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
    have h1 := Int.emod_lt_of_pos z h0
    have h2 := Int.emod_nonneg z h0.ne'
    omega⟩

/-- Periodic lift of a torus configuration, translated by `x`: the link `e` of `ℤ⁴` reads the
torus link at `x + (e.site mod n)`. -/
def torusLift (n : ℕ) [NeZero n] (x : TorusSite n) (ω : TorusLink n → SU2Mat) :
    Link4D → SU2Mat :=
  fun e => ω ⟨fun μ => x μ + intToFin n (e.site μ), e.dir⟩

/-- The translation-invariant torus action generated by a local density `h`:
`H_n(ω) = Σ_x h(τ_x ω)`. Same density on every torus side, so `H_n` and `H_{2n}` are the
same local theory. -/
def effAction (h : LocalObs4D) (n : ℕ) [NeZero n] (ω : TorusLink n → SU2Mat) : ℝ :=
  ∑ x : TorusSite n, h.toFun (torusLift n x ω)

/-- Partition function of the effective theory on the torus of side `n`
(product Haar, weight `exp(H_n)`). -/
def effZ (h : LocalObs4D) (n : ℕ) [NeZero n] : ℝ :=
  fvGibbsZ (E := TorusLink n) (effAction h n)

/-- Cube deficit of the effective theory: `16 log Z_h(n) - log Z_h(2n)`. -/
def effDeficit (h : LocalObs4D) (n : ℕ) [NeZero n] [NeZero (2 * n)] : ℝ :=
  16 * Real.log (effZ h n) - Real.log (effZ h (2 * n))

/-- Single-link oscillation of a local density. It is finite for every `LocalObs4D`, since `h`
is continuous in finitely many `SU(2)` coordinates. -/
def linkOsc (h : LocalObs4D) (e : Link4D) : ℝ :=
  ⨆ (ω : Link4D → SU2Mat) (u : SU2Mat) (v : SU2Mat),
    |h.toFun (Function.update ω e u) - h.toFun (Function.update ω e v)|

/-- Dobrushin norm of a local density: `|supp h| · Σ_{e ∈ supp h} osc_e(h)`. It bounds twice
the Dobrushin row sum of the torus action `H_n`. -/
def dobrushinNorm (h : LocalObs4D) : ℝ :=
  (h.supp.card : ℝ) * ∑ e ∈ h.supp, linkOsc h e

/-- Range condition: the support of `h` lies in the box `[-r, r]^4` of base sites. -/
def SuppInBox (h : LocalObs4D) (r : ℕ) : Prop :=
  ∀ e ∈ h.supp, ∀ μ, |e.site μ| ≤ (r : ℤ)

/-- Representation of the bare cube partition function at lattice side `L` by the effective
theory at coarse side `n`, up to the extensive vacuum term `c·n^4` and error `ε` in `log Z`. -/
def Represents (L : ℕ) (β : ℝ) (h : LocalObs4D) (n : ℕ) [NeZero n] (c ε : ℝ) : Prop :=
  |Real.log (partition (cube L) β) - c * (n : ℝ) ^ 4 - Real.log (effZ h n)| ≤ ε

/-- **UV claim (open).** Eventually along the run there are a block factor `M ≥ 1`, an effective
local density `h` of range `≤ r`, and a vacuum-energy density `c`, such that
(i) the endpoint scale `a_N·M·n` lies in the physical window `[Llo, Lhi]`;
(ii) `h` is in the Dobrushin regime `dobrushinNorm h ≤ θ`;
(iii) the bare cubes of side `M·n` and `M·2n` are represented by `h` on the coarse tori of
sides `n` and `2n`, with the same `c` and error `ε` in `log Z`.

This is what a Bałaban-type RG chain would have to deliver, run through the crossover to
strong effective coupling. Open; see the module docstring. -/
def UVClaim (R : Run) (r : ℕ) (θ ε Llo Lhi : ℝ) (n : ℕ) [NeZero n] [NeZero (2 * n)] : Prop :=
  ∀ᶠ N in atTop, ∃ (M : ℕ) (h : LocalObs4D) (c : ℝ),
    1 ≤ M ∧ SuppInBox h r ∧ dobrushinNorm h ≤ θ ∧
    Llo ≤ R.a N * ((M * n : ℕ) : ℝ) ∧ R.a N * ((M * n : ℕ) : ℝ) ≤ Lhi ∧
    Represents (M * n) (R.β N) h n c ε ∧ Represents (M * (2 * n)) (R.β N) h (2 * n) c ε

/-- **IR claim.** Proved for `θ < 2` and `n ≥ n₀(r, θ, δ)` in
`NovemberBridge.IRClaimGeneral.irClaim_eventually`; open for `θ ≥ 2`. Every local density of range `≤ r` in the Dobrushin regime
`dobrushinNorm h ≤ θ` has effective cube deficit at most `1/200 - δ` at coarse side `n`.
It generalizes `DobrushinCubeSeed.cubeDeficit_le_dobrushin` from the Wilson density to all
finite-range densities. Expected provable for `θ < 2` and `n` large in terms of `r, θ, δ`;
open for larger `θ`. The restriction to large `n` is needed by the statement: for the range-1
ring density with `dobrushinNorm ≤ 1.999` the deficit is about `0.062` at `n = 4` and `0.0075` at
`n = 5` (exact character formula, numerical; Lean reduction `SmallTorus.not_irClaim_of_target`
in `NovemberBridge.SmallTorusExclusions`, conditional on the open numerical target). -/
def IRClaim (r : ℕ) (θ δ : ℝ) (n : ℕ) [NeZero n] [NeZero (2 * n)] : Prop :=
  ∀ h : LocalObs4D, SuppInBox h r → dobrushinNorm h ≤ θ → effDeficit h n ≤ 1/200 - δ

/-- The two chains close at the common endpoint: both claims at the same `(r, θ, n)`, with the
UV representation error absorbed by the IR margin. -/
def TwoChainClosure (R : Run) : Prop :=
  ∃ (r n : ℕ) (_ : NeZero n) (_ : NeZero (2 * n)) (θ ε δ Llo Lhi : ℝ),
    2 ≤ n ∧ 17 * ε ≤ δ ∧ UVClaim R r θ ε Llo Lhi n ∧ IRClaim r θ δ n

end NovemberBridge.TwoChainEndpoint

end
