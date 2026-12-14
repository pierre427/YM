/-
  MathIR/YM/BalabanInterface.lean
  -------------------------------
  Bałaban integration interface, 2026-12-02.  `leanprover/lean4:v4.32.0`, Mathlib.
  Report: `ym_bridge_round2/BALABAN_INTEGRATION.md`.

  Purpose: state, as explicit hypotheses, the exact form in which a (future) Bałaban-type
  ultraviolet analysis EXTENDED TO OBSERVABLES would have to deliver the hard-mode input H1 of
  `R2HardModeAssembly.canonical_ptc_of_split` / `R2Assembly.canonical_ptc_of_zeroModeFull_split`,
  and kernel-check the conversions from that form to the operator form the assembly consumes.

  Three conversions are separated, because Bałaban's published output is none of them:
  1. **Euclidean correlation form → transfer-operator form** (proved here, unconditional):
     for the actual `T_norm`, `‖T^N h‖² = ⟨h, T^{2N} h⟩` (`l2NormSq_iterate_eq_inner_iterate_two_mul`).
     Precisely: in `L²(sliceHaar)`, `⟨h, T^{2N} h⟩ = ⟨Ω, A e^{−2NaH} A Ω⟩` is the vacuum
     (infinite-time) correlation of the multiplication observable `A = h/ψ₀` (bounded, since
     `ψ₀ ≥ m_ψ > 0` on the compact slice), `Ω = ψ₀`, `T_norm = e^{−aH}`; because `h ⊥ ψ₀` it is
     the CONNECTED correlation at Euclidean time separation `2N` lattice steps.  (This reading is
     [written]; only the displayed identity is kernel-checked.)
  2. **Reference + remainder → correlation bound** (proved here, trivial algebra): a perturbative
     argument delivers the two-point function as a reference value (Gaussian / one-loop, e.g. the
     free-Maxwell hard-mode correlation) plus a remainder.  Structure `BalabanHardModeBound`
     records exactly these two fields; `BalabanHardModeBound.toH1` converts them into H1-res.
     It is a BOOKKEEPING INTERFACE, logically equivalent to H1-res (see `ofH1` / `toH1`); its
     content is only the intended split θ_ref (free reference) + δ (UV remainder).
  3. **Periodic time → vacuum** (proved here, abstract limit lemma): Bałaban's lattice is (we
     believe) a 4D periodic torus [unverified for 4D; Jaffe–Witten state periodic boundary
     conditions for his 3D work], so any correlation bound he could give is a periodic (thermal)
     one at finite time period `M`.  `vacuum_bound_of_periodic` passes a bound that holds for all large
     `M` to the vacuum two-point function, given convergence (a hypothesis here).
  Finally `BalabanHardModeFamily` packages (2) over a family of lattice spacings with constants
  independent of `a`, on the box `L a = ⌈ℓ/a⌉₊` (enforced; the coupling trajectory `β a` is
  intended but NOT enforced), and `uniform_target_of_balabanFamily` composes it with H2 and the split
  hypothesis into the fixed-box one-step target `1 − c a`, with `c` independent of `a`.

  classification: interface_definition + derived_lemma.  Classical.
  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - Nothing here is a theorem of Bałaban.  Bałaban's published 4D results are finite-volume
    ultraviolet stability (bounds on the partition function / control of effective actions,
    uniform in the lattice spacing).  They contain no bound on correlation functions of
    observables, so they do NOT supply the `remainder` field of `BalabanHardModeBound`; that
    extension (sources / observables in the effective densities) is the missing conversion.
  - The `refCorr` functional is arbitrary here: no Gaussian (free Maxwell) hard-mode
    correlation of the Wilson lattice is constructed, and no linearisation map from bounded
    gauge-invariant observables to Gaussian observables is defined.
  - The convergence periodic → vacuum is a hypothesis of `vacuum_bound_of_periodic`, and no
    periodic (trace) correlation of the canonical objects is used.
  - H2 (zero modes), the split hypothesis, ℓ-uniformity, the continuum limit and the mass gap
    are untouched; H2 and the split remain hypotheses of `uniform_target_of_balabanFamily`.
-/
import MathIR.YM.R2Assembly

set_option maxHeartbeats 400000
set_option autoImplicit false

namespace MathIR.YM.BalabanInterface

open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.BridgeOneFixedBoxTransfer
open MathIR.YM.BridgeOneSoftModes
open MathIR.YM.BridgeOneCentreEvenInvariance
open MathIR.YM.R2ZeroModeCoordinate
open MathIR.YM.R2ZeroModeH2
open MathIR.YM.R2HardModeAssembly
open MathIR.YM.R2Assembly
open Filter Topology

noncomputable section

/-! ## 1. Correlation form ⇔ operator form (actual `T_norm`, any slice, any β) -/

section Corr

variable {S : SpatialSlice} {β : ℝ}

/-- Iterated self-adjointness of the actual normalised transfer operator. -/
theorem l2Inner_iterate_left (E : PrincipalEigenpair S β) (n : ℕ)
    (f g : BoundedMeasurableObs (SpatialConfig S)) :
    l2Inner (sliceHaar S) ((transferOpNorm E)^[n] f) g =
      l2Inner (sliceHaar S) f ((transferOpNorm E)^[n] g) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, ← transferOpNorm_selfAdjoint E f,
      ← Function.iterate_succ_apply' (transferOpNorm E) n g]

/-- **Correlation form of the N-step norm.**  `‖T^N h‖² = ⟨h, T^{2N} h⟩` in `L²(sliceHaar)`.
Reading [written]: with `Ω = ψ₀`, `T_norm = e^{−aH}` and the bounded multiplication observable
`A = h/ψ₀` (`ψ₀ ≥ m_ψ > 0`), the right side is the vacuum correlation `⟨Ω, A e^{−2NaH} A Ω⟩`;
for `h ⊥ ψ₀` it is the connected correlation at time separation `2N` lattice steps.
Unconditional, actual objects. -/
theorem l2NormSq_iterate_eq_inner_iterate_two_mul (E : PrincipalEigenpair S β) (N : ℕ)
    (h : BoundedMeasurableObs (SpatialConfig S)) :
    l2NormSq (sliceHaar S) ((transferOpNorm E)^[N] h) =
      l2Inner (sliceHaar S) h ((transferOpNorm E)^[2 * N] h) := by
  rw [← l2Inner_self_eq_l2NormSq, l2Inner_iterate_left, two_mul, Function.iterate_add_apply]

end Corr

/-! ## 2. Periodic time → vacuum (abstract limit lemma) -/

/-- **Thermal-to-vacuum passage of a correlation bound.**  If periodic (finite time period `M`)
correlations `perCorr M` converge to the vacuum correlation `vacCorr` as `M → ∞`, and satisfy
`perCorr M ≤ θ·n` for all large `M`, then `vacCorr ≤ θ·n`.  Abstract: `perCorr`, `vacCorr`, `n`
are numbers; the convergence is the hypothesis a Bałaban-torus statement would have to be
paired with (at fixed `a` it follows from a finite-volume gap, but that is not used here). -/
theorem vacuum_bound_of_periodic (perCorr : ℕ → ℝ) (vacCorr θ n : ℝ)
    (hconv : Tendsto perCorr atTop (𝓝 vacCorr))
    (hper : ∀ᶠ M in atTop, perCorr M ≤ θ * n) :
    vacCorr ≤ θ * n :=
  le_of_tendsto hconv hper

/-! ## 3. The Bałaban-shaped hard-mode input on one box -/

section Box

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Obs" => BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))
local notation "μL" => sliceHaar (spatialTorus3D L)

/-- **The hard-mode input in the form a UV analysis with observables would deliver.**
On a set `Hard` of hard vectors and at `N = ⌈τ/a⌉₊` steps: a reference two-point functional
`refCorr` (intended: Gaussian / one-loop, e.g. free-Maxwell hard-mode correlation at physical
time `2τ`, bounded by `θ_ref`) and a remainder bound `δ` on the difference between the actual
vacuum two-point function `⟨h, T^{2N} h⟩` and the reference.  The intended reading is that
`θ_ref` comes from the free theory and `δ` from ultraviolet control (Bałaban-type) extended to
observables; neither is supplied here.

Bookkeeping interface, logically equivalent to H1-res (see `ofH1` / `toH1`); its content is
only the intended split θ_ref (free reference) + δ (UV remainder). -/
structure BalabanHardModeBound (E : PrincipalEigenpair (spatialTorus3D L) β) (Hard : Set Obs)
    (τ a : ℝ) where
  θ_ref : ℝ
  δ : ℝ
  refCorr : Obs → ℝ
  ref_bound : ∀ h ∈ Hard, refCorr h ≤ θ_ref * l2NormSq μL h
  remainder : ∀ h ∈ Hard,
    |l2Inner μL h ((transferOpNorm E)^[2 * ⌈τ / a⌉₊] h) - refCorr h| ≤ δ * l2NormSq μL h

/-- **Bałaban-shaped input ⇒ H1-res** in exactly the form of the `hH1` hypothesis of
`canonical_ptc_of_split` / `canonical_ptc_of_zeroModeFull_split`, with `θ₁ = θ_ref + δ`. -/
theorem BalabanHardModeBound.toH1 {E : PrincipalEigenpair (spatialTorus3D L) β} {Hard : Set Obs}
    {τ a : ℝ} (B : BalabanHardModeBound E Hard τ a) :
    ∀ h ∈ Hard, l2NormSq μL ((transferOpNorm E)^[⌈τ / a⌉₊] h) ≤
      (B.θ_ref + B.δ) * l2NormSq μL h := by
  intro h hh
  rw [l2NormSq_iterate_eq_inner_iterate_two_mul]
  have h1 := B.ref_bound h hh
  have h2 := (abs_le.1 (B.remainder h hh)).2
  linarith

/-- **Necessity of the interface.**  H1-res itself (any `θ₁`) gives a `BalabanHardModeBound`
with zero reference and `δ = θ₁`; so the structure asks nothing beyond H1-res.  Its content is
the intended split `θ_ref` (free) + `δ` (UV remainder). -/
def BalabanHardModeBound.ofH1 {E : PrincipalEigenpair (spatialTorus3D L) β} {Hard : Set Obs}
    {τ a θ₁ : ℝ}
    (hH1 : ∀ h ∈ Hard, l2NormSq μL ((transferOpNorm E)^[⌈τ / a⌉₊] h) ≤ θ₁ * l2NormSq μL h) :
    BalabanHardModeBound E Hard τ a where
  θ_ref := 0
  δ := θ₁
  refCorr := fun _ => 0
  ref_bound := fun h _ => by simp
  remainder := fun h hh => by
    rw [sub_zero, ← l2NormSq_iterate_eq_inner_iterate_two_mul]
    rw [abs_of_nonneg (l2NormSq_nonneg _ _)]
    exact hH1 h hh

end Box

/-! ## 4. Uniformity in the lattice spacing: the family form -/

/-- **An `a`-family of Bałaban-shaped hard-mode inputs on the fixed physical box of side `ℓ`.**
For every lattice spacing `a ∈ (0, a₀]`: a spatial size `L a` with `L a = ⌈ℓ/a⌉₊` ENFORCED by
the field `hL`, a coupling `β a` (intended the asymptotic-freedom trajectory; NOT enforced —
`β` is unconstrained), the canonical eigenpair, and a
`BalabanHardModeBound` on the concrete hard space `hardSpace (E a) n α` at physical time `τ`
whose constants are bounded by `θ_ref`, `δ` INDEPENDENTLY OF `a`.  The uniformity in `a` is
exactly what ultraviolet control is for; the smearing parameters `n a`, `α` of the zero-mode
coordinate may depend on `a`. -/
structure BalabanHardModeFamily (ℓ τ a₀ θ_ref δ α : ℝ) where
  L : ℝ → ℕ
  hL : ∀ a, L a = ⌈ℓ / a⌉₊
  instL : ∀ a, NeZero (L a)
  β : ℝ → ℝ
  E : ∀ a, @PrincipalEigenpair (spatialTorus3D (L a)) (β a)
  n : ℝ → ℕ
  bound : ∀ a, 0 < a → a ≤ a₀ →
    letI := instL a
    ∃ B : BalabanHardModeBound (E a) (hardSpace (E a) (n a) α) τ a,
      B.θ_ref ≤ θ_ref ∧ B.δ ≤ δ

/-- **Fixed-box target, uniformly in `a`, from the family interface + H2 + split.**
If the hard-mode family holds with `θ_ref + δ = θ₁`, and for every `a ∈ (0,a₀]` the zero-mode
H2-res holds with the same `θ₀` and the split hypothesis holds, and `θ₀ + θ₁ ≤ θ²`, then for every
such `a`: `‖T_norm f‖² ≤ (1 − c a)²‖f‖²` on `W`, with `c = (1−θ)/(τ+a₀)` independent of `a`. -/
theorem uniform_target_of_balabanFamily {ℓ τ a₀ θ θ₀ θ_ref δ α : ℝ}
    (F : BalabanHardModeFamily ℓ τ a₀ θ_ref δ α)
    (hτ : 0 < τ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθ₀ : 0 ≤ θ₀) (hθ₁ : 0 ≤ θ_ref + δ)
    (hsum : θ₀ + (θ_ref + δ) ≤ θ ^ 2)
    (hH2 : ∀ a, 0 < a → a ≤ a₀ →
      letI := F.instL a
      ZeroModeH2 (F.E a) (zeroModeCoordFull (F.L a) (F.n a) α) τ a θ₀)
    (hsplit : ∀ a, 0 < a → a ≤ a₀ →
      letI := F.instL a
      ∀ f ∈ centreSector (F.E a),
        ∃ g ∈ softSpace (F.E a) (F.n a) α, ∃ h ∈ hardSpace (F.E a) (F.n a) α, f = g + h) :
    ∀ a, 0 < a → a ≤ a₀ →
      letI := F.instL a
      ∀ f ∈ centreSector (F.E a),
        l2NormSq (sliceHaar (spatialTorus3D (F.L a))) (transferOpNorm (F.E a) f) ≤
          (1 - (1 - θ) / (τ + a₀) * a) ^ 2 *
            l2NormSq (sliceHaar (spatialTorus3D (F.L a))) f := by
  intro a ha haa
  letI := F.instL a
  obtain ⟨B, hBr, hBd⟩ := F.bound a ha haa
  have hH1 : ∀ h ∈ hardSpace (F.E a) (F.n a) α,
      l2NormSq (sliceHaar (spatialTorus3D (F.L a)))
          ((transferOpNorm (F.E a))^[⌈τ / a⌉₊] h) ≤
        (θ_ref + δ) * l2NormSq (sliceHaar (spatialTorus3D (F.L a))) h := by
    intro h hh
    refine le_trans (B.toH1 h hh) ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (l2NormSq_nonneg _ _)
  exact canonical_ptc_of_zeroModeFull_split (F.E a) (F.n a) α hτ ha haa hθ0 hθ1 hθ₀ hθ₁ hsum
    (hsplit a ha haa) (hH2 a ha haa) hH1

end

/-! ## Axiom audit -/

#print axioms l2Inner_iterate_left
#print axioms l2NormSq_iterate_eq_inner_iterate_two_mul
#print axioms vacuum_bound_of_periodic
#print axioms BalabanHardModeBound.toH1
#print axioms BalabanHardModeBound.ofH1
#print axioms uniform_target_of_balabanFamily

end MathIR.YM.BalabanInterface
