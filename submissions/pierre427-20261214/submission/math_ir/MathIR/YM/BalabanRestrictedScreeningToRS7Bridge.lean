/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.YM.BalabanBlockRestrictedExteriorSensitivity
import MathIR.YM.BalabanExteriorCovarianceCoupling
import MathIR.YM.BalabanBulkExteriorScreeningBridge
import MathIR.YM.BalabanBulkScreeningToRS7Bridge

/-!
# Restricted Exterior Sensitivity & Profile-Transport → RS-7 Bridge (Wall 2, Round 4)

This module snaps the restricted touching-exterior sensitivity and profile-transport covariance
estimates on exact `SU2WilsonMeasureAndGauge.SU2` directly into our Round 2–3 Wall 2 → RS-7
screening chain:

1. `MathIR.YM.BalabanBlockRestrictedExteriorSensitivity`
   (`abs_integral_specKV_sub_le_of_touching_with_tail_budget`, `identityFillingResponseRadius`),
2. `MathIR.YM.BalabanExteriorCovarianceCoupling`
   (`touchingExterior_marginal_bad_le_etaCol`,
    `abs_condLaw5_block_covariance_le_profile_transport_add_etaCol`),
3. `MathIR.YM.BalabanBulkExteriorScreeningBridge`
   (`BulkInteriorScreeningContract`, `bulkScreeningThreshold`, `abs_halfTr_le_one`,
    `measurable_blockPlaqHalfTr`),
4. `MathIR.YM.BalabanBulkScreeningToRS7Bridge` (`bulkContract_to_rs7_audit_chain`).

## What this module establishes

- **`abs_specKV_plaqHalfTr_sub_le_of_touching_with_tail_budget`:**
  Specializes `abs_integral_specKV_sub_le_of_touching_with_tail_budget` to the gauge-invariant
  block-plaquette half-trace observable `a ↦ SU2.halfTr (plaqT (mergeV (fun _ => 1) q a e₀) x μ ν)`
  (`|f| ≤ 1`), yielding an explicit response bound with prescribed tail budget `4 * exp(-t)`.
- **`separated_twoBlock_covariance_le_profile_transport_add_etaCol`:**
  Packages `abs_condLaw5_block_covariance_le_profile_transport_add_etaCol` together with the
  Stage-10 touching-marginal failure bound `touchingExterior_marginal_bad_le_etaCol` on exact
  `SU2WilsonMeasureAndGauge.SU2` for any separated blocks `¬ InCollar q r`.
- **`bulkInteriorScreeningContract_of_bare_exterior_mix`:**
  Isolates the exact bare-measure touching-exterior mixing bound (`0 ≤ c_scr < 1 / 24`) needed
  to construct a `BulkInteriorScreeningContract d s N β v q r`.
- **`bare_exterior_mix_to_rs7_spectral_exclusion`:**
  Chains the bare-measure touching-exterior mixing bound (`0 < c_scr < 1 / 24`) together with
  pointwise `InteriorScreeningHypothesis` and the separate late-translate dissipation bound `hlate`
  directly through `bulkContract_to_rs7_audit_chain` to yield `DobrushinShlosmanCondition`,
  strictly positive `dsPhysicalMass (24 * c_scr) ℓ`, soft-spectrum exclusion
  `ν (Ioo 0 (dsPhysicalMass (24 * c_scr) ℓ)) = 0`, exponential Euclidean correlator decay, and
  separated two-block covariance `< (1 / 24) * F * G` on `condLaw5 β v`.

## `what_it_does_not_establish` (Gate-C Honesty)

- This module is **strictly conditional**: it does **not** prove unconditionally that the bare
  profile-transport + `etaCol` covariance bound drops below `1 / 24` across the intermediate
  coupling window `β ∈ [1.5, 15]`.
- As documented in `BalabanBlockRestrictedExteriorSensitivity.identityFillingResponseRadius_sqrt_beta_lower`,
  the naive restricted sensitivity radius alone does not yield a small response at displacement
  `O(1 / √β)`; certifying `c_scr < 1 / 24` at `β ∈ [1.5, 15]` requires a genuinely non-Abelian
  `SU(2)` screening / decay input.
- Furthermore, `hscreen` (`InteriorScreeningHypothesis`) and `hlate` (uniform late-translate
  relative dissipation) remain separate explicit hypotheses; this module does not establish an
  unconditional continuum 4D Yang–Mills mass gap.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace MathIR.YM.BalabanRestrictedScreeningToRS7Bridge

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage10
open MathIR.YM.BalabanStage12
open MathIR.YM.BalabanStage15SeparatedBlocks
open MathIR.YM.BalabanBlockMomentNormalization
open MathIR.YM.BalabanBlockRestrictedExteriorSensitivity
open MathIR.YM.BalabanExteriorCovarianceCoupling
open MathIR.YM.BalabanBulkExteriorScreeningBridge
open MathIR.YM.BalabanBulkScreeningToRS7Bridge
open MathIR.YM.SU2RS7FixedPhysicalCubeDobrushin
open MathIR.YM.WilsonLateTranslateSpectralExclusion

/-- **Theorem 1 (Restricted Touching-Exterior Sensitivity for Block Plaquette Half-Trace):**
Specializes `abs_integral_specKV_sub_le_of_touching_with_tail_budget` to the gauge-invariant
block-plaquette half-trace observable (`|f| ≤ 1`) under `specKV β (fun _ => 1) q`. -/
theorem abs_specKV_plaqHalfTr_sub_le_of_touching_with_tail_budget
    {d s N : ℕ} [NeZero s] [NeZero N] {β ε : ℝ} (hβ : 1 ≤ β) (hε : 0 ≤ ε)
    (q : Block d N) (e e' e₀ : EL d s N q → SU2)
    (hSmall : ∀ c : EL d s N q, TouchLink q c.1.1.1 → qd (e c) SU2.one ≤ ε)
    (hSmall' : ∀ c : EL d s N q, TouchLink q c.1.1.1 → qd (e' c) SU2.one ≤ ε)
    (E : Finset (Link d s N)) {B : ℝ} (hB : 0 ≤ B)
    (hOutside : ∀ c, qd (e c) (e' c) ≤ B)
    (hUnchanged : ∀ c : EL d s N q, c.1.1.1 ∉ E → e c = e' c)
    (x : Site d s N) (μ ν : Fin d) (t : ℝ) :
    |(∫ a, SU2.halfTr (plaqT (mergeV (fun _ => 1) q a e₀) x μ ν) ∂specKV β (fun _ => 1) q e) -
      (∫ a, SU2.halfTr (plaqT (mergeV (fun _ => 1) q a e₀) x μ ν) ∂specKV β (fun _ => 1) q e')| ≤
      64 * β * identityFillingResponseRadius d s β ε t * B * d * E.card +
        4 * Real.exp (-t) := by
  have h := abs_integral_specKV_sub_le_of_touching_with_tail_budget hβ hε q e e' hSmall hSmall'
    E hB hOutside hUnchanged
    (fun a => SU2.halfTr (plaqT (mergeV (fun _ => 1) q a e₀) x μ ν))
    (measurable_blockPlaqHalfTr (fun _ => 1) q e₀ x μ ν) 1 t (fun a => abs_halfTr_le_one _)
  simpa only [mul_one] using h

/-- **Theorem 2 (Separated Two-Block Covariance Transport + `etaCol` Touching-Marginal Bound):**
Packages `abs_condLaw5_block_covariance_le_profile_transport_add_etaCol` alongside the Stage-10
touching-marginal failure bounds `touchingExterior_marginal_bad_le_etaCol` for both separated
blocks `q` and `r` (`¬ InCollar q r`). -/
theorem separated_twoBlock_covariance_le_profile_transport_add_etaCol
    {d s N : ℕ} [NeZero s] [NeZero N]
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 1 ≤ β) (hp : 0 < p)
    (hsp : (s : ℝ) ^ 2 * p ^ 2 ≤ β)
    (q r : Block d N) (hSep : ¬ InCollar q r)
    (f : (BL d s N q → SU2) → ℝ) (g : (BL d s N r → SU2) → ℝ)
    (hf : Measurable f) (hg : Measurable g) (C D : ℝ)
    (hFC : ∀ a, |f a| ≤ C) (hGD : ∀ b, |g b| ≤ D)
    (γ : Measure ((TouchingExteriorConfig (s := s) q × TouchingExteriorConfig (s := s) r) ×
      (TouchingExteriorConfig (s := s) q × TouchingExteriorConfig (s := s) r)))
    (hγ₁ : γ.map Prod.fst = touchingExteriorJointLaw β (fun _ => 1) q r)
    (hγ₂ : γ.map Prod.snd = ((touchingExteriorJointLaw β (fun _ => 1) q r).map Prod.fst).prod
      ((touchingExteriorJointLaw β (fun _ => 1) q r).map Prod.snd)) :
    let ε := Real.sqrt (6 * ((s : ℝ) ^ 2 * p ^ 2 / β))
    let κ := Real.sqrt (6 * ((s : ℝ) ^ 2 * p ^ 2))
    let Kq := 256 * C * Real.sqrt β * d *
      identityBlockChordMomentConstant d s (Fintype.card (BL d s N q)) κ
    let Kr := 256 * D * Real.sqrt β * d *
      identityBlockChordMomentConstant d s (Fintype.card (BL d s N r)) κ
    ((condLaw5 β (fun _ => 1)).map (readTouchingExterior (s := s) q)).real
        (smallTouchingProfile q ε)ᶜ ≤ etaCol d s β p ∧
    ((condLaw5 β (fun _ => 1)).map (readTouchingExterior (s := s) r)).real
        (smallTouchingProfile r ε)ᶜ ≤ etaCol d s β p ∧
    |covariance (fun W : Link d s N → SU2 => f (fun a => W a.1.1.1))
      (fun W => g (fun b => W b.1.1.1)) (condLaw5 β (fun _ => 1))| ≤
      D * Kq * (∫ z, touchingProfileCost q z.1.1 z.2.1 ∂γ) +
      C * Kr * (∫ z, touchingProfileCost r z.1.2 z.2.2 ∂γ) + 8 * C * D * etaCol d s β p :=
  ⟨touchingExterior_marginal_bad_le_etaCol hs hd hβ hp hsp q,
   touchingExterior_marginal_bad_le_etaCol hs hd hβ hp hsp r,
   abs_condLaw5_block_covariance_le_profile_transport_add_etaCol hs hd hβ hp hsp q r hSep
     f g hf hg C D hFC hGD γ hγ₁ hγ₂⟩

/-- **Theorem 3 (Bare-Measure Touching-Exterior Mixing → `BulkInteriorScreeningContract`):**
Isolates the exact bare-measure touching-exterior mixing hypothesis (`0 ≤ c_scr < 1 / 24`) that
constructs a `BulkInteriorScreeningContract d s N β v q r`. -/
def bulkInteriorScreeningContract_of_bare_exterior_mix
    {d s N : ℕ} [NeZero s] [NeZero N]
    {β c_scr : ℝ} {v : Block d N × Fin d → SU2} {q r : Block d N}
    (hSep : ¬ InCollar q r) (hc_nn : 0 ≤ c_scr) (hc_lt : c_scr < 1 / 24)
    (hMix : ∀ U V : (Link d s N → SU2) → ℝ,
      Measurable U → Measurable V → IsTouchingExteriorTest q U → IsTouchingExteriorTest r V →
      ∀ F G : ℝ, (∀ W, |U W| ≤ F) → (∀ W, |V W| ≤ G) →
        |covariance U V (condLaw5 β v)| ≤ c_scr * F * G) :
    BulkInteriorScreeningContract d s N β v q r where
  hSep := hSep
  c_scr := c_scr
  hc_nonneg := hc_nn
  hc_lt := hc_lt
  hMix := hMix

/-- **Theorem 4 (Bare-Measure Exterior Mixing `< 1 / 24` → RS-7 DS + Soft-Spectrum Exclusion):**
Chains the bare-measure touching-exterior mixing bound (`0 < c_scr < 1 / 24`), pointwise
`InteriorScreeningHypothesis`, and the separate late-translate dissipation bound `hlate` directly
through `bulkContract_to_rs7_audit_chain`. -/
theorem bare_exterior_mix_to_rs7_spectral_exclusion
    {d s N : ℕ} [NeZero s] [NeZero N]
    {β c_scr ℓ s_dissip : ℝ} {v : Block d N × Fin d → SU2} {q r : Block d N}
    (hSep : ¬ InCollar q r) (hc_pos : 0 < c_scr) (hc_lt : c_scr < 1 / 24)
    (hMix : ∀ U V : (Link d s N → SU2) → ℝ,
      Measurable U → Measurable V → IsTouchingExteriorTest q U → IsTouchingExteriorTest r V →
      ∀ F G : ℝ, (∀ W, |U W| ≤ F) → (∀ W, |V W| ≤ G) →
        |covariance U V (condLaw5 β v)| ≤ c_scr * F * G)
    (hℓ : 0 < ℓ) (hs_dissip : 0 < s_dissip) {L : ℕ} (hL : 2 ≤ L)
    (infl_core : CubeBoundaryPlaq L → ℝ)
    (hscreen : InteriorScreeningHypothesis L infl_core c_scr)
    (ν : Measure ℝ) [IsFiniteMeasure ν] {b : ℝ} (hb : b < 1)
    (hlate : ∀ t : ℕ,
      lowFreqDissip ν s_dissip (dsPhysicalMass (24 * c_scr) ℓ) t ≤
        b * totalDissip ν s_dissip t) :
    DobrushinShlosmanCondition infl_core (24 * c_scr) ∧
    0 < dsPhysicalMass (24 * c_scr) ℓ ∧
    ν (Ioo (0 : ℝ) (dsPhysicalMass (24 * c_scr) ℓ)) = 0 ∧
    (∀ τ : ℝ, 0 ≤ τ →
      (∫ E in Ici (0 : ℝ), Real.exp (-(τ * E)) ∂ν) - (ν {(0 : ℝ)}).toReal ≤
        (ν (Ici (dsPhysicalMass (24 * c_scr) ℓ))).toReal *
          Real.exp (-(τ * dsPhysicalMass (24 * c_scr) ℓ))) ∧
    (∀ (f : (BL d s N q → SU2) → ℝ) (g : (BL d s N r → SU2) → ℝ),
      Measurable f → Measurable g →
      ∀ {F G : ℝ}, 0 < F → 0 < G →
      (∀ a, |f a| ≤ F) → (∀ b, |g b| ≤ G) →
      |covariance (fun W : Link d s N → SU2 => f (fun a => W a.1.1.1))
        (fun W => g (fun b => W b.1.1.1)) (condLaw5 β v)| < bulkScreeningThreshold * F * G) := by
  let H := bulkInteriorScreeningContract_of_bare_exterior_mix hSep hc_pos.le hc_lt hMix
  exact bulkContract_to_rs7_audit_chain H hc_pos hℓ hs_dissip hL infl_core hscreen ν hb hlate

#print axioms abs_specKV_plaqHalfTr_sub_le_of_touching_with_tail_budget
#print axioms separated_twoBlock_covariance_le_profile_transport_add_etaCol
#print axioms bare_exterior_mix_to_rs7_spectral_exclusion

end MathIR.YM.BalabanRestrictedScreeningToRS7Bridge
