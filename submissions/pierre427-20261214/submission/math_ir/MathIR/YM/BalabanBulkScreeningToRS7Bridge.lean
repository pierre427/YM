/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.YM.BalabanBulkExteriorScreeningBridge
import MathIR.YM.SU2RS7FixedPhysicalCubeDobrushinBridge

/-!
# Balaban Bulk Screening → RS-7 Fixed-Physical-Cube Dobrushin–Shlosman Bridge (Wall 2)

This module snaps `MathIR.YM.BalabanBulkExteriorScreeningBridge.BulkInteriorScreeningContract`
(which lives on the exact `SU2WilsonMeasureAndGauge.SU2` pinned Wilson measure `condLaw5 β v`
with threshold `bulkScreeningThreshold = 1 / 24`) directly onto the fixed-physical-cube
Dobrushin–Shlosman and soft-spectrum exclusion machinery in
`MathIR.YM.SU2RS7FixedPhysicalCubeDobrushinBridge`:

- `RS7ScopeManifest`
- `InteriorScreeningHypothesis` & `interior_screening_discharges_ds`
- `AveragedScreeningHypothesis` & `averaged_screening_discharges_ds`
- `ds_coarse_decay_to_physical_exp_decay`
- `rs7_fixed_physical_cube_audit_chain` (and `cube_ds_uniform_decay_excludes_soft_spectrum`)

## What this module establishes

- Any `BulkInteriorScreeningContract d s N β v q r` with `0 < H.c_scr` automatically satisfies
  `24 * H.c_scr < 1` and constructs a typed `RS7ScopeManifest` for any physical cube side `ℓ > 0`,
  lattice side `L ≥ 2`, and dissipation shift `s_dissip > 0`.
- When coupled with either pointwise `InteriorScreeningHypothesis L infl_core H.c_scr` or the
  strictly weaker `AveragedScreeningHypothesis infl_core H.c_scr`, it discharges
  `DobrushinShlosmanCondition infl_core (24 * H.c_scr)` uniformly in `L ≥ 2`.
- Via `ds_coarse_decay_to_physical_exp_decay`, coarse-lattice correlation decay at rate
  `24 * H.c_scr < 1` yields strictly positive physical mass `dsPhysicalMass (24 * H.c_scr) ℓ > 0`
  and exponential decay in physical distance `d_phys`.
- Via `rs7_fixed_physical_cube_audit_chain`, combining `H` (`0 < H.c_scr < 1/24`),
  `InteriorScreeningHypothesis`, and the separate late-translate dissipation bound `hlate` yields
  `DobrushinShlosmanCondition`, positive `dsPhysicalMass`, zero spectral weight on
  `(0, dsPhysicalMass)`, exponential Euclidean correlator decay for all `τ ≥ 0`, and the
  separated two-block covariance bound on `condLaw5 β v`.

## `what_it_does_not_establish` (Gate-C Honesty)

- This module is **strictly conditional**: it does **not** prove unconditionally that
  `BulkInteriorScreeningContract`, `InteriorScreeningHypothesis`, `AveragedScreeningHypothesis`, or
  `hlate` hold for 4D `SU(2)` Wilson lattice gauge theory across `β ∈ [1.5, 15]`.
- In particular, `hscreen` (boundary-to-core interior screening at rate `c_scr / L^3` with
  `c_scr < 1 / 24`) and `hlate` (uniform late-translate relative dissipation) remain separate
  explicit hypotheses, and this module does not derive `hlate` from `hscreen` or establish an
  unconditional continuum Yang–Mills mass gap.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace MathIR.YM.BalabanBulkScreeningToRS7Bridge

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanBulkExteriorScreeningBridge
open MathIR.YM.SU2RS7FixedPhysicalCubeDobrushin
open MathIR.YM.WilsonLateTranslateSpectralExclusion

/-- Any `BulkInteriorScreeningContract` obeys the strict RS-7 Dobrushin–Shlosman threshold
`24 * H.c_scr < 1`. -/
theorem BulkInteriorScreeningContract.twentyfour_mul_lt_one
    {d s N : ℕ} [NeZero s] [NeZero N] {β : ℝ} {v : Block d N × Fin d → SU2} {q r : Block d N}
    (H : BulkInteriorScreeningContract d s N β v q r) :
    24 * H.c_scr < 1 := by
  have hlt : H.c_scr < 1 / 24 := H.hc_lt
  linarith

/-- Construct an `RS7ScopeManifest` directly from a `BulkInteriorScreeningContract` with
`0 < H.c_scr`, physical cube side `ℓ > 0`, lattice side `L ≥ 2`, and dissipation shift
`s_dissip > 0`. -/
def BulkInteriorScreeningContract.toRS7ScopeManifest
    {d s N : ℕ} [NeZero s] [NeZero N] {β : ℝ} {v : Block d N × Fin d → SU2} {q r : Block d N}
    (H : BulkInteriorScreeningContract d s N β v q r) (hc_pos : 0 < H.c_scr)
    {ℓ s_dissip : ℝ} (hℓ : 0 < ℓ) (hs_dissip : 0 < s_dissip)
    {L : ℕ} (hL : 2 ≤ L) : RS7ScopeManifest where
  physSide := ℓ
  physSide_pos := hℓ
  latticeSide := L
  latticeSide_ge_two := hL
  screeningConst := H.c_scr
  screeningConst_pos := hc_pos
  screening_lt_threshold := BulkInteriorScreeningContract.twentyfour_mul_lt_one H
  dissipShift := s_dissip
  dissipShift_pos := hs_dissip

/-- Pointwise interior screening `InteriorScreeningHypothesis L infl_core H.c_scr` together with a
`BulkInteriorScreeningContract` discharges `DobrushinShlosmanCondition infl_core (24 * H.c_scr)`
uniformly in `L ≥ 1`. -/
theorem bulkContract_discharges_rs7_ds_of_pointwise
    {d s N : ℕ} [NeZero s] [NeZero N] {β : ℝ} {v : Block d N × Fin d → SU2} {q r : Block d N}
    (H : BulkInteriorScreeningContract d s N β v q r)
    {L : ℕ} (hL : 1 ≤ L) (infl_core : CubeBoundaryPlaq L → ℝ)
    (hscreen : InteriorScreeningHypothesis L infl_core H.c_scr) :
    DobrushinShlosmanCondition infl_core (24 * H.c_scr) :=
  interior_screening_discharges_ds hL hscreen le_rfl
    (BulkInteriorScreeningContract.twentyfour_mul_lt_one H)

/-- Strictly weaker averaged boundary screening `AveragedScreeningHypothesis infl_core H.c_scr`
together with a `BulkInteriorScreeningContract` already discharges
`DobrushinShlosmanCondition infl_core (24 * H.c_scr)` uniformly in `L ≥ 1`. -/
theorem bulkContract_discharges_rs7_ds_of_averaged
    {d s N : ℕ} [NeZero s] [NeZero N] {β : ℝ} {v : Block d N × Fin d → SU2} {q r : Block d N}
    (H : BulkInteriorScreeningContract d s N β v q r)
    {L : ℕ} (hL : 1 ≤ L) (infl_core : CubeBoundaryPlaq L → ℝ)
    (havg : AveragedScreeningHypothesis infl_core H.c_scr) :
    DobrushinShlosmanCondition infl_core (24 * H.c_scr) :=
  averaged_screening_discharges_ds hL havg le_rfl
    (BulkInteriorScreeningContract.twentyfour_mul_lt_one H)

/-- Coarse-lattice correlation decay at rate `ρ = 24 * H.c_scr < 1` from a
`BulkInteriorScreeningContract` (`0 < H.c_scr`) implies strictly positive physical mass
`dsPhysicalMass (24 * H.c_scr) ℓ > 0` and exponential decay in physical distance `d_phys`. -/
theorem bulkContract_coarse_decay_to_physical_exp_decay
    {d s N : ℕ} [NeZero s] [NeZero N] {β : ℝ} {v : Block d N × Fin d → SU2} {q r : Block d N}
    (H : BulkInteriorScreeningContract d s N β v q r) (hc_pos : 0 < H.c_scr)
    {ℓ C cov d_phys : ℝ} {n : ℕ} (hℓ : 0 < ℓ) (hC : 0 ≤ C)
    (hsep : d_phys / ℓ - 1 ≤ (n : ℝ))
    (hcov : |cov| ≤ C * (24 * H.c_scr) ^ n) :
    0 < dsPhysicalMass (24 * H.c_scr) ℓ ∧
      |cov| ≤ (C / (24 * H.c_scr)) * Real.exp (-(dsPhysicalMass (24 * H.c_scr) ℓ * d_phys)) :=
  ds_coarse_decay_to_physical_exp_decay (by linarith)
    (BulkInteriorScreeningContract.twentyfour_mul_lt_one H) hℓ hC hsep hcov

/-- **End-to-End Wall 2 → RS-7 Conditional Audit Chain:**
Combines a `BulkInteriorScreeningContract` (`0 < H.c_scr < 1 / 24` on exact
`SU2WilsonMeasureAndGauge.SU2`), pointwise `InteriorScreeningHypothesis`, and the separate
late-translate relative dissipation bound `hlate` to yield:
1. `DobrushinShlosmanCondition infl_core (24 * H.c_scr)` on `Q_L`,
2. Strictly positive physical mass `0 < dsPhysicalMass (24 * H.c_scr) ℓ`,
3. Soft-spectrum exclusion `ν (Ioo 0 (dsPhysicalMass (24 * H.c_scr) ℓ)) = 0`,
4. Exponential Euclidean correlator decay for all `τ ≥ 0`, and
5. Separated two-block covariance screening `|cov(f, g)| < (1 / 24) * F * G` on `condLaw5 β v`
   for all bounded measurable block observables with `0 < F`, `0 < G`. -/
theorem bulkContract_to_rs7_audit_chain
    {d s N : ℕ} [NeZero s] [NeZero N] {β : ℝ} {v : Block d N × Fin d → SU2} {q r : Block d N}
    (H : BulkInteriorScreeningContract d s N β v q r) (hc_pos : 0 < H.c_scr)
    {ℓ s_dissip : ℝ} (hℓ : 0 < ℓ) (hs_dissip : 0 < s_dissip)
    {L : ℕ} (hL : 2 ≤ L)
    (infl_core : CubeBoundaryPlaq L → ℝ)
    (hscreen : InteriorScreeningHypothesis L infl_core H.c_scr)
    (ν : Measure ℝ) [IsFiniteMeasure ν] {b : ℝ} (hb : b < 1)
    (hlate : ∀ t : ℕ,
      lowFreqDissip ν s_dissip (dsPhysicalMass (24 * H.c_scr) ℓ) t ≤
        b * totalDissip ν s_dissip t) :
    DobrushinShlosmanCondition infl_core (24 * H.c_scr) ∧
    0 < dsPhysicalMass (24 * H.c_scr) ℓ ∧
    ν (Ioo (0 : ℝ) (dsPhysicalMass (24 * H.c_scr) ℓ)) = 0 ∧
    (∀ τ : ℝ, 0 ≤ τ →
      (∫ E in Ici (0 : ℝ), Real.exp (-(τ * E)) ∂ν) - (ν {(0 : ℝ)}).toReal ≤
        (ν (Ici (dsPhysicalMass (24 * H.c_scr) ℓ))).toReal *
          Real.exp (-(τ * dsPhysicalMass (24 * H.c_scr) ℓ))) ∧
    (∀ (f : (BL d s N q → SU2) → ℝ) (g : (BL d s N r → SU2) → ℝ),
      Measurable f → Measurable g →
      ∀ {F G : ℝ}, 0 < F → 0 < G →
      (∀ a, |f a| ≤ F) → (∀ b, |g b| ≤ G) →
      |ProbabilityTheory.covariance (fun W : Link d s N → SU2 => f (fun a => W a.1.1.1))
        (fun W => g (fun b => W b.1.1.1)) (condLaw5 β v)| < bulkScreeningThreshold * F * G) := by
  let M := BulkInteriorScreeningContract.toRS7ScopeManifest H hc_pos hℓ hs_dissip hL
  have hchain := rs7_fixed_physical_cube_audit_chain M infl_core hscreen ν hb hlate
  refine ⟨hchain.1, hchain.2.1, hchain.2.2.1, hchain.2.2.2, ?_⟩
  intro f g hf hg F G hF hG hfB hgB
  exact H.twoBlock_covariance_lt_threshold f g hf hg hF hG hfB hgB

#print axioms BulkInteriorScreeningContract.twentyfour_mul_lt_one
#print axioms bulkContract_discharges_rs7_ds_of_pointwise
#print axioms bulkContract_discharges_rs7_ds_of_averaged
#print axioms bulkContract_coarse_decay_to_physical_exp_decay
#print axioms bulkContract_to_rs7_audit_chain

end MathIR.YM.BalabanBulkScreeningToRS7Bridge
