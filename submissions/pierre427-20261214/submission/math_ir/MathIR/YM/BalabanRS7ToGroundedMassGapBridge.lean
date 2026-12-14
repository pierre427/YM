/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.YM.BalabanBulkScreeningToRS7Bridge
import MathIR.YM.BalabanRestrictedScreeningToRS7Bridge
import MathIR.YM.SU2AsymptoticFreedomMassScalingBridge
import MathIR.YM.GroundedMassGapTop

/-!
# RS-7 Bulk Screening & 2-Loop AF Scaling → `GroundedMassGapTop` Bridge (Wall 2 + Wall 1, Round 5)

This module snaps our Round 2–4 Wall 2 bulk-screening → RS-7 chain together with the exact
Wilson-convention (`β_W = 4 / g²`) 2-loop asymptotic-freedom spacing
`MathIR.YM.SU2AsymptoticFreedomMassScalingBridge` and the physical mass-gap target proposition
`MathIR.YM.GroundedMassGapTop.PhysicalMassGap`:

1. `MathIR.YM.BalabanBulkScreeningToRS7Bridge` (`bulkContract_to_rs7_audit_chain`,
   `BulkInteriorScreeningContract.twentyfour_mul_lt_one`),
2. `MathIR.YM.BalabanRestrictedScreeningToRS7Bridge` (`bare_exterior_mix_to_rs7_spectral_exclusion`),
3. `MathIR.YM.SU2AsymptoticFreedomMassScalingBridge` (`b0_SU2`, `b1_SU2`, `latSpacing2Loop`,
   `latSpacing2Loop_pos`, `latSpacing2Loop_tendsto_zero`),
4. `MathIR.YM.GroundedMassGapTop` (`HasTransferGap`, `PhysicalMassGap`, `ScaleTransfer`, `OneStep`,
   `Running`, `ir_transferGap`, `physicalMassGap_of_scaleTransfer`,
   `physicalMassGap_of_oneStep_running`).

## What this module establishes

- **`grounded_physicalMassGap_of_rs7_bulk_screening_and_transfer`:**
  Combines a `BulkInteriorScreeningContract` (`0 < H.c_scr < 1 / 24`) with `ScaleTransfer β_IR`
  (`0 < β_IR < 1 / 7`) and `Λ_lat > 0`, yielding simultaneously `GroundedMassGapTop.PhysicalMassGap`,
  strictly positive RS-7 physical mass `0 < dsPhysicalMass (24 * H.c_scr) ℓ`, and 2-loop AF
  continuum-limit vanishing `Tendsto (latSpacing2Loop Λ_lat) atTop (𝓝 0)` (exact Wilson
  `β_W = 4 / g²` convention).
- **`grounded_physicalMassGap_of_rs7_oneStep_running`:**
  Combines `bare_exterior_mix_to_rs7_spectral_exclusion` (`0 < c_scr < 1 / 24` + `hscreen` + `hlate`)
  with `GroundedMassGapTop.physicalMassGap_of_oneStep_running` (`OneStep R θ β_IR` +
  `Running R θ β_IR` reaching `0 < β_IR < 1 / 7`), yielding simultaneously
  `GroundedMassGapTop.PhysicalMassGap`, `DobrushinShlosmanCondition infl_core (24 * c_scr)`,
  `0 < dsPhysicalMass (24 * c_scr) ℓ`, and soft-spectrum exclusion
  `ν (Ioo 0 (dsPhysicalMass (24 * c_scr) ℓ)) = 0`.
- **`grounded_ir_transferGap_with_twoLoop_af_spacing`:**
  Unconditional strong-coupling IR leaf (`0 < β < 1 / 7`, `L ≥ 3`, `Λ_lat > 0`) pairing
  `GroundedMassGapTop.ir_transferGap` (`HasTransferGap L β (-Real.log (7 * β))`) with
  `latSpacing2Loop_pos` and `latSpacing2Loop_tendsto_zero`.
- **`rs7_screening_implies_grounded_transferGap_of_bridge`:**
  Isolates the exact single transfer-matrix comparison inequality needed to pass from an RS-7
  screening mass `dsPhysicalMass (24 * H.c_scr) ℓ > 0` to `GroundedMassGapTop.HasTransferGap`:
  if `HasTransferGap L β m` holds with `dsPhysicalMass (24 * H.c_scr) ℓ * asymptoticSpacing β ≤ m`,
  then `HasTransferGap L β (dsPhysicalMass (24 * H.c_scr) ℓ * asymptoticSpacing β)` follows
  immediately by `HasTransferGap.mono`.

## `what_it_does_not_establish` (Gate-C Honesty)

- This module is **strictly conditional** (except for the strong-coupling IR leaf
  `grounded_ir_transferGap_with_twoLoop_af_spacing` at `0 < β < 1 / 7`): it does **not** prove
  `ScaleTransfer β_IR`, `OneStep R θ β_IR`, `Running R θ β_IR`, `BulkInteriorScreeningContract`
  (`c_scr < 1 / 24` at `β ∈ [1.5, 15]`), `InteriorScreeningHypothesis`, or `hlate` unconditionally
  for 4D `SU(2)` Wilson lattice gauge theory.
- In particular, bridging `dsPhysicalMass (24 * c_scr) ℓ` on a fixed physical cube `Q_L` to the
  actual Wilson transfer-matrix gap `HasTransferGap L β (dsPhysicalMass (24 * c_scr) ℓ * asymptoticSpacing β)`
  remains an explicit open analytical obligation.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Set

namespace MathIR.YM.BalabanRS7ToGroundedMassGapBridge

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2AsymptoticFreedomMassScaling
open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage10
open MathIR.YM.BalabanStage15SeparatedBlocks
open MathIR.YM.BalabanBulkExteriorScreeningBridge
open MathIR.YM.BalabanBulkScreeningToRS7Bridge
open MathIR.YM.BalabanRestrictedScreeningToRS7Bridge
open MathIR.YM.SU2RS7FixedPhysicalCubeDobrushin
open MathIR.YM.WilsonLateTranslateSpectralExclusion
open MathIR.YM.GroundedMassGapTop

/-- **Theorem 1 (RS-7 Bulk Screening + Scale Transfer → `GroundedMassGapTop.PhysicalMassGap`):**
Combines a `BulkInteriorScreeningContract` (`0 < H.c_scr < 1 / 24`), `ScaleTransfer β_IR`
(`0 < β_IR < 1 / 7`), and 2-loop AF spacing (`Λ_lat > 0`, exact Wilson `β_W = 4 / g²`), yielding
`PhysicalMassGap`, `0 < dsPhysicalMass (24 * H.c_scr) ℓ`, and
`Tendsto (latSpacing2Loop Λ_lat) atTop (𝓝 0)`. -/
theorem grounded_physicalMassGap_of_rs7_bulk_screening_and_transfer
    {d s N : ℕ} [NeZero s] [NeZero N] {β : ℝ} {v : Block d N × Fin d → SU2} {q r : Block d N}
    (H : BulkInteriorScreeningContract d s N β v q r) (hc_pos : 0 < H.c_scr)
    {ℓ Λ_lat β_IR : ℝ} (hℓ : 0 < ℓ) (hΛ : 0 < Λ_lat)
    (hβ_IR_pos : 0 < β_IR) (hβ_IR_7 : 7 * β_IR < 1)
    (hT : ScaleTransfer β_IR) :
    PhysicalMassGap ∧
    0 < dsPhysicalMass (24 * H.c_scr) ℓ ∧
    Tendsto (latSpacing2Loop Λ_lat) atTop (𝓝 0) := by
  have h24_pos : 0 < 24 * H.c_scr := by linarith
  have h24_lt : 24 * H.c_scr < 1 := BulkInteriorScreeningContract.twentyfour_mul_lt_one H
  exact ⟨physicalMassGap_of_scaleTransfer hβ_IR_pos hβ_IR_7 hT,
    dsPhysicalMass_pos h24_pos h24_lt hℓ,
    latSpacing2Loop_tendsto_zero hΛ⟩

/-- **Theorem 2 (Bare Exterior Mixing `< 1 / 24` + One-Step Running → `PhysicalMassGap` + RS-7 Spectral Exclusion):**
Combines `bare_exterior_mix_to_rs7_spectral_exclusion` with
`GroundedMassGapTop.physicalMassGap_of_oneStep_running`. -/
theorem grounded_physicalMassGap_of_rs7_oneStep_running
    {d s N : ℕ} [NeZero s] [NeZero N]
    {β c_scr ℓ s_dissip β_IR : ℝ} {v : Block d N × Fin d → SU2} {q r : Block d N}
    (hSep : ¬ InCollar q r) (hc_pos : 0 < c_scr) (hc_lt : c_scr < 1 / 24)
    (hMix : ∀ U V : (Link d s N → SU2) → ℝ,
      Measurable U → Measurable V → IsTouchingExteriorTest q U → IsTouchingExteriorTest r V →
      ∀ F G : ℝ, (∀ W, |U W| ≤ F) → (∀ W, |V W| ≤ G) →
        |ProbabilityTheory.covariance U V (condLaw5 β v)| ≤ c_scr * F * G)
    (hℓ : 0 < ℓ) (hs_dissip : 0 < s_dissip) {L : ℕ} (hL : 2 ≤ L)
    (infl_core : CubeBoundaryPlaq L → ℝ)
    (hscreen : InteriorScreeningHypothesis L infl_core c_scr)
    (ν : Measure ℝ) [IsFiniteMeasure ν] {b : ℝ} (hb : b < 1)
    (hlate : ∀ t : ℕ,
      lowFreqDissip ν s_dissip (dsPhysicalMass (24 * c_scr) ℓ) t ≤
        b * totalDissip ν s_dissip t)
    {R θ : ℝ → ℝ} (hβ_IR_pos : 0 < β_IR) (hβ_IR_7 : 7 * β_IR < 1)
    (hO : OneStep R θ β_IR) (hR : Running R θ β_IR) :
    PhysicalMassGap ∧
    DobrushinShlosmanCondition infl_core (24 * c_scr) ∧
    0 < dsPhysicalMass (24 * c_scr) ℓ ∧
    ν (Ioo (0 : ℝ) (dsPhysicalMass (24 * c_scr) ℓ)) = 0 := by
  have hrs7 := bare_exterior_mix_to_rs7_spectral_exclusion hSep hc_pos hc_lt hMix hℓ hs_dissip hL
    infl_core hscreen ν hb hlate
  exact ⟨physicalMassGap_of_oneStep_running hβ_IR_pos hβ_IR_7 hO hR,
    hrs7.1, hrs7.2.1, hrs7.2.2.1⟩

/-- **Theorem 3 (Unconditional Strong-Coupling IR Transfer Gap + 2-Loop AF Spacing):**
Unconditional IR leaf (`0 < β < 1 / 7`, `L ≥ 3`, `Λ_lat > 0`) pairing
`GroundedMassGapTop.ir_transferGap` with `latSpacing2Loop_pos` and
`latSpacing2Loop_tendsto_zero` in the exact Wilson convention (`β_W = 4 / g²`). -/
theorem grounded_ir_transferGap_with_twoLoop_af_spacing
    {β Λ_lat : ℝ} (hβ : 0 < β) (h7 : 7 * β < 1) (hΛ : 0 < Λ_lat)
    (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    HasTransferGap L β (-Real.log (7 * β)) ∧
    0 < latSpacing2Loop Λ_lat β ∧
    Tendsto (latSpacing2Loop Λ_lat) atTop (𝓝 0) :=
  ⟨ir_transferGap hβ h7 L hL,
   latSpacing2Loop_pos hΛ hβ,
   latSpacing2Loop_tendsto_zero hΛ⟩

/-- **Theorem 4 (Exact RS-7 → `HasTransferGap` Monotonicity Handoff):**
Isolates the exact transfer-gap comparison inequality bridging an RS-7 screening mass
`dsPhysicalMass (24 * H.c_scr) ℓ > 0` to `GroundedMassGapTop.HasTransferGap`: whenever
`HasTransferGap L β m` holds with `dsPhysicalMass (24 * H.c_scr) ℓ * asymptoticSpacing β ≤ m`,
the Wilson transfer matrix obeys `HasTransferGap L β (dsPhysicalMass (24 * H.c_scr) ℓ * asymptoticSpacing β)`
with strictly positive physical gap `dsPhysicalMass (24 * H.c_scr) ℓ * asymptoticSpacing β > 0`. -/
theorem rs7_screening_implies_grounded_transferGap_of_bridge
    {d s N L : ℕ} [NeZero s] [NeZero N] [NeZero L]
    {β_blk β ℓ m : ℝ} {v : Block d N × Fin d → SU2} {q r : Block d N}
    (H : BulkInteriorScreeningContract d s N β_blk v q r) (hc_pos : 0 < H.c_scr)
    (hℓ : 0 < ℓ) (hβ : 0 < β)
    (hgap : HasTransferGap L β m)
    (hbridge : dsPhysicalMass (24 * H.c_scr) ℓ * asymptoticSpacing β ≤ m) :
    0 < dsPhysicalMass (24 * H.c_scr) ℓ * asymptoticSpacing β ∧
    HasTransferGap L β (dsPhysicalMass (24 * H.c_scr) ℓ * asymptoticSpacing β) := by
  have hm_pos : 0 < dsPhysicalMass (24 * H.c_scr) ℓ :=
    dsPhysicalMass_pos (by linarith) (BulkInteriorScreeningContract.twentyfour_mul_lt_one H) hℓ
  have ha_pos : 0 < asymptoticSpacing β := asymptoticSpacing_pos hβ
  exact ⟨mul_pos hm_pos ha_pos, hgap.mono hbridge⟩

#print axioms grounded_physicalMassGap_of_rs7_bulk_screening_and_transfer
#print axioms grounded_physicalMassGap_of_rs7_oneStep_running
#print axioms grounded_ir_transferGap_with_twoLoop_af_spacing
#print axioms rs7_screening_implies_grounded_transferGap_of_bridge

end MathIR.YM.BalabanRS7ToGroundedMassGapBridge
