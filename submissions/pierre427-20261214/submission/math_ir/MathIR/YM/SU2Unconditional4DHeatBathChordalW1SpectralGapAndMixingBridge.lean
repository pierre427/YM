/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2Unconditional4DHeatBathBubleyDyerSpectralGapBridge
import MathIR.YM.SU2MeasurableHolleyStroockAndSpectralGapMixingBridge

/-!
# Wave 9 (Wall 2): Unconditional 4D `SU(2)` Heat-Bath Chordal `W₁` `L²` Spectral Gap (`1/9` All-Links, `1/7` Axial Gauge) & Exponential `χ²`/TV Mixing

Upgrades Wave 8's `SU2Unconditional4DHeatBathBubleyDyerSpectralGapBridge` in two major ways —
**doubling the unconditional 4D `SU(2)` heat-bath `L²` spectral-gap window** AND **chaining
unconditional exponential `χ²`, total-variation, and eventwise mixing**:

## What this module establishes

1. **Exact Chordal Isometry & Haar Identification between `PhysicalWilsonMeasureAndDeg6SOS.SU2`
   and `SU2WilsonMeasureAndGauge.SU2` (Section 1):**
   - `su2ToGauge` / `gaugeToSU2`: explicit quaternion-coordinate group anti-isomorphism &
     continuous bijection between `PhysicalWilsonMeasureAndDeg6SOS.SU2` (`HSU2`) and
     `SU2WilsonMeasureAndGauge.SU2` (`GSU2`), preserving chordal distance identically
     (`qd (su2ToGauge u) (su2ToGauge v) = su2HChordalDist u v`).
   - `map_su2ToGauge_haar`: proves `Measure.map su2ToGauge SU2HaarSemicirclePushforward.su2Haar =
     SU2ProductHaarWilsonMeasure.SU2Haar.su2Haar` via left-invariance uniqueness on compact `SU(2)`.

2. **Exact Single-Link Staple Factorization & Chordal `W₁` Heat-Bath Contraction (`β / 2` per
   Shared Plaquette, Section 2):**
   - `PlaqSimple p`: the 4 links of plaquette `p` are pairwise distinct (satisfied by every
     geometric plaquette on any hypercubic lattice).
   - `plaqStaple p i U` & `stapleSum P i U : HQuat`: proves that for every simple plaquette set `P`,
     `condWilsonAction P i U u = (gaugeToHQuat u).dot (stapleSum P i U)`, hence
     `condWilsonExpect su2Haar β P i U g = su2TiltedExpect β (stapleSum P i U) (g ∘ su2ToGauge)`
     identically!
   - `stapleSum_sub_norm_le`: proves by exact unit-quaternion isometry of `qd` that under a 1-link
     change at `j ≠ i`,
     `(stapleSum P i U' + (-stapleSum P i U)).norm ≤ ((sharedPlaqs P i j).card : ℝ) * qd (U' j) (U j)`.
   - `abs_heatBathOp_sub_le_chordal`: plugging directly into
     `SU2UnconditionalW1DobrushinDischarge.su2_w1_single_link_dobrushin_zero_hyp_chordal` (`β / 2`),
     proves for every bounded measurable `L`-Lipschitz `F : (Fin N → SU2) → ℝ` w.r.t. the continuous
     `L¹`-chordal metric `su2FinLatticeDist U V := ∑ k : Fin N, qd (U k) (V k)`:
       `|heatBathOp su2Haar β P i F U' - heatBathOp su2Haar β P i F U| ≤ (1 + (β / 2) * |sharedPlaqs P i j|) * L * qd (U' j) (U j)`.
   - `heatBathGlauber_chordal_bubley_dyer_lipContraction`: exact Bubley–Dyer hybrid-path induction
     proves global chordal Lipschitz contraction
     `MeasurableLipContraction (heatBathGlauberKernel su2Haar β P) su2FinLatticeDist (1 - (1 - (D_nbr / 2) * β) / N)`
     whenever every link `j` has neighbor-plaquette incidence `∑_{i ≠ j} |sharedPlaqs P i j| ≤ D_nbr`.

3. **Unconditional 4D `SU(2)` `L²` Spectral Gap (`1/9` All-Links, `1/7` Axial Gauge) & Exponential
   `χ²` / Total-Variation / Eventwise Mixing (Section 3):**
   - `unconditional_su2_heatBath_chordal_gap_and_tv_mixing`: general neighbor-incidence master theorem
     chaining Wave 7's `measurable_poincare_of_lipContraction` & `measurable_l2_contraction_of_lipContraction`
     with Wave 8's `SU2MeasurableHolleyStroockAndSpectralGapMixingBridge.measurable_chiSq_and_tv_mixing_of_l2_contraction`.
   - **`unconditional_4d_su2_heatBath_allLinks_gap_and_tv_mixing` (`D_nbr = 18`, `0 ≤ β < 1 / 9`):**
     doubles Wave 8's `1/18` window to **`0 ≤ β < 1 / 9`** on 4D all-links (`∀ i, (incidentPlaqs P i).card ≤ 6`),
     proving on `μ_W = wilsonMeasure (prodHaar (Fin N)) β P`:
     1. Exact random-scan gap `κ_N(β) = (1 - 9 * β) / N > 0`,
     2. Global `L²` Dirichlet gap `((1 - 9 * β) / N) * variance F μ_W ≤ dirichletForm K_HB μ_W F`,
     3. **Volume-uniform local heat-bath Poincaré inequality**:
        `(1 - 9 * β) * variance F μ_W ≤ ∑ i, ∫ (F - heatBathOp su2Haar β P i F)^2 ∂μ_W`,
     4. **Unconditional exponential `χ²`, `L¹`, TV, and eventwise mixing** at rate
        `(1 - (1 - 9 * β) / N)^t` for every bounded chordal-Lipschitz probability density `h`!
   - **`unconditional_4d_su2_heatBath_axial_gap_and_tv_mixing` (`D_nbr = 14`, `0 ≤ β < 1 / 7`):**
     same full suite (spectral gap `κ_N(β) = (1 - 7 * β) / N > 0`, volume-uniform local Poincaré
     constant `1 - 7 * β > 0`, and unconditional exponential `χ²`/TV/eventwise mixing at rate
     `(1 - (1 - 7 * β) / N)^t`) for ALL **`0 ≤ β < 1 / 7`** whenever every active link has neighbor
     incidence `≤ 14` (4D axial gauge)!

## `what_it_does_not_establish` (Gate-C Honesty)

- This module doubles the unconditional strong-coupling 4D `SU(2)` heat-bath `L²` spectral-gap and
  exponential TV mixing window from `|β| ≤ 1 / 18` to **`0 ≤ β < 1 / 9`** (4D all-links) and
  **`0 ≤ β < 1 / 7`** (4D axial gauge), with zero abstract `κ` hypothesis.
- Crossing 4D `U(1)`'s deconfining transition `β_c(U(1)) ≈ 1.01` into the intermediate/weak-coupling
  canyon `β ∈ [1.5, 15]` still requires genuinely non-Abelian `SU(2) ≠ U(1)` coarse-block
  contraction; single-link `W₁` Dobrushin contraction cannot by itself reach `β ≥ 1`.
- Does not close Wall 1 (multi-scale UV RG chart propagation) or construct the continuum 4D `SU(2)`
  Yang–Mills mass gap.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace MathIR.YM.SU2Unconditional4DHeatBathChordalW1SpectralGapAndMixingBridge

open MathIR.Techniques.CoarseRicciGap (IsLip)
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap
open MathIR.YM.SU2WilsonGlauberHeatBathUniformGap
open MathIR.YM.BalabanStage4Regularity (qd)
open MathIR.YM.SU2CoarseRicciPathCouplingSpectralGapBridge
open MathIR.YM.SU2Unconditional4DHeatBathBubleyDyerSpectralGapBridge
open MathIR.YM.SU2MeasurableHolleyStroockAndSpectralGapMixingBridge

-- Abbreviations for the two concrete unit-quaternion `SU(2)` types
private abbrev HQuat := MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.HQuat
private abbrev HSU2 := MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.SU2
private noncomputable abbrev hSu2Haar : Measure HSU2 := MathIR.YM.SU2HaarSemicirclePushforward.su2Haar

-- ============================================================================
-- Section 1: Exact Chordal Isometry & Haar Identification (`HSU2 ≃ₜ SU2`)
-- ============================================================================

section SU2HaarIdentification

/-- Map `HSU2` (`PhysicalWilsonMeasureAndDeg6SOS.SU2`) to `SU2` (`SU2WilsonMeasureAndGauge.SU2`). -/
def su2ToGauge (u : HSU2) : SU2 :=
  ⟨u.val.q0, u.val.q1, u.val.q2, u.val.q3, by
    have h := u.unit
    unfold MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.HQuat.normSq
      MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.HQuat.dot at h
    nlinarith⟩

/-- Inverse map `SU2 → HSU2`. -/
def gaugeToSU2 (u : SU2) : HSU2 :=
  ⟨⟨u.a0, u.a1, u.a2, u.a3⟩, by
    have h := u.norm_sq
    unfold MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.HQuat.normSq
      MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.HQuat.dot
    nlinarith⟩

/-- Embed `SU2` (`SU2WilsonMeasureAndGauge.SU2`) into `HQuat`. -/
def gaugeToHQuat (u : SU2) : HQuat :=
  ⟨u.a0, u.a1, u.a2, u.a3⟩

lemma su2ToGauge_gaugeToSU2 (u : SU2) : su2ToGauge (gaugeToSU2 u) = u := by
  cases u; rfl

lemma gaugeToSU2_su2ToGauge (u : HSU2) : gaugeToSU2 (su2ToGauge u) = u := by
  rcases u with ⟨⟨q0, q1, q2, q3⟩, h⟩; rfl

lemma gaugeToHQuat_su2ToGauge (u : HSU2) : gaugeToHQuat (su2ToGauge u) = u.val := by
  rcases u with ⟨⟨q0, q1, q2, q3⟩, h⟩; rfl

lemma su2ToGauge_mul_rev (u v : HSU2) : su2ToGauge (u * v) = su2ToGauge v * su2ToGauge u := by
  rcases u with ⟨⟨a0, a1, a2, a3⟩, ha⟩
  rcases v with ⟨⟨b0, b1, b2, b3⟩, hb⟩
  ext
  · change a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3 = b0 * a0 - b1 * a1 - b2 * a2 - b3 * a3; ring
  · change a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2 = b0 * a1 + b1 * a0 - b2 * a3 + b3 * a2; ring
  · change a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1 = b0 * a2 + b2 * a0 - b3 * a1 + b1 * a3; ring
  · change a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0 = b0 * a3 + b3 * a0 - b1 * a2 + b2 * a1; ring

lemma continuous_su2ToGauge : Continuous su2ToGauge := by
  rw [isInducing_toVec4.continuous_iff]
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact MathIR.YM.SU2HaarSemicirclePushforward.continuous_su2_coord 0
  · exact MathIR.YM.SU2HaarSemicirclePushforward.continuous_su2_coord 1
  · exact MathIR.YM.SU2HaarSemicirclePushforward.continuous_su2_coord 2
  · exact MathIR.YM.SU2HaarSemicirclePushforward.continuous_su2_coord 3

lemma measurable_su2ToGauge : Measurable su2ToGauge :=
  continuous_su2ToGauge.measurable

/-- Exact chordal isometry: `qd (su2ToGauge u) (su2ToGauge v) = su2HChordalDist u v`. -/
theorem qd_su2ToGauge (u v : HSU2) :
    qd (su2ToGauge u) (su2ToGauge v) =
      MathIR.YM.SU2UnconditionalW1DobrushinDischarge.su2HChordalDist u v := by
  unfold qd MathIR.YM.SU2UnconditionalW1DobrushinDischarge.su2HChordalDist
  unfold MathIR.YM.BalabanStage4Regularity.E4
  rw [EuclideanSpace.dist_eq]
  unfold MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.HQuat.norm
    MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.HQuat.normSq
  congr 1
  rw [Fin.sum_univ_four]
  simp only [Real.dist_eq, sq_abs, su2ToGauge]
  change (u.val.q0 - v.val.q0) ^ 2 + (u.val.q1 - v.val.q1) ^ 2 +
      (u.val.q2 - v.val.q2) ^ 2 + (u.val.q3 - v.val.q3) ^ 2 =
    (u.val.q0 + -v.val.q0) * (u.val.q0 + -v.val.q0) +
      (u.val.q1 + -v.val.q1) * (u.val.q1 + -v.val.q1) +
      (u.val.q2 + -v.val.q2) * (u.val.q2 + -v.val.q2) +
      (u.val.q3 + -v.val.q3) * (u.val.q3 + -v.val.q3)
  ring

/-- `qd u v` equals `(gaugeToHQuat u + (-gaugeToHQuat v)).norm`. -/
theorem qd_eq_hquat_norm (u v : SU2) :
    qd u v = (gaugeToHQuat u + (-gaugeToHQuat v)).norm := by
  have h := qd_su2ToGauge (gaugeToSU2 u) (gaugeToSU2 v)
  rw [su2ToGauge_gaugeToSU2, su2ToGauge_gaugeToSU2] at h
  exact h

/-- **Exact Haar Measure Identification:** pushing forward `SU2HaarSemicirclePushforward.su2Haar`
    along `su2ToGauge` yields `SU2ProductHaarWilsonMeasure.SU2Haar.su2Haar` identically! -/
theorem map_su2ToGauge_haar :
    Measure.map su2ToGauge hSu2Haar = su2Haar := by
  haveI : IsProbabilityMeasure (Measure.map su2ToGauge hSu2Haar) :=
    Measure.isProbabilityMeasure_map measurable_su2ToGauge.aemeasurable
  haveI : (Measure.map su2ToGauge hSu2Haar).IsMulLeftInvariant := by
    refine ⟨fun g => ?_⟩
    rw [Measure.map_map (continuous_const_mul g).measurable measurable_su2ToGauge]
    have hcomp : ((fun x : SU2 => g * x) ∘ su2ToGauge) =
        su2ToGauge ∘ (fun y : HSU2 => y * gaugeToSU2 g) := by
      funext y
      simp only [Function.comp_apply, su2ToGauge_mul_rev, su2ToGauge_gaugeToSU2]
    rw [hcomp, ← Measure.map_map measurable_su2ToGauge (continuous_mul_const (gaugeToSU2 g)).measurable,
      Measure.IsMulRightInvariant.map_mul_right_eq_self (gaugeToSU2 g)]
  exact eq_su2Haar_of_isProbabilityMeasure_isMulLeftInvariant (Measure.map su2ToGauge hSu2Haar)

/-- Exact integral transfer from `su2Haar` on `SU2` to `hSu2Haar` on `HSU2`. -/
theorem integral_su2Haar_eq_hSu2Haar {g : SU2 → ℝ} (hgm : Measurable g) :
    ∫ u, g u ∂su2Haar = ∫ u, g (su2ToGauge u) ∂hSu2Haar := by
  rw [← map_su2ToGauge_haar, integral_map measurable_su2ToGauge.aemeasurable hgm.aestronglyMeasurable]

end SU2HaarIdentification

-- ============================================================================
-- Section 2: Staple Factorization & Chordal `W₁` Single-Link Heat-Bath Contraction
-- ============================================================================

section ChordalW1HeatBath

variable {V : Type*} {N : ℕ} {src dst : Fin N → V}

/-- A plaquette `p` is simple if its 4 underlying links are pairwise distinct (true for every
    geometric plaquette on any hypercubic lattice). -/
def PlaqSimple (p : Plaq src dst) : Prop :=
  p.e1.link ≠ p.e2.link ∧ p.e1.link ≠ p.e3.link ∧ p.e1.link ≠ p.e4.link ∧
  p.e2.link ≠ p.e3.link ∧ p.e2.link ≠ p.e4.link ∧ p.e3.link ≠ p.e4.link

/-- Exact unit-quaternion staple of plaquette `p` at link `i` under configuration `U`,
    chosen so that `SU2.halfTr (plaqHolonomy (update U i u) p) = (gaugeToHQuat u).dot (gaugeToHQuat (plaqStaple p i U))`. -/
def plaqStaple (p : Plaq src dst) (i : Fin N) (U : Fin N → SU2) : SU2 :=
  if p.e1.link = i then
    let s := SU2.mul (p.e2.eval U) (SU2.mul (p.e3.eval U) (p.e4.eval U))
    if p.e1.dir then SU2.inv s else s
  else if p.e2.link = i then
    let s := SU2.mul (p.e3.eval U) (SU2.mul (p.e4.eval U) (p.e1.eval U))
    if p.e2.dir then SU2.inv s else s
  else if p.e3.link = i then
    let s := SU2.mul (p.e4.eval U) (SU2.mul (p.e1.eval U) (p.e2.eval U))
    if p.e3.dir then SU2.inv s else s
  else
    let s := SU2.mul (p.e1.eval U) (SU2.mul (p.e2.eval U) (p.e3.eval U))
    if p.e4.dir then SU2.inv s else s

/-- Total staple quaternion `H_i(U) = ∑_{p ∈ incidentPlaqs P i} plaqStaple p i U` in `HQuat`. -/
def stapleSum (P : Finset (Plaq src dst)) (i : Fin N) (U : Fin N → SU2) : HQuat :=
  (incidentPlaqs P i).sum (fun p => gaugeToHQuat (plaqStaple p i U))

private lemma halfTr_mul_eq_dot_inv (u s : SU2) :
    SU2.halfTr (SU2.mul u s) = (gaugeToHQuat u).dot (gaugeToHQuat (SU2.inv s)) := by
  unfold SU2.halfTr SU2.mul SU2.inv gaugeToHQuat
    MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.HQuat.dot
  ring

private lemma halfTr_inv_mul_eq_dot (u s : SU2) :
    SU2.halfTr (SU2.mul (SU2.inv u) s) = (gaugeToHQuat u).dot (gaugeToHQuat s) := by
  unfold SU2.halfTr SU2.mul SU2.inv gaugeToHQuat
    MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.HQuat.dot
  ring

private lemma eval_update_of_ne (e : OrientedLink src dst) {i : Fin N}
    (hne : e.link ≠ i) (U : Fin N → SU2) (u : SU2) :
    e.eval (Function.update U i u) = e.eval U := by
  unfold OrientedLink.eval
  rw [Function.update_of_ne hne]

private lemma eval_update_self (e : OrientedLink src dst) {i : Fin N}
    (heq : e.link = i) (U : Fin N → SU2) (u : SU2) :
    e.eval (Function.update U i u) = if e.dir then u else SU2.inv u := by
  unfold OrientedLink.eval
  rw [heq, Function.update_self]

/-- Exact linear-dot factorization of a simple plaquette holonomy at an incident link `i`. -/
theorem halfTr_plaqHolonomy_eq_dot_plaqStaple (p : Plaq src dst) (i : Fin N)
    (hsimp : PlaqSimple p) (hinc : plaqHasLink i p = true) (U : Fin N → SU2) (u : SU2) :
    SU2.halfTr (plaqHolonomy (Function.update U i u) p) =
      (gaugeToHQuat u).dot (gaugeToHQuat (plaqStaple p i U)) := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hsimp
  unfold plaqHolonomy plaqStaple
  by_cases h1 : p.e1.link = i
  · rw [if_pos h1]
    have h2 : p.e2.link ≠ i := fun h => h12 (h1.trans h.symm)
    have h3 : p.e3.link ≠ i := fun h => h13 (h1.trans h.symm)
    have h4 : p.e4.link ≠ i := fun h => h14 (h1.trans h.symm)
    rw [eval_update_self p.e1 h1, eval_update_of_ne p.e2 h2,
      eval_update_of_ne p.e3 h3, eval_update_of_ne p.e4 h4]
    cases p.e1.dir
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact halfTr_inv_mul_eq_dot u _
    · simp only [↓reduceIte]; exact halfTr_mul_eq_dot_inv u _
  · rw [if_neg h1]
    by_cases h2 : p.e2.link = i
    · rw [if_pos h2]
      have h3 : p.e3.link ≠ i := fun h => h23 (h2.trans h.symm)
      have h4 : p.e4.link ≠ i := fun h => h24 (h2.trans h.symm)
      rw [eval_update_of_ne p.e1 h1, eval_update_self p.e2 h2,
        eval_update_of_ne p.e3 h3, eval_update_of_ne p.e4 h4]
      rw [SU2.halfTr_mul_comm (p.e1.eval U), SU2.mul_assoc, SU2.mul_assoc]
      cases p.e2.dir
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact halfTr_inv_mul_eq_dot u _
      · simp only [↓reduceIte]; exact halfTr_mul_eq_dot_inv u _
    · rw [if_neg h2]
      by_cases h3 : p.e3.link = i
      · rw [if_pos h3]
        have h4 : p.e4.link ≠ i := fun h => h34 (h3.trans h.symm)
        rw [eval_update_of_ne p.e1 h1, eval_update_of_ne p.e2 h2,
          eval_update_self p.e3 h3, eval_update_of_ne p.e4 h4]
        rw [← SU2.mul_assoc (p.e1.eval U), SU2.halfTr_mul_comm (SU2.mul (p.e1.eval U) (p.e2.eval U)),
          SU2.mul_assoc]
        cases p.e3.dir
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact halfTr_inv_mul_eq_dot u _
        · simp only [↓reduceIte]; exact halfTr_mul_eq_dot_inv u _
      · rw [if_neg h3]
        have h4 : p.e4.link = i := by
          by_contra hne
          have hfalse : plaqHasLink i p = false :=
            (plaqHasLink_eq_false_iff i p).mpr ⟨h1, h2, h3, hne⟩
          rw [hfalse] at hinc
          exact Bool.false_ne_true hinc
        rw [eval_update_of_ne p.e1 h1, eval_update_of_ne p.e2 h2,
          eval_update_of_ne p.e3 h3, eval_update_self p.e4 h4]
        rw [← SU2.mul_assoc (p.e2.eval U), ← SU2.mul_assoc (p.e1.eval U),
          SU2.halfTr_mul_comm]
        cases p.e4.dir
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact halfTr_inv_mul_eq_dot u _
        · simp only [↓reduceIte]; exact halfTr_mul_eq_dot_inv u _

private lemma dot_finset_sum {α : Type*} (s : Finset α) (x : HQuat) (f : α → HQuat) :
    x.dot (s.sum f) = ∑ a ∈ s, x.dot (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change x.q0 * 0 + x.q1 * 0 + x.q2 * 0 + x.q3 * 0 = 0
    ring
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    change x.q0 * ((f a).q0 + (s'.sum f).q0) + x.q1 * ((f a).q1 + (s'.sum f).q1) +
        x.q2 * ((f a).q2 + (s'.sum f).q2) + x.q3 * ((f a).q3 + (s'.sum f).q3) =
      (x.q0 * (f a).q0 + x.q1 * (f a).q1 + x.q2 * (f a).q2 + x.q3 * (f a).q3) +
      (x.q0 * (s'.sum f).q0 + x.q1 * (s'.sum f).q1 + x.q2 * (s'.sum f).q2 + x.q3 * (s'.sum f).q3)
    ring

/-- **Exact Linear-Field Factorization of `condWilsonAction`:**
    for any simple plaquette set `P`, `condWilsonAction P i U u = (gaugeToHQuat u).dot (stapleSum P i U)`. -/
theorem condWilsonAction_eq_dot_stapleSum (P : Finset (Plaq src dst))
    (hsimp : ∀ p ∈ P, PlaqSimple p) (i : Fin N) (U : Fin N → SU2) (u : SU2) :
    condWilsonAction P i U u = (gaugeToHQuat u).dot (stapleSum P i U) := by
  unfold condWilsonAction wilsonAction stapleSum
  rw [dot_finset_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
  have hinc : plaqHasLink i p = true := (Finset.mem_filter.mp hp).2
  exact halfTr_plaqHolonomy_eq_dot_plaqStaple p i (hsimp p hpP) hinc U u

/-- **Exact Identification of `condWilsonExpect su2Haar` with `su2TiltedExpect`:**
    for every bounded measurable `g : SU2 → ℝ` and simple plaquette set `P`,
      `condWilsonExpect su2Haar β P i U g = su2TiltedExpect β (stapleSum P i U) (g ∘ su2ToGauge)`. -/
theorem condWilsonExpect_eq_su2TiltedExpect (β : ℝ) (P : Finset (Plaq src dst))
    (hsimp : ∀ p ∈ P, PlaqSimple p) (i : Fin N) (U : Fin N → SU2)
    {g : SU2 → ℝ} (hgm : Measurable g) :
    condWilsonExpect su2Haar β P i U g =
      MathIR.YM.SU2UnconditionalW1DobrushinDischarge.su2TiltedExpect β (stapleSum P i U)
        (fun u => g (su2ToGauge u)) := by
  unfold condWilsonExpect condWilsonZ condWilsonWeight
    MathIR.YM.SU2UnconditionalW1DobrushinDischarge.su2TiltedExpect
    MathIR.YM.SU2UnconditionalW1DobrushinDischarge.su2TiltedPot
    MathIR.YM.CoarseBlockHolleyStroock.gibbsExpect
    MathIR.YM.CoarseBlockHolleyStroock.gibbsZ
  have hwt_m : Measurable (fun u : SU2 => Real.exp (β * condWilsonAction P i U u)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_condWilsonAction P i U))
  rw [integral_su2Haar_eq_hSu2Haar (g := fun u => g u * Real.exp (β * condWilsonAction P i U u))
        (hgm.mul hwt_m),
      integral_su2Haar_eq_hSu2Haar (g := fun u => Real.exp (β * condWilsonAction P i U u)) hwt_m]
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [condWilsonAction_eq_dot_stapleSum P hsimp i U (su2ToGauge u), gaugeToHQuat_su2ToGauge]
    ring_nf
  · refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [condWilsonAction_eq_dot_stapleSum P hsimp i U (su2ToGauge u), gaugeToHQuat_su2ToGauge]
    ring_nf

-- Unit-quaternion isometry lemmas for `qd`
private lemma qd_mul_left (a u v : SU2) : qd (SU2.mul a u) (SU2.mul a v) = qd u v := by
  rw [qd_eq_hquat_norm, qd_eq_hquat_norm]
  unfold MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.HQuat.norm
    MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.HQuat.normSq
    MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.HQuat.dot gaugeToHQuat SU2.mul
  congr 1
  have ha : a.a0 ^ 2 + a.a1 ^ 2 + a.a2 ^ 2 + a.a3 ^ 2 = 1 := a.norm_sq
  change ((a.a0 * u.a0 - a.a1 * u.a1 - a.a2 * u.a2 - a.a3 * u.a3) +
        -(a.a0 * v.a0 - a.a1 * v.a1 - a.a2 * v.a2 - a.a3 * v.a3)) *
      ((a.a0 * u.a0 - a.a1 * u.a1 - a.a2 * u.a2 - a.a3 * u.a3) +
        -(a.a0 * v.a0 - a.a1 * v.a1 - a.a2 * v.a2 - a.a3 * v.a3)) +
      ((a.a0 * u.a1 + a.a1 * u.a0 - a.a2 * u.a3 + a.a3 * u.a2) +
        -(a.a0 * v.a1 + a.a1 * v.a0 - a.a2 * v.a3 + a.a3 * v.a2)) *
      ((a.a0 * u.a1 + a.a1 * u.a0 - a.a2 * u.a3 + a.a3 * u.a2) +
        -(a.a0 * v.a1 + a.a1 * v.a0 - a.a2 * v.a3 + a.a3 * v.a2)) +
      ((a.a0 * u.a2 + a.a2 * u.a0 - a.a3 * u.a1 + a.a1 * u.a3) +
        -(a.a0 * v.a2 + a.a2 * v.a0 - a.a3 * v.a1 + a.a1 * v.a3)) *
      ((a.a0 * u.a2 + a.a2 * u.a0 - a.a3 * u.a1 + a.a1 * u.a3) +
        -(a.a0 * v.a2 + a.a2 * v.a0 - a.a3 * v.a1 + a.a1 * v.a3)) +
      ((a.a0 * u.a3 + a.a3 * u.a0 - a.a1 * u.a2 + a.a2 * u.a1) +
        -(a.a0 * v.a3 + a.a3 * v.a0 - a.a1 * v.a2 + a.a2 * v.a1)) *
      ((a.a0 * u.a3 + a.a3 * u.a0 - a.a1 * u.a2 + a.a2 * u.a1) +
        -(a.a0 * v.a3 + a.a3 * v.a0 - a.a1 * v.a2 + a.a2 * v.a1)) =
      (u.a0 + -v.a0) * (u.a0 + -v.a0) + (u.a1 + -v.a1) * (u.a1 + -v.a1) +
      (u.a2 + -v.a2) * (u.a2 + -v.a2) + (u.a3 + -v.a3) * (u.a3 + -v.a3)
  have hring :
      ((a.a0 * u.a0 - a.a1 * u.a1 - a.a2 * u.a2 - a.a3 * u.a3) +
        -(a.a0 * v.a0 - a.a1 * v.a1 - a.a2 * v.a2 - a.a3 * v.a3)) *
      ((a.a0 * u.a0 - a.a1 * u.a1 - a.a2 * u.a2 - a.a3 * u.a3) +
        -(a.a0 * v.a0 - a.a1 * v.a1 - a.a2 * v.a2 - a.a3 * v.a3)) +
      ((a.a0 * u.a1 + a.a1 * u.a0 - a.a2 * u.a3 + a.a3 * u.a2) +
        -(a.a0 * v.a1 + a.a1 * v.a0 - a.a2 * v.a3 + a.a3 * v.a2)) *
      ((a.a0 * u.a1 + a.a1 * u.a0 - a.a2 * u.a3 + a.a3 * u.a2) +
        -(a.a0 * v.a1 + a.a1 * v.a0 - a.a2 * v.a3 + a.a3 * v.a2)) +
      ((a.a0 * u.a2 + a.a2 * u.a0 - a.a3 * u.a1 + a.a1 * u.a3) +
        -(a.a0 * v.a2 + a.a2 * v.a0 - a.a3 * v.a1 + a.a1 * v.a3)) *
      ((a.a0 * u.a2 + a.a2 * u.a0 - a.a3 * u.a1 + a.a1 * u.a3) +
        -(a.a0 * v.a2 + a.a2 * v.a0 - a.a3 * v.a1 + a.a1 * v.a3)) +
      ((a.a0 * u.a3 + a.a3 * u.a0 - a.a1 * u.a2 + a.a2 * u.a1) +
        -(a.a0 * v.a3 + a.a3 * v.a0 - a.a1 * v.a2 + a.a2 * v.a1)) *
      ((a.a0 * u.a3 + a.a3 * u.a0 - a.a1 * u.a2 + a.a2 * u.a1) +
        -(a.a0 * v.a3 + a.a3 * v.a0 - a.a1 * v.a2 + a.a2 * v.a1)) =
      (a.a0 ^ 2 + a.a1 ^ 2 + a.a2 ^ 2 + a.a3 ^ 2) *
        ((u.a0 + -v.a0) * (u.a0 + -v.a0) + (u.a1 + -v.a1) * (u.a1 + -v.a1) +
         (u.a2 + -v.a2) * (u.a2 + -v.a2) + (u.a3 + -v.a3) * (u.a3 + -v.a3)) := by ring
  rw [hring, ha, one_mul]

private lemma qd_inv (u v : SU2) : qd (SU2.inv u) (SU2.inv v) = qd u v := by
  rw [qd_eq_hquat_norm, qd_eq_hquat_norm]
  unfold MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.HQuat.norm
    MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.HQuat.normSq gaugeToHQuat SU2.inv
  congr 1
  change (u.a0 + -v.a0) * (u.a0 + -v.a0) + (-u.a1 + - -v.a1) * (-u.a1 + - -v.a1) +
      (-u.a2 + - -v.a2) * (-u.a2 + - -v.a2) + (-u.a3 + - -v.a3) * (-u.a3 + - -v.a3) =
    (u.a0 + -v.a0) * (u.a0 + -v.a0) + (u.a1 + -v.a1) * (u.a1 + -v.a1) +
      (u.a2 + -v.a2) * (u.a2 + -v.a2) + (u.a3 + -v.a3) * (u.a3 + -v.a3)
  ring

private lemma qd_mul_right (u v b : SU2) : qd (SU2.mul u b) (SU2.mul v b) = qd u v := by
  rw [← qd_inv (SU2.mul u b) (SU2.mul v b), SU2.inv_mul_rev, SU2.inv_mul_rev,
    qd_mul_left, qd_inv]

private lemma qd_eval_le (e : OrientedLink src dst) {j : Fin N}
    {U U' : Fin N → SU2} (hagree : ∀ k, k ≠ j → U' k = U k) :
    qd (e.eval U') (e.eval U) ≤ if e.link = j then qd (U' j) (U j) else 0 := by
  by_cases h : e.link = j
  · rw [if_pos h]
    unfold OrientedLink.eval
    rw [h]
    cases e.dir
    · simp only [Bool.false_eq_true, ↓reduceIte, qd_inv, le_refl]
    · simp only [↓reduceIte, le_refl]
  · rw [if_neg h]
    unfold OrientedLink.eval
    rw [hagree e.link h]
    unfold qd; simp

private lemma qd_triple_eval_le (e1 e2 e3 : OrientedLink src dst) {j : Fin N}
    (h12 : e1.link ≠ e2.link) (h13 : e1.link ≠ e3.link) (h23 : e2.link ≠ e3.link)
    {U U' : Fin N → SU2} (hagree : ∀ k, k ≠ j → U' k = U k) :
    qd (SU2.mul (e1.eval U') (SU2.mul (e2.eval U') (e3.eval U')))
       (SU2.mul (e1.eval U) (SU2.mul (e2.eval U) (e3.eval U))) ≤ qd (U' j) (U j) := by
  by_cases h1 : e1.link = j
  · have h2 : e2.link ≠ j := fun h => h12 (h1.trans h.symm)
    have h3 : e3.link ≠ j := fun h => h13 (h1.trans h.symm)
    have he2 : e2.eval U' = e2.eval U := by unfold OrientedLink.eval; rw [hagree _ h2]
    have he3 : e3.eval U' = e3.eval U := by unfold OrientedLink.eval; rw [hagree _ h3]
    rw [he2, he3, qd_mul_right]
    have := qd_eval_le e1 hagree; simpa [h1] using this
  · have he1 : e1.eval U' = e1.eval U := by unfold OrientedLink.eval; rw [hagree _ h1]
    rw [he1, qd_mul_left]
    by_cases h2 : e2.link = j
    · have h3 : e3.link ≠ j := fun h => h23 (h2.trans h.symm)
      have he3 : e3.eval U' = e3.eval U := by unfold OrientedLink.eval; rw [hagree _ h3]
      rw [he3, qd_mul_right]
      have := qd_eval_le e2 hagree; simpa [h2] using this
    · have he2 : e2.eval U' = e2.eval U := by unfold OrientedLink.eval; rw [hagree _ h2]
      rw [he2, qd_mul_left]
      by_cases h3 : e3.link = j
      · have := qd_eval_le e3 hagree; simpa [h3] using this
      · have he3 : e3.eval U' = e3.eval U := by unfold OrientedLink.eval; rw [hagree _ h3]
        rw [he3]; unfold qd; simp [dist_nonneg]

private lemma qd_plaqStaple_le (p : Plaq src dst) (i j : Fin N)
    (hsimp : PlaqSimple p) {U U' : Fin N → SU2} (hagree : ∀ k, k ≠ j → U' k = U k) :
    qd (plaqStaple p i U') (plaqStaple p i U) ≤
      if plaqHasLink j p = true then qd (U' j) (U j) else 0 := by
  by_cases hj : plaqHasLink j p = true
  · rw [if_pos hj]
    obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hsimp
    unfold plaqStaple
    split_ifs
    · rw [qd_inv]; exact qd_triple_eval_le p.e2 p.e3 p.e4 h23 h24 h34 hagree
    · exact qd_triple_eval_le p.e2 p.e3 p.e4 h23 h24 h34 hagree
    · rw [qd_inv]; exact qd_triple_eval_le p.e3 p.e4 p.e1 h34 h13.symm h14.symm hagree
    · exact qd_triple_eval_le p.e3 p.e4 p.e1 h34 h13.symm h14.symm hagree
    · rw [qd_inv]; exact qd_triple_eval_le p.e4 p.e1 p.e2 h14.symm h24.symm h12 hagree
    · exact qd_triple_eval_le p.e4 p.e1 p.e2 h14.symm h24.symm h12 hagree
    · rw [qd_inv]; exact qd_triple_eval_le p.e1 p.e2 p.e3 h12 h13 h23 hagree
    · exact qd_triple_eval_le p.e1 p.e2 p.e3 h12 h13 h23 hagree
  · rw [if_neg hj]
    have hfalse : plaqHasLink j p = false := Bool.eq_false_iff.mpr hj
    obtain ⟨hj1, hj2, hj3, hj4⟩ := (plaqHasLink_eq_false_iff j p).mp hfalse
    have he1 : p.e1.eval U' = p.e1.eval U := by unfold OrientedLink.eval; rw [hagree _ hj1]
    have he2 : p.e2.eval U' = p.e2.eval U := by unfold OrientedLink.eval; rw [hagree _ hj2]
    have he3 : p.e3.eval U' = p.e3.eval U := by unfold OrientedLink.eval; rw [hagree _ hj3]
    have he4 : p.e4.eval U' = p.e4.eval U := by unfold OrientedLink.eval; rw [hagree _ hj4]
    have hst : plaqStaple p i U' = plaqStaple p i U := by
      unfold plaqStaple; rw [he1, he2, he3, he4]
    rw [hst]; unfold qd; simp

private lemma hquat_normSq_nonneg (x : HQuat) : 0 ≤ x.normSq := by
  unfold MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.HQuat.normSq
    MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.HQuat.dot
  nlinarith [sq_nonneg x.q0, sq_nonneg x.q1, sq_nonneg x.q2, sq_nonneg x.q3]

private lemma hquat_norm_add_le (x y : HQuat) : (x + y).norm ≤ x.norm + y.norm := by
  unfold MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.HQuat.norm
  have hnn : 0 ≤ Real.sqrt x.normSq + Real.sqrt y.normSq := by positivity
  refine Real.sqrt_le_iff.mpr ⟨hnn, ?_⟩
  have hcs : x.dot y ≤ Real.sqrt x.normSq * Real.sqrt y.normSq := by
    have hsq : (x.dot y) ^ 2 ≤ x.normSq * y.normSq := by
      unfold MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.HQuat.normSq
        MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.HQuat.dot
      have hlag :
          (x.q0 * x.q0 + x.q1 * x.q1 + x.q2 * x.q2 + x.q3 * x.q3) *
          (y.q0 * y.q0 + y.q1 * y.q1 + y.q2 * y.q2 + y.q3 * y.q3) -
          (x.q0 * y.q0 + x.q1 * y.q1 + x.q2 * y.q2 + x.q3 * y.q3) ^ 2 =
          (x.q0 * y.q1 - x.q1 * y.q0) ^ 2 + (x.q0 * y.q2 - x.q2 * y.q0) ^ 2 +
          (x.q0 * y.q3 - x.q3 * y.q0) ^ 2 + (x.q1 * y.q2 - x.q2 * y.q1) ^ 2 +
          (x.q1 * y.q3 - x.q3 * y.q1) ^ 2 + (x.q2 * y.q3 - x.q3 * y.q2) ^ 2 := by ring
      have hnn6 : 0 ≤ (x.q0 * y.q1 - x.q1 * y.q0) ^ 2 + (x.q0 * y.q2 - x.q2 * y.q0) ^ 2 +
          (x.q0 * y.q3 - x.q3 * y.q0) ^ 2 + (x.q1 * y.q2 - x.q2 * y.q1) ^ 2 +
          (x.q1 * y.q3 - x.q3 * y.q1) ^ 2 + (x.q2 * y.q3 - x.q3 * y.q2) ^ 2 := by positivity
      linarith
    have h1 := Real.le_sqrt_of_sq_le hsq
    rw [Real.sqrt_mul (hquat_normSq_nonneg x)] at h1
    exact h1
  have hexp : (x + y).normSq = x.normSq + 2 * x.dot y + y.normSq := by
    unfold MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.HQuat.normSq
      MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.HQuat.dot
    change (x.q0 + y.q0) * (x.q0 + y.q0) + (x.q1 + y.q1) * (x.q1 + y.q1) +
        (x.q2 + y.q2) * (x.q2 + y.q2) + (x.q3 + y.q3) * (x.q3 + y.q3) = _
    ring
  rw [hexp, add_sq, Real.sq_sqrt (hquat_normSq_nonneg x), Real.sq_sqrt (hquat_normSq_nonneg y)]
  linarith

private lemma hquat_norm_finset_sum_le {α : Type*} (s : Finset α) (f : α → HQuat) :
    (s.sum f).norm ≤ ∑ a ∈ s, (f a).norm := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.HQuat.norm
      MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.HQuat.normSq
    change Real.sqrt (0 * 0 + 0 * 0 + 0 * 0 + 0 * 0) ≤ 0
    simp
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hquat_norm_add_le (f a) (s'.sum f)).trans (add_le_add le_rfl ih)

private lemma hquat_finset_sum_add_neg {α : Type*} (s : Finset α) (f g : α → HQuat) :
    s.sum f + (-s.sum g) = s.sum (fun a => f a + (-g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ext <;> change (0 : ℝ) + -(0 : ℝ) = 0 <;> ring
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    ext <;>
      change (_ + _) + -(_ + _) = (_ + -_) + (_ + -_) <;> ring

/-- **Exact Staple-Change Norm Bound:** under a 1-link change at `j ≠ i`,
    `(stapleSum P i U' + (-stapleSum P i U)).norm ≤ ((sharedPlaqs P i j).card : ℝ) * qd (U' j) (U j)`. -/
theorem stapleSum_sub_norm_le (P : Finset (Plaq src dst))
    (hsimp : ∀ p ∈ P, PlaqSimple p) (i j : Fin N)
    {U U' : Fin N → SU2} (hagree : ∀ k, k ≠ j → U' k = U k) :
    (stapleSum P i U' + (-stapleSum P i U)).norm ≤
      ((sharedPlaqs P i j).card : ℝ) * qd (U' j) (U j) := by
  have hdiff : stapleSum P i U' + (-stapleSum P i U) =
      (incidentPlaqs P i).sum (fun p => gaugeToHQuat (plaqStaple p i U') + (-gaugeToHQuat (plaqStaple p i U))) := by
    unfold stapleSum
    exact hquat_finset_sum_add_neg _ _ _
  rw [hdiff]
  calc
    ((incidentPlaqs P i).sum (fun p =>
        gaugeToHQuat (plaqStaple p i U') + (-gaugeToHQuat (plaqStaple p i U)))).norm
        ≤ ∑ p ∈ incidentPlaqs P i,
            (gaugeToHQuat (plaqStaple p i U') + (-gaugeToHQuat (plaqStaple p i U))).norm :=
          hquat_norm_finset_sum_le _ _
    _ = ∑ p ∈ incidentPlaqs P i, qd (plaqStaple p i U') (plaqStaple p i U) := by
          refine Finset.sum_congr rfl fun p _ => (qd_eq_hquat_norm _ _).symm
    _ ≤ ∑ p ∈ incidentPlaqs P i, if plaqHasLink j p = true then qd (U' j) (U j) else 0 := by
          refine Finset.sum_le_sum fun p hp => ?_
          exact qd_plaqStaple_le p i j (hsimp p (Finset.mem_filter.mp hp).1) hagree
    _ = ((sharedPlaqs P i j).card : ℝ) * qd (U' j) (U j) := by
          rw [← Finset.sum_filter]
          have hfilt : (incidentPlaqs P i).filter (fun p => plaqHasLink j p = true) =
              sharedPlaqs P i j := by
            ext p
            simp only [Finset.mem_filter, incidentPlaqs, sharedPlaqs, Bool.and_eq_true]
            tauto
          rw [hfilt, Finset.sum_const, nsmul_eq_mul]

/-- Continuous `L¹`-chordal metric on `Fin N → SU2`: `∑ k : Fin N, qd (U k) (V k)`. -/
noncomputable def su2FinLatticeDist (U V : Fin N → SU2) : ℝ :=
  ∑ k : Fin N, qd (U k) (V k)

lemma su2FinLatticeDist_nonneg (U V : Fin N → SU2) : 0 ≤ su2FinLatticeDist U V :=
  Finset.sum_nonneg fun _ _ => dist_nonneg

lemma su2FinLatticeDist_symm (U V : Fin N → SU2) : su2FinLatticeDist U V = su2FinLatticeDist V U :=
  Finset.sum_congr rfl fun _ _ => dist_comm _ _

lemma su2FinLatticeDist_le_diam (U V : Fin N → SU2) :
    su2FinLatticeDist U V ≤ 2 * (N : ℝ) := by
  unfold su2FinLatticeDist
  calc
    ∑ k : Fin N, qd (U k) (V k) ≤ ∑ _k : Fin N, (2 : ℝ) :=
      Finset.sum_le_sum fun k _ => qd_le_two (U k) (V k)
    _ = 2 * (N : ℝ) := by simp [mul_comm]

lemma su2FinLatticeDist_update (U : Fin N → SU2) (j : Fin N) (v : SU2) :
    su2FinLatticeDist U (Function.update U j v) = qd (U j) v := by
  unfold su2FinLatticeDist
  rw [Finset.sum_eq_single j]
  · simp [Function.update_self]
  · intro k _ hkj; simp [Function.update_of_ne hkj, qd]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **Exact Single-Link Chordal `W₁` Heat-Bath Response (`β / 2` per Shared Plaquette):**
    using `SU2UnconditionalW1DobrushinDischarge.su2_w1_single_link_dobrushin_zero_hyp_chordal`
    directly on `su2Haar`, proves for every `β ≥ 0`, simple plaquette set `P`, 1-link change at
    `j ≠ i`, and bounded measurable `L`-Lipschitz `F` w.r.t. `su2FinLatticeDist`:
      `|heatBathOp su2Haar β P i F U' - heatBathOp su2Haar β P i F U| ≤ (1 + (β / 2) * |sharedPlaqs P i j|) * L * qd (U' j) (U j)`. -/
theorem abs_heatBathOp_sub_le_chordal
    (β : ℝ) (hβ : 0 ≤ β) (P : Finset (Plaq src dst)) (hsimp : ∀ p ∈ P, PlaqSimple p)
    (i j : Fin N) (hij : i ≠ j)
    {U U' : Fin N → SU2} (hagree : ∀ k, k ≠ j → U' k = U k)
    {L : ℝ} (hL : 0 ≤ L) {F : (Fin N → SU2) → ℝ}
    (hFb : IsBoundedMeasurable F) (hF_lip : IsLip su2FinLatticeDist L F) :
    |heatBathOp su2Haar β P i F U' - heatBathOp su2Haar β P i F U| ≤
      (1 + (β / 2) * ((sharedPlaqs P i j).card : ℝ)) * L * qd (U' j) (U j) := by
  obtain ⟨hFm, M, hM⟩ := hFb
  haveI : IsProbabilityMeasure (condWilsonMeasure su2Haar β P i U) :=
    isProbabilityMeasure_condWilsonMeasure su2Haar β P i U
  set gU : SU2 → ℝ := fun u => F (Function.update U i u)
  set gV : SU2 → ℝ := fun u => F (Function.update U' i u)
  have hgU_m : Measurable gU := hFm.comp (measurable_update_link i U)
  have hgV_m : Measurable gV := hFm.comp (measurable_update_link i U')
  -- Step 1: `|E_{i, U}[gV] - E_{i, U}[gU]| ≤ L * qd (U' j) (U j)`.
  have hdiff_pt : ∀ u : SU2, |gV u - gU u| ≤ L * qd (U' j) (U j) := fun u => by
    have hupd_eq : Function.update U' i u = Function.update (Function.update U i u) j (U' j) := by
      funext k
      by_cases hkj : k = j
      · subst hkj; simp [Function.update_of_ne hij.symm, Function.update_self]
      · by_cases hki : k = i
        · subst hki; simp [Function.update_self, Function.update_of_ne hkj]
        · simp [Function.update_of_ne hkj, Function.update_of_ne hki, hagree k hkj]
    have hdist : su2FinLatticeDist (Function.update U' i u) (Function.update U i u) =
        qd (U' j) (U j) := by
      rw [su2FinLatticeDist_symm, hupd_eq, su2FinLatticeDist_update,
        Function.update_of_ne hij.symm]
      exact dist_comm _ _
    simpa [gV, gU, hdist] using hF_lip (Function.update U' i u) (Function.update U i u)
  have hstep1 : |condWilsonExpect su2Haar β P i U gV - condWilsonExpect su2Haar β P i U gU| ≤
      L * qd (U' j) (U j) := by
    rw [← integral_condWilsonMeasure_eq su2Haar β P i U gV,
        ← integral_condWilsonMeasure_eq su2Haar β P i U gU]
    have hgV_int : Integrable gV (condWilsonMeasure su2Haar β P i U) :=
      Integrable.of_bound hgV_m.aestronglyMeasurable (max M 0)
        (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact (hM _).trans (le_max_left _ _))
    have hgU_int : Integrable gU (condWilsonMeasure su2Haar β P i U) :=
      Integrable.of_bound hgU_m.aestronglyMeasurable (max M 0)
        (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact (hM _).trans (le_max_left _ _))
    rw [← integral_sub hgV_int hgU_int]
    calc
      |∫ u, (gV u - gU u) ∂(condWilsonMeasure su2Haar β P i U)|
          = ‖∫ u, (gV u - gU u) ∂(condWilsonMeasure su2Haar β P i U)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u, ‖gV u - gU u‖ ∂(condWilsonMeasure su2Haar β P i U) := norm_integral_le_integral_norm _
      _ ≤ ∫ _u, L * qd (U' j) (U j) ∂(condWilsonMeasure su2Haar β P i U) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
            (ae_of_all _ fun u => by dsimp only; rw [Real.norm_eq_abs]; exact hdiff_pt u)
      _ = L * qd (U' j) (U j) := by simp [integral_const, probReal_univ]
  -- Step 2: `|E_{i, U'}[gV] - E_{i, U}[gV]| ≤ (β / 2) * L * |sharedPlaqs P i j| * qd (U' j) (U j)`.
  have hstep2 : |condWilsonExpect su2Haar β P i U' gV - condWilsonExpect su2Haar β P i U gV| ≤
      (β / 2) * L * ((sharedPlaqs P i j).card : ℝ) * qd (U' j) (U j) := by
    rw [condWilsonExpect_eq_su2TiltedExpect β P hsimp i U' hgV_m,
        condWilsonExpect_eq_su2TiltedExpect β P hsimp i U hgV_m]
    set H : HQuat := stapleSum P i U
    set ΔS : HQuat := stapleSum P i U' + (-stapleSum P i U)
    have hHadd : H + ΔS = stapleSum P i U' := by
      dsimp [H, ΔS]
      ext <;> change _ + (_ + -_) = _ <;> ring
    rw [← hHadd]
    have hlip_h : MathIR.YM.SU2UnconditionalW1DobrushinDischarge.IsSU2HChordalLipschitz L
        (fun u => gV (su2ToGauge u)) := fun u v => by
      rw [← qd_su2ToGauge u v]
      have hupd : Function.update U' i (su2ToGauge v) =
          Function.update (Function.update U' i (su2ToGauge u)) i (su2ToGauge v) := by
        funext k; by_cases hk : k = i <;> simp [hk]
      have hdist : su2FinLatticeDist (Function.update U' i (su2ToGauge u))
          (Function.update U' i (su2ToGauge v)) = qd (su2ToGauge u) (su2ToGauge v) := by
        rw [hupd, su2FinLatticeDist_update, Function.update_self]
      simpa [gV, hdist] using hF_lip (Function.update U' i (su2ToGauge u))
        (Function.update U' i (su2ToGauge v))
    have hw1 := MathIR.YM.SU2UnconditionalW1DobrushinDischarge.su2_w1_single_link_dobrushin_zero_hyp_chordal
      H ΔS (fun u => gV (su2ToGauge u)) hβ hL
      (hgV_m.comp measurable_su2ToGauge).aestronglyMeasurable
      (fun u => hM _) hlip_h
    have hΔS : ΔS.norm ≤ ((sharedPlaqs P i j).card : ℝ) * qd (U' j) (U j) :=
      stapleSum_sub_norm_le P hsimp i j hagree
    calc
      |MathIR.YM.SU2UnconditionalW1DobrushinDischarge.su2TiltedExpect β (H + ΔS)
            (fun u => gV (su2ToGauge u)) -
          MathIR.YM.SU2UnconditionalW1DobrushinDischarge.su2TiltedExpect β H
            (fun u => gV (su2ToGauge u))|
          ≤ (β / 2) * L * ΔS.norm := hw1
      _ ≤ (β / 2) * L * (((sharedPlaqs P i j).card : ℝ) * qd (U' j) (U j)) :=
          mul_le_mul_of_nonneg_left hΔS (by positivity)
      _ = (β / 2) * L * ((sharedPlaqs P i j).card : ℝ) * qd (U' j) (U j) := by ring
  unfold heatBathOp
  calc
    |condWilsonExpect su2Haar β P i U' gV - condWilsonExpect su2Haar β P i U gU|
        = |(condWilsonExpect su2Haar β P i U' gV - condWilsonExpect su2Haar β P i U gV) +
            (condWilsonExpect su2Haar β P i U gV - condWilsonExpect su2Haar β P i U gU)| := by
          ring_nf
    _ ≤ |condWilsonExpect su2Haar β P i U' gV - condWilsonExpect su2Haar β P i U gV| +
          |condWilsonExpect su2Haar β P i U gV - condWilsonExpect su2Haar β P i U gU| :=
          abs_add_le _ _
    _ ≤ (β / 2) * L * ((sharedPlaqs P i j).card : ℝ) * qd (U' j) (U j) +
          L * qd (U' j) (U j) := add_le_add hstep2 hstep1
    _ = (1 + (β / 2) * ((sharedPlaqs P i j).card : ℝ)) * L * qd (U' j) (U j) := by ring

/-- **1-Link Chordal `W₁` Contraction for `heatBathGlauberKernel su2Haar β P`:**
    if every link `j` has neighbor-plaquette incidence `∑_{i ≠ j} |sharedPlaqs P i j| ≤ D_nbr`
    (`D_nbr = 18` for 4D all-links, `D_nbr = 14` for 4D axial gauge), then for every 1-link update
    `V = Function.update U j v`:
      `|K_HB F V - K_HB F U| ≤ (1 - (1 - (D_nbr / 2) * β) / N) * L * su2FinLatticeDist V U`. -/
theorem heatBathGlauber_oneLink_chordal_contraction [NeZero N]
    (β : ℝ) (hβ : 0 ≤ β) (P : Finset (Plaq src dst)) (hsimp : ∀ p ∈ P, PlaqSimple p)
    (D_nbr : ℕ)
    (hnbr : ∀ j : Fin N, (∑ i : Fin N, if i = j then 0 else (sharedPlaqs P i j).card) ≤ D_nbr)
    (U : Fin N → SU2) (j : Fin N) (v : SU2)
    {L : ℝ} (hL : 0 ≤ L) {F : (Fin N → SU2) → ℝ}
    (hFb : IsBoundedMeasurable F) (hF_lip : IsLip su2FinLatticeDist L F) :
    |kernelApply (heatBathGlauberKernel su2Haar β P) F (Function.update U j v) -
        kernelApply (heatBathGlauberKernel su2Haar β P) F U| ≤
      (1 - (1 - ((D_nbr : ℝ) / 2) * β) / (N : ℝ)) * L *
        su2FinLatticeDist (Function.update U j v) U := by
  have hdist : su2FinLatticeDist (Function.update U j v) U = qd v (U j) := by
    rw [su2FinLatticeDist_symm, su2FinLatticeDist_update]
    exact dist_comm _ _
  rw [hdist, kernelApply_heatBathGlauberKernel su2Haar β P hFb (Function.update U j v),
      kernelApply_heatBathGlauberKernel su2Haar β P hFb U,
      ← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [abs_of_pos (one_div_pos.mpr hNpos)]
  have hagree : ∀ k, k ≠ j → Function.update U j v k = U k := fun k hk => Function.update_of_ne hk v U
  have hterm : ∀ i : Fin N,
      |heatBathOp su2Haar β P i F (Function.update U j v) - heatBathOp su2Haar β P i F U| ≤
        (if i = j then (0 : ℝ)
         else (1 + (β / 2) * ((sharedPlaqs P i j).card : ℝ)) * L * qd v (U j)) := fun i => by
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, heatBathOp_update_self, sub_self, abs_zero]
    · rw [if_neg hij]
      have h := abs_heatBathOp_sub_le_chordal β hβ P hsimp i j hij hagree hL hFb hF_lip
      simpa [Function.update_self] using h
  have hsum_le :
      |∑ i : Fin N, (heatBathOp su2Haar β P i F (Function.update U j v) -
          heatBathOp su2Haar β P i F U)| ≤
        (((N : ℝ) - 1) + ((D_nbr : ℝ) / 2) * β) * L * qd v (U j) := by
    calc
      |∑ i : Fin N, (heatBathOp su2Haar β P i F (Function.update U j v) -
          heatBathOp su2Haar β P i F U)|
          ≤ ∑ i : Fin N, |heatBathOp su2Haar β P i F (Function.update U j v) -
              heatBathOp su2Haar β P i F U| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, (if i = j then (0 : ℝ)
              else (1 + (β / 2) * ((sharedPlaqs P i j).card : ℝ)) * L * qd v (U j)) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = ((∑ i : Fin N, (if i = j then (0 : ℝ) else 1)) +
            (β / 2) * ((∑ i : Fin N, if i = j then 0 else (sharedPlaqs P i j).card : ℕ) : ℝ)) *
            L * qd v (U j) := by
          rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hij : i = j
          · simp [hij]
          · simp only [hij, ↓reduceIte]
      _ ≤ (((N : ℝ) - 1) + (β / 2) * (D_nbr : ℝ)) * L * qd v (U j) := by
          have hcnt : (∑ i : Fin N, (if i = j then (0 : ℝ) else 1)) = (N : ℝ) - 1 := by
            have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin N))
              (fun i => if i = j then (0 : ℝ) else 1) (Finset.mem_univ j)
            have herase : ∑ i ∈ Finset.univ.erase j, (if i = j then (0 : ℝ) else 1) =
                ((Finset.univ.erase j).card : ℝ) := by
              rw [Finset.sum_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi)]
              simp
            rw [if_pos rfl, zero_add, herase, Finset.card_erase_of_mem (Finset.mem_univ j),
              Finset.card_univ, Fintype.card_fin] at hsplit
            have hN1 : 1 ≤ N := NeZero.one_le
            rw [← hsplit, Nat.cast_sub hN1, Nat.cast_one]
          rw [hcnt]
          have hD : ((∑ i : Fin N, if i = j then 0 else (sharedPlaqs P i j).card : ℕ) : ℝ) ≤
              (D_nbr : ℝ) := by exact_mod_cast hnbr j
          have hqd : 0 ≤ qd v (U j) := dist_nonneg
          gcongr
      _ = (((N : ℝ) - 1) + ((D_nbr : ℝ) / 2) * β) * L * qd v (U j) := by ring
  calc
    1 / (N : ℝ) * |∑ i : Fin N, (heatBathOp su2Haar β P i F (Function.update U j v) -
        heatBathOp su2Haar β P i F U)|
        ≤ 1 / (N : ℝ) * ((((N : ℝ) - 1) + ((D_nbr : ℝ) / 2) * β) * L * qd v (U j)) :=
          mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hNpos.le)
    _ = (1 - (1 - ((D_nbr : ℝ) / 2) * β) / (N : ℝ)) * L * qd v (U j) := by
          field_simp [hNpos.ne']
          ring

/-- **Unconditional Bubley–Dyer Global Chordal Lipschitz Contraction for `heatBathGlauberKernel`:**
    lifts 1-link chordal `W₁` contraction across the continuous `SU(2)` configuration space
    `Fin N → SU2`:
      `MeasurableLipContraction (heatBathGlauberKernel su2Haar β P) su2FinLatticeDist (1 - (1 - (D_nbr / 2) * β) / N)`. -/
theorem heatBathGlauber_chordal_bubley_dyer_lipContraction [NeZero N]
    (β : ℝ) (hβ : 0 ≤ β) (P : Finset (Plaq src dst)) (hsimp : ∀ p ∈ P, PlaqSimple p)
    (D_nbr : ℕ)
    (hnbr : ∀ j : Fin N, (∑ i : Fin N, if i = j then 0 else (sharedPlaqs P i j).card) ≤ D_nbr) :
    MeasurableLipContraction (heatBathGlauberKernel su2Haar β P) su2FinLatticeDist
      (1 - (1 - ((D_nbr : ℝ) / 2) * β) / (N : ℝ)) := by
  set r : ℝ := 1 - (1 - ((D_nbr : ℝ) / 2) * β) / (N : ℝ)
  intro L F hL hFb hF_lip U V
  let hybrid : Finset (Fin N) → (Fin N → SU2) := fun S i => if i ∈ S then V i else U i
  have hind : ∀ S : Finset (Fin N),
      |kernelApply (heatBathGlauberKernel su2Haar β P) F (hybrid S) -
          kernelApply (heatBathGlauberKernel su2Haar β P) F U| ≤
        r * L * ∑ i ∈ S, qd (U i) (V i) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h0 : hybrid ∅ = U := by funext i; simp [hybrid]
      rw [h0, sub_self, abs_zero, Finset.sum_empty, mul_zero]
    | @insert j S' hj ih =>
      have hupd : hybrid (insert j S') = Function.update (hybrid S') j (V j) := by
        funext i
        by_cases hi : i = j
        · subst hi; simp [hybrid, Function.update_self]
        · simp [hybrid, hi]
      have hone := heatBathGlauber_oneLink_chordal_contraction β hβ P hsimp D_nbr hnbr
        (hybrid S') j (V j) hL hFb hF_lip
      rw [← hupd] at hone
      have hdist_step : su2FinLatticeDist (hybrid (insert j S')) (hybrid S') = qd (U j) (V j) := by
        rw [su2FinLatticeDist_symm, hupd, su2FinLatticeDist_update]
        simp [hybrid, hj]
      rw [hdist_step] at hone
      have htri : |kernelApply (heatBathGlauberKernel su2Haar β P) F (hybrid (insert j S')) -
          kernelApply (heatBathGlauberKernel su2Haar β P) F U| ≤
          |kernelApply (heatBathGlauberKernel su2Haar β P) F (hybrid (insert j S')) -
            kernelApply (heatBathGlauberKernel su2Haar β P) F (hybrid S')| +
          |kernelApply (heatBathGlauberKernel su2Haar β P) F (hybrid S') -
            kernelApply (heatBathGlauberKernel su2Haar β P) F U| := by
        have := abs_add_le
          (kernelApply (heatBathGlauberKernel su2Haar β P) F (hybrid (insert j S')) -
            kernelApply (heatBathGlauberKernel su2Haar β P) F (hybrid S'))
          (kernelApply (heatBathGlauberKernel su2Haar β P) F (hybrid S') -
            kernelApply (heatBathGlauberKernel su2Haar β P) F U)
        simpa [sub_add_sub_cancel] using this
      rw [Finset.sum_insert hj, mul_add]
      linarith
  have hfull : hybrid Finset.univ = V := by funext i; simp [hybrid]
  have hres := hind Finset.univ
  rw [hfull, abs_sub_comm] at hres
  simpa [su2FinLatticeDist] using hres

end ChordalW1HeatBath

-- ============================================================================
-- Section 3: Unconditional 4D `SU(2)` `L²` Spectral Gap (`1/9` All-Links,
-- `1/7` Axial Gauge) & Exponential `χ²` / Total-Variation Mixing
-- ============================================================================

section UnconditionalChordalGapAndMixing

variable {V : Type*} {N : ℕ} {src dst : Fin N → V}

/-- **Master Theorem — General Neighbor-Incidence Unconditional `SU(2)` Heat-Bath Chordal `W₁`
    `L²` Spectral Gap, Volume-Uniform Local Poincaré, & Exponential `χ²`/TV/Eventwise Mixing:**
    for ANY simple plaquette set `P` with neighbor-plaquette incidence `≤ D_nbr`, ANY `β ≥ 0`
    with `((D_nbr : ℝ) / 2) * β < 1`, and ANY `N ≠ 0`, on `μ_W = wilsonMeasure (prodHaar (Fin N)) β P`:
    1. Strict random-scan spectral gap `κ_N = (1 - (D_nbr / 2) * β) / N > 0`,
    2. Global `L²` Dirichlet spectral gap `κ_N * variance F μ_W ≤ dirichletForm K_HB μ_W F`,
    3. **Volume-uniform local heat-bath Poincaré inequality** (constant `1 - (D_nbr / 2) * β > 0`
       independent of `N`!),
    4. **Unconditional exponential `χ²`, `L¹`, total-variation, and eventwise mixing** at rate
       `(1 - κ_N)^t` for EVERY bounded chordal-Lipschitz probability density `h` (`∫ h ∂μ_W = 1`)! -/
theorem unconditional_su2_heatBath_chordal_gap_and_tv_mixing [NeZero N]
    (β : ℝ) (hβ0 : 0 ≤ β) (P : Finset (Plaq src dst)) (hsimp : ∀ p ∈ P, PlaqSimple p)
    (D_nbr : ℕ)
    (hnbr : ∀ j : Fin N, (∑ i : Fin N, if i = j then 0 else (sharedPlaqs P i j).card) ≤ D_nbr)
    (hβ_lt : ((D_nbr : ℝ) / 2) * β < 1) :
    let K := heatBathGlauberKernel su2Haar β P
    let μW := wilsonMeasure (prodHaar (Fin N)) β P
    let γ : ℝ := 1 - ((D_nbr : ℝ) / 2) * β
    let κN : ℝ := γ / (N : ℝ)
    0 < κN ∧
    (∀ {L : ℝ} {F : (Fin N → SU2) → ℝ}, 0 ≤ L → IsBoundedMeasurable F →
      IsLip su2FinLatticeDist L F →
      κN * variance F μW ≤ dirichletForm K μW F) ∧
    (∀ {L : ℝ} {F : (Fin N → SU2) → ℝ}, 0 ≤ L → IsBoundedMeasurable F →
      IsLip su2FinLatticeDist L F →
      γ * variance F μW ≤
        ∑ i : Fin N, ∫ U, (F U - heatBathOp su2Haar β P i F U) ^ 2 ∂μW) ∧
    (∀ (t : ℕ) {L : ℝ} {h : (Fin N → SU2) → ℝ}, 0 ≤ L → IsBoundedMeasurable h →
      IsLip su2FinLatticeDist L h → (∫ U, h U ∂μW = 1) →
      chiSqDivergence μW (kernelIter K t h) ≤ ((1 - κN) ^ 2) ^ t * chiSqDivergence μW h ∧
      ∫ U, |kernelIter K t h U - 1| ∂μW ≤ (1 - κN) ^ t * Real.sqrt (chiSqDivergence μW h) ∧
      tvDistDensity μW (kernelIter K t h) (fun _ => 1) ≤
        (1 / 2 : ℝ) * (1 - κN) ^ t * Real.sqrt (chiSqDivergence μW h) ∧
      ∀ {A : Set (Fin N → SU2)}, MeasurableSet A →
        |(∫ U in A, kernelIter K t h U ∂μW) - (μW A).toReal| ≤
          (1 / 2 : ℝ) * (1 - κN) ^ t * Real.sqrt (chiSqDivergence μW h)) := by
  intro K μW γ κN
  have hprod : prodHaar (Fin N) = Measure.pi (fun _ : Fin N => su2Haar) := rfl
  haveI : IsProbabilityMeasure μW := by
    rw [show μW = wilsonMeasure (Measure.pi (fun _ : Fin N => su2Haar)) β P from by simp [μW, hprod]]
    exact isProbabilityMeasure_wilsonMeasure (Measure.pi (fun _ : Fin N => su2Haar)) β P
  have hrev : IsReversibleKernel K μW := by
    simpa [K, μW, hprod] using isReversibleKernel_heatBathGlauberKernel su2Haar β P
  have hlip : MeasurableLipContraction K su2FinLatticeDist (1 - κN) := by
    simpa [K, γ, κN] using heatBathGlauber_chordal_bubley_dyer_lipContraction β hβ0 P hsimp D_nbr hnbr
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (NeZero.one_le (n := N))
  have hγ_pos : 0 < γ := sub_pos.mpr hβ_lt
  have hγ_le1 : γ ≤ 1 := by
    have hnn : 0 ≤ ((D_nbr : ℝ) / 2) * β := by positivity
    dsimp only [γ]; linarith
  have hκN_le1 : κN ≤ 1 := (div_le_one hNpos).mpr (hγ_le1.trans hN1)
  have hr_nn : 0 ≤ 1 - κN := by linarith
  have hD_nn : (0 : ℝ) ≤ 2 * (N : ℝ) := by positivity
  have hpoinc : ∀ {L : ℝ} {F : (Fin N → SU2) → ℝ}, 0 ≤ L → IsBoundedMeasurable F →
      IsLip su2FinLatticeDist L F → κN * variance F μW ≤ dirichletForm K μW F := by
    intro L F hL hFb hF_lip
    have h := measurable_poincare_of_lipContraction K hrev hD_nn su2FinLatticeDist_le_diam
      hr_nn hlip hL hFb hF_lip
    simpa [sub_sub_cancel] using h
  refine ⟨div_pos hγ_pos hNpos, hpoinc, ?_, ?_⟩
  · intro L F hL hFb hF_lip
    have hp := hpoinc hL hFb hF_lip
    have hdir : dirichletForm K μW F =
        (1 / (N : ℝ)) * ∑ i : Fin N, ∫ U, (F U - heatBathOp su2Haar β P i F U) ^ 2 ∂μW := by
      simpa [K, μW, hprod] using dirichletForm_heatBathGlauberKernel_eq su2Haar β P hFb
    rw [hdir] at hp
    have hmul := mul_le_mul_of_nonneg_left hp hNpos.le
    have hl : (N : ℝ) * (κN * variance F μW) = γ * variance F μW := by
      dsimp [κN]; field_simp [hNpos.ne']
    have hr : (N : ℝ) * (1 / (N : ℝ) * ∑ i : Fin N,
        ∫ U, (F U - heatBathOp su2Haar β P i F U) ^ 2 ∂μW) =
        ∑ i : Fin N, ∫ U, (F U - heatBathOp su2Haar β P i F U) ^ 2 ∂μW := by
      field_simp [hNpos.ne']
    linarith
  · intro t L h hL hhb hh_lip hh1
    set g : (Fin N → SU2) → ℝ := fun U => h U - 1
    have hgb : IsBoundedMeasurable g := isBoundedMeasurable_sub_const hhb 1
    have hg_lip : IsLip su2FinLatticeDist L g := fun U V => by
      simpa [g, sub_sub_sub_cancel_right] using hh_lip U V
    have hg0 : ∫ U, g U ∂μW = 0 := by
      dsimp [g]
      have hh_int : Integrable h μW :=
        SU2MeasurableHolleyStroockAndSpectralGapMixingBridge.integrable_of_isBoundedMeasurable hhb
      rw [integral_sub hh_int (integrable_const 1), hh1, integral_const, probReal_univ, one_smul,
        sub_self]
    have hl2 : ∫ U, (kernelIter K t g U) ^ 2 ∂μW ≤
        ((1 - κN) ^ 2) ^ t * ∫ U, (g U) ^ 2 ∂μW := by
      induction t with
      | zero => simp [kernelIter]
      | succ k ih =>
        have hgb_k : IsBoundedMeasurable (kernelIter K k g) := isBoundedMeasurable_kernelIter K k hgb
        have hg_lip_k : IsLip su2FinLatticeDist ((1 - κN) ^ k * L) (kernelIter K k g) :=
          measurable_lip_iter_of_lipContraction K hr_nn hlip k hL hgb hg_lip
        have hg0_k : ∫ U, kernelIter K k g U ∂μW = 0 := by
          rw [integral_kernelIter_eq_of_reversible K hrev k hgb, hg0]
        have hstep := measurable_l2_contraction_of_lipContraction K hrev hD_nn
          su2FinLatticeDist_le_diam hr_nn hlip (mul_nonneg (pow_nonneg hr_nn k) hL)
          hgb_k hg_lip_k hg0_k
        have hiter : kernelIter K (k + 1) g = kernelApply K (kernelIter K k g) := rfl
        rw [hiter, pow_succ']
        calc
          ∫ U, kernelApply K (kernelIter K k g) U ^ 2 ∂μW
              ≤ (1 - κN) ^ 2 * ∫ U, kernelIter K k g U ^ 2 ∂μW := hstep
          _ ≤ (1 - κN) ^ 2 * (((1 - κN) ^ 2) ^ k * ∫ U, g U ^ 2 ∂μW) :=
              mul_le_mul_of_nonneg_left ih (sq_nonneg _)
          _ = (1 - κN) ^ 2 * ((1 - κN) ^ 2) ^ k * ∫ U, g U ^ 2 ∂μW := by ring
    exact measurable_chiSq_and_tv_mixing_of_l2_contraction K hrev hhb hh1 hκN_le1 t hl2

/-- **HEADLINE THEOREM 1 — 4D All-Links Unconditional `SU(2)` Heat-Bath `L²` Spectral Gap
    & Exponential `χ²`/TV Mixing Across `0 ≤ β < 1 / 9` (Doubling Wave 8's `1/18` Window!):**
    for EVERY 4D simple plaquette lattice (`∀ i, (incidentPlaqs P i).card ≤ 6`) and EVERY
    `0 ≤ β < 1 / 9`, proves unconditionally on `μ_W = wilsonMeasure (prodHaar (Fin N)) β P`:
    - Strict random-scan spectral gap `κ_N(β) = (1 - 9 * β) / N > 0`,
    - Global `L²` Dirichlet spectral gap `κ_N(β) * variance F μ_W ≤ dirichletForm K_HB μ_W F`,
    - Volume-uniform local heat-bath Poincaré inequality `(1 - 9 * β) * variance F μ_W ≤ ∑ i, ∫ (F - P_i F)^2 ∂μ_W`,
    - Unconditional exponential `χ²`, `L¹`, TV, and eventwise mixing at rate `(1 - (1 - 9 * β) / N)^t`! -/
theorem unconditional_4d_su2_heatBath_allLinks_gap_and_tv_mixing [NeZero N]
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ_lt : β < 1 / 9)
    (P : Finset (Plaq src dst)) (hsimp : ∀ p ∈ P, PlaqSimple p)
    (h4d : ∀ i : Fin N, (incidentPlaqs P i).card ≤ 6) :
    let K := heatBathGlauberKernel su2Haar β P
    let μW := wilsonMeasure (prodHaar (Fin N)) β P
    let γ : ℝ := 1 - 9 * β
    let κN : ℝ := γ / (N : ℝ)
    0 < κN ∧
    (∀ {L : ℝ} {F : (Fin N → SU2) → ℝ}, 0 ≤ L → IsBoundedMeasurable F →
      IsLip su2FinLatticeDist L F →
      κN * variance F μW ≤ dirichletForm K μW F) ∧
    (∀ {L : ℝ} {F : (Fin N → SU2) → ℝ}, 0 ≤ L → IsBoundedMeasurable F →
      IsLip su2FinLatticeDist L F →
      γ * variance F μW ≤
        ∑ i : Fin N, ∫ U, (F U - heatBathOp su2Haar β P i F U) ^ 2 ∂μW) ∧
    (∀ (t : ℕ) {L : ℝ} {h : (Fin N → SU2) → ℝ}, 0 ≤ L → IsBoundedMeasurable h →
      IsLip su2FinLatticeDist L h → (∫ U, h U ∂μW = 1) →
      chiSqDivergence μW (kernelIter K t h) ≤ ((1 - κN) ^ 2) ^ t * chiSqDivergence μW h ∧
      ∫ U, |kernelIter K t h U - 1| ∂μW ≤ (1 - κN) ^ t * Real.sqrt (chiSqDivergence μW h) ∧
      tvDistDensity μW (kernelIter K t h) (fun _ => 1) ≤
        (1 / 2 : ℝ) * (1 - κN) ^ t * Real.sqrt (chiSqDivergence μW h) ∧
      ∀ {A : Set (Fin N → SU2)}, MeasurableSet A →
        |(∫ U in A, kernelIter K t h U ∂μW) - (μW A).toReal| ≤
          (1 / 2 : ℝ) * (1 - κN) ^ t * Real.sqrt (chiSqDivergence μW h)) := by
  have hnbr : ∀ j : Fin N, (∑ i : Fin N, if i = j then 0 else (sharedPlaqs P i j).card) ≤ 18 := by
    intro j
    have hsym : (∑ i : Fin N, if i = j then 0 else (sharedPlaqs P i j).card) =
        ∑ i : Fin N, if j = i then 0 else (sharedPlaqs P j i).card := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h, sharedPlaqs_comm]
    rw [hsym]
    exact le_trans (sum_sharedPlaqs_card_le_three_mul_incident P j)
      (by have := h4d j; omega)
  have hβ' : ((18 : ℕ) : ℝ) / 2 * β < 1 := by norm_num; linarith
  have h := unconditional_su2_heatBath_chordal_gap_and_tv_mixing β hβ0 P hsimp 18 hnbr hβ'
  have h9 : (((18 : ℕ) : ℝ) / 2) = 9 := by norm_num
  rwa [h9] at h

/-- **HEADLINE THEOREM 2 — 4D Axial-Gauge Unconditional `SU(2)` Heat-Bath `L²` Spectral Gap
    & Exponential `χ²`/TV Mixing Across `0 ≤ β < 1 / 7`:**
    for EVERY simple plaquette lattice with neighbor-plaquette incidence `≤ 14` (4D axial gauge)
    and EVERY `0 ≤ β < 1 / 7`, proves unconditionally on `μ_W = wilsonMeasure (prodHaar (Fin N)) β P`:
    - Strict random-scan spectral gap `κ_N(β) = (1 - 7 * β) / N > 0`,
    - Global `L²` Dirichlet spectral gap `κ_N(β) * variance F μ_W ≤ dirichletForm K_HB μ_W F`,
    - Volume-uniform local heat-bath Poincaré inequality `(1 - 7 * β) * variance F μ_W ≤ ∑ i, ∫ (F - P_i F)^2 ∂μ_W`,
    - Unconditional exponential `χ²`, `L¹`, TV, and eventwise mixing at rate `(1 - (1 - 7 * β) / N)^t`! -/
theorem unconditional_4d_su2_heatBath_axial_gap_and_tv_mixing [NeZero N]
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ_lt : β < 1 / 7)
    (P : Finset (Plaq src dst)) (hsimp : ∀ p ∈ P, PlaqSimple p)
    (haxial : ∀ j : Fin N, (∑ i : Fin N, if i = j then 0 else (sharedPlaqs P i j).card) ≤ 14) :
    let K := heatBathGlauberKernel su2Haar β P
    let μW := wilsonMeasure (prodHaar (Fin N)) β P
    let γ : ℝ := 1 - 7 * β
    let κN : ℝ := γ / (N : ℝ)
    0 < κN ∧
    (∀ {L : ℝ} {F : (Fin N → SU2) → ℝ}, 0 ≤ L → IsBoundedMeasurable F →
      IsLip su2FinLatticeDist L F →
      κN * variance F μW ≤ dirichletForm K μW F) ∧
    (∀ {L : ℝ} {F : (Fin N → SU2) → ℝ}, 0 ≤ L → IsBoundedMeasurable F →
      IsLip su2FinLatticeDist L F →
      γ * variance F μW ≤
        ∑ i : Fin N, ∫ U, (F U - heatBathOp su2Haar β P i F U) ^ 2 ∂μW) ∧
    (∀ (t : ℕ) {L : ℝ} {h : (Fin N → SU2) → ℝ}, 0 ≤ L → IsBoundedMeasurable h →
      IsLip su2FinLatticeDist L h → (∫ U, h U ∂μW = 1) →
      chiSqDivergence μW (kernelIter K t h) ≤ ((1 - κN) ^ 2) ^ t * chiSqDivergence μW h ∧
      ∫ U, |kernelIter K t h U - 1| ∂μW ≤ (1 - κN) ^ t * Real.sqrt (chiSqDivergence μW h) ∧
      tvDistDensity μW (kernelIter K t h) (fun _ => 1) ≤
        (1 / 2 : ℝ) * (1 - κN) ^ t * Real.sqrt (chiSqDivergence μW h) ∧
      ∀ {A : Set (Fin N → SU2)}, MeasurableSet A →
        |(∫ U in A, kernelIter K t h U ∂μW) - (μW A).toReal| ≤
          (1 / 2 : ℝ) * (1 - κN) ^ t * Real.sqrt (chiSqDivergence μW h)) := by
  have hβ' : ((14 : ℕ) : ℝ) / 2 * β < 1 := by norm_num; linarith
  have h := unconditional_su2_heatBath_chordal_gap_and_tv_mixing β hβ0 P hsimp 14 haxial hβ'
  have h7 : (((14 : ℕ) : ℝ) / 2) = 7 := by norm_num
  rwa [h7] at h

end UnconditionalChordalGapAndMixing

#print axioms map_su2ToGauge_haar
#print axioms qd_su2ToGauge
#print axioms halfTr_plaqHolonomy_eq_dot_plaqStaple
#print axioms condWilsonAction_eq_dot_stapleSum
#print axioms condWilsonExpect_eq_su2TiltedExpect
#print axioms stapleSum_sub_norm_le
#print axioms abs_heatBathOp_sub_le_chordal
#print axioms heatBathGlauber_chordal_bubley_dyer_lipContraction
#print axioms unconditional_su2_heatBath_chordal_gap_and_tv_mixing
#print axioms unconditional_4d_su2_heatBath_allLinks_gap_and_tv_mixing
#print axioms unconditional_4d_su2_heatBath_axial_gap_and_tv_mixing

end MathIR.YM.SU2Unconditional4DHeatBathChordalW1SpectralGapAndMixingBridge
