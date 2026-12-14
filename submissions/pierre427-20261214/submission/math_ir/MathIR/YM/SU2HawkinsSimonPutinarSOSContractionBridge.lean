/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MathIR.YM.SU2GoodBadEventBulkScreeningBridge

/-!
# Wave 5 Cross-Domain Bridge: Exact 2-State Hawkins–Simon M-Matrix Phase Diagram & Putinar SOS–Farkas Dual Contraction → Wall 1 & Wall 2

Ports and lifts two verified standalone engines (`ExternalTheoremAlignmentBridge` &
`SOSFarkasCayleyRGContractionBridge`) cleanly into `MathIR/YM/` (Lean 4.32.0 + Mathlib)
and wires them directly into **both** Wall 1 (UV defect budgets) and Wall 2
(`SU2GoodBadEventBulkScreeningBridge.bulkInteriorScreeningContract_of_crossRatio_invariant`):

### Main Results
1. **Exact 2-State Hawkins–Simon M-Matrix ↔ Contraction Phase Diagram ↔ Positive Lyapunov Sub-Eigenvector:**
   - `det_DI_minus_T_factorization` & `perron_frobenius_hawkins_simon_phase_diagram_equiv`:
     exact 3-way equivalence in cleared integer arithmetic between:
     (1) `2×2` Hawkins–Simon M-matrix positivity (`t00 < D ∧ t11 < D ∧ 0 < det(D I - T)`),
     (2) exact contraction phase diagram (`p11 * ad < D ∧ p01 * ab * (ad - Aden) < (Aden - ab) * (D - p11 * ad)`),
     (3) existence of a strict positive Lyapunov sub-eigenvector `∃ w0 w1 > 0, T w < D w`.
   - `hawkins_simon_real_phase_diagram_equiv`: clean `ℝ`-valued equivalence on `0 ≤ p01, p11 ≤ 1`,
     `0 < ab < 1`, `1 ≤ ad`:
       `(p11 * ad < 1 ∧ p01 * ab * (ad - 1) < (1 - ab) * (1 - p11 * ad)) ↔ ∃ w0 w1 > 0, T w < w`.
2. **Wall 1 UV Defect Ceilings & Sharp Cayley RG Contraction Rates:**
   - `wall1_hawkins_simon_defect_ceilings`: proves the **`3.125×`–`12.5×` wider** admissible
     small-field/large-field defect-entry ceilings (`p01 < 1/32` at `a_b = 4/5, a_d = 3, p11 = 1/4`;
     `p01 < 1/8` at `a_b = 4/5, a_d = 2, p11 = 1/4`) via positive Lyapunov sub-eigenvectors.
   - `su2_sos_sharp_cayley_rg_rates`: all-`k` geometric contraction at degree-4 SOS (`49/50`,
     Cayley margin `396`) and degree-6 SOS (`97/100`, Cayley margin `2364`, `5.97×` larger).
   - `cantelli_fails_hawkins_simon_cone`: proves that Cantelli's `20831 / 396600 ≈ 5.2524%`
     strictly violates the `1 / 32 = 3.125%` Hawkins–Simon phase boundary (so NO positive
     Lyapunov sub-eigenvector exists at the Cantelli bound).
3. **Putinar SOS–Farkas Dual Engine (Discrete + Continuous `Measure Ω`) → Wall 2 Bulk Screening:**
   - `putinar_sos_as_farkas_dual_certificate` & `putinar_sos_farkas_refutation`: every degree-≤6
     Putinar / Markov–Lukács SOS certificate `(P, certSupp, certDef)` is a Farkas dual witness
     on `[-R, R]`.
   - `measure_putinar_sos_defect_le`: **continuous `Measure Ω` lift** — for ANY probability measure
     `μ` on `Ω` and ANY measurable observable `X : Ω → ℝ` taking values in `[-R, R]`,
       `μ.real {ω | X ω ≤ τ} ≤ (1 / D) * ∑_{k=0}^6 P_k * ∫ ω, (X ω)^k ∂μ`.
   - `deg4_and_deg6_certs_valid` & `su2_deg4_deg6_putinar_defect_bounds`: kernel-verified (`decide`)
     degree-4 (`12984103 / 518400000 ≈ 2.5046%`) and degree-6 (`181226567 / 8294400000 ≈ 2.1849%`)
     Putinar SOS defect-mass majorants on `[-6, 6]`, `τ = 2` (strictly beating Cantelli's `5.2524%`
     by `2.10×`–`2.40×`).
   - `bulkInteriorScreeningContract_of_putinar_sos`: **direct Wall 2 snap** into
     `SU2GoodBadEventBulkScreeningBridge.bulkInteriorScreeningContract_of_crossRatio_invariant`,
     discharging `BulkInteriorScreeningContract d s N β v q r` (`< (1 / 24) * F * G` separated-block
     covariance decay on `condLaw5 β v`) directly from a Putinar SOS moment majorant `M_sos`
     satisfying `2 * ((t - 1) / (t + 1)) + 2 * M_sos < 1 / 24`.
   - `product_defect_deg6_sos_margin_lt_bulkThreshold`: for a crossing-invariant product defect event
     `B = A × A` with `μ A ≤ 181226567 / 8294400000`, `2 * (μ A)^2 < 1 / 1000 < 1 / 24` (`43×`
     below `bulkScreeningThreshold`).

### `what_it_does_not_establish` (Honest Scope Boundary)
- **Bare-measure moment extraction in `β ∈ [1.5, 15]`:** This module proves the algebraic
  Hawkins–Simon equivalence, the discrete/continuous Putinar SOS–Farkas dual majorants, and the
  direct wiring into `BulkInteriorScreeningContract`, taking the observable moments
  `m_k = ∫ X^k dμ` (and cross-ratio `t` on `Bᶜ`) as hypotheses. Extracting the exact moments
  `(m_1, …, m_6)` directly from the bare 4D `SU(2)` Wilson measure in the intermediate-coupling
  canyon `β ∈ [1.5, 15]` remains open.
- **Single-replica vs. product-replica `1 / 24` budget:** For the degree-6 moment benchmark
  (`p_def ≈ 2.1849%`), `2 * p_def ≈ 4.37% > 4.17% = 1 / 24`, so a *single-replica* or *union*
  bad-event budget `2 * ((t-1)/(t+1)) + 2 * p_bad < 1/24` requires `p_bad < 1 / 48 ≈ 2.083%`
  (achievable via a crossing-invariant product defect `B = A × A` where `2 p_def² < 0.001 ≪ 1/24`,
  or sharper higher-degree moments).
- Does not by itself close the 4D continuum Yang–Mills mass gap.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace MathIR.YM.SU2HawkinsSimonPutinarSOSContractionBridge

open MathIR.StatMech.AveragedSeamDeterminant
open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage7
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage10
open MathIR.YM.BalabanStage12
open MathIR.YM.BalabanStage15
open MathIR.YM.BalabanStage15SeparatedBlocks
open MathIR.YM.BalabanBulkExteriorScreeningBridge
open MathIR.YM.SU2BulkInteriorCovarianceScreening
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2GoodBadEventBulkScreeningBridge

/-! ## Section 1: Exact 2-State Hawkins–Simon M-Matrix ↔ Contraction Phase Diagram Equivalence -/

/-- Cleared `2×2` determinant `det(D I - T) = (D - t00)(D - t11) - t01 * t10` in `Int`. -/
def det_DI_minus_T (D t00 t01 t10 t11 : Nat) : Int :=
  ((D : Int) - (t00 : Int)) * ((D : Int) - (t11 : Int)) - (t01 : Int) * (t10 : Int)

/-- Exact factorization of `det(D I - T)` for the correlated 2-state tilted transition matrix
    `T = [[(Pden - p01) * ab, p01 * ad], [(Pden - p11) * ab, p11 * ad]]` with `D = Pden * Aden`. -/
theorem det_DI_minus_T_factorization
    (Pden Aden p01 p11 ab ad : Nat)
    (hp01 : p01 ≤ Pden) (hp11 : p11 ≤ Pden) :
    det_DI_minus_T (Pden * Aden) ((Pden - p01) * ab) (p01 * ad) ((Pden - p11) * ab) (p11 * ad) =
      (Pden : Int) * (((Aden : Int) - (ab : Int)) * ((Pden * Aden : Int) - (p11 * ad : Int)) -
        (p01 : Int) * (ab : Int) * ((ad : Int) - (Aden : Int))) := by
  unfold det_DI_minus_T
  have h1 : ((Pden - p01 : Nat) : Int) = (Pden : Int) - (p01 : Int) := Int.ofNat_sub hp01
  have h2 : ((Pden - p11 : Nat) : Int) = (Pden : Int) - (p11 : Int) := Int.ofNat_sub hp11
  simp only [Int.natCast_mul, h1, h2]
  ring

/-- **Perron–Frobenius / Hawkins–Simon M-Matrix ↔ Exact Contraction Phase Diagram ↔ Positive Lyapunov Sub-Eigenvector:**
    Exact 3-way equivalence in cleared integer arithmetic. -/
theorem perron_frobenius_hawkins_simon_phase_diagram_equiv
    (Pden Aden p01 p11 ab ad : Nat)
    (hPden : 0 < Pden) (_hAden : 0 < Aden)
    (hp01 : p01 ≤ Pden) (hp11 : p11 ≤ Pden)
    (hab : ab < Aden) :
    let D := Pden * Aden
    let t00 := (Pden - p01) * ab
    let t01 := p01 * ad
    let t10 := (Pden - p11) * ab
    let t11 := p11 * ad
    ((t00 < D ∧ t11 < D ∧ 0 < det_DI_minus_T D t00 t01 t10 t11) ↔
      (p11 * ad < D ∧
        (p01 : Int) * (ab : Int) * ((ad : Int) - (Aden : Int)) <
          ((Aden : Int) - (ab : Int)) * ((D : Int) - (p11 * ad : Int)))) ∧
    ((t00 < D ∧ t11 < D ∧ 0 < det_DI_minus_T D t00 t01 t10 t11) ↔
      (∃ w0 w1 : Nat, 0 < w0 ∧ 0 < w1 ∧
        t00 * w0 + t01 * w1 < D * w0 ∧ t10 * w0 + t11 * w1 < D * w1)) := by
  intro D t00 t01 t10 t11
  have ht00_lt : t00 < D := by
    have h1 : (Pden - p01) * ab ≤ Pden * ab := Nat.mul_le_mul_right ab (Nat.sub_le Pden p01)
    have h2 : Pden * ab < Pden * Aden := Nat.mul_lt_mul_of_pos_left hab hPden
    exact Nat.lt_of_le_of_lt h1 h2
  have hfac := det_DI_minus_T_factorization Pden Aden p01 p11 ab ad hp01 hp11
  have hPden_pos : (0 : Int) < (Pden : Int) := by omega
  have hDcast : (D : Int) = (Pden : Int) * (Aden : Int) := Int.natCast_mul Pden Aden
  constructor
  · constructor
    · rintro ⟨_, ht11, hdet⟩
      refine ⟨ht11, ?_⟩
      rw [hfac] at hdet
      by_contra hnot
      have hle' : ((Aden : Int) - (ab : Int)) * ((D : Int) - (p11 * ad : Int)) -
          (p01 : Int) * (ab : Int) * ((ad : Int) - (Aden : Int)) ≤ 0 := by omega
      have hprod := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hPden_pos) hle'
      rw [hDcast] at hprod
      omega
    · rintro ⟨ht11, hphase⟩
      refine ⟨ht00_lt, ht11, ?_⟩
      rw [hfac]
      rw [hDcast] at hphase
      exact Int.mul_pos hPden_pos (by omega)
  · constructor
    · rintro ⟨ht00, ht11, hdet⟩
      let a : Nat := D - t00
      let d : Nat := D - t11
      have ha_pos : 0 < a := by omega
      have hd_pos : 0 < d := by omega
      have hbc_lt_ad : t01 * t10 < a * d := by
        unfold det_DI_minus_T at hdet
        have haI : (a : Int) = (D : Int) - (t00 : Int) := Int.ofNat_sub (Nat.le_of_lt ht00)
        have hdI : (d : Int) = (D : Int) - (t11 : Int) := Int.ofNat_sub (Nat.le_of_lt ht11)
        have hdet' : (t01 : Int) * (t10 : Int) < (a : Int) * (d : Int) := by rw [haI, hdI]; omega
        have hcast : ((t01 * t10 : Nat) : Int) < ((a * d : Nat) : Int) := by
          simpa [Int.natCast_mul] using hdet'
        exact Int.ofNat_lt.mp hcast
      by_cases ht01_zero : t01 = 0
      · refine ⟨d, t10 + 1, hd_pos, Nat.succ_pos t10, ?_, ?_⟩
        · rw [ht01_zero, Nat.zero_mul, Nat.add_zero]
          exact Nat.mul_lt_mul_of_pos_right ht00 hd_pos
        · have h1 : d * t10 < d * (t10 + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self t10) hd_pos
          have h2 : t10 * d < d * (t10 + 1) := by simpa [Nat.mul_comm] using h1
          have h3 : d * (t10 + 1) + t11 * (t10 + 1) = D * (t10 + 1) := by
            dsimp only [d]; rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt ht11)]
          omega
      · have ht01_pos : 0 < t01 := Nat.pos_of_ne_zero ht01_zero
        let w0 : Nat := 2 * t01 * d
        let w1 : Nat := a * d + t01 * t10
        have hw0_pos : 0 < w0 := Nat.mul_pos (Nat.mul_pos (by decide) ht01_pos) hd_pos
        have hw1_pos : 0 < w1 := Nat.add_pos_left (Nat.mul_pos ha_pos hd_pos) _
        refine ⟨w0, w1, hw0_pos, hw1_pos, ?_, ?_⟩
        · have h3 : t00 * w0 + a * w0 = D * w0 := by
            rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt ht00)]
          have h1 : t01 * w1 < a * w0 := by
            dsimp only [w0, w1]
            have hmul : t01 * (t01 * t10) < t01 * (a * d) := Nat.mul_lt_mul_of_pos_left hbc_lt_ad ht01_pos
            have hlhs : t01 * (a * d + t01 * t10) = t01 * (a * d) + t01 * (t01 * t10) := Nat.mul_add _ _ _
            have hrhs : a * (2 * t01 * d) = t01 * (a * d) + t01 * (a * d) := by ring
            omega
          omega
        · have h3 : t11 * w1 + d * w1 = D * w1 := by
            rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt ht11)]
          have h1 : t10 * w0 < d * w1 := by
            dsimp only [w0, w1]
            have hmul : d * (t01 * t10) < d * (a * d) := Nat.mul_lt_mul_of_pos_left hbc_lt_ad hd_pos
            have hrhs : d * (a * d + t01 * t10) = d * (a * d) + d * (t01 * t10) := Nat.mul_add _ _ _
            have hlhs : t10 * (2 * t01 * d) = d * (t01 * t10) + d * (t01 * t10) := by ring
            omega
          omega
    · rintro ⟨w0, w1, hw0, hw1, hrow0, hrow1⟩
      have ht00 : t00 < D := by
        have h1 : t00 * w0 < D * w0 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hrow0
        exact Nat.lt_of_mul_lt_mul_right h1
      have ht11 : t11 < D := by
        have h1 : t11 * w1 < D * w1 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hrow1
        exact Nat.lt_of_mul_lt_mul_right h1
      refine ⟨ht00, ht11, ?_⟩
      unfold det_DI_minus_T
      have h0I : (t01 : Int) * (w1 : Int) < ((D : Int) - (t00 : Int)) * (w0 : Int) := by
        have h : ((t00 * w0 + t01 * w1 : Nat) : Int) < ((D * w0 : Nat) : Int) := Int.ofNat_lt.mpr hrow0
        simp only [Int.natCast_add, Int.natCast_mul] at h
        nlinarith
      have h1I : (t10 : Int) * (w0 : Int) < ((D : Int) - (t11 : Int)) * (w1 : Int) := by
        have h : ((t10 * w0 + t11 * w1 : Nat) : Int) < ((D * w1 : Nat) : Int) := Int.ofNat_lt.mpr hrow1
        simp only [Int.natCast_add, Int.natCast_mul] at h
        nlinarith
      have hw0I : (0 : Int) < (w0 : Int) := by omega
      have hw1I : (0 : Int) < (w1 : Int) := by omega
      have hprod : ((t01 : Int) * (w1 : Int)) * ((t10 : Int) * (w0 : Int)) <
          (((D : Int) - (t00 : Int)) * (w0 : Int)) * (((D : Int) - (t11 : Int)) * (w1 : Int)) := by
        have hnn0 : (0 : Int) ≤ (t01 : Int) * (w1 : Int) := by positivity
        have hnn1 : (0 : Int) ≤ (t10 : Int) * (w0 : Int) := by positivity
        have hposR : (0 : Int) < ((D : Int) - (t00 : Int)) * (w0 : Int) := by linarith
        nlinarith
      have hrew : (((D : Int) - (t00 : Int)) * ((D : Int) - (t11 : Int)) - (t01 : Int) * (t10 : Int)) *
          ((w0 : Int) * (w1 : Int)) > 0 := by
        nlinarith
      have hwprod : (0 : Int) < (w0 : Int) * (w1 : Int) := Int.mul_pos hw0I hw1I
      nlinarith

/-- **Real-Valued `ℝ` Hawkins–Simon 2-State Contraction Phase Diagram Equivalence:**
    For `0 ≤ p01, p11 ≤ 1`, `0 < ab < 1`, `0 ≤ ad`, the exact phase-diagram inequalities
    are necessary and sufficient for existence of a strict positive Lyapunov sub-eigenvector
    `(w0, w1) > (0, 0)` with `T w < w`! -/
theorem hawkins_simon_real_phase_diagram_equiv
    {p01 p11 ab ad : ℝ}
    (hp01_nn : 0 ≤ p01) (_hp01_le : p01 ≤ 1)
    (_hp11_nn : 0 ≤ p11) (hp11_le : p11 ≤ 1)
    (hab_pos : 0 < ab) (hab_lt : ab < 1) (had_nn : 0 ≤ ad) :
    (p11 * ad < 1 ∧ p01 * ab * (ad - 1) < (1 - ab) * (1 - p11 * ad)) ↔
      (∃ w0 w1 : ℝ, 0 < w0 ∧ 0 < w1 ∧
        (1 - p01) * ab * w0 + p01 * ad * w1 < w0 ∧
        (1 - p11) * ab * w0 + p11 * ad * w1 < w1) := by
  set t00 := (1 - p01) * ab
  set t01 := p01 * ad
  set t10 := (1 - p11) * ab
  set t11 := p11 * ad
  have hdet_fac : (1 - t00) * (1 - t11) - t01 * t10 =
      (1 - ab) * (1 - p11 * ad) - p01 * ab * (ad - 1) := by
    dsimp only [t00, t01, t10, t11]; ring
  have ht00_lt : t00 < 1 := by
    dsimp only [t00]; nlinarith
  constructor
  · rintro ⟨ht11, hphase⟩
    have hdet : t01 * t10 < (1 - t00) * (1 - t11) := by linarith
    have ha : 0 < 1 - t00 := by linarith
    have hd : 0 < 1 - t11 := by linarith
    by_cases h01 : t01 = 0
    · refine ⟨1 - t11, t10 + 1, hd, by positivity, ?_, ?_⟩
      · rw [h01, zero_mul, add_zero]; nlinarith
      · dsimp only [t10, t11]; nlinarith
    · have ht01_pos : 0 < t01 := lt_of_le_of_ne (mul_nonneg hp01_nn had_nn) (Ne.symm h01)
      let w0 : ℝ := 2 * t01 * (1 - t11)
      let w1 : ℝ := (1 - t00) * (1 - t11) + t01 * t10
      have hw0 : 0 < w0 := by positivity
      have hw1 : 0 < w1 := by
        have h1 : 0 < (1 - t00) * (1 - t11) := mul_pos ha hd
        have h2 : 0 ≤ t01 * t10 := mul_nonneg ht01_pos.le (mul_nonneg (by linarith) hab_pos.le)
        linarith
      refine ⟨w0, w1, hw0, hw1, ?_, ?_⟩
      · dsimp only [w0, w1]; nlinarith
      · dsimp only [w0, w1]; nlinarith
  · rintro ⟨w0, w1, hw0, hw1, hrow0, hrow1⟩
    have ht11 : p11 * ad < 1 := by
      have h1 : 0 ≤ t10 * w0 := mul_nonneg (mul_nonneg (by linarith) hab_pos.le) hw0.le
      have h2 : t11 * w1 < w1 := by linarith
      nlinarith
    refine ⟨ht11, ?_⟩
    have h0 : t01 * w1 < (1 - t00) * w0 := by linarith
    have h1 : t10 * w0 < (1 - t11) * w1 := by linarith
    have hnn0 : 0 ≤ t01 * w1 := mul_nonneg (mul_nonneg hp01_nn had_nn) hw1.le
    have hnn1 : 0 ≤ t10 * w0 := mul_nonneg (mul_nonneg (by linarith) hab_pos.le) hw0.le
    have hprod : (t01 * w1) * (t10 * w0) < ((1 - t00) * w0) * ((1 - t11) * w1) := by nlinarith
    have hwprod : 0 < w0 * w1 := mul_pos hw0 hw1
    have hdet : t01 * t10 < (1 - t00) * (1 - t11) := by nlinarith
    linarith

/-! ## Section 2: Wall 1 UV Admissible Defect-Entry Ceilings (`3.125×`–`12.5×` Wider) & Cantelli Obstruction -/

/-- **Wall 1 UV Defect-Entry Ceilings via Hawkins–Simon M-Matrix Equivalence:**
    1. At `a_b = 4/5, a_d = 3, p_{11} = 1/4`, strict positive-Lyapunov contraction holds
       **if and only if `p_{01} < 1 / 32 = 3.125%`** (`3.125×` wider than `1%`).
    2. At `a_b = 4/5, a_d = 2, p_{11} = 1/4`, strict positive-Lyapunov contraction holds
       **if and only if `p_{01} < 1 / 8 = 12.5%`** (`12.5×` wider than `1%`). -/
theorem wall1_hawkins_simon_defect_ceilings {p01 : ℝ} (hp01_nn : 0 ≤ p01) (hp01_le : p01 ≤ 1) :
    ((∃ w0 w1 : ℝ, 0 < w0 ∧ 0 < w1 ∧
        (1 - p01) * (4 / 5 : ℝ) * w0 + p01 * 3 * w1 < w0 ∧
        (1 - 1 / 4 : ℝ) * (4 / 5 : ℝ) * w0 + (1 / 4 : ℝ) * 3 * w1 < w1) ↔
      p01 < 1 / 32) ∧
    ((∃ w0 w1 : ℝ, 0 < w0 ∧ 0 < w1 ∧
        (1 - p01) * (4 / 5 : ℝ) * w0 + p01 * 2 * w1 < w0 ∧
        (1 - 1 / 4 : ℝ) * (4 / 5 : ℝ) * w0 + (1 / 4 : ℝ) * 2 * w1 < w1) ↔
      p01 < 1 / 8) := by
  constructor
  · rw [← hawkins_simon_real_phase_diagram_equiv hp01_nn hp01_le
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num : (4 / 5 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 3)]
    exact ⟨fun h => by linarith, fun h => ⟨by norm_num, by linarith⟩⟩
  · rw [← hawkins_simon_real_phase_diagram_equiv hp01_nn hp01_le
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num : (4 / 5 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 2)]
    exact ⟨fun h => by linarith, fun h => ⟨by norm_num, by linarith⟩⟩

/-- **Cantelli Obstruction at `a_b = 4/5, a_d = 3, p_{11} = 1/4`:**
    Cantelli's defect ceiling `p01 = 20831 / 396600 ≈ 5.2524%` lies STRICTLY OUTSIDE the
    Hawkins–Simon contracting cone (`1 / 32 = 3.125%`), so NO positive Lyapunov sub-eigenvector
    can certify contraction from Cantelli alone! -/
theorem cantelli_fails_hawkins_simon_cone :
    ¬ ∃ w0 w1 : ℝ, 0 < w0 ∧ 0 < w1 ∧
      (1 - 20831 / 396600 : ℝ) * (4 / 5 : ℝ) * w0 + (20831 / 396600 : ℝ) * 3 * w1 < w0 ∧
      (1 - 1 / 4 : ℝ) * (4 / 5 : ℝ) * w0 + (1 / 4 : ℝ) * 3 * w1 < w1 := by
  rw [(wall1_hawkins_simon_defect_ceilings (p01 := 20831 / 396600) (by norm_num) (by norm_num)).1]
  norm_num

/-- Cleared integer 2-state tilted transition step and its `k`-fold iterate. -/
def tiltedStep (ab ad p01 p11 Pden : Int) (v : Int × Int) : Int × Int :=
  ((Pden - p01) * ab * v.1 + p01 * ad * v.2,
   (Pden - p11) * ab * v.1 + p11 * ad * v.2)

def iterTilted (ab ad p01 p11 Pden : Int) : Nat → Int × Int → Int × Int
  | 0, v => v
  | k + 1, v => tiltedStep ab ad p01 p11 Pden (iterTilted ab ad p01 p11 Pden k v)

/-- All-`k` geometric decay from a sharp Lyapunov sub-eigenvector `T w ≤ (rho / D) (Pden * Aden) w`. -/
theorem sharp_lyapunov_rate_decay
    (ab ad p01 p11 Pden Aden w0 w1 rho D : Int)
    (hD : 0 < D) (hPden : 0 < Pden) (hAden : 0 < Aden)
    (hab : 0 ≤ ab) (had : 0 ≤ ad)
    (hp01_nn : 0 ≤ p01) (hp01_le : p01 ≤ Pden)
    (hp11_nn : 0 ≤ p11) (hp11_le : p11 ≤ Pden)
    (hrho : 0 ≤ rho) (_hw0 : 0 ≤ w0) (_hw1 : 0 ≤ w1)
    (hstep0 : D * ((Pden - p01) * ab * w0 + p01 * ad * w1) ≤ rho * (Pden * Aden * w0))
    (hstep1 : D * ((Pden - p11) * ab * w0 + p11 * ad * w1) ≤ rho * (Pden * Aden * w1)) :
    ∀ k : Nat,
      D ^ k * (iterTilted ab ad p01 p11 Pden k (w0, w1)).1 ≤ (rho * (Pden * Aden)) ^ k * w0 ∧
      D ^ k * (iterTilted ab ad p01 p11 Pden k (w0, w1)).2 ≤ (rho * (Pden * Aden)) ^ k * w1 := by
  have hc00 : 0 ≤ D * ((Pden - p01) * ab) := by positivity
  have hc01 : 0 ≤ D * (p01 * ad) := by positivity
  have hc10 : 0 ≤ D * ((Pden - p11) * ab) := by positivity
  have hc11 : 0 ≤ D * (p11 * ad) := by positivity
  intro k
  induction k with
  | zero => simp [iterTilted]
  | succ m ih =>
      rcases ih with ⟨ih0, ih1⟩
      have hrm : 0 ≤ (rho * (Pden * Aden)) ^ m := by positivity
      dsimp only [iterTilted, tiltedStep]
      constructor
      · have h0 := Int.mul_le_mul_of_nonneg_left ih0 hc00
        have h1 := Int.mul_le_mul_of_nonneg_left ih1 hc01
        have hs := Int.mul_le_mul_of_nonneg_left hstep0 hrm
        have hL : D ^ (m + 1) * ((Pden - p01) * ab * (iterTilted ab ad p01 p11 Pden m (w0, w1)).1 +
            p01 * ad * (iterTilted ab ad p01 p11 Pden m (w0, w1)).2) =
            (D * ((Pden - p01) * ab)) * (D ^ m * (iterTilted ab ad p01 p11 Pden m (w0, w1)).1) +
            (D * (p01 * ad)) * (D ^ m * (iterTilted ab ad p01 p11 Pden m (w0, w1)).2) := by
          rw [pow_succ]; ring
        have hM : (D * ((Pden - p01) * ab)) * ((rho * (Pden * Aden)) ^ m * w0) +
            (D * (p01 * ad)) * ((rho * (Pden * Aden)) ^ m * w1) =
            (rho * (Pden * Aden)) ^ m * (D * ((Pden - p01) * ab * w0 + p01 * ad * w1)) := by ring
        have hR : (rho * (Pden * Aden)) ^ m * (rho * (Pden * Aden * w0)) =
            (rho * (Pden * Aden)) ^ (m + 1) * w0 := by rw [pow_succ]; ring
        linarith
      · have h0 := Int.mul_le_mul_of_nonneg_left ih0 hc10
        have h1 := Int.mul_le_mul_of_nonneg_left ih1 hc11
        have hs := Int.mul_le_mul_of_nonneg_left hstep1 hrm
        have hL : D ^ (m + 1) * ((Pden - p11) * ab * (iterTilted ab ad p01 p11 Pden m (w0, w1)).1 +
            p11 * ad * (iterTilted ab ad p01 p11 Pden m (w0, w1)).2) =
            (D * ((Pden - p11) * ab)) * (D ^ m * (iterTilted ab ad p01 p11 Pden m (w0, w1)).1) +
            (D * (p11 * ad)) * (D ^ m * (iterTilted ab ad p01 p11 Pden m (w0, w1)).2) := by
          rw [pow_succ]; ring
        have hM : (D * ((Pden - p11) * ab)) * ((rho * (Pden * Aden)) ^ m * w0) +
            (D * (p11 * ad)) * ((rho * (Pden * Aden)) ^ m * w1) =
            (rho * (Pden * Aden)) ^ m * (D * ((Pden - p11) * ab * w0 + p11 * ad * w1)) := by ring
        have hR : (rho * (Pden * Aden)) ^ m * (rho * (Pden * Aden * w1)) =
            (rho * (Pden * Aden)) ^ (m + 1) * w1 := by rw [pow_succ]; ring
        linarith

/-- **Sharp Cayley / Lyapunov RG Contraction Rates (`su2_sos_sharp_cayley_rg_rates`):**
    On `a_b = 4/5, a_d = 3, p_{11} = 1/4`:
    1. Degree-4 SOS (`p01 = 12984103 / 518400000 ≈ 2.5046%`, Lyapunov `(8, 21)`): all-`k`
       geometric rate `49 / 50 = 0.98`, Cayley margin `4 * 1 * 99 = 396 > 0`.
    2. Degree-6 SOS (`p01 = 181226567 / 8294400000 ≈ 2.1849%`, Lyapunov `(5, 14)`): all-`k`
       geometric rate `97 / 100 = 0.97`, Cayley margin `4 * 3 * 197 = 2364 > 0` (`5.97×` larger). -/
theorem su2_sos_sharp_cayley_rg_rates :
    ((∀ k : Nat,
        50 ^ k * (iterTilted 4 15 12984103 129600000 518400000 k (8, 21)).1 ≤
          (49 * (518400000 * 5)) ^ k * 8 ∧
        50 ^ k * (iterTilted 4 15 12984103 129600000 518400000 k (8, 21)).2 ≤
          (49 * (518400000 * 5)) ^ k * 21) ∧
     (99 + 1 : Int) * (99 + 1) - (99 - 1) * (99 - 1) = 396) ∧
    ((∀ k : Nat,
        100 ^ k * (iterTilted 4 15 181226567 2073600000 8294400000 k (5, 14)).1 ≤
          (97 * (8294400000 * 5)) ^ k * 5 ∧
        100 ^ k * (iterTilted 4 15 181226567 2073600000 8294400000 k (5, 14)).2 ≤
          (97 * (8294400000 * 5)) ^ k * 14) ∧
     (197 + 3 : Int) * (197 + 3) - (197 - 3) * (197 - 3) = 2364) ∧
    (97 : Int) * 50 < 49 * 100 := by
  refine ⟨⟨?_, by decide⟩, ⟨?_, by decide⟩, by decide⟩
  · exact sharp_lyapunov_rate_decay 4 15 12984103 129600000 518400000 5 8 21 49 50
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact sharp_lyapunov_rate_decay 4 15 181226567 2073600000 8294400000 5 5 14 97 100
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)

/-! ## Section 3: Putinar SOS–Farkas Dual Engine (Discrete + Continuous `Measure Ω`) -/

/-- Exact degree-≤6 integer polynomial `c0 + c1 x + … + c6 x^6`. -/
structure Poly6 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  deriving DecidableEq, Repr

def Poly6.zero : Poly6 := ⟨0, 0, 0, 0, 0, 0, 0⟩

def Poly6.add (P Q : Poly6) : Poly6 :=
  ⟨P.c0 + Q.c0, P.c1 + Q.c1, P.c2 + Q.c2, P.c3 + Q.c3,
   P.c4 + Q.c4, P.c5 + Q.c5, P.c6 + Q.c6⟩

def Poly6.scale (P : Poly6) (w : Int) : Poly6 :=
  ⟨w * P.c0, w * P.c1, w * P.c2, w * P.c3, w * P.c4, w * P.c5, w * P.c6⟩

def Poly6.subConst (P : Poly6) (d : Int) : Poly6 :=
  ⟨P.c0 - d, P.c1, P.c2, P.c3, P.c4, P.c5, P.c6⟩

def Poly6.eval (P : Poly6) (x : Int) : Int :=
  P.c0 + P.c1 * x + P.c2 * x ^ 2 + P.c3 * x ^ 3 + P.c4 * x ^ 4 + P.c5 * x ^ 5 + P.c6 * x ^ 6

def Poly6.evalR (P : Poly6) (x : ℝ) : ℝ :=
  (P.c0 : ℝ) + (P.c1 : ℝ) * x + (P.c2 : ℝ) * x ^ 2 + (P.c3 : ℝ) * x ^ 3 +
    (P.c4 : ℝ) * x ^ 4 + (P.c5 : ℝ) * x ^ 5 + (P.c6 : ℝ) * x ^ 6

def Poly6.coeff (P : Poly6) : Fin 7 → Int
  | ⟨0, _⟩ => P.c0 | ⟨1, _⟩ => P.c1 | ⟨2, _⟩ => P.c2 | ⟨3, _⟩ => P.c3
  | ⟨4, _⟩ => P.c4 | ⟨5, _⟩ => P.c5 | ⟨6, _⟩ => P.c6

def sqPoly3 (a : Int × Int × Int × Int) : Poly6 :=
  let (a0, a1, a2, a3) := a
  ⟨a0 * a0, 2 * a0 * a1, a1 * a1 + 2 * a0 * a2, 2 * a0 * a3 + 2 * a1 * a2,
   a2 * a2 + 2 * a1 * a3, 2 * a2 * a3, a3 * a3⟩

def locSqPoly2 (lo hi : Int) (b : Int × Int × Int) : Poly6 :=
  let (b0, b1, b2) := b
  let q0 := -(lo * hi)
  let q1 := lo + hi
  let s0 := b0 * b0
  let s1 := 2 * b0 * b1
  let s2 := b1 * b1 + 2 * b0 * b2
  let s3 := 2 * b1 * b2
  let s4 := b2 * b2
  ⟨q0 * s0, q0 * s1 + q1 * s0, q0 * s2 + q1 * s1 - s0,
   q0 * s3 + q1 * s2 - s1, q0 * s4 + q1 * s3 - s2, q1 * s4 - s3, -s4⟩

structure IntervalSOSCert where
  s0 : List (Int × (Int × Int × Int × Int))
  s1 : List (Int × (Int × Int × Int))

def sumS0Poly : List (Int × (Int × Int × Int × Int)) → Poly6
  | [] => Poly6.zero
  | (w, a) :: rest => ((sqPoly3 a).scale w).add (sumS0Poly rest)

def sumS1Poly (lo hi : Int) : List (Int × (Int × Int × Int)) → Poly6
  | [] => Poly6.zero
  | (w, b) :: rest => ((locSqPoly2 lo hi b).scale w).add (sumS1Poly lo hi rest)

def sosPoly (lo hi : Int) (cert : IntervalSOSCert) : Poly6 :=
  (sumS0Poly cert.s0).add (sumS1Poly lo hi cert.s1)

def weightsNonnegS0 : List (Int × (Int × Int × Int × Int)) → Bool
  | [] => true
  | (w, _) :: rest => decide (0 ≤ w) && weightsNonnegS0 rest

def weightsNonnegS1 : List (Int × (Int × Int × Int)) → Bool
  | [] => true
  | (w, _) :: rest => decide (0 ≤ w) && weightsNonnegS1 rest

def IntervalSOSCert.weightsNonneg (cert : IntervalSOSCert) : Bool :=
  weightsNonnegS0 cert.s0 && weightsNonnegS1 cert.s1

lemma Poly6.evalR_add (P Q : Poly6) (x : ℝ) :
    (P.add Q).evalR x = P.evalR x + Q.evalR x := by
  simp only [Poly6.add, Poly6.evalR, Int.cast_add]; ring

lemma Poly6.evalR_scale (w : Int) (P : Poly6) (x : ℝ) :
    (P.scale w).evalR x = (w : ℝ) * P.evalR x := by
  simp only [Poly6.scale, Poly6.evalR, Int.cast_mul]; ring

lemma Poly6.evalR_subConst (P : Poly6) (d : Int) (x : ℝ) :
    (P.subConst d).evalR x = P.evalR x - (d : ℝ) := by
  simp only [Poly6.subConst, Poly6.evalR, Int.cast_sub]; ring

lemma evalR_sqPoly3 (a : Int × Int × Int × Int) (x : ℝ) :
    (sqPoly3 a).evalR x =
      ((a.1 : ℝ) + (a.2.1 : ℝ) * x + (a.2.2.1 : ℝ) * x ^ 2 + (a.2.2.2 : ℝ) * x ^ 3) ^ 2 := by
  rcases a with ⟨a0, a1, a2, a3⟩
  simp only [sqPoly3, Poly6.evalR, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring

lemma evalR_locSqPoly2 (lo hi : Int) (b : Int × Int × Int) (x : ℝ) :
    (locSqPoly2 lo hi b).evalR x =
      (x - (lo : ℝ)) * ((hi : ℝ) - x) *
      ((b.1 : ℝ) + (b.2.1 : ℝ) * x + (b.2.2 : ℝ) * x ^ 2) ^ 2 := by
  rcases b with ⟨b0, b1, b2⟩
  simp only [locSqPoly2, Poly6.evalR, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul,
    Int.cast_ofNat]
  ring

/-- **Continuous Real-Axis Soundness of Putinar / Markov–Lukács SOS Certificates:**
    Every verified `IntervalSOSCert` on `[lo, hi]` evaluates nonnegatively at EVERY `x ∈ [(lo : ℝ), (hi : ℝ)]`! -/
theorem evalR_sosPoly_nonneg (lo hi : Int) {x : ℝ} (cert : IntervalSOSCert)
    (hw : cert.weightsNonneg = true) (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) :
    0 ≤ (sosPoly lo hi cert).evalR x := by
  simp only [IntervalSOSCert.weightsNonneg, Bool.and_eq_true] at hw
  simp only [sosPoly, Poly6.evalR_add]
  have hs0 : ∀ l, weightsNonnegS0 l = true → 0 ≤ (sumS0Poly l).evalR x := by
    intro l h
    induction l with
    | nil => simp [sumS0Poly, Poly6.zero, Poly6.evalR]
    | cons hd tl ih =>
        rcases hd with ⟨w, a⟩
        simp only [weightsNonnegS0, Bool.and_eq_true, decide_eq_true_eq] at h
        simp only [sumS0Poly, Poly6.evalR_add, Poly6.evalR_scale, evalR_sqPoly3]
        have hwR : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast h.1
        have hsq : (0 : ℝ) ≤ (w : ℝ) * ((a.1 : ℝ) + (a.2.1 : ℝ) * x + (a.2.2.1 : ℝ) * x ^ 2 + (a.2.2.2 : ℝ) * x ^ 3) ^ 2 :=
          by positivity
        linarith [hsq, ih h.2]
  have hs1 : ∀ l, weightsNonnegS1 l = true → 0 ≤ (sumS1Poly lo hi l).evalR x := by
    intro l h
    induction l with
    | nil => simp [sumS1Poly, Poly6.zero, Poly6.evalR]
    | cons hd tl ih =>
        rcases hd with ⟨w, b⟩
        simp only [weightsNonnegS1, Bool.and_eq_true, decide_eq_true_eq] at h
        simp only [sumS1Poly, Poly6.evalR_add, Poly6.evalR_scale, evalR_locSqPoly2]
        have hwR : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast h.1
        have hloc : 0 ≤ (x - (lo : ℝ)) * ((hi : ℝ) - x) := mul_nonneg (by linarith) (by linarith)
        have hsq : (0 : ℝ) ≤ (w : ℝ) * ((x - (lo : ℝ)) * ((hi : ℝ) - x) *
            ((b.1 : ℝ) + (b.2.1 : ℝ) * x + (b.2.2 : ℝ) * x ^ 2) ^ 2) := by positivity
        linarith [hsq, ih h.2]
  linarith [hs0 cert.s0 hw.1, hs1 cert.s1 hw.2]

/-- **Putinar SOS as Farkas Dual Certificate (Discrete Finite-Support Formulation):**
    For any `X, p : Fin n → ℝ` with `p ≥ 0` and `X j ∈ [-R, R]`, every verified Putinar SOS
    certificate `(P, certSupp, certDef)` is dual-feasible (`P(X j) ≥ D · 1_{X j ≤ τ}`) and yields
    `D * ∑_{X j ≤ τ} p j ≤ ∑_{k=0}^6 P_k * (∑_j p j * (X j)^k)`. -/
theorem putinar_sos_as_farkas_dual_certificate {n : ℕ}
    (X p : Fin n → ℝ) (R tau D : Int) (P : Poly6)
    (certSupp certDef : IntervalSOSCert)
    (hp : ∀ j, 0 ≤ p j)
    (hsupp : ∀ j, -(R : ℝ) ≤ X j ∧ X j ≤ (R : ℝ))
    (hwSupp : certSupp.weightsNonneg = true)
    (hEqSupp : sosPoly (-R) R certSupp = P)
    (hwDef : certDef.weightsNonneg = true)
    (hEqDef : sosPoly (-R) tau certDef = P.subConst D) :
    (∀ j : Fin n, (if X j ≤ (tau : ℝ) then (D : ℝ) else 0) ≤ P.evalR (X j)) ∧
    (D : ℝ) * (∑ j : Fin n, if X j ≤ (tau : ℝ) then p j else 0) ≤
      ∑ k : Fin 7, (P.coeff k : ℝ) * (∑ j : Fin n, p j * (X j) ^ k.val) := by
  have hdual : ∀ j : Fin n, (if X j ≤ (tau : ℝ) then (D : ℝ) else 0) ≤ P.evalR (X j) := by
    intro j
    have hsi := hsupp j
    by_cases hdef : X j ≤ (tau : ℝ)
    · simp only [hdef, ↓reduceIte]
      have hge := evalR_sosPoly_nonneg (-R) tau certDef hwDef (by simpa using hsi.1) hdef
      rw [hEqDef, Poly6.evalR_subConst] at hge
      linarith
    · simp only [hdef, ↓reduceIte]
      have hge := evalR_sosPoly_nonneg (-R) R certSupp hwSupp (by simpa using hsi.1) hsi.2
      rw [hEqSupp] at hge
      exact hge
  refine ⟨hdual, ?_⟩
  have hlhs : (D : ℝ) * (∑ j : Fin n, if X j ≤ (tau : ℝ) then p j else 0) =
      ∑ j : Fin n, (if X j ≤ (tau : ℝ) then (D : ℝ) else 0) * p j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : X j ≤ (tau : ℝ) <;> simp [h]
  have hrhs : ∑ k : Fin 7, (P.coeff k : ℝ) * (∑ j : Fin n, p j * (X j) ^ k.val) =
      ∑ j : Fin n, P.evalR (X j) * p j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_seven]
    simp only [Poly6.coeff, Poly6.evalR, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 7).val = 3 from rfl, show (4 : Fin 7).val = 4 from rfl,
      show (5 : Fin 7).val = 5 from rfl, show (6 : Fin 7).val = 6 from rfl,
      pow_zero, pow_one, mul_one]
    ring
  rw [hlhs, hrhs]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hdual j) (hp j)

/-- **Continuous `Measure Ω` Putinar SOS Defect-Mass Majorant (`measure_putinar_sos_defect_le`):**
    For ANY probability measure `μ` on ANY measurable space `Ω`, ANY measurable observable
    `X : Ω → ℝ` bounded in `[-R, R]`, ANY defect threshold `τ`, and ANY verified degree-≤6
    Putinar SOS certificate `(P, certSupp, certDef)` with `D > 0`:
      `μ.real {ω | X ω ≤ τ} ≤ (1 / D) * ∑_{k=0}^6 P_k * ∫ ω, (X ω)^k ∂μ`. -/
theorem measure_putinar_sos_defect_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hXm : Measurable X) (R tau D : Int) (hD : 0 < D) (P : Poly6)
    (certSupp certDef : IntervalSOSCert)
    (hsupp : ∀ ω, -(R : ℝ) ≤ X ω ∧ X ω ≤ (R : ℝ))
    (hwSupp : certSupp.weightsNonneg = true)
    (hEqSupp : sosPoly (-R) R certSupp = P)
    (hwDef : certDef.weightsNonneg = true)
    (hEqDef : sosPoly (-R) tau certDef = P.subConst D) :
    μ.real {ω | X ω ≤ (tau : ℝ)} ≤
      (1 / (D : ℝ)) * ∑ k : Fin 7, (P.coeff k : ℝ) * (∫ ω, (X ω) ^ k.val ∂μ) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hS : MeasurableSet {ω | X ω ≤ (tau : ℝ)} :=
    measurableSet_le hXm measurable_const
  have hR_nn : (0 : ℝ) ≤ (R : ℝ) := by
    have hne : Nonempty Ω := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have h1 : μ Set.univ = 1 := measure_univ
      rw [Set.univ_eq_empty_iff.mpr hempty, measure_empty] at h1
      exact zero_ne_one h1
    have h0 := hsupp (Classical.arbitrary Ω)
    linarith
  have hXabs : ∀ ω, |X ω| ≤ (R : ℝ) := fun ω => abs_le.mpr (hsupp ω)
  have hint_pow : ∀ k : ℕ, Integrable (fun ω => (X ω) ^ k) μ := fun k =>
    Integrable.of_bound (hXm.pow_const k).aestronglyMeasurable ((R : ℝ) ^ k)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hXabs ω) k)
  have hpt : ∀ ω : Ω, ({ω | X ω ≤ (tau : ℝ)}.indicator (fun _ => (D : ℝ)) ω) ≤ P.evalR (X ω) := by
    intro ω
    have hloR : ((-R : Int) : ℝ) ≤ X ω := by rw [Int.cast_neg]; exact (hsupp ω).1
    by_cases hdef : X ω ≤ (tau : ℝ)
    · rw [Set.indicator_of_mem (show ω ∈ {ω | X ω ≤ (tau : ℝ)} from hdef)]
      have hge := evalR_sosPoly_nonneg (-R) tau certDef hwDef hloR hdef
      rw [hEqDef, Poly6.evalR_subConst] at hge
      linarith
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | X ω ≤ (tau : ℝ)} from hdef)]
      have hge := evalR_sosPoly_nonneg (-R) R certSupp hwSupp hloR (hsupp ω).2
      rw [hEqSupp] at hge
      exact hge
  have hint_ind : Integrable ({ω | X ω ≤ (tau : ℝ)}.indicator (fun _ => (D : ℝ))) μ :=
    (integrable_const (D : ℝ)).indicator hS
  have heval_eq : (fun ω => P.evalR (X ω)) =
      fun ω => ∑ k : Fin 7, (P.coeff k : ℝ) * (X ω) ^ k.val := by
    funext ω
    rw [Fin.sum_univ_seven]
    simp only [Poly6.coeff, Poly6.evalR, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 7).val = 3 from rfl, show (4 : Fin 7).val = 4 from rfl,
      show (5 : Fin 7).val = 5 from rfl, show (6 : Fin 7).val = 6 from rfl,
      pow_zero, pow_one, mul_one]
  have hint_eval : Integrable (fun ω => P.evalR (X ω)) μ := by
    rw [heval_eq]
    exact integrable_finsetSum Finset.univ fun k _ => (hint_pow k.val).const_mul _
  have hmono := integral_mono hint_ind hint_eval hpt
  have hlhs : ∫ ω, {ω | X ω ≤ (tau : ℝ)}.indicator (fun _ => (D : ℝ)) ω ∂μ =
      (D : ℝ) * μ.real {ω | X ω ≤ (tau : ℝ)} := by
    rw [integral_indicator_const _ hS, smul_eq_mul, mul_comm]
  have hrhs : ∫ ω, P.evalR (X ω) ∂μ =
      ∑ k : Fin 7, (P.coeff k : ℝ) * (∫ ω, (X ω) ^ k.val ∂μ) := by
    rw [heval_eq, integral_finsetSum _ (fun k _ => (hint_pow k.val).const_mul _)]
    refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  rw [hlhs, hrhs] at hmono
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hDpos]
  exact hmono

/-! ## Section 4: Exact Degree-4 (`2.5046%`) & Degree-6 (`2.1849%`) Putinar SOS Certificates on `[-6, 6]`, `τ = 2` -/

def deg4_D : Int := 246135219710390854976333612632320000
def deg4_poly : Poly6 :=
  ⟨913243710198786868913856480736784640, -446024366472973828201002765380056320,
   52318547882236922798742616466609760, 3247807401440890440548056411747920,
   -634045085650570886835254448898920, 0, 0⟩
def deg4_suppCert : IntervalSOSCert :=
  ⟨[(15004673260120935539267580, (113916, -42734, 3961, 0)),
    (3752126045203272020, (0, 2665986, -204563, 0)),
    (69038859055568104727914861180, (0, 0, 1, 0))],
   [(4066094694936714369394740, (70062, -14623, 0)),
    (225586933675088913214020175200, (0, 1, 0))]⟩
def deg4_defCert : IntervalSOSCert :=
  ⟨[(12284550518182668484197252, (139140, -65892, -1799, 0)),
    (27832589693281270953, (0, 7944712, -3886481, 0)),
    (10505524883720970134523984905655, (0, 0, 1, 0))],
   [(20417511098236137570968580, (41858, -3787, 0)),
    (811897160922439812518300398541640, (0, 1, 0))]⟩

def deg6_D : Int := 734315745174845920918926068532460341757939437636511211520000
def deg6_poly : Poly6 :=
  ⟨2974254136362566546941995174832164056747813949716984098360320,
   -1363573344640718399735270783843352989342982567674498784291840,
   27739117234972941165453598408289861845249568710162561251840,
   59639357025936675882781111204930332293794127566932019368960,
   -4925893140134117843355643139123516277899757705210200112000,
   -879885153763712303004384470621296197830452766226619497600,
   97599102479796090778428828376379311059321463374779462160⟩
def deg6_suppCert : IntervalSOSCert :=
  ⟨[(7168398099576736409818152217153906790990513083200, (592812, -119910, -19437, 3856)),
    (3563466729089192699996641647538740055080, (0, 1206981624, -460105932, 43422413)),
    (69196471914350147456690185135911360, (0, 0, 6784115433, -730042139)),
    (7038515863462311859806840214112712238282553801521080, (0, 0, 0, 1))],
   [(1587226186711444378922623538521895698900642449120, (89244, -33774, 3149)),
    (371483738503224616692765690089381112240749520, (0, 38454, -3551)),
    (4833540108101176588335797110229797396165635058006560, (0, 0, 1))]⟩
def deg6_defCert : IntervalSOSCert :=
  ⟨[(987262254888388060556814390163286773949239149760, (860868, -348786, -46953, 3047)),
    (225882091482058254447150246542646308601840, (0, 118008828, -13129788, -22794055)),
    (458411757299360910811335020117710909008, (0, 0, 54987870, 40066619)),
    (70712513668018317114140648542010838165316131570681392, (0, 0, 0, 1))],
   [(39909259542941319938222003326799126070824130065, (1774656, -157632, -10985)),
    (6416816381296413086355334355224667476540, (0, 597070056, 62312029)),
    (3779578230649229563227733876380715556690436463178595, (0, 0, 1))]⟩

theorem deg4_and_deg6_certs_valid :
    deg4_suppCert.weightsNonneg = true ∧
    sosPoly (-6) 6 deg4_suppCert = deg4_poly ∧
    deg4_defCert.weightsNonneg = true ∧
    sosPoly (-6) 2 deg4_defCert = deg4_poly.subConst deg4_D ∧
    deg6_suppCert.weightsNonneg = true ∧
    sosPoly (-6) 6 deg6_suppCert = deg6_poly ∧
    deg6_defCert.weightsNonneg = true ∧
    sosPoly (-6) 2 deg6_defCert = deg6_poly.subConst deg6_D := by
  decide

/-- **Continuous-Measure Degree-4 (`2.5046%`) & Degree-6 (`2.1849%`) Putinar SOS Defect Bounds:**
    For ANY probability measure `μ` on `Ω` and ANY measurable observable `X : Ω → ℝ` supported in
    `[-6, 6]` matching the benchmark 4D `SU(2)` staple moments `(1013/200, 5235/200, …, 4299495/200)`:
    1. Degree-4 SOS certifies `μ.real {ω | X ω ≤ 2} ≤ 12984103 / 518400000` (`≈ 2.5046%`),
    2. Degree-6 SOS certifies `μ.real {ω | X ω ≤ 2} ≤ 181226567 / 8294400000` (`≈ 2.1849%`),
    3. Both strictly beat Cantelli's `20831 / 396600` (`≈ 5.2524%`) AND enter the Wall 1
       Hawkins–Simon contracting cone (`< 1 / 32 = 3.125%`)! -/
theorem su2_deg4_deg6_putinar_defect_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hXm : Measurable X) (hsupp : ∀ ω, (-6 : ℝ) ≤ X ω ∧ X ω ≤ 6)
    (hm1 : ∫ ω, X ω ∂μ = 1013 / 200)
    (hm2 : ∫ ω, (X ω) ^ 2 ∂μ = 5235 / 200)
    (hm3 : ∫ ω, (X ω) ^ 3 ∂μ = 27479 / 200)
    (hm4 : ∫ ω, (X ω) ^ 4 ∂μ = 146247 / 200)
    (hm5 : ∫ ω, (X ω) ^ 5 ∂μ = 788303 / 200)
    (hm6 : ∫ ω, (X ω) ^ 6 ∂μ = 4299495 / 200) :
    μ.real {ω | X ω ≤ 2} ≤ 12984103 / 518400000 ∧
    μ.real {ω | X ω ≤ 2} ≤ 181226567 / 8294400000 ∧
    (181226567 / 8294400000 : ℝ) < 12984103 / 518400000 ∧
    (12984103 / 518400000 : ℝ) < 1 / 32 ∧
    (1 / 32 : ℝ) < 20831 / 396600 := by
  have hv := deg4_and_deg6_certs_valid
  have hm0 : ∫ _ω, (X _ω) ^ 0 ∂μ = 1 := by simp [probReal_univ]
  have hm1' : ∫ ω, (X ω) ^ 1 ∂μ = 1013 / 200 := by simpa using hm1
  have h4 := measure_putinar_sos_defect_le μ hXm 6 2 deg4_D (by decide) deg4_poly
    deg4_suppCert deg4_defCert hsupp hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1
  have h6 := measure_putinar_sos_defect_le μ hXm 6 2 deg6_D (by decide) deg6_poly
    deg6_suppCert deg6_defCert hsupp hv.2.2.2.2.1 hv.2.2.2.2.2.1 hv.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2
  rw [Fin.sum_univ_seven] at h4 h6
  simp only [Poly6.coeff, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 7).val = 3 from rfl, show (4 : Fin 7).val = 4 from rfl,
    show (5 : Fin 7).val = 5 from rfl, show (6 : Fin 7).val = 6 from rfl,
    hm0, hm1', hm2, hm3, hm4, hm5, hm6] at h4 h6
  refine ⟨le_trans h4 ?_, le_trans h6 ?_, by norm_num, by norm_num, by norm_num⟩
  · dsimp only [deg4_D, deg4_poly]; norm_num
  · dsimp only [deg6_D, deg6_poly]; norm_num

/-! ## Section 5: Wall 2 Direct Snap into `SU2GoodBadEventBulkScreeningBridge` -/

/-- **Wall 2 Direct Putinar SOS → `BulkInteriorScreeningContract` Bridge:**
    Whenever the crossing-invariant exceptional event `B` on the replica space
    `(ν.prod ν)` (`ν = twoExteriorJointLaw β v q r`) is contained in `{w | X w ≤ τ}` for a
    measurable observable `X` valued in `[-R, R]`, and a verified degree-≤6 Putinar SOS
    certificate `(P, certSupp, certDef)` gives moment majorant `M_sos` with
    `2 * ((t - 1) / (t + 1)) + 2 * M_sos < 1 / 24`, we directly construct
    `BulkInteriorScreeningContract d s N β v q r` on `condLaw5 β v`! -/
noncomputable def bulkInteriorScreeningContract_of_putinar_sos
    {d s N : ℕ} [NeZero s] [NeZero N] (β : ℝ)
    (v : Block d N × Fin d → SU2) (q r : Block d N) (hSep : ¬ InCollar q r)
    (ρ : Measure (((EL d s N q → SU2) × (EL d s N r → SU2)) ×
      ((EL d s N q → SU2) × (EL d s N r → SU2))))
    (d_rep c_rep : (((EL d s N q → SU2) × (EL d s N r → SU2)) ×
      ((EL d s N q → SU2) × (EL d s N r → SU2))) → ℝ≥0)
    (hd : Measurable d_rep) (hc : Measurable c_rep)
    (di : Integrable (fun w => (d_rep w : ℝ)) ρ)
    (ci : Integrable (fun w => (c_rep w : ℝ)) ρ)
    (hD_law : (twoExteriorJointLaw β v q r).prod (twoExteriorJointLaw β v q r) =
      ρ.withDensity (fun w => (d_rep w : ℝ≥0∞)))
    (hC_law : Measure.map cross ((twoExteriorJointLaw β v q r).prod (twoExteriorJointLaw β v q r)) =
      ρ.withDensity (fun w => (c_rep w : ℝ≥0∞)))
    {B : Set (((EL d s N q → SU2) × (EL d s N r → SU2)) ×
      ((EL d s N q → SU2) × (EL d s N r → SU2)))}
    (hB : MeasurableSet B) (hInv : ∀ w, cross w ∈ B ↔ w ∈ B)
    {t : ℝ} (ht : 1 ≤ t)
    (hgood_cr : ∀ w ∉ B,
      (d_rep w : ℝ) ≤ t * (c_rep w : ℝ) ∧ (c_rep w : ℝ) ≤ t * (d_rep w : ℝ))
    {X : (((EL d s N q → SU2) × (EL d s N r → SU2)) ×
      ((EL d s N q → SU2) × (EL d s N r → SU2))) → ℝ}
    (hXm : Measurable X) (R tau D : Int) (hD_pos : 0 < D) (P : Poly6)
    (certSupp certDef : IntervalSOSCert)
    (hsupp : ∀ w, -(R : ℝ) ≤ X w ∧ X w ≤ (R : ℝ))
    (hwSupp : certSupp.weightsNonneg = true)
    (hEqSupp : sosPoly (-R) R certSupp = P)
    (hwDef : certDef.weightsNonneg = true)
    (hEqDef : sosPoly (-R) tau certDef = P.subConst D)
    (hBsub : B ⊆ {w | X w ≤ (tau : ℝ)})
    (hlt_sos : 2 * ((t - 1) / (t + 1)) +
      2 * ((1 / (D : ℝ)) * ∑ k : Fin 7, (P.coeff k : ℝ) *
        (∫ w, (X w) ^ k.val ∂((twoExteriorJointLaw β v q r).prod (twoExteriorJointLaw β v q r)))) <
      bulkScreeningThreshold) :
    BulkInteriorScreeningContract d s N β v q r := by
  let ν := twoExteriorJointLaw (d := d) (s := s) (N := N) β v q r
  have hprob : IsProbabilityMeasure (ν.prod ν) := inferInstance
  have hsos := measure_putinar_sos_defect_le (ν.prod ν) hXm R tau D hD_pos P
    certSupp certDef hsupp hwSupp hEqSupp hwDef hEqDef
  have hmono : ((ν.prod ν) B).toReal ≤ (ν.prod ν).real {w | X w ≤ (tau : ℝ)} := by
    rw [Measure.real_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hBsub)
  have hlt : 2 * ((t - 1) / (t + 1)) + 2 * ((ν.prod ν) B).toReal < bulkScreeningThreshold := by
    linarith
  exact bulkInteriorScreeningContract_of_crossRatio_invariant β v q r hSep ρ d_rep c_rep
    hd hc di ci hD_law hC_law hB hInv ht hgood_cr hlt

/-- **Product-Replica Degree-6 Putinar SOS Budget Margin (`43×` Below `1 / 24`):**
    When a crossing-invariant product defect event `B = A × A` has per-replica defect mass
    bounded by the degree-6 Putinar SOS majorant `181226567 / 8294400000`, the replica tail
    `2 * (p_def)^2 < 1 / 1000 < 1 / 24 = bulkScreeningThreshold` (leaving `> 97.7%` of the
    screening budget for the good-set cross-ratio `t`)! -/
theorem product_defect_deg6_sos_margin_lt_bulkThreshold
    {p_def : ℝ} (hp_nn : 0 ≤ p_def) (hp_le : p_def ≤ 181226567 / 8294400000) :
    2 * p_def ^ 2 < 1 / 1000 ∧ (1 / 1000 : ℝ) < bulkScreeningThreshold := by
  have hsq : p_def ^ 2 ≤ (181226567 / 8294400000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hp_nn hp_le 2
  unfold bulkScreeningThreshold
  constructor
  · norm_num at hsq; linarith
  · norm_num

#print axioms MathIR.YM.SU2HawkinsSimonPutinarSOSContractionBridge.perron_frobenius_hawkins_simon_phase_diagram_equiv
#print axioms MathIR.YM.SU2HawkinsSimonPutinarSOSContractionBridge.hawkins_simon_real_phase_diagram_equiv
#print axioms MathIR.YM.SU2HawkinsSimonPutinarSOSContractionBridge.wall1_hawkins_simon_defect_ceilings
#print axioms MathIR.YM.SU2HawkinsSimonPutinarSOSContractionBridge.cantelli_fails_hawkins_simon_cone
#print axioms MathIR.YM.SU2HawkinsSimonPutinarSOSContractionBridge.su2_sos_sharp_cayley_rg_rates
#print axioms MathIR.YM.SU2HawkinsSimonPutinarSOSContractionBridge.putinar_sos_as_farkas_dual_certificate
#print axioms MathIR.YM.SU2HawkinsSimonPutinarSOSContractionBridge.measure_putinar_sos_defect_le
#print axioms MathIR.YM.SU2HawkinsSimonPutinarSOSContractionBridge.su2_deg4_deg6_putinar_defect_bounds
#print axioms MathIR.YM.SU2HawkinsSimonPutinarSOSContractionBridge.bulkInteriorScreeningContract_of_putinar_sos
#print axioms MathIR.YM.SU2HawkinsSimonPutinarSOSContractionBridge.product_defect_deg6_sos_margin_lt_bulkThreshold

end MathIR.YM.SU2HawkinsSimonPutinarSOSContractionBridge
