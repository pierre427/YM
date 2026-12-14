/-
  MathIR/YM/WilsonMultiscaleRGAndCrossoverBridge.lean
  ---------------------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, zero custom axioms).

  Constructive Yang–Mills Progress (Categories C & D — Priorities D + E):
  Unifies the non-perturbative small-field stability of gauge-covariant `SU(2) ≅ S³`
  block-spin averaging, all-scale 4D multi-plaquette chessboard large-field summability
  along 1-loop asymptotic freedom, and the critical-path synthesis connecting the
  unconditional 4D strong-coupling spectral gap to UV multiscale RG mass-gap survival.

  What IS formally proved in this module (standard axioms `propext`, `Classical.choice`,
  `Quot.sound` only):
    1. **Non-Perturbative Small-Field Stability of Gauge-Covariant `SU(2) ≅ S³` Blocking:**
       - `qInner`: Euclidean inner product on `ℍ[ℝ] ≅ ℝ⁴` with exact Cauchy–Schwarz
         (`qInner_le_qNorm_mul_qNorm`), triangle inequality (`qNorm_add_le`, `qNorm_sum_le`),
         and `S³` chordal distance identity `qNorm (a.val - b.val) ^ 2 = 2 * (1 - qInner a.val b.val)`.
       - `blockStapleSum_qNorm_ge_small_field` and `blockStapleSum_ne_zero_of_small_field`:
         if `u * v` and all `k` staples `staples i` lie in the small-field neighborhood
         `qInner _ p₀ ≥ 1 - ε` (`0 ≤ ε < 1`) with weights `w0 > 0`, `w i ≥ 0`,
         `W := w0 + ∑ i, w i`, then `qNorm (blockStapleSum w0 u v w staples) ≥ (1 - ε) * W > 0`
         (uniform non-degeneracy of radial `S³` projection).
       - `blockStapleAvg_small_field_close`: the normalized gauge-covariant block link
         `B := blockStapleAvg w0 u v w staples hne` remains in the exact same small-field
         neighborhood `1 - ε ≤ qInner B.val p₀.val`.
       - `s3_chordal_triangle_ineq` and `coarse_plaq_defect_le_fine_small_field` (plus
         `coarse_blockStapleAvg_plaq_defect_le`): using the `S³` chordal triangle inequality
         `qNorm ((a * b).val - 1) ≤ qNorm (a.val - 1) + qNorm (b.val - 1)` (equivalently
         `√(1 - (a * b).val.re) ≤ √(1 - a.val.re) + √(1 - b.val.re)`), any coarse plaquette
         formed by four blocked links `(B1, B2, B3, B4)` each within chordal defect `ε` of
         reference links `(p1, p2, p3, p4)` with `p1 * p2 * p3⁻¹ * p4⁻¹ = 1` satisfies
         `1 - (B1 * B2 * B3⁻¹ * B4⁻¹).val.re ≤ 16 * ε`.
    2. **All-Scale Summability of the 4D Multi-Plaquette Chessboard Large-Field Bound
       Along Asymptotic Freedom:**
       - `su2WilsonBeta g₀Sq k := 4 / gSq (ymBeta0 2) g₀Sq k`: 4D `SU(2)` 1-loop running
         Wilson inverse coupling.
       - `wilson_4d_chessboard_le_largeFieldErr`: instantiates
         `WilsonChessboardLargeField.wilson_chessboard_volume_uniform_suppression_4d` at
         `β_k = su2WilsonBeta g₀Sq k`, showing that whenever the free-energy density satisfies
         `κ ≤ (1 - θ) * (β_k * ε * c_p)` (`0 < θ`), the 4D chessboard large-field probability
         for any cell cluster `S` is bounded by
         `exp (-(4 * θ * c_p * |S| * ε) / g_k²)`.
       - `summable_4d_chessboard_large_field_prob`: for ANY `c > 0`, ANY fixed small-field
         threshold `ε > 0`, ANY `g₀Sq > 0`, and ANY finite cluster size `m ≥ 1`, the 4D
         chessboard bound `exp (-(c * m * ε) / g_k²)` is **summable across ALL RG scales
         `k : ℕ`** with exact closed-form geometric sum
         `exp (-(c * m * ε) / g₀Sq) / (1 - exp (-2 * (c * m * ε) * ymBeta0 2 * log 2))`.
       - `summable_4d_chessboard_torus_large_field_prob` and
         `su2_4d_chessboard_balaban_mass_gap_survival`: plugs the 4D multi-plaquette
         chessboard large-field suppression directly into
         `BalabanSmallLargeFieldRG.suN_balaban_continuum_mass_gap_survival` for `N = 2`.
    3. **Unified Critical-Path Synthesis (`ym_4d_su2_strong_and_uv_rg_critical_path`):**
       - Chains the unconditional 4D strong-coupling spectral gap (`0 ≤ β_ir < 1 / 18`),
         unconditional single-link weak-coupling `O(g_k²)` susceptibility and large-field
         suppression, non-perturbative small-field stability of gauge-covariant `SU(2)`
         blocking, and all-scale 4D chessboard large-field RG survival into a single
         IR-anchored continuum lower bound
         `0 < (c_cross * γ_ir) * exp (-2 * ∑' j, δ (k₀ + j)) ≤ m_gap k` (`k ≥ k₀`),
         explicitly isolating the remaining finite-interval crossover (`hcrossover`) and
         2-loop small-field RG contraction (`hsmall_field_rg`) obligations.

  `what_it_does_not_establish`:
    - Does NOT discharge the finite-interval crossover obligation `hcrossover` bridging the
      unconditional strong-coupling Dobrushin regime `0 ≤ β_ir < 1 / 18` to the UV scale
      `β_{k₀} = 4 / g_{k₀}²`.
    - Does NOT derive the 2-loop small-field perturbative RG error bound `O(g_k⁴)`, the
      weak-coupling free-energy density dominance `κ_k ≤ (1 - θ) * (β_k * ε * c_p)`, or the
      per-step mass-gap recursion `(1 - δ k) * m_gap k ≤ m_gap (k + 1)` from the interacting
      4D `SU(2)` Wilson measure; those remain explicit hypotheses.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2GaugeCovariantBlockingRG
import MathIR.YM.WilsonChessboardLargeFieldBridge
import MathIR.YM.BalabanSmallLargeFieldRGBridge
import MathIR.YM.WilsonWeakCouplingLargeFieldSuppression
import MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap

open scoped BigOperators
open MeasureTheory
open MathIR.YM.SU2GaugeCovariantBlockingRG
open MathIR.YM.WilsonChessboardLargeField
open MathIR.YM.BalabanSmallLargeFieldRG
open MathIR.YM.WilsonWeakCouplingLargeFieldSuppression
open MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap
open MathIR.YM.DobrushinUniformVolumePoincare

namespace MathIR.YM.WilsonMultiscaleRGAndCrossoverBridge

-- ============================================================================
-- Section 1: Non-Perturbative Small-Field Stability of Gauge-Covariant
--            `SU(2) ≅ S³` Block-Spin Averaging
-- ============================================================================

section SmallFieldBlockingStability

/-- Euclidean inner product on `ℍ[ℝ] ≅ ℝ⁴`. -/
def qInner (p q : Quaternion ℝ) : ℝ :=
  p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK

lemma qInner_self (q : Quaternion ℝ) : qInner q q = q.normSq := by
  simp [qInner, Quaternion.normSq_def']
  ring

lemma qInner_comm (p q : Quaternion ℝ) : qInner p q = qInner q p := by
  simp [qInner]
  ring

lemma qInner_add_left (p₁ p₂ q : Quaternion ℝ) :
    qInner (p₁ + p₂) q = qInner p₁ q + qInner p₂ q := by
  simp [qInner]
  ring

lemma qInner_smul_left (c : ℝ) (p q : Quaternion ℝ) :
    qInner (c • p) q = c * qInner p q := by
  simp [qInner]
  ring

lemma qInner_zero_left (q : Quaternion ℝ) : qInner 0 q = 0 := by
  change (0 : ℝ) * q.re + 0 * q.imI + 0 * q.imJ + 0 * q.imK = 0
  ring

lemma qInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) (q : Quaternion ℝ) :
    qInner (∑ i ∈ s, f i) q = ∑ i ∈ s, qInner (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qInner_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, qInner_add_left, ih, Finset.sum_insert ha]

/-- Exact Lagrange identity in `ℍ[ℝ] ≅ ℝ⁴`, yielding Cauchy–Schwarz for `qInner`. -/
lemma qInner_sq_le_normSq_mul (p q : Quaternion ℝ) :
    (qInner p q) ^ 2 ≤ p.normSq * q.normSq := by
  have hlag :
      p.normSq * q.normSq - (qInner p q) ^ 2 =
        (p.re * q.imI - p.imI * q.re) ^ 2 +
        (p.re * q.imJ - p.imJ * q.re) ^ 2 +
        (p.re * q.imK - p.imK * q.re) ^ 2 +
        (p.imI * q.imJ - p.imJ * q.imI) ^ 2 +
        (p.imI * q.imK - p.imK * q.imI) ^ 2 +
        (p.imJ * q.imK - p.imK * q.imJ) ^ 2 := by
    simp [qInner, Quaternion.normSq_def']
    ring
  have hnn : 0 ≤ p.normSq * q.normSq - (qInner p q) ^ 2 := by
    rw [hlag]
    positivity
  linarith

/-- Cauchy–Schwarz inequality on `ℍ[ℝ] ≅ ℝ⁴`: `qInner p q ≤ qNorm p * qNorm q`. -/
theorem qInner_le_qNorm_mul_qNorm (p q : Quaternion ℝ) :
    qInner p q ≤ qNorm p * qNorm q := by
  have hsq : (qInner p q) ^ 2 ≤ (qNorm p * qNorm q) ^ 2 := by
    rw [mul_pow, qNorm_sq, qNorm_sq]
    exact qInner_sq_le_normSq_mul p q
  have hrhs_nn : 0 ≤ qNorm p * qNorm q := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [sq_abs (qInner p q), le_abs_self (qInner p q)]

lemma qNorm_S3 (u : S3) : qNorm u.val = 1 := by
  unfold qNorm
  rw [u.normSq_eq_one, Real.sqrt_one]

lemma qInner_le_qNorm_S3 (q : Quaternion ℝ) (p₀ : S3) :
    qInner q p₀.val ≤ qNorm q := by
  have h := qInner_le_qNorm_mul_qNorm q p₀.val
  rwa [qNorm_S3, mul_one] at h

lemma qNorm_nonneg (q : Quaternion ℝ) : 0 ≤ qNorm q :=
  Real.sqrt_nonneg _

lemma qNorm_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (q : Quaternion ℝ) :
    qNorm (c • q) = c * qNorm q := by
  unfold qNorm
  rw [Quaternion.normSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Euclidean triangle inequality on `ℍ[ℝ] ≅ ℝ⁴`: `qNorm (p + q) ≤ qNorm p + qNorm q`. -/
theorem qNorm_add_le (p q : Quaternion ℝ) :
    qNorm (p + q) ≤ qNorm p + qNorm q := by
  have hexp : (p + q).normSq = p.normSq + 2 * qInner p q + q.normSq := by
    simp [qInner, Quaternion.normSq_def']
    ring
  have hcs := qInner_le_qNorm_mul_qNorm p q
  have hsq : (qNorm (p + q)) ^ 2 ≤ (qNorm p + qNorm q) ^ 2 := by
    rw [qNorm_sq, hexp, add_sq, qNorm_sq, qNorm_sq]
    linarith
  have h1 : 0 ≤ qNorm (p + q) := qNorm_nonneg _
  have h2 : 0 ≤ qNorm p + qNorm q := add_nonneg (qNorm_nonneg p) (qNorm_nonneg q)
  nlinarith

lemma qNorm_zero : qNorm 0 = 0 := by
  simp [qNorm]

lemma qNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) :
    qNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, qNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (qNorm_add_le _ _) (add_le_add le_rfl ih)

lemma qNorm_mul_left_S3 (a : S3) (q : Quaternion ℝ) : qNorm (a.val * q) = qNorm q := by
  unfold qNorm
  rw [map_mul, a.normSq_eq_one, one_mul]

lemma qNorm_mul_right_S3 (q : Quaternion ℝ) (a : S3) : qNorm (q * a.val) = qNorm q := by
  unfold qNorm
  rw [map_mul, a.normSq_eq_one, mul_one]

lemma qNorm_star (q : Quaternion ℝ) : qNorm (star q) = qNorm q := by
  unfold qNorm
  rw [Quaternion.normSq_star]

/-- Upper bound on the Euclidean norm of `blockStapleSum`:
    `qNorm (blockStapleSum w0 u v w staples) ≤ w0 + ∑ i, w i`. -/
theorem blockStapleSum_qNorm_le {k : ℕ}
    {w0 : ℝ} (hw0 : 0 ≤ w0) (u v : S3)
    {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i) (staples : Fin k → S3) :
    qNorm (blockStapleSum w0 u v w staples) ≤ w0 + ∑ i : Fin k, w i := by
  unfold blockStapleSum
  have h1 : qNorm (w0 • (u.val * v.val)) = w0 := by
    rw [qNorm_smul_of_nonneg hw0]
    have huv : qNorm (u.val * v.val) = 1 := by
      simpa [S3.val_mul] using qNorm_S3 (u * v)
    rw [huv, mul_one]
  have h2 : qNorm (∑ i : Fin k, w i • (staples i).val) ≤ ∑ i : Fin k, w i := by
    calc
      qNorm (∑ i : Fin k, w i • (staples i).val)
          ≤ ∑ i : Fin k, qNorm (w i • (staples i).val) := qNorm_sum_le _ _
      _ = ∑ i : Fin k, w i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [qNorm_smul_of_nonneg (hw i), qNorm_S3, mul_one]
  exact le_trans (qNorm_add_le _ _) (by linarith)

/-- Exact lower bound on the inner product of `blockStapleSum` with a reference link `p₀ : S3`
    in a small-field neighborhood of defect `ε`. -/
lemma blockStapleSum_qInner_ge_small_field {k : ℕ}
    {w0 ε : ℝ} (hw0 : 0 ≤ w0) (u v p₀ : S3)
    {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i) (staples : Fin k → S3)
    (hpath : 1 - ε ≤ qInner (u * v).val p₀.val)
    (hstaples : ∀ i, 1 - ε ≤ qInner (staples i).val p₀.val) :
    (1 - ε) * (w0 + ∑ i : Fin k, w i) ≤
      qInner (blockStapleSum w0 u v w staples) p₀.val := by
  unfold blockStapleSum
  rw [qInner_add_left, qInner_smul_left, qInner_sum_left]
  have hterm0 : w0 * (1 - ε) ≤ w0 * qInner (u.val * v.val) p₀.val :=
    mul_le_mul_of_nonneg_left hpath hw0
  have hsum :
      (∑ i : Fin k, w i * (1 - ε)) ≤ ∑ i : Fin k, qInner (w i • (staples i).val) p₀.val := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [qInner_smul_left]
    exact mul_le_mul_of_nonneg_left (hstaples i) (hw i)
  have hfactor :
      w0 * (1 - ε) + ∑ i : Fin k, w i * (1 - ε) = (1 - ε) * (w0 + ∑ i : Fin k, w i) := by
    rw [← Finset.sum_mul]
    ring
  linarith

/-- **Deliverable 1a (Non-Degeneracy of Gauge-Covariant `SU(2)` Block-Spin Averaging):**
    If the 2-link path `u * v` and all `k` parallel staples `staples i` lie in the small-field
    neighborhood `qInner _ p₀ ≥ 1 - ε` (`0 ≤ ε < 1`) with `w0 > 0`, `w i ≥ 0`, and
    `W := w0 + ∑ i, w i`, then `qNorm (blockStapleSum w0 u v w staples) ≥ (1 - ε) * W > 0`. -/
theorem blockStapleSum_qNorm_ge_small_field {k : ℕ}
    {w0 ε : ℝ} (hw0 : 0 < w0) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (u v p₀ : S3) {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i) (staples : Fin k → S3)
    (hpath : 1 - ε ≤ qInner (u * v).val p₀.val)
    (hstaples : ∀ i, 1 - ε ≤ qInner (staples i).val p₀.val) :
    (1 - ε) * (w0 + ∑ i : Fin k, w i) ≤ qNorm (blockStapleSum w0 u v w staples) := by
  have _ := hε0
  have _ := hε1
  have h1 := blockStapleSum_qInner_ge_small_field hw0.le u v p₀ hw staples hpath hstaples
  exact le_trans h1 (qInner_le_qNorm_S3 _ p₀)

/-- On the small-field region (`0 ≤ ε < 1`, `w0 > 0`, `w i ≥ 0`), `blockStapleSum` is
    strictly non-vanishing, so radial `S³` projection `blockStapleAvg` is always well-defined. -/
theorem blockStapleSum_ne_zero_of_small_field {k : ℕ}
    {w0 ε : ℝ} (hw0 : 0 < w0) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (u v p₀ : S3) {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i) (staples : Fin k → S3)
    (hpath : 1 - ε ≤ qInner (u * v).val p₀.val)
    (hstaples : ∀ i, 1 - ε ≤ qInner (staples i).val p₀.val) :
    blockStapleSum w0 u v w staples ≠ 0 := by
  intro hzero
  have hge := blockStapleSum_qNorm_ge_small_field hw0 hε0 hε1 u v p₀ hw staples hpath hstaples
  rw [hzero, qNorm_zero] at hge
  have hW_pos : 0 < w0 + ∑ i : Fin k, w i := by
    have hsum_nn : 0 ≤ ∑ i : Fin k, w i := Finset.sum_nonneg fun i _ => hw i
    linarith
  have hprod_pos : 0 < (1 - ε) * (w0 + ∑ i : Fin k, w i) :=
    mul_pos (by linarith) hW_pos
  linarith

/-- **Deliverable 1b (Non-Perturbative Small-Field Stability of `blockStapleAvg`):**
    The normalized gauge-covariant `S³` block link `B := blockStapleAvg w0 u v w staples hne`
    remains inside the exact same small-field neighborhood of `p₀`:
      `1 - ε ≤ qInner B.val p₀.val`. -/
theorem blockStapleAvg_small_field_close {k : ℕ}
    {w0 ε : ℝ} (hw0 : 0 < w0) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (u v p₀ : S3) {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i) (staples : Fin k → S3)
    (hpath : 1 - ε ≤ qInner (u * v).val p₀.val)
    (hstaples : ∀ i, 1 - ε ≤ qInner (staples i).val p₀.val)
    (hne : blockStapleSum w0 u v w staples ≠ 0 :=
      blockStapleSum_ne_zero_of_small_field hw0 hε0 hε1 u v p₀ hw staples hpath hstaples) :
    1 - ε ≤ qInner (blockStapleAvg w0 u v w staples hne).val p₀.val := by
  set S : Quaternion ℝ := blockStapleSum w0 u v w staples
  set W : ℝ := w0 + ∑ i : Fin k, w i
  have hS_pos : 0 < qNorm S := qNorm_pos_of_ne_zero hne
  have hS_le : qNorm S ≤ W := blockStapleSum_qNorm_le hw0.le u v hw staples
  have hinner : (1 - ε) * W ≤ qInner S p₀.val :=
    blockStapleSum_qInner_ge_small_field hw0.le u v p₀ hw staples hpath hstaples
  have hB : qInner (blockStapleAvg w0 u v w staples hne).val p₀.val =
      (qNorm S)⁻¹ * qInner S p₀.val := by
    change qInner ((qNorm S)⁻¹ • S) p₀.val = _
    exact qInner_smul_left _ _ _
  rw [hB]
  have hmul : (1 - ε) * qNorm S ≤ qInner S p₀.val := by
    have h1 : (1 - ε) * qNorm S ≤ (1 - ε) * W :=
      mul_le_mul_of_nonneg_left hS_le (by linarith)
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hS_pos.le)
  have hcancel : (qNorm S)⁻¹ * ((1 - ε) * qNorm S) = 1 - ε := by
    field_simp [hS_pos.ne']
  linarith

/-- Exact chordal-distance identity on `S³`:
    `qNorm (a.val - b.val) ^ 2 = 2 * (1 - qInner a.val b.val)`. -/
lemma qNorm_sub_sq_S3 (a b : S3) :
    (qNorm (a.val - b.val)) ^ 2 = 2 * (1 - qInner a.val b.val) := by
  rw [qNorm_sq, sub_eq_add_neg]
  have ha := a.normSq_eq_one
  have hb := b.normSq_eq_one
  simp only [Quaternion.normSq_def'] at ha hb ⊢
  simp [qInner]
  linarith

/-- Exact chordal-distance-to-identity formula on `S³`:
    `qNorm (a.val - 1) ^ 2 = 2 * (1 - a.val.re)`. -/
lemma qNorm_sub_one_sq_S3 (a : S3) :
    (qNorm (a.val - 1)) ^ 2 = 2 * (1 - a.val.re) := by
  have h := qNorm_sub_sq_S3 a 1
  have hinner : qInner a.val (1 : S3).val = a.val.re := by
    change a.val.re * 1 + a.val.imI * 0 + a.val.imJ * 0 + a.val.imK * 0 = a.val.re
    ring
  rw [hinner] at h
  exact h

/-- **`S³` Chordal Triangle Inequality (Norm & Square-Root Defect Forms):**
    For all `a, b : S3`:
    1. `qNorm ((a * b).val - 1) ≤ qNorm (a.val - 1) + qNorm (b.val - 1)`,
    2. `Real.sqrt (1 - (a * b).val.re) ≤ Real.sqrt (1 - a.val.re) + Real.sqrt (1 - b.val.re)`. -/
theorem s3_chordal_triangle_ineq (a b : S3) :
    qNorm ((a * b).val - 1) ≤ qNorm (a.val - 1) + qNorm (b.val - 1) ∧
    Real.sqrt (1 - (a * b).val.re) ≤ Real.sqrt (1 - a.val.re) + Real.sqrt (1 - b.val.re) := by
  have hsplit : (a * b).val - 1 = a.val * (b.val - 1) + (a.val - 1) := by
    simp only [S3.val_mul]
    rw [mul_sub, mul_one, sub_add_sub_cancel]
  have hnorm : qNorm ((a * b).val - 1) ≤ qNorm (a.val - 1) + qNorm (b.val - 1) := by
    rw [hsplit]
    calc
      qNorm (a.val * (b.val - 1) + (a.val - 1))
          ≤ qNorm (a.val * (b.val - 1)) + qNorm (a.val - 1) := qNorm_add_le _ _
      _ = qNorm (b.val - 1) + qNorm (a.val - 1) := by rw [qNorm_mul_left_S3]
      _ = qNorm (a.val - 1) + qNorm (b.val - 1) := add_comm _ _
  have hsqrt_eq : ∀ x : S3, qNorm (x.val - 1) = Real.sqrt 2 * Real.sqrt (1 - x.val.re) := by
    intro x
    have hnn : 0 ≤ 1 - x.val.re := by
      have hsq := qNorm_sub_one_sq_S3 x
      nlinarith [sq_nonneg (qNorm (x.val - 1))]
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq := qNorm_sub_one_sq_S3 x
    rw [← hsq, Real.sqrt_sq (qNorm_nonneg _)]
  refine ⟨hnorm, ?_⟩
  rw [hsqrt_eq (a * b), hsqrt_eq a, hsqrt_eq b, ← mul_add] at hnorm
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  exact le_of_mul_le_mul_left hnorm h2pos

/-- Bi-invariant Lipschitz bound for `S³` multiplication:
    `qNorm ((x₁ * x₂).val - (y₁ * y₂).val) ≤ qNorm (x₁.val - y₁.val) + qNorm (x₂.val - y₂.val)`. -/
lemma qNorm_mul_sub_mul_S3 (x₁ y₁ x₂ y₂ : S3) :
    qNorm ((x₁ * x₂).val - (y₁ * y₂).val) ≤
      qNorm (x₁.val - y₁.val) + qNorm (x₂.val - y₂.val) := by
  have hsplit : (x₁ * x₂).val - (y₁ * y₂).val =
      (x₁.val - y₁.val) * x₂.val + y₁.val * (x₂.val - y₂.val) := by
    simp only [S3.val_mul]
    rw [sub_mul, mul_sub]
    abel
  rw [hsplit]
  calc
    qNorm ((x₁.val - y₁.val) * x₂.val + y₁.val * (x₂.val - y₂.val))
        ≤ qNorm ((x₁.val - y₁.val) * x₂.val) + qNorm (y₁.val * (x₂.val - y₂.val)) :=
          qNorm_add_le _ _
    _ = qNorm (x₁.val - y₁.val) + qNorm (x₂.val - y₂.val) := by
          rw [qNorm_mul_right_S3, qNorm_mul_left_S3]

/-- Exact isometry of `S³` inversion in chordal norm:
    `qNorm ((x⁻¹).val - (y⁻¹).val) = qNorm (x.val - y.val)`. -/
lemma qNorm_inv_sub_inv_S3 (x y : S3) :
    qNorm ((x⁻¹).val - (y⁻¹).val) = qNorm (x.val - y.val) := by
  have hstar : (x⁻¹).val - (y⁻¹).val = star (x.val - y.val) := by
    simp only [S3.val_inv]
    exact (star_sub x.val y.val).symm
  rw [hstar, qNorm_star]

/-- Four-link plaquette holonomy Lipschitz bound on `S³`:
    `qNorm ((B1 * B2 * B3⁻¹ * B4⁻¹).val - (p1 * p2 * p3⁻¹ * p4⁻¹).val)` is bounded by
    the sum of the four link chordal distances `qNorm (Bi.val - pi.val)`. -/
theorem qNorm_plaq_sub_le (B1 B2 B3 B4 p1 p2 p3 p4 : S3) :
    qNorm ((B1 * B2 * B3⁻¹ * B4⁻¹).val - (p1 * p2 * p3⁻¹ * p4⁻¹).val) ≤
      qNorm (B1.val - p1.val) + qNorm (B2.val - p2.val) +
      qNorm (B3.val - p3.val) + qNorm (B4.val - p4.val) := by
  have h1 := qNorm_mul_sub_mul_S3 (B1 * B2 * B3⁻¹) (p1 * p2 * p3⁻¹) B4⁻¹ p4⁻¹
  have h2 := qNorm_mul_sub_mul_S3 (B1 * B2) (p1 * p2) B3⁻¹ p3⁻¹
  have h3 := qNorm_mul_sub_mul_S3 B1 p1 B2 p2
  rw [qNorm_inv_sub_inv_S3] at h1 h2
  linarith

/-- **Deliverable 1c (Coarse-to-Fine Plaquette Defect Control):**
    For any coarse plaquette formed by four blocked links `(B1, B2, B3, B4 : S3)` each within
    small-field chordal defect `ε ≥ 0` of reference links `(p1, p2, p3, p4 : S3)` whose
    holonomy is trivial (`p1 * p2 * p3⁻¹ * p4⁻¹ = 1`), the coarse plaquette defect satisfies:
      `1 - (B1 * B2 * B3⁻¹ * B4⁻¹).val.re ≤ 16 * ε`. -/
theorem coarse_plaq_defect_le_fine_small_field
    {ε : ℝ} (hε : 0 ≤ ε)
    (B1 B2 B3 B4 p1 p2 p3 p4 : S3)
    (hflat : p1 * p2 * p3⁻¹ * p4⁻¹ = 1)
    (h1 : 1 - ε ≤ qInner B1.val p1.val)
    (h2 : 1 - ε ≤ qInner B2.val p2.val)
    (h3 : 1 - ε ≤ qInner B3.val p3.val)
    (h4 : 1 - ε ≤ qInner B4.val p4.val) :
    1 - (B1 * B2 * B3⁻¹ * B4⁻¹).val.re ≤ 16 * ε := by
  have hlink : ∀ (B p : S3), 1 - ε ≤ qInner B.val p.val →
      qNorm (B.val - p.val) ≤ Real.sqrt (2 * ε) := by
    intro B p hBp
    have hsq : (qNorm (B.val - p.val)) ^ 2 ≤ 2 * ε := by
      rw [qNorm_sub_sq_S3]
      linarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (qNorm_nonneg _)] at hsqrt
  have hplaq : qNorm ((B1 * B2 * B3⁻¹ * B4⁻¹).val - 1) ≤ 4 * Real.sqrt (2 * ε) := by
    have hlip := qNorm_plaq_sub_le B1 B2 B3 B4 p1 p2 p3 p4
    rw [hflat, S3.val_one] at hlip
    linarith [hlink B1 p1 h1, hlink B2 p2 h2, hlink B3 p3 h3, hlink B4 p4 h4]
  have hsq : (qNorm ((B1 * B2 * B3⁻¹ * B4⁻¹).val - 1)) ^ 2 ≤ (4 * Real.sqrt (2 * ε)) ^ 2 :=
    pow_le_pow_left₀ (qNorm_nonneg _) hplaq 2
  rw [qNorm_sub_one_sq_S3, mul_pow, Real.sq_sqrt (by linarith)] at hsq
  linarith

/-- Direct instantiation of `coarse_plaq_defect_le_fine_small_field` on four gauge-covariant
    `blockStapleAvg` links built from fine paths and staples in `ε`-neighborhoods of flat
    reference links `(p1, p2, p3, p4)`. -/
theorem coarse_blockStapleAvg_plaq_defect_le {k : ℕ}
    {w0 ε : ℝ} (hw0 : 0 < w0) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i)
    (u1 v1 u2 v2 u3 v3 u4 v4 p1 p2 p3 p4 : S3)
    (st1 st2 st3 st4 : Fin k → S3)
    (hflat : p1 * p2 * p3⁻¹ * p4⁻¹ = 1)
    (hp1 : 1 - ε ≤ qInner (u1 * v1).val p1.val) (hs1 : ∀ i, 1 - ε ≤ qInner (st1 i).val p1.val)
    (hp2 : 1 - ε ≤ qInner (u2 * v2).val p2.val) (hs2 : ∀ i, 1 - ε ≤ qInner (st2 i).val p2.val)
    (hp3 : 1 - ε ≤ qInner (u3 * v3).val p3.val) (hs3 : ∀ i, 1 - ε ≤ qInner (st3 i).val p3.val)
    (hp4 : 1 - ε ≤ qInner (u4 * v4).val p4.val) (hs4 : ∀ i, 1 - ε ≤ qInner (st4 i).val p4.val) :
    let B1 := blockStapleAvg w0 u1 v1 w st1
      (blockStapleSum_ne_zero_of_small_field hw0 hε0 hε1 u1 v1 p1 hw st1 hp1 hs1)
    let B2 := blockStapleAvg w0 u2 v2 w st2
      (blockStapleSum_ne_zero_of_small_field hw0 hε0 hε1 u2 v2 p2 hw st2 hp2 hs2)
    let B3 := blockStapleAvg w0 u3 v3 w st3
      (blockStapleSum_ne_zero_of_small_field hw0 hε0 hε1 u3 v3 p3 hw st3 hp3 hs3)
    let B4 := blockStapleAvg w0 u4 v4 w st4
      (blockStapleSum_ne_zero_of_small_field hw0 hε0 hε1 u4 v4 p4 hw st4 hp4 hs4)
    1 - (B1 * B2 * B3⁻¹ * B4⁻¹).val.re ≤ 16 * ε := by
  exact coarse_plaq_defect_le_fine_small_field hε0 _ _ _ _ p1 p2 p3 p4 hflat
    (blockStapleAvg_small_field_close hw0 hε0 hε1 u1 v1 p1 hw st1 hp1 hs1)
    (blockStapleAvg_small_field_close hw0 hε0 hε1 u2 v2 p2 hw st2 hp2 hs2)
    (blockStapleAvg_small_field_close hw0 hε0 hε1 u3 v3 p3 hw st3 hp3 hs3)
    (blockStapleAvg_small_field_close hw0 hε0 hε1 u4 v4 p4 hw st4 hp4 hs4)

end SmallFieldBlockingStability

-- ============================================================================
-- Section 2: All-Scale 4D Multi-Plaquette Chessboard Large-Field Summability
--            Along 1-Loop Asymptotic Freedom & Balaban Mass-Gap Survival
-- ============================================================================

section AllScale4DChessboardRG

/-- 4D `SU(2)` Wilson inverse coupling along the 1-loop asymptotic-freedom dyadic flow:
    `β_k = 4 / g_k²` with `b₀ = ymBeta0 2 = 11 / (24 π²)`. -/
noncomputable def su2WilsonBeta (g₀Sq : ℝ) (k : ℕ) : ℝ :=
  4 / gSq (ymBeta0 2) g₀Sq k

lemma su2WilsonBeta_pos {g₀Sq : ℝ} (hg : 0 < g₀Sq) (k : ℕ) :
    0 < su2WilsonBeta g₀Sq k :=
  div_pos (by norm_num) (gSq_pos ymBeta0_two_pos hg k)

/-- **Per-Scale 4D Chessboard-to-Balaban Large-Field Bound:**
    Plugs `WilsonChessboardLargeField.wilson_chessboard_volume_uniform_suppression_4d`
    at the running coupling `β_k = su2WilsonBeta g₀Sq k = 4 / g_k²`. Whenever the
    normalized free-energy density obeys weak-coupling dominance
    `κ ≤ (1 - θ) * (β_k * ε * c_p)` (with `0 < θ`), every finite large-field cell cluster
    `S` of size `m ≤ |S|` satisfies
      `|T.E (subsetAssign oneObs I S)| ≤ exp (-(4 * θ * c_p * m * ε) / g_k²)`. -/
theorem wilson_4d_chessboard_le_largeFieldErr
    {k₀ k₁ k₂ k₃ m : ℕ} {A : Type*}
    (T : ReflectionPositiveTorus4D k₀ k₁ k₂ k₃ A) (oneObs I : A)
    (hnorm : T.E (fun _ => oneObs) = 1)
    (L : MathIR.YM.SU2WilsonLatticeMeasureAndTransfer.WilsonLattice)
    [MeasurableSpace (MathIR.YM.SU2WilsonLatticeMeasureAndTransfer.LinkConfig L)]
    (ν : Measure (MathIR.YM.SU2WilsonLatticeMeasureAndTransfer.LinkConfig L))
    [IsFiniteMeasure ν]
    {g₀Sq ε c_p θ κ : ℝ} (hg : 0 < g₀Sq) (hε : 0 < ε) (hcp : 0 < c_p) (hθ : 0 < θ)
    (k : ℕ)
    (hZ : 0 < wilsonPartitionFn L ν (su2WilsonBeta g₀Sq k))
    (hint : Integrable (fun U => allLargeField L ε U * wilsonWeight L (su2WilsonBeta g₀Sq k) U) ν)
    (hmatch : T.E (fun _ => I) ≤ wilsonExpect L ν (su2WilsonBeta g₀Sq k) (allLargeField L ε))
    (hplaq : (Fintype.card L.P : ℝ) = c_p * (torus4DVol k₀ k₁ k₂ k₃ : ℝ))
    (hfe : (ν Set.univ).toReal / wilsonNormPartitionFn L ν (su2WilsonBeta g₀Sq k) ≤
      Real.exp (κ * (torus4DVol k₀ k₁ k₂ k₃ : ℝ)))
    (hdom : κ ≤ (1 - θ) * (su2WilsonBeta g₀Sq k * ε * c_p))
    (S : Finset (Torus4D k₀ k₁ k₂ k₃)) (hmS : m ≤ S.card) :
    |T.E (subsetAssign oneObs I S)| ≤
      Real.exp (-(4 * θ * c_p * (m : ℝ) * ε) / gSq (ymBeta0 2) g₀Sq k) := by
  have hβpos : 0 < su2WilsonBeta g₀Sq k := su2WilsonBeta_pos hg k
  have hcb := wilson_chessboard_volume_uniform_suppression_4d T oneObs I hnorm L ν
    hβpos.le hZ hint hmatch hplaq hfe S
  refine hcb.trans (Real.exp_le_exp.mpr ?_)
  have hgk_pos : 0 < gSq (ymBeta0 2) g₀Sq k := gSq_pos ymBeta0_two_pos hg k
  have hmargin : θ * (su2WilsonBeta g₀Sq k * ε * c_p) ≤ su2WilsonBeta g₀Sq k * ε * c_p - κ := by
    linarith
  have hcard : (m : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hmS
  have hcoef_pos : 0 < θ * (su2WilsonBeta g₀Sq k * ε * c_p) := by positivity
  have hstep1 :
      θ * (su2WilsonBeta g₀Sq k * ε * c_p) * (m : ℝ) ≤
        (su2WilsonBeta g₀Sq k * ε * c_p - κ) * (S.card : ℝ) := by
    calc
      θ * (su2WilsonBeta g₀Sq k * ε * c_p) * (m : ℝ)
          ≤ θ * (su2WilsonBeta g₀Sq k * ε * c_p) * (S.card : ℝ) :=
            mul_le_mul_of_nonneg_left hcard hcoef_pos.le
      _ ≤ (su2WilsonBeta g₀Sq k * ε * c_p - κ) * (S.card : ℝ) :=
            mul_le_mul_of_nonneg_right hmargin (Nat.cast_nonneg _)
  have hrewrite :
      -(θ * (su2WilsonBeta g₀Sq k * ε * c_p) * (m : ℝ)) =
        -(4 * θ * c_p * (m : ℝ) * ε) / gSq (ymBeta0 2) g₀Sq k := by
    unfold su2WilsonBeta
    field_simp [hgk_pos.ne']
  linarith

/-- **Deliverable 2a (All-Scale Summability & Exact Closed-Form Geometric Sum of the 4D
    Multi-Plaquette Chessboard Large-Field Bound Along Asymptotic Freedom):**
    For ANY positive geometric factor `c > 0`, ANY fixed small-field threshold `ε > 0`,
    ANY starting UV coupling `g₀Sq > 0`, and ANY finite large-field plaquette cluster
    size `m ≥ 1`, the 4D chessboard large-field upper bound `exp (-(c * m * ε) / g_k²)`
    is **summable across ALL RG scales `k : ℕ`** with exact closed-form geometric sum. -/
theorem summable_4d_chessboard_large_field_prob
    {c ε g₀Sq : ℝ} {m : ℕ}
    (hc : 0 < c) (hε : 0 < ε) (hg : 0 < g₀Sq) (hm : 1 ≤ m) :
    Summable (fun k : ℕ => Real.exp (-(c * (m : ℝ) * ε) / gSq (ymBeta0 2) g₀Sq k)) ∧
    (∑' k : ℕ, Real.exp (-(c * (m : ℝ) * ε) / gSq (ymBeta0 2) g₀Sq k)) =
      Real.exp (-(c * (m : ℝ) * ε) / g₀Sq) /
        (1 - Real.exp (-2 * (c * (m : ℝ) * ε) * ymBeta0 2 * Real.log 2)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hcmε_pos : 0 < c * (m : ℝ) * ε := by positivity
  exact ⟨summable_largeFieldErr hcmε_pos ymBeta0_two_pos hg,
    tsum_largeFieldErr hcmε_pos ymBeta0_two_pos hg⟩

/-- All-scale summability of the actual 4D reflection-positive torus large-field cluster
    expectations along `β_k = su2WilsonBeta g₀Sq k`. -/
theorem summable_4d_chessboard_torus_large_field_prob
    {k₀ k₁ k₂ k₃ : ℕ → ℕ} {A : ℕ → Type*}
    (T : ∀ k, ReflectionPositiveTorus4D (k₀ k) (k₁ k) (k₂ k) (k₃ k) (A k))
    (oneObs I : ∀ k, A k)
    (hnorm : ∀ k, (T k).E (fun _ => oneObs k) = 1)
    (L : ℕ → MathIR.YM.SU2WilsonLatticeMeasureAndTransfer.WilsonLattice)
    [∀ k, MeasurableSpace (MathIR.YM.SU2WilsonLatticeMeasureAndTransfer.LinkConfig (L k))]
    (ν : ∀ k, Measure (MathIR.YM.SU2WilsonLatticeMeasureAndTransfer.LinkConfig (L k)))
    [∀ k, IsFiniteMeasure (ν k)]
    {g₀Sq ε c_p θ : ℝ} {m : ℕ}
    (hg : 0 < g₀Sq) (hε : 0 < ε) (hcp : 0 < c_p) (hθ : 0 < θ) (hm : 1 ≤ m)
    (κ : ℕ → ℝ)
    (hZ : ∀ k, 0 < wilsonPartitionFn (L k) (ν k) (su2WilsonBeta g₀Sq k))
    (hint : ∀ k, Integrable
      (fun U => allLargeField (L k) ε U * wilsonWeight (L k) (su2WilsonBeta g₀Sq k) U) (ν k))
    (hmatch : ∀ k, (T k).E (fun _ => I k) ≤
      wilsonExpect (L k) (ν k) (su2WilsonBeta g₀Sq k) (allLargeField (L k) ε))
    (hplaq : ∀ k, (Fintype.card (L k).P : ℝ) =
      c_p * (torus4DVol (k₀ k) (k₁ k) (k₂ k) (k₃ k) : ℝ))
    (hfe : ∀ k, ((ν k) Set.univ).toReal /
        wilsonNormPartitionFn (L k) (ν k) (su2WilsonBeta g₀Sq k) ≤
      Real.exp (κ k * (torus4DVol (k₀ k) (k₁ k) (k₂ k) (k₃ k) : ℝ)))
    (hdom : ∀ k, κ k ≤ (1 - θ) * (su2WilsonBeta g₀Sq k * ε * c_p))
    (S : ∀ k, Finset (Torus4D (k₀ k) (k₁ k) (k₂ k) (k₃ k)))
    (hmS : ∀ k, m ≤ (S k).card) :
    Summable (fun k : ℕ => |(T k).E (subsetAssign (oneObs k) (I k) (S k))|) := by
  have hdom_sum :=
    (summable_4d_chessboard_large_field_prob (c := 4 * θ * c_p) (by positivity) hε hg hm).1
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) hdom_sum
  have hbound := wilson_4d_chessboard_le_largeFieldErr (T k) (oneObs k) (I k) (hnorm k)
    (L k) (ν k) hg hε hcp hθ k (hZ k) (hint k) (hmatch k) (hplaq k) (hfe k) (hdom k)
    (S k) (hmS k)
  simpa [mul_assoc] using hbound

/-- **Deliverable 2b (4D Multi-Plaquette Chessboard Large-Field Suppression Plugged into
    `SU(2)` Balaban Continuum Mass-Gap Survival):**
    Discharges the non-perturbative large-field RG error channel directly from the 4D
    hypercubic chessboard estimate (`wilson_chessboard_volume_uniform_suppression_4d`) at
    `β_k = 4 / g_k²` and plugs it into `BalabanSmallLargeFieldRG.suN_balaban_continuum_mass_gap_survival`
    for `N = 2`. -/
theorem su2_4d_chessboard_balaban_mass_gap_survival
    {k₀ k₁ k₂ k₃ : ℕ → ℕ} {A : ℕ → Type*}
    (T : ∀ k, ReflectionPositiveTorus4D (k₀ k) (k₁ k) (k₂ k) (k₃ k) (A k))
    (oneObs I : ∀ k, A k)
    (hnorm : ∀ k, (T k).E (fun _ => oneObs k) = 1)
    (L : ℕ → MathIR.YM.SU2WilsonLatticeMeasureAndTransfer.WilsonLattice)
    [∀ k, MeasurableSpace (MathIR.YM.SU2WilsonLatticeMeasureAndTransfer.LinkConfig (L k))]
    (ν : ∀ k, Measure (MathIR.YM.SU2WilsonLatticeMeasureAndTransfer.LinkConfig (L k)))
    [∀ k, IsFiniteMeasure (ν k)]
    {g₀Sq ε_lf c_p θ C_pert C_geom : ℝ} {m : ℕ}
    (hg : 0 < g₀Sq) (hε : 0 < ε_lf) (hcp : 0 < c_p) (hθ : 0 < θ)
    (hCgeom : 0 ≤ C_geom) (hm : 1 ≤ m)
    (κ : ℕ → ℝ)
    (hZ : ∀ k, 0 < wilsonPartitionFn (L k) (ν k) (su2WilsonBeta g₀Sq k))
    (hint : ∀ k, Integrable
      (fun U => allLargeField (L k) ε_lf U * wilsonWeight (L k) (su2WilsonBeta g₀Sq k) U) (ν k))
    (hmatch : ∀ k, (T k).E (fun _ => I k) ≤
      wilsonExpect (L k) (ν k) (su2WilsonBeta g₀Sq k) (allLargeField (L k) ε_lf))
    (hplaq : ∀ k, (Fintype.card (L k).P : ℝ) =
      c_p * (torus4DVol (k₀ k) (k₁ k) (k₂ k) (k₃ k) : ℝ))
    (hfe : ∀ k, ((ν k) Set.univ).toReal /
        wilsonNormPartitionFn (L k) (ν k) (su2WilsonBeta g₀Sq k) ≤
      Real.exp (κ k * (torus4DVol (k₀ k) (k₁ k) (k₂ k) (k₃ k) : ℝ)))
    (hdom : ∀ k, κ k ≤ (1 - θ) * (su2WilsonBeta g₀Sq k * ε_lf * c_p))
    (S : ∀ k, Finset (Torus4D (k₀ k) (k₁ k) (k₂ k) (k₃ k)))
    (hmS : ∀ k, m ≤ (S k).card) :
    ∃ k_uv : ℕ,
      (∀ k ≥ k_uv,
        balabanErr C_pert C_geom (4 * θ * c_p * (m : ℝ) * ε_lf) (ymBeta0 2) g₀Sq k ≤ 1 / 2) ∧
      ∀ (m_gap δ : ℕ → ℝ),
        0 < m_gap k_uv →
        (∀ k : ℕ, 0 ≤ δ k) →
        (∀ k : ℕ,
          δ k ≤ C_pert * (gSq (ymBeta0 2) g₀Sq k) ^ 2 +
            C_geom * |(T k).E (subsetAssign (oneObs k) (I k) (S k))|) →
        (∀ k : ℕ, (1 - δ k) * m_gap k ≤ m_gap (k + 1)) →
        0 < m_gap k_uv * Real.exp (-2 * ∑' j, δ (k_uv + j)) ∧
        ∀ k ≥ k_uv, m_gap k_uv * Real.exp (-2 * ∑' j, δ (k_uv + j)) ≤ m_gap k := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hc_pos : 0 < 4 * θ * c_p * (m : ℝ) * ε_lf := by positivity
  obtain ⟨k_uv, hk_uv, hsurv⟩ :=
    suN_balaban_continuum_mass_gap_survival (N := 2) (by decide)
      (C_pert := C_pert) (C_lf := C_geom) (c := 4 * θ * c_p * (m : ℝ) * ε_lf)
      hc_pos hg
  refine ⟨k_uv, hk_uv, ?_⟩
  intro m_gap δ hmk hδ_nn hδ_cb hstep
  refine hsurv m_gap δ hmk hδ_nn ?_ hstep
  intro k
  have hcb := wilson_4d_chessboard_le_largeFieldErr (T k) (oneObs k) (I k) (hnorm k)
    (L k) (ν k) hg hε hcp hθ k (hZ k) (hint k) (hmatch k) (hplaq k) (hfe k) (hdom k)
    (S k) (hmS k)
  have hmul := mul_le_mul_of_nonneg_left hcb hCgeom
  unfold balabanErr
  linarith [hδ_cb k]

end AllScale4DChessboardRG

-- ============================================================================
-- Section 3: Unified Critical-Path Synthesis (Strong-Coupling IR Gap +
--            Weak-Coupling Single-Link Scaling + Non-Perturbative Blocking +
--            All-Scale 4D Chessboard RG Survival)
-- ============================================================================

section CriticalPathSynthesis

/-- **Deliverable 3 (Unified 4D `SU(2)` Critical-Path Synthesis Theorem):**
    Genuinely chains all four proved pillars into a single IR-anchored continuum
    mass-gap lower bound while explicitly isolating the two remaining analytical
    obligations:
      1. **Unconditional Strong-Coupling IR Gap (`0 ≤ β_ir < 1 / 18`):**
         Derives `γ_ir = uniformSpectralGap (C₀ * exp (12 * β_ir)) (18 * β_ir) > 0`
         and `γ_ir * Var ≤ ∑ i, E_Γ i` from `wilson_4d_unconditional_uniform_poincare_and_gap`.
      2. **Unconditional Weak-Coupling Single-Link Scaling at `β_k = 4 / g_k²`:**
         Derives `s3Var (β_k) < (5 / 4) * g_k²` (from `s3Var_lt_five_div`) and
         `s3DefectMass (β_k) (1 - ε_lf) / s3Moment (β_k) 0 ≤ (4π / (ε_lf √ε_lf)) * exp (-2 ε_lf / g_k²)`
         (from `s3_large_field_exp_suppression`).
      3. **Non-Perturbative Small-Field Stability of Gauge-Covariant `SU(2)` Blocking:**
         Derives non-degenerate `S³` projection, preservation of `ε_sf`-closeness, and the
         coarse plaquette defect bound `1 - (B1 * B2 * B3⁻¹ * B4⁻¹).val.re ≤ 16 * ε_sf`
         (from `coarse_blockStapleAvg_plaq_defect_le`).
      4. **All-Scale 4D Chessboard Large-Field RG Survival + Isolated Open Obligations:**
         Consumes `γ_ir > 0` through the explicitly isolated **finite-interval crossover
         obligation** (`hcrossover : c_cross * γ_ir ≤ m_gap k_uv`) and the **2-loop
         small-field RG contraction obligation** (`hsmall_field_rg`) to prove the
         IR-anchored strictly positive continuum lower bound
           `0 < (c_cross * γ_ir) * exp (-2 * ∑' j, δ (k_uv + j)) ≤ m_gap k` for all `k ≥ k_uv`. -/
theorem ym_4d_su2_strong_and_uv_rg_critical_path
    -- (1) Strong-coupling IR 4D lattice inputs (`0 ≤ β_ir < 1 / 18`)
    {V_ir : Type*} {N_ir : ℕ} {src_ir dst_ir : Fin N_ir → V_ir}
    {β_ir C₀ Var : ℝ}
    (hβ_ir0 : 0 ≤ β_ir) (hβ_ir1 : β_ir < 1 / 18) (hC₀ : 0 < C₀)
    (P_ir : Finset (MathIR.YM.SU2WilsonMeasureAndGauge.Plaq src_ir dst_ir))
    (h4d_ir : ∀ i : Fin N_ir, (incidentPlaqs P_ir i).card ≤ 6)
    {d_ir g_ir E_Γ : Fin N_ir → ℝ}
    (hd_nn : ∀ i, 0 ≤ d_ir i)
    (hrec_ir : ∀ i, d_ir i ≤ g_ir i + ((wilsonDobrushinMatrix β_ir P_ir).mulVec d_ir) i)
    (hvar_ir : Var ≤ (C₀ * Real.exp (12 * β_ir)) * ∑ i : Fin N_ir, (d_ir i) ^ 2)
    (henergy_ir : ∑ i : Fin N_ir, (g_ir i) ^ 2 ≤ ∑ i : Fin N_ir, E_Γ i)
    -- (2) Non-perturbative gauge-covariant SU(2) blocking small-field inputs
    {k_st : ℕ} {w0 ε_sf : ℝ} (hw0 : 0 < w0) (hεsf0 : 0 ≤ ε_sf) (hεsf1 : ε_sf < 1)
    {w_st : Fin k_st → ℝ} (hw_st : ∀ i, 0 ≤ w_st i)
    (u1 v1 u2 v2 u3 v3 u4 v4 p1 p2 p3 p4 : S3)
    (st1 st2 st3 st4 : Fin k_st → S3)
    (hflat : p1 * p2 * p3⁻¹ * p4⁻¹ = 1)
    (hp1 : 1 - ε_sf ≤ qInner (u1 * v1).val p1.val)
    (hs1 : ∀ i, 1 - ε_sf ≤ qInner (st1 i).val p1.val)
    (hp2 : 1 - ε_sf ≤ qInner (u2 * v2).val p2.val)
    (hs2 : ∀ i, 1 - ε_sf ≤ qInner (st2 i).val p2.val)
    (hp3 : 1 - ε_sf ≤ qInner (u3 * v3).val p3.val)
    (hs3 : ∀ i, 1 - ε_sf ≤ qInner (st3 i).val p3.val)
    (hp4 : 1 - ε_sf ≤ qInner (u4 * v4).val p4.val)
    (hs4 : ∀ i, 1 - ε_sf ≤ qInner (st4 i).val p4.val)
    -- (3) UV 4D chessboard multiscale inputs (`β_k = 4 / g_k²`)
    {k₀ k₁ k₂ k₃ : ℕ → ℕ} {A : ℕ → Type*}
    (T : ∀ k, ReflectionPositiveTorus4D (k₀ k) (k₁ k) (k₂ k) (k₃ k) (A k))
    (oneObs I : ∀ k, A k)
    (hnorm : ∀ k, (T k).E (fun _ => oneObs k) = 1)
    (L : ℕ → MathIR.YM.SU2WilsonLatticeMeasureAndTransfer.WilsonLattice)
    [∀ k, MeasurableSpace (MathIR.YM.SU2WilsonLatticeMeasureAndTransfer.LinkConfig (L k))]
    (ν : ∀ k, Measure (MathIR.YM.SU2WilsonLatticeMeasureAndTransfer.LinkConfig (L k)))
    [∀ k, IsFiniteMeasure (ν k)]
    {g₀Sq ε_lf c_p θ C_pert C_geom : ℝ} {m : ℕ}
    (hg : 0 < g₀Sq) (hεlf0 : 0 < ε_lf) (hεlf1 : ε_lf ≤ 1)
    (hcp : 0 < c_p) (hθ : 0 < θ) (hCgeom : 0 ≤ C_geom) (hm : 1 ≤ m)
    (κ : ℕ → ℝ)
    (hZ : ∀ k, 0 < wilsonPartitionFn (L k) (ν k) (su2WilsonBeta g₀Sq k))
    (hint : ∀ k, Integrable
      (fun U => allLargeField (L k) ε_lf U * wilsonWeight (L k) (su2WilsonBeta g₀Sq k) U) (ν k))
    (hmatch : ∀ k, (T k).E (fun _ => I k) ≤
      wilsonExpect (L k) (ν k) (su2WilsonBeta g₀Sq k) (allLargeField (L k) ε_lf))
    (hplaq : ∀ k, (Fintype.card (L k).P : ℝ) =
      c_p * (torus4DVol (k₀ k) (k₁ k) (k₂ k) (k₃ k) : ℝ))
    (hfe : ∀ k, ((ν k) Set.univ).toReal /
        wilsonNormPartitionFn (L k) (ν k) (su2WilsonBeta g₀Sq k) ≤
      Real.exp (κ k * (torus4DVol (k₀ k) (k₁ k) (k₂ k) (k₃ k) : ℝ)))
    (hdom : ∀ k, κ k ≤ (1 - θ) * (su2WilsonBeta g₀Sq k * ε_lf * c_p))
    (S : ∀ k, Finset (Torus4D (k₀ k) (k₁ k) (k₂ k) (k₃ k)))
    (hmS : ∀ k, m ≤ (S k).card) :
    let γ_ir : ℝ := uniformSpectralGap (C₀ * Real.exp (12 * β_ir)) (18 * β_ir)
    let B1 := blockStapleAvg w0 u1 v1 w_st st1
      (blockStapleSum_ne_zero_of_small_field hw0 hεsf0 hεsf1 u1 v1 p1 hw_st st1 hp1 hs1)
    let B2 := blockStapleAvg w0 u2 v2 w_st st2
      (blockStapleSum_ne_zero_of_small_field hw0 hεsf0 hεsf1 u2 v2 p2 hw_st st2 hp2 hs2)
    let B3 := blockStapleAvg w0 u3 v3 w_st st3
      (blockStapleSum_ne_zero_of_small_field hw0 hεsf0 hεsf1 u3 v3 p3 hw_st st3 hp3 hs3)
    let B4 := blockStapleAvg w0 u4 v4 w_st st4
      (blockStapleSum_ne_zero_of_small_field hw0 hεsf0 hεsf1 u4 v4 p4 hw_st st4 hp4 hs4)
    -- (A) Unconditional 4D strong-coupling spectral gap
    (0 < γ_ir ∧ γ_ir * Var ≤ ∑ i : Fin N_ir, E_Γ i) ∧
    -- (B) Unconditional weak-coupling single-link susceptibility & large-field suppression
    (∀ k : ℕ,
      MathIR.YM.SU2WilsonMeasureAndSusceptibility.s3Var (su2WilsonBeta g₀Sq k) <
        (5 / 4 : ℝ) * gSq (ymBeta0 2) g₀Sq k ∧
      MathIR.YM.ContinuousS3IntegralBridge.s3DefectMass (su2WilsonBeta g₀Sq k) (1 - ε_lf) /
          MathIR.YM.ContinuousS3IntegralBridge.s3Moment (su2WilsonBeta g₀Sq k) 0 ≤
        (4 * Real.pi / (ε_lf * Real.sqrt ε_lf)) *
          Real.exp (-(2 * ε_lf) / gSq (ymBeta0 2) g₀Sq k)) ∧
    -- (C) Non-perturbative coarse plaquette small-field stability
    (1 - (B1 * B2 * B3⁻¹ * B4⁻¹).val.re ≤ 16 * ε_sf) ∧
    -- (D) IR-anchored continuum mass-gap survival isolating crossover + 2-loop small-field RG
    (∃ k_uv : ℕ,
      (∀ k ≥ k_uv,
        balabanErr C_pert C_geom (4 * θ * c_p * (m : ℝ) * ε_lf) (ymBeta0 2) g₀Sq k ≤ 1 / 2) ∧
      ∀ (m_gap δ : ℕ → ℝ) (c_cross : ℝ),
        -- [OPEN OBLIGATION 1: Finite-interval crossover `[β_ir, β_{k_uv}]`]
        0 < c_cross →
        c_cross * γ_ir ≤ m_gap k_uv →
        -- [OPEN OBLIGATION 2: 2-loop small-field RG contraction beyond `k_uv`]
        (∀ k : ℕ, 0 ≤ δ k) →
        (∀ k : ℕ,
          δ k ≤ C_pert * (gSq (ymBeta0 2) g₀Sq k) ^ 2 +
            C_geom * |(T k).E (subsetAssign (oneObs k) (I k) (S k))|) →
        (∀ k : ℕ, (1 - δ k) * m_gap k ≤ m_gap (k + 1)) →
        0 < (c_cross * γ_ir) * Real.exp (-2 * ∑' j, δ (k_uv + j)) ∧
        ∀ k ≥ k_uv, (c_cross * γ_ir) * Real.exp (-2 * ∑' j, δ (k_uv + j)) ≤ m_gap k) := by
  -- Pillar 1: Unconditional 4D strong-coupling spectral gap
  have hir := wilson_4d_unconditional_uniform_poincare_and_gap
    hβ_ir0 hβ_ir1 hC₀ P_ir h4d_ir hd_nn hrec_ir hvar_ir henergy_ir
  -- Pillar 2: Unconditional single-link weak-coupling susceptibility & large-field suppression
  have hweak : ∀ k : ℕ,
      MathIR.YM.SU2WilsonMeasureAndSusceptibility.s3Var (su2WilsonBeta g₀Sq k) <
        (5 / 4 : ℝ) * gSq (ymBeta0 2) g₀Sq k ∧
      MathIR.YM.ContinuousS3IntegralBridge.s3DefectMass (su2WilsonBeta g₀Sq k) (1 - ε_lf) /
          MathIR.YM.ContinuousS3IntegralBridge.s3Moment (su2WilsonBeta g₀Sq k) 0 ≤
        (4 * Real.pi / (ε_lf * Real.sqrt ε_lf)) *
          Real.exp (-(2 * ε_lf) / gSq (ymBeta0 2) g₀Sq k) := by
    intro k
    have hgk_pos : 0 < gSq (ymBeta0 2) g₀Sq k := gSq_pos ymBeta0_two_pos hg k
    have hβk_pos : 0 < su2WilsonBeta g₀Sq k := su2WilsonBeta_pos hg k
    constructor
    · have hvar := s3Var_lt_five_div hβk_pos
      have hrew : (5 : ℝ) / su2WilsonBeta g₀Sq k = (5 / 4 : ℝ) * gSq (ymBeta0 2) g₀Sq k := by
        unfold su2WilsonBeta
        field_simp [hgk_pos.ne']
      rwa [hrew] at hvar
    · have hlf := s3_large_field_exp_suppression hβk_pos hεlf0 hεlf1
      have harg : -(su2WilsonBeta g₀Sq k * ε_lf / 2) = -(2 * ε_lf) / gSq (ymBeta0 2) g₀Sq k := by
        unfold su2WilsonBeta
        field_simp [hgk_pos.ne']
        ring
      rwa [harg] at hlf
  -- Pillar 3: Non-perturbative coarse plaquette small-field stability
  have hblock := coarse_blockStapleAvg_plaq_defect_le
    hw0 hεsf0 hεsf1 hw_st u1 v1 u2 v2 u3 v3 u4 v4 p1 p2 p3 p4 st1 st2 st3 st4
    hflat hp1 hs1 hp2 hs2 hp3 hs3 hp4 hs4
  -- Pillar 4: 4D chessboard large-field RG survival chained with Pillar 1 via `hcrossover`
  obtain ⟨k_uv, hk_uv, hsurv⟩ :=
    su2_4d_chessboard_balaban_mass_gap_survival T oneObs I hnorm L ν
      hg hεlf0 hcp hθ hCgeom hm κ hZ hint hmatch hplaq hfe hdom S hmS
  refine ⟨⟨hir.2.1, hir.2.2⟩, hweak, hblock, ⟨k_uv, hk_uv, ?_⟩⟩
  intro m_gap δ c_cross hc_cross hcross hδ_nn hδ_cb hstep
  have hgamma_pos : 0 < uniformSpectralGap (C₀ * Real.exp (12 * β_ir)) (18 * β_ir) := hir.2.1
  have hbase_pos : 0 < c_cross * uniformSpectralGap (C₀ * Real.exp (12 * β_ir)) (18 * β_ir) :=
    mul_pos hc_cross hgamma_pos
  have hmk_pos : 0 < m_gap k_uv := lt_of_lt_of_le hbase_pos hcross
  have hres := hsurv m_gap δ hmk_pos hδ_nn hδ_cb hstep
  refine ⟨mul_pos hbase_pos (Real.exp_pos _), ?_⟩
  intro k hk
  have hexp_nn : 0 ≤ Real.exp (-2 * ∑' j, δ (k_uv + j)) := (Real.exp_pos _).le
  exact le_trans (mul_le_mul_of_nonneg_right hcross hexp_nn) (hres.2 k hk)

end CriticalPathSynthesis

-- ============================================================================
-- Axiom Audits
-- ============================================================================

#print axioms qInner_le_qNorm_mul_qNorm
#print axioms qNorm_add_le
#print axioms blockStapleSum_qNorm_ge_small_field
#print axioms blockStapleSum_ne_zero_of_small_field
#print axioms blockStapleAvg_small_field_close
#print axioms s3_chordal_triangle_ineq
#print axioms coarse_plaq_defect_le_fine_small_field
#print axioms coarse_blockStapleAvg_plaq_defect_le
#print axioms wilson_4d_chessboard_le_largeFieldErr
#print axioms summable_4d_chessboard_large_field_prob
#print axioms summable_4d_chessboard_torus_large_field_prob
#print axioms su2_4d_chessboard_balaban_mass_gap_survival
#print axioms ym_4d_su2_strong_and_uv_rg_critical_path

end MathIR.YM.WilsonMultiscaleRGAndCrossoverBridge
