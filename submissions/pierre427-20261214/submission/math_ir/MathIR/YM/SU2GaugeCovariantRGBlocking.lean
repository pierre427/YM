/-
  MathIR/YM/SU2GaugeCovariantRGBlocking.lean
  ------------------------------------------
  Actual Balaban-Style Gauge-Covariant `SU(2)` Renormalization-Group Blocking Map,
  Small-Field Stability Bounds, and Pushforward Blocked Wilson Measure
  (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`, zero warnings, standard axioms only).

  Addresses Priority D of `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md` (Categories C & D):
  constructing an actual gauge-covariant `SU(2)` blocking transformation
  `B_L(U) = Q_L(U) / ‖Q_L(U)‖` on `SU2` (`MathIR.YM.SU2PhysicalWilsonMeasure`), deriving
  quantitative small-field stability and contraction bounds directly from fine plaquette
  smallness `1 - halfTr(U_p) ≤ δ`, and constructing the actual pushforward blocked measure
  `μ^{(k+1)} = B_{k*} μ^{(k)}` (`Measure.map B μ`) with proved coarse-lattice gauge invariance.

  What this module establishes (proved in Lean 4.32.0 + Mathlib):
  1. **Quaternion Norm Geometry & Plaquette Small-Field Stability Bounds:**
     - `su2_sub_normSq_eq`: exact `S³` chord-distance identity
       `(u.val - v.val).normSq = 2 * (1 - halfTr (u * v⁻¹))`.
     - `su2_sub_norm_le_of_small_plaq`: `1 - halfTr (u * v⁻¹) ≤ δ → √((u.val - v.val).normSq) ≤ √(2 * δ)`.
     - `blockAvg w₀ w₁ u₀ s := w₀ • u₀.val + w₁ • ∑ i : Fin m, (s i).val`: weighted Balaban
       quaternion average of a straight parallel-transporter `u₀` and `m` staple paths `s_i`
       (`m = 6` in 4D).
     - `re_inv_mul_blockAvg`: exact projection identity
       `(u₀⁻¹.val * blockAvg w₀ w₁ u₀ s).re = w₀ + w₁ * ∑ i : Fin m, halfTr (u₀⁻¹ * s i)`.
     - `blockAvg_sqrt_normSq_ge`: sharp linear-in-`δ` small-field lower bound
       `w₀ + w₁ * (m : ℝ) * (1 - δ) ≤ √((blockAvg w₀ w₁ u₀ s).normSq)` whenever
       `0 ≤ w₁` and `∀ i, 1 - halfTr (s i * u₀⁻¹) ≤ δ`.
     - `blockAvg_ne_zero_of_small_field`: strict nonvanishing `blockAvg w₀ w₁ u₀ s ≠ 0` on the
       entire small-field region `∀ i, 1 - halfTr (s i * u₀⁻¹) ≤ δ` for all `w₀ > 0`, `w₁ ≥ 0`,
       `δ ≤ 1`.
     - `blockAvg_sqrt_normSq_le`: exact upper bound `√((blockAvg w₀ w₁ u₀ s).normSq) ≤ w₀ + w₁ * m`.
     - `halfTr_polarUnit_blockAvg_mul_inv_ge` & `one_sub_halfTr_polarUnit_blockAvg_le`:
       exact closeness and contraction of the normalized Balaban blocked link `B = polarUnit Q hQ`
       to the straight path `u₀`:
       `halfTr (B * u₀⁻¹) ≥ (w₀ + w₁ * m * (1 - δ)) / (w₀ + w₁ * m)` and
       `1 - halfTr (B * u₀⁻¹) ≤ (w₁ * m / (w₀ + w₁ * m)) * δ`.
  2. **Exact Non-Abelian `SU(2)` Gauge Covariance & Measurability of `blockLinkSafe`:**
     - `blockLinkSafe w₀ w₁ u₀ s : SU2`: total blocking map equal to `polarUnit Q hQ` when
       `Q ≠ 0` and falling back to the covariant straight path `u₀` on the singular locus `Q = 0`.
     - `blockAvg_gauge_covariant` & `blockAvg_normSq_gauge_invariant`: exact equivariance of
       `blockAvg` and exact gauge invariance of `(blockAvg ...).normSq`.
     - `blockLinkSafe_gauge_covariant`: everywhere exact non-Abelian `SU(2)` gauge covariance
       `blockLinkSafe w₀ w₁ (g_s * u₀ * g_d⁻¹) (fun i => g_s * s i * g_d⁻¹) = g_s * blockLinkSafe w₀ w₁ u₀ s * g_d⁻¹`.
     - `blockLinkSafe_eq_polar_on_small_field`: exact agreement with `polarUnit (blockAvg ...)`
       on the small-field region.
     - `measurable_blockLinkSafe`: Borel measurability of `blockLinkSafe` composed with any
       measurable straight and staple path maps.
  3. **Actual Pushforward Blocked Measure `μ^{(k+1)} = B_{k*} μ^{(k)}` & Coarse Gauge Invariance:**
     - `measurePreserving_applyGauge_wilsonMeasure`: local `SU(2)` gauge invariance of the
       physical finite-volume Wilson probability measure `wilsonMeasure β L (prodHaarMeasure L.E μH)`.
     - `blockedMeasure B μ := Measure.map B μ`: actual Mathlib pushforward measure on
       `GaugeConfig L_coarse.E`.
     - `isProbabilityMeasure_blockedMeasure` & `blockedMeasure_integral_eq`: genuine probability
       measure preserving all coarse Wilson-loop expectations `∫ V, f V ∂(B_* μ) = ∫ U, f (B U) ∂μ`.
     - `blockedMeasure_coarse_gauge_invariant`: strict coarse-lattice `SU(2)` gauge invariance
       `MeasurePreserving (applyGauge L_coarse g_c) (blockedMeasure B μ) (blockedMeasure B μ)`.
     - `BalabanBlockingScheme`: concrete coarse-lattice blocking scheme built from an injective
       vertex embedding `embedV : Fin L_coarse.V → Fin L_fine.V` and covariant straight/staple
       path maps, instantiating `blockedMeasure` on `wilsonMeasure` with proved coarse gauge
       invariance and coarse Elitzur's theorem (`blockedWilsonMeasure_elitzur_zero`).
     - `blockMap_applyGauge`: arbitrary fine gauge transformations act on the blocked field
       by restriction to the embedded coarse vertices.
     - `blockOrbitMap` and `map_blockOrbitMap_wilsonMeasure`: the induced measurable map on
       gauge orbits makes the Wilson pushforward commute with passage to those orbits.

  `what_it_does_not_establish`:
  - Does NOT compute the explicit effective coarse action `S_eff(V)` (Radon–Nikodym derivative
    of `B_* μ_Wilson` with respect to coarse product Haar measure) or prove small-field /
    large-field polymer expansion convergence for the blocked measure.
  - Does NOT construct a specific 4D hypercubic `L_fine → L_coarse` lattice pair with explicit
    factor-2 decimation geometry and `m = 6` staple paths; instead, `BalabanBlockingScheme`
    parametrizes any finite fine/coarse lattice pair with an injective vertex embedding and
    gauge-covariant straight and staple path maps.
  - Does NOT establish multi-step RG flow contraction, ultraviolet stability, continuum limit,
    or a mass gap for 4D `SU(2)` Yang–Mills theory (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import MathIR.YM.SU2PhysicalWilsonGaugeOrbit

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal
open MeasureTheory Set
open MathIR.YM.SU2PhysicalWilson

namespace MathIR.YM.SU2GaugeCovariantRG

noncomputable section

-- ============================================================================
-- Section 1: Quaternion Norm Geometry & Plaquette Small-Field Stability Bounds
-- ============================================================================

/-- Exact `S³` chord-distance identity on `SU(2)`:
    `(u.val - v.val).normSq = 2 * (1 - halfTr (u * v⁻¹))`. -/
theorem su2_sub_normSq_eq (u v : SU2) :
    (u.val - v.val).normSq = 2 * (1 - halfTr (u * v⁻¹)) := by
  have hu := u.normSq_eq_one
  have hv := v.normSq_eq_one
  rw [Quaternion.normSq_def'] at hu hv
  rw [Quaternion.normSq_def']
  simp only [halfTr, SU2.val_mul, SU2.val_inv, Quaternion.re_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub]
  linear_combination hu + hv

/-- Small-field chord-distance bound: if `1 - halfTr (u * v⁻¹) ≤ δ`, then
    `√((u.val - v.val).normSq) ≤ √(2 * δ)`. -/
theorem su2_sub_norm_le_of_small_plaq {u v : SU2} {δ : ℝ}
    (h : 1 - halfTr (u * v⁻¹) ≤ δ) :
    Real.sqrt (u.val - v.val).normSq ≤ Real.sqrt (2 * δ) := by
  rw [su2_sub_normSq_eq]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Exact relation between quaternion Euclidean norm and `√(q.normSq)`. -/
lemma quaternion_norm_eq_sqrt_normSq (q : Quaternion ℝ) :
    ‖q‖ = Real.sqrt q.normSq := by
  rw [Quaternion.normSq_eq_norm_mul_self, ← sq, Real.sqrt_sq (norm_nonneg q)]

/-- Real part of any quaternion is bounded in absolute value by `√(q.normSq)`. -/
lemma abs_re_le_sqrt_normSq (q : Quaternion ℝ) :
    |q.re| ≤ Real.sqrt q.normSq := by
  have hsq : q.re ^ 2 ≤ q.normSq := by
    rw [Quaternion.normSq_def']
    nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

lemma re_le_sqrt_normSq (q : Quaternion ℝ) :
    q.re ≤ Real.sqrt q.normSq :=
  (le_abs_self q.re).trans (abs_re_le_sqrt_normSq q)

/-- Left multiplication by a unit quaternion `u ∈ SU(2)` preserves `normSq`. -/
lemma normSq_mul_unit_left (u : SU2) (q : Quaternion ℝ) :
    (u.val * q).normSq = q.normSq := by
  rw [map_mul, u.normSq_eq_one, one_mul]

/-- Right multiplication by a unit quaternion `u ∈ SU(2)` preserves `normSq`. -/
lemma normSq_mul_unit_right (q : Quaternion ℝ) (u : SU2) :
    (q * u.val).normSq = q.normSq := by
  rw [map_mul, u.normSq_eq_one, mul_one]

/-- Real part distributes over finite sums of quaternions. -/
lemma quaternion_re_sum {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Quaternion.re_add, ih]

/-- Weighted Balaban-style quaternion block average of a straight parallel-transporter `u₀`
    with weight `w₀` and `m` staple parallel-transporters `s : Fin m → SU2` with weight `w₁`:
    `Q_L(U) = w₀ • u₀ + w₁ • ∑_{i=1}^m s_i`. -/
def blockAvg {m : ℕ} (w₀ w₁ : ℝ) (u₀ : SU2) (s : Fin m → SU2) : Quaternion ℝ :=
  w₀ • u₀.val + w₁ • ∑ i : Fin m, (s i).val

/-- Exact projection of `blockAvg w₀ w₁ u₀ s` along the straight path `u₀`:
    `(u₀⁻¹.val * blockAvg w₀ w₁ u₀ s).re = w₀ + w₁ * ∑ i, halfTr (u₀⁻¹ * s i)`. -/
theorem re_inv_mul_blockAvg {m : ℕ} (w₀ w₁ : ℝ) (u₀ : SU2) (s : Fin m → SU2) :
    (u₀⁻¹.val * blockAvg w₀ w₁ u₀ s).re =
      w₀ + w₁ * ∑ i : Fin m, halfTr (u₀⁻¹ * s i) := by
  unfold blockAvg
  rw [mul_add, mul_smul_comm, mul_smul_comm, Finset.mul_sum]
  have h1 : u₀⁻¹.val * u₀.val = (1 : Quaternion ℝ) := by
    change (u₀⁻¹ * u₀).val = (1 : SU2).val
    rw [inv_mul_cancel]
  rw [h1, Quaternion.re_add, Quaternion.re_smul, Quaternion.re_smul,
    Quaternion.re_one, smul_eq_mul, mul_one, smul_eq_mul, quaternion_re_sum]
  rfl

/-- **Sharp Small-Field Stability Lower Bound (Linear in `δ`):**
    If `0 ≤ w₁` and every staple parallel-transporter satisfies the small-plaquette condition
    `1 - halfTr (s i * u₀⁻¹) ≤ δ`, then
    `w₀ + w₁ * m * (1 - δ) ≤ √((blockAvg w₀ w₁ u₀ s).normSq)`. -/
theorem blockAvg_sqrt_normSq_ge {m : ℕ} {w₀ w₁ δ : ℝ} (hw₁ : 0 ≤ w₁)
    (u₀ : SU2) (s : Fin m → SU2)
    (hsmall : ∀ i : Fin m, 1 - halfTr (s i * u₀⁻¹) ≤ δ) :
    w₀ + w₁ * (m : ℝ) * (1 - δ) ≤ Real.sqrt (blockAvg w₀ w₁ u₀ s).normSq := by
  have hsum : (m : ℝ) * (1 - δ) ≤ ∑ i : Fin m, halfTr (u₀⁻¹ * s i) := by
    calc
      (m : ℝ) * (1 - δ) = ∑ _i : Fin m, (1 - δ) := by simp; ring
      _ ≤ ∑ i : Fin m, halfTr (u₀⁻¹ * s i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi := hsmall i
          rw [halfTr_mul_comm] at hi
          linarith
  have hproj : w₀ + w₁ * (m : ℝ) * (1 - δ) ≤ (u₀⁻¹.val * blockAvg w₀ w₁ u₀ s).re := by
    rw [re_inv_mul_blockAvg, mul_assoc]
    have hmul := mul_le_mul_of_nonneg_left hsum hw₁
    linarith
  have hre : (u₀⁻¹.val * blockAvg w₀ w₁ u₀ s).re ≤
      Real.sqrt (u₀⁻¹.val * blockAvg w₀ w₁ u₀ s).normSq :=
    re_le_sqrt_normSq _
  rw [normSq_mul_unit_left] at hre
  exact hproj.trans hre

/-- **Strict Nonvanishing of `blockAvg` on the Entire Small-Field Region (`δ ≤ 1`):**
    For `w₀ > 0`, `w₁ ≥ 0`, and `δ ≤ 1`, every configuration with `1 - halfTr (s i * u₀⁻¹) ≤ δ`
    satisfies `0 < √((blockAvg w₀ w₁ u₀ s).normSq)` and hence `blockAvg w₀ w₁ u₀ s ≠ 0`. -/
theorem blockAvg_ne_zero_of_small_field {m : ℕ} {w₀ w₁ δ : ℝ}
    (hw₀ : 0 < w₀) (hw₁ : 0 ≤ w₁) (hδ : δ ≤ 1)
    (u₀ : SU2) (s : Fin m → SU2)
    (hsmall : ∀ i : Fin m, 1 - halfTr (s i * u₀⁻¹) ≤ δ) :
    blockAvg w₀ w₁ u₀ s ≠ 0 := by
  have hlb := blockAvg_sqrt_normSq_ge (w₀ := w₀) hw₁ u₀ s hsmall
  have hpos : 0 < w₀ + w₁ * (m : ℝ) * (1 - δ) := by
    have h1 : 0 ≤ w₁ * (m : ℝ) * (1 - δ) := by
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h1d : 0 ≤ 1 - δ := by linarith
      positivity
    linarith
  intro h0
  rw [h0, map_zero, Real.sqrt_zero] at hlb
  linarith

/-- **Upper Bound on the Balaban Block Average Norm:**
    For `w₀ ≥ 0`, `w₁ ≥ 0`, `√((blockAvg w₀ w₁ u₀ s).normSq) ≤ w₀ + w₁ * m`. -/
theorem blockAvg_sqrt_normSq_le {m : ℕ} {w₀ w₁ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (u₀ : SU2) (s : Fin m → SU2) :
    Real.sqrt (blockAvg w₀ w₁ u₀ s).normSq ≤ w₀ + w₁ * (m : ℝ) := by
  rw [← quaternion_norm_eq_sqrt_normSq]
  unfold blockAvg
  calc
    ‖w₀ • u₀.val + w₁ • ∑ i : Fin m, (s i).val‖
      ≤ ‖w₀ • u₀.val‖ + ‖w₁ • ∑ i : Fin m, (s i).val‖ := norm_add_le _ _
    _ = |w₀| * ‖u₀.val‖ + |w₁| * ‖∑ i : Fin m, (s i).val‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ = w₀ * 1 + w₁ * ‖∑ i : Fin m, (s i).val‖ := by
        rw [abs_of_nonneg hw₀, abs_of_nonneg hw₁, SU2.norm_val]
    _ ≤ w₀ * 1 + w₁ * ∑ i : Fin m, ‖(s i).val‖ := by
        gcongr
        exact norm_sum_le _ _
    _ = w₀ + w₁ * (m : ℝ) := by
        simp [SU2.norm_val]

/-- **Quantitative Closeness of the Normalized Balaban Blocked Link to the Straight Path:**
    Under `w₀ > 0`, `w₁ ≥ 0`, `δ ≤ 1`, and `∀ i, 1 - halfTr (s i * u₀⁻¹) ≤ δ`, the normalized
    blocked link `B = polarUnit (blockAvg w₀ w₁ u₀ s) hne` satisfies
    `(w₀ + w₁ * m * (1 - δ)) / (w₀ + w₁ * m) ≤ halfTr (B * u₀⁻¹)`. -/
theorem halfTr_polarUnit_blockAvg_mul_inv_ge {m : ℕ} {w₀ w₁ δ : ℝ}
    (hw₀ : 0 < w₀) (hw₁ : 0 ≤ w₁) (hδ : δ ≤ 1)
    (u₀ : SU2) (s : Fin m → SU2)
    (hsmall : ∀ i : Fin m, 1 - halfTr (s i * u₀⁻¹) ≤ δ)
    (hne : blockAvg w₀ w₁ u₀ s ≠ 0 :=
      blockAvg_ne_zero_of_small_field hw₀ hw₁ hδ u₀ s hsmall) :
    (w₀ + w₁ * (m : ℝ) * (1 - δ)) / (w₀ + w₁ * (m : ℝ)) ≤
      halfTr (polarUnit (blockAvg w₀ w₁ u₀ s) hne * u₀⁻¹) := by
  set Q := blockAvg w₀ w₁ u₀ s
  have hQpos : 0 < Real.sqrt Q.normSq :=
    Real.sqrt_pos.mpr (quaternion_normSq_pos_of_ne_zero hne)
  have hpolar := su2_staple_polar u₀⁻¹ Q hne
  have hsum : (m : ℝ) * (1 - δ) ≤ ∑ i : Fin m, halfTr (u₀⁻¹ * s i) := by
    calc
      (m : ℝ) * (1 - δ) = ∑ _i : Fin m, (1 - δ) := by simp; ring
      _ ≤ ∑ i : Fin m, halfTr (u₀⁻¹ * s i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi := hsmall i
          rw [halfTr_mul_comm] at hi
          linarith
  have hnum_le : w₀ + w₁ * (m : ℝ) * (1 - δ) ≤ (u₀⁻¹.val * Q).re := by
    rw [re_inv_mul_blockAvg, mul_assoc]
    have hmul := mul_le_mul_of_nonneg_left hsum hw₁
    linarith
  have hnum_pos : 0 < w₀ + w₁ * (m : ℝ) * (1 - δ) := by
    have h1 : 0 ≤ w₁ * (m : ℝ) * (1 - δ) := by
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h1d : 0 ≤ 1 - δ := by linarith
      positivity
    linarith
  have hub : Real.sqrt Q.normSq ≤ w₀ + w₁ * (m : ℝ) :=
    blockAvg_sqrt_normSq_le hw₀.le hw₁ u₀ s
  have hden_pos : 0 < w₀ + w₁ * (m : ℝ) := by
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith [mul_nonneg hw₁ hm]
  rw [halfTr_mul_comm]
  have hdiv : halfTr (u₀⁻¹ * polarUnit Q hne) = (u₀⁻¹.val * Q).re / Real.sqrt Q.normSq := by
    rw [hpolar, mul_div_cancel_left₀ _ hQpos.ne']
  rw [hdiv]
  calc
    (w₀ + w₁ * (m : ℝ) * (1 - δ)) / (w₀ + w₁ * (m : ℝ))
      ≤ (w₀ + w₁ * (m : ℝ) * (1 - δ)) / Real.sqrt Q.normSq :=
        div_le_div_of_nonneg_left hnum_pos.le hQpos hub
    _ ≤ (u₀⁻¹.val * Q).re / Real.sqrt Q.normSq :=
        div_le_div_of_nonneg_right hnum_le hQpos.le

/-- **Strict Contraction of Blocked-Link Deviation from the Straight Path:**
    `1 - halfTr (polarUnit (blockAvg w₀ w₁ u₀ s) hne * u₀⁻¹) ≤ (w₁ * m / (w₀ + w₁ * m)) * δ`. -/
theorem one_sub_halfTr_polarUnit_blockAvg_le {m : ℕ} {w₀ w₁ δ : ℝ}
    (hw₀ : 0 < w₀) (hw₁ : 0 ≤ w₁) (hδ : δ ≤ 1)
    (u₀ : SU2) (s : Fin m → SU2)
    (hsmall : ∀ i : Fin m, 1 - halfTr (s i * u₀⁻¹) ≤ δ)
    (hne : blockAvg w₀ w₁ u₀ s ≠ 0 :=
      blockAvg_ne_zero_of_small_field hw₀ hw₁ hδ u₀ s hsmall) :
    1 - halfTr (polarUnit (blockAvg w₀ w₁ u₀ s) hne * u₀⁻¹) ≤
      (w₁ * (m : ℝ) / (w₀ + w₁ * (m : ℝ))) * δ := by
  have hge := halfTr_polarUnit_blockAvg_mul_inv_ge hw₀ hw₁ hδ u₀ s hsmall hne
  have hden_ne : w₀ + w₁ * (m : ℝ) ≠ 0 := by
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith [mul_nonneg hw₁ hm]
  have halg :
      1 - (w₀ + w₁ * (m : ℝ) * (1 - δ)) / (w₀ + w₁ * (m : ℝ)) =
        (w₁ * (m : ℝ) / (w₀ + w₁ * (m : ℝ))) * δ := by
    field_simp [hden_ne]
    ring
  linarith

-- ============================================================================
-- Section 2: Exact Non-Abelian `SU(2)` Gauge Covariance & Measurability
-- ============================================================================

/-- **Exact Non-Abelian Gauge Covariance of `blockAvg`:**
    Transforming `u₀ ↦ g_s * u₀ * g_d⁻¹` and `s_i ↦ g_s * s_i * g_d⁻¹` transforms
    `blockAvg` by `Q ↦ g_s * Q * g_d⁻¹`. -/
theorem blockAvg_gauge_covariant {m : ℕ} (w₀ w₁ : ℝ)
    (g_s g_d u₀ : SU2) (s : Fin m → SU2) :
    blockAvg w₀ w₁ (g_s * u₀ * g_d⁻¹) (fun i => g_s * s i * g_d⁻¹) =
      g_s.val * blockAvg w₀ w₁ u₀ s * g_d⁻¹.val := by
  unfold blockAvg
  simp only [SU2.val_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]

/-- **Exact Gauge Invariance of `(blockAvg ...).normSq`:** -/
theorem blockAvg_normSq_gauge_invariant {m : ℕ} (w₀ w₁ : ℝ)
    (g_s g_d u₀ : SU2) (s : Fin m → SU2) :
    (blockAvg w₀ w₁ (g_s * u₀ * g_d⁻¹) (fun i => g_s * s i * g_d⁻¹)).normSq =
      (blockAvg w₀ w₁ u₀ s).normSq := by
  rw [blockAvg_gauge_covariant, normSq_mul_unit_right, normSq_mul_unit_left]

/-- Exact equivariance of quaternion polar normalization `polarUnit` under left and right
    `SU(2)` multiplication. -/
theorem polarUnit_mul_left_right (g_s g_d : SU2) (Q : Quaternion ℝ)
    (hQ : Q ≠ 0) (hQ' : g_s.val * Q * g_d⁻¹.val ≠ 0) :
    polarUnit (g_s.val * Q * g_d⁻¹.val) hQ' = g_s * polarUnit Q hQ * g_d⁻¹ := by
  apply SU2.ext
  have hns : (g_s.val * Q * g_d⁻¹.val).normSq = Q.normSq := by
    rw [normSq_mul_unit_right, normSq_mul_unit_left]
  simp only [polarUnit, SU2.val_mul, hns, mul_smul_comm, smul_mul_assoc]

/-- Total gauge-covariant Balaban blocked link map `B_L(U) ∈ SU(2)`:
    equals `polarUnit (blockAvg w₀ w₁ u₀ s) hQ` whenever `blockAvg ≠ 0` (in particular on the
    entire small-field region), and falls back to the gauge-covariant straight path `u₀` on
    the singular locus `blockAvg = 0`. -/
noncomputable def blockLinkSafe {m : ℕ} (w₀ w₁ : ℝ) (u₀ : SU2) (s : Fin m → SU2) : SU2 :=
  letI := Classical.propDecidable
  let Q := blockAvg w₀ w₁ u₀ s
  if h : Q = 0 then u₀ else polarUnit Q h

/-- **Everywhere Exact Non-Abelian `SU(2)` Gauge Covariance of `blockLinkSafe`:** -/
theorem blockLinkSafe_gauge_covariant {m : ℕ} (w₀ w₁ : ℝ)
    (g_s g_d u₀ : SU2) (s : Fin m → SU2) :
    blockLinkSafe w₀ w₁ (g_s * u₀ * g_d⁻¹) (fun i => g_s * s i * g_d⁻¹) =
      g_s * blockLinkSafe w₀ w₁ u₀ s * g_d⁻¹ := by
  classical
  unfold blockLinkSafe
  simp only [blockAvg_gauge_covariant]
  by_cases hQ : blockAvg w₀ w₁ u₀ s = 0
  · have hQ' : g_s.val * blockAvg w₀ w₁ u₀ s * g_d⁻¹.val = 0 := by
      rw [hQ, mul_zero, zero_mul]
    rw [dif_pos hQ', dif_pos hQ]
  · have hQ' : g_s.val * blockAvg w₀ w₁ u₀ s * g_d⁻¹.val ≠ 0 := by
      intro h0
      have hns : (blockAvg w₀ w₁ u₀ s).normSq = 0 := by
        have := congrArg Quaternion.normSq h0
        rw [normSq_mul_unit_right, normSq_mul_unit_left, map_zero] at this
        exact this
      exact hQ (Quaternion.normSq_eq_zero.mp hns)
    rw [dif_neg hQ', dif_neg hQ]
    exact polarUnit_mul_left_right g_s g_d (blockAvg w₀ w₁ u₀ s) hQ hQ'

/-- **Exact Agreement with `polarUnit (blockAvg ...)` on the Small-Field Region:** -/
theorem blockLinkSafe_eq_polar_on_small_field {m : ℕ} {w₀ w₁ δ : ℝ}
    (hw₀ : 0 < w₀) (hw₁ : 0 ≤ w₁) (hδ : δ ≤ 1)
    (u₀ : SU2) (s : Fin m → SU2)
    (hsmall : ∀ i : Fin m, 1 - halfTr (s i * u₀⁻¹) ≤ δ)
    (hne : blockAvg w₀ w₁ u₀ s ≠ 0 :=
      blockAvg_ne_zero_of_small_field hw₀ hw₁ hδ u₀ s hsmall) :
    blockLinkSafe w₀ w₁ u₀ s = polarUnit (blockAvg w₀ w₁ u₀ s) hne := by
  classical
  unfold blockLinkSafe
  exact dif_neg hne

-- Borel measurability of `blockLinkSafe`

/-- A map `f : X → SU2` is Borel measurable iff its four quaternion coordinates are measurable. -/
lemma measurable_su2_iff {X : Type*} [MeasurableSpace X] (f : X → SU2) :
    Measurable f ↔
      Measurable (fun x => (f x).val.re) ∧
      Measurable (fun x => (f x).val.imI) ∧
      Measurable (fun x => (f x).val.imJ) ∧
      Measurable (fun x => (f x).val.imK) := by
  constructor
  · intro hf
    exact ⟨(Quaternion.continuous_re.comp SU2.continuous_val).measurable.comp hf,
           (Quaternion.continuous_imI.comp SU2.continuous_val).measurable.comp hf,
           (Quaternion.continuous_imJ.comp SU2.continuous_val).measurable.comp hf,
           (Quaternion.continuous_imK.comp SU2.continuous_val).measurable.comp hf⟩
  · rintro ⟨hre, hi, hj, hk⟩
    let S4 := {v : Fin 4 → ℝ // v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1}
    let toSU2 : S4 → SU2 := fun v =>
      ⟨⟨v.1 0, v.1 1, v.1 2, v.1 3⟩, by
        rw [Quaternion.normSq_def']
        exact v.2⟩
    have hcont_toSU2 : Continuous toSU2 := by
      rw [continuous_induced_rng]
      change Continuous (fun v : S4 => (toSU2 v).val)
      have h : (fun v : S4 => (toSU2 v).val) =
          fun v => Quaternion.linearIsometryEquivTuple.symm (WithLp.toLp 2 v.1) := by
        funext v
        ext <;> rfl
      rw [h]
      exact Quaternion.linearIsometryEquivTuple.symm.continuous.comp
        ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp continuous_subtype_val)
    have hpi : Measurable (fun x : X => ![(f x).val.re, (f x).val.imI, (f x).val.imJ, (f x).val.imK]) := by
      rw [measurable_pi_iff]
      intro i
      fin_cases i <;> assumption
    have hsub : Measurable (fun x : X =>
        (⟨![(f x).val.re, (f x).val.imI, (f x).val.imJ, (f x).val.imK], by
          have h := (f x).normSq_eq_one
          rw [Quaternion.normSq_def'] at h
          simpa using h⟩ : S4)) :=
      hpi.subtype_mk
    have hcomp : f = fun x => toSU2
        ⟨![(f x).val.re, (f x).val.imI, (f x).val.imJ, (f x).val.imK], by
          have h := (f x).normSq_eq_one
          rw [Quaternion.normSq_def'] at h
          simpa using h⟩ := by
      funext x
      apply SU2.ext
      ext <;> rfl
    rw [hcomp]
    exact hcont_toSU2.measurable.comp hsub

/-- **Borel Measurability of `blockLinkSafe`:**
    Composing `blockLinkSafe w₀ w₁` with any measurable straight path `u₀ : X → SU2` and
    measurable staple paths `s : Fin m → X → SU2` produces a Borel measurable map `X → SU2`. -/
theorem measurable_blockLinkSafe {X : Type*} [MeasurableSpace X] {m : ℕ}
    (w₀ w₁ : ℝ) (u₀ : X → SU2) (s : Fin m → X → SU2)
    (hu₀ : Measurable u₀) (hs : ∀ i, Measurable (s i)) :
    Measurable (fun x => blockLinkSafe w₀ w₁ (u₀ x) (fun i => s i x)) := by
  classical
  have hu₀_coords := (measurable_su2_iff u₀).mp hu₀
  have hs_coords : ∀ i,
      Measurable (fun x => (s i x).val.re) ∧
      Measurable (fun x => (s i x).val.imI) ∧
      Measurable (fun x => (s i x).val.imJ) ∧
      Measurable (fun x => (s i x).val.imK) :=
    fun i => (measurable_su2_iff (s i)).mp (hs i)
  have hQ_re : Measurable (fun x => (blockAvg w₀ w₁ (u₀ x) (fun i => s i x)).re) := by
    have heq : (fun x => (blockAvg w₀ w₁ (u₀ x) (fun i => s i x)).re) =
        fun x => w₀ * (u₀ x).val.re + w₁ * ∑ i : Fin m, (s i x).val.re := by
      funext x
      simp [blockAvg, Quaternion.re_add, quaternion_re_sum]
    rw [heq]
    exact (measurable_const.mul hu₀_coords.1).add
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => (hs_coords i).1))
  have hQ_imI : Measurable (fun x => (blockAvg w₀ w₁ (u₀ x) (fun i => s i x)).imI) := by
    have hsum_imI : ∀ (t : Finset (Fin m)) (f : Fin m → Quaternion ℝ),
        (∑ i ∈ t, f i).imI = ∑ i ∈ t, (f i).imI := by
      intro t f
      induction t using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Quaternion.imI_add, ih]
    have heq : (fun x => (blockAvg w₀ w₁ (u₀ x) (fun i => s i x)).imI) =
        fun x => w₀ * (u₀ x).val.imI + w₁ * ∑ i : Fin m, (s i x).val.imI := by
      funext x
      simp [blockAvg, Quaternion.imI_add, hsum_imI]
    rw [heq]
    exact (measurable_const.mul hu₀_coords.2.1).add
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => (hs_coords i).2.1))
  have hQ_imJ : Measurable (fun x => (blockAvg w₀ w₁ (u₀ x) (fun i => s i x)).imJ) := by
    have hsum_imJ : ∀ (t : Finset (Fin m)) (f : Fin m → Quaternion ℝ),
        (∑ i ∈ t, f i).imJ = ∑ i ∈ t, (f i).imJ := by
      intro t f
      induction t using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Quaternion.imJ_add, ih]
    have heq : (fun x => (blockAvg w₀ w₁ (u₀ x) (fun i => s i x)).imJ) =
        fun x => w₀ * (u₀ x).val.imJ + w₁ * ∑ i : Fin m, (s i x).val.imJ := by
      funext x
      simp [blockAvg, Quaternion.imJ_add, hsum_imJ]
    rw [heq]
    exact (measurable_const.mul hu₀_coords.2.2.1).add
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => (hs_coords i).2.2.1))
  have hQ_imK : Measurable (fun x => (blockAvg w₀ w₁ (u₀ x) (fun i => s i x)).imK) := by
    have hsum_imK : ∀ (t : Finset (Fin m)) (f : Fin m → Quaternion ℝ),
        (∑ i ∈ t, f i).imK = ∑ i ∈ t, (f i).imK := by
      intro t f
      induction t using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Quaternion.imK_add, ih]
    have heq : (fun x => (blockAvg w₀ w₁ (u₀ x) (fun i => s i x)).imK) =
        fun x => w₀ * (u₀ x).val.imK + w₁ * ∑ i : Fin m, (s i x).val.imK := by
      funext x
      simp [blockAvg, Quaternion.imK_add, hsum_imK]
    rw [heq]
    exact (measurable_const.mul hu₀_coords.2.2.2).add
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => (hs_coords i).2.2.2))
  have hQ_normSq : Measurable (fun x => (blockAvg w₀ w₁ (u₀ x) (fun i => s i x)).normSq) := by
    have heq : (fun x => (blockAvg w₀ w₁ (u₀ x) (fun i => s i x)).normSq) =
        fun x =>
          (blockAvg w₀ w₁ (u₀ x) (fun i => s i x)).re ^ 2 +
          (blockAvg w₀ w₁ (u₀ x) (fun i => s i x)).imI ^ 2 +
          (blockAvg w₀ w₁ (u₀ x) (fun i => s i x)).imJ ^ 2 +
          (blockAvg w₀ w₁ (u₀ x) (fun i => s i x)).imK ^ 2 := by
      funext x
      rw [Quaternion.normSq_def']
    rw [heq]
    exact (((hQ_re.pow_const 2).add (hQ_imI.pow_const 2)).add
      (hQ_imJ.pow_const 2)).add (hQ_imK.pow_const 2)
  have hinv_sqrt : Measurable (fun x => (Real.sqrt (blockAvg w₀ w₁ (u₀ x) (fun i => s i x)).normSq)⁻¹) :=
    (Real.continuous_sqrt.measurable.comp hQ_normSq).inv
  have hzero_set : MeasurableSet {x : X | blockAvg w₀ w₁ (u₀ x) (fun i => s i x) = 0} := by
    have heq : {x : X | blockAvg w₀ w₁ (u₀ x) (fun i => s i x) = 0} =
        (fun x => (blockAvg w₀ w₁ (u₀ x) (fun i => s i x)).normSq) ⁻¹' {0} := by
      ext x
      simp
    rw [heq]
    exact hQ_normSq (measurableSet_singleton 0)
  rw [measurable_su2_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : (fun x => (blockLinkSafe w₀ w₁ (u₀ x) (fun i => s i x)).val.re) =
        fun x => if blockAvg w₀ w₁ (u₀ x) (fun i => s i x) = 0 then (u₀ x).val.re
          else (Real.sqrt (blockAvg w₀ w₁ (u₀ x) (fun i => s i x)).normSq)⁻¹ *
            (blockAvg w₀ w₁ (u₀ x) (fun i => s i x)).re := by
      funext x
      unfold blockLinkSafe
      by_cases h : blockAvg w₀ w₁ (u₀ x) (fun i => s i x) = 0 <;> simp [h, polarUnit]
    rw [heq]
    exact Measurable.ite hzero_set hu₀_coords.1 (hinv_sqrt.mul hQ_re)
  · have heq : (fun x => (blockLinkSafe w₀ w₁ (u₀ x) (fun i => s i x)).val.imI) =
        fun x => if blockAvg w₀ w₁ (u₀ x) (fun i => s i x) = 0 then (u₀ x).val.imI
          else (Real.sqrt (blockAvg w₀ w₁ (u₀ x) (fun i => s i x)).normSq)⁻¹ *
            (blockAvg w₀ w₁ (u₀ x) (fun i => s i x)).imI := by
      funext x
      unfold blockLinkSafe
      by_cases h : blockAvg w₀ w₁ (u₀ x) (fun i => s i x) = 0 <;> simp [h, polarUnit]
    rw [heq]
    exact Measurable.ite hzero_set hu₀_coords.2.1 (hinv_sqrt.mul hQ_imI)
  · have heq : (fun x => (blockLinkSafe w₀ w₁ (u₀ x) (fun i => s i x)).val.imJ) =
        fun x => if blockAvg w₀ w₁ (u₀ x) (fun i => s i x) = 0 then (u₀ x).val.imJ
          else (Real.sqrt (blockAvg w₀ w₁ (u₀ x) (fun i => s i x)).normSq)⁻¹ *
            (blockAvg w₀ w₁ (u₀ x) (fun i => s i x)).imJ := by
      funext x
      unfold blockLinkSafe
      by_cases h : blockAvg w₀ w₁ (u₀ x) (fun i => s i x) = 0 <;> simp [h, polarUnit]
    rw [heq]
    exact Measurable.ite hzero_set hu₀_coords.2.2.1 (hinv_sqrt.mul hQ_imJ)
  · have heq : (fun x => (blockLinkSafe w₀ w₁ (u₀ x) (fun i => s i x)).val.imK) =
        fun x => if blockAvg w₀ w₁ (u₀ x) (fun i => s i x) = 0 then (u₀ x).val.imK
          else (Real.sqrt (blockAvg w₀ w₁ (u₀ x) (fun i => s i x)).normSq)⁻¹ *
            (blockAvg w₀ w₁ (u₀ x) (fun i => s i x)).imK := by
      funext x
      unfold blockLinkSafe
      by_cases h : blockAvg w₀ w₁ (u₀ x) (fun i => s i x) = 0 <;> simp [h, polarUnit]
    rw [heq]
    exact Measurable.ite hzero_set hu₀_coords.2.2.2 (hinv_sqrt.mul hQ_imK)

-- ============================================================================
-- Section 3: Actual Pushforward Blocked Measure `μ^{(k+1)} = B_{k*} μ^{(k)}`
--            and Coarse-Lattice `SU(2)` Gauge Invariance
-- ============================================================================

/-- Continuity of `applyGauge L g : GaugeConfig L.E → GaugeConfig L.E`. -/
lemma continuous_applyGauge (L : FiniteLattice) (g : GaugeTransform L.V) :
    Continuous (applyGauge L g) := by
  unfold applyGauge
  refine continuous_pi fun e => ?_
  exact (continuous_const.mul (continuous_apply e)).mul continuous_const

/-- Measurability of `applyGauge L g : GaugeConfig L.E → GaugeConfig L.E`. -/
lemma measurable_applyGauge (L : FiniteLattice) (g : GaugeTransform L.V) :
    Measurable (applyGauge L g) :=
  (continuous_applyGauge L g).measurable

/-- **Exact Local `SU(2)` Gauge Invariance of the Physical Finite-Volume Wilson Measure:**
    Every local gauge transformation `applyGauge L g` preserves `wilsonMeasure β L (prodHaarMeasure L.E μH)`. -/
theorem measurePreserving_applyGauge_wilsonMeasure
    (β : ℝ) (L : FiniteLattice) (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    (g : GaugeTransform L.V) :
    MeasurePreserving (applyGauge L g)
      (wilsonMeasure β L (prodHaarMeasure L.E μH))
      (wilsonMeasure β L (prodHaarMeasure L.E μH)) := by
  have hmeas_g : Measurable (applyGauge L g) := measurable_applyGauge L g
  refine ⟨hmeas_g, ?_⟩
  set μ₀ := prodHaarMeasure L.E μH
  have hmp₀ : MeasurePreserving (applyGauge L g) μ₀ μ₀ :=
    measurePreserving_applyGauge L μH g
  have hmeas_w : Measurable (fun U : GaugeConfig L.E => ENNReal.ofReal (wilsonBoltzmann β L U)) :=
    (continuous_wilsonBoltzmann β L).measurable.ennreal_ofReal
  ext s hs
  rw [Measure.map_apply hmeas_g hs]
  unfold wilsonMeasure
  simp only [Measure.smul_apply, smul_eq_mul,
    withDensity_apply _ (hmeas_g hs), withDensity_apply _ hs]
  congr 1
  have hrew :
      ∫⁻ U in (applyGauge L g) ⁻¹' s, ENNReal.ofReal (wilsonBoltzmann β L U) ∂μ₀ =
        ∫⁻ U, s.indicator (fun V => ENNReal.ofReal (wilsonBoltzmann β L V))
          (applyGauge L g U) ∂μ₀ := by
    rw [← lintegral_indicator (hmeas_g hs)]
    refine lintegral_congr fun U => ?_
    by_cases hU : applyGauge L g U ∈ s
    · simp [Set.indicator_of_mem, hU, wilsonBoltzmann_gauge_invariant]
    · simp [Set.indicator_of_notMem, hU]
  rw [hrew, ← lintegral_map (hmeas_w.indicator hs) hmeas_g, hmp₀.map_eq, lintegral_indicator hs]

/-- **Actual Pushforward Blocked Measure `μ^{(k+1)} = B_{k*} μ^{(k)}`:**
    Defined directly as Mathlib's measure pushforward `Measure.map B μ` on `GaugeConfig E_coarse`. -/
noncomputable def blockedMeasure {E_fine E_coarse : ℕ}
    (B : GaugeConfig E_fine → GaugeConfig E_coarse)
    (μ : Measure (GaugeConfig E_fine)) : Measure (GaugeConfig E_coarse) :=
  Measure.map B μ

/-- If `μ` is a probability measure and `B` is measurable, then `blockedMeasure B μ` is a
    genuine probability measure on the coarse configuration space `GaugeConfig E_coarse`. -/
theorem isProbabilityMeasure_blockedMeasure {E_fine E_coarse : ℕ}
    (B : GaugeConfig E_fine → GaugeConfig E_coarse) (hB : Measurable B)
    (μ : Measure (GaugeConfig E_fine)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (blockedMeasure B μ) :=
  Measure.isProbabilityMeasure_map hB.aemeasurable

/-- **Exact Preservation of Coarse Observable Expectations:**
    For every measurable coarse observable `f : GaugeConfig E_coarse → ℝ`,
    `∫ V, f V ∂(blockedMeasure B μ) = ∫ U, f (B U) ∂μ`. -/
theorem blockedMeasure_integral_eq {E_fine E_coarse : ℕ}
    (B : GaugeConfig E_fine → GaugeConfig E_coarse) (hB : Measurable B)
    (μ : Measure (GaugeConfig E_fine))
    (f : GaugeConfig E_coarse → ℝ) (hf : Measurable f) :
    ∫ V, f V ∂(blockedMeasure B μ) = ∫ U, f (B U) ∂μ :=
  integral_map hB.aemeasurable hf.aestronglyMeasurable

/-- **Coarse-Lattice `SU(2)` Gauge Invariance of the Pushforward Blocked Measure:**
    If `μ` is invariant under fine-lattice gauge transformations and `B` is gauge-covariant
    (`∀ g_c, ∃ g_f, ∀ U, B (applyGauge L_fine g_f U) = applyGauge L_coarse g_c (B U)`),
    then `blockedMeasure B μ` is strictly invariant under every coarse-lattice gauge
    transformation `applyGauge L_coarse g_c`. -/
theorem blockedMeasure_coarse_gauge_invariant
    (L_fine L_coarse : FiniteLattice)
    (B : GaugeConfig L_fine.E → GaugeConfig L_coarse.E) (hB : Measurable B)
    (μ : Measure (GaugeConfig L_fine.E))
    (hμ : ∀ g_f : GaugeTransform L_fine.V,
      MeasurePreserving (applyGauge L_fine g_f) μ μ)
    (hcov : ∀ g_c : GaugeTransform L_coarse.V, ∃ g_f : GaugeTransform L_fine.V,
      ∀ U : GaugeConfig L_fine.E,
        B (applyGauge L_fine g_f U) = applyGauge L_coarse g_c (B U))
    (g_c : GaugeTransform L_coarse.V) :
    MeasurePreserving (applyGauge L_coarse g_c) (blockedMeasure B μ) (blockedMeasure B μ) := by
  have hmeas_gc : Measurable (applyGauge L_coarse g_c) := measurable_applyGauge L_coarse g_c
  refine ⟨hmeas_gc, ?_⟩
  rcases hcov g_c with ⟨g_f, hgf⟩
  unfold blockedMeasure
  rw [Measure.map_map hmeas_gc hB]
  have hcomp : applyGauge L_coarse g_c ∘ B = B ∘ applyGauge L_fine g_f := by
    funext U
    exact (hgf U).symm
  rw [hcomp, ← Measure.map_map hB (measurable_applyGauge L_fine g_f), (hμ g_f).map_eq]

-- ============================================================================
-- Section 4: Concrete Instantiation — `BalabanBlockingScheme` on `wilsonMeasure`
-- ============================================================================

/-- Extension of a coarse gauge transformation `g_c : GaugeTransform V_c` along an injective
    vertex embedding `embedV : Fin V_c → Fin V_f`, setting `g_f v = g_c w` when `embedV w = v`
    and `1` on non-coarse fine vertices. -/
noncomputable def extendGauge {V_c V_f : ℕ} (embedV : Fin V_c → Fin V_f)
    (g_c : GaugeTransform V_c) : GaugeTransform V_f :=
  fun v =>
    letI := Classical.propDecidable
    if h : ∃ w : Fin V_c, embedV w = v then g_c (Classical.choose h) else 1

lemma extendGauge_apply_embedV {V_c V_f : ℕ} {embedV : Fin V_c → Fin V_f}
    (hinj : Function.Injective embedV) (g_c : GaugeTransform V_c) (w : Fin V_c) :
    extendGauge embedV g_c (embedV w) = g_c w := by
  classical
  unfold extendGauge
  have hex : ∃ w' : Fin V_c, embedV w' = embedV w := ⟨w, rfl⟩
  rw [dif_pos hex]
  congr 1
  exact hinj (Classical.choose_spec hex)

/-- A concrete Balaban-style gauge-covariant blocking scheme from a fine lattice `L_fine`
    to a coarse lattice `L_coarse` with `m` staple paths per coarse link (`m = 6` in 4D). -/
structure BalabanBlockingScheme (L_fine L_coarse : FiniteLattice) where
  embedV : Fin L_coarse.V → Fin L_fine.V
  embedV_injective : Function.Injective embedV
  m : ℕ
  w₀ : ℝ
  w₁ : ℝ
  straightPath : Fin L_coarse.E → GaugeConfig L_fine.E → SU2
  staplePath : Fin L_coarse.E → Fin m → GaugeConfig L_fine.E → SU2
  measurable_straightPath : ∀ e, Measurable (straightPath e)
  measurable_staplePath : ∀ e i, Measurable (staplePath e i)
  straightPath_covariant : ∀ e (g_f : GaugeTransform L_fine.V) (U : GaugeConfig L_fine.E),
    straightPath e (applyGauge L_fine g_f U) =
      g_f (embedV (L_coarse.src e)) * straightPath e U * (g_f (embedV (L_coarse.dst e)))⁻¹
  staplePath_covariant : ∀ e i (g_f : GaugeTransform L_fine.V) (U : GaugeConfig L_fine.E),
    staplePath e i (applyGauge L_fine g_f U) =
      g_f (embedV (L_coarse.src e)) * staplePath e i U * (g_f (embedV (L_coarse.dst e)))⁻¹

namespace BalabanBlockingScheme

variable {L_fine L_coarse : FiniteLattice} (S : BalabanBlockingScheme L_fine L_coarse)

/-- The concrete coarse-lattice Balaban blocking map `B : GaugeConfig L_fine.E → GaugeConfig L_coarse.E`
    built edge-by-edge via `blockLinkSafe`. -/
noncomputable def blockMap (U : GaugeConfig L_fine.E) : GaugeConfig L_coarse.E :=
  fun e => blockLinkSafe S.w₀ S.w₁ (S.straightPath e U) (fun i => S.staplePath e i U)

/-- `S.blockMap` is Borel measurable on `GaugeConfig L_fine.E`. -/
theorem measurable_blockMap : Measurable S.blockMap := by
  unfold blockMap
  refine measurable_pi_lambda _ fun e => ?_
  exact measurable_blockLinkSafe S.w₀ S.w₁ (S.straightPath e) (fun i => S.staplePath e i)
    (S.measurable_straightPath e) (S.measurable_staplePath e)

/-- Blocking intertwines every fine gauge transformation with its restriction to
the embedded coarse vertices, including when the edgewise quaternion average vanishes. -/
theorem blockMap_applyGauge (g_f : GaugeTransform L_fine.V) (U : GaugeConfig L_fine.E) :
    S.blockMap (applyGauge L_fine g_f U) = applyGauge L_coarse (g_f ∘ S.embedV) (S.blockMap U) := by
  funext e
  change blockLinkSafe S.w₀ S.w₁
      (S.straightPath e (applyGauge L_fine g_f U))
      (fun i => S.staplePath e i (applyGauge L_fine g_f U)) = _
  rw [S.straightPath_covariant e]
  simp_rw [S.staplePath_covariant]
  exact blockLinkSafe_gauge_covariant S.w₀ S.w₁
    (g_f (S.embedV (L_coarse.src e))) (g_f (S.embedV (L_coarse.dst e)))
    (S.straightPath e U) (fun i => S.staplePath e i U)

/-- `S.blockMap` intertwines every coarse gauge transformation `g_c` with its fine extension
    `extendGauge S.embedV g_c`. -/
theorem blockMap_gauge_covariant (g_c : GaugeTransform L_coarse.V) :
    ∃ g_f : GaugeTransform L_fine.V, ∀ U : GaugeConfig L_fine.E,
      S.blockMap (applyGauge L_fine g_f U) = applyGauge L_coarse g_c (S.blockMap U) := by
  refine ⟨extendGauge S.embedV g_c, fun U => ?_⟩
  rw [S.blockMap_applyGauge]
  congr 1
  funext w
  exact extendGauge_apply_embedV S.embedV_injective g_c w

/-- Blocking on gauge orbits, induced by the same map used for the Wilson pushforward. -/
noncomputable def blockOrbitMap : GaugeOrbit L_fine → GaugeOrbit L_coarse :=
  liftGaugeInvariant L_fine (gaugeOrbit L_coarse ∘ S.blockMap) fun g U => by
    simp [Function.comp_def, S.blockMap_applyGauge]

@[simp]
theorem blockOrbitMap_gaugeOrbit (U : GaugeConfig L_fine.E) :
    S.blockOrbitMap (gaugeOrbit L_fine U) = gaugeOrbit L_coarse (S.blockMap U) := rfl

theorem measurable_blockOrbitMap : Measurable S.blockOrbitMap :=
  measurable_liftGaugeInvariant _ _ _ ((measurable_gaugeOrbit _).comp S.measurable_blockMap)

/-- **Actual Pushforward Blocked Physical Wilson Measure:**
    `μ_blocked = B_* (wilsonMeasure β L_fine (prodHaarMeasure L_fine.E canonicalHaarSU2))`. -/
noncomputable def blockedWilsonMeasure (β : ℝ) : Measure (GaugeConfig L_coarse.E) :=
  blockedMeasure S.blockMap
    (wilsonMeasure β L_fine (prodHaarMeasure L_fine.E canonicalHaarSU2))

/-- The blocked physical Wilson measure is a genuine probability measure on `GaugeConfig L_coarse.E`. -/
theorem isProbabilityMeasure_blockedWilsonMeasure (β : ℝ) :
    IsProbabilityMeasure (S.blockedWilsonMeasure β) :=
  isProbabilityMeasure_blockedMeasure S.blockMap S.measurable_blockMap _

/-- Blocking the canonical-Haar Wilson law on gauge orbits agrees with projecting
the existing blocked Wilson law to coarse gauge orbits. -/
theorem map_blockOrbitMap_wilsonMeasure (β : ℝ) :
    Measure.map S.blockOrbitMap
      (Measure.map (gaugeOrbit L_fine)
        (wilsonMeasure β L_fine (prodHaarMeasure L_fine.E canonicalHaarSU2))) =
    Measure.map (gaugeOrbit L_coarse) (S.blockedWilsonMeasure β) := by
  unfold blockedWilsonMeasure blockedMeasure
  rw [Measure.map_map S.measurable_blockOrbitMap (measurable_gaugeOrbit _),
    Measure.map_map (measurable_gaugeOrbit _) S.measurable_blockMap]
  rfl

/-- Every measurable coarse gauge-orbit observable has the same expectation on the
quotient pushforward of the Wilson law as its pullback to the fine configurations. -/
theorem integral_blockOrbitMap_wilsonMeasure (β : ℝ)
    (F : GaugeOrbit L_coarse → ℝ) (hF : Measurable F) :
    ∫ W, F W ∂(Measure.map (gaugeOrbit L_coarse) (S.blockedWilsonMeasure β)) =
    ∫ U, F (S.blockOrbitMap (gaugeOrbit L_fine U))
      ∂(wilsonMeasure β L_fine (prodHaarMeasure L_fine.E canonicalHaarSU2)) := by
  rw [← S.map_blockOrbitMap_wilsonMeasure β,
    Measure.map_map S.measurable_blockOrbitMap (measurable_gaugeOrbit _)]
  exact integral_map (S.measurable_blockOrbitMap.comp (measurable_gaugeOrbit _)).aemeasurable
    hF.aestronglyMeasurable

/-- The coarse plaquette trace measured on blocked gauge orbits is exactly the
normalized plaquette trace of the blocked links measured under the fine Wilson law. -/
theorem integral_orbitPlaquetteHalfTrace_blockedWilsonMeasure (β : ℝ) (p : Fin L_coarse.P) :
    ∫ W, orbitPlaquetteHalfTrace L_coarse p W
      ∂(Measure.map (gaugeOrbit L_coarse) (S.blockedWilsonMeasure β)) =
    ∫ U, halfTr (plaqHolonomy L_coarse (S.blockMap U) p)
      ∂(wilsonMeasure β L_fine (prodHaarMeasure L_fine.E canonicalHaarSU2)) := by
  simpa only [blockOrbitMap_gaugeOrbit, orbitPlaquetteHalfTrace_gaugeOrbit] using
    S.integral_blockOrbitMap_wilsonMeasure β (orbitPlaquetteHalfTrace L_coarse p)
      (measurable_orbitPlaquetteHalfTrace L_coarse p)

/-- **Coarse-Lattice `SU(2)` Gauge Invariance of the Blocked Physical Wilson Measure:**
    For every coupling `β : ℝ` and every coarse-lattice gauge transformation `g_c`,
    `applyGauge L_coarse g_c` preserves `S.blockedWilsonMeasure β`. -/
theorem blockedWilsonMeasure_coarse_gauge_invariant (β : ℝ) (g_c : GaugeTransform L_coarse.V) :
    MeasurePreserving (applyGauge L_coarse g_c)
      (S.blockedWilsonMeasure β) (S.blockedWilsonMeasure β) :=
  blockedMeasure_coarse_gauge_invariant L_fine L_coarse S.blockMap S.measurable_blockMap
    (wilsonMeasure β L_fine (prodHaarMeasure L_fine.E canonicalHaarSU2))
    (fun g_f => measurePreserving_applyGauge_wilsonMeasure β L_fine canonicalHaarSU2 g_f)
    S.blockMap_gauge_covariant g_c

/-- **Coarse-Lattice Elitzur's Theorem for the Blocked Physical Wilson Measure:**
    For any coarse link `e` with distinct endpoints (`L_coarse.src e ≠ L_coarse.dst e`),
    the blocked-measure expectation of `halfTr (V e)` vanishes identically. -/
theorem blockedWilsonMeasure_elitzur_zero (β : ℝ) (e : Fin L_coarse.E)
    (hne : L_coarse.src e ≠ L_coarse.dst e) :
    ∫ V, halfTr (V e) ∂(S.blockedWilsonMeasure β) = 0 := by
  let g_c : GaugeTransform L_coarse.V := fun v => if v = L_coarse.src e then SU2.negOne else 1
  have hmp := S.blockedWilsonMeasure_coarse_gauge_invariant β g_c
  have hcont : Continuous (fun V : GaugeConfig L_coarse.E => halfTr (V e)) :=
    continuous_halfTr.comp (continuous_apply e)
  have hint_eq :
      ∫ V, halfTr (V e) ∂(S.blockedWilsonMeasure β) =
        ∫ V, halfTr ((applyGauge L_coarse g_c V) e) ∂(S.blockedWilsonMeasure β) := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable hcont.measurable.aestronglyMeasurable
  have hneg_fun :
      (fun V : GaugeConfig L_coarse.E => halfTr ((applyGauge L_coarse g_c V) e)) =
        fun V => -halfTr (V e) := by
    funext V
    have hsrc : g_c (L_coarse.src e) = SU2.negOne := by simp [g_c]
    have hdst : g_c (L_coarse.dst e) = 1 := by simp [g_c, hne.symm]
    simp only [applyGauge, hsrc, hdst, inv_one, mul_one, halfTr_negOne_mul]
  rw [hneg_fun, integral_neg] at hint_eq
  linarith

end BalabanBlockingScheme

end

end MathIR.YM.SU2GaugeCovariantRG

#print axioms MathIR.YM.SU2GaugeCovariantRG.su2_sub_normSq_eq
#print axioms MathIR.YM.SU2GaugeCovariantRG.su2_sub_norm_le_of_small_plaq
#print axioms MathIR.YM.SU2GaugeCovariantRG.re_inv_mul_blockAvg
#print axioms MathIR.YM.SU2GaugeCovariantRG.blockAvg_sqrt_normSq_ge
#print axioms MathIR.YM.SU2GaugeCovariantRG.blockAvg_ne_zero_of_small_field
#print axioms MathIR.YM.SU2GaugeCovariantRG.blockAvg_sqrt_normSq_le
#print axioms MathIR.YM.SU2GaugeCovariantRG.halfTr_polarUnit_blockAvg_mul_inv_ge
#print axioms MathIR.YM.SU2GaugeCovariantRG.one_sub_halfTr_polarUnit_blockAvg_le
#print axioms MathIR.YM.SU2GaugeCovariantRG.blockAvg_gauge_covariant
#print axioms MathIR.YM.SU2GaugeCovariantRG.blockAvg_normSq_gauge_invariant
#print axioms MathIR.YM.SU2GaugeCovariantRG.blockLinkSafe_gauge_covariant
#print axioms MathIR.YM.SU2GaugeCovariantRG.blockLinkSafe_eq_polar_on_small_field
#print axioms MathIR.YM.SU2GaugeCovariantRG.measurable_blockLinkSafe
#print axioms MathIR.YM.SU2GaugeCovariantRG.measurePreserving_applyGauge_wilsonMeasure
#print axioms MathIR.YM.SU2GaugeCovariantRG.isProbabilityMeasure_blockedMeasure
#print axioms MathIR.YM.SU2GaugeCovariantRG.blockedMeasure_integral_eq
#print axioms MathIR.YM.SU2GaugeCovariantRG.blockedMeasure_coarse_gauge_invariant
#print axioms MathIR.YM.SU2GaugeCovariantRG.BalabanBlockingScheme.isProbabilityMeasure_blockedWilsonMeasure
#print axioms MathIR.YM.SU2GaugeCovariantRG.BalabanBlockingScheme.blockedWilsonMeasure_coarse_gauge_invariant
#print axioms MathIR.YM.SU2GaugeCovariantRG.BalabanBlockingScheme.blockedWilsonMeasure_elitzur_zero
#print axioms MathIR.YM.SU2GaugeCovariantRG.BalabanBlockingScheme.blockMap_applyGauge
#print axioms MathIR.YM.SU2GaugeCovariantRG.BalabanBlockingScheme.map_blockOrbitMap_wilsonMeasure
#print axioms MathIR.YM.SU2GaugeCovariantRG.BalabanBlockingScheme.integral_blockOrbitMap_wilsonMeasure
#print axioms MathIR.YM.SU2GaugeCovariantRG.BalabanBlockingScheme.integral_orbitPlaquetteHalfTrace_blockedWilsonMeasure
