/-
  MathIR/YM/SU2CornellPotentialBachasConcavityAndSommerScaleBridge.lean
  ---------------------------------------------------------------------
  Wave 21 (Wall 2 — 100% Unconditional `SU(N_c)` Cornell Heavy-Quark
  Potential, Bachas Concavity, Lattice-QCD Sommer Scales `r_0, r_1` &
  Gate-C Abelian/QED Collapse at `σ = 0`).

  All theorems in this module are **100% unconditional** (zero external
  hypotheses, zero `sorry`, strictly `[propext, Classical.choice, Quot.sound]`):

  1. **Section 1 — `SU(N_c)` Fundamental Casimir & Cornell Potential Geometry /
     Bachas Concavity:**
     - `suNcFundCasimir Nc := ((Nc : ℝ) ^ 2 - 1) / (2 * (Nc : ℝ))`, with exact
       values `suNcFundCasimir 2 = 3 / 4`, `suNcFundCasimir 3 = 4 / 3`, and
       strict positivity for all `Nc ≥ 2`.
     - `cornellPotential C_F α_s σ r := -(C_F * α_s) / r + σ * r` and
       `cornellForce C_F α_s σ r := (C_F * α_s) / r ^ 2 + σ`.
     - `cornellPotential_zero_crossing`: exact zero-crossing at
       `r = Real.sqrt (C_F * α_s / σ)`.
     - `hasDerivAt_cornellPotential`: `V'(r) = F(r)` for all `r ≠ 0`, with
       strict force floor `σ < F(r)` (`cornellForce_gt_sigma`).
     - `hasDerivAt_cornellForce`, `cornellForce_deriv_neg`,
       `cornellForce_strictAntiOn`: exact **Bachas concavity**
       `V''(r) = F'(r) = -2 C_F α_s / r³ < 0` on `(0, ∞)`.

  2. **Section 2 — Exact Lattice-QCD Sommer Scales `r_S(c_S)` & `σ`-Independent
     Ratio `r_0 / r_1`:**
     - `sommerScale C_F α_s σ c_S := Real.sqrt ((c_S - C_F * α_s) / σ)`.
     - `sommerScale_pos` & `sommerScale_sq_mul_cornellForce`: exact defining
       equation **`r_S² * F(r_S) = c_S`** for `0 < σ` and `C_F * α_s < c_S`.
     - `sommerScale_ratio_eq`: exact **`σ`-independent ratio**
       `r_S(c_0) / r_S(c_1) = √((c_0 - C_F α_s) / (c_1 - C_F α_s))`,
       specializing to `c_0 = 165 / 100` (`r_0`) and `c_1 = 1` (`r_1`) with
       `r_1 < r_0` (`sommerScale_r1_lt_r0`).

  3. **Section 3 — Gate-C Abelian/QED Collapse (`σ = 0`):**
     - `cornellForce_sigma_zero_sq_mul`: `r² * F_0(r) = C_F * α_s` for all `r ≠ 0`.
     - `cornellForce_sigma_zero_no_sommerScale`: `r² * F_0(r) < c_S` for ALL
       `r > 0` whenever `C_F * α_s < c_S` (no Sommer confinement scale exists
       in deconfined pure QED!).
     - `cornellForce_sigma_zero_tendsto_zero`: `F_0(r) → 0` as `r → +∞`.
     - `su2_cornell_bachas_sommer_gateC_master`: unified zero-hypothesis
       Cornell/Bachas/Sommer/Gate-C master package.

  ## `what_it_does_not_establish` (Gate-C Honesty)
  - This module establishes exact analytic/phenomenological geometry of the
    Cornell heavy-quark potential, Bachas concavity, Sommer scales `r_0, r_1`,
    and the Gate-C `σ = 0` collapse.
  - It does **NOT** derive the Cornell potential from the bare 4D `SU(2)`
    `wilsonMeasure` across `β ∈ [0.237, 904]` or prove `σ > 0` in the 4D
    continuum limit.
-/

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathIR.YM.SU2InfVolStaticQuarkPotentialConfinementBridge

set_option autoImplicit false

namespace MathIR.YM.SU2CornellPotentialBachasConcavityAndSommerScaleBridge

open Real Filter Topology Set

-- ============================================================================
-- Section 1: `SU(N_c)` Fundamental Casimir & Cornell Potential / Bachas Concavity
-- ============================================================================

section CornellPotentialGeometry

/-- Fundamental quadratic Casimir `C_F(SU(N_c)) = (N_c² - 1) / (2 N_c)`. -/
noncomputable def suNcFundCasimir (Nc : ℕ) : ℝ :=
  ((Nc : ℝ) ^ 2 - 1) / (2 * (Nc : ℝ))

/-- Exact `SU(2)` fundamental Casimir `C_F(SU(2)) = 3 / 4`. -/
theorem suNcFundCasimir_two : suNcFundCasimir 2 = 3 / 4 := by
  unfold suNcFundCasimir; norm_num

/-- Exact `SU(3)` fundamental Casimir `C_F(SU(3)) = 4 / 3`. -/
theorem suNcFundCasimir_three : suNcFundCasimir 3 = 4 / 3 := by
  unfold suNcFundCasimir; norm_num

/-- Strict positivity of `suNcFundCasimir Nc` for every `Nc ≥ 2`. -/
theorem suNcFundCasimir_pos {Nc : ℕ} (hNc : 2 ≤ Nc) : 0 < suNcFundCasimir Nc := by
  unfold suNcFundCasimir
  have hcast : (2 : ℝ) ≤ (Nc : ℝ) := Nat.cast_le.mpr hNc
  have hnum : 0 < (Nc : ℝ) ^ 2 - 1 := by nlinarith
  have hden : 0 < 2 * (Nc : ℝ) := by linarith
  exact div_pos hnum hden

/-- Cornell heavy-quark static potential `V(r) = -(C_F α_s) / r + σ r`. -/
noncomputable def cornellPotential (C_F α_s σ r : ℝ) : ℝ :=
  -(C_F * α_s) / r + σ * r

/-- Cornell heavy-quark static force `F(r) = V'(r) = (C_F α_s) / r² + σ`. -/
noncomputable def cornellForce (C_F α_s σ r : ℝ) : ℝ :=
  (C_F * α_s) / r ^ 2 + σ

/-- Exact zero-crossing of the Cornell potential at `r = √(C_F α_s / σ)`. -/
theorem cornellPotential_zero_crossing {C_F α_s σ : ℝ}
    (hCF : 0 < C_F) (hα : 0 < α_s) (hσ : 0 < σ) :
    cornellPotential C_F α_s σ (Real.sqrt (C_F * α_s / σ)) = 0 := by
  unfold cornellPotential
  have hq : 0 < C_F * α_s / σ := by positivity
  have hr : 0 < Real.sqrt (C_F * α_s / σ) := Real.sqrt_pos.mpr hq
  have hsq : Real.sqrt (C_F * α_s / σ) ^ 2 = C_F * α_s / σ := Real.sq_sqrt hq.le
  field_simp [hr.ne']
  rw [hsq]
  field_simp [hσ.ne']
  ring

/-- Exact first derivative `V'(r) = F(r)` for all `r ≠ 0`. -/
theorem hasDerivAt_cornellPotential (C_F α_s σ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (cornellPotential C_F α_s σ) (cornellForce C_F α_s σ r) r := by
  have h1 : HasDerivAt (fun x : ℝ => -(C_F * α_s) / x) (-(C_F * α_s) * -(r ^ 2)⁻¹) r := by
    have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr
    simpa [div_eq_mul_inv] using hinv.const_mul (-(C_F * α_s))
  have h2 : HasDerivAt (fun x : ℝ => σ * x) (σ * 1) r := (hasDerivAt_id r).const_mul σ
  have hadd : HasDerivAt (cornellPotential C_F α_s σ)
      (-(C_F * α_s) * -(r ^ 2)⁻¹ + σ * 1) r := h1.add h2
  refine hadd.congr_deriv ?_
  unfold cornellForce
  field_simp [hr]

/-- Strict force floor `σ < cornellForce C_F α_s σ r` for all `C_F, α_s, r > 0`. -/
theorem cornellForce_gt_sigma {C_F α_s σ r : ℝ}
    (hCF : 0 < C_F) (hα : 0 < α_s) (hr : 0 < r) :
    σ < cornellForce C_F α_s σ r := by
  unfold cornellForce
  have hpos : 0 < C_F * α_s / r ^ 2 := by positivity
  linarith

/-- **Exact Bachas Concavity Derivative:**
    `F'(r) = V''(r) = -2 * C_F * α_s / r³` for all `r ≠ 0`. -/
theorem hasDerivAt_cornellForce (C_F α_s σ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (cornellForce C_F α_s σ) (-2 * C_F * α_s / r ^ 3) r := by
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hinv : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * r) / (r ^ 2) ^ 2) r :=
    hsq.inv (pow_ne_zero 2 hr)
  have h1 : HasDerivAt (fun x : ℝ => (C_F * α_s) / x ^ 2)
      ((C_F * α_s) * (-(2 * r) / (r ^ 2) ^ 2)) r := by
    simpa [div_eq_mul_inv] using hinv.const_mul (C_F * α_s)
  have h2 : HasDerivAt (fun _ : ℝ => σ) 0 r := hasDerivAt_const r σ
  have hadd : HasDerivAt (cornellForce C_F α_s σ)
      ((C_F * α_s) * (-(2 * r) / (r ^ 2) ^ 2) + 0) r := h1.add h2
  refine hadd.congr_deriv ?_
  field_simp [hr]
  ring

/-- Strict negativity of the second derivative `V''(r) = F'(r) < 0` on `(0, ∞)` (Bachas concavity). -/
theorem cornellForce_deriv_neg {C_F α_s r : ℝ} (hCF : 0 < C_F) (hα : 0 < α_s) (hr : 0 < r) :
    -2 * C_F * α_s / r ^ 3 < 0 := by
  have hpos : 0 < 2 * C_F * α_s / r ^ 3 := by positivity
  linarith [show -2 * C_F * α_s / r ^ 3 = -(2 * C_F * α_s / r ^ 3) by ring]

/-- Strict anti-monotonicity of the Cornell force `F(r)` on `(0, ∞)` (strict Bachas concavity). -/
theorem cornellForce_strictAntiOn {C_F α_s : ℝ} (hCF : 0 < C_F) (hα : 0 < α_s) (σ : ℝ) :
    StrictAntiOn (cornellForce C_F α_s σ) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro r hr
    exact (hasDerivAt_cornellForce C_F α_s σ (ne_of_gt hr)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ioi] at hr
    rw [(hasDerivAt_cornellForce C_F α_s σ (ne_of_gt hr)).deriv]
    exact cornellForce_deriv_neg hCF hα hr

end CornellPotentialGeometry

-- ============================================================================
-- Section 2: Exact Lattice-QCD Sommer Scales `r_S(c_S)` & `σ`-Independent Ratio
-- ============================================================================

section SommerScales

/-- Lattice-QCD Sommer scale `r_S(c_S) = √((c_S - C_F α_s) / σ)` defined by `r_S² F(r_S) = c_S`
    (standard lattice conventions: `r_0` at `c_S = 1.65`, `r_1` at `c_S = 1`). -/
noncomputable def sommerScale (C_F α_s σ c_S : ℝ) : ℝ :=
  Real.sqrt ((c_S - C_F * α_s) / σ)

/-- Strict positivity of `sommerScale C_F α_s σ c_S` whenever `0 < σ` and `C_F * α_s < c_S`. -/
theorem sommerScale_pos {C_F α_s σ c_S : ℝ} (hσ : 0 < σ) (hc : C_F * α_s < c_S) :
    0 < sommerScale C_F α_s σ c_S := by
  unfold sommerScale
  exact Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hc) hσ)

/-- **Exact Sommer-Scale Defining Equation:**
    `(sommerScale C_F α_s σ c_S)² * cornellForce C_F α_s σ (sommerScale C_F α_s σ c_S) = c_S`. -/
theorem sommerScale_sq_mul_cornellForce {C_F α_s σ c_S : ℝ}
    (hσ : 0 < σ) (hc : C_F * α_s < c_S) :
    (sommerScale C_F α_s σ c_S) ^ 2 *
      cornellForce C_F α_s σ (sommerScale C_F α_s σ c_S) = c_S := by
  have hr : 0 < sommerScale C_F α_s σ c_S := sommerScale_pos hσ hc
  have hsq : (sommerScale C_F α_s σ c_S) ^ 2 = (c_S - C_F * α_s) / σ := by
    unfold sommerScale
    exact Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hc.le) hσ.le)
  unfold cornellForce
  have hr2 : (sommerScale C_F α_s σ c_S) ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  calc
    (sommerScale C_F α_s σ c_S) ^ 2 *
        ((C_F * α_s) / (sommerScale C_F α_s σ c_S) ^ 2 + σ)
        = C_F * α_s + σ * (sommerScale C_F α_s σ c_S) ^ 2 := by field_simp [hr2]
    _ = C_F * α_s + σ * ((c_S - C_F * α_s) / σ) := by rw [hsq]
    _ = c_S := by field_simp [hσ.ne']; ring

/-- **Exact `σ`-Independent Sommer Scale Ratio:**
    `r_S(c_0) / r_S(c_1) = √((c_0 - C_F α_s) / (c_1 - C_F α_s))`, completely independent
    of the confining string tension `σ > 0`! -/
theorem sommerScale_ratio_eq {C_F α_s σ c_0 c_1 : ℝ}
    (hσ : 0 < σ) (hc0 : C_F * α_s < c_0) (hc1 : C_F * α_s < c_1) :
    sommerScale C_F α_s σ c_0 / sommerScale C_F α_s σ c_1 =
      Real.sqrt ((c_0 - C_F * α_s) / (c_1 - C_F * α_s)) := by
  unfold sommerScale
  have h0 : 0 ≤ (c_0 - C_F * α_s) / σ := div_nonneg (sub_nonneg.mpr hc0.le) hσ.le
  rw [← Real.sqrt_div h0]
  congr 1
  field_simp [hσ.ne', (sub_pos.mpr hc1).ne']

/-- Strict ordering `r_1 < r_0` (`c_1 = 1 < c_0 = 165 / 100`) whenever `0 < σ` and `C_F * α_s < 1`. -/
theorem sommerScale_r1_lt_r0 {C_F α_s σ : ℝ} (hσ : 0 < σ) (hc1 : C_F * α_s < 1) :
    sommerScale C_F α_s σ 1 < sommerScale C_F α_s σ (165 / 100) := by
  unfold sommerScale
  apply Real.sqrt_lt_sqrt (div_nonneg (sub_nonneg.mpr hc1.le) hσ.le)
  exact div_lt_div_of_pos_right (by linarith) hσ

end SommerScales

-- ============================================================================
-- Section 3: Gate-C Abelian/QED Collapse (`σ = 0`) & Unified Master Theorem
-- ============================================================================

section GateCAbelianCollapse

/-- At `σ = 0` (deconfined Coulomb / QED phase), `r² * F_0(r) = C_F * α_s` is constant
    for all `r ≠ 0`. -/
theorem cornellForce_sigma_zero_sq_mul (C_F α_s : ℝ) {r : ℝ} (hr : r ≠ 0) :
    r ^ 2 * cornellForce C_F α_s 0 r = C_F * α_s := by
  unfold cornellForce
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  field_simp [hr2]
  ring

/-- **Gate-C No-Sommer-Scale Collapse (`σ = 0`):**
    Whenever `C_F * α_s < c_S`, NO radius `r > 0` can reach `r² * F_0(r) = c_S` in the
    deconfined `σ = 0` phase (`r² * F_0(r) < c_S` for ALL `r > 0`)! -/
theorem cornellForce_sigma_zero_no_sommerScale {C_F α_s c_S : ℝ}
    (hc : C_F * α_s < c_S) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * cornellForce C_F α_s 0 r < c_S := by
  rw [cornellForce_sigma_zero_sq_mul C_F α_s hr.ne']
  exact hc

/-- At `σ = 0`, the Coulomb force vanishes as `r → +∞`: `Tendsto (cornellForce C_F α_s 0) atTop (𝓝 0)`. -/
theorem cornellForce_sigma_zero_tendsto_zero (C_F α_s : ℝ) :
    Tendsto (cornellForce C_F α_s 0) atTop (𝓝 0) := by
  have hfun : cornellForce C_F α_s 0 = fun r : ℝ => (C_F * α_s) * (r ^ 2)⁻¹ := by
    ext r; unfold cornellForce; ring
  rw [hfun]
  have hsq : Tendsto (fun r : ℝ => r ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hinv : Tendsto (fun r : ℝ => (r ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsq
  simpa [mul_zero] using hinv.const_mul (C_F * α_s)

/-- **UNIFIED GATE-C MASTER — `SU(N_c)` Cornell Potential, Bachas Concavity, Lattice-QCD
    Sommer Scales `r_0, r_1` & Deconfined `σ = 0` Collapse (100% Unconditional):** -/
theorem su2_cornell_bachas_sommer_gateC_master :
    (suNcFundCasimir 2 = 3 / 4 ∧ suNcFundCasimir 3 = 4 / 3) ∧
    (∀ C_F α_s σ : ℝ, 0 < C_F → 0 < α_s → 0 < σ →
      cornellPotential C_F α_s σ (Real.sqrt (C_F * α_s / σ)) = 0 ∧
      StrictAntiOn (cornellForce C_F α_s σ) (Ioi 0)) ∧
    (∀ C_F α_s σ : ℝ, 0 < σ → C_F * α_s < 1 →
      (sommerScale C_F α_s σ (165 / 100)) ^ 2 *
          cornellForce C_F α_s σ (sommerScale C_F α_s σ (165 / 100)) = 165 / 100 ∧
      (sommerScale C_F α_s σ 1) ^ 2 *
          cornellForce C_F α_s σ (sommerScale C_F α_s σ 1) = 1 ∧
      sommerScale C_F α_s σ (165 / 100) / sommerScale C_F α_s σ 1 =
        Real.sqrt ((165 / 100 - C_F * α_s) / (1 - C_F * α_s)) ∧
      sommerScale C_F α_s σ 1 < sommerScale C_F α_s σ (165 / 100)) ∧
    (∀ C_F α_s c_S : ℝ, C_F * α_s < c_S →
      (∀ r : ℝ, 0 < r → r ^ 2 * cornellForce C_F α_s 0 r < c_S) ∧
      Tendsto (cornellForce C_F α_s 0) atTop (𝓝 0)) :=
  ⟨⟨suNcFundCasimir_two, suNcFundCasimir_three⟩,
   fun _C_F _α_s σ hCF hα hσ =>
     ⟨cornellPotential_zero_crossing hCF hα hσ, cornellForce_strictAntiOn hCF hα σ⟩,
   fun _C_F _α_s _σ hσ hc1 =>
     ⟨sommerScale_sq_mul_cornellForce hσ (by linarith),
      sommerScale_sq_mul_cornellForce hσ hc1,
      sommerScale_ratio_eq hσ (by linarith) hc1,
      sommerScale_r1_lt_r0 hσ hc1⟩,
   fun C_F α_s _c_S hc =>
     ⟨fun _r hr => cornellForce_sigma_zero_no_sommerScale hc hr,
      cornellForce_sigma_zero_tendsto_zero C_F α_s⟩⟩

end GateCAbelianCollapse

#print axioms MathIR.YM.SU2CornellPotentialBachasConcavityAndSommerScaleBridge.suNcFundCasimir_two
#print axioms MathIR.YM.SU2CornellPotentialBachasConcavityAndSommerScaleBridge.cornellPotential_zero_crossing
#print axioms MathIR.YM.SU2CornellPotentialBachasConcavityAndSommerScaleBridge.hasDerivAt_cornellPotential
#print axioms MathIR.YM.SU2CornellPotentialBachasConcavityAndSommerScaleBridge.hasDerivAt_cornellForce
#print axioms MathIR.YM.SU2CornellPotentialBachasConcavityAndSommerScaleBridge.cornellForce_strictAntiOn
#print axioms MathIR.YM.SU2CornellPotentialBachasConcavityAndSommerScaleBridge.sommerScale_sq_mul_cornellForce
#print axioms MathIR.YM.SU2CornellPotentialBachasConcavityAndSommerScaleBridge.sommerScale_ratio_eq
#print axioms MathIR.YM.SU2CornellPotentialBachasConcavityAndSommerScaleBridge.cornellForce_sigma_zero_no_sommerScale
#print axioms MathIR.YM.SU2CornellPotentialBachasConcavityAndSommerScaleBridge.su2_cornell_bachas_sommer_gateC_master

end MathIR.YM.SU2CornellPotentialBachasConcavityAndSommerScaleBridge
