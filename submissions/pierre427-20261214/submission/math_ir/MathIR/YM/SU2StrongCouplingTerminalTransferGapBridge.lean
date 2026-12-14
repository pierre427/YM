/-
  MathIR/YM/SU2StrongCouplingTerminalTransferGapBridge.lean
  ---------------------------------------------------------
  P0 Strong-Coupling Terminal Transfer Gap & All-`L²(π)` Exponential-Decay Spectral Bridge
  (2026-12-02, Lean 4.32.0):

  1. **Section 1 — Exponential Two-Time Decay ⇒ Uniform Spectral Radius & All-`L²(π)` Gap
     (Zero Spectral Theorem, Pure Dyadic Cauchy–Schwarz):**
     - `doobMarkovOp_pow_two_pow_cauchy_schwarz`: for every `n : ℕ` and bounded measurable `g`,
       `(l2NormSq π (P g)) ^ (2 ^ n) ≤ (l2NormSq π g) ^ (2 ^ n - 1) * l2NormSq π (P^[2 ^ n] g)`.
     - `eigenval_le_of_exp_twoTime_decay`: if `P f = r f` (`0 ≤ r`, `0 < l2NormSq π f`) and
       `|l2Inner π f (P^[t] f)| ≤ C * α ^ t` (`0 ≤ α < 1`) for all `t ≥ 1`, then `r ≤ α`.
     - `doobMarkovOp_l2NormSq_le_of_exp_decay`: for **EVERY** bounded measurable `g` (no
       eigenfunction assumption!) satisfying `l2Inner π g (P^[2 * k] g) ≤ C * α ^ (2 * k)` for
       all `k ≥ 1`, `l2NormSq π (P g) ≤ α ^ 2 * l2NormSq π g`.
     - `centeredVar_le_doobDissip_one_of_exp_decay`: the variance-dissipation inequality
       `centeredVar π g ≤ (1 / (1 - α)) * doobDissip E 1 g` for bounded measurable `g` under the
       two-time decay hypothesis. (The even-step form
       `centeredVar π g ≤ (1 / (1 - α ^ (2 * m))) * doobDissip E (2 * m) g` is proved only in the
       strong-coupling instance `strongCoupling_terminal_var_le_doobDissip_even` of Section 2;
       there is no separate `..._even_of_exp_decay` lemma.)
  2. **Section 2 — Volume-Uniform Strong-Coupling Terminal Transfer Gap on Actual
     `doobMarkovOp E` (`0 < β < √3 / 7`, `3 ≤ L`; no analytic hypotheses beyond the window,
     a principal eigenpair `E`, and gauge invariance of the observable):**
     - Combines `BridgeForwardLipschitzThird.lipschitz_transfer_gap_physical_third` with
       `CanonicalTransferOperatorVacuum`'s exact unitary equivalence (`doobUnitary_norm`,
       `doobUnitary_intertwines`, `doobUnitary_ortho_iff`) and `transferOp_preserves_gaugeInvariant`.
     - Proves `doobMarkovOp_strongCoupling_contraction` and `doobMarkovOp_strongCoupling_pow_contraction`:
       for EVERY `3 ≤ L`, EVERY `0 < β` with `7 * β < √3`, EVERY `E : PrincipalEigenpair (spatialTorus3D L) β`,
       and EVERY gauge-invariant `g : BoundedMeasurableObs Cfg`:
       `l2NormSq π (P^[m] (g - E[g] • 1)) ≤ (scRate β) ^ (2 * m) * centeredVar π g`,
       with `scRate β = (7 / √3) * β < 1` **completely independent of `L`**!
     - Proves `strongCoupling_terminal_var_le_doobDissip_one` and
       `strongCoupling_terminal_var_le_doobDissip_even`:
       `centeredVar π g ≤ (1 / (1 - (scRate β) ^ (2 * m))) * doobDissip E (2 * m) g` (`m ≥ 1`),
       eliminating the `exp(-24 β L³)` volume collapse for all bounded measurable gauge-invariant `g`.
     - Discharges `SU2WindingPolyakovTerminalDiagnostic`'s volume-collapse obstruction directly
       on `windingAdjObs L d` (`windingAdj_strongCoupling_dissip_ge`).
  3. **Section 3 — Direct Wiring into `SU2MultiscaleEigenDyadicCompressionBridge`:**
     - `wilson_multiscale_dyadic_strongCoupling_terminal_closure`: plugs
       `C_term = 1 / (1 - (scRate β) ^ (2 * m_step))` (`ε_term = 0`) directly into
       `wilson_multiscale_dyadic_to_coarse_gap_closure`. The resulting coercivity bound on
       `doobDissip E (2 * m_step) f` is conditional: it still takes the per-scale hard/bad
       increment bounds `hHard`, `hBad` (constants `C₀`, `η₀`, `q_AF`), the eigenfunction
       hypothesis `hf`, and gauge invariance of `h_J` as premises, all at the same strong
       coupling `0 < β < √3 / 7` as the terminal gap.

  Status: exploratory_research (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only,
  zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`, zero `native_decide`,
  zero `implemented_by`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).

  classification: derived_lemma (exponential-decay spectral-radius and all-L2 variance-dissipation
    bridge, volume-uniform strong-coupling terminal transfer gap on actual doobMarkovOp E for
    0 < β < √3/7, winding Polyakov volume-collapse discharge, and direct multiscale closure wiring).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does NOT prove that the scale-`J` RG-blocked coarse measure `(Φ_J)_* π` starting from bare
    weak coupling `β ≫ 1` actually lands in the strong-coupling window `0 < β_J < √3 / 7`
    (that remains the separate RG effective-action / running-coupling obligation).
  - Does NOT prove scale-`j` UV relativistic local coercivity (`C₀ = O(1)`) or volume-extensive
    bad-region error propagation across scales `j < J`.
  - Does NOT construct the continuum 4D SU(2) Yang–Mills theory or prove the mass gap
    (`scope: "exploratory_research"`).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.CanonicalTransferOperatorVacuum
import MathIR.YM.BridgeForwardLipschitzThird
import MathIR.YM.SU2WindingPolyakovTerminalDiagnosticBridge
import MathIR.YM.SU2MultiscaleSpectralAssemblyBridge
import MathIR.YM.SU2WilsonNestedBlockingInstantiationBridge
import MathIR.YM.SU2DoobEvenPowerCoercivity

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.SU2WindingPolyakovTerminalDiagnostic
open MathIR.YM.SU2MultiscaleSpectralAssembly
open MathIR.YM.SU2WilsonNestedBlockingInstantiation
open MathIR.YM.SU2MultiscaleEigenDyadicCompression

namespace MathIR.YM.SU2StrongCouplingTerminalTransferGap

noncomputable section

-- ============================================================================
-- Section 1: Exponential Two-Time Decay ⇒ Uniform Spectral Radius & All-L²(π) Gap
-- ============================================================================

section ExponentialDecayToAllL2Gap

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)

/-- Cauchy–Schwarz on `l2Inner` for `BoundedMeasurableObs`:
    `(l2Inner μ a b)² ≤ l2NormSq μ a * l2NormSq μ b`. -/
lemma l2Inner_sq_le_l2NormSq_mul (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (a b : BoundedMeasurableObs Cfg) :
    (l2Inner μ a b) ^ 2 ≤ l2NormSq μ a * l2NormSq μ b := by
  have ha : 0 ≤ l2NormSq μ a := l2NormSq_nonneg μ a
  have hb : 0 ≤ l2NormSq μ b := l2NormSq_nonneg μ b
  by_cases ha0 : l2NormSq μ a = 0
  · have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * l2NormSq μ b + 2 * t * l2Inner μ a b := by
      intro t
      have hnn : 0 ≤ ∫ U, (a U + t * b U) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
      have hexp : (fun U => (a U + t * b U) ^ 2) =
          fun U => ((a * a) U + 2 * t * (a * b) U) + t ^ 2 * (b * b) U := by
        funext U; change (a U + t * b U) ^ 2 = (a U * a U + 2 * t * (a U * b U)) + t ^ 2 * (b U * b U); ring
      have hi1 : Integrable (fun U => (a * a) U) μ := (a * a).integrable μ
      have hi2 : Integrable (fun U => 2 * t * (a * b) U) μ := ((a * b).integrable μ).const_mul (2 * t)
      have hi12 : Integrable (fun U => (a * a) U + 2 * t * (a * b) U) μ := hi1.add hi2
      have hi3 : Integrable (fun U => t ^ 2 * (b * b) U) μ := ((b * b).integrable μ).const_mul (t ^ 2)
      rw [hexp, integral_add hi12 hi3, integral_add hi1 hi2,
        integral_const_mul, integral_const_mul] at hnn
      have h1 : ∫ U, (a * a) U ∂μ = l2NormSq μ a := by
        unfold l2NormSq; refine integral_congr_ae (Eventually.of_forall fun U => by change a U * a U = _; ring)
      have h2 : ∫ U, (b * b) U ∂μ = l2NormSq μ b := by
        unfold l2NormSq; refine integral_congr_ae (Eventually.of_forall fun U => by change b U * b U = _; ring)
      have h3 : ∫ U, (a * b) U ∂μ = l2Inner μ a b := rfl
      rw [h1, h2, h3, ha0] at hnn
      linarith
    have hzero : l2Inner μ a b = 0 := by
      by_contra hne
      have hlt : 0 < (l2Inner μ a b) ^ 2 := sq_pos_of_ne_zero hne
      let t := -l2Inner μ a b / (l2NormSq μ b + 1)
      have hden : 0 < l2NormSq μ b + 1 := by linarith
      have hq := hquad t
      have hrew : t ^ 2 * l2NormSq μ b + 2 * t * l2Inner μ a b =
          -(l2Inner μ a b) ^ 2 * (l2NormSq μ b + 2) / (l2NormSq μ b + 1) ^ 2 := by
        dsimp only [t]; field_simp [hden.ne']; ring
      rw [hrew] at hq
      have hneg : -(l2Inner μ a b) ^ 2 * (l2NormSq μ b + 2) / (l2NormSq μ b + 1) ^ 2 < 0 := by
        apply div_neg_of_neg_of_pos
        · nlinarith
        · positivity
      linarith
    rw [hzero, ha0]; norm_num
  · have ha_pos : 0 < l2NormSq μ a := lt_of_le_of_ne ha (Ne.symm ha0)
    let t := -(l2Inner μ a b) / l2NormSq μ a
    have hnn : 0 ≤ ∫ U, (b U + t * a U) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun U => (b U + t * a U) ^ 2) =
        fun U => ((b * b) U + 2 * t * (a * b) U) + t ^ 2 * (a * a) U := by
      funext U; change (b U + t * a U) ^ 2 = (b U * b U + 2 * t * (a U * b U)) + t ^ 2 * (a U * a U); ring
    have hi1 : Integrable (fun U => (b * b) U) μ := (b * b).integrable μ
    have hi2 : Integrable (fun U => 2 * t * (a * b) U) μ := ((a * b).integrable μ).const_mul (2 * t)
    have hi12 : Integrable (fun U => (b * b) U + 2 * t * (a * b) U) μ := hi1.add hi2
    have hi3 : Integrable (fun U => t ^ 2 * (a * a) U) μ := ((a * a).integrable μ).const_mul (t ^ 2)
    rw [hexp, integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul] at hnn
    have h1 : ∫ U, (a * a) U ∂μ = l2NormSq μ a := by
      unfold l2NormSq; refine integral_congr_ae (Eventually.of_forall fun U => by change a U * a U = _; ring)
    have h2 : ∫ U, (b * b) U ∂μ = l2NormSq μ b := by
      unfold l2NormSq; refine integral_congr_ae (Eventually.of_forall fun U => by change b U * b U = _; ring)
    have h3 : ∫ U, (a * b) U ∂μ = l2Inner μ a b := rfl
    rw [h1, h2, h3] at hnn
    have hrew : l2NormSq μ b + 2 * t * l2Inner μ a b + t ^ 2 * l2NormSq μ a =
        (l2NormSq μ a * l2NormSq μ b - (l2Inner μ a b) ^ 2) / l2NormSq μ a := by
      dsimp only [t]; field_simp [ha_pos.ne']; ring
    rw [hrew] at hnn
    have hmul := (div_nonneg_iff.mp hnn).resolve_right (by intro h; linarith [h.2])
    linarith [hmul.1]

lemma l2NormSq_iterate_eq_l2Inner_two_mul (E : PrincipalEigenpair (spatialTorus3D L) β) (k : ℕ)
    (g : BoundedMeasurableObs Cfg) :
    l2NormSq (groundStateMeasure E) ((doobMarkovOp E)^[k] g) =
      l2Inner (groundStateMeasure E) g ((doobMarkovOp E)^[2 * k] g) := by
  have h2k : (doobMarkovOp E)^[2 * k] g = (doobMarkovOp E)^[k] ((doobMarkovOp E)^[k] g) := by
    rw [two_mul, Function.iterate_add_apply]
  rw [h2k, doobMarkovOp_iterate_selfAdjoint E k g ((doobMarkovOp E)^[k] g)]
  unfold l2NormSq l2Inner
  refine integral_congr_ae (Eventually.of_forall fun U => by ring)

/-- **Dyadic Cauchy–Schwarz Power-Iteration Bound (Zero Spectral Theorem):**
    For every `n : ℕ` and bounded measurable `g`,
    `(l2NormSq π (P g)) ^ (2 ^ n) ≤ (l2NormSq π g) ^ (2 ^ n - 1) * l2NormSq π (P^[2 ^ n] g)`. -/
theorem doobMarkovOp_pow_two_pow_cauchy_schwarz (E : PrincipalEigenpair (spatialTorus3D L) β)
    (g : BoundedMeasurableObs Cfg) (n : ℕ) :
    l2NormSq (groundStateMeasure E) (doobMarkovOp E g) ^ (2 ^ n) ≤
      l2NormSq (groundStateMeasure E) g ^ (2 ^ n - 1) *
        l2NormSq (groundStateMeasure E) ((doobMarkovOp E)^[2 ^ n] g) := by
  let π := groundStateMeasure E
  induction n with
  | zero =>
      simp [Function.iterate_one]
  | succ n ih =>
      have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := by rw [pow_succ]
      have hcs : l2NormSq π ((doobMarkovOp E)^[2 ^ n] g) ^ 2 ≤
          l2NormSq π g * l2NormSq π ((doobMarkovOp E)^[2 ^ (n + 1)] g) := by
        rw [l2NormSq_iterate_eq_l2Inner_two_mul E (2 ^ n) g]
        have h2 : 2 * 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ]; ring
        rw [h2]
        exact l2Inner_sq_le_l2NormSq_mul π g ((doobMarkovOp E)^[2 ^ (n + 1)] g)
      have hsq : (l2NormSq π (doobMarkovOp E g) ^ (2 ^ n)) ^ 2 ≤
          (l2NormSq π g ^ (2 ^ n - 1) * l2NormSq π ((doobMarkovOp E)^[2 ^ n] g)) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (l2NormSq_nonneg π _) _) ih 2
      have hexp1 : (l2NormSq π (doobMarkovOp E g) ^ (2 ^ n)) ^ 2 =
          l2NormSq π (doobMarkovOp E g) ^ (2 ^ (n + 1)) := by
        rw [← pow_mul, hpow]
      have hexp2 : (l2NormSq π g ^ (2 ^ n - 1)) ^ 2 * l2NormSq π g =
          l2NormSq π g ^ (2 ^ (n + 1) - 1) := by
        rw [← pow_mul, ← pow_succ]
        congr 1
        have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
        rw [pow_succ]
        omega
      calc l2NormSq π (doobMarkovOp E g) ^ (2 ^ (n + 1))
          = (l2NormSq π (doobMarkovOp E g) ^ (2 ^ n)) ^ 2 := hexp1.symm
        _ ≤ (l2NormSq π g ^ (2 ^ n - 1) * l2NormSq π ((doobMarkovOp E)^[2 ^ n] g)) ^ 2 := hsq
        _ = (l2NormSq π g ^ (2 ^ n - 1)) ^ 2 * l2NormSq π ((doobMarkovOp E)^[2 ^ n] g) ^ 2 := by ring
        _ ≤ (l2NormSq π g ^ (2 ^ n - 1)) ^ 2 *
              (l2NormSq π g * l2NormSq π ((doobMarkovOp E)^[2 ^ (n + 1)] g)) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = ((l2NormSq π g ^ (2 ^ n - 1)) ^ 2 * l2NormSq π g) *
              l2NormSq π ((doobMarkovOp E)^[2 ^ (n + 1)] g) := by ring
        _ = l2NormSq π g ^ (2 ^ (n + 1) - 1) *
              l2NormSq π ((doobMarkovOp E)^[2 ^ (n + 1)] g) := by rw [hexp2]

/-- **Eigenvalue Spectral-Radius Bound from Exponential Two-Time Decay:**
    If `P f = r f` (`0 ≤ r`, `0 < ‖f‖₂²`) and `|⟨f, P^t f⟩_π| ≤ C * α^t` (`0 ≤ α`)
    for all `t ≥ 1`, then `r ≤ α`. -/
theorem eigenval_le_of_exp_twoTime_decay (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) {r α C : ℝ}
    (hr0 : 0 ≤ r) (hα0 : 0 ≤ α)
    (hf : ∀ U, doobMarkovOp E f U = r * f U)
    (hf_pos : 0 < l2NormSq (groundStateMeasure E) f)
    (hdec : ∀ t : ℕ, 1 ≤ t → |l2Inner (groundStateMeasure E) f ((doobMarkovOp E)^[t] f)| ≤ C * α ^ t) :
    r ≤ α := by
  by_contra hlt
  push Not at hlt
  have hr_pos : 0 < r := lt_of_le_of_lt hα0 hlt
  have hratio_lt : α / r < 1 := (div_lt_one hr_pos).mpr hlt
  have hratio_nn : 0 ≤ α / r := div_nonneg hα0 hr_pos.le
  have hpow_obs : ∀ n : ℕ, (doobMarkovOp E)^[n] f = r ^ n • f := by
    intro n
    induction n with
    | zero => ext U; simp
    | succ k ih =>
        rw [Function.iterate_succ_apply', ih, map_smul]
        ext U
        change r ^ k * doobMarkovOp E f U = r ^ (k + 1) * f U
        rw [hf U, pow_succ]
        ring
  have htend : Tendsto (fun t : ℕ => (C / l2NormSq (groundStateMeasure E) f) * (α / r) ^ t)
      atTop (𝓝 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt
    simpa using h0.const_mul (C / l2NormSq (groundStateMeasure E) f)
  obtain ⟨t, ht1, ht2⟩ :=
    ((eventually_ge_atTop (1 : ℕ)).and (htend.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))).exists
  have hinner : l2Inner (groundStateMeasure E) f ((doobMarkovOp E)^[t] f) =
      r ^ t * l2NormSq (groundStateMeasure E) f := by
    unfold l2Inner l2NormSq
    have hrew : (fun U => f U * (doobMarkovOp E)^[t] f U) = fun U => r ^ t * (f U) ^ 2 := by
      funext U; rw [hpow_obs t]; change f U * (r ^ t * f U) = _; ring
    rw [hrew, integral_const_mul]
  have hbd := hdec t ht1
  rw [hinner, abs_of_nonneg (mul_nonneg (pow_nonneg hr0 t) hf_pos.le)] at hbd
  have hrt_pos : 0 < r ^ t := pow_pos hr_pos t
  have h1 : 1 ≤ (C / l2NormSq (groundStateMeasure E) f) * (α / r) ^ t := by
    rw [div_pow, div_mul_div_comm, one_le_div (mul_pos hf_pos hrt_pos)]
    linarith
  linarith

/-- **All-`L²(π)` Contraction Bound from Exponential Two-Time Decay (Zero Eigenfunction Assumption):**
    If `l2Inner π g (P^[2 * k] g) ≤ C * α ^ (2 * k)` for all `k ≥ 1` (`0 ≤ α`), then
    `l2NormSq π (P g) ≤ α ^ 2 * l2NormSq π g`. -/
theorem doobMarkovOp_l2NormSq_le_of_exp_decay (E : PrincipalEigenpair (spatialTorus3D L) β)
    (g : BoundedMeasurableObs Cfg) {α C : ℝ} (_hα0 : 0 ≤ α)
    (hdec : ∀ k : ℕ, 1 ≤ k →
      l2Inner (groundStateMeasure E) g ((doobMarkovOp E)^[2 * k] g) ≤ C * α ^ (2 * k)) :
    l2NormSq (groundStateMeasure E) (doobMarkovOp E g) ≤
      α ^ 2 * l2NormSq (groundStateMeasure E) g := by
  let π := groundStateMeasure E
  have hgnn : 0 ≤ l2NormSq π g := l2NormSq_nonneg π g
  have hPnn : 0 ≤ l2NormSq π (doobMarkovOp E g) := l2NormSq_nonneg π _
  by_cases hg0 : l2NormSq π g = 0
  · have hcs := doobMarkovOp_pow_two_pow_cauchy_schwarz E g 1
    change l2NormSq π (doobMarkovOp E g) ^ 2 ≤
      l2NormSq π g ^ 1 * l2NormSq π ((doobMarkovOp E)^[2] g) at hcs
    rw [hg0, pow_one, zero_mul] at hcs
    have hP0 : l2NormSq π (doobMarkovOp E g) = 0 := by nlinarith
    rw [hP0, hg0, mul_zero]
  · have hg_pos : 0 < l2NormSq π g := lt_of_le_of_ne hgnn (Ne.symm hg0)
    by_contra hlt
    push Not at hlt
    have hP_pos : 0 < l2NormSq π (doobMarkovOp E g) := lt_of_le_of_lt (by positivity) hlt
    set q : ℝ := (α ^ 2 * l2NormSq π g) / l2NormSq π (doobMarkovOp E g)
    have hq_nn : 0 ≤ q := by positivity
    have hq_lt : q < 1 := (div_lt_one hP_pos).mpr hlt
    have htend : Tendsto (fun m : ℕ => (C / l2NormSq π g) * q ^ m) atTop (𝓝 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt
      simpa using h0.const_mul (C / l2NormSq π g)
    obtain ⟨m, hm1, hm2⟩ :=
      ((eventually_ge_atTop (1 : ℕ)).and (htend.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))).exists
    -- Choose `n` such that `2 ^ n ≥ m` (e.g. `n = m`)
    have h2m_ge : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
    have hq_mono : q ^ (2 ^ m) ≤ q ^ m := pow_le_pow_of_le_one hq_nn hq_lt.le h2m_ge
    have hcs := doobMarkovOp_pow_two_pow_cauchy_schwarz E g m
    have hdec_m : l2NormSq π ((doobMarkovOp E)^[2 ^ m] g) ≤ C * α ^ (2 * 2 ^ m) := by
      rw [l2NormSq_iterate_eq_l2Inner_two_mul E (2 ^ m) g]
      exact hdec (2 ^ m) (Nat.one_le_pow m 2 (by norm_num))
    have hcomb : l2NormSq π (doobMarkovOp E g) ^ (2 ^ m) ≤
        l2NormSq π g ^ (2 ^ m - 1) * (C * α ^ (2 * 2 ^ m)) :=
      hcs.trans (mul_le_mul_of_nonneg_left hdec_m (pow_nonneg hgnn _))
    have hα_pow : α ^ (2 * 2 ^ m) = (α ^ 2) ^ (2 ^ m) := by rw [pow_mul]
    have h1 : 1 ≤ (C / l2NormSq π g) * q ^ (2 ^ m) := by
      rw [hα_pow] at hcomb
      have hden_pos : 0 < l2NormSq π g * l2NormSq π (doobMarkovOp E g) ^ (2 ^ m) :=
        mul_pos hg_pos (pow_pos hP_pos _)
      have hq_pow : (C / l2NormSq π g) * q ^ (2 ^ m) =
          (C * (α ^ 2) ^ (2 ^ m) * l2NormSq π g ^ (2 ^ m)) /
            (l2NormSq π g * l2NormSq π (doobMarkovOp E g) ^ (2 ^ m)) := by
        dsimp only [q]
        rw [div_pow, mul_pow]
        field_simp [hg_pos.ne', (pow_pos hP_pos _).ne']
      rw [hq_pow, one_le_div hden_pos]
      have hpow_split : l2NormSq π g ^ (2 ^ m) = l2NormSq π g * l2NormSq π g ^ (2 ^ m - 1) := by
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        conv_lhs => rw [show 2 ^ m = (2 ^ m - 1) + 1 by omega, pow_succ]
        ring
      rw [hpow_split]
      nlinarith
    have hC_nn : 0 ≤ C := by
      have hnn := hdec 1 le_rfl
      rw [← l2NormSq_iterate_eq_l2Inner_two_mul E 1 g] at hnn
      have h0 : 0 ≤ C * α ^ 2 := (l2NormSq_nonneg π _).trans hnn
      by_cases hαz : α = 0
      · -- If `α = 0`, `l2NormSq π (P g) = 0 ≤ 0`, contradicting `hlt`
        rw [hαz] at hnn; simp at hnn
        have : l2NormSq π (doobMarkovOp E g) = 0 := by
          simpa [Function.iterate_one] using le_antisymm hnn (l2NormSq_nonneg π _)
        linarith
      · have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hαz
        exact nonneg_of_mul_nonneg_left h0 hα2
    have hstep : (C / l2NormSq π g) * q ^ (2 ^ m) ≤ (C / l2NormSq π g) * q ^ m :=
      mul_le_mul_of_nonneg_left hq_mono (div_nonneg hC_nn hg_pos.le)
    linarith

/-- Centering helper: `centerObs π g := g - (∫ U, g U ∂π) • 1`. -/
def centerObs (π : Measure Cfg) (g : BoundedMeasurableObs Cfg) : BoundedMeasurableObs Cfg :=
  g - (∫ U, g U ∂π) • (1 : BoundedMeasurableObs Cfg)

lemma l2NormSq_centerObs (π : Measure Cfg) [IsProbabilityMeasure π]
    (g : BoundedMeasurableObs Cfg) :
    l2NormSq π (centerObs π g) = centeredVar π (fun U => g U) := by
  unfold l2NormSq centerObs centeredVar
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  change (g U - (∫ V, g V ∂π) * 1) ^ 2 = _
  ring

lemma integral_centerObs (π : Measure Cfg) [IsProbabilityMeasure π]
    (g : BoundedMeasurableObs Cfg) :
    ∫ U, centerObs π g U ∂π = 0 := by
  unfold centerObs
  have hrew : (fun U => (g - (∫ V, g V ∂π) • (1 : BoundedMeasurableObs Cfg)) U) =
      fun U => g U - (∫ V, g V ∂π) := by
    funext U; change g U - (∫ V, g V ∂π) * 1 = _; ring
  rw [hrew, integral_sub (g.integrable π) (integrable_const _), integral_const, probReal_univ,
    one_smul, sub_self]

lemma doobDissip_centerObs (E : PrincipalEigenpair (spatialTorus3D L) β) (k : ℕ)
    (g : BoundedMeasurableObs Cfg) :
    doobDissip E k (centerObs (groundStateMeasure E) g) = doobDissip E k g := by
  let π := groundStateMeasure E
  set c := ∫ U, g U ∂π
  have hPc : (doobMarkovOp E)^[k] (c • (1 : BoundedMeasurableObs Cfg)) =
      c • (1 : BoundedMeasurableObs Cfg) := by
    induction k with
    | zero => rfl
    | succ m ih =>
        rw [Function.iterate_succ_apply', ih, map_smul, doobMarkovOp_one]
  have hdiff : centerObs π g - (doobMarkovOp E)^[k] (centerObs π g) =
      g - (doobMarkovOp E)^[k] g := by
    unfold centerObs
    rw [doobMarkovOp_iterate_sub, hPc]
    ext U
    change (g U - c * 1) - ((doobMarkovOp E)^[k] g U - c * 1) = g U - (doobMarkovOp E)^[k] g U
    ring
  unfold doobDissip l2Inner
  rw [hdiff]
  have hsplit : (fun U => centerObs π g U * (g - (doobMarkovOp E)^[k] g) U) =
      fun U => (g * (g - (doobMarkovOp E)^[k] g)) U - c * (g - (doobMarkovOp E)^[k] g) U := by
    funext U
    change (g U - c * 1) * (g - (doobMarkovOp E)^[k] g) U =
      g U * (g - (doobMarkovOp E)^[k] g) U - c * (g - (doobMarkovOp E)^[k] g) U
    ring
  have hone : ∀ n : ℕ, (doobMarkovOp E)^[n] (1 : BoundedMeasurableObs Cfg) = 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, doobMarkovOp_one]
  have hzero : ∫ U, (g - (doobMarkovOp E)^[k] g) U ∂π = 0 := by
    have hrew : (fun U => (g - (doobMarkovOp E)^[k] g) U) =
        fun U => g U - (doobMarkovOp E)^[k] g U := rfl
    rw [hrew, integral_sub (g.integrable π) (((doobMarkovOp E)^[k] g).integrable π)]
    have hstat : ∫ U, (doobMarkovOp E)^[k] g U ∂π = ∫ U, g U ∂π := by
      have h1 : ∫ U, (doobMarkovOp E)^[k] g U ∂π =
          l2Inner π (1 : BoundedMeasurableObs Cfg) ((doobMarkovOp E)^[k] g) := by
        unfold l2Inner; refine integral_congr_ae (Eventually.of_forall fun U => by change _ = 1 * _; ring)
      rw [h1, doobMarkovOp_iterate_selfAdjoint E k, hone k]
      unfold l2Inner; refine integral_congr_ae (Eventually.of_forall fun U => by change 1 * _ = _; ring)
    linarith
  rw [hsplit, integral_sub ((g * (g - (doobMarkovOp E)^[k] g)).integrable π)
    (((g - (doobMarkovOp E)^[k] g).integrable π).const_mul c), integral_const_mul, hzero,
    mul_zero, sub_zero]
  rfl

/-- **All-`L²(π)` 1-Step Variance–Dissipation Bound from Exponential Two-Time Decay:**
    If `h := centerObs π g` satisfies `l2Inner π h (P^[2 * k] h) ≤ C * α ^ (2 * k)` for all `k ≥ 1`
    with `0 ≤ α < 1`, then `centeredVar π g ≤ (1 / (1 - α)) * doobDissip E 1 g`. -/
theorem centeredVar_le_doobDissip_one_of_exp_decay (E : PrincipalEigenpair (spatialTorus3D L) β)
    (g : BoundedMeasurableObs Cfg) {α C : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hdec : ∀ k : ℕ, 1 ≤ k →
      l2Inner (groundStateMeasure E) (centerObs (groundStateMeasure E) g)
        ((doobMarkovOp E)^[2 * k] (centerObs (groundStateMeasure E) g)) ≤ C * α ^ (2 * k)) :
    centeredVar (groundStateMeasure E) (fun U => g U) ≤
      (1 / (1 - α)) * doobDissip E 1 g := by
  let π := groundStateMeasure E
  let h := centerObs π g
  have hP := doobMarkovOp_l2NormSq_le_of_exp_decay E h hα0 hdec
  have hcs := l2Inner_sq_le_l2NormSq_mul π h (doobMarkovOp E h)
  have hinner_le : l2Inner π h (doobMarkovOp E h) ≤ α * l2NormSq π h := by
    have hsq : (l2Inner π h (doobMarkovOp E h)) ^ 2 ≤ (α * l2NormSq π h) ^ 2 := by
      calc (l2Inner π h (doobMarkovOp E h)) ^ 2
          ≤ l2NormSq π h * l2NormSq π (doobMarkovOp E h) := hcs
        _ ≤ l2NormSq π h * (α ^ 2 * l2NormSq π h) :=
            mul_le_mul_of_nonneg_left hP (l2NormSq_nonneg π h)
        _ = (α * l2NormSq π h) ^ 2 := by ring
    have hnn : 0 ≤ α * l2NormSq π h := mul_nonneg hα0 (l2NormSq_nonneg π h)
    nlinarith [sq_nonneg (l2Inner π h (doobMarkovOp E h) - α * l2NormSq π h)]
  have hdiss : doobDissip E 1 g = l2NormSq π h - l2Inner π h (doobMarkovOp E h) := by
    rw [← doobDissip_centerObs E 1 g]
    unfold doobDissip l2Inner l2NormSq
    rw [Function.iterate_one]
    have hpt : (fun U => h U * (h - doobMarkovOp E h) U) =
        fun U => (h U) ^ 2 - (h * doobMarkovOp E h) U := by
      funext U; change h U * (h U - doobMarkovOp E h U) = (h U) ^ 2 - h U * doobMarkovOp E h U; ring
    rw [hpt, integral_sub ((SU2MultiscaleSpectralAssembly.memLp_boundedObs (μ := π) h).integrable_sq)
      ((h * doobMarkovOp E h).integrable π)]
    rfl
  rw [← l2NormSq_centerObs π g, hdiss]
  have h1mα : 0 < 1 - α := by linarith
  rw [one_div_mul_eq_div, le_div_iff₀ h1mα]
  nlinarith

end ExponentialDecayToAllL2Gap

-- ============================================================================
-- Section 2: Unconditional Volume-Uniform Strong-Coupling Terminal Transfer Gap
--            on Actual `doobMarkovOp E` (`0 < β < √3 / 7`, `3 ≤ L`)
-- ============================================================================

section StrongCouplingTerminalTransferGap

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)

/-- Strong-coupling contraction rate `scRate β = (7 / √3) * β` on the window `0 < β < √3 / 7`. -/
def scRate (β : ℝ) : ℝ := (7 / Real.sqrt 3) * β

lemma scRate_pos {β : ℝ} (hβ : 0 < β) : 0 < scRate β := by
  unfold scRate; have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num); positivity

lemma scRate_lt_one {β : ℝ} (h7 : 7 * β < Real.sqrt 3) : scRate β < 1 := by
  unfold scRate
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_mul_eq_mul_div, div_lt_one hs]; exact h7

lemma isGaugeInvariantObs_one :
    IsGaugeInvariantObs (spatialTorus3D L) (1 : BoundedMeasurableObs Cfg) :=
  fun _ _ => rfl

lemma isGaugeInvariantObs_smul {c : ℝ} {f : BoundedMeasurableObs Cfg}
    (hf : IsGaugeInvariantObs (spatialTorus3D L) f) :
    IsGaugeInvariantObs (spatialTorus3D L) (c • f) :=
  fun g U => by change c * f _ = c * f _; rw [hf g U]

lemma isGaugeInvariantObs_sub {f₁ f₂ : BoundedMeasurableObs Cfg}
    (h1 : IsGaugeInvariantObs (spatialTorus3D L) f₁)
    (h2 : IsGaugeInvariantObs (spatialTorus3D L) f₂) :
    IsGaugeInvariantObs (spatialTorus3D L) (f₁ - f₂) :=
  fun g U => by change f₁ _ - f₂ _ = f₁ _ - f₂ _; rw [h1 g U, h2 g U]

lemma isGaugeInvariantObs_mul {f₁ f₂ : BoundedMeasurableObs Cfg}
    (h1 : IsGaugeInvariantObs (spatialTorus3D L) f₁)
    (h2 : IsGaugeInvariantObs (spatialTorus3D L) f₂) :
    IsGaugeInvariantObs (spatialTorus3D L) (f₁ * f₂) :=
  fun g U => by change f₁ _ * f₂ _ = f₁ _ * f₂ _; rw [h1 g U, h2 g U]

lemma principalEigenpair_psi0_gaugeInvariant (E : PrincipalEigenpair (spatialTorus3D L) β) :
    IsGaugeInvariantObs (spatialTorus3D L) E.ψ0 := by
  have huniq := canonicalPrincipalEigenpair_unique (spatialTorus3D L) β E
  rw [huniq.2]
  exact canonicalPrincipalEigenpair_gaugeInvariant (spatialTorus3D L) β

lemma doobMarkovOp_preserves_gaugeInvariant (E : PrincipalEigenpair (spatialTorus3D L) β)
    {f : BoundedMeasurableObs Cfg} (hf : IsGaugeInvariantObs (spatialTorus3D L) f) :
    IsGaugeInvariantObs (spatialTorus3D L) (doobMarkovOp E f) := by
  have hψ := principalEigenpair_psi0_gaugeInvariant E
  have hT := transferOp_preserves_gaugeInvariant (spatialTorus3D L) β (E.ψ0 * f)
    (isGaugeInvariantObs_mul hψ hf)
  intro g U
  rw [doobMarkovOp_apply, doobMarkovOp_apply, hψ g U]
  exact congrArg (fun x => (E.r0 * E.ψ0 U)⁻¹ * x) (hT g U)

lemma doobMarkovOp_iterate_preserves_gaugeInvariant (E : PrincipalEigenpair (spatialTorus3D L) β)
    (m : ℕ) {f : BoundedMeasurableObs Cfg} (hf : IsGaugeInvariantObs (spatialTorus3D L) f) :
    IsGaugeInvariantObs (spatialTorus3D L) ((doobMarkovOp E)^[m] f) := by
  induction m with
  | zero => exact hf
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact doobMarkovOp_preserves_gaugeInvariant E ih

lemma integral_doobMarkovOp_iterate (E : PrincipalEigenpair (spatialTorus3D L) β) (m : ℕ)
    (f : BoundedMeasurableObs Cfg) :
    ∫ U, (doobMarkovOp E)^[m] f U ∂(groundStateMeasure E) =
      ∫ U, f U ∂(groundStateMeasure E) := by
  let π := groundStateMeasure E
  have hone : ∀ k : ℕ, (doobMarkovOp E)^[k] (1 : BoundedMeasurableObs Cfg) = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, doobMarkovOp_one]
  have h1 : ∫ U, (doobMarkovOp E)^[m] f U ∂π =
      l2Inner π (1 : BoundedMeasurableObs Cfg) ((doobMarkovOp E)^[m] f) := by
    unfold l2Inner; refine integral_congr_ae (Eventually.of_forall fun U => by change _ = 1 * _; ring)
  rw [h1, doobMarkovOp_iterate_selfAdjoint E m, hone m]
  unfold l2Inner; refine integral_congr_ae (Eventually.of_forall fun U => by change 1 * _ = _; ring)

/-- **Volume-Uniform Strong-Coupling Contraction on Actual `doobMarkovOp E` (`0 < β < √3 / 7`, `3 ≤ L`):**
    For every centered, gauge-invariant `h : BoundedMeasurableObs Cfg`,
    `l2Norm π (doobMarkovOp E h) ≤ scRate β * l2Norm π h` with `scRate β = (7 / √3) * β < 1`
    completely independent of `L`. -/
theorem doobMarkovOp_strongCoupling_contraction (hL : 3 ≤ L) {β : ℝ} (hβ : 0 < β)
    (h7 : 7 * β < Real.sqrt 3) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (h : BoundedMeasurableObs Cfg)
    (hgi : IsGaugeInvariantObs (spatialTorus3D L) h)
    (hmean : ∫ U, h U ∂(groundStateMeasure E) = 0) :
    l2Norm (groundStateMeasure E) (doobMarkovOp E h) ≤
      scRate β * l2Norm (groundStateMeasure E) h := by
  have huniq := canonicalPrincipalEigenpair_unique (spatialTorus3D L) β E
  have hTeq : transferOpNorm (canonicalPrincipalEigenpair (spatialTorus3D L) β) =
      transferOpNorm E := by
    unfold transferOpNorm; rw [huniq.1]
  have hψeq : (canonicalPrincipalEigenpair (spatialTorus3D L) β).ψ0 = E.ψ0 := huniq.2.symm
  have hφ_gi : IsGaugeInvariantObs (spatialTorus3D L) (E.ψ0 * h) :=
    isGaugeInvariantObs_mul (principalEigenpair_psi0_gaugeInvariant E) hgi
  have hφ_ortho : l2Inner (sliceHaar (spatialTorus3D L)) (E.ψ0 * h)
      (canonicalPrincipalEigenpair (spatialTorus3D L) β).ψ0 = 0 := by
    rw [hψeq, l2Inner_comm]
    exact (doobUnitary_ortho_iff E h).mpr hmean
  have hlip := MathIR.YM.BridgeForwardLipschitzThird.lipschitz_transfer_gap_physical_third
    hL hβ h7 (E.ψ0 * h) hφ_gi hφ_ortho
  rw [hTeq, doobUnitary_intertwines E h, doobUnitary_norm E (doobMarkovOp E h),
    doobUnitary_norm E h] at hlip
  exact hlip

/-- **Iterated `m`-Step Volume-Uniform Strong-Coupling Contraction on `doobMarkovOp E`:**
    For every `m : ℕ` and gauge-invariant `g : BoundedMeasurableObs Cfg`,
    `l2NormSq π (P^[m] (centerObs π g)) ≤ (scRate β) ^ (2 * m) * centeredVar π g`. -/
theorem doobMarkovOp_strongCoupling_pow_contraction (hL : 3 ≤ L) {β : ℝ} (hβ : 0 < β)
    (h7 : 7 * β < Real.sqrt 3) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (m : ℕ) (g : BoundedMeasurableObs Cfg)
    (hgi : IsGaugeInvariantObs (spatialTorus3D L) g) :
    l2NormSq (groundStateMeasure E) ((doobMarkovOp E)^[m] (centerObs (groundStateMeasure E) g)) ≤
      (scRate β) ^ (2 * m) * centeredVar (groundStateMeasure E) (fun U => g U) := by
  let π := groundStateMeasure E
  let h := centerObs π g
  have hh_gi : IsGaugeInvariantObs (spatialTorus3D L) h :=
    isGaugeInvariantObs_sub hgi (isGaugeInvariantObs_smul isGaugeInvariantObs_one)
  have hh_mean : ∫ U, h U ∂π = 0 := integral_centerObs π g
  have hpow := SU2DoobEvenPowerCoercivity.iterate_l2NormSq_le_of_invariant E
    (fun f : BoundedMeasurableObs Cfg =>
      IsGaugeInvariantObs (spatialTorus3D L) f ∧ ∫ U, f U ∂π = 0)
    (fun f hf => ⟨by simpa only [Function.iterate_one] using
      doobMarkovOp_iterate_preserves_gaugeInvariant E 1 hf.1, by
        have hmean := (integral_doobMarkovOp_iterate E 1 f).trans hf.2
        simpa only [Function.iterate_one] using hmean⟩)
    (sq_nonneg (scRate β))
    (fun f hf => by
      have hsq := pow_le_pow_left₀ (l2Norm_nonneg π _)
        (doobMarkovOp_strongCoupling_contraction hL hβ h7 E f hf.1 hf.2) 2
      rwa [mul_pow, l2Norm_sq, l2Norm_sq] at hsq)
    m h ⟨hh_gi, hh_mean⟩
  rwa [← pow_mul, l2NormSq_centerObs π g] at hpow

/-- **HEADLINE VOLUME-UNIFORM STRONG-COUPLING 1-STEP TERMINAL GAP (`0 < β < √3 / 7`, `3 ≤ L`):**
    For EVERY gauge-invariant `g : BoundedMeasurableObs Cfg`,
    `centeredVar π g ≤ (1 / (1 - scRate β)) * doobDissip E 1 g`
    with `C_term = 1 / (1 - (7/√3) β) = O(1)` strictly independent of `L`. -/
theorem strongCoupling_terminal_var_le_doobDissip_one (hL : 3 ≤ L) {β : ℝ} (hβ : 0 < β)
    (h7 : 7 * β < Real.sqrt 3) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (g : BoundedMeasurableObs Cfg)
    (hgi : IsGaugeInvariantObs (spatialTorus3D L) g) :
    centeredVar (groundStateMeasure E) (fun U => g U) ≤
      (1 / (1 - scRate β)) * doobDissip E 1 g := by
  let π := groundStateMeasure E
  let h := centerObs π g
  have hP1 : l2NormSq π (doobMarkovOp E h) ≤ (scRate β) ^ 2 * l2NormSq π h := by
    have hpow := doobMarkovOp_strongCoupling_pow_contraction hL hβ h7 E 1 g hgi
    rw [Function.iterate_one, ← l2NormSq_centerObs π g] at hpow
    exact hpow
  have hρ0 : 0 ≤ scRate β := (scRate_pos hβ).le
  have hρ1 : scRate β < 1 := scRate_lt_one h7
  have hcs := l2Inner_sq_le_l2NormSq_mul π h (doobMarkovOp E h)
  have hinner_le : l2Inner π h (doobMarkovOp E h) ≤ scRate β * l2NormSq π h := by
    have hsq : (l2Inner π h (doobMarkovOp E h)) ^ 2 ≤ (scRate β * l2NormSq π h) ^ 2 := by
      calc (l2Inner π h (doobMarkovOp E h)) ^ 2
          ≤ l2NormSq π h * l2NormSq π (doobMarkovOp E h) := hcs
        _ ≤ l2NormSq π h * ((scRate β) ^ 2 * l2NormSq π h) :=
            mul_le_mul_of_nonneg_left hP1 (l2NormSq_nonneg π h)
        _ = (scRate β * l2NormSq π h) ^ 2 := by ring
    nlinarith [sq_nonneg (l2Inner π h (doobMarkovOp E h) - scRate β * l2NormSq π h),
      mul_nonneg hρ0 (l2NormSq_nonneg π h)]
  have hdiss : doobDissip E 1 g = l2NormSq π h - l2Inner π h (doobMarkovOp E h) := by
    rw [← doobDissip_centerObs E 1 g]
    unfold doobDissip l2Inner l2NormSq
    rw [Function.iterate_one]
    have hpt : (fun U => h U * (h - doobMarkovOp E h) U) =
        fun U => (h U) ^ 2 - (h * doobMarkovOp E h) U := by
      funext U; change h U * (h U - doobMarkovOp E h U) = (h U) ^ 2 - h U * doobMarkovOp E h U; ring
    rw [hpt, integral_sub ((SU2MultiscaleSpectralAssembly.memLp_boundedObs (μ := π) h).integrable_sq)
      ((h * doobMarkovOp E h).integrable π)]
    rfl
  rw [← l2NormSq_centerObs π g, hdiss, one_div_mul_eq_div, le_div_iff₀ (by linarith : 0 < 1 - scRate β)]
  nlinarith

/-- **HEADLINE VOLUME-UNIFORM STRONG-COUPLING EVEN-STEP TERMINAL GAP (`0 < β < √3 / 7`, `3 ≤ L`):**
    For EVERY `m ≥ 1` and EVERY gauge-invariant `g : BoundedMeasurableObs Cfg`,
    `centeredVar π g ≤ (1 / (1 - (scRate β) ^ (2 * m))) * doobDissip E (2 * m) g`
    with `C_term = 1 / (1 - ((7/√3) β)^(2m)) = O(1)` strictly independent of `L`. -/
theorem strongCoupling_terminal_var_le_doobDissip_even (hL : 3 ≤ L) {β : ℝ} (hβ : 0 < β)
    (h7 : 7 * β < Real.sqrt 3) (E : PrincipalEigenpair (spatialTorus3D L) β)
    {m : ℕ} (hm : 1 ≤ m) (g : BoundedMeasurableObs Cfg)
    (hgi : IsGaugeInvariantObs (spatialTorus3D L) g) :
    centeredVar (groundStateMeasure E) (fun U => g U) ≤
      (1 / (1 - (scRate β) ^ (2 * m))) * doobDissip E (2 * m) g := by
  let π := groundStateMeasure E
  let h := centerObs π g
  have hpow := doobMarkovOp_strongCoupling_pow_contraction hL hβ h7 E m g hgi
  rw [← l2NormSq_centerObs π g] at hpow ⊢
  have hρ_pow_lt : (scRate β) ^ (2 * m) < 1 :=
    pow_lt_one₀ (scRate_pos hβ).le (scRate_lt_one h7) (by omega)
  rw [← doobDissip_centerObs E (2 * m) g]
  exact SU2DoobEvenPowerCoercivity.l2NormSq_le_mul_doobDissip_even_of_iterate
    E m h hρ_pow_lt hpow

/-- **Direct Volume-Uniform Discharge of `SU2WindingPolyakovTerminalDiagnostic` Volume Collapse:**
    Replaces `exp(-24 β L³)` with the `L`-independent strong-coupling bound
    `(1 - (scRate β) ^ (2 * m)) * Var(χ₁(W₀)) ≤ polyakovDissip E d (2 * m)` for all `3 ≤ L`. -/
theorem windingAdj_strongCoupling_dissip_ge (hL : 3 ≤ L) {β : ℝ} (hβ : 0 < β)
    (h7 : 7 * β < Real.sqrt 3) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (d : Fin 3) {m : ℕ} (hm : 1 ≤ m) :
    (1 - (scRate β) ^ (2 * m)) *
        centeredVar (groundStateMeasure E) (fun U => windingAdjObs L d U) ≤
      polyakovDissip E d (2 * m) := by
  have hgi : IsGaugeInvariantObs (spatialTorus3D L) (windingAdjObs L d) :=
    fun g U => windingAdjObs_gaugeInvariant (L := L) g U d
  have hbd := strongCoupling_terminal_var_le_doobDissip_even hL hβ h7 E hm (windingAdjObs L d) hgi
  have hρ_pow_lt : (scRate β) ^ (2 * m) < 1 :=
    pow_lt_one₀ (scRate_pos hβ).le (scRate_lt_one h7) (by omega)
  have hden_pos : 0 < 1 - (scRate β) ^ (2 * m) := by linarith
  have heq : polyakovDissip E d (2 * m) = doobDissip E (2 * m) (windingAdjObs L d) := rfl
  rw [heq]
  rw [one_div_mul_eq_div, le_div_iff₀ hden_pos] at hbd
  linarith

end StrongCouplingTerminalTransferGap

-- ============================================================================
-- Section 3: Direct Wiring into `SU2MultiscaleEigenDyadicCompressionBridge`
-- ============================================================================

section MultiscaleTerminalClosureWiring

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)

/-- **End-to-End Multiscale Dyadic Closure with Strong-Coupling Terminal Gap (`C_term = 1/(1 - ρ^{2m})`):**
    Plugs `strongCoupling_terminal_var_le_doobDissip_even` directly into
    `SU2MultiscaleEigenDyadicCompression.wilson_multiscale_dyadic_to_coarse_gap_closure`,
    discharging the terminal obligation `hTerm` with `ε_term = 0` and `L`-independent
    `C_term = 1 / (1 - (scRate β) ^ (2 * m_step))` whenever `h_J` is gauge-invariant on
    `0 < β < √3 / 7`, `3 ≤ L`. -/
theorem wilson_multiscale_dyadic_strongCoupling_terminal_closure (hL : 3 ≤ L)
    {β : ℝ} (hβ : 0 < β) (h7 : 7 * β < Real.sqrt 3)
    (E : PrincipalEigenpair (spatialTorus3D L) β) {J : ℕ}
    (m : Fin (J + 1) → MeasurableSpace Cfg)
    (hm0 : m 0 = (inferInstance : MeasurableSpace Cfg))
    (hm_le : ∀ k : Fin (J + 1), m k ≤ (inferInstance : MeasurableSpace Cfg))
    (hm_anti : ∀ k : Fin J, m k.succ ≤ m k.castSucc)
    (G : Fin J → Set Cfg) (hG : ∀ j : Fin J, MeasurableSet (G j))
    {m_step : ℕ} (hm_pos : 1 ≤ m_step) (hk : 2 ^ J ≤ 2 * m_step)
    (f h_J : BoundedMeasurableObs Cfg) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hf : ∀ U, doobMarkovOp E f U = r * f U)
    (hh_J : (fun U => h_J U) =ᵐ[groundStateMeasure E]
      (groundStateMeasure E)[fun V => f V | m (Fin.last J)])
    (hh_J_gi : IsGaugeInvariantObs (spatialTorus3D L) h_J)
    {C₀ η₀ q_AF : ℝ} (hC₀ : 0 ≤ C₀) (hη₀ : 0 ≤ η₀) (hq0 : 0 ≤ q_AF) (hq1 : q_AF < 1)
    (hHard : ∀ j : Fin J,
      ∫ U in G j, ((groundStateMeasure E)[fun V => f V | m j.castSucc] U -
          (groundStateMeasure E)[fun V => f V | m j.succ] U) ^ 2 ∂(groundStateMeasure E) ≤
        C₀ * doobDissip E (2 ^ (j : ℕ)) f)
    (hBad : ∀ j : Fin J,
      ∫ U in (G j)ᶜ, ((groundStateMeasure E)[fun V => f V | m j.castSucc] U -
          (groundStateMeasure E)[fun V => f V | m j.succ] U) ^ 2 ∂(groundStateMeasure E) ≤
        η₀ * q_AF ^ (J - 1 - (j : ℕ)) *
          centeredVar (groundStateMeasure E) (fun U => f U)) :
    let C_term := 1 / (1 - (scRate β) ^ (2 * m_step))
    min (1 / 2 : ℝ)
        ((1 - (1 + 2 * C_term) * (η₀ / (1 - q_AF))) /
          (2 * C₀ + 2 * C_term * (1 + 2 * C₀))) *
      centeredVar (groundStateMeasure E) (fun U => f U) ≤
        doobDissip E (2 * m_step) f := by
  intro C_term
  let π := groundStateMeasure E
  have hρ_pow_lt : (scRate β) ^ (2 * m_step) < 1 :=
    pow_lt_one₀ (scRate_pos hβ).le (scRate_lt_one h7) (by omega)
  have hden_pos : 0 < 1 - (scRate β) ^ (2 * m_step) := by linarith
  have hC_term_pos : 0 < C_term := one_div_pos.mpr hden_pos
  have hC_tot_pos : 0 < 2 * C₀ + 2 * C_term * (1 + 2 * C₀) := by positivity
  have hmean_eq : ∫ V, h_J V ∂π = ∫ V, f V ∂π := by
    rw [integral_congr_ae hh_J, integral_condExp (hm_le (Fin.last J))]
  have hvar_eq : ∫ U, (π[fun V => f V | m (Fin.last J)] U - ∫ V, f V ∂π) ^ 2 ∂π =
      centeredVar π (fun U => h_J U) := by
    unfold centeredVar
    rw [hmean_eq]
    refine integral_congr_ae ?_
    filter_upwards [hh_J] with U hU
    rw [hU]
  have hTerm :
      ∫ U, (π[fun V => f V | m (Fin.last J)] U - ∫ V, f V ∂π) ^ 2 ∂π ≤
        C_term * doobDissip E (2 * m_step) h_J +
          (0 : ℝ) * centeredVar π (fun U => f U) := by
    rw [hvar_eq, zero_mul, add_zero]
    exact strongCoupling_terminal_var_le_doobDissip_even hL hβ h7 E hm_pos h_J hh_J_gi
  have hclose := wilson_multiscale_dyadic_to_coarse_gap_closure E hk m hm0 hm_le hm_anti G hG
    f h_J r hr0 hr1 hf hh_J hC₀ hη₀ hq0 hq1 hC_term_pos.le hC_tot_pos hHard hBad hTerm
  simpa using hclose

end MultiscaleTerminalClosureWiring

end

end MathIR.YM.SU2StrongCouplingTerminalTransferGap

#print axioms MathIR.YM.SU2StrongCouplingTerminalTransferGap.doobMarkovOp_pow_two_pow_cauchy_schwarz
#print axioms MathIR.YM.SU2StrongCouplingTerminalTransferGap.eigenval_le_of_exp_twoTime_decay
#print axioms MathIR.YM.SU2StrongCouplingTerminalTransferGap.doobMarkovOp_l2NormSq_le_of_exp_decay
#print axioms MathIR.YM.SU2StrongCouplingTerminalTransferGap.centeredVar_le_doobDissip_one_of_exp_decay
#print axioms MathIR.YM.SU2StrongCouplingTerminalTransferGap.doobMarkovOp_strongCoupling_contraction
#print axioms MathIR.YM.SU2StrongCouplingTerminalTransferGap.doobMarkovOp_strongCoupling_pow_contraction
#print axioms MathIR.YM.SU2StrongCouplingTerminalTransferGap.strongCoupling_terminal_var_le_doobDissip_one
#print axioms MathIR.YM.SU2StrongCouplingTerminalTransferGap.strongCoupling_terminal_var_le_doobDissip_even
#print axioms MathIR.YM.SU2StrongCouplingTerminalTransferGap.windingAdj_strongCoupling_dissip_ge
#print axioms MathIR.YM.SU2StrongCouplingTerminalTransferGap.wilson_multiscale_dyadic_strongCoupling_terminal_closure
