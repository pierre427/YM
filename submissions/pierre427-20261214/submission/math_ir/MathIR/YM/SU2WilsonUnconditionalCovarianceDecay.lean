/-
  MathIR/YM/SU2WilsonUnconditionalCovarianceDecay.lean
  ----------------------------------------------------
  Completely Unconditional Exponential Covariance Decay on the Canonical Product-Haar
  4D `SU(2)` Wilson Measure (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`,
  zero `native_decide`, zero warnings, standard axioms only).

  Constructive Yang–Mills Stage 2A (Categories C & D, Priority C of
  `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md`):
  Discharges all global mixing, oscillation, variance, and energy hypotheses in the
  strong-coupling regime `0 < |β| < 1 / 18` by combining:
  - `MathIR.YM.SU2WilsonConditionalExpectationOperator`: single-link conditional
    expectation operators `E_i`, exact DLR covariance projection `Cov(E_i f, g) = Cov(f, g)`,
    and unconditional single-link oscillation Dobrushin contraction `linkOsc_condExpectLink_ne`.
  - `MathIR.YM.SU2Wilson4DLatticeGraphDistanceBridge`: shared-plaquette graph distance
    `plaqSetDist`, block distance `plaqBlockDist`, 1-step triangle inequality
    `plaqSetDist_le_succ_of_sharedPlaq`, concrete 4D periodic hypercubic lattice
    `torus4D N hN` (`N ≥ 3`), and uniform 4D adjacency sum bound `≤ 18`.

  What this module establishes (100% unconditional in Lean 4.32.0 + Mathlib):
  1. **Global Oscillation & Popoviciu Covariance Bound on Canonical `wilsonMeasure`:**
     - `globalOsc_le_sum_linkOsc`: `globalOsc f ≤ ∑ j : Fin L.E, linkOsc f j`.
     - `abs_wilsonCovCan_le_quarter_osc`:
       `|wilsonCovCan β L f g| ≤ (1 / 4) * globalOsc f * globalOsc g`.
  2. **Distance-Weighted Subharmonic Contraction of Single-Link Operators `E_i`:**
     - `weightedOsc_condExpectLink_le`: for `0 ≤ ρ < r ≤ 1`,
       `weightedOsc L B r (E_i f) + (1 - ρ / r) * (linkOsc f i * distWeight L B r i) ≤ weightedOsc L B r f`.
  3. **Complement Sweep `sweepOff B` Over All Links `i ∉ B`:**
     - `wilsonCovCan_sweepOff_iter`: exact covariance invariance `Cov((sweepOff B)^[n] f, g) = Cov(f, g)`.
     - `weightedOsc_sweepOff_step`: simultaneous weighted-oscillation drop and off-`B` contraction.
     - `exists_iter_offB_osc_lt`: telescoping to arbitrarily small off-`B` oscillation.
  4. **Unconditional Exponential Covariance Decay (General Lattice & 4D Torus):**
     - `wilson_unconditional_covariance_exp_decay_of_r`
     - `wilson_unconditional_covariance_exp_decay`
     - `wilson_4d_torus_unconditional_covariance_exp_decay`: for ALL `N ≥ 3`, ALL `0 < |β| < 1/18`,
       and ALL continuous `F, G` supported on `A, B`,
       `|wilsonCovCan β (torus4D N hN) F G| ≤ (1 / 4) * globalOsc G * (∑ j ∈ A, linkOsc F j) * exp(-log(1 / (18 * |β|)) * plaqBlockDist A B)`
       with `0 < log(1 / (18 * |β|))`, strictly uniform in 4D lattice volume `N`.

  `what_it_does_not_establish`:
  - Applies strictly to the strong-coupling Dobrushin regime `0 < |β| < 1 / 18` on finite
    4D periodic lattices `torus4D N hN` (`N ≥ 3`); intermediate/weak coupling (`|β| ≥ 1 / 18`),
    infinite-volume thermodynamic limit construction, continuum scaling `a → 0`, and
    Osterwalder–Schrader continuum mass-gap reconstruction remain open (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2WilsonConditionalExpectationOperator
import MathIR.YM.SU2Wilson4DLatticeGraphDistanceBridge

set_option maxHeartbeats 400000

open scoped BigOperators
open MeasureTheory Set
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2WilsonConditionalExpectationOperator
open MathIR.YM.SU2Wilson4DLatticeGraphDistanceBridge hiding sharedPlaqCount

namespace MathIR.YM.SU2WilsonUnconditionalCovarianceDecay

noncomputable section

/-- Definitional bridge between the two `sharedPlaqCount` definitions. -/
lemma sharedPlaqCount_eq (L : FiniteLattice) (i j : Fin L.E) :
    SU2WilsonConditionalExpectationOperator.sharedPlaqCount L i j =
      SU2Wilson4DLatticeGraphDistanceBridge.sharedPlaqCount L i j :=
  rfl

-- ============================================================================
-- Section 1: Global Oscillation & Popoviciu Covariance Bound
-- ============================================================================

/-- Global oscillation of an observable `f : GaugeConfig E → ℝ`:
    `osc(f) = sup_{U, V} |f(U) - f(V)|`. -/
def globalOsc {E : ℕ} (f : GaugeConfig E → ℝ) : ℝ :=
  sSup (Set.range (fun p : GaugeConfig E × GaugeConfig E => |f p.1 - f p.2|))

lemma globalOsc_bddAbove {E : ℕ} {f : GaugeConfig E → ℝ} (hf : Continuous f) :
    BddAbove (Set.range (fun p : GaugeConfig E × GaugeConfig E => |f p.1 - f p.2|)) := by
  obtain ⟨M, _, hM⟩ := exists_bound_of_continuous_config hf
  refine ⟨2 * M, ?_⟩
  rintro _ ⟨p, rfl⟩
  calc
    |f p.1 - f p.2| ≤ |f p.1| + |f p.2| := abs_sub _ _
    _ ≤ M + M := add_le_add (hM p.1) (hM p.2)
    _ = 2 * M := by ring

lemma globalOsc_nonneg {E : ℕ} {f : GaugeConfig E → ℝ} (hf : Continuous f) :
    0 ≤ globalOsc f := by
  unfold globalOsc
  have hmem : (0 : ℝ) ∈ Set.range (fun p : GaugeConfig E × GaugeConfig E => |f p.1 - f p.2|) := by
    refine ⟨((fun _ => (1 : SU2)), (fun _ => (1 : SU2))), ?_⟩
    simp
  exact le_csSup (globalOsc_bddAbove hf) hmem

lemma abs_sub_le_globalOsc {E : ℕ} {f : GaugeConfig E → ℝ} (hf : Continuous f)
    (U V : GaugeConfig E) :
    |f U - f V| ≤ globalOsc f := by
  unfold globalOsc
  exact le_csSup (globalOsc_bddAbove hf) ⟨(U, V), rfl⟩

lemma globalOsc_le_of_forall {E : ℕ} {f : GaugeConfig E → ℝ} {C : ℝ}
    (hC : ∀ U V : GaugeConfig E, |f U - f V| ≤ C) :
    globalOsc f ≤ C := by
  unfold globalOsc
  refine csSup_le ?_ ?_
  · exact ⟨_, ⟨((fun _ => (1 : SU2)), (fun _ => (1 : SU2))), rfl⟩⟩
  · rintro _ ⟨p, rfl⟩
    exact hC p.1 p.2

/-- **Telescoping Oscillation Bound:** for any continuous `f : GaugeConfig E → ℝ`,
    the global oscillation is bounded by the sum of single-link oscillations:
    `globalOsc f ≤ ∑ j : Fin E, linkOsc f j`. -/
theorem globalOsc_le_sum_linkOsc {E : ℕ} {f : GaugeConfig E → ℝ} (hf : Continuous f) :
    globalOsc f ≤ ∑ j : Fin E, linkOsc f j := by
  refine globalOsc_le_of_forall fun U V => ?_
  let interp : ℕ → GaugeConfig E := fun k j => if j.val < k then V j else U j
  have hstep : ∀ k : ℕ, k ≤ E →
      |f (interp k) - f U| ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin E => j.val < k), linkOsc f j := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : interp 0 = U := by
        funext j; simp [interp]
      rw [h0, sub_self, abs_zero]
      simp
    | succ k ih =>
      intro hk
      have hk_lt : k < E := Nat.lt_of_succ_le hk
      let j₀ : Fin E := ⟨k, hk_lt⟩
      have hfilt :
          Finset.univ.filter (fun j : Fin E => j.val < k + 1) =
            insert j₀ (Finset.univ.filter (fun j : Fin E => j.val < k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j₀]
        omega
      have hj₀_not_mem : j₀ ∉ Finset.univ.filter (fun j : Fin E => j.val < k) := by
        simp [j₀]
      have hupd_succ : interp (k + 1) = Function.update (interp k) j₀ (V j₀) := by
        funext j
        by_cases hj : j = j₀
        · subst hj
          simp [interp, j₀]
        · have hjval : j.val ≠ k := fun h => hj (Fin.ext h)
          rw [Function.update_of_ne hj]
          simp only [interp]
          have hiff : j.val < k + 1 ↔ j.val < k := by omega
          simp [hiff]
      have hupd_curr : interp k = Function.update (interp k) j₀ (U j₀) := by
        funext j
        by_cases hj : j = j₀
        · subst hj
          simp [interp, j₀]
        · rw [Function.update_of_ne hj]
      have hsingle : |f (interp (k + 1)) - f (interp k)| ≤ linkOsc f j₀ := by
        simpa [← hupd_succ, ← hupd_curr] using
          abs_sub_update_le_linkOsc hf j₀ (interp k) (V j₀) (U j₀)
      have htri : |f (interp (k + 1)) - f U| ≤
          |f (interp (k + 1)) - f (interp k)| + |f (interp k) - f U| := by
        have hsplit : f (interp (k + 1)) - f U =
            (f (interp (k + 1)) - f (interp k)) + (f (interp k) - f U) := by ring
        rw [hsplit]
        exact abs_add_le _ _
      rw [hfilt, Finset.sum_insert hj₀_not_mem]
      exact le_trans htri (add_le_add hsingle (ih (Nat.le_of_succ_le hk)))
  have hE : interp E = V := by
    funext j
    simp [interp, j.isLt]
  have hfiltE : Finset.univ.filter (fun j : Fin E => j.val < E) = Finset.univ := by
    ext j
    simp
  have hfinal := hstep E le_rfl
  rw [hE, hfiltE, abs_sub_comm] at hfinal
  exact hfinal

/-- Elementary real quadratic discriminant inequality:
    if `0 ≤ a`, `0 ≤ c`, and `∀ t, 0 ≤ a * t^2 - 2 * b * t + c`, then `b^2 ≤ a * c`. -/
private lemma sq_le_mul_of_quad_nonneg {a b c : ℝ} (ha : 0 ≤ a)
    (hq : ∀ t : ℝ, 0 ≤ a * t ^ 2 - 2 * b * t + c) :
    b ^ 2 ≤ a * c := by
  by_cases ha0 : a = 0
  · subst ha0
    have hb0 : b = 0 := by
      by_contra hne
      have h := hq ((|c| + 1) / (2 * b))
      have hcancel : 2 * b * ((|c| + 1) / (2 * b)) = |c| + 1 :=
        mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hne)
      have hc : c ≤ |c| := le_abs_self c
      linarith
    simp [hb0]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h := hq (b / a)
    have hmul := mul_nonneg ha_pos.le h
    have hrew : a * (a * (b / a) ^ 2 - 2 * b * (b / a) + c) = a * c - b ^ 2 := by
      field_simp [ha_pos.ne']
      ring
    linarith

/-- Popoviciu's variance bound on any probability measure over `GaugeConfig E`:
    for any continuous `f`, `∫ (f U - ∫ f dμ)^2 dμ ≤ (1 / 4) * (globalOsc f)^2`. -/
private lemma variance_le_quarter_globalOsc_sq {E : ℕ} (μ : Measure (GaugeConfig E))
    [IsProbabilityMeasure μ] {f : GaugeConfig E → ℝ} (hf : Continuous f) :
    ∫ U, (f U - ∫ V, f V ∂μ) ^ 2 ∂μ ≤ (1 / 4) * (globalOsc f) ^ 2 := by
  set mf : ℝ := ∫ V, f V ∂μ
  obtain ⟨U_min, _, hmin⟩ := isCompact_univ.exists_isMinOn
    ⟨(fun _ => (1 : SU2)), Set.mem_univ _⟩ hf.continuousOn
  obtain ⟨U_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn
    ⟨(fun _ => (1 : SU2)), Set.mem_univ _⟩ hf.continuousOn
  set a : ℝ := f U_min
  set b : ℝ := f U_max
  set mid : ℝ := (a + b) / 2
  have hab : a ≤ b := hmin (Set.mem_univ U_max)
  have hba_osc : b - a ≤ globalOsc f := by
    have h := abs_sub_le_globalOsc hf U_max U_min
    rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at h
  have hint_fc : Integrable (fun U => f U - mf) μ :=
    integrable_of_continuous_config μ (hf.sub continuous_const)
  have hint_fc2 : Integrable (fun U => (f U - mf) ^ 2) μ :=
    integrable_of_continuous_config μ ((hf.sub continuous_const).pow 2)
  have hint_mid2 : Integrable (fun U => (f U - mid) ^ 2) μ :=
    integrable_of_continuous_config μ ((hf.sub continuous_const).pow 2)
  have hzero_mean : ∫ U, (f U - mf) ∂μ = 0 := by
    rw [integral_sub (integrable_of_continuous_config μ hf) (integrable_const mf)]
    simp [mf]
  have hshift :
      ∫ U, (f U - mid) ^ 2 ∂μ = (∫ U, (f U - mf) ^ 2 ∂μ) + (mf - mid) ^ 2 := by
    have hfun :
        (fun U : GaugeConfig E => (f U - mid) ^ 2) =
        fun U => ((f U - mf) ^ 2 + (2 * (mf - mid)) * (f U - mf)) + (mf - mid) ^ 2 := by
      funext U; ring
    have hint_lin : Integrable (fun U : GaugeConfig E => (2 * (mf - mid)) * (f U - mf)) μ :=
      hint_fc.const_mul (2 * (mf - mid))
    have hint_sum :
        Integrable (fun U : GaugeConfig E => (f U - mf) ^ 2 + (2 * (mf - mid)) * (f U - mf)) μ :=
      hint_fc2.add hint_lin
    rw [hfun,
        integral_add hint_sum (integrable_const _),
        integral_add hint_fc2 hint_lin,
        integral_const_mul, hzero_mean]
    simp
  have hpt : ∀ U : GaugeConfig E, (f U - mid) ^ 2 ≤ (1 / 4) * (b - a) ^ 2 := by
    intro U
    have hlo : a ≤ f U := hmin (Set.mem_univ U)
    have hhi : f U ≤ b := hmax (Set.mem_univ U)
    have h1 : f U - mid ≤ (b - a) / 2 := by dsimp [mid]; linarith
    have h2 : -((b - a) / 2) ≤ f U - mid := by dsimp [mid]; linarith
    have hsq : (f U - mid) ^ 2 ≤ ((b - a) / 2) ^ 2 := by nlinarith
    linarith
  have hmid_bd : ∫ U, (f U - mid) ^ 2 ∂μ ≤ (1 / 4) * (b - a) ^ 2 := by
    calc
      ∫ U, (f U - mid) ^ 2 ∂μ
          ≤ ∫ _U, (1 / 4) * (b - a) ^ 2 ∂μ :=
            integral_mono hint_mid2 (integrable_const _) hpt
      _ = (1 / 4) * (b - a) ^ 2 := by simp
  have hosc_sq : (b - a) ^ 2 ≤ (globalOsc f) ^ 2 := by
    have hnn : 0 ≤ b - a := sub_nonneg.mpr hab
    nlinarith [globalOsc_nonneg hf]
  nlinarith [sq_nonneg (mf - mid)]

/-- **Popoviciu–Cauchy–Schwarz Covariance Bound on Canonical `wilsonMeasure`:**
    for all continuous observables `f, g : GaugeConfig L.E → ℝ`,
    `|wilsonCovCan β L f g| ≤ (1 / 4) * globalOsc f * globalOsc g`. -/
theorem abs_wilsonCovCan_le_quarter_osc (β : ℝ) (L : FiniteLattice)
    {f g : GaugeConfig L.E → ℝ} (hf : Continuous f) (hg : Continuous g) :
    |wilsonCovCan β L f g| ≤ (1 / 4) * globalOsc f * globalOsc g := by
  set μ : Measure (GaugeConfig L.E) :=
    wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)
  set mf : ℝ := ∫ U, f U ∂μ
  set mg : ℝ := ∫ U, g U ∂μ
  have hcov_eq : wilsonCovCan β L f g = ∫ U, (f U - mf) * (g U - mg) ∂μ := by
    unfold wilsonCovCan
    rw [← integral_wilsonMeasure_eq_wilsonExpect,
        ← integral_wilsonMeasure_eq_wilsonExpect,
        ← integral_wilsonMeasure_eq_wilsonExpect]
    have hfun :
        (fun U : GaugeConfig L.E => (f U - mf) * (g U - mg)) =
        fun U => ((f U * g U - mf * g U) - mg * f U) + mf * mg := by
      funext U; ring
    have hint_fg : Integrable (fun U : GaugeConfig L.E => f U * g U) μ :=
      integrable_of_continuous_config μ (hf.mul hg)
    have hint_f : Integrable (fun U : GaugeConfig L.E => mg * f U) μ :=
      (integrable_of_continuous_config μ hf).const_mul mg
    have hint_g : Integrable (fun U : GaugeConfig L.E => mf * g U) μ :=
      (integrable_of_continuous_config μ hg).const_mul mf
    have hint_fg_sub : Integrable (fun U : GaugeConfig L.E => f U * g U - mf * g U) μ :=
      hint_fg.sub hint_g
    have hint_fg_sub2 :
        Integrable (fun U : GaugeConfig L.E => (f U * g U - mf * g U) - mg * f U) μ :=
      hint_fg_sub.sub hint_f
    rw [hfun,
        integral_add hint_fg_sub2 (integrable_const _),
        integral_sub hint_fg_sub hint_f,
        integral_sub hint_fg hint_g,
        integral_const_mul, integral_const_mul]
    simp [mf, mg]
    ring
  set vf : ℝ := ∫ U, (f U - mf) ^ 2 ∂μ
  set vg : ℝ := ∫ U, (g U - mg) ^ 2 ∂μ
  set cov : ℝ := ∫ U, (f U - mf) * (g U - mg) ∂μ
  have hvf_nn : 0 ≤ vf := integral_nonneg fun U => sq_nonneg _
  have hvg_nn : 0 ≤ vg := integral_nonneg fun U => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ vf * t ^ 2 - 2 * cov * t + vg := by
    intro t
    have hnn : 0 ≤ ∫ U, (t * (f U - mf) - (g U - mg)) ^ 2 ∂μ :=
      integral_nonneg fun U => sq_nonneg _
    have hfun :
        (fun U : GaugeConfig L.E => (t * (f U - mf) - (g U - mg)) ^ 2) =
        fun U => (t ^ 2 * (f U - mf) ^ 2 - (2 * t) * ((f U - mf) * (g U - mg))) +
          (g U - mg) ^ 2 := by
      funext U; ring
    have hint_f2 : Integrable (fun U : GaugeConfig L.E => (f U - mf) ^ 2) μ :=
      integrable_of_continuous_config μ ((hf.sub continuous_const).pow 2)
    have hint_g2 : Integrable (fun U : GaugeConfig L.E => (g U - mg) ^ 2) μ :=
      integrable_of_continuous_config μ ((hg.sub continuous_const).pow 2)
    have hint_fgc : Integrable (fun U : GaugeConfig L.E => (f U - mf) * (g U - mg)) μ :=
      integrable_of_continuous_config μ ((hf.sub continuous_const).mul (hg.sub continuous_const))
    have hint_t2f : Integrable (fun U : GaugeConfig L.E => t ^ 2 * (f U - mf) ^ 2) μ :=
      hint_f2.const_mul (t ^ 2)
    have hint_2tfg :
        Integrable (fun U : GaugeConfig L.E => (2 * t) * ((f U - mf) * (g U - mg))) μ :=
      hint_fgc.const_mul (2 * t)
    have hint_sub :
        Integrable (fun U : GaugeConfig L.E =>
          t ^ 2 * (f U - mf) ^ 2 - (2 * t) * ((f U - mf) * (g U - mg))) μ :=
      hint_t2f.sub hint_2tfg
    rw [hfun,
        integral_add hint_sub hint_g2,
        integral_sub hint_t2f hint_2tfg,
        integral_const_mul, integral_const_mul] at hnn
    dsimp [vf, vg, cov]
    linarith
  have hcs : cov ^ 2 ≤ vf * vg := sq_le_mul_of_quad_nonneg hvf_nn hquad
  have hpop_f : vf ≤ (1 / 4) * (globalOsc f) ^ 2 := variance_le_quarter_globalOsc_sq μ hf
  have hpop_g : vg ≤ (1 / 4) * (globalOsc g) ^ 2 := variance_le_quarter_globalOsc_sq μ hg
  have hosc_f_nn : 0 ≤ globalOsc f := globalOsc_nonneg hf
  have hosc_g_nn : 0 ≤ globalOsc g := globalOsc_nonneg hg
  have hprod : vf * vg ≤ ((1 / 4) * (globalOsc f) ^ 2) * ((1 / 4) * (globalOsc g) ^ 2) :=
    mul_le_mul hpop_f hpop_g hvg_nn (by positivity)
  have hsq : cov ^ 2 ≤ ((1 / 4) * globalOsc f * globalOsc g) ^ 2 := by
    have heq : ((1 / 4) * (globalOsc f) ^ 2) * ((1 / 4) * (globalOsc g) ^ 2) =
        ((1 / 4) * globalOsc f * globalOsc g) ^ 2 := by ring
    linarith
  rw [hcov_eq]
  have hrhs_nn : 0 ≤ (1 / 4) * globalOsc f * globalOsc g := by positivity
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

-- ============================================================================
-- Section 2: Distance-Weighted Subharmonic Contraction of `E_i`
-- ============================================================================

/-- Exponential graph-distance weight `w_B(j) = r ^ d(j, B)`. -/
def distWeight (L : FiniteLattice) (B : Finset (Fin L.E)) (r : ℝ) (j : Fin L.E) : ℝ :=
  r ^ (plaqSetDist L j B)

/-- Distance-weighted total single-link oscillation `∑_j δ_j(f) * r ^ d(j, B)`. -/
def weightedOsc (L : FiniteLattice) (B : Finset (Fin L.E)) (r : ℝ)
    (f : GaugeConfig L.E → ℝ) : ℝ :=
  ∑ j : Fin L.E, linkOsc f j * distWeight L B r j

lemma distWeight_pos (L : FiniteLattice) (B : Finset (Fin L.E)) {r : ℝ} (hr : 0 < r)
    (j : Fin L.E) :
    0 < distWeight L B r j :=
  pow_pos hr _

lemma distWeight_eq_one_of_mem (L : FiniteLattice) {B : Finset (Fin L.E)} (r : ℝ)
    {j : Fin L.E} (hj : j ∈ B) :
    distWeight L B r j = 1 := by
  unfold distWeight
  rw [plaqSetDist_eq_zero_of_mem L hj, pow_zero]

lemma weightedOsc_nonneg (L : FiniteLattice) (B : Finset (Fin L.E)) {r : ℝ} (hr : 0 < r)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    0 ≤ weightedOsc L B r f :=
  Finset.sum_nonneg fun j _ =>
    mul_nonneg (linkOsc_nonneg hf j) (distWeight_pos L B hr j).le

lemma distWeight_le_inv_mul_of_sharedPlaq (L : FiniteLattice) (B : Finset (Fin L.E))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {i j : Fin L.E}
    (hshared : 0 < sharedPlaqCount L i j) :
    distWeight L B r j ≤ r⁻¹ * distWeight L B r i := by
  have hdist : plaqSetDist L i B ≤ plaqSetDist L j B + 1 :=
    plaqSetDist_le_succ_of_sharedPlaq L i j B (by simpa [sharedPlaqCount_eq] using hshared)
  have hpow : r ^ (plaqSetDist L j B + 1) ≤ r ^ (plaqSetDist L i B) :=
    pow_le_pow_of_le_one hr0.le hr1 hdist
  have hmul := mul_le_mul_of_nonneg_left hpow (inv_pos.mpr hr0).le
  have hlhs : r⁻¹ * r ^ (plaqSetDist L j B + 1) = r ^ (plaqSetDist L j B) := by
    rw [pow_succ']
    field_simp [hr0.ne']
  simpa [distWeight, hlhs] using hmul

/-- Helper: bound on the weighted interaction sum over any subset `T ⊆ Finset.univ.erase i`. -/
private lemma sum_sharedPlaq_distWeight_le (β : ℝ) (L : FiniteLattice) (B : Finset (Fin L.E))
    {ρ r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {i : Fin L.E}
    (hρ_i : |β| * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    (T : Finset (Fin L.E)) (hT : T ⊆ Finset.univ.erase i) :
    ∑ j ∈ T, (|β| * (sharedPlaqCount L i j : ℝ)) * distWeight L B r j ≤
      (ρ / r) * distWeight L B r i := by
  have hterm : ∀ j ∈ T,
      (|β| * (sharedPlaqCount L i j : ℝ)) * distWeight L B r j ≤
        (|β| * (sharedPlaqCount L i j : ℝ)) * (r⁻¹ * distWeight L B r i) := by
    intro j _
    by_cases h0 : sharedPlaqCount L i j = 0
    · simp [h0]
    · have hpos : 0 < sharedPlaqCount L i j := Nat.pos_of_ne_zero h0
      exact mul_le_mul_of_nonneg_left
        (distWeight_le_inv_mul_of_sharedPlaq L B hr0 hr1 hpos)
        (mul_nonneg (abs_nonneg β) (Nat.cast_nonneg _))
  calc
    ∑ j ∈ T, (|β| * (sharedPlaqCount L i j : ℝ)) * distWeight L B r j
        ≤ ∑ j ∈ T, (|β| * (sharedPlaqCount L i j : ℝ)) * (r⁻¹ * distWeight L B r i) :=
          Finset.sum_le_sum hterm
    _ ≤ ∑ j ∈ Finset.univ.erase i,
          (|β| * (sharedPlaqCount L i j : ℝ)) * (r⁻¹ * distWeight L B r i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hT fun j _ _ =>
            mul_nonneg (mul_nonneg (abs_nonneg β) (Nat.cast_nonneg _))
              (mul_nonneg (inv_pos.mpr hr0).le (distWeight_pos L B hr0 i).le)
    _ = (|β| * ∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) *
          (r⁻¹ * distWeight L B r i) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ ρ * (r⁻¹ * distWeight L B r i) :=
          mul_le_mul_of_nonneg_right hρ_i
            (mul_nonneg (inv_pos.mpr hr0).le (distWeight_pos L B hr0 i).le)
    _ = (ρ / r) * distWeight L B r i := by
          rw [div_eq_mul_inv, mul_assoc]

/-- **One-Step Subharmonic Contraction of Single-Link Conditional Expectation `E_i`:**
    for every continuous `f` and every link `i`,
    `weightedOsc L B r (E_i f) + (1 - ρ / r) * (linkOsc f i * distWeight L B r i) ≤ weightedOsc L B r f`. -/
theorem weightedOsc_condExpectLink_le (β : ℝ) (L : FiniteLattice) (B : Finset (Fin L.E))
    {ρ r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hρ : ∀ i : Fin L.E, |β| * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    (i : Fin L.E) {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    weightedOsc L B r (condExpectLink β L i f) +
        (1 - ρ / r) * (linkOsc f i * distWeight L B r i) ≤
      weightedOsc L B r f := by
  unfold weightedOsc
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      linkOsc_condExpectLink_self, zero_mul, zero_add]
  have hsum_er :
      ∑ j ∈ Finset.univ.erase i,
          linkOsc (condExpectLink β L i f) j * distWeight L B r j ≤
        (∑ j ∈ Finset.univ.erase i, linkOsc f j * distWeight L B r j) +
          (ρ / r) * (linkOsc f i * distWeight L B r i) := by
    calc
      ∑ j ∈ Finset.univ.erase i,
          linkOsc (condExpectLink β L i f) j * distWeight L B r j
          ≤ ∑ j ∈ Finset.univ.erase i,
              (linkOsc f j * distWeight L B r j +
                ((|β| * (sharedPlaqCount L i j : ℝ)) * distWeight L B r j) * linkOsc f i) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
            have hosc := linkOsc_condExpectLink_ne β L hij hf
            have hmul := mul_le_mul_of_nonneg_right hosc (distWeight_pos L B hr0 j).le
            linarith
      _ = (∑ j ∈ Finset.univ.erase i, linkOsc f j * distWeight L B r j) +
            (∑ j ∈ Finset.univ.erase i,
              (|β| * (sharedPlaqCount L i j : ℝ)) * distWeight L B r j) * linkOsc f i := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ (∑ j ∈ Finset.univ.erase i, linkOsc f j * distWeight L B r j) +
            ((ρ / r) * distWeight L B r i) * linkOsc f i :=
            add_le_add le_rfl
              (mul_le_mul_of_nonneg_right
                (sum_sharedPlaq_distWeight_le β L B hr0 hr1 (hρ i)
                  (Finset.univ.erase i) Finset.Subset.rfl)
                (linkOsc_nonneg hf i))
      _ = (∑ j ∈ Finset.univ.erase i, linkOsc f j * distWeight L B r j) +
            (ρ / r) * (linkOsc f i * distWeight L B r i) := by ring
  have hsplit_f :
      ∑ j : Fin L.E, linkOsc f j * distWeight L B r j =
        linkOsc f i * distWeight L B r i +
          ∑ j ∈ Finset.univ.erase i, linkOsc f j * distWeight L B r j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  linarith

-- ============================================================================
-- Section 3: Complement Sweep `sweepOff B` Over All Links `i ∉ B`
-- ============================================================================

/-- Sequential application of single-link conditional expectations `E_i` along a list `ls`. -/
def sweepList (β : ℝ) (L : FiniteLattice) :
    List (Fin L.E) → (GaugeConfig L.E → ℝ) → (GaugeConfig L.E → ℝ)
  | [], f => f
  | i :: is, f => sweepList β L is (condExpectLink β L i f)

/-- One full complement sweep applying `E_i` sequentially over all links `i ∉ B`. -/
def sweepOff (β : ℝ) (L : FiniteLattice) (B : Finset (Fin L.E))
    (f : GaugeConfig L.E → ℝ) : GaugeConfig L.E → ℝ :=
  sweepList β L (Finset.univ.filter (fun i => i ∉ B)).toList f

/-- Accumulated weighted oscillation drop along a list sweep `ls`. -/
def sweepDrop (β : ℝ) (L : FiniteLattice) (B : Finset (Fin L.E)) (r : ℝ) :
    List (Fin L.E) → (GaugeConfig L.E → ℝ) → ℝ
  | [], _ => 0
  | i :: is, f =>
      linkOsc f i * distWeight L B r i + sweepDrop β L B r is (condExpectLink β L i f)

lemma sweepList_continuous (β : ℝ) (L : FiniteLattice) (ls : List (Fin L.E))
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    Continuous (sweepList β L ls f) := by
  induction ls generalizing f with
  | nil => exact hf
  | cons i is ih => exact ih (condExpectLink_continuous β L i hf)

/-- Continuity preservation of `sweepOff`. -/
theorem sweepOff_continuous (β : ℝ) (L : FiniteLattice) (B : Finset (Fin L.E))
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    Continuous (sweepOff β L B f) :=
  sweepList_continuous β L _ hf

lemma sweepOff_iter_continuous (β : ℝ) (L : FiniteLattice) (B : Finset (Fin L.E))
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    ∀ n : ℕ, Continuous ((sweepOff β L B)^[n] f)
  | 0 => hf
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact sweepOff_continuous β L B (sweepOff_iter_continuous β L B hf n)

lemma sweepDrop_nonneg (β : ℝ) (L : FiniteLattice) (B : Finset (Fin L.E))
    {r : ℝ} (hr0 : 0 < r) (ls : List (Fin L.E))
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    0 ≤ sweepDrop β L B r ls f := by
  induction ls generalizing f with
  | nil => exact le_rfl
  | cons i is ih =>
    unfold sweepDrop
    exact add_nonneg
      (mul_nonneg (linkOsc_nonneg hf i) (distWeight_pos L B hr0 i).le)
      (ih (condExpectLink_continuous β L i hf))

lemma wilsonCovCan_sweepList_left (β : ℝ) (L : FiniteLattice) (ls : List (Fin L.E))
    {f g : GaugeConfig L.E → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hg_indep : ∀ i ∈ ls, ∀ U u, g (Function.update U i u) = g U) :
    wilsonCovCan β L (sweepList β L ls f) g = wilsonCovCan β L f g := by
  induction ls generalizing f with
  | nil => rfl
  | cons i is ih =>
    unfold sweepList
    rw [ih (condExpectLink_continuous β L i hf)
      (fun j hj => hg_indep j (List.mem_cons_of_mem i hj))]
    exact wilsonCovCan_condExpectLink_left β L i hf hg (hg_indep i (List.mem_cons_self ..))

/-- **Exact Covariance Invariance Under Iterated Complement Sweeps:**
    if `g` is continuous and independent of all links outside `B`, then for all `n : ℕ`,
    `wilsonCovCan β L ((sweepOff β L B)^[n] f) g = wilsonCovCan β L f g`. -/
theorem wilsonCovCan_sweepOff_iter (β : ℝ) (L : FiniteLattice) (B : Finset (Fin L.E))
    {f g : GaugeConfig L.E → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hg_indep : ∀ i, i ∉ B → ∀ U u, g (Function.update U i u) = g U) :
    ∀ n : ℕ, wilsonCovCan β L ((sweepOff β L B)^[n] f) g = wilsonCovCan β L f g
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    have hstep : wilsonCovCan β L (sweepOff β L B ((sweepOff β L B)^[n] f)) g =
        wilsonCovCan β L ((sweepOff β L B)^[n] f) g := by
      refine wilsonCovCan_sweepList_left β L _
        (sweepOff_iter_continuous β L B hf n) hg fun i hi => ?_
      have hmem : i ∈ Finset.univ.filter (fun k => k ∉ B) := Finset.mem_toList.mp hi
      exact hg_indep i (Finset.mem_filter.mp hmem).2
    rw [hstep, wilsonCovCan_sweepOff_iter β L B hf hg hg_indep n]

private lemma weightedOsc_sweepList_le (β : ℝ) (L : FiniteLattice) (B : Finset (Fin L.E))
    {ρ r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hρ : ∀ i : Fin L.E, |β| * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    (ls : List (Fin L.E)) {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    weightedOsc L B r (sweepList β L ls f) +
        (1 - ρ / r) * sweepDrop β L B r ls f ≤
      weightedOsc L B r f := by
  induction ls generalizing f with
  | nil => simp [sweepList, sweepDrop]
  | cons i is ih =>
    unfold sweepList sweepDrop
    have h1 := ih (condExpectLink_continuous β L i hf)
    have h2 := weightedOsc_condExpectLink_le β L B hr0 hr1 hρ i hf
    linarith

private lemma subset_weightedOsc_sweepList_le (β : ℝ) (L : FiniteLattice) (B : Finset (Fin L.E))
    {ρ r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hρ : ∀ i : Fin L.E, |β| * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    (ls : List (Fin L.E)) (S : Finset (Fin L.E))
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    ∑ j ∈ S, linkOsc (sweepList β L ls f) j * distWeight L B r j ≤
      (∑ j ∈ S.filter (fun j => j ∉ ls), linkOsc f j * distWeight L B r j) +
        (ρ / r) * sweepDrop β L B r ls f := by
  induction ls generalizing f with
  | nil => simp [sweepList, sweepDrop]
  | cons i is ih =>
    unfold sweepList sweepDrop
    have hih := ih (condExpectLink_continuous β L i hf)
    set T : Finset (Fin L.E) := S.filter (fun j => j ∉ is)
    have hT_er : T.erase i = S.filter (fun j => j ∉ i :: is) := by
      ext j
      simp [T, and_left_comm]
    have hT_sub : T.erase i ⊆ Finset.univ.erase i := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩
    have hT_eq :
        ∑ j ∈ T, linkOsc (condExpectLink β L i f) j * distWeight L B r j =
          ∑ j ∈ T.erase i, linkOsc (condExpectLink β L i f) j * distWeight L B r j := by
      by_cases hi : i ∈ T
      · rw [← Finset.add_sum_erase _ _ hi, linkOsc_condExpectLink_self, zero_mul, zero_add]
      · rw [Finset.erase_eq_of_notMem hi]
    have hT_bd :
        ∑ j ∈ T.erase i, linkOsc (condExpectLink β L i f) j * distWeight L B r j ≤
          (∑ j ∈ T.erase i, linkOsc f j * distWeight L B r j) +
            (ρ / r) * (linkOsc f i * distWeight L B r i) := by
      calc
        ∑ j ∈ T.erase i, linkOsc (condExpectLink β L i f) j * distWeight L B r j
            ≤ ∑ j ∈ T.erase i,
                (linkOsc f j * distWeight L B r j +
                  ((|β| * (sharedPlaqCount L i j : ℝ)) * distWeight L B r j) * linkOsc f i) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
              have hosc := linkOsc_condExpectLink_ne β L hij hf
              have hmul := mul_le_mul_of_nonneg_right hosc (distWeight_pos L B hr0 j).le
              linarith
        _ = (∑ j ∈ T.erase i, linkOsc f j * distWeight L B r j) +
              (∑ j ∈ T.erase i,
                (|β| * (sharedPlaqCount L i j : ℝ)) * distWeight L B r j) * linkOsc f i := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ ≤ (∑ j ∈ T.erase i, linkOsc f j * distWeight L B r j) +
              ((ρ / r) * distWeight L B r i) * linkOsc f i :=
              add_le_add le_rfl
                (mul_le_mul_of_nonneg_right
                  (sum_sharedPlaq_distWeight_le β L B hr0 hr1 (hρ i) (T.erase i) hT_sub)
                  (linkOsc_nonneg hf i))
        _ = (∑ j ∈ T.erase i, linkOsc f j * distWeight L B r j) +
              (ρ / r) * (linkOsc f i * distWeight L B r i) := by ring
    rw [hT_eq, hT_er] at hih
    rw [hT_er] at hT_bd
    linarith

/-- **One-Sweep Contraction & Drop Estimate (`weightedOsc_sweepOff_step`):**
    for every continuous `h` and `h' := sweepOff β L B h`, with
    `drop := sweepDrop β L B r (Finset.univ.filter (· ∉ B)).toList h`:
    1. `weightedOsc L B r h' + (1 - ρ / r) * drop ≤ weightedOsc L B r h`, and
    2. `∑ i ∈ Finset.univ.filter (· ∉ B), linkOsc h' i * distWeight L B r i ≤ (ρ / r) * drop`. -/
theorem weightedOsc_sweepOff_step (β : ℝ) (L : FiniteLattice) (B : Finset (Fin L.E))
    {ρ r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hρ : ∀ i : Fin L.E, |β| * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    {h : GaugeConfig L.E → ℝ} (hh : Continuous h) :
    weightedOsc L B r (sweepOff β L B h) +
        (1 - ρ / r) * sweepDrop β L B r (Finset.univ.filter (fun i => i ∉ B)).toList h ≤
      weightedOsc L B r h ∧
    ∑ i ∈ Finset.univ.filter (fun i => i ∉ B),
        linkOsc (sweepOff β L B h) i * distWeight L B r i ≤
      (ρ / r) * sweepDrop β L B r (Finset.univ.filter (fun i => i ∉ B)).toList h := by
  constructor
  · exact weightedOsc_sweepList_le β L B hr0 hr1 hρ _ hh
  · have hsub := subset_weightedOsc_sweepList_le β L B hr0 hr1 hρ
      (Finset.univ.filter (fun i => i ∉ B)).toList
      (Finset.univ.filter (fun i => i ∉ B)) hh
    have hempty :
        (Finset.univ.filter (fun i => i ∉ B)).filter
            (fun j => j ∉ (Finset.univ.filter (fun i => i ∉ B)).toList) = ∅ := by
      ext j
      simp
    rw [hempty] at hsub
    simpa [sweepOff] using hsub

/-- **Telescoping to Zero Off `B` (`exists_iter_offB_osc_lt`):**
    under `0 ≤ ρ < r < 1`, for every continuous `f` and every `ε > 0`, there exists `n : ℕ`
    such that the off-`B` single-link oscillation sum of `(sweepOff β L B)^[n] f` is `< ε`,
    while its total distance-weighted oscillation stays `≤ weightedOsc L B r f`. -/
theorem exists_iter_offB_osc_lt (β : ℝ) (L : FiniteLattice) (B : Finset (Fin L.E))
    {ρ r : ℝ} (hρ_nn : 0 ≤ ρ) (hρr : ρ < r) (hr1 : r ≤ 1)
    (hρ : ∀ i : Fin L.E, |β| * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ,
      (∑ i ∈ Finset.univ.filter (fun i => i ∉ B),
          linkOsc ((sweepOff β L B)^[n] f) i) < ε ∧
      weightedOsc L B r ((sweepOff β L B)^[n] f) ≤ weightedOsc L B r f := by
  have hr0 : 0 < r := lt_of_le_of_lt hρ_nn hρr
  have hα_lt : ρ / r < 1 := (div_lt_one hr0).mpr hρr
  have h1α_pos : 0 < 1 - ρ / r := sub_pos.mpr hα_lt
  set ls : List (Fin L.E) := (Finset.univ.filter (fun i => i ∉ B)).toList
  let h : ℕ → GaugeConfig L.E → ℝ := fun k => (sweepOff β L B)^[k] f
  let d : ℕ → ℝ := fun k => sweepDrop β L B r ls (h k)
  have hh_cont : ∀ k, Continuous (h k) := fun k => sweepOff_iter_continuous β L B hf k
  have hd_nn : ∀ k, 0 ≤ d k := fun k => sweepDrop_nonneg β L B hr0 ls (hh_cont k)
  have htel : ∀ N : ℕ,
      weightedOsc L B r (h N) + (1 - ρ / r) * (∑ k ∈ Finset.range N, d k) ≤
        weightedOsc L B r f := by
    intro N
    induction N with
    | zero => simp [h]
    | succ N ih =>
      have hstep := (weightedOsc_sweepOff_step β L B hr0 hr1 hρ (hh_cont N)).1
      have hsucc : h (N + 1) = sweepOff β L B (h N) := Function.iterate_succ_apply' ..
      rw [hsucc, Finset.sum_range_succ, mul_add]
      linarith
  have hmon : ∀ N : ℕ, weightedOsc L B r (h N) ≤ weightedOsc L B r f := by
    intro N
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, d k := Finset.sum_nonneg fun k _ => hd_nn k
    have h1 := htel N
    nlinarith
  set wmin : ℝ := r ^ (L.E + 1)
  have hwmin_pos : 0 < wmin := pow_pos hr0 _
  set δ : ℝ := wmin * ε
  have hδ_pos : 0 < δ := mul_pos hwmin_pos hε
  -- Find `k : ℕ` with `d k < δ` (otherwise the partial sums exceed `weightedOsc f / (1 - ρ/r)`).
  have hex_k : ∃ k : ℕ, d k < δ := by
    by_contra hno
    have hge : ∀ k : ℕ, δ ≤ d k := fun k => le_of_not_gt fun hk => hno ⟨k, hk⟩
    obtain ⟨N, hN⟩ := exists_nat_gt ((weightedOsc L B r f / (1 - ρ / r)) / δ)
    have hsum_ge : (N : ℝ) * δ ≤ ∑ k ∈ Finset.range N, d k := by
      calc
        (N : ℝ) * δ = ∑ _k ∈ Finset.range N, δ := by simp
        _ ≤ ∑ k ∈ Finset.range N, d k := Finset.sum_le_sum fun k _ => hge k
    have hsum_le : ∑ k ∈ Finset.range N, d k ≤ weightedOsc L B r f / (1 - ρ / r) := by
      rw [le_div_iff₀' h1α_pos]
      have h1 := htel N
      have h2 := weightedOsc_nonneg L B hr0 (hh_cont N)
      linarith
    have hN_mul : weightedOsc L B r f / (1 - ρ / r) < (N : ℝ) * δ :=
      (div_lt_iff₀ hδ_pos).mp hN
    linarith
  obtain ⟨k, hk⟩ := hex_k
  refine ⟨k + 1, ?_, hmon (k + 1)⟩
  have hsucc : h (k + 1) = sweepOff β L B (h k) := Function.iterate_succ_apply' ..
  have hstep2 := (weightedOsc_sweepOff_step β L B hr0 hr1 hρ (hh_cont k)).2
  have hw_le :
      wmin * (∑ i ∈ Finset.univ.filter (fun i => i ∉ B), linkOsc (h (k + 1)) i) ≤
        ∑ i ∈ Finset.univ.filter (fun i => i ∉ B),
          linkOsc (h (k + 1)) i * distWeight L B r i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hdist_le : plaqSetDist L i B ≤ L.E + 1 := plaqSetDist_le_edges_succ L i B
    have hw_ge : wmin ≤ distWeight L B r i :=
      pow_le_pow_of_le_one hr0.le hr1 hdist_le
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hw_ge (linkOsc_nonneg (hh_cont (k + 1)) i)
  have hbound :
      wmin * (∑ i ∈ Finset.univ.filter (fun i => i ∉ B), linkOsc (h (k + 1)) i) < wmin * ε := by
    have hα_le : (ρ / r) * d k ≤ 1 * d k :=
      mul_le_mul_of_nonneg_right hα_lt.le (hd_nn k)
    rw [← hsucc] at hstep2
    dsimp [d, δ] at hk hα_le hstep2
    linarith
  exact lt_of_mul_lt_mul_left hbound hwmin_pos.le

-- ============================================================================
-- Section 4: Completely Unconditional Exponential Covariance Decay Theorems
-- ============================================================================

/-- **Unconditional Exponential Covariance Decay at Any Decay Base `r ∈ (ρ, 1]`:**
    ZERO global mixing, oscillation, variance, or energy hypotheses. -/
theorem wilson_unconditional_covariance_exp_decay_of_r
    (β : ℝ) (L : FiniteLattice) (A B : Finset (Fin L.E))
    {ρ r : ℝ} (hρ_nn : 0 ≤ ρ) (hρr : ρ < r) (hr1 : r ≤ 1)
    (hρ : ∀ i : Fin L.E, |β| * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    {F G : GaugeConfig L.E → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hF_supp : ∀ j, j ∉ A → linkOsc F j = 0)
    (hG_supp : ∀ i, i ∉ B → ∀ U u, G (Function.update U i u) = G U) :
    |wilsonCovCan β L F G| ≤
      (1 / 4) * globalOsc G * (∑ j ∈ A, linkOsc F j) * r ^ (plaqBlockDist L A B) := by
  have hr0 : 0 < r := lt_of_le_of_lt hρ_nn hρr
  have hG_nn : 0 ≤ globalOsc G := globalOsc_nonneg hG
  have hF_weighted :
      weightedOsc L B r F ≤ (∑ j ∈ A, linkOsc F j) * r ^ (plaqBlockDist L A B) := by
    unfold weightedOsc
    have hrestrict :
        ∑ j : Fin L.E, linkOsc F j * distWeight L B r j =
          ∑ j ∈ A, linkOsc F j * distWeight L B r j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ A) fun j _ hjA => ?_
      rw [hF_supp j hjA, zero_mul]
    rw [hrestrict, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hjA => ?_
    have hdist : plaqBlockDist L A B ≤ plaqSetDist L j B :=
      plaqBlockDist_le_plaqSetDist L A B hjA
    have hpow : distWeight L B r j ≤ r ^ (plaqBlockDist L A B) :=
      pow_le_pow_of_le_one hr0.le hr1 hdist
    exact mul_le_mul_of_nonneg_left hpow (linkOsc_nonneg hF j)
  by_cases hG0 : globalOsc G = 0
  · have hcov := abs_wilsonCovCan_le_quarter_osc β L hF hG
    rw [hG0, mul_zero] at hcov ⊢
    simpa using hcov
  · have hG_pos : 0 < globalOsc G := lt_of_le_of_ne hG_nn (Ne.symm hG0)
    refine le_of_forall_pos_le_add fun η hη => ?_
    set ε : ℝ := 4 * η / globalOsc G
    have hε : 0 < ε := by positivity
    obtain ⟨n, hoff, hmon⟩ := exists_iter_offB_osc_lt β L B hρ_nn hρr hr1 hρ hF hε
    set H : GaugeConfig L.E → ℝ := (sweepOff β L B)^[n] F
    have hH_cont : Continuous H := sweepOff_iter_continuous β L B hF n
    have hcov_eq : wilsonCovCan β L F G = wilsonCovCan β L H G :=
      (wilsonCovCan_sweepOff_iter β L B hF hG hG_supp n).symm
    have hpop := abs_wilsonCovCan_le_quarter_osc β L hH_cont hG
    have hosc_sum := globalOsc_le_sum_linkOsc hH_cont
    have hsplit :
        ∑ j : Fin L.E, linkOsc H j =
          (∑ j ∈ B, linkOsc H j) +
            ∑ j ∈ Finset.univ.filter (fun j => j ∉ B), linkOsc H j := by
      have h := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin L.E)))
        (p := fun j => j ∈ B) (f := fun j => linkOsc H j)).symm
      have hB : Finset.univ.filter (fun j : Fin L.E => j ∈ B) = B := by
        ext j; simp
      rw [hB] at h
      exact h
    have honB : ∑ j ∈ B, linkOsc H j ≤ weightedOsc L B r H := by
      have heq : ∑ j ∈ B, linkOsc H j = ∑ j ∈ B, linkOsc H j * distWeight L B r j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [distWeight_eq_one_of_mem L r hj, mul_one]
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun j _ _ =>
        mul_nonneg (linkOsc_nonneg hH_cont j) (distWeight_pos L B hr0 j).le
    have hosc_H :
        globalOsc H ≤ (∑ j ∈ A, linkOsc F j) * r ^ (plaqBlockDist L A B) + ε := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right hosc_H hG_pos.le
    have hq_eps : (1 / 4) * ε * globalOsc G = η := by
      dsimp [ε]
      field_simp [hG_pos.ne']
    rw [hcov_eq]
    linarith

/-- Helper: `Real.exp (-Real.log (1 / ρ) * (d : ℝ)) = ρ ^ d` for `0 < ρ`. -/
private lemma exp_neg_log_inv_mul_nat {ρ : ℝ} (hρ : 0 < ρ) (d : ℕ) :
    Real.exp (-Real.log (1 / ρ) * (d : ℝ)) = ρ ^ d := by
  rw [one_div, Real.log_inv, neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hρ]

/-- **KEYSTONE THEOREM — Completely Unconditional Exponential Covariance Decay on Any
    Finite Lattice `L` Under Dobrushin Row Bound `0 < ρ < 1`:**
    passing `r ↓ ρ`, with strictly positive decay rate `m = Real.log (1 / ρ) > 0`:
    `|wilsonCovCan β L F G| ≤ (1 / 4) * globalOsc G * (∑ j ∈ A, linkOsc F j) * exp(-m * plaqBlockDist L A B)`. -/
theorem wilson_unconditional_covariance_exp_decay
    (β : ℝ) (L : FiniteLattice) (A B : Finset (Fin L.E))
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (hρ : ∀ i : Fin L.E, |β| * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    {F G : GaugeConfig L.E → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hF_supp : ∀ j, j ∉ A → linkOsc F j = 0)
    (hG_supp : ∀ i, i ∉ B → ∀ U u, G (Function.update U i u) = G U) :
    0 < Real.log (1 / ρ) ∧
      |wilsonCovCan β L F G| ≤
        (1 / 4) * globalOsc G * (∑ j ∈ A, linkOsc F j) *
          Real.exp (-Real.log (1 / ρ) * (plaqBlockDist L A B : ℝ)) := by
  constructor
  · exact Real.log_pos ((one_lt_div hρ_pos).mpr hρ_lt)
  · rw [exp_neg_log_inv_mul_nat hρ_pos]
    set C : ℝ := (1 / 4) * globalOsc G * (∑ j ∈ A, linkOsc F j)
    set d : ℕ := plaqBlockDist L A B
    let seq : ℕ → ℝ := fun n => ρ + (1 - ρ) / ((n : ℝ) + 2)
    have hseq_gt : ∀ n : ℕ, ρ < seq n := by
      intro n
      have hpos : 0 < (1 - ρ) / ((n : ℝ) + 2) := by
        have h1 : 0 < 1 - ρ := sub_pos.mpr hρ_lt
        have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        exact div_pos h1 h2
      dsimp [seq]
      linarith
    have hseq_le : ∀ n : ℕ, seq n ≤ 1 := by
      intro n
      have h1 : 0 < 1 - ρ := sub_pos.mpr hρ_lt
      have h2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : (1 - ρ) / ((n : ℝ) + 2) ≤ 1 - ρ := div_le_self h1.le h2
      dsimp [seq]
      linarith
    have hbound_n : ∀ n : ℕ, |wilsonCovCan β L F G| ≤ C * (seq n) ^ d := fun n =>
      wilson_unconditional_covariance_exp_decay_of_r β L A B
        hρ_pos.le (hseq_gt n) (hseq_le n) hρ hF hG hF_supp hG_supp
    have htend_inv : Filter.Tendsto (fun n : ℕ => (1 - ρ) / ((n : ℝ) + 2))
        Filter.atTop (nhds 0) := by
      have hadd : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hadd
    have htend_seq : Filter.Tendsto seq Filter.atTop (nhds ρ) := by
      simpa [seq] using tendsto_const_nhds.add htend_inv
    have htend_rhs : Filter.Tendsto (fun n : ℕ => C * (seq n) ^ d)
        Filter.atTop (nhds (C * ρ ^ d)) :=
      tendsto_const_nhds.mul (htend_seq.pow d)
    exact ge_of_tendsto htend_rhs (Filter.Eventually.of_forall hbound_n)

/-- **CONCRETE 4D PERIODIC HYPERCUBIC TORUS KEYSTONE THEOREM:**
    For ALL lattice sizes `N ≥ 3`, ALL couplings `β` with `0 < |β|` and `18 * |β| < 1`,
    and ALL continuous observables `F, G : GaugeConfig (torus4D N hN).E → ℝ` supported on `A, B`:
    - strictly positive volume-uniform decay rate `m(β) = log(1 / (18 * |β|)) > 0`, AND
    - `|wilsonCovCan β (torus4D N hN) F G| ≤ (1 / 4) * globalOsc G * (∑ j ∈ A, linkOsc F j) * exp(-m(β) * plaqBlockDist (torus4D N hN) A B)`.
    ZERO global mixing hypotheses; strictly uniform in 4D lattice volume `N`. -/
theorem wilson_4d_torus_unconditional_covariance_exp_decay
    (N : ℕ) (hN : 3 ≤ N) (β : ℝ) (hβ_pos : 0 < |β|) (hβ_lt : 18 * |β| < 1)
    (A B : Finset (Fin (torus4D N hN).E))
    {F G : GaugeConfig (torus4D N hN).E → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hF_supp : ∀ j, j ∉ A → linkOsc F j = 0)
    (hG_supp : ∀ i, i ∉ B → ∀ U u, G (Function.update U i u) = G U) :
    0 < Real.log (1 / (18 * |β|)) ∧
      |wilsonCovCan β (torus4D N hN) F G| ≤
        (1 / 4) * globalOsc G * (∑ j ∈ A, linkOsc F j) *
          Real.exp (-Real.log (1 / (18 * |β|)) *
            (plaqBlockDist (torus4D N hN) A B : ℝ)) := by
  have hρ_pos : 0 < 18 * |β| := by positivity
  have hρ_row : ∀ i : Fin (torus4D N hN).E,
      |β| * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount (torus4D N hN) i j : ℝ)) ≤
        18 * |β| := by
    intro i
    have hnat : ∑ j ∈ Finset.univ.erase i, sharedPlaqCount (torus4D N hN) i j ≤ 18 :=
      torus4D_sum_sharedPlaqCount_le_18 N hN i
    have hreal :
        ∑ j ∈ Finset.univ.erase i, (sharedPlaqCount (torus4D N hN) i j : ℝ) ≤ (18 : ℝ) := by
      exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_left hreal (abs_nonneg β)
    linarith
  exact wilson_unconditional_covariance_exp_decay β (torus4D N hN) A B
    hρ_pos hβ_lt hρ_row hF hG hF_supp hG_supp

end

end MathIR.YM.SU2WilsonUnconditionalCovarianceDecay

#print axioms MathIR.YM.SU2WilsonUnconditionalCovarianceDecay.globalOsc_le_sum_linkOsc
#print axioms MathIR.YM.SU2WilsonUnconditionalCovarianceDecay.abs_wilsonCovCan_le_quarter_osc
#print axioms MathIR.YM.SU2WilsonUnconditionalCovarianceDecay.weightedOsc_condExpectLink_le
#print axioms MathIR.YM.SU2WilsonUnconditionalCovarianceDecay.wilsonCovCan_sweepOff_iter
#print axioms MathIR.YM.SU2WilsonUnconditionalCovarianceDecay.weightedOsc_sweepOff_step
#print axioms MathIR.YM.SU2WilsonUnconditionalCovarianceDecay.exists_iter_offB_osc_lt
#print axioms MathIR.YM.SU2WilsonUnconditionalCovarianceDecay.wilson_unconditional_covariance_exp_decay_of_r
#print axioms MathIR.YM.SU2WilsonUnconditionalCovarianceDecay.wilson_unconditional_covariance_exp_decay
#print axioms MathIR.YM.SU2WilsonUnconditionalCovarianceDecay.wilson_4d_torus_unconditional_covariance_exp_decay
