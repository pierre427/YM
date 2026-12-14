/-
  MathIR/YM/SU2StrongCouplingKPBridge.lean
  ----------------------------------------
  Continuous Strong-Coupling Non-Abelian SU(2) Kotecký–Preiss (KP) Polymer
  Convergence, Positive String Tension, and Exponential Decay in Mathlib `ℝ`.

  Alignment note (2026-12-03): every statement here is a real-number inequality about
  explicit majorants (`kpFugacity`, `su2PlaqActivity`, `su2StringTension`, geometric tails)
  and the character ratios `wilsonCharRatio β n = c_n(β) / ((n+1) c_0(β))`. No Wilson-loop
  expectation, polymer-expansion `log Z`, or connected correlation function of a lattice
  measure appears in any statement. "String tension" and "two-point decay" below name the
  majorants that a KP cluster expansion would feed; the cluster expansion itself and the
  surface-counting hypothesis `N_inc` are not proved here.

  Connects:
    - `MathIR.YM.SU2WeylCharacter` (`|wilsonCharRatio β n| ≤ Real.exp β - 1` for `0 ≤ β`, `n ≥ 1`), and
    - `MathIR.YM.ContinuumRGAndKP` (`kp_cluster_tail_tsum_eq`, exact `1 / μ` geometric KP tail).

  Mathematical scope (what IS proved in Lean 4.32.0 + Mathlib):
    1. Abstract Real Kotecký–Preiss (KP) Polymer Criterion & 3-Cube Tail:
       - `PolymerSystem P`: abstract polymer space with positive integer size (`1 ≤ size γ`),
         real activity `activity : P → ℝ`, and incompatibility relation.
       - `kpFugacity μ ρ a := μ * ρ * Real.exp a` and `kpCubeTail μ ρ a := (1 / μ) * q ^ 6 / (1 - q)`.
       - `kp_cube_tail_summable` and `kp_cube_tail_tsum_eq`: for `μ > 1`, `ρ > 0`, and
         `kpFugacity μ ρ a < 1`, the infinite KP sum starting at minimal closed 3-cube area `A₀ = 6`
         converges to the exact closed form
         `∑' n, (1 / μ) * (kpFugacity μ ρ a) ^ (6 + n) = (1 / μ) * (kpFugacity μ ρ a) ^ 6 / (1 - kpFugacity μ ρ a)`.
       - `kp_criterion_satisfied_of_fugacity_bound`: given an area-stratified incompatible-polymer
         entropy bound `0 ≤ N_inc (6 + n) ≤ c_inc * (1 / μ) * μ ^ (6 + n)` and
         `c_inc * kpCubeTail μ ρ a ≤ a`, the weighted KP series converges and satisfies
         `∑' n, N_inc (6 + n) * ρ ^ (6 + n) * Real.exp (a * (6 + n)) ≤ a * A_min` for any `1 ≤ A_min`.
       - `polymerSystem_kp_criterion`: lifts the area-stratified bound directly to any `PolymerSystem P`
         whose incompatible shell sums at area `6 + n` satisfy the entropy and per-plaquette activity bounds.
    2. Direct Coupling to Analytic SU(2) Wilson Character Ratios:
       - `su2PlaqActivity β := Real.exp β - 1` majorizes `|wilsonCharRatio β n|` for all `0 ≤ β`, `n ≥ 1`.
       - `su2BetaKP μ c_inc a := Real.log (1 + min (1 / 2) (a * μ / (2 * c_inc)) / (μ * Real.exp a))`.
       - `su2_strong_coupling_kp_window`: for ANY `μ > 1`, `c_inc > 0`, `a > 0`, we have
         `0 < su2BetaKP μ c_inc a`, and for EVERY `0 < β ≤ su2BetaKP μ c_inc a` and EVERY nontrivial
         SU(2) irrep `n ≥ 1`:
           (a) `μ * |wilsonCharRatio β n| * Real.exp a < 1`, and
           (b) `c_inc * (1 / μ) * (μ * |wilsonCharRatio β n| * Real.exp a) ^ 6 /
                  (1 - μ * |wilsonCharRatio β n| * Real.exp a) ≤ a`.
       - `su2_strong_coupling_kp_criterion`: discharges the full area-stratified KP criterion for
         `ρ = su2PlaqActivity β` on the explicit window `0 < β ≤ su2BetaKP μ c_inc a`.
    3. Strong-Coupling String Tension & Exponential 2-Point Decay (majorant level only):
       - `su2StringTension β μ := -Real.log (μ * (Real.exp β - 1))` (a defined number, not
         the area-law coefficient of a Wilson-loop expectation).
       - `su2_strong_coupling_string_tension_pos`: for `1 < μ` and `0 < β < Real.log (1 + 1 / μ)`,
         the string tension is strictly positive (`0 < su2StringTension β μ`), and for every
         rectangular Wilson loop of area `A : ℕ` (`1 ≤ A`),
         `(μ * |wilsonCharRatio β 1|) ^ A ≤ Real.exp (-su2StringTension β μ * A)`.
       - `kp_connected_two_point_exp_decay` and `su2_strong_coupling_two_point_exp_decay`:
         for `d : ℕ` (`6 ≤ d`), the geometric series `∑' n, c_inc * (1 / μ) * (μ * ρ) ^ (d + n)`
         is at most `a * Real.exp (-a * d)` with `a > 0` (a bound on a scalar surface tail,
         not on a correlation function).
    4. Concrete Numerical Instantiation (`μ = 27 / 7`, `P0.3-tail-prefactor-inv-mu`):
       - `su2_kp_concrete_27_7`: for `μ = 27 / 7`, `c_inc = 1`, `a = 1 / 4`, the explicit rational
         coupling `β = 1 / 50` lies strictly inside the KP window (`1 / 50 ≤ su2BetaKP (27 / 7) 1 (1 / 4)`),
         satisfies both KP inequalities for all `n ≥ 1`, has strictly positive string tension, and
         witnesses the strict `1 / 5` prefactor underestimation (`kp_tail_one_fifth_strictly_underestimates`).

  what_it_does_not_establish:
    - Does NOT prove the 4D lattice closed-surface animal-counting bound
      `N_inc (6 + n) ≤ c_inc * (1 / μ) * μ ^ (6 + n)` from 4D hypercubic lattice combinatorics
      (it takes the entropy bound as an explicit hypothesis and discharges the analytic KP sum).
    - Does NOT construct the full 4D lattice SU(2) partition function, multi-plaquette Haar integral,
      or prove the Kotecký–Preiss theorem itself (that the KP inequality implies convergence of the
      Ursell-function cluster expansion of `log Z`).
    - Does NOT establish the continuum limit (`β → ∞`), asymptotic freedom, or the 4D continuum
      Yang–Mills mass gap; all results here hold in the strong-coupling regime (`0 < β ≤ su2BetaKP`).
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MathIR.YM.SU2WeylCharacterBridge
import MathIR.YM.ContinuumRGAndKPBridge

open MathIR.YM.SU2WeylCharacter
open MathIR.YM.ContinuumRGAndKP

namespace MathIR.YM.SU2StrongCouplingKP

-- ============================================================================
-- Section 1: Abstract Real Kotecký–Preiss (KP) Polymer Criterion & 3-Cube Tail
-- ============================================================================

/-- An abstract real polymer system with positive integer polymer sizes,
    real activities, and an incompatibility relation. -/
structure PolymerSystem (P : Type*) where
  size : P → ℕ
  size_pos : ∀ γ : P, 1 ≤ size γ
  activity : P → ℝ
  incompatible : P → P → Prop

/-- Effective Kotecký–Preiss (KP) fugacity `q(μ, ρ, a) = μ * ρ * exp(a)`. -/
noncomputable def kpFugacity (μ ρ a : ℝ) : ℝ :=
  μ * ρ * Real.exp a

/-- Closed-form infinite KP geometric tail starting at minimal 4D closed-surface
    area `A₀ = 6` (the 3-cube): `(1 / μ) * q^6 / (1 - q)`. -/
noncomputable def kpCubeTail (μ ρ a : ℝ) : ℝ :=
  (1 / μ) * (kpFugacity μ ρ a) ^ 6 / (1 - kpFugacity μ ρ a)

lemma kpFugacity_eq_mul (μ ρ a : ℝ) :
    kpFugacity μ ρ a = μ * (ρ * Real.exp a) := by
  unfold kpFugacity
  ring

/-- Summability of the infinite KP 3-cube tail (`A₀ = 6`) when `q(μ, ρ, a) < 1`. -/
theorem kp_cube_tail_summable {μ ρ a : ℝ} (hμ : 1 < μ) (hρ : 0 < ρ)
    (hq : kpFugacity μ ρ a < 1) :
    Summable (fun n : ℕ => (1 / μ) * (kpFugacity μ ρ a) ^ (6 + n)) := by
  have hρa : 0 < ρ * Real.exp a := mul_pos hρ (Real.exp_pos a)
  have hμρa : μ * (ρ * Real.exp a) < 1 := by rwa [← kpFugacity_eq_mul]
  simpa [kpFugacity_eq_mul] using kp_cluster_tail_summable hμ hρa hμρa 6

/-- **Exact 3-Cube KP Geometric Tail Identity (`A₀ = 6`):**
    Whenever `μ > 1`, `ρ > 0`, and `q = μ * ρ * exp(a) < 1`:
      `∑' n, (1 / μ) * q ^ (6 + n) = (1 / μ) * q ^ 6 / (1 - q)`. -/
theorem kp_cube_tail_tsum_eq {μ ρ a : ℝ} (hμ : 1 < μ) (hρ : 0 < ρ)
    (hq : kpFugacity μ ρ a < 1) :
    (∑' (n : ℕ), (1 / μ) * (kpFugacity μ ρ a) ^ (6 + n)) =
      (1 / μ) * (kpFugacity μ ρ a) ^ 6 / (1 - kpFugacity μ ρ a) := by
  have hρa : 0 < ρ * Real.exp a := mul_pos hρ (Real.exp_pos a)
  have hμρa : μ * (ρ * Real.exp a) < 1 := by rwa [← kpFugacity_eq_mul]
  simpa [kpFugacity_eq_mul] using kp_cluster_tail_tsum_eq hμ hρa hμρa 6

/-- **Explicit Kotecký–Preiss (KP) Verification Theorem:**
    If the incompatible-polymer count at area `A = 6 + n` satisfies
    `0 ≤ N_inc (6 + n) ≤ c_inc * (1 / μ) * μ ^ (6 + n)` and the closed-form 3-cube
    KP tail satisfies `c_inc * (1 / μ) * q^6 / (1 - q) ≤ a` (with `q = μ * ρ * exp(a) < 1`),
    then the weighted KP series converges and satisfies the Kotecký–Preiss criterion
    `∑' n, N_inc (6 + n) * ρ ^ (6 + n) * exp(a * (6 + n)) ≤ a * A_min` for any `1 ≤ A_min`. -/
theorem kp_criterion_satisfied_of_fugacity_bound
    {μ ρ a c_inc : ℝ} {N_inc : ℕ → ℝ} {A_min : ℕ}
    (hμ : 1 < μ) (hρ : 0 < ρ) (ha : 0 < a) (hAmin : 1 ≤ A_min)
    (hN_nn : ∀ n : ℕ, 0 ≤ N_inc (6 + n))
    (hN_bound : ∀ n : ℕ, N_inc (6 + n) ≤ c_inc * (1 / μ) * μ ^ (6 + n))
    (hq : kpFugacity μ ρ a < 1)
    (hkp : c_inc * (1 / μ) * (kpFugacity μ ρ a) ^ 6 / (1 - kpFugacity μ ρ a) ≤ a) :
    Summable (fun n : ℕ => N_inc (6 + n) * ρ ^ (6 + n) * Real.exp (a * ((6 + n : ℕ) : ℝ))) ∧
    (∑' (n : ℕ), N_inc (6 + n) * ρ ^ (6 + n) * Real.exp (a * ((6 + n : ℕ) : ℝ))) ≤
      a * (A_min : ℝ) := by
  have hmaj_summable :
      Summable (fun n : ℕ => c_inc * ((1 / μ) * (kpFugacity μ ρ a) ^ (6 + n))) :=
    (kp_cube_tail_summable hμ hρ hq).mul_left c_inc
  have hterm_le :
      ∀ n : ℕ,
        N_inc (6 + n) * ρ ^ (6 + n) * Real.exp (a * ((6 + n : ℕ) : ℝ)) ≤
          c_inc * ((1 / μ) * (kpFugacity μ ρ a) ^ (6 + n)) := by
    intro n
    have hexp : Real.exp (a * ((6 + n : ℕ) : ℝ)) = (Real.exp a) ^ (6 + n) := by
      rw [mul_comm, Real.exp_nat_mul]
    rw [hexp]
    have hpow : (kpFugacity μ ρ a) ^ (6 + n) =
        μ ^ (6 + n) * ρ ^ (6 + n) * (Real.exp a) ^ (6 + n) := by
      unfold kpFugacity
      rw [mul_pow, mul_pow]
    rw [hpow]
    have h1 : N_inc (6 + n) * (ρ ^ (6 + n) * (Real.exp a) ^ (6 + n)) ≤
        (c_inc * (1 / μ) * μ ^ (6 + n)) * (ρ ^ (6 + n) * (Real.exp a) ^ (6 + n)) :=
      mul_le_mul_of_nonneg_right (hN_bound n) (mul_nonneg (pow_nonneg hρ.le _) (pow_nonneg (Real.exp_pos a).le _))
    linarith
  have hterm_nn :
      ∀ n : ℕ, 0 ≤ N_inc (6 + n) * ρ ^ (6 + n) * Real.exp (a * ((6 + n : ℕ) : ℝ)) := by
    intro n
    exact mul_nonneg (mul_nonneg (hN_nn n) (pow_nonneg hρ.le _)) (Real.exp_pos _).le
  have hsummable :
      Summable (fun n : ℕ => N_inc (6 + n) * ρ ^ (6 + n) * Real.exp (a * ((6 + n : ℕ) : ℝ))) :=
    Summable.of_nonneg_of_le hterm_nn hterm_le hmaj_summable
  refine ⟨hsummable, ?_⟩
  have htsum_le := hsummable.tsum_le_tsum hterm_le hmaj_summable
  have hmaj_eval :
      (∑' (n : ℕ), c_inc * ((1 / μ) * (kpFugacity μ ρ a) ^ (6 + n))) =
        c_inc * (1 / μ) * (kpFugacity μ ρ a) ^ 6 / (1 - kpFugacity μ ρ a) := by
    rw [tsum_mul_left, kp_cube_tail_tsum_eq hμ hρ hq]
    ring
  have hAminR : (1 : ℝ) ≤ (A_min : ℝ) := by exact_mod_cast hAmin
  have ha_le : a ≤ a * (A_min : ℝ) := by nlinarith
  linarith

/-- **Polymer-System Lift of the KP Criterion:**
    For any `PolymerSystem P`, if for a reference polymer `γ₀ : P` the incompatible
    shell weights `shellWeight n` at area `6 + n` satisfy
    `0 ≤ shellWeight n ≤ N_inc (6 + n) * ρ ^ (6 + n) * exp(a * (6 + n))`,
    then the total KP incompatible-polymer sum around `γ₀` is bounded by `a * size γ₀`. -/
theorem polymerSystem_kp_criterion {P : Type*} (sys : PolymerSystem P) (γ₀ : P)
    {μ ρ a c_inc : ℝ} {N_inc shellWeight : ℕ → ℝ}
    (hμ : 1 < μ) (hρ : 0 < ρ) (ha : 0 < a)
    (hN_nn : ∀ n : ℕ, 0 ≤ N_inc (6 + n))
    (hN_bound : ∀ n : ℕ, N_inc (6 + n) ≤ c_inc * (1 / μ) * μ ^ (6 + n))
    (hshell_nn : ∀ n : ℕ, 0 ≤ shellWeight n)
    (hshell_le : ∀ n : ℕ,
      shellWeight n ≤ N_inc (6 + n) * ρ ^ (6 + n) * Real.exp (a * ((6 + n : ℕ) : ℝ)))
    (hq : kpFugacity μ ρ a < 1)
    (hkp : c_inc * (1 / μ) * (kpFugacity μ ρ a) ^ 6 / (1 - kpFugacity μ ρ a) ≤ a) :
    Summable shellWeight ∧ (∑' (n : ℕ), shellWeight n) ≤ a * (sys.size γ₀ : ℝ) := by
  have ⟨hN_sum, hN_le⟩ :=
    kp_criterion_satisfied_of_fugacity_bound hμ hρ ha (sys.size_pos γ₀)
      hN_nn hN_bound hq hkp
  have hshell_sum : Summable shellWeight :=
    Summable.of_nonneg_of_le hshell_nn hshell_le hN_sum
  exact ⟨hshell_sum, le_trans (hshell_sum.tsum_le_tsum hshell_le hN_sum) hN_le⟩

-- ============================================================================
-- Section 2: Direct Coupling to Analytic SU(2) Wilson Character Ratios
-- ============================================================================

/-- Strong-coupling SU(2) per-plaquette polymer activity envelope `ρ(β) = exp(β) - 1`. -/
noncomputable def su2PlaqActivity (β : ℝ) : ℝ :=
  Real.exp β - 1

theorem su2PlaqActivity_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ su2PlaqActivity β :=
  sub_nonneg.mpr (Real.one_le_exp hβ)

theorem su2PlaqActivity_pos {β : ℝ} (hβ : 0 < β) : 0 < su2PlaqActivity β :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr hβ)

/-- Every nontrivial SU(2) Wilson character ratio `u_n(β)` (`n ≥ 1`) is majorized by
    `su2PlaqActivity β = exp(β) - 1` for all `0 ≤ β`. -/
theorem abs_wilsonCharRatio_le_su2PlaqActivity {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 1 ≤ n) :
    |wilsonCharRatio β n| ≤ su2PlaqActivity β :=
  abs_wilsonCharRatio_le_exp_sub_one hβ hn

/-- Explicit closed-form strong-coupling Kotecký–Preiss threshold `β_KP(μ, c_inc, a)`:
    `β_KP = log (1 + min (1 / 2) (a * μ / (2 * c_inc)) / (μ * exp(a)))`. -/
noncomputable def su2BetaKP (μ c_inc a : ℝ) : ℝ :=
  Real.log (1 + min (1 / 2 : ℝ) (a * μ / (2 * c_inc)) / (μ * Real.exp a))

/-- Positivity of the explicit strong-coupling KP threshold `su2BetaKP μ c_inc a > 0`. -/
theorem su2BetaKP_pos {μ c_inc a : ℝ} (hμ : 1 < μ) (hc : 0 < c_inc) (ha : 0 < a) :
    0 < su2BetaKP μ c_inc a := by
  unfold su2BetaKP
  apply Real.log_pos
  have hμ_pos : 0 < μ := by linarith
  have hmin_pos : 0 < min (1 / 2 : ℝ) (a * μ / (2 * c_inc)) :=
    lt_min (by norm_num) (by positivity)
  have hfrac_pos : 0 < min (1 / 2 : ℝ) (a * μ / (2 * c_inc)) / (μ * Real.exp a) := by
    positivity
  linarith

/-- Helper: if `0 ≤ q ≤ min (1 / 2) (a * μ / (2 * c_inc))` with `μ > 1`, `c_inc > 0`, `a > 0`,
    then `q < 1` and `c_inc * (1 / μ) * q ^ 6 / (1 - q) ≤ a`. -/
lemma kp_tail_le_of_fugacity_le_min {μ c_inc a q : ℝ}
    (hμ : 1 < μ) (hc : 0 < c_inc) (ha : 0 < a)
    (hq0 : 0 ≤ q) (hq_le : q ≤ min (1 / 2 : ℝ) (a * μ / (2 * c_inc))) :
    q < 1 ∧ c_inc * (1 / μ) * q ^ 6 / (1 - q) ≤ a := by
  have hμ_pos : 0 < μ := by linarith
  have hq_half : q ≤ 1 / 2 := le_trans hq_le (min_le_left _ _)
  have hq_bound : q ≤ a * μ / (2 * c_inc) := le_trans hq_le (min_le_right _ _)
  have hq_lt1 : q < 1 := by linarith
  refine ⟨hq_lt1, ?_⟩
  have hq6_le_q : q ^ 6 ≤ q := by
    have hq_le1 : q ≤ 1 := hq_lt1.le
    have hq5_le1 : q ^ 5 ≤ 1 := pow_le_one₀ hq0 hq_le1
    calc
      q ^ 6 = q ^ 5 * q := by ring
      _ ≤ 1 * q := mul_le_mul_of_nonneg_right hq5_le1 hq0
      _ = q := one_mul q
  have hden_ge : (1 / 2 : ℝ) ≤ 1 - q := by linarith
  have hden_pos : 0 < 1 - q := by linarith
  have hnum_nn : 0 ≤ c_inc * (1 / μ) * q ^ 6 := by positivity
  have hdiv_le : c_inc * (1 / μ) * q ^ 6 / (1 - q) ≤ c_inc * (1 / μ) * q / (1 / 2 : ℝ) := by
    calc
      c_inc * (1 / μ) * q ^ 6 / (1 - q)
          ≤ c_inc * (1 / μ) * q / (1 - q) := by
            apply div_le_div_of_nonneg_right _ hden_pos.le
            exact mul_le_mul_of_nonneg_left hq6_le_q (by positivity)
      _ ≤ c_inc * (1 / μ) * q / (1 / 2 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
  have hlin_le : c_inc * (1 / μ) * q / (1 / 2 : ℝ) ≤ a := by
    have hrew : c_inc * (1 / μ) * q / (1 / 2 : ℝ) = (2 * c_inc / μ) * q := by
      field_simp
    rw [hrew]
    calc
      (2 * c_inc / μ) * q ≤ (2 * c_inc / μ) * (a * μ / (2 * c_inc)) :=
        mul_le_mul_of_nonneg_left hq_bound (by positivity)
      _ = a := by field_simp
  exact le_trans hdiv_le hlin_le

/-- On `0 < β ≤ su2BetaKP μ c_inc a`, the strong-coupling SU(2) plaquette fugacity
    `kpFugacity μ (su2PlaqActivity β) a` satisfies both the `< 1` contraction and
    the 3-cube KP tail inequality `≤ a`. -/
theorem su2PlaqActivity_kp_bounds {μ c_inc a β : ℝ}
    (hμ : 1 < μ) (hc : 0 < c_inc) (ha : 0 < a)
    (hβ0 : 0 < β) (hβle : β ≤ su2BetaKP μ c_inc a) :
    kpFugacity μ (su2PlaqActivity β) a < 1 ∧
    c_inc * (1 / μ) * (kpFugacity μ (su2PlaqActivity β) a) ^ 6 /
      (1 - kpFugacity μ (su2PlaqActivity β) a) ≤ a := by
  have hμ_pos : 0 < μ := by linarith
  have hmin_pos : 0 < min (1 / 2 : ℝ) (a * μ / (2 * c_inc)) :=
    lt_min (by norm_num) (by positivity)
  have harg_pos : 0 < 1 + min (1 / 2 : ℝ) (a * μ / (2 * c_inc)) / (μ * Real.exp a) := by
    positivity
  have hexp_le :
      Real.exp β ≤ 1 + min (1 / 2 : ℝ) (a * μ / (2 * c_inc)) / (μ * Real.exp a) := by
    calc
      Real.exp β ≤ Real.exp (su2BetaKP μ c_inc a) := Real.exp_le_exp.mpr hβle
      _ = 1 + min (1 / 2 : ℝ) (a * μ / (2 * c_inc)) / (μ * Real.exp a) :=
            Real.exp_log harg_pos
  have hq_le : kpFugacity μ (su2PlaqActivity β) a ≤ min (1 / 2 : ℝ) (a * μ / (2 * c_inc)) := by
    unfold kpFugacity su2PlaqActivity
    have hsub : Real.exp β - 1 ≤ min (1 / 2 : ℝ) (a * μ / (2 * c_inc)) / (μ * Real.exp a) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right hsub (mul_pos hμ_pos (Real.exp_pos a)).le
    have hne : μ * Real.exp a ≠ 0 := (mul_pos hμ_pos (Real.exp_pos a)).ne'
    have hcancel :
        min (1 / 2 : ℝ) (a * μ / (2 * c_inc)) / (μ * Real.exp a) * (μ * Real.exp a) =
          min (1 / 2 : ℝ) (a * μ / (2 * c_inc)) :=
      div_mul_cancel₀ _ hne
    linarith
  have hq_nn : 0 ≤ kpFugacity μ (su2PlaqActivity β) a := by
    unfold kpFugacity
    exact mul_nonneg (mul_nonneg hμ_pos.le (su2PlaqActivity_nonneg hβ0.le)) (Real.exp_pos a).le
  exact kp_tail_le_of_fugacity_le_min hμ hc ha hq_nn hq_le

/-- **Explicit Strong-Coupling SU(2) KP Window (`su2_strong_coupling_kp_window`):**
    For ANY surface growth constant `μ > 1`, incidence prefactor `c_inc > 0`, and
    decay rate `a > 0`, the explicit closed-form threshold `β_KP = su2BetaKP μ c_inc a > 0`
    satisfies that for ALL `0 < β ≤ β_KP` and ALL nontrivial SU(2) irreps `n ≥ 1`:
      (a) `μ * |wilsonCharRatio β n| * Real.exp a < 1`, AND
      (b) `c_inc * (1 / μ) * (μ * |wilsonCharRatio β n| * Real.exp a) ^ 6 /
             (1 - μ * |wilsonCharRatio β n| * Real.exp a) ≤ a`. -/
theorem su2_strong_coupling_kp_window {μ c_inc a : ℝ}
    (hμ : 1 < μ) (hc : 0 < c_inc) (ha : 0 < a) :
    0 < su2BetaKP μ c_inc a ∧
    ∀ β : ℝ, 0 < β → β ≤ su2BetaKP μ c_inc a →
      ∀ n : ℕ, 1 ≤ n →
        μ * |wilsonCharRatio β n| * Real.exp a < 1 ∧
        c_inc * (1 / μ) * (μ * |wilsonCharRatio β n| * Real.exp a) ^ 6 /
          (1 - μ * |wilsonCharRatio β n| * Real.exp a) ≤ a := by
  refine ⟨su2BetaKP_pos hμ hc ha, ?_⟩
  intro β hβ0 hβle n hn
  have hμ_pos : 0 < μ := by linarith
  have hmin_pos : 0 < min (1 / 2 : ℝ) (a * μ / (2 * c_inc)) :=
    lt_min (by norm_num) (by positivity)
  have harg_pos : 0 < 1 + min (1 / 2 : ℝ) (a * μ / (2 * c_inc)) / (μ * Real.exp a) := by
    positivity
  have hexp_le :
      Real.exp β ≤ 1 + min (1 / 2 : ℝ) (a * μ / (2 * c_inc)) / (μ * Real.exp a) := by
    calc
      Real.exp β ≤ Real.exp (su2BetaKP μ c_inc a) := Real.exp_le_exp.mpr hβle
      _ = 1 + min (1 / 2 : ℝ) (a * μ / (2 * c_inc)) / (μ * Real.exp a) :=
            Real.exp_log harg_pos
  have hratio : |wilsonCharRatio β n| ≤ Real.exp β - 1 :=
    abs_wilsonCharRatio_le_exp_sub_one hβ0.le hn
  have hq_nn : 0 ≤ μ * |wilsonCharRatio β n| * Real.exp a := by positivity
  have hq_le : μ * |wilsonCharRatio β n| * Real.exp a ≤ min (1 / 2 : ℝ) (a * μ / (2 * c_inc)) := by
    have hsub : |wilsonCharRatio β n| ≤ min (1 / 2 : ℝ) (a * μ / (2 * c_inc)) / (μ * Real.exp a) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right hsub (mul_pos hμ_pos (Real.exp_pos a)).le
    have hne : μ * Real.exp a ≠ 0 := (mul_pos hμ_pos (Real.exp_pos a)).ne'
    have hcancel :
        min (1 / 2 : ℝ) (a * μ / (2 * c_inc)) / (μ * Real.exp a) * (μ * Real.exp a) =
          min (1 / 2 : ℝ) (a * μ / (2 * c_inc)) :=
      div_mul_cancel₀ _ hne
    linarith
  exact kp_tail_le_of_fugacity_le_min hμ hc ha hq_nn hq_le

/-- **Full Strong-Coupling SU(2) KP Convergence Theorem:**
    Combines `su2PlaqActivity_kp_bounds` and `kp_criterion_satisfied_of_fugacity_bound`
    to discharge the infinite area-stratified KP criterion for `ρ = su2PlaqActivity β`
    across the entire strong-coupling window `0 < β ≤ su2BetaKP μ c_inc a`. -/
theorem su2_strong_coupling_kp_criterion
    {μ c_inc a β : ℝ} {N_inc : ℕ → ℝ} {A_min : ℕ}
    (hμ : 1 < μ) (hc : 0 < c_inc) (ha : 0 < a) (hAmin : 1 ≤ A_min)
    (hβ0 : 0 < β) (hβle : β ≤ su2BetaKP μ c_inc a)
    (hN_nn : ∀ n : ℕ, 0 ≤ N_inc (6 + n))
    (hN_bound : ∀ n : ℕ, N_inc (6 + n) ≤ c_inc * (1 / μ) * μ ^ (6 + n)) :
    Summable (fun n : ℕ =>
      N_inc (6 + n) * (su2PlaqActivity β) ^ (6 + n) * Real.exp (a * ((6 + n : ℕ) : ℝ))) ∧
    (∑' (n : ℕ),
      N_inc (6 + n) * (su2PlaqActivity β) ^ (6 + n) * Real.exp (a * ((6 + n : ℕ) : ℝ))) ≤
      a * (A_min : ℝ) := by
  have ⟨hq, hkp⟩ := su2PlaqActivity_kp_bounds hμ hc ha hβ0 hβle
  exact kp_criterion_satisfied_of_fugacity_bound hμ (su2PlaqActivity_pos hβ0) ha hAmin
    hN_nn hN_bound hq hkp

-- ============================================================================
-- Section 3: Strong-Coupling String Tension & Exponential 2-Point Decay
-- ============================================================================

/-- Strong-coupling Wilson area-law string tension lower bound:
    `σ(β, μ) = -log (μ * (exp(β) - 1))`. -/
noncomputable def su2StringTension (β μ : ℝ) : ℝ :=
  -Real.log (μ * (Real.exp β - 1))

/-- **Strong-Coupling String Tension Positivity & Majorant Area-Law Inequality:**
    (Scalar inequality: the left side is `(μ * |u_1(β)|) ^ A`, not a Wilson-loop expectation.)
    For any `1 < μ` and `0 < β < Real.log (1 + 1 / μ)`:
      1. `0 < su2StringTension β μ` (strictly positive string tension), and
      2. For every rectangular Wilson loop of area `A : ℕ` (`1 ≤ A`),
         `(μ * |wilsonCharRatio β 1|) ^ A ≤ Real.exp (-su2StringTension β μ * A)`. -/
theorem su2_strong_coupling_string_tension_pos {μ β : ℝ}
    (hμ : 1 < μ) (hβ0 : 0 < β) (hβlt : β < Real.log (1 + 1 / μ)) :
    0 < su2StringTension β μ ∧
    ∀ A : ℕ, 1 ≤ A →
      (μ * |wilsonCharRatio β 1|) ^ A ≤ Real.exp (-su2StringTension β μ * (A : ℝ)) := by
  have hμ_pos : 0 < μ := by linarith
  have hact_pos : 0 < Real.exp β - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hβ0)
  have hprod_pos : 0 < μ * (Real.exp β - 1) := mul_pos hμ_pos hact_pos
  have hexp_lt : Real.exp β < 1 + 1 / μ := by
    calc
      Real.exp β < Real.exp (Real.log (1 + 1 / μ)) := Real.exp_lt_exp.mpr hβlt
      _ = 1 + 1 / μ := Real.exp_log (by positivity)
  have hprod_lt1 : μ * (Real.exp β - 1) < 1 := by
    have hsub : Real.exp β - 1 < 1 / μ := by linarith
    calc
      μ * (Real.exp β - 1) < μ * (1 / μ) := mul_lt_mul_of_pos_left hsub hμ_pos
      _ = 1 := by field_simp
  have hσ_pos : 0 < su2StringTension β μ := by
    unfold su2StringTension
    linarith [Real.log_neg hprod_pos hprod_lt1]
  refine ⟨hσ_pos, ?_⟩
  intro A _
  have hratio : |wilsonCharRatio β 1| ≤ Real.exp β - 1 :=
    abs_wilsonCharRatio_le_exp_sub_one hβ0.le le_rfl
  have hbase_le : μ * |wilsonCharRatio β 1| ≤ Real.exp (-su2StringTension β μ) := by
    unfold su2StringTension
    rw [neg_neg, Real.exp_log hprod_pos]
    exact mul_le_mul_of_nonneg_left hratio hμ_pos.le
  calc
    (μ * |wilsonCharRatio β 1|) ^ A
        ≤ (Real.exp (-su2StringTension β μ)) ^ A :=
          pow_le_pow_left₀ (by positivity) hbase_le A
    _ = Real.exp ((A : ℝ) * (-su2StringTension β μ)) := (Real.exp_nat_mul _ A).symm
    _ = Real.exp (-su2StringTension β μ * (A : ℝ)) := by ring_nf

/-- Every coupling in the KP window `0 < β ≤ su2BetaKP μ c_inc a` automatically satisfies
    `β < Real.log (1 + 1 / μ)`, hence has strictly positive strong-coupling string tension. -/
theorem su2BetaKP_lt_stringTension_threshold {μ c_inc a : ℝ}
    (hμ : 1 < μ) (hc : 0 < c_inc) (ha : 0 < a) :
    su2BetaKP μ c_inc a < Real.log (1 + 1 / μ) := by
  unfold su2BetaKP
  have hμ_pos : 0 < μ := by linarith
  have hmin_pos : 0 < min (1 / 2 : ℝ) (a * μ / (2 * c_inc)) :=
    lt_min (by norm_num) (by positivity)
  have hmin_lt1 : min (1 / 2 : ℝ) (a * μ / (2 * c_inc)) < 1 :=
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hexp_gt1 : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha
  apply Real.log_lt_log (by positivity)
  have hfrac_lt : min (1 / 2 : ℝ) (a * μ / (2 * c_inc)) / (μ * Real.exp a) < 1 / μ := by
    have h1 : min (1 / 2 : ℝ) (a * μ / (2 * c_inc)) / (μ * Real.exp a) < 1 / (μ * Real.exp a) :=
      div_lt_div_of_pos_right hmin_lt1 (mul_pos hμ_pos (Real.exp_pos a))
    have h2 : 1 / (μ * Real.exp a) < 1 / μ := by
      rw [one_div_lt_one_div (mul_pos hμ_pos (Real.exp_pos a)) hμ_pos]
      nlinarith
    exact lt_trans h1 h2
  linarith

/-- **Geometric Surface-Tail Decay from the KP Condition:**
    (Scalar series bound; no correlation function of a lattice measure appears.)
    For `d : ℕ` (`6 ≤ d`, read as a minimal spanning area), if the KP fugacity
    satisfies `q = μ * ρ * exp(a) < 1` and `c_inc * (1 / μ) * q ^ 6 / (1 - q) ≤ a` with `a > 0`,
    then the connected surface tail starting at minimal spanning area `d` decays exponentially as
      `∑' n, c_inc * (1 / μ) * (μ * ρ) ^ (d + n) ≤ a * Real.exp (-a * d)`. -/
theorem kp_connected_two_point_exp_decay {μ ρ a c_inc : ℝ}
    (hμ : 1 < μ) (hρ : 0 < ρ) (ha : 0 < a) (hc : 0 < c_inc)
    (hq : kpFugacity μ ρ a < 1)
    (hkp : c_inc * (1 / μ) * (kpFugacity μ ρ a) ^ 6 / (1 - kpFugacity μ ρ a) ≤ a)
    {d : ℕ} (hd : 6 ≤ d) :
    (∑' (n : ℕ), c_inc * ((1 / μ) * (μ * ρ) ^ (d + n))) ≤ a * Real.exp (-a * (d : ℝ)) := by
  have hμ_pos : 0 < μ := by linarith
  have hexp_gt1 : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha
  have hμρ_lt_q : μ * ρ < kpFugacity μ ρ a := by
    unfold kpFugacity
    have hμρ_pos : 0 < μ * ρ := mul_pos hμ_pos hρ
    nlinarith
  have hμρ_lt1 : μ * ρ < 1 := lt_trans hμρ_lt_q hq
  rw [tsum_mul_left, kp_cluster_tail_tsum_eq hμ hρ hμρ_lt1 d]
  have hq_nn : 0 ≤ kpFugacity μ ρ a := by
    unfold kpFugacity
    exact mul_nonneg (mul_nonneg hμ_pos.le hρ.le) (Real.exp_pos a).le
  have hpow_split : (μ * ρ) ^ d = (kpFugacity μ ρ a) ^ d * Real.exp (-a * (d : ℝ)) := by
    have hbase : μ * ρ = kpFugacity μ ρ a * Real.exp (-a) := by
      unfold kpFugacity
      rw [mul_assoc, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [hbase, mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  have hqd_le_q6 : (kpFugacity μ ρ a) ^ d ≤ (kpFugacity μ ρ a) ^ 6 :=
    pow_le_pow_of_le_one hq_nn hq.le hd
  have hden_pos : 0 < 1 - kpFugacity μ ρ a := by linarith
  have hden_le : 1 - kpFugacity μ ρ a ≤ 1 - μ * ρ := by linarith
  calc
    c_inc * ((1 / μ) * (μ * ρ) ^ d / (1 - μ * ρ))
        = (c_inc * (1 / μ) * (kpFugacity μ ρ a) ^ d / (1 - μ * ρ)) * Real.exp (-a * (d : ℝ)) := by
          rw [hpow_split]; ring
    _ ≤ (c_inc * (1 / μ) * (kpFugacity μ ρ a) ^ 6 / (1 - kpFugacity μ ρ a)) *
          Real.exp (-a * (d : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          calc
            c_inc * (1 / μ) * (kpFugacity μ ρ a) ^ d / (1 - μ * ρ)
                ≤ c_inc * (1 / μ) * (kpFugacity μ ρ a) ^ 6 / (1 - μ * ρ) := by
                  apply div_le_div_of_nonneg_right _ (by linarith)
                  exact mul_le_mul_of_nonneg_left hqd_le_q6 (by positivity)
            _ ≤ c_inc * (1 / μ) * (kpFugacity μ ρ a) ^ 6 / (1 - kpFugacity μ ρ a) :=
                  div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    _ ≤ a * Real.exp (-a * (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hkp (Real.exp_pos _).le

/-- **Strong-Coupling SU(2) Surface-Tail Exponential Decay (majorant only, not a mass gap):**
    For any `0 < β ≤ su2BetaKP μ c_inc a` and any `d ≥ 6`, the scalar surface tail
    `∑' n, c_inc * (1 / μ) * (μ * su2PlaqActivity β) ^ (d + n)` is at most `a * exp(-a * d)`
    with strictly positive decay rate `a > 0`. -/
theorem su2_strong_coupling_two_point_exp_decay {μ c_inc a β : ℝ}
    (hμ : 1 < μ) (hc : 0 < c_inc) (ha : 0 < a)
    (hβ0 : 0 < β) (hβle : β ≤ su2BetaKP μ c_inc a)
    {d : ℕ} (hd : 6 ≤ d) :
    (∑' (n : ℕ), c_inc * ((1 / μ) * (μ * su2PlaqActivity β) ^ (d + n))) ≤
      a * Real.exp (-a * (d : ℝ)) := by
  have ⟨hq, hkp⟩ := su2PlaqActivity_kp_bounds hμ hc ha hβ0 hβle
  exact kp_connected_two_point_exp_decay hμ (su2PlaqActivity_pos hβ0) ha hc hq hkp hd

-- ============================================================================
-- Section 4: Concrete Numerical Instantiation (`μ = 27 / 7`, `β = 1 / 50`)
-- ============================================================================

/-- Elementary rational upper bound for `exp`: for `x < 1`, `exp(x) ≤ 1 / (1 - x)`. -/
lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) :
    Real.exp x ≤ 1 / (1 - x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have h := Real.add_one_le_exp (-x)
    linarith
  have hpos : 0 < 1 - x := by linarith
  have hmul : Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
    mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
  have hcancel : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hcancel] at hmul
  exact (le_div_iff₀ hpos).mpr hmul

/-- **Concrete Strong-Coupling SU(2) Instantiation (`μ = 27 / 7`, `P0.3-tail-prefactor-inv-mu`):**
    For `μ = 27 / 7` (which lies in `(1, 5)`), `c_inc = 1`, and decay rate `a = 1 / 4`,
    the explicit rational coupling `β = 1 / 50` satisfies:
      1. `1 / 50 ≤ su2BetaKP (27 / 7) 1 (1 / 4)` (inside the KP convergence window),
      2. Both KP inequalities hold for all nontrivial SU(2) irreps `n ≥ 1`,
      3. Strictly positive string tension `0 < su2StringTension (1 / 50) (27 / 7)`, and
      4. The `1 / 5` prefactor strictly underestimates the true `1 / (27 / 7)` infinite KP tail. -/
theorem su2_kp_concrete_27_7 :
    let μ : ℝ := 27 / 7
    let c_inc : ℝ := 1
    let a : ℝ := 1 / 4
    let β : ℝ := 1 / 50
    β ≤ su2BetaKP μ c_inc a ∧
    (∀ n : ℕ, 1 ≤ n →
      μ * |wilsonCharRatio β n| * Real.exp a < 1 ∧
      c_inc * (1 / μ) * (μ * |wilsonCharRatio β n| * Real.exp a) ^ 6 /
        (1 - μ * |wilsonCharRatio β n| * Real.exp a) ≤ a) ∧
    0 < su2StringTension β μ ∧
    (∑' (n : ℕ), (1 / 5 : ℝ) * (kpFugacity μ (su2PlaqActivity β) a) ^ (6 + n)) <
      (∑' (n : ℕ), (1 / μ) * (kpFugacity μ (su2PlaqActivity β) a) ^ (6 + n)) := by
  dsimp only
  have hμ1 : (1 : ℝ) < 27 / 7 := by norm_num
  have hμ5 : (27 / 7 : ℝ) < 5 := by norm_num
  have hc : (0 : ℝ) < 1 := by norm_num
  have ha : (0 : ℝ) < 1 / 4 := by norm_num
  have hβ0 : (0 : ℝ) < 1 / 50 := by norm_num
  have hexp_a : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    have h := exp_le_inv_one_sub (x := (1 / 4 : ℝ)) (by norm_num)
    norm_num at h
    exact h
  have hexp_β : Real.exp (1 / 50 : ℝ) ≤ 50 / 49 := by
    have h := exp_le_inv_one_sub (x := (1 / 50 : ℝ)) (by norm_num)
    norm_num at h
    exact h
  have hmin_eq : min (1 / 2 : ℝ) ((1 / 4 : ℝ) * (27 / 7 : ℝ) / (2 * 1)) = 27 / 56 := by
    norm_num
  have hβle : (1 / 50 : ℝ) ≤ su2BetaKP (27 / 7) 1 (1 / 4) := by
    unfold su2BetaKP
    rw [hmin_eq]
    have harg_pos : (0 : ℝ) < 1 + (27 / 56 : ℝ) / ((27 / 7 : ℝ) * Real.exp (1 / 4)) := by
      positivity
    rw [← Real.exp_le_exp, Real.exp_log harg_pos]
    have hden_le : (27 / 7 : ℝ) * Real.exp (1 / 4) ≤ 36 / 7 := by
      linarith
    have hfrac_ge : (27 / 56 : ℝ) / (36 / 7 : ℝ) ≤ (27 / 56 : ℝ) / ((27 / 7 : ℝ) * Real.exp (1 / 4)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le
    norm_num at hfrac_ge
    linarith
  have hwin := (su2_strong_coupling_kp_window hμ1 hc ha).2 (1 / 50) hβ0 hβle
  have hσ_pos : 0 < su2StringTension (1 / 50) (27 / 7) :=
    (su2_strong_coupling_string_tension_pos hμ1 hβ0
      (lt_of_le_of_lt hβle (su2BetaKP_lt_stringTension_threshold hμ1 hc ha))).1
  have hq : kpFugacity (27 / 7) (su2PlaqActivity (1 / 50)) (1 / 4) < 1 :=
    (su2PlaqActivity_kp_bounds hμ1 hc ha hβ0 hβle).1
  have hρa : 0 < su2PlaqActivity (1 / 50) * Real.exp (1 / 4) :=
    mul_pos (su2PlaqActivity_pos hβ0) (Real.exp_pos _)
  have hμρa : (27 / 7 : ℝ) * (su2PlaqActivity (1 / 50) * Real.exp (1 / 4)) < 1 := by
    rwa [← kpFugacity_eq_mul]
  have hunder :
      (∑' (n : ℕ), (1 / 5 : ℝ) * (kpFugacity (27 / 7) (su2PlaqActivity (1 / 50)) (1 / 4)) ^ (6 + n)) <
        (∑' (n : ℕ), (1 / (27 / 7 : ℝ)) * (kpFugacity (27 / 7) (su2PlaqActivity (1 / 50)) (1 / 4)) ^ (6 + n)) := by
    simpa [kpFugacity_eq_mul] using
      kp_tail_one_fifth_strictly_underestimates hμ1 hμ5 hρa hμρa 6
  exact ⟨hβle, hwin, hσ_pos, hunder⟩

end MathIR.YM.SU2StrongCouplingKP

-- Axiom audit for headline theorems (standard Lean axioms only):
#print axioms MathIR.YM.SU2StrongCouplingKP.kp_cube_tail_tsum_eq
#print axioms MathIR.YM.SU2StrongCouplingKP.kp_criterion_satisfied_of_fugacity_bound
#print axioms MathIR.YM.SU2StrongCouplingKP.polymerSystem_kp_criterion
#print axioms MathIR.YM.SU2StrongCouplingKP.su2_strong_coupling_kp_window
#print axioms MathIR.YM.SU2StrongCouplingKP.su2_strong_coupling_kp_criterion
#print axioms MathIR.YM.SU2StrongCouplingKP.su2_strong_coupling_string_tension_pos
#print axioms MathIR.YM.SU2StrongCouplingKP.su2_strong_coupling_two_point_exp_decay
#print axioms MathIR.YM.SU2StrongCouplingKP.su2_kp_concrete_27_7
