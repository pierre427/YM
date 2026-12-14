/-
  MathIR/YM/OSContinuousSemigroupAndTightnessBridge.lean
  ------------------------------------------------------
  Yang–Mills Wall 6 Extension & P0.2 Continuous Measure-Theoretic Equivalence:
    1. Continuous 1-Parameter Self-Adjoint Contraction Semigroups (`OSSemigroup H`):
       OS positivity, OS Cauchy–Schwarz log-convexity, monotonicity, vacuum-orthogonal
       invariance, exact discrete-to-continuous step-gap upgrade, and continuous-time
       exponential decay of connected correlators on any real inner-product space `H`
       (including `OSHilbert F` from `MathIR.YM.OSHilbertCompletionBridge`).
    2. Continuous Measure-Theoretic `P0.2-resolvent-drop-equiv`:
       For any uniformly bounded family of finite nonnegative Borel measures `ν_α`
       supported on `[0, ∞)`, uniform UV spectral tightness (`uvTailMass (ν_α) E_cut → 0`
       uniformly as `E_cut → ∞`) is equivalent to uniform vanishing of the small-time
       Euclidean Laplace correlator drop (`laplaceCorr (ν_α) 0 - laplaceCorr (ν_α) t → 0`
       uniformly as `t → 0+`), proved via explicit Markov lower and upper bounds.
    3. Explicit Negative Control (`twoPointMeasure`):
       The sequence of probability measures `ν_n = (1/2) δ_0 + (1/2) δ_n` retains
       mass `1/2` in `[0, 1]` for all `n`, yet fails both uniform UV tightness and
       uniform small-time correlator-drop vanishing.

  What IS formally proved in this module (Lean 4.32.0 + Mathlib, zero `sorryAx`,
  zero custom axioms, standard axioms `propext`, `Classical.choice`, `Quot.sound` only):
    1. `OSSemigroup H` continuous 1-parameter semigroup API:
       - `OSSemigroup.corr_eq_norm_sq_half`: `⟪ψ, T t ψ⟫ = ‖T (t / 2) ψ‖ ^ 2` for `t ≥ 0`.
       - `OSSemigroup.corr_nonneg` (OS positivity): `0 ≤ ⟪ψ, T t ψ⟫` for `t ≥ 0`.
       - `OSSemigroup.corr_log_convex` (OS Cauchy–Schwarz):
         `(⟪ψ, T (s + t) ψ⟫) ^ 2 ≤ ⟪ψ, T (2 * s) ψ⟫ * ⟪ψ, T (2 * t) ψ⟫`.
       - `OSSemigroup.corr_antitone` (monotonicity): `0 ≤ s ≤ t → ⟪ψ, T t ψ⟫ ≤ ⟪ψ, T s ψ⟫`.
       - `OSSemigroup.preserves_vacOrtho` and `OSSemigroup.connected_correlator_eq`.
       - `OSSemigroup.norm_le_of_step_gap`: exact discrete-to-continuous upgrade from a
         single step `t₀ > 0` gap `‖T t₀ ψ‖ ≤ exp(-m * t₀) * ‖ψ‖` on `Ω⊥` to ALL `t ≥ 0`:
         `‖T t ψ‖ ≤ exp(m * t₀) * exp(-m * t) * ‖ψ‖`.
       - `OSSemigroup.connected_correlator_exp_decay_of_step_gap` and
         `OSSemigroup.connected_correlator_exp_decay`: continuous-time connected correlator
         exponential decay for all `t ≥ 0`.
    2. Continuous measure-theoretic `P0.2-resolvent-drop-equiv`:
       - `laplaceCorr_zero`: `laplaceCorr ν 0 = (ν Set.univ).toReal`.
       - `uvTailMass_le_correlator_drop` (Markov lower bound):
         `(1 - exp(-t * E_cut)) * uvTailMass ν E_cut ≤ laplaceCorr ν 0 - laplaceCorr ν t`.
       - `correlator_drop_le_uvTailMass_add` & `correlator_drop_le_linear_add` (converse upper
         bounds): `laplaceCorr ν 0 - laplaceCorr ν t ≤ (1 - exp(-t * E_cut)) * (ν Set.univ).toReal
         + uvTailMass ν E_cut ≤ t * E_cut * (ν Set.univ).toReal + uvTailMass ν E_cut`.
       - `uniform_uv_tight_iff_uniform_correlator_drop_vanishing`: exact equivalence between
         uniform UV tightness and uniform small-time correlator-drop vanishing.
    3. Negative control (`fixed_window_nonescape_not_uv_tight`,
       `fixed_window_nonescape_correlator_drop_not_vanishing`):
       `ν_n = (1/2) δ_0 + (1/2) δ_n` has `ν_n([0, 1]) ≥ 1/2` for all `n`, total mass `1`,
       support in `[0, ∞)`, and fails both sides of the equivalence.

  `what_it_does_not_establish`:
    - Does NOT prove the spectral theorem for unbounded self-adjoint operators or
      Stone/Hille–Yosida generation constructing the spectral measure `ν_ψ` directly
      from `OSSemigroup H` (the bridge between `S.corr ψ t` and `laplaceCorr ν_ψ t`
      is an explicit spectral-representation hypothesis when combined).
    - Does NOT prove strong continuity `lim_{t → 0+} ‖T(t) ψ - ψ‖ = 0` from weak
      measurability or construct continuum 4D `SU(N)` Yang–Mills Schwinger functions.
    - Does NOT establish the existence of a mass gap `m > 0` or uniform UV tightness
      for any physical lattice or continuum gauge theory; all decay and tightness results
      are conditional functional-analytic / measure-theoretic theorems.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MathIR.YM.OSHilbertCompletionBridge

open scoped BigOperators RealInnerProductSpace ENNReal
open MeasureTheory
open MathIR.YM.OSHilbertCompletion

namespace MathIR.YM.OSContinuousSemigroupAndTightness

-- ============================================================================
-- 1. Continuous 1-Parameter Self-Adjoint Contraction Semigroup (`OSSemigroup H`)
-- ============================================================================

/-- A continuous-time 1-parameter self-adjoint contraction semigroup `t ↦ T(t)` (`t ≥ 0`)
    on a real inner-product space `H`, modeling Euclidean time evolution `e^{-t H}` on the
    Osterwalder–Schrader Hilbert space. -/
structure OSSemigroup (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  T : ℝ → (H →L[ℝ] H)
  T_zero : T 0 = ContinuousLinearMap.id ℝ H
  T_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t)
  T_selfAdjoint : ∀ t : ℝ, 0 ≤ t → ∀ ψ φ : H, ⟪T t ψ, φ⟫ = ⟪ψ, T t φ⟫
  T_contraction : ∀ t : ℝ, 0 ≤ t → ∀ ψ : H, ‖T t ψ‖ ≤ ‖ψ‖

section OSSemigroupTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pointwise evaluation of `T 0`. -/
@[simp]
lemma OSSemigroup.T_zero_apply (S : OSSemigroup H) (ψ : H) :
    S.T 0 ψ = ψ := by
  rw [S.T_zero]
  rfl

/-- Pointwise semigroup composition `T (s + t) ψ = T s (T t ψ)` for `s, t ≥ 0`. -/
lemma OSSemigroup.T_add_apply (S : OSSemigroup H) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ψ : H) :
    S.T (s + t) ψ = S.T s (S.T t ψ) := by
  rw [S.T_add s t hs ht]
  rfl

/-- Natural-number multiple identity `T (n * t) = (T t) ^ n` for `t ≥ 0`. -/
lemma OSSemigroup.T_nat_mul (S : OSSemigroup H) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    S.T ((n : ℝ) * t) = (S.T t) ^ n := by
  induction n with
  | zero =>
    simp [S.T_zero]
    rfl
  | succ k ih =>
    have hkt : 0 ≤ (k : ℝ) * t := mul_nonneg (Nat.cast_nonneg k) ht
    have harg : ((k + 1 : ℕ) : ℝ) * t = t + (k : ℝ) * t := by
      push_cast
      ring
    rw [harg, S.T_add t ((k : ℝ) * t) ht hkt, ih, pow_succ']
    rfl

/-- Euclidean diagonal two-point correlator `G_ψ(t) := ⟪ψ, T(t) ψ⟫`. -/
def OSSemigroup.corr (S : OSSemigroup H) (ψ : H) (t : ℝ) : ℝ :=
  ⟪ψ, S.T t ψ⟫

/-- Half-time norm-squared representation `G_ψ(t) = ‖T(t/2) ψ‖²` for `t ≥ 0`. -/
theorem OSSemigroup.corr_eq_norm_sq_half (S : OSSemigroup H) (ψ : H) {t : ℝ} (ht : 0 ≤ t) :
    S.corr ψ t = ‖S.T (t / 2) ψ‖ ^ 2 := by
  have ht2 : 0 ≤ t / 2 := by linarith
  have hsplit : t = t / 2 + t / 2 := by ring
  unfold OSSemigroup.corr
  conv_lhs => rw [hsplit]
  rw [S.T_add_apply ht2 ht2, ← S.T_selfAdjoint (t / 2) ht2, real_inner_self_eq_norm_sq]

/-- **OS Positivity:** `G_ψ(t) ≥ 0` for all `t ≥ 0`. -/
theorem OSSemigroup.corr_nonneg (S : OSSemigroup H) (ψ : H) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ S.corr ψ t := by
  rw [S.corr_eq_norm_sq_half ψ ht]
  exact sq_nonneg _

/-- **OS Log-Convexity (OS Cauchy–Schwarz):**
    `(G_ψ(s + t))² ≤ G_ψ(2 s) * G_ψ(2 t)` for all `s, t ≥ 0`. -/
theorem OSSemigroup.corr_log_convex (S : OSSemigroup H) (ψ : H) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (S.corr ψ (s + t)) ^ 2 ≤ S.corr ψ (2 * s) * S.corr ψ (2 * t) := by
  have hst : S.corr ψ (s + t) = ⟪S.T s ψ, S.T t ψ⟫ := by
    unfold OSSemigroup.corr
    rw [S.T_add_apply hs ht, ← S.T_selfAdjoint s hs]
  have h2s : S.corr ψ (2 * s) = ‖S.T s ψ‖ ^ 2 := by
    have h := S.corr_eq_norm_sq_half ψ (by linarith : 0 ≤ 2 * s)
    simpa [mul_div_cancel_left₀ s (two_ne_zero : (2 : ℝ) ≠ 0)] using h
  have h2t : S.corr ψ (2 * t) = ‖S.T t ψ‖ ^ 2 := by
    have h := S.corr_eq_norm_sq_half ψ (by linarith : 0 ≤ 2 * t)
    simpa [mul_div_cancel_left₀ t (two_ne_zero : (2 : ℝ) ≠ 0)] using h
  rw [hst, h2s, h2t]
  have hcs := abs_real_inner_le_norm (S.T s ψ) (S.T t ψ)
  have hsq : |⟪S.T s ψ, S.T t ψ⟫| ^ 2 ≤ (‖S.T s ψ‖ * ‖S.T t ψ‖) ^ 2 := by
    nlinarith [abs_nonneg ⟪S.T s ψ, S.T t ψ⟫, norm_nonneg (S.T s ψ), norm_nonneg (S.T t ψ)]
  rw [sq_abs, mul_pow] at hsq
  exact hsq

/-- **OS Monotonicity:** `G_ψ(t) ≤ G_ψ(s)` for all `0 ≤ s ≤ t`. -/
theorem OSSemigroup.corr_antitone (S : OSSemigroup H) (ψ : H) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    S.corr ψ t ≤ S.corr ψ s := by
  have ht : 0 ≤ t := le_trans hs hst
  have hs2 : 0 ≤ s / 2 := by linarith
  have hdiff2 : 0 ≤ (t - s) / 2 := by linarith
  have hsplit : t / 2 = (t - s) / 2 + s / 2 := by ring
  rw [S.corr_eq_norm_sq_half ψ ht, S.corr_eq_norm_sq_half ψ hs, hsplit,
    S.T_add_apply hdiff2 hs2]
  have hcontr := S.T_contraction ((t - s) / 2) hdiff2 (S.T (s / 2) ψ)
  nlinarith [norm_nonneg (S.T ((t - s) / 2) (S.T (s / 2) ψ)), norm_nonneg (S.T (s / 2) ψ)]

/-- If `T(t)` fixes the vacuum `Ω` for all `t ≥ 0`, then `T(t)` preserves `Ω⊥` for all `t ≥ 0`. -/
theorem OSSemigroup.preserves_vacOrtho (S : OSSemigroup H) {Ω : H}
    (hVac : ∀ t : ℝ, 0 ≤ t → S.T t Ω = Ω) {t : ℝ} (ht : 0 ≤ t)
    {ψ : H} (hψ : ψ ∈ vacOrtho Ω) :
    S.T t ψ ∈ vacOrtho Ω :=
  selfAdjoint_preserves_vacOrtho (S.T_selfAdjoint t ht) (hVac t ht) hψ

/-- Continuous-time exact connected two-point identity:
    `⟪ψ_conn, T(t) φ_conn⟫ = ⟪ψ, T(t) φ⟫ - ⟪Ω, ψ⟫ * ⟪Ω, φ⟫` for all `t ≥ 0`. -/
theorem OSSemigroup.connected_correlator_eq (S : OSSemigroup H) {Ω : H}
    (hΩ : ‖Ω‖ = 1) (hVac : ∀ t : ℝ, 0 ≤ t → S.T t Ω = Ω)
    {t : ℝ} (ht : 0 ≤ t) (ψ φ : H) :
    ⟪vacSubtract Ω ψ, S.T t (vacSubtract Ω φ)⟫ =
      ⟪ψ, S.T t φ⟫ - ⟪Ω, ψ⟫ * ⟪Ω, φ⟫ := by
  unfold vacSubtract
  rw [map_sub, map_smul, hVac t ht, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
  have h1 : ⟪Ω, S.T t φ⟫ = ⟪Ω, φ⟫ := by
    rw [← S.T_selfAdjoint t ht, hVac t ht]
  have h2 : ⟪Ω, Ω⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hΩ]
    norm_num
  have h3 : ⟪ψ, Ω⟫ = ⟪Ω, ψ⟫ := real_inner_comm Ω ψ
  rw [h1, h2, h3]
  ring

/-- **Exact Discrete-to-Continuous Step-Gap Upgrade:**
    If `T(t₀)` contracts `Ω⊥` by `exp(-m * t₀)` for a single step `t₀ > 0` (`m ≥ 0`),
    then for ALL real `t ≥ 0` and `ψ ∈ Ω⊥`,
    `‖T(t) ψ‖ ≤ exp(m * t₀) * exp(-m * t) * ‖ψ‖`. -/
theorem OSSemigroup.norm_le_of_step_gap (S : OSSemigroup H) {Ω : H} {m t₀ : ℝ}
    (hm : 0 ≤ m) (ht₀ : 0 < t₀)
    (hVac : ∀ t : ℝ, 0 ≤ t → S.T t Ω = Ω)
    (hGap : ∀ ψ ∈ vacOrtho Ω, ‖S.T t₀ ψ‖ ≤ Real.exp (-m * t₀) * ‖ψ‖)
    {t : ℝ} (ht : 0 ≤ t) {ψ : H} (hψ : ψ ∈ vacOrtho Ω) :
    ‖S.T t ψ‖ ≤ Real.exp (m * t₀) * Real.exp (-m * t) * ‖ψ‖ := by
  let n : ℕ := Nat.floor (t / t₀)
  let r : ℝ := t - (n : ℝ) * t₀
  have hdiv_nonneg : 0 ≤ t / t₀ := div_nonneg ht (le_of_lt ht₀)
  have hn_le : (n : ℝ) ≤ t / t₀ := Nat.floor_le hdiv_nonneg
  have hlt_succ : t / t₀ < (n : ℝ) + 1 := Nat.lt_floor_add_one (t / t₀)
  have hnt_le : (n : ℝ) * t₀ ≤ t := (le_div_iff₀ ht₀).mp hn_le
  have ht_lt : t < ((n : ℝ) + 1) * t₀ := (div_lt_iff₀ ht₀).mp hlt_succ
  have hr_nonneg : 0 ≤ r := sub_nonneg.mpr hnt_le
  have hr_le : r ≤ t₀ := by dsimp [r]; linarith
  have hnt_nonneg : 0 ≤ (n : ℝ) * t₀ := mul_nonneg (Nat.cast_nonneg n) (le_of_lt ht₀)
  have hsplit : t = r + (n : ℝ) * t₀ := by dsimp [r]; ring
  have hstep1 : ‖S.T t ψ‖ ≤ ‖((S.T t₀) ^ n) ψ‖ := by
    rw [hsplit, S.T_add_apply hr_nonneg hnt_nonneg, S.T_nat_mul n (le_of_lt ht₀)]
    exact S.T_contraction r hr_nonneg _
  have hstep2 : ‖((S.T t₀) ^ n) ψ‖ ≤ (Real.exp (-m * t₀)) ^ n * ‖ψ‖ :=
    pow_norm_le_of_vacOrtho_gap (le_of_lt (Real.exp_pos _))
      (S.T_selfAdjoint t₀ (le_of_lt ht₀)) (hVac t₀ (le_of_lt ht₀)) hGap n hψ
  have hexp_pow : (Real.exp (-m * t₀)) ^ n = Real.exp (-m * ((n : ℝ) * t₀)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hexp_le : Real.exp (-m * ((n : ℝ) * t₀)) ≤ Real.exp (m * t₀) * Real.exp (-m * t) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmr : m * r ≤ m * t₀ := mul_le_mul_of_nonneg_left hr_le hm
    have heq : -m * ((n : ℝ) * t₀) = -m * t + m * r := by dsimp [r]; ring
    linarith
  calc
    ‖S.T t ψ‖ ≤ ‖((S.T t₀) ^ n) ψ‖ := hstep1
    _ ≤ (Real.exp (-m * t₀)) ^ n * ‖ψ‖ := hstep2
    _ = Real.exp (-m * ((n : ℝ) * t₀)) * ‖ψ‖ := by rw [hexp_pow]
    _ ≤ (Real.exp (m * t₀) * Real.exp (-m * t)) * ‖ψ‖ :=
          mul_le_mul_of_nonneg_right hexp_le (norm_nonneg ψ)
    _ = Real.exp (m * t₀) * Real.exp (-m * t) * ‖ψ‖ := by ring

/-- **Continuous-Time Connected Correlator Exponential Decay (from single-step gap `t₀ > 0`):**
    For ALL real `t ≥ 0` and all `ψ φ : H`,
    `|⟪ψ, T(t) φ⟫ - ⟪Ω, ψ⟫ * ⟪Ω, φ⟫| ≤ exp(m * t₀) * exp(-m * t) * ‖ψ_conn‖ * ‖φ_conn‖`. -/
theorem OSSemigroup.connected_correlator_exp_decay_of_step_gap (S : OSSemigroup H) {Ω : H}
    {m t₀ : ℝ} (hm : 0 ≤ m) (ht₀ : 0 < t₀) (hΩ : ‖Ω‖ = 1)
    (hVac : ∀ t : ℝ, 0 ≤ t → S.T t Ω = Ω)
    (hGap : ∀ ψ ∈ vacOrtho Ω, ‖S.T t₀ ψ‖ ≤ Real.exp (-m * t₀) * ‖ψ‖)
    {t : ℝ} (ht : 0 ≤ t) (ψ φ : H) :
    |⟪ψ, S.T t φ⟫ - ⟪Ω, ψ⟫ * ⟪Ω, φ⟫| ≤
      Real.exp (m * t₀) * Real.exp (-m * t) * ‖vacSubtract Ω ψ‖ * ‖vacSubtract Ω φ‖ := by
  rw [← S.connected_correlator_eq hΩ hVac ht ψ φ]
  have hcs := abs_real_inner_le_norm (vacSubtract Ω ψ) (S.T t (vacSubtract Ω φ))
  have hnorm := S.norm_le_of_step_gap hm ht₀ hVac hGap ht (vacSubtract_mem_vacOrtho hΩ φ)
  calc
    |⟪vacSubtract Ω ψ, S.T t (vacSubtract Ω φ)⟫|
        ≤ ‖vacSubtract Ω ψ‖ * ‖S.T t (vacSubtract Ω φ)‖ := hcs
    _ ≤ ‖vacSubtract Ω ψ‖ * (Real.exp (m * t₀) * Real.exp (-m * t) * ‖vacSubtract Ω φ‖) :=
          mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ = Real.exp (m * t₀) * Real.exp (-m * t) * ‖vacSubtract Ω ψ‖ * ‖vacSubtract Ω φ‖ := by ring

/-- **Sharp Continuous-Time Connected Correlator Exponential Decay:**
    When `‖T(t) ψ‖ ≤ exp(-m * t) * ‖ψ‖` holds for all `t ≥ 0` on `Ω⊥`,
    `|⟪ψ, T(t) φ⟫ - ⟪Ω, ψ⟫ * ⟪Ω, φ⟫| ≤ exp(-m * t) * ‖ψ_conn‖ * ‖φ_conn‖`. -/
theorem OSSemigroup.connected_correlator_exp_decay (S : OSSemigroup H) {Ω : H} {m : ℝ}
    (hΩ : ‖Ω‖ = 1) (hVac : ∀ t : ℝ, 0 ≤ t → S.T t Ω = Ω)
    (hGap : ∀ t : ℝ, 0 ≤ t → ∀ ψ ∈ vacOrtho Ω, ‖S.T t ψ‖ ≤ Real.exp (-m * t) * ‖ψ‖)
    {t : ℝ} (ht : 0 ≤ t) (ψ φ : H) :
    |⟪ψ, S.T t φ⟫ - ⟪Ω, ψ⟫ * ⟪Ω, φ⟫| ≤
      Real.exp (-m * t) * ‖vacSubtract Ω ψ‖ * ‖vacSubtract Ω φ‖ := by
  rw [← S.connected_correlator_eq hΩ hVac ht ψ φ]
  have hcs := abs_real_inner_le_norm (vacSubtract Ω ψ) (S.T t (vacSubtract Ω φ))
  have hnorm := hGap t ht (vacSubtract Ω φ) (vacSubtract_mem_vacOrtho hΩ φ)
  calc
    |⟪vacSubtract Ω ψ, S.T t (vacSubtract Ω φ)⟫|
        ≤ ‖vacSubtract Ω ψ‖ * ‖S.T t (vacSubtract Ω φ)‖ := hcs
    _ ≤ ‖vacSubtract Ω ψ‖ * (Real.exp (-m * t) * ‖vacSubtract Ω φ‖) :=
          mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ = Real.exp (-m * t) * ‖vacSubtract Ω ψ‖ * ‖vacSubtract Ω φ‖ := by ring

end OSSemigroupTheory

-- ============================================================================
-- 2. Continuous Measure-Theoretic `P0.2-resolvent-drop-equiv`
-- ============================================================================

section SpectralTightness

/-- Euclidean Laplace correlator `G_ν(t) := ∫ E, exp(-t * E) ∂ν` of a spectral measure `ν`. -/
noncomputable def laplaceCorr (ν : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ E, Real.exp (-t * E) ∂ν

/-- UV spectral tail mass above cutoff `E_cut`: `ν([E_cut, ∞)).toReal`. -/
noncomputable def uvTailMass (ν : Measure ℝ) (E_cut : ℝ) : ℝ :=
  (ν (Set.Ici E_cut)).toReal

lemma ae_nonneg_of_support_nonneg {ν : Measure ℝ} (hsupp : ν (Set.Iio 0) = 0) :
    ∀ᵐ E ∂ν, 0 ≤ E := by
  rw [ae_iff]
  have hset : {E : ℝ | ¬ (0 ≤ E)} = Set.Iio 0 := by
    ext E
    simp [Set.mem_Iio]
  rw [hset, hsupp]

lemma integrable_exp_neg_mul {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Set.Iio 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun E : ℝ => Real.exp (-t * E)) ν := by
  have hmeas : AEStronglyMeasurable (fun E : ℝ => Real.exp (-t * E)) ν :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hbound : ∀ᵐ E ∂ν, ‖Real.exp (-t * E)‖ ≤ (1 : ℝ) := by
    filter_upwards [ae_nonneg_of_support_nonneg hsupp] with E hE
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  exact Integrable.mono' (integrable_const (1 : ℝ)) hmeas hbound

/-- At `t = 0`, the Euclidean Laplace correlator equals the total spectral mass `(ν Set.univ).toReal`. -/
theorem laplaceCorr_zero (ν : Measure ℝ) :
    laplaceCorr ν 0 = (ν Set.univ).toReal := by
  simp [laplaceCorr, Measure.real_def]

/-- Integral representation of the Euclidean correlator drop `G_ν(0) - G_ν(t)`. -/
lemma laplaceCorr_drop_eq_integral {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Set.Iio 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    laplaceCorr ν 0 - laplaceCorr ν t = ∫ E, (1 - Real.exp (-t * E)) ∂ν := by
  unfold laplaceCorr
  have h0 : (fun E : ℝ => Real.exp (-(0 : ℝ) * E)) = fun _ => (1 : ℝ) := by
    ext E; simp
  rw [h0, ← integral_sub (integrable_const (1 : ℝ)) (integrable_exp_neg_mul hsupp ht)]

/-- **Correlator-Tail Markov Bound (`uvTailMass_le_correlator_drop`):**
    For any finite Borel measure `ν` supported on `[0, ∞)` and any `t > 0`, `E_cut > 0`:
    `(1 - exp(-t * E_cut)) * uvTailMass ν E_cut ≤ laplaceCorr ν 0 - laplaceCorr ν t`. -/
theorem uvTailMass_le_correlator_drop {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Set.Iio 0) = 0) {t E_cut : ℝ} (ht : 0 < t) (_hE : 0 < E_cut) :
    (1 - Real.exp (-t * E_cut)) * uvTailMass ν E_cut ≤ laplaceCorr ν 0 - laplaceCorr ν t := by
  rw [laplaceCorr_drop_eq_integral hsupp (le_of_lt ht)]
  let c : ℝ := 1 - Real.exp (-t * E_cut)
  let g : ℝ → ℝ := (Set.Ici E_cut).indicator (fun _ => c)
  have hg_int : Integrable g ν :=
    (integrable_const c).indicator measurableSet_Ici
  have hf_int : Integrable (fun E : ℝ => 1 - Real.exp (-t * E)) ν :=
    (integrable_const (1 : ℝ)).sub (integrable_exp_neg_mul hsupp (le_of_lt ht))
  have hle : g ≤ᵐ[ν] fun E : ℝ => 1 - Real.exp (-t * E) := by
    filter_upwards [ae_nonneg_of_support_nonneg hsupp] with E hE0
    by_cases hmem : E ∈ Set.Ici E_cut
    · simp only [g, Set.indicator_of_mem hmem, c]
      have hEc : E_cut ≤ E := hmem
      have hexp : Real.exp (-t * E) ≤ Real.exp (-t * E_cut) :=
        Real.exp_le_exp.mpr (by nlinarith)
      linarith
    · simp only [g, Set.indicator_of_notMem hmem]
      have hexp : Real.exp (-t * E) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
  have hint_g : ∫ E, g E ∂ν = c * uvTailMass ν E_cut := by
    dsimp [g, uvTailMass]
    rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, Measure.real_def,
      mul_comm]
  calc
    c * uvTailMass ν E_cut = ∫ E, g E ∂ν := hint_g.symm
    _ ≤ ∫ E, (1 - Real.exp (-t * E)) ∂ν := integral_mono_ae hg_int hf_int hle

/-- **Converse Small-Time Drop Bound (`correlator_drop_le_uvTailMass_add`):**
    For any finite Borel measure `ν` supported on `[0, ∞)` and any `t ≥ 0`, `E_cut ≥ 0`:
    `laplaceCorr ν 0 - laplaceCorr ν t ≤ (1 - exp(-t * E_cut)) * (ν Set.univ).toReal + uvTailMass ν E_cut`. -/
theorem correlator_drop_le_uvTailMass_add {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Set.Iio 0) = 0) {t E_cut : ℝ} (ht : 0 ≤ t) (hE : 0 ≤ E_cut) :
    laplaceCorr ν 0 - laplaceCorr ν t ≤
      (1 - Real.exp (-t * E_cut)) * (ν Set.univ).toReal + uvTailMass ν E_cut := by
  rw [laplaceCorr_drop_eq_integral hsupp ht]
  let c : ℝ := 1 - Real.exp (-t * E_cut)
  let h : ℝ → ℝ := fun E => c + (Set.Ici E_cut).indicator (fun _ => (1 : ℝ)) E
  have hf_int : Integrable (fun E : ℝ => 1 - Real.exp (-t * E)) ν :=
    (integrable_const (1 : ℝ)).sub (integrable_exp_neg_mul hsupp ht)
  have hind_int : Integrable ((Set.Ici E_cut).indicator (fun _ => (1 : ℝ))) ν :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ici
  have hh_int : Integrable h ν := (integrable_const c).add hind_int
  have hle : (fun E : ℝ => 1 - Real.exp (-t * E)) ≤ᵐ[ν] h := by
    filter_upwards [ae_nonneg_of_support_nonneg hsupp] with E _hE0
    by_cases hmem : E ∈ Set.Ici E_cut
    · simp only [h, Set.indicator_of_mem hmem, c]
      have hc_nonneg : 0 ≤ 1 - Real.exp (-t * E_cut) := by
        have : Real.exp (-t * E_cut) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        linarith
      have hexp_pos : 0 < Real.exp (-t * E) := Real.exp_pos _
      linarith
    · simp only [h, Set.indicator_of_notMem hmem, add_zero, c]
      have hlt : E < E_cut := lt_of_not_ge hmem
      have hexp : Real.exp (-t * E_cut) ≤ Real.exp (-t * E) :=
        Real.exp_le_exp.mpr (by nlinarith)
      linarith
  have hint_h : ∫ E, h E ∂ν = c * (ν Set.univ).toReal + uvTailMass ν E_cut := by
    dsimp [h, uvTailMass]
    rw [integral_add (integrable_const c) hind_int, integral_const, smul_eq_mul, Measure.real_def,
      mul_comm, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul,
      Measure.real_def, mul_one]
  calc
    ∫ E, (1 - Real.exp (-t * E)) ∂ν ≤ ∫ E, h E ∂ν := integral_mono_ae hf_int hh_int hle
    _ = c * (ν Set.univ).toReal + uvTailMass ν E_cut := hint_h

/-- Elementary linearized upper bound `laplaceCorr ν 0 - laplaceCorr ν t ≤ t * E_cut * (ν univ) + uvTailMass`. -/
theorem correlator_drop_le_linear_add {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Set.Iio 0) = 0) {t E_cut : ℝ} (ht : 0 ≤ t) (hE : 0 ≤ E_cut) :
    laplaceCorr ν 0 - laplaceCorr ν t ≤
      t * E_cut * (ν Set.univ).toReal + uvTailMass ν E_cut := by
  have h1 := correlator_drop_le_uvTailMass_add hsupp ht hE
  have h2 : 1 - Real.exp (-t * E_cut) ≤ t * E_cut := by
    have hexp := Real.add_one_le_exp (-t * E_cut)
    linarith
  have h3 : (1 - Real.exp (-t * E_cut)) * (ν Set.univ).toReal ≤
      t * E_cut * (ν Set.univ).toReal :=
    mul_le_mul_of_nonneg_right h2 ENNReal.toReal_nonneg
  linarith

/-- **Exact Measure-Theoretic `P0.2-resolvent-drop-equiv`:**
    For any uniformly bounded family `{ν_α}_{α : ι}` of finite Borel measures supported on `[0, ∞)`,
    uniform UV spectral tightness is equivalent to uniform vanishing of the small-time Euclidean
    Laplace correlator drop. -/
theorem uniform_uv_tight_iff_uniform_correlator_drop_vanishing {ι : Type*}
    (ν : ι → Measure ℝ) [∀ α, IsFiniteMeasure (ν α)]
    (hsupp : ∀ α, ν α (Set.Iio 0) = 0)
    (hbound : ∃ M : ℝ, 0 < M ∧ ∀ α, (ν α Set.univ).toReal ≤ M) :
    (∀ ε > 0, ∃ E_cut > 0, ∀ α, uvTailMass (ν α) E_cut ≤ ε) ↔
      (∀ ε > 0, ∃ δ > 0, ∀ t, 0 < t → t ≤ δ → ∀ α,
        laplaceCorr (ν α) 0 - laplaceCorr (ν α) t ≤ ε) := by
  constructor
  · intro htight ε hε
    rcases hbound with ⟨M, hM, hMle⟩
    obtain ⟨E_cut, hE_pos, hE_bound⟩ := htight (ε / 2) (by linarith)
    refine ⟨ε / (2 * E_cut * M), by positivity, ?_⟩
    intro t ht_pos ht_le α
    have hdrop := correlator_drop_le_linear_add (hsupp α) (le_of_lt ht_pos) (le_of_lt hE_pos)
    have hmul : t * E_cut * (ν α Set.univ).toReal ≤ ε / 2 := by
      have h1 : t * E_cut * (ν α Set.univ).toReal ≤ t * E_cut * M :=
        mul_le_mul_of_nonneg_left (hMle α) (mul_nonneg (le_of_lt ht_pos) (le_of_lt hE_pos))
      have h2 : t * E_cut * M ≤ (ε / (2 * E_cut * M)) * E_cut * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht_le (le_of_lt hE_pos))
          (le_of_lt hM)
      have h3 : (ε / (2 * E_cut * M)) * E_cut * M = ε / 2 := by
        field_simp [ne_of_gt hE_pos, ne_of_gt hM]
      linarith
    have htail := hE_bound α
    linarith
  · intro hdrop ε hε
    let c : ℝ := 1 - Real.exp (-1)
    have hc_pos : 0 < c := by
      dsimp [c]
      have : Real.exp (-1 : ℝ) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
      rw [Real.exp_zero] at this
      linarith
    obtain ⟨δ, hδ_pos, hδ_bound⟩ := hdrop (c * ε) (mul_pos hc_pos hε)
    refine ⟨1 / δ, by positivity, ?_⟩
    intro α
    have hmarkov := uvTailMass_le_correlator_drop (hsupp α) hδ_pos (by positivity : 0 < 1 / δ)
    have hprod : -δ * (1 / δ) = -1 := by field_simp [ne_of_gt hδ_pos]
    rw [hprod] at hmarkov
    have hupper := hδ_bound δ hδ_pos le_rfl α
    have hle : c * uvTailMass (ν α) (1 / δ) ≤ c * ε := le_trans hmarkov hupper
    exact le_of_mul_le_mul_left hle hc_pos

end SpectralTightness

-- ============================================================================
-- 3. Explicit Negative Control (`ν_n = (1/2) δ_0 + (1/2) δ_n`)
-- ============================================================================

section NegativeControl

/-- Sequence of probability measures `ν_n = (1/2) δ_0 + (1/2) δ_n` on `[0, ∞)`:
    half the mass remains pinned at `E = 0 ∈ [0, 1]` while half escapes to `+∞`. -/
noncomputable def twoPointMeasure (n : ℕ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (n : ℝ)

lemma twoPointMeasure_univ (n : ℕ) : twoPointMeasure n Set.univ = 1 := by
  simp [twoPointMeasure]
  exact ENNReal.inv_two_add_inv_two

instance twoPointMeasure_isFiniteMeasure (n : ℕ) : IsFiniteMeasure (twoPointMeasure n) where
  measure_univ_lt_top := by
    rw [twoPointMeasure_univ]
    exact ENNReal.one_lt_top

lemma twoPointMeasure_support_nonneg (n : ℕ) : twoPointMeasure n (Set.Iio 0) = 0 := by
  have h0 : (0 : ℝ) ∉ Set.Iio (0 : ℝ) := by simp
  have hn : (n : ℝ) ∉ Set.Iio (0 : ℝ) := by
    simp only [Set.mem_Iio, not_lt]
    exact Nat.cast_nonneg n
  simp [twoPointMeasure, Measure.dirac_apply' _ measurableSet_Iio, h0, hn]

/-- Fixed-window non-escape: for every `n`, at least half the spectral mass lies in `[0, 1]`. -/
theorem twoPointMeasure_fixed_window_mass (n : ℕ) :
    (1 / 2 : ℝ) ≤ (twoPointMeasure n (Set.Icc 0 1)).toReal := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hle : (1 / 2 : ℝ≥0∞) ≤ twoPointMeasure n (Set.Icc 0 1) := by
    simp only [twoPointMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Icc, Set.indicator_of_mem h0]
    simp
  have hfin : twoPointMeasure n (Set.Icc 0 1) ≠ ⊤ := measure_ne_top _ _
  have htoReal := ENNReal.toReal_mono hfin hle
  simpa using htoReal

/-- For any `E_cut > 0` and any `n : ℕ` with `E_cut ≤ n`, `uvTailMass (twoPointMeasure n) E_cut = 1/2`. -/
lemma twoPointMeasure_uvTailMass_eq_half {E_cut : ℝ} (hE : 0 < E_cut) {n : ℕ}
    (hn : E_cut ≤ (n : ℝ)) :
    uvTailMass (twoPointMeasure n) E_cut = 1 / 2 := by
  have h0 : (0 : ℝ) ∉ Set.Ici E_cut := by
    simp only [Set.mem_Ici, not_le]
    exact hE
  have hmem : (n : ℝ) ∈ Set.Ici E_cut := hn
  unfold uvTailMass
  simp [twoPointMeasure, Measure.dirac_apply' _ measurableSet_Ici, h0, hmem]

/-- **Negative Control (Failure of Uniform UV Tightness):**
    Even though `twoPointMeasure n` is a sequence of probability measures supported on `[0, ∞)`
    with `(twoPointMeasure n [0, 1]).toReal ≥ 1/2` for all `n`, it is NOT uniformly UV tight. -/
theorem fixed_window_nonescape_not_uv_tight :
    ¬ (∀ ε > 0, ∃ E_cut > 0, ∀ n : ℕ, uvTailMass (twoPointMeasure n) E_cut ≤ ε) := by
  intro htight
  obtain ⟨E_cut, hE_pos, hE_bound⟩ := htight (1 / 4) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_ge E_cut
  have hhalf := twoPointMeasure_uvTailMass_eq_half hE_pos hn
  have hle := hE_bound n
  linarith

/-- **Negative Control (Failure of Uniform Small-Time Correlator-Drop Vanishing):**
    The small-time correlator drop of `twoPointMeasure n` does NOT vanish uniformly in `n`. -/
theorem fixed_window_nonescape_correlator_drop_not_vanishing :
    ¬ (∀ ε > 0, ∃ δ > 0, ∀ t, 0 < t → t ≤ δ → ∀ n : ℕ,
        laplaceCorr (twoPointMeasure n) 0 - laplaceCorr (twoPointMeasure n) t ≤ ε) := by
  have hbound : ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, (twoPointMeasure n Set.univ).toReal ≤ M := by
    refine ⟨1, by norm_num, fun n => ?_⟩
    rw [twoPointMeasure_univ]
    simp
  have hequiv := uniform_uv_tight_iff_uniform_correlator_drop_vanishing
    twoPointMeasure twoPointMeasure_support_nonneg hbound
  intro hdrop
  exact fixed_window_nonescape_not_uv_tight (hequiv.mpr hdrop)

end NegativeControl

end MathIR.YM.OSContinuousSemigroupAndTightness
