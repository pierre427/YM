/-
  MathIR/YM/WilsonSmallFieldTwoLoopRGBridge.lean
  ----------------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, zero custom axioms).

  Constructive Yang–Mills Progress (Categories C & D — Priorities D + E):
  Exact Non-Abelian `SU(2) ≅ S³` Quartic Wilson Action Remainder, Balaban Small-Field
  Two-Loop `O(g_k⁴)` All-Scale Summability, and Joint Small-Field + 4D Chessboard
  Large-Field Balaban RG Survival Closure.

  What IS formally proved in this module (standard axioms `propext`, `Classical.choice`,
  `Quot.sound` only):
    1. **Exact Non-Perturbative `SU(2) ≅ S³` Exponential Map & Quartic Wilson Action Remainder:**
       - `vec3NormSq`, `vec3Norm`, and the exact Lie-algebra exponential map
         `su2Exp : (Fin 3 → ℝ) → S3` into unit real quaternions `S³ ≅ SU(2)` with
         `su2Exp_re : (su2Exp v).val.re = Real.cos (vec3Norm v)`.
       - `cos_quartic_remainder_bounds`: exact all-angle quartic cosine remainder bounds
         for ALL `θ : ℝ`:
           `0 ≤ θ ^ 2 / 2 - (1 - Real.cos θ) ∧ θ ^ 2 / 2 - (1 - Real.cos θ) ≤ θ ^ 4 / 24`.
       - `wilsonPlaqActionScaled g F := (4 / g ^ 2) * (1 - (su2Exp (fun i => g * F i)).val.re)`,
         `gaussianPlaqAction F := 2 * vec3NormSq F`, and
         `wilsonQuarticRemainder g F := gaussianPlaqAction F - wilsonPlaqActionScaled g F`.
       - `wilsonQuarticRemainder_bounds`: exact non-perturbative quartic remainder bound
         for ALL `g > 0` and ALL `F : Fin 3 → ℝ`:
           `0 ≤ wilsonQuarticRemainder g F ∧ wilsonQuarticRemainder g F ≤ (1 / 6) * g ^ 2 * (vec3NormSq F) ^ 2`.
    2. **Balaban Small-Field Cutoff & Derived Two-Loop `O(g_k⁴)` All-Scale RG Summability:**
       - `wilsonQuarticRemainder_small_field_two_loop`: under the Balaban small-field
         fluctuation bound `vec3NormSq F ≤ C_sf * √(gSq b₀ g₀Sq k)` (i.e. `‖F‖ ≤ √C_sf · g_k^{1/2}`),
           `wilsonQuarticRemainder (Real.sqrt (gSq b₀ g₀Sq k)) F ≤ ((1 / 6) * C_sf ^ 2) * (gSq b₀ g₀Sq k) ^ 2`.
       - `summable_wilson_small_field_two_loop`: the derived small-field quartic Wilson
         remainder is summable across ALL RG scales `k : ℕ` along the 4D `SU(2)` 1-loop
         asymptotic-freedom running coupling `gSq (ymBeta0 2) g₀Sq k`.
    3. **Joint Small-Field (`O(g_k⁴)`) + 4D Chessboard Large-Field (`O(exp(-c / g_k²))`)
       Balaban RG Survival Closure:**
       - `su2_joint_small_and_large_field_rg_survival`: combines
         `wilsonQuarticRemainder_small_field_two_loop` with
         `WilsonMultiscaleRGAndCrossoverBridge.wilson_4d_chessboard_le_largeFieldErr` and
         `BalabanSmallLargeFieldRGBridge.suN_balaban_continuum_mass_gap_survival` (`N = 2`)
         so that BOTH the small-field `O(g_k⁴)` and large-field `O(exp(-c / g_k²))` error
         channels are bounded by quantities computed from the continuous `SU(2)` Wilson
         action (under the hypotheses listed in the naming note below),
         yielding a strictly positive, scale-uniform lower bound on the hypothesised sequence
           `0 < m_gap k₀ * Real.exp (-2 * ∑' j, ε (k₀ + j)) ≤ m_gap k` for all `k ≥ k₀`.

  Naming note (2026-12-03): "two-loop" / "2-loop" in this module means the order
  `g_k⁴ = (g_k²)²` size of the quartic Wilson-action remainder. It is NOT the two-loop
  beta-function coefficient `b₁ = 34 N² / (3 (16 π²)²)` (`17 / (96 π⁴)` for `SU(2)`),
  which appears nowhere here: the running coupling `gSq (ymBeta0 2) g₀Sq k` is the
  ONE-loop flow `g_k² = g₀² / (1 + 2 b₀ log 2 · g₀² k)` with `b₀ = 11 N / (48 π²)`.
  The single-plaquette action convention is `β = 4 / g²` with `β · (1 - ½ ReTr U)`,
  i.e. `(β / 2) ReTr U` up to a constant. In Section 3, `m_gap` and `ε` are arbitrary
  real sequences (not tied to any transfer-operator spectrum), the per-scale loss bound
  and recurrence `(1 - ε k) * m_gap k ≤ m_gap (k + 1)` are hypotheses, and the
  large-field channel additionally carries `hmatch`, `hfe`, `hdom`, `hplaq` (matching an
  abstract reflection-positive torus `T` to the Wilson expectation); the conclusion is
  a real-sequence lower bound, not a continuum mass gap.

  `what_it_does_not_establish`:
    - Does NOT derive the multi-plaquette small-field fluctuation bound
      `vec3NormSq (F k) ≤ C_sf * √(gSq (ymBeta0 2) g₀Sq k)`, the weak-coupling free-energy
      dominance `κ k ≤ (1 - θ) * (β_k * ε_lf * c_p)`, the Baker–Campbell–Hausdorff
      commutator expansion of a 4-link plaquette holonomy into a single Lie-algebra curvature
      `F`, or the per-scale mass-gap loss bound
      `ε k ≤ C_sf_geom * wilsonQuarticRemainder ... + C_lf_geom * |(T k).E ...|`
      and `(1 - ε k) * m_gap k ≤ m_gap (k + 1)` from the full interacting 4D `SU(2)` Wilson
      measure; those remain explicit hypotheses of the RG survival closure.
    - Does NOT establish positivity of `m_gap k₀` at the UV starting scale `k₀` or the
      strong-to-weak crossover.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2GaugeCovariantBlockingRG
import MathIR.YM.BalabanSmallLargeFieldRGBridge
import MathIR.YM.WilsonMultiscaleRGAndCrossoverBridge

open MeasureTheory
open MathIR.YM.SU2GaugeCovariantBlockingRG
open MathIR.YM.BalabanSmallLargeFieldRG
open MathIR.YM.WilsonChessboardLargeField
open MathIR.YM.WilsonMultiscaleRGAndCrossoverBridge

namespace MathIR.YM.WilsonSmallFieldTwoLoopRGBridge

-- ============================================================================
-- Section 1: Exact Non-Perturbative SU(2) ≅ S³ Exponential Map &
--            All-Angle Quartic Wilson Action Remainder
-- ============================================================================

section SU2ExpAndQuarticRemainder

/-- Squared Euclidean norm on the Lie algebra `su(2) ≅ ℝ³`. -/
def vec3NormSq (v : Fin 3 → ℝ) : ℝ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

/-- Euclidean norm `θ = ‖v‖` on the Lie algebra `su(2) ≅ ℝ³`. -/
noncomputable def vec3Norm (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (vec3NormSq v)

lemma vec3NormSq_nonneg (v : Fin 3 → ℝ) : 0 ≤ vec3NormSq v := by
  unfold vec3NormSq
  positivity

lemma vec3Norm_nonneg (v : Fin 3 → ℝ) : 0 ≤ vec3Norm v :=
  Real.sqrt_nonneg _

lemma vec3Norm_sq (v : Fin 3 → ℝ) : (vec3Norm v) ^ 2 = vec3NormSq v :=
  Real.sq_sqrt (vec3NormSq_nonneg v)

lemma vec3NormSq_smul (c : ℝ) (v : Fin 3 → ℝ) :
    vec3NormSq (fun i => c * v i) = c ^ 2 * vec3NormSq v := by
  unfold vec3NormSq
  ring

lemma vec3Norm_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (v : Fin 3 → ℝ) :
    vec3Norm (fun i => c * v i) = c * vec3Norm v := by
  unfold vec3Norm
  rw [vec3NormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Exact non-perturbative Lie-algebra exponential map `su(2) ≅ ℝ³ → S³ ≅ SU(2)`:
    `exp(v) = cos(‖v‖) + (sin(‖v‖) / ‖v‖) · (v₀ i + v₁ j + v₂ k)` for `‖v‖ ≠ 0`,
    and `exp(0) = 1`. Proved to lie on the unit 3-sphere `S³` for ALL `v : Fin 3 → ℝ`. -/
noncomputable def su2Exp (v : Fin 3 → ℝ) : S3 :=
  let θ := vec3Norm v
  if hθ : θ = 0 then
    1
  else
    ⟨⟨Real.cos θ, (Real.sin θ / θ) * v 0, (Real.sin θ / θ) * v 1, (Real.sin θ / θ) * v 2⟩, by
      simp only [Quaternion.normSq_def']
      have hsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = θ ^ 2 := by
        simpa [θ, vec3NormSq] using (vec3Norm_sq v).symm
      have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have hcalc :
          Real.cos θ ^ 2 +
            (Real.sin θ / θ * v 0) ^ 2 +
            (Real.sin θ / θ * v 1) ^ 2 +
            (Real.sin θ / θ * v 2) ^ 2 =
          Real.cos θ ^ 2 + (Real.sin θ / θ) ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
        ring
      rw [hcalc, hsq, div_pow]
      have hcancel : Real.sin θ ^ 2 / θ ^ 2 * θ ^ 2 = Real.sin θ ^ 2 :=
        div_mul_cancel₀ _ (pow_ne_zero 2 hθ)
      rw [hcancel, htrig]⟩

/-- Exact real part (half-trace `½ Re Tr`) of `su2Exp v`:
    `(su2Exp v).val.re = cos (vec3Norm v)` for ALL `v : Fin 3 → ℝ`. -/
theorem su2Exp_re (v : Fin 3 → ℝ) :
    (su2Exp v).val.re = Real.cos (vec3Norm v) := by
  unfold su2Exp
  dsimp only
  split_ifs with hθ
  · rw [hθ, Real.cos_zero]
    rfl
  · rfl

private lemma nonneg_on_Ici_of_deriv_nonneg {f f' : ℝ → ℝ}
    (hf0 : 0 ≤ f 0)
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hderiv x).deriv]
        have hxpos : 0 < x := by simpa [interior_Ici] using hx
        exact hnn x hxpos.le)
  intro x hx
  exact le_trans hf0 (hmono Set.self_mem_Ici hx hx)

private lemma sin_le_self_of_nonneg {θ : ℝ} (hθ : 0 ≤ θ) : Real.sin θ ≤ θ := by
  have h : 0 ≤ θ - Real.sin θ :=
    nonneg_on_Ici_of_deriv_nonneg
      (f := fun t => t - Real.sin t)
      (f' := fun t => 1 - Real.cos t)
      (by simp)
      (fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
      (fun t _ => sub_nonneg.mpr (Real.cos_le_one t))
      θ hθ
  linarith

private lemma cos_quad_lower_of_nonneg {θ : ℝ} (hθ : 0 ≤ θ) :
    0 ≤ θ ^ 2 / 2 - (1 - Real.cos θ) := by
  have h : 0 ≤ Real.cos θ - 1 + θ ^ 2 / 2 :=
    nonneg_on_Ici_of_deriv_nonneg
      (f := fun t => Real.cos t - 1 + t ^ 2 / 2)
      (f' := fun t => -Real.sin t + t)
      (by simp)
      (fun t => by
        have h1 : HasDerivAt (fun s => Real.cos s - 1) (-Real.sin t) t :=
          (Real.hasDerivAt_cos t).sub_const (1 : ℝ)
        have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t :=
          ((hasDerivAt_pow 2 t).div_const (2 : ℝ)).congr_deriv (by norm_num)
        exact h1.add h2)
      (fun t ht => by linarith [sin_le_self_of_nonneg ht])
      θ hθ
  linarith

private lemma sin_cubic_lower_of_nonneg {θ : ℝ} (hθ : 0 ≤ θ) :
    0 ≤ Real.sin θ - θ + θ ^ 3 / 6 :=
  nonneg_on_Ici_of_deriv_nonneg
    (f := fun t => Real.sin t - t + t ^ 3 / 6)
    (f' := fun t => Real.cos t - 1 + t ^ 2 / 2)
    (by simp)
    (fun t => by
      have h1 : HasDerivAt (fun s => Real.sin s - s) (Real.cos t - 1) t :=
        (Real.hasDerivAt_sin t).sub (hasDerivAt_id t)
      have h2 : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t :=
        ((hasDerivAt_pow 3 t).div_const (6 : ℝ)).congr_deriv (by norm_num; ring)
      exact h1.add h2)
    (fun t ht => by linarith [cos_quad_lower_of_nonneg ht])
    θ hθ

private lemma cos_quartic_upper_of_nonneg {θ : ℝ} (hθ : 0 ≤ θ) :
    θ ^ 2 / 2 - (1 - Real.cos θ) ≤ θ ^ 4 / 24 := by
  have h : 0 ≤ 1 - θ ^ 2 / 2 + θ ^ 4 / 24 - Real.cos θ :=
    nonneg_on_Ici_of_deriv_nonneg
      (f := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
      (f' := fun t => -t + t ^ 3 / 6 + Real.sin t)
      (by simp)
      (fun t => by
        have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-t) t :=
          (((hasDerivAt_pow 2 t).div_const (2 : ℝ)).const_sub (1 : ℝ)).congr_deriv (by norm_num)
        have h2 : HasDerivAt (fun s : ℝ => s ^ 4 / 24) (t ^ 3 / 6) t :=
          ((hasDerivAt_pow 4 t).div_const (24 : ℝ)).congr_deriv (by norm_num; ring)
        exact ((h1.add h2).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring))
      (fun t ht => by linarith [sin_cubic_lower_of_nonneg ht])
      θ hθ
  linarith

/-- **Exact All-Angle Quartic Cosine Remainder Inequality:**
    For ALL `θ : ℝ`:
      `0 ≤ θ ^ 2 / 2 - (1 - Real.cos θ) ∧ θ ^ 2 / 2 - (1 - Real.cos θ) ≤ θ ^ 4 / 24`. -/
theorem cos_quartic_remainder_bounds (θ : ℝ) :
    0 ≤ θ ^ 2 / 2 - (1 - Real.cos θ) ∧
    θ ^ 2 / 2 - (1 - Real.cos θ) ≤ θ ^ 4 / 24 := by
  rcases le_total 0 θ with hθ | hθ
  · exact ⟨cos_quad_lower_of_nonneg hθ, cos_quartic_upper_of_nonneg hθ⟩
  · have hneg : 0 ≤ -θ := neg_nonneg.mpr hθ
    have h1 := cos_quad_lower_of_nonneg hneg
    have h2 := cos_quartic_upper_of_nonneg hneg
    rw [Real.cos_neg] at h1 h2
    have hsq : (-θ) ^ 2 = θ ^ 2 := by ring
    have hpow4 : (-θ) ^ 4 = θ ^ 4 := by ring
    rw [hsq] at h1 h2
    rw [hpow4] at h2
    exact ⟨h1, h2⟩

/-- Exact scaled non-Abelian `SU(2)` plaquette Wilson action at coupling `g` (`β = 4 / g²`)
    and Lie-algebra curvature `F : Fin 3 → ℝ`:
      `S_W(g, F) = (4 / g²) · (1 - ½ Re Tr exp(g F))`. -/
noncomputable def wilsonPlaqActionScaled (g : ℝ) (F : Fin 3 → ℝ) : ℝ :=
  (4 / g ^ 2) * (1 - (su2Exp (fun i => g * F i)).val.re)

/-- Exact Gaussian quadratic plaquette action `S_G(F) = 2 ‖F‖²` (the `g → 0` limit of
    `wilsonPlaqActionScaled g F`). -/
def gaussianPlaqAction (F : Fin 3 → ℝ) : ℝ :=
  2 * vec3NormSq F

/-- Exact non-quadratic (quartic and higher) remainder between the Gaussian quadratic action
    and the non-Abelian `SU(2)` Wilson plaquette action:
      `R_4(g, F) = 2 ‖F‖² - (4 / g²) (1 - cos(g ‖F‖))`. -/
noncomputable def wilsonQuarticRemainder (g : ℝ) (F : Fin 3 → ℝ) : ℝ :=
  gaussianPlaqAction F - wilsonPlaqActionScaled g F

/-- Exact algebraic identity expressing `wilsonQuarticRemainder g F` in terms of the
    cosine quartic remainder at angle `θ = g · vec3Norm F`. -/
theorem wilsonQuarticRemainder_eq_cos_remainder {g : ℝ} (hg : 0 < g) (F : Fin 3 → ℝ) :
    wilsonQuarticRemainder g F =
      (4 / g ^ 2) * ((g * vec3Norm F) ^ 2 / 2 - (1 - Real.cos (g * vec3Norm F))) := by
  unfold wilsonQuarticRemainder gaussianPlaqAction wilsonPlaqActionScaled
  rw [su2Exp_re, vec3Norm_smul_of_nonneg hg.le F]
  have hsq : (g * vec3Norm F) ^ 2 = g ^ 2 * vec3NormSq F := by
    rw [mul_pow, vec3Norm_sq]
  rw [hsq]
  have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg.ne'
  field_simp [hg2]
  ring

/-- **Exact Non-Perturbative Quartic Remainder Bound for the `SU(2)` Wilson Action:**
    For ALL `g > 0` and ALL `F : Fin 3 → ℝ` (no small-angle hypothesis required):
      `0 ≤ wilsonQuarticRemainder g F ∧ wilsonQuarticRemainder g F ≤ (1 / 6) * g ^ 2 * (vec3NormSq F) ^ 2`. -/
theorem wilsonQuarticRemainder_bounds {g : ℝ} (hg : 0 < g) (F : Fin 3 → ℝ) :
    0 ≤ wilsonQuarticRemainder g F ∧
    wilsonQuarticRemainder g F ≤ (1 / 6 : ℝ) * g ^ 2 * (vec3NormSq F) ^ 2 := by
  rw [wilsonQuarticRemainder_eq_cos_remainder hg F]
  have hcos := cos_quartic_remainder_bounds (g * vec3Norm F)
  have hcoef : 0 ≤ 4 / g ^ 2 := by positivity
  refine ⟨mul_nonneg hcoef hcos.1, ?_⟩
  have hmul :
      (4 / g ^ 2) * ((g * vec3Norm F) ^ 2 / 2 - (1 - Real.cos (g * vec3Norm F))) ≤
        (4 / g ^ 2) * ((g * vec3Norm F) ^ 4 / 24) :=
    mul_le_mul_of_nonneg_left hcos.2 hcoef
  have hpow4 : (g * vec3Norm F) ^ 4 = g ^ 4 * (vec3NormSq F) ^ 2 := by
    calc
      (g * vec3Norm F) ^ 4 = g ^ 4 * ((vec3Norm F) ^ 2) ^ 2 := by ring
      _ = g ^ 4 * (vec3NormSq F) ^ 2 := by rw [vec3Norm_sq]
  have hrhs :
      (4 / g ^ 2) * ((g * vec3Norm F) ^ 4 / 24) = (1 / 6 : ℝ) * g ^ 2 * (vec3NormSq F) ^ 2 := by
    rw [hpow4]
    have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg.ne'
    field_simp [hg2]
    ring
  linarith

end SU2ExpAndQuarticRemainder

-- ============================================================================
-- Section 2: Balaban Small-Field Cutoff & Derived Two-Loop O(g_k⁴)
--            All-Scale RG Summability
-- ============================================================================

section SmallFieldTwoLoopSummability

/-- **Balaban Small-Field Two-Loop `O(g_k⁴)` Quartic Remainder Bound:**
    Under the Balaban small-field fluctuation bound `vec3NormSq F ≤ C_sf * √(gSq b₀ g₀Sq k)`
    (i.e. `‖F‖ ≤ √C_sf · g_k^{1/2}`), the exact non-Abelian `SU(2)` quartic Wilson remainder
    at running coupling `g_k = √(gSq b₀ g₀Sq k)` obeys the 2-loop bound:
      `wilsonQuarticRemainder (Real.sqrt (gSq b₀ g₀Sq k)) F ≤ ((1 / 6) * C_sf ^ 2) * (gSq b₀ g₀Sq k) ^ 2`. -/
theorem wilsonQuarticRemainder_small_field_two_loop
    {b₀ g₀Sq C_sf : ℝ} (hb : 0 < b₀) (hg : 0 < g₀Sq)
    (k : ℕ) (F : Fin 3 → ℝ)
    (hsf : vec3NormSq F ≤ C_sf * Real.sqrt (gSq b₀ g₀Sq k)) :
    wilsonQuarticRemainder (Real.sqrt (gSq b₀ g₀Sq k)) F ≤
      ((1 / 6 : ℝ) * C_sf ^ 2) * (gSq b₀ g₀Sq k) ^ 2 := by
  have hgk_pos : 0 < gSq b₀ g₀Sq k := gSq_pos hb hg k
  have hsqrt_pos : 0 < Real.sqrt (gSq b₀ g₀Sq k) := Real.sqrt_pos.mpr hgk_pos
  have hbase := (wilsonQuarticRemainder_bounds hsqrt_pos F).2
  have hsq_sqrt : (Real.sqrt (gSq b₀ g₀Sq k)) ^ 2 = gSq b₀ g₀Sq k :=
    Real.sq_sqrt hgk_pos.le
  have hFsq : (vec3NormSq F) ^ 2 ≤ C_sf ^ 2 * gSq b₀ g₀Sq k := by
    have hpow := pow_le_pow_left₀ (vec3NormSq_nonneg F) hsf 2
    rw [mul_pow, hsq_sqrt] at hpow
    exact hpow
  have h_nn_coef : 0 ≤ (1 / 6 : ℝ) * gSq b₀ g₀Sq k := by positivity
  calc
    wilsonQuarticRemainder (Real.sqrt (gSq b₀ g₀Sq k)) F
        ≤ (1 / 6 : ℝ) * (Real.sqrt (gSq b₀ g₀Sq k)) ^ 2 * (vec3NormSq F) ^ 2 := hbase
    _ = ((1 / 6 : ℝ) * gSq b₀ g₀Sq k) * (vec3NormSq F) ^ 2 := by rw [hsq_sqrt]
    _ ≤ ((1 / 6 : ℝ) * gSq b₀ g₀Sq k) * (C_sf ^ 2 * gSq b₀ g₀Sq k) :=
        mul_le_mul_of_nonneg_left hFsq h_nn_coef
    _ = ((1 / 6 : ℝ) * C_sf ^ 2) * (gSq b₀ g₀Sq k) ^ 2 := by ring

/-- **All-Scale Summability of the Derived Small-Field Quartic Wilson Remainder:**
    Along the 4D `SU(2)` 1-loop asymptotic-freedom running coupling `gSq (ymBeta0 2) g₀Sq k`,
    for any family of Lie-algebra curvatures `F : ℕ → Fin 3 → ℝ` obeying the Balaban
    small-field cutoff `vec3NormSq (F k) ≤ C_sf * √(gSq (ymBeta0 2) g₀Sq k)`, the exact
    quartic Wilson remainder is summable across ALL RG scales `k : ℕ`. -/
theorem summable_wilson_small_field_two_loop
    {g₀Sq C_sf : ℝ} (hg : 0 < g₀Sq)
    (F : ℕ → Fin 3 → ℝ)
    (hsf : ∀ k : ℕ, vec3NormSq (F k) ≤ C_sf * Real.sqrt (gSq (ymBeta0 2) g₀Sq k)) :
    Summable (fun k : ℕ =>
      wilsonQuarticRemainder (Real.sqrt (gSq (ymBeta0 2) g₀Sq k)) (F k)) := by
  have hdom : Summable (fun k : ℕ =>
      ((1 / 6 : ℝ) * C_sf ^ 2) * (gSq (ymBeta0 2) g₀Sq k) ^ 2) :=
    (summable_gSq_sq ymBeta0_two_pos hg).mul_left ((1 / 6 : ℝ) * C_sf ^ 2)
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hdom
  · have hsqrt_pos : 0 < Real.sqrt (gSq (ymBeta0 2) g₀Sq k) :=
      Real.sqrt_pos.mpr (gSq_pos ymBeta0_two_pos hg k)
    exact (wilsonQuarticRemainder_bounds hsqrt_pos (F k)).1
  · exact wilsonQuarticRemainder_small_field_two_loop ymBeta0_two_pos hg k (F k) (hsf k)

end SmallFieldTwoLoopSummability

-- ============================================================================
-- Section 3: Joint Small-Field (O(g_k⁴)) + 4D Chessboard Large-Field
--            (O(exp(-c / g_k²))) Balaban RG Survival Closure
-- ============================================================================

section JointSmallAndLargeFieldRGClosure

/-- **Joint Small-Field (`O(g_k⁴)`) + 4D Chessboard Large-Field (`O(exp(-c / g_k²))`)
    Balaban RG Survival Closure for 4D `SU(2)`:**
    Discharges BOTH error channels of `BalabanSmallLargeFieldRG.suN_balaban_continuum_mass_gap_survival`
    (`N = 2`) by quantities built from the continuous `SU(2)` Wilson action (the
    matching/free-energy/dominance inputs `hmatch`, `hfe`, `hdom`, `hplaq`, `hsf` and the
    per-scale loss bound remain hypotheses):
    - Small-field channel: exact non-Abelian `SU(2)` quartic Wilson action remainder
      `wilsonQuarticRemainder (Real.sqrt (gSq (ymBeta0 2) g₀Sq k)) (F k)` under the Balaban
      small-field fluctuation cutoff `vec3NormSq (F k) ≤ C_sf * √(gSq (ymBeta0 2) g₀Sq k)`,
    - Large-field channel: 4D multi-plaquette chessboard cluster probability
      `|(T k).E (subsetAssign (oneObs k) (I k) (S k))|` via
      `WilsonMultiscaleRGAndCrossoverBridge.wilson_4d_chessboard_le_largeFieldErr`.
    Whenever the per-scale mass-gap loss `ε k` is bounded by the sum of these two derived
    channels, there exists a UV starting scale `k₀` such that any multiscale mass-gap sequence
    `m_gap` (an arbitrary real sequence, not tied to an operator spectrum) with
    `m_gap k₀ > 0` and `(1 - ε k) * m_gap k ≤ m_gap (k + 1)` obeys the strictly
    positive, scale-uniform lower bound:
      `0 < m_gap k₀ * Real.exp (-2 * ∑' j, ε (k₀ + j)) ≤ m_gap k` for all `k ≥ k₀`. -/
theorem su2_joint_small_and_large_field_rg_survival
    {k₀ k₁ k₂ k₃ : ℕ → ℕ} {A : ℕ → Type*}
    (T : ∀ k, ReflectionPositiveTorus4D (k₀ k) (k₁ k) (k₂ k) (k₃ k) (A k))
    (oneObs I : ∀ k, A k)
    (hnorm : ∀ k, (T k).E (fun _ => oneObs k) = 1)
    (L : ℕ → MathIR.YM.SU2WilsonLatticeMeasureAndTransfer.WilsonLattice)
    [∀ k, MeasurableSpace (MathIR.YM.SU2WilsonLatticeMeasureAndTransfer.LinkConfig (L k))]
    (ν : ∀ k, Measure (MathIR.YM.SU2WilsonLatticeMeasureAndTransfer.LinkConfig (L k)))
    [∀ k, IsFiniteMeasure (ν k)]
    {g₀Sq C_sf C_sf_geom ε_lf c_p θ C_lf_geom : ℝ} {m : ℕ}
    (hg : 0 < g₀Sq) (hCsf_geom : 0 ≤ C_sf_geom)
    (hε : 0 < ε_lf) (hcp : 0 < c_p) (hθ : 0 < θ) (hClf_geom : 0 ≤ C_lf_geom) (hm : 1 ≤ m)
    (F : ℕ → Fin 3 → ℝ)
    (hsf : ∀ k : ℕ, vec3NormSq (F k) ≤ C_sf * Real.sqrt (gSq (ymBeta0 2) g₀Sq k))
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
        balabanErr (C_sf_geom * ((1 / 6 : ℝ) * C_sf ^ 2)) C_lf_geom
          (4 * θ * c_p * (m : ℝ) * ε_lf) (ymBeta0 2) g₀Sq k ≤ 1 / 2) ∧
      ∀ (m_gap ε : ℕ → ℝ),
        0 < m_gap k_uv →
        (∀ k : ℕ, 0 ≤ ε k) →
        (∀ k : ℕ,
          ε k ≤ C_sf_geom * wilsonQuarticRemainder (Real.sqrt (gSq (ymBeta0 2) g₀Sq k)) (F k) +
            C_lf_geom * |(T k).E (subsetAssign (oneObs k) (I k) (S k))|) →
        (∀ k : ℕ, (1 - ε k) * m_gap k ≤ m_gap (k + 1)) →
        0 < m_gap k_uv * Real.exp (-2 * ∑' j, ε (k_uv + j)) ∧
        ∀ k ≥ k_uv, m_gap k_uv * Real.exp (-2 * ∑' j, ε (k_uv + j)) ≤ m_gap k := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hc_pos : 0 < 4 * θ * c_p * (m : ℝ) * ε_lf := by positivity
  obtain ⟨k_uv, hk_uv, hsurv⟩ :=
    suN_balaban_continuum_mass_gap_survival (N := 2) (by decide)
      (C_pert := C_sf_geom * ((1 / 6 : ℝ) * C_sf ^ 2)) (C_lf := C_lf_geom)
      (c := 4 * θ * c_p * (m : ℝ) * ε_lf) hc_pos hg
  refine ⟨k_uv, hk_uv, ?_⟩
  intro m_gap ε hmk hε_nn hε_joint hstep
  refine hsurv m_gap ε hmk hε_nn ?_ hstep
  intro k
  have hsf_k := wilsonQuarticRemainder_small_field_two_loop ymBeta0_two_pos hg k (F k) (hsf k)
  have hsf_mul := mul_le_mul_of_nonneg_left hsf_k hCsf_geom
  have hcb_k := wilson_4d_chessboard_le_largeFieldErr (T k) (oneObs k) (I k) (hnorm k)
    (L k) (ν k) hg hε hcp hθ k (hZ k) (hint k) (hmatch k) (hplaq k) (hfe k) (hdom k)
    (S k) (hmS k)
  have hcb_mul := mul_le_mul_of_nonneg_left hcb_k hClf_geom
  unfold balabanErr
  linarith [hε_joint k]

end JointSmallAndLargeFieldRGClosure

-- ============================================================================
-- Axiom Audit
-- ============================================================================

#print axioms su2Exp
#print axioms su2Exp_re
#print axioms cos_quartic_remainder_bounds
#print axioms wilsonQuarticRemainder_bounds
#print axioms wilsonQuarticRemainder_small_field_two_loop
#print axioms summable_wilson_small_field_two_loop
#print axioms su2_joint_small_and_large_field_rg_survival

end MathIR.YM.WilsonSmallFieldTwoLoopRGBridge
