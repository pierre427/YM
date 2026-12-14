/-
  MathIR/YM/SU2WeylCharacterBridge.lean
  -------------------------------------
  Continuous Analytic SU(2) Weyl Character-Expansion Foundation
  (Mathlib + MathIR bridge behind `P0.3-all-order-nonabelian-majorant`).

  Mathematical scope (what IS proved in Lean 4.32.0 + Mathlib):
    1. Continuous SU(2) Weyl class-function Haar integration on `[0, π]`:
       - `su2WeylAvg f := (2 / π) * ∫ θ in 0..π, f θ * (sin θ)^2`.
       - Exact normalization `su2WeylAvg (fun _ => 1) = 1`.
       - Linearity, monotonicity, nonnegativity, triangle bound `|su2WeylAvg f| ≤ su2WeylAvg |f|`,
         reflection symmetry `su2WeylAvg (fun θ => f (π - θ)) = su2WeylAvg f`, and strict positivity
         for continuous nonnegative functions positive somewhere on `(0, π)`.
    2. Exact SU(2) irreducible characters `su2Char n θ` (`n = 2j ∈ ℕ`, irrep dimension `n + 1`):
       - Defined smoothly everywhere on `ℝ` via the Chebyshev-of-the-second-kind recurrence,
         avoiding removable `0/0` singularities at `θ = 0, π`.
       - Exact Weyl character formula `su2Char n θ * sin θ = sin ((n + 1) * θ)`.
       - Value at the group identity `su2Char n 0 = n + 1` and reflection parity
         `su2Char n (π - θ) = (-1)^n * su2Char n θ`.
       - Sharp uniform bound `|su2Char n θ| ≤ n + 1` for all `θ ∈ ℝ`, and strict interior bound
         `|su2Char n θ| < n + 1` for all `n ≥ 1` and `θ ∈ (0, π)`.
       - Exact Clebsch–Gordan tensor-product rule
         `su2Char 1 θ * su2Char (n + 1) θ = su2Char (n + 2) θ + su2Char n θ`.
    3. Exact continuous SU(2) character orthogonality (Peter–Weyl for class functions):
       - `su2Char_orthogonality`: for all `m n : ℕ`,
         `su2WeylAvg (fun θ => su2Char m θ * su2Char n θ) = if m = n then 1 else 0`.
       - Corollary `su2WeylAvg_su2Char_eq_zero`: `su2WeylAvg (su2Char n) = 0` for all `n ≥ 1`.
    4. Analytic Wilson plaquette Boltzmann weight and character ratios `u_n(β)`:
       - `wilsonCharCoeff β n := su2WeylAvg (fun θ => exp (β * cos θ) * su2Char n θ)`.
       - `wilsonCharRatio β n := wilsonCharCoeff β n / ((n + 1) * wilsonCharCoeff β 0)`.
       - Exact positivity & uniform lower bound `1 ≤ wilsonCharCoeff β 0` for all `β : ℝ`.
       - Exact Bessel / integration-by-parts identity
         `β * wilsonCharCoeff β n = (2 * (n + 1) / π) * ∫ θ in 0..π, exp (β * cos θ) * cos ((n + 1) * θ)`.
       - Strict contraction `|wilsonCharRatio β n| < 1` for all `β : ℝ` and all `n ≥ 1`.
       - Explicit strong-coupling bound `|wilsonCharRatio β n| ≤ exp β - 1` for all `0 ≤ β` and `n ≥ 1`.
    5. Direct strong-coupling Kotecký–Preiss (KP) threshold:
       - `strong_coupling_kp_contraction`: for any finite KP growth constant `K > 0`, with the
         explicit coupling threshold `β₀ = log (1 + 1 / (2 * K)) > 0`, every coupling `0 ≤ β ≤ β₀`
         and every nontrivial irrep `n ≥ 1` satisfies `K * |wilsonCharRatio β n| ≤ 1 / 2 < 1`.

  What this module does NOT establish (`what_it_does_not_establish`):
    - It does not construct the full 3D Lie-group Haar measure on `SU(2) ≅ S³` or prove the Weyl
      integration formula reducing `∫_{SU(2)} f(U) dU` to `su2WeylAvg`; it works directly with the
      standard Weyl class-function density `(2 / π) sin² θ dθ` on `[0, π]`.
    - It does not prove completeness (Plancherel / Peter–Weyl density) of `{su2Char n}` in `L²([0, π])`
      or pointwise convergence of the infinite character series `∑_n (n + 1) c_n(β) χ_n(θ) = exp(β cos θ)`.
    - It does not formalize the full multi-plaquette lattice polymer expansion, cluster-expansion
      convergence in `4D` `SU(2)` Yang–Mills, or the continuum mass gap; it discharges the single-plaquette
      analytic `SU(2)` character orthogonality and strong-coupling `u_n(β)` contraction inputs.
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set

namespace MathIR.YM.SU2WeylCharacter

-- ============================================================================
-- 1. Continuous SU(2) Weyl Class-Function Haar Integration on [0, π]
-- ============================================================================

/-- Normalized SU(2) Weyl class-function expectation on `[0, π]` with respect to the
    Weyl measure `(2 / π) sin²(θ) dθ`. -/
noncomputable def su2WeylAvg (f : ℝ → ℝ) : ℝ :=
  (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f θ * (Real.sin θ) ^ 2

/-- Elementary integral `∫_0^π sin²(θ) dθ = π / 2`. -/
theorem integral_sin_sq_zero_pi :
    ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 2 = Real.pi / 2 := by
  let F : ℝ → ℝ := fun θ => θ / 2 - Real.sin (2 * θ) / 4
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt F ((Real.sin θ) ^ 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2 : ℝ) θ :=
      (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
    have h3 : HasDerivAt (fun x : ℝ => Real.sin (2 * x)) (Real.cos (2 * θ) * 2) θ :=
      (Real.hasDerivAt_sin (2 * θ)).comp θ h2
    have h4 : HasDerivAt (fun x : ℝ => Real.sin (2 * x) / 4) ((Real.cos (2 * θ) * 2) / 4) θ :=
      h3.div_const 4
    have h5 := h1.sub h4
    have hEq : (1 / 2 : ℝ) - (Real.cos (2 * θ) * 2) / 4 = (Real.sin θ) ^ 2 := by
      rw [Real.cos_two_mul']
      have hsc := Real.sin_sq_add_cos_sq θ
      linarith
    rwa [hEq] at h5
  have hint : IntervalIntegrable (fun θ => (Real.sin θ) ^ 2) volume 0 Real.pi :=
    (Real.continuous_sin.pow 2).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F, Real.sin_two_mul, Real.sin_pi]

/-- Exact normalization of the SU(2) Weyl Haar average: `su2WeylAvg (fun _ => 1) = 1`. -/
theorem su2WeylAvg_one : su2WeylAvg (fun _ => 1) = 1 := by
  unfold su2WeylAvg
  simp only [one_mul, integral_sin_sq_zero_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Constant scaling of `su2WeylAvg`. -/
theorem su2WeylAvg_const_mul (c : ℝ) (f : ℝ → ℝ) :
    su2WeylAvg (fun θ => c * f θ) = c * su2WeylAvg f := by
  unfold su2WeylAvg
  have h : (fun θ => (c * f θ) * (Real.sin θ) ^ 2) = fun θ => c * (f θ * (Real.sin θ) ^ 2) := by
    funext θ; ring
  rw [h, intervalIntegral.integral_const_mul]
  ring

/-- Weyl average of a constant function equals that constant. -/
theorem su2WeylAvg_const (c : ℝ) : su2WeylAvg (fun _ => c) = c := by
  have h := su2WeylAvg_const_mul c (fun _ => 1)
  simpa [su2WeylAvg_one] using h

/-- Additivity of `su2WeylAvg` for interval-integrable functions. -/
theorem su2WeylAvg_add {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun θ => f θ * (Real.sin θ) ^ 2) volume 0 Real.pi)
    (hg : IntervalIntegrable (fun θ => g θ * (Real.sin θ) ^ 2) volume 0 Real.pi) :
    su2WeylAvg (fun θ => f θ + g θ) = su2WeylAvg f + su2WeylAvg g := by
  unfold su2WeylAvg
  have h : (fun θ => (f θ + g θ) * (Real.sin θ) ^ 2) =
      fun θ => f θ * (Real.sin θ) ^ 2 + g θ * (Real.sin θ) ^ 2 := by
    funext θ; ring
  rw [h, intervalIntegral.integral_add hf hg]
  ring

/-- Subtraction of `su2WeylAvg` for interval-integrable functions. -/
theorem su2WeylAvg_sub {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun θ => f θ * (Real.sin θ) ^ 2) volume 0 Real.pi)
    (hg : IntervalIntegrable (fun θ => g θ * (Real.sin θ) ^ 2) volume 0 Real.pi) :
    su2WeylAvg (fun θ => f θ - g θ) = su2WeylAvg f - su2WeylAvg g := by
  unfold su2WeylAvg
  have h : (fun θ => (f θ - g θ) * (Real.sin θ) ^ 2) =
      fun θ => f θ * (Real.sin θ) ^ 2 - g θ * (Real.sin θ) ^ 2 := by
    funext θ; ring
  rw [h, intervalIntegral.integral_sub hf hg]
  ring

/-- Nonnegativity of `su2WeylAvg` for functions nonnegative on `[0, π]`. -/
theorem su2WeylAvg_nonneg {f : ℝ → ℝ} (hf : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ f θ) :
    0 ≤ su2WeylAvg f := by
  unfold su2WeylAvg
  apply mul_nonneg
  · positivity
  · apply intervalIntegral.integral_nonneg Real.pi_pos.le
    intro θ hθ
    exact mul_nonneg (hf θ hθ) (sq_nonneg _)

/-- Monotonicity of `su2WeylAvg` for interval-integrable functions on `[0, π]`. -/
theorem su2WeylAvg_mono {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun θ => f θ * (Real.sin θ) ^ 2) volume 0 Real.pi)
    (hg : IntervalIntegrable (fun θ => g θ * (Real.sin θ) ^ 2) volume 0 Real.pi)
    (hle : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, f θ ≤ g θ) :
    su2WeylAvg f ≤ su2WeylAvg g := by
  unfold su2WeylAvg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_on Real.pi_pos.le hf hg
  intro θ hθ
  exact mul_le_mul_of_nonneg_right (hle θ hθ) (sq_nonneg _)

/-- Triangle inequality for `su2WeylAvg`: `|su2WeylAvg f| ≤ su2WeylAvg |f|`. -/
theorem abs_su2WeylAvg_le {f : ℝ → ℝ}
    (hf : Continuous f) :
    |su2WeylAvg f| ≤ su2WeylAvg (fun θ => |f θ|) := by
  have hint_f : IntervalIntegrable (fun θ => f θ * (Real.sin θ) ^ 2) volume 0 Real.pi :=
    (hf.mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
  have hint_abs : IntervalIntegrable (fun θ => |f θ| * (Real.sin θ) ^ 2) volume 0 Real.pi :=
    (hf.abs.mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
  have h1 : su2WeylAvg f ≤ su2WeylAvg (fun θ => |f θ|) :=
    su2WeylAvg_mono hint_f hint_abs (fun θ _ => le_abs_self (f θ))
  have h2 : su2WeylAvg (fun θ => -f θ) ≤ su2WeylAvg (fun θ => |f θ|) :=
    su2WeylAvg_mono ((hf.neg.mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi)
      hint_abs (fun θ _ => neg_le_abs (f θ))
  have hneg : su2WeylAvg (fun θ => -f θ) = -su2WeylAvg f := by
    have h := su2WeylAvg_const_mul (-1 : ℝ) f
    simpa using h
  rw [hneg] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Reflection symmetry of the SU(2) Weyl Haar integral under `θ ↦ π - θ`. -/
theorem su2WeylAvg_pi_sub (f : ℝ → ℝ) :
    su2WeylAvg (fun θ => f (Real.pi - θ)) = su2WeylAvg f := by
  unfold su2WeylAvg
  congr 1
  have hsin : (fun θ => f (Real.pi - θ) * (Real.sin θ) ^ 2) =
      fun θ => f (Real.pi - θ) * (Real.sin (Real.pi - θ)) ^ 2 := by
    funext θ
    rw [Real.sin_pi_sub]
  rw [hsin]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun x => f x * (Real.sin x) ^ 2) Real.pi (a := (0 : ℝ)) (b := Real.pi)
  simpa using hcomp

/-- Strict positivity of `su2WeylAvg` for a continuous nonnegative function that is
    strictly positive at some interior point `θ₀ ∈ (0, π)`. -/
theorem su2WeylAvg_pos_of_continuous {f : ℝ → ℝ}
    (hcont : Continuous f)
    (hnonneg : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ f θ)
    (hpos : ∃ θ₀ ∈ Set.Ioo (0 : ℝ) Real.pi, 0 < f θ₀) :
    0 < su2WeylAvg f := by
  rcases hpos with ⟨θ₀, hθ₀, hfpos⟩
  unfold su2WeylAvg
  apply mul_pos (by positivity)
  have hgcont : ContinuousOn (fun θ => f θ * (Real.sin θ) ^ 2) (Set.Icc 0 Real.pi) :=
    (hcont.mul (Real.continuous_sin.pow 2)).continuousOn
  have hgnonneg : ∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi, 0 ≤ f θ * (Real.sin θ) ^ 2 :=
    fun θ hθ => mul_nonneg (hnonneg θ ⟨hθ.1.le, hθ.2⟩) (sq_nonneg _)
  have hsin_pos : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀.1 hθ₀.2
  have hgpos : 0 < f θ₀ * (Real.sin θ₀) ^ 2 := mul_pos hfpos (sq_pos_of_pos hsin_pos)
  exact intervalIntegral.integral_pos Real.pi_pos hgcont hgnonneg ⟨θ₀, ⟨hθ₀.1.le, hθ₀.2.le⟩, hgpos⟩

-- ============================================================================
-- 2. Exact SU(2) Irreducible Characters χ_n(θ) (n = 2j ∈ ℕ, dim = n + 1)
-- ============================================================================

/-- Exact SU(2) irreducible character `χ_n(θ)` (`n = 2j ∈ ℕ`, dimension `n + 1`),
    defined everywhere smoothly on `ℝ` via the Chebyshev-of-the-second-kind recurrence. -/
noncomputable def su2Char : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, θ => 2 * Real.cos θ
  | n + 2, θ => 2 * Real.cos θ * su2Char (n + 1) θ - su2Char n θ

/-- Every SU(2) character `su2Char n` is continuous on `ℝ`. -/
theorem continuous_su2Char : ∀ n : ℕ, Continuous (su2Char n)
  | 0 => continuous_const
  | 1 => continuous_const.mul Real.continuous_cos
  | n + 2 =>
    ((continuous_const.mul Real.continuous_cos).mul (continuous_su2Char (n + 1))).sub
      (continuous_su2Char n)

/-- **Weyl Character Formula:** `su2Char n θ * sin θ = sin ((n + 1) * θ)` for all `n : ℕ, θ : ℝ`. -/
theorem su2Char_mul_sin : ∀ (n : ℕ) (θ : ℝ),
    su2Char n θ * Real.sin θ = Real.sin ((n + 1 : ℕ) * θ)
  | 0, θ => by simp [su2Char]
  | 1, θ => by
    simp only [su2Char]
    have h2 : ((1 + 1 : ℕ) : ℝ) * θ = 2 * θ := by norm_num
    rw [h2, Real.sin_two_mul]
    ring
  | n + 2, θ => by
    simp only [su2Char]
    have h1 := su2Char_mul_sin (n + 1) θ
    have h0 := su2Char_mul_sin n θ
    have hlhs :
        (2 * Real.cos θ * su2Char (n + 1) θ - su2Char n θ) * Real.sin θ =
          2 * Real.cos θ * (su2Char (n + 1) θ * Real.sin θ) - su2Char n θ * Real.sin θ := by
      ring
    rw [hlhs, h1, h0]
    have hadd : ((n + 2 + 1 : ℕ) : ℝ) * θ = ((n + 1 + 1 : ℕ) : ℝ) * θ + θ := by
      push_cast; ring
    have hsub : ((n + 1 : ℕ) : ℝ) * θ = ((n + 1 + 1 : ℕ) : ℝ) * θ - θ := by
      push_cast; ring
    rw [hadd, hsub, Real.sin_add, Real.sin_sub]
    ring

/-- Value of `su2Char n` at the group identity `θ = 0`: `su2Char n 0 = n + 1` (irrep dimension). -/
theorem su2Char_zero : ∀ n : ℕ, su2Char n 0 = (n + 1 : ℝ)
  | 0 => by simp [su2Char]
  | 1 => by simp [su2Char]; norm_num
  | n + 2 => by
    simp only [su2Char, Real.cos_zero, su2Char_zero (n + 1), su2Char_zero n]
    push_cast
    ring

/-- Reflection parity of `su2Char n` under `θ ↦ π - θ`. -/
theorem su2Char_pi_sub : ∀ (n : ℕ) (θ : ℝ),
    su2Char n (Real.pi - θ) = (-1 : ℝ) ^ n * su2Char n θ
  | 0, _ => by simp [su2Char]
  | 1, θ => by simp [su2Char, Real.cos_pi_sub]
  | n + 2, θ => by
    simp only [su2Char, Real.cos_pi_sub, su2Char_pi_sub (n + 1) θ, su2Char_pi_sub n θ]
    ring

/-- **Exact Clebsch–Gordan product rule:**
    `χ₁(θ) * χ_{n+1}(θ) = χ_{n+2}(θ) + χ_n(θ)`. -/
theorem su2Char_one_mul (n : ℕ) (θ : ℝ) :
    su2Char 1 θ * su2Char (n + 1) θ = su2Char (n + 2) θ + su2Char n θ := by
  simp only [su2Char]
  ring

/-- Trigonometric step identity `su2Char (n + 1) θ = su2Char n θ * cos θ + cos ((n + 1) * θ)`. -/
theorem su2Char_succ_eq (n : ℕ) (θ : ℝ) :
    su2Char (n + 1) θ = su2Char n θ * Real.cos θ + Real.cos ((n + 1 : ℕ) * θ) := by
  induction n with
  | zero =>
    simp [su2Char]
    ring
  | succ k ih =>
    have hrec : su2Char (k + 2) θ = 2 * Real.cos θ * su2Char (k + 1) θ - su2Char k θ := rfl
    have hsin := su2Char_mul_sin k θ
    have hsc := Real.sin_sq_add_cos_sq θ
    have hcos_add :
        Real.cos ((k + 1 + 1 : ℕ) * θ) =
          Real.cos ((k + 1 : ℕ) * θ) * Real.cos θ - Real.sin ((k + 1 : ℕ) * θ) * Real.sin θ := by
      have harg : ((k + 1 + 1 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by
        push_cast; ring
      rw [harg, Real.cos_add]
    rw [hrec, hcos_add, ← hsin]
    have haux : Real.cos θ * su2Char (k + 1) θ - su2Char k θ =
        Real.cos ((k + 1 : ℕ) * θ) * Real.cos θ - su2Char k θ * Real.sin θ * Real.sin θ := by
      rw [ih]
      linear_combination su2Char k θ * hsc
    linarith

/-- Uniform character bound: `|su2Char n θ| ≤ n + 1` for all `n : ℕ` and `θ : ℝ`. -/
theorem abs_su2Char_le (n : ℕ) (θ : ℝ) : |su2Char n θ| ≤ (n + 1 : ℝ) := by
  induction n with
  | zero =>
    simp [su2Char]
  | succ k ih =>
    rw [su2Char_succ_eq]
    have h1 : |su2Char k θ * Real.cos θ + Real.cos ((k + 1 : ℕ) * θ)| ≤
        |su2Char k θ * Real.cos θ| + |Real.cos ((k + 1 : ℕ) * θ)| := abs_add_le _ _
    have h2 : |su2Char k θ * Real.cos θ| = |su2Char k θ| * |Real.cos θ| := abs_mul _ _
    have h3 : |su2Char k θ| * |Real.cos θ| ≤ (k + 1 : ℝ) * 1 :=
      mul_le_mul ih (Real.abs_cos_le_one θ) (abs_nonneg _) (by positivity)
    have h4 : |Real.cos ((k + 1 : ℕ) * θ)| ≤ 1 := Real.abs_cos_le_one _
    push_cast at h1 h4 ⊢
    linarith

/-- Strict interior character bound: for all `n ≥ 1` and every `θ ∈ (0, π)`,
    `|su2Char n θ| < n + 1`. -/
theorem abs_su2Char_lt_of_Ioo {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    |su2Char n θ| < (n + 1 : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hcos_lt : |Real.cos θ| < 1 := by
    rw [abs_lt]
    constructor
    · have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2
      rwa [Real.cos_pi] at hlt
    · have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1
      rwa [Real.cos_zero] at hlt
  rw [su2Char_succ_eq]
  have h1 : |su2Char k θ * Real.cos θ + Real.cos ((k + 1 : ℕ) * θ)| ≤
      |su2Char k θ| * |Real.cos θ| + |Real.cos ((k + 1 : ℕ) * θ)| := by
    simpa [abs_mul] using abs_add_le (su2Char k θ * Real.cos θ) (Real.cos ((k + 1 : ℕ) * θ))
  have h2 : |su2Char k θ| * |Real.cos θ| < (k + 1 : ℝ) := by
    have hk_le : |su2Char k θ| ≤ (k + 1 : ℝ) := abs_su2Char_le k θ
    have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    calc
      |su2Char k θ| * |Real.cos θ| ≤ (k + 1 : ℝ) * |Real.cos θ| :=
        mul_le_mul_of_nonneg_right hk_le (abs_nonneg _)
      _ < (k + 1 : ℝ) * 1 := mul_lt_mul_of_pos_left hcos_lt hk_pos
      _ = (k + 1 : ℝ) := mul_one _
  have h3 : |Real.cos ((k + 1 : ℕ) * θ)| ≤ 1 := Real.abs_cos_le_one _
  push_cast at h1 h3 ⊢
  linarith

-- ============================================================================
-- 3. Exact Continuous SU(2) Character Orthogonality (Peter–Weyl)
-- ============================================================================

/-- Elementary orthogonality integral: for any nonzero integer `k`, `∫_0^π cos(k * θ) dθ = 0`. -/
lemma integral_cos_int_mul_zero_pi (k : ℤ) (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) = 0 := by
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  let F : ℝ → ℝ := fun θ => Real.sin ((k : ℝ) * θ) / (k : ℝ)
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt F (Real.cos ((k : ℝ) * θ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x : ℝ => (k : ℝ) * x) (k : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (k : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => Real.sin ((k : ℝ) * x))
        (Real.cos ((k : ℝ) * θ) * (k : ℝ)) θ :=
      (Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ h1
    have h3 : HasDerivAt F ((Real.cos ((k : ℝ) * θ) * (k : ℝ)) / (k : ℝ)) θ :=
      h2.div_const (k : ℝ)
    rwa [mul_div_cancel_right₀ _ hkR] at h3
  have hint : IntervalIntegrable (fun θ => Real.cos ((k : ℝ) * θ)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F, Real.sin_int_mul_pi]

/-- **Exact Continuous SU(2) Character Orthogonality (Peter–Weyl for Class Functions):**
    For all `m n : ℕ`,
    `su2WeylAvg (fun θ => su2Char m θ * su2Char n θ) = if m = n then 1 else 0`. -/
theorem su2Char_orthogonality (m n : ℕ) :
    su2WeylAvg (fun θ => su2Char m θ * su2Char n θ) = if m = n then 1 else 0 := by
  unfold su2WeylAvg
  have hprod :
      (fun θ => (su2Char m θ * su2Char n θ) * (Real.sin θ) ^ 2) =
        fun θ =>
          (1 / 2 : ℝ) * Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) -
          (1 / 2 : ℝ) * Real.cos ((((m + n + 2 : ℕ) : ℤ) : ℝ) * θ) := by
    funext θ
    have hm := su2Char_mul_sin m θ
    have hn := su2Char_mul_sin n θ
    have h1 : (su2Char m θ * su2Char n θ) * (Real.sin θ) ^ 2 =
        (su2Char m θ * Real.sin θ) * (su2Char n θ * Real.sin θ) := by ring
    rw [h1, hm, hn]
    have hA : ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ)) * θ = ((m + 1 : ℕ) : ℝ) * θ - ((n + 1 : ℕ) : ℝ) * θ := by
      push_cast; ring
    have hB : (((m + n + 2 : ℕ) : ℤ) : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ + ((n + 1 : ℕ) : ℝ) * θ := by
      push_cast; ring
    rw [hA, hB, Real.cos_sub, Real.cos_add]
    ring
  rw [hprod]
  have hint1 : IntervalIntegrable
      (fun θ => (1 / 2 : ℝ) * Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ)) volume 0 Real.pi :=
    (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 Real.pi
  have hint2 : IntervalIntegrable
      (fun θ => (1 / 2 : ℝ) * Real.cos ((((m + n + 2 : ℕ) : ℤ) : ℝ) * θ)) volume 0 Real.pi :=
    (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hsum_ne : ((m + n + 2 : ℕ) : ℤ) ≠ 0 := by omega
  rw [integral_cos_int_mul_zero_pi ((m + n + 2 : ℕ) : ℤ) hsum_ne]
  by_cases hmn : m = n
  · subst hmn
    simp only [sub_self, Int.cast_zero, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one, mul_zero, ↓reduceIte]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  · have hdiff_ne : ((m : ℤ) - (n : ℤ) : ℤ) ≠ 0 := by omega
    rw [integral_cos_int_mul_zero_pi ((m : ℤ) - (n : ℤ) : ℤ) hdiff_ne]
    simp [hmn]

/-- Every nontrivial SU(2) character (`n ≥ 1`) has zero Weyl Haar average. -/
theorem su2WeylAvg_su2Char_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    su2WeylAvg (su2Char n) = 0 := by
  have h := su2Char_orthogonality 0 n
  have hne : (0 : ℕ) ≠ n := by omega
  simpa [su2Char, hne] using h

-- ============================================================================
-- 4. Analytic Wilson Plaquette Boltzmann Weight & Character Ratios u_n(β)
-- ============================================================================

/-- Wilson plaquette character-expansion coefficient `c_n(β) = ⟨exp(β cos θ) χ_n(θ)⟩_{SU(2)}`. -/
noncomputable def wilsonCharCoeff (β : ℝ) (n : ℕ) : ℝ :=
  su2WeylAvg (fun θ => Real.exp (β * Real.cos θ) * su2Char n θ)

/-- Normalized SU(2) Wilson character ratio `u_n(β) = c_n(β) / ((n + 1) c_0(β))`
    entering the non-Abelian Kotecký–Preiss polymer activity. -/
noncomputable def wilsonCharRatio (β : ℝ) (n : ℕ) : ℝ :=
  wilsonCharCoeff β n / ((n + 1 : ℝ) * wilsonCharCoeff β 0)

/-- Elementary `cosh` lower bound: `1 ≤ (exp x + exp (-x)) / 2` for all `x : ℝ`. -/
lemma one_le_avg_exp_neg_exp (x : ℝ) :
    1 ≤ (Real.exp x + Real.exp (-x)) / 2 := by
  have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  have h2 : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
  linarith

/-- Uniform lower bound `1 ≤ wilsonCharCoeff β 0` for all `β : ℝ`. -/
theorem one_le_wilsonCharCoeff_zero (β : ℝ) : 1 ≤ wilsonCharCoeff β 0 := by
  have hrefl : wilsonCharCoeff β 0 =
      su2WeylAvg (fun θ => Real.exp (-(β * Real.cos θ))) := by
    unfold wilsonCharCoeff
    have h1 := su2WeylAvg_pi_sub (fun θ => Real.exp (β * Real.cos θ) * su2Char 0 θ)
    rw [← h1]
    congr 1
    funext θ
    simp [su2Char, Real.cos_pi_sub]
  have hcont_pos : Continuous (fun θ => Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 2) :=
    (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_sin.pow 2)
  have hcont_neg : Continuous (fun θ => Real.exp (-(β * Real.cos θ)) * (Real.sin θ) ^ 2) :=
    (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos).neg).mul
      (Real.continuous_sin.pow 2)
  have havg : wilsonCharCoeff β 0 =
      su2WeylAvg (fun θ => (Real.exp (β * Real.cos θ) + Real.exp (-(β * Real.cos θ))) / 2) := by
    have hsum : wilsonCharCoeff β 0 + wilsonCharCoeff β 0 =
        su2WeylAvg (fun θ => Real.exp (β * Real.cos θ) + Real.exp (-(β * Real.cos θ))) := by
      have h0 : wilsonCharCoeff β 0 = su2WeylAvg (fun θ => Real.exp (β * Real.cos θ)) := by
        simp [wilsonCharCoeff, su2Char]
      conv_lhs => rw [h0]
      conv_lhs => arg 2; rw [← h0, hrefl]
      exact (su2WeylAvg_add (hcont_pos.intervalIntegrable 0 Real.pi)
        (hcont_neg.intervalIntegrable 0 Real.pi)).symm
    have hdiv : (fun θ => (Real.exp (β * Real.cos θ) + Real.exp (-(β * Real.cos θ))) / 2) =
        fun θ => (1 / 2 : ℝ) * (Real.exp (β * Real.cos θ) + Real.exp (-(β * Real.cos θ))) := by
      funext θ; ring
    rw [hdiv, su2WeylAvg_const_mul, ← hsum]
    ring
  rw [havg, ← su2WeylAvg_one]
  apply su2WeylAvg_mono
  · exact (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
  · have hc : Continuous (fun θ =>
        ((Real.exp (β * Real.cos θ) + Real.exp (-(β * Real.cos θ))) / 2) * (Real.sin θ) ^ 2) :=
      (((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).add
        (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos).neg)).div_const 2).mul
        (Real.continuous_sin.pow 2)
    exact hc.intervalIntegrable 0 Real.pi
  · intro θ _
    exact one_le_avg_exp_neg_exp (β * Real.cos θ)

/-- Strict positivity of the partition-function coefficient `wilsonCharCoeff β 0 > 0`. -/
theorem wilsonCharCoeff_zero_pos (β : ℝ) : 0 < wilsonCharCoeff β 0 :=
  lt_of_lt_of_le zero_lt_one (one_le_wilsonCharCoeff_zero β)

/-- Trivial-irrep normalization `wilsonCharRatio β 0 = 1`. -/
theorem wilsonCharRatio_zero (β : ℝ) : wilsonCharRatio β 0 = 1 := by
  unfold wilsonCharRatio
  have hpos := wilsonCharCoeff_zero_pos β
  simp only [Nat.cast_zero, zero_add, one_mul]
  exact div_self hpos.ne'

/-- **Exact Bessel / Integration-by-Parts Identity for `wilsonCharCoeff β n`:**
    `β * c_n(β) = (2 (n + 1) / π) * ∫_0^π exp(β cos θ) cos((n + 1) θ) dθ`. -/
theorem wilsonCharCoeff_mul_beta_eq (β : ℝ) (n : ℕ) :
    β * wilsonCharCoeff β n =
      (2 * (n + 1 : ℝ) / Real.pi) *
        ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.cos ((n + 1 : ℕ) * θ) := by
  let F : ℝ → ℝ := fun θ => Real.exp (β * Real.cos θ) * Real.sin ((n + 1 : ℕ) * θ)
  let g1 : ℝ → ℝ := fun θ => Real.exp (β * Real.cos θ) * ((n + 1 : ℝ) * Real.cos ((n + 1 : ℕ) * θ))
  let g2 : ℝ → ℝ := fun θ => β * (Real.exp (β * Real.cos θ) * su2Char n θ * (Real.sin θ) ^ 2)
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt F (g1 θ - g2 θ) θ := by
    intro θ _
    have hcos : HasDerivAt (fun x : ℝ => β * Real.cos x) (β * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_cos θ).const_mul β
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (β * Real.cos x))
        (Real.exp (β * Real.cos θ) * (β * (-Real.sin θ))) θ :=
      hcos.exp
    have hlin : HasDerivAt (fun x : ℝ => ((n + 1 : ℕ) : ℝ) * x) ((n + 1 : ℕ) : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul ((n + 1 : ℕ) : ℝ)
    have hsin : HasDerivAt (fun x : ℝ => Real.sin ((n + 1 : ℕ) * x))
        (Real.cos ((n + 1 : ℕ) * θ) * ((n + 1 : ℕ) : ℝ)) θ :=
      (Real.hasDerivAt_sin ((n + 1 : ℕ) * θ)).comp θ hlin
    have hmul := hexp.mul hsin
    have hEq :
        Real.exp (β * Real.cos θ) * (β * (-Real.sin θ)) * Real.sin ((n + 1 : ℕ) * θ) +
          Real.exp (β * Real.cos θ) * (Real.cos ((n + 1 : ℕ) * θ) * ((n + 1 : ℕ) : ℝ)) =
        g1 θ - g2 θ := by
      simp only [g1, g2]
      rw [← su2Char_mul_sin n θ]
      push_cast
      ring
    rwa [hEq] at hmul
  have hint1 : IntervalIntegrable g1 volume 0 Real.pi := by
    have hc : Continuous g1 :=
      (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    exact hc.intervalIntegrable 0 Real.pi
  have hint2 : IntervalIntegrable g2 volume 0 Real.pi := by
    have hc : Continuous g2 :=
      continuous_const.mul
        (((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
          (continuous_su2Char n)).mul (Real.continuous_sin.pow 2))
    exact hc.intervalIntegrable 0 Real.pi
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
  have hF0 : F 0 = 0 := by simp [F]
  have hFpi : F Real.pi = 0 := by
    simp only [F]
    rw [Real.sin_nat_mul_pi, mul_zero]
  rw [hFpi, hF0, sub_self, intervalIntegral.integral_sub hint1 hint2] at hftc
  have heq_int : ∫ θ in (0 : ℝ)..Real.pi, g2 θ = ∫ θ in (0 : ℝ)..Real.pi, g1 θ := by
    linarith
  have hg1_pull :
      ∫ θ in (0 : ℝ)..Real.pi, g1 θ =
        (n + 1 : ℝ) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.exp (β * Real.cos θ) * Real.cos ((n + 1 : ℕ) * θ) := by
    have h : g1 = fun θ => (n + 1 : ℝ) * (Real.exp (β * Real.cos θ) * Real.cos ((n + 1 : ℕ) * θ)) := by
      funext θ; simp only [g1]; ring
    rw [h, intervalIntegral.integral_const_mul]
  have hg2_pull :
      ∫ θ in (0 : ℝ)..Real.pi, g2 θ =
        β * ∫ θ in (0 : ℝ)..Real.pi,
          (Real.exp (β * Real.cos θ) * su2Char n θ) * (Real.sin θ) ^ 2 := by
    have h : g2 = fun θ =>
        β * ((Real.exp (β * Real.cos θ) * su2Char n θ) * (Real.sin θ) ^ 2) := by
      funext θ; simp only [g2]
    rw [h, intervalIntegral.integral_const_mul]
  unfold wilsonCharCoeff su2WeylAvg
  calc
    β * ((2 / Real.pi) *
        ∫ θ in (0 : ℝ)..Real.pi, (Real.exp (β * Real.cos θ) * su2Char n θ) * (Real.sin θ) ^ 2)
      = (2 / Real.pi) * (β *
          ∫ θ in (0 : ℝ)..Real.pi, (Real.exp (β * Real.cos θ) * su2Char n θ) * (Real.sin θ) ^ 2) := by
        ring
    _ = (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, g2 θ := by rw [hg2_pull]
    _ = (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, g1 θ := by rw [heq_int]
    _ = (2 / Real.pi) * ((n + 1 : ℝ) *
          ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.cos ((n + 1 : ℕ) * θ)) := by
        rw [hg1_pull]
    _ = (2 * (n + 1 : ℝ) / Real.pi) *
          ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.cos ((n + 1 : ℕ) * θ) := by
        ring

/-- **Strict Contraction for All Couplings (`n ≥ 1`):**
    For EVERY `β : ℝ` and EVERY nontrivial irrep `n ≥ 1`, `|wilsonCharRatio β n| < 1`. -/
theorem abs_wilsonCharRatio_lt_one (β : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    |wilsonCharRatio β n| < 1 := by
  have hden_pos : 0 < (n + 1 : ℝ) * wilsonCharCoeff β 0 :=
    mul_pos (by positivity) (wilsonCharCoeff_zero_pos β)
  unfold wilsonCharRatio
  rw [abs_div, abs_of_pos hden_pos, div_lt_one hden_pos]
  have hcont_prod : Continuous (fun θ => Real.exp (β * Real.cos θ) * su2Char n θ) :=
    (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul (continuous_su2Char n)
  have htri : |wilsonCharCoeff β n| ≤
      su2WeylAvg (fun θ => Real.exp (β * Real.cos θ) * |su2Char n θ|) := by
    have h := abs_su2WeylAvg_le hcont_prod
    have habs : (fun θ => |Real.exp (β * Real.cos θ) * su2Char n θ|) =
        fun θ => Real.exp (β * Real.cos θ) * |su2Char n θ| := by
      funext θ
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    rwa [habs] at h
  have hgap_pos : 0 < su2WeylAvg (fun θ => Real.exp (β * Real.cos θ) * ((n + 1 : ℝ) - |su2Char n θ|)) := by
    apply su2WeylAvg_pos_of_continuous
    · exact (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
        (continuous_const.sub (continuous_su2Char n).abs)
    · intro θ _
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (abs_su2Char_le n θ))
    · refine ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
      apply mul_pos (Real.exp_pos _)
      exact sub_pos.mpr (abs_su2Char_lt_of_Ioo hn ⟨by positivity, by linarith [Real.pi_pos]⟩)
  have hcont_c0 : Continuous (fun θ => (Real.exp (β * Real.cos θ) * (n + 1 : ℝ)) * (Real.sin θ) ^ 2) :=
    ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul continuous_const).mul
      (Real.continuous_sin.pow 2)
  have hcont_abs : Continuous (fun θ => (Real.exp (β * Real.cos θ) * |su2Char n θ|) * (Real.sin θ) ^ 2) :=
    ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
      (continuous_su2Char n).abs).mul (Real.continuous_sin.pow 2)
  have hsub_eq :
      su2WeylAvg (fun θ => Real.exp (β * Real.cos θ) * ((n + 1 : ℝ) - |su2Char n θ|)) =
        (n + 1 : ℝ) * wilsonCharCoeff β 0 -
          su2WeylAvg (fun θ => Real.exp (β * Real.cos θ) * |su2Char n θ|) := by
    have hfun : (fun θ => Real.exp (β * Real.cos θ) * ((n + 1 : ℝ) - |su2Char n θ|)) =
        fun θ => Real.exp (β * Real.cos θ) * (n + 1 : ℝ) - Real.exp (β * Real.cos θ) * |su2Char n θ| := by
      funext θ; ring
    rw [hfun, su2WeylAvg_sub (hcont_c0.intervalIntegrable 0 Real.pi)
      (hcont_abs.intervalIntegrable 0 Real.pi)]
    have hmul : su2WeylAvg (fun θ => Real.exp (β * Real.cos θ) * (n + 1 : ℝ)) =
        (n + 1 : ℝ) * wilsonCharCoeff β 0 := by
      have hpull : (fun θ => Real.exp (β * Real.cos θ) * (n + 1 : ℝ)) =
          fun θ => (n + 1 : ℝ) * (Real.exp (β * Real.cos θ) * su2Char 0 θ) := by
        funext θ; simp [su2Char]; ring
      rw [hpull, su2WeylAvg_const_mul]
      rfl
    rw [hmul]
  linarith

/-- Elementary bound `|exp (β * cos θ) - 1| ≤ exp β - 1` for `0 ≤ β`. -/
lemma abs_exp_mul_cos_sub_one_le {β : ℝ} (hβ : 0 ≤ β) (θ : ℝ) :
    |Real.exp (β * Real.cos θ) - 1| ≤ Real.exp β - 1 := by
  have hcos_le : β * Real.cos θ ≤ β := by
    nlinarith [Real.cos_le_one θ]
  have hcos_ge : -β ≤ β * Real.cos θ := by
    nlinarith [Real.neg_one_le_cos θ]
  have hexp_le : Real.exp (β * Real.cos θ) ≤ Real.exp β := Real.exp_le_exp.mpr hcos_le
  have hexp_ge : Real.exp (-β) ≤ Real.exp (β * Real.cos θ) := Real.exp_le_exp.mpr hcos_ge
  have hcosh : 2 ≤ Real.exp β + Real.exp (-β) := by
    have h := one_le_avg_exp_neg_exp β
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- **Strong-Coupling Small-`β` Bound on `wilsonCharCoeff β n` (`n ≥ 1`):**
    For `0 ≤ β` and `n ≥ 1`, `|wilsonCharCoeff β n| ≤ (exp β - 1) * (n + 1)`. -/
theorem abs_wilsonCharCoeff_le_exp_sub_one {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 1 ≤ n) :
    |wilsonCharCoeff β n| ≤ (Real.exp β - 1) * (n + 1 : ℝ) := by
  have hshift : wilsonCharCoeff β n =
      su2WeylAvg (fun θ => (Real.exp (β * Real.cos θ) - 1) * su2Char n θ) := by
    have hfun : (fun θ => (Real.exp (β * Real.cos θ) - 1) * su2Char n θ) =
        fun θ => Real.exp (β * Real.cos θ) * su2Char n θ - su2Char n θ := by
      funext θ; ring
    have hc1 : Continuous (fun θ => (Real.exp (β * Real.cos θ) * su2Char n θ) * (Real.sin θ) ^ 2) :=
      ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
        (continuous_su2Char n)).mul (Real.continuous_sin.pow 2)
    have hc2 : Continuous (fun θ => su2Char n θ * (Real.sin θ) ^ 2) :=
      (continuous_su2Char n).mul (Real.continuous_sin.pow 2)
    rw [hfun, su2WeylAvg_sub (hc1.intervalIntegrable 0 Real.pi) (hc2.intervalIntegrable 0 Real.pi),
      su2WeylAvg_su2Char_eq_zero hn, sub_zero]
    rfl
  rw [hshift]
  have hcont : Continuous (fun θ => (Real.exp (β * Real.cos θ) - 1) * su2Char n θ) :=
    ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).sub continuous_const).mul
      (continuous_su2Char n)
  calc
    |su2WeylAvg (fun θ => (Real.exp (β * Real.cos θ) - 1) * su2Char n θ)|
      ≤ su2WeylAvg (fun θ => |(Real.exp (β * Real.cos θ) - 1) * su2Char n θ|) :=
        abs_su2WeylAvg_le hcont
    _ ≤ su2WeylAvg (fun _ => (Real.exp β - 1) * (n + 1 : ℝ)) := by
        apply su2WeylAvg_mono
        · exact (hcont.abs.mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
        · exact (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
        · intro θ _
          rw [abs_mul]
          exact mul_le_mul (abs_exp_mul_cos_sub_one_le hβ θ) (abs_su2Char_le n θ)
            (abs_nonneg _) (sub_nonneg.mpr (Real.one_le_exp hβ))
    _ = (Real.exp β - 1) * (n + 1 : ℝ) := su2WeylAvg_const _

/-- **Strong-Coupling Character Ratio Decay (`n ≥ 1`):**
    For all `0 ≤ β` and all nontrivial irreps `n ≥ 1`, `|wilsonCharRatio β n| ≤ exp β - 1`. -/
theorem abs_wilsonCharRatio_le_exp_sub_one {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 1 ≤ n) :
    |wilsonCharRatio β n| ≤ Real.exp β - 1 := by
  have hc0 : 1 ≤ wilsonCharCoeff β 0 := one_le_wilsonCharCoeff_zero β
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hden_pos : 0 < (n + 1 : ℝ) * wilsonCharCoeff β 0 := mul_pos hn_pos (lt_of_lt_of_le zero_lt_one hc0)
  unfold wilsonCharRatio
  rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  calc
    |wilsonCharCoeff β n| ≤ (Real.exp β - 1) * (n + 1 : ℝ) :=
      abs_wilsonCharCoeff_le_exp_sub_one hβ hn
    _ = (Real.exp β - 1) * ((n + 1 : ℝ) * 1) := by ring
    _ ≤ (Real.exp β - 1) * ((n + 1 : ℝ) * wilsonCharCoeff β 0) := by
        apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (Real.one_le_exp hβ))
        exact mul_le_mul_of_nonneg_left hc0 hn_pos.le

-- ============================================================================
-- 5. Direct Connection to Strong-Coupling Non-Abelian KP Criterion
-- ============================================================================

/-- **Strong-Coupling Non-Abelian Kotecký–Preiss Contraction Threshold:**
    For any finite KP polymer-entropy growth constant `K > 0`, with the explicit coupling
    threshold `β₀ = log (1 + 1 / (2 * K)) > 0`, every coupling `0 ≤ β ≤ β₀` and every
    nontrivial SU(2) irrep `n ≥ 1` satisfies `K * |wilsonCharRatio β n| ≤ 1 / 2 < 1`. -/
theorem strong_coupling_kp_contraction {K : ℝ} (hK : 0 < K) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, 0 ≤ β → β ≤ β₀ →
        ∀ n : ℕ, 1 ≤ n →
          K * |wilsonCharRatio β n| < 1 := by
  refine ⟨Real.log (1 + 1 / (2 * K)), ?_, ?_⟩
  · apply Real.log_pos
    have hpos : (0 : ℝ) < 1 / (2 * K) := by positivity
    linarith
  · intro β hβ0 hβle n hn
    have hratio : |wilsonCharRatio β n| ≤ Real.exp β - 1 :=
      abs_wilsonCharRatio_le_exp_sub_one hβ0 hn
    have hexp_le : Real.exp β ≤ 1 + 1 / (2 * K) := by
      calc
        Real.exp β ≤ Real.exp (Real.log (1 + 1 / (2 * K))) := Real.exp_le_exp.mpr hβle
        _ = 1 + 1 / (2 * K) := Real.exp_log (by positivity)
    have hmul : K * |wilsonCharRatio β n| ≤ K * (1 / (2 * K)) := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      linarith
    have hhalf : K * (1 / (2 * K)) = (1 / 2 : ℝ) := by
      field_simp
    linarith

end MathIR.YM.SU2WeylCharacter
