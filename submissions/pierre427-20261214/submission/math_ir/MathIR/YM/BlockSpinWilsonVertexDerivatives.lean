/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import MathIR.YM.BlockSpinWilsonIntegrabilityAndTightBounds

/-!
# 4D SU(2) 2^4-Block-Spin RG (Track B3, Wave 4): All-Order SU(2) Wilson Vertex Derivative Bounds

Proves concrete, zero-`sorry` all-order directional derivative bounds
`|∂^k (exp(-β R_cell(a)))| ≤ M₀ * C_vert^k * k!` for the real full-angle (`r = ‖a‖`)
`SU(2)` Wilson plaquette action and small-field Boltzmann vertex on `Ω_sf(β^(-3/8))`,
ready to feed Session 1's `BlockSpinBKARVertexExpansion` once both branches merge onto `main`:

1. **Real-to-Complex Cauchy Estimate Bridge (`abs_iteratedDeriv_real_le_of_entire`):**
   For any entire function `F : ℂ → ℂ` restricting to `g : ℝ → ℝ` (`F (t : ℂ) = (g t : ℂ)`),
   proves `iteratedDeriv k F (t : ℂ) = (iteratedDeriv k g t : ℂ)` and applies Mathlib's
   Cauchy estimate (`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`) to obtain
     `|iteratedDeriv k g 0| ≤ C * (1 / R)^k * k!`
   from a uniform bound `‖F ζ‖ ≤ C` on the circle `‖ζ‖ = R`.

2. **Entire Complex Extensions `cosHalfSq` and `sincHalfSq` on `ℂ`:**
   Because `cos(r/2)` and `sincHalf(r) = sin(r/2)/r` are entire power series in `u = r² = ∑ a_c²`
   (zero square-root singularity at `r = 0`), defines `cosHalfSq u` and `sincHalfSq u` on `ℂ`,
   proves `Differentiable ℂ` via `hasDerivAt_tsum_of_isPreconnected`, exact real restriction via
   `Complex.cos_eq_tsum` / `Complex.sin_eq_tsum`, and explicit complex Taylor bounds
   `‖cosHalfSq u‖ ≤ exp(‖u‖/4)`, `‖sincHalfSq u‖ ≤ (1/2) exp(‖u‖/4)`,
   `‖cosHalfSq u - (1 - u/8)‖ ≤ (1/192) ‖u‖²`, and `‖sincHalfSq u - 1/2‖ ≤ (1/24) ‖u‖` for `‖u‖ ≤ 1`.

3. **All-Order Bare Plaquette Derivative Bound (`abs_iteratedDeriv_wilsonPlaquetteAction_le`):**
   For arbitrary unit-quaternion background `V : Fin 4 → SU2Quat`, `‖a_k‖ ≤ 1`, any direction
   `v` with `‖v_k‖ ≤ 1`, and ALL `k : ℕ`:
     `|iteratedDeriv k (fun t => wilsonPlaquetteAction V (a + t • v)) 0| ≤ 104977 * k!`.

4. **All-Order Small-Field Boltzmann Vertex Derivative Bounds:**
   For any `CellPlaquetteSystem P` (45 internal links, arbitrary `SU(2)` background, incidence `≤ 6`),
   `a ∈ cellSmallFieldDomain (shrinkingCutoff β)`, any unit-link direction `v` (`∀ i, ‖v i‖ ≤ 1`),
   and all `β ≥ 1350000 ^ 8` (which satisfies `324 ≤ β`):
   - **Unrescaled coordinates (`abs_iteratedDeriv_boltzmann_le`):**
       `|iteratedDeriv k (fun t => Real.exp (-(cellWilsonActionRem S β (a + t • v)))) 0| ≤ 3 * (β^(3/8))^k * k!`.
   - **Gaussian-rescaled coordinates `t ↦ a + (t / √β) • v` (`abs_iteratedDeriv_boltzmann_rescaled_le`):**
       `|iteratedDeriv k (fun t => Real.exp (-(cellWilsonActionRem S β (a + (t / √β) • v)))) 0|`
       `  ≤ 3 * (β^(-1/8))^k * k! ≤ 3 * (1 / 2)^k * k!`,
     yielding concrete `β`-independent BKAR vertex constants **`M₀ = 3, C_vert = 1 / 2`**!

### `what_it_does_not_establish` (Honest Scope Boundary)
- These bounds are **pointwise** all-order directional derivative bounds on `Ω_sf(β^(-3/8))`
  for a single `2⁴` cell's Wilson remainder Boltzmann factor `exp(-cellWilsonActionRem S β)`.
- Integrating these pointwise derivative bounds over the weakened BKAR Gaussian measure
  `dμ_{C(s)}` on `Ω_sf`, incorporating the Haar Jacobian factor `J_Haar(a)` into the BKAR
  vertex derivative, and wiring directly into Session 1's
  `BlockSpinBKARVertexExpansion.su2_bare_bkar_vertex_kp_convergence` remain for the
  post-merge integration step once `coord/s1` and `coord/s3` both land on `main`.
-/

open scoped BigOperators NNReal Matrix
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BlockSpinWilsonVertexDerivatives

open MathIR.YM.BlockSpinSmallFieldGaussian
open MathIR.YM.BlockSpinSmallFieldExtraction
open MathIR.YM.BlockSpinSmearedExtraction
open MathIR.YM.BlockSpinSingleCellFluctuationIntegral
open MathIR.YM.BlockSpinConcreteGaussianTail
open MathIR.YM.BlockSpinCorrelatedGaussianTail
open MathIR.YM.BlockSpinCorrelatedCumulantDischarge
open MathIR.YM.BlockSpinWilsonPlaquetteRemainder
open MathIR.YM.BlockSpinWilsonIntegrabilityAndTightBounds

-- ============================================================================
-- Section 1: Real-to-Complex `iteratedDeriv` & Cauchy Estimate Bridge
-- ============================================================================

/-- If `F : ℂ → ℂ` is entire and restricts to `g : ℝ → ℝ` (`F (t : ℂ) = (g t : ℂ)`),
    then `iteratedDeriv k F (t : ℂ) = (iteratedDeriv k g t : ℂ)` for all `k : ℕ` and `t : ℝ`. -/
theorem iteratedDeriv_ofReal_eq
    {F : ℂ → ℂ} {g : ℝ → ℝ} (hF : Differentiable ℂ F)
    (hfg : ∀ t : ℝ, F (t : ℂ) = (g t : ℂ)) :
    ∀ (k : ℕ) (t : ℝ), iteratedDeriv k F (t : ℂ) = ((iteratedDeriv k g t : ℝ) : ℂ) := by
  intro k
  induction k generalizing F g with
  | zero =>
    intro t
    simp only [iteratedDeriv_zero]
    exact hfg t
  | succ k ih =>
    intro t
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hF' : Differentiable ℂ (deriv F) := hF.deriv
    have hder : ∀ x : ℝ, deriv F (x : ℂ) = ((deriv g x : ℝ) : ℂ) := by
      intro x
      have h1 : HasDerivAt (fun s : ℝ => F (s : ℂ)) (deriv F (x : ℂ)) x :=
        (hF (x : ℂ)).hasDerivAt.comp_ofReal
      have hfun : (fun s : ℝ => F (s : ℂ)) = fun s : ℝ => (g s : ℂ) := funext hfg
      rw [hfun] at h1
      have h2 : HasDerivAt (fun s : ℝ => (g s : ℂ)) ((deriv g x : ℝ) : ℂ) x := by
        have hdg : DifferentiableAt ℝ g x := by
          have hre : HasDerivAt (fun s : ℝ => Complex.re (g s : ℂ)) (Complex.re (deriv F (x : ℂ))) x :=
            Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1
          have : (fun s : ℝ => Complex.re (g s : ℂ)) = g := by funext s; simp
          rw [this] at hre
          exact hre.differentiableAt
        exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdg.hasDerivAt
      exact h1.unique h2
    exact ih hF' hder t

/-- **Real-to-Complex Cauchy Derivative Bound:**
    If `F : ℂ → ℂ` is entire, restricts to `g : ℝ → ℝ`, and satisfies `‖F ζ‖ ≤ C` on
    `Metric.sphere (0 : ℂ) R` (`0 < R`), then for every `k : ℕ`:
      `|iteratedDeriv k g 0| ≤ C * (1 / R) ^ k * (k.factorial : ℝ)`. -/
theorem abs_iteratedDeriv_real_le_of_entire
    {F : ℂ → ℂ} {g : ℝ → ℝ} {R C : ℝ}
    (hF : Differentiable ℂ F) (hfg : ∀ t : ℝ, F (t : ℂ) = (g t : ℂ))
    (hR : 0 < R) (hC : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ‖F ζ‖ ≤ C)
    (k : ℕ) :
    |iteratedDeriv k g 0| ≤ C * (1 / R) ^ k * (k.factorial : ℝ) := by
  have heq := iteratedDeriv_ofReal_eq hF hfg k 0
  rw [Complex.ofReal_zero] at heq
  have hnorm : |iteratedDeriv k g 0| = ‖iteratedDeriv k F 0‖ := by
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (c := (0 : ℂ)) (R := R) (C := C) k hR hF.differentiableOn.diffContOnCl hC
  calc ‖iteratedDeriv k F 0‖
      ≤ (k.factorial : ℝ) * C / R ^ k := hcauchy
    _ = C * (1 / R) ^ k * (k.factorial : ℝ) := by rw [one_div, inv_pow]; ring

-- ============================================================================
-- Section 2: Entire Complex Extensions `cosHalfSq` and `sincHalfSq` on `ℂ`
-- ============================================================================

/-- Entire complex extension of `r ↦ cos(r / 2)` as a function of `u = r²`:
    `cosHalfSq u = ∑' m, (-1)^m u^m / (4^m (2m)!)`. -/
noncomputable def cosHalfSq (u : ℂ) : ℂ :=
  ∑' m : ℕ, (-1 : ℂ) ^ m * u ^ m / ((4 : ℂ) ^ m * ((2 * m).factorial : ℂ))

/-- Entire complex extension of `r ↦ sincHalf(r) = sin(r / 2) / r` as a function of `u = r²`:
    `sincHalfSq u = (1/2) * ∑' m, (-1)^m u^m / (4^m (2m+1)!)`. -/
noncomputable def sincHalfSq (u : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∑' m : ℕ, (-1 : ℂ) ^ m * u ^ m / ((4 : ℂ) ^ m * ((2 * m + 1).factorial : ℂ))

/-- Helper: `m! ≤ (2 * m)!` and `m! ≤ (2 * m + 1)!`. -/
theorem factorial_le_two_mul_factorial (m : ℕ) : m.factorial ≤ (2 * m).factorial :=
  Nat.factorial_le (by omega)

theorem factorial_le_two_mul_add_one_factorial (m : ℕ) : m.factorial ≤ (2 * m + 1).factorial :=
  Nat.factorial_le (by omega)

/-- General entire-function lemma for power series `∑' m, c m * u^m` with `‖c m‖ ≤ 1 / m!`. -/
theorem differentiable_powerSeries_of_factorial_bound
    (c : ℕ → ℂ) (hc : ∀ m : ℕ, ‖c m‖ ≤ 1 / (m.factorial : ℝ)) :
    Differentiable ℂ (fun u : ℂ => ∑' m : ℕ, c m * u ^ m) := by
  intro z
  set R : ℝ := ‖z‖ + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  -- Derivative bound on `ball 0 R`: `‖c (m+1) * (m+1) * y^m‖ ≤ R^m / m!`
  set bound : ℕ → ℝ := fun m => if m = 0 then 0 else R ^ (m - 1) / ((m - 1).factorial : ℝ)
  have hbound_sum : Summable bound := by
    have hshift : Summable (fun m : ℕ => R ^ m / (m.factorial : ℝ)) :=
      Real.summable_pow_div_factorial R
    rw [← summable_nat_add_iff 1]
    have heq : (fun m : ℕ => bound (m + 1)) = fun m : ℕ => R ^ m / (m.factorial : ℝ) := by
      funext m; simp [bound]
    rwa [heq]
  have h0_sum : Summable (fun m : ℕ => c m * (0 : ℂ) ^ m) := by
    refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
    have hm0 : m ≠ 0 := by simpa using hm
    simp [zero_pow hm0]
  have hderiv : ∀ (m : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) R →
      HasDerivAt (fun w : ℂ => c m * w ^ m) (c m * (m : ℂ) * y ^ (m - 1)) y := by
    intro m y _
    exact ((hasDerivAt_pow m y).const_mul (c m)).congr_deriv (by ring)
  have hderiv_bound : ∀ (m : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) R →
      ‖c m * (m : ℂ) * y ^ (m - 1)‖ ≤ bound m := by
    intro m y hy
    cases m with
    | zero => simp [bound]
    | succ k =>
      simp only [bound, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hy_le : ‖y‖ ≤ R := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)
      have hfac_eq : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hcm : ‖c (k + 1)‖ * ((k + 1 : ℕ) : ℝ) ≤ 1 / (k.factorial : ℝ) := by
        have h1 := hc (k + 1)
        rw [hfac_eq] at h1
        have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hkf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
        calc ‖c (k + 1)‖ * ((k + 1 : ℕ) : ℝ)
            ≤ (1 / (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))) * ((k + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right h1 hk1.le
          _ = 1 / (k.factorial : ℝ) := by field_simp
      calc ‖c (k + 1) * ((k + 1 : ℕ) : ℂ) * y ^ k‖
          = (‖c (k + 1)‖ * ((k + 1 : ℕ) : ℝ)) * ‖y‖ ^ k := by
            rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
        _ ≤ (1 / (k.factorial : ℝ)) * R ^ k :=
            mul_le_mul hcm (pow_le_pow_left₀ (norm_nonneg y) hy_le k)
              (pow_nonneg (norm_nonneg y) k) (by positivity)
        _ = R ^ k / (k.factorial : ℝ) := by ring
  have hz_mem : z ∈ Metric.ball (0 : ℂ) R := by
    simp only [Metric.mem_ball, dist_zero_right, R]; linarith
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    simp only [Metric.mem_ball, dist_self]; exact hR_pos
  have hda := hasDerivAt_tsum_of_isPreconnected hbound_sum Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected hderiv hderiv_bound h0_mem h0_sum hz_mem
  exact hda.differentiableAt

/-- `cosHalfSq` is entire (`Differentiable ℂ`). -/
theorem differentiable_cosHalfSq : Differentiable ℂ cosHalfSq := by
  have heq : cosHalfSq = fun u : ℂ =>
      ∑' m : ℕ, ((-1 : ℂ) ^ m / ((4 : ℂ) ^ m * ((2 * m).factorial : ℂ))) * u ^ m := by
    funext u; unfold cosHalfSq; congr 1; funext m; ring
  rw [heq]
  refine differentiable_powerSeries_of_factorial_bound _ fun m => ?_
  rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_mul, norm_pow,
    Complex.norm_ofNat, Complex.norm_natCast]
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hf : (m.factorial : ℝ) ≤ ((2 * m).factorial : ℝ) :=
    Nat.cast_le.mpr (factorial_le_two_mul_factorial m)
  have hmf : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  exact div_le_div_of_nonneg_left (by norm_num) hmf (by nlinarith)

/-- `sincHalfSq` is entire (`Differentiable ℂ`). -/
theorem differentiable_sincHalfSq : Differentiable ℂ sincHalfSq := by
  have heq : sincHalfSq = fun u : ℂ =>
      (1 / 2 : ℂ) * ∑' m : ℕ, ((-1 : ℂ) ^ m / ((4 : ℂ) ^ m * ((2 * m + 1).factorial : ℂ))) * u ^ m := by
    funext u; unfold sincHalfSq; congr 2; funext m; ring
  rw [heq]
  refine Differentiable.const_mul ?_ (1 / 2 : ℂ)
  refine differentiable_powerSeries_of_factorial_bound _ fun m => ?_
  rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_mul, norm_pow,
    Complex.norm_ofNat, Complex.norm_natCast]
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hf : (m.factorial : ℝ) ≤ ((2 * m + 1).factorial : ℝ) :=
    Nat.cast_le.mpr (factorial_le_two_mul_add_one_factorial m)
  have hmf : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  exact div_le_div_of_nonneg_left (by norm_num) hmf (by nlinarith)

/-- Exact real restriction of `cosHalfSq`: `cosHalfSq ((r : ℂ)²) = (Real.cos (r / 2) : ℂ)`. -/
theorem cosHalfSq_ofReal_sq (r : ℝ) :
    cosHalfSq ((r : ℂ) ^ 2) = (Real.cos (r / 2) : ℂ) := by
  rw [Complex.ofReal_cos, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.cos_eq_tsum]
  unfold cosHalfSq
  congr 1; funext m
  have hpow : ((r : ℂ) / 2) ^ (2 * m) = ((r : ℂ) ^ 2) ^ m / (4 : ℂ) ^ m := by
    rw [div_pow, pow_mul, pow_mul, show (2 : ℂ) ^ 2 = 4 by norm_num]
  rw [hpow]; ring

/-- Exact real restriction of `sincHalfSq`: `sincHalfSq ((r : ℂ)²) = (sincHalf r : ℂ)`. -/
theorem sincHalfSq_ofReal_sq (r : ℝ) :
    sincHalfSq ((r : ℂ) ^ 2) = (sincHalf r : ℂ) := by
  unfold sincHalf
  by_cases hr : r = 0
  · subst hr
    rw [if_pos rfl]
    unfold sincHalfSq
    simp only [Complex.ofReal_zero]
    have h0 : (∑' m : ℕ, (-1 : ℂ) ^ m * ((0 : ℂ) ^ 2) ^ m /
        ((4 : ℂ) ^ m * ((2 * m + 1).factorial : ℂ))) = 1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro m hm; simp [zero_pow hm]
    rw [h0]; norm_num
  · rw [if_neg hr]
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have hsin : (Real.sin (r / 2) : ℂ) = Complex.sin ((r : ℂ) / 2) := by
      rw [Complex.ofReal_sin, Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [Complex.ofReal_div, hsin, Complex.sin_eq_tsum]
    unfold sincHalfSq
    rw [← tsum_mul_left, ← tsum_div_const]
    congr 1; funext m
    have hpow : ((r : ℂ) / 2) ^ (2 * m + 1) = ((r : ℂ) / 2) * (((r : ℂ) ^ 2) ^ m / (4 : ℂ) ^ m) := by
      rw [pow_succ, div_pow, pow_mul, pow_mul, show (2 : ℂ) ^ 2 = 4 by norm_num]; ring
    rw [hpow]
    field_simp

/-- Norm bound `‖cosHalfSq u‖ ≤ exp(‖u‖ / 4)` for all `u ∈ ℂ`. -/
theorem norm_cosHalfSq_le (u : ℂ) : ‖cosHalfSq u‖ ≤ Real.exp (‖u‖ / 4) := by
  unfold cosHalfSq
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine le_trans (norm_tsum_le_tsum_norm ?_) (Summable.tsum_le_tsum ?_ ?_ (Real.summable_pow_div_factorial _))
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (Real.summable_pow_div_factorial (‖u‖ / 4))
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_natCast, div_pow, div_div]
    have hf : (m.factorial : ℝ) ≤ ((2 * m).factorial : ℝ) :=
      Nat.cast_le.mpr (factorial_le_two_mul_factorial m)
    exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg u) m)
      (mul_pos (pow_pos (by norm_num) m) (Nat.cast_pos.mpr (Nat.factorial_pos m)))
      (mul_le_mul_of_nonneg_left hf (pow_nonneg (by norm_num) m))
  · intro m
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_natCast, div_pow, div_div]
    have hf : (m.factorial : ℝ) ≤ ((2 * m).factorial : ℝ) :=
      Nat.cast_le.mpr (factorial_le_two_mul_factorial m)
    exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg u) m)
      (mul_pos (pow_pos (by norm_num) m) (Nat.cast_pos.mpr (Nat.factorial_pos m)))
      (mul_le_mul_of_nonneg_left hf (pow_nonneg (by norm_num) m))
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (Real.summable_pow_div_factorial (‖u‖ / 4))
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_natCast, div_pow, div_div]
    have hf : (m.factorial : ℝ) ≤ ((2 * m).factorial : ℝ) :=
      Nat.cast_le.mpr (factorial_le_two_mul_factorial m)
    exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg u) m)
      (mul_pos (pow_pos (by norm_num) m) (Nat.cast_pos.mpr (Nat.factorial_pos m)))
      (mul_le_mul_of_nonneg_left hf (pow_nonneg (by norm_num) m))

/-- Norm bound `‖sincHalfSq u‖ ≤ (1/2) * exp(‖u‖ / 4)` for all `u ∈ ℂ`. -/
theorem norm_sincHalfSq_le (u : ℂ) : ‖sincHalfSq u‖ ≤ (1 / 2 : ℝ) * Real.exp (‖u‖ / 4) := by
  unfold sincHalfSq
  rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hterm : ∀ m : ℕ, ‖(-1 : ℂ) ^ m * u ^ m / ((4 : ℂ) ^ m * ((2 * m + 1).factorial : ℂ))‖ ≤
      (‖u‖ / 4) ^ m / (m.factorial : ℝ) := fun m => by
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_natCast, div_pow, div_div]
    have hf : (m.factorial : ℝ) ≤ ((2 * m + 1).factorial : ℝ) :=
      Nat.cast_le.mpr (factorial_le_two_mul_add_one_factorial m)
    exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg u) m)
      (mul_pos (pow_pos (by norm_num) m) (Nat.cast_pos.mpr (Nat.factorial_pos m)))
      (mul_le_mul_of_nonneg_left hf (pow_nonneg (by norm_num) m))
  have hsum : Summable (fun m : ℕ => ‖(-1 : ℂ) ^ m * u ^ m /
      ((4 : ℂ) ^ m * ((2 * m + 1).factorial : ℂ))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (Real.summable_pow_div_factorial _)
  exact le_trans (norm_tsum_le_tsum_norm hsum)
    (Summable.tsum_le_tsum hterm hsum (Real.summable_pow_div_factorial _))

/-- Complex remainder bound on `cosHalfSq u - (1 - u/8)` for `‖u‖ ≤ 1`: `≤ (1/192) * ‖u‖²`. -/
theorem norm_cosHalfSq_rem_le {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖cosHalfSq u - (1 - u / 8)‖ ≤ (1 / 192 : ℝ) * ‖u‖ ^ 2 := by
  unfold cosHalfSq
  set f : ℕ → ℂ := fun m => (-1 : ℂ) ^ m * u ^ m / ((4 : ℂ) ^ m * ((2 * m).factorial : ℂ))
  have hf_sum : Summable f := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (Real.summable_pow_div_factorial (‖u‖ / 4)))
    dsimp only [f]
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_natCast, div_pow, div_div]
    have hf : (m.factorial : ℝ) ≤ ((2 * m).factorial : ℝ) :=
      Nat.cast_le.mpr (factorial_le_two_mul_factorial m)
    exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg u) m)
      (mul_pos (pow_pos (by norm_num) m) (Nat.cast_pos.mpr (Nat.factorial_pos m)))
      (mul_le_mul_of_nonneg_left hf (pow_nonneg (by norm_num) m))
  have hsplit : (∑' m : ℕ, f m) = f 0 + f 1 + ∑' k : ℕ, f (k + 2) := by
    rw [hf_sum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hf_sum).tsum_eq_zero_add]
    simp only [Nat.add_assoc]; ring
  have hf0 : f 0 = 1 := by simp [f]
  have hf1 : f 1 = -(u / 8) := by simp [f]; ring
  have hrem_eq : (∑' m : ℕ, f m) - (1 - u / 8) = ∑' k : ℕ, f (k + 2) := by
    rw [hsplit, hf0, hf1]; ring
  rw [hrem_eq]
  have hterm : ∀ k : ℕ, ‖f (k + 2)‖ ≤ (‖u‖ ^ 2 / 384) * ((1 / 4 : ℝ) ^ k / (k.factorial : ℝ)) := by
    intro k
    dsimp only [f]
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_natCast]
    have hfac : 24 * k.factorial ≤ (2 * (k + 2)).factorial := by
      have h2 : 24 * k.factorial ≤ (k + 4).factorial := by
        induction k with
        | zero => decide
        | succ n ih =>
          rw [show n + 1 + 4 = (n + 4) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
          nlinarith
      exact le_trans h2 (Nat.factorial_le (by omega))
    have hfac_r : (24 : ℝ) * (k.factorial : ℝ) ≤ ((2 * (k + 2)).factorial : ℝ) := by
      exact_mod_cast hfac
    have hpow_u : ‖u‖ ^ (k + 2) ≤ ‖u‖ ^ 2 := by
      rw [pow_add]
      calc ‖u‖ ^ k * ‖u‖ ^ 2 ≤ 1 * ‖u‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg u) hu) (sq_nonneg _)
        _ = ‖u‖ ^ 2 := one_mul _
    have h4 : (4 : ℝ) ^ (k + 2) = 16 * (4 : ℝ) ^ k := by rw [pow_add]; ring
    rw [h4]
    have hden_pos : (0 : ℝ) < 16 * (4 : ℝ) ^ k * (24 * (k.factorial : ℝ)) := by positivity
    calc ‖u‖ ^ (k + 2) / (16 * (4 : ℝ) ^ k * ((2 * (k + 2)).factorial : ℝ))
        ≤ ‖u‖ ^ 2 / (16 * (4 : ℝ) ^ k * (24 * (k.factorial : ℝ))) :=
          div_le_div₀ (sq_nonneg _) hpow_u hden_pos
            (mul_le_mul_of_nonneg_left hfac_r (by positivity))
      _ = (‖u‖ ^ 2 / 384) * ((1 / 4 : ℝ) ^ k / (k.factorial : ℝ)) := by
          rw [one_div, inv_pow]; ring
  have hsum_rhs : Summable (fun k : ℕ => (‖u‖ ^ 2 / 384) * ((1 / 4 : ℝ) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (1 / 4 : ℝ)).mul_left _
  have hsum_lhs : Summable (fun k : ℕ => ‖f (k + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum_rhs
  have hexp_le : Real.exp (1 / 4 : ℝ) ≤ 2 := by
    have h1 := Real.add_one_le_exp (-(1 / 4 : ℝ))
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
    have h2 : (3 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at this
      linarith
    linarith
  calc ‖∑' k : ℕ, f (k + 2)‖
      ≤ ∑' k : ℕ, ‖f (k + 2)‖ := norm_tsum_le_tsum_norm hsum_lhs
    _ ≤ ∑' k : ℕ, (‖u‖ ^ 2 / 384) * ((1 / 4 : ℝ) ^ k / (k.factorial : ℝ)) :=
        Summable.tsum_le_tsum hterm hsum_lhs hsum_rhs
    _ = (‖u‖ ^ 2 / 384) * Real.exp (1 / 4 : ℝ) := by
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    _ ≤ (‖u‖ ^ 2 / 384) * 2 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (1 / 192 : ℝ) * ‖u‖ ^ 2 := by ring

/-- Complex remainder bound on `sincHalfSq u - 1/2` for `‖u‖ ≤ 1`: `≤ (1/24) * ‖u‖`. -/
theorem norm_sincHalfSq_rem_le {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖sincHalfSq u - 1 / 2‖ ≤ (1 / 24 : ℝ) * ‖u‖ := by
  unfold sincHalfSq
  set f : ℕ → ℂ := fun m => (-1 : ℂ) ^ m * u ^ m / ((4 : ℂ) ^ m * ((2 * m + 1).factorial : ℂ))
  have hf_sum : Summable f := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (Real.summable_pow_div_factorial (‖u‖ / 4)))
    dsimp only [f]
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_natCast, div_pow, div_div]
    have hf : (m.factorial : ℝ) ≤ ((2 * m + 1).factorial : ℝ) :=
      Nat.cast_le.mpr (factorial_le_two_mul_add_one_factorial m)
    exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg u) m)
      (mul_pos (pow_pos (by norm_num) m) (Nat.cast_pos.mpr (Nat.factorial_pos m)))
      (mul_le_mul_of_nonneg_left hf (pow_nonneg (by norm_num) m))
  have hsplit : (∑' m : ℕ, f m) = f 0 + ∑' k : ℕ, f (k + 1) := hf_sum.tsum_eq_zero_add
  have hf0 : f 0 = 1 := by simp [f]
  have hrem_eq : (1 / 2 : ℂ) * (∑' m : ℕ, f m) - 1 / 2 = (1 / 2 : ℂ) * ∑' k : ℕ, f (k + 1) := by
    rw [hsplit, hf0]; ring
  rw [hrem_eq, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  have hterm : ∀ k : ℕ, ‖f (k + 1)‖ ≤ (‖u‖ / 24) * ((1 / 4 : ℝ) ^ k / (k.factorial : ℝ)) := by
    intro k
    dsimp only [f]
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_natCast]
    have hfac : 6 * k.factorial ≤ (2 * (k + 1) + 1).factorial := by
      have h2 : 6 * k.factorial ≤ (k + 3).factorial := by
        induction k with
        | zero => decide
        | succ n ih =>
          rw [show n + 1 + 3 = (n + 3) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
          nlinarith
      exact le_trans h2 (Nat.factorial_le (by omega))
    have hfac_r : (6 : ℝ) * (k.factorial : ℝ) ≤ ((2 * (k + 1) + 1).factorial : ℝ) := by
      exact_mod_cast hfac
    have hpow_u : ‖u‖ ^ (k + 1) ≤ ‖u‖ := by
      rw [pow_succ]
      calc ‖u‖ ^ k * ‖u‖ ≤ 1 * ‖u‖ :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg u) hu) (norm_nonneg u)
        _ = ‖u‖ := one_mul _
    have h4 : (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k := by rw [pow_succ]; ring
    rw [h4]
    have hden_pos : (0 : ℝ) < 4 * (4 : ℝ) ^ k * (6 * (k.factorial : ℝ)) := by positivity
    calc ‖u‖ ^ (k + 1) / (4 * (4 : ℝ) ^ k * ((2 * (k + 1) + 1).factorial : ℝ))
        ≤ ‖u‖ / (4 * (4 : ℝ) ^ k * (6 * (k.factorial : ℝ))) :=
          div_le_div₀ (norm_nonneg u) hpow_u hden_pos
            (mul_le_mul_of_nonneg_left hfac_r (by positivity))
      _ = (‖u‖ / 24) * ((1 / 4 : ℝ) ^ k / (k.factorial : ℝ)) := by
          rw [one_div, inv_pow]; ring
  have hsum_rhs : Summable (fun k : ℕ => (‖u‖ / 24) * ((1 / 4 : ℝ) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (1 / 4 : ℝ)).mul_left _
  have hsum_lhs : Summable (fun k : ℕ => ‖f (k + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum_rhs
  have hexp_le : Real.exp (1 / 4 : ℝ) ≤ 2 := by
    have h1 := Real.add_one_le_exp (-(1 / 4 : ℝ))
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
    have h2 : (3 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at this
      linarith
    linarith
  calc (1 / 2 : ℝ) * ‖∑' k : ℕ, f (k + 1)‖
      ≤ (1 / 2 : ℝ) * ∑' k : ℕ, ‖f (k + 1)‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_lhs) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ∑' k : ℕ, (‖u‖ / 24) * ((1 / 4 : ℝ) ^ k / (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum hterm hsum_lhs hsum_rhs) (by norm_num)
    _ = (1 / 2 : ℝ) * ((‖u‖ / 24) * Real.exp (1 / 4 : ℝ)) := by
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    _ ≤ (1 / 2 : ℝ) * ((‖u‖ / 24) * 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by norm_num)
    _ = (1 / 24 : ℝ) * ‖u‖ := by ring

-- ============================================================================
-- Section 3: Complexified `SU(2)` Quaternions (`SU2QuatC`) & Bare Plaquette Bounds
-- ============================================================================

/-- Complexified quaternion `SU2QuatC` for holomorphic extension of `SU(2)` Wilson actions. -/
@[ext]
structure SU2QuatC where
  w : ℂ
  x : ℂ
  y : ℂ
  z : ℂ

namespace SU2QuatC

def ofReal (q : SU2Quat) : SU2QuatC :=
  ⟨q.w, q.x, q.y, q.z⟩

def zero : SU2QuatC := ⟨0, 0, 0, 0⟩
def add (p q : SU2QuatC) : SU2QuatC := ⟨p.w + q.w, p.x + q.x, p.y + q.y, p.z + q.z⟩
def neg (p : SU2QuatC) : SU2QuatC := ⟨-p.w, -p.x, -p.y, -p.z⟩
def conj (p : SU2QuatC) : SU2QuatC := ⟨p.w, -p.x, -p.y, -p.z⟩

def mul (p q : SU2QuatC) : SU2QuatC :=
  ⟨p.w * q.w - p.x * q.x - p.y * q.y - p.z * q.z,
   p.w * q.x + p.x * q.w + p.y * q.z - p.z * q.y,
   p.w * q.y - p.x * q.z + p.y * q.w + p.z * q.x,
   p.w * q.z + p.x * q.y - p.y * q.x + p.z * q.w⟩

instance : Zero SU2QuatC := ⟨zero⟩
instance : Add SU2QuatC := ⟨add⟩
instance : Neg SU2QuatC := ⟨neg⟩
instance : Mul SU2QuatC := ⟨mul⟩

@[simp] theorem zero_w : (0 : SU2QuatC).w = 0 := rfl
@[simp] theorem zero_x : (0 : SU2QuatC).x = 0 := rfl
@[simp] theorem zero_y : (0 : SU2QuatC).y = 0 := rfl
@[simp] theorem zero_z : (0 : SU2QuatC).z = 0 := rfl
@[simp] theorem add_w (a b : SU2QuatC) : (a + b).w = a.w + b.w := rfl
@[simp] theorem add_x (a b : SU2QuatC) : (a + b).x = a.x + b.x := rfl
@[simp] theorem add_y (a b : SU2QuatC) : (a + b).y = a.y + b.y := rfl
@[simp] theorem add_z (a b : SU2QuatC) : (a + b).z = a.z + b.z := rfl
@[simp] theorem neg_w (a : SU2QuatC) : (-a).w = -a.w := rfl
@[simp] theorem neg_x (a : SU2QuatC) : (-a).x = -a.x := rfl
@[simp] theorem neg_y (a : SU2QuatC) : (-a).y = -a.y := rfl
@[simp] theorem neg_z (a : SU2QuatC) : (-a).z = -a.z := rfl
@[simp] theorem conj_w (a : SU2QuatC) : (conj a).w = a.w := rfl
@[simp] theorem conj_x (a : SU2QuatC) : (conj a).x = -a.x := rfl
@[simp] theorem conj_y (a : SU2QuatC) : (conj a).y = -a.y := rfl
@[simp] theorem conj_z (a : SU2QuatC) : (conj a).z = -a.z := rfl
@[simp] theorem mul_w (p q : SU2QuatC) :
    (p * q).w = p.w * q.w - p.x * q.x - p.y * q.y - p.z * q.z := rfl
@[simp] theorem mul_x (p q : SU2QuatC) :
    (p * q).x = p.w * q.x + p.x * q.w + p.y * q.z - p.z * q.y := rfl
@[simp] theorem mul_y (p q : SU2QuatC) :
    (p * q).y = p.w * q.y - p.x * q.z + p.y * q.w + p.z * q.x := rfl
@[simp] theorem mul_z (p q : SU2QuatC) :
    (p * q).z = p.w * q.z + p.x * q.y - p.y * q.x + p.z * q.w := rfl

instance : AddCommGroup SU2QuatC where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring

theorem ofReal_mul (p q : SU2Quat) : ofReal (p * q) = ofReal p * ofReal q := by
  ext <;> simp [ofReal]

theorem ofReal_conj (p : SU2Quat) : ofReal (SU2Quat.conj p) = conj (ofReal p) := by
  ext <;> simp [ofReal]

theorem ofReal_add (p q : SU2Quat) : ofReal (p + q) = ofReal p + ofReal q := by
  ext <;> simp [ofReal]

theorem w_sum {ι : Type*} (s : Finset ι) (f : ι → SU2QuatC) :
    (∑ i ∈ s, f i).w = ∑ i ∈ s, (f i).w := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_w, ih]

/-- `ℓ¹`-norm on `SU2QuatC` (`‖w‖ + ‖x‖ + ‖y‖ + ‖z‖`), which is submultiplicative (`l1Norm (p * q) ≤ l1Norm p * l1Norm q`)! -/
noncomputable def l1Norm (p : SU2QuatC) : ℝ :=
  ‖p.w‖ + ‖p.x‖ + ‖p.y‖ + ‖p.z‖

theorem l1Norm_nonneg (p : SU2QuatC) : 0 ≤ l1Norm p := by
  unfold l1Norm; positivity

theorem norm_w_le_l1Norm (p : SU2QuatC) : ‖p.w‖ ≤ l1Norm p := by
  unfold l1Norm; linarith [norm_nonneg p.x, norm_nonneg p.y, norm_nonneg p.z]

theorem l1Norm_conj (p : SU2QuatC) : l1Norm (conj p) = l1Norm p := by
  unfold l1Norm; simp

theorem l1Norm_ofReal_le (q : SU2Quat) (hq : q.IsUnit) : l1Norm (ofReal q) ≤ 2 := by
  unfold l1Norm ofReal
  simp only [Complex.norm_real, Real.norm_eq_abs]
  have hsq : q.w ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2 = 1 := hq
  have h1 : (|q.w| + |q.x| + |q.y| + |q.z|) ^ 2 ≤ 4 * (q.w ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2) := by
    nlinarith [sq_abs q.w, sq_abs q.x, sq_abs q.y, sq_abs q.z,
      sq_nonneg (|q.w| - |q.x|), sq_nonneg (|q.w| - |q.y|), sq_nonneg (|q.w| - |q.z|),
      sq_nonneg (|q.x| - |q.y|), sq_nonneg (|q.x| - |q.z|), sq_nonneg (|q.y| - |q.z|)]
  rw [hsq] at h1
  nlinarith [abs_nonneg q.w, abs_nonneg q.x, abs_nonneg q.y, abs_nonneg q.z]

/-- **Submultiplicativity of `l1Norm` on `SU2QuatC`:** `l1Norm (p * q) ≤ l1Norm p * l1Norm q`! -/
theorem l1Norm_mul_le (p q : SU2QuatC) : l1Norm (p * q) ≤ l1Norm p * l1Norm q := by
  unfold l1Norm
  simp only [mul_w, mul_x, mul_y, mul_z]
  have hw : ‖p.w * q.w - p.x * q.x - p.y * q.y - p.z * q.z‖ ≤
      ‖p.w‖ * ‖q.w‖ + ‖p.x‖ * ‖q.x‖ + ‖p.y‖ * ‖q.y‖ + ‖p.z‖ * ‖q.z‖ := by
    calc ‖p.w * q.w - p.x * q.x - p.y * q.y - p.z * q.z‖
        ≤ ‖p.w * q.w - p.x * q.x - p.y * q.y‖ + ‖p.z * q.z‖ := norm_sub_le _ _
      _ ≤ (‖p.w * q.w - p.x * q.x‖ + ‖p.y * q.y‖) + ‖p.z * q.z‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (‖p.w * q.w‖ + ‖p.x * q.x‖) + ‖p.y * q.y‖ + ‖p.z * q.z‖ :=
          add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ = _ := by simp only [norm_mul]
  have hx : ‖p.w * q.x + p.x * q.w + p.y * q.z - p.z * q.y‖ ≤
      ‖p.w‖ * ‖q.x‖ + ‖p.x‖ * ‖q.w‖ + ‖p.y‖ * ‖q.z‖ + ‖p.z‖ * ‖q.y‖ := by
    calc ‖p.w * q.x + p.x * q.w + p.y * q.z - p.z * q.y‖
        ≤ ‖p.w * q.x + p.x * q.w + p.y * q.z‖ + ‖p.z * q.y‖ := norm_sub_le _ _
      _ ≤ (‖p.w * q.x + p.x * q.w‖ + ‖p.y * q.z‖) + ‖p.z * q.y‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (‖p.w * q.x‖ + ‖p.x * q.w‖) + ‖p.y * q.z‖ + ‖p.z * q.y‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ = _ := by simp only [norm_mul]
  have hy : ‖p.w * q.y - p.x * q.z + p.y * q.w + p.z * q.x‖ ≤
      ‖p.w‖ * ‖q.y‖ + ‖p.x‖ * ‖q.z‖ + ‖p.y‖ * ‖q.w‖ + ‖p.z‖ * ‖q.x‖ := by
    calc ‖p.w * q.y - p.x * q.z + p.y * q.w + p.z * q.x‖
        ≤ ‖p.w * q.y - p.x * q.z + p.y * q.w‖ + ‖p.z * q.x‖ := norm_add_le _ _
      _ ≤ (‖p.w * q.y - p.x * q.z‖ + ‖p.y * q.w‖) + ‖p.z * q.x‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (‖p.w * q.y‖ + ‖p.x * q.z‖) + ‖p.y * q.w‖ + ‖p.z * q.x‖ :=
          add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ = _ := by simp only [norm_mul]
  have hz : ‖p.w * q.z + p.x * q.y - p.y * q.x + p.z * q.w‖ ≤
      ‖p.w‖ * ‖q.z‖ + ‖p.x‖ * ‖q.y‖ + ‖p.y‖ * ‖q.x‖ + ‖p.z‖ * ‖q.w‖ := by
    calc ‖p.w * q.z + p.x * q.y - p.y * q.x + p.z * q.w‖
        ≤ ‖p.w * q.z + p.x * q.y - p.y * q.x‖ + ‖p.z * q.w‖ := norm_add_le _ _
      _ ≤ (‖p.w * q.z + p.x * q.y‖ + ‖p.y * q.x‖) + ‖p.z * q.w‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (‖p.w * q.z‖ + ‖p.x * q.y‖) + ‖p.y * q.x‖ + ‖p.z * q.w‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ = _ := by simp only [norm_mul]
  linarith

end SU2QuatC

/-- Complex quadratic form `u(z) = z₀² + z₁² + z₂²`. -/
def cLinkSq (z : Fin 3 → ℂ) : ℂ :=
  z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2

/-- Complex `ℓ²`-norm `√(‖z₀‖² + ‖z₁‖² + ‖z₂‖²)`. -/
noncomputable def cLinkNorm (z : Fin 3 → ℂ) : ℝ :=
  Real.sqrt (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2)

theorem cLinkNorm_nonneg (z : Fin 3 → ℂ) : 0 ≤ cLinkNorm z :=
  Real.sqrt_nonneg _

theorem norm_cLinkSq_le (z : Fin 3 → ℂ) : ‖cLinkSq z‖ ≤ cLinkNorm z ^ 2 := by
  unfold cLinkSq cLinkNorm
  rw [Real.sq_sqrt (by positivity)]
  calc ‖z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2‖
      ≤ ‖z 0 ^ 2 + z 1 ^ 2‖ + ‖z 2 ^ 2‖ := norm_add_le _ _
    _ ≤ (‖z 0 ^ 2‖ + ‖z 1 ^ 2‖) + ‖z 2 ^ 2‖ := add_le_add (norm_add_le _ _) le_rfl
    _ = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2 := by simp only [norm_pow]

theorem l1_le_two_cLinkNorm (z : Fin 3 → ℂ) :
    ‖z 0‖ + ‖z 1‖ + ‖z 2‖ ≤ 2 * cLinkNorm z := by
  have h1 : (‖z 0‖ + ‖z 1‖ + ‖z 2‖) ^ 2 ≤ 4 * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2) := by
    nlinarith [sq_nonneg (‖z 0‖ - ‖z 1‖), sq_nonneg (‖z 0‖ - ‖z 2‖), sq_nonneg (‖z 1‖ - ‖z 2‖),
      sq_nonneg ‖z 0‖, sq_nonneg ‖z 1‖, sq_nonneg ‖z 2‖]
  have hsq : cLinkNorm z ^ 2 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  nlinarith [cLinkNorm_nonneg z, norm_nonneg (z 0), norm_nonneg (z 1), norm_nonneg (z 2)]

/-- Triangle bound for complexified ray `z(ζ) = a + ζ · v`:
    `cLinkNorm (a + ζ · v) ≤ linkNorm a + ‖ζ‖ * linkNorm v`. -/
theorem cLinkNorm_ray_le (a v : Fin 3 → ℝ) (ζ : ℂ) :
    cLinkNorm (fun j => (a j : ℂ) + ζ * (v j : ℂ)) ≤ linkNorm a + ‖ζ‖ * linkNorm v := by
  unfold cLinkNorm
  have hrhs : 0 ≤ linkNorm a + ‖ζ‖ * linkNorm v := by
    exact add_nonneg (linkNorm_nonneg a) (mul_nonneg (norm_nonneg ζ) (linkNorm_nonneg v))
  rw [Real.sqrt_le_left hrhs]
  have hterm : ∀ j : Fin 3, ‖(a j : ℂ) + ζ * (v j : ℂ)‖ ^ 2 ≤
      (|a j| + ‖ζ‖ * |v j|) ^ 2 := fun j => by
    have h1 : ‖(a j : ℂ) + ζ * (v j : ℂ)‖ ≤ |a j| + ‖ζ‖ * |v j| := by
      calc ‖(a j : ℂ) + ζ * (v j : ℂ)‖
          ≤ ‖(a j : ℂ)‖ + ‖ζ * (v j : ℂ)‖ := norm_add_le _ _
        _ = |a j| + ‖ζ‖ * |v j| := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hcs : |a 0| * |v 0| + |a 1| * |v 1| + |a 2| * |v 2| ≤ linkNorm a * linkNorm v := by
    have hsq : (|a 0| * |v 0| + |a 1| * |v 1| + |a 2| * |v 2|) ^ 2 ≤
        linkNorm a ^ 2 * linkNorm v ^ 2 := by
      rw [linkNorm_sq_eq, linkNorm_sq_eq]
      nlinarith [sq_abs (a 0), sq_abs (a 1), sq_abs (a 2), sq_abs (v 0), sq_abs (v 1), sq_abs (v 2),
        sq_nonneg (|a 0| * |v 1| - |a 1| * |v 0|),
        sq_nonneg (|a 0| * |v 2| - |a 2| * |v 0|),
        sq_nonneg (|a 1| * |v 2| - |a 2| * |v 1|)]
    have hnn_rhs : 0 ≤ linkNorm a * linkNorm v := mul_nonneg (linkNorm_nonneg a) (linkNorm_nonneg v)
    have hnn_lhs : 0 ≤ |a 0| * |v 0| + |a 1| * |v 1| + |a 2| * |v 2| := by positivity
    nlinarith [show linkNorm a ^ 2 * linkNorm v ^ 2 = (linkNorm a * linkNorm v) ^ 2 by ring]
  have h0 := hterm 0; have h1 := hterm 1; have h2 := hterm 2
  have ha_sq : |a 0| ^ 2 + |a 1| ^ 2 + |a 2| ^ 2 = linkNorm a ^ 2 := by
    rw [linkNorm_sq_eq]; simp only [sq_abs]
  have hv_sq : |v 0| ^ 2 + |v 1| ^ 2 + |v 2| ^ 2 = linkNorm v ^ 2 := by
    rw [linkNorm_sq_eq]; simp only [sq_abs]
  have hcs2 : 2 * ‖ζ‖ * (|a 0| * |v 0| + |a 1| * |v 1| + |a 2| * |v 2|) ≤
      2 * ‖ζ‖ * (linkNorm a * linkNorm v) :=
    mul_le_mul_of_nonneg_left hcs (by positivity)
  calc ‖(a 0 : ℂ) + ζ * (v 0 : ℂ)‖ ^ 2 + ‖(a 1 : ℂ) + ζ * (v 1 : ℂ)‖ ^ 2 +
        ‖(a 2 : ℂ) + ζ * (v 2 : ℂ)‖ ^ 2
      ≤ (|a 0| + ‖ζ‖ * |v 0|) ^ 2 + (|a 1| + ‖ζ‖ * |v 1|) ^ 2 + (|a 2| + ‖ζ‖ * |v 2|) ^ 2 := by
        linarith [h0, h1, h2]
    _ = (|a 0| ^ 2 + |a 1| ^ 2 + |a 2| ^ 2) +
          2 * ‖ζ‖ * (|a 0| * |v 0| + |a 1| * |v 1| + |a 2| * |v 2|) +
          ‖ζ‖ ^ 2 * (|v 0| ^ 2 + |v 1| ^ 2 + |v 2| ^ 2) := by ring
    _ ≤ linkNorm a ^ 2 + 2 * ‖ζ‖ * (linkNorm a * linkNorm v) + ‖ζ‖ ^ 2 * linkNorm v ^ 2 := by
        rw [ha_sq, hv_sq]; linarith
    _ = (linkNorm a + ‖ζ‖ * linkNorm v) ^ 2 := by ring

/-- Complexified entire `SU(2)` exponential map `su2ExpC (z : Fin 3 → ℂ)`. -/
noncomputable def su2ExpC (z : Fin 3 → ℂ) : SU2QuatC :=
  let u := cLinkSq z
  let s := sincHalfSq u
  ⟨cosHalfSq u, s * z 0, s * z 1, s * z 2⟩

theorem su2ExpC_ofReal (a : Fin 3 → ℝ) :
    su2ExpC (fun j => (a j : ℂ)) = SU2QuatC.ofReal (su2Exp a) := by
  have hu : cLinkSq (fun j => (a j : ℂ)) = ((linkNorm a : ℂ) ^ 2) := by
    unfold cLinkSq; dsimp only
    have hsq : linkNorm a ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := linkNorm_sq_eq a
    exact_mod_cast hsq.symm
  ext <;> simp only [su2ExpC, SU2QuatC.ofReal, su2Exp, hu, cosHalfSq_ofReal_sq,
    sincHalfSq_ofReal_sq, Complex.ofReal_mul]

/-- Complexified 4-link plaquette `plaquetteQuatC`. -/
noncomputable def plaquetteQuatC (V : Fin 4 → SU2Quat) (z : Fin 4 → Fin 3 → ℂ) : SU2QuatC :=
  (SU2QuatC.ofReal (V 0) * su2ExpC (z 0)) * (SU2QuatC.ofReal (V 1) * su2ExpC (z 1)) *
    SU2QuatC.conj (SU2QuatC.ofReal (V 2) * su2ExpC (z 2)) *
    SU2QuatC.conj (SU2QuatC.ofReal (V 3) * su2ExpC (z 3))

/-- Complexified Wilson plaquette action `1 - (plaquetteQuatC V z).w`. -/
noncomputable def wilsonPlaquetteActionC (V : Fin 4 → SU2Quat) (z : Fin 4 → Fin 3 → ℂ) : ℂ :=
  1 - (plaquetteQuatC V z).w

theorem wilsonPlaquetteActionC_ofReal (V : Fin 4 → SU2Quat) (a : Fin 4 → Fin 3 → ℝ) :
    wilsonPlaquetteActionC V (fun k j => (a k j : ℂ)) = (wilsonPlaquetteAction V a : ℂ) := by
  unfold wilsonPlaquetteActionC wilsonPlaquetteAction plaquetteQuatC plaquetteQuat
  simp only [su2ExpC_ofReal, ← SU2QuatC.ofReal_mul, ← SU2QuatC.ofReal_conj]
  simp only [SU2QuatC.ofReal, Complex.ofReal_sub, Complex.ofReal_one]

/-- Helper: component-wise `Differentiable ℂ` of `SU2QuatC` products. -/
theorem differentiable_quatMulC {f g : ℂ → SU2QuatC}
    (hf : Differentiable ℂ (fun ζ => (f ζ).w) ∧ Differentiable ℂ (fun ζ => (f ζ).x) ∧
          Differentiable ℂ (fun ζ => (f ζ).y) ∧ Differentiable ℂ (fun ζ => (f ζ).z))
    (hg : Differentiable ℂ (fun ζ => (g ζ).w) ∧ Differentiable ℂ (fun ζ => (g ζ).x) ∧
          Differentiable ℂ (fun ζ => (g ζ).y) ∧ Differentiable ℂ (fun ζ => (g ζ).z)) :
    Differentiable ℂ (fun ζ => (f ζ * g ζ).w) ∧ Differentiable ℂ (fun ζ => (f ζ * g ζ).x) ∧
    Differentiable ℂ (fun ζ => (f ζ * g ζ).y) ∧ Differentiable ℂ (fun ζ => (f ζ * g ζ).z) := by
  rcases hf with ⟨fw, fx, fy, fz⟩
  rcases hg with ⟨gw, gx, gy, gz⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (((fw.mul gw).sub (fx.mul gx)).sub (fy.mul gy)).sub (fz.mul gz)
  · exact (((fw.mul gx).add (fx.mul gw)).add (fy.mul gz)).sub (fz.mul gy)
  · exact (((fw.mul gy).sub (fx.mul gz)).add (fy.mul gw)).add (fz.mul gx)
  · exact (((fw.mul gz).add (fx.mul gy)).sub (fy.mul gx)).add (fz.mul gw)

theorem differentiable_quatConstC (q : SU2QuatC) :
    Differentiable ℂ (fun _ : ℂ => q.w) ∧ Differentiable ℂ (fun _ : ℂ => q.x) ∧
    Differentiable ℂ (fun _ : ℂ => q.y) ∧ Differentiable ℂ (fun _ : ℂ => q.z) :=
  ⟨differentiable_const _, differentiable_const _, differentiable_const _, differentiable_const _⟩

theorem differentiable_quatConjC {f : ℂ → SU2QuatC}
    (hf : Differentiable ℂ (fun ζ => (f ζ).w) ∧ Differentiable ℂ (fun ζ => (f ζ).x) ∧
          Differentiable ℂ (fun ζ => (f ζ).y) ∧ Differentiable ℂ (fun ζ => (f ζ).z)) :
    Differentiable ℂ (fun ζ => (SU2QuatC.conj (f ζ)).w) ∧
    Differentiable ℂ (fun ζ => (SU2QuatC.conj (f ζ)).x) ∧
    Differentiable ℂ (fun ζ => (SU2QuatC.conj (f ζ)).y) ∧
    Differentiable ℂ (fun ζ => (SU2QuatC.conj (f ζ)).z) :=
  ⟨hf.1, hf.2.1.neg, hf.2.2.1.neg, hf.2.2.2.neg⟩

theorem differentiable_su2ExpC_ray (a v : Fin 3 → ℝ) :
    let ray : ℂ → Fin 3 → ℂ := fun ζ j => (a j : ℂ) + ζ * (v j : ℂ)
    Differentiable ℂ (fun ζ => (su2ExpC (ray ζ)).w) ∧
    Differentiable ℂ (fun ζ => (su2ExpC (ray ζ)).x) ∧
    Differentiable ℂ (fun ζ => (su2ExpC (ray ζ)).y) ∧
    Differentiable ℂ (fun ζ => (su2ExpC (ray ζ)).z) := by
  dsimp only
  have hc : ∀ j : Fin 3, Differentiable ℂ (fun ζ : ℂ => (a j : ℂ) + ζ * (v j : ℂ)) := fun j =>
    (differentiable_const _).add (differentiable_id.mul (differentiable_const _))
  have hu : Differentiable ℂ (fun ζ : ℂ => cLinkSq (fun j => (a j : ℂ) + ζ * (v j : ℂ))) := by
    unfold cLinkSq
    exact (((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)
  have hs : Differentiable ℂ (fun ζ : ℂ => sincHalfSq (cLinkSq (fun j => (a j : ℂ) + ζ * (v j : ℂ)))) :=
    differentiable_sincHalfSq.comp hu
  exact ⟨differentiable_cosHalfSq.comp hu, hs.mul (hc 0), hs.mul (hc 1), hs.mul (hc 2)⟩

/-- **All-Order Bare Plaquette Derivative Bound (`‖a_k‖ ≤ 1`, `‖v_k‖ ≤ 1`, arbitrary `V ∈ SU(2)^4`):**
    For EVERY `k : ℕ`:
      `|iteratedDeriv k (fun t : ℝ => wilsonPlaquetteAction V (fun m j => a m j + t * v m j)) 0| ≤ 104977 * k!`. -/
theorem abs_iteratedDeriv_wilsonPlaquetteAction_le
    (V : Fin 4 → SU2Quat) (hV : ∀ m : Fin 4, (V m).IsUnit)
    (a v : Fin 4 → Fin 3 → ℝ)
    (ha : ∀ m : Fin 4, linkNorm (a m) ≤ 1) (hv : ∀ m : Fin 4, linkNorm (v m) ≤ 1)
    (k : ℕ) :
    |iteratedDeriv k (fun t : ℝ => wilsonPlaquetteAction V (fun m j => a m j + t * v m j)) 0| ≤
      (104977 : ℝ) * (k.factorial : ℝ) := by
  set F : ℂ → ℂ := fun ζ => wilsonPlaquetteActionC V (fun m j => (a m j : ℂ) + ζ * (v m j : ℂ))
  have hF_diff : Differentiable ℂ F := by
    unfold F wilsonPlaquetteActionC plaquetteQuatC
    have h0 := differentiable_quatMulC (differentiable_quatConstC (SU2QuatC.ofReal (V 0)))
      (differentiable_su2ExpC_ray (a 0) (v 0))
    have h1 := differentiable_quatMulC (differentiable_quatConstC (SU2QuatC.ofReal (V 1)))
      (differentiable_su2ExpC_ray (a 1) (v 1))
    have h2 := differentiable_quatConjC (differentiable_quatMulC
      (differentiable_quatConstC (SU2QuatC.ofReal (V 2))) (differentiable_su2ExpC_ray (a 2) (v 2)))
    have h3 := differentiable_quatConjC (differentiable_quatMulC
      (differentiable_quatConstC (SU2QuatC.ofReal (V 3))) (differentiable_su2ExpC_ray (a 3) (v 3)))
    exact (differentiable_const (1 : ℂ)).sub
      (differentiable_quatMulC (differentiable_quatMulC (differentiable_quatMulC h0 h1) h2) h3).1
  have hfg : ∀ t : ℝ, F (t : ℂ) =
      (wilsonPlaquetteAction V (fun m j => a m j + t * v m j) : ℂ) := fun t => by
    dsimp only [F]
    have hrew : (fun m j => (a m j : ℂ) + (t : ℂ) * (v m j : ℂ)) =
        fun m j => ((a m j + t * v m j : ℝ) : ℂ) := by
      funext m j; push_cast; rfl
    rw [hrew, wilsonPlaquetteActionC_ofReal]
  have hbound : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ‖F ζ‖ ≤ 104977 := by
    intro ζ hζ
    have hζ1 : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    have hexp1_le3 : Real.exp 1 ≤ 3 := by
      have h16 := Real.add_one_le_exp (-(1 / 6 : ℝ))
      rw [Real.exp_neg] at h16
      have hp6 : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
      have h6 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
        have := mul_le_mul_of_nonneg_right h16 hp6.le
        rw [inv_mul_cancel₀ hp6.ne'] at this; linarith
      have h6pow : Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h6pow]
      linarith [pow_le_pow_left₀ hp6.le h6 6, show (6 / 5 : ℝ) ^ 6 = 46656 / 15625 by norm_num]
    have hfactor : ∀ m : Fin 4,
        (SU2QuatC.ofReal (V m) * su2ExpC (fun j => (a m j : ℂ) + ζ * (v m j : ℂ))).l1Norm ≤ 18 := by
      intro m
      set z : Fin 3 → ℂ := fun j => (a m j : ℂ) + ζ * (v m j : ℂ)
      have hzn : cLinkNorm z ≤ 2 := by
        have h1 := cLinkNorm_ray_le (a m) (v m) ζ
        rw [hζ1, one_mul] at h1
        linarith [ha m, hv m]
      have hu : ‖cLinkSq z‖ ≤ 4 := le_trans (norm_cLinkSq_le z) (by nlinarith [cLinkNorm_nonneg z])
      have hexp_u3 : Real.exp (‖cLinkSq z‖ / 4) ≤ 3 :=
        le_trans (Real.exp_le_exp.mpr (by linarith)) hexp1_le3
      have hl1_exp9 : (su2ExpC z).l1Norm ≤ 9 := by
        unfold su2ExpC SU2QuatC.l1Norm
        simp only [norm_mul]
        have hcos := le_trans (norm_cosHalfSq_le (cLinkSq z)) hexp_u3
        have hsinc : ‖sincHalfSq (cLinkSq z)‖ ≤ 3 / 2 := by
          have := le_trans (norm_sincHalfSq_le (cLinkSq z))
            (mul_le_mul_of_nonneg_left hexp_u3 (by norm_num))
          linarith
        have hz_l1 : ‖z 0‖ + ‖z 1‖ + ‖z 2‖ ≤ 4 := by linarith [l1_le_two_cLinkNorm z]
        have hsum : ‖sincHalfSq (cLinkSq z)‖ * ‖z 0‖ + ‖sincHalfSq (cLinkSq z)‖ * ‖z 1‖ +
            ‖sincHalfSq (cLinkSq z)‖ * ‖z 2‖ ≤ (3 / 2 : ℝ) * 4 := by
          have : ‖sincHalfSq (cLinkSq z)‖ * ‖z 0‖ + ‖sincHalfSq (cLinkSq z)‖ * ‖z 1‖ +
              ‖sincHalfSq (cLinkSq z)‖ * ‖z 2‖ =
              ‖sincHalfSq (cLinkSq z)‖ * (‖z 0‖ + ‖z 1‖ + ‖z 2‖) := by ring
          rw [this]
          exact mul_le_mul hsinc hz_l1 (by positivity) (by norm_num)
        linarith
      calc (SU2QuatC.ofReal (V m) * su2ExpC z).l1Norm
          ≤ (SU2QuatC.ofReal (V m)).l1Norm * (su2ExpC z).l1Norm := SU2QuatC.l1Norm_mul_le _ _
        _ ≤ 2 * 9 := mul_le_mul (SU2QuatC.l1Norm_ofReal_le (V m) (hV m)) hl1_exp9
            (SU2QuatC.l1Norm_nonneg _) (by norm_num)
        _ = 18 := by norm_num
    unfold F wilsonPlaquetteActionC plaquetteQuatC
    have h0 := hfactor 0; have h1 := hfactor 1
    have h2 : (SU2QuatC.conj (SU2QuatC.ofReal (V 2) *
        su2ExpC (fun j => (a 2 j : ℂ) + ζ * (v 2 j : ℂ)))).l1Norm ≤ 18 := by
      rw [SU2QuatC.l1Norm_conj]; exact hfactor 2
    have h3 : (SU2QuatC.conj (SU2QuatC.ofReal (V 3) *
        su2ExpC (fun j => (a 3 j : ℂ) + ζ * (v 3 j : ℂ)))).l1Norm ≤ 18 := by
      rw [SU2QuatC.l1Norm_conj]; exact hfactor 3
    have hprod : ((SU2QuatC.ofReal (V 0) * su2ExpC (fun j => (a 0 j : ℂ) + ζ * (v 0 j : ℂ))) *
        (SU2QuatC.ofReal (V 1) * su2ExpC (fun j => (a 1 j : ℂ) + ζ * (v 1 j : ℂ))) *
        SU2QuatC.conj (SU2QuatC.ofReal (V 2) * su2ExpC (fun j => (a 2 j : ℂ) + ζ * (v 2 j : ℂ))) *
        SU2QuatC.conj (SU2QuatC.ofReal (V 3) * su2ExpC (fun j => (a 3 j : ℂ) + ζ * (v 3 j : ℂ)))).l1Norm ≤
        18 * 18 * 18 * 18 := by
      have p01 := le_trans (SU2QuatC.l1Norm_mul_le _ _)
        (mul_le_mul h0 h1 (SU2QuatC.l1Norm_nonneg _) (by norm_num))
      have p012 := le_trans (SU2QuatC.l1Norm_mul_le _ _)
        (mul_le_mul p01 h2 (SU2QuatC.l1Norm_nonneg _) (by norm_num))
      exact le_trans (SU2QuatC.l1Norm_mul_le _ _)
        (mul_le_mul p012 h3 (SU2QuatC.l1Norm_nonneg _) (by norm_num))
    calc ‖(1 : ℂ) - _‖
        ≤ ‖(1 : ℂ)‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ 1 + 18 * 18 * 18 * 18 := by
          rw [norm_one]; linarith [SU2QuatC.norm_w_le_l1Norm
            ((SU2QuatC.ofReal (V 0) * su2ExpC (fun j => (a 0 j : ℂ) + ζ * (v 0 j : ℂ))) *
              (SU2QuatC.ofReal (V 1) * su2ExpC (fun j => (a 1 j : ℂ) + ζ * (v 1 j : ℂ))) *
              SU2QuatC.conj (SU2QuatC.ofReal (V 2) * su2ExpC (fun j => (a 2 j : ℂ) + ζ * (v 2 j : ℂ))) *
              SU2QuatC.conj (SU2QuatC.ofReal (V 3) * su2ExpC (fun j => (a 3 j : ℂ) + ζ * (v 3 j : ℂ))))]
      _ = 104977 := by norm_num
  have hc := abs_iteratedDeriv_real_le_of_entire hF_diff hfg (by norm_num : (0 : ℝ) < 1) hbound k
  simpa using hc

-- ============================================================================
-- Section 4: Complexified Cell Remainder & All-Order Boltzmann Vertex Bounds
-- ============================================================================

/-- Complexified 5-term Taylor decomposition `su2ExpTermC d z` of `su2ExpC z`. -/
noncomputable def su2ExpTermC (d : Fin 5) (z : Fin 3 → ℂ) : SU2QuatC :=
  let u := cLinkSq z
  match d with
  | ⟨0, _⟩ => ⟨1, 0, 0, 0⟩
  | ⟨1, _⟩ => ⟨0, (1 / 2) * z 0, (1 / 2) * z 1, (1 / 2) * z 2⟩
  | ⟨2, _⟩ => ⟨-(u / 8), 0, 0, 0⟩
  | ⟨3, _⟩ => ⟨0, (sincHalfSq u - 1 / 2) * z 0, (sincHalfSq u - 1 / 2) * z 1,
                 (sincHalfSq u - 1 / 2) * z 2⟩
  | ⟨4, _⟩ => ⟨cosHalfSq u - 1 + u / 8, 0, 0, 0⟩

theorem su2ExpTermC_ofReal (d : Fin 5) (a : Fin 3 → ℝ) :
    su2ExpTermC d (fun j => (a j : ℂ)) = SU2QuatC.ofReal (su2ExpTerm d a) := by
  have hu : cLinkSq (fun j => (a j : ℂ)) = ((linkNorm a : ℂ) ^ 2) := by
    unfold cLinkSq; dsimp only
    have hsq : linkNorm a ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := linkNorm_sq_eq a
    exact_mod_cast hsq.symm
  fin_cases d <;>
    (ext <;> simp [su2ExpTermC, su2ExpTerm, SU2QuatC.ofReal, hu, cosHalfSq_ofReal_sq,
      sincHalfSq_ofReal_sq])

/-- Complex `l1Norm` bound on `su2ExpTermC d z` for `cLinkNorm z ≤ 1`. -/
noncomputable def complexTaylorCoeff (d : Fin 5) : ℝ :=
  match d with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1 / 8
  | ⟨3, _⟩ => 1 / 12
  | ⟨4, _⟩ => 1 / 192

theorem complexTaylorCoeff_nonneg (d : Fin 5) : 0 ≤ complexTaylorCoeff d := by
  fin_cases d <;> norm_num [complexTaylorCoeff]

theorem sum_complexTaylorCoeff_le : (∑ d : Fin 5, complexTaylorCoeff d) ≤ 5 / 2 := by
  rw [Fin.sum_univ_five]; norm_num [complexTaylorCoeff]

theorem l1Norm_su2ExpTermC_le (d : Fin 5) {z : Fin 3 → ℂ} (hz : cLinkNorm z ≤ 1) :
    (su2ExpTermC d z).l1Norm ≤ complexTaylorCoeff d * cLinkNorm z ^ d.val := by
  have hzn := cLinkNorm_nonneg z
  have hu : ‖cLinkSq z‖ ≤ 1 := le_trans (norm_cLinkSq_le z) (by nlinarith)
  have hl1 := l1_le_two_cLinkNorm z
  fin_cases d
  · simp [su2ExpTermC, complexTaylorCoeff, SU2QuatC.l1Norm]
  · simp only [su2ExpTermC, complexTaylorCoeff, SU2QuatC.l1Norm, norm_zero, zero_add, norm_mul,
      show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, pow_one, one_mul]
    linarith
  · simp only [su2ExpTermC, complexTaylorCoeff, SU2QuatC.l1Norm, norm_zero, add_zero, norm_neg,
      norm_div, Complex.norm_ofNat]
    have := norm_cLinkSq_le z
    linarith
  · simp only [su2ExpTermC, complexTaylorCoeff, SU2QuatC.l1Norm, norm_zero, zero_add, norm_mul]
    have hs := le_trans (norm_sincHalfSq_rem_le hu)
      (mul_le_mul_of_nonneg_left (norm_cLinkSq_le z) (by norm_num))
    have hsum : ‖sincHalfSq (cLinkSq z) - 1 / 2‖ * ‖z 0‖ +
        ‖sincHalfSq (cLinkSq z) - 1 / 2‖ * ‖z 1‖ +
        ‖sincHalfSq (cLinkSq z) - 1 / 2‖ * ‖z 2‖ =
        ‖sincHalfSq (cLinkSq z) - 1 / 2‖ * (‖z 0‖ + ‖z 1‖ + ‖z 2‖) := by ring
    rw [hsum]
    calc ‖sincHalfSq (cLinkSq z) - 1 / 2‖ * (‖z 0‖ + ‖z 1‖ + ‖z 2‖)
        ≤ ((1 / 24 : ℝ) * cLinkNorm z ^ 2) * (2 * cLinkNorm z) :=
          mul_le_mul hs hl1 (by positivity) (by positivity)
      _ = (1 / 12 : ℝ) * cLinkNorm z ^ 3 := by ring
  · simp only [su2ExpTermC, complexTaylorCoeff, SU2QuatC.l1Norm, norm_zero, add_zero]
    have hrew : cosHalfSq (cLinkSq z) - 1 + cLinkSq z / 8 =
        cosHalfSq (cLinkSq z) - (1 - cLinkSq z / 8) := by ring
    rw [hrew]
    have hc := norm_cosHalfSq_rem_le hu
    have hsq : ‖cLinkSq z‖ ^ 2 ≤ cLinkNorm z ^ 4 := by
      calc ‖cLinkSq z‖ ^ 2 ≤ (cLinkNorm z ^ 2) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_cLinkSq_le z) 2
        _ = cLinkNorm z ^ 4 := by ring
    calc ‖cosHalfSq (cLinkSq z) - (1 - cLinkSq z / 8)‖
        ≤ (1 / 192 : ℝ) * ‖cLinkSq z‖ ^ 2 := hc
      _ ≤ (1 / 192 : ℝ) * cLinkNorm z ^ 4 := mul_le_mul_of_nonneg_left hsq (by norm_num)

theorem differentiable_su2ExpTermC_ray (d : Fin 5) (a v : Fin 3 → ℝ) :
    let ray : ℂ → Fin 3 → ℂ := fun ζ j => (a j : ℂ) + ζ * (v j : ℂ)
    Differentiable ℂ (fun ζ => (su2ExpTermC d (ray ζ)).w) ∧
    Differentiable ℂ (fun ζ => (su2ExpTermC d (ray ζ)).x) ∧
    Differentiable ℂ (fun ζ => (su2ExpTermC d (ray ζ)).y) ∧
    Differentiable ℂ (fun ζ => (su2ExpTermC d (ray ζ)).z) := by
  dsimp only
  have hc : ∀ j : Fin 3, Differentiable ℂ (fun ζ : ℂ => (a j : ℂ) + ζ * (v j : ℂ)) := fun j =>
    (differentiable_const _).add (differentiable_id.mul (differentiable_const _))
  have hu : Differentiable ℂ (fun ζ : ℂ => cLinkSq (fun j => (a j : ℂ) + ζ * (v j : ℂ))) := by
    unfold cLinkSq
    exact (((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)
  fin_cases d
  · exact ⟨differentiable_const _, differentiable_const _, differentiable_const _, differentiable_const _⟩
  · exact ⟨differentiable_const _, (differentiable_const _).mul (hc 0),
      (differentiable_const _).mul (hc 1), (differentiable_const _).mul (hc 2)⟩
  · exact ⟨(hu.div_const 8).neg, differentiable_const _, differentiable_const _, differentiable_const _⟩
  · have hs : Differentiable ℂ (fun ζ : ℂ =>
        sincHalfSq (cLinkSq (fun j => (a j : ℂ) + ζ * (v j : ℂ))) - 1 / 2) :=
      (differentiable_sincHalfSq.comp hu).sub (differentiable_const _)
    exact ⟨differentiable_const _, hs.mul (hc 0), hs.mul (hc 1), hs.mul (hc 2)⟩
  · have hw : Differentiable ℂ (fun ζ : ℂ =>
        cosHalfSq (cLinkSq (fun j => (a j : ℂ) + ζ * (v j : ℂ))) - 1 +
          cLinkSq (fun j => (a j : ℂ) + ζ * (v j : ℂ)) / 8) :=
      ((differentiable_cosHalfSq.comp hu).sub (differentiable_const _)).add (hu.div_const 8)
    exact ⟨hw, differentiable_const _, differentiable_const _, differentiable_const _⟩

/-- Complexified multi-index term `plaquetteMultiTermC`. -/
noncomputable def plaquetteMultiTermC (V : Fin 4 → SU2Quat) (d : Fin 4 → Fin 5)
    (z : Fin 4 → Fin 3 → ℂ) : SU2QuatC :=
  (SU2QuatC.ofReal (V 0) * su2ExpTermC (d 0) (z 0)) *
  (SU2QuatC.ofReal (V 1) * su2ExpTermC (d 1) (z 1)) *
  (SU2QuatC.conj (su2ExpTermC (d 2) (z 2)) * SU2QuatC.conj (SU2QuatC.ofReal (V 2))) *
  (SU2QuatC.conj (su2ExpTermC (d 3) (z 3)) * SU2QuatC.conj (SU2QuatC.ofReal (V 3)))

theorem plaquetteMultiTermC_ofReal (V : Fin 4 → SU2Quat) (d : Fin 4 → Fin 5)
    (a : Fin 4 → Fin 3 → ℝ) :
    plaquetteMultiTermC V d (fun k j => (a k j : ℂ)) =
      SU2QuatC.ofReal (plaquetteMultiTerm V d a) := by
  unfold plaquetteMultiTermC plaquetteMultiTerm
  simp only [su2ExpTermC_ofReal, ← SU2QuatC.ofReal_mul, ← SU2QuatC.ofReal_conj]

/-- Complexified Wilson plaquette remainder `R_p(V; z)` (`deg ≥ 3`). -/
noncomputable def wilsonPlaquetteRemC (V : Fin 4 → SU2Quat) (z : Fin 4 → Fin 3 → ℂ) : ℂ :=
  -(∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d),
    (plaquetteMultiTermC V d z).w)

theorem wilsonPlaquetteRemC_ofReal (V : Fin 4 → SU2Quat) (a : Fin 4 → Fin 3 → ℝ) :
    wilsonPlaquetteRemC V (fun k j => (a k j : ℂ)) = (wilsonPlaquetteRem V a : ℂ) := by
  rw [wilsonPlaquetteRem_eq_odd_add_even]
  unfold wilsonPlaquetteRemC wilsonPlaquetteRemOdd wilsonPlaquetteRemEven
  simp only [SU2Quat.w_sum, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_sum]
  have hdisj : Disjoint
      (Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d ∧ Odd (multiDeg d)))
      (Finset.univ.filter (fun d : Fin 4 → Fin 5 => 4 ≤ multiDeg d ∧ Even (multiDeg d))) := by
    rw [Finset.disjoint_filter]
    intro d _ h1 h2; exact (Nat.not_even_iff_odd.mpr h1.2) h2.2
  have hunion :
      (Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d ∧ Odd (multiDeg d))) ∪
      (Finset.univ.filter (fun d : Fin 4 → Fin 5 => 4 ≤ multiDeg d ∧ Even (multiDeg d))) =
      Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d) := by
    ext d
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega
    · intro h
      rcases Nat.even_or_odd (multiDeg d) with he | ho
      · right; refine ⟨?_, he⟩; rcases he with ⟨m, hm⟩; omega
      · left; exact ⟨h, ho⟩
  rw [← hunion, Finset.sum_union hdisj, neg_add]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun d _ => ?_; rw [plaquetteMultiTermC_ofReal]; rfl
  · congr 1; refine Finset.sum_congr rfl fun d _ => ?_; rw [plaquetteMultiTermC_ofReal]; rfl

/-- Complexified single-plaquette remainder norm bound:
    for `∀ k, cLinkNorm (z k) ≤ 1` and unit-quaternion `V`,
      `‖wilsonPlaquetteRemC V z‖ ≤ 625 * ∑ k : Fin 4, cLinkNorm (z k) ^ 3`. -/
theorem norm_wilsonPlaquetteRemC_le
    (V : Fin 4 → SU2Quat) (hV : ∀ k : Fin 4, (V k).IsUnit)
    (z : Fin 4 → Fin 3 → ℂ) (hz : ∀ k : Fin 4, cLinkNorm (z k) ≤ 1) :
    ‖wilsonPlaquetteRemC V z‖ ≤ 625 * (∑ k : Fin 4, cLinkNorm (z k) ^ 3) := by
  unfold wilsonPlaquetteRemC
  rw [norm_neg]
  set M : ℝ := max (max (cLinkNorm (z 0)) (cLinkNorm (z 1))) (max (cLinkNorm (z 2)) (cLinkNorm (z 3)))
  have hM_nn : 0 ≤ M := le_trans (cLinkNorm_nonneg (z 0))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have hM_le1 : M ≤ 1 := max_le (max_le (hz 0) (hz 1)) (max_le (hz 2) (hz 3))
  have hleM : ∀ k : Fin 4, cLinkNorm (z k) ≤ M := by
    intro k; fin_cases k
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hM3_le : M ^ 3 ≤ ∑ k : Fin 4, cLinkNorm (z k) ^ 3 := by
    rw [Fin.sum_univ_four]
    have hnn0 := pow_nonneg (cLinkNorm_nonneg (z 0)) 3
    have hnn1 := pow_nonneg (cLinkNorm_nonneg (z 1)) 3
    have hnn2 := pow_nonneg (cLinkNorm_nonneg (z 2)) 3
    have hnn3 := pow_nonneg (cLinkNorm_nonneg (z 3)) 3
    have hcases : M = cLinkNorm (z 0) ∨ M = cLinkNorm (z 1) ∨ M = cLinkNorm (z 2) ∨ M = cLinkNorm (z 3) := by
      dsimp only [M]
      rcases max_choice (max (cLinkNorm (z 0)) (cLinkNorm (z 1))) (max (cLinkNorm (z 2)) (cLinkNorm (z 3)))
        with h1 | h1
      · rcases max_choice (cLinkNorm (z 0)) (cLinkNorm (z 1)) with h2 | h2
        · left; rw [h1, h2]
        · right; left; rw [h1, h2]
      · rcases max_choice (cLinkNorm (z 2)) (cLinkNorm (z 3)) with h2 | h2
        · right; right; left; rw [h1, h2]
        · right; right; right; rw [h1, h2]
    rcases hcases with h | h | h | h <;> rw [h] <;> linarith
  have hterm : ∀ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d),
      ‖(plaquetteMultiTermC V d z).w‖ ≤
        16 * (complexTaylorCoeff (d 0) * complexTaylorCoeff (d 1) *
          complexTaylorCoeff (d 2) * complexTaylorCoeff (d 3)) * M ^ 3 := by
    intro d hd
    have hdeg3 : 3 ≤ multiDeg d := (Finset.mem_filter.mp hd).2
    have hV0 := SU2QuatC.l1Norm_ofReal_le (V 0) (hV 0)
    have hV1 := SU2QuatC.l1Norm_ofReal_le (V 1) (hV 1)
    have hV2 : (SU2QuatC.conj (SU2QuatC.ofReal (V 2))).l1Norm ≤ 2 := by
      rw [SU2QuatC.l1Norm_conj]; exact SU2QuatC.l1Norm_ofReal_le (V 2) (hV 2)
    have hV3 : (SU2QuatC.conj (SU2QuatC.ofReal (V 3))).l1Norm ≤ 2 := by
      rw [SU2QuatC.l1Norm_conj]; exact SU2QuatC.l1Norm_ofReal_le (V 3) (hV 3)
    have hE0 := l1Norm_su2ExpTermC_le (d 0) (hz 0)
    have hE1 := l1Norm_su2ExpTermC_le (d 1) (hz 1)
    have hE2 : (SU2QuatC.conj (su2ExpTermC (d 2) (z 2))).l1Norm ≤
        complexTaylorCoeff (d 2) * cLinkNorm (z 2) ^ (d 2).val := by
      rw [SU2QuatC.l1Norm_conj]; exact l1Norm_su2ExpTermC_le (d 2) (hz 2)
    have hE3 : (SU2QuatC.conj (su2ExpTermC (d 3) (z 3))).l1Norm ≤
        complexTaylorCoeff (d 3) * cLinkNorm (z 3) ^ (d 3).val := by
      rw [SU2QuatC.l1Norm_conj]; exact l1Norm_su2ExpTermC_le (d 3) (hz 3)
    have hf0 : (SU2QuatC.ofReal (V 0) * su2ExpTermC (d 0) (z 0)).l1Norm ≤
        2 * (complexTaylorCoeff (d 0) * cLinkNorm (z 0) ^ (d 0).val) :=
      le_trans (SU2QuatC.l1Norm_mul_le _ _) (mul_le_mul hV0 hE0 (SU2QuatC.l1Norm_nonneg _) (by norm_num))
    have hf1 : (SU2QuatC.ofReal (V 1) * su2ExpTermC (d 1) (z 1)).l1Norm ≤
        2 * (complexTaylorCoeff (d 1) * cLinkNorm (z 1) ^ (d 1).val) :=
      le_trans (SU2QuatC.l1Norm_mul_le _ _) (mul_le_mul hV1 hE1 (SU2QuatC.l1Norm_nonneg _) (by norm_num))
    have hf2 : (SU2QuatC.conj (su2ExpTermC (d 2) (z 2)) * SU2QuatC.conj (SU2QuatC.ofReal (V 2))).l1Norm ≤
        2 * (complexTaylorCoeff (d 2) * cLinkNorm (z 2) ^ (d 2).val) := by
      have h := le_trans (SU2QuatC.l1Norm_mul_le _ _)
        (mul_le_mul hE2 hV2 (SU2QuatC.l1Norm_nonneg _)
          (mul_nonneg (complexTaylorCoeff_nonneg _) (pow_nonneg (cLinkNorm_nonneg _) _)))
      linarith
    have hf3 : (SU2QuatC.conj (su2ExpTermC (d 3) (z 3)) * SU2QuatC.conj (SU2QuatC.ofReal (V 3))).l1Norm ≤
        2 * (complexTaylorCoeff (d 3) * cLinkNorm (z 3) ^ (d 3).val) := by
      have h := le_trans (SU2QuatC.l1Norm_mul_le _ _)
        (mul_le_mul hE3 hV3 (SU2QuatC.l1Norm_nonneg _)
          (mul_nonneg (complexTaylorCoeff_nonneg _) (pow_nonneg (cLinkNorm_nonneg _) _)))
      linarith
    have hc0 : 0 ≤ 2 * (complexTaylorCoeff (d 0) * cLinkNorm (z 0) ^ (d 0).val) :=
      mul_nonneg (by norm_num) (mul_nonneg (complexTaylorCoeff_nonneg _) (pow_nonneg (cLinkNorm_nonneg _) _))
    have hc1 : 0 ≤ 2 * (complexTaylorCoeff (d 1) * cLinkNorm (z 1) ^ (d 1).val) :=
      mul_nonneg (by norm_num) (mul_nonneg (complexTaylorCoeff_nonneg _) (pow_nonneg (cLinkNorm_nonneg _) _))
    have hc2 : 0 ≤ 2 * (complexTaylorCoeff (d 2) * cLinkNorm (z 2) ^ (d 2).val) :=
      mul_nonneg (by norm_num) (mul_nonneg (complexTaylorCoeff_nonneg _) (pow_nonneg (cLinkNorm_nonneg _) _))
    have p01 := le_trans (SU2QuatC.l1Norm_mul_le _ _) (mul_le_mul hf0 hf1 (SU2QuatC.l1Norm_nonneg _) hc0)
    have p012 := le_trans (SU2QuatC.l1Norm_mul_le _ _)
      (mul_le_mul p01 hf2 (SU2QuatC.l1Norm_nonneg _) (mul_nonneg hc0 hc1))
    have p0123 := le_trans (SU2QuatC.l1Norm_mul_le _ _)
      (mul_le_mul p012 hf3 (SU2QuatC.l1Norm_nonneg _) (mul_nonneg (mul_nonneg hc0 hc1) hc2))
    have hr_le : cLinkNorm (z 0) ^ (d 0).val * cLinkNorm (z 1) ^ (d 1).val *
        cLinkNorm (z 2) ^ (d 2).val * cLinkNorm (z 3) ^ (d 3).val ≤ M ^ 3 := by
      have hp0 := pow_le_pow_left₀ (cLinkNorm_nonneg _) (hleM 0) (d 0).val
      have hp1 := pow_le_pow_left₀ (cLinkNorm_nonneg _) (hleM 1) (d 1).val
      have hp2 := pow_le_pow_left₀ (cLinkNorm_nonneg _) (hleM 2) (d 2).val
      have hp3 := pow_le_pow_left₀ (cLinkNorm_nonneg _) (hleM 3) (d 3).val
      have q01 := mul_le_mul hp0 hp1 (pow_nonneg (cLinkNorm_nonneg _) _) (pow_nonneg hM_nn _)
      have q012 := mul_le_mul q01 hp2 (pow_nonneg (cLinkNorm_nonneg _) _)
        (mul_nonneg (pow_nonneg hM_nn _) (pow_nonneg hM_nn _))
      have q0123 := mul_le_mul q012 hp3 (pow_nonneg (cLinkNorm_nonneg _) _)
        (mul_nonneg (mul_nonneg (pow_nonneg hM_nn _) (pow_nonneg hM_nn _)) (pow_nonneg hM_nn _))
      have hpow_eq : M ^ (d 0).val * M ^ (d 1).val * M ^ (d 2).val * M ^ (d 3).val = M ^ multiDeg d := by
        unfold multiDeg; simp only [← pow_add]
      rw [hpow_eq] at q0123
      exact le_trans q0123 (pow_le_pow_of_le_one hM_nn hM_le1 hdeg3)
    have hcc_nn : 0 ≤ 16 * (complexTaylorCoeff (d 0) * complexTaylorCoeff (d 1) *
        complexTaylorCoeff (d 2) * complexTaylorCoeff (d 3)) :=
      mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (complexTaylorCoeff_nonneg _)
        (complexTaylorCoeff_nonneg _)) (complexTaylorCoeff_nonneg _)) (complexTaylorCoeff_nonneg _))
    calc ‖(plaquetteMultiTermC V d z).w‖
        ≤ (plaquetteMultiTermC V d z).l1Norm := SU2QuatC.norm_w_le_l1Norm _
      _ ≤ 16 * (complexTaylorCoeff (d 0) * complexTaylorCoeff (d 1) *
          complexTaylorCoeff (d 2) * complexTaylorCoeff (d 3)) *
          (cLinkNorm (z 0) ^ (d 0).val * cLinkNorm (z 1) ^ (d 1).val *
            cLinkNorm (z 2) ^ (d 2).val * cLinkNorm (z 3) ^ (d 3).val) := by
          unfold plaquetteMultiTermC
          linarith [show 2 * (complexTaylorCoeff (d 0) * cLinkNorm (z 0) ^ (d 0).val) *
            (2 * (complexTaylorCoeff (d 1) * cLinkNorm (z 1) ^ (d 1).val)) *
            (2 * (complexTaylorCoeff (d 2) * cLinkNorm (z 2) ^ (d 2).val)) *
            (2 * (complexTaylorCoeff (d 3) * cLinkNorm (z 3) ^ (d 3).val)) =
            16 * (complexTaylorCoeff (d 0) * complexTaylorCoeff (d 1) *
              complexTaylorCoeff (d 2) * complexTaylorCoeff (d 3)) *
            (cLinkNorm (z 0) ^ (d 0).val * cLinkNorm (z 1) ^ (d 1).val *
              cLinkNorm (z 2) ^ (d 2).val * cLinkNorm (z 3) ^ (d 3).val) by ring]
      _ ≤ 16 * (complexTaylorCoeff (d 0) * complexTaylorCoeff (d 1) *
          complexTaylorCoeff (d 2) * complexTaylorCoeff (d 3)) * M ^ 3 :=
          mul_le_mul_of_nonneg_left hr_le hcc_nn
  have hsum_coeff :
      (∑ d : Fin 4 → Fin 5,
        complexTaylorCoeff (d 0) * complexTaylorCoeff (d 1) *
        complexTaylorCoeff (d 2) * complexTaylorCoeff (d 3)) ≤ (5 / 2 : ℝ) ^ 4 := by
    let e : (Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 4 → Fin 5) :=
      { toFun := fun q i => match i with
          | ⟨0, _⟩ => q.1
          | ⟨1, _⟩ => q.2.1
          | ⟨2, _⟩ => q.2.2.1
          | ⟨3, _⟩ => q.2.2.2
        invFun := fun d => (d 0, d 1, d 2, d 3)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun d => by funext i; fin_cases i <;> rfl }
    have hreindex := Fintype.sum_equiv e
      (fun q : Fin 5 × Fin 5 × Fin 5 × Fin 5 =>
        complexTaylorCoeff q.1 * complexTaylorCoeff q.2.1 *
        complexTaylorCoeff q.2.2.1 * complexTaylorCoeff q.2.2.2)
      (fun d : Fin 4 → Fin 5 =>
        complexTaylorCoeff (d 0) * complexTaylorCoeff (d 1) *
        complexTaylorCoeff (d 2) * complexTaylorCoeff (d 3))
      (fun ⟨_, _, _, _⟩ => rfl)
    rw [← hreindex]
    simp only [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    simp_rw [← Finset.sum_mul]
    simp_rw [← Finset.mul_sum]
    simp_rw [← Finset.sum_mul]
    simp_rw [← Finset.mul_sum]
    simp_rw [← Finset.sum_mul]
    have hnn : 0 ≤ ∑ x : Fin 5, complexTaylorCoeff x := Finset.sum_nonneg (fun d _ => complexTaylorCoeff_nonneg d)
    have h4 : (∑ x : Fin 5, complexTaylorCoeff x) * (∑ x : Fin 5, complexTaylorCoeff x) *
        (∑ x : Fin 5, complexTaylorCoeff x) * (∑ x : Fin 5, complexTaylorCoeff x) =
        (∑ x : Fin 5, complexTaylorCoeff x) ^ 4 := by ring
    rw [h4]
    exact pow_le_pow_left₀ hnn sum_complexTaylorCoeff_le 4
  have hS_le :
      (∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d),
        16 * (complexTaylorCoeff (d 0) * complexTaylorCoeff (d 1) *
          complexTaylorCoeff (d 2) * complexTaylorCoeff (d 3))) ≤ 625 := by
    rw [← Finset.mul_sum]
    have hsub := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d))
      (f := fun d : Fin 4 → Fin 5 => complexTaylorCoeff (d 0) * complexTaylorCoeff (d 1) *
        complexTaylorCoeff (d 2) * complexTaylorCoeff (d 3))
      (fun d => mul_nonneg (mul_nonneg (mul_nonneg (complexTaylorCoeff_nonneg _)
        (complexTaylorCoeff_nonneg _)) (complexTaylorCoeff_nonneg _)) (complexTaylorCoeff_nonneg _))
    have h1 := le_trans hsub hsum_coeff
    linarith [show (16 : ℝ) * (5 / 2 : ℝ) ^ 4 = 625 by norm_num]
  calc ‖∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d),
          (plaquetteMultiTermC V d z).w‖
      ≤ ∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d),
          ‖(plaquetteMultiTermC V d z).w‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d),
          16 * (complexTaylorCoeff (d 0) * complexTaylorCoeff (d 1) *
            complexTaylorCoeff (d 2) * complexTaylorCoeff (d 3)) * M ^ 3 :=
        Finset.sum_le_sum hterm
    _ = (∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d),
          16 * (complexTaylorCoeff (d 0) * complexTaylorCoeff (d 1) *
            complexTaylorCoeff (d 2) * complexTaylorCoeff (d 3))) * M ^ 3 :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 625 * M ^ 3 := mul_le_mul_of_nonneg_right hS_le (pow_nonneg hM_nn 3)
    _ ≤ 625 * (∑ k : Fin 4, cLinkNorm (z k) ^ 3) := mul_le_mul_of_nonneg_left hM3_le (by norm_num)

/-- Extract the complexified 4-link tuple of plaquette `p` from `z : Fin 45 → Fin 3 → ℂ`. -/
def cellPlaqFluctC {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    (p : P) (z : Fin 45 → Fin 3 → ℂ) : Fin 4 → Fin 3 → ℂ :=
  fun k => match S.edge p k with
    | some i => z i
    | none => 0

/-- Complexified cell Wilson action remainder `cellWilsonActionRemC S β z`. -/
noncomputable def cellWilsonActionRemC {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    (β : ℝ) (z : Fin 45 → Fin 3 → ℂ) : ℂ :=
  (β : ℂ) * ∑ p : P, wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z)

theorem cellWilsonActionRemC_ofReal {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    (β : ℝ) (a : CellFluct) :
    cellWilsonActionRemC S β (fun i j => (a i j : ℂ)) = (cellWilsonActionRem S β a : ℂ) := by
  unfold cellWilsonActionRemC cellWilsonActionRem
  rw [Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have hfluct : cellPlaqFluctC S p (fun i j => (a i j : ℂ)) =
      fun k j => (cellPlaqFluct S p a k j : ℂ) := by
    funext k j; unfold cellPlaqFluctC cellPlaqFluct
    cases S.edge p k <;> simp
  rw [hfluct, wilsonPlaquetteRemC_ofReal]

theorem differentiable_cellWilsonActionRemC_ray {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    (β : ℝ) (a v : CellFluct) :
    Differentiable ℂ (fun ζ : ℂ =>
      cellWilsonActionRemC S β (fun i j => (a i j : ℂ) + ζ * (v i j : ℂ))) := by
  unfold cellWilsonActionRemC wilsonPlaquetteRemC
  refine (differentiable_const _).mul (Differentiable.fun_sum fun p _ => ?_)
  refine (Differentiable.fun_sum fun d _ => ?_).neg
  have hray : ∀ k : Fin 4,
      Differentiable ℂ (fun ζ : ℂ => (su2ExpTermC (d k)
        (cellPlaqFluctC S p (fun i j => (a i j : ℂ) + ζ * (v i j : ℂ)) k)).w) ∧
      Differentiable ℂ (fun ζ : ℂ => (su2ExpTermC (d k)
        (cellPlaqFluctC S p (fun i j => (a i j : ℂ) + ζ * (v i j : ℂ)) k)).x) ∧
      Differentiable ℂ (fun ζ : ℂ => (su2ExpTermC (d k)
        (cellPlaqFluctC S p (fun i j => (a i j : ℂ) + ζ * (v i j : ℂ)) k)).y) ∧
      Differentiable ℂ (fun ζ : ℂ => (su2ExpTermC (d k)
        (cellPlaqFluctC S p (fun i j => (a i j : ℂ) + ζ * (v i j : ℂ)) k)).z) := by
    intro k
    unfold cellPlaqFluctC
    cases h : S.edge p k with
    | none =>
      simp only
      exact ⟨differentiable_const _, differentiable_const _, differentiable_const _, differentiable_const _⟩
    | some i =>
      simp only
      exact differentiable_su2ExpTermC_ray (d k) (a i) (v i)
  unfold plaquetteMultiTermC
  have h0 := differentiable_quatMulC (differentiable_quatConstC (SU2QuatC.ofReal (S.bg p 0))) (hray 0)
  have h1 := differentiable_quatMulC (differentiable_quatConstC (SU2QuatC.ofReal (S.bg p 1))) (hray 1)
  have h2 := differentiable_quatMulC (differentiable_quatConjC (hray 2))
    (differentiable_quatConstC (SU2QuatC.conj (SU2QuatC.ofReal (S.bg p 2))))
  have h3 := differentiable_quatMulC (differentiable_quatConjC (hray 3))
    (differentiable_quatConstC (SU2QuatC.conj (SU2QuatC.ofReal (S.bg p 3))))
  exact (differentiable_quatMulC (differentiable_quatMulC (differentiable_quatMulC h0 h1) h2) h3).1

/-- Complex cell remainder bound on `∀ i, cLinkNorm (z i) ≤ r` (`0 ≤ r ≤ 1`):
    `‖cellWilsonActionRemC S β z‖ ≤ 168750 * β * r^3`. -/
theorem norm_cellWilsonActionRemC_le {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {β r : ℝ} (hβ : 0 ≤ β) (_hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (z : Fin 45 → Fin 3 → ℂ) (hz : ∀ i : Fin 45, cLinkNorm (z i) ≤ r) :
    ‖cellWilsonActionRemC S β z‖ ≤ 168750 * β * r ^ 3 := by
  unfold cellWilsonActionRemC
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβ]
  have hplaq : ∀ p : P, ‖wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z)‖ ≤
      625 * (∑ k : Fin 4, cLinkNorm (cellPlaqFluctC S p z k) ^ 3) := fun p =>
    norm_wilsonPlaquetteRemC_le (S.bg p) (S.bg_isUnit p) (cellPlaqFluctC S p z) fun k => by
      unfold cellPlaqFluctC
      cases h : S.edge p k with
      | none =>
        have h0 : cLinkNorm (0 : Fin 3 → ℂ) = 0 := by unfold cLinkNorm; simp
        rw [h0]; linarith
      | some i => exact le_trans (hz i) hr1
  have hinc : (∑ p : P, ∑ k : Fin 4, cLinkNorm (cellPlaqFluctC S p z k) ^ 3) ≤
      6 * (∑ i : Fin 45, cLinkNorm (z i) ^ 3) := by
    have hprod : (∑ p : P, ∑ k : Fin 4, cLinkNorm (cellPlaqFluctC S p z k) ^ 3) =
        ∑ pk : P × Fin 4, cLinkNorm (cellPlaqFluctC S pk.1 z pk.2) ^ 3 :=
      (Fintype.sum_prod_type (fun pk : P × Fin 4 => cLinkNorm (cellPlaqFluctC S pk.1 z pk.2) ^ 3)).symm
    rw [hprod]
    have hterm : ∀ pk : P × Fin 4,
        cLinkNorm (cellPlaqFluctC S pk.1 z pk.2) ^ 3 =
          ∑ i : Fin 45, if S.edge pk.1 pk.2 = some i then cLinkNorm (z i) ^ 3 else 0 := by
      intro pk; unfold cellPlaqFluctC
      cases h : S.edge pk.1 pk.2 with
      | none =>
        have h0 : cLinkNorm (0 : Fin 3 → ℂ) = 0 := by unfold cLinkNorm; simp
        rw [h0]; simp
      | some i₀ =>
        simp only [Option.some.injEq]
        rw [Finset.sum_ite_eq Finset.univ i₀]; simp
    simp_rw [hterm]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.filter fun pk : P × Fin 4 => S.edge pk.1 pk.2 = some i).card : ℝ) ≤ 6 :=
      by exact_mod_cast S.incidence_le_six i
    exact mul_le_mul_of_nonneg_right hcard (pow_nonneg (cLinkNorm_nonneg (z i)) 3)
  have hsum45 : (∑ i : Fin 45, cLinkNorm (z i) ^ 3) ≤ 45 * r ^ 3 := by
    calc (∑ i : Fin 45, cLinkNorm (z i) ^ 3)
        ≤ ∑ _i : Fin 45, r ^ 3 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (cLinkNorm_nonneg _) (hz i) 3
      _ = 45 * r ^ 3 := by simp
  have h1 : ‖∑ p : P, wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z)‖ ≤
      625 * (6 * (45 * r ^ 3)) := by
    calc ‖∑ p : P, wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z)‖
        ≤ ∑ p : P, ‖wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z)‖ := norm_sum_le _ _
      _ ≤ ∑ p : P, 625 * (∑ k : Fin 4, cLinkNorm (cellPlaqFluctC S p z k) ^ 3) :=
          Finset.sum_le_sum fun p _ => hplaq p
      _ = 625 * (∑ p : P, ∑ k : Fin 4, cLinkNorm (cellPlaqFluctC S p z k) ^ 3) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 625 * (6 * (∑ i : Fin 45, cLinkNorm (z i) ^ 3)) :=
          mul_le_mul_of_nonneg_left hinc (by norm_num)
      _ ≤ 625 * (6 * (45 * r ^ 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum45 (by norm_num)) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left h1 hβ
  linarith [show β * (625 * (6 * (45 * r ^ 3))) = 168750 * β * r ^ 3 by ring]

/-- **Headline All-Order Boltzmann Vertex Derivative Bound (Unrescaled Coordinates):**
    For any `CellPlaquetteSystem P`, `a ∈ cellSmallFieldDomain (shrinkingCutoff β)`,
    any direction `v` with `∀ i, linkNorm (v i) ≤ 1`, and ALL `β ≥ (1350000 : ℝ) ^ 8`:
      `|iteratedDeriv k (fun t : ℝ => Real.exp (-(cellWilsonActionRem S β (fun i j => a i j + t * v i j)))) 0|`
      `  ≤ 3 * (β ^ (3 / 8 : ℝ)) ^ k * k!`. -/
theorem abs_iteratedDeriv_boltzmann_le
    {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {β : ℝ} (hβ : (1350000 : ℝ) ^ 8 ≤ β)
    {a v : CellFluct}
    (ha : a ∈ cellSmallFieldDomain (shrinkingCutoff β))
    (hv : ∀ i : Fin 45, linkNorm (v i) ≤ 1)
    (k : ℕ) :
    |iteratedDeriv k
      (fun t : ℝ => Real.exp (-(cellWilsonActionRem S β (fun i j => a i j + t * v i j)))) 0| ≤
      3 * (β ^ (3 / 8 : ℝ)) ^ k * (k.factorial : ℝ) := by
  have hβ324 : 324 ≤ β := le_trans (by norm_num) hβ
  have hβ1 : 1 ≤ β := by linarith
  have hβpos : 0 < β := by linarith
  set R : ℝ := shrinkingCutoff β
  have hR_pos : 0 < R := shrinkingCutoff_pos hβ1
  have hR_q : R ≤ 1 / 4 := shrinkingCutoff_le_quarter hβ324
  set F : ℂ → ℂ := fun ζ =>
    Complex.exp (-(cellWilsonActionRemC S β (fun i j => (a i j : ℂ) + ζ * (v i j : ℂ))))
  have hF_diff : Differentiable ℂ F :=
    Complex.differentiable_exp.comp (differentiable_cellWilsonActionRemC_ray S β a v).neg
  have hfg : ∀ t : ℝ, F (t : ℂ) =
      (Real.exp (-(cellWilsonActionRem S β (fun i j => a i j + t * v i j))) : ℂ) := fun t => by
    dsimp only [F]
    have hrew : (fun i j => (a i j : ℂ) + (t : ℂ) * (v i j : ℂ)) =
        fun i j => ((a i j + t * v i j : ℝ) : ℂ) := by
      funext i j; push_cast; rfl
    rw [hrew, cellWilsonActionRemC_ofReal, ← Complex.ofReal_neg, Complex.ofReal_exp]
  have hbound : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ‖F ζ‖ ≤ 3 := by
    intro ζ hζ
    have hζR : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    have hz : ∀ i : Fin 45, cLinkNorm (fun j => (a i j : ℂ) + ζ * (v i j : ℂ)) ≤ 2 * R := by
      intro i
      have h1 := cLinkNorm_ray_le (a i) (v i) ζ
      rw [hζR] at h1
      have h2 := mul_le_mul_of_nonneg_left (hv i) hR_pos.le
      linarith [ha i]
    have hrem := norm_cellWilsonActionRemC_le S hβpos.le (by positivity) (by linarith)
      (fun i j => (a i j : ℂ) + ζ * (v i j : ℂ)) hz
    have hβR3 : β * R ^ 3 = (β ^ (1 / 8 : ℝ))⁻¹ := by
      dsimp only [R, shrinkingCutoff]
      rw [← Real.rpow_natCast (β ^ (-(3 / 8 : ℝ))) 3, ← Real.rpow_mul hβpos.le]
      have h1eq : β * β ^ (-(3 / 8 : ℝ) * (3 : ℕ)) = β ^ (1 : ℝ) * β ^ (-(9 / 8 : ℝ)) := by
        rw [Real.rpow_one]; norm_num
      rw [h1eq, ← Real.rpow_add hβpos, show (1 : ℝ) + -(9 / 8 : ℝ) = -(1 / 8 : ℝ) by norm_num,
        Real.rpow_neg hβpos.le]
    have hrem_le1 : ‖cellWilsonActionRemC S β (fun i j => (a i j : ℂ) + ζ * (v i j : ℂ))‖ ≤ 1 := by
      have hpow8 : (1350000 : ℝ) ≤ β ^ (1 / 8 : ℝ) := by
        have hle := Real.rpow_le_rpow (by positivity) hβ (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rw [← Real.rpow_natCast (1350000 : ℝ) 8, ← Real.rpow_mul (by norm_num)] at hle
        norm_num at hle
        exact hle
      have hpos8 : 0 < β ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hβpos _
      calc ‖cellWilsonActionRemC S β (fun i j => (a i j : ℂ) + ζ * (v i j : ℂ))‖
          ≤ 168750 * β * (2 * R) ^ 3 := hrem
        _ = 1350000 * (β * R ^ 3) := by ring
        _ = 1350000 / β ^ (1 / 8 : ℝ) := by rw [hβR3, ← div_eq_mul_inv]
        _ ≤ 1 := by rw [div_le_one hpos8]; exact hpow8
    have hexp1_le3 : Real.exp 1 ≤ 3 := by
      have h16 := Real.add_one_le_exp (-(1 / 6 : ℝ))
      rw [Real.exp_neg] at h16
      have hp6 : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
      have h6 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
        have := mul_le_mul_of_nonneg_right h16 hp6.le
        rw [inv_mul_cancel₀ hp6.ne'] at this; linarith
      have h6pow : Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h6pow]
      linarith [pow_le_pow_left₀ hp6.le h6 6, show (6 / 5 : ℝ) ^ 6 = 46656 / 15625 by norm_num]
    dsimp only [F]
    rw [Complex.norm_exp]
    have hre : (-(cellWilsonActionRemC S β (fun i j => (a i j : ℂ) + ζ * (v i j : ℂ)))).re ≤ 1 :=
      le_trans (Complex.re_le_norm _) (by rw [norm_neg]; exact hrem_le1)
    exact le_trans (Real.exp_le_exp.mpr hre) hexp1_le3
  have hc := abs_iteratedDeriv_real_le_of_entire hF_diff hfg hR_pos hbound k
  have hinvR : 1 / R = β ^ (3 / 8 : ℝ) := by
    dsimp only [R, shrinkingCutoff]
    rw [Real.rpow_neg hβpos.le, one_div, inv_inv]
  rwa [hinvR] at hc

/-- **Headline Gaussian-Rescaled BKAR Vertex Derivative Bound (`M₀ = 3, C_vert = 1 / 2`):**
    In standard Gaussian coordinates `t ↦ a + (t / √β) • v` (matching `correlatedCellGaussian`
    and Session 1's `BlockSpinBKARVertexExpansion`!), for ALL `k : ℕ`, ALL
    `a ∈ cellSmallFieldDomain (shrinkingCutoff β)`, ALL directions `v` with `∀ i, linkNorm (v i) ≤ 1`,
    and ALL `β ≥ (1350000 : ℝ) ^ 8`:
      `|iteratedDeriv k (fun t => Real.exp (-(cellWilsonActionRem S β (a + (t / √β) • v)))) 0|`
      `  ≤ 3 * (β ^ (-(1 / 8 : ℝ))) ^ k * k! ≤ 3 * (1 / 2 : ℝ) ^ k * k!`. -/
theorem abs_iteratedDeriv_boltzmann_rescaled_le
    {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {β : ℝ} (hβ : (1350000 : ℝ) ^ 8 ≤ β)
    {a v : CellFluct}
    (ha : a ∈ cellSmallFieldDomain (shrinkingCutoff β))
    (hv : ∀ i : Fin 45, linkNorm (v i) ≤ 1)
    (k : ℕ) :
    |iteratedDeriv k
      (fun t : ℝ => Real.exp (-(cellWilsonActionRem S β
        (fun i j => a i j + (t / Real.sqrt β) * v i j)))) 0| ≤
      3 * (β ^ (-(1 / 8 : ℝ))) ^ k * (k.factorial : ℝ) ∧
    |iteratedDeriv k
      (fun t : ℝ => Real.exp (-(cellWilsonActionRem S β
        (fun i j => a i j + (t / Real.sqrt β) * v i j)))) 0| ≤
      3 * (1 / 2 : ℝ) ^ k * (k.factorial : ℝ) := by
  have hβ324 : 324 ≤ β := le_trans (by norm_num) hβ
  have hβ1 : 1 ≤ β := by linarith
  have hβpos : 0 < β := by linarith
  have hrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβpos
  set R_a : ℝ := shrinkingCutoff β
  have hRa_pos : 0 < R_a := shrinkingCutoff_pos hβ1
  have hRa_q : R_a ≤ 1 / 4 := shrinkingCutoff_le_quarter hβ324
  set R : ℝ := β ^ (1 / 8 : ℝ)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hβpos _
  have hR_div : R / Real.sqrt β = R_a := by
    dsimp only [R, R_a, shrinkingCutoff]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hβpos]
    norm_num
  set F : ℂ → ℂ := fun ζ =>
    Complex.exp (-(cellWilsonActionRemC S β
      (fun i j => (a i j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (v i j : ℂ))))
  have hF_diff : Differentiable ℂ F := by
    have hcomp : F = (fun w : ℂ => Complex.exp (-(cellWilsonActionRemC S β
        (fun i j => (a i j : ℂ) + w * (v i j : ℂ))))) ∘ (fun ζ : ℂ => ζ / (Real.sqrt β : ℂ)) := rfl
    rw [hcomp]
    exact (Complex.differentiable_exp.comp
      (differentiable_cellWilsonActionRemC_ray S β a v).neg).comp
      (differentiable_id.div_const _)
  have hfg : ∀ t : ℝ, F (t : ℂ) =
      (Real.exp (-(cellWilsonActionRem S β
        (fun i j => a i j + (t / Real.sqrt β) * v i j))) : ℂ) := fun t => by
    dsimp only [F]
    have hrew : (fun i j => (a i j : ℂ) + ((t : ℂ) / (Real.sqrt β : ℂ)) * (v i j : ℂ)) =
        fun i j => ((a i j + (t / Real.sqrt β) * v i j : ℝ) : ℂ) := by
      funext i j; push_cast; rfl
    rw [hrew, cellWilsonActionRemC_ofReal, ← Complex.ofReal_neg, Complex.ofReal_exp]
  have hbound : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ‖F ζ‖ ≤ 3 := by
    intro ζ hζ
    have hζR : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    have hnorm_div : ‖ζ / (Real.sqrt β : ℂ)‖ = R_a := by
      rw [norm_div, hζR, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrt_pos, hR_div]
    have hz : ∀ i : Fin 45,
        cLinkNorm (fun j => (a i j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (v i j : ℂ)) ≤ 2 * R_a := by
      intro i
      have h1 := cLinkNorm_ray_le (a i) (v i) (ζ / (Real.sqrt β : ℂ))
      rw [hnorm_div] at h1
      have h2 := mul_le_mul_of_nonneg_left (hv i) hRa_pos.le
      linarith [ha i]
    have hrem := norm_cellWilsonActionRemC_le S hβpos.le (by positivity) (by linarith)
      (fun i j => (a i j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (v i j : ℂ)) hz
    have hβR3 : β * R_a ^ 3 = (β ^ (1 / 8 : ℝ))⁻¹ := by
      dsimp only [R_a, shrinkingCutoff]
      rw [← Real.rpow_natCast (β ^ (-(3 / 8 : ℝ))) 3, ← Real.rpow_mul hβpos.le]
      have h1eq : β * β ^ (-(3 / 8 : ℝ) * (3 : ℕ)) = β ^ (1 : ℝ) * β ^ (-(9 / 8 : ℝ)) := by
        rw [Real.rpow_one]; norm_num
      rw [h1eq, ← Real.rpow_add hβpos, show (1 : ℝ) + -(9 / 8 : ℝ) = -(1 / 8 : ℝ) by norm_num,
        Real.rpow_neg hβpos.le]
    have hrem_le1 : ‖cellWilsonActionRemC S β
        (fun i j => (a i j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (v i j : ℂ))‖ ≤ 1 := by
      have hpow8 : (1350000 : ℝ) ≤ β ^ (1 / 8 : ℝ) := by
        have hle := Real.rpow_le_rpow (by positivity) hβ (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rw [← Real.rpow_natCast (1350000 : ℝ) 8, ← Real.rpow_mul (by norm_num)] at hle
        norm_num at hle
        exact hle
      calc ‖cellWilsonActionRemC S β
            (fun i j => (a i j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (v i j : ℂ))‖
          ≤ 168750 * β * (2 * R_a) ^ 3 := hrem
        _ = 1350000 * (β * R_a ^ 3) := by ring
        _ = 1350000 / β ^ (1 / 8 : ℝ) := by rw [hβR3, ← div_eq_mul_inv]
        _ ≤ 1 := by rw [div_le_one hR_pos]; exact hpow8
    have hexp1_le3 : Real.exp 1 ≤ 3 := by
      have h16 := Real.add_one_le_exp (-(1 / 6 : ℝ))
      rw [Real.exp_neg] at h16
      have hp6 : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
      have h6 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
        have := mul_le_mul_of_nonneg_right h16 hp6.le
        rw [inv_mul_cancel₀ hp6.ne'] at this; linarith
      have h6pow : Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h6pow]
      linarith [pow_le_pow_left₀ hp6.le h6 6, show (6 / 5 : ℝ) ^ 6 = 46656 / 15625 by norm_num]
    dsimp only [F]
    rw [Complex.norm_exp]
    have hre : (-(cellWilsonActionRemC S β
        (fun i j => (a i j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (v i j : ℂ)))).re ≤ 1 :=
      le_trans (Complex.re_le_norm _) (by rw [norm_neg]; exact hrem_le1)
    exact le_trans (Real.exp_le_exp.mpr hre) hexp1_le3
  have hc := abs_iteratedDeriv_real_le_of_entire hF_diff hfg hR_pos hbound k
  have hinvR : 1 / R = β ^ (-(1 / 8 : ℝ)) := by
    dsimp only [R]; rw [Real.rpow_neg hβpos.le, one_div]
  rw [hinvR] at hc
  refine ⟨hc, le_trans hc ?_⟩
  have hdecay : β ^ (-(1 / 8 : ℝ)) ≤ 1 / 2 := by
    rw [Real.rpow_neg hβpos.le, inv_eq_one_div]
    have h2_le : (2 : ℝ) ≤ β ^ (1 / 8 : ℝ) := by
      have h28 : (2 : ℝ) ^ 8 ≤ β := le_trans (by norm_num) hβ
      have hle := Real.rpow_le_rpow (by positivity) h28 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [← Real.rpow_natCast (2 : ℝ) 8, ← Real.rpow_mul (by norm_num)] at hle
      norm_num at hle
      exact hle
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2_le
  have hpow := pow_le_pow_left₀ (Real.rpow_pos_of_pos hβpos _).le hdecay k
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num))
    (Nat.cast_nonneg _)

end MathIR.YM.BlockSpinWilsonVertexDerivatives
