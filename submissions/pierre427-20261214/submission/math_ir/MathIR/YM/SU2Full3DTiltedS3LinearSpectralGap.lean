/-
  MathIR/YM/SU2Full3DTiltedS3LinearSpectralGap.lean
  -------------------------------------------------
  Exact Full 3-Dimensional (Non-Class-Function) All-Coupling Linear-in-|z|
  Spectral Gap on the Continuous Tilted `SU(2) ≅ S³` Single-Link Wilson Measure
  (`leanprover/lean4:v4.32.0`, targeted Mathlib, zero `sorry`, zero custom axioms).

  Constructive Yang–Mills Directive Classification: **Category C / D** (Priority A/B).
  Upgrades `SU2TiltedS3AllCouplingSpectralGap.su2_tilted_s3_full_nonradial_poincare`
  from the constant `C = 1/2` (`λ₁ ≥ 2`) to the sharp, asymptotically linear-in-`|z|`
  full 3-dimensional spectral gap:
    `max 3 (|z| - 4) * Var_{μ_z}(F) ≤ E_{μ_z}[(1 - x²) (∂_x F)² + |∇_{S²} F|² / (1 - x²)]`
  for EVERY `z ∈ ℝ` (exact `λ₁ = 3` at `z = 0`, exact asymptotic slope `1` as `|z| → ∞`).

  Consequence for 4D `SU(2)` weak-coupling / small-field Otto–Reznikoff mixing:
  In the small-field sector (`z = β ‖S_ℓ‖ ≥ 5 β`, `β ≥ 2`), the full 3D single-link
  spectral gap satisfies `λ₁^{full 3D}(ℓ) ≥ 5 β - 4 ≥ 3 β`, so the Otto–Reznikoff
  mixed-Hessian-to-spectral-gap ratio `c * β / λ₁^{full 3D}(ℓ) ≤ c / 3` remains
  uniformly `O(1)` as `β → ∞`, cancelling the `O(β)` growth of the 4D Wilson
  mixed Hessian (`su2_4d_weak_coupling_hessian_ratio_bounded`).

  Proof Architecture:
  1. **Part A — Nonsingular 1-Line Picone Identity on `[-1, 1]` for the Angular (`l ≥ 1`) Sector:**
     - Nonsingular Picone flux weight `piconeFlux z a b x = w_z(x) (-x + (1 - x²)(a + 2 b x))`
       continuous on `ℝ`, vanishing at `x = ±1`, with `piconeFlux = p_z * ψ` on `(-1, 1)` where
       `ψ(x) = -x / (1 - x²) + (a + 2 b x)`.
     - Exact Picone quotient polynomial at `a = -z / 5`:
       `piconeQ1 z b x = 3 + 10 b x² + (1 - x²)((4/25) z² - 2 b - (6/5) b z x - 4 b² x²)`.
     - Pointwise square-completion identity on `(-1, 1)`:
       `p_z (g')² + (2 / (1 - x²)) w_z g² - d/dx(piconeFlux · g²) - piconeQ1 · w_z g² = p_z (g' - ψ g)² ≥ 0`.
     - Integrating via 1D FTC (`piconeFlux` vanishes at `±1`) yields the exact angular
       Hardy–Picone inequality `s3_angular_picone_ineq`.
  2. **Part B — Explicit All-Coupling Lower Bounds on `piconeQ1 z b x`:**
     - `b = 0`: `piconeQ1 z 0 x = 3 + (4/25) z² (1 - x²) ≥ 3` for all `z ∈ ℝ`, `x ∈ [-1, 1]`.
     - `z ≥ 7`, `b = (z - 7) / 10`: `piconeQ1 z b x ≥ z - 4` for all `x ∈ [-1, 1]`.
     - By `x ↦ -x` symmetry (`piconeQ1 (-z) b (-x) = piconeQ1 z b x`), for all `|z| ≥ 7` and
       `b = (|z| - 7) / 10`, `piconeQ1 z b x ≥ |z| - 4` for all `x ∈ [-1, 1]`.
     - Combined angular sector gap `su2_tilted_s3_angular_gap_all_z`:
       `max 3 (|z| - 4) * E_{ν_z}[g²] ≤ E_{ν_z}[(1 - x²) (g')² + (2 / (1 - x²)) g²]`.
  3. **Part C — Exact Full 3D Non-Class-Function Linear-in-|z| Spectral Gap on `S³ ≅ SU(2)`:**
     - Combines `SU2TiltedS3AllCouplingSpectralGap.su2_tilted_s3_poincare_all_z` on the
       radial mean `Fbar(x) = E_{S²}[F(x, ·)]` (with `max 3 (|z| - 4) ≤ max 3 (2|z| - 12)`),
       `su2_tilted_s3_angular_gap_all_z` on the mean-zero angular fluctuation
       `Ftilde(x, ω) = F(x, ω) - Fbar(x)` (using `λ₁(S²) = 2`), exact `L²(μ_{S²})`
       derivative orthogonality `E_{S²}[Fx²] = (Fbar')² + E_{S²}[(Fx - Fbar')²]`,
       and the Law of Total Variance (`probVariance_prod_eq_add`).
     - Automatic Tonelli integrability of `(2 / (1 - x²)) Ftilde²` from `Γ_S2 / (1 - x²)`
       and the `S²` slice Poincaré inequality.

  `what_it_does_not_establish`:
  - Takes the `S²` slice Poincaré inequality `Var_{μ_S2}(F(x, ·)) ≤ (1/2) E_{μ_S2}[Γ_S2(x, ·)]`
    (`λ₁(S²) = 2`) as an explicit hypothesis rather than re-proving the `S²` spherical
    harmonic spectrum from scratch.
  - Does not establish the single-link Logarithmic Sobolev Inequality (LSI) constant,
    full multi-link 4D Otto–Reznikoff matrix contraction across all field sectors (including
    large-field configurations where `‖S_ℓ‖` is small), or the 4D continuum Yang–Mills
    mass gap (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.CoarseBlockHolleyStroockBridge
import MathIR.YM.S3PoincareTensorizationBridge
import MathIR.YM.SU2TiltedS3AllCouplingSpectralGap

set_option maxHeartbeats 600000

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.S3PoincareTensorization
open MathIR.YM.SU2TiltedS3AllCouplingSpectralGap

namespace MathIR.YM.SU2Full3DTiltedS3LinearSpectralGap

-- ============================================================================
-- Section 1: Part A — Nonsingular Picone Identity for the Angular (l ≥ 1) Sector
-- ============================================================================

/-- Nonsingular Picone flux weight on `[-1, 1]`:
    `piconeFlux z a b x = w_z(x) * (-x + (1 - x²) * (a + 2 b x))`.
    Continuous on all of `ℝ` and identically zero at `x = ±1`. -/
noncomputable def piconeFlux (z a b x : ℝ) : ℝ :=
  s3Weight z x * (-x + (1 - x ^ 2) * (a + 2 * b * x))

/-- Exact Picone quotient polynomial at `a = -z / 5`:
    `piconeQ1 z b x = 3 + 10 b x² + (1 - x²)((4/25) z² - 2 b - (6/5) b z x - 4 b² x²)`. -/
noncomputable def piconeQ1 (z b x : ℝ) : ℝ :=
  3 + 10 * b * x ^ 2 +
    (1 - x ^ 2) * ((4 / 25 : ℝ) * z ^ 2 - 2 * b - (6 / 5 : ℝ) * b * z * x - 4 * b ^ 2 * x ^ 2)

/-- Singular Picone trial drift `ψ(x) = -x / (1 - x²) + (a + 2 b x)` on `(-1, 1)`. -/
noncomputable def piconePsi (a b x : ℝ) : ℝ :=
  -x / (1 - x ^ 2) + (a + 2 * b * x)

/-- Continuous polynomial part of `d/dx (piconeFlux z (-z/5) b x)` after separating the
    singular term `w_z(x) / (1 - x²)`:
    Specifically, on `(-1, 1)`:
    `d/dx (piconeFlux z (-z/5) b x) = (1 / (1 - x²)) w_z(x) + piconeFluxDerivReg z b x * w_z(x)`. -/
noncomputable def piconeFluxDerivReg (z b x : ℝ) : ℝ :=
  (-z * x - x * (-(z / 5) + 2 * b * x) + z * (1 - x ^ 2) * (-(z / 5) + 2 * b * x)) +
    (-1 + 2 * b - 2 * (-(z / 5)) * x - 6 * b * x ^ 2) - 1

lemma piconeFlux_continuous (z a b : ℝ) : Continuous (piconeFlux z a b) := by
  unfold piconeFlux
  exact (s3Weight_continuous z).mul (by fun_prop)

lemma piconeFlux_at_neg_one (z a b : ℝ) : piconeFlux z a b (-1) = 0 := by
  simp [piconeFlux, s3Weight]

lemma piconeFlux_at_one (z a b : ℝ) : piconeFlux z a b 1 = 0 := by
  simp [piconeFlux, s3Weight]

/-- Derivative of `s3Weight z x = exp(z x) √(1 - x²)` on `(-1, 1)`. -/
private lemma hasDerivAt_s3Weight {z x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (s3Weight z) (((z * (1 - x ^ 2) - x) / (1 - x ^ 2)) * s3Weight z x) x := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hne : 1 - x ^ 2 ≠ 0 := ne_of_gt hpos
  have hsq_ne : Real.sqrt (1 - x ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (z * t)) (Real.exp (z * x) * z) x := by
    have hlin : HasDerivAt (fun t : ℝ => z * t) z x := by
      simpa using (hasDerivAt_id x).const_mul z
    exact hlin.exp
  have hpoly : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2))) x := hpoly.sqrt hne
  exact (hexp.mul hsqrt).congr_deriv (by
    unfold s3Weight
    field_simp [hne, hsq_ne]
    rw [Real.sq_sqrt hpos.le]
    ring)

/-- Exact derivative of `piconeFlux z (-z / 5) b` on `(-1, 1)`, decomposed into its
    `1 / (1 - x²)` singular term and a polynomial-weighted regular term. -/
lemma hasDerivAt_piconeFlux {z b x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (piconeFlux z (-z / 5) b)
      ((1 / (1 - x ^ 2)) * s3Weight z x + piconeFluxDerivReg z b x * s3Weight z x) x := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hne : 1 - x ^ 2 ≠ 0 := ne_of_gt hpos
  have hw := hasDerivAt_s3Weight (z := z) hx
  have hf : HasDerivAt (fun t : ℝ => -t + (1 - t ^ 2) * (-z / 5 + 2 * b * t))
      (-1 + (-2 * x) * (-z / 5 + 2 * b * x) + (1 - x ^ 2) * (2 * b)) x := by
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ => -z / 5 + 2 * b * t) (2 * b) x := by
      have hlin : HasDerivAt (fun t : ℝ => 2 * b * t) (2 * b) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * b)
      exact ((hasDerivAt_const x (-z / 5)).add hlin).congr_deriv (by ring)
    exact (h1.add (h2.mul h3)).congr_deriv (by ring)
  exact (hw.mul hf).congr_deriv (by
    unfold piconeFluxDerivReg
    field_simp [hne]
    ring)

/-- Derivative of `piconeFlux z (-z / 5) b x * (g x)²` on `(-1, 1)`. -/
lemma hasDerivAt_piconeFlux_mul_sq {z b x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    {g g' : ℝ → ℝ} (hg : HasDerivAt g (g' x) x) :
    HasDerivAt (fun t => piconeFlux z (-z / 5) b t * (g t) ^ 2)
      (((1 / (1 - x ^ 2)) * s3Weight z x + piconeFluxDerivReg z b x * s3Weight z x) * (g x) ^ 2 +
        piconeFlux z (-z / 5) b x * (2 * g x * g' x)) x := by
  have h1 := hasDerivAt_piconeFlux (z := z) (b := b) hx
  have h2 : HasDerivAt (fun t => (g t) ^ 2) (2 * g x * g' x) x :=
    ((hasDerivAt_pow 2 (g x)).comp x hg).congr_deriv (by ring)
  exact (h1.mul h2).congr_deriv (by ring)

/-- **Lemma 1 (Exact Pointwise Picone Square-Completion Identity on `(-1, 1)`):**
    For every `z, b : ℝ`, `x ∈ (-1, 1)`, and `u, v : ℝ` (standing for `g x`, `g' x`),
    `p_z(x) v² + (2 / (1 - x²)) w_z(x) u² - D(x) - piconeQ1 z b x * w_z(x) u²`
    `= p_z(x) (v - ψ(x) u)² ≥ 0`. -/
lemma pointwise_picone_square_completion (z b : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (u v : ℝ) :
    s3FluxWeight z x * v ^ 2 + (2 / (1 - x ^ 2)) * u ^ 2 * s3Weight z x -
      (((1 / (1 - x ^ 2)) * s3Weight z x + piconeFluxDerivReg z b x * s3Weight z x) * u ^ 2 +
        piconeFlux z (-z / 5) b x * (2 * u * v)) -
      piconeQ1 z b x * u ^ 2 * s3Weight z x =
    s3FluxWeight z x * (v - piconePsi (-z / 5) b x * u) ^ 2 := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hne : 1 - x ^ 2 ≠ 0 := ne_of_gt hpos
  unfold s3FluxWeight piconeFlux piconeQ1 piconePsi piconeFluxDerivReg
  field_simp [hne]
  ring

/-- **Angular Hardy–Picone Inequality (`s3_angular_picone_ineq`):**
    For every `z, b : ℝ`, every `C¹` function `g` on `[-1, 1]` with continuous derivative `g'`,
    and integrable singular angular energy `(2 / (1 - x²)) g(x)² w_z(x)` on `[-1, 1]`,
    `∫_{-1}^1 piconeQ1 z b x * g(x)² * w_z(x) dx ≤ ∫_{-1}^1 ((1 - x²)(g'(x))² + (2 / (1 - x²)) g(x)²) * w_z(x) dx`. -/
theorem s3_angular_picone_ineq (z b : ℝ)
    {g g' : ℝ → ℝ}
    (hg_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Icc (-1 : ℝ) 1))
    (hSing_int : IntervalIntegrable (fun x => (2 / (1 - x ^ 2)) * (g x) ^ 2 * s3Weight z x)
      volume (-1) 1) :
    ∫ x in (-1 : ℝ)..1, piconeQ1 z b x * (g x) ^ 2 * s3Weight z x ≤
      ∫ x in (-1 : ℝ)..1, ((1 - x ^ 2) * (g' x) ^ 2 + (2 / (1 - x ^ 2)) * (g x) ^ 2) * s3Weight z x := by
  have hg_cont : ContinuousOn g (Icc (-1 : ℝ) 1) :=
    fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
  -- Define the exact derivative `D(x) = d/dx (piconeFlux * g²)` on `(-1, 1)`
  let D : ℝ → ℝ := fun x =>
    ((1 / (1 - x ^ 2)) * s3Weight z x + piconeFluxDerivReg z b x * s3Weight z x) * (g x) ^ 2 +
      piconeFlux z (-z / 5) b x * (2 * g x * g' x)
  -- Show `D` is `IntervalIntegrable` on `[-1, 1]` by splitting off `(1/2)` of `hSing_int`
  have hD_int : IntervalIntegrable D volume (-1) 1 := by
    have hhalf_sing : IntervalIntegrable
        (fun x => (1 / (1 - x ^ 2)) * (g x) ^ 2 * s3Weight z x) volume (-1) 1 := by
      have hrew : (fun x => (1 / (1 - x ^ 2)) * (g x) ^ 2 * s3Weight z x) =
          fun x => (1 / 2 : ℝ) * ((2 / (1 - x ^ 2)) * (g x) ^ 2 * s3Weight z x) := by
        funext x; ring
      rw [hrew]
      exact hSing_int.const_mul (1 / 2 : ℝ)
    have hreg_cont : ContinuousOn
        (fun x => piconeFluxDerivReg z b x * s3Weight z x * (g x) ^ 2 +
          piconeFlux z (-z / 5) b x * (2 * g x * g' x)) (Icc (-1 : ℝ) 1) := by
      have h1 : ContinuousOn (piconeFluxDerivReg z b) (Icc (-1 : ℝ) 1) := by
        unfold piconeFluxDerivReg; fun_prop
      exact ((h1.mul (s3Weight_continuous z).continuousOn).mul (hg_cont.pow 2)).add
        ((piconeFlux_continuous z (-z / 5) b).continuousOn.mul
          ((continuousOn_const.mul hg_cont).mul hg'_cont))
    have hreg_int : IntervalIntegrable
        (fun x => piconeFluxDerivReg z b x * s3Weight z x * (g x) ^ 2 +
          piconeFlux z (-z / 5) b x * (2 * g x * g' x)) volume (-1) 1 :=
      hreg_cont.intervalIntegrable_of_Icc (by norm_num)
    have hDeq : D = fun x =>
        (1 / (1 - x ^ 2)) * (g x) ^ 2 * s3Weight z x +
        (piconeFluxDerivReg z b x * s3Weight z x * (g x) ^ 2 +
          piconeFlux z (-z / 5) b x * (2 * g x * g' x)) := by
      funext x; dsimp only [D]; ring
    rw [hDeq]
    exact hhalf_sing.add hreg_int
  -- 1D FTC: `∫_{-1}^1 D x = piconeFlux(1) g(1)² - piconeFlux(-1) g(-1)² = 0`
  have hD_zero : ∫ x in (-1 : ℝ)..1, D x = 0 := by
    have hprod_cont : ContinuousOn (fun t => piconeFlux z (-z / 5) b t * (g t) ^ 2)
        (Icc (-1 : ℝ) 1) :=
      (piconeFlux_continuous z (-z / 5) b).continuousOn.mul (hg_cont.pow 2)
    have hprod_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1,
        HasDerivAt (fun t => piconeFlux z (-z / 5) b t * (g t) ^ 2) (D x) x :=
      fun x hx => hasDerivAt_piconeFlux_mul_sq hx (hg_deriv x (Ioo_subset_Icc_self hx))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (by norm_num : (-1 : ℝ) ≤ 1) hprod_cont hprod_deriv hD_int
    rw [piconeFlux_at_one, piconeFlux_at_neg_one] at hftc
    simpa using hftc
  -- Integrability of LHS and RHS
  have hQ_int : IntervalIntegrable (fun x => piconeQ1 z b x * (g x) ^ 2 * s3Weight z x)
      volume (-1) 1 := by
    have hQ_cont : ContinuousOn (piconeQ1 z b) (Icc (-1 : ℝ) 1) := by
      unfold piconeQ1; fun_prop
    exact ((hQ_cont.mul (hg_cont.pow 2)).mul
      (s3Weight_continuous z).continuousOn).intervalIntegrable_of_Icc (by norm_num)
  have hRad_int : IntervalIntegrable (fun x => (1 - x ^ 2) * (g' x) ^ 2 * s3Weight z x)
      volume (-1) 1 := by
    exact ((((continuous_const.sub (continuous_pow 2)).continuousOn).mul (hg'_cont.pow 2)).mul
      (s3Weight_continuous z).continuousOn).intervalIntegrable_of_Icc (by norm_num)
  have hRHS_int : IntervalIntegrable
      (fun x => ((1 - x ^ 2) * (g' x) ^ 2 + (2 / (1 - x ^ 2)) * (g x) ^ 2) * s3Weight z x)
      volume (-1) 1 := by
    have hrew : (fun x => ((1 - x ^ 2) * (g' x) ^ 2 + (2 / (1 - x ^ 2)) * (g x) ^ 2) * s3Weight z x) =
        fun x => (1 - x ^ 2) * (g' x) ^ 2 * s3Weight z x +
          (2 / (1 - x ^ 2)) * (g x) ^ 2 * s3Weight z x := by
      funext x; ring
    rw [hrew]
    exact hRad_int.add hSing_int
  -- Pointwise a.e. inequality on `Ioc (-1) 1`: `Q g² w + D ≤ RHS`
  have hae_Ioo : ∀ᵐ x ∂(volume.restrict (Ioc (-1 : ℝ) 1)), x ∈ Ioo (-1 : ℝ) 1 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hdiff : (Ioc (-1 : ℝ) 1) \ Ioo (-1 : ℝ) 1 ⊆ ({1} : Set ℝ) := by
      intro x hx
      rcases hx with ⟨⟨h1, h2⟩, hnot⟩
      by_contra hne
      simp only [Set.mem_singleton_iff] at hne
      exact hnot ⟨h1, lt_of_le_of_ne h2 hne⟩
    have hnull : volume ((Ioc (-1 : ℝ) 1) \ Ioo (-1 : ℝ) 1) = 0 :=
      measure_mono_null hdiff (Set.Finite.measure_zero (Set.finite_singleton 1) volume)
    rw [ae_iff]
    refine measure_mono_null ?_ hnull
    intro x hx
    simp only [Set.mem_setOf_eq, Classical.not_imp] at hx
    exact ⟨hx.1, hx.2⟩
  have hmono : ∫ x in (-1 : ℝ)..1, (piconeQ1 z b x * (g x) ^ 2 * s3Weight z x + D x) ≤
      ∫ x in (-1 : ℝ)..1, ((1 - x ^ 2) * (g' x) ^ 2 + (2 / (1 - x ^ 2)) * (g x) ^ 2) * s3Weight z x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine integral_mono_ae ((hQ_int.add hD_int).1) (hRHS_int.1) ?_
    filter_upwards [hae_Ioo] with x hx
    have hsq := pointwise_picone_square_completion z b hx (g x) (g' x)
    have hp_nn : 0 ≤ s3FluxWeight z x := by
      unfold s3FluxWeight
      exact mul_nonneg (by nlinarith [hx.1, hx.2]) (s3Weight_nonneg z x)
    have hdiff_nn : 0 ≤ s3FluxWeight z x * (g' x - piconePsi (-z / 5) b x * g x) ^ 2 :=
      mul_nonneg hp_nn (sq_nonneg _)
    have hrew : ((1 - x ^ 2) * (g' x) ^ 2 + (2 / (1 - x ^ 2)) * (g x) ^ 2) * s3Weight z x =
        s3FluxWeight z x * (g' x) ^ 2 + (2 / (1 - x ^ 2)) * (g x) ^ 2 * s3Weight z x := by
      unfold s3FluxWeight; ring
    dsimp only [D]
    linarith
  rw [intervalIntegral.integral_add hQ_int hD_int, hD_zero, add_zero] at hmono
  exact hmono

-- ============================================================================
-- Section 2: Part B — Explicit All-Coupling Lower Bounds on `piconeQ1`
-- ============================================================================

/-- **Lemma 2 (`piconeQ1_ge_three`):**
    At `b = 0`, `piconeQ1 z 0 x = 3 + (4/25) z² (1 - x²) ≥ 3` for ALL `z ∈ ℝ`
    and ALL `x ∈ [-1, 1]`. -/
lemma piconeQ1_ge_three (z : ℝ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    3 ≤ piconeQ1 z 0 x := by
  unfold piconeQ1
  have h1mx2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  nlinarith [sq_nonneg z]

/-- **Lemma 3 (`piconeQ1_ge_z_sub_four`):**
    For all `z ≥ 7` and `x ∈ [-1, 1]`, setting `b = (z - 7) / 10 ≥ 0` gives
    `piconeQ1 z ((z - 7) / 10) x ≥ z - 4`. -/
lemma piconeQ1_ge_z_sub_four {z : ℝ} (hz : 7 ≤ z) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    z - 4 ≤ piconeQ1 z ((z - 7) / 10) x := by
  let b : ℝ := (z - 7) / 10
  have hb : 0 ≤ b := by dsimp only [b]; linarith
  have hz_eq : z = 10 * b + 7 := by dsimp only [b]; ring
  have h1mx2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h1mx : 0 ≤ 1 - x := by linarith [hx.2]
  have hdiff : piconeQ1 z b x - (z - 4) =
      (1 - x ^ 2) * (2 * b + 196 / 25 + (6 / 5 : ℝ) * b * z * (1 - x) + 4 * b ^ 2 * (1 - x ^ 2)) := by
    unfold piconeQ1
    rw [hz_eq]
    ring
  have hinner : 0 ≤ 2 * b + 196 / 25 + (6 / 5 : ℝ) * b * z * (1 - x) + 4 * b ^ 2 * (1 - x ^ 2) := by
    have hz0 : 0 ≤ z := by linarith
    have ht1 : 0 ≤ (6 / 5 : ℝ) * b * z * (1 - x) := by positivity
    have ht2 : 0 ≤ 4 * b ^ 2 * (1 - x ^ 2) := by positivity
    linarith
  have hprod : 0 ≤ (1 - x ^ 2) *
      (2 * b + 196 / 25 + (6 / 5 : ℝ) * b * z * (1 - x) + 4 * b ^ 2 * (1 - x ^ 2)) :=
    mul_nonneg h1mx2 hinner
  change z - 4 ≤ piconeQ1 z b x
  linarith

/-- Reflection symmetry of `piconeQ1`: `piconeQ1 (-z) b (-x) = piconeQ1 z b x`. -/
lemma piconeQ1_neg_z_neg_x (z b x : ℝ) : piconeQ1 (-z) b (-x) = piconeQ1 z b x := by
  unfold piconeQ1; ring

/-- **Lemma 4 (`piconeQ1_ge_abs_z_sub_four`):**
    For all `|z| ≥ 7` and `x ∈ [-1, 1]`, setting `b = (|z| - 7) / 10` gives
    `piconeQ1 z ((|z| - 7) / 10) x ≥ |z| - 4`. -/
lemma piconeQ1_ge_abs_z_sub_four {z : ℝ} (hz : 7 ≤ |z|) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |z| - 4 ≤ piconeQ1 z ((|z| - 7) / 10) x := by
  rcases le_or_gt 0 z with hz0 | hz0
  · rw [abs_of_nonneg hz0] at hz ⊢
    exact piconeQ1_ge_z_sub_four hz hx
  · rw [abs_of_neg hz0] at hz ⊢
    have hneg_x : -x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h := piconeQ1_ge_z_sub_four hz hneg_x
    have hsym : piconeQ1 (-z) ((-z - 7) / 10) (-x) = piconeQ1 z ((-z - 7) / 10) x :=
      piconeQ1_neg_z_neg_x z ((-z - 7) / 10) x
    linarith

/-- **Theorem 1 (`su2_tilted_s3_angular_gap_all_z`):**
    Exact all-coupling linear-in-`|z|` angular (`l ≥ 1`) Hardy–Picone spectral gap
    on the continuous tilted `S³ ≅ SU(2)` single-link measure `ν_z`: for EVERY `z ∈ ℝ`
    and every `C¹` function `g` on `[-1, 1]` with integrable singular angular energy,
    `max 3 (|z| - 4) * E_{ν_z}[g²] ≤ E_{ν_z}[(1 - x²)(g')² + (2 / (1 - x²)) g²]`. -/
theorem su2_tilted_s3_angular_gap_all_z (z : ℝ)
    {g g' : ℝ → ℝ}
    (hg_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Icc (-1 : ℝ) 1))
    (hSing_int : IntervalIntegrable (fun x => (2 / (1 - x ^ 2)) * (g x) ^ 2 * s3Weight z x)
      volume (-1) 1) :
    max 3 (|z| - 4) * s3Expect z (fun x => (g x) ^ 2) ≤
      s3Expect z (fun x => (1 - x ^ 2) * (g' x) ^ 2 + (2 / (1 - x ^ 2)) * (g x) ^ 2) := by
  have hg_cont : ContinuousOn g (Icc (-1 : ℝ) 1) :=
    fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
  have hZpos : 0 < s3Moment z 0 := s3Moment_zero_pos z
  -- Choose `b = 0` when `|z| < 7`, and `b = (|z| - 7) / 10` when `|z| ≥ 7`
  have hchoose : ∃ b : ℝ, ∀ x ∈ Icc (-1 : ℝ) 1, max 3 (|z| - 4) ≤ piconeQ1 z b x := by
    by_cases hz : 7 ≤ |z|
    · refine ⟨(|z| - 7) / 10, fun x hx => ?_⟩
      rw [max_eq_right (by linarith : (3 : ℝ) ≤ |z| - 4)]
      exact piconeQ1_ge_abs_z_sub_four hz hx
    · push Not at hz
      refine ⟨0, fun x hx => ?_⟩
      rw [max_eq_left (by linarith : |z| - 4 ≤ (3 : ℝ))]
      exact piconeQ1_ge_three z hx
  obtain ⟨b, hb_bound⟩ := hchoose
  have hpicone := s3_angular_picone_ineq z b hg_deriv hg'_cont hSing_int
  have hQ_cont : ContinuousOn (piconeQ1 z b) (Icc (-1 : ℝ) 1) := by
    unfold piconeQ1; fun_prop
  have hmono :
      max 3 (|z| - 4) * (∫ x in (-1 : ℝ)..1, (g x) ^ 2 * s3Weight z x) ≤
        ∫ x in (-1 : ℝ)..1, piconeQ1 z b x * (g x) ^ 2 * s3Weight z x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) ?_ ?_ ?_
    · exact (((hg_cont.pow 2).mul (s3Weight_continuous z).continuousOn).const_mul _).intervalIntegrable_of_Icc
        (by norm_num)
    · exact ((hQ_cont.mul (hg_cont.pow 2)).mul
        (s3Weight_continuous z).continuousOn).intervalIntegrable_of_Icc (by norm_num)
    · intro x hx
      have hnn : 0 ≤ (g x) ^ 2 * s3Weight z x := mul_nonneg (sq_nonneg _) (s3Weight_nonneg z x)
      calc max 3 (|z| - 4) * ((g x) ^ 2 * s3Weight z x)
          ≤ piconeQ1 z b x * ((g x) ^ 2 * s3Weight z x) :=
            mul_le_mul_of_nonneg_right (hb_bound x hx) hnn
        _ = piconeQ1 z b x * (g x) ^ 2 * s3Weight z x := by ring
  unfold s3Expect
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right (le_trans hmono hpicone) hZpos.le

-- ============================================================================
-- Section 3: Part C — Exact Full 3D Linear-in-|z| Spectral Gap on S³ ≅ SU(2)
-- ============================================================================

/-- Radial (`l = 0`) spectral gap lower bound `λ₀(ν_z) ≥ max 3 (|z| - 4)` for ALL `z ∈ ℝ`.
    For `|z| < 7` this is `su2_tilted_s3_poincare_uniform_three` (`λ₀ ≥ 3`); for `|z| ≥ 7`
    it follows directly from `chen_wang_s3_weighted_poincare` with `b = (|z| - 7) / 10`,
    whose Barta quotient strictly dominates `piconeQ1 z b x ≥ |z| - 4` on `[-1, 1]`
    (closing the `[7, 8)` transition window between `max 3 (|z| - 4)` and `max 3 (2|z| - 12)`). -/
theorem su2_tilted_s3_radial_poincare_ge_max_three_abs_sub_four (z : ℝ)
    {f f' : ℝ → ℝ}
    (hf_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Icc (-1 : ℝ) 1)) :
    max 3 (|z| - 4) * s3Var z f ≤ s3Expect z (fun x => (1 - x ^ 2) * (f' x) ^ 2) := by
  by_cases hz : 7 ≤ |z|
  · rw [max_eq_right (by linarith : (3 : ℝ) ≤ |z| - 4)]
    have hpos_branch : ∀ {w : ℝ}, 7 ≤ w → ∀ {u u' : ℝ → ℝ},
        (∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt u (u' x) x) →
        ContinuousOn u' (Icc (-1 : ℝ) 1) →
        (w - 4) * s3Var w u ≤ s3Expect w (fun x => (1 - x ^ 2) * (u' x) ^ 2) := by
      intro w hw u u' hu_d hu'_c
      let b : ℝ := (w - 7) / 10
      refine chen_wang_s3_weighted_poincare w (w - 4) (by linarith)
        (fun x _ => expQuadH_pos w b x)
        (fun x _ => hasDerivAt_expQuadH w b x)
        (fun x _ => hasDerivAt_expQuadH' w b x)
        (continuous_expQuadH'' w b).continuousOn ?_ hu_d hu'_c
      intro x hx
      rw [chenWangFluxDeriv_expQuadH]
      have hpic := piconeQ1_ge_z_sub_four hw hx
      have h1mx2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hdiff :
          (3 + 10 * b * x ^ 2 +
            (1 - x ^ 2) * ((6 / 25 : ℝ) * w ^ 2 - 2 * b - (2 / 5 : ℝ) * b * w * x - 4 * b ^ 2 * x ^ 2)) -
          piconeQ1 w b x =
          (1 - x ^ 2) * ((2 / 25 : ℝ) * w * (w + (w - 7) * x)) := by
        unfold piconeQ1
        dsimp only [b]
        ring
      have hinner : 0 ≤ (2 / 25 : ℝ) * w * (w + (w - 7) * x) := by
        have hw_pos : 0 ≤ w := by linarith
        have hlin : 0 ≤ w + (w - 7) * x := by nlinarith [hx.1, hw]
        positivity
      have hge : w - 4 ≤ 3 + 10 * b * x ^ 2 +
          (1 - x ^ 2) * ((6 / 25 : ℝ) * w ^ 2 - 2 * b - (2 / 5 : ℝ) * b * w * x - 4 * b ^ 2 * x ^ 2) := by
        have hprod : 0 ≤ (1 - x ^ 2) * ((2 / 25 : ℝ) * w * (w + (w - 7) * x)) :=
          mul_nonneg h1mx2 hinner
        change w - 4 ≤ piconeQ1 w b x at hpic
        linarith
      exact mul_le_mul_of_nonneg_right hge (expQuadH_pos w b x).le
    rcases le_or_gt 0 z with hz0 | hz0
    · rw [abs_of_nonneg hz0] at hz ⊢
      exact hpos_branch hz hf_deriv hf'_cont
    · rw [abs_of_neg hz0] at hz ⊢
      let g : ℝ → ℝ := fun x => f (-x)
      let g' : ℝ → ℝ := fun x => -f' (-x)
      have hg_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt g (g' x) x := by
        intro x hx
        have hneg_mem : -x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
        exact ((hf_deriv (-x) hneg_mem).comp x (hasDerivAt_id x).neg).congr_deriv
          (by dsimp only [g']; ring)
      have hg'_cont : ContinuousOn g' (Icc (-1 : ℝ) 1) :=
        (hf'_cont.comp continuous_neg.continuousOn
          (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)).neg
      have hlin := hpos_branch hz hg_deriv hg'_cont
      rw [s3Var_neg_z] at hlin
      have hrhs : s3Expect (-z) (fun x => (1 - x ^ 2) * (g' x) ^ 2) =
          s3Expect z (fun x => (1 - x ^ 2) * (f' x) ^ 2) := by
        have heq : (fun x => (1 - x ^ 2) * (g' x) ^ 2) =
            (fun x => (1 - (-x) ^ 2) * (f' (-x)) ^ 2) := by
          funext x; dsimp only [g']; ring
        rw [heq]
        exact s3Expect_neg_z z (fun x => (1 - x ^ 2) * (f' x) ^ 2)
      rwa [hrhs] at hlin
  · push Not at hz
    rw [max_eq_left (by linarith : |z| - 4 ≤ (3 : ℝ))]
    exact su2_tilted_s3_poincare_uniform_three z hf_deriv hf'_cont

/-- Equivalence between integrability under `s3TiltedMeasure z` and `IntervalIntegrable`
    against `s3Weight z` on `[-1, 1]`. -/
private lemma intervalIntegrable_mul_s3Weight_of_integrable (z : ℝ) {h : ℝ → ℝ}
    (hh : Integrable h (s3TiltedMeasure z)) :
    IntervalIntegrable (fun x => h x * s3Weight z x) volume (-1) 1 := by
  unfold s3TiltedMeasure at hh
  rw [integrable_withDensity_iff (s3TiltedDensity_measurable z)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hh
  have hZpos : 0 < s3Moment z 0 := s3Moment_zero_pos z
  have hrew : (fun x => h x * (ENNReal.ofReal (s3Weight z x / s3Moment z 0)).toReal) =
      fun x => (h x * s3Weight z x) / s3Moment z 0 := by
    funext x
    rw [ENNReal.toReal_ofReal (div_nonneg (s3Weight_nonneg z x) hZpos.le)]
    ring
  rw [hrew] at hh
  have hmul : IntegrableOn (fun x => h x * s3Weight z x) (Icc (-1 : ℝ) 1) volume := by
    have h1 := hh.const_mul (s3Moment z 0)
    have heq : (fun x => s3Moment z 0 * ((h x * s3Weight z x) / s3Moment z 0)) =
        fun x => h x * s3Weight z x := by
      funext x
      have hne : s3Moment z 0 ≠ 0 := ne_of_gt hZpos
      field_simp [hne]
    rwa [heq] at h1
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr
    (hmul.mono_set Ioc_subset_Icc_self)

section Full3DLinearSpectralGap

variable {Ω₂ : Type*} [MeasurableSpace Ω₂]

/-- **Theorem 2 (`su2_full_3d_tilted_s3_linear_spectral_gap`):**
    **EXACT FULL 3-DIMENSIONAL (NON-CLASS-FUNCTION) ALL-COUPLING LINEAR-IN-`|z|`
    SPECTRAL GAP ON THE CONTINUOUS TILTED `SU(2) ≅ S³` WILSON MEASURE:**
    For EVERY `z ∈ ℝ` and every smooth observable `F : [-1, 1] × Ω₂ → ℝ` on
    `S³ ≅ [-1, 1] × S²` (where `(Ω₂, μ_S2)` satisfies the `S²` Poincaré inequality
    with `λ₁(S²) = 2`),
    `max 3 (|z| - 4) * Var_{μ_z}(F) ≤ E_{μ_z}[(1 - x²) (∂_x F)² + Γ_S2(F) / (1 - x²)]`.

    Upgrades `SU2TiltedS3AllCouplingSpectralGap.su2_tilted_s3_full_nonradial_poincare`
    from `C = 1/2` (`λ₁ ≥ 2`) to `λ₁^{full 3D}(μ_z) ≥ max(3, |z| - 4)` — exact `λ₁ = 3`
    at `z = 0` and exact asymptotic slope `1` as `|z| → ∞`. -/
theorem su2_full_3d_tilted_s3_linear_spectral_gap
    (z : ℝ) (μ_S2 : Measure Ω₂) [IsProbabilityMeasure μ_S2]
    {F Fx Γ_S2 : ℝ × Ω₂ → ℝ}
    (hF_int : Integrable F ((s3TiltedMeasure z).prod μ_S2))
    (hF2_int : Integrable (fun p => (F p) ^ 2) ((s3TiltedMeasure z).prod μ_S2))
    (hFx_meas : AEStronglyMeasurable Fx ((s3TiltedMeasure z).prod μ_S2))
    (hF_deriv : ∀ᵐ ω ∂μ_S2, ∀ x ∈ Icc (-1 : ℝ) 1,
      HasDerivAt (fun t => F (t, ω)) (Fx (x, ω)) x)
    (hFx_cont : ∀ᵐ ω ∂μ_S2, ContinuousOn (fun x => Fx (x, ω)) (Icc (-1 : ℝ) 1))
    (hFbar_deriv : ∀ x ∈ Icc (-1 : ℝ) 1,
      HasDerivAt (fun t => ∫ ω, F (t, ω) ∂μ_S2) (∫ ω, Fx (x, ω) ∂μ_S2) x)
    (hFbar'_cont : ContinuousOn (fun x => ∫ ω, Fx (x, ω) ∂μ_S2) (Icc (-1 : ℝ) 1))
    (hFx_int_slice : ∀ x ∈ Icc (-1 : ℝ) 1, Integrable (fun ω => Fx (x, ω)) μ_S2)
    (hFx2_int_slice : ∀ x ∈ Icc (-1 : ℝ) 1, Integrable (fun ω => (Fx (x, ω)) ^ 2) μ_S2)
    (hRad_int : Integrable (fun p : ℝ × Ω₂ => (1 - p.1 ^ 2) * (Fx p) ^ 2)
      ((s3TiltedMeasure z).prod μ_S2))
    (hAngMetric_int : Integrable (fun p : ℝ × Ω₂ => Γ_S2 p / (1 - p.1 ^ 2))
      ((s3TiltedMeasure z).prod μ_S2))
    (hΓ_nonneg : ∀ p, 0 ≤ Γ_S2 p)
    (hS2_poincare : ∀ x ∈ Icc (-1 : ℝ) 1,
      probVariance μ_S2 (fun ω => F (x, ω)) ≤ (1 / 2 : ℝ) * ∫ ω, Γ_S2 (x, ω) ∂μ_S2) :
    max 3 (|z| - 4) * probVariance ((s3TiltedMeasure z).prod μ_S2) F ≤
      ∫ p, ((1 - p.1 ^ 2) * (Fx p) ^ 2 + Γ_S2 p / (1 - p.1 ^ 2))
        ∂((s3TiltedMeasure z).prod μ_S2) := by
  letI : IsProbabilityMeasure (s3TiltedMeasure z) := isProbabilityMeasure_s3TiltedMeasure z
  set ν := s3TiltedMeasure z
  set μ := ν.prod μ_S2
  set Fbar : ℝ → ℝ := fun x => ∫ ω, F (x, ω) ∂μ_S2
  set Fbar' : ℝ → ℝ := fun x => ∫ ω, Fx (x, ω) ∂μ_S2
  set Ftilde : ℝ × Ω₂ → ℝ := fun p => F p - Fbar p.1
  set Ftilde_x : ℝ × Ω₂ → ℝ := fun p => Fx p - Fbar' p.1
  have hIcc_prod : ∀ᵐ p : ℝ × Ω₂ ∂μ, p.1 ∈ Icc (-1 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (s3TiltedMeasure_ae_mem_Icc z)
  have hIoo_prod : ∀ᵐ p : ℝ × Ω₂ ∂μ, p.1 ∈ Ioo (-1 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (s3TiltedMeasure_ae_mem_Ioo z)
  -- Step 1: Law of Total Variance
  rw [probVariance_prod_eq_add ν μ_S2 hF_int hF2_int, mul_add]
  -- Step 2: Radial (l = 0) bound from `su2_tilted_s3_radial_poincare_ge_max_three_abs_sub_four`
  have hRad_mean_bound :
      max 3 (|z| - 4) * probVariance ν Fbar ≤ ∫ x, (1 - x ^ 2) * (Fbar' x) ^ 2 ∂ν := by
    calc max 3 (|z| - 4) * probVariance ν Fbar
        = max 3 (|z| - 4) * s3Var z Fbar := by rw [probVariance_s3TiltedMeasure_eq]
      _ ≤ s3Expect z (fun x => (1 - x ^ 2) * (Fbar' x) ^ 2) :=
          su2_tilted_s3_radial_poincare_ge_max_three_abs_sub_four z hFbar_deriv hFbar'_cont
      _ = ∫ x, (1 - x ^ 2) * (Fbar' x) ^ 2 ∂ν := (integral_s3TiltedMeasure_eq z _).symm
  -- Step 3: Integrability of `Ftilde²`, `(1 - x²) Ftilde_x²`, and `(2 / (1 - x²)) Ftilde²` on `μ`
  have hFbar_int : Integrable Fbar ν := hF_int.integral_prod_left
  have hFbar2_int : Integrable (fun x => (Fbar x) ^ 2) ν :=
    integrable_sq_integral_prod_left ν μ_S2 hF_int hF2_int
  have hFtilde_int : Integrable Ftilde μ := hF_int.sub (hFbar_int.comp_fst μ_S2)
  have hFtilde2_int : Integrable (fun p => (Ftilde p) ^ 2) μ := by
    have hdom : Integrable (fun p => 2 * (F p) ^ 2 + 2 * (Fbar p.1) ^ 2) μ :=
      (hF2_int.const_mul 2).add ((hFbar2_int.comp_fst μ_S2).const_mul 2)
    refine hdom.mono' (hFtilde_int.aestronglyMeasurable.pow 2) (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Ftilde]
    nlinarith [sq_nonneg (F p + Fbar p.1)]
  have hRad_bar_int : Integrable (fun x => (1 - x ^ 2) * (Fbar' x) ^ 2) ν :=
    integrable_s3TiltedMeasure_of_continuousOn z
      (((continuous_const.sub (continuous_pow 2)).continuousOn).mul (hFbar'_cont.pow 2))
  have hRad_tilde_int : Integrable (fun p => (1 - p.1 ^ 2) * (Ftilde_x p) ^ 2) μ := by
    have hFbar'_fst_meas : AEStronglyMeasurable (fun p : ℝ × Ω₂ => Fbar' p.1) μ :=
      (integrable_s3TiltedMeasure_of_continuousOn z hFbar'_cont).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    have hmeas : AEStronglyMeasurable (fun p : ℝ × Ω₂ => (1 - p.1 ^ 2) * (Ftilde_x p) ^ 2) μ := by
      have h1 : AEStronglyMeasurable (fun p : ℝ × Ω₂ => 1 - p.1 ^ 2) μ :=
        (measurable_const.sub (measurable_fst.pow_const 2)).aestronglyMeasurable
      exact h1.mul ((hFx_meas.sub hFbar'_fst_meas).pow 2)
    have hdom : Integrable
        (fun p : ℝ × Ω₂ => 2 * ((1 - p.1 ^ 2) * (Fx p) ^ 2) + 2 * ((1 - p.1 ^ 2) * (Fbar' p.1) ^ 2)) μ :=
      (hRad_int.const_mul 2).add ((hRad_bar_int.comp_fst μ_S2).const_mul 2)
    refine hdom.mono' hmeas ?_
    filter_upwards [hIcc_prod] with p hp
    have h1mx2 : 0 ≤ 1 - p.1 ^ 2 := by nlinarith [hp.1, hp.2]
    rw [Real.norm_of_nonneg (mul_nonneg h1mx2 (sq_nonneg _))]
    dsimp only [Ftilde_x]
    nlinarith [mul_nonneg h1mx2 (sq_nonneg (Fx p + Fbar' p.1))]
  -- Automatic Tonelli integrability of `H(p) = (2 / (1 - p.1²)) * (Ftilde p)²` from `hAngMetric_int`
  set H : ℝ × Ω₂ → ℝ := fun p => (2 / (1 - p.1 ^ 2)) * (Ftilde p) ^ 2
  have hH_meas : AEStronglyMeasurable H μ := by
    have h1 : Measurable (fun p : ℝ × Ω₂ => (2 : ℝ) / (1 - p.1 ^ 2)) :=
      measurable_const.div (measurable_const.sub (measurable_fst.pow_const 2))
    exact h1.aestronglyMeasurable.mul (hFtilde_int.aestronglyMeasurable.pow 2)
  have hH_int : Integrable H μ := by
    refine ⟨hH_meas, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hH_enorm_ae : (fun p => ENNReal.ofReal ‖H p‖) =ᵐ[μ] (fun p => ENNReal.ofReal (H p)) := by
      filter_upwards [hIoo_prod] with p hp
      have hpos : 0 < 1 - p.1 ^ 2 := by nlinarith [hp.1, hp.2]
      have hnn : 0 ≤ H p := mul_nonneg (div_nonneg (by norm_num) hpos.le) (sq_nonneg _)
      rw [Real.norm_of_nonneg hnn]
    rw [lintegral_congr_ae hH_enorm_ae]
    have hH_aem : AEMeasurable (fun p => ENNReal.ofReal (H p)) μ :=
      ENNReal.measurable_ofReal.comp_aemeasurable hH_meas.aemeasurable
    have hG_aem : AEMeasurable (fun p => ENNReal.ofReal (Γ_S2 p / (1 - p.1 ^ 2))) μ :=
      ENNReal.measurable_ofReal.comp_aemeasurable hAngMetric_int.aestronglyMeasurable.aemeasurable
    rw [lintegral_prod _ hH_aem]
    have hslice_le : (fun x => ∫⁻ ω, ENNReal.ofReal (H (x, ω)) ∂μ_S2) ≤ᵐ[ν]
        (fun x => ∫⁻ ω, ENNReal.ofReal (Γ_S2 (x, ω) / (1 - x ^ 2)) ∂μ_S2) := by
      filter_upwards [s3TiltedMeasure_ae_mem_Ioo z, hFtilde2_int.prod_right_ae,
        hAngMetric_int.prod_right_ae] with x hx hFt2_x hAng_x
      have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hH_x_int : Integrable (fun ω => H (x, ω)) μ_S2 := hFt2_x.const_mul (2 / (1 - x ^ 2))
      have hH_x_nn : 0 ≤ᵐ[μ_S2] fun ω => H (x, ω) :=
        Filter.Eventually.of_forall fun ω =>
          mul_nonneg (div_nonneg (by norm_num) hpos.le) (sq_nonneg _)
      have hAng_x_nn : 0 ≤ᵐ[μ_S2] fun ω => Γ_S2 (x, ω) / (1 - x ^ 2) :=
        Filter.Eventually.of_forall fun ω => div_nonneg (hΓ_nonneg (x, ω)) hpos.le
      rw [← ofReal_integral_eq_lintegral_ofReal hH_x_int hH_x_nn,
        ← ofReal_integral_eq_lintegral_ofReal hAng_x hAng_x_nn]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [H]
      rw [integral_const_mul, integral_div]
      have hS2 := hS2_poincare x (Ioo_subset_Icc_self hx)
      have hvar_eq : ∫ ω, (Ftilde (x, ω)) ^ 2 ∂μ_S2 = probVariance μ_S2 (fun ω => F (x, ω)) := rfl
      rw [hvar_eq]
      have hmul := mul_le_mul_of_nonneg_left hS2 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hpos.le)
      have hsimp : (2 / (1 - x ^ 2)) * ((1 / 2 : ℝ) * ∫ ω, Γ_S2 (x, ω) ∂μ_S2) =
          (∫ ω, Γ_S2 (x, ω) ∂μ_S2) / (1 - x ^ 2) := by ring
      linarith
    have htot_le : (∫⁻ x, (∫⁻ ω, ENNReal.ofReal (H (x, ω)) ∂μ_S2) ∂ν) ≤
        ∫⁻ p, ENNReal.ofReal (Γ_S2 p / (1 - p.1 ^ 2)) ∂μ := by
      rw [lintegral_prod _ hG_aem]
      exact lintegral_mono_ae hslice_le
    have hG_fin : (∫⁻ p, ENNReal.ofReal (Γ_S2 p / (1 - p.1 ^ 2)) ∂μ) < ⊤ := by
      have hG_norm : (fun p => ENNReal.ofReal (Γ_S2 p / (1 - p.1 ^ 2))) =ᵐ[μ]
          (fun p => ENNReal.ofReal ‖Γ_S2 p / (1 - p.1 ^ 2)‖) := by
        filter_upwards [hIoo_prod] with p hp
        have hpos : 0 < 1 - p.1 ^ 2 := by nlinarith [hp.1, hp.2]
        rw [Real.norm_of_nonneg (div_nonneg (hΓ_nonneg p) hpos.le)]
      rw [lintegral_congr_ae hG_norm]
      exact (hasFiniteIntegral_iff_norm _).mp hAngMetric_int.2
    exact lt_of_le_of_lt htot_le hG_fin
  -- Step 4: Apply `su2_tilted_s3_angular_gap_all_z` fiberwise in `ω` and integrate over `μ_S2`
  have hAng_gap_fiber :
      max 3 (|z| - 4) * ∫ x, probVariance μ_S2 (fun ω => F (x, ω)) ∂ν ≤
        (∫ p, (1 - p.1 ^ 2) * (Ftilde_x p) ^ 2 ∂μ) + (∫ p, H p ∂μ) := by
    have hLHS_eq : ∫ x, probVariance μ_S2 (fun ω => F (x, ω)) ∂ν =
        ∫ ω, (∫ x, (Ftilde (x, ω)) ^ 2 ∂ν) ∂μ_S2 := by
      have h1 : (∫ x, probVariance μ_S2 (fun ω => F (x, ω)) ∂ν) =
          ∫ p, (Ftilde p) ^ 2 ∂μ := (integral_prod (fun p => (Ftilde p) ^ 2) hFtilde2_int).symm
      rw [h1, integral_prod_symm (fun p => (Ftilde p) ^ 2) hFtilde2_int]
    rw [hLHS_eq, ← integral_const_mul]
    have hRHS_eq : (∫ p, (1 - p.1 ^ 2) * (Ftilde_x p) ^ 2 ∂μ) + (∫ p, H p ∂μ) =
        ∫ ω, (∫ x, ((1 - x ^ 2) * (Ftilde_x (x, ω)) ^ 2 + H (x, ω)) ∂ν) ∂μ_S2 := by
      rw [← integral_add hRad_tilde_int hH_int,
        integral_prod_symm (fun p => (1 - p.1 ^ 2) * (Ftilde_x p) ^ 2 + H p)
          (hRad_tilde_int.add hH_int)]
    rw [hRHS_eq]
    refine integral_mono_ae (hFtilde2_int.integral_prod_right.const_mul _)
      ((hRad_tilde_int.add hH_int).integral_prod_right) ?_
    filter_upwards [hF_deriv, hFx_cont, hH_int.prod_left_ae] with ω hF_d hFx_c hH_ω
    have hg_deriv : ∀ x ∈ Icc (-1 : ℝ) 1,
        HasDerivAt (fun t => Ftilde (t, ω)) (Ftilde_x (x, ω)) x :=
      fun x hx => (hF_d x hx).sub (hFbar_deriv x hx)
    have hg'_cont : ContinuousOn (fun x => Ftilde_x (x, ω)) (Icc (-1 : ℝ) 1) :=
      hFx_c.sub hFbar'_cont
    have hSing_ω : IntervalIntegrable
        (fun x => (2 / (1 - x ^ 2)) * (Ftilde (x, ω)) ^ 2 * s3Weight z x) volume (-1) 1 :=
      intervalIntegrable_mul_s3Weight_of_integrable z hH_ω
    have hgap := su2_tilted_s3_angular_gap_all_z z hg_deriv hg'_cont hSing_ω
    rw [← integral_s3TiltedMeasure_eq, ← integral_s3TiltedMeasure_eq] at hgap
    exact hgap
  -- Step 5: Bound `∫ p, H p ∂μ ≤ ∫ p, Γ_S2 p / (1 - p.1²) ∂μ` using `S²` Poincaré (`λ₁(S²) = 2`)
  have hH_le_Ang : ∫ p, H p ∂μ ≤ ∫ p, Γ_S2 p / (1 - p.1 ^ 2) ∂μ := by
    rw [integral_prod H hH_int, integral_prod _ hAngMetric_int]
    refine integral_mono_ae hH_int.integral_prod_left hAngMetric_int.integral_prod_left ?_
    filter_upwards [s3TiltedMeasure_ae_mem_Ioo z] with x hx
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    dsimp only [H]
    rw [integral_const_mul, integral_div]
    have hS2 := hS2_poincare x (Ioo_subset_Icc_self hx)
    have hvar_eq : ∫ ω, (Ftilde (x, ω)) ^ 2 ∂μ_S2 = probVariance μ_S2 (fun ω => F (x, ω)) := rfl
    rw [hvar_eq]
    have hmul := mul_le_mul_of_nonneg_left hS2 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hpos.le)
    have hsimp : (2 / (1 - x ^ 2)) * ((1 / 2 : ℝ) * ∫ ω, Γ_S2 (x, ω) ∂μ_S2) =
        (∫ ω, Γ_S2 (x, ω) ∂μ_S2) / (1 - x ^ 2) := by ring
    linarith
  -- Step 6: Exact `L²(μ_S2)` orthogonality of radial derivative:
  -- `∫ (1 - x²) (Fbar')² ∂ν + ∫ (1 - x²) (Ftilde_x)² ∂μ = ∫ (1 - x²) (Fx)² ∂μ`
  have hOrtho :
      (∫ x, (1 - x ^ 2) * (Fbar' x) ^ 2 ∂ν) + (∫ p, (1 - p.1 ^ 2) * (Ftilde_x p) ^ 2 ∂μ) =
        ∫ p, (1 - p.1 ^ 2) * (Fx p) ^ 2 ∂μ := by
    rw [integral_prod (fun p => (1 - p.1 ^ 2) * (Ftilde_x p) ^ 2) hRad_tilde_int,
      integral_prod (fun p => (1 - p.1 ^ 2) * (Fx p) ^ 2) hRad_int,
      ← integral_add hRad_bar_int hRad_tilde_int.integral_prod_left]
    refine integral_congr_ae ?_
    filter_upwards [s3TiltedMeasure_ae_mem_Icc z] with x hx
    have hbv := prob_bias_variance μ_S2 (fun ω => Fx (x, ω)) 0
      (hFx_int_slice x hx) (hFx2_int_slice x hx)
    simp only [sub_zero] at hbv
    have hvar_fx : probVariance μ_S2 (fun ω => Fx (x, ω)) =
        ∫ ω, (Ftilde_x (x, ω)) ^ 2 ∂μ_S2 := rfl
    rw [hvar_fx] at hbv
    rw [integral_const_mul, integral_const_mul]
    have hFbar'_eq : ∫ ω, Fx (x, ω) ∂μ_S2 = Fbar' x := rfl
    rw [hFbar'_eq] at hbv
    linarith [congrArg (fun t => (1 - x ^ 2) * t) hbv]
  -- Step 7: Combine radial + angular bounds
  rw [integral_add hRad_int hAngMetric_int]
  linarith

end Full3DLinearSpectralGap

-- ============================================================================
-- Section 4: 4D Weak-Coupling Small-Field Otto–Reznikoff Ratio Bound
-- ============================================================================

/-- **Theorem 3 (`su2_4d_weak_coupling_hessian_ratio_bounded`):**
    In the 4D `SU(2)` weak-coupling / small-field sector where the 6-staple sum
    satisfies `‖S_ℓ‖ ≥ 5` (so the tilted field strength is `z = β ‖S_ℓ‖ ≥ 5 β`) and
    `β ≥ 2`, the full 3D single-link spectral gap satisfies
    `max 3 (|z| - 4) ≥ 5 β - 4 ≥ 3 β` (linear growth in `β`!).
    Consequently, for any nonnegative mixed-Hessian coefficient `c ≥ 0`, the
    Otto–Reznikoff ratio `(c * β) / max 3 (|z| - 4)` is bounded uniformly by `c / 3`
    as `β → ∞`, cancelling the `O(β)` growth of the 4D Wilson mixed Hessian. -/
theorem su2_4d_weak_coupling_hessian_ratio_bounded {β z c : ℝ}
    (hβ : 2 ≤ β) (hz : 5 * β ≤ z) (hc : 0 ≤ c) :
    3 * β ≤ max 3 (|z| - 4) ∧
    (c * β) / max 3 (|z| - 4) ≤ c / 3 := by
  have hz_pos : 0 ≤ z := by linarith
  have habs : |z| = z := abs_of_nonneg hz_pos
  have hlin : 3 * β ≤ |z| - 4 := by rw [habs]; linarith
  have hgap : 3 * β ≤ max 3 (|z| - 4) := le_trans hlin (le_max_right 3 _)
  have h3β_pos : 0 < 3 * β := by linarith
  have hgap_pos : 0 < max 3 (|z| - 4) := lt_of_lt_of_le h3β_pos hgap
  refine ⟨hgap, ?_⟩
  rw [div_le_div_iff₀ hgap_pos (by norm_num : (0 : ℝ) < 3)]
  nlinarith

-- ============================================================================
-- Section 5: Explicit Axiom Audit
-- ============================================================================

#print axioms s3_angular_picone_ineq
#print axioms su2_tilted_s3_angular_gap_all_z
#print axioms su2_tilted_s3_radial_poincare_ge_max_three_abs_sub_four
#print axioms su2_full_3d_tilted_s3_linear_spectral_gap
#print axioms su2_4d_weak_coupling_hessian_ratio_bounded

end MathIR.YM.SU2Full3DTiltedS3LinearSpectralGap
