/-
  MathIR/YM/CoarseBlockHolleyStroockBridge.lean
  ---------------------------------------------
  Continuous Holley–Stroock Perturbation (Poincaré & Log-Sobolev) and
  Two-Zone Boundary-Aware Dobrushin / Arbitrary-Switching Lyapunov Contraction
  on Real Matrices.

  Mathematical scope (exploratory_research — Yang–Mills P0.4 foundations):
    Discharges the continuous functional-analytic and real-matrix contraction
    foundations behind `P0.4-coarse-block-boundary` and
    `P0.4-gbd-arbitrary-switching`:

    1. **Continuous Holley–Stroock Perturbation for Variance / Poincaré Inequality:**
       - `gibbsZ_bounds`, `gibbsZ_pos`: for a bounded measurable potential
         `m ≤ V ω ≤ M` on a probability space `(Ω, μ)`,
         `exp (-M) ≤ Z_V ≤ exp (-m)` and `0 < Z_V`.
       - `prob_bias_variance`, `probVariance_le_sq_sub`: exact variational
         variance decomposition `∫ (f - c)^2 dμ = Var_μ(f) + (E_μ[f] - c)^2`,
         yielding `Var_μ(f) ≤ ∫ (f - c)^2 dμ` with equality at `c = E_μ[f]`.
       - `gibbs_bias_variance`, `gibbsVariance_le_sq_sub`: exact variational
         variance decomposition for the Gibbs-perturbed expectation `E_V`.
       - `holley_stroock_poincare`: if `Var_μ(f) ≤ C * E_μ[Γ f]` for a
         nonnegative Dirichlet energy `Γ f`, then
         `Var_{μ_V}(f) ≤ (C * exp (M - m)) * E_{μ_V}[Γ f]`.

    2. **Continuous Holley–Stroock Perturbation for Relative Entropy / Log-Sobolev:**
       - `entKernel_nonneg`: for `x ≥ 0` and `c > 0`,
         `x * log (x / c) - x + c ≥ 0` (via `Real.log_le_sub_one_of_pos`).
       - `prob_entKernel_eq_relEntropy_add`, `relEntropy_le_integral_entKernel`:
         exact Bregman variational decomposition
         `∫ entKernel (g ω) c dμ = Ent_μ(g) + entKernel (E_μ[g]) c`, yielding
         `Ent_μ(g) ≤ ∫ entKernel (g ω) c dμ` with equality at `c = E_μ[g]`
         (when `E_μ[g] > 0`).
       - `gibbs_entKernel_eq_relEntropy_add`, `gibbsRelEntropy_le_expect_entKernel`:
         the matching variational identity for `E_V`.
       - `holley_stroock_lsi`: if `Ent_μ(g) ≤ C_LSI * E_μ[Γ g]` for `g ≥ 0`
         and nonnegative `Γ g`, then
         `Ent_{μ_V}(g) ≤ (C_LSI * exp (M - m)) * E_{μ_V}[Γ g]`.

    3. **Two-Zone Boundary-Aware Dobrushin Contraction & Arbitrary-Switching
       Lyapunov Contraction on Real Matrices:**
       - `dobrushin_linf_contraction`, `dobrushin_pow_linf_contraction`:
         for nonnegative `A : Matrix (Fin n) (Fin n) ℝ` with row sums `≤ ρ`,
         `‖A.mulVec v‖ ≤ ρ * ‖v‖` and `‖(A ^ k).mulVec v‖ ≤ ρ ^ k * ‖v‖`.
       - `weighted_dobrushin_contraction`, `weighted_dobrushin_pow_contraction`:
         weighted `ℓ^∞` contraction `‖A.mulVec v‖_w ≤ ρ * ‖v‖_w` under
         `∑ j, A i j * w j ≤ ρ * w i` (`w i > 0`).
       - `twoZone_dobrushin_contraction`: interior/boundary partition
         (`isBoundary : Fin n → Bool`) with two-zone weights `(wInt, wBdy)`
         certifying strict `ρ`-contraction even when unweighted boundary row
         sums exceed `1` (witnessed explicitly by
         `twoZone_unweighted_rowsum_gt_one_contracts`).
       - `arbitrary_switching_lyapunov_contraction`,
         `arbitrary_switching_unweighted_bound`,
         `arbitrary_switching_tendsto_zero`:
         for any sequence `As : ℕ → Matrix (Fin n) (Fin n) ℝ` of nonnegative
         matrices sharing a common positive Lyapunov weight `w` with
         `∑ j, As t i j * w j ≤ ρ * w i`, the arbitrary product
         `A_{k-1} ⋯ A_0` contracts by `ρ ^ k` in `‖·‖_w`, satisfies the
         unweighted bound `(w_max / w_min) * ρ ^ k * ‖v‖`, and converges to `0`
         when `0 ≤ ρ < 1`.

  what_it_does_not_establish:
    - Does not construct the 4D `SU(2)` Wilson lattice gauge measure, the
      single-site Bakry–Émery / Ricci-curvature LSI constant on `S³ ≅ SU(2)`,
      or the concrete coarse-block Wilson action oscillation bound `M - m`.
    - Does not prove the Dobrushin uniqueness theorem for infinite-volume Gibbs
      measures or derive the interaction matrix `A` from conditional
      expectations of a specific 4D gauge Hamiltonian.
    - Does not establish the continuum limit, OS reflection positivity, or the
      4D Yang–Mills mass gap.
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
open MeasureTheory

namespace MathIR.YM.CoarseBlockHolleyStroock

-- ============================================================================
-- 1. Continuous Holley–Stroock Perturbation for Variance / Poincaré Inequality
-- ============================================================================

section HolleyStroockPoincare

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Gibbs Boltzmann weight `exp (-V ω)`. -/
noncomputable def gibbsWeight (V : Ω → ℝ) (ω : Ω) : ℝ :=
  Real.exp (-V ω)

/-- Partition function `Z_V = ∫ exp (-V ω) ∂μ`. -/
noncomputable def gibbsZ (V : Ω → ℝ) : ℝ :=
  ∫ ω, Real.exp (-V ω) ∂μ

/-- Gibbs-perturbed expectation `E_V[f] = (∫ f ω * exp (-V ω) ∂μ) / Z_V`. -/
noncomputable def gibbsExpect (V : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  (∫ ω, f ω * Real.exp (-V ω) ∂μ) / gibbsZ μ V

/-- Variance under a probability measure `μ`: `Var_μ(f) = ∫ (f ω - ∫ f ∂μ)^2 ∂μ`. -/
noncomputable def probVariance (f : Ω → ℝ) : ℝ :=
  ∫ ω, (f ω - ∫ y, f y ∂μ) ^ 2 ∂μ

/-- Variance under the Gibbs-perturbed expectation `E_V`:
    `Var_{μ_V}(f) = E_V[(f - E_V[f])^2]`. -/
noncomputable def gibbsVariance (V : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  gibbsExpect μ V (fun ω => (f ω - gibbsExpect μ V f) ^ 2)

omit [MeasurableSpace Ω] in
lemma gibbsWeight_pos (V : Ω → ℝ) (ω : Ω) : 0 < Real.exp (-V ω) :=
  Real.exp_pos (-V ω)

omit [MeasurableSpace Ω] in
lemma gibbsWeight_bounds {V : Ω → ℝ} {m M : ℝ}
    (hV_lo : ∀ ω, m ≤ V ω) (hV_hi : ∀ ω, V ω ≤ M) (ω : Ω) :
    Real.exp (-M) ≤ Real.exp (-V ω) ∧ Real.exp (-V ω) ≤ Real.exp (-m) := by
  constructor
  · exact Real.exp_le_exp.mpr (neg_le_neg (hV_hi ω))
  · exact Real.exp_le_exp.mpr (neg_le_neg (hV_lo ω))

/-- A bounded measurable potential `m ≤ V ≤ M` yields an integrable Gibbs weight
    `exp (-V)` on any probability space. -/
lemma integrable_gibbsWeight {V : Ω → ℝ} {m M : ℝ}
    (hV_meas : AEStronglyMeasurable V μ)
    (hV_lo : ∀ ω, m ≤ V ω) (hV_hi : ∀ ω, V ω ≤ M) :
    Integrable (fun ω => Real.exp (-V ω)) μ := by
  have hmeas : AEStronglyMeasurable (fun ω => Real.exp (-V ω)) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable hV_meas.neg
  refine (integrable_const (Real.exp (-m))).mono' hmeas (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos (-V ω)))]
  exact (gibbsWeight_bounds hV_lo hV_hi ω).2

omit [IsProbabilityMeasure μ] in
/-- Multiplying any `μ`-integrable function `f` by a bounded Gibbs weight `exp (-V)`
    preserves integrability. -/
lemma integrable_mul_gibbsWeight {V f : Ω → ℝ} {m M : ℝ}
    (hV_meas : AEStronglyMeasurable V μ)
    (hV_lo : ∀ ω, m ≤ V ω) (hV_hi : ∀ ω, V ω ≤ M)
    (hf : Integrable f μ) :
    Integrable (fun ω => f ω * Real.exp (-V ω)) μ := by
  have hmeas : AEStronglyMeasurable (fun ω => Real.exp (-V ω)) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable hV_meas.neg
  have hbdd : ∀ᵐ ω ∂μ, ‖Real.exp (-V ω)‖ ≤ Real.exp (-m) :=
    Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos (-V ω)))]
      exact (gibbsWeight_bounds hV_lo hV_hi ω).2
  simpa only [mul_comm] using hf.bdd_mul hmeas hbdd

/-- **Partition Function Bounds:** `exp (-M) ≤ Z_V ≤ exp (-m)`. -/
theorem gibbsZ_bounds {V : Ω → ℝ} {m M : ℝ}
    (hV_meas : AEStronglyMeasurable V μ)
    (hV_lo : ∀ ω, m ≤ V ω) (hV_hi : ∀ ω, V ω ≤ M) :
    Real.exp (-M) ≤ gibbsZ μ V ∧ gibbsZ μ V ≤ Real.exp (-m) := by
  have hint := integrable_gibbsWeight μ hV_meas hV_lo hV_hi
  unfold gibbsZ
  constructor
  · have h := integral_mono (integrable_const (Real.exp (-M))) hint
      (fun ω => (gibbsWeight_bounds hV_lo hV_hi ω).1)
    simpa [integral_const, probReal_univ] using h
  · have h := integral_mono hint (integrable_const (Real.exp (-m)))
      (fun ω => (gibbsWeight_bounds hV_lo hV_hi ω).2)
    simpa [integral_const, probReal_univ] using h

/-- **Partition Function Positivity:** `0 < Z_V`. -/
theorem gibbsZ_pos {V : Ω → ℝ} {m M : ℝ}
    (hV_meas : AEStronglyMeasurable V μ)
    (hV_lo : ∀ ω, m ≤ V ω) (hV_hi : ∀ ω, V ω ≤ M) :
    0 < gibbsZ μ V :=
  lt_of_lt_of_le (Real.exp_pos (-M)) (gibbsZ_bounds μ hV_meas hV_lo hV_hi).1

lemma gibbsExpect_const {V : Ω → ℝ} {m M : ℝ}
    (hV_meas : AEStronglyMeasurable V μ)
    (hV_lo : ∀ ω, m ≤ V ω) (hV_hi : ∀ ω, V ω ≤ M) (c : ℝ) :
    gibbsExpect μ V (fun _ => c) = c := by
  have hZ_ne : gibbsZ μ V ≠ 0 := ne_of_gt (gibbsZ_pos μ hV_meas hV_lo hV_hi)
  unfold gibbsExpect
  rw [integral_const_mul]
  exact mul_div_cancel_right₀ c hZ_ne

lemma gibbsExpect_nonneg {V f : Ω → ℝ} {m M : ℝ}
    (hV_meas : AEStronglyMeasurable V μ)
    (hV_lo : ∀ ω, m ≤ V ω) (hV_hi : ∀ ω, V ω ≤ M)
    (hf_nonneg : ∀ ω, 0 ≤ f ω) :
    0 ≤ gibbsExpect μ V f := by
  unfold gibbsExpect
  refine div_nonneg ?_ (le_of_lt (gibbsZ_pos μ hV_meas hV_lo hV_hi))
  exact integral_nonneg fun ω => mul_nonneg (hf_nonneg ω) (le_of_lt (Real.exp_pos (-V ω)))

/-- **Exact Bias–Variance Decomposition under `μ`:**
    `∫ (f - c)^2 ∂μ = Var_μ(f) + (∫ f ∂μ - c)^2`. -/
theorem prob_bias_variance (f : Ω → ℝ) (c : ℝ)
    (hf : Integrable f μ) (hf2 : Integrable (fun ω => (f ω) ^ 2) μ) :
    ∫ ω, (f ω - c) ^ 2 ∂μ = probVariance μ f + (∫ ω, f ω ∂μ - c) ^ 2 := by
  set a : ℝ := ∫ ω, f ω ∂μ
  have hsq : ∀ (d : ℝ), ∫ ω, (f ω - d) ^ 2 ∂μ = (∫ ω, (f ω) ^ 2 ∂μ) - 2 * d * a + d ^ 2 := by
    intro d
    have hexp : (fun ω => (f ω - d) ^ 2) = fun ω => ((f ω) ^ 2 - (2 * d) * f ω) + d ^ 2 := by
      funext ω; ring
    rw [hexp]
    have h1 : Integrable (fun ω => (2 * d) * f ω) μ := hf.const_mul (2 * d)
    have h2 : Integrable (fun ω => (f ω) ^ 2 - (2 * d) * f ω) μ := hf2.sub h1
    rw [integral_add h2 (integrable_const (d ^ 2)), integral_sub hf2 h1,
      integral_const_mul, integral_const, probReal_univ, one_smul]
  unfold probVariance
  rw [hsq c, hsq a]
  ring

/-- **Variational Variance Identity under `μ`:**
    `Var_μ(f) ≤ ∫ (f - c)^2 ∂μ` for every `c : ℝ` (with equality at `c = ∫ f ∂μ`). -/
theorem probVariance_le_sq_sub (f : Ω → ℝ) (c : ℝ)
    (hf : Integrable f μ) (hf2 : Integrable (fun ω => (f ω) ^ 2) μ) :
    probVariance μ f ≤ ∫ ω, (f ω - c) ^ 2 ∂μ := by
  rw [prob_bias_variance μ f c hf hf2]
  linarith [sq_nonneg (∫ ω, f ω ∂μ - c)]

/-- **Exact Bias–Variance Decomposition under the Gibbs Expectation `E_V`:**
    `E_V[(f - c)^2] = Var_{μ_V}(f) + (E_V[f] - c)^2`. -/
theorem gibbs_bias_variance {V : Ω → ℝ} {m M : ℝ}
    (hV_meas : AEStronglyMeasurable V μ)
    (hV_lo : ∀ ω, m ≤ V ω) (hV_hi : ∀ ω, V ω ≤ M)
    (f : Ω → ℝ) (c : ℝ)
    (hf : Integrable f μ) (hf2 : Integrable (fun ω => (f ω) ^ 2) μ) :
    gibbsExpect μ V (fun ω => (f ω - c) ^ 2) =
      gibbsVariance μ V f + (gibbsExpect μ V f - c) ^ 2 := by
  set a : ℝ := gibbsExpect μ V f
  have hZ_ne : gibbsZ μ V ≠ 0 := ne_of_gt (gibbsZ_pos μ hV_meas hV_lo hV_hi)
  have hw := integrable_gibbsWeight μ hV_meas hV_lo hV_hi
  have hfw := integrable_mul_gibbsWeight μ hV_meas hV_lo hV_hi hf
  have hf2w := integrable_mul_gibbsWeight μ hV_meas hV_lo hV_hi hf2
  have hsq : ∀ (d : ℝ),
      gibbsExpect μ V (fun ω => (f ω - d) ^ 2) =
        gibbsExpect μ V (fun ω => (f ω) ^ 2) - 2 * d * a + d ^ 2 := by
    intro d
    unfold gibbsExpect
    have hexp : (fun ω => (f ω - d) ^ 2 * Real.exp (-V ω)) =
        fun ω => ((f ω) ^ 2 * Real.exp (-V ω) - (2 * d) * (f ω * Real.exp (-V ω))) +
          d ^ 2 * Real.exp (-V ω) := by
      funext ω; ring
    rw [hexp]
    have h1 : Integrable (fun ω => (2 * d) * (f ω * Real.exp (-V ω))) μ := hfw.const_mul (2 * d)
    have h2 : Integrable (fun ω => (f ω) ^ 2 * Real.exp (-V ω) -
        (2 * d) * (f ω * Real.exp (-V ω))) μ := hf2w.sub h1
    have h3 : Integrable (fun ω => d ^ 2 * Real.exp (-V ω)) μ := hw.const_mul (d ^ 2)
    rw [integral_add h2 h3, integral_sub hf2w h1, integral_const_mul, integral_const_mul]
    change ((∫ ω, (f ω) ^ 2 * Real.exp (-V ω) ∂μ) -
        (2 * d) * (∫ ω, f ω * Real.exp (-V ω) ∂μ) + d ^ 2 * gibbsZ μ V) / gibbsZ μ V =
      (∫ ω, (f ω) ^ 2 * Real.exp (-V ω) ∂μ) / gibbsZ μ V -
        2 * d * ((∫ ω, f ω * Real.exp (-V ω) ∂μ) / gibbsZ μ V) + d ^ 2
    field_simp [hZ_ne]
  unfold gibbsVariance
  rw [hsq c, hsq a]
  ring

/-- **Variational Variance Identity under `E_V`:**
    `Var_{μ_V}(f) ≤ E_V[(f - c)^2]` for every `c : ℝ`. -/
theorem gibbsVariance_le_sq_sub {V : Ω → ℝ} {m M : ℝ}
    (hV_meas : AEStronglyMeasurable V μ)
    (hV_lo : ∀ ω, m ≤ V ω) (hV_hi : ∀ ω, V ω ≤ M)
    (f : Ω → ℝ) (c : ℝ)
    (hf : Integrable f μ) (hf2 : Integrable (fun ω => (f ω) ^ 2) μ) :
    gibbsVariance μ V f ≤ gibbsExpect μ V (fun ω => (f ω - c) ^ 2) := by
  rw [gibbs_bias_variance μ hV_meas hV_lo hV_hi f c hf hf2]
  linarith [sq_nonneg (gibbsExpect μ V f - c)]

/-- **Holley–Stroock Perturbation Theorem for the Poincaré Inequality:**
    If `μ` satisfies `Var_μ(f) ≤ C * ∫ Γ f ∂μ` with `C ≥ 0` and `Γ f ≥ 0`,
    and `m ≤ V ω ≤ M`, then the Gibbs-perturbed measure `μ_V` satisfies
    `Var_{μ_V}(f) ≤ (C * exp (M - m)) * E_{μ_V}[Γ f]`. -/
theorem holley_stroock_poincare {V f Γf : Ω → ℝ} {m M C : ℝ}
    (hV_meas : AEStronglyMeasurable V μ)
    (hV_lo : ∀ ω, m ≤ V ω) (hV_hi : ∀ ω, V ω ≤ M)
    (hC : 0 ≤ C)
    (hf : Integrable f μ) (hf2 : Integrable (fun ω => (f ω) ^ 2) μ)
    (hΓ : Integrable Γf μ) (hΓ_nonneg : ∀ ω, 0 ≤ Γf ω)
    (hPoincare : probVariance μ f ≤ C * ∫ ω, Γf ω ∂μ) :
    gibbsVariance μ V f ≤ (C * Real.exp (M - m)) * gibbsExpect μ V Γf := by
  have hZ_pos : 0 < gibbsZ μ V := gibbsZ_pos μ hV_meas hV_lo hV_hi
  have hZ_ne : gibbsZ μ V ≠ 0 := ne_of_gt hZ_pos
  set mean_f : ℝ := ∫ y, f y ∂μ
  have hsq_int : Integrable (fun ω => (f ω - mean_f) ^ 2) μ := by
    have hexp : (fun ω => (f ω - mean_f) ^ 2) =
        fun ω => ((f ω) ^ 2 - (2 * mean_f) * f ω) + mean_f ^ 2 := by
      funext ω; ring
    rw [hexp]
    exact (hf2.sub (hf.const_mul (2 * mean_f))).add (integrable_const (mean_f ^ 2))
  -- Step 1: Variational variance bound with c = E_μ[f]
  have h1 : gibbsVariance μ V f ≤ gibbsExpect μ V (fun ω => (f ω - mean_f) ^ 2) :=
    gibbsVariance_le_sq_sub μ hV_meas hV_lo hV_hi f mean_f hf hf2
  -- Step 2: Upper bound exp (-V ω) ≤ exp (-m) in the numerator
  have h2 : gibbsExpect μ V (fun ω => (f ω - mean_f) ^ 2) ≤
      (Real.exp (-m) / gibbsZ μ V) * probVariance μ f := by
    unfold gibbsExpect probVariance
    have hint_lhs : Integrable (fun ω => (f ω - mean_f) ^ 2 * Real.exp (-V ω)) μ :=
      integrable_mul_gibbsWeight μ hV_meas hV_lo hV_hi hsq_int
    have hint_rhs : Integrable (fun ω => (f ω - mean_f) ^ 2 * Real.exp (-m)) μ :=
      hsq_int.mul_const (Real.exp (-m))
    have hnum : ∫ ω, (f ω - mean_f) ^ 2 * Real.exp (-V ω) ∂μ ≤
        ∫ ω, (f ω - mean_f) ^ 2 * Real.exp (-m) ∂μ :=
      integral_mono hint_lhs hint_rhs fun ω =>
        mul_le_mul_of_nonneg_left (gibbsWeight_bounds hV_lo hV_hi ω).2 (sq_nonneg _)
    rw [integral_mul_const] at hnum
    calc
      (∫ ω, (f ω - mean_f) ^ 2 * Real.exp (-V ω) ∂μ) / gibbsZ μ V
          ≤ ((∫ ω, (f ω - mean_f) ^ 2 ∂μ) * Real.exp (-m)) / gibbsZ μ V :=
            div_le_div_of_nonneg_right hnum (le_of_lt hZ_pos)
      _ = (Real.exp (-m) / gibbsZ μ V) * ∫ ω, (f ω - mean_f) ^ 2 ∂μ := by ring
  -- Step 3: Apply Poincaré inequality for μ
  have h3 : (Real.exp (-m) / gibbsZ μ V) * probVariance μ f ≤
      (Real.exp (-m) / gibbsZ μ V) * (C * ∫ ω, Γf ω ∂μ) :=
    mul_le_mul_of_nonneg_left hPoincare
      (div_nonneg (le_of_lt (Real.exp_pos (-m))) (le_of_lt hZ_pos))
  -- Step 4: Lower bound exp (-M) ≤ exp (-V ω) on the Dirichlet energy
  have h4 : ∫ ω, Γf ω ∂μ ≤ Real.exp M * gibbsZ μ V * gibbsExpect μ V Γf := by
    unfold gibbsExpect
    have hint_lhs : Integrable (fun ω => Γf ω * Real.exp (-M)) μ :=
      hΓ.mul_const (Real.exp (-M))
    have hint_rhs : Integrable (fun ω => Γf ω * Real.exp (-V ω)) μ :=
      integrable_mul_gibbsWeight μ hV_meas hV_lo hV_hi hΓ
    have hnum : ∫ ω, Γf ω * Real.exp (-M) ∂μ ≤ ∫ ω, Γf ω * Real.exp (-V ω) ∂μ :=
      integral_mono hint_lhs hint_rhs fun ω =>
        mul_le_mul_of_nonneg_left (gibbsWeight_bounds hV_lo hV_hi ω).1 (hΓ_nonneg ω)
    rw [integral_mul_const] at hnum
    have hmul : Real.exp M * ((∫ ω, Γf ω ∂μ) * Real.exp (-M)) ≤
        Real.exp M * ∫ ω, Γf ω * Real.exp (-V ω) ∂μ :=
      mul_le_mul_of_nonneg_left hnum (le_of_lt (Real.exp_pos M))
    have hcancel : Real.exp M * ((∫ ω, Γf ω ∂μ) * Real.exp (-M)) = ∫ ω, Γf ω ∂μ := by
      calc
        Real.exp M * ((∫ ω, Γf ω ∂μ) * Real.exp (-M))
            = (Real.exp M * Real.exp (-M)) * ∫ ω, Γf ω ∂μ := by ring
        _ = Real.exp (M + -M) * ∫ ω, Γf ω ∂μ := by rw [← Real.exp_add]
        _ = ∫ ω, Γf ω ∂μ := by simp
    rw [hcancel] at hmul
    calc
      ∫ ω, Γf ω ∂μ ≤ Real.exp M * ∫ ω, Γf ω * Real.exp (-V ω) ∂μ := hmul
      _ = Real.exp M * gibbsZ μ V * ((∫ ω, Γf ω * Real.exp (-V ω) ∂μ) / gibbsZ μ V) := by
            field_simp [hZ_ne]
  -- Step 5: Combine and cancel Z_V
  have h5 : (Real.exp (-m) / gibbsZ μ V) * (C * ∫ ω, Γf ω ∂μ) ≤
      (Real.exp (-m) / gibbsZ μ V) * (C * (Real.exp M * gibbsZ μ V * gibbsExpect μ V Γf)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hC)
      (div_nonneg (le_of_lt (Real.exp_pos (-m))) (le_of_lt hZ_pos))
  have h6 : (Real.exp (-m) / gibbsZ μ V) * (C * (Real.exp M * gibbsZ μ V * gibbsExpect μ V Γf)) =
      (C * Real.exp (M - m)) * gibbsExpect μ V Γf := by
    have hexp : Real.exp (-m) * Real.exp M = Real.exp (M - m) := by
      rw [← Real.exp_add]
      congr 1; ring
    field_simp [hZ_ne]
    rw [← hexp]
    ring
  linarith

end HolleyStroockPoincare

-- ============================================================================
-- 2. Continuous Holley–Stroock Perturbation for Relative Entropy / Log-Sobolev
-- ============================================================================

section HolleyStroockLSI

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Bregman entropy kernel `ψ_c(x) = x * log (x / c) - x + c`. -/
noncomputable def entKernel (x c : ℝ) : ℝ :=
  x * Real.log (x / c) - x + c

/-- Relative entropy functional `Ent_μ(g) = ∫ g log g ∂μ - (∫ g ∂μ) log (∫ g ∂μ)`. -/
noncomputable def relEntropy (g : Ω → ℝ) : ℝ :=
  (∫ ω, g ω * Real.log (g ω) ∂μ) - (∫ ω, g ω ∂μ) * Real.log (∫ ω, g ω ∂μ)

/-- Gibbs-perturbed relative entropy `Ent_{μ_V}(g) = E_V[g log g] - E_V[g] log E_V[g]`. -/
noncomputable def gibbsRelEntropy (V : Ω → ℝ) (g : Ω → ℝ) : ℝ :=
  gibbsExpect μ V (fun ω => g ω * Real.log (g ω)) -
    (gibbsExpect μ V g) * Real.log (gibbsExpect μ V g)

lemma entKernel_eq_expand {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) :
    entKernel x c = x * Real.log x - x * Real.log c - x + c := by
  unfold entKernel
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · rw [Real.log_div (ne_of_gt hx_pos) (ne_of_gt hc)]
    ring

/-- **Nonnegativity of the Bregman Entropy Kernel:**
    for all `x ≥ 0` and `c > 0`, `x * log (x / c) - x + c ≥ 0`. -/
theorem entKernel_nonneg {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) :
    0 ≤ entKernel x c := by
  unfold entKernel
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [le_of_lt hc]
  · have hcx : 0 < c / x := div_pos hc hx_pos
    have hlog : Real.log (c / x) ≤ c / x - 1 := Real.log_le_sub_one_of_pos hcx
    have hinv : Real.log (c / x) = -Real.log (x / c) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv] at hlog
    have hmul : x * (-Real.log (x / c)) ≤ x * (c / x - 1) :=
      mul_le_mul_of_nonneg_left hlog (le_of_lt hx_pos)
    have hsimp : x * (c / x - 1) = c - x := by
      field_simp [ne_of_gt hx_pos]
    linarith

lemma entKernel_self {c : ℝ} (hc : 0 < c) : entKernel c c = 0 := by
  unfold entKernel
  rw [div_self (ne_of_gt hc), Real.log_one]
  ring

/-- **Exact Variational Entropy Decomposition under `μ`:**
    for any `g ≥ 0` and `c > 0`,
    `∫ entKernel (g ω) c ∂μ = Ent_μ(g) + entKernel (∫ g ∂μ) c`. -/
theorem prob_entKernel_eq_relEntropy_add {g : Ω → ℝ} {c : ℝ}
    (hg_nonneg : ∀ ω, 0 ≤ g ω) (hc : 0 < c)
    (hg : Integrable g μ) (hglog : Integrable (fun ω => g ω * Real.log (g ω)) μ) :
    ∫ ω, entKernel (g ω) c ∂μ = relEntropy μ g + entKernel (∫ ω, g ω ∂μ) c := by
  have hE_nonneg : 0 ≤ ∫ ω, g ω ∂μ := integral_nonneg hg_nonneg
  have hexp : (fun ω => entKernel (g ω) c) =
      fun ω => (g ω * Real.log (g ω) - (Real.log c + 1) * g ω) + c := by
    funext ω
    rw [entKernel_eq_expand (hg_nonneg ω) hc]
    ring
  rw [hexp]
  have h1 : Integrable (fun ω => (Real.log c + 1) * g ω) μ := hg.const_mul (Real.log c + 1)
  have h2 : Integrable (fun ω => g ω * Real.log (g ω) - (Real.log c + 1) * g ω) μ :=
    hglog.sub h1
  rw [integral_add h2 (integrable_const c), integral_sub hglog h1,
    integral_const_mul, integral_const, probReal_univ, one_smul]
  unfold relEntropy
  rw [entKernel_eq_expand hE_nonneg hc]
  ring

/-- **Variational Relative Entropy Inequality under `μ`:**
    `Ent_μ(g) ≤ ∫ entKernel (g ω) c ∂μ` for every `c > 0`. -/
theorem relEntropy_le_integral_entKernel {g : Ω → ℝ} {c : ℝ}
    (hg_nonneg : ∀ ω, 0 ≤ g ω) (hc : 0 < c)
    (hg : Integrable g μ) (hglog : Integrable (fun ω => g ω * Real.log (g ω)) μ) :
    relEntropy μ g ≤ ∫ ω, entKernel (g ω) c ∂μ := by
  rw [prob_entKernel_eq_relEntropy_add μ hg_nonneg hc hg hglog]
  have hE : 0 ≤ ∫ ω, g ω ∂μ := integral_nonneg hg_nonneg
  linarith [entKernel_nonneg hE hc]

/-- **Exact Variational Entropy Decomposition under `E_V`:**
    for any `g ≥ 0` and `c > 0`,
    `E_V[entKernel (g ·) c] = Ent_{μ_V}(g) + entKernel (E_V[g]) c`. -/
theorem gibbs_entKernel_eq_relEntropy_add {V g : Ω → ℝ} {m M c : ℝ}
    (hV_meas : AEStronglyMeasurable V μ)
    (hV_lo : ∀ ω, m ≤ V ω) (hV_hi : ∀ ω, V ω ≤ M)
    (hg_nonneg : ∀ ω, 0 ≤ g ω) (hc : 0 < c)
    (hg : Integrable g μ) (hglog : Integrable (fun ω => g ω * Real.log (g ω)) μ) :
    gibbsExpect μ V (fun ω => entKernel (g ω) c) =
      gibbsRelEntropy μ V g + entKernel (gibbsExpect μ V g) c := by
  have hZ_ne : gibbsZ μ V ≠ 0 := ne_of_gt (gibbsZ_pos μ hV_meas hV_lo hV_hi)
  have hE_nonneg : 0 ≤ gibbsExpect μ V g := gibbsExpect_nonneg μ hV_meas hV_lo hV_hi hg_nonneg
  have hw := integrable_gibbsWeight μ hV_meas hV_lo hV_hi
  have hgw := integrable_mul_gibbsWeight μ hV_meas hV_lo hV_hi hg
  have hglogw := integrable_mul_gibbsWeight μ hV_meas hV_lo hV_hi hglog
  rw [entKernel_eq_expand hE_nonneg hc]
  unfold gibbsRelEntropy gibbsExpect
  have hexp : (fun ω => entKernel (g ω) c * Real.exp (-V ω)) =
      fun ω => ((g ω * Real.log (g ω)) * Real.exp (-V ω) -
        (Real.log c + 1) * (g ω * Real.exp (-V ω))) + c * Real.exp (-V ω) := by
    funext ω
    rw [entKernel_eq_expand (hg_nonneg ω) hc]
    ring
  rw [hexp]
  have h1 : Integrable (fun ω => (Real.log c + 1) * (g ω * Real.exp (-V ω))) μ :=
    hgw.const_mul (Real.log c + 1)
  have h2 : Integrable (fun ω => (g ω * Real.log (g ω)) * Real.exp (-V ω) -
      (Real.log c + 1) * (g ω * Real.exp (-V ω))) μ := hglogw.sub h1
  have h3 : Integrable (fun ω => c * Real.exp (-V ω)) μ := hw.const_mul c
  rw [integral_add h2 h3, integral_sub hglogw h1, integral_const_mul, integral_const_mul]
  change ((∫ ω, g ω * Real.log (g ω) * Real.exp (-V ω) ∂μ) -
      (Real.log c + 1) * (∫ ω, g ω * Real.exp (-V ω) ∂μ) + c * gibbsZ μ V) / gibbsZ μ V =
    (∫ ω, g ω * Real.log (g ω) * Real.exp (-V ω) ∂μ) / gibbsZ μ V -
      ((∫ ω, g ω * Real.exp (-V ω) ∂μ) / gibbsZ μ V) *
        Real.log ((∫ ω, g ω * Real.exp (-V ω) ∂μ) / gibbsZ μ V) +
    (((∫ ω, g ω * Real.exp (-V ω) ∂μ) / gibbsZ μ V) *
        Real.log ((∫ ω, g ω * Real.exp (-V ω) ∂μ) / gibbsZ μ V) -
      ((∫ ω, g ω * Real.exp (-V ω) ∂μ) / gibbsZ μ V) * Real.log c -
      (∫ ω, g ω * Real.exp (-V ω) ∂μ) / gibbsZ μ V + c)
  field_simp [hZ_ne]
  ring

/-- **Variational Relative Entropy Inequality under `E_V`:**
    `Ent_{μ_V}(g) ≤ E_V[entKernel (g ·) c]` for every `c > 0`. -/
theorem gibbsRelEntropy_le_expect_entKernel {V g : Ω → ℝ} {m M c : ℝ}
    (hV_meas : AEStronglyMeasurable V μ)
    (hV_lo : ∀ ω, m ≤ V ω) (hV_hi : ∀ ω, V ω ≤ M)
    (hg_nonneg : ∀ ω, 0 ≤ g ω) (hc : 0 < c)
    (hg : Integrable g μ) (hglog : Integrable (fun ω => g ω * Real.log (g ω)) μ) :
    gibbsRelEntropy μ V g ≤ gibbsExpect μ V (fun ω => entKernel (g ω) c) := by
  rw [gibbs_entKernel_eq_relEntropy_add μ hV_meas hV_lo hV_hi hg_nonneg hc hg hglog]
  linarith [entKernel_nonneg (gibbsExpect_nonneg μ hV_meas hV_lo hV_hi hg_nonneg) hc]

/-- **Holley–Stroock Perturbation Theorem for the Log-Sobolev Inequality:**
    If `μ` satisfies `Ent_μ(g) ≤ C_LSI * ∫ Γ g ∂μ` with `C_LSI ≥ 0`, `g ≥ 0`,
    `Γ g ≥ 0`, and `m ≤ V ω ≤ M`, then the Gibbs-perturbed measure `μ_V`
    satisfies `Ent_{μ_V}(g) ≤ (C_LSI * exp (M - m)) * E_{μ_V}[Γ g]`. -/
theorem holley_stroock_lsi {V g Γg : Ω → ℝ} {m M C_LSI : ℝ}
    (hV_meas : AEStronglyMeasurable V μ)
    (hV_lo : ∀ ω, m ≤ V ω) (hV_hi : ∀ ω, V ω ≤ M)
    (hC : 0 ≤ C_LSI)
    (hg_nonneg : ∀ ω, 0 ≤ g ω)
    (hg : Integrable g μ) (hglog : Integrable (fun ω => g ω * Real.log (g ω)) μ)
    (hΓ : Integrable Γg μ) (hΓ_nonneg : ∀ ω, 0 ≤ Γg ω)
    (hLSI : relEntropy μ g ≤ C_LSI * ∫ ω, Γg ω ∂μ) :
    gibbsRelEntropy μ V g ≤ (C_LSI * Real.exp (M - m)) * gibbsExpect μ V Γg := by
  have hZ_pos : 0 < gibbsZ μ V := gibbsZ_pos μ hV_meas hV_lo hV_hi
  have hZ_ne : gibbsZ μ V ≠ 0 := ne_of_gt hZ_pos
  have hE_nonneg : 0 ≤ ∫ ω, g ω ∂μ := integral_nonneg hg_nonneg
  rcases eq_or_lt_of_le hE_nonneg with hE_zero | hE_pos
  · -- Degenerate case: ∫ g ∂μ = 0 implies g =ᵐ[μ] 0, so Ent_{μ_V}(g) = 0 ≤ RHS.
    have hg_ae : g =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg hg_nonneg hg).mp hE_zero.symm
    have h1 : (fun ω => g ω * Real.exp (-V ω)) =ᵐ[μ] 0 :=
      hg_ae.mono fun ω hω => by simp [hω]
    have h2 : (fun ω => (g ω * Real.log (g ω)) * Real.exp (-V ω)) =ᵐ[μ] 0 :=
      hg_ae.mono fun ω hω => by simp [hω]
    have hEnt0 : gibbsRelEntropy μ V g = 0 := by
      unfold gibbsRelEntropy gibbsExpect
      rw [integral_congr_ae h1, integral_congr_ae h2]
      simp
    rw [hEnt0]
    exact mul_nonneg (mul_nonneg hC (le_of_lt (Real.exp_pos (M - m))))
      (gibbsExpect_nonneg μ hV_meas hV_lo hV_hi hΓ_nonneg)
  · -- Non-degenerate case: c = ∫ g ∂μ > 0
    set c : ℝ := ∫ ω, g ω ∂μ
    have hent_int : Integrable (fun ω => entKernel (g ω) c) μ := by
      have hexp : (fun ω => entKernel (g ω) c) =
          fun ω => (g ω * Real.log (g ω) - (Real.log c + 1) * g ω) + c := by
        funext ω
        rw [entKernel_eq_expand (hg_nonneg ω) hE_pos]
        ring
      rw [hexp]
      exact (hglog.sub (hg.const_mul (Real.log c + 1))).add (integrable_const c)
    -- Step 1: Variational entropy bound with c = ∫ g ∂μ
    have h1 : gibbsRelEntropy μ V g ≤ gibbsExpect μ V (fun ω => entKernel (g ω) c) :=
      gibbsRelEntropy_le_expect_entKernel μ hV_meas hV_lo hV_hi hg_nonneg hE_pos hg hglog
    -- Step 2: Upper bound exp (-V ω) ≤ exp (-m) using entKernel (g ω) c ≥ 0
    have h2 : gibbsExpect μ V (fun ω => entKernel (g ω) c) ≤
        (Real.exp (-m) / gibbsZ μ V) * ∫ ω, entKernel (g ω) c ∂μ := by
      unfold gibbsExpect
      have hint_lhs : Integrable (fun ω => entKernel (g ω) c * Real.exp (-V ω)) μ :=
        integrable_mul_gibbsWeight μ hV_meas hV_lo hV_hi hent_int
      have hint_rhs : Integrable (fun ω => entKernel (g ω) c * Real.exp (-m)) μ :=
        hent_int.mul_const (Real.exp (-m))
      have hnum : ∫ ω, entKernel (g ω) c * Real.exp (-V ω) ∂μ ≤
          ∫ ω, entKernel (g ω) c * Real.exp (-m) ∂μ :=
        integral_mono hint_lhs hint_rhs fun ω =>
          mul_le_mul_of_nonneg_left (gibbsWeight_bounds hV_lo hV_hi ω).2
            (entKernel_nonneg (hg_nonneg ω) hE_pos)
      rw [integral_mul_const] at hnum
      calc
        (∫ ω, entKernel (g ω) c * Real.exp (-V ω) ∂μ) / gibbsZ μ V
            ≤ ((∫ ω, entKernel (g ω) c ∂μ) * Real.exp (-m)) / gibbsZ μ V :=
              div_le_div_of_nonneg_right hnum (le_of_lt hZ_pos)
        _ = (Real.exp (-m) / gibbsZ μ V) * ∫ ω, entKernel (g ω) c ∂μ := by ring
    -- Step 3: Exact identity ∫ entKernel (g ω) c ∂μ = Ent_μ(g) since c = ∫ g ∂μ
    have h3_eq : ∫ ω, entKernel (g ω) c ∂μ = relEntropy μ g := by
      rw [prob_entKernel_eq_relEntropy_add μ hg_nonneg hE_pos hg hglog,
        entKernel_self hE_pos, add_zero]
    -- Step 4: Apply LSI for μ
    have h4 : (Real.exp (-m) / gibbsZ μ V) * relEntropy μ g ≤
        (Real.exp (-m) / gibbsZ μ V) * (C_LSI * ∫ ω, Γg ω ∂μ) :=
      mul_le_mul_of_nonneg_left hLSI
        (div_nonneg (le_of_lt (Real.exp_pos (-m))) (le_of_lt hZ_pos))
    -- Step 5: Lower bound exp (-M) ≤ exp (-V ω) on the Dirichlet energy
    have h5 : ∫ ω, Γg ω ∂μ ≤ Real.exp M * gibbsZ μ V * gibbsExpect μ V Γg := by
      unfold gibbsExpect
      have hint_lhs : Integrable (fun ω => Γg ω * Real.exp (-M)) μ :=
        hΓ.mul_const (Real.exp (-M))
      have hint_rhs : Integrable (fun ω => Γg ω * Real.exp (-V ω)) μ :=
        integrable_mul_gibbsWeight μ hV_meas hV_lo hV_hi hΓ
      have hnum : ∫ ω, Γg ω * Real.exp (-M) ∂μ ≤ ∫ ω, Γg ω * Real.exp (-V ω) ∂μ :=
        integral_mono hint_lhs hint_rhs fun ω =>
          mul_le_mul_of_nonneg_left (gibbsWeight_bounds hV_lo hV_hi ω).1 (hΓ_nonneg ω)
      rw [integral_mul_const] at hnum
      have hmul : Real.exp M * ((∫ ω, Γg ω ∂μ) * Real.exp (-M)) ≤
          Real.exp M * ∫ ω, Γg ω * Real.exp (-V ω) ∂μ :=
        mul_le_mul_of_nonneg_left hnum (le_of_lt (Real.exp_pos M))
      have hcancel : Real.exp M * ((∫ ω, Γg ω ∂μ) * Real.exp (-M)) = ∫ ω, Γg ω ∂μ := by
        calc
          Real.exp M * ((∫ ω, Γg ω ∂μ) * Real.exp (-M))
              = (Real.exp M * Real.exp (-M)) * ∫ ω, Γg ω ∂μ := by ring
          _ = Real.exp (M + -M) * ∫ ω, Γg ω ∂μ := by rw [← Real.exp_add]
          _ = ∫ ω, Γg ω ∂μ := by simp
      rw [hcancel] at hmul
      calc
        ∫ ω, Γg ω ∂μ ≤ Real.exp M * ∫ ω, Γg ω * Real.exp (-V ω) ∂μ := hmul
        _ = Real.exp M * gibbsZ μ V * ((∫ ω, Γg ω * Real.exp (-V ω) ∂μ) / gibbsZ μ V) := by
              field_simp [hZ_ne]
    -- Step 6: Combine and cancel Z_V
    have h6 : (Real.exp (-m) / gibbsZ μ V) * (C_LSI * ∫ ω, Γg ω ∂μ) ≤
        (Real.exp (-m) / gibbsZ μ V) *
          (C_LSI * (Real.exp M * gibbsZ μ V * gibbsExpect μ V Γg)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hC)
        (div_nonneg (le_of_lt (Real.exp_pos (-m))) (le_of_lt hZ_pos))
    have h7 : (Real.exp (-m) / gibbsZ μ V) *
          (C_LSI * (Real.exp M * gibbsZ μ V * gibbsExpect μ V Γg)) =
        (C_LSI * Real.exp (M - m)) * gibbsExpect μ V Γg := by
      have hexp : Real.exp (-m) * Real.exp M = Real.exp (M - m) := by
        rw [← Real.exp_add]
        congr 1; ring
      field_simp [hZ_ne]
      rw [← hexp]
      ring
    rw [h3_eq] at h2
    linarith

end HolleyStroockLSI

-- ============================================================================
-- 3. Two-Zone Boundary-Aware Dobrushin & Arbitrary-Switching Contraction
-- ============================================================================

section DobrushinContraction

/-- Weighted `ℓ^∞` norm `‖v‖_w = max_i |v i| / w i` on `Fin n → ℝ`,
    implemented via Mathlib's `Pi` `ℓ^∞` norm `‖fun i => v i / w i‖`. -/
noncomputable def weightedLinfNorm {n : ℕ} (w : Fin n → ℝ) (v : Fin n → ℝ) : ℝ :=
  ‖fun i => v i / w i‖

lemma weightedLinfNorm_nonneg {n : ℕ} (w v : Fin n → ℝ) :
    0 ≤ weightedLinfNorm w v :=
  norm_nonneg _

lemma weightedLinfNorm_ones {n : ℕ} (v : Fin n → ℝ) :
    weightedLinfNorm (fun _ => (1 : ℝ)) v = ‖v‖ := by
  unfold weightedLinfNorm
  simp

lemma abs_le_weight_mul_weightedLinfNorm {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (v : Fin n → ℝ) (i : Fin n) :
    |v i| ≤ w i * weightedLinfNorm w v := by
  have h1 : ‖v i / w i‖ ≤ weightedLinfNorm w v := norm_le_pi_norm (fun j => v j / w j) i
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hw i)] at h1
  have h2 := (div_le_iff₀ (hw i)).mp h1
  linarith

lemma weightedLinfNorm_le_iff {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {v : Fin n → ℝ} {b : ℝ} (hb : 0 ≤ b) :
    weightedLinfNorm w v ≤ b ↔ ∀ i, |v i| ≤ b * w i := by
  unfold weightedLinfNorm
  rw [pi_norm_le_iff_of_nonneg hb]
  constructor
  · intro h i
    have hi := h i
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hw i)] at hi
    exact (div_le_iff₀ (hw i)).mp hi
  · intro h i
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hw i)]
    exact (div_le_iff₀ (hw i)).mpr (h i)

/-- **Weighted Dobrushin Contraction Theorem:**
    If `A : Matrix (Fin n) (Fin n) ℝ` has nonnegative entries (`0 ≤ A i j`) and
    satisfies the weighted row-sum bound `∑ j, A i j * w j ≤ ρ * w i` for a
    positive weight vector `w` (`0 < w i`) and `0 ≤ ρ`, then
    `‖A.mulVec v‖_w ≤ ρ * ‖v‖_w`. -/
theorem weighted_dobrushin_contraction {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ} {ρ : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hw : ∀ i, 0 < w i) (hρ : 0 ≤ ρ)
    (hrow : ∀ i, ∑ j : Fin n, A i j * w j ≤ ρ * w i)
    (v : Fin n → ℝ) :
    weightedLinfNorm w (A.mulVec v) ≤ ρ * weightedLinfNorm w v := by
  rw [weightedLinfNorm_le_iff hw (mul_nonneg hρ (weightedLinfNorm_nonneg w v))]
  intro i
  calc
    |(A.mulVec v) i| = |∑ j : Fin n, A i j * v j| := by simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ j : Fin n, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, A i j * |v j| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (hA i j)]
    _ ≤ ∑ j : Fin n, A i j * (w j * weightedLinfNorm w v) := by
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (abs_le_weight_mul_weightedLinfNorm hw v j) (hA i j)
    _ = (∑ j : Fin n, A i j * w j) * weightedLinfNorm w v := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ (ρ * w i) * weightedLinfNorm w v :=
          mul_le_mul_of_nonneg_right (hrow i) (weightedLinfNorm_nonneg w v)
    _ = (ρ * weightedLinfNorm w v) * w i := by ring

/-- **Iterative Weighted Dobrushin Contraction:**
    `‖(A ^ k).mulVec v‖_w ≤ ρ ^ k * ‖v‖_w` for all `k : ℕ`. -/
theorem weighted_dobrushin_pow_contraction {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ} {ρ : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hw : ∀ i, 0 < w i) (hρ : 0 ≤ ρ)
    (hrow : ∀ i, ∑ j : Fin n, A i j * w j ≤ ρ * w i)
    (k : ℕ) (v : Fin n → ℝ) :
    weightedLinfNorm w ((A ^ k).mulVec v) ≤ ρ ^ k * weightedLinfNorm w v := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    calc
      weightedLinfNorm w (A.mulVec ((A ^ k).mulVec v))
          ≤ ρ * weightedLinfNorm w ((A ^ k).mulVec v) :=
            weighted_dobrushin_contraction hA hw hρ hrow _
      _ ≤ ρ * (ρ ^ k * weightedLinfNorm w v) :=
            mul_le_mul_of_nonneg_left ih hρ
      _ = ρ ^ (k + 1) * weightedLinfNorm w v := by rw [pow_succ']; ring

/-- **Unweighted Dobrushin `ℓ^∞` Contraction:**
    If `0 ≤ A i j` and `∑ j, A i j ≤ ρ` for all `i` (`0 ≤ ρ`), then
    `‖A.mulVec v‖ ≤ ρ * ‖v‖`. -/
theorem dobrushin_linf_contraction {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hρ : 0 ≤ ρ)
    (hrow : ∀ i, ∑ j : Fin n, A i j ≤ ρ)
    (v : Fin n → ℝ) :
    ‖A.mulVec v‖ ≤ ρ * ‖v‖ := by
  have h := weighted_dobrushin_contraction (w := fun _ => (1 : ℝ)) hA
    (fun _ => zero_lt_one) hρ (fun i => by simpa using hrow i) v
  simpa [weightedLinfNorm_ones] using h

/-- **Iterative Unweighted Dobrushin `ℓ^∞` Contraction:**
    `‖(A ^ k).mulVec v‖ ≤ ρ ^ k * ‖v‖` for all `k : ℕ`. -/
theorem dobrushin_pow_linf_contraction {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hρ : 0 ≤ ρ)
    (hrow : ∀ i, ∑ j : Fin n, A i j ≤ ρ)
    (k : ℕ) (v : Fin n → ℝ) :
    ‖(A ^ k).mulVec v‖ ≤ ρ ^ k * ‖v‖ := by
  have h := weighted_dobrushin_pow_contraction (w := fun _ => (1 : ℝ)) hA
    (fun _ => zero_lt_one) hρ (fun i => by simpa using hrow i) k v
  simpa [weightedLinfNorm_ones] using h

-- ----------------------------------------------------------------------------
-- Two-Zone Boundary-Aware Contraction (Interior / Boundary Partition)
-- ----------------------------------------------------------------------------

/-- Two-zone weight vector assigning `wInt` to interior sites (`isBoundary i = false`)
    and `wBdy` to boundary sites (`isBoundary i = true`). -/
def twoZoneWeight {n : ℕ} (isBoundary : Fin n → Bool) (wInt wBdy : ℝ) (i : Fin n) : ℝ :=
  if isBoundary i then wBdy else wInt

lemma twoZoneWeight_pos {n : ℕ} (isBoundary : Fin n → Bool) {wInt wBdy : ℝ}
    (hwInt : 0 < wInt) (hwBdy : 0 < wBdy) (i : Fin n) :
    0 < twoZoneWeight isBoundary wInt wBdy i := by
  unfold twoZoneWeight
  split_ifs <;> assumption

/-- **Two-Zone Boundary-Aware Contraction Theorem (lifting `P0.4-coarse-block-boundary`):**
    Given an interior/boundary partition `isBoundary : Fin n → Bool` and positive
    zone weights `(wInt, wBdy)`, if the interior and boundary weighted row-sum
    conditions hold with contraction factor `ρ ≥ 0`, then `A` is a `ρ`-contraction
    in the two-zone weighted `ℓ^∞` norm (and iterates contract as `ρ ^ k`). -/
theorem twoZone_dobrushin_contraction {n : ℕ}
    (isBoundary : Fin n → Bool) {wInt wBdy ρ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hwInt : 0 < wInt) (hwBdy : 0 < wBdy) (hρ : 0 ≤ ρ)
    (hInt : ∀ i, isBoundary i = false →
      ∑ j : Fin n, A i j * twoZoneWeight isBoundary wInt wBdy j ≤ ρ * wInt)
    (hBdy : ∀ i, isBoundary i = true →
      ∑ j : Fin n, A i j * twoZoneWeight isBoundary wInt wBdy j ≤ ρ * wBdy)
    (k : ℕ) (v : Fin n → ℝ) :
    weightedLinfNorm (twoZoneWeight isBoundary wInt wBdy) ((A ^ k).mulVec v) ≤
      ρ ^ k * weightedLinfNorm (twoZoneWeight isBoundary wInt wBdy) v := by
  refine weighted_dobrushin_pow_contraction hA (twoZoneWeight_pos isBoundary hwInt hwBdy) hρ ?_ k v
  intro i
  cases hb : isBoundary i
  · change _ ≤ ρ * (if isBoundary i then wBdy else wInt)
    rw [hb]
    simpa using hInt i hb
  · change _ ≤ ρ * (if isBoundary i then wBdy else wInt)
    rw [hb]
    simpa using hBdy i hb

/-- Explicit 2-site witness showing that a nonnegative interaction matrix whose
    unweighted boundary row sum strictly exceeds `1` (`1.2 + 0.2 = 1.4 > 1`)
    still strictly contracts with `ρ = 4/5 < 1` in the two-zone weighted norm
    `(wInt = 1, wBdy = 2)`. -/
theorem twoZone_unweighted_rowsum_gt_one_contracts :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 5, 1 / 5; 6 / 5, 1 / 5]
    let isBdy : Fin 2 → Bool := fun i => decide (i = 1)
    (1 < ∑ j : Fin 2, A 1 j) ∧
    (∀ k : ℕ, ∀ v : Fin 2 → ℝ,
      weightedLinfNorm (twoZoneWeight isBdy 1 2) ((A ^ k).mulVec v) ≤
        ((4 : ℝ) / 5) ^ k * weightedLinfNorm (twoZoneWeight isBdy 1 2) v) := by
  intro A isBdy
  constructor
  · simp [A, Fin.sum_univ_two]
    norm_num
  · intro k v
    refine twoZone_dobrushin_contraction isBdy (wInt := 1) (wBdy := 2) (ρ := (4 : ℝ) / 5)
      ?_ (by norm_num) (by norm_num) (by norm_num) ?_ ?_ k v
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [A]
    · intro i hi
      fin_cases i
      · simp [A, isBdy, twoZoneWeight, Fin.sum_univ_two]
        norm_num
      · simp [isBdy] at hi
    · intro i hi
      fin_cases i
      · simp [isBdy] at hi
      · simp [A, isBdy, twoZoneWeight, Fin.sum_univ_two]
        norm_num

-- ----------------------------------------------------------------------------
-- Arbitrary-Switching Lyapunov Contraction (lifting P0.4-gbd-arbitrary-switching)
-- ----------------------------------------------------------------------------

/-- Left-ordered matrix product `matProd As k = As (k - 1) * ⋯ * As 1 * As 0`. -/
def matProd {n : ℕ} (As : ℕ → Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | k + 1 => As k * matProd As k

/-- **Arbitrary-Switching Lyapunov Contraction Theorem (lifting `P0.4-gbd-arbitrary-switching`):**
    If every matrix `As t` in an arbitrary sequence of nonnegative real matrices
    shares a common positive Lyapunov weight `w : Fin n → ℝ` with contraction
    rate `ρ ≥ 0` (`∑ j, As t i j * w j ≤ ρ * w i`), then the arbitrary product
    `A_{k-1} ⋯ A_0` contracts by `ρ ^ k` in `‖·‖_w`. -/
theorem arbitrary_switching_lyapunov_contraction {n : ℕ}
    (As : ℕ → Matrix (Fin n) (Fin n) ℝ) {w : Fin n → ℝ} {ρ : ℝ}
    (hA : ∀ t i j, 0 ≤ As t i j) (hw : ∀ i, 0 < w i) (hρ : 0 ≤ ρ)
    (hrow : ∀ t i, ∑ j : Fin n, As t i j * w j ≤ ρ * w i)
    (k : ℕ) (v : Fin n → ℝ) :
    weightedLinfNorm w ((matProd As k).mulVec v) ≤ ρ ^ k * weightedLinfNorm w v := by
  induction k with
  | zero =>
    simp [matProd]
  | succ k ih =>
    simp only [matProd]
    rw [← Matrix.mulVec_mulVec]
    calc
      weightedLinfNorm w ((As k).mulVec ((matProd As k).mulVec v))
          ≤ ρ * weightedLinfNorm w ((matProd As k).mulVec v) :=
            weighted_dobrushin_contraction (hA k) hw hρ (hrow k) _
      _ ≤ ρ * (ρ ^ k * weightedLinfNorm w v) :=
            mul_le_mul_of_nonneg_left ih hρ
      _ = ρ ^ (k + 1) * weightedLinfNorm w v := by rw [pow_succ']; ring

/-- Norm-equivalence upper/lower comparison between `weightedLinfNorm w` and
    the unweighted `ℓ^∞` norm `‖·‖` when `0 < w_min ≤ w i ≤ w_max`. -/
lemma norm_le_wmax_mul_weightedLinfNorm {n : ℕ} {w : Fin n → ℝ} {w_max : ℝ}
    (hw : ∀ i, 0 < w i) (hw_max : ∀ i, w i ≤ w_max) (hw_max_nonneg : 0 ≤ w_max)
    (v : Fin n → ℝ) :
    ‖v‖ ≤ w_max * weightedLinfNorm w v := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hw_max_nonneg (weightedLinfNorm_nonneg w v))]
  intro i
  rw [Real.norm_eq_abs]
  calc
    |v i| ≤ w i * weightedLinfNorm w v := abs_le_weight_mul_weightedLinfNorm hw v i
    _ ≤ w_max * weightedLinfNorm w v :=
          mul_le_mul_of_nonneg_right (hw_max i) (weightedLinfNorm_nonneg w v)

lemma weightedLinfNorm_le_norm_div_wmin {n : ℕ} {w : Fin n → ℝ} {w_min : ℝ}
    (hw_min_pos : 0 < w_min) (hw_min : ∀ i, w_min ≤ w i) (v : Fin n → ℝ) :
    weightedLinfNorm w v ≤ ‖v‖ / w_min := by
  have hw_pos : ∀ i, 0 < w i := fun i => lt_of_lt_of_le hw_min_pos (hw_min i)
  rw [weightedLinfNorm_le_iff hw_pos (div_nonneg (norm_nonneg v) (le_of_lt hw_min_pos))]
  intro i
  have hi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
  calc
    |v i| ≤ ‖v‖ := hi
    _ = (‖v‖ / w_min) * w_min := by field_simp [ne_of_gt hw_min_pos]
    _ ≤ (‖v‖ / w_min) * w i :=
          mul_le_mul_of_nonneg_left (hw_min i) (div_nonneg (norm_nonneg v) (le_of_lt hw_min_pos))

/-- **Unweighted Exponential Decay Bound under Arbitrary Switching:**
    If `0 < w_min ≤ w i ≤ w_max` is a common Lyapunov weight with rate `ρ ≥ 0`,
    then `‖(A_{k-1} ⋯ A_0) v‖ ≤ (w_max / w_min) * ρ ^ k * ‖v‖`. -/
theorem arbitrary_switching_unweighted_bound {n : ℕ}
    (As : ℕ → Matrix (Fin n) (Fin n) ℝ) {w : Fin n → ℝ} {w_min w_max ρ : ℝ}
    (hA : ∀ t i j, 0 ≤ As t i j)
    (hw_min_pos : 0 < w_min) (hw_min : ∀ i, w_min ≤ w i)
    (hw_max : ∀ i, w i ≤ w_max) (hw_max_nonneg : 0 ≤ w_max) (hρ : 0 ≤ ρ)
    (hrow : ∀ t i, ∑ j : Fin n, As t i j * w j ≤ ρ * w i)
    (k : ℕ) (v : Fin n → ℝ) :
    ‖(matProd As k).mulVec v‖ ≤ (w_max / w_min) * ρ ^ k * ‖v‖ := by
  have hw_pos : ∀ i, 0 < w i := fun i => lt_of_lt_of_le hw_min_pos (hw_min i)
  have h1 := norm_le_wmax_mul_weightedLinfNorm hw_pos hw_max hw_max_nonneg ((matProd As k).mulVec v)
  have h2 := arbitrary_switching_lyapunov_contraction As hA hw_pos hρ hrow k v
  have h3 := weightedLinfNorm_le_norm_div_wmin hw_min_pos hw_min v
  calc
    ‖(matProd As k).mulVec v‖
        ≤ w_max * weightedLinfNorm w ((matProd As k).mulVec v) := h1
    _ ≤ w_max * (ρ ^ k * weightedLinfNorm w v) := mul_le_mul_of_nonneg_left h2 hw_max_nonneg
    _ ≤ w_max * (ρ ^ k * (‖v‖ / w_min)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (pow_nonneg hρ k)) hw_max_nonneg
    _ = (w_max / w_min) * ρ ^ k * ‖v‖ := by ring

/-- **Asymptotic Convergence to Zero under Arbitrary Switching (`0 ≤ ρ < 1`):**
    `‖(A_{k-1} ⋯ A_0) v‖_w → 0` as `k → ∞`. -/
theorem arbitrary_switching_tendsto_zero {n : ℕ}
    (As : ℕ → Matrix (Fin n) (Fin n) ℝ) {w : Fin n → ℝ} {ρ : ℝ}
    (hA : ∀ t i j, 0 ≤ As t i j) (hw : ∀ i, 0 < w i)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hrow : ∀ t i, ∑ j : Fin n, As t i j * w j ≤ ρ * w i)
    (v : Fin n → ℝ) :
    Filter.Tendsto (fun k => weightedLinfNorm w ((matProd As k).mulVec v))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun k => weightedLinfNorm_nonneg w _)
    (fun k => arbitrary_switching_lyapunov_contraction As hA hw hρ0 hrow k v) ?_
  have hpow : Filter.Tendsto (fun k : ℕ => ρ ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  simpa using hpow.mul_const (weightedLinfNorm w v)

end DobrushinContraction

end MathIR.YM.CoarseBlockHolleyStroock
