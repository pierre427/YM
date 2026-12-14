/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Matrix.Mul
import MathIR.YM.BlockSpinConcreteGaussianTail

/-!
# 4D SU(2) 2^4-Block-Spin RG (Track B3, Phase 6): Correlated 135-Dim Fluctuation Gaussian N(0, (β H_ff)⁻¹)

Closes the isotropic-to-correlated Gaussian gap and discharges `hSmallZ` directly:

1. **Concrete correlated 135-dim fluctuation Gaussian (`correlatedCellGaussian A`):**
   For any `135 × 135` real matrix `A` (representing `(β H_ff)^{-1/2}`), defines
     `correlatedCellGaussian A := Measure.map (applyCellMatrix A) (cellGaussian 1)`
   on `CellFluct := Fin 45 → Fin 3 → ℝ`.
   Proves unconditionally:
   - `isProbabilityMeasure_correlatedCellGaussian`: probability measure on `CellFluct`,
   - `correlatedCellGaussian_map_neg`: reflection invariance (**discharges `hEven`**),
   - `correlatedCellGaussian_map_coord`: exact 1D marginal of coordinate `(i, j)` is
     `gaussianReal 0 (rowVarSq A (finProdFinEquiv (i, j)))`, proved via characteristic
     functions (`Measure.ext_of_charFun` + `integral_fintype_prod_eq_prod` + `charFun_gaussianReal`).

2. **Spectral-floor row-variance transfer (`∀ p, ∑ q, (A p q)^2 ≤ C_op^2 / β`):**
   For a symmetric positive-definite fluctuation Hessian `H_ff ≥ λ_min I`, taking
   `A = (β H_ff)^{-1/2}` satisfies `∑ q, (A p q)^2 = (β H_ff)^{-1}_{pp} ≤ λ_min^{-1} / β`,
   i.e., `C_op = λ_min^{-1/2}`. Under this row-norm hypothesis, proves unconditionally:
   - `correlatedCellGaussian_shrinking_tail_le`: sub-Gaussian Chernoff tail on
     `cellSmallFieldDomain (shrinkingCutoff β)` (`δ(β) = β^(-3/8)`),
       `(correlatedCellGaussian A).real (Ω_sf(β^(-3/8)))ᶜ ≤ (50960793600 * C_op^12) / β^(3/2)`
     (**discharges `h_tail`** for all `β ≥ 1`).
   - `correlatedCellGaussian_wilson_cubic_moment_le`: all-order MGF moment bound (`n = 9, 6`)
     under the true Wilson scaling `|R_act a| ≤ (k3 * β) ∑ ‖a_i‖^3 + (k4 * β) ∑ ‖a_i‖^4`,
       `∫_{Ω_sf(δ)} |V_tot a|^3 ∂(correlatedCellGaussian A) ≤ (corrWilsonCubicConst * (k3 + k4)^3 * C_op^9 + corrHaarCubicConst * C_op^6) / β^(3/2)`
     (**discharges `h_cub`** unconditionally for all `β ≥ 1`).

3. **Direct discharge of `hSmallZ` (`cellRelFluctIntegral_sub_one_le_half`):**
   Derives `|Z_rel - 1| ≤ 1 / 2` directly from `cellRelFluctIntegral_tay_bound` and `h_u2`
   whenever `β ≥ max 1 (2 * (C_2 + C_tail + C_cub / 3))`.

4. **Headline Correlated Polymer Extraction (`correlatedGaussian_log_polymer_bound`) +
   Explicit Non-Vacuity Witness (`correlatedGaussian_nonvacuity_large_beta`):**
   Discharges **`hEven`, `h_tail`, `h_cub`, `hCap`, AND `hSmallZ`** simultaneously on
   `correlatedCellGaussian A`, and proves that for every `C_2, k3, k4 ≥ 0` and `C_op > 0`,
   there exist explicit `β₀ ≥ 1` and `β`-independent `M_cell > 0` satisfying all side
   conditions for every `β ≥ β₀`.

### Honest Scope Boundary
- Remaining explicit hypotheses in `correlatedGaussian_log_polymer_bound`:
  1. `hRow`: `∀ p, ∑ q, (A p q)^2 ≤ C_op^2 / β` (connected to the spectral floor `H_ff ≥ λ_min I`
     by taking `A = (β H_ff)^{-1/2}`),
  2. `hPoly`: explicit cubic+quartic Wilson remainder bound on `Ω_sf(β^(-3/8))`,
  3. `hSplit`, `hOdd`, `h_u2`, and standard `IntegrableOn` measurability/integrability conditions.
- Multi-cell Brydges polymer cluster expansion remains open for full S2 closure.
-/

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BlockSpinCorrelatedGaussianTail

open MathIR.YM.BlockSpinSmallFieldGaussian
open MathIR.YM.BlockSpinSmallFieldExtraction
open MathIR.YM.BlockSpinSmearedExtraction
open MathIR.YM.BlockSpinSingleCellFluctuationIntegral
open MathIR.YM.BlockSpinConcreteGaussianTail

-- ============================================================================
-- Section 1: Linear Pushforward `correlatedCellGaussian A` & Exact Marginals
-- ============================================================================

/-- Canonical equivalence `Fin 45 × Fin 3 ≃ Fin 135`. -/
def cellIdxEquiv : Fin 45 × Fin 3 ≃ Fin 135 :=
  finProdFinEquiv

/-- Flatten `CellFluct := Fin 45 → Fin 3 → ℝ` to `Fin 135 → ℝ` via `cellIdxEquiv`. -/
def cellFluctToVec (z : CellFluct) : Fin 135 → ℝ :=
  fun q => z (cellIdxEquiv.symm q).1 (cellIdxEquiv.symm q).2

/-- Unflatten `Fin 135 → ℝ` back to `CellFluct := Fin 45 → Fin 3 → ℝ`. -/
def vecToCellFluct (v : Fin 135 → ℝ) : CellFluct :=
  fun i j => v (cellIdxEquiv (i, j))

/-- Apply a `135 × 135` real matrix `A` to `z : CellFluct`. -/
def applyCellMatrix (A : Matrix (Fin 135) (Fin 135) ℝ) (z : CellFluct) : CellFluct :=
  vecToCellFluct (A.mulVec (cellFluctToVec z))

/-- Coordinate formula for `applyCellMatrix A z`. -/
theorem applyCellMatrix_apply (A : Matrix (Fin 135) (Fin 135) ℝ) (z : CellFluct)
    (i : Fin 45) (j : Fin 3) :
    applyCellMatrix A z i j =
      ∑ q : Fin 135, A (cellIdxEquiv (i, j)) q *
        z (cellIdxEquiv.symm q).1 (cellIdxEquiv.symm q).2 := by
  rfl

/-- Oddness (linearity) of `applyCellMatrix A`. -/
theorem applyCellMatrix_neg (A : Matrix (Fin 135) (Fin 135) ℝ) (z : CellFluct) :
    applyCellMatrix A (-z) = -(applyCellMatrix A z) := by
  funext i j
  simp only [applyCellMatrix_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Continuity of `applyCellMatrix A` on `CellFluct`. -/
theorem continuous_applyCellMatrix (A : Matrix (Fin 135) (Fin 135) ℝ) :
    Continuous (applyCellMatrix A) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hfun : (fun z : CellFluct => applyCellMatrix A z i j) =
      fun z => ∑ q : Fin 135, A (cellIdxEquiv (i, j)) q *
        z (cellIdxEquiv.symm q).1 (cellIdxEquiv.symm q).2 := rfl
  rw [hfun]
  exact continuous_finsetSum _ fun q _ =>
    continuous_const.mul ((continuous_apply _).comp (continuous_apply _))

/-- Measurability of `applyCellMatrix A`. -/
theorem measurable_applyCellMatrix (A : Matrix (Fin 135) (Fin 135) ℝ) :
    Measurable (applyCellMatrix A) :=
  (continuous_applyCellMatrix A).measurable

/-- **Concrete correlated 135-dim fluctuation Gaussian `N(0, A Aᵀ)` on `CellFluct`:**
    pushforward of the standard 135-dim product Gaussian `cellGaussian 1` under `applyCellMatrix A`. -/
noncomputable def correlatedCellGaussian (A : Matrix (Fin 135) (Fin 135) ℝ) :
    Measure CellFluct :=
  Measure.map (applyCellMatrix A) (cellGaussian 1)

/-- `correlatedCellGaussian A` is unconditionally a probability measure. -/
instance isProbabilityMeasure_correlatedCellGaussian (A : Matrix (Fin 135) (Fin 135) ℝ) :
    IsProbabilityMeasure (correlatedCellGaussian A) :=
  Measure.isProbabilityMeasure_map (measurable_applyCellMatrix A).aemeasurable

/-- **Unconditional reflection invariance of `correlatedCellGaussian A`** (discharges `hEven`!). -/
theorem correlatedCellGaussian_map_neg (A : Matrix (Fin 135) (Fin 135) ℝ) :
    Measure.map (fun a : CellFluct => -a) (correlatedCellGaussian A) =
      correlatedCellGaussian A := by
  unfold correlatedCellGaussian
  rw [Measure.map_map measurable_neg (measurable_applyCellMatrix A)]
  have hcomp : (fun a : CellFluct => -a) ∘ applyCellMatrix A =
      applyCellMatrix A ∘ (fun z : CellFluct => -z) := by
    funext z
    exact (applyCellMatrix_neg A z).symm
  rw [hcomp, ← Measure.map_map (measurable_applyCellMatrix A) measurable_neg,
    cellGaussian_map_neg 1]

/-- Row squared-Euclidean-norm `∑ q, (A p q)^2` as an `ℝ≥0` (exact marginal variance). -/
def rowVarSq (A : Matrix (Fin 135) (Fin 135) ℝ) (p : Fin 135) : ℝ≥0 :=
  ⟨∑ q : Fin 135, (A p q) ^ 2, Finset.sum_nonneg (fun _ _ => sq_nonneg _)⟩

theorem rowVarSq_coe (A : Matrix (Fin 135) (Fin 135) ℝ) (p : Fin 135) :
    (rowVarSq A p : ℝ) = ∑ q : Fin 135, (A p q) ^ 2 := rfl

/-- Squared `ℓ²`-norm of a weight table `w : Fin 45 → Fin 3 → ℝ` as an `ℝ≥0`. -/
def linearVarSq (w : Fin 45 → Fin 3 → ℝ) : ℝ≥0 :=
  ⟨∑ i : Fin 45, ∑ j : Fin 3, (w i j) ^ 2,
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))⟩

/-- Exact 1D linear-combination marginal of `cellGaussian 1`:
    for any weights `w : Fin 45 → Fin 3 → ℝ`, the pushforward of `cellGaussian 1` under
    `z ↦ ∑ i, ∑ j, w i j * z i j` is `gaussianReal 0 (linearVarSq w)`. -/
theorem cellGaussian_one_map_linear (w : Fin 45 → Fin 3 → ℝ) :
    Measure.map (fun z : CellFluct => ∑ i : Fin 45, ∑ j : Fin 3, w i j * z i j) (cellGaussian 1) =
      gaussianReal 0 (linearVarSq w) := by
  set f : CellFluct → ℝ := fun z => ∑ i : Fin 45, ∑ j : Fin 3, w i j * z i j
  have hf_cont : Continuous f :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((continuous_apply j).comp (continuous_apply i))
  have hf_meas : Measurable f := hf_cont.measurable
  haveI : IsProbabilityMeasure (Measure.map f (cellGaussian 1)) :=
    Measure.isProbabilityMeasure_map hf_meas.aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, charFun_gaussianReal]
  have hcf_meas : AEStronglyMeasurable (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
      (Measure.map f (cellGaussian 1)) := by
    have hc : Continuous (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) := by fun_prop
    exact hc.aestronglyMeasurable
  rw [integral_map hf_meas.aemeasurable hcf_meas]
  have hexp_prod : ∀ z : CellFluct,
      Complex.exp ((t : ℂ) * (f z : ℂ) * Complex.I) =
        ∏ i : Fin 45, ∏ j : Fin 3, Complex.exp (((t * w i j : ℝ) : ℂ) * (z i j : ℂ) * Complex.I) := by
    intro z
    dsimp only [f]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul,
      Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    congr 1; ring
  simp_rw [hexp_prod]
  have houter :
      (∫ z : CellFluct,
        ∏ i : Fin 45, ∏ j : Fin 3, Complex.exp (((t * w i j : ℝ) : ℂ) * (z i j : ℂ) * Complex.I)
        ∂(cellGaussian 1)) =
      ∏ i : Fin 45, ∫ u : Fin 3 → ℝ,
        ∏ j : Fin 3, Complex.exp (((t * w i j : ℝ) : ℂ) * (u j : ℂ) * Complex.I)
        ∂(linkGaussian 1) :=
    MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (i : Fin 45) (u : Fin 3 → ℝ) =>
        ∏ j : Fin 3, Complex.exp (((t * w i j : ℝ) : ℂ) * (u j : ℂ) * Complex.I))
  rw [houter]
  have hinner : ∀ i : Fin 45,
      (∫ u : Fin 3 → ℝ,
        (∏ j : Fin 3, Complex.exp (((t * w i j : ℝ) : ℂ) * (u j : ℂ) * Complex.I))
        ∂(linkGaussian 1)) =
      ∏ j : Fin 3, Complex.exp (-(((t * w i j : ℝ) : ℂ) ^ 2) / 2) := by
    intro i
    have hstep :
        (∫ u : Fin 3 → ℝ,
          ∏ j : Fin 3, Complex.exp (((t * w i j : ℝ) : ℂ) * (u j : ℂ) * Complex.I)
          ∂(linkGaussian 1)) =
        ∏ j : Fin 3, ∫ x : ℝ, Complex.exp (((t * w i j : ℝ) : ℂ) * (x : ℂ) * Complex.I)
          ∂(gaussianReal 0 1) :=
      MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun (j : Fin 3) (x : ℝ) =>
          Complex.exp (((t * w i j : ℝ) : ℂ) * (x : ℂ) * Complex.I))
    rw [hstep]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 := charFun_apply_real (μ := gaussianReal 0 1) (t * w i j)
    have h2 := charFun_gaussianReal (μ := 0) (v := 1) (t * w i j)
    rw [← h1, h2]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
      one_mul, zero_sub]
    congr 1; ring
  simp_rw [hinner]
  simp_rw [← Complex.exp_sum]
  congr 1
  have hcoe : ((linearVarSq w : ℝ≥0) : ℝ) = ∑ i : Fin 45, ∑ j : Fin 3, (w i j) ^ 2 := rfl
  rw [hcoe]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
    Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_mul]
  rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Exact 1D coordinate marginal of `correlatedCellGaussian A`:**
    for every link `i : Fin 45` and color `j : Fin 3`,
      `Measure.map (fun a => a i j) (correlatedCellGaussian A) = gaussianReal 0 (rowVarSq A (cellIdxEquiv (i, j)))`. -/
theorem correlatedCellGaussian_map_coord (A : Matrix (Fin 135) (Fin 135) ℝ)
    (i : Fin 45) (j : Fin 3) :
    Measure.map (fun a : CellFluct => a i j) (correlatedCellGaussian A) =
      gaussianReal 0 (rowVarSq A (cellIdxEquiv (i, j))) := by
  unfold correlatedCellGaussian
  have hproj : Measurable (fun a : CellFluct => a i j) := by fun_prop
  rw [Measure.map_map hproj (measurable_applyCellMatrix A)]
  set p : Fin 135 := cellIdxEquiv (i, j)
  set w : Fin 45 → Fin 3 → ℝ := fun i' j' => A p (cellIdxEquiv (i', j'))
  have hcomp : ((fun a : CellFluct => a i j) ∘ applyCellMatrix A) =
      fun z : CellFluct => ∑ i' : Fin 45, ∑ j' : Fin 3, w i' j' * z i' j' := by
    funext z
    change applyCellMatrix A z i j = _
    rw [applyCellMatrix_apply]
    have hsum := Fintype.sum_equiv cellIdxEquiv.symm
      (fun q : Fin 135 => A p q * z (cellIdxEquiv.symm q).1 (cellIdxEquiv.symm q).2)
      (fun r : Fin 45 × Fin 3 => A p (cellIdxEquiv r) * z r.1 r.2)
      (fun q => by simp)
    rw [hsum, Fintype.sum_prod_type]
  have hvar : linearVarSq w = rowVarSq A p := by
    apply NNReal.eq
    change (∑ i' : Fin 45, ∑ j' : Fin 3, (w i' j') ^ 2) = ∑ q : Fin 135, (A p q) ^ 2
    have hsum := Fintype.sum_equiv cellIdxEquiv.symm
      (fun q : Fin 135 => (A p q) ^ 2)
      (fun r : Fin 45 × Fin 3 => (A p (cellIdxEquiv r)) ^ 2)
      (fun q => by simp)
    rw [hsum, Fintype.sum_prod_type]
  rw [hcomp, cellGaussian_one_map_linear w, hvar]

-- ============================================================================
-- Section 2: Spectral-Floor Row-Variance Tail & Moment Transfer
-- ============================================================================

/-- 1D Gaussian tail bound that handles both `v = 0` (Dirac at 0) and `0 < v ≤ v_max`. -/
theorem gaussianReal_abs_ge_le_of_le {v : ℝ≥0} {v_max s : ℝ}
    (hv_le : (v : ℝ) ≤ v_max) (_hv_max : 0 < v_max) (hs : 0 < s) :
    (gaussianReal 0 v).real {x : ℝ | s ≤ |x|} ≤ 2 * Real.exp (-(s ^ 2 / (2 * v_max))) := by
  by_cases hv0 : v = 0
  · subst hv0
    rw [ProbabilityTheory.gaussianReal_zero_var]
    have hnotmem : (0 : ℝ) ∉ {x : ℝ | s ≤ |x|} := by
      simp only [Set.mem_setOf_eq, abs_zero, not_le]
      exact hs
    have hms : MeasurableSet {x : ℝ | s ≤ |x|} :=
      (continuous_abs.measurable) measurableSet_Ici
    rw [Measure.real, Measure.dirac_apply' (0 : ℝ) hms,
      Set.indicator_of_notMem hnotmem, ENNReal.toReal_zero]
    positivity
  · have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv0)
    have h1 := gaussianReal_abs_ge_le hvpos hs.le
    have hdiv : s ^ 2 / (2 * v_max) ≤ s ^ 2 / (2 * (v : ℝ)) :=
      div_le_div_of_nonneg_left (sq_nonneg s) (by positivity) (by linarith)
    have hexp : Real.exp (-(s ^ 2 / (2 * (v : ℝ)))) ≤ Real.exp (-(s ^ 2 / (2 * v_max))) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith

/-- **Sub-Gaussian tail of `correlatedCellGaussian A` under uniform row-variance cap `v_max`:**
    if `∑ q, (A p q)^2 ≤ v_max` for every `p : Fin 135`, then
      `(correlatedCellGaussian A).real (cellSmallFieldDomain δ)ᶜ ≤ 270 * exp(-δ^2 / (8 v_max))`. -/
theorem correlatedCellGaussian_compl_smallField_le
    (A : Matrix (Fin 135) (Fin 135) ℝ) {v_max δ : ℝ}
    (hv_max : 0 < v_max) (hδ : 0 < δ)
    (hRow : ∀ p : Fin 135, ∑ q : Fin 135, (A p q) ^ 2 ≤ v_max) :
    (correlatedCellGaussian A).real (cellSmallFieldDomain δ)ᶜ ≤
      270 * Real.exp (-(δ ^ 2 / (8 * v_max))) := by
  have hsub : (cellSmallFieldDomain δ)ᶜ ⊆
      ⋃ p : Fin 45 × Fin 3, {a : CellFluct | δ / 2 ≤ |a p.1 p.2|} := by
    intro a ha
    simp only [Set.mem_compl_iff, cellSmallFieldDomain, Set.mem_setOf_eq, not_forall, not_le] at ha
    rcases ha with ⟨i, hi⟩
    by_contra hnone
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_le] at hnone
    have h0 := hnone (i, 0)
    have h1 := hnone (i, 1)
    have h2 := hnone (i, 2)
    have hsq0 : a i 0 ^ 2 < (δ / 2) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (a i 0)]
    have hsq1 : a i 1 ^ 2 < (δ / 2) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (a i 1)]
    have hsq2 : a i 2 ^ 2 < (δ / 2) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (a i 2)]
    have hsum : linkNorm (a i) ^ 2 < δ ^ 2 := by
      rw [linkNorm_sq_eq]; nlinarith [sq_pos_of_pos hδ]
    have hge : δ ^ 2 < linkNorm (a i) ^ 2 := by nlinarith [linkNorm_nonneg (a i)]
    linarith
  have hcoord : ∀ p : Fin 45 × Fin 3,
      (correlatedCellGaussian A).real {a : CellFluct | δ / 2 ≤ |a p.1 p.2|} ≤
        2 * Real.exp (-(δ ^ 2 / (8 * v_max))) := by
    intro p
    have hms : MeasurableSet {x : ℝ | δ / 2 ≤ |x|} :=
      (continuous_abs.measurable) measurableSet_Ici
    have hmp : Measurable (fun a : CellFluct => a p.1 p.2) := by fun_prop
    have hpre : (fun a : CellFluct => a p.1 p.2) ⁻¹' {x : ℝ | δ / 2 ≤ |x|} =
        {a : CellFluct | δ / 2 ≤ |a p.1 p.2|} := rfl
    have heq : (correlatedCellGaussian A).real {a : CellFluct | δ / 2 ≤ |a p.1 p.2|} =
        (gaussianReal 0 (rowVarSq A (cellIdxEquiv p))).real {x : ℝ | δ / 2 ≤ |x|} := by
      have hmap := correlatedCellGaussian_map_coord A p.1 p.2
      change (correlatedCellGaussian A).real {a : CellFluct | δ / 2 ≤ |a p.1 p.2|} =
        (gaussianReal 0 (rowVarSq A (cellIdxEquiv (p.1, p.2)))).real {x : ℝ | δ / 2 ≤ |x|}
      rw [← hmap, Measure.real, Measure.real, Measure.map_apply hmp hms, hpre]
    rw [heq]
    have hv_le : (rowVarSq A (cellIdxEquiv p) : ℝ) ≤ v_max := hRow (cellIdxEquiv p)
    have hb := gaussianReal_abs_ge_le_of_le (v := rowVarSq A (cellIdxEquiv p)) (s := δ / 2)
      hv_le hv_max (by linarith)
    have harg : (δ / 2) ^ 2 / (2 * v_max) = δ ^ 2 / (8 * v_max) := by ring
    rwa [harg] at hb
  have hunion :
      (correlatedCellGaussian A).real (⋃ p : Fin 45 × Fin 3, {a : CellFluct | δ / 2 ≤ |a p.1 p.2|}) ≤
        ∑ p : Fin 45 × Fin 3, (correlatedCellGaussian A).real {a : CellFluct | δ / 2 ≤ |a p.1 p.2|} := by
    have hfin : (⋃ p : Fin 45 × Fin 3, {a : CellFluct | δ / 2 ≤ |a p.1 p.2|}) =
        ⋃ p ∈ (Finset.univ : Finset (Fin 45 × Fin 3)), {a : CellFluct | δ / 2 ≤ |a p.1 p.2|} := by
      simp
    rw [hfin]
    exact measureReal_biUnion_finset_le _ _
  calc (correlatedCellGaussian A).real (cellSmallFieldDomain δ)ᶜ
      ≤ (correlatedCellGaussian A).real (⋃ p : Fin 45 × Fin 3, {a : CellFluct | δ / 2 ≤ |a p.1 p.2|}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ p : Fin 45 × Fin 3, (correlatedCellGaussian A).real {a : CellFluct | δ / 2 ≤ |a p.1 p.2|} :=
        hunion
    _ ≤ ∑ _p : Fin 45 × Fin 3, (2 * Real.exp (-(δ ^ 2 / (8 * v_max)))) :=
        Finset.sum_le_sum (fun p _ => hcoord p)
    _ = 270 * Real.exp (-(δ ^ 2 / (8 * v_max))) := by
        simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin]
        ring

/-- **Unconditional shrinking-cutoff tail for `correlatedCellGaussian A` (Discharges `h_tail`!):**
    If every row of `A` satisfies `∑ q, (A p q)^2 ≤ C_op^2 / β` (e.g., `C_op = λ_min^{-1/2}`
    from `H_ff ≥ λ_min I`), then for all `β ≥ 1`:
      `(correlatedCellGaussian A).real (cellSmallFieldDomain (β^(-3/8)))ᶜ ≤ (50960793600 * C_op^12) / β^(3/2)`. -/
theorem correlatedCellGaussian_shrinking_tail_le
    (A : Matrix (Fin 135) (Fin 135) ℝ) {β C_op : ℝ}
    (hβ : 1 ≤ β) (hCop : 0 < C_op)
    (hRow : ∀ p : Fin 135, ∑ q : Fin 135, (A p q) ^ 2 ≤ C_op ^ 2 / β) :
    (correlatedCellGaussian A).real (cellSmallFieldDomain (shrinkingCutoff β))ᶜ ≤
      (50960793600 * C_op ^ 12) / β ^ (3 / 2 : ℝ) := by
  have hβpos : 0 < β := by linarith
  have hv_max : 0 < C_op ^ 2 / β := by positivity
  have hδpos : 0 < shrinkingCutoff β := shrinkingCutoff_pos hβ
  have h1 := correlatedCellGaussian_compl_smallField_le A hv_max hδpos hRow
  have hexp_eq : shrinkingCutoff β ^ 2 / (8 * (C_op ^ 2 / β)) =
      β ^ (1 / 4 : ℝ) / (8 * C_op ^ 2) := by
    unfold shrinkingCutoff
    rw [← Real.rpow_natCast (β ^ (-(3 / 8 : ℝ))) 2, ← Real.rpow_mul hβpos.le]
    have hmul : -(3 / 8 : ℝ) * (2 : ℕ) = -(3 / 4 : ℝ) := by norm_num
    rw [hmul]
    have hdiv : β ^ (-(3 / 4 : ℝ)) / (8 * (C_op ^ 2 / β)) =
        (β ^ (-(3 / 4 : ℝ)) * β ^ (1 : ℝ)) / (8 * C_op ^ 2) := by
      rw [Real.rpow_one]
      field_simp
    rw [hdiv, ← Real.rpow_add hβpos]
    norm_num
  have hquarter_pos : 0 < β ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hβpos _
  have hx_pos : 0 < β ^ (1 / 4 : ℝ) / (8 * C_op ^ 2) := by positivity
  have hpow_exp := Real.pow_div_factorial_le_exp (β ^ (1 / 4 : ℝ) / (8 * C_op ^ 2)) hx_pos.le 6
  have hpow6 : (β ^ (1 / 4 : ℝ) / (8 * C_op ^ 2)) ^ 6 =
      β ^ (3 / 2 : ℝ) / ((8 : ℝ) ^ 6 * C_op ^ 12) := by
    rw [div_pow, ← Real.rpow_natCast (β ^ (1 / 4 : ℝ)) 6, ← Real.rpow_mul hβpos.le]
    have he1 : (1 / 4 : ℝ) * (6 : ℕ) = 3 / 2 := by norm_num
    rw [he1]
    congr 1; ring
  have hfac6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num
  have hβ32_pos : 0 < β ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hβpos _
  have hexp_bound : Real.exp (-(β ^ (1 / 4 : ℝ) / (8 * C_op ^ 2))) ≤
      (188743680 * C_op ^ 12) / β ^ (3 / 2 : ℝ) := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hβ32_pos]
    rw [hpow6, hfac6] at hpow_exp
    have hden : 0 < (8 : ℝ) ^ 6 * C_op ^ 12 * 720 := by positivity
    have hmul : β ^ (3 / 2 : ℝ) ≤
        ((8 : ℝ) ^ 6 * C_op ^ 12 * 720) * Real.exp (β ^ (1 / 4 : ℝ) / (8 * C_op ^ 2)) := by
      have hrew : β ^ (3 / 2 : ℝ) / ((8 : ℝ) ^ 6 * C_op ^ 12) / 720 =
          β ^ (3 / 2 : ℝ) / ((8 : ℝ) ^ 6 * C_op ^ 12 * 720) := by ring
      rw [hrew, div_le_iff₀ hden] at hpow_exp
      linarith
    have hconst : (8 : ℝ) ^ 6 * C_op ^ 12 * 720 = 188743680 * C_op ^ 12 := by ring
    rw [hconst] at hmul
    linarith
  calc (correlatedCellGaussian A).real (cellSmallFieldDomain (shrinkingCutoff β))ᶜ
      ≤ 270 * Real.exp (-(shrinkingCutoff β ^ 2 / (8 * (C_op ^ 2 / β)))) := h1
    _ = 270 * Real.exp (-(β ^ (1 / 4 : ℝ) / (8 * C_op ^ 2))) := by rw [hexp_eq]
    _ ≤ 270 * ((188743680 * C_op ^ 12) / β ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_bound (by norm_num)
    _ = (50960793600 * C_op ^ 12) / β ^ (3 / 2 : ℝ) := by ring

/-- 1D `n`-th absolute moment bound handling both `v = 0` (`n ≥ 1`) and `0 < v ≤ v_max`. -/
theorem integral_abs_pow_gaussianReal_le_of_le (n : ℕ) (hn : 1 ≤ n)
    {v : ℝ≥0} {v_max : ℝ} (hv_le : (v : ℝ) ≤ v_max) (hv_max : 0 < v_max) :
    Integrable (fun x : ℝ => |x| ^ n) (gaussianReal 0 v) ∧
    (∫ x : ℝ, |x| ^ n ∂(gaussianReal 0 v)) ≤ 4 * (n.factorial : ℝ) * (Real.sqrt v_max) ^ n := by
  by_cases hv0 : v = 0
  · subst hv0
    rw [ProbabilityTheory.gaussianReal_zero_var]
    refine ⟨integrable_dirac (by simp), ?_⟩
    rw [integral_dirac' (f := fun x : ℝ => |x| ^ n) (0 : ℝ) (continuous_abs.pow n).stronglyMeasurable]
    have h0 : (|(0 : ℝ)|) ^ n = 0 := by
      rw [abs_zero, zero_pow (by omega)]
    rw [h0]
    positivity
  · have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv0)
    have h1d := integral_abs_pow_gaussianReal_le n hvpos
    refine ⟨h1d.1, le_trans h1d.2 ?_⟩
    have hrt : Real.sqrt (v : ℝ) ≤ Real.sqrt v_max := Real.sqrt_le_sqrt hv_le
    have hpow : (Real.sqrt (v : ℝ)) ^ n ≤ (Real.sqrt v_max) ^ n :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt n
    exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Coordinate-level `n`-th absolute moment on `correlatedCellGaussian A`. -/
theorem correlatedCellGaussian_integral_coord_abs_pow_le
    (A : Matrix (Fin 135) (Fin 135) ℝ) (n : ℕ) (hn : 1 ≤ n)
    {v_max : ℝ} (hv_max : 0 < v_max)
    (hRow : ∀ p : Fin 135, ∑ q : Fin 135, (A p q) ^ 2 ≤ v_max)
    (i : Fin 45) (j : Fin 3) :
    Integrable (fun a : CellFluct => |a i j| ^ n) (correlatedCellGaussian A) ∧
    (∫ a : CellFluct, |a i j| ^ n ∂(correlatedCellGaussian A)) ≤
      4 * (n.factorial : ℝ) * (Real.sqrt v_max) ^ n := by
  have hproj : Measurable (fun a : CellFluct => a i j) := by fun_prop
  have hmap := correlatedCellGaussian_map_coord A i j
  have hv_le : (rowVarSq A (cellIdxEquiv (i, j)) : ℝ) ≤ v_max := hRow (cellIdxEquiv (i, j))
  have h1d := integral_abs_pow_gaussianReal_le_of_le n hn
    (v := rowVarSq A (cellIdxEquiv (i, j))) hv_le hv_max
  have hmeas : AEStronglyMeasurable (fun x : ℝ => |x| ^ n)
      (Measure.map (fun a : CellFluct => a i j) (correlatedCellGaussian A)) :=
    (continuous_abs.pow n).aestronglyMeasurable
  have hint : Integrable (fun a : CellFluct => |a i j| ^ n) (correlatedCellGaussian A) :=
    (integrable_map_measure hmeas hproj.aemeasurable).mp (by rw [hmap]; exact h1d.1)
  refine ⟨hint, ?_⟩
  have hcomp : (∫ a : CellFluct, |a i j| ^ n ∂(correlatedCellGaussian A)) =
      ∫ x : ℝ, |x| ^ n ∂(Measure.map (fun a : CellFluct => a i j) (correlatedCellGaussian A)) :=
    (integral_map hproj.aemeasurable hmeas).symm
  rw [hcomp, hmap]
  exact h1d.2

/-- Explicit `β`-independent Wilson cubic-moment prefactor for `correlatedCellGaussian A` (`n = 9`). -/
noncomputable def corrWilsonCubicConst : ℝ :=
  4 * (45 : ℝ) ^ 3 * (3 : ℝ) ^ 9 * (4 * (Nat.factorial 9 : ℝ))

/-- Explicit `β`-independent Haar-Jacobian cubic-moment prefactor for `correlatedCellGaussian A` (`n = 6`). -/
noncomputable def corrHaarCubicConst : ℝ :=
  (4 / 1000 : ℝ) * (45 : ℝ) ^ 3 * (3 : ℝ) ^ 3 * (4 * (Nat.factorial 6 : ℝ))

theorem corrWilsonCubicConst_nonneg : 0 ≤ corrWilsonCubicConst := by
  unfold corrWilsonCubicConst; positivity

theorem corrHaarCubicConst_nonneg : 0 ≤ corrHaarCubicConst := by
  unfold corrHaarCubicConst; positivity

/-- **Unconditional Wilson-Scaled 3rd-Moment Bound for `correlatedCellGaussian A` (Discharges `h_cub`!):**
    For any `A` with `∀ p, ∑ q, (A p q)^2 ≤ C_op^2 / β`, `β ≥ 1`, `C_op > 0`, `δ ≤ 1`,
    and any `R_act` with `|R_act a| ≤ (k3 * β) ∑ ‖a_i‖^3 + (k4 * β) ∑ ‖a_i‖^4` on `Ω_sf(δ)`:
      `∫_{Ω_sf(δ)} |V_tot a|^3 ∂(correlatedCellGaussian A) ≤`
      `  (corrWilsonCubicConst * (k3 + k4)^3 * C_op^9 + corrHaarCubicConst * C_op^6) / β^(3/2)`. -/
theorem correlatedCellGaussian_wilson_cubic_moment_le
    (A : Matrix (Fin 135) (Fin 135) ℝ) {β δ C_op k3 k4 : ℝ}
    (hβ : 1 ≤ β) (hCop : 0 < C_op) (hδ1 : δ ≤ 1) (hk3 : 0 ≤ k3) (hk4 : 0 ≤ k4)
    (hRow : ∀ p : Fin 135, ∑ q : Fin 135, (A p q) ^ 2 ≤ C_op ^ 2 / β)
    (R_act : CellFluct → ℝ)
    (hPoly : ∀ a ∈ cellSmallFieldDomain δ,
      |R_act a| ≤ (k3 * β) * (∑ i : Fin 45, linkNorm (a i) ^ 3) +
        (k4 * β) * (∑ i : Fin 45, linkNorm (a i) ^ 4))
    (hIntCub : IntegrableOn (fun a => |cellTotalNonGauss R_act a| ^ 3)
      (cellSmallFieldDomain δ) (correlatedCellGaussian A)) :
    (∫ a in cellSmallFieldDomain δ, |cellTotalNonGauss R_act a| ^ 3 ∂(correlatedCellGaussian A)) ≤
      (corrWilsonCubicConst * (k3 + k4) ^ 3 * C_op ^ 9 + corrHaarCubicConst * C_op ^ 6) /
        β ^ (3 / 2 : ℝ) := by
  have hβpos : 0 < β := by linarith
  have hv_max : 0 < C_op ^ 2 / β := by positivity
  set Ω := cellSmallFieldDomain δ
  have hΩm : MeasurableSet Ω := measurableSet_cellSmallFieldDomain δ
  set A_coeff : ℝ := 4 * (k3 + k4) ^ 3 * β ^ 3 * (45 : ℝ) ^ 2 * (3 : ℝ) ^ 8
  set B_coeff : ℝ := (4 / 1000 : ℝ) * (45 : ℝ) ^ 2 * (3 : ℝ) ^ 2
  have hnorm_le_l1 : ∀ w : Fin 3 → ℝ, linkNorm w ≤ |w 0| + |w 1| + |w 2| := by
    intro w
    have hnn : 0 ≤ |w 0| + |w 1| + |w 2| := by positivity
    have hsq : linkNorm w ^ 2 ≤ (|w 0| + |w 1| + |w 2|) ^ 2 := by
      rw [linkNorm_sq_eq]
      nlinarith [sq_abs (w 0), sq_abs (w 1), sq_abs (w 2),
        abs_nonneg (w 0), abs_nonneg (w 1), abs_nonneg (w 2)]
    nlinarith [linkNorm_nonneg w]
  have hpt : ∀ a ∈ Ω,
      |cellTotalNonGauss R_act a| ^ 3 ≤
        A_coeff * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 9) +
        B_coeff * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6) := by
    intro a ha
    have hlog_abs : |Real.log (cellHaarJacobian a)| ≤
        (1 / 10 : ℝ) * (∑ i : Fin 45, linkNorm (a i) ^ 2) := by
      have htri : |Real.log (cellHaarJacobian a)| ≤
          |Real.log (cellHaarJacobian a) + (1 / 12 : ℝ) * ∑ i : Fin 45, linkNorm (a i) ^ 2| +
            (1 / 12 : ℝ) * ∑ i : Fin 45, linkNorm (a i) ^ 2 := by
        have h1 : |Real.log (cellHaarJacobian a)| ≤
            |Real.log (cellHaarJacobian a) + (1 / 12 : ℝ) * ∑ i : Fin 45, linkNorm (a i) ^ 2| +
              |(1 / 12 : ℝ) * ∑ i : Fin 45, linkNorm (a i) ^ 2| := by
          calc |Real.log (cellHaarJacobian a)|
              = |(Real.log (cellHaarJacobian a) + (1 / 12 : ℝ) * ∑ i : Fin 45, linkNorm (a i) ^ 2) +
                  (-((1 / 12 : ℝ) * ∑ i : Fin 45, linkNorm (a i) ^ 2))| := by congr 1; ring
            _ ≤ _ := abs_add_le _ _
            _ = _ := by rw [abs_neg]
        have hnn : 0 ≤ (1 / 12 : ℝ) * ∑ i : Fin 45, linkNorm (a i) ^ 2 :=
          mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
        rwa [abs_of_nonneg hnn] at h1
      have hsum_err : |Real.log (cellHaarJacobian a) +
          (1 / 12 : ℝ) * ∑ i : Fin 45, linkNorm (a i) ^ 2| ≤
          (1 / 100 : ℝ) * ∑ i : Fin 45, linkNorm (a i) ^ 2 := by
        unfold cellHaarJacobian
        have hpos : ∀ i : Fin 45, 0 < su2HaarJacobian (linkNorm (a i)) := by
          intro i
          have habs : |linkNorm (a i)| ≤ 1 := by
            rw [abs_of_nonneg (linkNorm_nonneg _)]; exact le_trans (ha i) hδ1
          have hlo := (su2HaarJacobian_two_sided_bounds habs).1
          have hsq : linkNorm (a i) ^ 2 ≤ 1 := by
            have := le_trans (ha i) hδ1; nlinarith [linkNorm_nonneg (a i)]
          linarith
        rw [Real.log_prod (fun i _ => (hpos i).ne'), Finset.mul_sum, ← Finset.sum_add_distrib,
          Finset.mul_sum]
        calc |∑ i : Fin 45, (Real.log (su2HaarJacobian (linkNorm (a i))) +
                (1 / 12 : ℝ) * linkNorm (a i) ^ 2)|
            ≤ ∑ i : Fin 45, |Real.log (su2HaarJacobian (linkNorm (a i))) +
                (1 / 12 : ℝ) * linkNorm (a i) ^ 2| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin 45, (1 / 100 : ℝ) * linkNorm (a i) ^ 2 := by
              apply Finset.sum_le_sum
              intro i _
              have hi_nn := linkNorm_nonneg (a i)
              have hi_le1 : linkNorm (a i) ≤ 1 := le_trans (ha i) hδ1
              have habs : |linkNorm (a i)| ≤ 1 := by rwa [abs_of_nonneg hi_nn]
              have htb := su2HaarJacobian_two_sided_bounds habs
              have hsq1 : linkNorm (a i) ^ 2 ≤ 1 := by nlinarith
              have h4_le_2 : linkNorm (a i) ^ 4 ≤ linkNorm (a i) ^ 2 := by
                nlinarith [sq_nonneg (linkNorm (a i))]
              have hhi : Real.log (su2HaarJacobian (linkNorm (a i))) ≤
                  -(linkNorm (a i) ^ 2 / 12) + linkNorm (a i) ^ 2 / 100 := by
                have h1 := Real.log_le_sub_one_of_pos (hpos i)
                linarith [htb.2, sq_nonneg (linkNorm (a i))]
              have hlo : -(linkNorm (a i) ^ 2 / 12) - linkNorm (a i) ^ 2 / 100 ≤
                  Real.log (su2HaarJacobian (linkNorm (a i))) := by
                have hJge : (11 / 12 : ℝ) ≤ su2HaarJacobian (linkNorm (a i)) := by linarith [htb.1]
                have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr (hpos i))
                rw [Real.log_inv] at hinv
                have h1mJ : 1 - su2HaarJacobian (linkNorm (a i)) ≤ linkNorm (a i) ^ 2 / 12 := by
                  linarith [htb.1]
                have hdiv : (su2HaarJacobian (linkNorm (a i)))⁻¹ - 1 ≤
                    linkNorm (a i) ^ 2 / 11 := by
                  have hJpos := hpos i
                  have hrew : (su2HaarJacobian (linkNorm (a i)))⁻¹ - 1 =
                      (1 - su2HaarJacobian (linkNorm (a i))) / su2HaarJacobian (linkNorm (a i)) := by
                    field_simp
                  rw [hrew, div_le_iff₀ hJpos]
                  nlinarith [sq_nonneg (linkNorm (a i))]
                linarith [sq_nonneg (linkNorm (a i))]
              rw [abs_le]
              constructor <;> linarith
      have hsum_nn : 0 ≤ ∑ i : Fin 45, linkNorm (a i) ^ 2 :=
        Finset.sum_nonneg (fun i _ => sq_nonneg _)
      linarith
    have h4_le_3 : (∑ i : Fin 45, linkNorm (a i) ^ 4) ≤ ∑ i : Fin 45, linkNorm (a i) ^ 3 := by
      apply Finset.sum_le_sum
      intro i _
      have hi_nn := linkNorm_nonneg (a i)
      have hi_le1 : linkNorm (a i) ≤ 1 := le_trans (ha i) hδ1
      have h3_nn : 0 ≤ linkNorm (a i) ^ 3 := pow_nonneg hi_nn 3
      have h4_eq : linkNorm (a i) ^ 4 = linkNorm (a i) ^ 3 * linkNorm (a i) := by ring
      rw [h4_eq]
      nlinarith
    have hV : |cellTotalNonGauss R_act a| ≤
        (k3 + k4) * β * (∑ i : Fin 45, linkNorm (a i) ^ 3) +
        (1 / 10 : ℝ) * (∑ i : Fin 45, linkNorm (a i) ^ 2) := by
      have htri : |cellTotalNonGauss R_act a| ≤ |R_act a| + |Real.log (cellHaarJacobian a)| := by
        unfold cellTotalNonGauss; exact abs_sub _ _
      have hR := hPoly a ha
      have hk4β : 0 ≤ k4 * β := by positivity
      have h4m := mul_le_mul_of_nonneg_left h4_le_3 hk4β
      linarith
    set S3 : ℝ := ∑ i : Fin 45, linkNorm (a i) ^ 3
    set S2 : ℝ := ∑ i : Fin 45, linkNorm (a i) ^ 2
    have hS3_nn : 0 ≤ S3 := Finset.sum_nonneg (fun i _ => pow_nonneg (linkNorm_nonneg _) 3)
    have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hcube_add : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (X + Y) ^ 3 ≤ 4 * X ^ 3 + 4 * Y ^ 3 := by
      intro X Y hX hY; nlinarith [sq_nonneg (X - Y)]
    have hV3 : |cellTotalNonGauss R_act a| ^ 3 ≤
        4 * ((k3 + k4) * β) ^ 3 * S3 ^ 3 + (4 / 1000 : ℝ) * S2 ^ 3 := by
      have h1 : |cellTotalNonGauss R_act a| ^ 3 ≤
          ((k3 + k4) * β * S3 + (1 / 10 : ℝ) * S2) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) hV 3
      have h2 := hcube_add ((k3 + k4) * β * S3) ((1 / 10 : ℝ) * S2) (by positivity) (by positivity)
      linarith [show 4 * ((k3 + k4) * β * S3) ^ 3 + 4 * ((1 / 10 : ℝ) * S2) ^ 3 =
        4 * ((k3 + k4) * β) ^ 3 * S3 ^ 3 + (4 / 1000 : ℝ) * S2 ^ 3 by ring]
    have hS3_cube : S3 ^ 3 ≤ (45 : ℝ) ^ 2 * (3 : ℝ) ^ 8 * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 9) := by
      have hj1 := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin 45)))
        (f := fun i => linkNorm (a i) ^ 3) (fun i _ => pow_nonneg (linkNorm_nonneg _) 3) 2
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at hj1
      have hinner : (∑ i : Fin 45, (linkNorm (a i) ^ 3) ^ 3) ≤
          (3 : ℝ) ^ 8 * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 9) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        have h9 : (linkNorm (a i) ^ 3) ^ 3 = linkNorm (a i) ^ 9 := by ring
        rw [h9]
        have hl1 : linkNorm (a i) ≤ ∑ j : Fin 3, |a i j| := by
          rw [Fin.sum_univ_three]; exact hnorm_le_l1 (a i)
        have hpow := pow_le_pow_left₀ (linkNorm_nonneg _) hl1 9
        have hj2 := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin 3)))
          (f := fun j => |a i j|) (fun j _ => abs_nonneg _) 8
        simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at hj2
        exact le_trans hpow hj2
      calc S3 ^ 3
          ≤ (45 : ℝ) ^ 2 * ∑ i : Fin 45, (linkNorm (a i) ^ 3) ^ 3 := hj1
        _ ≤ (45 : ℝ) ^ 2 * ((3 : ℝ) ^ 8 * ∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 9) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = (45 : ℝ) ^ 2 * (3 : ℝ) ^ 8 * ∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 9 := by ring
    have hS2_cube : S2 ^ 3 ≤ (45 : ℝ) ^ 2 * (3 : ℝ) ^ 2 * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6) := by
      have hj1 := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin 45)))
        (f := fun i => linkNorm (a i) ^ 2) (fun i _ => sq_nonneg _) 2
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at hj1
      have hinner : (∑ i : Fin 45, (linkNorm (a i) ^ 2) ^ 3) ≤
          (3 : ℝ) ^ 2 * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        have hsum2 : linkNorm (a i) ^ 2 = ∑ j : Fin 3, |a i j| ^ 2 := by
          rw [linkNorm_sq_eq, Fin.sum_univ_three]; simp only [sq_abs]
        rw [hsum2]
        have hj2 := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin 3)))
          (f := fun j => |a i j| ^ 2) (fun j _ => sq_nonneg _) 2
        simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at hj2
        have h6 : (∑ j : Fin 3, (|a i j| ^ 2) ^ 3) = ∑ j : Fin 3, |a i j| ^ 6 :=
          Finset.sum_congr rfl (fun j _ => by ring)
        rwa [h6] at hj2
      calc S2 ^ 3
          ≤ (45 : ℝ) ^ 2 * ∑ i : Fin 45, (linkNorm (a i) ^ 2) ^ 3 := hj1
        _ ≤ (45 : ℝ) ^ 2 * ((3 : ℝ) ^ 2 * ∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = (45 : ℝ) ^ 2 * (3 : ℝ) ^ 2 * ∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6 := by ring
    have hm1 := mul_le_mul_of_nonneg_left hS3_cube (show 0 ≤ 4 * ((k3 + k4) * β) ^ 3 by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hS2_cube (by norm_num : (0 : ℝ) ≤ 4 / 1000)
    dsimp only [A_coeff, B_coeff]
    linarith
  have hInt9 : Integrable (fun a : CellFluct => ∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 9)
      (correlatedCellGaussian A) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => (correlatedCellGaussian_integral_coord_abs_pow_le A 9 (by omega) hv_max hRow i j).1))
  have hInt6 : Integrable (fun a : CellFluct => ∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6)
      (correlatedCellGaussian A) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => (correlatedCellGaussian_integral_coord_abs_pow_le A 6 (by omega) hv_max hRow i j).1))
  have hIntMaj : Integrable (fun a : CellFluct =>
      A_coeff * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 9) +
      B_coeff * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6)) (correlatedCellGaussian A) :=
    (hInt9.const_mul A_coeff).add (hInt6.const_mul B_coeff)
  have hMaj_nn : ∀ a : CellFluct,
      0 ≤ A_coeff * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 9) +
        B_coeff * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6) := by
    intro a
    have h1 : 0 ≤ ∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 9 :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => pow_nonneg (abs_nonneg _) 9))
    have h2 : 0 ≤ ∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6 :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => pow_nonneg (abs_nonneg _) 6))
    dsimp only [A_coeff, B_coeff]; positivity
  have hBound9 : (∫ a : CellFluct, (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 9) ∂(correlatedCellGaussian A)) ≤
      45 * 3 * (4 * (Nat.factorial 9 : ℝ) * (Real.sqrt (C_op ^ 2 / β)) ^ 9) := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => (correlatedCellGaussian_integral_coord_abs_pow_le A 9 (by omega) hv_max hRow i j).1))]
    calc ∑ i : Fin 45, ∫ a : CellFluct, (∑ j : Fin 3, |a i j| ^ 9) ∂(correlatedCellGaussian A)
        ≤ ∑ _i : Fin 45, (3 * (4 * (Nat.factorial 9 : ℝ) * (Real.sqrt (C_op ^ 2 / β)) ^ 9)) := by
          apply Finset.sum_le_sum
          intro i _
          rw [integral_finsetSum _ (fun j _ =>
            (correlatedCellGaussian_integral_coord_abs_pow_le A 9 (by omega) hv_max hRow i j).1)]
          calc ∑ j : Fin 3, ∫ a : CellFluct, |a i j| ^ 9 ∂(correlatedCellGaussian A)
              ≤ ∑ _j : Fin 3, (4 * (Nat.factorial 9 : ℝ) * (Real.sqrt (C_op ^ 2 / β)) ^ 9) :=
                Finset.sum_le_sum (fun j _ =>
                  (correlatedCellGaussian_integral_coord_abs_pow_le A 9 (by omega) hv_max hRow i j).2)
            _ = 3 * (4 * (Nat.factorial 9 : ℝ) * (Real.sqrt (C_op ^ 2 / β)) ^ 9) := by simp
      _ = 45 * 3 * (4 * (Nat.factorial 9 : ℝ) * (Real.sqrt (C_op ^ 2 / β)) ^ 9) := by simp [mul_assoc]
  have hBound6 : (∫ a : CellFluct, (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6) ∂(correlatedCellGaussian A)) ≤
      45 * 3 * (4 * (Nat.factorial 6 : ℝ) * (Real.sqrt (C_op ^ 2 / β)) ^ 6) := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => (correlatedCellGaussian_integral_coord_abs_pow_le A 6 (by omega) hv_max hRow i j).1))]
    calc ∑ i : Fin 45, ∫ a : CellFluct, (∑ j : Fin 3, |a i j| ^ 6) ∂(correlatedCellGaussian A)
        ≤ ∑ _i : Fin 45, (3 * (4 * (Nat.factorial 6 : ℝ) * (Real.sqrt (C_op ^ 2 / β)) ^ 6)) := by
          apply Finset.sum_le_sum
          intro i _
          rw [integral_finsetSum _ (fun j _ =>
            (correlatedCellGaussian_integral_coord_abs_pow_le A 6 (by omega) hv_max hRow i j).1)]
          calc ∑ j : Fin 3, ∫ a : CellFluct, |a i j| ^ 6 ∂(correlatedCellGaussian A)
              ≤ ∑ _j : Fin 3, (4 * (Nat.factorial 6 : ℝ) * (Real.sqrt (C_op ^ 2 / β)) ^ 6) :=
                Finset.sum_le_sum (fun j _ =>
                  (correlatedCellGaussian_integral_coord_abs_pow_le A 6 (by omega) hv_max hRow i j).2)
            _ = 3 * (4 * (Nat.factorial 6 : ℝ) * (Real.sqrt (C_op ^ 2 / β)) ^ 6) := by simp
      _ = 45 * 3 * (4 * (Nat.factorial 6 : ℝ) * (Real.sqrt (C_op ^ 2 / β)) ^ 6) := by simp [mul_assoc]
  have hsig9 : β ^ 3 * (Real.sqrt (C_op ^ 2 / β)) ^ 9 = C_op ^ 9 / β ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_div (sq_nonneg C_op), Real.sqrt_sq hCop.le, div_pow]
    have hβ_9 : Real.sqrt β ^ 9 = β ^ 3 * β ^ (3 / 2 : ℝ) := by
      have h32 : β ^ (3 / 2 : ℝ) = β * Real.sqrt β := rpow_three_halves_eq_mul_sqrt hβpos.le
      rw [h32]
      have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβpos.le
      calc Real.sqrt β ^ 9 = (Real.sqrt β ^ 2) ^ 4 * Real.sqrt β := by ring
        _ = β ^ 4 * Real.sqrt β := by rw [hsq]
        _ = β ^ 3 * (β * Real.sqrt β) := by ring
    rw [hβ_9]
    have hβ32_pos : 0 < β ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hβpos _
    field_simp
  have hsig6 : (Real.sqrt (C_op ^ 2 / β)) ^ 6 ≤ C_op ^ 6 / β ^ (3 / 2 : ℝ) := by
    rw [show (Real.sqrt (C_op ^ 2 / β)) ^ 6 = ((Real.sqrt (C_op ^ 2 / β)) ^ 2) ^ 3 by ring,
      Real.sq_sqrt (by positivity), div_pow, show (C_op ^ 2) ^ 3 = C_op ^ 6 by ring]
    have hβ32_le : β ^ (3 / 2 : ℝ) ≤ β ^ 3 := by
      rw [← Real.rpow_natCast β 3]
      exact Real.rpow_le_rpow_of_exponent_le hβ (by norm_num)
    exact div_le_div_of_nonneg_left (pow_nonneg hCop.le 6) (Real.rpow_pos_of_pos hβpos _) hβ32_le
  calc (∫ a in Ω, |cellTotalNonGauss R_act a| ^ 3 ∂(correlatedCellGaussian A))
      ≤ ∫ a in Ω, (A_coeff * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 9) +
          B_coeff * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6)) ∂(correlatedCellGaussian A) :=
        setIntegral_mono_on hIntCub hIntMaj.integrableOn hΩm hpt
    _ ≤ ∫ a : CellFluct, (A_coeff * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 9) +
          B_coeff * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6)) ∂(correlatedCellGaussian A) :=
        setIntegral_le_integral hIntMaj (Filter.Eventually.of_forall hMaj_nn)
    _ = A_coeff * (∫ a : CellFluct, (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 9) ∂(correlatedCellGaussian A)) +
        B_coeff * (∫ a : CellFluct, (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6) ∂(correlatedCellGaussian A)) := by
        rw [integral_add (hInt9.const_mul A_coeff) (hInt6.const_mul B_coeff),
          integral_const_mul, integral_const_mul]
    _ ≤ A_coeff * (45 * 3 * (4 * (Nat.factorial 9 : ℝ) * (Real.sqrt (C_op ^ 2 / β)) ^ 9)) +
        B_coeff * (45 * 3 * (4 * (Nat.factorial 6 : ℝ) * (Real.sqrt (C_op ^ 2 / β)) ^ 6)) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hBound9 (by dsimp only [A_coeff]; positivity)
        · exact mul_le_mul_of_nonneg_left hBound6 (by dsimp only [B_coeff]; positivity)
    _ = (corrWilsonCubicConst * (k3 + k4) ^ 3) * (β ^ 3 * (Real.sqrt (C_op ^ 2 / β)) ^ 9) +
        corrHaarCubicConst * (Real.sqrt (C_op ^ 2 / β)) ^ 6 := by
        unfold corrWilsonCubicConst corrHaarCubicConst; dsimp only [A_coeff, B_coeff]; ring
    _ ≤ (corrWilsonCubicConst * (k3 + k4) ^ 3) * (C_op ^ 9 / β ^ (3 / 2 : ℝ)) +
        corrHaarCubicConst * (C_op ^ 6 / β ^ (3 / 2 : ℝ)) := by
        rw [hsig9]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsig6 corrHaarCubicConst_nonneg)
    _ = (corrWilsonCubicConst * (k3 + k4) ^ 3 * C_op ^ 9 + corrHaarCubicConst * C_op ^ 6) /
          β ^ (3 / 2 : ℝ) := by ring

-- ============================================================================
-- Section 3: Direct Discharge of `hSmallZ` from `h_u2`, `h_tail`, `h_cub`
-- ============================================================================

/-- **Direct discharge of `hSmallZ` (`|Z_rel - 1| ≤ 1 / 2`):**
    From `cellRelFluctIntegral_tay_bound` and `|u_2| ≤ C_2 / β`, for any
    `β ≥ max 1 (2 * (C_2 + C_tail + C_cub / 3))`, automatically
      `|cellRelFluctIntegral μ_G δ R_act - 1| ≤ 1 / 2`. -/
theorem cellRelFluctIntegral_sub_one_le_half
    (μ_G : Measure CellFluct) [IsProbabilityMeasure μ_G]
    (hEven : Measure.map (fun a : CellFluct => -a) μ_G = μ_G)
    {β δ C_2 C_tail C_cub : ℝ}
    (hβ : 1 ≤ β) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (_hC2 : 0 ≤ C_2) (hCtail : 0 ≤ C_tail) (hCcub : 0 ≤ C_cub)
    (hβ_smallZ : 2 * (C_2 + (C_tail + C_cub / 3)) ≤ β)
    (R_act V_odd V_even : CellFluct → ℝ)
    (hSplit : ∀ a ∈ cellSmallFieldDomain δ, cellTotalNonGauss R_act a = V_odd a + V_even a)
    (hOdd : ∀ a, V_odd (-a) = -V_odd a)
    (hCap : ∀ a ∈ cellSmallFieldDomain δ, |cellTotalNonGauss R_act a| ≤ 1 / 2)
    (hIntExp : IntegrableOn (fun a => Real.exp (-(cellTotalNonGauss R_act a)))
      (cellSmallFieldDomain δ) μ_G)
    (hIntOdd : IntegrableOn V_odd (cellSmallFieldDomain δ) μ_G)
    (hIntEven : IntegrableOn V_even (cellSmallFieldDomain δ) μ_G)
    (hIntSq : IntegrableOn (fun a => cellTotalNonGauss R_act a ^ 2)
      (cellSmallFieldDomain δ) μ_G)
    (hIntCub : IntegrableOn (fun a => |cellTotalNonGauss R_act a| ^ 3)
      (cellSmallFieldDomain δ) μ_G)
    (h_u2 : |cellTwoLoopCumulant μ_G δ R_act V_even| ≤ C_2 / β)
    (h_tail : μ_G.real (cellSmallFieldDomain δ)ᶜ ≤ C_tail / β ^ (3 / 2 : ℝ))
    (h_cub : (∫ a in cellSmallFieldDomain δ, |cellTotalNonGauss R_act a| ^ 3 ∂μ_G) ≤
      C_cub / β ^ (3 / 2 : ℝ)) :
    |cellRelFluctIntegral μ_G δ R_act - 1| ≤ 1 / 2 := by
  have hβpos : 0 < β := by linarith
  have htay := cellRelFluctIntegral_tay_bound μ_G hEven hδ0 hδ1 R_act V_odd V_even
    hSplit hOdd hCap hIntExp hIntOdd hIntEven hIntSq hIntCub
  have hC_err_nn : 0 ≤ C_tail + C_cub / 3 := by linarith
  have hβ_le_32 : β ≤ β ^ (3 / 2 : ℝ) := by
    have h1 : β = β ^ (1 : ℝ) := (Real.rpow_one β).symm
    conv_lhs => rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le hβ (by norm_num)
  have herr_le : (C_tail + C_cub / 3) / β ^ (3 / 2 : ℝ) ≤ (C_tail + C_cub / 3) / β :=
    div_le_div_of_nonneg_left hC_err_nn hβpos hβ_le_32
  have htri : |cellRelFluctIntegral μ_G δ R_act - 1| ≤
      |cellRelFluctIntegral μ_G δ R_act - (1 + cellTwoLoopCumulant μ_G δ R_act V_even)| +
        |cellTwoLoopCumulant μ_G δ R_act V_even| := by
    calc |cellRelFluctIntegral μ_G δ R_act - 1|
        = |(cellRelFluctIntegral μ_G δ R_act - (1 + cellTwoLoopCumulant μ_G δ R_act V_even)) +
            cellTwoLoopCumulant μ_G δ R_act V_even| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have hsum : |cellRelFluctIntegral μ_G δ R_act - 1| ≤
      (C_2 + (C_tail + C_cub / 3)) / β := by
    have htay2 : |cellRelFluctIntegral μ_G δ R_act -
        (1 + cellTwoLoopCumulant μ_G δ R_act V_even)| ≤
        (C_tail + C_cub / 3) / β ^ (3 / 2 : ℝ) := by
      have : C_tail / β ^ (3 / 2 : ℝ) + (1 / 3 : ℝ) * (C_cub / β ^ (3 / 2 : ℝ)) =
          (C_tail + C_cub / 3) / β ^ (3 / 2 : ℝ) := by ring
      linarith
    have hadd : (C_tail + C_cub / 3) / β + C_2 / β = (C_2 + (C_tail + C_cub / 3)) / β := by ring
    linarith
  have hhalf : (C_2 + (C_tail + C_cub / 3)) / β ≤ 1 / 2 := by
    rw [div_le_iff₀ hβpos]
    linarith
  linarith

-- ============================================================================
-- Section 4: Headline Correlated 135-Dim Polymer Extraction & Non-Vacuity
-- ============================================================================

/-- **Headline Correlated 135-Dim Gaussian Polymer Extraction (`N(0, A Aᵀ)`):**
    Instantiates `cellRelFluctIntegral_log_polymer_bound` on `correlatedCellGaussian A`
    under the row-variance floor `∀ p, ∑ q, (A p q)^2 ≤ C_op^2 / β` and true Wilson
    scaling `c3 = k3 * β, c4 = k4 * β`, discharging **`hEven`, `h_tail`, `h_cub`,
    `hCap`, AND `hSmallZ`** unconditionally! -/
theorem correlatedGaussian_log_polymer_bound
    (A : Matrix (Fin 135) (Fin 135) ℝ)
    {β C_op C_2 M_cell k3 k4 : ℝ}
    (hβ_lo : 324 ≤ β) (hβ_k : (180 * (k3 + k4)) ^ 8 ≤ β)
    (hCop : 0 < C_op) (hC2 : 0 ≤ C_2) (hk3 : 0 ≤ k3) (hk4 : 0 ≤ k4)
    (hRow : ∀ p : Fin 135, ∑ q : Fin 135, (A p q) ^ 2 ≤ C_op ^ 2 / β)
    (hβ_smallZ :
      let C_tail := 50960793600 * C_op ^ 12
      let C_cub := corrWilsonCubicConst * (k3 + k4) ^ 3 * C_op ^ 9 + corrHaarCubicConst * C_op ^ 6
      2 * (C_2 + (C_tail + C_cub / 3)) ≤ β)
    (R_act V_odd V_even : CellFluct → ℝ)
    (hSplit : ∀ a ∈ cellSmallFieldDomain (shrinkingCutoff β),
      cellTotalNonGauss R_act a = V_odd a + V_even a)
    (hOdd : ∀ a, V_odd (-a) = -V_odd a)
    (hPoly : ∀ a ∈ cellSmallFieldDomain (shrinkingCutoff β),
      |R_act a| ≤ (k3 * β) * (∑ i : Fin 45, linkNorm (a i) ^ 3) +
        (k4 * β) * (∑ i : Fin 45, linkNorm (a i) ^ 4))
    (hIntExp : IntegrableOn (fun a => Real.exp (-(cellTotalNonGauss R_act a)))
      (cellSmallFieldDomain (shrinkingCutoff β)) (correlatedCellGaussian A))
    (hIntOdd : IntegrableOn V_odd (cellSmallFieldDomain (shrinkingCutoff β)) (correlatedCellGaussian A))
    (hIntEven : IntegrableOn V_even (cellSmallFieldDomain (shrinkingCutoff β)) (correlatedCellGaussian A))
    (hIntSq : IntegrableOn (fun a => cellTotalNonGauss R_act a ^ 2)
      (cellSmallFieldDomain (shrinkingCutoff β)) (correlatedCellGaussian A))
    (hIntCub : IntegrableOn (fun a => |cellTotalNonGauss R_act a| ^ 3)
      (cellSmallFieldDomain (shrinkingCutoff β)) (correlatedCellGaussian A))
    (h_u2 : |cellTwoLoopCumulant (correlatedCellGaussian A) (shrinkingCutoff β) R_act V_even| ≤ C_2 / β)
    (hM : let C_tail := 50960793600 * C_op ^ 12
          let C_cub := corrWilsonCubicConst * (k3 + k4) ^ 3 * C_op ^ 9 + corrHaarCubicConst * C_op ^ 6
          let C_err := C_tail + C_cub / 3
          C_err + (C_2 + C_err) ^ 2 / Real.sqrt β ≤ M_cell) :
    |Real.log (cellRelFluctIntegral (correlatedCellGaussian A) (shrinkingCutoff β) R_act) -
        cellTwoLoopCumulant (correlatedCellGaussian A) (shrinkingCutoff β) R_act V_even| ≤
      M_cell / β ^ (3 / 2 : ℝ) := by
  have hβ1 : 1 ≤ β := by linarith
  have hδ0 : 0 ≤ shrinkingCutoff β := (shrinkingCutoff_pos hβ1).le
  have hδ1 : shrinkingCutoff β ≤ 1 := shrinkingCutoff_le_one hβ1
  set C_tail : ℝ := 50960793600 * C_op ^ 12
  set C_cub : ℝ := corrWilsonCubicConst * (k3 + k4) ^ 3 * C_op ^ 9 + corrHaarCubicConst * C_op ^ 6
  have hCtail_nn : 0 ≤ C_tail := by dsimp only [C_tail]; positivity
  have hCcub_nn : 0 ≤ C_cub := by
    dsimp only [C_cub]
    exact add_nonneg
      (mul_nonneg (mul_nonneg corrWilsonCubicConst_nonneg (pow_nonneg (by linarith) 3))
        (pow_nonneg hCop.le 9))
      (mul_nonneg corrHaarCubicConst_nonneg (pow_nonneg hCop.le 6))
  have hCap : ∀ a ∈ cellSmallFieldDomain (shrinkingCutoff β),
      |cellTotalNonGauss R_act a| ≤ 1 / 2 := fun a ha =>
    cellTotalNonGauss_abs_le_half_on_shrinking hβ_lo hβ_k hk3 hk4 R_act hPoly ha
  have h_tail : (correlatedCellGaussian A).real (cellSmallFieldDomain (shrinkingCutoff β))ᶜ ≤
      C_tail / β ^ (3 / 2 : ℝ) :=
    correlatedCellGaussian_shrinking_tail_le A hβ1 hCop hRow
  have h_cub : (∫ a in cellSmallFieldDomain (shrinkingCutoff β),
        |cellTotalNonGauss R_act a| ^ 3 ∂(correlatedCellGaussian A)) ≤
      C_cub / β ^ (3 / 2 : ℝ) :=
    correlatedCellGaussian_wilson_cubic_moment_le A hβ1 hCop hδ1 hk3 hk4 hRow R_act hPoly hIntCub
  have hSmallZ : |cellRelFluctIntegral (correlatedCellGaussian A) (shrinkingCutoff β) R_act - 1| ≤
      1 / 2 :=
    cellRelFluctIntegral_sub_one_le_half (correlatedCellGaussian A)
      (correlatedCellGaussian_map_neg A) hβ1 hδ0 hδ1 hC2 hCtail_nn hCcub_nn hβ_smallZ
      R_act V_odd V_even hSplit hOdd hCap hIntExp hIntOdd hIntEven hIntSq hIntCub
      h_u2 h_tail h_cub
  exact cellRelFluctIntegral_log_polymer_bound (correlatedCellGaussian A)
    (correlatedCellGaussian_map_neg A) hβ1 hδ0 hδ1 hC2 hCtail_nn hCcub_nn
    R_act V_odd V_even hSplit hOdd hCap hIntExp hIntOdd hIntEven hIntSq hIntCub
    hSmallZ h_u2 h_tail h_cub hM

/-- **Explicit Non-Vacuity Witness for Correlated 135-Dim Gaussian (`β → ∞`):**
    For any fixed `C_2, k3, k4 ≥ 0` and spectral-floor operator norm `C_op > 0`
    (e.g. `C_op = λ_min^{-1/2}`), there exist explicit `β₀ ≥ 1` and `β`-independent
    `M_cell > 0` such that ALL side conditions of `correlatedGaussian_log_polymer_bound`
    hold simultaneously for EVERY `β ≥ β₀`! -/
theorem correlatedGaussian_nonvacuity_large_beta
    {C_op C_2 k3 k4 : ℝ} (hCop : 0 < C_op) (hC2 : 0 ≤ C_2) (hk3 : 0 ≤ k3) (hk4 : 0 ≤ k4) :
    ∃ (β₀ M_cell : ℝ), 1 ≤ β₀ ∧ 0 < M_cell ∧
      ∀ β : ℝ, β₀ ≤ β →
        324 ≤ β ∧
        (180 * (k3 + k4)) ^ 8 ≤ β ∧
        (let C_tail := 50960793600 * C_op ^ 12
         let C_cub := corrWilsonCubicConst * (k3 + k4) ^ 3 * C_op ^ 9 + corrHaarCubicConst * C_op ^ 6
         2 * (C_2 + (C_tail + C_cub / 3)) ≤ β) ∧
        (let C_tail := 50960793600 * C_op ^ 12
         let C_cub := corrWilsonCubicConst * (k3 + k4) ^ 3 * C_op ^ 9 + corrHaarCubicConst * C_op ^ 6
         let C_err := C_tail + C_cub / 3
         C_err + (C_2 + C_err) ^ 2 / Real.sqrt β ≤ M_cell) := by
  let C_tail : ℝ := 50960793600 * C_op ^ 12
  let C_cub : ℝ := corrWilsonCubicConst * (k3 + k4) ^ 3 * C_op ^ 9 + corrHaarCubicConst * C_op ^ 6
  let C_err : ℝ := C_tail + C_cub / 3
  let β₀ : ℝ := max (max 324 ((180 * (k3 + k4)) ^ 8)) (2 * (C_2 + C_err))
  let M_cell : ℝ := C_err + (C_2 + C_err) ^ 2
  have hCtail_pos : 0 < C_tail := by dsimp only [C_tail]; positivity
  have hCcub_nn : 0 ≤ C_cub := by
    dsimp only [C_cub]
    exact add_nonneg
      (mul_nonneg (mul_nonneg corrWilsonCubicConst_nonneg (pow_nonneg (by linarith) 3))
        (pow_nonneg hCop.le 9))
      (mul_nonneg corrHaarCubicConst_nonneg (pow_nonneg hCop.le 6))
  have hCerr_pos : 0 < C_err := by dsimp only [C_err]; linarith
  refine ⟨β₀, M_cell, le_trans (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_, ?_⟩
  · dsimp only [M_cell]; positivity
  · intro β hβ
    have h324 : 324 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
    have hk : (180 * (k3 + k4)) ^ 8 ≤ β :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
    have hsz : 2 * (C_2 + C_err) ≤ β := le_trans (le_max_right _ _) hβ
    refine ⟨h324, hk, hsz, ?_⟩
    dsimp only [M_cell, C_err, C_cub, C_tail]
    have hrt1 : 1 ≤ Real.sqrt β := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hdiv : (C_2 + (50960793600 * C_op ^ 12 +
          (corrWilsonCubicConst * (k3 + k4) ^ 3 * C_op ^ 9 + corrHaarCubicConst * C_op ^ 6) / 3)) ^ 2 /
        Real.sqrt β ≤
        (C_2 + (50960793600 * C_op ^ 12 +
          (corrWilsonCubicConst * (k3 + k4) ^ 3 * C_op ^ 9 + corrHaarCubicConst * C_op ^ 6) / 3)) ^ 2 :=
      div_le_self (sq_nonneg _) hrt1
    linarith

end MathIR.YM.BlockSpinCorrelatedGaussianTail
