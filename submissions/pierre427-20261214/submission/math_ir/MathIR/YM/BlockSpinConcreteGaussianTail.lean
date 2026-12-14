/-
  MathIR/YM/BlockSpinConcreteGaussianTail.lean
  --------------------------------------------
  Phase 5: Concrete 135-Dimensional Product Gaussian Measure on
  `CellFluct := Fin 45 → Fin 3 → ℝ`, Unconditional Reflection Invariance,
  Unconditional Sub-Gaussian Chernoff Tail Bound on `Ω_sf(δ)`, and Concrete
  Gaussian Moment Bounds for Explicit Polynomial Wilson Remainders
  (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorry`, zero warnings,
  standard axioms only).

  Closes the concrete parametric gaps flagged in Phase 4:
  1. **Concrete 135-Dim Product Gaussian (`cellGaussian v`):**
     - Instantiates `μ_G` as the genuine Mathlib product probability measure
       `Measure.pi (fun _ : Fin 45 => Measure.pi (fun _ : Fin 3 => gaussianReal 0 v))`
       on `CellFluct := Fin 45 → Fin 3 → ℝ`.
     - Proves `isProbabilityMeasure_cellGaussian`, `cellGaussian_map_neg`
       (discharging `hEven` unconditionally!), and `cellGaussian_map_coord`
       (exact 1D marginal projection).
  2. **Unconditional Sub-Gaussian Chernoff Tail Bound (Discharges `h_tail`!):**
     - `gaussianReal_abs_ge_le`: `(gaussianReal 0 v).real {x | s ≤ |x|} ≤ 2 * exp(-s^2 / (2v))`.
     - `cellGaussian_compl_smallField_le`:
       `(cellGaussian v).real (cellSmallFieldDomain δ)ᶜ ≤ 270 * exp(-δ^2 / (8v))`.
     - `cellGaussian_tail_le_div_rpow`: concrete `O(β^(-3/2))` tail bound at
       `v = 2 / β`, `δ = 1 / 2` with zero abstract tail premise!
  3. **Concrete Gaussian 2nd- & 3rd-Moment Bounds (Discharges `h_cub`!):**
     - `integral_sq_gaussianReal_zero`: `∫ x, x^2 ∂(gaussianReal 0 v) = v`.
     - `cellGaussian_integral_sum_linkNorm_sq`:
       `∫ a, (∑ i : Fin 45, linkNorm (a i)^2) ∂(cellGaussian v) = 135 * v`.
     - `cellGaussian_smallField_cubic_moment_le`: for any explicit polynomial
       Wilson remainder `|R_act a| ≤ c3 ∑ ‖a_i‖^3 + c4 ∑ ‖a_i‖^4` on `Ω_sf(δ)`,
       proves an unconditional concrete bound on `∫_{Ω_sf} |V_tot|^3 ∂(cellGaussian v)`.
  4. **Concrete Composition (`concreteGaussian_log_polymer_bound`):**
     - Plugs `cellGaussian v`, `cellGaussian_map_neg`, `cellGaussian_compl_smallField_le`,
       and `cellGaussian_smallField_cubic_moment_le` directly into
       `BlockSpinSingleCellFluctuationIntegral.cellRelFluctIntegral_log_polymer_bound`,
       eliminating the abstract `hEven`, `h_tail`, and `h_cub` hypotheses!

  `what_it_does_not_establish`:
  - Uses an isotropic product Gaussian `N(0, v I_135)` rather than the exact
    correlated covariance `G = (β H_ff)⁻¹` (transferring via `H_ff ≥ λ_min I`
    and multi-cell Brydges polymer expansion remain open for full S2 closure;
    `scope: "exploratory_research"`).
-/

import Mathlib.Algebra.Order.Chebyshev
import MathIR.YM.BlockSpinSingleCellFluctuationIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 600000

noncomputable section

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory Set
open MathIR.YM.BlockSpinSmallFieldGaussian
open MathIR.YM.BlockSpinSmallFieldExtraction
open MathIR.YM.BlockSpinSmearedExtraction
open MathIR.YM.BlockSpinSingleCellFluctuationIntegral

namespace MathIR.YM.BlockSpinConcreteGaussianTail

-- ============================================================================
-- Section 1: Concrete 135-Dim Product Gaussian on `CellFluct` & Reflection Invariance
-- ============================================================================

/-- Concrete 3D isotropic centered Gaussian measure `N(0, v I_3)` on `su(2) ≅ ℝ³`. -/
def linkGaussian (v : ℝ≥0) : Measure (Fin 3 → ℝ) :=
  Measure.pi (fun _ : Fin 3 => gaussianReal 0 v)

/-- Concrete 135-dim isotropic centered Gaussian measure `N(0, v I_135)` on
    `CellFluct = Fin 45 → Fin 3 → ℝ`. -/
def cellGaussian (v : ℝ≥0) : Measure CellFluct :=
  Measure.pi (fun _ : Fin 45 => linkGaussian v)

instance isProbabilityMeasure_linkGaussian (v : ℝ≥0) :
    IsProbabilityMeasure (linkGaussian v) := by
  unfold linkGaussian
  infer_instance

instance isProbabilityMeasure_cellGaussian (v : ℝ≥0) :
    IsProbabilityMeasure (cellGaussian v) := by
  unfold cellGaussian
  infer_instance

/-- Reflection invariance of `linkGaussian v` under `w ↦ -w`. -/
theorem linkGaussian_map_neg (v : ℝ≥0) :
    Measure.map (fun w : Fin 3 → ℝ => -w) (linkGaussian v) = linkGaussian v := by
  unfold linkGaussian
  have hfn : (fun w : Fin 3 → ℝ => -w) = fun w j => -(w j) := rfl
  rw [hfn, MeasureTheory.Measure.pi_map_pi (fun _ => measurable_neg.aemeasurable)]
  congr 1
  ext j
  rw [gaussianReal_map_neg, neg_zero]

/-- **Unconditional reflection invariance of `cellGaussian v`** (discharges `hEven`!). -/
theorem cellGaussian_map_neg (v : ℝ≥0) :
    Measure.map (fun a : CellFluct => -a) (cellGaussian v) = cellGaussian v := by
  unfold cellGaussian
  have hfn : (fun a : CellFluct => -a) = fun a i => -(a i) := rfl
  rw [hfn, MeasureTheory.Measure.pi_map_pi (fun _ => measurable_neg.aemeasurable)]
  congr 1
  funext i
  exact linkGaussian_map_neg v

/-- Exact 1D coordinate marginal of `cellGaussian v` is `gaussianReal 0 v`. -/
theorem cellGaussian_map_coord (v : ℝ≥0) (i : Fin 45) (j : Fin 3) :
    Measure.map (fun a : CellFluct => a i j) (cellGaussian v) = gaussianReal 0 v := by
  have h1 : MeasurePreserving (fun a : CellFluct => a i) (cellGaussian v) (linkGaussian v) :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin 45 => linkGaussian v) i
  have h2 : MeasurePreserving (fun w : Fin 3 → ℝ => w j) (linkGaussian v) (gaussianReal 0 v) :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin 3 => gaussianReal 0 v) j
  exact (h2.comp h1).map_eq

-- ============================================================================
-- Section 2: Unconditional Sub-Gaussian Chernoff Tail Bound (Discharges `h_tail`!)
-- ============================================================================

/-- Exact 1D two-sided Gaussian Chernoff bound: for `v > 0` and `s ≥ 0`,
    `(gaussianReal 0 v).real {x | s ≤ |x|} ≤ 2 * exp(-s^2 / (2 * v))`. -/
theorem gaussianReal_abs_ge_le {v : ℝ≥0} (hv : 0 < (v : ℝ)) {s : ℝ} (hs : 0 ≤ s) :
    (gaussianReal 0 v).real {x : ℝ | s ≤ |x|} ≤ 2 * Real.exp (-(s ^ 2 / (2 * (v : ℝ)))) := by
  set μ := gaussianReal 0 v
  have hupper : μ.real {x : ℝ | s ≤ x} ≤ Real.exp (-(s ^ 2 / (2 * (v : ℝ)))) := by
    have ht : 0 ≤ s / (v : ℝ) := div_nonneg hs hv.le
    have hch := measure_ge_le_exp_mul_mgf (μ := μ) (X := id) (t := s / (v : ℝ)) s ht
      (integrable_exp_mul_gaussianReal (μ := 0) (v := v) (s / (v : ℝ)))
    rw [mgf_id_gaussianReal] at hch
    dsimp only [id] at hch
    have hexp :
        Real.exp (-(s / (v : ℝ)) * s) * Real.exp (0 * (s / (v : ℝ)) + (v : ℝ) * (s / (v : ℝ)) ^ 2 / 2) =
          Real.exp (-(s ^ 2 / (2 * (v : ℝ)))) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    linarith [hch]
  have hlower : μ.real {x : ℝ | s ≤ -x} = μ.real {x : ℝ | s ≤ x} := by
    have hneg : μ.map (fun x : ℝ => -x) = μ := by
      dsimp [μ]; rw [gaussianReal_map_neg, neg_zero]
    have hms : MeasurableSet {x : ℝ | s ≤ x} := measurableSet_Ici
    have hpre : (fun x : ℝ => -x) ⁻¹' {x : ℝ | s ≤ x} = {x : ℝ | s ≤ -x} := rfl
    calc μ.real {x : ℝ | s ≤ -x}
        = (μ.map (fun x : ℝ => -x)).real {x : ℝ | s ≤ x} := by
          rw [Measure.real, Measure.real, Measure.map_apply measurable_neg hms, hpre]
      _ = μ.real {x : ℝ | s ≤ x} := by rw [hneg]
  have hsub : {x : ℝ | s ≤ |x|} ⊆ {x : ℝ | s ≤ x} ∪ {x : ℝ | s ≤ -x} := by
    intro x hx
    rcases le_abs.mp (mem_setOf.mp hx) with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  have hunion : μ.real {x : ℝ | s ≤ |x|} ≤ μ.real {x : ℝ | s ≤ x} + μ.real {x : ℝ | s ≤ -x} := by
    calc μ.real {x : ℝ | s ≤ |x|}
        ≤ μ.real ({x : ℝ | s ≤ x} ∪ {x : ℝ | s ≤ -x}) :=
          measureReal_mono hsub (measure_ne_top μ _)
      _ ≤ μ.real {x : ℝ | s ≤ x} + μ.real {x : ℝ | s ≤ -x} :=
          measureReal_union_le _ _
  linarith

/-- **Unconditional 135-coordinate sub-Gaussian Chernoff tail bound on `Ω_sf(δ)`:**
    For `v > 0` and `δ > 0`,
      `(cellGaussian v).real (cellSmallFieldDomain δ)ᶜ ≤ 270 * exp(-δ^2 / (8 * v))`. -/
theorem cellGaussian_compl_smallField_le {v : ℝ≥0} (hv : 0 < (v : ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    (cellGaussian v).real (cellSmallFieldDomain δ)ᶜ ≤
      270 * Real.exp (-(δ ^ 2 / (8 * (v : ℝ)))) := by
  -- Inclusion: if `a ∉ Ω_sf(δ)`, then some coordinate `(i, j) ∈ Fin 45 × Fin 3` has `δ/2 ≤ |a i j|`.
  have hsub : (cellSmallFieldDomain δ)ᶜ ⊆
      ⋃ p : Fin 45 × Fin 3, {a : CellFluct | δ / 2 ≤ |a p.1 p.2|} := by
    intro a ha
    simp only [cellSmallFieldDomain, mem_compl_iff, mem_setOf_eq, not_forall, not_le] at ha
    rcases ha with ⟨i, hi⟩
    by_contra hnot
    simp only [mem_iUnion, mem_setOf_eq, not_exists, not_le] at hnot
    have h0 : |a i 0| < δ / 2 := hnot (i, 0)
    have h1 : |a i 1| < δ / 2 := hnot (i, 1)
    have h2 : |a i 2| < δ / 2 := hnot (i, 2)
    have hsq0 : a i 0 ^ 2 < (δ / 2) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (a i 0)]
    have hsq1 : a i 1 ^ 2 < (δ / 2) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (a i 1)]
    have hsq2 : a i 2 ^ 2 < (δ / 2) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (a i 2)]
    have hsum : linkNorm (a i) ^ 2 < δ ^ 2 := by
      rw [linkNorm_sq_eq]
      nlinarith [sq_pos_of_pos hδ]
    have hge : δ ^ 2 < linkNorm (a i) ^ 2 := by nlinarith [linkNorm_nonneg (a i)]
    linarith
  have hcoord : ∀ p : Fin 45 × Fin 3,
      (cellGaussian v).real {a : CellFluct | δ / 2 ≤ |a p.1 p.2|} ≤
        2 * Real.exp (-(δ ^ 2 / (8 * (v : ℝ)))) := by
    intro p
    have hms : MeasurableSet {x : ℝ | δ / 2 ≤ |x|} :=
      (continuous_abs.measurable) measurableSet_Ici
    have hmp : Measurable (fun a : CellFluct => a p.1 p.2) := by fun_prop
    have hpre : (fun a : CellFluct => a p.1 p.2) ⁻¹' {x : ℝ | δ / 2 ≤ |x|} =
        {a : CellFluct | δ / 2 ≤ |a p.1 p.2|} := rfl
    have heq : (cellGaussian v).real {a : CellFluct | δ / 2 ≤ |a p.1 p.2|} =
        (gaussianReal 0 v).real {x : ℝ | δ / 2 ≤ |x|} := by
      rw [← cellGaussian_map_coord v p.1 p.2, Measure.real, Measure.real,
        Measure.map_apply hmp hms, hpre]
    rw [heq]
    have hb := gaussianReal_abs_ge_le hv (s := δ / 2) (by linarith)
    have harg : (δ / 2) ^ 2 / (2 * (v : ℝ)) = δ ^ 2 / (8 * (v : ℝ)) := by ring
    rwa [harg] at hb
  have hunion :
      (cellGaussian v).real (⋃ p : Fin 45 × Fin 3, {a : CellFluct | δ / 2 ≤ |a p.1 p.2|}) ≤
        ∑ p : Fin 45 × Fin 3, (cellGaussian v).real {a : CellFluct | δ / 2 ≤ |a p.1 p.2|} := by
    have hfin : (⋃ p : Fin 45 × Fin 3, {a : CellFluct | δ / 2 ≤ |a p.1 p.2|}) =
        ⋃ p ∈ (Finset.univ : Finset (Fin 45 × Fin 3)), {a : CellFluct | δ / 2 ≤ |a p.1 p.2|} := by
      simp
    rw [hfin]
    exact measureReal_biUnion_finset_le _ _
  calc (cellGaussian v).real (cellSmallFieldDomain δ)ᶜ
      ≤ (cellGaussian v).real (⋃ p : Fin 45 × Fin 3, {a : CellFluct | δ / 2 ≤ |a p.1 p.2|}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ p : Fin 45 × Fin 3, (cellGaussian v).real {a : CellFluct | δ / 2 ≤ |a p.1 p.2|} :=
        hunion
    _ ≤ ∑ _p : Fin 45 × Fin 3, (2 * Real.exp (-(δ ^ 2 / (8 * (v : ℝ))))) :=
        Finset.sum_le_sum (fun p _ => hcoord p)
    _ = 270 * Real.exp (-(δ ^ 2 / (8 * (v : ℝ)))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
        ring

/-- Elementary bound `exp (-x) ≤ 2 / x^2` for `x > 0` (from `x^2 / 2 ≤ exp x`). -/
theorem exp_neg_le_two_div_sq {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ 2 / x ^ 2 := by
  have h1 : x ^ 2 / 2 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx.le 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
    linarith
  rw [Real.exp_neg, le_div_iff₀ (sq_pos_of_pos hx), inv_mul_le_iff₀ (Real.exp_pos x)]
  linarith

/-- **Unconditional `O(β^(-3/2))` tail bound for `v = 2 / β`, `δ = 1 / 2`:**
    Discharges `h_tail` in `cellRelFluctIntegral_log_polymer_bound` with ZERO
    abstract tail hypotheses! -/
theorem cellGaussian_tail_le_div_rpow {β : ℝ} (hβ : 1 ≤ β) {v : ℝ≥0}
    (hv : (v : ℝ) = 2 / β) :
    (cellGaussian v).real (cellSmallFieldDomain (1 / 2))ᶜ ≤
      2211840 / β ^ (3 / 2 : ℝ) := by
  have hβpos : 0 < β := by linarith
  have hvpos : 0 < (v : ℝ) := by rw [hv]; positivity
  have h1 := cellGaussian_compl_smallField_le hvpos (δ := 1 / 2) (by norm_num)
  have harg : (1 / 2 : ℝ) ^ 2 / (8 * (v : ℝ)) = β / 64 := by rw [hv]; field_simp; ring
  rw [harg] at h1
  have h2 := exp_neg_le_two_div_sq (x := β / 64) (by positivity)
  have h3 : 270 * (2 / (β / 64) ^ 2) = 2211840 / β ^ 2 := by field_simp; ring
  have h4 : β ^ (3 / 2 : ℝ) ≤ β ^ 2 := by
    rw [rpow_three_halves_eq_mul_sqrt hβpos.le]
    have hsq : Real.sqrt β ≤ β := by
      rw [Real.sqrt_le_left hβpos.le]; nlinarith
    nlinarith
  have h5 : 2211840 / β ^ 2 ≤ 2211840 / β ^ (3 / 2 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hβpos _) h4
  linarith

-- ============================================================================
-- Section 3: Concrete Gaussian 2nd- & 3rd-Moment Bounds (Discharges `h_cub`!)
-- ============================================================================

/-- Exact 1D centered Gaussian second moment: `∫ x, x^2 ∂(gaussianReal 0 v) = v`. -/
theorem integral_sq_gaussianReal_zero (v : ℝ≥0) :
    (∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v)) = (v : ℝ) := by
  have hvar := ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := v)
  have hmean : (∫ x : ℝ, id x ∂(gaussianReal 0 v)) = 0 := by
    have hneg : (gaussianReal 0 v).map (fun x : ℝ => -x) = gaussianReal 0 v := by
      rw [gaussianReal_map_neg, neg_zero]
    have h1 : (∫ x : ℝ, x ∂(gaussianReal 0 v)) = ∫ x : ℝ, -x ∂(gaussianReal 0 v) := by
      conv_lhs => rw [← hneg]
      exact integral_map measurable_neg.aemeasurable measurable_id.aestronglyMeasurable
    rw [integral_neg] at h1
    dsimp only [id]
    linarith
  rw [ProbabilityTheory.variance_eq_integral (measurable_id.aemeasurable)] at hvar
  simpa [hmean] using hvar

/-- Exact 135-coordinate second moment of `cellGaussian v`:
    `∫ a, (∑ i : Fin 45, linkNorm (a i)^2) ∂(cellGaussian v) = 135 * v`. -/
theorem cellGaussian_integral_sum_linkNorm_sq (v : ℝ≥0) :
    (∫ a : CellFluct, (∑ i : Fin 45, linkNorm (a i) ^ 2) ∂(cellGaussian v)) =
      135 * (v : ℝ) := by
  have hcoord_int : ∀ (i : Fin 45) (j : Fin 3),
      Integrable (fun a : CellFluct => a i j ^ 2) (cellGaussian v) ∧
      (∫ a : CellFluct, a i j ^ 2 ∂(cellGaussian v)) = (v : ℝ) := by
    intro i j
    have hmp : MeasurePreserving (fun a : CellFluct => a i j) (cellGaussian v) (gaussianReal 0 v) := by
      have h1 := MeasureTheory.measurePreserving_eval (fun _ : Fin 45 => linkGaussian v) i
      have h2 := MeasureTheory.measurePreserving_eval (fun _ : Fin 3 => gaussianReal 0 v) j
      exact h2.comp h1
    have hint1 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
      (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := v) (2 : ℝ≥0)).integrable_sq
    have hsq_meas : AEStronglyMeasurable (fun x : ℝ => x ^ 2)
        (Measure.map (fun a : CellFluct => a i j) (cellGaussian v)) :=
      (continuous_pow 2).aestronglyMeasurable
    have hint_comp : Integrable (fun a : CellFluct => a i j ^ 2) (cellGaussian v) :=
      (integrable_map_measure hsq_meas hmp.measurable.aemeasurable).mp (by rwa [hmp.map_eq])
    refine ⟨hint_comp, ?_⟩
    have hcomp : (∫ a : CellFluct, a i j ^ 2 ∂(cellGaussian v)) =
        ∫ x : ℝ, x ^ 2 ∂(Measure.map (fun a : CellFluct => a i j) (cellGaussian v)) :=
      (integral_map hmp.measurable.aemeasurable hsq_meas).symm
    rw [hcomp, hmp.map_eq]
    exact integral_sq_gaussianReal_zero v
  have hlink_int : ∀ i : Fin 45,
      Integrable (fun a : CellFluct => linkNorm (a i) ^ 2) (cellGaussian v) ∧
      (∫ a : CellFluct, linkNorm (a i) ^ 2 ∂(cellGaussian v)) = 3 * (v : ℝ) := by
    intro i
    have hrew : (fun a : CellFluct => linkNorm (a i) ^ 2) =
        fun a => a i 0 ^ 2 + a i 1 ^ 2 + a i 2 ^ 2 := by
      ext a; exact linkNorm_sq_eq (a i)
    rw [hrew]
    have h0 := hcoord_int i 0
    have h1 := hcoord_int i 1
    have h2 := hcoord_int i 2
    have h01 : Integrable (fun a : CellFluct => a i 0 ^ 2 + a i 1 ^ 2) (cellGaussian v) :=
      h0.1.add h1.1
    refine ⟨h01.add h2.1, ?_⟩
    rw [integral_add h01 h2.1, integral_add h0.1 h1.1, h0.2, h1.2, h2.2]
    ring
  rw [integral_finsetSum _ (fun i _ => (hlink_int i).1)]
  simp only [(hlink_int _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  ring

/-- **Unconditional concrete 3rd-moment bound on `Ω_sf(δ)` (Discharges `h_cub`!):**
    For any explicit polynomial Wilson remainder `|R_act a| ≤ c3 ∑ ‖a_i‖^3 + c4 ∑ ‖a_i‖^4`
    on `Ω_sf(δ)` (`0 ≤ δ ≤ 1`), combines `abs_log_cellHaarJacobian_add_quad_le`
    with `cellGaussian_integral_sum_linkNorm_sq` to prove:
      `∫_{Ω_sf} |V_tot a|^3 ∂(cellGaussian v) ≤ B_tot^2 * (C_lin * (135 * v) + 45 * δ^4 / 100)`,
    where `C_lin = c3 * δ + c4 * δ^2 + 1 / 12` and `B_tot = C_lin * (45 * δ^2) + 45 * δ^4 / 100`. -/
theorem cellGaussian_smallField_cubic_moment_le
    (v : ℝ≥0) {δ c3 c4 : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4)
    (R_act : CellFluct → ℝ)
    (hPoly : ∀ a ∈ cellSmallFieldDomain δ,
      |R_act a| ≤ c3 * (∑ i : Fin 45, linkNorm (a i) ^ 3) +
        c4 * (∑ i : Fin 45, linkNorm (a i) ^ 4))
    (hIntCub : IntegrableOn (fun a => |cellTotalNonGauss R_act a| ^ 3)
      (cellSmallFieldDomain δ) (cellGaussian v)) :
    let C_lin := c3 * δ + c4 * δ ^ 2 + 1 / 12
    let B_tot := C_lin * (45 * δ ^ 2) + 45 * δ ^ 4 / 100
    (∫ a in cellSmallFieldDomain δ, |cellTotalNonGauss R_act a| ^ 3 ∂(cellGaussian v)) ≤
      B_tot ^ 2 * (C_lin * (135 * (v : ℝ)) + 45 * δ ^ 4 / 100) := by
  dsimp only
  set Ω := cellSmallFieldDomain δ
  set C_lin : ℝ := c3 * δ + c4 * δ ^ 2 + 1 / 12
  set B_tot : ℝ := C_lin * (45 * δ ^ 2) + 45 * δ ^ 4 / 100
  have hΩm : MeasurableSet Ω := measurableSet_cellSmallFieldDomain δ
  have hClin_nn : 0 ≤ C_lin := by positivity
  have hBtot_nn : 0 ≤ B_tot := by positivity
  -- Pointwise bound on `Ω`: `|V_tot a| ≤ C_lin * ∑ ‖a_i‖^2 + 45 * δ^4 / 100 ≤ B_tot`
  have hpt : ∀ a ∈ Ω,
      |cellTotalNonGauss R_act a| ≤
        C_lin * (∑ i : Fin 45, linkNorm (a i) ^ 2) + 45 * δ ^ 4 / 100 ∧
      |cellTotalNonGauss R_act a| ≤ B_tot := by
    intro a ha
    have hlog := abs_log_cellHaarJacobian_add_quad_le hδ0 hδ1 ha
    have hlog_abs : |Real.log (cellHaarJacobian a)| ≤
        (1 / 12 : ℝ) * (∑ i : Fin 45, linkNorm (a i) ^ 2) + 45 * δ ^ 4 / 100 := by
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
      rw [abs_of_nonneg hnn] at h1
      linarith
    have h3_le : (∑ i : Fin 45, linkNorm (a i) ^ 3) ≤ δ * (∑ i : Fin 45, linkNorm (a i) ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hi := ha i
      have hnn := linkNorm_nonneg (a i)
      nlinarith [sq_nonneg (linkNorm (a i))]
    have h4_le : (∑ i : Fin 45, linkNorm (a i) ^ 4) ≤ δ ^ 2 * (∑ i : Fin 45, linkNorm (a i) ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hi := ha i
      have hnn := linkNorm_nonneg (a i)
      have hsq : linkNorm (a i) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hnn hi 2
      have h4 : linkNorm (a i) ^ 4 = linkNorm (a i) ^ 2 * linkNorm (a i) ^ 2 := by ring
      rw [h4]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have hV : |cellTotalNonGauss R_act a| ≤
        C_lin * (∑ i : Fin 45, linkNorm (a i) ^ 2) + 45 * δ ^ 4 / 100 := by
      have htri : |cellTotalNonGauss R_act a| ≤ |R_act a| + |Real.log (cellHaarJacobian a)| := by
        unfold cellTotalNonGauss
        exact abs_sub _ _
      have hR := hPoly a ha
      have h3m := mul_le_mul_of_nonneg_left h3_le hc3
      have h4m := mul_le_mul_of_nonneg_left h4_le hc4
      dsimp only [C_lin]
      linarith
    have hsum_le : (∑ i : Fin 45, linkNorm (a i) ^ 2) ≤ 45 * δ ^ 2 := by
      calc (∑ i : Fin 45, linkNorm (a i) ^ 2)
          ≤ ∑ _i : Fin 45, δ ^ 2 :=
            Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (linkNorm_nonneg _) (ha i) 2)
        _ = 45 * δ ^ 2 := by simp
    refine ⟨hV, ?_⟩
    dsimp only [B_tot]
    nlinarith
  -- Integrability of the majorant `B_tot^2 * (C_lin * ∑ ‖a_i‖^2 + 45 * δ^4 / 100)`
  have hIntSum : Integrable (fun a : CellFluct => ∑ i : Fin 45, linkNorm (a i) ^ 2) (cellGaussian v) := by
    apply integrable_finsetSum
    intro i _
    have hrew : (fun a : CellFluct => linkNorm (a i) ^ 2) =
        fun a => a i 0 ^ 2 + a i 1 ^ 2 + a i 2 ^ 2 := by ext a; exact linkNorm_sq_eq (a i)
    rw [hrew]
    have hcoord : ∀ j : Fin 3, Integrable (fun a : CellFluct => a i j ^ 2) (cellGaussian v) := by
      intro j
      have h1 := MeasureTheory.measurePreserving_eval (fun _ : Fin 45 => linkGaussian v) i
      have h2 := MeasureTheory.measurePreserving_eval (fun _ : Fin 3 => gaussianReal 0 v) j
      have hmp : MeasurePreserving (fun a : CellFluct => a i j) (cellGaussian v) (gaussianReal 0 v) :=
        h2.comp h1
      have hint1 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
        (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := v) (2 : ℝ≥0)).integrable_sq
      exact (integrable_map_measure (continuous_pow 2).aestronglyMeasurable
        hmp.measurable.aemeasurable).mp (by rwa [hmp.map_eq])
    exact ((hcoord 0).add (hcoord 1)).add (hcoord 2)
  have hIntMaj : Integrable
      (fun a : CellFluct => B_tot ^ 2 * (C_lin * (∑ i : Fin 45, linkNorm (a i) ^ 2) + 45 * δ ^ 4 / 100))
      (cellGaussian v) :=
    ((hIntSum.const_mul C_lin).add (integrable_const _)).const_mul (B_tot ^ 2)
  have hMaj_nn : ∀ a : CellFluct,
      0 ≤ B_tot ^ 2 * (C_lin * (∑ i : Fin 45, linkNorm (a i) ^ 2) + 45 * δ ^ 4 / 100) := by
    intro a
    have hs : 0 ≤ ∑ i : Fin 45, linkNorm (a i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    positivity
  calc (∫ a in Ω, |cellTotalNonGauss R_act a| ^ 3 ∂(cellGaussian v))
      ≤ ∫ a in Ω, B_tot ^ 2 * (C_lin * (∑ i : Fin 45, linkNorm (a i) ^ 2) + 45 * δ ^ 4 / 100)
          ∂(cellGaussian v) := by
        apply setIntegral_mono_on hIntCub hIntMaj.integrableOn hΩm
        intro a ha
        rcases hpt a ha with ⟨h1, h2⟩
        have hsq : |cellTotalNonGauss R_act a| ^ 2 ≤ B_tot ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h2 2
        have h3 : |cellTotalNonGauss R_act a| ^ 3 =
            |cellTotalNonGauss R_act a| ^ 2 * |cellTotalNonGauss R_act a| := by ring
        rw [h3]
        exact mul_le_mul hsq h1 (abs_nonneg _) (sq_nonneg _)
    _ ≤ ∫ a : CellFluct, B_tot ^ 2 * (C_lin * (∑ i : Fin 45, linkNorm (a i) ^ 2) + 45 * δ ^ 4 / 100)
          ∂(cellGaussian v) :=
        setIntegral_le_integral hIntMaj (Filter.Eventually.of_forall hMaj_nn)
    _ = B_tot ^ 2 * (C_lin * (135 * (v : ℝ)) + 45 * δ ^ 4 / 100) := by
        rw [integral_const_mul, integral_add (hIntSum.const_mul C_lin) (integrable_const _),
          integral_const_mul, cellGaussian_integral_sum_linkNorm_sq, integral_const,
          probReal_univ, smul_eq_mul, one_mul]

-- ============================================================================
-- Section 4: Shrinking Cutoff δ(β) = β^(-3/8), MGF Gaussian Moments, and
--            Non-Vacuous Wilson-Scaled Polymer Extraction (β → ∞)
-- ============================================================================

/-- `β`-shrinking small-field cutoff `δ(β) = β^(-3/8)`.
    At variance `v = 2 / β`, `δ(β)^2 / (8 v) = β^(1/4) / 16 → ∞` (giving an
    `O(β^(-3/2))` sub-Gaussian tail), while `β * δ(β)^3 = β^(-1/8) → 0`
    (discharging the pointwise small-field cap `|V_tot| ≤ 1/2` for large `β`). -/
noncomputable def shrinkingCutoff (β : ℝ) : ℝ :=
  β ^ (-(3 / 8 : ℝ))

theorem shrinkingCutoff_pos {β : ℝ} (hβ : 1 ≤ β) : 0 < shrinkingCutoff β :=
  Real.rpow_pos_of_pos (by linarith) _

theorem shrinkingCutoff_le_one {β : ℝ} (hβ : 1 ≤ β) : shrinkingCutoff β ≤ 1 := by
  unfold shrinkingCutoff
  exact Real.rpow_le_one_of_one_le_of_nonpos hβ (by norm_num)

/-- **Unconditional shrinking-cutoff Gaussian tail bound (`δ(β) = β^(-3/8)`):**
    For all `β ≥ 1` and `v = 2 / β`,
      `(cellGaussian v).real (cellSmallFieldDomain (β^(-3/8)))ᶜ ≤ 3261490790400 / β^(3/2)`. -/
theorem cellGaussian_shrinking_tail_le
    {β : ℝ} {v : ℝ≥0} (hβ : 1 ≤ β) (hv : (v : ℝ) = 2 / β) :
    (cellGaussian v).real (cellSmallFieldDomain (shrinkingCutoff β))ᶜ ≤
      (3261490790400 : ℝ) / β ^ (3 / 2 : ℝ) := by
  have hβpos : 0 < β := by linarith
  have hvpos : 0 < (v : ℝ) := by rw [hv]; positivity
  have hδpos : 0 < shrinkingCutoff β := shrinkingCutoff_pos hβ
  have h1 := cellGaussian_compl_smallField_le hvpos hδpos
  have hexp_eq : shrinkingCutoff β ^ 2 / (8 * (v : ℝ)) = β ^ (1 / 4 : ℝ) / 16 := by
    unfold shrinkingCutoff
    rw [hv, ← Real.rpow_natCast (β ^ (-(3 / 8 : ℝ))) 2, ← Real.rpow_mul hβpos.le]
    have hmul : -(3 / 8 : ℝ) * (2 : ℕ) = -(3 / 4 : ℝ) := by norm_num
    rw [hmul]
    have hdiv : β ^ (-(3 / 4 : ℝ)) / (8 * (2 / β)) = (β ^ (-(3 / 4 : ℝ)) * β ^ (1 : ℝ)) / 16 := by
      rw [Real.rpow_one]
      field_simp
      ring
    rw [hdiv, ← Real.rpow_add hβpos]
    norm_num
  have hquarter_pos : 0 < β ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hβpos _
  have hx_pos : 0 < β ^ (1 / 4 : ℝ) / 16 := by positivity
  have hpow_exp : (β ^ (1 / 4 : ℝ) / 16) ^ 6 / (Nat.factorial 6 : ℝ) ≤
      Real.exp (β ^ (1 / 4 : ℝ) / 16) :=
    Real.pow_div_factorial_le_exp (β ^ (1 / 4 : ℝ) / 16) hx_pos.le 6
  have hpow6 : (β ^ (1 / 4 : ℝ) / 16) ^ 6 = β ^ (3 / 2 : ℝ) / (16 : ℝ) ^ 6 := by
    rw [div_pow, ← Real.rpow_natCast (β ^ (1 / 4 : ℝ)) 6, ← Real.rpow_mul hβpos.le]
    norm_num
  have hfac6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num
  have hβ32_pos : 0 < β ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hβpos _
  have hexp_bound : Real.exp (-(β ^ (1 / 4 : ℝ) / 16)) ≤
      (12079595520 : ℝ) / β ^ (3 / 2 : ℝ) := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hβ32_pos]
    rw [hpow6, hfac6] at hpow_exp
    have hmul : β ^ (3 / 2 : ℝ) ≤ (12079595520 : ℝ) * Real.exp (β ^ (1 / 4 : ℝ) / 16) := by
      linarith
    linarith
  calc (cellGaussian v).real (cellSmallFieldDomain (shrinkingCutoff β))ᶜ
      ≤ 270 * Real.exp (-(shrinkingCutoff β ^ 2 / (8 * (v : ℝ)))) := h1
    _ = 270 * Real.exp (-(β ^ (1 / 4 : ℝ) / 16)) := by rw [hexp_eq]
    _ ≤ 270 * ((12079595520 : ℝ) / β ^ (3 / 2 : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hexp_bound (by norm_num)
    _ = (3261490790400 : ℝ) / β ^ (3 / 2 : ℝ) := by ring

/-- **All-order 1D Gaussian absolute moment bound via MGF:**
    For every `n : ℕ` and `v > 0`,
      `∫ x, |x|^n ∂(gaussianReal 0 v) ≤ 4 * n! * (√v)^n`. -/
theorem integral_abs_pow_gaussianReal_le (n : ℕ) {v : ℝ≥0} (hv : 0 < (v : ℝ)) :
    Integrable (fun x : ℝ => |x| ^ n) (gaussianReal 0 v) ∧
    (∫ x : ℝ, |x| ^ n ∂(gaussianReal 0 v)) ≤ 4 * (n.factorial : ℝ) * (Real.sqrt (v : ℝ)) ^ n := by
  set σ : ℝ := Real.sqrt (v : ℝ)
  have hσ : 0 < σ := Real.sqrt_pos.mpr hv
  have hσ_sq : σ ^ 2 = (v : ℝ) := Real.sq_sqrt hv.le
  set t : ℝ := 1 / σ
  have hpt : ∀ x : ℝ, |x| ^ n ≤
      (n.factorial : ℝ) * σ ^ n * (Real.exp (t * x) + Real.exp ((-t) * x)) := by
    intro x
    have hy : 0 ≤ |x| / σ := div_nonneg (abs_nonneg x) hσ.le
    have hfac := Real.pow_div_factorial_le_exp (|x| / σ) hy n
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have h1 : (|x| / σ) ^ n ≤ (n.factorial : ℝ) * Real.exp (|x| / σ) := by
      rwa [div_le_iff₀ hfac_pos, mul_comm] at hfac
    have hexp_abs : Real.exp (|x| / σ) ≤ Real.exp (t * x) + Real.exp ((-t) * x) := by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]
        have heq : x / σ = t * x := by dsimp [t]; ring
        rw [heq]
        linarith [Real.exp_pos ((-t) * x)]
      · rw [abs_of_nonpos hx]
        have heq : -x / σ = (-t) * x := by dsimp [t]; ring
        rw [heq]
        linarith [Real.exp_pos (t * x)]
    have h2 : |x| ^ n = σ ^ n * (|x| / σ) ^ n := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero n hσ.ne')]
    rw [h2]
    calc σ ^ n * (|x| / σ) ^ n
        ≤ σ ^ n * ((n.factorial : ℝ) * Real.exp (|x| / σ)) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hσ.le n)
      _ ≤ σ ^ n * ((n.factorial : ℝ) * (Real.exp (t * x) + Real.exp ((-t) * x))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_abs hfac_pos.le) (pow_nonneg hσ.le n)
      _ = (n.factorial : ℝ) * σ ^ n * (Real.exp (t * x) + Real.exp ((-t) * x)) := by ring
  have hint_pos : Integrable (fun x : ℝ => Real.exp (t * x)) (gaussianReal 0 v) :=
    ProbabilityTheory.integrable_exp_mul_gaussianReal t
  have hint_neg : Integrable (fun x : ℝ => Real.exp ((-t) * x)) (gaussianReal 0 v) :=
    ProbabilityTheory.integrable_exp_mul_gaussianReal (-t)
  have hint_maj : Integrable
      (fun x : ℝ => (n.factorial : ℝ) * σ ^ n * (Real.exp (t * x) + Real.exp ((-t) * x)))
      (gaussianReal 0 v) :=
    (hint_pos.add hint_neg).const_mul _
  have hmeas : AEStronglyMeasurable (fun x : ℝ => |x| ^ n) (gaussianReal 0 v) :=
    (continuous_abs.pow n).aestronglyMeasurable
  have hint : Integrable (fun x : ℝ => |x| ^ n) (gaussianReal 0 v) := by
    refine Integrable.mono' hint_maj hmeas (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg x) n)]
    exact hpt x
  refine ⟨hint, ?_⟩
  have hmgf_pos : (∫ x : ℝ, Real.exp (t * x) ∂(gaussianReal 0 v)) = Real.exp (1 / 2) := by
    have hm := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := 0) (v := v)) t
    simp only [ProbabilityTheory.mgf, id_eq, zero_mul, zero_add] at hm
    rw [hm]
    congr 1
    dsimp [t]
    rw [← hσ_sq]
    field_simp
  have hmgf_neg : (∫ x : ℝ, Real.exp ((-t) * x) ∂(gaussianReal 0 v)) = Real.exp (1 / 2) := by
    have hm := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := 0) (v := v)) (-t)
    simp only [ProbabilityTheory.mgf, id_eq, zero_mul, zero_add] at hm
    rw [hm]
    congr 1
    dsimp [t]
    rw [← hσ_sq]
    field_simp
  have hexp_half_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have h2 : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at this
      linarith
    linarith
  calc (∫ x : ℝ, |x| ^ n ∂(gaussianReal 0 v))
      ≤ ∫ x : ℝ, (n.factorial : ℝ) * σ ^ n * (Real.exp (t * x) + Real.exp ((-t) * x))
          ∂(gaussianReal 0 v) :=
        integral_mono hint hint_maj hpt
    _ = (n.factorial : ℝ) * σ ^ n * (Real.exp (1 / 2) + Real.exp (1 / 2)) := by
        rw [integral_const_mul, integral_add hint_pos hint_neg, hmgf_pos, hmgf_neg]
    _ ≤ (n.factorial : ℝ) * σ ^ n * (2 + 2) := by
        apply mul_le_mul_of_nonneg_left (by linarith)
        positivity
    _ = 4 * (n.factorial : ℝ) * σ ^ n := by ring

/-- Coordinate-level `n`-th absolute moment on `cellGaussian v`. -/
theorem cellGaussian_integral_coord_abs_pow_le
    (n : ℕ) {v : ℝ≥0} (hv : 0 < (v : ℝ)) (i : Fin 45) (j : Fin 3) :
    Integrable (fun a : CellFluct => |a i j| ^ n) (cellGaussian v) ∧
    (∫ a : CellFluct, |a i j| ^ n ∂(cellGaussian v)) ≤
      4 * (n.factorial : ℝ) * (Real.sqrt (v : ℝ)) ^ n := by
  have h1 := MeasureTheory.measurePreserving_eval (fun _ : Fin 45 => linkGaussian v) i
  have h2 := MeasureTheory.measurePreserving_eval (fun _ : Fin 3 => gaussianReal 0 v) j
  have hmp : MeasurePreserving (fun a : CellFluct => a i j) (cellGaussian v) (gaussianReal 0 v) :=
    h2.comp h1
  have h1d := integral_abs_pow_gaussianReal_le n hv
  have hmeas : AEStronglyMeasurable (fun x : ℝ => |x| ^ n)
      (Measure.map (fun a : CellFluct => a i j) (cellGaussian v)) :=
    (continuous_abs.pow n).aestronglyMeasurable
  have hint : Integrable (fun a : CellFluct => |a i j| ^ n) (cellGaussian v) :=
    (integrable_map_measure hmeas hmp.measurable.aemeasurable).mp (by rw [hmp.map_eq]; exact h1d.1)
  refine ⟨hint, ?_⟩
  have hcomp : (∫ a : CellFluct, |a i j| ^ n ∂(cellGaussian v)) =
      ∫ x : ℝ, |x| ^ n ∂(Measure.map (fun a : CellFluct => a i j) (cellGaussian v)) :=
    (integral_map hmp.measurable.aemeasurable hmeas).symm
  rw [hcomp, hmp.map_eq]
  exact h1d.2

/-- Explicit `β`-independent Wilson cubic-moment prefactor (for `n = 9`). -/
noncomputable def wilsonCubicConst : ℝ :=
  4 * (45 : ℝ) ^ 3 * (3 : ℝ) ^ 9 * (4 * (Nat.factorial 9 : ℝ)) * 23

/-- Explicit `β`-independent Haar-Jacobian cubic-moment prefactor (for `n = 6`). -/
noncomputable def haarCubicConst : ℝ :=
  (4 / 1000 : ℝ) * (45 : ℝ) ^ 3 * (3 : ℝ) ^ 3 * (4 * (Nat.factorial 6 : ℝ)) * 8

theorem wilsonCubicConst_nonneg : 0 ≤ wilsonCubicConst := by
  unfold wilsonCubicConst; positivity

theorem haarCubicConst_nonneg : 0 ≤ haarCubicConst := by
  unfold haarCubicConst; positivity

/-- **Unconditional Wilson-Scaled 3rd-Moment Bound on `Ω_sf(δ)` (Discharges `h_cub` for ALL `β ≥ 1`!):**
    For any `k3, k4 ≥ 0`, `β ≥ 1`, `v = 2 / β`, `0 ≤ δ ≤ 1`, and any `R_act` with the true
    Wilson scaling `|R_act a| ≤ (k3 * β) ∑ ‖a_i‖^3 + (k4 * β) ∑ ‖a_i‖^4` on `Ω_sf(δ)`:
      `∫_{Ω_sf(δ)} |V_tot a|^3 ∂(cellGaussian v) ≤ (wilsonCubicConst * (k3 + k4)^3 + haarCubicConst) / β^(3/2)`.
    Crucially, the numerator constant is completely **`β`-independent** and holds for ALL `β ≥ 1`! -/
theorem cellGaussian_wilson_cubic_moment_le
    {β δ k3 k4 : ℝ} {v : ℝ≥0}
    (hβ : 1 ≤ β) (hv : (v : ℝ) = 2 / β)
    (hδ1 : δ ≤ 1) (hk3 : 0 ≤ k3) (hk4 : 0 ≤ k4)
    (R_act : CellFluct → ℝ)
    (hPoly : ∀ a ∈ cellSmallFieldDomain δ,
      |R_act a| ≤ (k3 * β) * (∑ i : Fin 45, linkNorm (a i) ^ 3) +
        (k4 * β) * (∑ i : Fin 45, linkNorm (a i) ^ 4))
    (hIntCub : IntegrableOn (fun a => |cellTotalNonGauss R_act a| ^ 3)
      (cellSmallFieldDomain δ) (cellGaussian v)) :
    (∫ a in cellSmallFieldDomain δ, |cellTotalNonGauss R_act a| ^ 3 ∂(cellGaussian v)) ≤
      (wilsonCubicConst * (k3 + k4) ^ 3 + haarCubicConst) / β ^ (3 / 2 : ℝ) := by
  have hβpos : 0 < β := by linarith
  have hvpos : 0 < (v : ℝ) := by rw [hv]; positivity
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
            rw [abs_of_nonneg (linkNorm_nonneg _)]
            exact le_trans (ha i) hδ1
          have hlo := (su2HaarJacobian_two_sided_bounds habs).1
          have hsq : linkNorm (a i) ^ 2 ≤ 1 := by
            have := le_trans (ha i) hδ1
            nlinarith [linkNorm_nonneg (a i)]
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
      intro X Y hX hY
      nlinarith [sq_nonneg (X - Y)]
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
          rw [linkNorm_sq_eq, Fin.sum_univ_three]
          simp only [sq_abs]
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
      (cellGaussian v) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => (cellGaussian_integral_coord_abs_pow_le 9 hvpos i j).1))
  have hInt6 : Integrable (fun a : CellFluct => ∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6)
      (cellGaussian v) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => (cellGaussian_integral_coord_abs_pow_le 6 hvpos i j).1))
  have hIntMaj : Integrable (fun a : CellFluct =>
      A_coeff * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 9) +
      B_coeff * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6)) (cellGaussian v) :=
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
  have hBound9 : (∫ a : CellFluct, (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 9) ∂(cellGaussian v)) ≤
      45 * 3 * (4 * (Nat.factorial 9 : ℝ) * (Real.sqrt (v : ℝ)) ^ 9) := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => (cellGaussian_integral_coord_abs_pow_le 9 hvpos i j).1))]
    calc ∑ i : Fin 45, ∫ a : CellFluct, (∑ j : Fin 3, |a i j| ^ 9) ∂(cellGaussian v)
        ≤ ∑ _i : Fin 45, (3 * (4 * (Nat.factorial 9 : ℝ) * (Real.sqrt (v : ℝ)) ^ 9)) := by
          apply Finset.sum_le_sum
          intro i _
          rw [integral_finsetSum _ (fun j _ => (cellGaussian_integral_coord_abs_pow_le 9 hvpos i j).1)]
          calc ∑ j : Fin 3, ∫ a : CellFluct, |a i j| ^ 9 ∂(cellGaussian v)
              ≤ ∑ _j : Fin 3, (4 * (Nat.factorial 9 : ℝ) * (Real.sqrt (v : ℝ)) ^ 9) :=
                Finset.sum_le_sum (fun j _ => (cellGaussian_integral_coord_abs_pow_le 9 hvpos i j).2)
            _ = 3 * (4 * (Nat.factorial 9 : ℝ) * (Real.sqrt (v : ℝ)) ^ 9) := by simp
      _ = 45 * 3 * (4 * (Nat.factorial 9 : ℝ) * (Real.sqrt (v : ℝ)) ^ 9) := by simp [mul_assoc]
  have hBound6 : (∫ a : CellFluct, (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6) ∂(cellGaussian v)) ≤
      45 * 3 * (4 * (Nat.factorial 6 : ℝ) * (Real.sqrt (v : ℝ)) ^ 6) := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => (cellGaussian_integral_coord_abs_pow_le 6 hvpos i j).1))]
    calc ∑ i : Fin 45, ∫ a : CellFluct, (∑ j : Fin 3, |a i j| ^ 6) ∂(cellGaussian v)
        ≤ ∑ _i : Fin 45, (3 * (4 * (Nat.factorial 6 : ℝ) * (Real.sqrt (v : ℝ)) ^ 6)) := by
          apply Finset.sum_le_sum
          intro i _
          rw [integral_finsetSum _ (fun j _ => (cellGaussian_integral_coord_abs_pow_le 6 hvpos i j).1)]
          calc ∑ j : Fin 3, ∫ a : CellFluct, |a i j| ^ 6 ∂(cellGaussian v)
              ≤ ∑ _j : Fin 3, (4 * (Nat.factorial 6 : ℝ) * (Real.sqrt (v : ℝ)) ^ 6) :=
                Finset.sum_le_sum (fun j _ => (cellGaussian_integral_coord_abs_pow_le 6 hvpos i j).2)
            _ = 3 * (4 * (Nat.factorial 6 : ℝ) * (Real.sqrt (v : ℝ)) ^ 6) := by simp
      _ = 45 * 3 * (4 * (Nat.factorial 6 : ℝ) * (Real.sqrt (v : ℝ)) ^ 6) := by simp [mul_assoc]
  have hsig9 : β ^ 3 * (Real.sqrt (v : ℝ)) ^ 9 ≤ 23 / β ^ (3 / 2 : ℝ) := by
    rw [hv, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), div_pow]
    have h2_9 : Real.sqrt 2 ^ 9 ≤ 23 := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h8 : Real.sqrt 2 ^ 8 = 16 := by
        calc Real.sqrt 2 ^ 8 = (Real.sqrt 2 ^ 2) ^ 4 := by ring
          _ = 2 ^ 4 := by rw [hsq]
          _ = 16 := by norm_num
      have hrt : Real.sqrt 2 ≤ 23 / 16 := by
        rw [Real.sqrt_le_iff]
        norm_num
      calc Real.sqrt 2 ^ 9 = Real.sqrt 2 ^ 8 * Real.sqrt 2 := by ring
        _ = 16 * Real.sqrt 2 := by rw [h8]
        _ ≤ 16 * (23 / 16) := by linarith
        _ = 23 := by ring
    have hβ_9 : Real.sqrt β ^ 9 = β ^ 3 * β ^ (3 / 2 : ℝ) := by
      have h32 : β ^ (3 / 2 : ℝ) = β * Real.sqrt β := rpow_three_halves_eq_mul_sqrt hβpos.le
      rw [h32]
      have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβpos.le
      calc Real.sqrt β ^ 9 = (Real.sqrt β ^ 2) ^ 4 * Real.sqrt β := by ring
        _ = β ^ 4 * Real.sqrt β := by rw [hsq]
        _ = β ^ 3 * (β * Real.sqrt β) := by ring
    rw [hβ_9]
    have hβ32_pos : 0 < β ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hβpos _
    have hcancel : β ^ 3 * (Real.sqrt 2 ^ 9 / (β ^ 3 * β ^ (3 / 2 : ℝ))) =
        Real.sqrt 2 ^ 9 / β ^ (3 / 2 : ℝ) := by
      field_simp
    rw [hcancel]
    exact div_le_div_of_nonneg_right h2_9 hβ32_pos.le
  have hsig6 : (Real.sqrt (v : ℝ)) ^ 6 ≤ 8 / β ^ (3 / 2 : ℝ) := by
    rw [hv, show (Real.sqrt (2 / β)) ^ 6 = ((Real.sqrt (2 / β)) ^ 2) ^ 3 by ring,
      Real.sq_sqrt (by positivity), div_pow]
    have h23 : (2 : ℝ) ^ 3 = 8 := by norm_num
    rw [h23]
    have hβ32_le : β ^ (3 / 2 : ℝ) ≤ β ^ 3 := by
      rw [← Real.rpow_natCast β 3]
      exact Real.rpow_le_rpow_of_exponent_le hβ (by norm_num)
    exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hβpos _) hβ32_le
  calc (∫ a in Ω, |cellTotalNonGauss R_act a| ^ 3 ∂(cellGaussian v))
      ≤ ∫ a in Ω, (A_coeff * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 9) +
          B_coeff * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6)) ∂(cellGaussian v) :=
        setIntegral_mono_on hIntCub hIntMaj.integrableOn hΩm hpt
    _ ≤ ∫ a : CellFluct, (A_coeff * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 9) +
          B_coeff * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6)) ∂(cellGaussian v) :=
        setIntegral_le_integral hIntMaj (Filter.Eventually.of_forall hMaj_nn)
    _ = A_coeff * (∫ a : CellFluct, (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 9) ∂(cellGaussian v)) +
        B_coeff * (∫ a : CellFluct, (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6) ∂(cellGaussian v)) := by
        rw [integral_add (hInt9.const_mul A_coeff) (hInt6.const_mul B_coeff),
          integral_const_mul, integral_const_mul]
    _ ≤ A_coeff * (45 * 3 * (4 * (Nat.factorial 9 : ℝ) * (Real.sqrt (v : ℝ)) ^ 9)) +
        B_coeff * (45 * 3 * (4 * (Nat.factorial 6 : ℝ) * (Real.sqrt (v : ℝ)) ^ 6)) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hBound9 (by dsimp only [A_coeff]; positivity)
        · exact mul_le_mul_of_nonneg_left hBound6 (by dsimp only [B_coeff]; positivity)
    _ = (4 * (45 : ℝ) ^ 3 * (3 : ℝ) ^ 9 * (4 * (Nat.factorial 9 : ℝ)) * (k3 + k4) ^ 3) *
          (β ^ 3 * (Real.sqrt (v : ℝ)) ^ 9) +
        ((4 / 1000 : ℝ) * (45 : ℝ) ^ 3 * (3 : ℝ) ^ 3 * (4 * (Nat.factorial 6 : ℝ))) *
          (Real.sqrt (v : ℝ)) ^ 6 := by
        dsimp only [A_coeff, B_coeff]; ring
    _ ≤ (4 * (45 : ℝ) ^ 3 * (3 : ℝ) ^ 9 * (4 * (Nat.factorial 9 : ℝ)) * (k3 + k4) ^ 3) *
          (23 / β ^ (3 / 2 : ℝ)) +
        ((4 / 1000 : ℝ) * (45 : ℝ) ^ 3 * (3 : ℝ) ^ 3 * (4 * (Nat.factorial 6 : ℝ))) *
          (8 / β ^ (3 / 2 : ℝ)) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hsig9 (by positivity)
        · exact mul_le_mul_of_nonneg_left hsig6 (by positivity)
    _ = (wilsonCubicConst * (k3 + k4) ^ 3 + haarCubicConst) / β ^ (3 / 2 : ℝ) := by
        unfold wilsonCubicConst haarCubicConst; ring

/-- **Pointwise small-field cap on `Ω_sf(β^(-3/8))` (Discharges `hCap` for large `β`!):**
    For any `k3, k4 ≥ 0` and any `β ≥ max 324 ((180 * (k3 + k4)) ^ 8)`,
    the Wilson-scaled total non-Gaussian exponent satisfies `|V_tot a| ≤ 1 / 2`
    everywhere on `cellSmallFieldDomain (shrinkingCutoff β)`. -/
theorem cellTotalNonGauss_abs_le_half_on_shrinking
    {β k3 k4 : ℝ} (hβ_lo : 324 ≤ β) (hβ_k : (180 * (k3 + k4)) ^ 8 ≤ β)
    (hk3 : 0 ≤ k3) (hk4 : 0 ≤ k4)
    (R_act : CellFluct → ℝ)
    (hPoly : ∀ a ∈ cellSmallFieldDomain (shrinkingCutoff β),
      |R_act a| ≤ (k3 * β) * (∑ i : Fin 45, linkNorm (a i) ^ 3) +
        (k4 * β) * (∑ i : Fin 45, linkNorm (a i) ^ 4))
    {a : CellFluct} (ha : a ∈ cellSmallFieldDomain (shrinkingCutoff β)) :
    |cellTotalNonGauss R_act a| ≤ 1 / 2 := by
  have hβ1 : 1 ≤ β := by linarith
  have hβpos : 0 < β := by linarith
  set δ := shrinkingCutoff β
  have hδ0 : 0 ≤ δ := (shrinkingCutoff_pos hβ1).le
  have hδ1 : δ ≤ 1 := shrinkingCutoff_le_one hβ1
  have hlog := abs_log_cellHaarJacobian_add_quad_le hδ0 hδ1 ha
  have hlog_abs : |Real.log (cellHaarJacobian a)| ≤ (1 / 10 : ℝ) * (45 * δ ^ 2) := by
    have htri : |Real.log (cellHaarJacobian a)| ≤
        |Real.log (cellHaarJacobian a) + (1 / 12 : ℝ) * ∑ i : Fin 45, linkNorm (a i) ^ 2| +
          |(1 / 12 : ℝ) * ∑ i : Fin 45, linkNorm (a i) ^ 2| := by
      calc |Real.log (cellHaarJacobian a)|
          = |(Real.log (cellHaarJacobian a) + (1 / 12 : ℝ) * ∑ i : Fin 45, linkNorm (a i) ^ 2) +
              (-((1 / 12 : ℝ) * ∑ i : Fin 45, linkNorm (a i) ^ 2))| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ = _ := by rw [abs_neg]
    have hsum2 : (∑ i : Fin 45, linkNorm (a i) ^ 2) ≤ 45 * δ ^ 2 := by
      calc (∑ i : Fin 45, linkNorm (a i) ^ 2)
          ≤ ∑ _i : Fin 45, δ ^ 2 :=
            Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (linkNorm_nonneg _) (ha i) 2)
        _ = 45 * δ ^ 2 := by simp
    have hnn : 0 ≤ (1 / 12 : ℝ) * ∑ i : Fin 45, linkNorm (a i) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
    rw [abs_of_nonneg hnn] at htri
    have hδ4 : δ ^ 4 ≤ δ ^ 2 := by
      have hsq : δ ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg δ]
    linarith
  have hsum3 : (∑ i : Fin 45, linkNorm (a i) ^ 3) ≤ 45 * δ ^ 3 := by
    calc (∑ i : Fin 45, linkNorm (a i) ^ 3)
        ≤ ∑ _i : Fin 45, δ ^ 3 :=
          Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (linkNorm_nonneg _) (ha i) 3)
      _ = 45 * δ ^ 3 := by simp
  have hsum4 : (∑ i : Fin 45, linkNorm (a i) ^ 4) ≤ 45 * δ ^ 3 := by
    calc (∑ i : Fin 45, linkNorm (a i) ^ 4)
        ≤ ∑ _i : Fin 45, δ ^ 4 :=
          Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (linkNorm_nonneg _) (ha i) 4)
      _ = 45 * δ ^ 4 := by simp
      _ ≤ 45 * δ ^ 3 := by nlinarith [pow_nonneg hδ0 3]
  have htri : |cellTotalNonGauss R_act a| ≤ |R_act a| + |Real.log (cellHaarJacobian a)| := by
    unfold cellTotalNonGauss; exact abs_sub _ _
  have hR := hPoly a ha
  have h1 : |cellTotalNonGauss R_act a| ≤
      45 * (k3 + k4) * (β * δ ^ 3) + (9 / 2 : ℝ) * δ ^ 2 := by
    have hk3β : 0 ≤ k3 * β := by positivity
    have hk4β : 0 ≤ k4 * β := by positivity
    have hm3 := mul_le_mul_of_nonneg_left hsum3 hk3β
    have hm4 := mul_le_mul_of_nonneg_left hsum4 hk4β
    linarith
  have hβδ3 : β * δ ^ 3 = (β ^ (1 / 8 : ℝ))⁻¹ := by
    dsimp only [δ, shrinkingCutoff]
    rw [← Real.rpow_natCast (β ^ (-(3 / 8 : ℝ))) 3, ← Real.rpow_mul hβpos.le]
    have h1eq : β * β ^ (-(3 / 8 : ℝ) * (3 : ℕ)) = β ^ (1 : ℝ) * β ^ (-(9 / 8 : ℝ)) := by
      rw [Real.rpow_one]; norm_num
    rw [h1eq, ← Real.rpow_add hβpos, show (1 : ℝ) + -(9 / 8 : ℝ) = -(1 / 8 : ℝ) by norm_num,
      Real.rpow_neg hβpos.le]
  have hδ2 : δ ^ 2 = (β ^ (3 / 4 : ℝ))⁻¹ := by
    dsimp only [δ, shrinkingCutoff]
    rw [← Real.rpow_natCast (β ^ (-(3 / 8 : ℝ))) 2, ← Real.rpow_mul hβpos.le,
      show -(3 / 8 : ℝ) * (2 : ℕ) = -(3 / 4 : ℝ) by norm_num, Real.rpow_neg hβpos.le]
  have hterm1 : 45 * (k3 + k4) * (β * δ ^ 3) ≤ 1 / 4 := by
    rw [hβδ3, ← div_eq_mul_inv]
    have hpow8 : 180 * (k3 + k4) ≤ β ^ (1 / 8 : ℝ) := by
      have h180 : 0 ≤ 180 * (k3 + k4) := by positivity
      have hle := Real.rpow_le_rpow (pow_nonneg h180 8) hβ_k (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [← Real.rpow_natCast (180 * (k3 + k4)) 8, ← Real.rpow_mul h180] at hle
      norm_num at hle
      exact hle
    have hpos8 : 0 < β ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hβpos _
    rw [div_le_iff₀ hpos8]
    linarith
  have hterm2 : (9 / 2 : ℝ) * δ ^ 2 ≤ 1 / 4 := by
    rw [hδ2, ← div_eq_mul_inv]
    have hrt : (18 : ℝ) ≤ β ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have : (18 : ℝ) = Real.sqrt 324 := by
        rw [show (324 : ℝ) = 18 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]
      exact Real.sqrt_le_sqrt hβ_lo
    have h34 : β ^ (1 / 2 : ℝ) ≤ β ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
    have hpos34 : 0 < β ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hβpos _
    rw [div_le_iff₀ hpos34]
    linarith
  linarith

/-- **Headline Concrete 135-Dim Gaussian Polymer Extraction (Shrinking Cutoff `δ = β^(-3/8)`):**
    Instantiates `cellRelFluctIntegral_log_polymer_bound` on the concrete 135-dim
    product Gaussian `cellGaussian v` (`v = 2 / β`) with the true Wilson scaling
    `c3 = k3 * β, c4 = k4 * β`, discharging **`hEven`, `h_tail`, `h_cub`, AND `hCap`**
    **unconditionally** for all `β ≥ max 324 ((180 * (k3 + k4))^8)`! -/
theorem concreteGaussian_log_polymer_bound
    {β C_2 M_cell k3 k4 : ℝ} {v : ℝ≥0}
    (hβ_lo : 324 ≤ β) (hβ_k : (180 * (k3 + k4)) ^ 8 ≤ β)
    (hv : (v : ℝ) = 2 / β)
    (hC2 : 0 ≤ C_2) (hk3 : 0 ≤ k3) (hk4 : 0 ≤ k4)
    (R_act V_odd V_even : CellFluct → ℝ)
    (hSplit : ∀ a ∈ cellSmallFieldDomain (shrinkingCutoff β),
      cellTotalNonGauss R_act a = V_odd a + V_even a)
    (hOdd : ∀ a, V_odd (-a) = -V_odd a)
    (hPoly : ∀ a ∈ cellSmallFieldDomain (shrinkingCutoff β),
      |R_act a| ≤ (k3 * β) * (∑ i : Fin 45, linkNorm (a i) ^ 3) +
        (k4 * β) * (∑ i : Fin 45, linkNorm (a i) ^ 4))
    (hIntExp : IntegrableOn (fun a => Real.exp (-(cellTotalNonGauss R_act a)))
      (cellSmallFieldDomain (shrinkingCutoff β)) (cellGaussian v))
    (hIntOdd : IntegrableOn V_odd (cellSmallFieldDomain (shrinkingCutoff β)) (cellGaussian v))
    (hIntEven : IntegrableOn V_even (cellSmallFieldDomain (shrinkingCutoff β)) (cellGaussian v))
    (hIntSq : IntegrableOn (fun a => cellTotalNonGauss R_act a ^ 2)
      (cellSmallFieldDomain (shrinkingCutoff β)) (cellGaussian v))
    (hIntCub : IntegrableOn (fun a => |cellTotalNonGauss R_act a| ^ 3)
      (cellSmallFieldDomain (shrinkingCutoff β)) (cellGaussian v))
    (hSmallZ : |cellRelFluctIntegral (cellGaussian v) (shrinkingCutoff β) R_act - 1| ≤ 1 / 2)
    (h_u2 : |cellTwoLoopCumulant (cellGaussian v) (shrinkingCutoff β) R_act V_even| ≤ C_2 / β)
    (hM : let C_cub := wilsonCubicConst * (k3 + k4) ^ 3 + haarCubicConst
          let C_err := (3261490790400 : ℝ) + C_cub / 3
          C_err + (C_2 + C_err) ^ 2 / Real.sqrt β ≤ M_cell) :
    |Real.log (cellRelFluctIntegral (cellGaussian v) (shrinkingCutoff β) R_act) -
        cellTwoLoopCumulant (cellGaussian v) (shrinkingCutoff β) R_act V_even| ≤
      M_cell / β ^ (3 / 2 : ℝ) := by
  have hβ1 : 1 ≤ β := by linarith
  have hδ0 : 0 ≤ shrinkingCutoff β := (shrinkingCutoff_pos hβ1).le
  have hδ1 : shrinkingCutoff β ≤ 1 := shrinkingCutoff_le_one hβ1
  have hCcub_nn : 0 ≤ wilsonCubicConst * (k3 + k4) ^ 3 + haarCubicConst :=
    add_nonneg (mul_nonneg wilsonCubicConst_nonneg (pow_nonneg (by linarith) 3))
      haarCubicConst_nonneg
  have hCap : ∀ a ∈ cellSmallFieldDomain (shrinkingCutoff β),
      |cellTotalNonGauss R_act a| ≤ 1 / 2 := fun a ha =>
    cellTotalNonGauss_abs_le_half_on_shrinking hβ_lo hβ_k hk3 hk4 R_act hPoly ha
  have h_tail : (cellGaussian v).real (cellSmallFieldDomain (shrinkingCutoff β))ᶜ ≤
      (3261490790400 : ℝ) / β ^ (3 / 2 : ℝ) :=
    cellGaussian_shrinking_tail_le hβ1 hv
  have h_cub : (∫ a in cellSmallFieldDomain (shrinkingCutoff β),
        |cellTotalNonGauss R_act a| ^ 3 ∂(cellGaussian v)) ≤
      (wilsonCubicConst * (k3 + k4) ^ 3 + haarCubicConst) / β ^ (3 / 2 : ℝ) :=
    cellGaussian_wilson_cubic_moment_le hβ1 hv hδ1 hk3 hk4 R_act hPoly hIntCub
  exact cellRelFluctIntegral_log_polymer_bound (cellGaussian v) (cellGaussian_map_neg v)
    hβ1 hδ0 hδ1 hC2 (by norm_num) hCcub_nn R_act V_odd V_even
    hSplit hOdd hCap hIntExp hIntOdd hIntEven hIntSq hIntCub hSmallZ h_u2 h_tail h_cub hM

/-- **Explicit Non-Vacuity Witness (`β → ∞`):**
    For any fixed `β`-independent constants `C_2, k3, k4 ≥ 0`, there exists an explicit
    `β`-independent polymer constant `M_cell` and threshold `β₀` such that ALL side
    conditions (`324 ≤ β`, `(180 (k3 + k4))^8 ≤ β`, AND the `hM` budget inequality)
    hold simultaneously for EVERY `β ≥ β₀`! -/
theorem concreteGaussian_nonvacuity_large_beta
    {C_2 k3 k4 : ℝ} (hC2 : 0 ≤ C_2) (hk3 : 0 ≤ k3) (hk4 : 0 ≤ k4) :
    ∃ (β₀ M_cell : ℝ), 1 ≤ β₀ ∧ 0 < M_cell ∧
      ∀ β : ℝ, β₀ ≤ β →
        324 ≤ β ∧
        (180 * (k3 + k4)) ^ 8 ≤ β ∧
        (let C_cub := wilsonCubicConst * (k3 + k4) ^ 3 + haarCubicConst
         let C_err := (3261490790400 : ℝ) + C_cub / 3
         C_err + (C_2 + C_err) ^ 2 / Real.sqrt β ≤ M_cell) := by
  let C_cub : ℝ := wilsonCubicConst * (k3 + k4) ^ 3 + haarCubicConst
  let C_err : ℝ := (3261490790400 : ℝ) + C_cub / 3
  let β₀ : ℝ := max 324 ((180 * (k3 + k4)) ^ 8)
  let M_cell : ℝ := C_err + (C_2 + C_err) ^ 2
  have hCcub_nn : 0 ≤ C_cub :=
    add_nonneg (mul_nonneg wilsonCubicConst_nonneg (pow_nonneg (by linarith) 3))
      haarCubicConst_nonneg
  have hCerr_pos : 0 < C_err := by dsimp only [C_err]; linarith
  refine ⟨β₀, M_cell, le_trans (by norm_num) (le_max_left _ _), ?_, ?_⟩
  · dsimp only [M_cell]; positivity
  · intro β hβ
    have h324 : 324 ≤ β := le_trans (le_max_left _ _) hβ
    have hk : (180 * (k3 + k4)) ^ 8 ≤ β := le_trans (le_max_right _ _) hβ
    refine ⟨h324, hk, ?_⟩
    dsimp only [M_cell, C_err, C_cub]
    have hrt1 : 1 ≤ Real.sqrt β := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hdiv : (C_2 + (3261490790400 + (wilsonCubicConst * (k3 + k4) ^ 3 + haarCubicConst) / 3)) ^ 2 /
        Real.sqrt β ≤
        (C_2 + (3261490790400 + (wilsonCubicConst * (k3 + k4) ^ 3 + haarCubicConst) / 3)) ^ 2 :=
      div_le_self (sq_nonneg _) hrt1
    linarith

end MathIR.YM.BlockSpinConcreteGaussianTail
