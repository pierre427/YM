/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.YM.BlockSpinWilsonPlaquetteRemainder

/-!
# 4D SU(2) 2^4-Block-Spin RG (Track B3, Wave 3): Unconditional Integrability & Sharp Remainder Bounds

Closes the two remaining single-cell gaps from Wave 2 (`BlockSpinWilsonPlaquetteRemainder.lean`):

1. **Unconditional Discharge of All 5 `IntegrableOn` Hypotheses (`hIntExp`, `hIntOdd`, `hIntEven`, `hIntSq`, `hIntCub`):**
   - Proves `Measurable` (hence `AEStronglyMeasurable`) for `sincHalf`, `su2HaarJacobian`,
     `cellHaarJacobian`, `cellWilsonActionRem`, `cellWilsonRemOdd`, `cellWilsonRemEven`,
     `cellTotalNonGauss (cellWilsonActionRem S β)`, and `exp(-cellTotalNonGauss ...)`.
   - Combines measurability with uniform pointwise bounds on `cellSmallFieldDomain δ` (`0 ≤ δ ≤ 1`)
     under any probability measure `μ` (`Integrable.mono'` against `integrableOn_const`) to discharge
     all 5 `IntegrableOn` premises unconditionally.

2. **Sharp Generating-Polynomial Single-Plaquette Remainder Bounds (`8 → 7/5` odd, `8 → 7/10` even):**
   - Uses the exact parity-separated generating polynomial `(P(t))⁴ ± (P(-t))⁴` at `t = 1/4`
     (automatically valid on `cellSmallFieldDomain (shrinkingCutoff β)` for all `β ≥ 324`,
     since `324^(-3/8) < 1/4`):
     - `|R_p^odd(V; a)| ≤ (7 / 5) * ∑_{k : Fin 4} ‖a_k‖³` (`1.4` vs `8`, **5.7× sharper**),
     - `|R_p^even(V; a)| ≤ (7 / 10) * ∑_{k : Fin 4} ‖a_k‖⁴` (`0.7` vs `8`, **11.4× sharper**).
   - Summing over a `2⁴` cell (incidence `≤ 6`) tightens the concrete cell constants from
     `(k3, k4) = (48, 48)` down to **`(k3, k4) = (42/5, 21/5) = (8.4, 4.2)`**, cutting
     `(180 * (k3 + k4))⁸` by **`~1.1 × 10⁷×`** (7 orders of magnitude, from `8.0 × 10³³`
     down to `7.0 × 10²⁶`)!

3. **Headline Zero-Integrability-Hypothesis Theorem (`concreteWilsonCell_log_polymer_bound_unconditional`):**
   - Discharges **`hEven`, `hRow`, `h_tail`, `h_cub`, `hCap`, `h_u2`, `hSmallZ`, `hSplit`, `hOdd`,
     `hPoly`, `hEvenBound`, `hOddBound`, AND all 5 `hInt*` hypotheses** unconditionally, with
     explicit non-vacuity witnesses at Session 1's flat (`lam_min = 117/1000`) and perturbed
     (`lam_min = 67/1000`) coercivity floors.
-/

open scoped BigOperators NNReal Matrix
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BlockSpinWilsonIntegrabilityAndTightBounds

open MathIR.YM.BlockSpinSmallFieldGaussian
open MathIR.YM.BlockSpinSmallFieldExtraction
open MathIR.YM.BlockSpinSmearedExtraction
open MathIR.YM.BlockSpinSingleCellFluctuationIntegral
open MathIR.YM.BlockSpinConcreteGaussianTail
open MathIR.YM.BlockSpinCorrelatedGaussianTail
open MathIR.YM.BlockSpinCorrelatedCumulantDischarge
open MathIR.YM.BlockSpinWilsonPlaquetteRemainder

-- ============================================================================
-- Section 1: Unconditional Measurability & `IntegrableOn` Discharge
-- ============================================================================

theorem measurable_sincHalf : Measurable sincHalf := by
  unfold sincHalf
  refine Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const ?_
  exact (Real.continuous_sin.comp (continuous_id.div_const 2)).measurable.div measurable_id

theorem measurable_su2HaarJacobian : Measurable su2HaarJacobian := by
  unfold su2HaarJacobian
  refine Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const ?_
  exact (((Real.continuous_sin.comp (continuous_id.div_const 2)).measurable.div
    (measurable_id.div_const 2)).pow_const 2)

theorem measurable_linkNorm_at (i : Fin 45) : Measurable (fun a : CellFluct => linkNorm (a i)) := by
  unfold linkNorm
  fun_prop

theorem measurable_cellHaarJacobian : Measurable cellHaarJacobian := by
  unfold cellHaarJacobian
  exact Finset.measurable_prod _ fun i _ =>
    measurable_su2HaarJacobian.comp (measurable_linkNorm_at i)

theorem measurable_cellPlaqFluct_coord {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    (p : P) (k : Fin 4) (j : Fin 3) :
    Measurable (fun a : CellFluct => cellPlaqFluct S p a k j) := by
  unfold cellPlaqFluct
  cases h : S.edge p k with
  | none => exact measurable_const
  | some i => fun_prop

theorem measurable_linkNorm_cellPlaqFluct {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    (p : P) (k : Fin 4) :
    Measurable (fun a : CellFluct => linkNorm (cellPlaqFluct S p a k)) := by
  unfold linkNorm
  exact Real.continuous_sqrt.measurable.comp
    ((((measurable_cellPlaqFluct_coord S p k 0).pow_const 2).add
      ((measurable_cellPlaqFluct_coord S p k 1).pow_const 2)).add
        ((measurable_cellPlaqFluct_coord S p k 2).pow_const 2))

/-- Helper: all 4 components of `su2ExpTerm d (cellPlaqFluct S p a k)` are measurable. -/
theorem measurable_su2ExpTerm_components {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    (p : P) (k : Fin 4) (d : Fin 5) :
    Measurable (fun a : CellFluct => (su2ExpTerm d (cellPlaqFluct S p a k)).w) ∧
    Measurable (fun a : CellFluct => (su2ExpTerm d (cellPlaqFluct S p a k)).x) ∧
    Measurable (fun a : CellFluct => (su2ExpTerm d (cellPlaqFluct S p a k)).y) ∧
    Measurable (fun a : CellFluct => (su2ExpTerm d (cellPlaqFluct S p a k)).z) := by
  have hr := measurable_linkNorm_cellPlaqFluct S p k
  have h0 := measurable_cellPlaqFluct_coord S p k 0
  have h1 := measurable_cellPlaqFluct_coord S p k 1
  have h2 := measurable_cellPlaqFluct_coord S p k 2
  fin_cases d
  · exact ⟨measurable_const, measurable_const, measurable_const, measurable_const⟩
  · exact ⟨measurable_const, measurable_const.mul h0, measurable_const.mul h1, measurable_const.mul h2⟩
  · exact ⟨((hr.pow_const 2).div_const 8).neg, measurable_const, measurable_const, measurable_const⟩
  · have hs : Measurable (fun a : CellFluct => sincHalf (linkNorm (cellPlaqFluct S p a k)) - 1 / 2) :=
      (measurable_sincHalf.comp hr).sub measurable_const
    exact ⟨measurable_const, hs.mul h0, hs.mul h1, hs.mul h2⟩
  · have hw : Measurable (fun a : CellFluct =>
        Real.cos (linkNorm (cellPlaqFluct S p a k) / 2) - 1 +
          linkNorm (cellPlaqFluct S p a k) ^ 2 / 8) :=
      ((Real.continuous_cos.measurable.comp (hr.div_const 2)).sub measurable_const).add
        ((hr.pow_const 2).div_const 8)
    exact ⟨hw, measurable_const, measurable_const, measurable_const⟩

/-- Helper: product of two component-wise measurable `SU2Quat`-valued functions is component-wise measurable. -/
theorem measurable_quatMul_components {f g : CellFluct → SU2Quat}
    (hf : Measurable (fun a => (f a).w) ∧ Measurable (fun a => (f a).x) ∧
          Measurable (fun a => (f a).y) ∧ Measurable (fun a => (f a).z))
    (hg : Measurable (fun a => (g a).w) ∧ Measurable (fun a => (g a).x) ∧
          Measurable (fun a => (g a).y) ∧ Measurable (fun a => (g a).z)) :
    Measurable (fun a => (f a * g a).w) ∧ Measurable (fun a => (f a * g a).x) ∧
    Measurable (fun a => (f a * g a).y) ∧ Measurable (fun a => (f a * g a).z) := by
  rcases hf with ⟨fw, fx, fy, fz⟩
  rcases hg with ⟨gw, gx, gy, gz⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (((fw.mul gw).sub (fx.mul gx)).sub (fy.mul gy)).sub (fz.mul gz)
  · exact (((fw.mul gx).add (fx.mul gw)).add (fy.mul gz)).sub (fz.mul gy)
  · exact (((fw.mul gy).sub (fx.mul gz)).add (fy.mul gw)).add (fz.mul gx)
  · exact (((fw.mul gz).add (fx.mul gy)).sub (fy.mul gx)).add (fz.mul gw)

theorem measurable_quatConst_components (q : SU2Quat) :
    Measurable (fun _ : CellFluct => q.w) ∧ Measurable (fun _ : CellFluct => q.x) ∧
    Measurable (fun _ : CellFluct => q.y) ∧ Measurable (fun _ : CellFluct => q.z) :=
  ⟨measurable_const, measurable_const, measurable_const, measurable_const⟩

theorem measurable_quatConj_components {f : CellFluct → SU2Quat}
    (hf : Measurable (fun a => (f a).w) ∧ Measurable (fun a => (f a).x) ∧
          Measurable (fun a => (f a).y) ∧ Measurable (fun a => (f a).z)) :
    Measurable (fun a => (SU2Quat.conj (f a)).w) ∧ Measurable (fun a => (SU2Quat.conj (f a)).x) ∧
    Measurable (fun a => (SU2Quat.conj (f a)).y) ∧ Measurable (fun a => (SU2Quat.conj (f a)).z) :=
  ⟨hf.1, hf.2.1.neg, hf.2.2.1.neg, hf.2.2.2.neg⟩

theorem measurable_plaquetteMultiTerm_w {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    (p : P) (d : Fin 4 → Fin 5) :
    Measurable (fun a : CellFluct => (plaquetteMultiTerm (S.bg p) d (cellPlaqFluct S p a)).w) := by
  unfold plaquetteMultiTerm
  have h0 := measurable_quatMul_components (measurable_quatConst_components (S.bg p 0))
    (measurable_su2ExpTerm_components S p 0 (d 0))
  have h1 := measurable_quatMul_components (measurable_quatConst_components (S.bg p 1))
    (measurable_su2ExpTerm_components S p 1 (d 1))
  have h2 := measurable_quatMul_components
    (measurable_quatConj_components (measurable_su2ExpTerm_components S p 2 (d 2)))
    (measurable_quatConst_components (SU2Quat.conj (S.bg p 2)))
  have h3 := measurable_quatMul_components
    (measurable_quatConj_components (measurable_su2ExpTerm_components S p 3 (d 3)))
    (measurable_quatConst_components (SU2Quat.conj (S.bg p 3)))
  exact (measurable_quatMul_components
    (measurable_quatMul_components (measurable_quatMul_components h0 h1) h2) h3).1

theorem measurable_cellWilsonRemOdd {P : Type*} [Fintype P] (S : CellPlaquetteSystem P) (β : ℝ) :
    Measurable (cellWilsonRemOdd S β) := by
  unfold cellWilsonRemOdd wilsonPlaquetteRemOdd
  refine measurable_const.mul (Finset.measurable_sum _ fun p _ => ?_)
  simp_rw [SU2Quat.w_sum]
  exact (Finset.measurable_sum _ fun d _ => measurable_plaquetteMultiTerm_w S p d).neg

theorem measurable_cellWilsonRemEven {P : Type*} [Fintype P] (S : CellPlaquetteSystem P) (β : ℝ) :
    Measurable (cellWilsonRemEven S β) := by
  unfold cellWilsonRemEven wilsonPlaquetteRemEven
  refine (measurable_const.mul (Finset.measurable_sum _ fun p _ => ?_)).sub
    (Real.measurable_log.comp measurable_cellHaarJacobian)
  simp_rw [SU2Quat.w_sum]
  exact (Finset.measurable_sum _ fun d _ => measurable_plaquetteMultiTerm_w S p d).neg

theorem measurable_cellTotalNonGauss_wilson {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    (β : ℝ) :
    Measurable (cellTotalNonGauss (cellWilsonActionRem S β)) := by
  have heq : cellTotalNonGauss (cellWilsonActionRem S β) =
      fun a => cellWilsonRemOdd S β a + cellWilsonRemEven S β a := by
    funext a; exact cellWilson_split S β a
  rw [heq]
  exact (measurable_cellWilsonRemOdd S β).add (measurable_cellWilsonRemEven S β)

/-- Any measurable function uniformly bounded on a measurable set `Ω` is `IntegrableOn`
    under any probability measure `μ`. -/
theorem integrableOn_of_measurable_bounded
    (μ : Measure CellFluct) [IsProbabilityMeasure μ]
    {Ω : Set CellFluct} {f : CellFluct → ℝ} {B : ℝ}
    (hΩ : MeasurableSet Ω) (hf : Measurable f) (hB : ∀ a ∈ Ω, |f a| ≤ B) :
    IntegrableOn f Ω μ := by
  have hconst : IntegrableOn (fun _ : CellFluct => B) Ω μ := integrableOn_const
  refine Integrable.mono' hconst hf.aestronglyMeasurable ?_
  exact ae_restrict_of_forall_mem hΩ (fun a ha => by simpa [Real.norm_eq_abs] using hB a ha)

/-- Uniform pointwise bound on `|V_odd|` on `Ω_sf(δ)` (`0 ≤ δ ≤ 1`). -/
theorem abs_cellWilsonRemOdd_le_const {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {a : CellFluct} (ha : a ∈ cellSmallFieldDomain δ) :
    |cellWilsonRemOdd S β a| ≤ 45 * (48 * β) := by
  have h1 := cellWilsonRemOdd_bound S hβ hδ0 hδ1 ha
  have hsum : (∑ i : Fin 45, linkNorm (a i) ^ 3) ≤ 45 := by
    calc (∑ i : Fin 45, linkNorm (a i) ^ 3)
        ≤ ∑ _i : Fin 45, (1 : ℝ) ^ 3 :=
          Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (linkNorm_nonneg _) (le_trans (ha i) hδ1) 3)
      _ = 45 := by norm_num
  have h2 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 48 * β by positivity)
  linarith

/-- Uniform pointwise bound on `|V_even|` on `Ω_sf(δ)` (`0 ≤ δ ≤ 1`). -/
theorem abs_cellWilsonRemEven_le_const {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {a : CellFluct} (ha : a ∈ cellSmallFieldDomain δ) :
    |cellWilsonRemEven S β a| ≤ 45 * (48 * β) + 45 / 10 := by
  have h1 := cellWilsonRemEven_bound S hβ hδ0 hδ1 ha
  have hsum4 : (∑ i : Fin 45, linkNorm (a i) ^ 4) ≤ 45 := by
    calc (∑ i : Fin 45, linkNorm (a i) ^ 4)
        ≤ ∑ _i : Fin 45, (1 : ℝ) ^ 4 :=
          Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (linkNorm_nonneg _) (le_trans (ha i) hδ1) 4)
      _ = 45 := by norm_num
  have hsum2 : (∑ i : Fin 45, linkNorm (a i) ^ 2) ≤ 45 := by
    calc (∑ i : Fin 45, linkNorm (a i) ^ 2)
        ≤ ∑ _i : Fin 45, (1 : ℝ) ^ 2 :=
          Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (linkNorm_nonneg _) (le_trans (ha i) hδ1) 2)
      _ = 45 := by norm_num
  have h2 := mul_le_mul_of_nonneg_left hsum4 (show 0 ≤ 48 * β by positivity)
  linarith

/-- Uniform pointwise bound on `|V_tot|` on `Ω_sf(δ)` (`0 ≤ δ ≤ 1`). -/
theorem abs_cellTotalNonGauss_wilson_le_const {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {a : CellFluct} (ha : a ∈ cellSmallFieldDomain δ) :
    |cellTotalNonGauss (cellWilsonActionRem S β) a| ≤ 90 * (48 * β) + 45 / 10 := by
  rw [cellWilson_split]
  have h1 := abs_cellWilsonRemOdd_le_const S hβ hδ0 hδ1 ha
  have h2 := abs_cellWilsonRemEven_le_const S hβ hδ0 hδ1 ha
  linarith [abs_add_le (cellWilsonRemOdd S β a) (cellWilsonRemEven S β a)]

/-- **Discharges `hIntOdd` unconditionally** for any probability measure `μ`. -/
theorem integrableOn_cellWilsonRemOdd
    (μ : Measure CellFluct) [IsProbabilityMeasure μ]
    {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IntegrableOn (cellWilsonRemOdd S β) (cellSmallFieldDomain δ) μ :=
  integrableOn_of_measurable_bounded μ (measurableSet_cellSmallFieldDomain δ)
    (measurable_cellWilsonRemOdd S β)
    (fun _ ha => abs_cellWilsonRemOdd_le_const S hβ hδ0 hδ1 ha)

/-- **Discharges `hIntEven` unconditionally** for any probability measure `μ`. -/
theorem integrableOn_cellWilsonRemEven
    (μ : Measure CellFluct) [IsProbabilityMeasure μ]
    {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IntegrableOn (cellWilsonRemEven S β) (cellSmallFieldDomain δ) μ :=
  integrableOn_of_measurable_bounded μ (measurableSet_cellSmallFieldDomain δ)
    (measurable_cellWilsonRemEven S β)
    (fun _ ha => abs_cellWilsonRemEven_le_const S hβ hδ0 hδ1 ha)

/-- **Discharges `hIntSq` unconditionally** for any probability measure `μ`. -/
theorem integrableOn_cellTotalNonGauss_sq
    (μ : Measure CellFluct) [IsProbabilityMeasure μ]
    {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IntegrableOn (fun a => cellTotalNonGauss (cellWilsonActionRem S β) a ^ 2)
      (cellSmallFieldDomain δ) μ := by
  refine integrableOn_of_measurable_bounded μ (measurableSet_cellSmallFieldDomain δ)
    ((measurable_cellTotalNonGauss_wilson S β).pow_const 2)
    (B := (90 * (48 * β) + 45 / 10) ^ 2) fun a ha => ?_
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_cellTotalNonGauss_wilson_le_const S hβ hδ0 hδ1 ha) 2

/-- **Discharges `hIntCub` unconditionally** for any probability measure `μ`. -/
theorem integrableOn_cellTotalNonGauss_abs_cube
    (μ : Measure CellFluct) [IsProbabilityMeasure μ]
    {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IntegrableOn (fun a => |cellTotalNonGauss (cellWilsonActionRem S β) a| ^ 3)
      (cellSmallFieldDomain δ) μ := by
  refine integrableOn_of_measurable_bounded μ (measurableSet_cellSmallFieldDomain δ)
    ((measurable_cellTotalNonGauss_wilson S β).abs.pow_const 3)
    (B := (90 * (48 * β) + 45 / 10) ^ 3) fun a ha => ?_
  rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_cellTotalNonGauss_wilson_le_const S hβ hδ0 hδ1 ha) 3

/-- **Discharges `hIntExp` unconditionally** for any probability measure `μ`. -/
theorem integrableOn_exp_neg_cellTotalNonGauss
    (μ : Measure CellFluct) [IsProbabilityMeasure μ]
    {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IntegrableOn (fun a => Real.exp (-(cellTotalNonGauss (cellWilsonActionRem S β) a)))
      (cellSmallFieldDomain δ) μ := by
  refine integrableOn_of_measurable_bounded μ (measurableSet_cellSmallFieldDomain δ)
    (Real.continuous_exp.measurable.comp (measurable_cellTotalNonGauss_wilson S β).neg)
    (B := Real.exp (90 * (48 * β) + 45 / 10)) fun a ha => ?_
  rw [abs_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  have h1 := abs_cellTotalNonGauss_wilson_le_const S hβ hδ0 hδ1 ha
  linarith [(abs_le.mp h1).1]

-- ============================================================================
-- Section 2: Sharp Generating-Polynomial Plaquette Remainder Bounds
--            (`8 → 7/5` odd, `8 → 7/10` even on `δ ≤ 1/4`, `k3 = 42/5, k4 = 21/5`)
-- ============================================================================

/-- Product of the 4 Taylor coefficients for a multi-index `d : Fin 4 → Fin 5`. -/
noncomputable def multiTaylorCoeff (d : Fin 4 → Fin 5) : ℝ :=
  taylorCoeff (d 0) * taylorCoeff (d 1) * taylorCoeff (d 2) * taylorCoeff (d 3)

theorem multiTaylorCoeff_nonneg (d : Fin 4 → Fin 5) : 0 ≤ multiTaylorCoeff d := by
  unfold multiTaylorCoeff
  exact mul_nonneg (mul_nonneg (mul_nonneg (taylorCoeff_nonneg _) (taylorCoeff_nonneg _))
    (taylorCoeff_nonneg _)) (taylorCoeff_nonneg _)

/-- Exact 4-factor generating polynomial identity:
    `∑ d, c(d) * t^(multiDeg d) = (∑ m, c(m) * t^m)^4`. -/
theorem sum_weighted_taylorCoeff (t : ℝ) :
    (∑ d : Fin 4 → Fin 5, multiTaylorCoeff d * t ^ multiDeg d) =
      (∑ m : Fin 5, taylorCoeff m * t ^ m.val) ^ 4 := by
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
      (taylorCoeff q.1 * t ^ q.1.val) * (taylorCoeff q.2.1 * t ^ q.2.1.val) *
      (taylorCoeff q.2.2.1 * t ^ q.2.2.1.val) * (taylorCoeff q.2.2.2 * t ^ q.2.2.2.val))
    (fun d : Fin 4 → Fin 5 => multiTaylorCoeff d * t ^ multiDeg d)
    (fun ⟨q0, q1, q2, q3⟩ => by
      simp only [e, Equiv.coe_fn_mk, multiTaylorCoeff, multiDeg, pow_add]; ring)
  rw [← hreindex]
  simp only [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  simp_rw [← Finset.sum_mul]
  simp_rw [← Finset.mul_sum]
  simp_rw [← Finset.sum_mul]
  simp_rw [← Finset.mul_sum]
  simp_rw [← Finset.sum_mul]
  ring

/-- Odd-degree generating polynomial sum:
    `∑_{Odd (multiDeg d)} c(d) * t^(multiDeg d) = (1/2) * (P(t)^4 - P(-t)^4)`. -/
theorem sum_odd_weighted_taylorCoeff (t : ℝ) :
    (∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => Odd (multiDeg d)),
      multiTaylorCoeff d * t ^ multiDeg d) =
      (1 / 2 : ℝ) * ((∑ m : Fin 5, taylorCoeff m * t ^ m.val) ^ 4 -
        (∑ m : Fin 5, taylorCoeff m * (-t) ^ m.val) ^ 4) := by
  rw [← sum_weighted_taylorCoeff t, ← sum_weighted_taylorCoeff (-t)]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun d : Fin 4 → Fin 5 => Odd (multiDeg d))
    (fun d => (1 / 2 : ℝ) * (multiTaylorCoeff d * t ^ multiDeg d -
      multiTaylorCoeff d * (-t) ^ multiDeg d))).symm
  rw [hsplit]
  have hodd : (∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => Odd (multiDeg d)),
      (1 / 2 : ℝ) * (multiTaylorCoeff d * t ^ multiDeg d -
        multiTaylorCoeff d * (-t) ^ multiDeg d)) =
      ∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => Odd (multiDeg d)),
        multiTaylorCoeff d * t ^ multiDeg d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have ho : Odd (multiDeg d) := (Finset.mem_filter.mp hd).2
    rw [Odd.neg_pow ho]; ring
  have heven : (∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => ¬ Odd (multiDeg d)),
      (1 / 2 : ℝ) * (multiTaylorCoeff d * t ^ multiDeg d -
        multiTaylorCoeff d * (-t) ^ multiDeg d)) = 0 := by
    refine Finset.sum_eq_zero fun d hd => ?_
    have he : Even (multiDeg d) := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hd).2
    rw [Even.neg_pow he]; ring
  rw [hodd, heven, add_zero]

/-- Even-degree generating polynomial sum:
    `∑_{Even (multiDeg d)} c(d) * t^(multiDeg d) = (1/2) * (P(t)^4 + P(-t)^4)`. -/
theorem sum_even_weighted_taylorCoeff (t : ℝ) :
    (∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => Even (multiDeg d)),
      multiTaylorCoeff d * t ^ multiDeg d) =
      (1 / 2 : ℝ) * ((∑ m : Fin 5, taylorCoeff m * t ^ m.val) ^ 4 +
        (∑ m : Fin 5, taylorCoeff m * (-t) ^ m.val) ^ 4) := by
  rw [← sum_weighted_taylorCoeff t, ← sum_weighted_taylorCoeff (-t)]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun d : Fin 4 → Fin 5 => Even (multiDeg d))
    (fun d => (1 / 2 : ℝ) * (multiTaylorCoeff d * t ^ multiDeg d +
      multiTaylorCoeff d * (-t) ^ multiDeg d))).symm
  rw [hsplit]
  have heven : (∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => Even (multiDeg d)),
      (1 / 2 : ℝ) * (multiTaylorCoeff d * t ^ multiDeg d +
        multiTaylorCoeff d * (-t) ^ multiDeg d)) =
      ∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => Even (multiDeg d)),
        multiTaylorCoeff d * t ^ multiDeg d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have he : Even (multiDeg d) := (Finset.mem_filter.mp hd).2
    rw [Even.neg_pow he]; ring
  have hodd : (∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => ¬ Even (multiDeg d)),
      (1 / 2 : ℝ) * (multiTaylorCoeff d * t ^ multiDeg d +
        multiTaylorCoeff d * (-t) ^ multiDeg d)) = 0 := by
    refine Finset.sum_eq_zero fun d hd => ?_
    have ho : Odd (multiDeg d) := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hd).2
    rw [Odd.neg_pow ho]; ring
  rw [heven, hodd, add_zero]

/-- Helper constructors for explicit low-degree multi-indices (`deg ≤ 2`). -/
def mkIdx (a b c d : Fin 5) : Fin 4 → Fin 5 :=
  ![a, b, c, d]

/-- Exact sharp bound on the `deg ≥ 3` odd generating sum at `t = 1/4`: `≤ 7/5`. -/
theorem sum_odd_ge3_quarter_le :
    (∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d ∧ Odd (multiDeg d)),
      multiTaylorCoeff d * (1 / 4 : ℝ) ^ (multiDeg d - 3)) ≤ 7 / 5 := by
  set t : ℝ := 1 / 4
  set A := Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d ∧ Odd (multiDeg d))
  set B : Finset (Fin 4 → Fin 5) :=
    {mkIdx 1 0 0 0, mkIdx 0 1 0 0, mkIdx 0 0 1 0, mkIdx 0 0 0 1}
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_right]
    intro d hd hA
    have hge3 : 3 ≤ multiDeg d := (Finset.mem_filter.mp hA).2.1
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;>
      simp [multiDeg, mkIdx] at hge3
  have hsub : A ∪ B ⊆ Finset.univ.filter (fun d : Fin 4 → Fin 5 => Odd (multiDeg d)) := by
    intro d hd
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ d, ?_⟩
    rw [Finset.mem_union] at hd
    rcases hd with hA | hB
    · exact (Finset.mem_filter.mp hA).2.2
    · simp only [B, Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl | rfl <;>
        exact ⟨0, by decide⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun d => multiTaylorCoeff d * t ^ multiDeg d)
    (fun d _ _ => mul_nonneg (multiTaylorCoeff_nonneg d) (pow_nonneg (by norm_num) _))
  rw [Finset.sum_union hdisj, sum_odd_weighted_taylorCoeff t] at hle
  have hB_sum : (∑ d ∈ B, multiTaylorCoeff d * t ^ multiDeg d) = 2 * t := by
    have hnd1 : mkIdx 1 0 0 0 ∉ ({mkIdx 0 1 0 0, mkIdx 0 0 1 0, mkIdx 0 0 0 1} : Finset (Fin 4 → Fin 5)) := by
      intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h <;> exact absurd (congrFun h 0) (by decide)
    have hnd2 : mkIdx 0 1 0 0 ∉ ({mkIdx 0 0 1 0, mkIdx 0 0 0 1} : Finset (Fin 4 → Fin 5)) := by
      intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h <;> exact absurd (congrFun h 1) (by decide)
    have hnd3 : mkIdx 0 0 1 0 ∉ ({mkIdx 0 0 0 1} : Finset (Fin 4 → Fin 5)) := by
      intro h; simp only [Finset.mem_singleton] at h
      exact absurd (congrFun h 2) (by decide)
    dsimp only [B]
    rw [Finset.sum_insert hnd1, Finset.sum_insert hnd2, Finset.sum_insert hnd3, Finset.sum_singleton]
    simp only [multiTaylorCoeff, multiDeg, mkIdx, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, taylorCoeff]
    norm_num [t]
  have hPpos : (∑ m : Fin 5, taylorCoeff m * t ^ m.val) = 111393 / 98304 := by
    rw [Fin.sum_univ_five]; norm_num [taylorCoeff, t]
  have hPneg : (∑ m : Fin 5, taylorCoeff m * (-t) ^ m.val) = 86753 / 98304 := by
    rw [Fin.sum_univ_five]; norm_num [taylorCoeff, t]
  have hA_mul : (∑ d ∈ A, multiTaylorCoeff d * t ^ multiDeg d) =
      t ^ 3 * (∑ d ∈ A, multiTaylorCoeff d * t ^ (multiDeg d - 3)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hge3 : 3 ≤ multiDeg d := (Finset.mem_filter.mp hd).2.1
    have hpow : t ^ multiDeg d = t ^ 3 * t ^ (multiDeg d - 3) := by
      rw [← pow_add, Nat.add_sub_of_le hge3]
    rw [hpow]; ring
  rw [hB_sum, hPpos, hPneg, hA_mul] at hle
  dsimp only [t] at hle ⊢
  linarith

/-- Exact sharp bound on the `deg ≥ 4` even generating sum at `t = 1/4`: `≤ 7/10`. -/
theorem sum_even_ge4_quarter_le :
    (∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => 4 ≤ multiDeg d ∧ Even (multiDeg d)),
      multiTaylorCoeff d * (1 / 4 : ℝ) ^ (multiDeg d - 4)) ≤ 7 / 10 := by
  set t : ℝ := 1 / 4
  set A := Finset.univ.filter (fun d : Fin 4 → Fin 5 => 4 ≤ multiDeg d ∧ Even (multiDeg d))
  -- 11 explicit `deg ∈ {0, 2}` even multi-indices
  set L : List (Fin 4 → Fin 5) :=
    [mkIdx 0 0 0 0,
     mkIdx 2 0 0 0, mkIdx 0 2 0 0, mkIdx 0 0 2 0, mkIdx 0 0 0 2,
     mkIdx 1 1 0 0, mkIdx 1 0 1 0, mkIdx 1 0 0 1,
     mkIdx 0 1 1 0, mkIdx 0 1 0 1, mkIdx 0 0 1 1]
  have hnodup : L.Nodup := by
    dsimp only [L]
    decide
  set B : Finset (Fin 4 → Fin 5) := L.toFinset
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_right]
    intro d hd hA
    have hge4 : 4 ≤ multiDeg d := (Finset.mem_filter.mp hA).2.1
    simp only [B, L, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [multiDeg, mkIdx] at hge4
  have hsub : A ∪ B ⊆ Finset.univ.filter (fun d : Fin 4 → Fin 5 => Even (multiDeg d)) := by
    intro d hd
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ d, ?_⟩
    rw [Finset.mem_union] at hd
    rcases hd with hA | hB
    · exact (Finset.mem_filter.mp hA).2.2
    · simp only [B, L, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨1, by decide⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun d => multiTaylorCoeff d * t ^ multiDeg d)
    (fun d _ _ => mul_nonneg (multiTaylorCoeff_nonneg d) (pow_nonneg (by norm_num) _))
  rw [Finset.sum_union hdisj, sum_even_weighted_taylorCoeff t] at hle
  have hB_sum : (∑ d ∈ B, multiTaylorCoeff d * t ^ multiDeg d) = 1 + 2 * t ^ 2 := by
    rw [show B = L.toFinset from rfl, List.sum_toFinset _ hnodup]
    dsimp only [L]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      multiTaylorCoeff, multiDeg, mkIdx, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, taylorCoeff]
    norm_num [t]
  have hPpos : (∑ m : Fin 5, taylorCoeff m * t ^ m.val) = 111393 / 98304 := by
    rw [Fin.sum_univ_five]; norm_num [taylorCoeff, t]
  have hPneg : (∑ m : Fin 5, taylorCoeff m * (-t) ^ m.val) = 86753 / 98304 := by
    rw [Fin.sum_univ_five]; norm_num [taylorCoeff, t]
  have hA_mul : (∑ d ∈ A, multiTaylorCoeff d * t ^ multiDeg d) =
      t ^ 4 * (∑ d ∈ A, multiTaylorCoeff d * t ^ (multiDeg d - 4)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hge4 : 4 ≤ multiDeg d := (Finset.mem_filter.mp hd).2.1
    have hpow : t ^ multiDeg d = t ^ 4 * t ^ (multiDeg d - 4) := by
      rw [← pow_add, Nat.add_sub_of_le hge4]
    rw [hpow]; ring
  rw [hB_sum, hPpos, hPneg, hA_mul] at hle
  dsimp only [t] at hle ⊢
  linarith

/-- Helper: weighted degree-`m` bound on `‖a_k‖ ≤ 1/4`. -/
theorem abs_sum_plaquetteMultiTerm_w_le_quarter
    (V : Fin 4 → SU2Quat) (hV : ∀ k : Fin 4, (V k).IsUnit)
    (a : Fin 4 → Fin 3 → ℝ) (ha : ∀ k : Fin 4, linkNorm (a k) ≤ 1 / 4)
    (S : Finset (Fin 4 → Fin 5)) (m : ℕ) (hdeg : ∀ d ∈ S, m ≤ multiDeg d)
    {C : ℝ} (hC : (∑ d ∈ S, multiTaylorCoeff d * (1 / 4 : ℝ) ^ (multiDeg d - m)) ≤ C) :
    |(∑ d ∈ S, plaquetteMultiTerm V d a).w| ≤ C * (∑ k : Fin 4, linkNorm (a k) ^ m) := by
  set M : ℝ := max (max (linkNorm (a 0)) (linkNorm (a 1))) (max (linkNorm (a 2)) (linkNorm (a 3)))
  have hM_nn : 0 ≤ M := le_trans (linkNorm_nonneg (a 0))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have hM_le : M ≤ 1 / 4 := max_le (max_le (ha 0) (ha 1)) (max_le (ha 2) (ha 3))
  have hleM : ∀ k : Fin 4, linkNorm (a k) ≤ M := by
    intro k; fin_cases k
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hMm_le : M ^ m ≤ ∑ k : Fin 4, linkNorm (a k) ^ m := by
    rw [Fin.sum_univ_four]
    have hnn0 := pow_nonneg (linkNorm_nonneg (a 0)) m
    have hnn1 := pow_nonneg (linkNorm_nonneg (a 1)) m
    have hnn2 := pow_nonneg (linkNorm_nonneg (a 2)) m
    have hnn3 := pow_nonneg (linkNorm_nonneg (a 3)) m
    have hcases : M = linkNorm (a 0) ∨ M = linkNorm (a 1) ∨ M = linkNorm (a 2) ∨ M = linkNorm (a 3) := by
      dsimp only [M]
      rcases max_choice (max (linkNorm (a 0)) (linkNorm (a 1))) (max (linkNorm (a 2)) (linkNorm (a 3)))
        with h1 | h1
      · rcases max_choice (linkNorm (a 0)) (linkNorm (a 1)) with h2 | h2
        · left; rw [h1, h2]
        · right; left; rw [h1, h2]
      · rcases max_choice (linkNorm (a 2)) (linkNorm (a 3)) with h2 | h2
        · right; right; left; rw [h1, h2]
        · right; right; right; rw [h1, h2]
    rcases hcases with h | h | h | h <;> rw [h] <;> linarith
  have hterm : ∀ d ∈ S,
      (plaquetteMultiTerm V d a).norm ≤
        (multiTaylorCoeff d * (1 / 4 : ℝ) ^ (multiDeg d - m)) * M ^ m := by
    intro d hd
    unfold plaquetteMultiTerm
    simp only [SU2Quat.norm_mul, SU2Quat.norm_conj,
      SU2Quat.norm_of_isUnit (hV 0), SU2Quat.norm_of_isUnit (hV 1),
      SU2Quat.norm_of_isUnit (hV 2), SU2Quat.norm_of_isUnit (hV 3),
      one_mul, mul_one]
    have h0 := norm_su2ExpTerm_le (d 0) (a 0)
    have h1 := norm_su2ExpTerm_le (d 1) (a 1)
    have h2 := norm_su2ExpTerm_le (d 2) (a 2)
    have h3 := norm_su2ExpTerm_le (d 3) (a 3)
    have hprod_le :
        (su2ExpTerm (d 0) (a 0)).norm * (su2ExpTerm (d 1) (a 1)).norm *
          (su2ExpTerm (d 2) (a 2)).norm * (su2ExpTerm (d 3) (a 3)).norm ≤
        multiTaylorCoeff d *
          (linkNorm (a 0) ^ (d 0).val * linkNorm (a 1) ^ (d 1).val *
            linkNorm (a 2) ^ (d 2).val * linkNorm (a 3) ^ (d 3).val) := by
      have hc0 := mul_nonneg (taylorCoeff_nonneg (d 0)) (pow_nonneg (linkNorm_nonneg (a 0)) (d 0).val)
      have hc1 := mul_nonneg (taylorCoeff_nonneg (d 1)) (pow_nonneg (linkNorm_nonneg (a 1)) (d 1).val)
      have hc2 := mul_nonneg (taylorCoeff_nonneg (d 2)) (pow_nonneg (linkNorm_nonneg (a 2)) (d 2).val)
      have p01 := mul_le_mul h0 h1 (SU2Quat.norm_nonneg _) hc0
      have p012 := mul_le_mul p01 h2 (SU2Quat.norm_nonneg _) (mul_nonneg hc0 hc1)
      have p0123 := mul_le_mul p012 h3 (SU2Quat.norm_nonneg _) (mul_nonneg (mul_nonneg hc0 hc1) hc2)
      unfold multiTaylorCoeff
      linarith [show (taylorCoeff (d 0) * linkNorm (a 0) ^ (d 0).val) *
        (taylorCoeff (d 1) * linkNorm (a 1) ^ (d 1).val) *
        (taylorCoeff (d 2) * linkNorm (a 2) ^ (d 2).val) *
        (taylorCoeff (d 3) * linkNorm (a 3) ^ (d 3).val) =
        (taylorCoeff (d 0) * taylorCoeff (d 1) * taylorCoeff (d 2) * taylorCoeff (d 3)) *
        (linkNorm (a 0) ^ (d 0).val * linkNorm (a 1) ^ (d 1).val *
          linkNorm (a 2) ^ (d 2).val * linkNorm (a 3) ^ (d 3).val) by ring]
    have hr_le :
        linkNorm (a 0) ^ (d 0).val * linkNorm (a 1) ^ (d 1).val *
          linkNorm (a 2) ^ (d 2).val * linkNorm (a 3) ^ (d 3).val ≤
        (1 / 4 : ℝ) ^ (multiDeg d - m) * M ^ m := by
      have hp0 := pow_le_pow_left₀ (linkNorm_nonneg _) (hleM 0) (d 0).val
      have hp1 := pow_le_pow_left₀ (linkNorm_nonneg _) (hleM 1) (d 1).val
      have hp2 := pow_le_pow_left₀ (linkNorm_nonneg _) (hleM 2) (d 2).val
      have hp3 := pow_le_pow_left₀ (linkNorm_nonneg _) (hleM 3) (d 3).val
      have q01 := mul_le_mul hp0 hp1 (pow_nonneg (linkNorm_nonneg _) _) (pow_nonneg hM_nn _)
      have q012 := mul_le_mul q01 hp2 (pow_nonneg (linkNorm_nonneg _) _)
        (mul_nonneg (pow_nonneg hM_nn _) (pow_nonneg hM_nn _))
      have q0123 := mul_le_mul q012 hp3 (pow_nonneg (linkNorm_nonneg _) _)
        (mul_nonneg (mul_nonneg (pow_nonneg hM_nn _) (pow_nonneg hM_nn _)) (pow_nonneg hM_nn _))
      have hpow_eq : M ^ (d 0).val * M ^ (d 1).val * M ^ (d 2).val * M ^ (d 3).val =
          M ^ (multiDeg d - m) * M ^ m := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, Nat.sub_add_cancel (hdeg d hd)]
        rfl
      rw [hpow_eq] at q0123
      exact le_trans q0123
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM_nn hM_le _) (pow_nonneg hM_nn m))
    calc (su2ExpTerm (d 0) (a 0)).norm * (su2ExpTerm (d 1) (a 1)).norm *
          (su2ExpTerm (d 2) (a 2)).norm * (su2ExpTerm (d 3) (a 3)).norm
        ≤ multiTaylorCoeff d * ((1 / 4 : ℝ) ^ (multiDeg d - m) * M ^ m) :=
          le_trans hprod_le (mul_le_mul_of_nonneg_left hr_le (multiTaylorCoeff_nonneg d))
      _ = (multiTaylorCoeff d * (1 / 4 : ℝ) ^ (multiDeg d - m)) * M ^ m := by ring
  have hC_nn : 0 ≤ C := le_trans (Finset.sum_nonneg fun d _ =>
    mul_nonneg (multiTaylorCoeff_nonneg d) (pow_nonneg (by norm_num) _)) hC
  calc |(∑ d ∈ S, plaquetteMultiTerm V d a).w|
      ≤ (∑ d ∈ S, plaquetteMultiTerm V d a).norm := SU2Quat.abs_w_le_norm _
    _ ≤ ∑ d ∈ S, (plaquetteMultiTerm V d a).norm := SU2Quat.norm_sum_le S _
    _ ≤ ∑ d ∈ S, (multiTaylorCoeff d * (1 / 4 : ℝ) ^ (multiDeg d - m)) * M ^ m :=
        Finset.sum_le_sum hterm
    _ = (∑ d ∈ S, multiTaylorCoeff d * (1 / 4 : ℝ) ^ (multiDeg d - m)) * M ^ m :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ C * M ^ m := mul_le_mul_of_nonneg_right hC (pow_nonneg hM_nn m)
    _ ≤ C * (∑ k : Fin 4, linkNorm (a k) ^ m) := mul_le_mul_of_nonneg_left hMm_le hC_nn

/-- **Sharp single-plaquette odd remainder bound (`8 → 7/5`):**
    `|wilsonPlaquetteRemOdd V a| ≤ (7 / 5) * ∑_{k : Fin 4} ‖a_k‖³` for `‖a_k‖ ≤ 1/4`. -/
theorem abs_wilsonPlaquetteRemOdd_le_tight
    (V : Fin 4 → SU2Quat) (hV : ∀ k : Fin 4, (V k).IsUnit)
    (a : Fin 4 → Fin 3 → ℝ) (ha : ∀ k : Fin 4, linkNorm (a k) ≤ 1 / 4) :
    |wilsonPlaquetteRemOdd V a| ≤ (7 / 5 : ℝ) * (∑ k : Fin 4, linkNorm (a k) ^ 3) := by
  unfold wilsonPlaquetteRemOdd
  rw [abs_neg]
  exact abs_sum_plaquetteMultiTerm_w_le_quarter V hV a ha _ 3
    (fun _ hd => (Finset.mem_filter.mp hd).2.1) sum_odd_ge3_quarter_le

/-- **Sharp single-plaquette even remainder bound (`8 → 7/10`):**
    `|wilsonPlaquetteRemEven V a| ≤ (7 / 10) * ∑_{k : Fin 4} ‖a_k‖⁴` for `‖a_k‖ ≤ 1/4`. -/
theorem abs_wilsonPlaquetteRemEven_le_tight
    (V : Fin 4 → SU2Quat) (hV : ∀ k : Fin 4, (V k).IsUnit)
    (a : Fin 4 → Fin 3 → ℝ) (ha : ∀ k : Fin 4, linkNorm (a k) ≤ 1 / 4) :
    |wilsonPlaquetteRemEven V a| ≤ (7 / 10 : ℝ) * (∑ k : Fin 4, linkNorm (a k) ^ 4) := by
  unfold wilsonPlaquetteRemEven
  rw [abs_neg]
  exact abs_sum_plaquetteMultiTerm_w_le_quarter V hV a ha _ 4
    (fun _ hd => (Finset.mem_filter.mp hd).2.1) sum_even_ge4_quarter_le

/-- **Sharp single-plaquette total remainder bound:**
    `|wilsonPlaquetteRem V a| ≤ (7/5) ∑ ‖a_k‖³ + (7/10) ∑ ‖a_k‖⁴` for `‖a_k‖ ≤ 1/4`. -/
theorem abs_wilsonPlaquetteRem_le_tight
    (V : Fin 4 → SU2Quat) (hV : ∀ k : Fin 4, (V k).IsUnit)
    (a : Fin 4 → Fin 3 → ℝ) (ha : ∀ k : Fin 4, linkNorm (a k) ≤ 1 / 4) :
    |wilsonPlaquetteRem V a| ≤
      (7 / 5 : ℝ) * (∑ k : Fin 4, linkNorm (a k) ^ 3) +
      (7 / 10 : ℝ) * (∑ k : Fin 4, linkNorm (a k) ^ 4) := by
  rw [wilsonPlaquetteRem_eq_odd_add_even]
  exact le_trans (abs_add_le _ _)
    (add_le_add (abs_wilsonPlaquetteRemOdd_le_tight V hV a ha)
      (abs_wilsonPlaquetteRemEven_le_tight V hV a ha))

/-- For all `β ≥ 324`, `shrinkingCutoff β = β^(-3/8) ≤ 1/4` (since `4⁸ = 65536 ≤ 34012224 = 324³`). -/
theorem shrinkingCutoff_le_quarter {β : ℝ} (hβ : 324 ≤ β) :
    shrinkingCutoff β ≤ 1 / 4 := by
  have hβpos : 0 < β := by linarith
  unfold shrinkingCutoff
  rw [Real.rpow_neg hβpos.le, inv_eq_one_div]
  have h4_le : (4 : ℝ) ≤ β ^ (3 / 8 : ℝ) := by
    have hpow : (4 : ℝ) ^ 8 ≤ β ^ 3 := by
      have : (4 : ℝ) ^ 8 ≤ 324 ^ 3 := by norm_num
      have h3 : (324 : ℝ) ^ 3 ≤ β ^ 3 := pow_le_pow_left₀ (by norm_num) hβ 3
      linarith
    have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [← Real.rpow_natCast (4 : ℝ) 8, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast β 3, ← Real.rpow_mul hβpos.le] at hr
    norm_num at hr
    exact hr
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4_le

/-- **Tight cell-level odd bound (`k3 = 42/5 = 8.4`):**
    `|cellWilsonRemOdd S β a| ≤ ((42 / 5) * β) * ∑ ‖a_i‖³` on `Ω_sf(δ)` (`0 ≤ δ ≤ 1/4`). -/
theorem cellWilsonRemOdd_bound_tight {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδq : δ ≤ 1 / 4)
    {a : CellFluct} (ha : a ∈ cellSmallFieldDomain δ) :
    |cellWilsonRemOdd S β a| ≤ ((42 / 5 : ℝ) * β) * (∑ i : Fin 45, linkNorm (a i) ^ 3) := by
  unfold cellWilsonRemOdd
  rw [abs_mul, abs_of_nonneg hβ]
  have h1 : |∑ p : P, wilsonPlaquetteRemOdd (S.bg p) (cellPlaqFluct S p a)| ≤
      ∑ p : P, (7 / 5 : ℝ) * (∑ k : Fin 4, linkNorm (cellPlaqFluct S p a k) ^ 3) :=
    le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ =>
      abs_wilsonPlaquetteRemOdd_le_tight (S.bg p) (S.bg_isUnit p) (cellPlaqFluct S p a)
        (fun k => le_trans (linkNorm_cellPlaqFluct_le S p hδ0 ha k) hδq))
  rw [← Finset.mul_sum] at h1
  have h2 := le_trans h1
    (mul_le_mul_of_nonneg_left (sum_plaq_linkNorm_pow_le S 3 (by omega) a) (by norm_num))
  have h3 := mul_le_mul_of_nonneg_left h2 hβ
  linarith

/-- **Tight cell-level total polynomial bound (`k3 = 42/5, k4 = 21/5`):**
    `|cellWilsonActionRem S β a| ≤ ((42/5) * β) ∑ ‖a_i‖³ + ((21/5) * β) ∑ ‖a_i‖⁴`
    on `Ω_sf(δ)` (`0 ≤ δ ≤ 1/4`). -/
theorem cellWilsonActionRem_poly_bound_tight {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδq : δ ≤ 1 / 4)
    {a : CellFluct} (ha : a ∈ cellSmallFieldDomain δ) :
    |cellWilsonActionRem S β a| ≤
      ((42 / 5 : ℝ) * β) * (∑ i : Fin 45, linkNorm (a i) ^ 3) +
      ((21 / 5 : ℝ) * β) * (∑ i : Fin 45, linkNorm (a i) ^ 4) := by
  unfold cellWilsonActionRem
  rw [abs_mul, abs_of_nonneg hβ]
  have h1 : |∑ p : P, wilsonPlaquetteRem (S.bg p) (cellPlaqFluct S p a)| ≤
      (∑ p : P, (7 / 5 : ℝ) * (∑ k : Fin 4, linkNorm (cellPlaqFluct S p a k) ^ 3)) +
      (∑ p : P, (7 / 10 : ℝ) * (∑ k : Fin 4, linkNorm (cellPlaqFluct S p a k) ^ 4)) := by
    rw [← Finset.sum_add_distrib]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ =>
      abs_wilsonPlaquetteRem_le_tight (S.bg p) (S.bg_isUnit p) (cellPlaqFluct S p a)
        (fun k => le_trans (linkNorm_cellPlaqFluct_le S p hδ0 ha k) hδq))
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h1
  have h3 := mul_le_mul_of_nonneg_left (sum_plaq_linkNorm_pow_le S 3 (by omega) a) (by norm_num : (0 : ℝ) ≤ 7 / 5)
  have h4 := mul_le_mul_of_nonneg_left (sum_plaq_linkNorm_pow_le S 4 (by omega) a) (by norm_num : (0 : ℝ) ≤ 7 / 10)
  have hcomb : |∑ p : P, wilsonPlaquetteRem (S.bg p) (cellPlaqFluct S p a)| ≤
      (42 / 5 : ℝ) * (∑ i : Fin 45, linkNorm (a i) ^ 3) +
      (21 / 5 : ℝ) * (∑ i : Fin 45, linkNorm (a i) ^ 4) := by linarith
  have hm := mul_le_mul_of_nonneg_left hcomb hβ
  linarith

/-- **Tight cell-level even bound (`k4 = 21/5 = 4.2`):**
    `|cellWilsonRemEven S β a| ≤ ((21/5) * β) ∑ ‖a_i‖⁴ + (1/10) ∑ ‖a_i‖²`
    on `Ω_sf(δ)` (`0 ≤ δ ≤ 1/4`). -/
theorem cellWilsonRemEven_bound_tight {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδq : δ ≤ 1 / 4)
    {a : CellFluct} (ha : a ∈ cellSmallFieldDomain δ) :
    |cellWilsonRemEven S β a| ≤
      ((21 / 5 : ℝ) * β) * (∑ i : Fin 45, linkNorm (a i) ^ 4) +
      (1 / 10 : ℝ) * (∑ i : Fin 45, linkNorm (a i) ^ 2) := by
  have hδ1 : δ ≤ 1 := by linarith
  unfold cellWilsonRemEven
  have htri : |β * (∑ p : P, wilsonPlaquetteRemEven (S.bg p) (cellPlaqFluct S p a)) -
      Real.log (cellHaarJacobian a)| ≤
      |β * (∑ p : P, wilsonPlaquetteRemEven (S.bg p) (cellPlaqFluct S p a))| +
        |Real.log (cellHaarJacobian a)| := abs_sub _ _
  have hact : |β * (∑ p : P, wilsonPlaquetteRemEven (S.bg p) (cellPlaqFluct S p a))| ≤
      ((21 / 5 : ℝ) * β) * (∑ i : Fin 45, linkNorm (a i) ^ 4) := by
    rw [abs_mul, abs_of_nonneg hβ]
    have h1 : |∑ p : P, wilsonPlaquetteRemEven (S.bg p) (cellPlaqFluct S p a)| ≤
        ∑ p : P, (7 / 10 : ℝ) * (∑ k : Fin 4, linkNorm (cellPlaqFluct S p a k) ^ 4) :=
      le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ =>
        abs_wilsonPlaquetteRemEven_le_tight (S.bg p) (S.bg_isUnit p) (cellPlaqFluct S p a)
          (fun k => le_trans (linkNorm_cellPlaqFluct_le S p hδ0 ha k) hδq))
    rw [← Finset.mul_sum] at h1
    have h2 := le_trans h1
      (mul_le_mul_of_nonneg_left (sum_plaq_linkNorm_pow_le S 4 (by omega) a) (by norm_num))
    have h3 := mul_le_mul_of_nonneg_left h2 hβ
    linarith
  -- Reuse the `≤ (1/10) ∑ ‖a_i‖²` Haar Jacobian bound via `cellWilsonRemEven_bound` at `β = 0`!
  have hlog_abs : |Real.log (cellHaarJacobian a)| ≤
      (1 / 10 : ℝ) * (∑ i : Fin 45, linkNorm (a i) ^ 2) := by
    have h0 := cellWilsonRemEven_bound S (β := 0) le_rfl hδ0 hδ1 ha
    unfold cellWilsonRemEven at h0
    simp only [zero_mul, mul_zero, zero_sub, abs_neg, zero_add] at h0
    exact h0
  linarith

-- ============================================================================
-- Section 3: Headline Zero-Integrability-Hypothesis & Tight-Constant Theorems
-- ============================================================================

/-- **Headline Unconditional Single-Cell Wilson Fluctuation Extraction:**
    Zero `hInt*` hypotheses, zero abstract `k3, k4` parameters (uses concrete
    `k3 = 42/5 = 8.4`, `k4 = 21/5 = 4.2`), arbitrary unit-quaternion background
    `V_p ∈ SU(2)^4`, and any symmetric fluctuation Hessian `H ≥ lam_min I` (`lam_min > 0`)! -/
theorem concreteWilsonCell_log_polymer_bound_unconditional
    {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {H : Matrix (Fin 135) (Fin 135) ℝ} (hH : H.IsHermitian)
    {lam_min β M_cell : ℝ}
    (hlam : 0 < lam_min)
    (hSpec : ∀ x : Fin 135 → ℝ, lam_min * (∑ p : Fin 135, x p ^ 2) ≤
      ∑ p : Fin 135, x p * (H.mulVec x p))
    (hβ_lo : 324 ≤ β) (hβ_k : (180 * ((42 / 5 : ℝ) + 21 / 5)) ^ 8 ≤ β)
    (hβ_smallZ :
      let C_op := 1 / Real.sqrt lam_min
      let C_2 := corrTwoLoopConst C_op (42 / 5) (21 / 5)
      let C_tail := 50960793600 * C_op ^ 12
      let C_cub := corrWilsonCubicConst * ((42 / 5 : ℝ) + 21 / 5) ^ 3 * C_op ^ 9 +
        corrHaarCubicConst * C_op ^ 6
      2 * (C_2 + (C_tail + C_cub / 3)) ≤ β)
    (hM : let C_op := 1 / Real.sqrt lam_min
          let C_2 := corrTwoLoopConst C_op (42 / 5) (21 / 5)
          let C_tail := 50960793600 * C_op ^ 12
          let C_cub := corrWilsonCubicConst * ((42 / 5 : ℝ) + 21 / 5) ^ 3 * C_op ^ 9 +
            corrHaarCubicConst * C_op ^ 6
          let C_err := C_tail + C_cub / 3
          C_err + (C_2 + C_err) ^ 2 / Real.sqrt β ≤ M_cell) :
    |Real.log (cellRelFluctIntegral (correlatedCellGaussian (invSqrtHessian hH β))
        (shrinkingCutoff β) (cellWilsonActionRem S β)) -
        cellTwoLoopCumulant (correlatedCellGaussian (invSqrtHessian hH β))
          (shrinkingCutoff β) (cellWilsonActionRem S β) (cellWilsonRemEven S β)| ≤
      M_cell / β ^ (3 / 2 : ℝ) := by
  have hβ1 : 1 ≤ β := by linarith
  have hβ0 : 0 ≤ β := by linarith
  have hδ0 : 0 ≤ shrinkingCutoff β := (shrinkingCutoff_pos hβ1).le
  have hδq : shrinkingCutoff β ≤ 1 / 4 := shrinkingCutoff_le_quarter hβ_lo
  have hδ1 : shrinkingCutoff β ≤ 1 := by linarith
  exact hessianFluctuation_log_polymer_bound hH hlam hSpec hβ_lo hβ_k
    (by norm_num : (0 : ℝ) ≤ 42 / 5) (by norm_num : (0 : ℝ) ≤ 21 / 5) hβ_smallZ
    (cellWilsonActionRem S β) (cellWilsonRemOdd S β) (cellWilsonRemEven S β)
    (fun a _ => cellWilson_split S β a)
    (cellWilsonRemOdd_neg S β)
    (fun a ha => cellWilsonActionRem_poly_bound_tight S hβ0 hδ0 hδq ha)
    (fun a ha => cellWilsonRemEven_bound_tight S hβ0 hδ0 hδq ha)
    (fun a ha => cellWilsonRemOdd_bound_tight S hβ0 hδ0 hδq ha)
    (integrableOn_exp_neg_cellTotalNonGauss _ S hβ0 hδ0 hδ1)
    (integrableOn_cellWilsonRemOdd _ S hβ0 hδ0 hδ1)
    (integrableOn_cellWilsonRemEven _ S hβ0 hδ0 hδ1)
    (integrableOn_cellTotalNonGauss_sq _ S hβ0 hδ0 hδ1)
    (integrableOn_cellTotalNonGauss_abs_cube _ S hβ0 hδ0 hδ1)
    hM

/-- **Tight Non-Vacuity Witness at Session 1's Flat Coercivity Floor (`lam_min = 117/1000`, `k3 = 42/5, k4 = 21/5`):**
    Cuts `(180 * (k3 + k4))⁸` by `~1.1 × 10⁷×` (from `8.0 × 10³³` down to `7.0 × 10²⁶`). -/
theorem concreteWilsonCell_nonvacuity_flat_floor_tight :
    ∃ (β₀ M_cell : ℝ), 1 ≤ β₀ ∧ 0 < M_cell ∧
      ∀ β : ℝ, β₀ ≤ β →
        324 ≤ β ∧
        (180 * ((42 / 5 : ℝ) + 21 / 5)) ^ 8 ≤ β ∧
        (let C_op := 1 / Real.sqrt (117 / 1000 : ℝ)
         let C_2 := corrTwoLoopConst C_op (42 / 5) (21 / 5)
         let C_tail := 50960793600 * C_op ^ 12
         let C_cub := corrWilsonCubicConst * ((42 / 5 : ℝ) + 21 / 5) ^ 3 * C_op ^ 9 +
           corrHaarCubicConst * C_op ^ 6
         2 * (C_2 + (C_tail + C_cub / 3)) ≤ β) ∧
        (let C_op := 1 / Real.sqrt (117 / 1000 : ℝ)
         let C_2 := corrTwoLoopConst C_op (42 / 5) (21 / 5)
         let C_tail := 50960793600 * C_op ^ 12
         let C_cub := corrWilsonCubicConst * ((42 / 5 : ℝ) + 21 / 5) ^ 3 * C_op ^ 9 +
           corrHaarCubicConst * C_op ^ 6
         let C_err := C_tail + C_cub / 3
         C_err + (C_2 + C_err) ^ 2 / Real.sqrt β ≤ M_cell) :=
  hessianFluctuation_nonvacuity_large_beta (by norm_num : (0 : ℝ) < 117 / 1000)
    (by norm_num : (0 : ℝ) ≤ 42 / 5) (by norm_num : (0 : ℝ) ≤ 21 / 5)

/-- **Tight Non-Vacuity Witness at Session 1's Perturbed Coercivity Floor (`lam_min = 67/1000`, `k3 = 42/5, k4 = 21/5`):** -/
theorem concreteWilsonCell_nonvacuity_perturbed_floor_tight :
    ∃ (β₀ M_cell : ℝ), 1 ≤ β₀ ∧ 0 < M_cell ∧
      ∀ β : ℝ, β₀ ≤ β →
        324 ≤ β ∧
        (180 * ((42 / 5 : ℝ) + 21 / 5)) ^ 8 ≤ β ∧
        (let C_op := 1 / Real.sqrt (67 / 1000 : ℝ)
         let C_2 := corrTwoLoopConst C_op (42 / 5) (21 / 5)
         let C_tail := 50960793600 * C_op ^ 12
         let C_cub := corrWilsonCubicConst * ((42 / 5 : ℝ) + 21 / 5) ^ 3 * C_op ^ 9 +
           corrHaarCubicConst * C_op ^ 6
         2 * (C_2 + (C_tail + C_cub / 3)) ≤ β) ∧
        (let C_op := 1 / Real.sqrt (67 / 1000 : ℝ)
         let C_2 := corrTwoLoopConst C_op (42 / 5) (21 / 5)
         let C_tail := 50960793600 * C_op ^ 12
         let C_cub := corrWilsonCubicConst * ((42 / 5 : ℝ) + 21 / 5) ^ 3 * C_op ^ 9 +
           corrHaarCubicConst * C_op ^ 6
         let C_err := C_tail + C_cub / 3
         C_err + (C_2 + C_err) ^ 2 / Real.sqrt β ≤ M_cell) :=
  hessianFluctuation_nonvacuity_large_beta (by norm_num : (0 : ℝ) < 67 / 1000)
    (by norm_num : (0 : ℝ) ≤ 42 / 5) (by norm_num : (0 : ℝ) ≤ 21 / 5)

end MathIR.YM.BlockSpinWilsonIntegrabilityAndTightBounds
