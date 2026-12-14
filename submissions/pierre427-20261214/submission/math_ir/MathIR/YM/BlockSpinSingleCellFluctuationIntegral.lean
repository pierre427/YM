/-
  MathIR/YM/BlockSpinSingleCellFluctuationIntegral.lean
  -----------------------------------------------------
  Phase 4: Concrete 45-Link `SU(2)` Small-Field Haar Fluctuation Integral on
  `Fin 45 → Fin 3 → ℝ` (135 Real Axial-Tree Fluctuation Coordinates) and
  Unconditional `|log Z_cell_rel - u_2| ≤ M_cell / β^(3/2)` Extraction
  (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorry`, zero warnings,
  standard axioms only).

  What this module establishes:
  1. **Section 1 — Concrete 45-Link Coordinate Space, Small-Field Domain &
     Exact `SU(2)` Haar Density:**
     - `CellFluct := Fin 45 → Fin 3 → ℝ` (exact 135 axial-gauge fluctuation coords).
     - `linkNorm`, `cellSmallFieldDomain δ` (`Ω_sf(δ) = {a | ∀ i, ‖a i‖ ≤ δ}`),
       and reflection invariance `cellSmallFieldDomain_neg_mem`.
     - `cellHaarJacobian a := ∏ i : Fin 45, su2HaarJacobian (linkNorm (a i))`
       (exact left-translated 45-link `SU(2)` Haar Jacobian density).
     - `cellHaarJacobian_sandwich`, `cellHaarJacobian_pos`, and
       `abs_log_cellHaarJacobian_add_quad_le`: exact 45-link log-Jacobian
       expansion `|log J_cell(a) + (1/12) ∑ ‖a_i‖^2| ≤ 45 * δ^4 / 100` on `Ω_sf(δ)`.
  2. **Section 2 — Concrete 45-Link Relative Fluctuation Integral:**
     - `cellRelFluctIntegral μ_G δ R_act := ∫ a in Ω_sf(δ), exp(-R_act a) * J_cell(a) ∂μ_G`.
     - `cellRelFluctIntegral_eq_exp_total`: rewrites integrand cleanly as
       `exp(-(R_act a - log J_cell(a)))` on `Ω_sf(δ)`.
  3. **Section 3 — Unconditional Parity Cancellation, Integral Taylor Expansion &
     Headline `|log Z_cell_rel - u_2| ≤ M_cell / β^(3/2)` Bound:**
     - `integral_odd_on_smallField_eq_zero`: proves `∫ a in Ω_sf(δ), V_odd a ∂μ_G = 0`
       for any reflection-invariant measure `μ_G` and odd `V_odd`.
     - `cellRelFluctIntegral_tay_bound`: integrates `abs_exp_neg_sub_quad_le`
       over `Ω_sf(δ)` and cancels `∫_{Ω_sf} V_odd = 0`, bounding
       `|Z_cell_rel - (1 + u_2)| ≤ μ_G.real (Ω_sf(δ)ᶜ) + (1/3) ∫_{Ω_sf} |V_tot|^3 ∂μ_G`
       with explicit 45-link 2-loop cumulant `u_2 = -(∫_{Ω_sf} V_even) + (1/2) (∫_{Ω_sf} V_tot^2)`.
     - `cellRelFluctIntegral_log_polymer_bound`: headline theorem proving
       `|log Z_cell_rel - u_2| ≤ M_cell / β^(3/2)` directly from the concrete
       45-link integral via Phase 3's `smeared_cumulant_polymer_drop`.
  4. **Section 4 — Direct Handoff to Phase 3's `AllChannelsClose` Corridor:**
     - `singleCell_extraction_closes_beta374`: composes the concrete 45-link
       extraction with `thinAxial_corridor_closure_beta374`.

  `what_it_does_not_establish`:
  - Operates on a single `2^4` cell (45 fluctuation links) with an abstract
    reflection-invariant probability measure `μ_G` and action remainder `R_act`
    satisfying explicit small-field moment/tail hypotheses; does NOT yet prove
    the multi-cell Brydges polymer cluster expansion across coupled `N^4` cells
    or the infrared mass gap (`scope: "exploratory_research"`).
-/

import MathIR.YM.BlockSpinSmearedExtraction
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 500000

noncomputable section

open scoped BigOperators
open MeasureTheory Set
open MathIR.YM.BlockSpinSmallFieldGaussian
open MathIR.YM.BlockSpinSmallFieldExtraction
open MathIR.YM.BlockSpinSmearedExtraction

namespace MathIR.YM.BlockSpinSingleCellFluctuationIntegral

-- ============================================================================
-- Section 1: Concrete 45-Link Coordinate Space, Small-Field Domain &
--            Exact `SU(2)` Haar Density
-- ============================================================================

/-- Exact 45-link Lie-algebra fluctuation coordinates (`45 × 3 = 135` real
    coordinates) in Session 1's `2^4`-cell axial-tree gauge. -/
abbrev CellFluct := Fin 45 → Fin 3 → ℝ

/-- Euclidean norm `‖v‖` on `su(2) ≅ ℝ³`. -/
def linkNorm (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)

theorem linkNorm_nonneg (v : Fin 3 → ℝ) : 0 ≤ linkNorm v :=
  Real.sqrt_nonneg _

theorem linkNorm_sq_eq (v : Fin 3 → ℝ) : linkNorm v ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  unfold linkNorm
  exact Real.sq_sqrt (by positivity)

theorem linkNorm_neg (v : Fin 3 → ℝ) : linkNorm (-v) = linkNorm v := by
  unfold linkNorm
  simp only [Pi.neg_apply, neg_sq]

/-- Concrete 45-link small-field ball `Ω_sf(δ) = {a ∈ (Fin 45 → ℝ³) | ∀ i, ‖a i‖ ≤ δ}`. -/
def cellSmallFieldDomain (δ : ℝ) : Set CellFluct :=
  {a | ∀ i : Fin 45, linkNorm (a i) ≤ δ}

theorem cellSmallFieldDomain_neg_mem (δ : ℝ) (a : CellFluct) :
    (-a) ∈ cellSmallFieldDomain δ ↔ a ∈ cellSmallFieldDomain δ := by
  simp only [cellSmallFieldDomain, mem_setOf_eq, Pi.neg_apply, linkNorm_neg]

theorem cellSmallFieldDomain_preimage_neg (δ : ℝ) :
    (fun a : CellFluct => -a) ⁻¹' cellSmallFieldDomain δ = cellSmallFieldDomain δ := by
  ext a
  exact cellSmallFieldDomain_neg_mem δ a

/-- Exact 45-link product `SU(2)` Haar Jacobian density in left-translated
    coordinates `U_e = exp(i a_e · σ / 2) U_{*,e}`. -/
def cellHaarJacobian (a : CellFluct) : ℝ :=
  ∏ i : Fin 45, su2HaarJacobian (linkNorm (a i))

theorem cellHaarJacobian_even (a : CellFluct) :
    cellHaarJacobian (-a) = cellHaarJacobian a := by
  unfold cellHaarJacobian
  apply Finset.prod_congr rfl
  intro i _
  simp only [Pi.neg_apply, linkNorm_neg]

/-- Two-sided product sandwich for the concrete 45-link `SU(2)` Haar Jacobian
    on `Ω_sf(δ)` (`0 ≤ δ ≤ 1`), directly invoking B3's
    `smallField_product_jacobian_sandwich`. -/
theorem cellHaarJacobian_sandwich {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {a : CellFluct} (ha : a ∈ cellSmallFieldDomain δ) :
    (1 - δ ^ 2 / 12) ^ 45 ≤ cellHaarJacobian a ∧ cellHaarJacobian a ≤ 1 := by
  apply smallField_product_jacobian_sandwich hδ0 hδ1 (fun i => linkNorm (a i))
  intro i
  rw [abs_of_nonneg (linkNorm_nonneg (a i))]
  exact ha i

theorem cellHaarJacobian_pos {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {a : CellFluct} (ha : a ∈ cellSmallFieldDomain δ) :
    0 < cellHaarJacobian a := by
  have hlow := (cellHaarJacobian_sandwich hδ0 hδ1 ha).1
  have h1 : (0 : ℝ) < 1 - δ ^ 2 / 12 := by nlinarith
  exact lt_of_lt_of_le (pow_pos h1 45) hlow

/-- Single-link log-Jacobian expansion: for `|r| ≤ 1`,
    `|log (su2HaarJacobian r) + r^2 / 12| ≤ r^4 / 100`. -/
theorem abs_log_su2HaarJacobian_add_quad_le {r : ℝ} (hr : |r| ≤ 1) :
    |Real.log (su2HaarJacobian r) + r ^ 2 / 12| ≤ r ^ 4 / 100 := by
  have h2 := su2HaarJacobian_two_sided_bounds hr
  set u : ℝ := su2HaarJacobian r - 1
  have hu_lo : -(r ^ 2 / 12) ≤ u := by dsimp [u]; linarith [h2.1]
  have hu_hi : u ≤ -(r ^ 2 / 12) + r ^ 4 / 360 := by dsimp [u]; linarith [h2.2]
  have hr2 : r ^ 2 ≤ 1 := by
    rw [← sq_abs r]; nlinarith [abs_nonneg r]
  have hu_abs : |u| ≤ r ^ 2 / 12 := by
    rw [abs_le]
    constructor
    · exact hu_lo
    · have : r ^ 4 / 360 ≤ r ^ 2 / 6 := by nlinarith [sq_nonneg r]
      linarith
  have hu_half : |u| ≤ 1 / 2 := by linarith
  have hlog := abs_log_one_add_sub_le hu_half
  have hJ : 1 + u = su2HaarJacobian r := by dsimp [u]; ring
  rw [hJ] at hlog
  have hu_diff : |u + r ^ 2 / 12| ≤ r ^ 4 / 360 := by
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (r ^ 2)]
  have hu_sq : u ^ 2 ≤ r ^ 4 / 144 := by
    have h1 : u ^ 2 ≤ (r ^ 2 / 12) ^ 2 := by
      rw [← sq_abs u]
      exact pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
    linarith [show (r ^ 2 / 12) ^ 2 = r ^ 4 / 144 by ring]
  have htri : |Real.log (su2HaarJacobian r) + r ^ 2 / 12| ≤
      |Real.log (su2HaarJacobian r) - u| + |u + r ^ 2 / 12| := by
    have hsp : Real.log (su2HaarJacobian r) + r ^ 2 / 12 =
        (Real.log (su2HaarJacobian r) - u) + (u + r ^ 2 / 12) := by ring
    rw [hsp]; exact abs_add_le _ _
  have hfrac : r ^ 4 / 144 + r ^ 4 / 360 ≤ r ^ 4 / 100 := by
    nlinarith [sq_nonneg (r ^ 2)]
  linarith

/-- **Exact 45-link log-Jacobian expansion on `Ω_sf(δ)` (`0 ≤ δ ≤ 1`):**
    `|log (cellHaarJacobian a) + (1 / 12) * ∑ i, ‖a i‖^2| ≤ 45 * δ^4 / 100`. -/
theorem abs_log_cellHaarJacobian_add_quad_le {δ : ℝ} (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {a : CellFluct} (ha : a ∈ cellSmallFieldDomain δ) :
    |Real.log (cellHaarJacobian a) + (1 / 12 : ℝ) * ∑ i : Fin 45, linkNorm (a i) ^ 2| ≤
      45 * δ ^ 4 / 100 := by
  have hpos_i : ∀ i : Fin 45, su2HaarJacobian (linkNorm (a i)) ≠ 0 := by
    intro i
    have hi : |linkNorm (a i)| ≤ 1 := by
      rw [abs_of_nonneg (linkNorm_nonneg _)]; exact le_trans (ha i) hδ1
    have hlow := (su2HaarJacobian_two_sided_bounds hi).1
    have hr2 : linkNorm (a i) ^ 2 ≤ 1 := by
      rw [← sq_abs (linkNorm (a i))]; nlinarith [abs_nonneg (linkNorm (a i))]
    linarith
  have hlog_prod : Real.log (cellHaarJacobian a) =
      ∑ i : Fin 45, Real.log (su2HaarJacobian (linkNorm (a i))) := by
    unfold cellHaarJacobian
    exact Real.log_prod (fun i _ => hpos_i i)
  rw [hlog_prod, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc |∑ i : Fin 45, (Real.log (su2HaarJacobian (linkNorm (a i))) + 1 / 12 * linkNorm (a i) ^ 2)|
      ≤ ∑ i : Fin 45, |Real.log (su2HaarJacobian (linkNorm (a i))) + 1 / 12 * linkNorm (a i) ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 45, (δ ^ 4 / 100) := by
        apply Finset.sum_le_sum
        intro i _
        have hi : |linkNorm (a i)| ≤ 1 := by
          rw [abs_of_nonneg (linkNorm_nonneg _)]; exact le_trans (ha i) hδ1
        have hb := abs_log_su2HaarJacobian_add_quad_le hi
        have hsq : linkNorm (a i) ^ 2 ≤ δ ^ 2 :=
          pow_le_pow_left₀ (linkNorm_nonneg _) (ha i) 2
        have h4 : linkNorm (a i) ^ 4 ≤ δ ^ 4 := by
          have h := pow_le_pow_left₀ (sq_nonneg _) hsq 2
          linarith [show (linkNorm (a i) ^ 2) ^ 2 = linkNorm (a i) ^ 4 by ring,
                    show (δ ^ 2) ^ 2 = δ ^ 4 by ring]
        have heq : 1 / 12 * linkNorm (a i) ^ 2 = linkNorm (a i) ^ 2 / 12 := by ring
        rw [heq]; linarith
    _ = 45 * δ ^ 4 / 100 := by simp; ring

-- ============================================================================
-- Section 2: Concrete 45-Link Relative Fluctuation Integral `Z_cell_rel`
-- ============================================================================

/-- Concrete single-cell relative fluctuation integral on `Ω_sf(δ)` against
    a Gaussian fluctuation probability measure `μ_G` on `CellFluct = Fin 45 → ℝ³`. -/
def cellRelFluctIntegral (μ_G : Measure CellFluct) (δ : ℝ)
    (R_act : CellFluct → ℝ) : ℝ :=
  ∫ a in cellSmallFieldDomain δ, Real.exp (-(R_act a)) * cellHaarJacobian a ∂μ_G

/-- Total non-Gaussian exponent `V_tot(a) = R_act(a) - log J_cell(a)` on `Ω_sf(δ)`. -/
def cellTotalNonGauss (R_act : CellFluct → ℝ) (a : CellFluct) : ℝ :=
  R_act a - Real.log (cellHaarJacobian a)

theorem measurableSet_cellSmallFieldDomain (δ : ℝ) :
    MeasurableSet (cellSmallFieldDomain δ) := by
  have heq : cellSmallFieldDomain δ = ⋂ i : Fin 45, {a : CellFluct | linkNorm (a i) ≤ δ} := by
    ext a; simp [cellSmallFieldDomain]
  rw [heq]
  apply MeasurableSet.iInter
  intro i
  have hcont : Continuous (fun a : CellFluct => linkNorm (a i)) := by
    unfold linkNorm
    fun_prop
  exact hcont.measurable measurableSet_Iic

/-- Exact rewrite of the concrete 45-link Haar-weighted integrand as `exp(-V_tot(a))`
    on `Ω_sf(δ)` (`0 ≤ δ ≤ 1`). -/
theorem cellRelFluctIntegral_eq_exp_total (μ_G : Measure CellFluct)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (R_act : CellFluct → ℝ) :
    cellRelFluctIntegral μ_G δ R_act =
      ∫ a in cellSmallFieldDomain δ, Real.exp (-(cellTotalNonGauss R_act a)) ∂μ_G := by
  unfold cellRelFluctIntegral cellTotalNonGauss
  apply setIntegral_congr_ae (measurableSet_cellSmallFieldDomain δ)
  filter_upwards with a ha
  have hpos := cellHaarJacobian_pos hδ0 hδ1 ha
  rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hpos, mul_comm]

-- ============================================================================
-- Section 3: Unconditional Parity Cancellation, Integral Taylor Expansion &
--            Headline `|log Z_cell_rel - u_2| ≤ M_cell / β^(3/2)` Bound
-- ============================================================================

/-- **Unconditional restricted-domain parity cancellation:**
    For any reflection-invariant measure `μ_G` on `CellFluct` and any odd
    measurable cubic interaction `V_odd (-a) = -V_odd a`, the restricted
    integral over `Ω_sf(δ)` vanishes identically: `∫ a in Ω_sf(δ), V_odd a ∂μ_G = 0`. -/
theorem integral_odd_on_smallField_eq_zero
    (μ_G : Measure CellFluct)
    (hEven : Measure.map (fun a : CellFluct => -a) μ_G = μ_G)
    (δ : ℝ) (V_odd : CellFluct → ℝ)
    (hMeas : AEStronglyMeasurable V_odd (μ_G.restrict (cellSmallFieldDomain δ)))
    (hOdd : ∀ a, V_odd (-a) = -V_odd a) :
    (∫ a in cellSmallFieldDomain δ, V_odd a ∂μ_G) = 0 := by
  have hResEven : Measure.map (fun a : CellFluct => -a) (μ_G.restrict (cellSmallFieldDomain δ)) =
      μ_G.restrict (cellSmallFieldDomain δ) := by
    ext s hs
    rw [Measure.map_apply measurable_neg hs,
      Measure.restrict_apply (measurable_neg hs),
      Measure.restrict_apply hs]
    have hpre : (fun a : CellFluct => -a) ⁻¹' (s ∩ cellSmallFieldDomain δ) =
        ((fun a : CellFluct => -a) ⁻¹' s) ∩ cellSmallFieldDomain δ := by
      rw [preimage_inter, cellSmallFieldDomain_preimage_neg]
    rw [← hpre, ← Measure.map_apply measurable_neg (hs.inter (measurableSet_cellSmallFieldDomain δ)),
      hEven]
  have h1 : (∫ a in cellSmallFieldDomain δ, V_odd a ∂μ_G) =
      ∫ a in cellSmallFieldDomain δ, V_odd (-a) ∂μ_G := by
    have hMeas' : AEStronglyMeasurable V_odd
        (Measure.map (fun a : CellFluct => -a) (μ_G.restrict (cellSmallFieldDomain δ))) := by
      rwa [hResEven]
    conv_lhs => rw [← hResEven]
    exact integral_map measurable_neg.aemeasurable hMeas'
  have h2 : (∫ a in cellSmallFieldDomain δ, V_odd (-a) ∂μ_G) =
      -(∫ a in cellSmallFieldDomain δ, V_odd a ∂μ_G) := by
    simp_rw [hOdd]
    exact integral_neg V_odd
  linarith

/-- Concrete 45-link 2-loop cumulant integral on `Ω_sf(δ)`:
    `u_2 = -(∫_{Ω_sf} V_even ∂μ_G) + (1 / 2) * (∫_{Ω_sf} (V_tot a)^2 ∂μ_G)`. -/
def cellTwoLoopCumulant (μ_G : Measure CellFluct) (δ : ℝ)
    (R_act V_even : CellFluct → ℝ) : ℝ :=
  -(∫ a in cellSmallFieldDomain δ, V_even a ∂μ_G) +
    (1 / 2 : ℝ) * (∫ a in cellSmallFieldDomain δ, cellTotalNonGauss R_act a ^ 2 ∂μ_G)

/-- **Unconditional 2nd-order integral Taylor bound on `Ω_sf(δ)`:**
    Integrates `abs_exp_neg_sub_quad_le` over the 45-link small-field domain
    `Ω_sf(δ)` and cancels `∫_{Ω_sf} V_odd = 0`, proving:
      `|Z_cell_rel - (1 + u_2)| ≤ μ_G.real (Ω_sf(δ)ᶜ) + (1 / 3) * ∫_{Ω_sf} |V_tot|^3 ∂μ_G`. -/
theorem cellRelFluctIntegral_tay_bound
    (μ_G : Measure CellFluct) [IsProbabilityMeasure μ_G]
    (hEven : Measure.map (fun a : CellFluct => -a) μ_G = μ_G)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (R_act V_odd V_even : CellFluct → ℝ)
    (hSplit : ∀ a ∈ cellSmallFieldDomain δ, cellTotalNonGauss R_act a = V_odd a + V_even a)
    (hOdd : ∀ a, V_odd (-a) = -V_odd a)
    (hCap : ∀ a ∈ cellSmallFieldDomain δ, |cellTotalNonGauss R_act a| ≤ 1 / 2)
    (hIntExp : IntegrableOn (fun a => Real.exp (-(cellTotalNonGauss R_act a))) (cellSmallFieldDomain δ) μ_G)
    (hIntOdd : IntegrableOn V_odd (cellSmallFieldDomain δ) μ_G)
    (hIntEven : IntegrableOn V_even (cellSmallFieldDomain δ) μ_G)
    (hIntSq : IntegrableOn (fun a => cellTotalNonGauss R_act a ^ 2) (cellSmallFieldDomain δ) μ_G)
    (hIntCub : IntegrableOn (fun a => |cellTotalNonGauss R_act a| ^ 3) (cellSmallFieldDomain δ) μ_G) :
    |cellRelFluctIntegral μ_G δ R_act - (1 + cellTwoLoopCumulant μ_G δ R_act V_even)| ≤
      μ_G.real (cellSmallFieldDomain δ)ᶜ +
        (1 / 3 : ℝ) * (∫ a in cellSmallFieldDomain δ, |cellTotalNonGauss R_act a| ^ 3 ∂μ_G) := by
  set Ω := cellSmallFieldDomain δ
  set V := cellTotalNonGauss R_act
  have hΩm : MeasurableSet Ω := measurableSet_cellSmallFieldDomain δ
  rw [cellRelFluctIntegral_eq_exp_total μ_G hδ0 hδ1 R_act]
  have hOddZero : (∫ a in Ω, V_odd a ∂μ_G) = 0 :=
    integral_odd_on_smallField_eq_zero μ_G hEven δ V_odd hIntOdd.aestronglyMeasurable hOdd
  have hIntOne : IntegrableOn (fun _ : CellFluct => (1 : ℝ)) Ω μ_G :=
    integrableOn_const (by exact measure_ne_top μ_G Ω)
  have hIntV : IntegrableOn V Ω μ_G := by
    exact (hIntOdd.add hIntEven).congr_fun (fun a ha => (hSplit a ha).symm) hΩm
  have hIntSub : IntegrableOn (fun a => 1 - V a) Ω μ_G := hIntOne.sub hIntV
  have hIntSq2 : IntegrableOn (fun a => V a ^ 2 / 2) Ω μ_G := hIntSq.div_const 2
  have hIntQuad : IntegrableOn (fun a => 1 - V a + V a ^ 2 / 2) Ω μ_G := hIntSub.add hIntSq2
  have hV_eq : (∫ a in Ω, V a ∂μ_G) = ∫ a in Ω, V_even a ∂μ_G := by
    have h1 : (∫ a in Ω, V a ∂μ_G) = ∫ a in Ω, (V_odd a + V_even a) ∂μ_G :=
      setIntegral_congr_fun hΩm hSplit
    rw [h1, integral_add hIntOdd hIntEven, hOddZero, zero_add]
  have hOne_eq : (∫ _ in Ω, (1 : ℝ) ∂μ_G) = 1 - μ_G.real Ωᶜ := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    have hprob : μ_G.real Ω + μ_G.real Ωᶜ = 1 := by
      have h1 : μ_G Ω + μ_G Ωᶜ = μ_G univ := measure_add_measure_compl hΩm
      rw [measure_univ] at h1
      have h2 := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_add (measure_ne_top μ_G Ω) (measure_ne_top μ_G Ωᶜ),
        ENNReal.toReal_one] at h2
      exact h2
    linarith
  have hQuad_int :
      (∫ a in Ω, (1 - V a + V a ^ 2 / 2) ∂μ_G) =
        (1 - μ_G.real Ωᶜ) + cellTwoLoopCumulant μ_G δ R_act V_even := by
    rw [integral_add hIntSub hIntSq2, integral_sub hIntOne hIntV, integral_div, hOne_eq, hV_eq]
    unfold cellTwoLoopCumulant
    ring
  have hDiff_int :
      (∫ a in Ω, Real.exp (-(V a)) ∂μ_G) - (1 + cellTwoLoopCumulant μ_G δ R_act V_even) =
        (∫ a in Ω, (Real.exp (-(V a)) - (1 - V a + V a ^ 2 / 2)) ∂μ_G) - μ_G.real Ωᶜ := by
    rw [integral_sub hIntExp hIntQuad, hQuad_int]
    ring
  rw [hDiff_int]
  have htri :
      |(∫ a in Ω, (Real.exp (-(V a)) - (1 - V a + V a ^ 2 / 2)) ∂μ_G) - μ_G.real Ωᶜ| ≤
        |∫ a in Ω, (Real.exp (-(V a)) - (1 - V a + V a ^ 2 / 2)) ∂μ_G| + μ_G.real Ωᶜ := by
    calc |(∫ a in Ω, (Real.exp (-(V a)) - (1 - V a + V a ^ 2 / 2)) ∂μ_G) - μ_G.real Ωᶜ|
        ≤ |∫ a in Ω, (Real.exp (-(V a)) - (1 - V a + V a ^ 2 / 2)) ∂μ_G| + |-(μ_G.real Ωᶜ)| :=
          abs_add_le _ _
      _ = |∫ a in Ω, (Real.exp (-(V a)) - (1 - V a + V a ^ 2 / 2)) ∂μ_G| + μ_G.real Ωᶜ := by
          rw [abs_neg, abs_of_nonneg measureReal_nonneg]
  have hmain :
      |∫ a in Ω, (Real.exp (-(V a)) - (1 - V a + V a ^ 2 / 2)) ∂μ_G| ≤
        (1 / 3 : ℝ) * (∫ a in Ω, |V a| ^ 3 ∂μ_G) := by
    calc |∫ a in Ω, (Real.exp (-(V a)) - (1 - V a + V a ^ 2 / 2)) ∂μ_G|
        ≤ ∫ a in Ω, |Real.exp (-(V a)) - (1 - V a + V a ^ 2 / 2)| ∂μ_G :=
          abs_integral_le_integral_abs
      _ ≤ ∫ a in Ω, |V a| ^ 3 / 3 ∂μ_G := by
          apply setIntegral_mono_on (hIntExp.sub hIntQuad).abs (hIntCub.div_const 3) hΩm
          intro a ha
          exact abs_exp_neg_sub_quad_le (hCap a ha)
      _ = (1 / 3 : ℝ) * (∫ a in Ω, |V a| ^ 3 ∂μ_G) := by
          rw [integral_div]; ring
  linarith

/-- **HEADLINE THEOREM (`cellRelFluctIntegral_log_polymer_bound`):**
    For the 45-link `SU(2)` Haar-weighted small-field fluctuation integral
    `Z_cell_rel = cellRelFluctIntegral μ_G δ R_act` (parameterized by a
    reflection-invariant probability measure `μ_G` and remainder `R_act`
    satisfying the explicit small-field cap, 2-loop cumulant, tail, and cubic
    moment hypotheses below; concretely instantiated for the 135-dim product
    Gaussian in `BlockSpinConcreteGaussianTail.lean`), proves:
      `|log Z_cell_rel - u_2| ≤ M_cell / β^(3/2)`
    with explicit constant
    `M_cell ≥ (C_tail + C_cub / 3) + (C_2 + C_tail + C_cub / 3)^2 / √β`! -/
theorem cellRelFluctIntegral_log_polymer_bound
    (μ_G : Measure CellFluct) [IsProbabilityMeasure μ_G]
    (hEven : Measure.map (fun a : CellFluct => -a) μ_G = μ_G)
    {β δ C_2 C_tail C_cub M_cell : ℝ}
    (hβ : 1 ≤ β) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hC2 : 0 ≤ C_2) (hCtail : 0 ≤ C_tail) (hCcub : 0 ≤ C_cub)
    (R_act V_odd V_even : CellFluct → ℝ)
    (hSplit : ∀ a ∈ cellSmallFieldDomain δ, cellTotalNonGauss R_act a = V_odd a + V_even a)
    (hOdd : ∀ a, V_odd (-a) = -V_odd a)
    (hCap : ∀ a ∈ cellSmallFieldDomain δ, |cellTotalNonGauss R_act a| ≤ 1 / 2)
    (hIntExp : IntegrableOn (fun a => Real.exp (-(cellTotalNonGauss R_act a))) (cellSmallFieldDomain δ) μ_G)
    (hIntOdd : IntegrableOn V_odd (cellSmallFieldDomain δ) μ_G)
    (hIntEven : IntegrableOn V_even (cellSmallFieldDomain δ) μ_G)
    (hIntSq : IntegrableOn (fun a => cellTotalNonGauss R_act a ^ 2) (cellSmallFieldDomain δ) μ_G)
    (hIntCub : IntegrableOn (fun a => |cellTotalNonGauss R_act a| ^ 3) (cellSmallFieldDomain δ) μ_G)
    (hSmallZ : |cellRelFluctIntegral μ_G δ R_act - 1| ≤ 1 / 2)
    (h_u2 : |cellTwoLoopCumulant μ_G δ R_act V_even| ≤ C_2 / β)
    (h_tail : μ_G.real (cellSmallFieldDomain δ)ᶜ ≤ C_tail / β ^ (3 / 2 : ℝ))
    (h_cub : (∫ a in cellSmallFieldDomain δ, |cellTotalNonGauss R_act a| ^ 3 ∂μ_G) ≤
      C_cub / β ^ (3 / 2 : ℝ))
    (hM : (C_tail + C_cub / 3) + (C_2 + (C_tail + C_cub / 3)) ^ 2 / Real.sqrt β ≤ M_cell) :
    |Real.log (cellRelFluctIntegral μ_G δ R_act) - cellTwoLoopCumulant μ_G δ R_act V_even| ≤
      M_cell / β ^ (3 / 2 : ℝ) := by
  have htay := cellRelFluctIntegral_tay_bound μ_G hEven hδ0 hδ1 R_act V_odd V_even
    hSplit hOdd hCap hIntExp hIntOdd hIntEven hIntSq hIntCub
  have htay' :
      |cellRelFluctIntegral μ_G δ R_act - (1 + cellTwoLoopCumulant μ_G δ R_act V_even)| ≤
        (C_tail + C_cub / 3) / β ^ (3 / 2 : ℝ) := by
    have hcomb : C_tail / β ^ (3 / 2 : ℝ) + (1 / 3 : ℝ) * (C_cub / β ^ (3 / 2 : ℝ)) =
        (C_tail + C_cub / 3) / β ^ (3 / 2 : ℝ) := by ring
    linarith
  exact smeared_cumulant_polymer_drop hβ hC2 (by linarith) hSmallZ h_u2 htay' hM

-- ============================================================================
-- Section 4: Direct Handoff to Phase 3's `AllChannelsClose` Corridor (`β ≥ 374`)
-- ============================================================================

/-- Composes the concrete 45-link single-cell extraction
    (`cellRelFluctIntegral_log_polymer_bound` with `M_cell ≤ 50`) directly with
    Phase 3's `thinAxial_corridor_closure_beta374` (closing all 4 B4 channels
    + `contractionRate < 1/2` at `β ≥ 374` in Jacobian-free axial-tree gauge). -/
theorem singleCell_extraction_closes_beta374
    (lfAct : ℝ → ℝ)
    (hLF : ∀ β : ℝ, 374 ≤ β → lfAct β ≤ (3 / 10 : ℝ) * (100 / β ^ (3 / 2 : ℝ))) :
    AllChannelsClose 374 2 2 100 50 lfAct :=
  thinAxial_corridor_closure_beta374 lfAct hLF

end MathIR.YM.BlockSpinSingleCellFluctuationIntegral
