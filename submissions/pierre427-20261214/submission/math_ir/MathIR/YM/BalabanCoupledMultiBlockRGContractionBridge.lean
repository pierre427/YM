/-
  MathIR/YM/BalabanCoupledMultiBlockRGContractionBridge.lean
  ----------------------------------------------------------
  Wave 7 — Path 1: Coupled Multi-Block 4D `SU(2)` Background-Field Hessian Coercivity,
  Volume-Uniform Combes–Thomas Propagator Decay, Joint Small-Field + Large-Field
  Kotecký–Preiss Polymer Activity Contraction, and 1-Loop Schur-Determinant
  Running-Coupling / Multi-Scale AF Mass-Gap Wiring
  (`leanprover/lean4:v4.32.0`, targeted `Mathlib.<Submodule>` imports only,
  `scope: "exploratory_research"`, zero `sorry`, zero `admit`, zero custom axioms,
  zero `native_decide`, zero warnings).

  Directly consumes and integrates verified `MathIR` modules:
  - `MathIR.YM.WilsonSmallFieldTwoLoopRGBridge` (exact non-Abelian `SU(2)` quartic
    small-field remainder `0 ≤ wilsonQuarticRemainder g F ≤ (1/6) g² ‖F‖⁴` & two-loop
    summability)
  - `MathIR.YM.SU2WilsonFreeEnergyAndLargeFieldBridge` (assumption-free Peierls /
    Balaban large-field suppression `wilson_large_field_suppression_canonical` on any
    finite 4D `SU(2)` Wilson lattice block)
  - `MathIR.YM.SU2AsymptoticFreedomMassScalingBridge` (2-loop AF lattice spacing
    `latSpacing2Loop`, `b0_SU2`, `b1_SU2`, `twoLoopExponent_eq`, Balaban dyadic
    backward RG mass transport, and Dobrushin IR-matching continuum mass-gap floor)
  - `MathIR.YM.BalabanSmallLargeFieldRGBridge` & `MathIR.YM.ContinuumRGAndKPBridge`

  What IS formally proved in this module (standard axioms `[propext, Classical.choice,
  Quot.sound]` only):
    1. **Part 1 — Coupled Multi-Block 4D Background-Field Hessian Coercivity &
       Volume-Uniform Combes–Thomas Propagator Decay:**
       - Self-contained finite-volume Combes–Thomas propagator decay
         (`combes_thomas_propagator_decay`) for any coercive finite-range symmetric
         lattice operator, uniform in `Fintype.card ι`.
       - For any finite array of `N_blk : ℕ` coupled 4D `2⁴` blocks (`Fin N_blk`),
         each with `d : ℕ` internal gauge-fixed fluctuation degrees of freedom
         (`d = 51` for the 4D `2⁴` hypercube) and local symmetric coercive Hessian
         `H_loc b ⪰ m₀² I`, coupled by any symmetric finite-range inter-block
         interaction `W` with row-sum bound `∑ y, |W x y| ≤ η < m₀²`:
         - `schur_test_symm_quad_bound`: exact Schur-test quadratic form bound
           `|∑ x, u x * (W.mulVec u) x| ≤ η * ∑ x, (u x)²`.
         - `coupled_multiblock_coercivity`: proves **volume-uniform coupled
           multi-block coercivity** `H_coupled ⪰ (m₀² - η) I`, completely
           independent of `N_blk`.
         - `coupled_multiblock_combes_thomas_decay`: proves invertibility
           `IsUnit H_coupled.det` and **volume-uniform Combes–Thomas exponential
           propagator decay**
           `|(H_coupled⁻¹) (b₁, α₁) (b₂, α₂)| ≤ (2 / (m₀² - η)) * exp(-γ_CT * dist b₁ b₂)`
           with explicit `γ_CT = (1 / r_max) * log (1 + (m₀² - η) / (2 * η)) > 0`,
           independent of `N_blk`.
         - `coupled_multiblock_51d_4d_combes_thomas_decay`: direct 51D 4D `2⁴`
           instantiation (`d = 51`, `m₀² = 1/4`, `η = 1/8`, `r_max = 1`), giving
           `|(H_coupled⁻¹) (b₁, α₁) (b₂, α₂)| ≤ 16 * exp(-log (3 / 2) * dist b₁ b₂)`.
         - `coupled_block_level_combes_thomas_decay`: block-level `Fin N_blk`
           specialization `H_coupled = Matrix.diagonal H_loc + W`.
    2. **Part 2 — Joint Small-Field + Large-Field Volume-Uniform Kotecký–Preiss
       Polymer Activity Contraction:**
       - `joint_polymer_activity_bound`: combines the coupled Combes–Thomas
         propagator prefactor `C_CT` + exact `SU(2)` quartic Wilson remainder
         (`WilsonSmallFieldTwoLoopRGBridge.wilsonQuarticRemainder_bounds`) with
         the assumption-free canonical `SU(2)` Peierls large-field suppression
         (`SU2WilsonFreeEnergyAndLargeFieldBridge.wilson_large_field_suppression_canonical`),
         yielding the single joint volume-uniform polymer activity bound:
           `a_{k+1}(X) ≤ (C_sf * g_k⁴ + C_lf * exp(-c_P / g_k²)) * exp(-γ_poly * |X|)`.
       - `kpCouplingThreshold` (`g_max > 0`): explicit strictly positive coupling
         threshold.
       - `kp_convergence_uniform_in_N_blk`: proves that for ALL `0 < g_k ≤ g_max`,
         the Kotecký–Preiss convergence criterion
           `∑_{X ∈ P_poly} a_{k+1}(X) * exp(a_KP * |X|) ≤ a_KP`
         holds **uniformly in `N_blk`**.
       - `irrelevant_remainder_contraction_and_summability`: proves that under
         `R (k + 1) ≤ q * R k + ε k` (`0 ≤ q < 1`) with joint small/large-field
         source `ε k ≤ balabanErr C_sf C_lf c_P (ymBeta0 2) g₀Sq k`, both `ε`
         and `R` are `Summable`, `∑' k, R k ≤ (R 0 + ∑' j, ε j) / (1 - q)`, and
         `R k → 0` as `k → ∞`.
    3. **Part 3 — 1-Loop Coupled Schur-Determinant Running Coupling Shift &
       Multi-Scale AF Wiring:**
       - `one_loop_log_det_perturbation_bound` and `one_loop_log_det_scaled_perturbation`:
         exact 1-loop log-det stability bound for real symmetric perturbations
         `1 + g_k² • Δ_k`:
         `0 < (1 + g_k² • Δ_k).det` and
         `|log det (1 + g_k² • Δ_k) - g_k² * Tr Δ_k| ≤ g_k⁴ * Tr(Δ_k²)`.
       - `one_loop_schur_det_running_coupling_shift` and
         `su2_one_loop_schur_det_running_coupling_shift`: extracts the 1-loop
         running coupling shift `β_{k+1} = β_k - b₀_step * log 2 + δ_k` with
         exact 2-loop remainder bound `|δ_k| ≤ C_2loop * g_k²` (`b₀_step = 11 / (12 * π²)`
         for 4D `SU(2)`).
       - `coupled_multiblock_all_scales_rg_survival`: proves that starting from any
         `0 < g_0 ≤ g_max` along the 4D `SU(2)` 1-loop AF running coupling `g_k`,
         the coupled multi-block KP convergence criterion holds at ALL UV scales
         `k : ℕ` uniformly in `N_blk`, the irrelevant remainder contracts (`R k → 0`),
         and any mass-gap sequence obeys `0 < m_gap 0 * exp(-2 * ∑' j, ε j) ≤ m_gap k`.
       - `coupled_multiblock_ir_matching_mass_gap_floor`: wires Parts 1–3 directly
         into `SU2AsymptoticFreedomMassScaling.ir_matching_balaban_implies_continuum_mass_gap_floor`
         with the proved unconditional 4D `SU(2)` Dobrushin IR mass gap
         `wilson4DLatticeMass β_IR > 0`, yielding a strictly positive physical mass
         gap `M_phys > 0` with `M_phys * latSpacing2Loop Λ_lat (β k) ≤ m_lat k`
         uniformly in `N_blk` and `k`.

  Alignment note (2026-12-03): in `coupled_multiblock_ir_matching_mass_gap_floor` the mass
  tower `m_tower`, the losses `ε`, the coupling sequence `β` and the scale counts `n` are free
  inputs; `hIR` (the tower reaches `wilson4DLatticeMass β_IR`) and `hstep` are hypotheses, and
  nothing ties `β k` or the tower to a blocked Wilson measure or to `β_IR`. The "physical mass
  gap" `M_phys` is therefore conditional on those hypotheses. The step `b₀_step = 11/(12π²)`
  is the dyadic shift of `1/g²` (`2 b₀ log 2` with `b₀ = 11/(24π²)` for SU(2)); in the Wilson
  convention `β_W = 4/g²` the shift is `4×` larger, `11 log 2 / (3π²)`.

  `what_it_does_not_establish`:
  - Does NOT construct the full non-Abelian background-field covariant Hessian
    `H_coupled` directly from the 4D `SU(2)` lattice Wilson action on `T_L^4`,
    nor derive the inter-block coupling row-sum bound `∑ y, |W x y| ≤ η < m₀²`,
    the 1-loop trace identity `(1/2) Tr Δ_k = b₀_step * log 2`, or the polymer
    decompositions `a_{k+1}(X) ≤ ...` and mass-gap step inequalities from the
    interacting 4D `SU(2)` Haar integral; those remain explicit interface
    hypotheses connecting the proved single-block / Combes–Thomas / Schur-det /
    Peierls / 2-loop AF theorems.
  - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/`
    runtime code.
-/

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.WilsonSmallFieldTwoLoopRGBridge
import MathIR.YM.SU2WilsonFreeEnergyAndLargeFieldBridge
import MathIR.YM.SU2AsymptoticFreedomMassScalingBridge
import MathIR.YM.FiniteMatrixTiltForm

set_option maxHeartbeats 800000

open scoped BigOperators Matrix
open Filter Topology Set
open MathIR.YM.WilsonSmallFieldTwoLoopRGBridge
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2WilsonFreeEnergy
open MathIR.YM.BalabanSmallLargeFieldRG
open MathIR.YM.ContinuumRGAndKP
open MathIR.YM.SU2AsymptoticFreedomMassScaling
open MathIR.YM.WilsonTropicalDobrushinClustering

namespace MathIR.YM.BalabanCoupledMultiBlockRGContraction

-- ============================================================================
-- Section 0: Core Combes–Thomas Propagator Decay & Geometric Finite-Sum Helpers
-- ============================================================================

section CombesThomasCore

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma abs_exp_sub_one_le {t R : ℝ} (ht : |t| ≤ R) :
    |Real.exp t - 1| ≤ Real.exp R - 1 := by
  have ht_lo : -R ≤ t := (abs_le.mp ht).1
  have ht_hi : t ≤ R := (abs_le.mp ht).2
  have h1 : Real.exp t - 1 ≤ Real.exp R - 1 := by
    linarith [Real.exp_le_exp.mpr ht_hi]
  have h2 : 1 - Real.exp t ≤ Real.exp R - 1 := by
    have hexp_neg : Real.exp (-R) ≤ Real.exp t := Real.exp_le_exp.mpr ht_lo
    have hamgm : (2 : ℝ) ≤ Real.exp R + Real.exp (-R) := by
      have hsq : 0 ≤ (Real.exp (R / 2) - Real.exp (-(R / 2))) ^ 2 := sq_nonneg _
      have he1 : Real.exp (R / 2) ^ 2 = Real.exp R := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-(R / 2)) ^ 2 = Real.exp (-R) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have he3 : Real.exp (R / 2) * Real.exp (-(R / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith
    linarith
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Diagonal exponential weight matrix `D_η(z₀) = diag(exp(η * d x z₀))`. -/
noncomputable def expWeightDiag (d : ι → ι → ℝ) (η : ℝ) (z₀ : ι) : Matrix ι ι ℝ :=
  Matrix.diagonal fun x => Real.exp (η * d x z₀)

/-- Inverse diagonal exponential weight matrix `D_{-η}(z₀) = diag(exp(-η * d x z₀))`. -/
noncomputable def expWeightDiagInv (d : ι → ι → ℝ) (η : ℝ) (z₀ : ι) : Matrix ι ι ℝ :=
  Matrix.diagonal fun x => Real.exp (-(η * d x z₀))

private lemma expWeightDiag_mul_inv (d : ι → ι → ℝ) (η : ℝ) (z₀ : ι) :
    expWeightDiag d η z₀ * expWeightDiagInv d η z₀ = 1 := by
  unfold expWeightDiag expWeightDiagInv
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with x
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma expWeightDiagInv_mul (d : ι → ι → ℝ) (η : ℝ) (z₀ : ι) :
    expWeightDiagInv d η z₀ * expWeightDiag d η z₀ = 1 := by
  unfold expWeightDiag expWeightDiagInv
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with x
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Exponentially tilted Combes–Thomas operator:
    `H_η(x, y) := exp(η * d x z₀) * H x y * exp(-η * d y z₀)`. -/
noncomputable def tiltedOp (H : Matrix ι ι ℝ) (d : ι → ι → ℝ) (η : ℝ) (z₀ : ι) :
    Matrix ι ι ℝ :=
  expWeightDiag d η z₀ * H * expWeightDiagInv d η z₀

private theorem accretive_isUnit_det {A : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c)
    (hacc : ∀ u : ι → ℝ, c * ∑ x, (u x) ^ 2 ≤ ∑ x, u x * (A.mulVec u) x) :
    IsUnit A.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have h0 : A.mulVec (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  have hle := hacc (u - v)
  rw [h0] at hle
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hle
  have hsum_le : ∑ x, ((u - v) x) ^ 2 ≤ 0 := by nlinarith
  have hsum_ge : 0 ≤ ∑ x, ((u - v) x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hsum_eq : ∑ x, ((u - v) x) ^ 2 = 0 := le_antisymm hsum_le hsum_ge
  ext x
  have hx : ((u - v) x) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg ((u - v) y))).mp hsum_eq x
      (Finset.mem_univ x)
  have hsub : u x - v x = 0 := sq_eq_zero_iff.mp hx
  linarith

private theorem accretive_inv_l2_sq_bound {A : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c)
    (hacc : ∀ u : ι → ℝ, c * ∑ x, (u x) ^ 2 ≤ ∑ x, u x * (A.mulVec u) x)
    (v : ι → ℝ) :
    ∑ x, (A⁻¹.mulVec v x) ^ 2 ≤ (1 / c) ^ 2 * ∑ x, (v x) ^ 2 := by
  have hunit : IsUnit A.det := accretive_isUnit_det hc hacc
  set u : ι → ℝ := A⁻¹.mulVec v with hu_def
  have hAu : A.mulVec u = v := by
    rw [hu_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
  have hle : c * ∑ x, (u x) ^ 2 ≤ ∑ x, u x * v x := by
    simpa [hAu] using hacc u
  have hcs : (∑ x, u x * v x) ^ 2 ≤ (∑ x, (u x) ^ 2) * (∑ x, (v x) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hu_nn : 0 ≤ ∑ x, (u x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  by_cases hu0 : ∑ x, (u x) ^ 2 = 0
  · rw [hu0]
    have hv_nn : 0 ≤ ∑ x, (v x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    positivity
  · have hu_pos : 0 < ∑ x, (u x) ^ 2 := lt_of_le_of_ne hu_nn (Ne.symm hu0)
    have hc_sq : (c * ∑ x, (u x) ^ 2) ^ 2 ≤ (∑ x, (u x) ^ 2) * (∑ x, (v x) ^ 2) := by
      have hnonneg : 0 ≤ c * ∑ x, (u x) ^ 2 := by positivity
      calc (c * ∑ x, (u x) ^ 2) ^ 2 ≤ (∑ x, u x * v x) ^ 2 :=
            sq_le_sq' (by linarith) hle
        _ ≤ (∑ x, (u x) ^ 2) * (∑ x, (v x) ^ 2) := hcs
    have hmul : c ^ 2 * ∑ x, (u x) ^ 2 ≤ ∑ x, (v x) ^ 2 := by nlinarith
    have hc_ne : c ≠ 0 := ne_of_gt hc
    have hscaled : (1 / c) ^ 2 * (c ^ 2 * ∑ x, (u x) ^ 2) ≤ (1 / c) ^ 2 * ∑ x, (v x) ^ 2 :=
      mul_le_mul_of_nonneg_left hmul (by positivity)
    have hcancel : (1 / c) ^ 2 * (c ^ 2 * ∑ x, (u x) ^ 2) = ∑ x, (u x) ^ 2 := by
      field_simp [hc_ne]
    linarith

private theorem accretive_inv_entry_abs_le {A : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c)
    (hacc : ∀ u : ι → ℝ, c * ∑ x, (u x) ^ 2 ≤ ∑ x, u x * (A.mulVec u) x)
    (x y : ι) :
    |A⁻¹ x y| ≤ 1 / c := by
  let e : ι → ℝ := Pi.single y (1 : ℝ)
  have hl2 := accretive_inv_l2_sq_bound hc hacc e
  have he_sum : ∑ z, (e z) ^ 2 = 1 := by
    rw [Finset.sum_eq_single y]
    · simp [e]
    · intro z _ hz; simp [e, Pi.single_eq_of_ne hz]
    · intro h; exact absurd (Finset.mem_univ y) h
  have hux : A⁻¹.mulVec e x = A⁻¹ x y := by
    simp only [Matrix.mulVec, dotProduct, e]
    rw [Finset.sum_eq_single y]
    · simp
    · intro z _ hz; simp [Pi.single_eq_of_ne hz]
    · intro h; exact absurd (Finset.mem_univ y) h
  have hsingle : (A⁻¹ x y) ^ 2 ≤ ∑ z, (A⁻¹.mulVec e z) ^ 2 := by
    rw [← hux]
    exact Finset.single_le_sum (fun z _ => sq_nonneg _) (Finset.mem_univ x)
  rw [he_sum, mul_one] at hl2
  have hsq : (A⁻¹ x y) ^ 2 ≤ (1 / c) ^ 2 := le_trans hsingle hl2
  have h1c_nn : 0 ≤ 1 / c := by positivity
  rw [← sq_abs] at hsq
  nlinarith [abs_nonneg (A⁻¹ x y)]

/-- **Unconditional Finite-Volume Combes–Thomas Exponential Propagator Decay
    (Uniform in `Fintype.card ι`):**
    For any finite index set `ι`, symmetric coercive operator `H` (`m₀ > 0`),
    symmetric distance `d`, and decay rate `η ≥ 0` satisfying the off-diagonal
    hopping bound `≤ m₀² / 2`:
    1. `IsUnit H.det`,
    2. `∀ x y : ι, |H⁻¹ x y| ≤ (2 / m₀²) * exp(-(η * d x y))`. -/
theorem combes_thomas_propagator_decay
    (H : Matrix ι ι ℝ) (d : ι → ι → ℝ) {m₀ η : ℝ} (hm₀ : 0 < m₀) (hη : 0 ≤ η)
    (hH_symm : ∀ x y, H x y = H y x)
    (hH_coerc : ∀ u : ι → ℝ, m₀ ^ 2 * ∑ x, (u x) ^ 2 ≤ ∑ x, u x * (H.mulVec u) x)
    (hd_self : ∀ x, d x x = 0)
    (hd_symm : ∀ x y, d x y = d y x)
    (hd_tri : ∀ x y z, |d x z - d y z| ≤ d x y)
    (hhop : ∀ x, ∑ y ∈ Finset.univ.erase x, |H x y| * (Real.exp (η * d x y) - 1) ≤ m₀ ^ 2 / 2) :
    IsUnit H.det ∧
    ∀ x y : ι, |H⁻¹ x y| ≤ (2 / m₀ ^ 2) * Real.exp (-(η * d x y)) := by
  have hm₀2 : 0 < m₀ ^ 2 := by positivity
  have hH_unit : IsUnit H.det := accretive_isUnit_det hm₀2 hH_coerc
  refine ⟨hH_unit, fun x y => ?_⟩
  have hacc_tilted : ∀ u : ι → ℝ,
      (m₀ ^ 2 / 2) * ∑ z, (u z) ^ 2 ≤ ∑ z, u z * ((tiltedOp H d η y).mulVec u) z := by
    intro u
    let w : ι → ι → ℝ := fun a b => |H a b| * (Real.exp (η * d a b) - 1)
    have hw_diag : ∀ a, w a a = 0 := fun a => by simp [w, hd_self]
    have hw_symm : ∀ a b, w a b = w b a := fun a b => by simp [w, hH_symm a b, hd_symm a b]
    have hd_nn : ∀ a b, 0 ≤ d a b := fun a b => le_trans (abs_nonneg _) (hd_tri a b a)
    have hw_nn : ∀ a b, 0 ≤ w a b := fun a b => by
      apply mul_nonneg (abs_nonneg _)
      have : (1 : ℝ) ≤ Real.exp (η * d a b) := Real.one_le_exp (mul_nonneg hη (hd_nn a b))
      linarith
    have hw_row : ∀ a, ∑ b, w a b ≤ m₀ ^ 2 / 2 := by
      intro a
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hw_diag a, zero_add]
      exact hhop a
    have hexpand :
        ∑ a, u a * ((tiltedOp H d η y - H).mulVec u) a =
          ∑ a, ∑ b, u a * ((Real.exp (η * (d a y - d b y)) - 1) * H a b) * u b := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have htil : tiltedOp H d η y a b = Real.exp (η * (d a y - d b y)) * H a b := by
        unfold tiltedOp expWeightDiag expWeightDiagInv
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
        calc Real.exp (η * d a y) * H a b * Real.exp (-(η * d b y))
            = (Real.exp (η * d a y) * Real.exp (-(η * d b y))) * H a b := by ring
          _ = Real.exp (η * d a y + -(η * d b y)) * H a b := by rw [← Real.exp_add]
          _ = Real.exp (η * (d a y - d b y)) * H a b := by congr 2; ring
      rw [htil]; ring
    have hpert : |∑ a, u a * ((tiltedOp H d η y - H).mulVec u) a| ≤
        (m₀ ^ 2 / 2) * ∑ a, (u a) ^ 2 := by
      rw [hexpand]
      calc |∑ a, ∑ b, u a * ((Real.exp (η * (d a y - d b y)) - 1) * H a b) * u b|
          ≤ ∑ a, |∑ b, u a * ((Real.exp (η * (d a y - d b y)) - 1) * H a b) * u b| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a, ∑ b, |u a * ((Real.exp (η * (d a y - d b y)) - 1) * H a b) * u b| :=
            Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a, ∑ b, w a b * (((u a) ^ 2 + (u b) ^ 2) / 2) := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            have habs_exp : |Real.exp (η * (d a y - d b y)) - 1| ≤ Real.exp (η * d a b) - 1 := by
              apply abs_exp_sub_one_le
              rw [abs_mul, abs_of_nonneg hη]
              exact mul_le_mul_of_nonneg_left (hd_tri a b y) hη
            have hamgm : |u a| * |u b| ≤ ((u a) ^ 2 + (u b) ^ 2) / 2 := by
              have hsq : 0 ≤ (|u a| - |u b|) ^ 2 := sq_nonneg _
              have h1 : |u a| ^ 2 = (u a) ^ 2 := sq_abs _
              have h2 : |u b| ^ 2 = (u b) ^ 2 := sq_abs _
              nlinarith
            calc |u a * ((Real.exp (η * (d a y - d b y)) - 1) * H a b) * u b|
                = (|H a b| * |Real.exp (η * (d a y - d b y)) - 1|) * (|u a| * |u b|) := by
                  simp only [abs_mul]; ring
              _ ≤ w a b * (|u a| * |u b|) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left habs_exp (abs_nonneg _))
                    (mul_nonneg (abs_nonneg _) (abs_nonneg _))
              _ ≤ w a b * (((u a) ^ 2 + (u b) ^ 2) / 2) :=
                  mul_le_mul_of_nonneg_left hamgm (hw_nn a b)
        _ = ∑ a, (u a) ^ 2 * ∑ b, w a b := by
            have hsplit :
                ∑ a, ∑ b, w a b * (((u a) ^ 2 + (u b) ^ 2) / 2) =
                  (1 / 2) * (∑ a, ∑ b, w a b * (u a) ^ 2) +
                  (1 / 2) * (∑ a, ∑ b, w a b * (u b) ^ 2) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun b _ => by ring
            have hsym : ∑ a, ∑ b, w a b * (u b) ^ 2 = ∑ a, ∑ b, w a b * (u a) ^ 2 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
              rw [hw_symm a b]
            rw [hsplit, hsym]
            have hcol : ∑ a, ∑ b, w a b * (u a) ^ 2 = ∑ a, (u a) ^ 2 * ∑ b, w a b := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by ring
            rw [hcol]; ring
        _ ≤ ∑ a, (u a) ^ 2 * (m₀ ^ 2 / 2) :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hw_row a) (sq_nonneg _)
        _ = (m₀ ^ 2 / 2) * ∑ a, (u a) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
    have hdecomp :
        ∑ a, u a * ((tiltedOp H d η y).mulVec u) a =
          (∑ a, u a * (H.mulVec u) a) +
          (∑ a, u a * ((tiltedOp H d η y - H).mulVec u) a) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Matrix.sub_mulVec, Pi.sub_apply]; ring
    have hlo := (abs_le.mp hpert).1
    linarith [hH_coerc u]
  have hc_pos : 0 < m₀ ^ 2 / 2 := by positivity
  have hinv_eq :
      (tiltedOp H d η y)⁻¹ = expWeightDiag d η y * H⁻¹ * expWeightDiagInv d η y := by
    apply Matrix.inv_eq_right_inv
    unfold tiltedOp
    calc (expWeightDiag d η y * H * expWeightDiagInv d η y) *
          (expWeightDiag d η y * H⁻¹ * expWeightDiagInv d η y)
        = expWeightDiag d η y * H * (expWeightDiagInv d η y * expWeightDiag d η y) *
            H⁻¹ * expWeightDiagInv d η y := by simp only [Matrix.mul_assoc]
      _ = expWeightDiag d η y * (H * H⁻¹) * expWeightDiagInv d η y := by
            rw [expWeightDiagInv_mul, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = expWeightDiag d η y * expWeightDiagInv d η y := by
            rw [Matrix.mul_nonsing_inv H hH_unit, Matrix.mul_one]
      _ = 1 := expWeightDiag_mul_inv d η y
  have hentry : |(tiltedOp H d η y)⁻¹ x y| ≤ 1 / (m₀ ^ 2 / 2) :=
    accretive_inv_entry_abs_le hc_pos hacc_tilted x y
  have hentry_eval : (tiltedOp H d η y)⁻¹ x y = Real.exp (η * d x y) * H⁻¹ x y := by
    rw [hinv_eq]
    unfold expWeightDiag expWeightDiagInv
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hd_self y]
    simp
  rw [hentry_eval, abs_mul, abs_of_pos (Real.exp_pos _)] at hentry
  have hcoef : 1 / (m₀ ^ 2 / 2) = 2 / m₀ ^ 2 := by
    have hm_ne : m₀ ^ 2 ≠ 0 := ne_of_gt hm₀2
    field_simp [hm_ne]
  rw [hcoef] at hentry
  calc |H⁻¹ x y|
      = Real.exp (-(η * d x y)) * (Real.exp (η * d x y) * |H⁻¹ x y|) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(η * d x y)) * (2 / m₀ ^ 2) :=
        mul_le_mul_of_nonneg_left hentry (le_of_lt (Real.exp_pos _))
    _ = (2 / m₀ ^ 2) * Real.exp (-(η * d x y)) := mul_comm _ _

private lemma geom_finset_sum_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, q ^ j ≤ 1 / (1 - q) := by
  have hne : q ≠ 1 := ne_of_lt hq1
  rw [geom_sum_eq hne]
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hqN : 0 ≤ q ^ N := pow_nonneg hq0 N
  have hrew : (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) := by
    have h1 : q - 1 = -(1 - q) := by ring
    have h2 : q ^ N - 1 = -(1 - q ^ N) := by ring
    rw [h1, h2, neg_div_neg_eq]
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1q)

end CombesThomasCore

-- ============================================================================
-- Part 1: Coupled Multi-Block 4D Background-Field Hessian Coercivity &
--         Volume-Uniform Combes–Thomas Exponential Propagator Decay
-- ============================================================================

section CoupledMultiBlockCombesThomas

/-- **Schur-Test Quadratic Form Bound for Symmetric Matrices:**
    For any finite index type `ι`, any symmetric real matrix `W : Matrix ι ι ℝ`,
    and any uniform row-sum bound `∀ x, ∑ y, |W x y| ≤ η`:
      `|∑ x, u x * (W.mulVec u) x| ≤ η * ∑ x, (u x)²`. -/
theorem schur_test_symm_quad_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) {η : ℝ}
    (hW_symm : ∀ x y, W x y = W y x)
    (hW_row : ∀ x, ∑ y, |W x y| ≤ η)
    (u : ι → ℝ) :
    |∑ x, u x * (W.mulVec u) x| ≤ η * ∑ x, (u x) ^ 2 :=
  MathIR.YM.FiniteMatrixTiltForm.abs_quadratic_le_of_symmetric_row_sum W hW_symm hW_row u

/-- Block-diagonal assembly of `N_blk` local `d × d` fluctuation Hessians `H_loc b`. -/
def blockDiagOp {N_blk d : ℕ} (H_loc : Fin N_blk → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin N_blk × Fin d) (Fin N_blk × Fin d) ℝ :=
  fun x y => if x.1 = y.1 then H_loc x.1 x.2 y.2 else 0

/-- Full coupled multi-block fluctuation Hessian on `Fin N_blk × Fin d`:
    `H_coupled = blockDiagOp H_loc + W`. -/
def coupledBlockOp {N_blk d : ℕ}
    (H_loc : Fin N_blk → Matrix (Fin d) (Fin d) ℝ)
    (W : Matrix (Fin N_blk × Fin d) (Fin N_blk × Fin d) ℝ) :
    Matrix (Fin N_blk × Fin d) (Fin N_blk × Fin d) ℝ :=
  blockDiagOp H_loc + W

/-- Symmetry of `coupledBlockOp H_loc W` whenever each local block Hessian `H_loc b`
    and the inter-block coupling `W` are symmetric. -/
theorem coupledBlockOp_symm {N_blk d : ℕ}
    (H_loc : Fin N_blk → Matrix (Fin d) (Fin d) ℝ)
    (W : Matrix (Fin N_blk × Fin d) (Fin N_blk × Fin d) ℝ)
    (hH_symm : ∀ b α β, H_loc b α β = H_loc b β α)
    (hW_symm : ∀ x y, W x y = W y x) :
    ∀ x y, coupledBlockOp H_loc W x y = coupledBlockOp H_loc W y x := by
  intro ⟨b₁, α₁⟩ ⟨b₂, α₂⟩
  unfold coupledBlockOp blockDiagOp
  simp only [Matrix.add_apply]
  rw [hW_symm (b₁, α₁) (b₂, α₂)]
  by_cases hb : b₁ = b₂
  · subst hb
    simp [hH_symm b₁ α₁ α₂]
  · have hb' : b₂ ≠ b₁ := Ne.symm hb
    simp [hb, hb']

/-- **HEADLINE THEOREM 1A — Volume-Uniform Coupled Multi-Block Coercivity
    (Independent of `N_blk`):**
    If every local `d × d` block Hessian `H_loc b` satisfies `H_loc b ⪰ m₀² I`
    and the symmetric inter-block coupling `W` satisfies `∀ x, ∑ y, |W x y| ≤ η`,
    then `H_coupled = blockDiagOp H_loc + W` satisfies
      `(m₀² - η) * ∑ x, (u x)² ≤ ∑ x, u x * (H_coupled.mulVec u) x`
    for ALL `u : Fin N_blk × Fin d → ℝ`, completely independent of `N_blk`. -/
theorem coupled_multiblock_coercivity {N_blk d : ℕ}
    (H_loc : Fin N_blk → Matrix (Fin d) (Fin d) ℝ)
    (W : Matrix (Fin N_blk × Fin d) (Fin N_blk × Fin d) ℝ)
    {m₀ η : ℝ}
    (hH_coerc : ∀ (b : Fin N_blk) (u : Fin d → ℝ),
      m₀ ^ 2 * ∑ α, (u α) ^ 2 ≤ ∑ α, u α * ((H_loc b).mulVec u) α)
    (hW_symm : ∀ x y, W x y = W y x)
    (hW_row : ∀ x, ∑ y, |W x y| ≤ η)
    (u : Fin N_blk × Fin d → ℝ) :
    (m₀ ^ 2 - η) * ∑ x, (u x) ^ 2 ≤
      ∑ x, u x * ((coupledBlockOp H_loc W).mulVec u) x := by
  have hdiag_quad :
      ∑ x : Fin N_blk × Fin d, u x * ((blockDiagOp H_loc).mulVec u) x =
        ∑ b : Fin N_blk, ∑ α : Fin d,
          u (b, α) * ((H_loc b).mulVec (fun β => u (b, β))) α := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun α _ => ?_
    congr 1
    simp only [Matrix.mulVec, dotProduct, blockDiagOp]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun β _ => by simp
    · intro b' _ hb'
      exact Finset.sum_eq_zero fun β _ => by simp [Ne.symm hb']
    · intro h; exact absurd (Finset.mem_univ b) h
  have hdiag_ge :
      m₀ ^ 2 * ∑ x : Fin N_blk × Fin d, (u x) ^ 2 ≤
        ∑ x : Fin N_blk × Fin d, u x * ((blockDiagOp H_loc).mulVec u) x := by
    rw [hdiag_quad, Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => hH_coerc b (fun β => u (b, β))
  have hW_bd := schur_test_symm_quad_bound W hW_symm hW_row u
  have hW_lo : -(η * ∑ x, (u x) ^ 2) ≤ ∑ x, u x * (W.mulVec u) x :=
    (abs_le.mp hW_bd).1
  have hsplit :
      ∑ x, u x * ((coupledBlockOp H_loc W).mulVec u) x =
        (∑ x, u x * ((blockDiagOp H_loc).mulVec u) x) +
        (∑ x, u x * (W.mulVec u) x) := by
    unfold coupledBlockOp
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.add_mulVec, Pi.add_apply]
    ring
  rw [hsplit]
  linarith

/-- Explicit positive Combes–Thomas decay rate for coupled multi-block operators:
    `γ_CT = (1 / r_max) * log (1 + (m₀² - η) / (2 * η)) > 0`. -/
noncomputable def coupledCTDecayRate (m₀ η r_max : ℝ) : ℝ :=
  (1 / r_max) * Real.log (1 + (m₀ ^ 2 - η) / (2 * η))

theorem coupledCTDecayRate_pos {m₀ η r_max : ℝ}
    (hη_pos : 0 < η) (hη_lt : η < m₀ ^ 2) (hr_pos : 0 < r_max) :
    0 < coupledCTDecayRate m₀ η r_max := by
  unfold coupledCTDecayRate
  have hnum : 0 < (m₀ ^ 2 - η) / (2 * η) := div_pos (by linarith) (by positivity)
  have hlog : 0 < Real.log (1 + (m₀ ^ 2 - η) / (2 * η)) := Real.log_pos (by linarith)
  positivity

/-- **HEADLINE THEOREM 1B — Volume-Uniform Coupled Multi-Block Combes–Thomas
    Exponential Propagator Decay:**
    For ANY number `N_blk : ℕ` of coupled `d`-DOF blocks (`d = 51` for 4D `2⁴`),
    local coercive Hessians `H_loc b ⪰ m₀² I`, symmetric finite-range inter-block
    coupling `W` with row-sum `≤ η < m₀²` (`η > 0`) and block range `≤ r_max` (`r_max > 0`),
    and any block metric `dist : Fin N_blk → Fin N_blk → ℝ`:
    1. `IsUnit (coupledBlockOp H_loc W).det`, and
    2. For ALL `b₁ b₂ : Fin N_blk` and ALL `α₁ α₂ : Fin d`:
       `|(coupledBlockOp H_loc W)⁻¹ (b₁, α₁) (b₂, α₂)| ≤`
       `(2 / (m₀² - η)) * Real.exp (-(coupledCTDecayRate m₀ η r_max * dist b₁ b₂))`,
    completely independent of `N_blk`! -/
theorem coupled_multiblock_combes_thomas_decay {N_blk d : ℕ}
    (H_loc : Fin N_blk → Matrix (Fin d) (Fin d) ℝ)
    (W : Matrix (Fin N_blk × Fin d) (Fin N_blk × Fin d) ℝ)
    (dist : Fin N_blk → Fin N_blk → ℝ)
    {m₀ η r_max : ℝ}
    (hη_pos : 0 < η) (hη_lt : η < m₀ ^ 2) (hr_pos : 0 < r_max)
    (hH_symm : ∀ b α β, H_loc b α β = H_loc b β α)
    (hH_coerc : ∀ (b : Fin N_blk) (u : Fin d → ℝ),
      m₀ ^ 2 * ∑ α, (u α) ^ 2 ≤ ∑ α, u α * ((H_loc b).mulVec u) α)
    (hW_symm : ∀ x y, W x y = W y x)
    (hW_row : ∀ x, ∑ y, |W x y| ≤ η)
    (hW_range : ∀ b₁ b₂ α₁ α₂, W (b₁, α₁) (b₂, α₂) ≠ 0 → dist b₁ b₂ ≤ r_max)
    (hdist_self : ∀ b, dist b b = 0)
    (hdist_symm : ∀ b₁ b₂, dist b₁ b₂ = dist b₂ b₁)
    (hdist_tri : ∀ b₁ b₂ b₃, |dist b₁ b₃ - dist b₂ b₃| ≤ dist b₁ b₂) :
    IsUnit (coupledBlockOp H_loc W).det ∧
    ∀ (b₁ b₂ : Fin N_blk) (α₁ α₂ : Fin d),
      |(coupledBlockOp H_loc W)⁻¹ (b₁, α₁) (b₂, α₂)| ≤
        (2 / (m₀ ^ 2 - η)) *
          Real.exp (-(coupledCTDecayRate m₀ η r_max * dist b₁ b₂)) := by
  set m_eff : ℝ := Real.sqrt (m₀ ^ 2 - η) with hm_eff_def
  set γ : ℝ := coupledCTDecayRate m₀ η r_max with hγ_def
  have hdiff_pos : 0 < m₀ ^ 2 - η := by linarith
  have hm_eff_pos : 0 < m_eff := Real.sqrt_pos.mpr hdiff_pos
  have hm_eff_sq : m_eff ^ 2 = m₀ ^ 2 - η := Real.sq_sqrt hdiff_pos.le
  have hγ_pos : 0 < γ := coupledCTDecayRate_pos hη_pos hη_lt hr_pos
  let dist_full : (Fin N_blk × Fin d) → (Fin N_blk × Fin d) → ℝ :=
    fun x y => dist x.1 y.1
  have hcoerc_full :
      ∀ u : Fin N_blk × Fin d → ℝ,
        m_eff ^ 2 * ∑ x, (u x) ^ 2 ≤
          ∑ x, u x * ((coupledBlockOp H_loc W).mulVec u) x := by
    rw [hm_eff_sq]
    exact coupled_multiblock_coercivity H_loc W hH_coerc hW_symm hW_row
  have hexp_eq :
      Real.exp (γ * r_max) - 1 = (m₀ ^ 2 - η) / (2 * η) := by
    have hmul : γ * r_max = Real.log (1 + (m₀ ^ 2 - η) / (2 * η)) := by
      unfold γ coupledCTDecayRate
      have hr_ne : r_max ≠ 0 := ne_of_gt hr_pos
      field_simp [hr_ne]
    rw [hmul, Real.exp_log (by positivity : (0 : ℝ) < 1 + (m₀ ^ 2 - η) / (2 * η))]
    ring
  have hhop :
      ∀ x : Fin N_blk × Fin d,
        ∑ y ∈ Finset.univ.erase x,
            |coupledBlockOp H_loc W x y| * (Real.exp (γ * dist_full x y) - 1) ≤
          m_eff ^ 2 / 2 := by
    intro x
    have hterm_le :
        ∀ y ∈ Finset.univ.erase x,
          |coupledBlockOp H_loc W x y| * (Real.exp (γ * dist_full x y) - 1) ≤
            |W x y| * (Real.exp (γ * r_max) - 1) := by
      intro y _
      by_cases hb : x.1 = y.1
      · have hd0 : dist_full x y = 0 := by simp [dist_full, hb, hdist_self]
        rw [hd0, mul_zero, Real.exp_zero, sub_self, mul_zero]
        have hexp_nn : 0 ≤ Real.exp (γ * r_max) - 1 := by
          rw [hexp_eq]; positivity
        exact mul_nonneg (abs_nonneg _) hexp_nn
      · have hdiag0 : blockDiagOp H_loc x y = 0 := by
          unfold blockDiagOp; simp [hb]
        have hcop : coupledBlockOp H_loc W x y = W x y := by
          unfold coupledBlockOp; simp [hdiag0]
        rw [hcop]
        by_cases hW0 : W x y = 0
        · simp [hW0]
        · have hdr : dist x.1 y.1 ≤ r_max := hW_range x.1 y.1 x.2 y.2 hW0
          have hexp_le : Real.exp (γ * dist_full x y) - 1 ≤ Real.exp (γ * r_max) - 1 := by
            linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdr hγ_pos.le)]
          exact mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
    have hexp_nn : 0 ≤ Real.exp (γ * r_max) - 1 := by
      rw [hexp_eq]; positivity
    calc
      ∑ y ∈ Finset.univ.erase x,
          |coupledBlockOp H_loc W x y| * (Real.exp (γ * dist_full x y) - 1)
          ≤ ∑ y ∈ Finset.univ.erase x, |W x y| * (Real.exp (γ * r_max) - 1) :=
            Finset.sum_le_sum hterm_le
      _ ≤ ∑ y : Fin N_blk × Fin d, |W x y| * (Real.exp (γ * r_max) - 1) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            intro y _ _
            exact mul_nonneg (abs_nonneg _) hexp_nn
      _ = (∑ y, |W x y|) * (Real.exp (γ * r_max) - 1) := by rw [← Finset.sum_mul]
      _ ≤ η * (Real.exp (γ * r_max) - 1) :=
            mul_le_mul_of_nonneg_right (hW_row x) hexp_nn
      _ = m_eff ^ 2 / 2 := by
            rw [hexp_eq, hm_eff_sq]
            have hη_ne : η ≠ 0 := ne_of_gt hη_pos
            field_simp [hη_ne]
  have hct :=
    combes_thomas_propagator_decay (coupledBlockOp H_loc W) dist_full
      hm_eff_pos hγ_pos.le
      (coupledBlockOp_symm H_loc W hH_symm hW_symm)
      hcoerc_full
      (fun x => hdist_self x.1)
      (fun x y => hdist_symm x.1 y.1)
      (fun x y z => hdist_tri x.1 y.1 z.1)
      hhop
  rw [hm_eff_sq] at hct
  exact ⟨hct.1, fun b₁ b₂ α₁ α₂ => hct.2 (b₁, α₁) (b₂, α₂)⟩

/-- **Direct 51D 4D `2⁴`-Block Instantiation (`d = 51`, `m₀² = 1/4`, `η = 1/8`, `r_max = 1`):**
    Matches the 51-DOF gauge-fixed 4D `2⁴` hypercube coercivity `m₀² = 1/4`
    with inter-block coupling `η = 1/8`, yielding
    `|(H_coupled⁻¹) (b₁, α₁) (b₂, α₂)| ≤ 16 * exp(-log(3/2) * dist b₁ b₂)`
    uniformly in `N_blk`. -/
theorem coupled_multiblock_51d_4d_combes_thomas_decay {N_blk : ℕ}
    (H_loc : Fin N_blk → Matrix (Fin 51) (Fin 51) ℝ)
    (W : Matrix (Fin N_blk × Fin 51) (Fin N_blk × Fin 51) ℝ)
    (dist : Fin N_blk → Fin N_blk → ℝ)
    (hH_symm : ∀ b α β, H_loc b α β = H_loc b β α)
    (hH_coerc : ∀ (b : Fin N_blk) (u : Fin 51 → ℝ),
      (1 / 4 : ℝ) * ∑ α, (u α) ^ 2 ≤ ∑ α, u α * ((H_loc b).mulVec u) α)
    (hW_symm : ∀ x y, W x y = W y x)
    (hW_row : ∀ x, ∑ y, |W x y| ≤ 1 / 8)
    (hW_range : ∀ b₁ b₂ α₁ α₂, W (b₁, α₁) (b₂, α₂) ≠ 0 → dist b₁ b₂ ≤ 1)
    (hdist_self : ∀ b, dist b b = 0)
    (hdist_symm : ∀ b₁ b₂, dist b₁ b₂ = dist b₂ b₁)
    (hdist_tri : ∀ b₁ b₂ b₃, |dist b₁ b₃ - dist b₂ b₃| ≤ dist b₁ b₂) :
    IsUnit (coupledBlockOp H_loc W).det ∧
    ∀ (b₁ b₂ : Fin N_blk) (α₁ α₂ : Fin 51),
      |(coupledBlockOp H_loc W)⁻¹ (b₁, α₁) (b₂, α₂)| ≤
        16 * Real.exp (-(Real.log (3 / 2) * dist b₁ b₂)) := by
  have hcoerc' : ∀ (b : Fin N_blk) (u : Fin 51 → ℝ),
      (1 / 2 : ℝ) ^ 2 * ∑ α, (u α) ^ 2 ≤ ∑ α, u α * ((H_loc b).mulVec u) α := by
    intro b u
    rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    exact hH_coerc b u
  have hres :=
    coupled_multiblock_combes_thomas_decay H_loc W dist
      (m₀ := 1 / 2) (η := 1 / 8) (r_max := 1)
      (by norm_num) (by norm_num) (by norm_num)
      hH_symm hcoerc' hW_symm hW_row hW_range hdist_self hdist_symm hdist_tri
  have h16 : (2 : ℝ) / ((1 / 2 : ℝ) ^ 2 - 1 / 8) = 16 := by norm_num
  have hrate : coupledCTDecayRate (1 / 2) (1 / 8) 1 = Real.log (3 / 2) := by
    unfold coupledCTDecayRate
    norm_num
  rw [h16, hrate] at hres
  exact hres

/-- **Block-Level `Fin N_blk` Coupled Operator Specialization:**
    For `H_coupled = Matrix.diagonal H_loc + W` on `Fin N_blk` with `m₀² ≤ H_loc b`
    and symmetric finite-range `W` obeying `∑ b', |W b b'| ≤ η < m₀²`:
    `|(H_coupled⁻¹) b b'| ≤ (2 / (m₀² - η)) * exp(-coupledCTDecayRate m₀ η r_max * dist b b')`,
    uniformly in `N_blk`. -/
theorem coupled_block_level_combes_thomas_decay {N_blk : ℕ}
    (H_loc : Fin N_blk → ℝ)
    (W : Matrix (Fin N_blk) (Fin N_blk) ℝ)
    (dist : Fin N_blk → Fin N_blk → ℝ)
    {m₀ η r_max : ℝ}
    (hη_pos : 0 < η) (hη_lt : η < m₀ ^ 2) (hr_pos : 0 < r_max)
    (hH_ge : ∀ b : Fin N_blk, m₀ ^ 2 ≤ H_loc b)
    (hW_symm : ∀ b₁ b₂, W b₁ b₂ = W b₂ b₁)
    (hW_row : ∀ b, ∑ b', |W b b'| ≤ η)
    (hW_range : ∀ b₁ b₂, W b₁ b₂ ≠ 0 → dist b₁ b₂ ≤ r_max)
    (hdist_self : ∀ b, dist b b = 0)
    (hdist_symm : ∀ b₁ b₂, dist b₁ b₂ = dist b₂ b₁)
    (hdist_tri : ∀ b₁ b₂ b₃, |dist b₁ b₃ - dist b₂ b₃| ≤ dist b₁ b₂) :
    IsUnit (Matrix.diagonal H_loc + W).det ∧
    ∀ b₁ b₂ : Fin N_blk,
      |(Matrix.diagonal H_loc + W)⁻¹ b₁ b₂| ≤
        (2 / (m₀ ^ 2 - η)) *
          Real.exp (-(coupledCTDecayRate m₀ η r_max * dist b₁ b₂)) := by
  set H := Matrix.diagonal H_loc + W
  set m_eff : ℝ := Real.sqrt (m₀ ^ 2 - η)
  set γ : ℝ := coupledCTDecayRate m₀ η r_max
  have hdiff_pos : 0 < m₀ ^ 2 - η := by linarith
  have hm_eff_pos : 0 < m_eff := Real.sqrt_pos.mpr hdiff_pos
  have hm_eff_sq : m_eff ^ 2 = m₀ ^ 2 - η := Real.sq_sqrt hdiff_pos.le
  have hγ_pos : 0 < γ := coupledCTDecayRate_pos hη_pos hη_lt hr_pos
  have hH_symm : ∀ b₁ b₂, H b₁ b₂ = H b₂ b₁ := by
    intro b₁ b₂
    simp only [H, Matrix.add_apply, Matrix.diagonal_apply]
    rw [hW_symm b₁ b₂]
    by_cases hb : b₁ = b₂
    · subst hb; simp
    · simp [hb, Ne.symm hb]
  have hH_coerc : ∀ u : Fin N_blk → ℝ,
      m_eff ^ 2 * ∑ b, (u b) ^ 2 ≤ ∑ b, u b * (H.mulVec u) b := by
    intro u
    rw [hm_eff_sq]
    have hdiag :
        ∑ b, u b * ((Matrix.diagonal H_loc).mulVec u) b = ∑ b, H_loc b * (u b) ^ 2 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mulVec_diagonal]; ring
    have hdiag_ge : m₀ ^ 2 * ∑ b, (u b) ^ 2 ≤ ∑ b, H_loc b * (u b) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hH_ge b) (sq_nonneg _)
    have hW_lo : -(η * ∑ b, (u b) ^ 2) ≤ ∑ b, u b * (W.mulVec u) b :=
      (abs_le.mp (schur_test_symm_quad_bound W hW_symm hW_row u)).1
    have hsplit :
        ∑ b, u b * (H.mulVec u) b =
          (∑ b, u b * ((Matrix.diagonal H_loc).mulVec u) b) +
          (∑ b, u b * (W.mulVec u) b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [H, Matrix.add_mulVec, Pi.add_apply]; ring
    rw [hsplit, hdiag]
    linarith
  have hexp_eq : Real.exp (γ * r_max) - 1 = (m₀ ^ 2 - η) / (2 * η) := by
    have hmul : γ * r_max = Real.log (1 + (m₀ ^ 2 - η) / (2 * η)) := by
      unfold γ coupledCTDecayRate
      have hr_ne : r_max ≠ 0 := ne_of_gt hr_pos
      field_simp [hr_ne]
    rw [hmul, Real.exp_log (by positivity : (0 : ℝ) < 1 + (m₀ ^ 2 - η) / (2 * η))]
    ring
  have hhop : ∀ b : Fin N_blk,
      ∑ b' ∈ Finset.univ.erase b, |H b b'| * (Real.exp (γ * dist b b') - 1) ≤ m_eff ^ 2 / 2 := by
    intro b
    have hexp_nn : 0 ≤ Real.exp (γ * r_max) - 1 := by rw [hexp_eq]; positivity
    calc
      ∑ b' ∈ Finset.univ.erase b, |H b b'| * (Real.exp (γ * dist b b') - 1)
          ≤ ∑ b' ∈ Finset.univ.erase b, |W b b'| * (Real.exp (γ * r_max) - 1) := by
            refine Finset.sum_le_sum fun b' hb' => ?_
            have hne : b' ≠ b := Finset.ne_of_mem_erase hb'
            have hHb : H b b' = W b b' := by
              simp [H, Ne.symm hne]
            rw [hHb]
            by_cases hW0 : W b b' = 0
            · simp [hW0]
            · have hdr : dist b b' ≤ r_max := hW_range b b' hW0
              have hexp_le : Real.exp (γ * dist b b') - 1 ≤ Real.exp (γ * r_max) - 1 := by
                linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdr hγ_pos.le)]
              exact mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
      _ ≤ ∑ b' : Fin N_blk, |W b b'| * (Real.exp (γ * r_max) - 1) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            intro b' _ _; exact mul_nonneg (abs_nonneg _) hexp_nn
      _ = (∑ b', |W b b'|) * (Real.exp (γ * r_max) - 1) := by rw [← Finset.sum_mul]
      _ ≤ η * (Real.exp (γ * r_max) - 1) := mul_le_mul_of_nonneg_right (hW_row b) hexp_nn
      _ = m_eff ^ 2 / 2 := by
            rw [hexp_eq, hm_eff_sq]
            have hη_ne : η ≠ 0 := ne_of_gt hη_pos
            field_simp [hη_ne]
  have hct :=
    combes_thomas_propagator_decay H dist hm_eff_pos hγ_pos.le hH_symm hH_coerc
      hdist_self hdist_symm hdist_tri hhop
  rw [hm_eff_sq] at hct
  exact hct

end CoupledMultiBlockCombesThomas

-- ============================================================================
-- Part 2: Joint Small-Field + Large-Field Volume-Uniform Kotecký–Preiss
--         Polymer Activity Contraction
-- ============================================================================

section JointPolymerContraction

/-- **HEADLINE THEOREM 2A — Joint Small-Field + Large-Field Volume-Uniform
    Polymer Activity Bound:**
    Combines:
    - the coupled Combes–Thomas propagator prefactor `C_CT = 2 / (m₀² - η)` and the
      exact non-Abelian `SU(2)` quartic Wilson remainder
      (`WilsonSmallFieldTwoLoopRGBridge.wilsonQuarticRemainder_bounds`), and
    - the assumption-free canonical `SU(2)` Peierls large-field suppression
      (`SU2WilsonFreeEnergyAndLargeField.wilson_large_field_suppression_canonical`)
      on any finite 4D `SU(2)` block lattice `L_blk`,
    into a single volume-uniform polymer activity bound independent of `N_blk`:
      `a_next X ≤ (C_sf * g_k⁴ + C_lf * exp(-(4 * (E₀ - ε_ball)) / g_k²)) * exp(-γ_poly * |X|)`
    where `C_sf = C_CT * ((1 / 6) * C_fluc²)` and `C_lf = C_geom / v_ε`. -/
theorem joint_polymer_activity_bound {N_blk : ℕ}
    (L_blk : FiniteLattice)
    {C_CT C_fluc C_geom g_k ε_ball E₀ γ_poly : ℝ}
    (hCCT : 0 ≤ C_CT) (hCgeom : 0 ≤ C_geom)
    (hg_pos : 0 < g_k) (hε_ball : 0 < ε_ball)
    (F : Fin 3 → ℝ)
    (hsf : vec3NormSq F ≤ C_fluc * g_k)
    (a_next : Finset (Fin N_blk) → ℝ)
    (hdecomp : ∀ X : Finset (Fin N_blk),
      a_next X ≤
        (C_CT * wilsonQuarticRemainder g_k F +
          C_geom *
            (wilsonMeasure (4 / g_k ^ 2) L_blk
              (prodHaarMeasure L_blk.E canonicalHaarSU2)
              {U | E₀ ≤ wilsonDefect L_blk U}).toReal) *
        Real.exp (-γ_poly * (X.card : ℝ))) :
    let v_ball := (prodHaarMeasure L_blk.E canonicalHaarSU2
      {U | wilsonDefect L_blk U ≤ ε_ball}).toReal
    0 < v_ball ∧
    ∀ X : Finset (Fin N_blk),
      a_next X ≤
        ((C_CT * ((1 / 6 : ℝ) * C_fluc ^ 2)) * g_k ^ 4 +
          (C_geom / v_ball) * Real.exp (-(4 * (E₀ - ε_ball)) / g_k ^ 2)) *
        Real.exp (-γ_poly * (X.card : ℝ)) := by
  dsimp only
  have hv_pos : 0 < (prodHaarMeasure L_blk.E canonicalHaarSU2
      {U | wilsonDefect L_blk U ≤ ε_ball}).toReal :=
    small_field_ball_haar_pos L_blk hε_ball
  refine ⟨hv_pos, ?_⟩
  have hsf_bd : wilsonQuarticRemainder g_k F ≤ ((1 / 6 : ℝ) * C_fluc ^ 2) * g_k ^ 4 := by
    have hq := (wilsonQuarticRemainder_bounds hg_pos F).2
    have hFsq : (vec3NormSq F) ^ 2 ≤ C_fluc ^ 2 * g_k ^ 2 := by
      have hpow := pow_le_pow_left₀ (vec3NormSq_nonneg F) hsf 2
      rw [mul_pow] at hpow
      exact hpow
    calc
      wilsonQuarticRemainder g_k F
          ≤ (1 / 6 : ℝ) * g_k ^ 2 * (vec3NormSq F) ^ 2 := hq
      _ ≤ (1 / 6 : ℝ) * g_k ^ 2 * (C_fluc ^ 2 * g_k ^ 2) :=
            mul_le_mul_of_nonneg_left hFsq (by positivity)
      _ = ((1 / 6 : ℝ) * C_fluc ^ 2) * g_k ^ 4 := by ring
  have hβ_nn : 0 ≤ 4 / g_k ^ 2 := by positivity
  have hlf_bd :
      (wilsonMeasure (4 / g_k ^ 2) L_blk
        (prodHaarMeasure L_blk.E canonicalHaarSU2)
        {U | E₀ ≤ wilsonDefect L_blk U}).toReal ≤
        Real.exp (-(4 * (E₀ - ε_ball)) / g_k ^ 2) /
          (prodHaarMeasure L_blk.E canonicalHaarSU2
            {U | wilsonDefect L_blk U ≤ ε_ball}).toReal := by
    have hp := wilson_large_field_suppression_canonical hβ_nn L_blk hε_ball E₀
    have hexp : -(4 / g_k ^ 2) * (E₀ - ε_ball) = -(4 * (E₀ - ε_ball)) / g_k ^ 2 := by ring
    rwa [hexp] at hp
  intro X
  have h1 := mul_le_mul_of_nonneg_left hsf_bd hCCT
  have h2 := mul_le_mul_of_nonneg_left hlf_bd hCgeom
  have hrew :
      C_geom * (Real.exp (-(4 * (E₀ - ε_ball)) / g_k ^ 2) /
          (prodHaarMeasure L_blk.E canonicalHaarSU2
            {U | wilsonDefect L_blk U ≤ ε_ball}).toReal) =
        (C_geom / (prodHaarMeasure L_blk.E canonicalHaarSU2
            {U | wilsonDefect L_blk U ≤ ε_ball}).toReal) *
          Real.exp (-(4 * (E₀ - ε_ball)) / g_k ^ 2) := by ring
  rw [hrew] at h2
  have hsum :
      C_CT * wilsonQuarticRemainder g_k F +
        C_geom *
          (wilsonMeasure (4 / g_k ^ 2) L_blk
            (prodHaarMeasure L_blk.E canonicalHaarSU2)
            {U | E₀ ≤ wilsonDefect L_blk U}).toReal ≤
      (C_CT * ((1 / 6 : ℝ) * C_fluc ^ 2)) * g_k ^ 4 +
        (C_geom / (prodHaarMeasure L_blk.E canonicalHaarSU2
            {U | wilsonDefect L_blk U ≤ ε_ball}).toReal) *
          Real.exp (-(4 * (E₀ - ε_ball)) / g_k ^ 2) := by
    linarith
  exact le_trans (hdecomp X) (mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le)

/-- Effective geometric ratio `r_KP = μ * exp(-(γ_poly - a_KP))` in the
    Kotecký–Preiss polymer cluster expansion. -/
noncomputable def kpGeomRatio (μ γ_poly a_KP : ℝ) : ℝ :=
  μ * Real.exp (-(γ_poly - a_KP))

theorem kpGeomRatio_pos {μ γ_poly a_KP : ℝ} (hμ : 0 < μ) :
    0 < kpGeomRatio μ γ_poly a_KP :=
  mul_pos hμ (Real.exp_pos _)

theorem kpGeomRatio_lt_one {μ γ_poly a_KP : ℝ}
    (hμ : 0 < μ) (hγ : a_KP + Real.log μ < γ_poly) :
    kpGeomRatio μ γ_poly a_KP < 1 := by
  unfold kpGeomRatio
  have h1 : Real.log μ < γ_poly - a_KP := by linarith
  have h2 : μ < Real.exp (γ_poly - a_KP) := by
    calc μ = Real.exp (Real.log μ) := (Real.exp_log hμ).symm
      _ < Real.exp (γ_poly - a_KP) := Real.exp_lt_exp.mpr h1
  have h3 := mul_lt_mul_of_pos_right h2 (Real.exp_pos (-(γ_poly - a_KP)))
  have hcancel : Real.exp (γ_poly - a_KP) * Real.exp (-(γ_poly - a_KP)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith

/-- Explicit KP activity budget `M_KP = a_KP * (1 - r_KP) / (2 * r_KP)` for each
    of the small-field and large-field channels. -/
noncomputable def kpChannelBudget (μ γ_poly a_KP : ℝ) : ℝ :=
  let r := kpGeomRatio μ γ_poly a_KP
  a_KP * (1 - r) / (2 * r)

theorem kpChannelBudget_pos {μ γ_poly a_KP : ℝ}
    (hμ : 0 < μ) (ha : 0 < a_KP) (hγ : a_KP + Real.log μ < γ_poly) :
    0 < kpChannelBudget μ γ_poly a_KP := by
  unfold kpChannelBudget
  have hr_pos : 0 < kpGeomRatio μ γ_poly a_KP := kpGeomRatio_pos hμ
  have hr_lt : kpGeomRatio μ γ_poly a_KP < 1 := kpGeomRatio_lt_one hμ hγ
  have h1r : 0 < 1 - kpGeomRatio μ γ_poly a_KP := by linarith
  positivity

/-- **Explicit Coupling Threshold `g_max² > 0` for Volume-Uniform KP Convergence:**
    Ensures simultaneously:
    1. `g² ≤ 40` (`β = 4 / g² ≥ 1/10`),
    2. `C_sf * g⁴ ≤ kpChannelBudget μ γ_poly a_KP`,
    3. `C_lf * exp(-c_P / g²) ≤ kpChannelBudget μ γ_poly a_KP`. -/
noncomputable def kpCouplingThresholdSq (C_sf C_lf c_P μ γ_poly a_KP : ℝ) : ℝ :=
  let M := kpChannelBudget μ γ_poly a_KP
  min 40 (min (Real.sqrt (M / (C_sf + 1))) (c_P / (Real.log (C_lf / M + 1) + 1)))

/-- Explicit strictly positive coupling threshold `g_max = √(kpCouplingThresholdSq ...) > 0`. -/
noncomputable def kpCouplingThreshold (C_sf C_lf c_P μ γ_poly a_KP : ℝ) : ℝ :=
  Real.sqrt (kpCouplingThresholdSq C_sf C_lf c_P μ γ_poly a_KP)

theorem kpCouplingThresholdSq_pos {C_sf C_lf c_P μ γ_poly a_KP : ℝ}
    (hCsf : 0 ≤ C_sf) (hClf : 0 ≤ C_lf) (hcP : 0 < c_P)
    (hμ : 0 < μ) (ha : 0 < a_KP) (hγ : a_KP + Real.log μ < γ_poly) :
    0 < kpCouplingThresholdSq C_sf C_lf c_P μ γ_poly a_KP := by
  unfold kpCouplingThresholdSq
  dsimp only
  have hM : 0 < kpChannelBudget μ γ_poly a_KP := kpChannelBudget_pos hμ ha hγ
  have h1 : (0 : ℝ) < 40 := by norm_num
  have h2 : 0 < Real.sqrt (kpChannelBudget μ γ_poly a_KP / (C_sf + 1)) :=
    Real.sqrt_pos.mpr (div_pos hM (by linarith))
  have hlog_nn : 0 ≤ Real.log (C_lf / kpChannelBudget μ γ_poly a_KP + 1) := by
    apply Real.log_nonneg
    have hdiv : 0 ≤ C_lf / kpChannelBudget μ γ_poly a_KP := by positivity
    linarith
  have h3 : 0 < c_P / (Real.log (C_lf / kpChannelBudget μ γ_poly a_KP + 1) + 1) :=
    div_pos hcP (by linarith)
  exact lt_min h1 (lt_min h2 h3)

theorem kpCouplingThreshold_pos {C_sf C_lf c_P μ γ_poly a_KP : ℝ}
    (hCsf : 0 ≤ C_sf) (hClf : 0 ≤ C_lf) (hcP : 0 < c_P)
    (hμ : 0 < μ) (ha : 0 < a_KP) (hγ : a_KP + Real.log μ < γ_poly) :
    0 < kpCouplingThreshold C_sf C_lf c_P μ γ_poly a_KP :=
  Real.sqrt_pos.mpr (kpCouplingThresholdSq_pos hCsf hClf hcP hμ ha hγ)

/-- Below `g_max`, `C_sf * g⁴ + C_lf * exp(-c_P / g²) ≤ 2 * kpChannelBudget μ γ_poly a_KP`. -/
theorem joint_activity_prefactor_le_kp_budget {C_sf C_lf c_P μ γ_poly a_KP g : ℝ}
    (hCsf : 0 ≤ C_sf) (hClf : 0 ≤ C_lf) (hcP : 0 < c_P)
    (hμ : 0 < μ) (ha : 0 < a_KP) (hγ : a_KP + Real.log μ < γ_poly)
    (hg_pos : 0 < g) (hg_le : g ≤ kpCouplingThreshold C_sf C_lf c_P μ γ_poly a_KP) :
    g ^ 2 ≤ 40 ∧
    C_sf * g ^ 4 + C_lf * Real.exp (-c_P / g ^ 2) ≤ 2 * kpChannelBudget μ γ_poly a_KP := by
  set M := kpChannelBudget μ γ_poly a_KP
  have hM : 0 < M := kpChannelBudget_pos hμ ha hγ
  have hth_nn : 0 ≤ kpCouplingThresholdSq C_sf C_lf c_P μ γ_poly a_KP :=
    (kpCouplingThresholdSq_pos hCsf hClf hcP hμ ha hγ).le
  have hg2_le : g ^ 2 ≤ kpCouplingThresholdSq C_sf C_lf c_P μ γ_poly a_KP := by
    have hpow := pow_le_pow_left₀ hg_pos.le hg_le 2
    rwa [kpCouplingThreshold, Real.sq_sqrt hth_nn] at hpow
  have hg2_40 : g ^ 2 ≤ 40 := le_trans hg2_le (min_le_left _ _)
  have hg2_sf : g ^ 2 ≤ Real.sqrt (M / (C_sf + 1)) :=
    le_trans hg2_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hg2_lf : g ^ 2 ≤ c_P / (Real.log (C_lf / M + 1) + 1) :=
    le_trans hg2_le (le_trans (min_le_right _ _) (min_le_right _ _))
  have hsf_le : C_sf * g ^ 4 ≤ M := by
    have hsq : g ^ 4 ≤ M / (C_sf + 1) := by
      have hpow := pow_le_pow_left₀ (sq_nonneg g) hg2_sf 2
      rw [Real.sq_sqrt (div_nonneg hM.le (by linarith))] at hpow
      linarith [show (g ^ 2) ^ 2 = g ^ 4 by ring]
    have h1 : C_sf * g ^ 4 ≤ (C_sf + 1) * (M / (C_sf + 1)) := by
      calc C_sf * g ^ 4 ≤ (C_sf + 1) * g ^ 4 := by nlinarith [pow_nonneg hg_pos.le 4]
        _ ≤ (C_sf + 1) * (M / (C_sf + 1)) := mul_le_mul_of_nonneg_left hsq (by linarith)
    have hcancel : (C_sf + 1) * (M / (C_sf + 1)) = M := by
      have hne : C_sf + 1 ≠ 0 := by linarith
      field_simp [hne]
    linarith
  have hlf_le : C_lf * Real.exp (-c_P / g ^ 2) ≤ M := by
    have hlog_nn : 0 ≤ Real.log (C_lf / M + 1) := by
      apply Real.log_nonneg
      have hdiv : 0 ≤ C_lf / M := by positivity
      linarith
    have hden_pos : 0 < Real.log (C_lf / M + 1) + 1 := by linarith
    have hg2_pos : 0 < g ^ 2 := sq_pos_of_pos hg_pos
    have hratio : Real.log (C_lf / M + 1) + 1 ≤ c_P / g ^ 2 := by
      rw [le_div_iff₀ hg2_pos]
      have hmul := (le_div_iff₀ hden_pos).mp hg2_lf
      linarith
    have hexp_le : Real.exp (-c_P / g ^ 2) ≤ 1 / (C_lf / M + 1) := by
      have harg : -c_P / g ^ 2 ≤ -Real.log (C_lf / M + 1) := by
        rw [neg_div]; linarith
      calc
        Real.exp (-c_P / g ^ 2)
            ≤ Real.exp (-Real.log (C_lf / M + 1)) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (Real.log (C_lf / M + 1)))⁻¹ := Real.exp_neg _
        _ = 1 / (C_lf / M + 1) := by
              rw [Real.exp_log (by positivity : (0 : ℝ) < C_lf / M + 1), one_div]
    have hprod_le : C_lf * (1 / (C_lf / M + 1)) ≤ M := by
      have hrew : C_lf * (1 / (C_lf / M + 1)) = C_lf * M / (C_lf + M) := by
        have hM_ne : M ≠ 0 := ne_of_gt hM
        have hCM_ne : C_lf + M ≠ 0 := by linarith
        field_simp [hM_ne, hCM_ne]
      rw [hrew, div_le_iff₀ (by linarith : 0 < C_lf + M)]
      nlinarith
    exact le_trans (mul_le_mul_of_nonneg_left hexp_le hClf) hprod_le
  exact ⟨hg2_40, by linarith⟩

/-- **HEADLINE THEOREM 2B — Volume-Uniform Kotecký–Preiss Polymer Convergence
    Criterion (Uniform in `N_blk`):**
    For ANY finite array of `N_blk : ℕ` coupled blocks, ANY finite family `P_poly` of
    nonempty polymers (`∀ X ∈ P_poly, 1 ≤ X.card`) with lattice-animal growth bound
    `∀ n ≥ 1, (#{X ∈ P_poly | X.card = n} : ℝ) ≤ μ ^ n`, ANY coupling `0 < g_k ≤ g_max`,
    and ANY polymer activity satisfying
      `a_next X ≤ (C_sf * g_k⁴ + C_lf * exp(-c_P / g_k²)) * exp(-γ_poly * |X|)`
    with `γ_poly > a_KP + log μ`:
      `∑ X ∈ P_poly, a_next X * Real.exp (a_KP * (X.card : ℝ)) ≤ a_KP`,
    completely independent of `N_blk`! -/
theorem kp_convergence_uniform_in_N_blk {N_blk : ℕ}
    {C_sf C_lf c_P μ γ_poly a_KP g_k : ℝ}
    (hCsf : 0 ≤ C_sf) (hClf : 0 ≤ C_lf) (hcP : 0 < c_P)
    (hμ : 0 < μ) (ha : 0 < a_KP) (hγ : a_KP + Real.log μ < γ_poly)
    (hg_pos : 0 < g_k) (hg_le : g_k ≤ kpCouplingThreshold C_sf C_lf c_P μ γ_poly a_KP)
    (P_poly : Finset (Finset (Fin N_blk)))
    (hnonempty : ∀ X ∈ P_poly, 1 ≤ X.card)
    (hanimal : ∀ n : ℕ, 1 ≤ n →
      ((P_poly.filter fun X => X.card = n).card : ℝ) ≤ μ ^ n)
    (a_next : Finset (Fin N_blk) → ℝ)
    (hact : ∀ X ∈ P_poly,
      a_next X ≤
        (C_sf * g_k ^ 4 + C_lf * Real.exp (-c_P / g_k ^ 2)) *
          Real.exp (-γ_poly * (X.card : ℝ))) :
    ∑ X ∈ P_poly, a_next X * Real.exp (a_KP * (X.card : ℝ)) ≤ a_KP := by
  set A := C_sf * g_k ^ 4 + C_lf * Real.exp (-c_P / g_k ^ 2)
  set r := kpGeomRatio μ γ_poly a_KP
  have hr_pos : 0 < r := kpGeomRatio_pos hμ
  have hr_lt : r < 1 := kpGeomRatio_lt_one hμ hγ
  have hA_nn : 0 ≤ A := by positivity
  have hA_le : A ≤ 2 * kpChannelBudget μ γ_poly a_KP :=
    (joint_activity_prefactor_le_kp_budget hCsf hClf hcP hμ ha hγ hg_pos hg_le).2
  have hstep1 :
      ∑ X ∈ P_poly, a_next X * Real.exp (a_KP * (X.card : ℝ)) ≤
        A * ∑ X ∈ P_poly, Real.exp (-(γ_poly - a_KP) * (X.card : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun X hX => ?_
    have hmul := mul_le_mul_of_nonneg_right (hact X hX) (Real.exp_pos (a_KP * (X.card : ℝ))).le
    have hexp :
        Real.exp (-γ_poly * (X.card : ℝ)) * Real.exp (a_KP * (X.card : ℝ)) =
          Real.exp (-(γ_poly - a_KP) * (X.card : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [show A * Real.exp (-γ_poly * (X.card : ℝ)) * Real.exp (a_KP * (X.card : ℝ)) =
      A * Real.exp (-(γ_poly - a_KP) * (X.card : ℝ)) by rw [mul_assoc, hexp]]
  have hcard_mem : ∀ X ∈ P_poly, X.card ∈ Finset.Icc 1 N_blk := by
    intro X hX
    rw [Finset.mem_Icc]
    refine ⟨hnonempty X hX, ?_⟩
    simpa [Fintype.card_fin] using Finset.card_le_univ X
  have hgroup :
      ∑ X ∈ P_poly, Real.exp (-(γ_poly - a_KP) * (X.card : ℝ)) =
        ∑ n ∈ Finset.Icc 1 N_blk,
          ∑ X ∈ P_poly.filter (fun X => X.card = n),
            Real.exp (-(γ_poly - a_KP) * (n : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hcard_mem]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun X hX => ?_
    rw [(Finset.mem_filter.mp hX).2]
  have hsum_le :
      ∑ X ∈ P_poly, Real.exp (-(γ_poly - a_KP) * (X.card : ℝ)) ≤ r / (1 - r) := by
    rw [hgroup]
    have hterm :
        ∀ n ∈ Finset.Icc 1 N_blk,
          ∑ X ∈ P_poly.filter (fun X => X.card = n),
              Real.exp (-(γ_poly - a_KP) * (n : ℝ)) ≤ r ^ n := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [Finset.sum_const, nsmul_eq_mul]
      have hpow_eq : μ ^ n * Real.exp (-(γ_poly - a_KP) * (n : ℝ)) = r ^ n := by
        unfold r kpGeomRatio
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2; ring
      rw [← hpow_eq]
      exact mul_le_mul_of_nonneg_right (hanimal n hn1) (Real.exp_pos _).le
    have hshift :
        ∑ n ∈ Finset.Icc 1 N_blk, r ^ n = r * ∑ j ∈ Finset.range N_blk, r ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
      · intro n hn
        rw [Finset.mem_Icc] at hn
        rw [Finset.mem_range]; omega
      · intro n₁ hn₁ n₂ hn₂ heq
        rw [Finset.mem_Icc] at hn₁ hn₂; omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨j + 1, by rw [Finset.mem_Icc]; omega, by omega⟩
      · intro n hn
        rw [Finset.mem_Icc] at hn
        have hn_eq : n = (n - 1) + 1 := by omega
        conv_lhs => rw [hn_eq, pow_succ']
    calc
      ∑ n ∈ Finset.Icc 1 N_blk,
          ∑ X ∈ P_poly.filter (fun X => X.card = n),
            Real.exp (-(γ_poly - a_KP) * (n : ℝ))
          ≤ ∑ n ∈ Finset.Icc 1 N_blk, r ^ n := Finset.sum_le_sum hterm
      _ = r * ∑ j ∈ Finset.range N_blk, r ^ j := hshift
      _ ≤ r * (1 / (1 - r)) :=
            mul_le_mul_of_nonneg_left (geom_finset_sum_le hr_pos.le hr_lt N_blk) hr_pos.le
      _ = r / (1 - r) := by ring
  have hbudget_cancel : 2 * kpChannelBudget μ γ_poly a_KP * (r / (1 - r)) = a_KP := by
    change 2 * (a_KP * (1 - r) / (2 * r)) * (r / (1 - r)) = a_KP
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have h1r_ne : 1 - r ≠ 0 := ne_of_gt (by linarith)
    field_simp [hr_ne, h1r_ne]
  calc
    ∑ X ∈ P_poly, a_next X * Real.exp (a_KP * (X.card : ℝ))
        ≤ A * ∑ X ∈ P_poly, Real.exp (-(γ_poly - a_KP) * (X.card : ℝ)) := hstep1
    _ ≤ A * (r / (1 - r)) := mul_le_mul_of_nonneg_left hsum_le hA_nn
    _ ≤ (2 * kpChannelBudget μ γ_poly a_KP) * (r / (1 - r)) :=
          mul_le_mul_of_nonneg_right hA_le (div_nonneg hr_pos.le (by linarith))
    _ = a_KP := hbudget_cancel

/-- **HEADLINE THEOREM 2C — Irrelevant Remainder Norm Contraction & Summability:**
    If an irrelevant remainder norm `R : ℕ → ℝ` (`R k ≥ 0`) contracts at every
    RG scale `R (k + 1) ≤ q * R k + ε k` (`0 ≤ q < 1`) driven by the joint
    small-field + large-field polymer source
      `0 ≤ ε k ≤ C_sf * (gSq (ymBeta0 2) g₀Sq k)² + C_lf * exp(-c_P / gSq (ymBeta0 2) g₀Sq k)`,
    then:
    1. `Summable ε` (total source `∑' k, ε k < ∞`),
    2. `Summable R` with explicit uniform total bound
       `∑' k, R k ≤ (R 0 + ∑' j, ε j) / (1 - q)`,
    3. `Tendsto R atTop (𝓝 0)` (irrelevant remainder contracts to `0` in the UV). -/
theorem irrelevant_remainder_contraction_and_summability
    {C_sf C_lf c_P g₀Sq q : ℝ}
    (hcP : 0 < c_P) (hg0 : 0 < g₀Sq) (hq1 : q < 1)
    (R ε : ℕ → ℝ)
    (hR_nn : ∀ k, 0 ≤ R k)
    (hε_nn : ∀ k, 0 ≤ ε k)
    (hε_bd : ∀ k, ε k ≤ balabanErr C_sf C_lf c_P (ymBeta0 2) g₀Sq k)
    (hcontract : ∀ k, R (k + 1) ≤ q * R k + ε k) :
    Summable ε ∧
    Summable R ∧
    (∑' k, R k) ≤ (R 0 + ∑' j, ε j) / (1 - q) ∧
    Tendsto R atTop (𝓝 0) := by
  have hsum_bal : Summable (balabanErr C_sf C_lf c_P (ymBeta0 2) g₀Sq) :=
    summable_balabanErr hcP ymBeta0_two_pos hg0
  have hsum_ε : Summable ε := Summable.of_nonneg_of_le hε_nn hε_bd hsum_bal
  have h1q : 0 < 1 - q := by linarith
  have hpartial : ∀ N : ℕ, ∑ k ∈ Finset.range N, R k ≤ (R 0 + ∑' j, ε j) / (1 - q) := by
    intro N
    have hshift :
        ∑ k ∈ Finset.range N, R (k + 1) + R 0 = ∑ k ∈ Finset.range N, R k + R N := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        linarith
    have hsum_step :
        ∑ k ∈ Finset.range N, R (k + 1) ≤
          q * (∑ k ∈ Finset.range N, R k) + ∑ k ∈ Finset.range N, ε k := by
      calc
        ∑ k ∈ Finset.range N, R (k + 1)
            ≤ ∑ k ∈ Finset.range N, (q * R k + ε k) :=
              Finset.sum_le_sum fun k _ => hcontract k
        _ = q * (∑ k ∈ Finset.range N, R k) + ∑ k ∈ Finset.range N, ε k := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hε_part : ∑ k ∈ Finset.range N, ε k ≤ ∑' j, ε j :=
      hsum_ε.sum_le_tsum (Finset.range N) (fun j _ => hε_nn j)
    have hRN : 0 ≤ R N := hR_nn N
    have hmul : (1 - q) * ∑ k ∈ Finset.range N, R k ≤ R 0 + ∑' j, ε j := by
      linarith
    exact (le_div_iff₀ h1q).mpr (by linarith)
  have hsum_R : Summable R := summable_of_sum_range_le hR_nn hpartial
  have htsum_R : (∑' k, R k) ≤ (R 0 + ∑' j, ε j) / (1 - q) :=
    hsum_R.tsum_le_of_sum_range_le hpartial
  exact ⟨hsum_ε, hsum_R, htsum_R, hsum_R.tendsto_atTop_zero⟩

end JointPolymerContraction

-- ============================================================================
-- Part 3: 1-Loop Coupled Schur-Determinant Running Coupling Shift &
--         Multi-Scale Asymptotic-Freedom Wiring
-- ============================================================================

section OneLoopSchurDetAndMultiScaleAF

/-- Sharp scalar 1-loop log-perturbation bound:
    for all `|t| ≤ 1 / 2`, `|Real.log (1 + t) - t| ≤ t ^ 2`. -/
theorem abs_log_one_add_sub_le_sq {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t) - t| ≤ t ^ 2 := by
  have ht_lo : -(1 / 2 : ℝ) ≤ t := (abs_le.mp ht).1
  have hpos : 0 < 1 + t := by linarith
  have hupper : Real.log (1 + t) - t ≤ 0 := by
    linarith [Real.log_le_sub_one_of_pos hpos]
  set f : ℝ → ℝ := fun x => Real.log (1 + x) - x + x ^ 2
  have hderiv : ∀ x : ℝ, -(1 / 2 : ℝ) ≤ x →
      HasDerivAt f (x * (1 + 2 * x) / (1 + x)) x := by
    intro x hx
    have hx_ne : 1 + x ≠ 0 := by linarith
    have h1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      have hlin : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
      simpa using hlin.log hx_ne
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hsum := (h1.sub (hasDerivAt_id x)).add h2
    have hval : 1 / (1 + x) - 1 + 2 * x = x * (1 + 2 * x) / (1 + x) := by
      field_simp [hx_ne]; ring
    rw [← hval]
    exact hsum
  have hlower : 0 ≤ f t := by
    rcases le_total 0 t with h0t | ht0
    · have hmono : MonotoneOn f (Ici (0 : ℝ)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact fun x hx => (hderiv x (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt
        · exact fun x hx => (hderiv x (by linarith [Set.mem_Ici.mp (interior_subset hx)])).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
          rw [(hderiv x (by linarith)).deriv]
          exact div_nonneg (mul_nonneg hx0 (by linarith)) (by linarith)
      have hf0 : f 0 = 0 := by simp [f]
      rw [← hf0]
      exact hmono Set.self_mem_Ici h0t h0t
    · have hanti : AntitoneOn f (Icc (-(1 / 2 : ℝ)) 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact fun x hx => (hderiv x hx.1).continuousAt.continuousWithinAt
        · exact fun x hx => (hderiv x (interior_subset hx).1).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' : -(1 / 2 : ℝ) < x ∧ x < 0 := by simpa [interior_Icc] using hx
          rw [(hderiv x (le_of_lt hx'.1)).deriv]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hx'.2) (by linarith)) (by linarith)
      have hf0 : f 0 = 0 := by simp [f]
      rw [← hf0]
      exact hanti ⟨ht_lo, ht0⟩ ⟨by norm_num, le_refl 0⟩ ht0
  rw [abs_le]
  exact ⟨by dsimp only [f] at hlower; linarith, by linarith [sq_nonneg t]⟩

/-- **Exact 1-Loop Log-Determinant Perturbation Bound for Symmetric Matrices:**
    For any real symmetric matrix `Δ : Matrix (Fin n) (Fin n) ℝ` (`hΔ : Δ.IsHermitian`)
    with `∀ i, |hΔ.eigenvalues i| ≤ 1 / 2`:
    1. `0 < (1 + Δ).det`,
    2. `|Real.log (1 + Δ).det - Matrix.trace Δ| ≤ Matrix.trace (Δ * Δ)`. -/
theorem one_loop_log_det_perturbation_bound {n : ℕ}
    {Δ : Matrix (Fin n) (Fin n) ℝ} (hΔ : Δ.IsHermitian)
    (heig : ∀ i : Fin n, |hΔ.eigenvalues i| ≤ 1 / 2) :
    0 < (1 + Δ).det ∧
    |Real.log (1 + Δ).det - Matrix.trace Δ| ≤ Matrix.trace (Δ * Δ) := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hΔ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mul_star : U * star U = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hΔ.eigenvectorUnitary.prop
  have hstar_mul_U : star U * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hΔ.eigenvectorUnitary.prop
  have hspec : Δ = U * Matrix.diagonal hΔ.eigenvalues * star U := by
    have h := hΔ.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using h
  have h1add : 1 + Δ = U * Matrix.diagonal (fun i => 1 + hΔ.eigenvalues i) * star U := by
    calc 1 + Δ
        = U * 1 * star U + U * Matrix.diagonal hΔ.eigenvalues * star U := by
          rw [Matrix.mul_one, hU_mul_star, ← hspec]
      _ = U * (1 + Matrix.diagonal hΔ.eigenvalues) * star U := by
          rw [Matrix.mul_add, Matrix.add_mul]
      _ = U * Matrix.diagonal (fun i => 1 + hΔ.eigenvalues i) * star U := by
          congr 2
          rw [← Matrix.diagonal_one, ← Matrix.diagonal_add]
  have hdet_U : U.det * (star U).det = 1 := by
    rw [← Matrix.det_mul, hU_mul_star, Matrix.det_one]
  have hdet_eq : (1 + Δ).det = ∏ i : Fin n, (1 + hΔ.eigenvalues i) := by
    rw [h1add, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    calc U.det * (∏ i, (1 + hΔ.eigenvalues i)) * (star U).det
        = (U.det * (star U).det) * ∏ i, (1 + hΔ.eigenvalues i) := by ring
      _ = ∏ i, (1 + hΔ.eigenvalues i) := by rw [hdet_U, one_mul]
  have hfac_pos : ∀ i : Fin n, 0 < 1 + hΔ.eigenvalues i := fun i => by
    linarith [(abs_le.mp (heig i)).1]
  have hdet_pos : 0 < (1 + Δ).det := by
    rw [hdet_eq]
    exact Finset.prod_pos fun i _ => hfac_pos i
  have htr_eq : Matrix.trace Δ = ∑ i : Fin n, hΔ.eigenvalues i := by
    calc Matrix.trace Δ
        = Matrix.trace (U * Matrix.diagonal hΔ.eigenvalues * star U) := by rw [← hspec]
      _ = Matrix.trace (star U * U * Matrix.diagonal hΔ.eigenvalues) := by
          rw [Matrix.trace_mul_cycle]
      _ = ∑ i : Fin n, hΔ.eigenvalues i := by
          rw [hstar_mul_U, Matrix.one_mul, Matrix.trace_diagonal]
  have htr_sq : ∑ i : Fin n, (hΔ.eigenvalues i) ^ 2 = Matrix.trace (Δ * Δ) := by
    have hΔ2 : Δ * Δ = U * Matrix.diagonal (fun i => (hΔ.eigenvalues i) ^ 2) * star U := by
      calc Δ * Δ
          = (U * Matrix.diagonal hΔ.eigenvalues * star U) *
              (U * Matrix.diagonal hΔ.eigenvalues * star U) := by rw [← hspec]
        _ = U * Matrix.diagonal hΔ.eigenvalues * (star U * U) *
              Matrix.diagonal hΔ.eigenvalues * star U := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal hΔ.eigenvalues * Matrix.diagonal hΔ.eigenvalues) * star U := by
              rw [hstar_mul_U, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => (hΔ.eigenvalues i) ^ 2) * star U := by
              rw [Matrix.diagonal_mul_diagonal]
              simp only [← sq]
    calc ∑ i : Fin n, (hΔ.eigenvalues i) ^ 2
        = Matrix.trace (star U * U * Matrix.diagonal (fun i => (hΔ.eigenvalues i) ^ 2)) := by
          rw [hstar_mul_U, Matrix.one_mul, Matrix.trace_diagonal]
      _ = Matrix.trace (U * Matrix.diagonal (fun i => (hΔ.eigenvalues i) ^ 2) * star U) := by
          rw [← Matrix.trace_mul_cycle]
      _ = Matrix.trace (Δ * Δ) := by rw [← hΔ2]
  refine ⟨hdet_pos, ?_⟩
  have hlog_eq : Real.log (1 + Δ).det = ∑ i : Fin n, Real.log (1 + hΔ.eigenvalues i) := by
    rw [hdet_eq, Real.log_prod fun i _ => ne_of_gt (hfac_pos i)]
  rw [hlog_eq, htr_eq, ← Finset.sum_sub_distrib, ← htr_sq]
  calc |∑ i : Fin n, (Real.log (1 + hΔ.eigenvalues i) - hΔ.eigenvalues i)|
      ≤ ∑ i : Fin n, |Real.log (1 + hΔ.eigenvalues i) - hΔ.eigenvalues i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, (hΔ.eigenvalues i) ^ 2 :=
        Finset.sum_le_sum fun i _ => abs_log_one_add_sub_le_sq (heig i)

/-- Exact 4D `SU(2)` 1-loop running-coupling step coefficient `b₀_step = 11 / (12 π²)`
    (`= 2 * b0_SU2 = 2 * ymBeta0 2`). -/
noncomputable def su2_b0_step : ℝ := 11 / (12 * Real.pi ^ 2)

theorem su2_b0_step_pos : 0 < su2_b0_step := by
  unfold su2_b0_step
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

theorem su2_b0_step_eq_two_b0_SU2 : su2_b0_step = 2 * b0_SU2 := by
  unfold su2_b0_step b0_SU2
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Real scalar multiple of a real symmetric (`IsHermitian`) matrix is `IsHermitian`. -/
lemma isHermitian_smul_real {n : ℕ} {Δ : Matrix (Fin n) (Fin n) ℝ}
    (hΔ : Δ.IsHermitian) (c : ℝ) : (c • Δ).IsHermitian := by
  change (c • Δ)ᴴ = c • Δ
  rw [Matrix.conjTranspose_smul, star_trivial, hΔ.eq]

/-- **1-Loop Log-Determinant Perturbation Bound for `I + c • Δ`:**
    Lifts `one_loop_log_det_perturbation_bound` to any scaled real symmetric
    perturbation `c • Δ` with `∀ i, |(isHermitian_smul_real hΔ c).eigenvalues i| ≤ 1 / 2`:
    1. `0 < (1 + c • Δ).det`,
    2. `|Real.log (1 + c • Δ).det - c * Matrix.trace Δ| ≤ c² * Matrix.trace (Δ * Δ)`. -/
theorem one_loop_log_det_scaled_perturbation {n : ℕ}
    {Δ : Matrix (Fin n) (Fin n) ℝ} (hΔ : Δ.IsHermitian) {c : ℝ}
    (heig : ∀ i : Fin n, |(isHermitian_smul_real hΔ c).eigenvalues i| ≤ 1 / 2) :
    0 < (1 + c • Δ).det ∧
    |Real.log (1 + c • Δ).det - c * Matrix.trace Δ| ≤ c ^ 2 * Matrix.trace (Δ * Δ) := by
  have hbd := one_loop_log_det_perturbation_bound (isHermitian_smul_real hΔ c) heig
  have htr1 : Matrix.trace (c • Δ) = c * Matrix.trace Δ := by
    rw [Matrix.trace_smul, smul_eq_mul]
  have htr2 : Matrix.trace ((c • Δ) * (c • Δ)) = c ^ 2 * Matrix.trace (Δ * Δ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul, sq]
  refine ⟨hbd.1, ?_⟩
  rw [htr1, htr2] at hbd
  exact hbd.2

/-- **HEADLINE THEOREM 3A — 1-Loop Coupled Schur-Determinant Running Coupling Shift:**
    Applies `one_loop_log_det_scaled_perturbation` to the coupled block fluctuation
    operator `1 + g_k² • Δ_k` to extract the 1-loop running coupling shift
      `β_next = β_k - b₀_step * Real.log 2 + δ_k`
    with exact 2-loop remainder bound `|δ_k| ≤ C_2loop * g_k²` whenever
    `Matrix.trace (Δ_k * Δ_k) ≤ 2 * C_2loop` and `(1 / 2) * Matrix.trace Δ_k = b₀_step * log 2`. -/
theorem one_loop_schur_det_running_coupling_shift {n : ℕ}
    {Δ_k : Matrix (Fin n) (Fin n) ℝ} (hΔ : Δ_k.IsHermitian)
    {β_k g_k b₀_step C_2loop : ℝ}
    (hg_pos : 0 < g_k)
    (heig : ∀ i : Fin n, |(isHermitian_smul_real hΔ (g_k ^ 2)).eigenvalues i| ≤ 1 / 2)
    (htr_1loop : (1 / 2 : ℝ) * Matrix.trace Δ_k = b₀_step * Real.log 2)
    (hHS : Matrix.trace (Δ_k * Δ_k) ≤ 2 * C_2loop) :
    let β_next := β_k - (1 / (2 * g_k ^ 2)) * Real.log (1 + g_k ^ 2 • Δ_k).det
    let δ_k := b₀_step * Real.log 2 - (1 / (2 * g_k ^ 2)) * Real.log (1 + g_k ^ 2 • Δ_k).det
    0 < (1 + g_k ^ 2 • Δ_k).det ∧
    β_next = β_k - b₀_step * Real.log 2 + δ_k ∧
    |δ_k| ≤ C_2loop * g_k ^ 2 := by
  dsimp only
  have hlog := one_loop_log_det_scaled_perturbation hΔ heig
  refine ⟨hlog.1, by ring, ?_⟩
  have hg2_pos : 0 < g_k ^ 2 := sq_pos_of_pos hg_pos
  have h2g2_pos : 0 < 2 * g_k ^ 2 := by positivity
  have h2g2_ne : 2 * g_k ^ 2 ≠ 0 := ne_of_gt h2g2_pos
  have hrew :
      b₀_step * Real.log 2 - (1 / (2 * g_k ^ 2)) * Real.log (1 + g_k ^ 2 • Δ_k).det =
        -(1 / (2 * g_k ^ 2)) * (Real.log (1 + g_k ^ 2 • Δ_k).det - g_k ^ 2 * Matrix.trace Δ_k) := by
    rw [← htr_1loop]
    field_simp [h2g2_ne]
    ring
  rw [hrew, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr h2g2_pos)]
  calc
    1 / (2 * g_k ^ 2) * |Real.log (1 + g_k ^ 2 • Δ_k).det - g_k ^ 2 * Matrix.trace Δ_k|
        ≤ 1 / (2 * g_k ^ 2) * ((g_k ^ 2) ^ 2 * Matrix.trace (Δ_k * Δ_k)) :=
          mul_le_mul_of_nonneg_left hlog.2 (one_div_nonneg.mpr h2g2_pos.le)
    _ ≤ 1 / (2 * g_k ^ 2) * ((g_k ^ 2) ^ 2 * (2 * C_2loop)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hHS (sq_nonneg _))
            (one_div_nonneg.mpr h2g2_pos.le)
    _ = C_2loop * g_k ^ 2 := by
          field_simp [h2g2_ne]

/-- Direct 4D `SU(2)` instantiation of `one_loop_schur_det_running_coupling_shift`
    with `b₀ = 11 / (12 * π²)`. -/
theorem su2_one_loop_schur_det_running_coupling_shift {n : ℕ}
    {Δ_k : Matrix (Fin n) (Fin n) ℝ} (hΔ : Δ_k.IsHermitian)
    {β_k g_k C_2loop : ℝ}
    (hg_pos : 0 < g_k)
    (heig : ∀ i : Fin n, |(isHermitian_smul_real hΔ (g_k ^ 2)).eigenvalues i| ≤ 1 / 2)
    (htr_1loop : (1 / 2 : ℝ) * Matrix.trace Δ_k = su2_b0_step * Real.log 2)
    (hHS : Matrix.trace (Δ_k * Δ_k) ≤ 2 * C_2loop) :
    let β_next := β_k - (1 / (2 * g_k ^ 2)) * Real.log (1 + g_k ^ 2 • Δ_k).det
    let δ_k := su2_b0_step * Real.log 2 - (1 / (2 * g_k ^ 2)) * Real.log (1 + g_k ^ 2 • Δ_k).det
    0 < (1 + g_k ^ 2 • Δ_k).det ∧
    β_next = β_k - su2_b0_step * Real.log 2 + δ_k ∧
    |δ_k| ≤ C_2loop * g_k ^ 2 :=
  one_loop_schur_det_running_coupling_shift hΔ hg_pos heig htr_1loop hHS

/-- **HEADLINE THEOREM 3B — All-Scales Coupled Multi-Block RG Survival &
    Irrelevant-Remainder Contraction from Any `0 < g₀ ≤ g_max`:**
    Along the 4D `SU(2)` 1-loop asymptotic-freedom running coupling
    `g_k = √(gSq (ymBeta0 2) g₀² k)` starting from ANY `0 < g₀ ≤ g_max`:
    1. `0 < g_k ≤ g_max` at EVERY scale `k : ℕ`,
    2. The coupled multi-block Kotecký–Preiss convergence criterion holds at
       EVERY scale `k : ℕ` **uniformly in `N_blk`**,
    3. Any irrelevant remainder `R` contracting via `R (k + 1) ≤ q * R k + ε k`
       is `Summable` and satisfies `Tendsto R atTop (𝓝 0)`,
    4. Any mass-gap sequence `m_gap` with `m_gap 0 > 0`, `0 ≤ ε k ≤ balabanErr ... k`,
       `balabanErr ... 0 ≤ 1/2`, and `(1 - ε k) * m_gap k ≤ m_gap (k + 1)` obeys the
       strictly positive all-scales lower bound
         `0 < m_gap 0 * Real.exp (-2 * ∑' j, ε j) ≤ m_gap k` for ALL `k : ℕ`. -/
theorem coupled_multiblock_all_scales_rg_survival
    {C_sf C_lf c_P μ γ_poly a_KP g₀ q : ℝ}
    (hCsf : 0 ≤ C_sf) (hClf : 0 ≤ C_lf) (hcP : 0 < c_P)
    (hμ : 0 < μ) (ha : 0 < a_KP) (hγ : a_KP + Real.log μ < γ_poly)
    (hg0_pos : 0 < g₀) (hg0_le : g₀ ≤ kpCouplingThreshold C_sf C_lf c_P μ γ_poly a_KP)
    (hq1 : q < 1)
    (h0_le : balabanErr C_sf C_lf c_P (ymBeta0 2) (g₀ ^ 2) 0 ≤ 1 / 2)
    (R m_gap ε : ℕ → ℝ)
    (hR_nn : ∀ k, 0 ≤ R k)
    (hm0_pos : 0 < m_gap 0)
    (hε_nn : ∀ k, 0 ≤ ε k)
    (hε_bd : ∀ k, ε k ≤ balabanErr C_sf C_lf c_P (ymBeta0 2) (g₀ ^ 2) k)
    (hcontract : ∀ k, R (k + 1) ≤ q * R k + ε k)
    (hstep : ∀ k, (1 - ε k) * m_gap k ≤ m_gap (k + 1)) :
    let g_max := kpCouplingThreshold C_sf C_lf c_P μ γ_poly a_KP
    let g_run := fun k : ℕ => Real.sqrt (gSq (ymBeta0 2) (g₀ ^ 2) k)
    (∀ k : ℕ, 0 < g_run k ∧ g_run k ≤ g_max) ∧
    (∀ (k N_blk : ℕ)
      (P_poly : Finset (Finset (Fin N_blk)))
      (_hnonempty : ∀ X ∈ P_poly, 1 ≤ X.card)
      (_hanimal : ∀ n : ℕ, 1 ≤ n → ((P_poly.filter fun X => X.card = n).card : ℝ) ≤ μ ^ n)
      (a_next : Finset (Fin N_blk) → ℝ)
      (_hact : ∀ X ∈ P_poly,
        a_next X ≤
          (C_sf * (g_run k) ^ 4 + C_lf * Real.exp (-c_P / (g_run k) ^ 2)) *
            Real.exp (-γ_poly * (X.card : ℝ))),
      ∑ X ∈ P_poly, a_next X * Real.exp (a_KP * (X.card : ℝ)) ≤ a_KP) ∧
    Summable R ∧
    Tendsto R atTop (𝓝 0) ∧
    0 < m_gap 0 * Real.exp (-2 * ∑' j, ε j) ∧
    (∀ k : ℕ, m_gap 0 * Real.exp (-2 * ∑' j, ε j) ≤ m_gap k) := by
  dsimp only
  have hg02_pos : 0 < g₀ ^ 2 := sq_pos_of_pos hg0_pos
  have hgk_in : ∀ k : ℕ,
      0 < Real.sqrt (gSq (ymBeta0 2) (g₀ ^ 2) k) ∧
      Real.sqrt (gSq (ymBeta0 2) (g₀ ^ 2) k) ≤
        kpCouplingThreshold C_sf C_lf c_P μ γ_poly a_KP := by
    intro k
    have hpos : 0 < gSq (ymBeta0 2) (g₀ ^ 2) k := gSq_pos ymBeta0_two_pos hg02_pos k
    have hle0 : gSq (ymBeta0 2) (g₀ ^ 2) k ≤ g₀ ^ 2 := by
      have hanti := gSq_antitone ymBeta0_two_pos hg02_pos (Nat.zero_le k)
      simpa [gSq_zero] using hanti
    refine ⟨Real.sqrt_pos.mpr hpos, ?_⟩
    calc
      Real.sqrt (gSq (ymBeta0 2) (g₀ ^ 2) k) ≤ Real.sqrt (g₀ ^ 2) := Real.sqrt_le_sqrt hle0
      _ = g₀ := Real.sqrt_sq hg0_pos.le
      _ ≤ kpCouplingThreshold C_sf C_lf c_P μ γ_poly a_KP := hg0_le
  have hkp :
      ∀ (k N_blk : ℕ)
        (P_poly : Finset (Finset (Fin N_blk)))
        (_hnonempty : ∀ X ∈ P_poly, 1 ≤ X.card)
        (_hanimal : ∀ n : ℕ, 1 ≤ n → ((P_poly.filter fun X => X.card = n).card : ℝ) ≤ μ ^ n)
        (a_next : Finset (Fin N_blk) → ℝ)
        (_hact : ∀ X ∈ P_poly,
          a_next X ≤
            (C_sf * (Real.sqrt (gSq (ymBeta0 2) (g₀ ^ 2) k)) ^ 4 +
              C_lf * Real.exp (-c_P / (Real.sqrt (gSq (ymBeta0 2) (g₀ ^ 2) k)) ^ 2)) *
            Real.exp (-γ_poly * (X.card : ℝ))),
        ∑ X ∈ P_poly, a_next X * Real.exp (a_KP * (X.card : ℝ)) ≤ a_KP := by
    intro k N_blk P_poly hnonempty hanimal a_next hact
    have hgk := hgk_in k
    exact kp_convergence_uniform_in_N_blk hCsf hClf hcP hμ ha hγ
      hgk.1 hgk.2 P_poly hnonempty hanimal a_next hact
  have hrem :=
    irrelevant_remainder_contraction_and_summability hcP hg02_pos hq1
      R ε hR_nn hε_nn hε_bd hcontract
  have hsurv :=
    balaban_continuum_mass_gap_survival hCsf hClf hcP ymBeta0_two_pos hg02_pos
      h0_le m_gap ε hm0_pos hε_nn hε_bd hstep
  exact ⟨hgk_in, hkp, hrem.2.1, hrem.2.2.2, hsurv.1, hsurv.2⟩

/-- **HEADLINE THEOREM 3C — Multi-Scale UV-to-IR Coupled Multi-Block KP Domain
    Survival & Strictly Positive Physical Mass-Gap Floor (Wired Directly to
    `SU2AsymptoticFreedomMassScaling.ir_matching_balaban_implies_continuum_mass_gap_floor`
    and the Proved 4D `SU(2)` Dobrushin IR Mass Gap `wilson4DLatticeMass β_IR > 0`):**
    Starting from ANY UV coupling `0 < g₀ ≤ g_max`:
    1. At EVERY scale `j : ℕ`, the running coupling `g_j = √(gSq b0_SU2 g₀² j)`
       remains inside `(0, g_max]`, so the coupled multi-block Kotecký–Preiss
       convergence criterion holds **uniformly in `N_blk`** across all scales,
    2. Pulling back the proved 4D `SU(2)` strong-coupling Dobrushin IR mass gap
       `m_IR = wilson4DLatticeMass β_IR > 0` (`0 < |β_IR| < wilson4DDobrushinThreshold`)
       via dyadic backward RG transport produces an explicit strictly positive
       physical mass gap
         `M_phys = (wilson4DLatticeMass β_IR * exp(-2 * ∑' j, balabanErr C_sf C_lf c_P b0_SU2 g₀² j)) / L_max > 0`
       satisfying `M_phys * latSpacing2Loop Λ_lat (β k) ≤ m_lat k` for ALL `k : ℕ`,
       completely independent of `N_blk`. -/
theorem coupled_multiblock_ir_matching_mass_gap_floor
    {β_IR Λ_lat L_max C_sf C_lf c_P μ γ_poly a_KP g₀ : ℝ}
    (hβ_IR_ne : β_IR ≠ 0) (hβ_IR_lt : |β_IR| < wilson4DDobrushinThreshold)
    (hL_max : 0 < L_max)
    (hCsf : 0 ≤ C_sf) (hClf : 0 ≤ C_lf) (hcP : 0 < c_P)
    (hμ : 0 < μ) (ha : 0 < a_KP) (hγ : a_KP + Real.log μ < γ_poly)
    (hg0_pos : 0 < g₀) (hg0_le : g₀ ≤ kpCouplingThreshold C_sf C_lf c_P μ γ_poly a_KP)
    (h0_le : balabanErr C_sf C_lf c_P b0_SU2 (g₀ ^ 2) 0 ≤ 1 / 2)
    (β m_lat : ℕ → ℝ)
    (n : ℕ → ℕ)
    (m_tower ε : ℕ → ℕ → ℝ)
    (hL : ∀ k : ℕ, (2 : ℝ) ^ (n k) * latSpacing2Loop Λ_lat (β k) ≤ L_max)
    (hUV : ∀ k : ℕ, m_tower k 0 = m_lat k)
    (hIR : ∀ k : ℕ, wilson4DLatticeMass β_IR ≤ m_tower k (n k))
    (hε_nn : ∀ k j : ℕ, 0 ≤ ε k j)
    (hε_le : ∀ k j : ℕ, ε k j ≤ balabanErr C_sf C_lf c_P b0_SU2 (g₀ ^ 2) j)
    (hstep : ∀ k : ℕ, ∀ j < n k, (1 - ε k j) * m_tower k (j + 1) ≤ 2 * m_tower k j) :
    let g_max := kpCouplingThreshold C_sf C_lf c_P μ γ_poly a_KP
    let g_run := fun j : ℕ => Real.sqrt (gSq b0_SU2 (g₀ ^ 2) j)
    let M_phys :=
      (wilson4DLatticeMass β_IR *
        Real.exp (-2 * ∑' j, balabanErr C_sf C_lf c_P b0_SU2 (g₀ ^ 2) j)) / L_max
    0 < g_max ∧
    (∀ j : ℕ, 0 < g_run j ∧ g_run j ≤ g_max) ∧
    (∀ (j N_blk : ℕ)
      (P_poly : Finset (Finset (Fin N_blk)))
      (_hnonempty : ∀ X ∈ P_poly, 1 ≤ X.card)
      (_hanimal : ∀ m : ℕ, 1 ≤ m → ((P_poly.filter fun X => X.card = m).card : ℝ) ≤ μ ^ m)
      (a_next : Finset (Fin N_blk) → ℝ)
      (_hact : ∀ X ∈ P_poly,
        a_next X ≤
          (C_sf * (g_run j) ^ 4 + C_lf * Real.exp (-c_P / (g_run j) ^ 2)) *
            Real.exp (-γ_poly * (X.card : ℝ))),
      ∑ X ∈ P_poly, a_next X * Real.exp (a_KP * (X.card : ℝ)) ≤ a_KP) ∧
    0 < M_phys ∧
    (∀ k : ℕ, M_phys * latSpacing2Loop Λ_lat (β k) ≤ m_lat k) := by
  dsimp only
  have hg_max_pos : 0 < kpCouplingThreshold C_sf C_lf c_P μ γ_poly a_KP :=
    kpCouplingThreshold_pos hCsf hClf hcP hμ ha hγ
  have hg02_pos : 0 < g₀ ^ 2 := sq_pos_of_pos hg0_pos
  have hgj_in : ∀ j : ℕ,
      0 < Real.sqrt (gSq b0_SU2 (g₀ ^ 2) j) ∧
      Real.sqrt (gSq b0_SU2 (g₀ ^ 2) j) ≤
        kpCouplingThreshold C_sf C_lf c_P μ γ_poly a_KP := by
    intro j
    have hpos : 0 < gSq b0_SU2 (g₀ ^ 2) j := gSq_pos b0_SU2_pos hg02_pos j
    have hle0 : gSq b0_SU2 (g₀ ^ 2) j ≤ g₀ ^ 2 := by
      have hanti := gSq_antitone b0_SU2_pos hg02_pos (Nat.zero_le j)
      simpa [gSq_zero] using hanti
    refine ⟨Real.sqrt_pos.mpr hpos, ?_⟩
    calc
      Real.sqrt (gSq b0_SU2 (g₀ ^ 2) j) ≤ Real.sqrt (g₀ ^ 2) := Real.sqrt_le_sqrt hle0
      _ = g₀ := Real.sqrt_sq hg0_pos.le
      _ ≤ kpCouplingThreshold C_sf C_lf c_P μ γ_poly a_KP := hg0_le
  have hkp :
      ∀ (j N_blk : ℕ)
        (P_poly : Finset (Finset (Fin N_blk)))
        (_hnonempty : ∀ X ∈ P_poly, 1 ≤ X.card)
        (_hanimal : ∀ m : ℕ, 1 ≤ m → ((P_poly.filter fun X => X.card = m).card : ℝ) ≤ μ ^ m)
        (a_next : Finset (Fin N_blk) → ℝ)
        (_hact : ∀ X ∈ P_poly,
          a_next X ≤
            (C_sf * (Real.sqrt (gSq b0_SU2 (g₀ ^ 2) j)) ^ 4 +
              C_lf * Real.exp (-c_P / (Real.sqrt (gSq b0_SU2 (g₀ ^ 2) j)) ^ 2)) *
            Real.exp (-γ_poly * (X.card : ℝ))),
        ∑ X ∈ P_poly, a_next X * Real.exp (a_KP * (X.card : ℝ)) ≤ a_KP := by
    intro j N_blk P_poly hnonempty hanimal a_next hact
    have hgj := hgj_in j
    exact kp_convergence_uniform_in_N_blk hCsf hClf hcP hμ ha hγ
      hgj.1 hgj.2 P_poly hnonempty hanimal a_next hact
  have hfloor :=
    ir_matching_balaban_implies_continuum_mass_gap_floor
      (wilson4DLatticeMass_pos hβ_IR_ne hβ_IR_lt) hL_max hCsf hClf hcP hg02_pos
      h0_le β m_lat n m_tower ε hL hUV hIR hε_nn hε_le hstep
  exact ⟨hg_max_pos, hgj_in, hkp, hfloor.1, hfloor.2⟩

end OneLoopSchurDetAndMultiScaleAF

-- ============================================================================
-- Kernel Axiom Audits (Standard Lean Axioms Only)
-- ============================================================================

#print axioms combes_thomas_propagator_decay
#print axioms schur_test_symm_quad_bound
#print axioms coupled_multiblock_coercivity
#print axioms coupled_multiblock_combes_thomas_decay
#print axioms coupled_multiblock_51d_4d_combes_thomas_decay
#print axioms coupled_block_level_combes_thomas_decay
#print axioms joint_polymer_activity_bound
#print axioms kpCouplingThreshold_pos
#print axioms kp_convergence_uniform_in_N_blk
#print axioms irrelevant_remainder_contraction_and_summability
#print axioms one_loop_log_det_perturbation_bound
#print axioms one_loop_log_det_scaled_perturbation
#print axioms one_loop_schur_det_running_coupling_shift
#print axioms su2_one_loop_schur_det_running_coupling_shift
#print axioms coupled_multiblock_all_scales_rg_survival
#print axioms coupled_multiblock_ir_matching_mass_gap_floor

end MathIR.YM.BalabanCoupledMultiBlockRGContraction
