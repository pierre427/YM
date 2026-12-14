/-
  MathIR/YM/SU2PhysicalTransferOperator.lean
  ------------------------------------------
  Actual Physical Temporal-Gauge Euclidean Transfer Operator `T_phys` of 4D `SU(2)`
  Wilson Lattice Gauge Theory (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`,
  zero warnings, standard axioms only).

  Addresses Priority C of `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md` (Categories C & D):
  constructing the actual physical temporal-gauge Euclidean transfer kernel `K_phys(U, V)`
  and transfer operator `T_phys` on a finite spatial slice `Σ` directly from the physical
  `SU(2)` Wilson measure (`MathIR.YM.SU2PhysicalWilson`) and Osterwalder–Seiler reflection
  positivity (`MathIR.YM.OsterwalderSeiler`), without synthetic-model substitutions.

  What this module establishes (proved in Lean 4.32.0 + Mathlib):
  1. **Physical Temporal-Gauge `SU(2)` Transfer Kernel `transferKernel β L U V`:**
     - Single time-slice configuration space `SliceConfig L := GaugeConfig L.E` with
       canonical product Haar probability measure `sliceHaar L := prodHaarMeasure L.E canonicalHaarSU2`.
     - Spatial half-action `S_half β L U := (1 / 2) * wilsonAction β L U` and temporal-gauge
       time-like plaquette coupling `timeKinetic β L U V := β * ∑ e, halfTr (U e * (V e)⁻¹)`.
     - Full physical transfer kernel `transferKernel β L U V := exp (S_half β L U + S_half β L V + timeKinetic β L U V)`.
     - `transferKernel_pos`: `0 < transferKernel β L U V`.
     - `transferKernel_symm`: `transferKernel β L U V = transferKernel β L V U`.
     - `transferKernel_bounds`: for `0 ≤ β`,
       `exp (-β * (L.P + L.E)) ≤ transferKernel β L U V ≤ exp (β * (L.P + L.E))`.
     - `transferKernel_gauge_invariant`: exact spatial gauge invariance under every
       `g : GaugeTransform L.V`,
       `transferKernel β L (applyGauge L g U) (applyGauge L g V) = transferKernel β L U V`.
  2. **Exact Osterwalder–Seiler Reflection Positivity & Physical OS Hilbert Space:**
     - Exact 4-channel decomposition of `timeKinetic` via `SU2PhysicalWilson.halfTr_mul_inv_eq_dot`
       flattened over `Fin L.E × Fin 4 ≃ Fin (L.E * 4)`, identifying `transferKernel β L` with
       `OsterwalderSeiler.boltzmannKernel`.
     - `su2_transfer_kernel_reflection_positive`: for `0 ≤ β` and every
       `F : BoundedMeasurableObs (SliceConfig L)`,
       `0 ≤ ∫ U, (∫ V, F U * F V * transferKernel β L U V ∂(sliceHaar L)) ∂(sliceHaar L)`.
     - Direct instantiation of `OSHilbertCompletion.OSForm` (`physicalOSForm`) and the
       completed real Hilbert space `PhysicalOSHilbert hβ L` (`CompleteSpace` and
       `InnerProductSpace ℝ`), reproducing the exact physical `SU(2)` transfer pairing
       (`physicalOSHilbert_inner_mk`).
  3. **Actual Physical Transfer Operator `transferOp β L` (`T_phys`):**
     - `(transferOp β L F) U := ∫ V, transferKernel β L U V * F V ∂(sliceHaar L)`.
     - `transferOp_bounded_measurable`: maps `BoundedMeasurableObs (SliceConfig L)` into itself
       with explicit `L^∞` bound `|transferOp β L F U| ≤ exp (β * (L.P + L.E)) * M_F` (for `0 ≤ β`).
     - `transferOp_symm`: exact self-adjointness on `L²(sliceHaar L)`:
       `∫ U, F U * transferOp β L G U ∂(sliceHaar L) = ∫ U, transferOp β L F U * G U ∂(sliceHaar L)`.
     - `transferOp_pos_semidef`: positive semidefiniteness `0 ≤ ∫ U, F U * transferOp β L F U ∂(sliceHaar L)`.
     - `transferOp_perron_frobenius_pos`: strict positivity-improving (Perron–Frobenius) property —
       if `∀ V, 0 ≤ F V` and `0 < ∫ V, F V ∂(sliceHaar L)`, then `∀ U, 0 < transferOp β L F U`.
     - `transferOp_commutes_gauge` & `transferOp_preserves_gauge_invariant`: exact commutation
       with every spatial gauge transformation `applyGauge L g`, preserving the physical
       gauge-invariant subspace.
     - Exact 2-slice and `n`-slice temporal-gauge Wilson correlator identities:
       `twoSliceCorrelator_eq_transferOp`, `twoSlicePartitionFn_pos`,
       `multiSliceCorrelator_eq_iter_transferOp`, and nonnegativity of all `n`-step
       autocorrelations `multiSliceCorrelator_self_nonneg`.

  `what_it_does_not_establish`:
  - Does NOT establish compactness (Hilbert–Schmidt / trace-class) spectral decomposition of
    `T_phys` on `L²(sliceHaar L)`, uniqueness of the Perron–Frobenius ground state, or a
    quantitative spectral gap `λ₁ / λ₀ < 1` uniform in spatial volume `|L|`.
  - Does NOT establish the thermodynamic limit (`|L| → ∞`), continuum limit (`a ↓ 0`),
    or existence of a continuum 4D Yang–Mills mass gap (`scope: "exploratory_research"`).
  - Operates in temporal gauge (`U_t = 1`); does NOT formalize the full covariant
    projection `P_gauge` onto `L²(SliceConfig L / GaugeTransform L.V)` as a bounded
    orthogonal projection on `PhysicalOSHilbert`.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2PhysicalWilsonMeasure
import MathIR.YM.OsterwalderSeilerReflectionPositivityBridge

set_option maxHeartbeats 400000

open scoped BigOperators RealInnerProductSpace ENNReal
open MeasureTheory Filter
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.OSHilbertCompletion

namespace MathIR.YM.SU2PhysicalTransfer

noncomputable section

-- ============================================================================
-- Section 1: Physical Temporal-Gauge `SU(2)` Transfer Kernel on Spatial Slice `L`
-- ============================================================================

/-- Configuration space of a single spatial time slice `L` in temporal gauge:
    one `SU(2)` link variable per spatial edge `e : Fin L.E`. -/
abbrev SliceConfig (L : FiniteLattice) := GaugeConfig L.E

/-- Canonical product Haar probability measure `∏_{e ∈ L.E} dH(U_e)` on a spatial slice `L`. -/
noncomputable def sliceHaar (L : FiniteLattice) : Measure (SliceConfig L) :=
  prodHaarMeasure L.E canonicalHaarSU2

instance isProbabilityMeasure_sliceHaar (L : FiniteLattice) :
    IsProbabilityMeasure (sliceHaar L) := by
  unfold sliceHaar
  infer_instance

/-- Spatial half-action `S_half(β, L, U) = (1 / 2) * S_W(β, L, U)` on a single time slice. -/
def S_half (β : ℝ) (L : FiniteLattice) (U : SliceConfig L) : ℝ :=
  (1 / 2 : ℝ) * wilsonAction β L U

/-- Time-like kinetic plaquette coupling in temporal gauge (`U_t = 1`):
    each time-like plaquette over spatial link `e` has holonomy `U_e V_e⁻¹`, giving
    `K_kin(β, L, U, V) = β ∑_{e ∈ L.E} halfTr (U_e V_e⁻¹)`. -/
def timeKinetic (β : ℝ) (L : FiniteLattice) (U V : SliceConfig L) : ℝ :=
  β * ∑ e : Fin L.E, halfTr (U e * (V e)⁻¹)

/-- Full physical temporal-gauge `SU(2)` transfer kernel on spatial slice `L`:
    `K_phys(U, V) = exp (S_half(U) + S_half(V) + timeKinetic(U, V))`. -/
noncomputable def transferKernel (β : ℝ) (L : FiniteLattice) (U V : SliceConfig L) : ℝ :=
  Real.exp (S_half β L U + S_half β L V + timeKinetic β L U V)

lemma continuous_wilsonAction (β : ℝ) (L : FiniteLattice) :
    Continuous (wilsonAction β L) := by
  unfold wilsonAction
  refine continuous_const.mul ?_
  exact continuous_finsetSum Finset.univ fun p _ =>
    continuous_halfTr.comp (continuous_plaqHolonomy L p)

lemma continuous_S_half (β : ℝ) (L : FiniteLattice) :
    Continuous (S_half β L) :=
  continuous_const.mul (continuous_wilsonAction β L)

lemma abs_wilsonAction_le (β : ℝ) (L : FiniteLattice) (U : SliceConfig L) :
    |wilsonAction β L U| ≤ |β| * (L.P : ℝ) := by
  have hsum : |∑ p : Fin L.P, halfTr (plaqHolonomy L U p)| ≤ (L.P : ℝ) := by
    calc
      |∑ p : Fin L.P, halfTr (plaqHolonomy L U p)|
          ≤ ∑ p : Fin L.P, |halfTr (plaqHolonomy L U p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Fin L.P, (1 : ℝ) :=
            Finset.sum_le_sum fun p _ => abs_le.mpr (halfTr_mem_Icc (plaqHolonomy L U p))
      _ = (L.P : ℝ) := by simp
  unfold wilsonAction
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hsum (abs_nonneg β)

lemma abs_S_half_le (β : ℝ) (L : FiniteLattice) (U : SliceConfig L) :
    |S_half β L U| ≤ (1 / 2 : ℝ) * |β| * (L.P : ℝ) := by
  unfold S_half
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_wilsonAction_le β L U) (by positivity)

lemma S_half_gauge_invariant (β : ℝ) (L : FiniteLattice)
    (g : GaugeTransform L.V) (U : SliceConfig L) :
    S_half β L (applyGauge L g U) = S_half β L U := by
  unfold S_half
  rw [wilsonAction_gauge_invariant]

lemma continuous_timeKinetic (β : ℝ) (L : FiniteLattice) :
    Continuous (Function.uncurry (timeKinetic β L)) := by
  unfold Function.uncurry timeKinetic
  refine continuous_const.mul ?_
  refine continuous_finsetSum Finset.univ fun e _ => ?_
  exact continuous_halfTr.comp
    (((continuous_apply e).comp continuous_fst).mul
      (((continuous_apply e).comp continuous_snd).inv))

lemma abs_timeKinetic_le (β : ℝ) (L : FiniteLattice) (U V : SliceConfig L) :
    |timeKinetic β L U V| ≤ |β| * (L.E : ℝ) := by
  have hsum : |∑ e : Fin L.E, halfTr (U e * (V e)⁻¹)| ≤ (L.E : ℝ) := by
    calc
      |∑ e : Fin L.E, halfTr (U e * (V e)⁻¹)|
          ≤ ∑ e : Fin L.E, |halfTr (U e * (V e)⁻¹)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e : Fin L.E, (1 : ℝ) :=
            Finset.sum_le_sum fun e _ => abs_le.mpr (halfTr_mem_Icc (U e * (V e)⁻¹))
      _ = (L.E : ℝ) := by simp
  unfold timeKinetic
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hsum (abs_nonneg β)

lemma timeKinetic_symm (β : ℝ) (L : FiniteLattice) (U V : SliceConfig L) :
    timeKinetic β L U V = timeKinetic β L V U := by
  unfold timeKinetic
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← halfTr_inv (U e * (V e)⁻¹)]
  simp [mul_inv_rev]

/-- Exact spatial gauge invariance of the time-like plaquette coupling:
    `halfTr ((g_x u g_y⁻¹) * (g_x v g_y⁻¹)⁻¹) = halfTr (u * v⁻¹)`. -/
lemma halfTr_mul_inv_gauge_invariant (gx gy u v : SU2) :
    halfTr ((gx * u * gy⁻¹) * (gx * v * gy⁻¹)⁻¹) = halfTr (u * v⁻¹) := by
  have h : (gx * u * gy⁻¹) * (gx * v * gy⁻¹)⁻¹ = gx * (u * v⁻¹) * gx⁻¹ := by
    group
  rw [h, halfTr_conj]

lemma timeKinetic_gauge_invariant (β : ℝ) (L : FiniteLattice)
    (g : GaugeTransform L.V) (U V : SliceConfig L) :
    timeKinetic β L (applyGauge L g U) (applyGauge L g V) = timeKinetic β L U V := by
  unfold timeKinetic applyGauge
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  exact halfTr_mul_inv_gauge_invariant (g (L.src e)) (g (L.dst e)) (U e) (V e)

/-- Strict positivity of the physical `SU(2)` transfer kernel everywhere. -/
theorem transferKernel_pos (β : ℝ) (L : FiniteLattice) (U V : SliceConfig L) :
    0 < transferKernel β L U V :=
  Real.exp_pos _

/-- Symmetry of the physical `SU(2)` transfer kernel: `K_phys(U, V) = K_phys(V, U)`. -/
theorem transferKernel_symm (β : ℝ) (L : FiniteLattice) (U V : SliceConfig L) :
    transferKernel β L U V = transferKernel β L V U := by
  unfold transferKernel
  rw [timeKinetic_symm]
  congr 1
  ring

/-- Uniform two-sided bounds on `transferKernel β L U V` for any `β : ℝ`:
    `exp (-|β| * (L.P + L.E)) ≤ transferKernel β L U V ≤ exp (|β| * (L.P + L.E))`. -/
theorem transferKernel_bounds_abs (β : ℝ) (L : FiniteLattice) (U V : SliceConfig L) :
    Real.exp (-|β| * ((L.P : ℝ) + (L.E : ℝ))) ≤ transferKernel β L U V ∧
      transferKernel β L U V ≤ Real.exp (|β| * ((L.P : ℝ) + (L.E : ℝ))) := by
  have hU := abs_le.mp (abs_S_half_le β L U)
  have hV := abs_le.mp (abs_S_half_le β L V)
  have hK := abs_le.mp (abs_timeKinetic_le β L U V)
  unfold transferKernel
  constructor
  · exact Real.exp_le_exp.mpr (by linarith [hU.1, hV.1, hK.1])
  · exact Real.exp_le_exp.mpr (by linarith [hU.2, hV.2, hK.2])

/-- Uniform two-sided bounds on `transferKernel β L U V` for nonnegative coupling `β ≥ 0`:
    `exp (-β * (L.P + L.E)) ≤ transferKernel β L U V ≤ exp (β * (L.P + L.E))`. -/
theorem transferKernel_bounds {β : ℝ} (hβ : 0 ≤ β) (L : FiniteLattice) (U V : SliceConfig L) :
    Real.exp (-β * ((L.P : ℝ) + (L.E : ℝ))) ≤ transferKernel β L U V ∧
      transferKernel β L U V ≤ Real.exp (β * ((L.P : ℝ) + (L.E : ℝ))) := by
  simpa [abs_of_nonneg hβ] using transferKernel_bounds_abs β L U V

/-- **Exact Spatial Gauge Invariance of the Physical `SU(2)` Transfer Kernel:**
    For any spatial gauge transformation `g : GaugeTransform L.V`,
    `transferKernel β L (applyGauge L g U) (applyGauge L g V) = transferKernel β L U V`. -/
theorem transferKernel_gauge_invariant (β : ℝ) (L : FiniteLattice)
    (g : GaugeTransform L.V) (U V : SliceConfig L) :
    transferKernel β L (applyGauge L g U) (applyGauge L g V) = transferKernel β L U V := by
  unfold transferKernel
  rw [S_half_gauge_invariant, S_half_gauge_invariant, timeKinetic_gauge_invariant]

lemma continuous_transferKernel (β : ℝ) (L : FiniteLattice) :
    Continuous (Function.uncurry (transferKernel β L)) := by
  unfold Function.uncurry transferKernel
  exact Real.continuous_exp.comp
    (((continuous_S_half β L).comp continuous_fst).add
      ((continuous_S_half β L).comp continuous_snd) |>.add
      (continuous_timeKinetic β L))

/-- The physical `SU(2)` transfer kernel packaged as a `BoundedMeasurableKernel (SliceConfig L)`. -/
noncomputable def transferKernelBM (β : ℝ) (L : FiniteLattice) :
    BoundedMeasurableKernel (SliceConfig L) where
  toFun := transferKernel β L
  measurable' := (continuous_transferKernel β L).measurable
  bounded' :=
    ⟨Real.exp (|β| * ((L.P : ℝ) + (L.E : ℝ))), fun U V => by
      rw [abs_of_pos (transferKernel_pos β L U V)]
      exact (transferKernel_bounds_abs β L U V).2⟩

-- ============================================================================
-- Section 2: Exact Osterwalder–Seiler Positivity & `PhysicalOSHilbert`
-- ============================================================================

lemma continuous_coord (μ : Fin 4) : Continuous (fun u : SU2 => coord u μ) := by
  fin_cases μ
  · exact Quaternion.continuous_re.comp SU2.continuous_val
  · exact Quaternion.continuous_imI.comp SU2.continuous_val
  · exact Quaternion.continuous_imJ.comp SU2.continuous_val
  · exact Quaternion.continuous_imK.comp SU2.continuous_val

lemma abs_coord_le_one (u : SU2) (μ : Fin 4) : |coord u μ| ≤ 1 := by
  have hsq : (coord u μ) ^ 2 ≤ 1 := by
    have hsum := coord_norm_sq u
    have hle : (coord u μ) ^ 2 ≤ ∑ ν : Fin 4, (coord u ν) ^ 2 :=
      Finset.single_le_sum (f := fun ν : Fin 4 => (coord u ν) ^ 2)
        (fun ν _ => sq_nonneg _) (Finset.mem_univ μ)
    linarith
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Negative spatial half-action `-S_half β L` as a `BoundedMeasurableObs (SliceConfig L)`,
    matching the sign convention `exp (-S_+(U) - S_+(V) + ...)` of `boltzmannKernel`. -/
def negSHalfObs (β : ℝ) (L : FiniteLattice) : BoundedMeasurableObs (SliceConfig L) where
  toFun := fun U => -S_half β L U
  measurable' := (continuous_S_half β L).neg.measurable
  bounded' :=
    ⟨(1 / 2 : ℝ) * |β| * (L.P : ℝ), fun U => by
      rw [abs_neg]
      exact abs_S_half_le β L U⟩

/-- Flattened 4-channel `S³` coordinate observables `A_i(U) = coord (U e) μ` indexed by
    `i : Fin (L.E * 4)` via `finProdFinEquiv.symm`. -/
def sliceCoordObs (L : FiniteLattice) (i : Fin (L.E * 4)) :
    BoundedMeasurableObs (SliceConfig L) where
  toFun := fun U => coord (U (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2
  measurable' :=
    ((continuous_coord (finProdFinEquiv.symm i).2).comp
      (continuous_apply (finProdFinEquiv.symm i).1)).measurable
  bounded' := ⟨1, fun _ => abs_coord_le_one _ _⟩

/-- Exact 4-channel Euclidean inner-product decomposition of the temporal-gauge kinetic term:
    `timeKinetic β L U V = ∑ e, ∑ μ, β * coord (U e) μ * coord (V e) μ`. -/
theorem timeKinetic_eq_double_sum (β : ℝ) (L : FiniteLattice) (U V : SliceConfig L) :
    timeKinetic β L U V =
      ∑ e : Fin L.E, ∑ μ : Fin 4, β * coord (U e) μ * coord (V e) μ := by
  unfold timeKinetic
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [halfTr_mul_inv_eq_dot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => by ring

/-- Exact identification of `transferKernel β L` with `OsterwalderSeiler.boltzmannKernel`. -/
theorem transferKernel_eq_boltzmannKernel (β : ℝ) (L : FiniteLattice) (U V : SliceConfig L) :
    transferKernel β L U V =
      boltzmannKernel (negSHalfObs β L) (fun _ : Fin (L.E * 4) => β)
        (fun i => sliceCoordObs L i) U V := by
  unfold transferKernel boltzmannKernel
  congr 1
  have hS : -(negSHalfObs β L U) - negSHalfObs β L V = S_half β L U + S_half β L V := by
    change -(-S_half β L U) - (-S_half β L V) = S_half β L U + S_half β L V
    ring
  have hK :
      ∑ i : Fin (L.E * 4), β * sliceCoordObs L i U * sliceCoordObs L i V =
        timeKinetic β L U V := by
    rw [timeKinetic_eq_double_sum]
    calc
      ∑ i : Fin (L.E * 4), β * sliceCoordObs L i U * sliceCoordObs L i V
          = ∑ p : Fin L.E × Fin 4, β * coord (U p.1) p.2 * coord (V p.1) p.2 :=
            Equiv.sum_comp finProdFinEquiv.symm
              (fun p : Fin L.E × Fin 4 => β * coord (U p.1) p.2 * coord (V p.1) p.2)
      _ = ∑ e : Fin L.E, ∑ μ : Fin 4, β * coord (U e) μ * coord (V e) μ :=
            Fintype.sum_prod_type _
  rw [hS, hK]

/-- **Exact Osterwalder–Seiler Reflection Positivity of the Physical `SU(2)` Transfer Kernel:**
    For every coupling `β ≥ 0`, every finite spatial slice `L`, and every bounded measurable
    observable `F : BoundedMeasurableObs (SliceConfig L)`,
    `0 ≤ ∫ U, (∫ V, F U * F V * transferKernel β L U V ∂(sliceHaar L)) ∂(sliceHaar L)`. -/
theorem su2_transfer_kernel_reflection_positive
    {β : ℝ} (hβ : 0 ≤ β) (L : FiniteLattice)
    (F : BoundedMeasurableObs (SliceConfig L)) :
    0 ≤ ∫ U, (∫ V, F U * F V * transferKernel β L U V ∂(sliceHaar L)) ∂(sliceHaar L) := by
  have hRP := osterwalder_seiler_boltzmann_reflection_positive
    (sliceHaar L) (negSHalfObs β L) (fun _ : Fin (L.E * 4) => β) (fun _ => hβ)
    (sliceCoordObs L) F
  have hfun : transferKernel β L =
      boltzmannKernel (negSHalfObs β L) (fun _ : Fin (L.E * 4) => β)
        (fun i => sliceCoordObs L i) := by
    ext U V
    exact transferKernel_eq_boltzmannKernel β L U V
  simpa [osKernelPairing, hfun] using hRP

/-- `IsReflectionPositive` predicate version for `transferKernel β L`. -/
theorem isReflectionPositive_transferKernel {β : ℝ} (hβ : 0 ≤ β) (L : FiniteLattice) :
    IsReflectionPositive (sliceHaar L) (transferKernel β L) :=
  fun F => su2_transfer_kernel_reflection_positive hβ L F

/-- **Physical `SU(2)` OS Bilinear Form:**
    Direct instantiation of `OSHilbertCompletion.OSForm (BoundedMeasurableObs (SliceConfig L))`
    from the physical temporal-gauge `SU(2)` transfer kernel `transferKernel β L`. -/
noncomputable def physicalOSForm {β : ℝ} (hβ : 0 ≤ β) (L : FiniteLattice) :
    OSForm (BoundedMeasurableObs (SliceConfig L)) where
  B := osKernelBilin (sliceHaar L) (transferKernelBM β L)
  symm := fun F G =>
    osKernelPairing_symm (sliceHaar L) (transferKernelBM β L) (transferKernel_symm β L) F G
  nonneg := fun F =>
    su2_transfer_kernel_reflection_positive hβ L F

/-- **Physical `SU(2)` OS Hilbert Space `PhysicalOSHilbert hβ L`:**
    The genuine completed real Hilbert space constructed from `transferKernel β L`
    via `OSHilbertCompletion.OSHilbert`. -/
abbrev PhysicalOSHilbert {β : ℝ} (hβ : 0 ≤ β) (L : FiniteLattice) :=
  OSHilbert (physicalOSForm hβ L)

noncomputable example {β : ℝ} (hβ : 0 ≤ β) (L : FiniteLattice) :
    CompleteSpace (PhysicalOSHilbert hβ L) :=
  inferInstance

noncomputable example {β : ℝ} (hβ : 0 ≤ β) (L : FiniteLattice) :
    InnerProductSpace ℝ (PhysicalOSHilbert hβ L) :=
  inferInstance

/-- **Physical OS Hilbert Inner-Product Reproduction:**
    On bounded measurable observables `F, G`, the inner product on `PhysicalOSHilbert hβ L`
    equals the exact 2-slice physical `SU(2)` transfer pairing. -/
theorem physicalOSHilbert_inner_mk {β : ℝ} (hβ : 0 ≤ β) (L : FiniteLattice)
    (F G : BoundedMeasurableObs (SliceConfig L)) :
    ⟪osToHilbert (physicalOSForm hβ L) (osMk (physicalOSForm hβ L) F),
      osToHilbert (physicalOSForm hβ L) (osMk (physicalOSForm hβ L) G)⟫ =
      ∫ U, (∫ V, F U * G V * transferKernel β L U V ∂(sliceHaar L)) ∂(sliceHaar L) :=
  osToHilbert_inner_mk (physicalOSForm hβ L) F G

-- ============================================================================
-- Section 3: Actual Physical Transfer Operator `T_phys` on Bounded Measurable Functions
-- ============================================================================

/-- Raw integral action of the physical temporal-gauge transfer operator `T_phys`:
    `(T_phys F)(U) = ∫ V, transferKernel β L U V * F V ∂(sliceHaar L)`. -/
noncomputable def transferOpFun (β : ℝ) (L : FiniteLattice)
    (F : SliceConfig L → ℝ) (U : SliceConfig L) : ℝ :=
  ∫ V, transferKernel β L U V * F V ∂(sliceHaar L)

lemma integrable_transferKernel_mul (β : ℝ) (L : FiniteLattice)
    (F : BoundedMeasurableObs (SliceConfig L)) (U : SliceConfig L) :
    Integrable (fun V => transferKernel β L U V * F V) (sliceHaar L) := by
  have hmeas : Measurable (fun V => transferKernel β L U V * F V) :=
    ((continuous_transferKernel β L).measurable.comp
      (measurable_const.prodMk measurable_id)).mul F.measurable'
  rcases F.nonneg_bound with ⟨MF, _, hMF⟩
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (Real.exp (|β| * ((L.P : ℝ) + (L.E : ℝ))) * MF) (Eventually.of_forall fun V => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (transferKernel_pos β L U V)]
  exact mul_le_mul (transferKernel_bounds_abs β L U V).2 (hMF V) (abs_nonneg _)
    (Real.exp_pos _).le

/-- Explicit pointwise `L^∞` bound on `transferOpFun β L F` for any uniform bound `M_F` on `F`. -/
theorem transferOpFun_abs_le_abs (β : ℝ) (L : FiniteLattice)
    (F : BoundedMeasurableObs (SliceConfig L)) {MF : ℝ}
    (hMF : ∀ V, |F V| ≤ MF) (U : SliceConfig L) :
    |transferOpFun β L F U| ≤ Real.exp (|β| * ((L.P : ℝ) + (L.E : ℝ))) * MF := by
  unfold transferOpFun
  calc
    |∫ V, transferKernel β L U V * F V ∂(sliceHaar L)|
        = ‖∫ V, transferKernel β L U V * F V ∂(sliceHaar L)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ V, ‖transferKernel β L U V * F V‖ ∂(sliceHaar L) :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ _V, (Real.exp (|β| * ((L.P : ℝ) + (L.E : ℝ))) * MF) ∂(sliceHaar L) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun V => ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (transferKernel_pos β L U V)]
          exact mul_le_mul (transferKernel_bounds_abs β L U V).2 (hMF V) (abs_nonneg _)
            (Real.exp_pos _).le
    _ = Real.exp (|β| * ((L.P : ℝ) + (L.E : ℝ))) * MF := by
          simp [integral_const, probReal_univ]

/-- **Actual Physical Transfer Operator `T_phys`** acting on `BoundedMeasurableObs (SliceConfig L)`:
    `(transferOp β L F) U = ∫ V, transferKernel β L U V * F V ∂(sliceHaar L)`. -/
noncomputable def transferOp (β : ℝ) (L : FiniteLattice)
    (F : BoundedMeasurableObs (SliceConfig L)) : BoundedMeasurableObs (SliceConfig L) where
  toFun := transferOpFun β L F
  measurable' := by
    have hprod : Measurable (fun p : SliceConfig L × SliceConfig L =>
        transferKernel β L p.1 p.2 * F p.2) :=
      (continuous_transferKernel β L).measurable.mul (F.measurable'.comp measurable_snd)
    exact hprod.stronglyMeasurable.integral_prod_right'.measurable
  bounded' := by
    rcases F.bounded' with ⟨MF, hMF⟩
    exact ⟨Real.exp (|β| * ((L.P : ℝ) + (L.E : ℝ))) * MF,
      fun U => transferOpFun_abs_le_abs β L F hMF U⟩

@[simp] lemma transferOp_apply (β : ℝ) (L : FiniteLattice)
    (F : BoundedMeasurableObs (SliceConfig L)) (U : SliceConfig L) :
    transferOp β L F U = ∫ V, transferKernel β L U V * F V ∂(sliceHaar L) := rfl

/-- Explicit `L^∞` operator bound for `β ≥ 0`:
    if `∀ V, |F V| ≤ M_F`, then `∀ U, |transferOp β L F U| ≤ exp (β * (L.P + L.E)) * M_F`. -/
theorem transferOp_bounded_measurable {β : ℝ} (hβ : 0 ≤ β) (L : FiniteLattice)
    (F : BoundedMeasurableObs (SliceConfig L)) {MF : ℝ} (hMF : ∀ V, |F V| ≤ MF) :
    Measurable (transferOp β L F) ∧
      ∀ U : SliceConfig L, |transferOp β L F U| ≤ Real.exp (β * ((L.P : ℝ) + (L.E : ℝ))) * MF := by
  refine ⟨(transferOp β L F).measurable', fun U => ?_⟩
  change |transferOpFun β L F U| ≤ Real.exp (β * ((L.P : ℝ) + (L.E : ℝ))) * MF
  simpa [abs_of_nonneg hβ] using transferOpFun_abs_le_abs β L F hMF U

/-- Exact bridge between the `L²(sliceHaar L)` matrix element `⟪F, T_phys G⟫` and the
    Osterwalder–Seiler kernel pairing `osKernelPairing`. -/
theorem integral_mul_transferOp_eq_osKernelPairing (β : ℝ) (L : FiniteLattice)
    (F G : BoundedMeasurableObs (SliceConfig L)) :
    ∫ U, F U * transferOp β L G U ∂(sliceHaar L) =
      osKernelPairing (sliceHaar L) (transferKernel β L) F G := by
  unfold osKernelPairing
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [transferOp_apply]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  ring

/-- **Self-Adjointness of `T_phys` on `L²(sliceHaar L)`:**
    `∫ U, F U * transferOp β L G U ∂(sliceHaar L) = ∫ U, transferOp β L F U * G U ∂(sliceHaar L)`. -/
theorem transferOp_symm (β : ℝ) (L : FiniteLattice)
    (F G : BoundedMeasurableObs (SliceConfig L)) :
    ∫ U, F U * transferOp β L G U ∂(sliceHaar L) =
      ∫ U, transferOp β L F U * G U ∂(sliceHaar L) := by
  rw [integral_mul_transferOp_eq_osKernelPairing β L F G]
  have hsymm : osKernelPairing (sliceHaar L) (transferKernel β L) F G =
      osKernelPairing (sliceHaar L) (transferKernel β L) G F :=
    osKernelPairing_symm (sliceHaar L) (transferKernelBM β L) (transferKernel_symm β L) F G
  rw [hsymm, ← integral_mul_transferOp_eq_osKernelPairing β L G F]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  ring

/-- **Strict Positivity (`T_phys ≥ 0` on `L²(sliceHaar L)`):**
    For `β ≥ 0` and every `F : BoundedMeasurableObs (SliceConfig L)`,
    `0 ≤ ∫ U, F U * transferOp β L F U ∂(sliceHaar L)`. -/
theorem transferOp_pos_semidef {β : ℝ} (hβ : 0 ≤ β) (L : FiniteLattice)
    (F : BoundedMeasurableObs (SliceConfig L)) :
    0 ≤ ∫ U, F U * transferOp β L F U ∂(sliceHaar L) := by
  rw [integral_mul_transferOp_eq_osKernelPairing]
  exact su2_transfer_kernel_reflection_positive hβ L F

/-- **Perron–Frobenius Strict Positivity-Improving Property of `T_phys`:**
    If `F ≥ 0` pointwise and `∫ V, F V ∂(sliceHaar L) > 0`, then `(T_phys F)(U) > 0`
    for EVERY spatial gauge configuration `U : SliceConfig L`. -/
theorem transferOp_perron_frobenius_pos (β : ℝ) (L : FiniteLattice)
    (F : BoundedMeasurableObs (SliceConfig L))
    (hF_nn : ∀ V, 0 ≤ F V)
    (hF_int_pos : 0 < ∫ V, F V ∂(sliceHaar L)) :
    ∀ U : SliceConfig L, 0 < transferOp β L F U := by
  intro U
  set c : ℝ := Real.exp (-|β| * ((L.P : ℝ) + (L.E : ℝ)))
  have hc_pos : 0 < c := Real.exp_pos _
  have hle : c * ∫ V, F V ∂(sliceHaar L) ≤ transferOp β L F U := by
    rw [transferOp_apply, ← integral_const_mul]
    refine integral_mono ((F.integrable (sliceHaar L)).const_mul c)
      (integrable_transferKernel_mul β L F U) (fun V => ?_)
    exact mul_le_mul_of_nonneg_right (transferKernel_bounds_abs β L U V).1 (hF_nn V)
  exact lt_of_lt_of_le (mul_pos hc_pos hF_int_pos) hle

/-- Spatial gauge action on bounded measurable observables: `(g · F)(U) = F(applyGauge L g U)`. -/
def gaugeActObs (L : FiniteLattice) (g : GaugeTransform L.V)
    (F : BoundedMeasurableObs (SliceConfig L)) : BoundedMeasurableObs (SliceConfig L) where
  toFun := fun U => F (applyGauge L g U)
  measurable' :=
    F.measurable'.comp (measurePreserving_applyGauge L canonicalHaarSU2 g).measurable
  bounded' := by
    rcases F.bounded' with ⟨M, hM⟩
    exact ⟨M, fun U => hM (applyGauge L g U)⟩

@[simp] lemma gaugeActObs_apply (L : FiniteLattice) (g : GaugeTransform L.V)
    (F : BoundedMeasurableObs (SliceConfig L)) (U : SliceConfig L) :
    gaugeActObs L g F U = F (applyGauge L g U) := rfl

/-- **Exact Gauge Commutation of `T_phys`:**
    For any spatial gauge transformation `g : GaugeTransform L.V`,
    `transferOp β L (gaugeActObs L g F) U = transferOp β L F (applyGauge L g U)`. -/
theorem transferOp_commutes_gauge (β : ℝ) (L : FiniteLattice)
    (g : GaugeTransform L.V) (F : BoundedMeasurableObs (SliceConfig L)) (U : SliceConfig L) :
    transferOp β L (gaugeActObs L g F) U = transferOp β L F (applyGauge L g U) := by
  have hmp : MeasurePreserving (applyGauge L g) (sliceHaar L) (sliceHaar L) :=
    measurePreserving_applyGauge L canonicalHaarSU2 g
  have hrew :
      (fun V : SliceConfig L => transferKernel β L U V * F (applyGauge L g V)) =
        fun V : SliceConfig L =>
          (fun W : SliceConfig L => transferKernel β L (applyGauge L g U) W * F W)
            (applyGauge L g V) := by
    funext V
    dsimp only
    rw [transferKernel_gauge_invariant β L g U V]
  simp only [transferOp_apply, gaugeActObs_apply]
  rw [hrew]
  have hmeas_int : AEStronglyMeasurable
      (fun W : SliceConfig L => transferKernel β L (applyGauge L g U) W * F W) (sliceHaar L) :=
    (integrable_transferKernel_mul β L F (applyGauge L g U)).aestronglyMeasurable
  have hmap := integral_map (μ := sliceHaar L)
    (f := fun W : SliceConfig L => transferKernel β L (applyGauge L g U) W * F W)
    hmp.measurable.aemeasurable (by simpa [hmp.map_eq] using hmeas_int)
  rw [hmp.map_eq] at hmap
  exact hmap.symm

/-- **Gauge-Invariant Subspace Preservation:**
    If `F` is invariant under all spatial gauge transformations `g : GaugeTransform L.V`,
    then `transferOp β L F` is also invariant under all spatial gauge transformations. -/
theorem transferOp_preserves_gauge_invariant (β : ℝ) (L : FiniteLattice)
    (F : BoundedMeasurableObs (SliceConfig L))
    (hInv : ∀ (g : GaugeTransform L.V) (U : SliceConfig L), F (applyGauge L g U) = F U) :
    ∀ (g : GaugeTransform L.V) (U : SliceConfig L),
      transferOp β L F (applyGauge L g U) = transferOp β L F U := by
  intro g U
  rw [← transferOp_commutes_gauge β L g F U]
  have hEq : gaugeActObs L g F = F := by
    ext V
    exact hInv g V
  rw [hEq]

-- ============================================================================
-- Section 4: Exact 2-Slice & Multi-Slice Physical Wilson Correlators
-- ============================================================================

/-- Exact 2-slice temporal-gauge physical Wilson correlator:
    `∫ U, ∫ V, F(U) * G(V) * K_phys(U, V) dμ(V) dμ(U)`. -/
noncomputable def twoSliceCorrelator (β : ℝ) (L : FiniteLattice)
    (F G : SliceConfig L → ℝ) : ℝ :=
  ∫ U, (∫ V, F U * G V * transferKernel β L U V ∂(sliceHaar L)) ∂(sliceHaar L)

/-- Exact 2-slice temporal-gauge physical Wilson partition function:
    `Z₂(β, L) = ∫ U, ∫ V, K_phys(U, V) dμ(V) dμ(U)`. -/
noncomputable def twoSlicePartitionFn (β : ℝ) (L : FiniteLattice) : ℝ :=
  ∫ U, (∫ V, transferKernel β L U V ∂(sliceHaar L)) ∂(sliceHaar L)

/-- **Exact 2-Slice Correlator = Transfer Operator Matrix Element:** -/
theorem twoSliceCorrelator_eq_transferOp (β : ℝ) (L : FiniteLattice)
    (F G : BoundedMeasurableObs (SliceConfig L)) :
    twoSliceCorrelator β L F G = ∫ U, F U * transferOp β L G U ∂(sliceHaar L) :=
  (integral_mul_transferOp_eq_osKernelPairing β L F G).symm

/-- **Exact 2-Slice Partition Function = `∫ (T_phys 1)` and Strict Positivity:** -/
theorem twoSlicePartitionFn_eq_transferOp (β : ℝ) (L : FiniteLattice) :
    twoSlicePartitionFn β L = ∫ U, transferOp β L 1 U ∂(sliceHaar L) := by
  unfold twoSlicePartitionFn
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp [transferOp_apply]

theorem twoSlicePartitionFn_pos (β : ℝ) (L : FiniteLattice) :
    0 < twoSlicePartitionFn β L := by
  rw [twoSlicePartitionFn_eq_transferOp]
  set c : ℝ := Real.exp (-|β| * ((L.P : ℝ) + (L.E : ℝ)))
  have hc_pos : 0 < c := Real.exp_pos _
  have hle : c ≤ ∫ U, transferOp β L 1 U ∂(sliceHaar L) := by
    have hpt : ∀ U : SliceConfig L, c ≤ transferOp β L 1 U := by
      intro U
      have h := integral_mono (integrable_const c)
        (integrable_transferKernel_mul β L 1 U)
        (fun V => by
          change c ≤ transferKernel β L U V * 1
          rw [mul_one]
          exact (transferKernel_bounds_abs β L U V).1)
      simpa [transferOp_apply, integral_const, probReal_univ] using h
    have h2 := integral_mono (integrable_const c)
      ((transferOp β L 1).integrable (sliceHaar L)) hpt
    simpa [integral_const, probReal_univ] using h2
  exact lt_of_lt_of_le hc_pos hle

/-- Exact `n`-step temporal-gauge backward propagation of an observable `G` across `n`
    time-slice Haar integrals:
    - `n = 0`: `G(U)`
    - `n + 1`: `∫ V, transferKernel β L U V * multiSlicePropagate β L n G V ∂(sliceHaar L)`. -/
noncomputable def multiSlicePropagate (β : ℝ) (L : FiniteLattice) :
    ℕ → (SliceConfig L → ℝ) → (SliceConfig L → ℝ)
  | 0, G => G
  | n + 1, G => fun U => ∫ V, transferKernel β L U V * multiSlicePropagate β L n G V ∂(sliceHaar L)

/-- Exact `(n + 1)`-slice (`n`-step) temporal-gauge physical Wilson correlator:
    `⟨F(0) G(n)⟩_unnorm = ∫ U₀, F(U₀) * (∫ U₁, K(U₀,U₁) ... ∫ Uₙ, K(Uₙ₋₁,Uₙ) G(Uₙ))`. -/
noncomputable def multiSliceCorrelator (β : ℝ) (L : FiniteLattice) (n : ℕ)
    (F G : SliceConfig L → ℝ) : ℝ :=
  ∫ U, F U * multiSlicePropagate β L n G U ∂(sliceHaar L)

/-- **Exact `n`-Step Propagation Equals Iterated Transfer Operator `(transferOp β L)^[n]`:** -/
theorem multiSlicePropagate_eq_iter_transferOp (β : ℝ) (L : FiniteLattice) :
    ∀ (n : ℕ) (G : BoundedMeasurableObs (SliceConfig L)) (U : SliceConfig L),
      multiSlicePropagate β L n G U = ((transferOp β L)^[n] G) U
  | 0, _, _ => rfl
  | n + 1, G, U => by
      simp only [multiSlicePropagate, Function.iterate_succ_apply']
      rw [transferOp_apply]
      refine integral_congr_ae (Eventually.of_forall fun V => ?_)
      dsimp only
      rw [multiSlicePropagate_eq_iter_transferOp β L n G V]

/-- **Exact `n`-Step Temporal-Gauge Wilson Correlator = `⟪F, T_phys^n G⟫`:** -/
theorem multiSliceCorrelator_eq_iter_transferOp (β : ℝ) (L : FiniteLattice) (n : ℕ)
    (F G : BoundedMeasurableObs (SliceConfig L)) :
    multiSliceCorrelator β L n F G =
      ∫ U, F U * ((transferOp β L)^[n] G) U ∂(sliceHaar L) := by
  unfold multiSliceCorrelator
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  rw [multiSlicePropagate_eq_iter_transferOp]

/-- Shifting one power of `T_phys` across the `L²(sliceHaar L)` inner product:
    `⟪F, T_phys^{n+1} G⟫ = ⟪T_phys F, T_phys^n G⟫`. -/
lemma integral_mul_iter_transferOp_succ (β : ℝ) (L : FiniteLattice) (n : ℕ)
    (F G : BoundedMeasurableObs (SliceConfig L)) :
    ∫ U, F U * ((transferOp β L)^[n + 1] G) U ∂(sliceHaar L) =
      ∫ U, (transferOp β L F) U * ((transferOp β L)^[n] G) U ∂(sliceHaar L) := by
  rw [Function.iterate_succ_apply']
  exact transferOp_symm β L F ((transferOp β L)^[n] G)

/-- Shifting `k` powers of `T_phys` across the `L²(sliceHaar L)` inner product:
    `⟪F, T_phys^{k + m} G⟫ = ⟪T_phys^k F, T_phys^m G⟫`. -/
lemma integral_mul_iter_transferOp_add (β : ℝ) (L : FiniteLattice) :
    ∀ (k m : ℕ) (F G : BoundedMeasurableObs (SliceConfig L)),
      ∫ U, F U * ((transferOp β L)^[k + m] G) U ∂(sliceHaar L) =
        ∫ U, ((transferOp β L)^[k] F) U * ((transferOp β L)^[m] G) U ∂(sliceHaar L)
  | 0, _, _, _ => by simp
  | k + 1, m, F, G => by
      have h1 : k + 1 + m = (k + m) + 1 := by omega
      rw [h1, integral_mul_iter_transferOp_succ β L (k + m) F G,
        integral_mul_iter_transferOp_add β L k m (transferOp β L F) G,
        Function.iterate_succ_apply]

/-- **All-Steps Reflection Positivity of Physical `SU(2)` Autocorrelations:**
    For `β ≥ 0`, every `n : ℕ`, and every `F : BoundedMeasurableObs (SliceConfig L)`,
    the `n`-step temporal-gauge physical Wilson autocorrelation is nonnegative:
    `0 ≤ multiSliceCorrelator β L n F F`. -/
theorem multiSliceCorrelator_self_nonneg {β : ℝ} (hβ : 0 ≤ β) (L : FiniteLattice)
    (n : ℕ) (F : BoundedMeasurableObs (SliceConfig L)) :
    0 ≤ multiSliceCorrelator β L n F F := by
  rw [multiSliceCorrelator_eq_iter_transferOp]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    rw [integral_mul_iter_transferOp_add β L k k F F]
    exact integral_nonneg fun U => mul_self_nonneg _
  · subst hk
    have hsplit : 2 * k + 1 = k + (k + 1) := by omega
    rw [hsplit, integral_mul_iter_transferOp_add β L k (k + 1) F F]
    have hstep :
        ∫ U, ((transferOp β L)^[k] F) U * ((transferOp β L)^[k + 1] F) U ∂(sliceHaar L) =
          ∫ U, ((transferOp β L)^[k] F) U *
            (transferOp β L ((transferOp β L)^[k] F)) U ∂(sliceHaar L) := by
      rw [Function.iterate_succ_apply']
    rw [hstep]
    exact transferOp_pos_semidef hβ L ((transferOp β L)^[k] F)

end

end MathIR.YM.SU2PhysicalTransfer

#print axioms MathIR.YM.SU2PhysicalTransfer.transferKernel_pos
#print axioms MathIR.YM.SU2PhysicalTransfer.transferKernel_symm
#print axioms MathIR.YM.SU2PhysicalTransfer.transferKernel_bounds
#print axioms MathIR.YM.SU2PhysicalTransfer.transferKernel_gauge_invariant
#print axioms MathIR.YM.SU2PhysicalTransfer.su2_transfer_kernel_reflection_positive
#print axioms MathIR.YM.SU2PhysicalTransfer.physicalOSHilbert_inner_mk
#print axioms MathIR.YM.SU2PhysicalTransfer.transferOp_bounded_measurable
#print axioms MathIR.YM.SU2PhysicalTransfer.transferOp_symm
#print axioms MathIR.YM.SU2PhysicalTransfer.transferOp_pos_semidef
#print axioms MathIR.YM.SU2PhysicalTransfer.transferOp_perron_frobenius_pos
#print axioms MathIR.YM.SU2PhysicalTransfer.transferOp_commutes_gauge
#print axioms MathIR.YM.SU2PhysicalTransfer.transferOp_preserves_gauge_invariant
#print axioms MathIR.YM.SU2PhysicalTransfer.twoSliceCorrelator_eq_transferOp
#print axioms MathIR.YM.SU2PhysicalTransfer.twoSlicePartitionFn_pos
#print axioms MathIR.YM.SU2PhysicalTransfer.multiSliceCorrelator_eq_iter_transferOp
#print axioms MathIR.YM.SU2PhysicalTransfer.multiSliceCorrelator_self_nonneg
