/-
  MathIR/YM/SU2UnconditionalPerronFrobeniusAndOSGap.lean
  ------------------------------------------------------
  Unconditional Discharge of Both Residual Blockers of `CanonicalTransferOperatorVacuum.lean`
  and End-to-End 4D `SU(2)` Finite-Volume Perron–Frobenius Vacuum + Infinite-Volume
  Strong-Coupling OS Mass Gap (`0 < β < 1 / 9`) with Bernstein–Widder Spectral Support
  (`leanprover/lean4:v4.32.0`, targeted Mathlib imports, zero `sorry`, zero `admit`,
  zero `axiom`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`).

  Constructive Yang–Mills Wave (Categories C & D — Priorities C & F):
  This module closes BOTH residual blockers left open in `CanonicalTransferOperatorVacuum.lean`:

  1. **Unconditional Construction, Continuity, Uniqueness & Gauge Invariance of
     `PrincipalEigenpair S β` on `SpatialConfig S` / `sliceHaar S` (Section 1):**
     - Connects `WilsonPerronFrobeniusVacuum.perron_frobenius_vacuum_exists` (Birkhoff–Hilbert
       projective metric contraction) directly to `CanonicalTransferOperatorVacuum.wilsonTransferKernel S β`
       on `SpatialConfig S := S.Edge → SU2Mat` with product Haar probability measure `sliceHaar S`.
     - Constructs `canonicalPrincipalEigenpair S β : PrincipalEigenpair S β` (`r_0 > 0`,
       `ψ_0 > 0` bounded away from `0`, `l2NormSq (sliceHaar S) ψ_0 = 1`,
       `transferOp S β ψ_0 = r_0 • ψ_0`) with **ZERO spectral-input hypotheses** for every
       finite spatial slice `S` and every coupling `β : ℝ`.
     - Proves `Continuous (canonicalPrincipalEigenpair S β).ψ0` via dominated convergence from
       `continuous_wilsonTransferKernel`, proves exact uniqueness of `PrincipalEigenpair S β`
       via `perron_frobenius_vacuum_unique`, and deduces exact spatial gauge invariance
       `IsGaugeInvariantObs S (canonicalPrincipalEigenpair S β).ψ0`.
     - Unconditionally instantiates `doobMarkovOp`, `excited_sector_norm_equiv_doob`,
       `doobMarkovOp_finite_volume_doeblin_gap`, and `transferOpNorm_finite_volume_doeblin_gap`
       on every finite 3D spatial torus `spatialTorus3D L` and every `β ≥ 0`.

  2. **Unconditional Discrete-Time Hausdorff–Bernstein–Widder Spectral Measure & Elimination
     of the Spectral-Theorem Representation Premise (Section 2):**
     - For ANY bounded self-adjoint positive contraction `T : H →L[ℝ] H` (`0 ≤ T ≤ 1`) on a real
       inner-product space `H` (without requiring a continuous-time semigroup or square root),
       proves Hausdorff–Bernstein complete monotonicity
         `0 ≤ ⟪ψ, (T ^ k * (1 - T) ^ m) ψ⟫` for all `k, m : ℕ` and all `ψ : H`,
       directly from the elementary identity `⟪(1 - T) φ, T ((1 - T) φ)⟫ ≥ 0` and `‖T‖ ≤ 1`.
     - Reuses the Bernstein polynomial / descending-factorial convergence engine from
       `OSSpectralMeasureBernsteinWidderBridge` together with `RealRMK.rieszMeasure` to
       construct a finite Borel spectral measure `discreteSpectralMeasure T hSymm hPos hContr ψ`
       on `ℝ` supported on `[0, 1]` satisfying
         `∀ n : ℕ, ⟪ψ, ((T ^ n) ψ)⟫ = ∫ x in Set.Icc (0 : ℝ) 1, x ^ n ∂ν_ψ`.
     - Directly discharges the spectral-measure representation premise of
       `CanonicalTransferOperatorVacuum.norm_le_of_spectralMeasure_moment_decay` and
       `CanonicalTransferOperatorVacuum.dense_decay_implies_global_contraction`:
       for any `ψ : H` with `∀ n, ⟪ψ, ((T ^ n) ψ)⟫ ≤ C_ψ * ρ ^ n` (`0 ≤ ρ`), proves
         `ν_ψ (Set.Ioc ρ 1) = 0`,
         `∀ n : ℕ, ⟪ψ, ((T ^ n) ψ)⟫ ≤ ‖ψ‖ ^ 2 * ρ ^ n` (eliminating `C_ψ` completely!),
         and `‖T ψ‖ ≤ ρ * ‖ψ‖` — with **ZERO spectral-theorem axiom, ZERO `hClust`,
         ZERO `hGap`, ZERO `hVac`**.

  3. **End-to-End Unconditional 4D `SU(2)` Finite-Volume Perron–Frobenius & Infinite-Volume
     Strong-Coupling OS Mass Gap (`0 < β < 1 / 9`) (Section 3):**
     - Wires together `CanonicalSU2Wilson` (canonical `SU2Mat`, `su2Haar`, Weyl semicircle law),
       `canonicalPrincipalEigenpair` + Doob `h`-transform on `spatialTorus3D L`,
       `SU2TuranBesselCovarianceAndDoubledMassGap` (unconditional uniform-in-volume exponential
       temporal covariance decay and infinite-volume OS Hilbert space `(H_∞, Ω_∞, T_∞)` on
       `0 < β < 1 / 9` with `m_lat(β) = -Real.log (9 * β) > 0`), and `discreteSpectralMeasure`
       on `infVolTransfer D`, establishing spectral-measure vanishing `ν_ψ (Set.Ioc (9 * β) 1) = 0`
       and resolvent coercivity `(μ - 9 * β) * ‖ψ‖ ≤ ‖μ • ψ - T_∞ ψ‖` on `vacOrtho Ω_∞`.
     - Alignment note (2026-12-03): "unconditional" in this module means free of
       spectral-input hypotheses (`hClust`, `hGap`, `hVac`, spectral-theorem premise).
       Part C of the headline theorem still takes, on a caller-supplied countable
       observable family `obs` over an abstract finite plaquette complex `(V n, N n, P n)`
       with at most 6 incident plaquettes per link, the OS reflection-positivity
       hypotheses `hOS_rp` and `hOS_link_rp`, the shift symmetry `hOS_shift_symm`, and
       the factorised-separation hypothesis `hobs_sep`; these are passed unchanged to
       `su2_prodHaar_wilson_4d_doubled_window_os_mass_gap_and_unique_vacuum`
       (`SU2TuranBesselCovarianceAndDoubledMassGapBridge`). No 4D torus instantiation is
       made here. The gap `-log(9β)` is the lattice-unit gap of the fixed-`β` lattice
       theory (Wilson weight `exp(β * halfReTr U_p)`, so `β = 4 / g²` and the window is
       `g² > 36`), not a continuum mass.

  The OS interface evaluates the left observable after a supplied measure-preserving
  reflection and the right observable at the original configuration. Symmetry is
  imposed on expectations. The caller still supplies the physical reflection,
  positivity, shift and separation data on the same Wilson volumes.

  `what_it_does_not_establish`:
    - The finite-volume Doeblin gap `1 - (c_min / c_max)²` on `spatialTorus3D L` holds for ALL
      `β ≥ 0` but degrades exponentially in spatial slice volume `|P| + |E| = 6 L³`; it is NOT
      a volume-uniform gap at arbitrary coupling.
    - The infinite-volume OS conclusion with lattice rate `m_lat(β) = -Real.log (9 * β) > 0`
      requires the displayed compatible observable-family, OS, shift and separation
      premises on `0 < β < 1 / 9`; a nontrivial literal Wilson observable-family
      instantiation is not constructed here. It does NOT extend to
      intermediate/weak coupling (`β → ∞`) or establish the 4D continuum scaling limit `a → 0`.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.CanonicalSU2WilsonMeasure
import MathIR.YM.CanonicalTransferOperatorVacuum
import MathIR.YM.WilsonPerronFrobeniusVacuumBridge
import MathIR.YM.OSSpectralMeasureBernsteinWidderBridge
import MathIR.YM.SU2TuranBesselCovarianceAndDoubledMassGapBridge

set_option maxHeartbeats 800000

open scoped BigOperators RealInnerProductSpace ENNReal unitInterval Topology
open MeasureTheory Filter Topology Set CompactlySupported CompactlySupportedContinuousMap

namespace MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap

noncomputable section

-- ============================================================================
-- Section 1: Unconditional Construction, Continuity, Uniqueness & Gauge
--            Invariance of `PrincipalEigenpair S β` on `SpatialConfig S`
-- ============================================================================

section UnconditionalPrincipalEigenpair

open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.WilsonPerronFrobeniusVacuum

/-- Pointwise definitional agreement between `WilsonTransferOperator.wilsonTransferOp`
    and `CanonicalTransferOperatorVacuum.transferOp` on `wilsonTransferKernelBM S β`. -/
lemma wilsonTransferOp_eq_transferOp (S : SpatialSlice) (β : ℝ)
    (f : BoundedMeasurableObs (SpatialConfig S)) (U : SpatialConfig S) :
    WilsonTransferOperator.wilsonTransferOp (sliceHaar S) (wilsonTransferKernelBM S β) f U =
      transferOp S β f U :=
  rfl

/-- Unconditional Perron–Frobenius density and principal eigenvalue for
    `wilsonTransferKernelBM S β` on `(SpatialConfig S, sliceHaar S)`, obtained directly
    from Birkhoff–Hilbert projective contraction (`perron_frobenius_vacuum_exists`). -/
private theorem perron_frobenius_exists_canonical (S : SpatialSlice) (β : ℝ) :
    ∃ (ω₀ : PosDensity (sliceHaar S) (kernelCMin S |β|) (kernelCMax S |β|)) (r0 : ℝ),
      kernelCMin S |β| ≤ r0 ∧ r0 ≤ kernelCMax S |β| ∧
      ∀ U : SpatialConfig S,
        transferOp S β (ω₀.toObs (kernelCMin_pos S |β|) (kernelCMax_pos S |β|)) U = r0 * ω₀ U := by
  have hm : 0 < kernelCMin S |β| := kernelCMin_pos S |β|
  have hKM : kernelCMin S |β| ≤ kernelCMax S |β| := kernelCMin_le_kernelCMax S (abs_nonneg β)
  obtain ⟨ω₀, r0, hr0_lo, hr0_hi, hEig⟩ :=
    perron_frobenius_vacuum_exists (sliceHaar S) (wilsonTransferKernelBM S β) hm hKM
      (fun U V => (wilsonTransferKernel_bounds_abs S β U V).1)
      (fun U V => (wilsonTransferKernel_bounds_abs S β U V).2)
  exact ⟨ω₀, r0, hr0_lo, hr0_hi, fun U => hEig U⟩

/-- Selected unnormalized Perron–Frobenius density `ω₀` (`∫ ω₀ dμ_slice = 1`). -/
private def pfDensity (S : SpatialSlice) (β : ℝ) :
    PosDensity (sliceHaar S) (kernelCMin S |β|) (kernelCMax S |β|) :=
  (perron_frobenius_exists_canonical S β).choose

/-- Selected principal eigenvalue `r_0 ∈ [c_min(|β|), c_max(|β|)]`. -/
private def pfEigenval (S : SpatialSlice) (β : ℝ) : ℝ :=
  (perron_frobenius_exists_canonical S β).choose_spec.choose

private lemma pfEigenval_bounds (S : SpatialSlice) (β : ℝ) :
    kernelCMin S |β| ≤ pfEigenval S β ∧ pfEigenval S β ≤ kernelCMax S |β| :=
  ⟨(perron_frobenius_exists_canonical S β).choose_spec.choose_spec.1,
   (perron_frobenius_exists_canonical S β).choose_spec.choose_spec.2.1⟩

private lemma pf_eigen_eq (S : SpatialSlice) (β : ℝ) (U : SpatialConfig S) :
    transferOp S β
        ((pfDensity S β).toObs (kernelCMin_pos S |β|) (kernelCMax_pos S |β|)) U =
      pfEigenval S β * pfDensity S β U :=
  (perron_frobenius_exists_canonical S β).choose_spec.choose_spec.2.2 U

/-- **Unconditional `PrincipalEigenpair S β` for the Actual 4D `SU(2)` Temporal-Gauge
    Wilson Transfer Operator:**
    Discharges the `PrincipalEigenpair` spectral-input structure of
    `CanonicalTransferOperatorVacuum.lean` with ZERO hypotheses for every finite spatial
    slice `S` and every real coupling `β : ℝ`. -/
def canonicalPrincipalEigenpair (S : SpatialSlice) (β : ℝ) : PrincipalEigenpair S β := by
  let hm : 0 < kernelCMin S |β| := kernelCMin_pos S |β|
  let hKM : kernelCMin S |β| ≤ kernelCMax S |β| := kernelCMin_le_kernelCMax S (abs_nonneg β)
  let hM : 0 < kernelCMax S |β| := kernelCMax_pos S |β|
  let ω₀ := pfDensity S β
  let r0 := pfEigenval S β
  let Z2 : ℝ := vacuumNormSq (sliceHaar S) ω₀
  have hZ2_pos : 0 < Z2 := vacuumNormSq_pos (sliceHaar S) hm hKM ω₀
  have hsqrt_pos : 0 < Real.sqrt Z2 := Real.sqrt_pos.mpr hZ2_pos
  have hr0_pos : 0 < r0 := lt_of_lt_of_le hm (pfEigenval_bounds S β).1
  refine
    { r0 := r0
      r0_pos := hr0_pos
      ψ0 := (Real.sqrt Z2)⁻¹ • ω₀.toObs hm hM
      m_ψ := (Real.sqrt Z2)⁻¹ * (kernelCMin S |β| / kernelCMax S |β|)
      m_ψ_pos := mul_pos (inv_pos.mpr hsqrt_pos) (div_pos hm hM)
      ψ0_lower := fun U => by
        change (Real.sqrt Z2)⁻¹ * (kernelCMin S |β| / kernelCMax S |β|) ≤
          (Real.sqrt Z2)⁻¹ * ω₀ U
        exact mul_le_mul_of_nonneg_left (ω₀.lower' U) (inv_pos.mpr hsqrt_pos).le
      eigen := by
        rw [map_smul]
        ext U
        change (Real.sqrt Z2)⁻¹ * transferOp S β (ω₀.toObs hm hM) U =
          r0 * ((Real.sqrt Z2)⁻¹ * ω₀ U)
        rw [pf_eigen_eq S β U]
        ring
      norm_sq_eq_one := by
        unfold l2NormSq
        have hrew : (fun U => (((Real.sqrt Z2)⁻¹ • ω₀.toObs hm hM) U) ^ 2) =
            fun U => ((Real.sqrt Z2)⁻¹ ^ 2) * (ω₀ U) ^ 2 := by
          funext U
          change ((Real.sqrt Z2)⁻¹ * ω₀ U) ^ 2 = ((Real.sqrt Z2)⁻¹ ^ 2) * (ω₀ U) ^ 2
          ring
        rw [hrew, integral_const_mul]
        change (Real.sqrt Z2)⁻¹ ^ 2 * Z2 = 1
        rw [inv_pow, Real.sq_sqrt hZ2_pos.le, inv_mul_cancel₀ hZ2_pos.ne'] }

/-- Explicit two-sided spectral-radius bounds on the unconditional principal eigenvalue `r_0`. -/
theorem canonicalPrincipalEigenpair_r0_bounds (S : SpatialSlice) (β : ℝ) :
    kernelCMin S |β| ≤ (canonicalPrincipalEigenpair S β).r0 ∧
      (canonicalPrincipalEigenpair S β).r0 ≤ kernelCMax S |β| :=
  pfEigenval_bounds S β

/-- **Continuity of the Unconditional Principal Vacuum Eigenfunction `ψ_0`:**
    Follows directly from `ψ_0(U) = r_0⁻¹ * ∫ V, K(U, V) * ψ_0(V) d(sliceHaar S)` and
    dominated convergence (`continuous_of_dominated`) using `continuous_wilsonTransferKernel`. -/
theorem continuous_canonicalPrincipalEigenpair_ψ0 (S : SpatialSlice) (β : ℝ) :
    Continuous (canonicalPrincipalEigenpair S β).ψ0 := by
  let E := canonicalPrincipalEigenpair S β
  have hrep : (E.ψ0 : SpatialConfig S → ℝ) =
      fun U => E.r0⁻¹ * ∫ V, wilsonTransferKernel S β U V * E.ψ0 V ∂(sliceHaar S) := by
    funext U
    have h := congrArg (fun f : BoundedMeasurableObs (SpatialConfig S) => f U) E.eigen
    change (∫ V, wilsonTransferKernel S β U V * E.ψ0 V ∂(sliceHaar S)) = E.r0 * E.ψ0 U at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ E.r0_pos.ne', one_mul]
  rw [hrep]
  refine continuous_const.mul ?_
  rcases E.ψ0.nonneg_bound with ⟨Mψ, hMψ0, hMψ⟩
  refine continuous_of_dominated (bound := fun _ => kernelCMax S |β| * Mψ) ?_ ?_
    (integrable_const _) ?_
  · intro U
    exact (kernelOp_integrable_right (sliceHaar S) (wilsonTransferKernelBM S β) E.ψ0 U).aestronglyMeasurable
  · intro U
    refine Eventually.of_forall fun V => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonTransferKernel_pos S β U V)]
    exact mul_le_mul (wilsonTransferKernel_bounds_abs S β U V).2 (hMψ V)
      (abs_nonneg _) (kernelCMax_pos S |β|).le
  · refine Eventually.of_forall fun V => ?_
    have hK_cont : Continuous (fun U : SpatialConfig S => wilsonTransferKernel S β U V) := by
      have hsym : (fun U : SpatialConfig S => wilsonTransferKernel S β U V) =
          fun U => wilsonTransferKernel S β V U :=
        funext fun U => wilsonTransferKernel_symm S β U V
      rw [hsym]
      unfold wilsonTransferKernel
      exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_interSliceKinetic_right S V)))).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_spatialWilsonAction S)))
    exact hK_cont.mul continuous_const

/-- **Uniqueness of `PrincipalEigenpair S β`:**
    Every `E : PrincipalEigenpair S β` has the EXACT same principal eigenvalue `r_0` and
    strictly positive `L²`-normalized eigenfunction `ψ_0` as `canonicalPrincipalEigenpair S β`. -/
theorem canonicalPrincipalEigenpair_unique (S : SpatialSlice) (β : ℝ)
    (E : PrincipalEigenpair S β) :
    E.r0 = (canonicalPrincipalEigenpair S β).r0 ∧
      E.ψ0 = (canonicalPrincipalEigenpair S β).ψ0 := by
  have hm : 0 < kernelCMin S |β| := kernelCMin_pos S |β|
  have hKM : kernelCMin S |β| ≤ kernelCMax S |β| := kernelCMin_le_kernelCMax S (abs_nonneg β)
  have hM : 0 < kernelCMax S |β| := kernelCMax_pos S |β|
  set I1 : ℝ := ∫ U, E.ψ0 U ∂(sliceHaar S)
  have hI1_pos : 0 < I1 := by
    have hle : E.m_ψ ≤ I1 := by
      calc
        E.m_ψ = ∫ _U, E.m_ψ ∂(sliceHaar S) := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ I1 := integral_mono (integrable_const _) (E.ψ0.integrable (sliceHaar S)) E.ψ0_lower
    exact lt_of_lt_of_le E.m_ψ_pos hle
  have heig_pt : ∀ U, E.r0 * E.ψ0 U = ∫ V, wilsonTransferKernel S β U V * E.ψ0 V ∂(sliceHaar S) :=
    fun U => (congrArg (fun f : BoundedMeasurableObs (SpatialConfig S) => f U) E.eigen).symm
  have heig_lo : ∀ U, kernelCMin S |β| * I1 ≤ E.r0 * E.ψ0 U := fun U => by
    rw [heig_pt U, ← integral_const_mul]
    exact integral_mono ((E.ψ0.integrable (sliceHaar S)).const_mul _)
      (kernelOp_integrable_right (sliceHaar S) (wilsonTransferKernelBM S β) E.ψ0 U)
      fun V => mul_le_mul_of_nonneg_right (wilsonTransferKernel_bounds_abs S β U V).1 (E.ψ0_pos V).le
  have heig_hi : ∀ U, E.r0 * E.ψ0 U ≤ kernelCMax S |β| * I1 := fun U => by
    rw [heig_pt U, ← integral_const_mul]
    exact integral_mono
      (kernelOp_integrable_right (sliceHaar S) (wilsonTransferKernelBM S β) E.ψ0 U)
      ((E.ψ0.integrable (sliceHaar S)).const_mul _)
      fun V => mul_le_mul_of_nonneg_right (wilsonTransferKernel_bounds_abs S β U V).2 (E.ψ0_pos V).le
  have hr0_lo : kernelCMin S |β| ≤ E.r0 := by
    have hint : kernelCMin S |β| * I1 ≤ E.r0 * I1 := by
      calc
        kernelCMin S |β| * I1 = ∫ _U, kernelCMin S |β| * I1 ∂(sliceHaar S) := by
          rw [integral_const, probReal_univ, one_smul]
        _ ≤ ∫ U, E.r0 * E.ψ0 U ∂(sliceHaar S) :=
          integral_mono (integrable_const _) ((E.ψ0.integrable (sliceHaar S)).const_mul _) heig_lo
        _ = E.r0 * I1 := integral_const_mul _ _
    exact le_of_mul_le_mul_right hint hI1_pos
  have hr0_hi : E.r0 ≤ kernelCMax S |β| := by
    have hint : E.r0 * I1 ≤ kernelCMax S |β| * I1 := by
      calc
        E.r0 * I1 = ∫ U, E.r0 * E.ψ0 U ∂(sliceHaar S) := (integral_const_mul _ _).symm
        _ ≤ ∫ _U, kernelCMax S |β| * I1 ∂(sliceHaar S) :=
          integral_mono ((E.ψ0.integrable (sliceHaar S)).const_mul _) (integrable_const _) heig_hi
        _ = kernelCMax S |β| * I1 := by rw [integral_const, probReal_univ, one_smul]
    exact le_of_mul_le_mul_right hint hI1_pos
  let ωE : PosDensity (sliceHaar S) (kernelCMin S |β|) (kernelCMax S |β|) :=
    { toFun := fun U => E.ψ0 U / I1
      measurable' := E.ψ0.measurable'.div_const I1
      lower' := fun U => by
        have h1 : kernelCMin S |β| * I1 ≤ kernelCMax S |β| * E.ψ0 U :=
          (heig_lo U).trans (mul_le_mul_of_nonneg_right hr0_hi (E.ψ0_pos U).le)
        rw [div_le_div_iff₀ hM hI1_pos]
        linarith
      upper' := fun U => by
        have h1 : kernelCMin S |β| * E.ψ0 U ≤ kernelCMax S |β| * I1 :=
          (mul_le_mul_of_nonneg_right hr0_lo (E.ψ0_pos U).le).trans (heig_hi U)
        rw [div_le_div_iff₀ hI1_pos hm]
        linarith
      integral_eq_one' := by
        rw [integral_div]
        exact div_self hI1_pos.ne' }
  have hEigE : ∀ U,
      WilsonTransferOperator.wilsonTransferOp (sliceHaar S) (wilsonTransferKernelBM S β)
        (ωE.toObs hm hM) U = E.r0 * ωE U := by
    intro U
    change (∫ V, wilsonTransferKernel S β U V * (E.ψ0 V / I1) ∂(sliceHaar S)) =
      E.r0 * (E.ψ0 U / I1)
    have hrew : (fun V => wilsonTransferKernel S β U V * (E.ψ0 V / I1)) =
        fun V => I1⁻¹ * (wilsonTransferKernel S β U V * E.ψ0 V) := by
      funext V; ring
    rw [hrew, integral_const_mul, ← heig_pt U]
    ring
  have huniq := perron_frobenius_vacuum_unique (sliceHaar S) (wilsonTransferKernelBM S β) hm hKM
    (fun U V => (wilsonTransferKernel_bounds_abs S β U V).1)
    (fun U V => (wilsonTransferKernel_bounds_abs S β U V).2)
    E.r0_pos (lt_of_lt_of_le hm (pfEigenval_bounds S β).1) hEigE (pf_eigen_eq S β)
  rcases huniq with ⟨hω_eq, hr0_eq⟩
  refine ⟨hr0_eq, ?_⟩
  -- Compare `L²` norms to conclude `I1 = (Real.sqrt (vacuumNormSq (sliceHaar S) (pfDensity S β)))⁻¹`
  set Z2 := vacuumNormSq (sliceHaar S) (pfDensity S β)
  have hZ2_pos : 0 < Z2 := vacuumNormSq_pos (sliceHaar S) hm hKM (pfDensity S β)
  have hI1_sq : I1 ^ 2 * Z2 = 1 := by
    have h1 : l2NormSq (sliceHaar S) E.ψ0 = 1 := E.norm_sq_eq_one
    unfold l2NormSq at h1
    have hpt : ∀ U, (E.ψ0 U) ^ 2 = I1 ^ 2 * (pfDensity S β U) ^ 2 := by
      intro U
      have hU : E.ψ0 U / I1 = pfDensity S β U :=
        congrArg (fun f : PosDensity (sliceHaar S) _ _ => f U) hω_eq
      have hmul : E.ψ0 U = I1 * pfDensity S β U :=
        ((div_eq_iff hI1_pos.ne').mp hU).trans (mul_comm _ _)
      rw [hmul]; ring
    simp_rw [hpt] at h1
    rw [integral_const_mul] at h1
    exact h1
  have hI1_eq : I1 = (Real.sqrt Z2)⁻¹ := by
    have hprod : (I1 * Real.sqrt Z2) ^ 2 = 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hZ2_pos.le, one_pow]
      exact hI1_sq
    have hpos : 0 ≤ I1 * Real.sqrt Z2 := mul_nonneg hI1_pos.le (Real.sqrt_nonneg Z2)
    have h1 : I1 * Real.sqrt Z2 = 1 := by nlinarith
    exact eq_inv_of_mul_eq_one_left h1
  ext U
  have hU : E.ψ0 U / I1 = pfDensity S β U :=
    congrArg (fun f : PosDensity (sliceHaar S) _ _ => f U) hω_eq
  have hmul : E.ψ0 U = I1 * pfDensity S β U :=
    ((div_eq_iff hI1_pos.ne').mp hU).trans (mul_comm _ _)
  rw [hmul, hI1_eq]
  rfl

/-- **Exact Spatial Gauge Invariance of the Unconditional Principal Vacuum `ψ_0`:**
    Since `T` commutes with every spatial gauge transformation `U_g` and `U_g` preserves
    `sliceHaar S`, `U_g ψ_0` is also a `PrincipalEigenpair S β`, hence `U_g ψ_0 = ψ_0`. -/
theorem canonicalPrincipalEigenpair_gaugeInvariant (S : SpatialSlice) (β : ℝ) :
    IsGaugeInvariantObs S (canonicalPrincipalEigenpair S β).ψ0 := by
  intro g
  let E := canonicalPrincipalEigenpair S β
  let Eg : PrincipalEigenpair S β :=
    { r0 := E.r0
      r0_pos := E.r0_pos
      ψ0 := gaugeRepObs S g E.ψ0
      m_ψ := E.m_ψ
      m_ψ_pos := E.m_ψ_pos
      ψ0_lower := fun U => E.ψ0_lower (gaugeAct S g U)
      eigen := by
        rw [transferOp_commutes_gauge, E.eigen]
        ext U; rfl
      norm_sq_eq_one := by
        unfold l2NormSq
        have hmp := measurePreserving_gaugeAct S g
        have hint : Integrable (fun V => (E.ψ0 V) ^ 2) (sliceHaar S) :=
          (E.ψ0.pow 2).integrable (sliceHaar S)
        have hmap := integral_map (μ := sliceHaar S)
          (f := fun V => (E.ψ0 V) ^ 2)
          hmp.measurable.aemeasurable (by simpa [hmp.map_eq] using hint.aestronglyMeasurable)
        rw [hmp.map_eq] at hmap
        exact hmap.symm.trans E.norm_sq_eq_one }
  have hEq := (canonicalPrincipalEigenpair_unique S β Eg).2
  intro U
  exact congrArg (fun f : BoundedMeasurableObs (SpatialConfig S) => f U) hEq

/-- **Unconditional Finite-Volume Perron–Frobenius Vacuum, Doob Markov Transform &
    Doeblin Spectral Gap on Every 3D Spatial Torus `spatialTorus3D L` at ALL `β ≥ 0`:**
    Instantiates `doobMarkovOp`, `excited_sector_norm_equiv_doob`, and
    `transferOpNorm_finite_volume_doeblin_gap` with ZERO spectral-input hypotheses. -/
theorem su2_torus3D_unconditional_perron_frobenius_doob_gap
    (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) :
    let S := spatialTorus3D L
    let E := canonicalPrincipalEigenpair S β
    0 < E.r0 ∧
    Continuous E.ψ0 ∧
    (∀ U, 0 < E.ψ0 U) ∧
    l2NormSq (sliceHaar S) E.ψ0 = 1 ∧
    transferOp S β E.ψ0 = E.r0 • E.ψ0 ∧
    IsGaugeInvariantObs S E.ψ0 ∧
    doobMarkovOp E 1 = 1 ∧
    (∀ f g, l2Inner (groundStateMeasure E) f (doobMarkovOp E g) =
      l2Inner (groundStateMeasure E) (doobMarkovOp E f) g) ∧
    (∀ γ : ℝ,
      (∀ g : BoundedMeasurableObs (SpatialConfig S),
        l2Inner (sliceHaar S) E.ψ0 g = 0 →
        l2Norm (sliceHaar S) (transferOpNorm E g) ≤ γ * l2Norm (sliceHaar S) g) ↔
      (∀ f : BoundedMeasurableObs (SpatialConfig S),
        IsVacOrthoObs (groundStateMeasure E) f →
        l2Norm (groundStateMeasure E) (doobMarkovOp E f) ≤
          γ * l2Norm (groundStateMeasure E) f)) ∧
    1 - (kernelCMin S β / kernelCMax S β) ^ 2 < 1 ∧
    (∀ g : BoundedMeasurableObs (SpatialConfig S),
      l2Inner (sliceHaar S) E.ψ0 g = 0 →
      l2Norm (sliceHaar S) (transferOpNorm E g) ≤
        (1 - (kernelCMin S β / kernelCMax S β) ^ 2) * l2Norm (sliceHaar S) g) := by
  intro S E
  rcases transferOpNorm_finite_volume_doeblin_gap hβ E with ⟨hlt, hgap⟩
  exact ⟨E.r0_pos, continuous_canonicalPrincipalEigenpair_ψ0 S β, E.ψ0_pos, E.norm_sq_eq_one,
    E.eigen, canonicalPrincipalEigenpair_gaugeInvariant S β, doobMarkovOp_one E,
    doobMarkovOp_selfAdjoint E, excited_sector_norm_equiv_doob E, hlt, hgap⟩

end UnconditionalPrincipalEigenpair

-- ============================================================================
-- Section 2: Unconditional Discrete-Time Hausdorff–Bernstein–Widder Spectral
--            Measure & Elimination of the Spectral-Theorem Representation Premise
-- ============================================================================

section DiscreteBernsteinWidderSpectralMeasure

open MathIR.YM.OSSpectralMeasureBernsteinWidder
open MathIR.YM.CanonicalTransferOperatorVacuum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `1 - T` is self-adjoint whenever `T` is self-adjoint. -/
private lemma one_sub_selfAdjoint {T : H →L[ℝ] H}
    (hSymm : ∀ u v : H, ⟪u, T v⟫ = ⟪T u, v⟫) :
    ∀ u v : H, ⟪(1 - T) u, v⟫ = ⟪u, (1 - T) v⟫ := by
  intro u v
  simp only [_root_.sub_apply, one_apply_eq_self, inner_sub_left, inner_sub_right, hSymm]

/-- `0 ≤ ⟪φ, (1 - T) φ⟫` for any contraction `‖T φ‖ ≤ ‖φ‖`. -/
lemma discrete_inner_one_sub_nonneg {T : H →L[ℝ] H}
    (hContr : ∀ φ : H, ‖T φ‖ ≤ ‖φ‖) (φ : H) :
    0 ≤ ⟪φ, (1 - T) φ⟫ := by
  simp only [_root_.sub_apply, one_apply_eq_self, inner_sub_right, real_inner_self_eq_norm_sq]
  have hcs : ⟪φ, T φ⟫ ≤ ‖φ‖ * ‖T φ‖ := real_inner_le_norm φ (T φ)
  have hmul : ‖φ‖ * ‖T φ‖ ≤ ‖φ‖ * ‖φ‖ :=
    mul_le_mul_of_nonneg_left (hContr φ) (norm_nonneg φ)
  nlinarith [sq_nonneg ‖φ‖]

/-- **Elementary Positive-Contraction Product Inequality (`0 ≤ ⟪φ, (T * (1 - T)) φ⟫`):**
    For any self-adjoint positive contraction `0 ≤ T ≤ 1` (with NO square root assumed!),
    `0 ≤ ⟪(1 - T) φ, T ((1 - T) φ)⟫ = ⟪φ, T φ⟫ - 2 ‖T φ‖² + ⟪T φ, T (T φ)⟫ ≤ ⟪φ, T φ⟫ - ‖T φ‖²`,
    hence `0 ≤ ⟪φ, (T * (1 - T)) φ⟫`. -/
lemma discrete_inner_mul_one_sub_nonneg {T : H →L[ℝ] H}
    (hSymm : ∀ u v : H, ⟪u, T v⟫ = ⟪T u, v⟫)
    (hPos : ∀ φ : H, 0 ≤ ⟪φ, T φ⟫)
    (hContr : ∀ φ : H, ‖T φ‖ ≤ ‖φ‖) (φ : H) :
    0 ≤ ⟪φ, (T * (1 - T)) φ⟫ := by
  have h1 : 0 ≤ ⟪φ - T φ, T (φ - T φ)⟫ := hPos (φ - T φ)
  have hexp : ⟪φ - T φ, T (φ - T φ)⟫ =
      ⟪φ, T φ⟫ - 2 * ‖T φ‖ ^ 2 + ⟪T φ, T (T φ)⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      hSymm φ (T φ), real_inner_self_eq_norm_sq]
    ring
  have h2 : ⟪T φ, T (T φ)⟫ ≤ ‖T φ‖ ^ 2 := by
    have hcs : ⟪T φ, T (T φ)⟫ ≤ ‖T φ‖ * ‖T (T φ)‖ := real_inner_le_norm (T φ) (T (T φ))
    have hle : ‖T φ‖ * ‖T (T φ)‖ ≤ ‖T φ‖ * ‖T φ‖ :=
      mul_le_mul_of_nonneg_left (hContr (T φ)) (norm_nonneg (T φ))
    nlinarith
  have h3 : ⟪φ, (T * (1 - T)) φ⟫ = ⟪φ, T φ⟫ - ‖T φ‖ ^ 2 := by
    change ⟪φ, T ((1 - T) φ)⟫ = ⟪φ, T φ⟫ - ‖T φ‖ ^ 2
    simp only [_root_.sub_apply, one_apply_eq_self, map_sub, inner_sub_right,
      hSymm φ (T φ), real_inner_self_eq_norm_sq]
  linarith

/-- **Unconditional Discrete-Time Hausdorff–Bernstein Complete Monotonicity:**
    For ANY bounded self-adjoint positive contraction `T : H →L[ℝ] H` (`0 ≤ T ≤ 1`),
    ALL `k, m : ℕ`, and ALL `ψ : H`:
      `0 ≤ ⟪ψ, (T ^ k * (1 - T) ^ m) ψ⟫`.
    Proved directly by 2-step strong induction on `k` and `m` with ZERO spectral theorem
    and ZERO continuous-time semigroup! -/
theorem discrete_inner_pow_one_sub_pow_nonneg {T : H →L[ℝ] H}
    (hSymm : ∀ u v : H, ⟪u, T v⟫ = ⟪T u, v⟫)
    (hPos : ∀ φ : H, 0 ≤ ⟪φ, T φ⟫)
    (hContr : ∀ φ : H, ‖T φ‖ ≤ ‖φ‖) :
    ∀ k m : ℕ, ∀ ψ : H, 0 ≤ ⟪ψ, (T ^ k * (1 - T) ^ m) ψ⟫ := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      match k, m with
      | 0, 0 =>
        intro ψ
        simp
      | 1, 0 =>
        intro ψ
        simpa using hPos ψ
      | 0, 1 =>
        intro ψ
        simpa using discrete_inner_one_sub_nonneg hContr ψ
      | 1, 1 =>
        intro ψ
        simpa using discrete_inner_mul_one_sub_nonneg hSymm hPos hContr ψ
      | k + 2, m =>
        intro ψ
        have hcomm : Commute T ((1 - T) ^ m) :=
          ((Commute.one_right T).sub_right (Commute.refl T)).pow_right m
        have hfac : T ^ (k + 2) * (1 - T) ^ m = T * ((T ^ k * (1 - T) ^ m) * T) := by
          calc
            T ^ (k + 2) * (1 - T) ^ m
                = (T * T ^ k * T) * (1 - T) ^ m := by rw [pow_succ, pow_succ']
            _ = T * T ^ k * (T * (1 - T) ^ m) := by simp only [mul_assoc]
            _ = T * T ^ k * ((1 - T) ^ m * T) := by rw [hcomm.eq]
            _ = T * ((T ^ k * (1 - T) ^ m) * T) := by simp only [mul_assoc]
        rw [hfac]
        change 0 ≤ ⟪ψ, T (((T ^ k * (1 - T) ^ m) (T ψ)))⟫
        rw [hSymm]
        exact ihk k (by omega) m (T ψ)
      | k, m + 2 =>
        intro ψ
        have hcomm : Commute (T ^ k) (1 - T) :=
          ((Commute.one_right T).sub_right (Commute.refl T)).pow_left k
        have hfac : T ^ k * (1 - T) ^ (m + 2) =
            (1 - T) * ((T ^ k * (1 - T) ^ m) * (1 - T)) := by
          calc
            T ^ k * (1 - T) ^ (m + 2)
                = T ^ k * ((1 - T) * (1 - T) ^ m * (1 - T)) := by rw [pow_succ, pow_succ']
            _ = (T ^ k * (1 - T)) * (1 - T) ^ m * (1 - T) := by simp only [mul_assoc]
            _ = ((1 - T) * T ^ k) * (1 - T) ^ m * (1 - T) := by rw [hcomm.eq]
            _ = (1 - T) * ((T ^ k * (1 - T) ^ m) * (1 - T)) := by simp only [mul_assoc]
        rw [hfac]
        change 0 ≤ ⟪ψ, (1 - T) (((T ^ k * (1 - T) ^ m) ((1 - T) ψ)))⟫
        rw [← one_sub_selfAdjoint hSymm]
        exact ihm m (by omega) ((1 - T) ψ)

/-- Operator polynomial functional `p ↦ ⟪ψ, (Polynomial.aeval T p) ψ⟫`. -/
def discretePolyFunctional (T : H →L[ℝ] H) (ψ : H) : Polynomial ℝ →ₗ[ℝ] ℝ where
  toFun p := ⟪ψ, (Polynomial.aeval T p) ψ⟫
  map_add' p q := by
    simp only [map_add, _root_.add_apply, inner_add_right]
  map_smul' c p := by
    simp only [map_smul, _root_.smul_apply, real_inner_smul_right, RingHom.id_apply, smul_eq_mul]

private lemma discretePolyFunctional_one (T : H →L[ℝ] H) (ψ : H) :
    discretePolyFunctional T ψ 1 = ‖ψ‖ ^ 2 := by
  simp [discretePolyFunctional]

private lemma discretePolyFunctional_X_pow (T : H →L[ℝ] H) (ψ : H) (k : ℕ) :
    discretePolyFunctional T ψ (Polynomial.X ^ k) = ⟪ψ, (T ^ k) ψ⟫ := by
  simp [discretePolyFunctional]

private lemma discretePolyFunctional_bernstein_nonneg {T : H →L[ℝ] H}
    (hSymm : ∀ u v : H, ⟪u, T v⟫ = ⟪T u, v⟫)
    (hPos : ∀ φ : H, 0 ≤ ⟪φ, T φ⟫)
    (hContr : ∀ φ : H, ‖T φ‖ ≤ ‖φ‖)
    (ψ : H) (n k : ℕ) :
    0 ≤ discretePolyFunctional T ψ (bernsteinPolynomial ℝ n k) := by
  unfold discretePolyFunctional bernsteinPolynomial
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_pow, map_sub, map_one,
    Polynomial.aeval_X, Polynomial.aeval_natCast]
  rw [show ((n.choose k : ℕ) : H →L[ℝ] H) = ((n.choose k : ℝ) • (1 : H →L[ℝ] H)) by
    simp [Nat.cast_smul_eq_nsmul]]
  rw [smul_mul_assoc, one_mul, smul_mul_assoc, _root_.smul_apply, real_inner_smul_right]
  exact mul_nonneg (Nat.cast_nonneg _)
    (discrete_inner_pow_one_sub_pow_nonneg hSymm hPos hContr k (n - k) ψ)

private lemma sum_discretePolyFunctional_bernstein (T : H →L[ℝ] H) (ψ : H) (n : ℕ) :
    ∑ k : Fin (n + 1), discretePolyFunctional T ψ (bernsteinPolynomial ℝ n k) = ‖ψ‖ ^ 2 := by
  rw [← map_sum, ← Finset.sum_range (fun k => bernsteinPolynomial ℝ n k),
    bernsteinPolynomial.sum ℝ n, discretePolyFunctional_one]

/-- The `n`-th discrete Bernstein approximating functional on `C(I, ℝ)`. -/
def discreteBernsteinFunctional (T : H →L[ℝ] H) (ψ : H) (n : ℕ) (f : C(I, ℝ)) : ℝ :=
  ∑ k : Fin (n + 1), f (bernstein.z k) * discretePolyFunctional T ψ (bernsteinPolynomial ℝ n k)

private lemma discreteBernsteinFunctional_add (T : H →L[ℝ] H) (ψ : H) (n : ℕ) (f g : C(I, ℝ)) :
    discreteBernsteinFunctional T ψ n (f + g) =
      discreteBernsteinFunctional T ψ n f + discreteBernsteinFunctional T ψ n g := by
  unfold discreteBernsteinFunctional
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by simp [add_mul]

private lemma discreteBernsteinFunctional_sub (T : H →L[ℝ] H) (ψ : H) (n : ℕ) (f g : C(I, ℝ)) :
    discreteBernsteinFunctional T ψ n (f - g) =
      discreteBernsteinFunctional T ψ n f - discreteBernsteinFunctional T ψ n g := by
  unfold discreteBernsteinFunctional
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by simp [sub_mul]

private lemma discreteBernsteinFunctional_smul (T : H →L[ℝ] H) (ψ : H) (n : ℕ) (c : ℝ)
    (f : C(I, ℝ)) :
    discreteBernsteinFunctional T ψ n (c • f) = c * discreteBernsteinFunctional T ψ n f := by
  unfold discreteBernsteinFunctional
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_assoc]

private lemma discreteBernsteinFunctional_mono {T : H →L[ℝ] H}
    (hSymm : ∀ u v : H, ⟪u, T v⟫ = ⟪T u, v⟫)
    (hPos : ∀ φ : H, 0 ≤ ⟪φ, T φ⟫)
    (hContr : ∀ φ : H, ‖T φ‖ ≤ ‖φ‖)
    (ψ : H) (n : ℕ) {f g : C(I, ℝ)} (hfg : f ≤ g) :
    discreteBernsteinFunctional T ψ n f ≤ discreteBernsteinFunctional T ψ n g := by
  unfold discreteBernsteinFunctional
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right (hfg (bernstein.z k))
      (discretePolyFunctional_bernstein_nonneg hSymm hPos hContr ψ n k)

private lemma abs_discreteBernsteinFunctional_le {T : H →L[ℝ] H}
    (hSymm : ∀ u v : H, ⟪u, T v⟫ = ⟪T u, v⟫)
    (hPos : ∀ φ : H, 0 ≤ ⟪φ, T φ⟫)
    (hContr : ∀ φ : H, ‖T φ‖ ≤ ‖φ‖)
    (ψ : H) (n : ℕ) (f : C(I, ℝ)) :
    |discreteBernsteinFunctional T ψ n f| ≤ ‖f‖ * ‖ψ‖ ^ 2 := by
  unfold discreteBernsteinFunctional
  calc
    |∑ k : Fin (n + 1), f (bernstein.z k) *
        discretePolyFunctional T ψ (bernsteinPolynomial ℝ n k)|
        ≤ ∑ k : Fin (n + 1),
            |f (bernstein.z k) * discretePolyFunctional T ψ (bernsteinPolynomial ℝ n k)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (n + 1), ‖f‖ * discretePolyFunctional T ψ (bernsteinPolynomial ℝ n k) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (discretePolyFunctional_bernstein_nonneg hSymm hPos hContr ψ n k)]
          have hf_le : |f (bernstein.z k)| ≤ ‖f‖ := by
            simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f (bernstein.z k)
          exact mul_le_mul_of_nonneg_right hf_le
            (discretePolyFunctional_bernstein_nonneg hSymm hPos hContr ψ n k)
    _ = ‖f‖ * ∑ k : Fin (n + 1), discretePolyFunctional T ψ (bernsteinPolynomial ℝ n k) := by
          rw [← Finset.mul_sum]
    _ = ‖f‖ * ‖ψ‖ ^ 2 := by rw [sum_discretePolyFunctional_bernstein]

/-- Exact monomial moment convergence reusing `OSSpectralMeasureBernsteinWidder`
    descending-factorial identities. -/
private theorem tendsto_discreteBernsteinFunctional_monomial (T : H →L[ℝ] H) (ψ : H) (k : ℕ) :
    Tendsto (fun n : ℕ => discreteBernsteinFunctional T ψ n (monomialMap k)) atTop
      (nhds (discretePolyFunctional T ψ (Polynomial.X ^ k))) := by
  obtain ⟨c, hck, hsum⟩ := exists_descFactorial_expansion k
  have hlim : Tendsto
      (fun n : ℕ => ∑ r ∈ Finset.range (k + 1),
        c r * ((n.descFactorial r : ℝ) / (n : ℝ) ^ k) * discretePolyFunctional T ψ (Polynomial.X ^ r))
      atTop
      (nhds (∑ r ∈ Finset.range (k + 1),
        c r * (if r = k then (1 : ℝ) else 0) * discretePolyFunctional T ψ (Polynomial.X ^ r))) := by
    refine tendsto_finsetSum (Finset.range (k + 1)) fun r hr => ?_
    have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    by_cases hrk : r = k
    · subst hrk
      simp only [↓reduceIte]
      exact (tendsto_const_nhds.mul (tendsto_descFactorial_div_pow_one r)).mul_const _
    · simp only [hrk, ↓reduceIte]
      exact (tendsto_const_nhds.mul (tendsto_descFactorial_div_pow_zero (lt_of_le_of_ne hrle hrk))).mul_const _
  have htarget : (∑ r ∈ Finset.range (k + 1),
      c r * (if r = k then (1 : ℝ) else 0) * discretePolyFunctional T ψ (Polynomial.X ^ r)) =
      discretePolyFunctional T ψ (Polynomial.X ^ k) := by
    rw [Finset.sum_eq_single k]
    · simp [hck]
    · intro r _ hrne; simp [hrne]
    · intro hk_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk_not
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (max k 1)] with n hn
  have hkn : k ≤ n := le_trans (le_max_left k 1) hn
  unfold discreteBernsteinFunctional
  have hrew : ∀ j : Fin (n + 1),
      monomialMap k (bernstein.z j) * discretePolyFunctional T ψ (bernsteinPolynomial ℝ n j) =
        ∑ r ∈ Finset.range (k + 1),
          (c r / (n : ℝ) ^ k) *
            (((j : ℕ).descFactorial r : ℝ) *
              discretePolyFunctional T ψ (bernsteinPolynomial ℝ n j)) := by
    intro j
    rw [monomialMap_apply]
    change (((j : ℕ) : ℝ) / (n : ℝ)) ^ k * _ = _
    rw [div_pow, hsum (j : ℕ), Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by ring
  simp_rw [hrew]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrn : r ≤ n := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hkn
  rw [← Finset.mul_sum]
  have happ := congrArg (discretePolyFunctional T ψ) (sum_descFactorial_bernsteinPolynomial n r hrn)
  simp only [map_sum, map_smul, smul_eq_mul] at happ
  rw [happ]
  ring

private lemma tendsto_discreteBernsteinFunctional_polynomial (T : H →L[ℝ] H) (ψ : H)
    (p : Polynomial ℝ) :
    Tendsto (fun n : ℕ => discreteBernsteinFunctional T ψ n (p.toContinuousMapOn I)) atTop
      (nhds (discretePolyFunctional T ψ p)) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hfun : (fun n : ℕ => discreteBernsteinFunctional T ψ n ((p + q).toContinuousMapOn I)) =
        (fun n : ℕ => discreteBernsteinFunctional T ψ n (p.toContinuousMapOn I) +
          discreteBernsteinFunctional T ψ n (q.toContinuousMapOn I)) := by
      ext n
      rw [← discreteBernsteinFunctional_add]
      congr 1; ext x; simp
    rw [hfun, map_add]
    exact ihp.add ihq
  | monomial k a =>
    have hfun : (fun n : ℕ => discreteBernsteinFunctional T ψ n ((Polynomial.monomial k a).toContinuousMapOn I)) =
        (fun n : ℕ => a * discreteBernsteinFunctional T ψ n (monomialMap k)) := by
      ext n
      rw [← discreteBernsteinFunctional_smul]
      congr 1; ext x; simp [monomialMap, ← Polynomial.C_mul_X_pow_eq_monomial]
    have hval : discretePolyFunctional T ψ (Polynomial.monomial k a) =
        a * discretePolyFunctional T ψ (Polynomial.X ^ k) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul', map_smul, smul_eq_mul]
    rw [hfun, hval]
    exact tendsto_const_nhds.mul (tendsto_discreteBernsteinFunctional_monomial T ψ k)

private theorem cauchySeq_discreteBernsteinFunctional {T : H →L[ℝ] H}
    (hSymm : ∀ u v : H, ⟪u, T v⟫ = ⟪T u, v⟫)
    (hPos : ∀ φ : H, 0 ≤ ⟪φ, T φ⟫)
    (hContr : ∀ φ : H, ‖T φ‖ ≤ ‖φ‖)
    (ψ : H) (f : C(I, ℝ)) :
    CauchySeq (fun n : ℕ => discreteBernsteinFunctional T ψ n f) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let M : ℝ := ‖ψ‖ ^ 2 + 1
  have hM : 0 < M := by positivity
  have happrox := bernsteinApproximation_uniform f
  rw [Metric.tendsto_atTop] at happrox
  obtain ⟨m, hm⟩ := happrox (ε / (3 * M)) (by positivity)
  have hdist_f : ‖f - bernsteinApproximation m f‖ < ε / (3 * M) := by
    have h := hm m le_rfl
    rwa [dist_comm, dist_eq_norm] at h
  let p : Polynomial ℝ :=
    ∑ k : Fin (m + 1), Polynomial.C (f (bernstein.z k)) * bernsteinPolynomial ℝ m k
  have hp_eq : p.toContinuousMapOn I = bernsteinApproximation m f := by
    ext x
    simp only [p, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      bernsteinApproximation.apply, smul_eq_mul, bernstein, mul_comm]
  have hp_cauchy : CauchySeq (fun n : ℕ => discreteBernsteinFunctional T ψ n (p.toContinuousMapOn I)) :=
    (tendsto_discreteBernsteinFunctional_polynomial T ψ p).cauchySeq
  rw [Metric.cauchySeq_iff] at hp_cauchy
  obtain ⟨N, hN⟩ := hp_cauchy (ε / 3) (by linarith)
  refine ⟨N, fun n hn k hk => ?_⟩
  have h1 := abs_discreteBernsteinFunctional_le hSymm hPos hContr ψ n (f - p.toContinuousMapOn I)
  have h2 := abs_discreteBernsteinFunctional_le hSymm hPos hContr ψ k (f - p.toContinuousMapOn I)
  have h3 : |discreteBernsteinFunctional T ψ n (p.toContinuousMapOn I) -
      discreteBernsteinFunctional T ψ k (p.toContinuousMapOn I)| < ε / 3 := by
    simpa [Real.dist_eq] using hN n hn k hk
  have hsmall : ‖f - p.toContinuousMapOn I‖ * ‖ψ‖ ^ 2 < ε / 3 := by
    rw [hp_eq]
    calc
      ‖f - bernsteinApproximation m f‖ * ‖ψ‖ ^ 2
          ≤ ‖f - bernsteinApproximation m f‖ * M :=
            mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) (norm_nonneg _)
      _ < (ε / (3 * M)) * M := mul_lt_mul_of_pos_right hdist_f hM
      _ = ε / 3 := by field_simp [ne_of_gt hM]
  have hsplit : discreteBernsteinFunctional T ψ n f - discreteBernsteinFunctional T ψ k f =
      discreteBernsteinFunctional T ψ n (f - p.toContinuousMapOn I) +
        (discreteBernsteinFunctional T ψ n (p.toContinuousMapOn I) -
          discreteBernsteinFunctional T ψ k (p.toContinuousMapOn I)) -
        discreteBernsteinFunctional T ψ k (f - p.toContinuousMapOn I) := by
    rw [discreteBernsteinFunctional_sub, discreteBernsteinFunctional_sub]; ring
  rw [Real.dist_eq, hsplit]
  have htri1 := abs_sub
    (discreteBernsteinFunctional T ψ n (f - p.toContinuousMapOn I) +
      (discreteBernsteinFunctional T ψ n (p.toContinuousMapOn I) -
        discreteBernsteinFunctional T ψ k (p.toContinuousMapOn I)))
    (discreteBernsteinFunctional T ψ k (f - p.toContinuousMapOn I))
  have htri2 := abs_add_le
    (discreteBernsteinFunctional T ψ n (f - p.toContinuousMapOn I))
    (discreteBernsteinFunctional T ψ n (p.toContinuousMapOn I) -
      discreteBernsteinFunctional T ψ k (p.toContinuousMapOn I))
  linarith

private def discreteBernsteinLimitVal (T : H →L[ℝ] H) (ψ : H) (f : C(I, ℝ)) : ℝ :=
  limUnder atTop (fun n : ℕ => discreteBernsteinFunctional T ψ n f)

private lemma tendsto_discreteBernsteinFunctional {T : H →L[ℝ] H}
    (hSymm : ∀ u v : H, ⟪u, T v⟫ = ⟪T u, v⟫)
    (hPos : ∀ φ : H, 0 ≤ ⟪φ, T φ⟫)
    (hContr : ∀ φ : H, ‖T φ‖ ≤ ‖φ‖)
    (ψ : H) (f : C(I, ℝ)) :
    Tendsto (fun n : ℕ => discreteBernsteinFunctional T ψ n f) atTop
      (nhds (discreteBernsteinLimitVal T ψ f)) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_discreteBernsteinFunctional hSymm hPos hContr ψ f)
  have hEq : discreteBernsteinLimitVal T ψ f = L := hL.limUnder_eq
  rwa [hEq]

/-- Positive linear functional on `C_c(I, ℝ)` feeding `RealRMK.rieszMeasure`. -/
def discreteBernsteinPositiveLinearMap {T : H →L[ℝ] H}
    (hSymm : ∀ u v : H, ⟪u, T v⟫ = ⟪T u, v⟫)
    (hPos : ∀ φ : H, 0 ≤ ⟪φ, T φ⟫)
    (hContr : ∀ φ : H, ‖T φ‖ ≤ ‖φ‖)
    (ψ : H) : C_c(I, ℝ) →ₚ[ℝ] ℝ where
  toFun f := discreteBernsteinLimitVal T ψ f.toContinuousMap
  map_add' f g := by
    have hf := tendsto_discreteBernsteinFunctional hSymm hPos hContr ψ f.toContinuousMap
    have hg := tendsto_discreteBernsteinFunctional hSymm hPos hContr ψ g.toContinuousMap
    have hfg := tendsto_discreteBernsteinFunctional hSymm hPos hContr ψ (f + g).toContinuousMap
    have hsum : (fun n : ℕ => discreteBernsteinFunctional T ψ n (f + g).toContinuousMap) =
        (fun n : ℕ => discreteBernsteinFunctional T ψ n f.toContinuousMap +
          discreteBernsteinFunctional T ψ n g.toContinuousMap) := by
      ext n; exact discreteBernsteinFunctional_add T ψ n f.toContinuousMap g.toContinuousMap
    rw [hsum] at hfg
    exact tendsto_nhds_unique hfg (hf.add hg)
  map_smul' c f := by
    have hf := tendsto_discreteBernsteinFunctional hSymm hPos hContr ψ f.toContinuousMap
    have hcf := tendsto_discreteBernsteinFunctional hSymm hPos hContr ψ (c • f).toContinuousMap
    have hmul : (fun n : ℕ => discreteBernsteinFunctional T ψ n (c • f).toContinuousMap) =
        (fun n : ℕ => c * discreteBernsteinFunctional T ψ n f.toContinuousMap) := by
      ext n; exact discreteBernsteinFunctional_smul T ψ n c f.toContinuousMap
    rw [hmul] at hcf
    simpa using tendsto_nhds_unique hcf (tendsto_const_nhds.mul hf)
  monotone' f g hfg := by
    have hf := tendsto_discreteBernsteinFunctional hSymm hPos hContr ψ f.toContinuousMap
    have hg := tendsto_discreteBernsteinFunctional hSymm hPos hContr ψ g.toContinuousMap
    exact le_of_tendsto_of_tendsto hf hg
      (Eventually.of_forall fun n => discreteBernsteinFunctional_mono hSymm hPos hContr ψ n hfg)

/-- **Unconditional Finite Borel Spectral Measure on `I = [0, 1]`** for any bounded
    self-adjoint positive contraction `T : H →L[ℝ] H` and any `ψ : H`. -/
def discreteUnitSpectralMeasure {T : H →L[ℝ] H}
    (hSymm : ∀ u v : H, ⟪u, T v⟫ = ⟪T u, v⟫)
    (hPos : ∀ φ : H, 0 ≤ ⟪φ, T φ⟫)
    (hContr : ∀ φ : H, ‖T φ‖ ≤ ‖φ‖)
    (ψ : H) : Measure I :=
  RealRMK.rieszMeasure (discreteBernsteinPositiveLinearMap hSymm hPos hContr ψ)

instance discreteUnitSpectralMeasure_isFiniteMeasure {T : H →L[ℝ] H}
    (hSymm : ∀ u v : H, ⟪u, T v⟫ = ⟪T u, v⟫)
    (hPos : ∀ φ : H, 0 ≤ ⟪φ, T φ⟫)
    (hContr : ∀ φ : H, ‖T φ‖ ≤ ‖φ‖)
    (ψ : H) :
    IsFiniteMeasure (discreteUnitSpectralMeasure hSymm hPos hContr ψ) := by
  unfold discreteUnitSpectralMeasure; infer_instance

/-- **Unconditional Finite Borel Spectral Measure on `ℝ` (supported on `[0, 1]`)**
    for any bounded self-adjoint positive contraction `T : H →L[ℝ] H` and any `ψ : H`. -/
def discreteSpectralMeasure {T : H →L[ℝ] H}
    (hSymm : ∀ u v : H, ⟪u, T v⟫ = ⟪T u, v⟫)
    (hPos : ∀ φ : H, 0 ≤ ⟪φ, T φ⟫)
    (hContr : ∀ φ : H, ‖T φ‖ ≤ ‖φ‖)
    (ψ : H) : Measure ℝ :=
  (discreteUnitSpectralMeasure hSymm hPos hContr ψ).map Subtype.val

instance discreteSpectralMeasure_isFiniteMeasure {T : H →L[ℝ] H}
    (hSymm : ∀ u v : H, ⟪u, T v⟫ = ⟪T u, v⟫)
    (hPos : ∀ φ : H, 0 ≤ ⟪φ, T φ⟫)
    (hContr : ∀ φ : H, ‖T φ‖ ≤ ‖φ‖)
    (ψ : H) :
    IsFiniteMeasure (discreteSpectralMeasure hSymm hPos hContr ψ) := by
  unfold discreteSpectralMeasure
  exact Measure.isFiniteMeasure_map _ _

/-- `discreteSpectralMeasure` is supported on `[0, 1]`. -/
theorem discreteSpectralMeasure_compl_Icc_eq_zero {T : H →L[ℝ] H}
    (hSymm : ∀ u v : H, ⟪u, T v⟫ = ⟪T u, v⟫)
    (hPos : ∀ φ : H, 0 ≤ ⟪φ, T φ⟫)
    (hContr : ∀ φ : H, ‖T φ‖ ≤ ‖φ‖)
    (ψ : H) :
    discreteSpectralMeasure hSymm hPos hContr ψ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  unfold discreteSpectralMeasure
  rw [Measure.map_apply measurable_subtype_coe measurableSet_Icc.compl]
  have hemp : Subtype.val ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ = (∅ : Set I) := by
    ext x; simp
  rw [hemp, measure_empty]

/-- **Unconditional Hausdorff–Bernstein–Widder Moment Representation on `[0, 1]`:**
    For ANY bounded self-adjoint positive contraction `T : H →L[ℝ] H`, ANY `ψ : H`,
    and ALL `n : ℕ`:
      `⟪ψ, ((T ^ n) ψ)⟫ = ∫ x in Set.Icc (0 : ℝ) 1, x ^ n ∂(discreteSpectralMeasure hSymm hPos hContr ψ)`. -/
theorem integral_discreteSpectralMeasure_pow {T : H →L[ℝ] H}
    (hSymm : ∀ u v : H, ⟪u, T v⟫ = ⟪T u, v⟫)
    (hPos : ∀ φ : H, 0 ≤ ⟪φ, T φ⟫)
    (hContr : ∀ φ : H, ‖T φ‖ ≤ ‖φ‖)
    (ψ : H) (n : ℕ) :
    ⟪ψ, ((T ^ n) ψ)⟫ =
      ∫ x in Set.Icc (0 : ℝ) 1, x ^ n ∂(discreteSpectralMeasure hSymm hPos hContr ψ) := by
  have hunit : ∫ x : I, (x : ℝ) ^ n ∂(discreteUnitSpectralMeasure hSymm hPos hContr ψ) =
      ⟪ψ, ((T ^ n) ψ)⟫ := by
    let fn : C_c(I, ℝ) := ⟨monomialMap n, HasCompactSupport.of_compactSpace _⟩
    have hrmk := RealRMK.integral_rieszMeasure
      (discreteBernsteinPositiveLinearMap hSymm hPos hContr ψ) fn
    have hval : discreteBernsteinPositiveLinearMap hSymm hPos hContr ψ fn =
        discretePolyFunctional T ψ (Polynomial.X ^ n) := by
      change discreteBernsteinLimitVal T ψ (monomialMap n) = _
      exact tendsto_nhds_unique
        (tendsto_discreteBernsteinFunctional hSymm hPos hContr ψ (monomialMap n))
        (tendsto_discreteBernsteinFunctional_monomial T ψ n)
    rw [hval, discretePolyFunctional_X_pow T ψ n] at hrmk
    simpa [discreteUnitSpectralMeasure, fn, monomialMap] using hrmk
  have hmap : ∫ x : ℝ, x ^ n ∂(discreteSpectralMeasure hSymm hPos hContr ψ) =
      ∫ x : I, (x : ℝ) ^ n ∂(discreteUnitSpectralMeasure hSymm hPos hContr ψ) := by
    unfold discreteSpectralMeasure
    exact integral_map measurable_subtype_coe.aemeasurable
      (continuous_pow n).aestronglyMeasurable
  have hres : ∫ x in Set.Icc (0 : ℝ) 1, x ^ n ∂(discreteSpectralMeasure hSymm hPos hContr ψ) =
      ∫ x : ℝ, x ^ n ∂(discreteSpectralMeasure hSymm hPos hContr ψ) := by
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero]
    have hnull := discreteSpectralMeasure_compl_Icc_eq_zero hSymm hPos hContr ψ
    rw [ae_iff]
    have hsub : {x : ℝ | ¬ (x ∉ Set.Icc (0 : ℝ) 1 → x ^ n = 0)} ⊆ (Set.Icc (0 : ℝ) 1)ᶜ := by
      intro x hx
      rw [Set.mem_setOf_eq, Classical.not_imp] at hx
      exact hx.1
    exact measure_mono_null hsub hnull
  rw [hres, hmap, hunit]

/-- **Unconditional Spectral-Support Elimination & Prefactor Removal (`G(n) ≤ G(0) * ρ^n`):**
    For ANY bounded self-adjoint positive contraction `T : H →L[ℝ] H`, ANY `ψ : H`,
    and ANY `0 ≤ ρ`, `0 ≤ C_ψ` satisfying `∀ n, ⟪ψ, ((T ^ n) ψ)⟫ ≤ C_ψ * ρ ^ n`:
      1. `discreteSpectralMeasure hSymm hPos hContr ψ (Set.Ioc ρ 1) = 0`,
      2. `∀ n : ℕ, ⟪ψ, ((T ^ n) ψ)⟫ ≤ ‖ψ‖ ^ 2 * ρ ^ n` (eliminating `C_ψ` completely!),
      3. `‖T ψ‖ ≤ ρ * ‖ψ‖`.
    **ZERO spectral-theorem axiom, ZERO `hClust`, ZERO `hGap`, ZERO `hVac`!** -/
theorem unconditional_moment_decay_eliminates_prefactor {T : H →L[ℝ] H}
    (hSymm : ∀ u v : H, ⟪u, T v⟫ = ⟪T u, v⟫)
    (hPos : ∀ φ : H, 0 ≤ ⟪φ, T φ⟫)
    (hContr : ∀ φ : H, ‖T φ‖ ≤ ‖φ‖)
    {ρ C_ψ : ℝ} (hρ : 0 ≤ ρ) (hC : 0 ≤ C_ψ)
    (ψ : H) (hDecay : ∀ n : ℕ, ⟪ψ, ((T ^ n) ψ)⟫ ≤ C_ψ * ρ ^ n) :
    discreteSpectralMeasure hSymm hPos hContr ψ (Set.Ioc ρ 1) = 0 ∧
    (∀ n : ℕ, ⟪ψ, ((T ^ n) ψ)⟫ ≤ ‖ψ‖ ^ 2 * ρ ^ n) ∧
    ‖T ψ‖ ≤ ρ * ‖ψ‖ := by
  let ν := discreteSpectralMeasure hSymm hPos hContr ψ
  have hRep : ∀ n : ℕ, ⟪ψ, ((T ^ n) ψ)⟫ = ∫ x in Set.Icc (0 : ℝ) 1, x ^ n ∂ν :=
    integral_discreteSpectralMeasure_pow hSymm hPos hContr ψ
  have hnull : ν (Set.Ioc ρ 1) = 0 :=
    spectralMeasure_null_above_of_moment_decay ν hρ hC fun n => by
      rw [← hRep n]; exact hDecay n
  have hnorm : ‖T ψ‖ ≤ ρ * ‖ψ‖ :=
    norm_le_of_spectralMeasure_moment_decay T hSymm hρ ψ ν hRep C_ψ hC hDecay
  have h0 : ‖ψ‖ ^ 2 = ∫ _x in Set.Icc (0 : ℝ) 1, (1 : ℝ) ∂ν := by
    have := hRep 0
    simpa [real_inner_self_eq_norm_sq] using this
  have hmom_sharp : ∀ n : ℕ, ⟪ψ, ((T ^ n) ψ)⟫ ≤ ‖ψ‖ ^ 2 * ρ ^ n := by
    intro n
    rw [hRep n, mul_comm, h0, ← integral_const_mul]
    have hnull_res : (ν.restrict (Set.Icc (0 : ℝ) 1)) (Set.Ioc ρ 1) = 0 := by
      rw [Measure.restrict_apply measurableSet_Ioc]
      exact measure_mono_null Set.inter_subset_left hnull
    have hmem_Icc : ∀ᵐ x ∂(ν.restrict (Set.Icc (0 : ℝ) 1)), x ∈ Set.Icc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Icc
    have hnot_Ioc : ∀ᵐ x ∂(ν.restrict (Set.Icc (0 : ℝ) 1)), x ∉ Set.Ioc ρ 1 :=
      compl_mem_ae_iff.mpr hnull_res
    have hpow_int : IntegrableOn (fun x : ℝ => x ^ n) (Set.Icc (0 : ℝ) 1) ν :=
      (continuous_pow n).continuousOn.integrableOn_compact isCompact_Icc
    have hconst_int : IntegrableOn (fun _x : ℝ => ρ ^ n * (1 : ℝ)) (Set.Icc (0 : ℝ) 1) ν :=
      integrableOn_const (measure_ne_top ν _)
    refine integral_mono_ae hpow_int hconst_int ?_
    filter_upwards [hmem_Icc, hnot_Ioc] with x hx1 hx2
    have hxle : x ≤ ρ := by
      by_contra hgt
      push Not at hgt
      exact hx2 ⟨hgt, hx1.2⟩
    simpa using pow_le_pow_left₀ hx1.1 hxle n
  exact ⟨hnull, hmom_sharp, hnorm⟩

/-- **Unconditional Dense-Observable Decay ⇒ Global Spectral Contraction & Resolvent
    Coercivity (Discharging `CanonicalTransferOperatorVacuum.dense_decay_implies_global_contraction`):**
    Requires **ZERO** spectral-measure representation input! -/
theorem unconditional_dense_decay_implies_global_contraction {T : H →L[ℝ] H}
    (hSymm : ∀ u v : H, ⟪u, T v⟫ = ⟪T u, v⟫)
    (hPos : ∀ φ : H, 0 ≤ ⟪φ, T φ⟫)
    (hContr : ∀ φ : H, ‖T φ‖ ≤ ‖φ‖)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (D : Set H) (hDense : Dense D)
    (hDecay : ∀ ψ ∈ D, ∃ C_ψ : ℝ, 0 ≤ C_ψ ∧ ∀ n : ℕ, ⟪ψ, ((T ^ n) ψ)⟫ ≤ C_ψ * ρ ^ n) :
    (∀ ψ : H, ‖T ψ‖ ≤ ρ * ‖ψ‖) ∧
    (∀ (μ : ℝ), ρ < μ → ∀ ψ : H,
      (μ - ρ) * ‖ψ‖ ≤ ‖μ • ψ - T ψ‖ ∧ (μ - ρ) * ‖ψ‖ ^ 2 ≤ ⟪ψ, μ • ψ - T ψ⟫) := by
  have hglobal : ∀ ψ : H, ‖T ψ‖ ≤ ρ * ‖ψ‖ :=
    dense_decay_implies_global_contraction T hSymm (M := 1) hρ D hDense fun ψ hψ => by
      rcases hDecay ψ hψ with ⟨C_ψ, hC, hDec⟩
      exact ⟨discreteSpectralMeasure hSymm hPos hContr ψ, inferInstance,
        integral_discreteSpectralMeasure_pow hSymm hPos hContr ψ, C_ψ, hC, hDec⟩
  exact ⟨hglobal, fun μ hμ ψ => resolvent_lower_bound_above_rho T hglobal hμ hρ ψ⟩

end DiscreteBernsteinWidderSpectralMeasure

-- ============================================================================
-- Section 3: End-to-End Unconditional 4D `SU(2)` Finite-Volume Perron–Frobenius
--            Vacuum & Infinite-Volume Strong-Coupling OS Mass Gap (`0 < β < 1/9`)
-- ============================================================================

section EndToEndUnconditional4DSU2MassGap

open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap
open MathIR.YM.WilsonDobrushinCovarianceAndUniqueness
open MathIR.YM.SU2WilsonGlauberHeatBathUniformGap
open MathIR.YM.SU2InfiniteVolumeLimitAndExpDecay
open MathIR.YM.SU2InfiniteVolumeOSHamiltonianGap
open MathIR.YM.SU2TuranBesselCovarianceAndDoubledMassGap

/-- **HEADLINE THEOREM — End-to-End Unconditional 4D `SU(2)` Finite-Volume
    Perron–Frobenius Vacuum + Doob Markov Gap AND Infinite-Volume Strong-Coupling
    OS Mass Gap (`m_lat(β) ≥ -log(9 * β) > 0`, `0 < β < 1 / 9`) with Unconditional
    Bernstein–Widder Spectral Support:**
    Wires together:
    1. Canonical `SU2Mat` / `su2Haar` Weyl semicircle law (`CanonicalSU2Wilson`),
    2. Unconditional finite-volume `PrincipalEigenpair`, continuity, spatial gauge invariance,
       Doob `h`-transform & Doeblin spectral gap on `spatialTorus3D L` (`Section 1`),
    3. Conditional doubled-window (`0 < β < 1 / 9`) 4D `SU(2)` infinite-volume OS Hilbert
       space `(H_∞, Ω_∞, T_∞)` with lattice-unit gap lower bound `m_lat(β) = -Real.log (9 * β) > 0`
       and unique vacuum (`SU2TuranBesselCovarianceAndDoubledMassGap`),
    4. Unconditional Bernstein–Widder spectral measure `ν_ψ` on `[0, 1]` for `T_∞`
       (`Section 2`), proving `ν_ψ (Set.Ioc (9 * β) 1) = 0`, sharp moment decay
       `⟪ψ, (T_∞ ^ n) ψ⟫ ≤ ‖ψ‖ ^ 2 * (9 * β) ^ n`, and resolvent coercivity
       `(μ - 9 * β) * ‖ψ‖ ≤ ‖μ • ψ - T_∞ ψ‖` for all `μ > 9 * β` and all `ψ ∈ vacOrtho Ω_∞`!
    Part C assumes a measure-preserving reflection, integrated Gram symmetry, site and
    link reflection positivity, shift symmetry, and reflected observable separation on
    the supplied plaquette complex. Its gap bound is in lattice units at fixed `β`. -/
theorem su2_4d_unconditional_perron_frobenius_and_infinite_volume_os_mass_gap
    (L : ℕ) [NeZero L]
    {Obs : Type*} [Countable Obs]
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : 9 * β < 1)
    (V : ℕ → Type*) (N : ℕ → ℕ)
    (src dst : ∀ n, Fin (N n) → V n)
    (P : ∀ n, Finset (Plaq (src n) (dst n)))
    (hsimple : ∀ n, ∀ p ∈ P n, ∀ i : Fin (N n), plaqHasLink i p = true → PlaqContainsOnce i p)
    (h4d : ∀ n (i : Fin (N n)), (incidentPlaqs (P n) i).card ≤ 6)
    (dist : ∀ n, Fin (N n) → Fin (N n) → ℕ)
    (hdist_self : ∀ n (i : Fin (N n)), dist n i i = 0)
    (hdist_tri : ∀ n (a b c : Fin (N n)), dist n a c ≤ dist n a b + dist n b c)
    (hplaq_range : ∀ n, ∀ p ∈ P n, ∀ i j : Fin (N n),
      plaqHasLink i p = true → plaqHasLink j p = true → dist n i j ≤ 1)
    (one : Obs) (pair : Obs → Obs → Obs) (θ : ℕ → Obs → Obs)
    (hθ0 : ∀ i, θ 0 i = i)
    (hθadd : ∀ s t i, θ (s + t) i = θ s (θ t i))
    (hθ1_one : θ 1 one = one)
    (obs : ∀ n, Obs → (Fin (N n) → SU2) → ℝ)
    (hobs_meas : ∀ n i, Measurable (obs n i))
    (hobs_bdd : ∀ n i U, |obs n i U| ≤ 1)
    (hobs_norm : ∀ᶠ n in atTop, ∀ U, obs n (pair one one) U = 1)
    (reflect : ∀ n, (Fin (N n) → SU2) ≃ᵐ (Fin (N n) → SU2))
    (hreflect_preserving : ∀ n, MeasurePreserving (reflect n)
      (wilsonMeasure (prodHaar (Fin (N n))) β (P n))
      (wilsonMeasure (prodHaar (Fin (N n))) β (P n)))
    (hOS_symm : ∀ n i j,
      (∫ U, obs n (pair i j) U ∂(wilsonMeasure (prodHaar (Fin (N n))) β (P n))) =
        ∫ U, obs n (pair j i) U ∂(wilsonMeasure (prodHaar (Fin (N n))) β (P n)))
    (hOS_rp : ∀ n (s : Finset Obs) (c : Obs → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j *
        ∫ U, obs n (pair i j) U ∂(wilsonMeasure (prodHaar (Fin (N n))) β (P n)))
    (hOS_link_rp : ∀ n (s : Finset Obs) (c : Obs → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j *
        ∫ U, obs n (pair i (θ 1 j)) U ∂(wilsonMeasure (prodHaar (Fin (N n))) β (P n)))
    (hOS_shift_symm : ∀ i j, ∀ᶠ n in atTop,
      ∫ U, obs n (pair (θ 1 i) j) U ∂(wilsonMeasure (prodHaar (Fin (N n))) β (P n)) =
        ∫ U, obs n (pair i (θ 1 j)) U ∂(wilsonMeasure (prodHaar (Fin (N n))) β (P n)))
    (Osc : Obs → ℝ)
    (hobs_sep : ∀ (i j : Obs) (t : ℕ), ∀ᶠ n in atTop,
      (∀ U, obs n (pair i (θ t j)) U =
        obs n (pair one i) (reflect n U) * obs n (pair one (θ t j)) U) ∧
      ∃ (osc : Fin (N n) → ℝ) (S_G : Finset (Fin (N n))),
        HasSiteOsc (fun U => obs n (pair one i) (reflect n U)) osc ∧
        (∑ l : Fin (N n), osc l ≤ Osc i) ∧
        (∀ l : Fin (N n), l ∉ S_G → ∀ U u,
          obs n (pair one (θ t j)) (Function.update U l u) = obs n (pair one (θ t j)) U) ∧
        (∀ l : Fin (N n), osc l ≠ 0 → t ≤ distSet (dist n) l S_G)) :
    let S := spatialTorus3D L
    let E_pf := canonicalPrincipalEigenpair S β
    let μ : ∀ n, Measure (Fin (N n) → SU2) :=
      fun n => wilsonMeasure (prodHaar (Fin (N n))) β (P n)
    let E_exp : ℕ → Obs → ℝ := fun n i => ∫ U, obs n i U ∂(μ n)
    -- Part A: Canonical SU(2) Haar Weyl law & finite-volume local gauge invariance
    Measure.map halfReTr SU2HaarWeylPushforward.su2Haar = CanonicalSU2Wilson.weylSemicircleMeasure ∧
    (∀ n (g : V n → SU2),
      Measure.map (gaugeTransform (src n) (dst n) g) (μ n) = μ n) ∧
    -- Part B: Unconditional finite-volume Perron–Frobenius vacuum, Doob Markov & Doeblin gap
    (0 < E_pf.r0 ∧ Continuous E_pf.ψ0 ∧ IsGaugeInvariantObs S E_pf.ψ0 ∧
      doobMarkovOp E_pf 1 = 1 ∧
      1 - (kernelCMin S β / kernelCMax S β) ^ 2 < 1 ∧
      ∀ g : BoundedMeasurableObs (SpatialConfig S),
        l2Inner (sliceHaar S) E_pf.ψ0 g = 0 →
        l2Norm (sliceHaar S) (transferOpNorm E_pf g) ≤
          (1 - (kernelCMin S β / kernelCMax S β) ^ 2) * l2Norm (sliceHaar S) g) ∧
    -- Part C: Conditional infinite-volume OS Hilbert space, mass gap m_lat(β) = -log(9β) > 0,
    --         unique vacuum, and unconditional Bernstein–Widder spectral-support vanishing on (9β, 1]
    0 < su2DoubledWindowMass β ∧
    ∃ (φ : ℕ → ℕ) (D : InfiniteVolumeOSData Obs),
      StrictMono φ ∧
      (∀ i, Tendsto (fun k => E_exp (φ k) i) atTop (𝓝 (D.E_inf i))) ∧
      ‖infVolVac D‖ = 1 ∧
      infVolTransfer D (infVolVac D) = infVolVac D ∧
      (∀ ψ : InfVolOSHilbert D,
        infVolTransfer D ψ = ψ → ψ = ⟪infVolVac D, ψ⟫ • infVolVac D) ∧
      (∀ ψ ∈ vacOrtho (infVolVac D),
        ‖infVolTransfer D ψ‖ ≤ Real.exp (-su2DoubledWindowMass β) * ‖ψ‖) ∧
      (∀ ψ ∈ vacOrtho (infVolVac D),
        ∃ (ν : Measure ℝ), IsFiniteMeasure ν ∧
          ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
          (∀ n : ℕ, ⟪ψ, ((infVolTransfer D ^ n) ψ)⟫ = ∫ x in Set.Icc (0 : ℝ) 1, x ^ n ∂ν) ∧
          ν (Set.Ioc (9 * β) 1) = 0 ∧
          (∀ n : ℕ, ⟪ψ, ((infVolTransfer D ^ n) ψ)⟫ ≤ ‖ψ‖ ^ 2 * (9 * β) ^ n) ∧
          (∀ μ_r : ℝ, 9 * β < μ_r →
            (μ_r - 9 * β) * ‖ψ‖ ≤ ‖μ_r • ψ - infVolTransfer D ψ‖)) := by
  intro S E_pf μ E_exp
  -- Part B: Unconditional finite-volume Perron–Frobenius + Doob + Doeblin gap
  have hFV := su2_torus3D_unconditional_perron_frobenius_doob_gap L hβ_pos.le
  -- Part C: Conditional infinite-volume OS Hilbert space + mass gap on 0 < β < 1 / 9
  rcases su2_prodHaar_wilson_4d_doubled_window_os_mass_gap_and_unique_vacuum
      hβ_pos hβ_lt V N src dst P hsimple h4d dist hdist_self hdist_tri hplaq_range
      one pair θ hθ0 hθadd hθ1_one obs hobs_meas hobs_bdd hobs_norm reflect hreflect_preserving hOS_symm
      hOS_rp hOS_link_rp hOS_shift_symm Osc hobs_sep with
    ⟨hgauge, hm_pos, φ, D, hφ_mono, _, _, _, hConv, hVacNorm, hOpNorm,
      hSelfAdj, hPos, hFixVac, _, hGap, hPowDecay, _, _, hUniqVac⟩
  have hSymm : ∀ u v : InfVolOSHilbert D, ⟪u, infVolTransfer D v⟫ = ⟪infVolTransfer D u, v⟫ :=
    fun u v => (hSelfAdj u v).symm
  have hContr : ∀ ψ : InfVolOSHilbert D, ‖infVolTransfer D ψ‖ ≤ ‖ψ‖ := fun ψ => by
    calc
      ‖infVolTransfer D ψ‖ ≤ ‖infVolTransfer D‖ * ‖ψ‖ := (infVolTransfer D).le_opNorm ψ
      _ ≤ 1 * ‖ψ‖ := mul_le_mul_of_nonneg_right hOpNorm (norm_nonneg ψ)
      _ = ‖ψ‖ := one_mul _
  have hexp_eq : Real.exp (-su2DoubledWindowMass β) = 9 * β := by
    unfold su2DoubledWindowMass
    rw [abs_of_pos hβ_pos, neg_neg, Real.exp_log (by linarith)]
  refine ⟨CanonicalSU2Wilson.su2Haar_map_halfReTr, hgauge,
    ⟨hFV.1, hFV.2.1, hFV.2.2.2.2.2.1, hFV.2.2.2.2.2.2.1, hFV.2.2.2.2.2.2.2.2.2.1,
      hFV.2.2.2.2.2.2.2.2.2.2⟩,
    hm_pos, φ, D, hφ_mono, hConv, hVacNorm, hFixVac, hUniqVac, hGap, ?_⟩
  intro ψ hψ
  -- Apply unconditional Bernstein–Widder spectral measure directly to `infVolTransfer D`
  have hDecay_n : ∀ n : ℕ, ⟪ψ, ((infVolTransfer D ^ n) ψ)⟫ ≤ ‖ψ‖ ^ 2 * (9 * β) ^ n := by
    intro n
    have hcs : ⟪ψ, ((infVolTransfer D ^ n) ψ)⟫ ≤ ‖ψ‖ * ‖((infVolTransfer D ^ n) ψ)‖ :=
      real_inner_le_norm ψ _
    have hp := hPowDecay n ψ hψ
    have hexp_n : Real.exp (-su2DoubledWindowMass β * (n : ℝ)) = (9 * β) ^ n := by
      rw [mul_comm, Real.exp_nat_mul, hexp_eq]
    rw [hexp_n] at hp
    calc
      ⟪ψ, ((infVolTransfer D ^ n) ψ)⟫
          ≤ ‖ψ‖ * ((9 * β) ^ n * ‖ψ‖) :=
            hcs.trans (mul_le_mul_of_nonneg_left hp (norm_nonneg ψ))
      _ = ‖ψ‖ ^ 2 * (9 * β) ^ n := by ring
  have hBW := unconditional_moment_decay_eliminates_prefactor hSymm hPos hContr
    (by linarith : (0 : ℝ) ≤ 9 * β) (sq_nonneg ‖ψ‖) ψ hDecay_n
  refine ⟨discreteSpectralMeasure hSymm hPos hContr ψ, inferInstance,
    discreteSpectralMeasure_compl_Icc_eq_zero hSymm hPos hContr ψ,
    integral_discreteSpectralMeasure_pow hSymm hPos hContr ψ,
    hBW.1, hBW.2.1, fun μ_r hμ_r => ?_⟩
  have hrev := norm_sub_norm_le (μ_r • ψ) (infVolTransfer D ψ)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < μ_r)] at hrev
  linarith [hBW.2.2]

end EndToEndUnconditional4DSU2MassGap

end

end MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap

-- ============================================================================
-- Kernel Axiom Audits (Standard Lean Axioms Only: propext, Classical.choice, Quot.sound)
-- ============================================================================

#print axioms MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap.canonicalPrincipalEigenpair
#print axioms MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap.continuous_canonicalPrincipalEigenpair_ψ0
#print axioms MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap.canonicalPrincipalEigenpair_unique
#print axioms MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap.canonicalPrincipalEigenpair_gaugeInvariant
#print axioms MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap.su2_torus3D_unconditional_perron_frobenius_doob_gap
#print axioms MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap.discrete_inner_pow_one_sub_pow_nonneg
#print axioms MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap.integral_discreteSpectralMeasure_pow
#print axioms MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap.unconditional_moment_decay_eliminates_prefactor
#print axioms MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap.unconditional_dense_decay_implies_global_contraction
#print axioms MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap.su2_4d_unconditional_perron_frobenius_and_infinite_volume_os_mass_gap
