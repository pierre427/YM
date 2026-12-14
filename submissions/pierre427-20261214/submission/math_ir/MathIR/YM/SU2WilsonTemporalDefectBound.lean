import MathIR.YM.SU2WilsonLocalDirichletUniform
import MathIR.YM.SU2WilsonStationaryExponentialDefect
import MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap

/-!
  MathIR/YM/SU2WilsonTemporalDefectBound.lean
  -------------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, standard axioms only).

  Phase 6 **unconditional, volume-uniform `O(1 / β)` bound** on the two-slice temporal
  plaquette defect and the single-plaquette Dirichlet energy:

  1. **Abstract Jensen / half-coupling eigenvalue bound (`twoSliceExpectedTemporalDefect_le_log_r0_ratio`):**
     For ANY `SpatialSlice S`, ANY `0 < β`, ANY `E : PrincipalEigenpair S β`, and ANY
     `E_half : PrincipalEigenpair S (β / 2)`:
       `twoSliceExpectedTemporalDefect S E
          ≤ (2 / β) * Real.log (Real.exp ((β / 2) * (|P| + |E|)) * E_half.r0 / E.r0)`.
     Proof: drop nonnegative spatial defects (`K_β * exp((β/2) ∑ d_e) ≤ exp((β/2)(|P|+|E|)) * K_{β/2}`),
     apply `‖T_{β/2}‖ ≤ E_half.r0` with `‖E.ψ0‖₂ = 1`, and apply Jensen (`∫ X ≤ log ∫ exp X`)
     via `Real.add_one_le_exp`.

  2. **Volume-uniform Perron-eigenvalue half-shift bound (`r0_half_shift_ratio_le_exp_entropyBudget`):**
     Combines `opK_l2NormSq_pow_le_trace` (`E_half.r0 ^ (4n) ≤ tempGaugeZ L (β/2) n`),
     `tempGaugeZ_le_r0_pow` (`tempGaugeZ L β n ≤ C_upper * E.r0 ^ (4n)`),
     `tempGauge_half_shift_ratio_root_le` (`SU2WilsonStationaryExponentialDefect`), and
     `le_of_pow_two_mul_le_const_mul_of_tail` (`n → ∞`) to prove unconditionally for ALL
     `L ≥ 1`, ALL `β ≥ 1`:
       `Real.exp ((β / 2) * (6 * L³)) * E_half.r0 / E.r0
          ≤ Real.exp (stationaryDefectEntropyBudget * L³)`.

  3. **Unconditional `O(1 / β)` temporal-defect & volume-uniform Dirichlet energy bounds:**
     - `twoSliceExpectedTemporalDefect_le_uniform`:
       `twoSliceExpectedTemporalDefect (spatialTorus3D L) E
          ≤ (2 * stationaryDefectEntropyBudget / β) * L³`
       (average per-edge defect `≤ (2 * stationaryDefectEntropyBudget) / (3 * β)`).
     - `exists_singleBarePlaq_oneStepDirichletEnergy_le_uniform` (for `2 ≤ L, 1 ≤ β`):
       `∃ p : (spatialTorus3D L).Plaq,
          smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p ≠ 0 ∧
          oneStepDirichletEnergy (spatialTorus3D L) E (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p)
            ≤ (32 * stationaryDefectEntropyBudget) / (3 * β)`
       — **completely unconditional, volume-uniform `O(1 / β)`, zero `M³` factor, zero `E_half` input!**

  `what_it_does_not_establish`:
  - The bound `O(1 / β)` on the bare single-plaquette Dirichlet energy is **unnormalized**
    (not divided by `corr 0 = Var(barePlaq)`). At weak coupling `β ≫ 1`, `Var(barePlaq) ~ O(1/β²)`,
    so `E_dir / Var` for a *bare* plaquette is still `O(1)`, not `O(a)` — achieving
    `E_dir / Var ≤ K a` requires pre-squaring smeared/blocked observables at physical radius `r₀`
    (see `SU2WilsonSmearedPlaquetteDirichlet` and Phase 2 scaling study).
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Filter Topology MeasureTheory
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2UnitaryTraceChessboardEscape
open MathIR.YM.SU2WilsonStationaryExponentialDefect
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap (canonicalPrincipalEigenpair)
open MathIR.YM.SU2WilsonSlabSurvivalToContinuum
open MathIR.YM.SU2WilsonSmearedPlaquetteDirichlet
open MathIR.YM.SU2WilsonSmearedDirichletDischarge
open MathIR.YM.SU2WilsonLocalDirichletUniform
open MathIR.Bridge.CompactGroupOSInstantiation

namespace MathIR.YM.SU2WilsonTemporalDefectBound

/-! ## 1. Abstract Jensen / half-coupling Perron-eigenvalue bound -/

private theorem twoSliceWeight_integral_eq_one (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) :
    ∫ U₀, (∫ U₁, twoSliceWeight S E U₀ U₁ ∂(sliceHaar S)) ∂(sliceHaar S) = 1 := by
  set μ := sliceHaar S
  have heig : ∀ U₀, ∫ U₁, wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁ ∂μ = E.r0 * E.ψ0 U₀ :=
    fun U₀ => congrArg (fun g : BoundedMeasurableObs (SpatialConfig S) => g U₀) E.eigen
  have h1 : ∀ U₀, ∫ U₁, twoSliceWeight S E U₀ U₁ ∂μ = E.ψ0 U₀ ^ 2 := by
    intro U₀
    have hpull : ∫ U₁, twoSliceWeight S E U₀ U₁ ∂μ =
        (E.ψ0 U₀ / E.r0) * ∫ U₁, wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁ ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun U₁ => ?_)
      unfold twoSliceWeight; ring
    rw [hpull, heig U₀]
    field_simp [E.r0_pos.ne']
  simp_rw [h1]
  have hnorm : ∫ U₀, E.ψ0 U₀ ^ 2 ∂μ = 1 := by
    have h := E.norm_sq_eq_one
    unfold l2NormSq at h
    simpa only [sq] using h
  exact hnorm

private theorem kernel_mul_exp_half_temporalDefect_le (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β)
    (U₀ U₁ : SpatialConfig S) :
    wilsonTransferKernel S β U₀ U₁ *
        Real.exp ((β / 2) * ∑ e : S.Edge, (1 - halfReTr (U₀ e * (U₁ e)⁻¹))) ≤
      Real.exp ((β / 2) * ((Fintype.card S.Plaq : ℝ) + (Fintype.card S.Edge : ℝ))) *
        wilsonTransferKernel S (β / 2) U₀ U₁ := by
  unfold wilsonTransferKernel spatialWilsonAction interSliceKinetic
  simp only [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  set sp0 := ∑ p : S.Plaq, halfReTr (plaqHolonomy S U₀ p)
  set sp1 := ∑ p : S.Plaq, halfReTr (plaqHolonomy S U₁ p)
  set kin := ∑ e : S.Edge, halfReTr (U₀ e * (U₁ e)⁻¹)
  have hsp0 : sp0 ≤ (Fintype.card S.Plaq : ℝ) := by
    calc sp0 ≤ ∑ _p : S.Plaq, (1 : ℝ) := Finset.sum_le_sum fun p _ => (halfReTr_mem_Icc _).2
      _ = (Fintype.card S.Plaq : ℝ) := by simp
  have hsp1 : sp1 ≤ (Fintype.card S.Plaq : ℝ) := by
    calc sp1 ≤ ∑ _p : S.Plaq, (1 : ℝ) := Finset.sum_le_sum fun p _ => (halfReTr_mem_Icc _).2
      _ = (Fintype.card S.Plaq : ℝ) := by simp
  have hsum_e : ∑ e : S.Edge, (1 - halfReTr (U₀ e * (U₁ e)⁻¹)) =
      (Fintype.card S.Edge : ℝ) - kin := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [hsum_e]
  have h1 : 0 ≤ (β / 4) * ((Fintype.card S.Plaq : ℝ) - sp0) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr hsp0)
  have h2 : 0 ≤ (β / 4) * ((Fintype.card S.Plaq : ℝ) - sp1) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr hsp1)
  have hgoal :
      ((β / 2) * ((Fintype.card S.Plaq : ℝ) + (Fintype.card S.Edge : ℝ)) +
        ((β / 2 / 2) * sp0 + (β / 2) * kin + (β / 2 / 2) * sp1)) -
      (((β / 2) * sp0 + β * kin + (β / 2) * sp1) +
        (β / 2) * ((Fintype.card S.Edge : ℝ) - kin)) =
      (β / 4) * ((Fintype.card S.Plaq : ℝ) - sp0) +
      (β / 4) * ((Fintype.card S.Plaq : ℝ) - sp1) := by ring
  change ((β / 2) * sp0 + β * kin + (β / 2) * sp1) +
      (β / 2) * ((Fintype.card S.Edge : ℝ) - kin) ≤
    (β / 2) * ((Fintype.card S.Plaq : ℝ) + (Fintype.card S.Edge : ℝ)) +
      ((β / 2 / 2) * sp0 + (β / 2) * kin + (β / 2 / 2) * sp1)
  linarith

/-- **Abstract Jensen / half-coupling bound on `twoSliceExpectedTemporalDefect`:**
for ANY `SpatialSlice S`, `0 < β`, `E : PrincipalEigenpair S β`, and
`E_half : PrincipalEigenpair S (β / 2)`:
  `twoSliceExpectedTemporalDefect S E
     ≤ (2 / β) * Real.log (Real.exp ((β / 2) * (|P| + |E|)) * E_half.r0 / E.r0)`. -/
theorem twoSliceExpectedTemporalDefect_le_log_r0_ratio (S : SpatialSlice) {β : ℝ} (hβ : 0 < β)
    (E : PrincipalEigenpair S β) (E_half : PrincipalEigenpair S (β / 2)) :
    twoSliceExpectedTemporalDefect S E ≤
      (2 / β) * Real.log
        (Real.exp ((β / 2) * ((Fintype.card S.Plaq : ℝ) + (Fintype.card S.Edge : ℝ))) *
          E_half.r0 / E.r0) := by
  set μ := sliceHaar S
  set C_fac := Real.exp ((β / 2) * ((Fintype.card S.Plaq : ℝ) + (Fintype.card S.Edge : ℝ)))
  set R_val := C_fac * E_half.r0 / E.r0
  have hR_pos : 0 < R_val := by
    have := E_half.r0_pos; have := E.r0_pos; positivity
  set X : SpatialConfig S → SpatialConfig S → ℝ :=
    fun U₀ U₁ => (β / 2) * ∑ e : S.Edge, (1 - halfReTr (U₀ e * (U₁ e)⁻¹))
  -- Step 1: Bound `∫∫ exp(X) * twoSliceWeight ≤ R_val`.
  -- Integrability helpers on `μ.prod μ`
  obtain ⟨Bψ, hBψ⟩ := E.ψ0.bounded'
  obtain ⟨BK, hBK⟩ := (wilsonTransferKernelBM S β).bounded'
  obtain ⟨BKh, hBKh⟩ := (wilsonTransferKernelBM S (β / 2)).bounded'
  have hBψ0 : 0 ≤ Bψ := (abs_nonneg _).trans (hBψ (fun _ => 1))
  have hBK0 : 0 ≤ BK := (abs_nonneg _).trans (hBK (fun _ => 1) (fun _ => 1))
  have hBKh0 : 0 ≤ BKh := (abs_nonneg _).trans (hBKh (fun _ => 1) (fun _ => 1))
  have hW_bound : ∀ U₀ U₁, |twoSliceWeight S E U₀ U₁| ≤ Bψ ^ 2 * BK / E.r0 := fun U₀ U₁ => by
    rw [abs_of_nonneg (twoSliceWeight_nonneg S E U₀ U₁)]
    unfold twoSliceWeight
    have h1 := (le_abs_self _).trans (hBψ U₀)
    have h2 := (le_abs_self _).trans (hBψ U₁)
    have h3 : wilsonTransferKernel S β U₀ U₁ ≤ BK := (le_abs_self _).trans (hBK U₀ U₁)
    refine div_le_div_of_nonneg_right ?_ E.r0_pos.le
    calc E.ψ0 U₀ * wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁
        = (E.ψ0 U₀ * E.ψ0 U₁) * wilsonTransferKernel S β U₀ U₁ := by ring
      _ ≤ (Bψ * Bψ) * BK := mul_le_mul (mul_le_mul h1 h2 (E.ψ0_pos U₁).le hBψ0) h3
          (by unfold wilsonTransferKernel; positivity) (mul_nonneg hBψ0 hBψ0)
      _ = Bψ ^ 2 * BK := by ring
  have hW_meas : Measurable (fun q : SpatialConfig S × SpatialConfig S =>
      twoSliceWeight S E q.1 q.2) := by
    unfold twoSliceWeight
    exact (((E.ψ0.measurable'.comp measurable_fst).mul
      (wilsonTransferKernelBM S β).measurable').mul
      (E.ψ0.measurable'.comp measurable_snd)).div_const E.r0
  have hX_cont : Continuous (fun q : SpatialConfig S × SpatialConfig S => X q.1 q.2) := by
    unfold X
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun e _ => ?_)
    exact continuous_const.sub (continuous_halfReTr.comp
      (((continuous_apply e).comp continuous_fst).mul
        ((continuous_apply e).comp continuous_snd).inv))
  have hX_bound : ∀ U₀ U₁, 0 ≤ X U₀ U₁ ∧ X U₀ U₁ ≤ β * (Fintype.card S.Edge : ℝ) := by
    intro U₀ U₁
    unfold X
    constructor
    · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => ?_)
      linarith [(halfReTr_mem_Icc (U₀ e * (U₁ e)⁻¹)).2]
    · have hsum : ∑ e : S.Edge, (1 - halfReTr (U₀ e * (U₁ e)⁻¹)) ≤ 2 * (Fintype.card S.Edge : ℝ) := by
        calc ∑ e : S.Edge, (1 - halfReTr (U₀ e * (U₁ e)⁻¹))
            ≤ ∑ _e : S.Edge, (2 : ℝ) := Finset.sum_le_sum fun e _ => by
              linarith [(halfReTr_mem_Icc (U₀ e * (U₁ e)⁻¹)).1]
          _ = 2 * (Fintype.card S.Edge : ℝ) := by simp [mul_comm]
      nlinarith
  have hW_int : Integrable (fun q : SpatialConfig S × SpatialConfig S =>
      twoSliceWeight S E q.1 q.2) (μ.prod μ) :=
    Integrable.of_bound hW_meas.aestronglyMeasurable (Bψ ^ 2 * BK / E.r0)
      (Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hW_bound q.1 q.2)
  have hXW_int : Integrable (fun q : SpatialConfig S × SpatialConfig S =>
      X q.1 q.2 * twoSliceWeight S E q.1 q.2) (μ.prod μ) :=
    Integrable.of_bound (hX_cont.measurable.mul hW_meas).aestronglyMeasurable
      ((β * (Fintype.card S.Edge : ℝ)) * (Bψ ^ 2 * BK / E.r0))
      (Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hX_bound q.1 q.2).1]
        exact mul_le_mul (hX_bound q.1 q.2).2 (hW_bound q.1 q.2) (abs_nonneg _) (by positivity))
  have hExpW_int : Integrable (fun q : SpatialConfig S × SpatialConfig S =>
      Real.exp (X q.1 q.2) * twoSliceWeight S E q.1 q.2) (μ.prod μ) :=
    Integrable.of_bound ((Real.continuous_exp.comp hX_cont).measurable.mul hW_meas).aestronglyMeasurable
      (Real.exp (β * (Fintype.card S.Edge : ℝ)) * (Bψ ^ 2 * BK / E.r0))
      (Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul (Real.exp_le_exp.mpr (hX_bound q.1 q.2).2) (hW_bound q.1 q.2)
          (abs_nonneg _) (Real.exp_pos _).le)
  have hCfac_nn : 0 ≤ C_fac / E.r0 := div_nonneg (Real.exp_pos _).le E.r0_pos.le
  have hHalf_int : Integrable (fun q : SpatialConfig S × SpatialConfig S =>
      (C_fac / E.r0) * (E.ψ0 q.1 * wilsonTransferKernel S (β / 2) q.1 q.2 * E.ψ0 q.2)) (μ.prod μ) := by
    have hm : Measurable (fun q : SpatialConfig S × SpatialConfig S =>
        (C_fac / E.r0) * (E.ψ0 q.1 * wilsonTransferKernel S (β / 2) q.1 q.2 * E.ψ0 q.2)) :=
      measurable_const.mul (((E.ψ0.measurable'.comp measurable_fst).mul
        (wilsonTransferKernelBM S (β / 2)).measurable').mul (E.ψ0.measurable'.comp measurable_snd))
    refine Integrable.of_bound hm.aestronglyMeasurable ((C_fac / E.r0) * (Bψ ^ 2 * BKh))
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hCfac_nn]
    refine mul_le_mul_of_nonneg_left ?_ hCfac_nn
    have hnn : 0 ≤ E.ψ0 q.1 * wilsonTransferKernel S (β / 2) q.1 q.2 * E.ψ0 q.2 := by
      have := (E.ψ0_pos q.1).le; have := (E.ψ0_pos q.2).le
      unfold wilsonTransferKernel; positivity
    rw [abs_of_nonneg hnn]
    have h1 := (le_abs_self _).trans (hBψ q.1)
    have h2 := (le_abs_self _).trans (hBψ q.2)
    have h3 : wilsonTransferKernel S (β / 2) q.1 q.2 ≤ BKh := (le_abs_self _).trans (hBKh q.1 q.2)
    calc E.ψ0 q.1 * wilsonTransferKernel S (β / 2) q.1 q.2 * E.ψ0 q.2
        = (E.ψ0 q.1 * E.ψ0 q.2) * wilsonTransferKernel S (β / 2) q.1 q.2 := by ring
      _ ≤ (Bψ * Bψ) * BKh := mul_le_mul (mul_le_mul h1 h2 (E.ψ0_pos q.2).le hBψ0) h3
          (by unfold wilsonTransferKernel; positivity) (mul_nonneg hBψ0 hBψ0)
      _ = Bψ ^ 2 * BKh := by ring
  -- Bound `∫ exp(X) * twoSliceWeight ≤ R_val`
  have hExp_le : ∫ q : SpatialConfig S × SpatialConfig S,
      Real.exp (X q.1 q.2) * twoSliceWeight S E q.1 q.2 ∂(μ.prod μ) ≤ R_val := by
    have hpt : ∀ q : SpatialConfig S × SpatialConfig S,
        Real.exp (X q.1 q.2) * twoSliceWeight S E q.1 q.2 ≤
          (C_fac / E.r0) * (E.ψ0 q.1 * wilsonTransferKernel S (β / 2) q.1 q.2 * E.ψ0 q.2) := by
      intro q
      have hk := kernel_mul_exp_half_temporalDefect_le S hβ.le q.1 q.2
      have hψ0 : 0 ≤ E.ψ0 q.1 * E.ψ0 q.2 / E.r0 := by
        have := (E.ψ0_pos q.1).le; have := (E.ψ0_pos q.2).le; have := E.r0_pos.le; positivity
      have hmul := mul_le_mul_of_nonneg_left hk hψ0
      have hL : (E.ψ0 q.1 * E.ψ0 q.2 / E.r0) *
          (wilsonTransferKernel S β q.1 q.2 * Real.exp (X q.1 q.2)) =
          Real.exp (X q.1 q.2) * twoSliceWeight S E q.1 q.2 := by
        unfold twoSliceWeight; ring
      have hR : (E.ψ0 q.1 * E.ψ0 q.2 / E.r0) *
          (C_fac * wilsonTransferKernel S (β / 2) q.1 q.2) =
          (C_fac / E.r0) * (E.ψ0 q.1 * wilsonTransferKernel S (β / 2) q.1 q.2 * E.ψ0 q.2) := by
        ring
      linarith
    have h1 := integral_mono hExpW_int hHalf_int hpt
    have h2 : ∫ q : SpatialConfig S × SpatialConfig S,
        (C_fac / E.r0) * (E.ψ0 q.1 * wilsonTransferKernel S (β / 2) q.1 q.2 * E.ψ0 q.2) ∂(μ.prod μ) =
        (C_fac / E.r0) * l2Inner μ E.ψ0 (transferOp S (β / 2) E.ψ0) := by
      rw [integral_const_mul, integral_prod _ (by
        have hne : C_fac / E.r0 ≠ 0 := (div_pos (Real.exp_pos _) E.r0_pos).ne'
        have h : Integrable (fun q : SpatialConfig S × SpatialConfig S =>
            (C_fac / E.r0)⁻¹ * ((C_fac / E.r0) *
              (E.ψ0 q.1 * wilsonTransferKernel S (β / 2) q.1 q.2 * E.ψ0 q.2))) (μ.prod μ) :=
          hHalf_int.const_mul _
        simpa only [← mul_assoc, inv_mul_cancel₀ hne, one_mul] using h)]
      congr 1
      unfold l2Inner
      refine integral_congr_ae (.of_forall fun U₀ => ?_)
      change ∫ U₁, (E.ψ0 U₀ * wilsonTransferKernel S (β / 2) U₀ U₁ * E.ψ0 U₁) ∂μ =
        E.ψ0 U₀ * ∫ U₁, wilsonTransferKernel S (β / 2) U₀ U₁ * E.ψ0 U₁ ∂μ
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun U₁ => ?_)
      ring
    have h3 : l2Inner μ E.ψ0 (transferOp S (β / 2) E.ψ0) ≤ E_half.r0 := by
      have hcontr := transferOpNorm_l2_contraction E_half E.ψ0
      have hcs := abs_l2Inner_le μ E.ψ0 (transferOpNorm E_half E.ψ0)
      have hnorm : l2Norm μ E.ψ0 = 1 := by
        unfold l2Norm; rw [E.norm_sq_eq_one, Real.sqrt_one]
      have hle1 : l2Inner μ E.ψ0 (transferOpNorm E_half E.ψ0) ≤ 1 := by
        calc l2Inner μ E.ψ0 (transferOpNorm E_half E.ψ0)
            ≤ |l2Inner μ E.ψ0 (transferOpNorm E_half E.ψ0)| := le_abs_self _
          _ ≤ l2Norm μ E.ψ0 * l2Norm μ (transferOpNorm E_half E.ψ0) := hcs
          _ ≤ l2Norm μ E.ψ0 * l2Norm μ E.ψ0 :=
              mul_le_mul_of_nonneg_left hcontr (l2Norm_nonneg _ _)
          _ = 1 := by rw [hnorm, mul_one]
      have heq : l2Inner μ E.ψ0 (transferOpNorm E_half E.ψ0) =
          E_half.r0⁻¹ * l2Inner μ E.ψ0 (transferOp S (β / 2) E.ψ0) := by
        unfold transferOpNorm; exact l2Inner_smul_right μ _ _ _
      rw [heq] at hle1
      have hmul := mul_le_mul_of_nonneg_left hle1 E_half.r0_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ E_half.r0_pos.ne', one_mul, mul_one] at hmul
    calc ∫ q, Real.exp (X q.1 q.2) * twoSliceWeight S E q.1 q.2 ∂(μ.prod μ)
        ≤ (C_fac / E.r0) * l2Inner μ E.ψ0 (transferOp S (β / 2) E.ψ0) := h2 ▸ h1
      _ ≤ (C_fac / E.r0) * E_half.r0 := mul_le_mul_of_nonneg_left h3 hCfac_nn
      _ = R_val := by unfold R_val; ring
  -- Step 2: Elementary Jensen via `t - log R_val ≤ exp(t) / R_val - 1`
  have hJensen_pt : ∀ q : SpatialConfig S × SpatialConfig S,
      (X q.1 q.2 - Real.log R_val) * twoSliceWeight S E q.1 q.2 ≤
        (R_val⁻¹ * Real.exp (X q.1 q.2) - 1) * twoSliceWeight S E q.1 q.2 := by
    intro q
    have hexp := Real.add_one_le_exp (X q.1 q.2 - Real.log R_val)
    rw [Real.exp_sub, Real.exp_log hR_pos, div_eq_inv_mul] at hexp
    exact mul_le_mul_of_nonneg_right (by linarith) (twoSliceWeight_nonneg S E q.1 q.2)
  have hL_int : Integrable (fun q : SpatialConfig S × SpatialConfig S =>
      (X q.1 q.2 - Real.log R_val) * twoSliceWeight S E q.1 q.2) (μ.prod μ) := by
    have hfun : (fun q : SpatialConfig S × SpatialConfig S =>
        (X q.1 q.2 - Real.log R_val) * twoSliceWeight S E q.1 q.2) =
        fun q => X q.1 q.2 * twoSliceWeight S E q.1 q.2 -
          Real.log R_val * twoSliceWeight S E q.1 q.2 := by funext q; ring
    rw [hfun]; exact hXW_int.sub (hW_int.const_mul _)
  have hR_int : Integrable (fun q : SpatialConfig S × SpatialConfig S =>
      (R_val⁻¹ * Real.exp (X q.1 q.2) - 1) * twoSliceWeight S E q.1 q.2) (μ.prod μ) := by
    have hfun : (fun q : SpatialConfig S × SpatialConfig S =>
        (R_val⁻¹ * Real.exp (X q.1 q.2) - 1) * twoSliceWeight S E q.1 q.2) =
        fun q => R_val⁻¹ * (Real.exp (X q.1 q.2) * twoSliceWeight S E q.1 q.2) -
          twoSliceWeight S E q.1 q.2 := by funext q; ring
    rw [hfun]; exact (hExpW_int.const_mul _).sub hW_int
  have hJ := integral_mono hL_int hR_int hJensen_pt
  have hW_one : ∫ q : SpatialConfig S × SpatialConfig S, twoSliceWeight S E q.1 q.2 ∂(μ.prod μ) = 1 := by
    rw [integral_prod _ hW_int]; exact twoSliceWeight_integral_eq_one S E
  have hL_eval : ∫ q : SpatialConfig S × SpatialConfig S,
      (X q.1 q.2 - Real.log R_val) * twoSliceWeight S E q.1 q.2 ∂(μ.prod μ) =
      (β / 2) * twoSliceExpectedTemporalDefect S E - Real.log R_val := by
    have hfun : (fun q : SpatialConfig S × SpatialConfig S =>
        (X q.1 q.2 - Real.log R_val) * twoSliceWeight S E q.1 q.2) =
        fun q => X q.1 q.2 * twoSliceWeight S E q.1 q.2 -
          Real.log R_val * twoSliceWeight S E q.1 q.2 := by funext q; ring
    rw [hfun, integral_sub hXW_int (hW_int.const_mul _), integral_const_mul, hW_one, mul_one]
    congr 1
    rw [integral_prod _ hXW_int]
    unfold twoSliceExpectedTemporalDefect X
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun U₀ => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun U₁ => ?_)
    ring
  have hR_eval : ∫ q : SpatialConfig S × SpatialConfig S,
      (R_val⁻¹ * Real.exp (X q.1 q.2) - 1) * twoSliceWeight S E q.1 q.2 ∂(μ.prod μ) ≤ 0 := by
    have hfun : (fun q : SpatialConfig S × SpatialConfig S =>
        (R_val⁻¹ * Real.exp (X q.1 q.2) - 1) * twoSliceWeight S E q.1 q.2) =
        fun q => R_val⁻¹ * (Real.exp (X q.1 q.2) * twoSliceWeight S E q.1 q.2) -
          twoSliceWeight S E q.1 q.2 := by funext q; ring
    rw [hfun, integral_sub (hExpW_int.const_mul _) hW_int, integral_const_mul, hW_one]
    have hmul := mul_le_mul_of_nonneg_left hExp_le (inv_pos.mpr hR_pos).le
    rw [inv_mul_cancel₀ hR_pos.ne'] at hmul
    linarith
  have hmain : (β / 2) * twoSliceExpectedTemporalDefect S E ≤ Real.log R_val := by
    linarith [hJ]
  have hdiv := mul_le_mul_of_nonneg_left hmain (show 0 ≤ 2 / β by positivity)
  have hcancel : (2 / β) * ((β / 2) * twoSliceExpectedTemporalDefect S E) =
      twoSliceExpectedTemporalDefect S E := by field_simp [hβ.ne']
  linarith

/-! ## 2. Volume-uniform Perron-eigenvalue half-shift bound on `spatialTorus3D L` -/

private theorem r0_pow_le_tempGaugeZ {L n : ℕ} [NeZero L] [NeZero (2 * (2 * n))] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β) :
    E.r0 ^ (2 * (2 * n)) ≤ tempGaugeZ L β n := by
  have hn_pos : 1 ≤ 2 * n := by
    have := NeZero.pos (2 * (2 * n)); omega
  have htr := opK_l2NormSq_pow_le_trace (wilsonSymmKernel L β) hn_pos E.ψ0
  have hop : opK (wilsonSymmKernel L β) E.ψ0 = E.r0 • E.ψ0 := E.eigen
  have hnorm : l2NormSq (sliceHaar (spatialTorus3D L)) (opK (wilsonSymmKernel L β) E.ψ0) = E.r0 ^ 2 := by
    rw [hop]
    unfold l2NormSq
    have h1 : ∫ U, ((E.r0 • E.ψ0) U) ^ 2 ∂(sliceHaar (spatialTorus3D L)) =
        E.r0 ^ 2 * ∫ U, E.ψ0 U ^ 2 ∂(sliceHaar (spatialTorus3D L)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun U => ?_)
      change (E.r0 * E.ψ0 U) ^ 2 = E.r0 ^ 2 * E.ψ0 U ^ 2
      ring
    have h2 : ∫ U, E.ψ0 U ^ 2 ∂(sliceHaar (spatialTorus3D L)) = 1 := E.norm_sq_eq_one
    rw [h1, h2, mul_one]
  rw [hnorm, E.norm_sq_eq_one, one_pow, mul_one, ← pow_mul, mul_comm 2 (2 * n)] at htr
  have heq : ∫ U, iterK (wilsonSymmKernel L β) (2 * (2 * n)) U U ∂(sliceHaar (spatialTorus3D L)) =
      tempGaugeZ L β n := by
    rw [tempGaugeZ_eq_iterKernel_trace β]
    refine integral_congr_ae (.of_forall fun U => ?_)
    exact iterK_wilson_eq_iterKernel β (2 * (2 * n)) (by have := NeZero.pos (2 * (2 * n)); omega) U U
  rw [← heq]
  simpa only [mul_comm (2 * n) 2] using htr

/-- **Volume-uniform Perron-eigenvalue half-shift bound (`spatialTorus3D L`, `1 ≤ β`):**
  `Real.exp ((β / 2) * (6 * L³)) * E_half.r0 / E.r0
     ≤ Real.exp (stationaryDefectEntropyBudget * L³)`. -/
theorem r0_half_shift_ratio_le_exp_entropyBudget {L : ℕ} [NeZero L] {β : ℝ} (hβ : 1 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (E_half : PrincipalEigenpair (spatialTorus3D L) (β / 2)) :
    Real.exp ((β / 2) * (6 * (L : ℝ) ^ 3)) * E_half.r0 / E.r0 ≤
      Real.exp (stationaryDefectEntropyBudget * (L : ℝ) ^ 3) := by
  set X := (Real.exp ((β / 2) * (6 * (L : ℝ) ^ 3)) * E_half.r0 / E.r0) ^ 2
  set Y := (Real.exp (stationaryDefectEntropyBudget * (L : ℝ) ^ 3)) ^ 2
  set C₀ := kernelCMax (spatialTorus3D L) |β| / (E.r0 * E.m_ψ)
  have hX0 : 0 ≤ X := sq_nonneg _
  have hY0 : 0 ≤ Y := sq_nonneg _
  have hC₀ : 0 < C₀ := div_pos (kernelCMax_pos _ _) (mul_pos E.r0_pos E.m_ψ_pos)
  set N := max 1 ⌈(9 / 8 : ℝ) * Real.log β⌉₊
  have htail : ∀ n : ℕ, N ≤ n → X ^ (2 * n) ≤ C₀ * Y ^ (2 * n) := by
    intro n hn
    have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
    have hnlog : ⌈(9 / 8 : ℝ) * Real.log β⌉₊ ≤ n := (le_max_right 1 _).trans hn
    haveI : NeZero (2 * (2 * n)) := ⟨by omega⟩
    have hroot := tempGauge_half_shift_ratio_root_le (L := L) (n := n) hβ hnlog
    have hV_pos : 0 < ((L ^ 3 * n : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (pow_pos (NeZero.pos L) 3) (by omega)
    have hZ_pos : 0 < tempGaugeZ L β n := tempGaugeZ_pos β
    have hZh_pos : 0 < tempGaugeZ L (β / 2) n := tempGaugeZ_pos (β / 2)
    have hbase_pos : 0 < Real.exp ((β / 2) * (6 * ((L ^ 3 * (4 * n) : ℕ) : ℝ))) *
        tempGaugeZ L (β - β / 2) n / tempGaugeZ L β n := by
      rw [show β - β / 2 = β / 2 by ring]; positivity
    -- Raise `hroot` to the power `L^3 * n`
    have hpow_le :
        Real.exp ((β / 2) * (6 * ((L ^ 3 * (4 * n) : ℕ) : ℝ))) *
            tempGaugeZ L (β / 2) n / tempGaugeZ L β n ≤
          Real.exp (4 * stationaryDefectEntropyBudget * ((L ^ 3 * n : ℕ) : ℝ)) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) hroot hV_pos.le
      rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hV_pos.ne', Real.rpow_one,
        ← Real.exp_mul, show β - β / 2 = β / 2 by ring] at h1
      exact h1
    -- Combine with `E_half.r0 ^ (4n) ≤ tempGaugeZ L (β/2) n` and `tempGaugeZ L β n ≤ C₀ * E.r0 ^ (4n)`
    have hlb := r0_pow_le_tempGaugeZ (n := n) E_half
    have hub := tempGaugeZ_le_r0_pow (n := n) E
    have hXpow : X ^ (2 * n) =
        Real.exp ((β / 2) * (6 * ((L ^ 3 * (4 * n) : ℕ) : ℝ))) *
          E_half.r0 ^ (2 * (2 * n)) / E.r0 ^ (2 * (2 * n)) := by
      dsimp only [X]
      rw [← pow_mul, mul_div_assoc, mul_pow, div_pow, ← Real.exp_nat_mul]
      rw [mul_div_assoc]
      congr 1
      · congr 1; push_cast; ring
    have hYpow : Y ^ (2 * n) =
        Real.exp (4 * stationaryDefectEntropyBudget * ((L ^ 3 * n : ℕ) : ℝ)) := by
      dsimp only [Y]
      rw [← pow_mul, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hXpow, hYpow]
    have hstep1 :
        Real.exp ((β / 2) * (6 * ((L ^ 3 * (4 * n) : ℕ) : ℝ))) *
            E_half.r0 ^ (2 * (2 * n)) / E.r0 ^ (2 * (2 * n)) ≤
          C₀ * (Real.exp ((β / 2) * (6 * ((L ^ 3 * (4 * n) : ℕ) : ℝ))) *
            tempGaugeZ L (β / 2) n / tempGaugeZ L β n) := by
      have hEr_pos : 0 < E.r0 ^ (2 * (2 * n)) := pow_pos E.r0_pos _
      rw [div_le_iff₀ hEr_pos, mul_div_assoc',
        show C₀ * (Real.exp ((β / 2) * (6 * ((L ^ 3 * (4 * n) : ℕ) : ℝ))) * tempGaugeZ L (β / 2) n) /
            tempGaugeZ L β n * E.r0 ^ (2 * (2 * n)) =
          (C₀ * (Real.exp ((β / 2) * (6 * ((L ^ 3 * (4 * n) : ℕ) : ℝ))) * tempGaugeZ L (β / 2) n) *
            E.r0 ^ (2 * (2 * n))) / tempGaugeZ L β n by ring,
        le_div_iff₀ hZ_pos]
      have hprod := mul_le_mul hlb hub (by positivity) (by positivity)
      have hexp_nn : 0 ≤ Real.exp ((β / 2) * (6 * ((L ^ 3 * (4 * n) : ℕ) : ℝ))) :=
        (Real.exp_pos _).le
      have hmul := mul_le_mul_of_nonneg_left hprod hexp_nn
      calc Real.exp ((β / 2) * (6 * ((L ^ 3 * (4 * n) : ℕ) : ℝ))) *
              E_half.r0 ^ (2 * (2 * n)) * tempGaugeZ L β n
          = Real.exp ((β / 2) * (6 * ((L ^ 3 * (4 * n) : ℕ) : ℝ))) *
              (E_half.r0 ^ (2 * (2 * n)) * tempGaugeZ L β n) := by ring
        _ ≤ Real.exp ((β / 2) * (6 * ((L ^ 3 * (4 * n) : ℕ) : ℝ))) *
              (tempGaugeZ L (β / 2) n * (C₀ * E.r0 ^ (2 * (2 * n)))) := hmul
        _ = C₀ * (Real.exp ((β / 2) * (6 * ((L ^ 3 * (4 * n) : ℕ) : ℝ))) *
              tempGaugeZ L (β / 2) n) * E.r0 ^ (2 * (2 * n)) := by ring
    exact hstep1.trans (mul_le_mul_of_nonneg_left hpow_le hC₀.le)
  have hXY := le_of_pow_two_mul_le_const_mul_of_tail hX0 hY0 hC₀ N htail
  exact le_of_sq_le_sq hXY (Real.exp_pos _).le

/-! ## 3. Unconditional `O(1 / β)` temporal-defect & single-plaquette Dirichlet bounds -/

/-- **Unconditional `O(1 / β)` total temporal-defect bound on `spatialTorus3D L` (`1 ≤ β`):**
  `twoSliceExpectedTemporalDefect (spatialTorus3D L) E
     ≤ (2 * stationaryDefectEntropyBudget / β) * L³`. -/
theorem twoSliceExpectedTemporalDefect_le_uniform {L : ℕ} [NeZero L] {β : ℝ} (hβ : 1 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) :
    twoSliceExpectedTemporalDefect (spatialTorus3D L) E ≤
      (2 * stationaryDefectEntropyBudget / β) * (L : ℝ) ^ 3 := by
  let E_half := canonicalPrincipalEigenpair (spatialTorus3D L) (β / 2)
  have hβpos : 0 < β := zero_lt_one.trans_le hβ
  have h1 := twoSliceExpectedTemporalDefect_le_log_r0_ratio (spatialTorus3D L) hβpos E E_half
  have hcard : ((Fintype.card (spatialTorus3D L).Plaq : ℝ) +
      (Fintype.card (spatialTorus3D L).Edge : ℝ)) = 6 * (L : ℝ) ^ 3 := by
    rw [spatialTorus3D_plaq_card, spatialTorus3D_edge_card]
    push_cast; ring
  rw [hcard] at h1
  have h2 := r0_half_shift_ratio_le_exp_entropyBudget hβ E E_half
  have hpos : 0 < Real.exp ((β / 2) * (6 * (L : ℝ) ^ 3)) * E_half.r0 / E.r0 := by
    have := E_half.r0_pos; have := E.r0_pos; positivity
  have hlog : Real.log (Real.exp ((β / 2) * (6 * (L : ℝ) ^ 3)) * E_half.r0 / E.r0) ≤
      stationaryDefectEntropyBudget * (L : ℝ) ^ 3 := by
    calc Real.log (Real.exp ((β / 2) * (6 * (L : ℝ) ^ 3)) * E_half.r0 / E.r0)
        ≤ Real.log (Real.exp (stationaryDefectEntropyBudget * (L : ℝ) ^ 3)) :=
          Real.log_le_log hpos h2
      _ = stationaryDefectEntropyBudget * (L : ℝ) ^ 3 := Real.log_exp _
  calc twoSliceExpectedTemporalDefect (spatialTorus3D L) E
      ≤ (2 / β) * Real.log (Real.exp ((β / 2) * (6 * (L : ℝ) ^ 3)) * E_half.r0 / E.r0) := h1
    _ ≤ (2 / β) * (stationaryDefectEntropyBudget * (L : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (2 * stationaryDefectEntropyBudget / β) * (L : ℝ) ^ 3 := by ring

/-- **Unconditional volume-uniform `O(1 / β)` average per-edge temporal defect (`1 ≤ β`):**
  `(1 / |E|) * ∑ e, twoSliceExpectedEdgeTemporalDefect (spatialTorus3D L) E e
     ≤ (2 * stationaryDefectEntropyBudget) / (3 * β)`. -/
theorem avg_twoSliceExpectedEdgeTemporalDefect_le_uniform {L : ℕ} [NeZero L] {β : ℝ} (hβ : 1 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) :
    (∑ e : (spatialTorus3D L).Edge, twoSliceExpectedEdgeTemporalDefect (spatialTorus3D L) E e) /
        (Fintype.card (spatialTorus3D L).Edge : ℝ) ≤
      (2 * stationaryDefectEntropyBudget) / (3 * β) := by
  let S := spatialTorus3D L
  set μ := sliceHaar S
  -- First identify `∑ e, twoSliceExpectedEdgeTemporalDefect S E e = twoSliceExpectedTemporalDefect S E`
  obtain ⟨Bψ, hBψ⟩ := E.ψ0.bounded'
  obtain ⟨BK, hBK⟩ := (wilsonTransferKernelBM S β).bounded'
  have hBψ0 : 0 ≤ Bψ := (abs_nonneg _).trans (hBψ (fun _ => 1))
  have hBK0 : 0 ≤ BK := (abs_nonneg _).trans (hBK (fun _ => 1) (fun _ => 1))
  have hW_bound : ∀ U₀ U₁, |twoSliceWeight S E U₀ U₁| ≤ Bψ ^ 2 * BK / E.r0 := fun U₀ U₁ => by
    rw [abs_of_nonneg (twoSliceWeight_nonneg S E U₀ U₁)]
    unfold twoSliceWeight
    have h1 := (le_abs_self _).trans (hBψ U₀)
    have h2 := (le_abs_self _).trans (hBψ U₁)
    have h3 : wilsonTransferKernel S β U₀ U₁ ≤ BK := (le_abs_self _).trans (hBK U₀ U₁)
    refine div_le_div_of_nonneg_right ?_ E.r0_pos.le
    calc E.ψ0 U₀ * wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁
        = (E.ψ0 U₀ * E.ψ0 U₁) * wilsonTransferKernel S β U₀ U₁ := by ring
      _ ≤ (Bψ * Bψ) * BK := mul_le_mul (mul_le_mul h1 h2 (E.ψ0_pos U₁).le hBψ0) h3
          (by unfold wilsonTransferKernel; positivity) (mul_nonneg hBψ0 hBψ0)
      _ = Bψ ^ 2 * BK := by ring
  have hW_meas : Measurable (fun q : SpatialConfig S × SpatialConfig S =>
      twoSliceWeight S E q.1 q.2) := by
    unfold twoSliceWeight
    exact (((E.ψ0.measurable'.comp measurable_fst).mul
      (wilsonTransferKernelBM S β).measurable').mul
      (E.ψ0.measurable'.comp measurable_snd)).div_const E.r0
  have hEdge_int : ∀ e : S.Edge,
      Integrable (fun q : SpatialConfig S × SpatialConfig S =>
        (1 - halfReTr (q.1 e * (q.2 e)⁻¹)) * twoSliceWeight S E q.1 q.2) (μ.prod μ) := by
    intro e
    have hc : Continuous (fun q : SpatialConfig S × SpatialConfig S =>
        1 - halfReTr (q.1 e * (q.2 e)⁻¹)) :=
      continuous_const.sub (continuous_halfReTr.comp
        (((continuous_apply e).comp continuous_fst).mul
          ((continuous_apply e).comp continuous_snd).inv))
    refine Integrable.of_bound (hc.measurable.mul hW_meas).aestronglyMeasurable
      (2 * (Bψ ^ 2 * BK / E.r0)) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hnn : 0 ≤ 1 - halfReTr (q.1 e * (q.2 e)⁻¹) := by
      linarith [(halfReTr_mem_Icc (q.1 e * (q.2 e)⁻¹)).2]
    have hub : 1 - halfReTr (q.1 e * (q.2 e)⁻¹) ≤ 2 := by
      linarith [(halfReTr_mem_Icc (q.1 e * (q.2 e)⁻¹)).1]
    rw [abs_of_nonneg hnn]
    exact mul_le_mul hub (hW_bound q.1 q.2) (abs_nonneg _) (by norm_num)
  have hsum_eq : ∑ e : S.Edge, twoSliceExpectedEdgeTemporalDefect S E e =
      twoSliceExpectedTemporalDefect S E := by
    have h1 : ∑ e : S.Edge, twoSliceExpectedEdgeTemporalDefect S E e =
        ∫ q : SpatialConfig S × SpatialConfig S,
          ∑ e : S.Edge, (1 - halfReTr (q.1 e * (q.2 e)⁻¹)) * twoSliceWeight S E q.1 q.2 ∂(μ.prod μ) := by
      rw [integral_finsetSum Finset.univ fun e _ => hEdge_int e]
      refine Finset.sum_congr rfl fun e _ => ?_
      unfold twoSliceExpectedEdgeTemporalDefect
      exact (integral_prod _ (hEdge_int e)).symm
    have hsum_int : Integrable (fun q : SpatialConfig S × SpatialConfig S =>
        (∑ e : S.Edge, (1 - halfReTr (q.1 e * (q.2 e)⁻¹))) * twoSliceWeight S E q.1 q.2) (μ.prod μ) := by
      simpa only [Finset.sum_mul] using integrable_finsetSum Finset.univ fun e _ => hEdge_int e
    rw [h1]
    have hfun : (fun q : SpatialConfig S × SpatialConfig S =>
        ∑ e : S.Edge, (1 - halfReTr (q.1 e * (q.2 e)⁻¹)) * twoSliceWeight S E q.1 q.2) =
        fun q => (∑ e : S.Edge, (1 - halfReTr (q.1 e * (q.2 e)⁻¹))) * twoSliceWeight S E q.1 q.2 := by
      funext q; rw [Finset.sum_mul]
    rw [hfun, integral_prod _ hsum_int]
    rfl
  rw [hsum_eq]
  have hcard : (Fintype.card S.Edge : ℝ) = 3 * (L : ℝ) ^ 3 := by
    dsimp [S]; rw [spatialTorus3D_edge_card]; push_cast; ring
  have hL3 : 0 < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) 3
  rw [hcard, div_le_iff₀ (by positivity)]
  have hbd := twoSliceExpectedTemporalDefect_le_uniform hβ E
  have hβpos : 0 < β := zero_lt_one.trans_le hβ
  calc twoSliceExpectedTemporalDefect (spatialTorus3D L) E
      ≤ (2 * stationaryDefectEntropyBudget / β) * (L : ℝ) ^ 3 := hbd
    _ = (2 * stationaryDefectEntropyBudget) / (3 * β) * (3 * (L : ℝ) ^ 3) := by
        field_simp [hβpos.ne']

private theorem spatialTorus3D_p0_inj_td (M : ℕ) [NeZero M] :
    Function.Injective (spatialTorus3D M).p0 := by
  intro ⟨x, d⟩ ⟨y, e⟩ h
  fin_cases d <;> fin_cases e <;> simp [spatialTorus3D] at h <;> exact Prod.ext h rfl

private theorem spatialTorus3D_p1_inj_td (M : ℕ) [NeZero M] :
    Function.Injective (spatialTorus3D M).p1 := by
  intro ⟨⟨x1, x2, x3⟩, d⟩ ⟨⟨y1, y2, y3⟩, e⟩ h
  fin_cases d <;> fin_cases e <;> simp [spatialTorus3D] at h <;>
    rcases h with ⟨rfl, rfl, rfl⟩ <;> rfl

private theorem spatialTorus3D_p2_inj_td (M : ℕ) [NeZero M] :
    Function.Injective (spatialTorus3D M).p2 := by
  intro ⟨⟨x1, x2, x3⟩, d⟩ ⟨⟨y1, y2, y3⟩, e⟩ h
  fin_cases d <;> fin_cases e <;> simp [spatialTorus3D] at h <;>
    rcases h with ⟨rfl, rfl, rfl⟩ <;> rfl

private theorem spatialTorus3D_p3_inj_td (M : ℕ) [NeZero M] :
    Function.Injective (spatialTorus3D M).p3 := by
  intro ⟨x, d⟩ ⟨y, e⟩ h
  fin_cases d <;> fin_cases e <;> simp [spatialTorus3D] at h <;> exact Prod.ext h rfl

private theorem sum_comp_le_of_inj_td {S : SpatialSlice} (f : S.Plaq → S.Edge)
    (hf : Function.Injective f) (g : S.Edge → ℝ) (hg : ∀ e, 0 ≤ g e) :
    ∑ p : S.Plaq, g (f p) ≤ ∑ e : S.Edge, g e := by
  have h1 : ∑ p : S.Plaq, g (f p) = ∑ e ∈ Finset.univ.image f, g e :=
    (Finset.sum_image fun a _ b _ h => hf h).symm
  rw [h1]
  exact Finset.sum_le_univ_sum_of_nonneg hg

/-- **Unconditional, volume-uniform `O(1 / β)` single-plaquette Dirichlet energy bound + `hNonzero`:**
for EVERY `2 ≤ L`, EVERY `1 ≤ β`, and EVERY `E : PrincipalEigenpair (spatialTorus3D L) β`,
there exists a spatial plaquette `p` such that `smearedSinglePlaqVec ≠ 0` AND
  `oneStepDirichletEnergy ≤ (32 * stationaryDefectEntropyBudget) / (3 * β)`
(completely volume-uniform, ZERO `L³` factor, ZERO unpaid hypotheses!). -/
theorem exists_singleBarePlaq_oneStepDirichletEnergy_le_uniform {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {β : ℝ} (hβ : 1 ≤ β) (E : PrincipalEigenpair (spatialTorus3D L) β) :
    ∃ p : (spatialTorus3D L).Plaq,
      smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p ≠ 0 ∧
      oneStepDirichletEnergy (spatialTorus3D L) E
          (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p) ≤
        (32 * stationaryDefectEntropyBudget) / (3 * β) := by
  let S := spatialTorus3D L
  let D : S.Edge → ℝ := twoSliceExpectedEdgeTemporalDefect S E
  have hD_nn : ∀ e : S.Edge, 0 ≤ D e := twoSliceExpectedEdgeTemporalDefect_nonneg S E
  have havg := avg_twoSliceExpectedEdgeTemporalDefect_le_uniform hβ E
  have hcard_eq : (Fintype.card S.Plaq : ℝ) = (Fintype.card S.Edge : ℝ) := by
    dsimp [S]; rw [spatialTorus3D_plaq_card, spatialTorus3D_edge_card]
  have hcard_pos : 0 < (Fintype.card S.Plaq : ℝ) := by
    dsimp [S]; rw [spatialTorus3D_plaq_card]
    exact_mod_cast Nat.mul_pos (by omega) (pow_pos (NeZero.pos L) 3)
  have hsum_plaq :
      ∑ p : S.Plaq, (D (S.p0 p) + D (S.p1 p) + D (S.p2 p) + D (S.p3 p)) ≤
        (Fintype.card S.Plaq : ℝ) * ((8 * stationaryDefectEntropyBudget) / (3 * β)) := by
    have h4 : ∑ p : S.Plaq, (D (S.p0 p) + D (S.p1 p) + D (S.p2 p) + D (S.p3 p)) ≤
        4 * ∑ e : S.Edge, D e := by
      simp only [Finset.sum_add_distrib]
      linarith [sum_comp_le_of_inj_td S.p0 (spatialTorus3D_p0_inj_td L) D hD_nn,
        sum_comp_le_of_inj_td S.p1 (spatialTorus3D_p1_inj_td L) D hD_nn,
        sum_comp_le_of_inj_td S.p2 (spatialTorus3D_p2_inj_td L) D hD_nn,
        sum_comp_le_of_inj_td S.p3 (spatialTorus3D_p3_inj_td L) D hD_nn]
    have hE_le : ∑ e : S.Edge, D e ≤
        (Fintype.card S.Edge : ℝ) * ((2 * stationaryDefectEntropyBudget) / (3 * β)) := by
      have hEpos : 0 < (Fintype.card S.Edge : ℝ) := hcard_eq ▸ hcard_pos
      exact (div_le_iff₀ hEpos).mp havg |>.trans_eq (mul_comm _ _)
    rw [hcard_eq]
    have h8 : 4 * ((Fintype.card S.Edge : ℝ) * ((2 * stationaryDefectEntropyBudget) / (3 * β))) =
        (Fintype.card S.Edge : ℝ) * ((8 * stationaryDefectEntropyBudget) / (3 * β)) := by ring
    linarith
  have hne : (Finset.univ : Finset S.Plaq).Nonempty := by
    exact ⟨((0, 0, 0), ⟨0, by omega⟩), Finset.mem_univ _⟩
  obtain ⟨p, _, hp⟩ : ∃ p ∈ (Finset.univ : Finset S.Plaq),
      D (S.p0 p) + D (S.p1 p) + D (S.p2 p) + D (S.p3 p) ≤
        (8 * stationaryDefectEntropyBudget) / (3 * β) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ _p : S.Plaq, ((8 * stationaryDefectEntropyBudget) / (3 * β)) <
        ∑ p : S.Plaq, (D (S.p0 p) + D (S.p1 p) + D (S.p2 p) + D (S.p3 p)) :=
      Finset.sum_lt_sum_of_nonempty hne fun p hp => hall p hp
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
    linarith
  refine ⟨p, smearedSinglePlaqVec_ne_zero_of_spatialTorus3D hL E le_rfl (by norm_num) 0 p, ?_⟩
  have hdir := singleBarePlaq_oneStepDirichletEnergy_le S (α := 0) E p
  dsimp only [D] at hp
  have h32 : 4 * ((8 * stationaryDefectEntropyBudget) / (3 * β)) =
      (32 * stationaryDefectEntropyBudget) / (3 * β) := by ring
  exact hdir.trans (by linarith)

#print axioms twoSliceExpectedTemporalDefect_le_log_r0_ratio
#print axioms r0_half_shift_ratio_le_exp_entropyBudget
#print axioms twoSliceExpectedTemporalDefect_le_uniform
#print axioms avg_twoSliceExpectedEdgeTemporalDefect_le_uniform
#print axioms exists_singleBarePlaq_oneStepDirichletEnergy_le_uniform

end MathIR.YM.SU2WilsonTemporalDefectBound
