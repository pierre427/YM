/-
  MathIR/YM/SU2PhysicalTransferOperatorTraceBridge.lean
  -----------------------------------------------------
  Physical Operator-Trace Identity for `R ≥ 2` (`seq 3499`, 2026-12-02):
  Hilbert–Schmidt norm, absolutely summable diagonals in every Hilbert basis, basis-independent operator
  trace = cyclic kernel integral, physical gauge-projected subspace compression, and
  `Tr(P_phys T^R) ≤ Tr_full(T^R)` on the canonical temporal-gauge `SU(2)` Wilson
  transfer operator (MathIR toolchain `leanprover/lean4:v4.32.0`, targeted Mathlib imports only,
  zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero warnings,
  standard axioms `[propext, Classical.choice, Quot.sound]` only).

  What IS formally proved (all KERNEL-CHECKED, without assuming any trace identity):

  1. **Separability of `L²(sliceHaar S)` & Countability of Hilbert Bases:**
     - `separableSpace_L2_sliceHaar`: `Lp ℝ 2 (sliceHaar S)` is separable (via
       `ContinuousMap.toLp_denseRange` on compact metrizable `SpatialConfig S`).
     - `countable_of_orthonormal`: every orthonormal family in a separable real inner
       product space is countable.

  2. **General Bounded-Kernel Integral Operators on `L²(μ)` — Hilbert–Schmidt & Trace Class:**
     - `kernelOp`: bounded linear integral operator `Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ` for any
       bounded jointly measurable kernel `K : X × X → ℝ`.
     - `kernelOp_hs_norm_sq` (Hilbert–Schmidt identity, via Tonelli + Parseval):
       for ANY `HilbertBasis ι ℝ (Lp ℝ 2 μ)`, `Summable (fun i => ‖kernelOp K (b i)‖²)` and
       `∑' i, ‖kernelOp K (b i)‖² = ∫ U, (∫ V, (K (U, V))² ∂μ) ∂μ`.
     - `kernelOp_comp_trace_eq_integral` (Trace-class product of two Hilbert–Schmidt
       operators, via Cauchy–Schwarz + polarization + `kernelOp_hs_norm_sq`):
       for ANY two bounded measurable kernels `K₁, K₂` and ANY `HilbertBasis ι ℝ (Lp ℝ 2 μ)`,
       `Summable (fun i => |⟪b i, (kernelOp K₁ ∘L kernelOp K₂) (b i)⟫|)` and
       `∑' i, ⟪b i, (kernelOp K₁ ∘L kernelOp K₂) (b i)⟫ = ∫ U, (∫ V, K₁ (V, U) * K₂ (U, V) ∂μ) ∂μ`.

  3. **Canonical `SU(2)` Transfer Operator `transferOpL2` & Gauge Projector `gaugeProjL2`:**
     - `transferOpL2 S β`, `gaugeProjL2 S : Lp ℝ 2 (sliceHaar S) →L[ℝ] Lp ℝ 2 (sliceHaar S)`,
       agreeing with `CanonicalTransferOperatorVacuum.transferOp` and `gaugeProj` on all
       `BoundedMeasurableObs`.
     - Exact ordering & gauge-inverse check (`physTransferKernel_eq_left`, `physTransferKernel_symm`,
       `gaugeProjL2_comp_transferOpL2_eq_kernelOp`, `transferOpL2_comm_gaugeProjL2`,
       `gaugeProjL2_comp_transferOpL2_pow_eq_all_orders`):
       `P T^R = T^R P = (P T P)^R = (kernelOp physTransferKernel) ∘L T^(R-1)` for all `R ≥ 1`,
       and `g` vs `g⁻¹` at the seam yields the identical symmetric gauge-averaged kernel
       `physTransferKernel S β (U, V) = ∫ g, wilsonTransferKernel S β U (gaugeAct S g V) ∂(gaugeHaar S)`.

  4. **Exact `R ≥ 2` Physical & Full Operator-Trace Identities + Subspace Compression:**
     - `full_transferOp_pow_trace_eq_trivialHolonomy` (`R ≥ 2`, all `β : ℝ`):
       `Summable (fun i => |⟪b i, (transferOpL2 S β ^ R) (b i)⟫|)` and
       `∑' i, ⟪b i, (transferOpL2 S β ^ R) (b i)⟫ = trivialHolonomyCyclicKernelIntegral S β R`.
     - `phys_transferOp_pow_trace_eq_seamGauge` (`R ≥ 2`, all `β : ℝ`):
       `Summable (fun i => |⟪b i, (gaugeProjL2 S ∘L transferOpL2 S β ^ R) (b i)⟫|)` and
       `∑' i, ⟪b i, (gaugeProjL2 S ∘L transferOpL2 S β ^ R) (b i)⟫ = seamGaugeProjectedCyclicKernelIntegral S β R`.
     - `physSubspace_transferOp_pow_trace_eq_seamGauge` (`R ≥ 2`, all `β : ℝ`):
       for ANY `HilbertBasis ι_phys ℝ (physSubspace S)` of the closed gauge-invariant
       subspace `physSubspace S := LinearMap.ker (1 - gaugeProjL2 S)`,
       `∑' i, ⟪b_phys i, (physTransferOpL2 S β ^ R) (b_phys i)⟫ = seamGaugeProjectedCyclicKernelIntegral S β R`.
     - `seamGauge_le_trivialHolonomy_of_nonneg` (`R ≥ 2`, `0 ≤ β`) and
       `seamGauge_le_trivialHolonomy_of_even` (`R = 2 * m`, `m ≥ 1`, all `β : ℝ`):
       trace inequality on the indicated domains
       `seamGaugeProjectedCyclicKernelIntegral S β R ≤ trivialHolonomyCyclicKernelIntegral S β R`.

  classification: derived_lemma (concrete L² Hilbert–Schmidt / trace-class operator-trace
    identification for `R ≥ 2` on canonical `SU(2)` Wilson transfer and gauge projector).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - **R = 1 is explicitly OPEN:** Hilbert–Schmidt product factorization `T^R = T ∘ T^{R-1}`
    requires `R ≥ 2`. The `R = 1` trace-class / Mercer diagonal integral identity for a
    single power `T` or `P_phys T` is NOT proved here.
  - **Temporal-link Haar pushforward (`seq 3491`):** separately owned; this module links
    the Hilbert-space operator trace `Tr(P_phys T^R)` to `seamGaugeProjectedCyclicKernelIntegral`,
    not to the all-links 4D periodic Wilson Haar integral directly.
  - **Spectral / cluster bounds:** the diagonal sum is proved in every Hilbert basis.
    The downstream `SU2PhysicalTransferEigenbasisBridge` identifies the normalized physical
    trace with `Zth E R` for `β ≥ 0` and `R ≥ 2`. The winding-cluster bound, pressure
    identity `f_inf = log λ₀`, and continuum 4D Yang–Mills mass gap remain open.
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2PeriodicTemporalWindingClusterTraceBridge
import MathIR.YM.ResamplingTransferComparator

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal RealInnerProductSpace
open MeasureTheory Filter Topology TopologicalSpace
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.ResamplingTransferComparator
open MathIR.YM.SU2PeriodicTemporalWindingClusterTrace

namespace MathIR.YM.SU2PhysicalTransferOperatorTrace

noncomputable section

-- ============================================================================
-- Section 1: Separability of `L²(sliceHaar S)` & Countable Orthonormal Bases
-- ============================================================================

section SeparabilityAndCountability

/-- Every orthonormal family in a separable real inner product space is countable. -/
theorem countable_of_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SeparableSpace E] {ι : Type*} {v : ι → E} (hv : Orthonormal ℝ v) :
    Countable ι := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  have hpick : ∀ i : ι, ∃ d : D, dist (d : E) (v i) < 1 / 2 := by
    intro i
    have hne : (Metric.ball (v i) (1 / 2) ∩ D).Nonempty :=
      hD_dense.inter_open_nonempty (Metric.ball (v i) (1 / 2)) Metric.isOpen_ball
        ⟨v i, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩
    obtain ⟨x, hxB, hxD⟩ := hne
    exact ⟨⟨x, hxD⟩, Metric.mem_ball.mp hxB⟩
  choose f hf using hpick
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have h1 : dist (f i : E) (v i) < 1 / 2 := hf i
    have h2 : dist (f i : E) (v j) < 1 / 2 := hij ▸ hf j
    have htri : dist (v i) (v j) < 1 := by
      calc dist (v i) (v j)
          ≤ dist (v i) (f i : E) + dist (f i : E) (v j) := dist_triangle _ _ _
        _ = dist (f i : E) (v i) + dist (f i : E) (v j) := by rw [dist_comm]
        _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
        _ = 1 := by norm_num
    have hnorm_lt : ‖v i - v j‖ < 1 := by rwa [dist_eq_norm] at htri
    have hsq : ‖v i - v j‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hne]
      norm_num
    have hsq_lt : ‖v i - v j‖ ^ 2 < 1 := by nlinarith [norm_nonneg (v i - v j)]
    linarith
  haveI : Countable D := hD_count.to_subtype
  exact hinj.countable

/-- `SpatialConfig S` is compact, second-countable, and metrizable, so `Lp ℝ 2 (sliceHaar S)`
is a separable Hilbert space. -/
instance separableSpace_L2_sliceHaar (S : SpatialSlice) :
    SeparableSpace (Lp ℝ 2 (sliceHaar S)) := by
  haveI : SecondCountableTopology (SpatialConfig S) := inferInstance
  haveI : CompactSpace (SpatialConfig S) := inferInstance
  haveI : (sliceHaar S).WeaklyRegular := Measure.Regular.weaklyRegular
  have hdense : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ) :=
    ContinuousMap.toLp_denseRange (E := ℝ) (p := 2) (μ := sliceHaar S) (𝕜 := ℝ) (by norm_num)
  exact hdense.separableSpace (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ).continuous

end SeparabilityAndCountability

-- ============================================================================
-- Section 2: General Bounded-Kernel Integral Operators on `L²(μ)`
--            (Hilbert–Schmidt Norm & Trace-Class Product Identity)
-- ============================================================================

section KernelOperators

variable {X : Type*} [MeasurableSpace X]

/-- Helper: `L²(μ)` slice `V ↦ K (U, V)` of a bounded jointly measurable kernel `K`. -/
def kernelSlice (μ : Measure X) [IsProbabilityMeasure μ]
    (K : X × X → ℝ) (hKm : Measurable K) {M : ℝ} (_hM0 : 0 ≤ M)
    (hKb : ∀ U V, |K (U, V)| ≤ M) (U : X) : Lp ℝ 2 μ :=
  (MemLp.of_bound (hKm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
    (Eventually.of_forall fun V => by
      rw [Real.norm_eq_abs]; exact hKb U V)).toLp (fun V => K (U, V))

lemma kernelSlice_norm_le (μ : Measure X) [IsProbabilityMeasure μ]
    (K : X × X → ℝ) (hKm : Measurable K) {M : ℝ} (hM0 : 0 ≤ M)
    (hKb : ∀ U V, |K (U, V)| ≤ M) (U : X) :
    ‖kernelSlice μ K hKm hM0 hKb U‖ ≤ M := by
  have hmem : MemLp (fun V => K (U, V)) 2 μ :=
    MemLp.of_bound (hKm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
      (Eventually.of_forall fun V => by rw [Real.norm_eq_abs]; exact hKb U V)
  have hsq : ‖kernelSlice μ K hKm hM0 hKb U‖ ^ 2 ≤ M ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr : ∫ V, ⟪(kernelSlice μ K hKm hM0 hKb U : X → ℝ) V,
        (kernelSlice μ K hKm hM0 hKb U : X → ℝ) V⟫ ∂μ =
        ∫ V, (K (U, V)) ^ 2 ∂μ := by
      unfold kernelSlice
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hmem] with V hV
      rw [hV, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [hcongr]
    have hint : Integrable (fun V => (K (U, V)) ^ 2) μ :=
      Integrable.of_bound
        ((hKm.comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
        (M ^ 2) (Eventually.of_forall fun V => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [hKb U V, abs_nonneg (K (U, V)), sq_abs (K (U, V))])
    calc ∫ V, (K (U, V)) ^ 2 ∂μ
        ≤ ∫ _V, M ^ 2 ∂μ := integral_mono hint (integrable_const _) fun V => by
          nlinarith [hKb U V, abs_nonneg (K (U, V)), sq_abs (K (U, V))]
      _ = M ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  nlinarith [norm_nonneg (kernelSlice μ K hKm hM0 hKb U)]

lemma kernelSlice_norm_sq (μ : Measure X) [IsProbabilityMeasure μ]
    (K : X × X → ℝ) (hKm : Measurable K) {M : ℝ} (hM0 : 0 ≤ M)
    (hKb : ∀ U V, |K (U, V)| ≤ M) (U : X) :
    ‖kernelSlice μ K hKm hM0 hKb U‖ ^ 2 = ∫ V, (K (U, V)) ^ 2 ∂μ := by
  have hmem : MemLp (fun V => K (U, V)) 2 μ :=
    MemLp.of_bound (hKm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
      (Eventually.of_forall fun V => by rw [Real.norm_eq_abs]; exact hKb U V)
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  unfold kernelSlice
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hmem] with V hV
  rw [hV, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

lemma inner_kernelSlice_eq_integral (μ : Measure X) [IsProbabilityMeasure μ]
    (K : X × X → ℝ) (hKm : Measurable K) {M : ℝ} (hM0 : 0 ≤ M)
    (hKb : ∀ U V, |K (U, V)| ≤ M) (U : X) (f : Lp ℝ 2 μ) :
    ⟪kernelSlice μ K hKm hM0 hKb U, f⟫ = ∫ V, K (U, V) * (f : X → ℝ) V ∂μ := by
  have hmem : MemLp (fun V => K (U, V)) 2 μ :=
    MemLp.of_bound (hKm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
      (Eventually.of_forall fun V => by rw [Real.norm_eq_abs]; exact hKb U V)
  rw [L2.inner_def]
  unfold kernelSlice
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hmem] with V hV
  rw [hV]; change (f : X → ℝ) V * K (U, V) = K (U, V) * (f : X → ℝ) V; ring

lemma memLp_inner_kernelSlice (μ : Measure X) [IsProbabilityMeasure μ]
    (K : X × X → ℝ) (hKm : Measurable K) {M : ℝ} (hM0 : 0 ≤ M)
    (hKb : ∀ U V, |K (U, V)| ≤ M) (f : Lp ℝ 2 μ) :
    MemLp (fun U => ⟪kernelSlice μ K hKm hM0 hKb U, f⟫) 2 μ := by
  have hf_aem : AEStronglyMeasurable (f : X → ℝ) μ := Lp.aestronglyMeasurable f
  set f' : X → ℝ := hf_aem.mk (f : X → ℝ)
  have hf'_sm : StronglyMeasurable f' := hf_aem.stronglyMeasurable_mk
  have hf'_ae : (f : X → ℝ) =ᵐ[μ] f' := hf_aem.ae_eq_mk
  have hprod_sm : StronglyMeasurable (fun p : X × X => K p * f' p.2) :=
    hKm.stronglyMeasurable.mul (hf'_sm.comp_measurable measurable_snd)
  have hint_sm : StronglyMeasurable (fun U => ∫ V, K (U, V) * f' V ∂μ) :=
    hprod_sm.integral_prod_right'
  have heq : (fun U => ⟪kernelSlice μ K hKm hM0 hKb U, f⟫) =
      fun U => ∫ V, K (U, V) * f' V ∂μ := by
    funext U
    rw [inner_kernelSlice_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hf'_ae] with V hV
    rw [hV]
  rw [heq]
  refine MemLp.of_bound hint_sm.aestronglyMeasurable (M * ‖f‖) (Eventually.of_forall fun U => ?_)
  have heqU : ∫ V, K (U, V) * f' V ∂μ = ⟪kernelSlice μ K hKm hM0 hKb U, f⟫ := (congrFun heq U).symm
  rw [heqU, Real.norm_eq_abs]
  calc |⟪kernelSlice μ K hKm hM0 hKb U, f⟫|
      ≤ ‖kernelSlice μ K hKm hM0 hKb U‖ * ‖f‖ := abs_real_inner_le_norm _ _
    _ ≤ M * ‖f‖ := mul_le_mul_of_nonneg_right (kernelSlice_norm_le μ K hKm hM0 hKb U) (norm_nonneg f)

/-- Bounded linear integral operator `T_K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ` associated with a
bounded jointly measurable kernel `K : X × X → ℝ`. -/
def kernelOp (μ : Measure X) [IsProbabilityMeasure μ]
    (K : X × X → ℝ) (hKm : Measurable K) {M : ℝ} (hM0 : 0 ≤ M)
    (hKb : ∀ U V, |K (U, V)| ≤ M) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_inner_kernelSlice μ K hKm hM0 hKb f).toLp
        (fun U => ⟪kernelSlice μ K hKm hM0 hKb U, f⟫)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_inner_kernelSlice μ K hKm hM0 hKb (f + g)),
          Lp.coeFn_add ((memLp_inner_kernelSlice μ K hKm hM0 hKb f).toLp _)
            ((memLp_inner_kernelSlice μ K hKm hM0 hKb g).toLp _),
          MemLp.coeFn_toLp (memLp_inner_kernelSlice μ K hKm hM0 hKb f),
          MemLp.coeFn_toLp (memLp_inner_kernelSlice μ K hKm hM0 hKb g)] with U hfg hadd hf hg
        rw [hfg, hadd, Pi.add_apply, hf, hg, inner_add_right]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_inner_kernelSlice μ K hKm hM0 hKb (c • f)),
          Lp.coeFn_smul c ((memLp_inner_kernelSlice μ K hKm hM0 hKb f).toLp _),
          MemLp.coeFn_toLp (memLp_inner_kernelSlice μ K hKm hM0 hKb f)] with U hcf hsm hf
        rw [hcf, RingHom.id_apply, hsm, Pi.smul_apply, hf, inner_smul_right, smul_eq_mul] }
    M
    (fun f => by
      have hmem := memLp_inner_kernelSlice μ K hKm hM0 hKb f
      have hsq : ‖hmem.toLp (fun U => ⟪kernelSlice μ K hKm hM0 hKb U, f⟫)‖ ^ 2 ≤
          (M * ‖f‖) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hcongr : ∫ U, ⟪(hmem.toLp _ : X → ℝ) U, (hmem.toLp _ : X → ℝ) U⟫ ∂μ =
            ∫ U, (⟪kernelSlice μ K hKm hM0 hKb U, f⟫) ^ 2 ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp hmem] with U hU
          rw [hU, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        rw [hcongr]
        have hbd : ∀ U, (⟪kernelSlice μ K hKm hM0 hKb U, f⟫) ^ 2 ≤ (M * ‖f‖) ^ 2 := by
          intro U
          have h1 : |⟪kernelSlice μ K hKm hM0 hKb U, f⟫| ≤ M * ‖f‖ :=
            (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (kernelSlice_norm_le μ K hKm hM0 hKb U) (norm_nonneg f))
          nlinarith [abs_nonneg (⟪kernelSlice μ K hKm hM0 hKb U, f⟫),
            sq_abs (⟪kernelSlice μ K hKm hM0 hKb U, f⟫), mul_nonneg hM0 (norm_nonneg f)]
        have hint : Integrable (fun U => (⟪kernelSlice μ K hKm hM0 hKb U, f⟫) ^ 2) μ :=
          hmem.integrable_sq
        calc ∫ U, (⟪kernelSlice μ K hKm hM0 hKb U, f⟫) ^ 2 ∂μ
            ≤ ∫ _U, (M * ‖f‖) ^ 2 ∂μ := integral_mono hint (integrable_const _) hbd
          _ = (M * ‖f‖) ^ 2 := by rw [integral_const, probReal_univ, one_smul]
      change ‖hmem.toLp (fun U => ⟪kernelSlice μ K hKm hM0 hKb U, f⟫)‖ ≤ M * ‖f‖
      nlinarith [norm_nonneg (hmem.toLp (fun U => ⟪kernelSlice μ K hKm hM0 hKb U, f⟫)),
        mul_nonneg hM0 (norm_nonneg f)])

lemma kernelOp_coeFn_ae (μ : Measure X) [IsProbabilityMeasure μ]
    (K : X × X → ℝ) (hKm : Measurable K) {M : ℝ} (hM0 : 0 ≤ M)
    (hKb : ∀ U V, |K (U, V)| ≤ M) (f : Lp ℝ 2 μ) :
    ∀ᵐ U ∂μ, (kernelOp μ K hKm hM0 hKb f : X → ℝ) U = ⟪kernelSlice μ K hKm hM0 hKb U, f⟫ :=
  MemLp.coeFn_toLp (memLp_inner_kernelSlice μ K hKm hM0 hKb f)

lemma kernelOp_norm_sq_eq (μ : Measure X) [IsProbabilityMeasure μ]
    (K : X × X → ℝ) (hKm : Measurable K) {M : ℝ} (hM0 : 0 ≤ M)
    (hKb : ∀ U V, |K (U, V)| ≤ M) (f : Lp ℝ 2 μ) :
    ‖kernelOp μ K hKm hM0 hKb f‖ ^ 2 = ∫ U, (⟪kernelSlice μ K hKm hM0 hKb U, f⟫) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [kernelOp_coeFn_ae μ K hKm hM0 hKb f] with U hU
  rw [hU, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- **Adjoint identity for bounded-kernel integral operators:**
`⟪kernelOp K f, g⟫ = ⟪f, kernelOp K_swap g⟫` where `K_swap (U, V) = K (V, U)`. -/
theorem kernelOp_inner_eq_swap (μ : Measure X) [IsProbabilityMeasure μ]
    (K : X × X → ℝ) (hKm : Measurable K) {M : ℝ} (hM0 : 0 ≤ M)
    (hKb : ∀ U V, |K (U, V)| ≤ M) (f g : Lp ℝ 2 μ) :
    ⟪kernelOp μ K hKm hM0 hKb f, g⟫ =
      ⟪f, kernelOp μ (fun p => K (p.2, p.1)) (hKm.comp measurable_swap) hM0
        (fun U V => hKb V U) g⟫ := by
  have hf_aem : AEStronglyMeasurable (f : X → ℝ) μ := Lp.aestronglyMeasurable f
  have hg_aem : AEStronglyMeasurable (g : X → ℝ) μ := Lp.aestronglyMeasurable g
  set f' : X → ℝ := hf_aem.mk (f : X → ℝ)
  set g' : X → ℝ := hg_aem.mk (g : X → ℝ)
  have hf'_ae : (f : X → ℝ) =ᵐ[μ] f' := hf_aem.ae_eq_mk
  have hg'_ae : (g : X → ℝ) =ᵐ[μ] g' := hg_aem.ae_eq_mk
  have hf'_int : Integrable (fun V => |f' V|) μ := by
    have h1 : MemLp f' 2 μ := (Lp.memLp f).ae_eq hf'_ae
    exact (h1.integrable one_le_two).norm
  have hg'_int : Integrable (fun U => |g' U|) μ := by
    have h1 : MemLp g' 2 μ := (Lp.memLp g).ae_eq hg'_ae
    exact (h1.integrable one_le_two).norm
  have hprod_int : Integrable (fun p : X × X => g' p.1 * (K p * f' p.2)) (μ.prod μ) := by
    have hsm : StronglyMeasurable (fun p : X × X => g' p.1 * (K p * f' p.2)) :=
      (hg_aem.stronglyMeasurable_mk.comp_measurable measurable_fst).mul
        (hKm.stronglyMeasurable.mul (hf_aem.stronglyMeasurable_mk.comp_measurable measurable_snd))
    have hdom : Integrable (fun p : X × X => M * (|g' p.1| * |f' p.2|)) (μ.prod μ) :=
      (hg'_int.mul_prod hf'_int).const_mul M
    refine hdom.mono' hsm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |K p| ≤ M := hKb p.1 p.2
    have h2 : 0 ≤ |g' p.1| * |f' p.2| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    calc |g' p.1| * (|K p| * |f' p.2|) = |K p| * (|g' p.1| * |f' p.2|) := by ring
      _ ≤ M * (|g' p.1| * |f' p.2|) := mul_le_mul_of_nonneg_right h1 h2
  rw [L2.inner_def, L2.inner_def]
  have hL : ∫ U, ⟪(kernelOp μ K hKm hM0 hKb f : X → ℝ) U, (g : X → ℝ) U⟫ ∂μ =
      ∫ U, (∫ V, g' U * (K (U, V) * f' V) ∂μ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [kernelOp_coeFn_ae μ K hKm hM0 hKb f, hg'_ae] with U hU hgU
    rw [hU, hgU]; change g' U * ⟪kernelSlice μ K hKm hM0 hKb U, f⟫ = _; rw [inner_kernelSlice_eq_integral, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hf'_ae] with V hfV
    rw [hfV]
  have hR : ∫ V, ⟪(f : X → ℝ) V,
        (kernelOp μ (fun p => K (p.2, p.1)) (hKm.comp measurable_swap) hM0
          (fun U V => hKb V U) g : X → ℝ) V⟫ ∂μ =
      ∫ V, (∫ U, g' U * (K (U, V) * f' V) ∂μ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hf'_ae, kernelOp_coeFn_ae μ (fun p => K (p.2, p.1))
      (hKm.comp measurable_swap) hM0 (fun U V => hKb V U) g] with V hfV hV
    rw [hfV, hV]; change ⟪kernelSlice μ (fun p => K (p.2, p.1)) (hKm.comp measurable_swap) hM0 (fun U V => hKb V U) V, g⟫ * f' V = _; rw [inner_kernelSlice_eq_integral, ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [hg'_ae] with U hgU
    rw [hgU]; ring
  rw [hL, hR, integral_integral_swap hprod_int]

/-- **Kernel addition:** `kernelOp (K₁ + K₂) = kernelOp K₁ + kernelOp K₂`. -/
lemma kernelOp_add (μ : Measure X) [IsProbabilityMeasure μ]
    (K₁ K₂ : X × X → ℝ) (hK₁m : Measurable K₁) (hK₂m : Measurable K₂)
    {M₁ M₂ : ℝ} (hM₁0 : 0 ≤ M₁) (hM₂0 : 0 ≤ M₂)
    (hK₁b : ∀ U V, |K₁ (U, V)| ≤ M₁) (hK₂b : ∀ U V, |K₂ (U, V)| ≤ M₂) :
    kernelOp μ (fun p => K₁ p + K₂ p) (hK₁m.add hK₂m) (add_nonneg hM₁0 hM₂0)
      (fun U V => (abs_add_le _ _).trans (add_le_add (hK₁b U V) (hK₂b U V))) =
      kernelOp μ K₁ hK₁m hM₁0 hK₁b + kernelOp μ K₂ hK₂m hM₂0 hK₂b := by
  ext1 f
  apply Lp.ext
  filter_upwards [kernelOp_coeFn_ae μ (fun p => K₁ p + K₂ p) (hK₁m.add hK₂m)
      (add_nonneg hM₁0 hM₂0)
      (fun U V => (abs_add_le _ _).trans (add_le_add (hK₁b U V) (hK₂b U V))) f,
    Lp.coeFn_add (kernelOp μ K₁ hK₁m hM₁0 hK₁b f) (kernelOp μ K₂ hK₂m hM₂0 hK₂b f),
    kernelOp_coeFn_ae μ K₁ hK₁m hM₁0 hK₁b f,
    kernelOp_coeFn_ae μ K₂ hK₂m hM₂0 hK₂b f] with U h12 hadd h1 h2
  rw [add_apply, h12, hadd, Pi.add_apply, h1, h2,
    inner_kernelSlice_eq_integral, inner_kernelSlice_eq_integral, inner_kernelSlice_eq_integral]
  have hf_int : Integrable (fun V => |(f : X → ℝ) V|) μ :=
    ((Lp.memLp f).integrable one_le_two).norm
  have hint1 : Integrable (fun V => K₁ (U, V) * (f : X → ℝ) V) μ :=
    (hf_int.const_mul M₁).mono'
      ((hK₁m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f))
      (Eventually.of_forall fun V => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hK₁b U V) (abs_nonneg _))
  have hint2 : Integrable (fun V => K₂ (U, V) * (f : X → ℝ) V) μ :=
    (hf_int.const_mul M₂).mono'
      ((hK₂m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f))
      (Eventually.of_forall fun V => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hK₂b U V) (abs_nonneg _))
  have heq : (fun V => (K₁ (U, V) + K₂ (U, V)) * (f : X → ℝ) V) =
      fun V => K₁ (U, V) * (f : X → ℝ) V + K₂ (U, V) * (f : X → ℝ) V := by
    funext V; ring
  rw [heq, integral_add hint1 hint2]

/-- **Kernel subtraction:** `kernelOp (K₁ - K₂) = kernelOp K₁ - kernelOp K₂`. -/
lemma kernelOp_sub (μ : Measure X) [IsProbabilityMeasure μ]
    (K₁ K₂ : X × X → ℝ) (hK₁m : Measurable K₁) (hK₂m : Measurable K₂)
    {M₁ M₂ : ℝ} (hM₁0 : 0 ≤ M₁) (hM₂0 : 0 ≤ M₂)
    (hK₁b : ∀ U V, |K₁ (U, V)| ≤ M₁) (hK₂b : ∀ U V, |K₂ (U, V)| ≤ M₂) :
    kernelOp μ (fun p => K₁ p - K₂ p) (hK₁m.sub hK₂m) (add_nonneg hM₁0 hM₂0)
      (fun U V => (abs_sub _ _).trans (add_le_add (hK₁b U V) (hK₂b U V))) =
      kernelOp μ K₁ hK₁m hM₁0 hK₁b - kernelOp μ K₂ hK₂m hM₂0 hK₂b := by
  ext1 f
  apply Lp.ext
  filter_upwards [kernelOp_coeFn_ae μ (fun p => K₁ p - K₂ p) (hK₁m.sub hK₂m)
      (add_nonneg hM₁0 hM₂0)
      (fun U V => (abs_sub _ _).trans (add_le_add (hK₁b U V) (hK₂b U V))) f,
    Lp.coeFn_sub (kernelOp μ K₁ hK₁m hM₁0 hK₁b f) (kernelOp μ K₂ hK₂m hM₂0 hK₂b f),
    kernelOp_coeFn_ae μ K₁ hK₁m hM₁0 hK₁b f,
    kernelOp_coeFn_ae μ K₂ hK₂m hM₂0 hK₂b f] with U h12 hsub h1 h2
  rw [sub_apply, h12, hsub, Pi.sub_apply, h1, h2,
    inner_kernelSlice_eq_integral, inner_kernelSlice_eq_integral, inner_kernelSlice_eq_integral]
  have hf_int : Integrable (fun V => |(f : X → ℝ) V|) μ :=
    ((Lp.memLp f).integrable one_le_two).norm
  have hint1 : Integrable (fun V => K₁ (U, V) * (f : X → ℝ) V) μ :=
    (hf_int.const_mul M₁).mono'
      ((hK₁m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f))
      (Eventually.of_forall fun V => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hK₁b U V) (abs_nonneg _))
  have hint2 : Integrable (fun V => K₂ (U, V) * (f : X → ℝ) V) μ :=
    (hf_int.const_mul M₂).mono'
      ((hK₂m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f))
      (Eventually.of_forall fun V => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hK₂b U V) (abs_nonneg _))
  have heq : (fun V => (K₁ (U, V) - K₂ (U, V)) * (f : X → ℝ) V) =
      fun V => K₁ (U, V) * (f : X → ℝ) V - K₂ (U, V) * (f : X → ℝ) V := by
    funext V; ring
  rw [heq, integral_sub hint1 hint2]

/-- **Exact Hilbert–Schmidt Norm Identity (via Tonelli + Parseval):**
For any bounded measurable kernel `K` on a probability space `(X, μ)` with separable `L²(μ)`
and ANY Hilbert basis `b : HilbertBasis ι ℝ (Lp ℝ 2 μ)`:
1. `Summable (fun i => ‖kernelOp K (b i)‖ ^ 2)`,
2. `∑' i, ‖kernelOp K (b i)‖ ^ 2 = ∫ U, (∫ V, (K (U, V)) ^ 2 ∂μ) ∂μ`. -/
theorem kernelOp_hs_norm_sq (μ : Measure X) [IsProbabilityMeasure μ]
    [SeparableSpace (Lp ℝ 2 μ)]
    (K : X × X → ℝ) (hKm : Measurable K) {M : ℝ} (hM0 : 0 ≤ M)
    (hKb : ∀ U V, |K (U, V)| ≤ M)
    {ι : Type*} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) :
    Summable (fun i => ‖kernelOp μ K hKm hM0 hKb (b i)‖ ^ 2) ∧
      ∑' i, ‖kernelOp μ K hKm hM0 hKb (b i)‖ ^ 2 =
        ∫ U, (∫ V, (K (U, V)) ^ 2 ∂μ) ∂μ := by
  haveI : Countable ι := countable_of_orthonormal b.orthonormal
  -- Pointwise Parseval on `kernelSlice U`: `∑' i, ⟪kernelSlice U, b i⟫² = ‖kernelSlice U‖²`
  have hparseval : ∀ U : X,
      HasSum (fun i => (⟪kernelSlice μ K hKm hM0 hKb U, b i⟫) ^ 2)
        (∫ V, (K (U, V)) ^ 2 ∂μ) := by
    intro U
    set kU := kernelSlice μ K hKm hM0 hKb U
    have hhs : HasSum (fun i => ⟪(b.repr kU) i, (b.repr kU) i⟫) ⟪b.repr kU, b.repr kU⟫ :=
      lp.hasSum_inner (b.repr kU) (b.repr kU)
    have hnorm : ⟪b.repr kU, b.repr kU⟫ = ∫ V, (K (U, V)) ^ 2 ∂μ := by
      rw [LinearIsometryEquiv.inner_map_map, real_inner_self_eq_norm_sq, kernelSlice_norm_sq]
    rw [hnorm] at hhs
    refine hhs.congr_fun fun i => ?_
    rw [RCLike.inner_apply, conj_trivial, ← sq, b.repr_apply_apply, real_inner_comm]
  -- Measurability of `U ↦ ENNReal.ofReal (⟪kernelSlice U, b i⟫²)`
  have hterm_meas : ∀ i : ι,
      AEMeasurable (fun U => ENNReal.ofReal ((⟪kernelSlice μ K hKm hM0 hKb U, b i⟫) ^ 2)) μ := by
    intro i
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      ((memLp_inner_kernelSlice μ K hKm hM0 hKb (b i)).aestronglyMeasurable.aemeasurable.pow_const 2)
  -- Each `ENNReal.ofReal ‖T_K (b i)‖² = ∫⁻ U, ENNReal.ofReal (⟪k_U, b i⟫²) ∂μ`
  have hlint_i : ∀ i : ι,
      ENNReal.ofReal (‖kernelOp μ K hKm hM0 hKb (b i)‖ ^ 2) =
        ∫⁻ U, ENNReal.ofReal ((⟪kernelSlice μ K hKm hM0 hKb U, b i⟫) ^ 2) ∂μ := by
    intro i
    rw [kernelOp_norm_sq_eq]
    have hint : Integrable (fun U => (⟪kernelSlice μ K hKm hM0 hKb U, b i⟫) ^ 2) μ :=
      (memLp_inner_kernelSlice μ K hKm hM0 hKb (b i)).integrable_sq
    exact (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun U => sq_nonneg _))
  -- Tonelli: swap `∑' i` and `∫⁻ U`
  have htonelli :
      ∑' i, ENNReal.ofReal (‖kernelOp μ K hKm hM0 hKb (b i)‖ ^ 2) =
        ∫⁻ U, ENNReal.ofReal (∫ V, (K (U, V)) ^ 2 ∂μ) ∂μ := by
    simp_rw [hlint_i]
    rw [← lintegral_tsum hterm_meas]
    refine lintegral_congr fun U => ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) (hparseval U).summable,
      (hparseval U).tsum_eq]
  -- Integrability of `U ↦ ∫ V, (K (U, V))² ∂μ`
  have houter_int : Integrable (fun U => ∫ V, (K (U, V)) ^ 2 ∂μ) μ := by
    have hsm : StronglyMeasurable (fun U => ∫ V, (K (U, V)) ^ 2 ∂μ) :=
      (hKm.pow_const 2).stronglyMeasurable.integral_prod_right'
    refine Integrable.of_bound hsm.aestronglyMeasurable (M ^ 2) (Eventually.of_forall fun U => ?_)
    have hnn : 0 ≤ ∫ V, (K (U, V)) ^ 2 ∂μ := integral_nonneg fun V => sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hintV : Integrable (fun V => (K (U, V)) ^ 2) μ :=
      Integrable.of_bound
        ((hKm.comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
        (M ^ 2) (Eventually.of_forall fun V => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [hKb U V, abs_nonneg (K (U, V)), sq_abs (K (U, V))])
    calc ∫ V, (K (U, V)) ^ 2 ∂μ
        ≤ ∫ _V, M ^ 2 ∂μ := integral_mono hintV (integrable_const _) fun V => by
          nlinarith [hKb U V, abs_nonneg (K (U, V)), sq_abs (K (U, V))]
      _ = M ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have houter_eq : ∫⁻ U, ENNReal.ofReal (∫ V, (K (U, V)) ^ 2 ∂μ) ∂μ =
      ENNReal.ofReal (∫ U, (∫ V, (K (U, V)) ^ 2 ∂μ) ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal houter_int
      (Eventually.of_forall fun U => integral_nonneg fun V => sq_nonneg _)).symm
  rw [houter_eq] at htonelli
  have hne_top : ∑' i, ENNReal.ofReal (‖kernelOp μ K hKm hM0 hKb (b i)‖ ^ 2) ≠ ⊤ := by
    rw [htonelli]; exact ENNReal.ofReal_ne_top
  have hsumm : Summable (fun i => ‖kernelOp μ K hKm hM0 hKb (b i)‖ ^ 2) := by
    let g : ι → ℝ≥0 := fun i => ⟨‖kernelOp μ K hKm hM0 hKb (b i)‖ ^ 2, sq_nonneg _⟩
    have hcoe : (fun i => ENNReal.ofReal (‖kernelOp μ K hKm hM0 hKb (b i)‖ ^ 2)) =
        fun i => (g i : ℝ≥0∞) :=
      funext fun i => ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)
    rw [hcoe] at hne_top
    exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne_top)
  refine ⟨hsumm, ?_⟩
  have hofReal : ENNReal.ofReal (∑' i, ‖kernelOp μ K hKm hM0 hKb (b i)‖ ^ 2) =
      ENNReal.ofReal (∫ U, (∫ V, (K (U, V)) ^ 2 ∂μ) ∂μ) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hsumm, htonelli]
  have hnn1 : 0 ≤ ∑' i, ‖kernelOp μ K hKm hM0 hKb (b i)‖ ^ 2 := tsum_nonneg fun i => sq_nonneg _
  have hnn2 : 0 ≤ ∫ U, (∫ V, (K (U, V)) ^ 2 ∂μ) ∂μ :=
    integral_nonneg fun U => integral_nonneg fun V => sq_nonneg _
  exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp hofReal

/-- **Trace-Class Absolute Summability & Exact Two-Kernel Operator-Trace Identity:**
For ANY two bounded jointly measurable kernels `K₁, K₂` on `(X, μ)` with separable `L²(μ)`
and ANY Hilbert basis `b : HilbertBasis ι ℝ (Lp ℝ 2 μ)`:
1. `Summable (fun i => |⟪b i, (kernelOp K₁ ∘L kernelOp K₂) (b i)⟫|)` (trace-class),
2. `∑' i, ⟪b i, (kernelOp K₁ ∘L kernelOp K₂) (b i)⟫ = ∫ U, (∫ V, K₁ (V, U) * K₂ (U, V) ∂μ) ∂μ`.

In particular, the operator trace is basis-independent and requires no assumed trace premise. -/
theorem kernelOp_comp_trace_eq_integral (μ : Measure X) [IsProbabilityMeasure μ]
    [SeparableSpace (Lp ℝ 2 μ)]
    (K₁ K₂ : X × X → ℝ) (hK₁m : Measurable K₁) (hK₂m : Measurable K₂)
    {M₁ M₂ : ℝ} (hM₁0 : 0 ≤ M₁) (hM₂0 : 0 ≤ M₂)
    (hK₁b : ∀ U V, |K₁ (U, V)| ≤ M₁) (hK₂b : ∀ U V, |K₂ (U, V)| ≤ M₂)
    {ι : Type*} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) :
    Summable (fun i => |⟪b i, (kernelOp μ K₁ hK₁m hM₁0 hK₁b ∘L
        kernelOp μ K₂ hK₂m hM₂0 hK₂b) (b i)⟫|) ∧
      ∑' i, ⟪b i, (kernelOp μ K₁ hK₁m hM₁0 hK₁b ∘L
          kernelOp μ K₂ hK₂m hM₂0 hK₂b) (b i)⟫ =
        ∫ U, (∫ V, K₁ (V, U) * K₂ (U, V) ∂μ) ∂μ := by
  set K₁s : X × X → ℝ := fun p => K₁ (p.2, p.1)
  have hK₁sm : Measurable K₁s := hK₁m.comp measurable_swap
  have hK₁sb : ∀ U V, |K₁s (U, V)| ≤ M₁ := fun U V => hK₁b V U
  set A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := kernelOp μ K₁s hK₁sm hM₁0 hK₁sb
  set B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := kernelOp μ K₂ hK₂m hM₂0 hK₂b
  have hpair : ∀ i : ι,
      ⟪b i, (kernelOp μ K₁ hK₁m hM₁0 hK₁b ∘L B) (b i)⟫ = ⟪A (b i), B (b i)⟫ := by
    intro i
    change ⟪b i, kernelOp μ K₁ hK₁m hM₁0 hK₁b (B (b i))⟫ = _
    rw [real_inner_comm, kernelOp_inner_eq_swap μ K₁ hK₁m hM₁0 hK₁b (B (b i)) (b i),
      real_inner_comm]
  have hA_hs := (kernelOp_hs_norm_sq μ K₁s hK₁sm hM₁0 hK₁sb b).1
  have hB_hs := (kernelOp_hs_norm_sq μ K₂ hK₂m hM₂0 hK₂b b).1
  have habs_summ : Summable (fun i => |⟪b i, (kernelOp μ K₁ hK₁m hM₁0 hK₁b ∘L B) (b i)⟫|) := by
    refine Summable.of_nonneg_of_le (fun i => abs_nonneg _) (fun i => ?_)
      ((hA_hs.add hB_hs).mul_left (1 / 2 : ℝ))
    rw [hpair i]
    have hcs := abs_real_inner_le_norm (A (b i)) (B (b i))
    have hsq : 0 ≤ (‖A (b i)‖ - ‖B (b i)‖) ^ 2 := sq_nonneg _
    nlinarith
  refine ⟨habs_summ, ?_⟩
  -- Polarization: `⟪A (b i), B (b i)⟫ = (1/4) (‖(A + B)(b i)‖² - ‖(A - B)(b i)‖²)`
  have hadd_hs := kernelOp_hs_norm_sq μ (fun p => K₁s p + K₂ p) (hK₁sm.add hK₂m)
    (add_nonneg hM₁0 hM₂0)
    (fun U V => (abs_add_le _ _).trans (add_le_add (hK₁sb U V) (hK₂b U V))) b
  have hsub_hs := kernelOp_hs_norm_sq μ (fun p => K₁s p - K₂ p) (hK₁sm.sub hK₂m)
    (add_nonneg hM₁0 hM₂0)
    (fun U V => (abs_sub _ _).trans (add_le_add (hK₁sb U V) (hK₂b U V))) b
  have hadd_op := kernelOp_add μ K₁s K₂ hK₁sm hK₂m hM₁0 hM₂0 hK₁sb hK₂b
  have hsub_op := kernelOp_sub μ K₁s K₂ hK₁sm hK₂m hM₁0 hM₂0 hK₁sb hK₂b
  have hpol : ∀ i : ι,
      ⟪b i, (kernelOp μ K₁ hK₁m hM₁0 hK₁b ∘L B) (b i)⟫ =
        (1 / 4 : ℝ) * (‖(A + B) (b i)‖ ^ 2 - ‖(A - B) (b i)‖ ^ 2) := by
    intro i
    rw [hpair i, add_apply, sub_apply,
      norm_add_sq_real, norm_sub_sq_real]
    ring
  have htsum_eq :
      ∑' i, ⟪b i, (kernelOp μ K₁ hK₁m hM₁0 hK₁b ∘L B) (b i)⟫ =
        (1 / 4 : ℝ) *
          ((∫ U, (∫ V, (K₁s (U, V) + K₂ (U, V)) ^ 2 ∂μ) ∂μ) -
            (∫ U, (∫ V, (K₁s (U, V) - K₂ (U, V)) ^ 2 ∂μ) ∂μ)) := by
    simp_rw [hpol]
    rw [tsum_mul_left]
    have h1 : Summable (fun i => ‖(A + B) (b i)‖ ^ 2) := by
      simpa only [hadd_op] using hadd_hs.1
    have h2 : Summable (fun i => ‖(A - B) (b i)‖ ^ 2) := by
      simpa only [hsub_op] using hsub_hs.1
    rw [h1.tsum_sub h2]
    have heq1 : ∑' i, ‖(A + B) (b i)‖ ^ 2 = ∫ U, (∫ V, (K₁s (U, V) + K₂ (U, V)) ^ 2 ∂μ) ∂μ := by
      simpa only [hadd_op] using hadd_hs.2
    have heq2 : ∑' i, ‖(A - B) (b i)‖ ^ 2 = ∫ U, (∫ V, (K₁s (U, V) - K₂ (U, V)) ^ 2 ∂μ) ∂μ := by
      simpa only [hsub_op] using hsub_hs.2
    rw [heq1, heq2]
  rw [htsum_eq]
  have hint_sq : ∀ (F : X × X → ℝ) (hFm : Measurable F) (MF : ℝ) (hMF0 : 0 ≤ MF)
      (hFb : ∀ U V, |F (U, V)| ≤ MF),
      Integrable (fun U => ∫ V, (F (U, V)) ^ 2 ∂μ) μ := by
    intro F hFm MF hMF0 hFb
    refine Integrable.of_bound
      ((hFm.pow_const 2).stronglyMeasurable.integral_prod_right').aestronglyMeasurable (MF ^ 2)
      (Eventually.of_forall fun U => ?_)
    have hnn : 0 ≤ ∫ V, (F (U, V)) ^ 2 ∂μ := integral_nonneg fun V => sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hintV : Integrable (fun V => (F (U, V)) ^ 2) μ :=
      Integrable.of_bound
        ((hFm.comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
        (MF ^ 2) (Eventually.of_forall fun V => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [hFb U V, abs_nonneg (F (U, V)), sq_abs (F (U, V))])
    calc ∫ V, (F (U, V)) ^ 2 ∂μ
        ≤ ∫ _V, MF ^ 2 ∂μ := integral_mono hintV (integrable_const _) fun V => by
          nlinarith [hFb U V, abs_nonneg (F (U, V)), sq_abs (F (U, V))]
      _ = MF ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have hI1 := hint_sq (fun p => K₁s p + K₂ p) (hK₁sm.add hK₂m) (M₁ + M₂) (add_nonneg hM₁0 hM₂0)
    (fun U V => (abs_add_le _ _).trans (add_le_add (hK₁sb U V) (hK₂b U V)))
  have hI2 := hint_sq (fun p => K₁s p - K₂ p) (hK₁sm.sub hK₂m) (M₁ + M₂) (add_nonneg hM₁0 hM₂0)
    (fun U V => (abs_sub _ _).trans (add_le_add (hK₁sb U V) (hK₂b U V)))
  rw [← integral_sub hI1 hI2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  have hV1 : Integrable (fun V => (K₁s (U, V) + K₂ (U, V)) ^ 2) μ :=
    Integrable.of_bound
      (((hK₁sm.add hK₂m).comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
      ((M₁ + M₂) ^ 2) (Eventually.of_forall fun V => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h := (abs_add_le (K₁s (U, V)) (K₂ (U, V))).trans (add_le_add (hK₁sb U V) (hK₂b U V))
        nlinarith [abs_nonneg (K₁s (U, V) + K₂ (U, V)), sq_abs (K₁s (U, V) + K₂ (U, V))])
  have hV2 : Integrable (fun V => (K₁s (U, V) - K₂ (U, V)) ^ 2) μ :=
    Integrable.of_bound
      (((hK₁sm.sub hK₂m).comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
      ((M₁ + M₂) ^ 2) (Eventually.of_forall fun V => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h := (abs_sub (K₁s (U, V)) (K₂ (U, V))).trans (add_le_add (hK₁sb U V) (hK₂b U V))
        nlinarith [abs_nonneg (K₁s (U, V) - K₂ (U, V)), sq_abs (K₁s (U, V) - K₂ (U, V))])
  dsimp only
  rw [← integral_sub hV1 hV2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  dsimp only [K₁s]
  ring

end KernelOperators

-- ============================================================================
-- Section 3: Canonical `SU(2)` Transfer Operator `T_L2`, Gauge Projector `P_L2`,
--            and Exact Ordering / Gauge-Inverse Conventions
-- ============================================================================

section CanonicalL2Operators

variable (S : SpatialSlice)

/-- Embedding a `BoundedMeasurableObs (SpatialConfig S)` into `Lp ℝ 2 (sliceHaar S)`. -/
def obsToL2 (f : BoundedMeasurableObs (SpatialConfig S)) : Lp ℝ 2 (sliceHaar S) :=
  (by
    rcases f.nonneg_bound with ⟨M, _, hM⟩
    exact MemLp.of_bound f.measurable'.aestronglyMeasurable M
      (Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hM U) :
    MemLp f 2 (sliceHaar S)).toLp f

lemma obsToL2_coeFn_ae (f : BoundedMeasurableObs (SpatialConfig S)) :
    (obsToL2 S f : SpatialConfig S → ℝ) =ᵐ[sliceHaar S] f :=
  MemLp.coeFn_toLp _

lemma obsToL2_inner (f g : BoundedMeasurableObs (SpatialConfig S)) :
    ⟪obsToL2 S f, obsToL2 S g⟫ = l2Inner (sliceHaar S) f g := by
  rw [L2.inner_def, l2Inner]
  refine integral_congr_ae ?_
  filter_upwards [obsToL2_coeFn_ae S f, obsToL2_coeFn_ae S g] with U hU hV
  rw [hU, hV]; change g U * f U = f U * g U; ring

/-- Convert a continuous function `C(SpatialConfig S, ℝ)` to a `BoundedMeasurableObs`. -/
def contToObs (f : C(SpatialConfig S, ℝ)) : BoundedMeasurableObs (SpatialConfig S) where
  toFun := f
  measurable' := f.continuous.measurable
  bounded' := by
    haveI : CompactSpace (SpatialConfig S) := inferInstance
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
    exact ⟨C, fun U => by simpa [Real.norm_eq_abs] using hC U (Set.mem_univ U)⟩

lemma continuousMap_toLp_eq_obsToL2 (f : C(SpatialConfig S, ℝ)) :
    ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ f = obsToL2 S (contToObs S f) := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (sliceHaar S) f,
    obsToL2_coeFn_ae S (contToObs S f)] with U h1 h2
  rw [h1, h2]; rfl

/-- Canonical `SU(2)` Wilson transfer operator lifted to `Lp ℝ 2 (sliceHaar S)`. -/
def transferOpL2 (β : ℝ) : Lp ℝ 2 (sliceHaar S) →L[ℝ] Lp ℝ 2 (sliceHaar S) :=
  kernelOp (sliceHaar S) (Function.uncurry (wilsonTransferKernel S β))
    (measurable_wilsonTransferKernel S β) (kernelCMax_pos S |β|).le
    (fun U V => by
      dsimp only [Function.uncurry]
      rw [abs_of_pos (wilsonTransferKernel_pos S β U V)]
      exact (wilsonTransferKernel_bounds_abs S β U V).2)

/-- `transferOpL2 S β` agrees with `CanonicalTransferOperatorVacuum.transferOp S β` on all
`BoundedMeasurableObs`. -/
lemma transferOpL2_obsToL2 (β : ℝ) (f : BoundedMeasurableObs (SpatialConfig S)) :
    transferOpL2 S β (obsToL2 S f) = obsToL2 S (transferOp S β f) := by
  apply Lp.ext
  unfold transferOpL2
  filter_upwards [kernelOp_coeFn_ae (sliceHaar S) (Function.uncurry (wilsonTransferKernel S β))
      (measurable_wilsonTransferKernel S β) (kernelCMax_pos S |β|).le
      (fun U V => by
        dsimp only [Function.uncurry]
        rw [abs_of_pos (wilsonTransferKernel_pos S β U V)]
        exact (wilsonTransferKernel_bounds_abs S β U V).2) (obsToL2 S f),
    obsToL2_coeFn_ae S (transferOp S β f)] with U h1 h2
  rw [h1, h2, inner_kernelSlice_eq_integral, transferOp_apply]
  refine integral_congr_ae ?_
  filter_upwards [obsToL2_coeFn_ae S f] with V hV
  rw [hV]; rfl

/-- Self-adjointness of `transferOpL2 S β` on `Lp ℝ 2 (sliceHaar S)`. -/
theorem transferOpL2_selfAdjoint (β : ℝ) (x y : Lp ℝ 2 (sliceHaar S)) :
    ⟪transferOpL2 S β x, y⟫ = ⟪x, transferOpL2 S β y⟫ := by
  haveI : CompactSpace (SpatialConfig S) := inferInstance
  haveI : (sliceHaar S).WeaklyRegular := Measure.Regular.weaklyRegular
  have hdense : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ) :=
    ContinuousMap.toLp_denseRange (E := ℝ) (p := 2) (μ := sliceHaar S) (𝕜 := ℝ) (by norm_num)
  have hstep1 : ∀ f : C(SpatialConfig S, ℝ),
      ⟪transferOpL2 S β (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ f), y⟫ =
        ⟪ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ f, transferOpL2 S β y⟫ := by
    intro f
    have hcont1 : Continuous (fun z => ⟪transferOpL2 S β (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ f), z⟫) :=
      continuous_const.inner continuous_id
    have hcont2 : Continuous (fun z => ⟪ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ f, transferOpL2 S β z⟫) :=
      continuous_const.inner (transferOpL2 S β).continuous
    have heq : (fun z => ⟪transferOpL2 S β (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ f), z⟫) ∘
          ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ =
        (fun z => ⟪ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ f, transferOpL2 S β z⟫) ∘
          ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ := by
      funext g
      dsimp only [Function.comp_apply]
      rw [continuousMap_toLp_eq_obsToL2, continuousMap_toLp_eq_obsToL2,
        transferOpL2_obsToL2, transferOpL2_obsToL2, obsToL2_inner, obsToL2_inner,
        transferOp_selfAdjoint]
    exact congrFun (hdense.equalizer hcont1 hcont2 heq) y
  have hcont1 : Continuous (fun z => ⟪transferOpL2 S β z, y⟫) := (transferOpL2 S β).continuous.inner continuous_const
  have hcont2 : Continuous (fun z => ⟪z, transferOpL2 S β y⟫) := continuous_id.inner continuous_const
  exact congrFun (hdense.equalizer hcont1 hcont2 (funext fun f => hstep1 f)) x

/-- Positive semidefiniteness of `transferOpL2 S β` on `Lp ℝ 2 (sliceHaar S)` for `0 ≤ β`,
lifted from `ResamplingTransferComparator.transferOp_inner_nonneg` by density of `C(Σ, ℝ)`. -/
theorem transferOpL2_inner_nonneg {β : ℝ} (hβ : 0 ≤ β) (x : Lp ℝ 2 (sliceHaar S)) :
    0 ≤ ⟪x, transferOpL2 S β x⟫ := by
  haveI : CompactSpace (SpatialConfig S) := inferInstance
  haveI : (sliceHaar S).WeaklyRegular := Measure.Regular.weaklyRegular
  have hdense : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ) :=
    ContinuousMap.toLp_denseRange (E := ℝ) (p := 2) (μ := sliceHaar S) (𝕜 := ℝ) (by norm_num)
  have hcont : Continuous (fun y : Lp ℝ 2 (sliceHaar S) => ⟪y, transferOpL2 S β y⟫) :=
    continuous_id.inner (transferOpL2 S β).continuous
  have hclosed : IsClosed {y : Lp ℝ 2 (sliceHaar S) | 0 ≤ ⟪y, transferOpL2 S β y⟫} :=
    isClosed_le continuous_const hcont
  have hsub : Set.range (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ) ⊆
      {y : Lp ℝ 2 (sliceHaar S) | 0 ≤ ⟪y, transferOpL2 S β y⟫} := by
    rintro _ ⟨f, rfl⟩
    change 0 ≤ ⟪ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ f,
      transferOpL2 S β (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ f)⟫
    rw [continuousMap_toLp_eq_obsToL2, transferOpL2_obsToL2, obsToL2_inner]
    exact transferOp_inner_nonneg S hβ (contToObs S f)
  have hmem : x ∈ closure (Set.range (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ)) := by
    rw [hdense.closure_eq]; exact Set.mem_univ x
  exact hclosed.closure_subset_iff.mpr hsub hmem

/-- `R`-th power of `transferOpL2 S β` equals `kernelOp (iterKernel S β R)` for every `R ≥ 1`. -/
theorem transferOpL2_pow_eq_iterKernel (β : ℝ) (R : ℕ) (hR : 1 ≤ R) :
    (transferOpL2 S β) ^ R =
      kernelOp (sliceHaar S) (Function.uncurry (iterKernel S β R))
        (iterKernel_bounds_and_meas S β R hR).1 (pow_nonneg (kernelCMax_pos S |β|).le R)
        (fun U V => by
          dsimp only [Function.uncurry]
          have hbd := (iterKernel_bounds_and_meas S β R hR).2 U V
          have hpos : 0 < iterKernel S β R U V :=
            lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) R) hbd.1
          rw [abs_of_pos hpos]; exact hbd.2) := by
  haveI : CompactSpace (SpatialConfig S) := inferInstance
  haveI : (sliceHaar S).WeaklyRegular := Measure.Regular.weaklyRegular
  have hdense : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ) :=
    ContinuousMap.toLp_denseRange (E := ℝ) (p := 2) (μ := sliceHaar S) (𝕜 := ℝ) (by norm_num)
  ext1 x
  refine congrFun (hdense.equalizer (by fun_prop) (by fun_prop) (funext fun f => ?_)) x
  dsimp only [Function.comp_apply]
  rw [continuousMap_toLp_eq_obsToL2]
  have hpow_obs : ∀ n : ℕ, ((transferOpL2 S β) ^ n) (obsToL2 S (contToObs S f)) =
      obsToL2 S (((transferOp S β) ^ n) (contToObs S f)) := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
        transferOpL2_obsToL2, pow_succ', Module.End.mul_apply]
  rw [hpow_obs R]
  apply Lp.ext
  filter_upwards [obsToL2_coeFn_ae S (((transferOp S β) ^ R) (contToObs S f)),
    kernelOp_coeFn_ae (sliceHaar S) (Function.uncurry (iterKernel S β R))
      (iterKernel_bounds_and_meas S β R hR).1 (pow_nonneg (kernelCMax_pos S |β|).le R)
      (fun U V => by
        dsimp only [Function.uncurry]
        have hbd := (iterKernel_bounds_and_meas S β R hR).2 U V
        have hpos : 0 < iterKernel S β R U V :=
          lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) R) hbd.1
        rw [abs_of_pos hpos]; exact hbd.2) (obsToL2 S (contToObs S f))] with U h1 h2
  rw [h1, h2, inner_kernelSlice_eq_integral, transferOp_pow_eq_iterKernel S β R hR]
  refine integral_congr_ae ?_
  filter_upwards [obsToL2_coeFn_ae S (contToObs S f)] with V hV
  rw [hV]; rfl

-- ----------------------------------------------------------------------------
-- Gauge Projector `gaugeProjL2 S` on `Lp ℝ 2 (sliceHaar S)`
-- ----------------------------------------------------------------------------

/-- Gauge-averaged representative `(P_phys f)(U) = ∫ g, f'(g · U) ∂(gaugeHaar S)` on `L²`. -/
def gaugeProjFunL2 (f : Lp ℝ 2 (sliceHaar S)) (U : SpatialConfig S) : ℝ :=
  ∫ g : GaugeGroup S, (Lp.aestronglyMeasurable f).mk (f : SpatialConfig S → ℝ) (gaugeAct S g U)
    ∂(gaugeHaar S)

lemma memLp_gaugeProjFunL2 (f : Lp ℝ 2 (sliceHaar S)) :
    MemLp (gaugeProjFunL2 S f) 2 (sliceHaar S) ∧
      eLpNorm (gaugeProjFunL2 S f) 2 (sliceHaar S) ≤ eLpNorm (f : SpatialConfig S → ℝ) 2 (sliceHaar S) := by
  set f' : SpatialConfig S → ℝ := (Lp.aestronglyMeasurable f).mk (f : SpatialConfig S → ℝ)
  have hf'_sm : StronglyMeasurable f' := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
  have hf'_ae : (f : SpatialConfig S → ℝ) =ᵐ[sliceHaar S] f' := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hf'_mem : MemLp f' 2 (sliceHaar S) := (Lp.memLp f).ae_eq hf'_ae
  have hcomp_sm : StronglyMeasurable (fun p : SpatialConfig S × GaugeGroup S =>
      f' (gaugeAct S p.2 p.1)) :=
    hf'_sm.comp_measurable (measurable_gaugeAct_swap S)
  have hP_sm : StronglyMeasurable (gaugeProjFunL2 S f) :=
    hcomp_sm.integral_prod_right'
  -- Bound `‖P f U‖ₑ^2 ≤ ∫⁻ g, ‖f'(g·U)‖ₑ^2 ∂(gaugeHaar S)`
  have hsq_le : ∀ U : SpatialConfig S,
      (ENNReal.ofReal (|gaugeProjFunL2 S f U|)) ^ (2 : ℝ) ≤
        ∫⁻ g : GaugeGroup S, (ENNReal.ofReal (|f' (gaugeAct S g U)|)) ^ (2 : ℝ) ∂(gaugeHaar S) := by
    intro U
    set hU : GaugeGroup S → ℝ := fun g => f' (gaugeAct S g U)
    have hhU_sm : StronglyMeasurable hU :=
      hf'_sm.comp_measurable (measurable_gaugeAct_left S U)
    by_cases htop : ∫⁻ g : GaugeGroup S, (ENNReal.ofReal (|hU g|)) ^ (2 : ℝ) ∂(gaugeHaar S) = ⊤
    · rw [htop]; exact le_top
    · have hhU_mem : MemLp hU 2 (gaugeHaar S) := by
        refine ⟨hhU_sm.aestronglyMeasurable, ?_⟩
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat]
        refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
        have heq : (∫⁻ g, ‖hU g‖ₑ ^ (2 : ℝ) ∂(gaugeHaar S)) =
            ∫⁻ g, (ENNReal.ofReal (|hU g|)) ^ (2 : ℝ) ∂(gaugeHaar S) :=
          lintegral_congr fun g => by rw [Real.enorm_eq_ofReal_abs]
        rwa [heq]
      have hhU_int : Integrable hU (gaugeHaar S) := hhU_mem.integrable one_le_two
      have hhU_sq : Integrable (fun g => (hU g) ^ 2) (gaugeHaar S) := hhU_mem.integrable_sq
      set c := ∫ g, hU g ∂(gaugeHaar S)
      have hvar_nn : 0 ≤ ∫ g, (hU g - c) ^ 2 ∂(gaugeHaar S) := integral_nonneg fun g => sq_nonneg _
      have hexp : (fun g => (hU g - c) ^ 2) = fun g => ((hU g) ^ 2 - (2 * c) * hU g) + c ^ 2 := by
        funext g; ring
      have hint_sub : Integrable (fun g => (hU g) ^ 2 - (2 * c) * hU g) (gaugeHaar S) :=
        hhU_sq.sub (hhU_int.const_mul (2 * c))
      rw [hexp, integral_add hint_sub (integrable_const _),
        integral_sub hhU_sq (hhU_int.const_mul (2 * c)), integral_const_mul,
        integral_const, probReal_univ, one_smul] at hvar_nn
      have hcs : c ^ 2 ≤ ∫ g, (hU g) ^ 2 ∂(gaugeHaar S) := by linarith
      have hL : (ENNReal.ofReal (|gaugeProjFunL2 S f U|)) ^ (2 : ℝ) = ENNReal.ofReal (c ^ 2) := by
        rw [ENNReal.rpow_two, sq, ← ENNReal.ofReal_mul (abs_nonneg _), ← sq, sq_abs]; rfl
      have hR : ∫⁻ g, (ENNReal.ofReal (|hU g|)) ^ (2 : ℝ) ∂(gaugeHaar S) =
          ENNReal.ofReal (∫ g, (hU g) ^ 2 ∂(gaugeHaar S)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hhU_sq (Eventually.of_forall fun g => sq_nonneg _)]
        refine lintegral_congr fun g => ?_
        rw [ENNReal.rpow_two, sq, ← ENNReal.ofReal_mul (abs_nonneg _), ← sq, sq_abs]
      rw [hL, hR]
      exact ENNReal.ofReal_le_ofReal hcs
  have hlint_le : ∫⁻ U, ‖gaugeProjFunL2 S f U‖ₑ ^ (2 : ℝ) ∂(sliceHaar S) ≤
      ∫⁻ U, ‖f' U‖ₑ ^ (2 : ℝ) ∂(sliceHaar S) := by
    have hA : ∫⁻ U, ‖gaugeProjFunL2 S f U‖ₑ ^ (2 : ℝ) ∂(sliceHaar S) ≤
        ∫⁻ U, (∫⁻ g, ‖f' (gaugeAct S g U)‖ₑ ^ (2 : ℝ) ∂(gaugeHaar S)) ∂(sliceHaar S) := by
      refine lintegral_mono fun U => ?_
      simpa only [Real.enorm_eq_ofReal_abs] using hsq_le U
    have hprod_meas : AEMeasurable (fun p : SpatialConfig S × GaugeGroup S =>
        ‖f' (gaugeAct S p.2 p.1)‖ₑ ^ (2 : ℝ)) ((sliceHaar S).prod (gaugeHaar S)) :=
      (hcomp_sm.enorm.pow_const (2 : ℝ)).aemeasurable
    have hswap : ∫⁻ U, (∫⁻ g, ‖f' (gaugeAct S g U)‖ₑ ^ (2 : ℝ) ∂(gaugeHaar S)) ∂(sliceHaar S) =
        ∫⁻ g, (∫⁻ U, ‖f' (gaugeAct S g U)‖ₑ ^ (2 : ℝ) ∂(sliceHaar S)) ∂(gaugeHaar S) :=
      lintegral_lintegral_swap hprod_meas
    have hmp : ∀ g : GaugeGroup S,
        ∫⁻ U, ‖f' (gaugeAct S g U)‖ₑ ^ (2 : ℝ) ∂(sliceHaar S) =
          ∫⁻ U, ‖f' U‖ₑ ^ (2 : ℝ) ∂(sliceHaar S) := by
      intro g
      exact (measurePreserving_gaugeAct S g).lintegral_comp
        (hf'_sm.enorm.pow_const (2 : ℝ))
    rw [hswap] at hA
    simp_rw [hmp] at hA
    rwa [lintegral_const, measure_univ, mul_one] at hA
  have heLp : eLpNorm (gaugeProjFunL2 S f) 2 (sliceHaar S) ≤ eLpNorm f' 2 (sliceHaar S) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    exact ENNReal.rpow_le_rpow hlint_le (by norm_num)
  have heLp_f : eLpNorm f' 2 (sliceHaar S) = eLpNorm (f : SpatialConfig S → ℝ) 2 (sliceHaar S) :=
    (eLpNorm_congr_ae hf'_ae).symm
  rw [heLp_f] at heLp
  refine ⟨⟨hP_sm.aestronglyMeasurable, lt_of_le_of_lt heLp (Lp.eLpNorm_lt_top f)⟩, heLp⟩

lemma gaugeProjFunL2_ae_eq_of_obs (f : BoundedMeasurableObs (SpatialConfig S)) :
    gaugeProjFunL2 S (obsToL2 S f) =ᵐ[sliceHaar S] gaugeProj S f := by
  set f' : SpatialConfig S → ℝ :=
    (Lp.aestronglyMeasurable (obsToL2 S f)).mk (obsToL2 S f : SpatialConfig S → ℝ)
  have hf'_sm : StronglyMeasurable f' := (Lp.aestronglyMeasurable (obsToL2 S f)).stronglyMeasurable_mk
  have hf'_ae : f' =ᵐ[sliceHaar S] f := by
    rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
    have hmf : MemLp f 2 (sliceHaar S) :=
      MemLp.of_bound f.measurable'.aestronglyMeasurable Mf
        (Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hMf U)
    exact ((Lp.aestronglyMeasurable (obsToL2 S f)).ae_eq_mk.symm).trans (MemLp.coeFn_toLp hmf)
  -- `{(U, g) | f' (g · U) ≠ f (g · U)}` has product measure 0
  have hprod_ae : ∀ᵐ p ∂((sliceHaar S).prod (gaugeHaar S)),
      f' (gaugeAct S p.2 p.1) = f (gaugeAct S p.2 p.1) := by
    have hnull_set : MeasurableSet {U : SpatialConfig S | f' U ≠ f U} :=
      (measurableSet_eq_fun hf'_sm.measurable f.measurable').compl
    have hnull : sliceHaar S {U : SpatialConfig S | f' U ≠ f U} = 0 := ae_iff.mp hf'_ae
    rw [ae_iff]
    have hset : {p : SpatialConfig S × GaugeGroup S | ¬ f' (gaugeAct S p.2 p.1) = f (gaugeAct S p.2 p.1)} =
        (fun p : SpatialConfig S × GaugeGroup S => gaugeAct S p.2 p.1) ⁻¹' {U | f' U ≠ f U} := rfl
    rw [hset]
    have hmeas_pre : MeasurableSet
        ((fun p : SpatialConfig S × GaugeGroup S => gaugeAct S p.2 p.1) ⁻¹' {U | f' U ≠ f U}) :=
      measurable_gaugeAct_swap S hnull_set
    rw [Measure.prod_apply_symm hmeas_pre]
    have hzero : ∀ g : GaugeGroup S,
        sliceHaar S ((fun a => (a, g)) ⁻¹' ((fun p : SpatialConfig S × GaugeGroup S =>
          gaugeAct S p.2 p.1) ⁻¹' {U | f' U ≠ f U})) = 0 := by
      intro g
      change sliceHaar S (gaugeAct S g ⁻¹' {U | f' U ≠ f U}) = 0
      rw [(measurePreserving_gaugeAct S g).measure_preimage hnull_set.nullMeasurableSet, hnull]
    exact (lintegral_congr hzero).trans lintegral_zero
  have hcurry := Measure.ae_ae_of_ae_prod hprod_ae
  filter_upwards [hcurry] with U hU
  unfold gaugeProjFunL2
  rw [gaugeProj_apply]
  exact integral_congr_ae hU

/-- Canonical spatial gauge projector `P_phys` lifted to `Lp ℝ 2 (sliceHaar S)` with `‖P_phys‖ ≤ 1`. -/
def gaugeProjL2 : Lp ℝ 2 (sliceHaar S) →L[ℝ] Lp ℝ 2 (sliceHaar S) :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_gaugeProjFunL2 S f).1.toLp (gaugeProjFunL2 S f)
      map_add' := fun f g => by
        -- Prove via a.e. equality on `(sliceHaar S).prod (gaugeHaar S)`
        set f' := (Lp.aestronglyMeasurable f).mk (f : SpatialConfig S → ℝ)
        set g' := (Lp.aestronglyMeasurable g).mk (g : SpatialConfig S → ℝ)
        set fg' := (Lp.aestronglyMeasurable (f + g)).mk ((f + g : Lp ℝ 2 (sliceHaar S)) : SpatialConfig S → ℝ)
        have hfg_ae : fg' =ᵐ[sliceHaar S] fun U => f' U + g' U := by
          filter_upwards [(Lp.aestronglyMeasurable (f + g)).ae_eq_mk,
            Lp.coeFn_add f g,
            (Lp.aestronglyMeasurable f).ae_eq_mk,
            (Lp.aestronglyMeasurable g).ae_eq_mk] with U h1 h2 h3 h4
          change (Lp.aestronglyMeasurable (f + g)).mk ((f + g : Lp ℝ 2 (sliceHaar S)) : SpatialConfig S → ℝ) U =
            (Lp.aestronglyMeasurable f).mk (f : SpatialConfig S → ℝ) U +
            (Lp.aestronglyMeasurable g).mk (g : SpatialConfig S → ℝ) U
          rw [← h1, h2, Pi.add_apply, h3, h4]
        have hprod_ae : ∀ᵐ p ∂((sliceHaar S).prod (gaugeHaar S)),
            fg' (gaugeAct S p.2 p.1) = f' (gaugeAct S p.2 p.1) + g' (gaugeAct S p.2 p.1) := by
          have hnull_set : MeasurableSet {U | fg' U ≠ f' U + g' U} :=
            (measurableSet_eq_fun (Lp.aestronglyMeasurable (f + g)).stronglyMeasurable_mk.measurable
              ((Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable.add
                (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable)).compl
          have hnull : sliceHaar S {U | fg' U ≠ f' U + g' U} = 0 := ae_iff.mp hfg_ae
          rw [ae_iff]
          have hpre : MeasurableSet ((fun p : SpatialConfig S × GaugeGroup S =>
              gaugeAct S p.2 p.1) ⁻¹' {U | fg' U ≠ f' U + g' U}) :=
            measurable_gaugeAct_swap S hnull_set
          rw [show {p : SpatialConfig S × GaugeGroup S |
              ¬ fg' (gaugeAct S p.2 p.1) = f' (gaugeAct S p.2 p.1) + g' (gaugeAct S p.2 p.1)} =
              (fun p : SpatialConfig S × GaugeGroup S =>
                gaugeAct S p.2 p.1) ⁻¹' {U | fg' U ≠ f' U + g' U} from rfl,
            Measure.prod_apply_symm hpre]
          have hzero : ∀ k : GaugeGroup S,
              sliceHaar S ((fun a => (a, k)) ⁻¹' ((fun p : SpatialConfig S × GaugeGroup S =>
                gaugeAct S p.2 p.1) ⁻¹' {U | fg' U ≠ f' U + g' U})) = 0 := fun k => by
            change sliceHaar S (gaugeAct S k ⁻¹' {U | fg' U ≠ f' U + g' U}) = 0
            rw [(measurePreserving_gaugeAct S k).measure_preimage hnull_set.nullMeasurableSet, hnull]
          simp_rw [hzero]; simp
        have hInt_f : ∀ᵐ U ∂(sliceHaar S), Integrable (fun k => f' (gaugeAct S k U)) (gaugeHaar S) := by
          have hmem : MemLp f' 2 (sliceHaar S) :=
            (Lp.memLp f).ae_eq (Lp.aestronglyMeasurable f).ae_eq_mk
          have hint1 : Integrable f' (sliceHaar S) := hmem.integrable one_le_two
          have hprod : Integrable (fun p : SpatialConfig S × GaugeGroup S => f' (gaugeAct S p.2 p.1))
              ((sliceHaar S).prod (gaugeHaar S)) := by
            refine ⟨((Lp.aestronglyMeasurable f).stronglyMeasurable_mk.comp_measurable
              (measurable_gaugeAct_swap S)).aestronglyMeasurable, ?_⟩
            have hm_en : Measurable (fun p : SpatialConfig S × GaugeGroup S => ‖f' (gaugeAct S p.2 p.1)‖ₑ) :=
              ((Lp.aestronglyMeasurable f).stronglyMeasurable_mk.comp_measurable
                (measurable_gaugeAct_swap S)).enorm
            rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hm_en.aemeasurable]
            have hmp : ∀ k : GaugeGroup S,
                ∫⁻ U, ‖f' (gaugeAct S k U)‖ₑ ∂(sliceHaar S) = ∫⁻ U, ‖f' U‖ₑ ∂(sliceHaar S) :=
              fun k => (measurePreserving_gaugeAct S k).lintegral_comp
                (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.enorm
            simp_rw [hmp]
            rw [lintegral_const, measure_univ, mul_one]
            exact hint1.2
          exact hprod.prod_right_ae
        have hInt_g : ∀ᵐ U ∂(sliceHaar S), Integrable (fun k => g' (gaugeAct S k U)) (gaugeHaar S) := by
          have hmem : MemLp g' 2 (sliceHaar S) :=
            (Lp.memLp g).ae_eq (Lp.aestronglyMeasurable g).ae_eq_mk
          have hint1 : Integrable g' (sliceHaar S) := hmem.integrable one_le_two
          have hprod : Integrable (fun p : SpatialConfig S × GaugeGroup S => g' (gaugeAct S p.2 p.1))
              ((sliceHaar S).prod (gaugeHaar S)) := by
            refine ⟨((Lp.aestronglyMeasurable g).stronglyMeasurable_mk.comp_measurable
              (measurable_gaugeAct_swap S)).aestronglyMeasurable, ?_⟩
            have hm_en : Measurable (fun p : SpatialConfig S × GaugeGroup S => ‖g' (gaugeAct S p.2 p.1)‖ₑ) :=
              ((Lp.aestronglyMeasurable g).stronglyMeasurable_mk.comp_measurable
                (measurable_gaugeAct_swap S)).enorm
            rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hm_en.aemeasurable]
            have hmp : ∀ k : GaugeGroup S,
                ∫⁻ U, ‖g' (gaugeAct S k U)‖ₑ ∂(sliceHaar S) = ∫⁻ U, ‖g' U‖ₑ ∂(sliceHaar S) :=
              fun k => (measurePreserving_gaugeAct S k).lintegral_comp
                (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.enorm
            simp_rw [hmp]
            rw [lintegral_const, measure_univ, mul_one]
            exact hint1.2
          exact hprod.prod_right_ae
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_gaugeProjFunL2 S (f + g)).1,
          Lp.coeFn_add ((memLp_gaugeProjFunL2 S f).1.toLp _) ((memLp_gaugeProjFunL2 S g).1.toLp _),
          MemLp.coeFn_toLp (memLp_gaugeProjFunL2 S f).1,
          MemLp.coeFn_toLp (memLp_gaugeProjFunL2 S g).1,
          Measure.ae_ae_of_ae_prod hprod_ae, hInt_f, hInt_g] with U h1 h2 h3 h4 h5 h6 h7
        rw [h1, h2, Pi.add_apply, h3, h4]
        unfold gaugeProjFunL2
        rw [integral_congr_ae h5, integral_add h6 h7]
      map_smul' := fun c f => by
        set f' := (Lp.aestronglyMeasurable f).mk (f : SpatialConfig S → ℝ)
        set cf' := (Lp.aestronglyMeasurable (c • f)).mk ((c • f : Lp ℝ 2 (sliceHaar S)) : SpatialConfig S → ℝ)
        have hcf_ae : cf' =ᵐ[sliceHaar S] fun U => c * f' U := by
          filter_upwards [(Lp.aestronglyMeasurable (c • f)).ae_eq_mk,
            Lp.coeFn_smul c f, (Lp.aestronglyMeasurable f).ae_eq_mk] with U h1 h2 h3
          change (Lp.aestronglyMeasurable (c • f)).mk ((c • f : Lp ℝ 2 (sliceHaar S)) : SpatialConfig S → ℝ) U =
            c * (Lp.aestronglyMeasurable f).mk (f : SpatialConfig S → ℝ) U
          rw [← h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        have hprod_ae : ∀ᵐ p ∂((sliceHaar S).prod (gaugeHaar S)),
            cf' (gaugeAct S p.2 p.1) = c * f' (gaugeAct S p.2 p.1) := by
          have hnull_set : MeasurableSet {U | cf' U ≠ c * f' U} :=
            (measurableSet_eq_fun (Lp.aestronglyMeasurable (c • f)).stronglyMeasurable_mk.measurable
              (measurable_const.mul (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable)).compl
          have hnull : sliceHaar S {U | cf' U ≠ c * f' U} = 0 := ae_iff.mp hcf_ae
          rw [ae_iff]
          have hpre : MeasurableSet ((fun p : SpatialConfig S × GaugeGroup S =>
              gaugeAct S p.2 p.1) ⁻¹' {U | cf' U ≠ c * f' U}) :=
            measurable_gaugeAct_swap S hnull_set
          rw [show {p : SpatialConfig S × GaugeGroup S |
              ¬ cf' (gaugeAct S p.2 p.1) = c * f' (gaugeAct S p.2 p.1)} =
              (fun p : SpatialConfig S × GaugeGroup S =>
                gaugeAct S p.2 p.1) ⁻¹' {U | cf' U ≠ c * f' U} from rfl,
            Measure.prod_apply_symm hpre]
          have hzero : ∀ k : GaugeGroup S,
              sliceHaar S ((fun a => (a, k)) ⁻¹' ((fun p : SpatialConfig S × GaugeGroup S =>
                gaugeAct S p.2 p.1) ⁻¹' {U | cf' U ≠ c * f' U})) = 0 := fun k => by
            change sliceHaar S (gaugeAct S k ⁻¹' {U | cf' U ≠ c * f' U}) = 0
            rw [(measurePreserving_gaugeAct S k).measure_preimage hnull_set.nullMeasurableSet, hnull]
          simp_rw [hzero]; simp
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_gaugeProjFunL2 S (c • f)).1,
          Lp.coeFn_smul c ((memLp_gaugeProjFunL2 S f).1.toLp _),
          MemLp.coeFn_toLp (memLp_gaugeProjFunL2 S f).1,
          Measure.ae_ae_of_ae_prod hprod_ae] with U h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, smul_eq_mul, h3]
        unfold gaugeProjFunL2
        rw [integral_congr_ae h4, integral_const_mul] }
    1
    (fun f => by
      rw [one_mul]
      change ‖(memLp_gaugeProjFunL2 S f).1.toLp (gaugeProjFunL2 S f)‖ ≤ ‖f‖
      rw [Lp.norm_def, Lp.norm_def]
      have hcongr : eLpNorm ((memLp_gaugeProjFunL2 S f).1.toLp (gaugeProjFunL2 S f)) 2 (sliceHaar S) =
          eLpNorm (gaugeProjFunL2 S f) 2 (sliceHaar S) :=
        eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_gaugeProjFunL2 S f).1)
      rw [hcongr]
      exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top f).ne (memLp_gaugeProjFunL2 S f).2)

/-- `gaugeProjL2 S` agrees with `CanonicalTransferOperatorVacuum.gaugeProj S` on all
`BoundedMeasurableObs`. -/
lemma gaugeProjL2_obsToL2 (f : BoundedMeasurableObs (SpatialConfig S)) :
    gaugeProjL2 S (obsToL2 S f) = obsToL2 S (gaugeProj S f) := by
  apply Lp.ext
  rcases (gaugeProj S f).nonneg_bound with ⟨MPf, _, hMPf⟩
  have hmPf : MemLp (gaugeProj S f) 2 (sliceHaar S) :=
    MemLp.of_bound (gaugeProj S f).measurable'.aestronglyMeasurable MPf
      (Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hMPf U)
  filter_upwards [MemLp.coeFn_toLp (memLp_gaugeProjFunL2 S (obsToL2 S f)).1,
    gaugeProjFunL2_ae_eq_of_obs S f, MemLp.coeFn_toLp hmPf] with U h1 h2 h3
  change ((memLp_gaugeProjFunL2 S (obsToL2 S f)).1.toLp (gaugeProjFunL2 S (obsToL2 S f)) : SpatialConfig S → ℝ) U =
    (hmPf.toLp (gaugeProj S f) : SpatialConfig S → ℝ) U
  rw [h1, h2, h3]

/-- Idempotence of `gaugeProjL2 S`: `P_phys ∘ P_phys = P_phys`. -/
theorem gaugeProjL2_idem : gaugeProjL2 S ∘L gaugeProjL2 S = gaugeProjL2 S := by
  haveI : CompactSpace (SpatialConfig S) := inferInstance
  haveI : (sliceHaar S).WeaklyRegular := Measure.Regular.weaklyRegular
  have hdense : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ) :=
    ContinuousMap.toLp_denseRange (E := ℝ) (p := 2) (μ := sliceHaar S) (𝕜 := ℝ) (by norm_num)
  ext1 x
  refine congrFun (hdense.equalizer (by fun_prop) (by fun_prop) (funext fun f => ?_)) x
  dsimp only [Function.comp_apply]
  simp only [ContinuousLinearMap.comp_apply]
  rw [continuousMap_toLp_eq_obsToL2, gaugeProjL2_obsToL2, gaugeProjL2_obsToL2, gaugeProj_idem]

/-- Self-adjointness of `gaugeProjL2 S` on `Lp ℝ 2 (sliceHaar S)`. -/
theorem gaugeProjL2_selfAdjoint (x y : Lp ℝ 2 (sliceHaar S)) :
    ⟪gaugeProjL2 S x, y⟫ = ⟪x, gaugeProjL2 S y⟫ := by
  haveI : CompactSpace (SpatialConfig S) := inferInstance
  haveI : (sliceHaar S).WeaklyRegular := Measure.Regular.weaklyRegular
  have hdense : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ) :=
    ContinuousMap.toLp_denseRange (E := ℝ) (p := 2) (μ := sliceHaar S) (𝕜 := ℝ) (by norm_num)
  have hstep1 : ∀ f : C(SpatialConfig S, ℝ),
      ⟪gaugeProjL2 S (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ f), y⟫ =
        ⟪ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ f, gaugeProjL2 S y⟫ := by
    intro f
    have hcont1 : Continuous (fun z => ⟪gaugeProjL2 S (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ f), z⟫) :=
      continuous_const.inner continuous_id
    have hcont2 : Continuous (fun z => ⟪ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ f, gaugeProjL2 S z⟫) :=
      continuous_const.inner (gaugeProjL2 S).continuous
    have heq : (fun z => ⟪gaugeProjL2 S (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ f), z⟫) ∘
          ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ =
        (fun z => ⟪ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ f, gaugeProjL2 S z⟫) ∘
          ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ := by
      funext g
      dsimp only [Function.comp_apply]
      rw [continuousMap_toLp_eq_obsToL2, continuousMap_toLp_eq_obsToL2,
        gaugeProjL2_obsToL2, gaugeProjL2_obsToL2, obsToL2_inner, obsToL2_inner,
        gaugeProj_selfAdjoint]
    exact congrFun (hdense.equalizer hcont1 hcont2 heq) y
  have hcont1 : Continuous (fun z => ⟪gaugeProjL2 S z, y⟫) := (gaugeProjL2 S).continuous.inner continuous_const
  have hcont2 : Continuous (fun z => ⟪z, gaugeProjL2 S y⟫) := continuous_id.inner continuous_const
  exact congrFun (hdense.equalizer hcont1 hcont2 (funext fun f => hstep1 f)) x

/-- Exact commutation of `transferOpL2 S β` and `gaugeProjL2 S` on `Lp ℝ 2 (sliceHaar S)`. -/
theorem transferOpL2_comm_gaugeProjL2 (β : ℝ) :
    transferOpL2 S β ∘L gaugeProjL2 S = gaugeProjL2 S ∘L transferOpL2 S β := by
  haveI : CompactSpace (SpatialConfig S) := inferInstance
  haveI : (sliceHaar S).WeaklyRegular := Measure.Regular.weaklyRegular
  have hdense : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ) :=
    ContinuousMap.toLp_denseRange (E := ℝ) (p := 2) (μ := sliceHaar S) (𝕜 := ℝ) (by norm_num)
  ext1 x
  refine congrFun (hdense.equalizer (by fun_prop) (by fun_prop) (funext fun f => ?_)) x
  dsimp only [Function.comp_apply]
  simp only [ContinuousLinearMap.comp_apply]
  rw [continuousMap_toLp_eq_obsToL2, gaugeProjL2_obsToL2, transferOpL2_obsToL2,
    transferOpL2_obsToL2, gaugeProjL2_obsToL2, transferOp_comm_gaugeProj]

-- ----------------------------------------------------------------------------
-- Gauge-Averaged Physical Transfer Kernel `physTransferKernel` & Exact Order/Inverse Check
-- ----------------------------------------------------------------------------

/-- Gauge-averaged physical transfer kernel:
`K_phys(U, V) = ∫ g, wilsonTransferKernel S β U (gaugeAct S g V) ∂(gaugeHaar S)`. -/
def physTransferKernel (β : ℝ) (p : SpatialConfig S × SpatialConfig S) : ℝ :=
  ∫ g : GaugeGroup S, wilsonTransferKernel S β p.1 (gaugeAct S g p.2) ∂(gaugeHaar S)

lemma measurable_physTransferKernel (β : ℝ) : Measurable (physTransferKernel S β) := by
  have hsm : StronglyMeasurable (fun q : (SpatialConfig S × SpatialConfig S) × GaugeGroup S =>
      wilsonTransferKernel S β q.1.1 (gaugeAct S q.2 q.1.2)) :=
    ((measurable_wilsonTransferKernel S β).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_gaugeAct_swap S).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).stronglyMeasurable
  exact (StronglyMeasurable.integral_prod_right' (ν := gaugeHaar S) hsm).measurable

lemma physTransferKernel_bounds (β : ℝ) (U V : SpatialConfig S) :
    kernelCMin S |β| ≤ physTransferKernel S β (U, V) ∧
      physTransferKernel S β (U, V) ≤ kernelCMax S |β| := by
  unfold physTransferKernel
  have hmeas : Measurable (fun g : GaugeGroup S => wilsonTransferKernel S β U (gaugeAct S g V)) :=
    (measurable_wilsonTransferKernel_right S β U).comp (measurable_gaugeAct_left S V)
  have hint : Integrable (fun g : GaugeGroup S => wilsonTransferKernel S β U (gaugeAct S g V))
      (gaugeHaar S) :=
    Integrable.of_bound hmeas.aestronglyMeasurable (kernelCMax S |β|)
      (Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_of_pos (wilsonTransferKernel_pos S β U _)]
        exact (wilsonTransferKernel_bounds_abs S β U _).2)
  constructor
  · calc kernelCMin S |β|
        = ∫ _g, kernelCMin S |β| ∂(gaugeHaar S) := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ g, wilsonTransferKernel S β U (gaugeAct S g V) ∂(gaugeHaar S) :=
          integral_mono (integrable_const _) hint fun g =>
            (wilsonTransferKernel_bounds_abs S β U _).1
  · calc ∫ g, wilsonTransferKernel S β U (gaugeAct S g V) ∂(gaugeHaar S)
        ≤ ∫ _g, kernelCMax S |β| ∂(gaugeHaar S) :=
          integral_mono hint (integrable_const _) fun g =>
            (wilsonTransferKernel_bounds_abs S β U _).2
      _ = kernelCMax S |β| := by rw [integral_const, probReal_univ, one_smul]

lemma physTransferKernel_abs_le (β : ℝ) (U V : SpatialConfig S) :
    |physTransferKernel S β (U, V)| ≤ kernelCMax S |β| := by
  have hbd := physTransferKernel_bounds S β U V
  have hpos : 0 < physTransferKernel S β (U, V) :=
    lt_of_lt_of_le (kernelCMin_pos S |β|) hbd.1
  rw [abs_of_pos hpos]; exact hbd.2

/-- **Gauge-inverse invariance check:** averaging on the first slot `K(g · U, V)` equals
averaging on the second slot `K(U, g · V)` (and `g` vs `g⁻¹` are identical under `gaugeHaar`). -/
theorem physTransferKernel_eq_left (β : ℝ) (U V : SpatialConfig S) :
    ∫ g : GaugeGroup S, wilsonTransferKernel S β (gaugeAct S g U) V ∂(gaugeHaar S) =
      physTransferKernel S β (U, V) := by
  unfold physTransferKernel
  have hrew : (fun g : GaugeGroup S => wilsonTransferKernel S β (gaugeAct S g U) V) =
      fun g => wilsonTransferKernel S β U (gaugeAct S (fun x => (g x)⁻¹) V) := by
    funext g
    have hinv := wilsonTransferKernel_gauge_invariant S β (fun x => (g x)⁻¹) (gaugeAct S g U) V
    rw [← gaugeAct_mul] at hinv
    have h1 : (fun x => (g x)⁻¹ * g x) = fun _ => (1 : SU2Mat) := by
      funext x; exact inv_mul_cancel (g x)
    have hact1 : gaugeAct S (fun _ => (1 : SU2Mat)) U = U := by funext e; simp [gaugeAct]
    rw [h1, hact1] at hinv
    exact hinv.symm
  rw [hrew]
  have hmp := measurePreserving_gaugeInv S
  have hmeas : Measurable (fun k : GaugeGroup S => wilsonTransferKernel S β U (gaugeAct S k V)) :=
    (measurable_wilsonTransferKernel_right S β U).comp (measurable_gaugeAct_left S V)
  have hmap := integral_map (μ := gaugeHaar S)
    (f := fun k : GaugeGroup S => wilsonTransferKernel S β U (gaugeAct S k V))
    hmp.measurable.aemeasurable (by simpa [hmp.map_eq] using hmeas.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  exact hmap.symm

/-- Symmetry of the gauge-averaged physical transfer kernel: `K_phys(U, V) = K_phys(V, U)`. -/
theorem physTransferKernel_symm (β : ℝ) (U V : SpatialConfig S) :
    physTransferKernel S β (U, V) = physTransferKernel S β (V, U) := by
  rw [← physTransferKernel_eq_left S β V U]
  unfold physTransferKernel
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  exact wilsonTransferKernel_symm S β U (gaugeAct S g V)

/-- Exact identification: `P_phys ∘ T = kernelOp (physTransferKernel S β)` on `L²(sliceHaar S)`. -/
theorem gaugeProjL2_comp_transferOpL2_eq_kernelOp (β : ℝ) :
    gaugeProjL2 S ∘L transferOpL2 S β =
      kernelOp (sliceHaar S) (physTransferKernel S β) (measurable_physTransferKernel S β)
        (kernelCMax_pos S |β|).le (physTransferKernel_abs_le S β) := by
  haveI : CompactSpace (SpatialConfig S) := inferInstance
  haveI : (sliceHaar S).WeaklyRegular := Measure.Regular.weaklyRegular
  have hdense : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ) :=
    ContinuousMap.toLp_denseRange (E := ℝ) (p := 2) (μ := sliceHaar S) (𝕜 := ℝ) (by norm_num)
  ext1 x
  refine congrFun (hdense.equalizer (by fun_prop) (by fun_prop) (funext fun f => ?_)) x
  dsimp only [Function.comp_apply]
  simp only [ContinuousLinearMap.comp_apply]
  rw [continuousMap_toLp_eq_obsToL2, transferOpL2_obsToL2, gaugeProjL2_obsToL2]
  apply Lp.ext
  set fo := contToObs S f
  rcases fo.nonneg_bound with ⟨Mf, _, hMf⟩
  filter_upwards [obsToL2_coeFn_ae S (gaugeProj S (transferOp S β fo)),
    kernelOp_coeFn_ae (sliceHaar S) (physTransferKernel S β) (measurable_physTransferKernel S β)
      (kernelCMax_pos S |β|).le (physTransferKernel_abs_le S β) (obsToL2 S fo)] with U h1 h2
  rw [h1, h2, inner_kernelSlice_eq_integral, gaugeProj_apply]
  have hR_congr : ∫ V, physTransferKernel S β (U, V) * (obsToL2 S fo : SpatialConfig S → ℝ) V ∂(sliceHaar S) =
      ∫ V, physTransferKernel S β (U, V) * fo V ∂(sliceHaar S) := by
    refine integral_congr_ae ?_
    filter_upwards [obsToL2_coeFn_ae S fo] with V hV
    rw [hV]
  rw [hR_congr]
  have hprod_int : Integrable (fun p : GaugeGroup S × SpatialConfig S =>
      wilsonTransferKernel S β (gaugeAct S p.1 U) p.2 * fo p.2)
      ((gaugeHaar S).prod (sliceHaar S)) := by
    have hm : Measurable (fun p : GaugeGroup S × SpatialConfig S =>
        wilsonTransferKernel S β (gaugeAct S p.1 U) p.2 * fo p.2) :=
      ((measurable_wilsonTransferKernel S β).comp
        (((measurable_gaugeAct_left S U).comp measurable_fst).prodMk
          measurable_snd)).mul (fo.measurable'.comp measurable_snd)
    refine Integrable.of_bound hm.aestronglyMeasurable (kernelCMax S |β| * Mf)
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonTransferKernel_pos S β _ _)]
    exact mul_le_mul (wilsonTransferKernel_bounds_abs S β _ _).2 (hMf _) (abs_nonneg _)
      (kernelCMax_pos S |β|).le
  simp only [transferOp_apply]
  rw [integral_integral_swap hprod_int]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  dsimp only
  rw [integral_mul_const, physTransferKernel_eq_left]

/-- **All orderings of `P_phys` and `T` agree on `L²(sliceHaar S)`:**
for every `R ≥ 1`, `P T^R = T^R P = (P T P)^R = (P T) ∘ T^(R - 1)`. -/
theorem gaugeProjL2_comp_transferOpL2_pow_eq_all_orders (β : ℝ) (R : ℕ) (hR : 1 ≤ R) :
    gaugeProjL2 S ∘L ((transferOpL2 S β) ^ R) = ((transferOpL2 S β) ^ R) ∘L gaugeProjL2 S ∧
    gaugeProjL2 S ∘L ((transferOpL2 S β) ^ R) =
      (gaugeProjL2 S ∘L (transferOpL2 S β ∘L gaugeProjL2 S)) ^ R ∧
    gaugeProjL2 S ∘L ((transferOpL2 S β) ^ R) =
      (gaugeProjL2 S ∘L transferOpL2 S β) ∘L ((transferOpL2 S β) ^ (R - 1)) := by
  have hcomm : ∀ n : ℕ, gaugeProjL2 S ∘L ((transferOpL2 S β) ^ n) =
      ((transferOpL2 S β) ^ n) ∘L gaugeProjL2 S := by
    intro n
    induction n with
    | zero => simp [ContinuousLinearMap.one_def]
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def]
      calc gaugeProjL2 S ∘L (transferOpL2 S β ∘L (transferOpL2 S β) ^ k)
          = (gaugeProjL2 S ∘L transferOpL2 S β) ∘L (transferOpL2 S β) ^ k :=
            (ContinuousLinearMap.comp_assoc _ _ _).symm
        _ = (transferOpL2 S β ∘L gaugeProjL2 S) ∘L (transferOpL2 S β) ^ k := by
            rw [transferOpL2_comm_gaugeProjL2]
        _ = transferOpL2 S β ∘L (gaugeProjL2 S ∘L ((transferOpL2 S β) ^ k)) :=
            ContinuousLinearMap.comp_assoc _ _ _
        _ = transferOpL2 S β ∘L (((transferOpL2 S β) ^ k) ∘L gaugeProjL2 S) := by rw [ih]
        _ = (transferOpL2 S β ∘L ((transferOpL2 S β) ^ k)) ∘L gaugeProjL2 S :=
            (ContinuousLinearMap.comp_assoc _ _ _).symm
  have hPTP : ∀ n : ℕ, 1 ≤ n →
      (gaugeProjL2 S ∘L (transferOpL2 S β ∘L gaugeProjL2 S)) ^ n =
        gaugeProjL2 S ∘L ((transferOpL2 S β) ^ n) := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    induction k with
    | zero =>
      simp only [pow_one]
      calc gaugeProjL2 S ∘L (transferOpL2 S β ∘L gaugeProjL2 S)
          = gaugeProjL2 S ∘L (gaugeProjL2 S ∘L transferOpL2 S β) := by
            rw [transferOpL2_comm_gaugeProjL2]
        _ = (gaugeProjL2 S ∘L gaugeProjL2 S) ∘L transferOpL2 S β :=
            (ContinuousLinearMap.comp_assoc _ _ _).symm
        _ = gaugeProjL2 S ∘L transferOpL2 S β := by rw [gaugeProjL2_idem]
    | succ m ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ih (by omega)]
      have h1 : gaugeProjL2 S ∘L (transferOpL2 S β ∘L gaugeProjL2 S) =
          gaugeProjL2 S ∘L transferOpL2 S β := by
        rw [transferOpL2_comm_gaugeProjL2, ← ContinuousLinearMap.comp_assoc, gaugeProjL2_idem]
      rw [h1]
      calc (gaugeProjL2 S ∘L transferOpL2 S β) ∘L (gaugeProjL2 S ∘L (transferOpL2 S β) ^ (m + 1))
          = gaugeProjL2 S ∘L ((transferOpL2 S β ∘L gaugeProjL2 S) ∘L (transferOpL2 S β) ^ (m + 1)) := by
            simp only [ContinuousLinearMap.comp_assoc]
        _ = gaugeProjL2 S ∘L ((gaugeProjL2 S ∘L transferOpL2 S β) ∘L (transferOpL2 S β) ^ (m + 1)) := by
            rw [transferOpL2_comm_gaugeProjL2]
        _ = (gaugeProjL2 S ∘L gaugeProjL2 S) ∘L (transferOpL2 S β ∘L ((transferOpL2 S β) ^ (m + 1))) := by
            simp only [ContinuousLinearMap.comp_assoc]
        _ = gaugeProjL2 S ∘L ((transferOpL2 S β) ^ (m + 2)) := by
            rw [gaugeProjL2_idem]
            congr 1
            have h2 : (transferOpL2 S β) ^ (m + 2) =
                transferOpL2 S β ∘L ((transferOpL2 S β) ^ (m + 1)) := by
              rw [pow_succ', ContinuousLinearMap.mul_def]
            rw [h2]
  refine ⟨hcomm R, (hPTP R hR).symm, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : R ≠ 0)
  change gaugeProjL2 S ∘L ((transferOpL2 S β) ^ (k + 1)) =
    (gaugeProjL2 S ∘L transferOpL2 S β) ∘L ((transferOpL2 S β) ^ k)
  rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]

end CanonicalL2Operators

-- ============================================================================
-- Section 4: Exact `R ≥ 2` Operator-Trace Identities, Physical Subspace
--            Compression, and `Tr(P_phys T^R) ≤ Tr_full(T^R)`
-- ============================================================================

section PhysicalOperatorTraceR2

variable (S : SpatialSlice)

/-- **Helper (Seam Cyclic Integral = `∫ g, ∫ U₀, iterKernel S β R U₀ (g · U₀)`):**
For every `R ≥ 1` (`[NeZero R]`), `seamGaugeProjectedCyclicTraceIntegral S β R` equals
`∫ g, (∫ U₀, iterKernel S β R U₀ (gaugeAct S g U₀) ∂(sliceHaar S)) ∂(gaugeHaar S)`. -/
theorem seamGaugeProjectedCyclicTraceIntegral_eq_iterKernel (β : ℝ) (R : ℕ) [NeZero R] :
    seamGaugeProjectedCyclicTraceIntegral S β R =
      ∫ g : GaugeGroup S,
        (∫ U₀ : SpatialConfig S, iterKernel S β R U₀ (gaugeAct S g U₀) ∂(sliceHaar S))
        ∂(gaugeHaar S) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne R)
  unfold seamGaugeProjectedCyclicTraceIntegral
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  have hsplit : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => SpatialConfig S) 0)
      (periodicSliceHaar S (k + 1)) ((sliceHaar S).prod (pathHaar S k)) := by
    unfold periodicSliceHaar pathHaar
    exact measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => sliceHaar S) 0
  -- Pointwise equality of the `Fin (k + 1)` seam product with `openPathWeight * last_seam_kernel`
  have hwt : ∀ (U₀ : SpatialConfig S) (W : Fin k → SpatialConfig S),
      (∏ t : Fin (k + 1),
        wilsonTransferKernel S β
          (Fin.cons (α := fun _ => SpatialConfig S) U₀ W t)
          (seamNextSlice S (k + 1) g (Fin.cons (α := fun _ => SpatialConfig S) U₀ W) t)) =
      openPathWeight S β k (Fin.cons (α := fun _ => SpatialConfig S) U₀ W) *
        wilsonTransferKernel S β
          (Fin.cons (α := fun _ => SpatialConfig S) U₀ W (Fin.last k))
          (gaugeAct S g U₀) := by
    intro U₀ W
    set U : Fin (k + 1) → SpatialConfig S := Fin.cons (α := fun _ => SpatialConfig S) U₀ W
    rw [Fin.prod_univ_castSucc]
    refine congrArg₂ (· * ·) ?_ ?_
    · unfold openPathWeight
      refine Finset.prod_congr rfl fun t _ => ?_
      have h1val : (1 : Fin (k + 1)).val = 1 % (k + 1) := Fin.val_one' (k + 1)
      have ht : t.val < k := t.isLt
      have hk : 1 < k + 1 := by omega
      have hne : t.castSucc + 1 ≠ (0 : Fin (k + 1)) := by
        intro h
        have hv := congrArg Fin.val h
        rw [Fin.val_add, Fin.val_castSucc, h1val, Fin.val_zero,
          Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega)] at hv
        omega
      have hsucc : t.castSucc + 1 = t.succ := by
        ext
        rw [Fin.val_add, Fin.val_castSucc, h1val, Fin.val_succ,
          Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega)]
      unfold seamNextSlice
      rw [if_neg hne, hsucc]
    · have hwrap : Fin.last k + 1 = (0 : Fin (k + 1)) := by
        ext
        rw [Fin.val_add, Fin.val_last, Fin.val_one', Fin.val_zero]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · rw [Nat.mod_eq_of_lt (by omega : 1 < k + 1), Nat.mod_self]
      unfold seamNextSlice
      rw [if_pos hwrap]
      rfl
  have hcons : Measurable (fun p : SpatialConfig S × (Fin k → SpatialConfig S) =>
      Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2) := by
    have heq : (fun p : SpatialConfig S × (Fin k → SpatialConfig S) =>
        Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2) =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => SpatialConfig S) 0).symm := by
      funext p; exact (piFinSuccAbove_zero_symm_eq_cons p).symm
    rw [heq]; exact (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable
  have hint : Integrable (fun p : SpatialConfig S × (Fin k → SpatialConfig S) =>
      ∏ t : Fin (k + 1),
        wilsonTransferKernel S β
          (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2 t)
          (seamNextSlice S (k + 1) g (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2) t))
      ((sliceHaar S).prod (pathHaar S k)) := by
    have hm : Measurable (fun p : SpatialConfig S × (Fin k → SpatialConfig S) =>
        ∏ t : Fin (k + 1),
          wilsonTransferKernel S β
            (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2 t)
            (seamNextSlice S (k + 1) g (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2) t)) := by
      refine Finset.measurable_prod Finset.univ fun t _ => ?_
      unfold seamNextSlice
      split_ifs
      · exact measurable_wilsonTransferKernel_comp S β
          ((measurable_pi_apply t).comp hcons)
          ((measurable_gaugeAct S g).comp ((measurable_pi_apply 0).comp hcons))
      · exact measurable_wilsonTransferKernel_comp S β
          ((measurable_pi_apply t).comp hcons) ((measurable_pi_apply (t + 1)).comp hcons)
    refine Integrable.of_bound hm.aestronglyMeasurable ((kernelCMax S |β|) ^ (k + 1))
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, Finset.abs_prod]
    calc ∏ t : Fin (k + 1), |wilsonTransferKernel S β _ _|
        ≤ ∏ _t : Fin (k + 1), kernelCMax S |β| :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun t _ => by
            rw [abs_of_pos (wilsonTransferKernel_pos S β _ _)]
            exact (wilsonTransferKernel_bounds_abs S β _ _).2
      _ = (kernelCMax S |β|) ^ (k + 1) := by simp
  have hmap : ∫ U : Fin (k + 1) → SpatialConfig S,
        (∏ t : Fin (k + 1), wilsonTransferKernel S β (U t) (seamNextSlice S (k + 1) g U t))
        ∂(periodicSliceHaar S (k + 1)) =
      ∫ p : SpatialConfig S × (Fin k → SpatialConfig S),
        (∏ t : Fin (k + 1),
          wilsonTransferKernel S β
            (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2 t)
            (seamNextSlice S (k + 1) g (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2) t))
        ∂((sliceHaar S).prod (pathHaar S k)) := by
    set F : (Fin (k + 1) → SpatialConfig S) → ℝ := fun U =>
      ∏ t : Fin (k + 1), wilsonTransferKernel S β (U t) (seamNextSlice S (k + 1) g U t)
    have h1 := hsplit.symm.integral_comp' (g := F)
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only [F]
    rw [piFinSuccAbove_zero_symm_eq_cons]
  dsimp only
  rw [hmap, integral_prod _ hint]
  refine integral_congr_ae (Eventually.of_forall fun U₀ => ?_)
  simp_rw [hwt U₀]
  exact pathIntegral_chain_eq_iterKernel S β k U₀ (gaugeAct S g U₀)

/-- **Helper (Trivial-Holonomy Cyclic Integral = `kernelTrace S β R`):** -/
theorem trivialHolonomyCyclicTraceIntegral_eq_kernelTrace (β : ℝ) (R : ℕ) [NeZero R] :
    trivialHolonomyCyclicTraceIntegral S β R = kernelTrace S β R := by
  have h1 : trivialHolonomyCyclicTraceIntegral S β R = Z_periodic S β R := by
    unfold trivialHolonomyCyclicTraceIntegral Z_periodic periodicPathWeight periodicSliceHaar pathHaar
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    refine Finset.prod_congr rfl fun t _ => ?_
    congr 1
    exact congrArg U (Fin.ext (by simp [Fin.val_add]))
  rw [h1]
  exact (Z_periodic_eq_kernelTrace S β R).1

/-- **MAIN THEOREM 1 (Full Unprojected Operator Trace for `R ≥ 2`):**
For every `S : SpatialSlice`, `β : ℝ`, `R ≥ 2` (`[NeZero R]`), and ANY Hilbert basis
`b : HilbertBasis ι ℝ (Lp ℝ 2 (sliceHaar S))`:
1. `Summable (fun i => |⟪b i, ((transferOpL2 S β) ^ R) (b i)⟫|)` (trace-class),
2. `∑' i, ⟪b i, ((transferOpL2 S β) ^ R) (b i)⟫ = trivialHolonomyCyclicKernelIntegral S β R`. -/
theorem full_transferOp_pow_trace_eq_trivialHolonomy (β : ℝ) (R : ℕ) [NeZero R] (hR : 2 ≤ R)
    {ι : Type*} (b : HilbertBasis ι ℝ (Lp ℝ 2 (sliceHaar S))) :
    Summable (fun i => |⟪b i, ((transferOpL2 S β) ^ R) (b i)⟫|) ∧
      ∑' i, ⟪b i, ((transferOpL2 S β) ^ R) (b i)⟫ =
        trivialHolonomyCyclicKernelIntegral S β R := by
  have hRm1 : 1 ≤ R - 1 := by omega
  have hpow : (transferOpL2 S β) ^ R =
      transferOpL2 S β ∘L ((transferOpL2 S β) ^ (R - 1)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : R ≠ 0)
    change (transferOpL2 S β) ^ (m + 1) = transferOpL2 S β ∘L ((transferOpL2 S β) ^ m)
    rw [pow_succ', ContinuousLinearMap.mul_def]
  rw [hpow, transferOpL2_pow_eq_iterKernel S β (R - 1) hRm1, transferOpL2]
  have htr := kernelOp_comp_trace_eq_integral (sliceHaar S)
    (Function.uncurry (wilsonTransferKernel S β))
    (Function.uncurry (iterKernel S β (R - 1)))
    (measurable_wilsonTransferKernel S β)
    (iterKernel_bounds_and_meas S β (R - 1) hRm1).1
    (kernelCMax_pos S |β|).le
    (pow_nonneg (kernelCMax_pos S |β|).le (R - 1))
    (fun U V => by
      dsimp only [Function.uncurry]
      rw [abs_of_pos (wilsonTransferKernel_pos S β U V)]
      exact (wilsonTransferKernel_bounds_abs S β U V).2)
    (fun U V => by
      dsimp only [Function.uncurry]
      have hbd := (iterKernel_bounds_and_meas S β (R - 1) hRm1).2 U V
      have hpos := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) (R - 1)) hbd.1
      rw [abs_of_pos hpos]; exact hbd.2) b
  refine ⟨htr.1, ?_⟩
  rw [htr.2, ← trivialHolonomyCyclicTraceIntegral_eq_kernelIntegral,
    trivialHolonomyCyclicTraceIntegral_eq_kernelTrace, kernelTrace]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only [Function.uncurry]
  have hadd := iterKernel_add S β (R - 1) 1 hRm1 le_rfl U U
  have hR_eq : R - 1 + 1 = R := by omega
  rw [hR_eq] at hadd
  rw [hadd]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  change wilsonTransferKernel S β V U * iterKernel S β (R - 1) U V =
    iterKernel S β (R - 1) U V * iterKernel S β 1 V U
  rw [mul_comm]; rfl

/-- **MAIN THEOREM 2 (Physical Gauge-Projected Operator Trace for `R ≥ 2`):**
For every `S : SpatialSlice`, `β : ℝ`, `R ≥ 2` (`[NeZero R]`), and ANY Hilbert basis
`b : HilbertBasis ι ℝ (Lp ℝ 2 (sliceHaar S))`:
1. `Summable (fun i => |⟪b i, (gaugeProjL2 S ∘L (transferOpL2 S β) ^ R) (b i)⟫|)` (trace-class),
2. `∑' i, ⟪b i, (gaugeProjL2 S ∘L (transferOpL2 S β) ^ R) (b i)⟫ = seamGaugeProjectedCyclicKernelIntegral S β R`. -/
theorem phys_transferOp_pow_trace_eq_seamGauge (β : ℝ) (R : ℕ) [NeZero R] (hR : 2 ≤ R)
    {ι : Type*} (b : HilbertBasis ι ℝ (Lp ℝ 2 (sliceHaar S))) :
    Summable (fun i => |⟪b i, (gaugeProjL2 S ∘L (transferOpL2 S β) ^ R) (b i)⟫|) ∧
      ∑' i, ⟪b i, (gaugeProjL2 S ∘L (transferOpL2 S β) ^ R) (b i)⟫ =
        seamGaugeProjectedCyclicKernelIntegral S β R := by
  have hRm1 : 1 ≤ R - 1 := by omega
  have hord := (gaugeProjL2_comp_transferOpL2_pow_eq_all_orders S β R (by omega)).2.2
  rw [hord, gaugeProjL2_comp_transferOpL2_eq_kernelOp,
    transferOpL2_pow_eq_iterKernel S β (R - 1) hRm1]
  have htr := kernelOp_comp_trace_eq_integral (sliceHaar S)
    (physTransferKernel S β)
    (Function.uncurry (iterKernel S β (R - 1)))
    (measurable_physTransferKernel S β)
    (iterKernel_bounds_and_meas S β (R - 1) hRm1).1
    (kernelCMax_pos S |β|).le
    (pow_nonneg (kernelCMax_pos S |β|).le (R - 1))
    (physTransferKernel_abs_le S β)
    (fun U V => by
      dsimp only [Function.uncurry]
      have hbd := (iterKernel_bounds_and_meas S β (R - 1) hRm1).2 U V
      have hpos := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) (R - 1)) hbd.1
      rw [abs_of_pos hpos]; exact hbd.2) b
  refine ⟨htr.1, ?_⟩
  rw [htr.2, ← seamGaugeProjectedCyclicTraceIntegral_eq_kernelIntegral,
    seamGaugeProjectedCyclicTraceIntegral_eq_iterKernel]
  -- Swap `∫ U, ∫ V, (∫ g, K(V, g · U) ∂gaugeHaar) * iterKernel(R-1)(U, V) ∂μ ∂μ` to `∫ g, ∫ U, iterKernel(R)(U, g·U)`
  have hinner_eq : ∀ U : SpatialConfig S,
      (∫ V, physTransferKernel S β (V, U) * iterKernel S β (R - 1) U V ∂(sliceHaar S)) =
        ∫ g : GaugeGroup S, iterKernel S β R U (gaugeAct S g U) ∂(gaugeHaar S) := by
    intro U
    have hprod_int : Integrable (fun p : SpatialConfig S × GaugeGroup S =>
        wilsonTransferKernel S β p.1 (gaugeAct S p.2 U) * iterKernel S β (R - 1) U p.1)
        ((sliceHaar S).prod (gaugeHaar S)) := by
      have hm : Measurable (fun p : SpatialConfig S × GaugeGroup S =>
          wilsonTransferKernel S β p.1 (gaugeAct S p.2 U) * iterKernel S β (R - 1) U p.1) :=
        ((measurable_wilsonTransferKernel S β).comp
          (measurable_fst.prodMk ((measurable_gaugeAct_left S U).comp measurable_snd))).mul
          ((iterKernel_bounds_and_meas S β (R - 1) hRm1).1.comp
            (measurable_const.prodMk measurable_fst))
      refine Integrable.of_bound hm.aestronglyMeasurable
        (kernelCMax S |β| * (kernelCMax S |β|) ^ (R - 1)) (Eventually.of_forall fun p => ?_)
      have hbd := (iterKernel_bounds_and_meas S β (R - 1) hRm1).2 U p.1
      have hpos := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) (R - 1)) hbd.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonTransferKernel_pos S β _ _),
        abs_of_pos hpos]
      exact mul_le_mul (wilsonTransferKernel_bounds_abs S β _ _).2 hbd.2 hpos.le
        (kernelCMax_pos S |β|).le
    have h1 : (∫ V, physTransferKernel S β (V, U) * iterKernel S β (R - 1) U V ∂(sliceHaar S)) =
        ∫ V, (∫ g, wilsonTransferKernel S β V (gaugeAct S g U) * iterKernel S β (R - 1) U V
          ∂(gaugeHaar S)) ∂(sliceHaar S) := by
      refine integral_congr_ae (Eventually.of_forall fun V => ?_)
      dsimp only
      unfold physTransferKernel
      rw [← integral_mul_const]
    rw [h1, integral_integral_swap hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    dsimp only
    have hadd := iterKernel_add S β (R - 1) 1 hRm1 le_rfl U (gaugeAct S g U)
    have hR_eq : R - 1 + 1 = R := by omega
    rw [hR_eq] at hadd
    rw [hadd]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    dsimp only
    rw [mul_comm]; rfl
  have houter_prod : Integrable (fun p : SpatialConfig S × GaugeGroup S =>
      iterKernel S β R p.1 (gaugeAct S p.2 p.1)) ((sliceHaar S).prod (gaugeHaar S)) := by
    have hm : Measurable (fun p : SpatialConfig S × GaugeGroup S =>
        iterKernel S β R p.1 (gaugeAct S p.2 p.1)) :=
      (iterKernel_bounds_and_meas S β R (by omega)).1.comp
        (measurable_fst.prodMk (measurable_gaugeAct_swap S))
    refine Integrable.of_bound hm.aestronglyMeasurable ((kernelCMax S |β|) ^ R)
      (Eventually.of_forall fun p => ?_)
    have hbd := (iterKernel_bounds_and_meas S β R (by omega)).2 p.1 (gaugeAct S p.2 p.1)
    have hpos := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) R) hbd.1
    rw [Real.norm_eq_abs, abs_of_pos hpos]; exact hbd.2
  have hL : (∫ U, (∫ V, physTransferKernel S β (V, U) *
        Function.uncurry (iterKernel S β (R - 1)) (U, V) ∂(sliceHaar S)) ∂(sliceHaar S)) =
      ∫ U, (∫ g : GaugeGroup S, iterKernel S β R U (gaugeAct S g U) ∂(gaugeHaar S)) ∂(sliceHaar S) :=
    integral_congr_ae (Eventually.of_forall fun U => hinner_eq U)
  rw [hL]
  exact integral_integral_swap houter_prod

-- ----------------------------------------------------------------------------
-- Physical Subspace Compression `physSubspace S` & Trace Inequality
-- ----------------------------------------------------------------------------

/-- The closed gauge-invariant physical subspace `H_phys := {x ∈ L²(sliceHaar S) | P_phys x = x}`. -/
def physSubspace : Submodule ℝ (Lp ℝ 2 (sliceHaar S)) :=
  LinearMap.ker ((ContinuousLinearMap.id ℝ (Lp ℝ 2 (sliceHaar S)) - gaugeProjL2 S).toLinearMap)

lemma mem_physSubspace_iff (x : Lp ℝ 2 (sliceHaar S)) :
    x ∈ physSubspace S ↔ gaugeProjL2 S x = x := by
  change (x - gaugeProjL2 S x = 0) ↔ gaugeProjL2 S x = x
  rw [sub_eq_zero, eq_comm]

instance completeSpace_physSubspace : CompleteSpace (physSubspace S) := by
  have hclosed : IsClosed (physSubspace S : Set (Lp ℝ 2 (sliceHaar S))) :=
    (ContinuousLinearMap.id ℝ (Lp ℝ 2 (sliceHaar S)) - gaugeProjL2 S).isClosed_ker
  exact hclosed.completeSpace_coe

lemma gaugeProjL2_eq_zero_on_orthogonal {x : Lp ℝ 2 (sliceHaar S)} (hx : x ∈ (physSubspace S)ᗮ) :
    gaugeProjL2 S x = 0 := by
  have hmem : gaugeProjL2 S x ∈ physSubspace S := by
    rw [mem_physSubspace_iff]
    exact congrArg (fun T => T x) (gaugeProjL2_idem S)
  have h0 : ⟪gaugeProjL2 S x, x⟫ = 0 := hx (gaugeProjL2 S x) hmem
  have hsq : ‖gaugeProjL2 S x‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, gaugeProjL2_selfAdjoint,
      show gaugeProjL2 S (gaugeProjL2 S x) = gaugeProjL2 S x from
        congrArg (fun T => T x) (gaugeProjL2_idem S),
      real_inner_comm, h0]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- The compressed physical transfer operator `T|_{H_phys} : H_phys →L[ℝ] H_phys`. -/
def physTransferOpL2 (β : ℝ) : physSubspace S →L[ℝ] physSubspace S :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨transferOpL2 S β x.1, by
        rw [mem_physSubspace_iff]
        have hx : gaugeProjL2 S x.1 = x.1 := (mem_physSubspace_iff S x.1).mp x.2
        calc gaugeProjL2 S (transferOpL2 S β x.1)
            = transferOpL2 S β (gaugeProjL2 S x.1) :=
              (congrArg (fun T => T x.1) (transferOpL2_comm_gaugeProjL2 S β)).symm
          _ = transferOpL2 S β x.1 := by rw [hx]⟩
      map_add' := fun x y => Subtype.ext ((transferOpL2 S β).map_add x.1 y.1)
      map_smul' := fun c x => Subtype.ext ((transferOpL2 S β).map_smul c x.1) }
    ‖transferOpL2 S β‖
    (fun x => (transferOpL2 S β).le_opNorm x.1)

lemma physTransferOpL2_pow_coe (β : ℝ) (R : ℕ) (x : physSubspace S) :
    (((physTransferOpL2 S β) ^ R) x : Lp ℝ 2 (sliceHaar S)) = ((transferOpL2 S β) ^ R) x.1 := by
  induction R with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change transferOpL2 S β (((physTransferOpL2 S β) ^ k) x : Lp ℝ 2 (sliceHaar S)) = _
    rw [ih]

/-- Combine a Hilbert basis of `H_phys` and a Hilbert basis of `H_physᗮ` into a Hilbert basis
of `Lp ℝ 2 (sliceHaar S)`. -/
def combinePhysOrthoBasis {ι₁ ι₂ : Type*}
    (b₁ : HilbertBasis ι₁ ℝ (physSubspace S))
    (b₂ : HilbertBasis ι₂ ℝ (physSubspace S)ᗮ) :
    HilbertBasis (ι₁ ⊕ ι₂) ℝ (Lp ℝ 2 (sliceHaar S)) := by
  set v : ι₁ ⊕ ι₂ → Lp ℝ 2 (sliceHaar S) := Sum.elim (fun i => (b₁ i : Lp ℝ 2 (sliceHaar S)))
    (fun j => (b₂ j : Lp ℝ 2 (sliceHaar S)))
  have hortho : Orthonormal ℝ v := by
    refine ⟨fun x => ?_, fun x y hxy => ?_⟩
    · cases x with
      | inl i => exact b₁.orthonormal.1 i
      | inr j => exact b₂.orthonormal.1 j
    · cases x with
      | inl i₁ =>
        cases y with
        | inl i₂ => exact b₁.orthonormal.2 (fun h => hxy (congrArg Sum.inl h))
        | inr j₂ =>
          exact (b₂ j₂).2 (b₁ i₁).1 (b₁ i₁).2
      | inr j₁ =>
        cases y with
        | inl i₂ =>
          rw [real_inner_comm]
          exact (b₂ j₁).2 (b₁ i₂).1 (b₁ i₂).2
        | inr j₂ => exact b₂.orthonormal.2 (fun h => hxy (congrArg Sum.inr h))
  have hspan : (Submodule.span ℝ (Set.range v)).topologicalClosure = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    have hdecomp : x = ((physSubspace S).orthogonalProjectionOnto x : Lp ℝ 2 (sliceHaar S)) +
        ((physSubspace S)ᗮ.orthogonalProjectionOnto x : Lp ℝ 2 (sliceHaar S)) :=
      ((physSubspace S).starProjection_add_starProjection_orthogonal x).symm
    have h1 : ((physSubspace S).orthogonalProjectionOnto x : Lp ℝ 2 (sliceHaar S)) ∈
        (Submodule.span ℝ (Set.range v)).topologicalClosure := by
      have hm1 : (physSubspace S).orthogonalProjectionOnto x ∈
          closure (Submodule.span ℝ (Set.range b₁) : Set (physSubspace S)) := by
        change (physSubspace S).orthogonalProjectionOnto x ∈
          ((Submodule.span ℝ (Set.range b₁)).topologicalClosure : Set (physSubspace S))
        rw [b₁.dense_span]; trivial
      have himg := image_closure_subset_closure_image (f := ((↑) : physSubspace S → Lp ℝ 2 (sliceHaar S)))
        continuous_subtype_val ⟨_, hm1, rfl⟩
      have hsub : ((↑) : physSubspace S → Lp ℝ 2 (sliceHaar S)) ''
          (Submodule.span ℝ (Set.range b₁) : Set (physSubspace S)) ⊆
          (Submodule.span ℝ (Set.range v) : Set (Lp ℝ 2 (sliceHaar S))) := by
        have hmap : Submodule.map (physSubspace S).subtype (Submodule.span ℝ (Set.range b₁)) ≤
            Submodule.span ℝ (Set.range v) := by
          rw [Submodule.map_span]
          refine Submodule.span_mono ?_
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          exact ⟨Sum.inl i, rfl⟩
        exact hmap
      exact closure_mono hsub himg
    have h2 : ((physSubspace S)ᗮ.orthogonalProjectionOnto x : Lp ℝ 2 (sliceHaar S)) ∈
        (Submodule.span ℝ (Set.range v)).topologicalClosure := by
      have hm2 : (physSubspace S)ᗮ.orthogonalProjectionOnto x ∈
          closure (Submodule.span ℝ (Set.range b₂) : Set (physSubspace S)ᗮ) := by
        change (physSubspace S)ᗮ.orthogonalProjectionOnto x ∈
          ((Submodule.span ℝ (Set.range b₂)).topologicalClosure : Set (physSubspace S)ᗮ)
        rw [b₂.dense_span]; trivial
      have himg := image_closure_subset_closure_image (f := ((↑) : (physSubspace S)ᗮ → Lp ℝ 2 (sliceHaar S)))
        continuous_subtype_val ⟨_, hm2, rfl⟩
      have hsub : ((↑) : (physSubspace S)ᗮ → Lp ℝ 2 (sliceHaar S)) ''
          (Submodule.span ℝ (Set.range b₂) : Set (physSubspace S)ᗮ) ⊆
          (Submodule.span ℝ (Set.range v) : Set (Lp ℝ 2 (sliceHaar S))) := by
        have hmap : Submodule.map (physSubspace S)ᗮ.subtype (Submodule.span ℝ (Set.range b₂)) ≤
            Submodule.span ℝ (Set.range v) := by
          rw [Submodule.map_span]
          refine Submodule.span_mono ?_
          rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
          exact ⟨Sum.inr j, rfl⟩
        exact hmap
      exact closure_mono hsub himg
    rw [hdecomp]
    exact Submodule.add_mem _ h1 h2
  exact HilbertBasis.mk hortho hspan.ge

lemma combinePhysOrthoBasis_inl {ι₁ ι₂ : Type*}
    (b₁ : HilbertBasis ι₁ ℝ (physSubspace S))
    (b₂ : HilbertBasis ι₂ ℝ (physSubspace S)ᗮ) (i : ι₁) :
    combinePhysOrthoBasis S b₁ b₂ (Sum.inl i) = (b₁ i : Lp ℝ 2 (sliceHaar S)) := by
  simp [combinePhysOrthoBasis, HilbertBasis.coe_mk]

lemma combinePhysOrthoBasis_inr {ι₁ ι₂ : Type*}
    (b₁ : HilbertBasis ι₁ ℝ (physSubspace S))
    (b₂ : HilbertBasis ι₂ ℝ (physSubspace S)ᗮ) (j : ι₂) :
    combinePhysOrthoBasis S b₁ b₂ (Sum.inr j) = (b₂ j : Lp ℝ 2 (sliceHaar S)) := by
  simp [combinePhysOrthoBasis, HilbertBasis.coe_mk]

/-- **MAIN THEOREM 3 (Compressed Physical Subspace Operator Trace for `R ≥ 2`):**
For every `S : SpatialSlice`, `β : ℝ`, `R ≥ 2` (`[NeZero R]`), and ANY Hilbert basis
`b_phys : HilbertBasis ι_phys ℝ (physSubspace S)`:
1. `Summable (fun i => |⟪b_phys i, ((physTransferOpL2 S β) ^ R) (b_phys i)⟫|)`,
2. `∑' i, ⟪b_phys i, ((physTransferOpL2 S β) ^ R) (b_phys i)⟫ = seamGaugeProjectedCyclicKernelIntegral S β R`. -/
theorem physSubspace_transferOp_pow_trace_eq_seamGauge (β : ℝ) (R : ℕ) [NeZero R] (hR : 2 ≤ R)
    {ι_phys : Type*} (b_phys : HilbertBasis ι_phys ℝ (physSubspace S)) :
    Summable (fun i => |⟪b_phys i, ((physTransferOpL2 S β) ^ R) (b_phys i)⟫|) ∧
      ∑' i, ⟪b_phys i, ((physTransferOpL2 S β) ^ R) (b_phys i)⟫ =
        seamGaugeProjectedCyclicKernelIntegral S β R := by
  obtain ⟨w_perp, b_perp, _⟩ := exists_hilbertBasis ℝ (physSubspace S)ᗮ
  obtain ⟨b, hb_inl, hb_inr⟩ :
      ∃ b : HilbertBasis (ι_phys ⊕ w_perp) ℝ (Lp ℝ 2 (sliceHaar S)),
        (∀ i, b (Sum.inl i) = (b_phys i : Lp ℝ 2 (sliceHaar S))) ∧
        (∀ j, b (Sum.inr j) = (b_perp j : Lp ℝ 2 (sliceHaar S))) :=
    ⟨combinePhysOrthoBasis S b_phys b_perp,
      combinePhysOrthoBasis_inl S b_phys b_perp,
      combinePhysOrthoBasis_inr S b_phys b_perp⟩
  have htr := phys_transferOp_pow_trace_eq_seamGauge S β R hR b
  have hval_inl : ∀ i : ι_phys,
      ⟪b (Sum.inl i), (gaugeProjL2 S ∘L (transferOpL2 S β) ^ R) (b (Sum.inl i))⟫ =
        ⟪b_phys i, ((physTransferOpL2 S β) ^ R) (b_phys i)⟫ := by
    intro i
    rw [hb_inl i, ContinuousLinearMap.comp_apply, ← physTransferOpL2_pow_coe S β R (b_phys i),
      (mem_physSubspace_iff S _).mp (((physTransferOpL2 S β) ^ R) (b_phys i)).2,
      ← Submodule.coe_inner]
  have hval_inr : ∀ j : w_perp,
      ⟪b (Sum.inr j), (gaugeProjL2 S ∘L (transferOpL2 S β) ^ R) (b (Sum.inr j))⟫ = 0 := by
    intro j
    rw [(gaugeProjL2_comp_transferOpL2_pow_eq_all_orders S β R (by omega)).1,
      ContinuousLinearMap.comp_apply, hb_inr j,
      gaugeProjL2_eq_zero_on_orthogonal S (b_perp j).2, map_zero, inner_zero_right]
  have hsumm_inl : Summable (fun i => |⟪b_phys i, ((physTransferOpL2 S β) ^ R) (b_phys i)⟫|) := by
    have h1 := htr.1.comp_injective Sum.inl_injective
    exact h1.congr fun i => congrArg abs (hval_inl i)
  refine ⟨hsumm_inl, ?_⟩
  have hF : Summable (fun x : ι_phys ⊕ w_perp =>
      ⟪b x, (gaugeProjL2 S ∘L (transferOpL2 S β) ^ R) (b x)⟫) := Summable.of_abs htr.1
  have hsp : ∑' x : ι_phys ⊕ w_perp,
        ⟪b x, (gaugeProjL2 S ∘L (transferOpL2 S β) ^ R) (b x)⟫ =
      (∑' i : ι_phys, ⟪b (Sum.inl i), (gaugeProjL2 S ∘L (transferOpL2 S β) ^ R) (b (Sum.inl i))⟫) +
      (∑' j : w_perp, ⟪b (Sum.inr j), (gaugeProjL2 S ∘L (transferOpL2 S β) ^ R) (b (Sum.inr j))⟫) :=
    (hF.comp_injective Sum.inl_injective).tsum_sum (hF.comp_injective Sum.inr_injective)
  rw [← htr.2, hsp, tsum_congr hval_inr, tsum_zero, add_zero]
  exact tsum_congr fun i => (hval_inl i).symm

/-- **MAIN THEOREM 4A (Physical Trace ≤ Full Trace for ALL `R ≥ 2` and `β ≥ 0`):**
By OS positivity (`transferOpL2_inner_nonneg`), self-adjointness, commutation, and the
`R ≥ 2` operator-trace identities:
`seamGaugeProjectedCyclicKernelIntegral S β R ≤ trivialHolonomyCyclicKernelIntegral S β R`. -/
theorem seamGauge_le_trivialHolonomy_of_nonneg {β : ℝ} (hβ : 0 ≤ β) (R : ℕ) [NeZero R] (hR : 2 ≤ R) :
    seamGaugeProjectedCyclicKernelIntegral S β R ≤ trivialHolonomyCyclicKernelIntegral S β R := by
  obtain ⟨w_phys, b_phys, _⟩ := exists_hilbertBasis ℝ (physSubspace S)
  obtain ⟨w_perp, b_perp, _⟩ := exists_hilbertBasis ℝ (physSubspace S)ᗮ
  set b := combinePhysOrthoBasis S b_phys b_perp
  have hfull := full_transferOp_pow_trace_eq_trivialHolonomy S β R hR b
  have hphys := phys_transferOp_pow_trace_eq_seamGauge S β R hR b
  rw [← hfull.2, ← hphys.2]
  have hTpow_nonneg : ∀ (n : ℕ) (x : Lp ℝ 2 (sliceHaar S)),
      0 ≤ ⟪x, ((transferOpL2 S β) ^ n) x⟫ := by
    intro n x
    have hpow_sa : ∀ (k : ℕ) (u v : Lp ℝ 2 (sliceHaar S)),
        ⟪((transferOpL2 S β) ^ k) u, v⟫ = ⟪u, ((transferOpL2 S β) ^ k) v⟫ := by
      intro k
      induction k with
      | zero => intro u v; rfl
      | succ m ih =>
        intro u v
        calc ⟪((transferOpL2 S β) ^ (m + 1)) u, v⟫
            = ⟪((transferOpL2 S β) ^ m) (transferOpL2 S β u), v⟫ := by
              rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
          _ = ⟪transferOpL2 S β u, ((transferOpL2 S β) ^ m) v⟫ := ih _ _
          _ = ⟪u, transferOpL2 S β (((transferOpL2 S β) ^ m) v)⟫ := transferOpL2_selfAdjoint S β _ _
          _ = ⟪u, ((transferOpL2 S β) ^ (m + 1)) v⟫ := by
              rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · have hsq : ⟪x, ((transferOpL2 S β) ^ (2 * m)) x⟫ =
          ‖((transferOpL2 S β) ^ m) x‖ ^ 2 := by
        rw [two_mul, pow_add, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ← hpow_sa m,
          real_inner_self_eq_norm_sq]
      rw [hsq]; exact sq_nonneg _
    · have hodd : ⟪x, ((transferOpL2 S β) ^ (2 * m + 1)) x⟫ =
          ⟪((transferOpL2 S β) ^ m) x, transferOpL2 S β (((transferOpL2 S β) ^ m) x)⟫ := by
        rw [two_mul, add_assoc, pow_add, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ← hpow_sa m, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      rw [hodd]
      exact transferOpL2_inner_nonneg S hβ _
  have hle_pt : ∀ k : w_phys ⊕ w_perp,
      ⟪b k, (gaugeProjL2 S ∘L (transferOpL2 S β) ^ R) (b k)⟫ ≤
        ⟪b k, ((transferOpL2 S β) ^ R) (b k)⟫ := by
    intro k
    cases k with
    | inl i =>
      simp only [b, combinePhysOrthoBasis_inl, ContinuousLinearMap.comp_apply]
      rw [← physTransferOpL2_pow_coe S β R (b_phys i),
        (mem_physSubspace_iff S _).mp (((physTransferOpL2 S β) ^ R) (b_phys i)).2]
    | inr j =>
      have h0 : ⟪b (Sum.inr j), (gaugeProjL2 S ∘L (transferOpL2 S β) ^ R) (b (Sum.inr j))⟫ = 0 := by
        rw [(gaugeProjL2_comp_transferOpL2_pow_eq_all_orders S β R (by omega)).1]
        simp only [b, combinePhysOrthoBasis_inr, ContinuousLinearMap.comp_apply]
        rw [gaugeProjL2_eq_zero_on_orthogonal S (b_perp j).2, map_zero, inner_zero_right]
      rw [h0]
      exact hTpow_nonneg R (b (Sum.inr j))
  exact (Summable.of_abs hphys.1).tsum_le_tsum hle_pt (Summable.of_abs hfull.1)

/-- **MAIN THEOREM 4B (Physical Trace ≤ Full Trace for Even `R = 2 * m`, ALL `β : ℝ`):**
Even without `β ≥ 0`, `⟪x, T^{2m} x⟫ = ‖T^m x‖² ≥ 0` holds for every real `β`. -/
theorem seamGauge_le_trivialHolonomy_of_even (β : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    haveI : NeZero (2 * m) := ⟨by omega⟩
    seamGaugeProjectedCyclicKernelIntegral S β (2 * m) ≤
      trivialHolonomyCyclicKernelIntegral S β (2 * m) := by
  haveI : NeZero (2 * m) := ⟨by omega⟩
  obtain ⟨w_phys, b_phys, _⟩ := exists_hilbertBasis ℝ (physSubspace S)
  obtain ⟨w_perp, b_perp, _⟩ := exists_hilbertBasis ℝ (physSubspace S)ᗮ
  set b := combinePhysOrthoBasis S b_phys b_perp
  have hfull := full_transferOp_pow_trace_eq_trivialHolonomy S β (2 * m) (by omega) b
  have hphys := phys_transferOp_pow_trace_eq_seamGauge S β (2 * m) (by omega) b
  rw [← hfull.2, ← hphys.2]
  have hpow_sa : ∀ (k : ℕ) (u v : Lp ℝ 2 (sliceHaar S)),
      ⟪((transferOpL2 S β) ^ k) u, v⟫ = ⟪u, ((transferOpL2 S β) ^ k) v⟫ := by
    intro k
    induction k with
    | zero => intro u v; rfl
    | succ r ih =>
      intro u v
      calc ⟪((transferOpL2 S β) ^ (r + 1)) u, v⟫
          = ⟪((transferOpL2 S β) ^ r) (transferOpL2 S β u), v⟫ := by
            rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        _ = ⟪transferOpL2 S β u, ((transferOpL2 S β) ^ r) v⟫ := ih _ _
        _ = ⟪u, transferOpL2 S β (((transferOpL2 S β) ^ r) v)⟫ := transferOpL2_selfAdjoint S β _ _
        _ = ⟪u, ((transferOpL2 S β) ^ (r + 1)) v⟫ := by
            rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hle_pt : ∀ k : w_phys ⊕ w_perp,
      ⟪b k, (gaugeProjL2 S ∘L (transferOpL2 S β) ^ (2 * m)) (b k)⟫ ≤
        ⟪b k, ((transferOpL2 S β) ^ (2 * m)) (b k)⟫ := by
    intro k
    cases k with
    | inl i =>
      simp only [b, combinePhysOrthoBasis_inl, ContinuousLinearMap.comp_apply]
      rw [← physTransferOpL2_pow_coe S β (2 * m) (b_phys i),
        (mem_physSubspace_iff S _).mp (((physTransferOpL2 S β) ^ (2 * m)) (b_phys i)).2]
    | inr j =>
      have h0 : ⟪b (Sum.inr j), (gaugeProjL2 S ∘L (transferOpL2 S β) ^ (2 * m)) (b (Sum.inr j))⟫ = 0 := by
        rw [(gaugeProjL2_comp_transferOpL2_pow_eq_all_orders S β (2 * m) (by omega)).1]
        simp only [b, combinePhysOrthoBasis_inr, ContinuousLinearMap.comp_apply]
        rw [gaugeProjL2_eq_zero_on_orthogonal S (b_perp j).2, map_zero, inner_zero_right]
      rw [h0, two_mul, pow_add, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ← hpow_sa m,
        real_inner_self_eq_norm_sq]
      exact sq_nonneg _
  exact (Summable.of_abs hphys.1).tsum_le_tsum hle_pt (Summable.of_abs hfull.1)

end PhysicalOperatorTraceR2

end

end MathIR.YM.SU2PhysicalTransferOperatorTrace

#print axioms MathIR.YM.SU2PhysicalTransferOperatorTrace.countable_of_orthonormal
#print axioms MathIR.YM.SU2PhysicalTransferOperatorTrace.kernelOp_hs_norm_sq
#print axioms MathIR.YM.SU2PhysicalTransferOperatorTrace.kernelOp_comp_trace_eq_integral
#print axioms MathIR.YM.SU2PhysicalTransferOperatorTrace.transferOpL2_selfAdjoint
#print axioms MathIR.YM.SU2PhysicalTransferOperatorTrace.transferOpL2_inner_nonneg
#print axioms MathIR.YM.SU2PhysicalTransferOperatorTrace.transferOpL2_pow_eq_iterKernel
#print axioms MathIR.YM.SU2PhysicalTransferOperatorTrace.gaugeProjL2_idem
#print axioms MathIR.YM.SU2PhysicalTransferOperatorTrace.gaugeProjL2_selfAdjoint
#print axioms MathIR.YM.SU2PhysicalTransferOperatorTrace.transferOpL2_comm_gaugeProjL2
#print axioms MathIR.YM.SU2PhysicalTransferOperatorTrace.physTransferKernel_eq_left
#print axioms MathIR.YM.SU2PhysicalTransferOperatorTrace.physTransferKernel_symm
#print axioms MathIR.YM.SU2PhysicalTransferOperatorTrace.gaugeProjL2_comp_transferOpL2_eq_kernelOp
#print axioms MathIR.YM.SU2PhysicalTransferOperatorTrace.gaugeProjL2_comp_transferOpL2_pow_eq_all_orders
#print axioms MathIR.YM.SU2PhysicalTransferOperatorTrace.full_transferOp_pow_trace_eq_trivialHolonomy
#print axioms MathIR.YM.SU2PhysicalTransferOperatorTrace.phys_transferOp_pow_trace_eq_seamGauge
#print axioms MathIR.YM.SU2PhysicalTransferOperatorTrace.physSubspace_transferOp_pow_trace_eq_seamGauge
#print axioms MathIR.YM.SU2PhysicalTransferOperatorTrace.seamGauge_le_trivialHolonomy_of_nonneg
#print axioms MathIR.YM.SU2PhysicalTransferOperatorTrace.seamGauge_le_trivialHolonomy_of_even
