import NovemberBridge.NativeWardForwardBandMass
import NovemberBridge.NativeWardVacuumForwardBand
import NovemberBridge.WilsonMarkedShorterPeriod
import NovemberBridge.WilsonShorterIncomingShell

/-! The sharp Ward band estimate on the actual energy increments of a
fitted Wilson cylinder, measured with its lattice spacing. -/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.NativeWardPhysicalEnergyBand

open MeasureTheory Set Filter
open NativeWardForwardBandMass NativeWardTraceWord WilsonClippedWindowMeasure
  WilsonThermalTransitionWindow ReflectedSlabTransferTrace WilsonComplexSlabThermalDecrement
open NativeWardVacuumForwardBand WilsonMarkedShorterPeriod
open WilsonShorterIncomingShell
open MathIR.YM.OsterwalderSeiler
open scoped NNReal Topology

private theorem clippedRatioPoint_pow_one {ι : Type*} (D : SpectralPairData ι)
    (s : ℕ) (i j : ι) :
    clippedRatioPoint D s i j = (clippedRatioPoint D 1 i j) ^ s := by
  let r := D.ρ j / D.ρ i
  have hr : 0 ≤ r := div_nonneg (D.ρ_nonneg j) (D.ρ_nonneg i)
  unfold clippedRatioPoint
  change min 1 (r ^ s) = (min 1 (r ^ 1)) ^ s
  rw [pow_one]
  by_cases h : r ≤ 1
  · rw [min_eq_right h, min_eq_right (pow_le_one₀ hr h)]
  · have h' : 1 ≤ r := (le_of_not_ge h)
    rw [min_eq_left h', min_eq_left (one_le_pow₀ h'), one_pow]

private theorem clippedRatioMeasure_map_pow {ι : Type*} [DecidableEq ι]
    (D : SpectralPairData ι) (R d s : ℕ) (Z : ℝ) :
    (clippedRatioMeasure D R d 1 Z).map (fun x => x ^ s) = clippedRatioMeasure D R d s Z := by
  have hf : Measurable (fun x : ℝ => x ^ s) := (continuous_id.pow s).measurable
  unfold clippedRatioMeasure
  rw [Measure.map_sum hf.aemeasurable]
  congr 1
  funext i
  rw [Measure.map_sum hf.aemeasurable]
  congr 1
  funext j
  rw [Measure.map_smul, Measure.map_dirac' hf]
  change ENNReal.ofReal (pairWeight D R d i j / Z) • Measure.dirac ((clippedRatioPoint D 1 i j) ^ s) = _
  rw [← clippedRatioPoint_pow_one D s i j]

/-- Stride snapping changes each atom by a power, with no change of
normalized Wilson weights or of the fitted mark. -/
theorem nativeClippedRatioMeasure_map_pow
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}
    (mark : ComplexSlabMark (NovSpatialTorus l) w) (d s : ℕ) :
    (nativeClippedRatioMeasure l hβ mark d 1).map (fun x => x ^ s) =
      nativeClippedRatioMeasure l hβ mark d s := by
  have hf : Measurable (fun x : ℝ => x ^ s) := (continuous_id.pow s).measurable
  unfold nativeClippedRatioMeasure
  rw [Measure.map_add _ _ hf,
    clippedRatioMeasure_map_pow, clippedRatioMeasure_map_pow]

/-- The finite forward energy increments in physical units. The strict
one-step ratio restriction removes backwards and diagonal atoms at one
and removes zero ratios, which represent no finite positive increment. -/
def nativeForwardEnergyMeasure
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}
    (mark : ComplexSlabMark (NovSpatialTorus l) w) (d : ℕ) (a : ℝ) : Measure ℝ :=
  ((nativeClippedRatioMeasure l hβ mark d 1).restrict (Ioo 0 1)).map
    (fun x => -Real.log x / a)

private theorem preimage_energy_inter_open {a L U : ℝ} (ha : 0 < a) (hL : 0 < L) :
    (fun x : ℝ => -Real.log x / a) ⁻¹' Icc L U ∩ Ioo 0 1 = forwardRatioBand a L U := by
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_Icc, mem_Ioo, forwardRatioBand]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, hx, _⟩
    constructor
    · apply (Real.le_log_iff_exp_le hx).mp
      have h₂' := (div_le_iff₀ ha).mp h₂
      linarith only [h₂', mul_comm a U]
    · apply (Real.log_le_iff_le_exp hx).mp
      have h₁' := (le_div_iff₀ ha).mp h₁
      linarith only [h₁', mul_comm a L]
  · rintro ⟨h₁, h₂⟩
    have hx := (Real.exp_pos _).trans_le h₁
    refine ⟨⟨(le_div_iff₀ ha).mpr ?_, (div_le_iff₀ ha).mpr ?_⟩, hx, ?_⟩
    · have h₂' := (Real.log_le_iff_le_exp hx).mpr h₂
      linarith only [h₂', mul_comm a L]
    · have h₁' := (Real.le_log_iff_exp_le hx).mpr h₁
      linarith only [h₁', mul_comm a U]
    · exact h₂.trans_lt (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hL))

/-- Exact equality of the physical-energy and snapped-stride band masses.
The stride in the transfer ratio is the actual value s times a. -/
theorem nativeForwardEnergyMeasure_Icc_eq_ratioBand
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}
    (mark : ComplexSlabMark (NovSpatialTorus l) w) (d : ℕ)
    {a L U : ℝ} (ha : 0 < a) (hL : 0 < L) {s : ℕ} (hs : s ≠ 0) :
    nativeForwardEnergyMeasure l hβ mark d a (Icc L U) =
      nativeClippedRatioMeasure l hβ mark d s (forwardRatioBand ((s : ℝ) * a) L U) := by
  have hm : Measurable (fun x : ℝ => -Real.log x / a) := Real.measurable_log.neg.div_const _
  have hf : Measurable (fun x : ℝ => x ^ s) := (continuous_id.pow s).measurable
  rw [nativeForwardEnergyMeasure, Measure.map_apply hm measurableSet_Icc,
    Measure.restrict_apply (hm measurableSet_Icc), preimage_energy_inter_open ha hL,
    ← nativeClippedRatioMeasure_map_pow l hβ mark d s,
    Measure.map_apply hf (show MeasurableSet (forwardRatioBand ((s : ℝ) * a) L U) from measurableSet_Icc)]
  have heq (E : ℝ) : Real.exp (-((s : ℝ) * a) * E) = Real.exp (-a * E) ^ s := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  apply measure_congr
  filter_upwards [ae_iff.mpr (nativeClippedRatioMeasure_support l hβ mark d 1)] with x hx
  change x ∈ Icc (0 : ℝ) 1 at hx
  apply propext
  change (x ∈ forwardRatioBand a L U) ↔ (x ^ s ∈ forwardRatioBand ((s : ℝ) * a) L U)
  simp only [forwardRatioBand, mem_Icc, heq, pow_le_pow_iff_left₀ (Real.exp_pos _).le hx.1 hs,
    pow_le_pow_iff_left₀ hx.1 (Real.exp_pos _).le hs]

/-- In the mesh limit, a fixed physical shell is included in a stride
shell with the same lower endpoint and an arbitrarily small upper padding.
The padding can be chosen to preserve the sharp shell bound to given slack. -/
theorem exists_physicalEnergyBand_upper_padding {g : YangMills.GaugeGroup}
    (W : YangMills.WilsonFamily g) {τ : ℝ≥0} (hτ : 0 < τ)
    {B M₀ t L U ε : ℝ} (hL : 0 < L) (hUM : U < M₀) (hε : 0 < ε) :
    ∃ U' : ℝ, U < U' ∧ U' < M₀ ∧
      B * U' ^ 2 * Real.exp (-(2 * t) * L) < B * U ^ 2 * Real.exp (-(2 * t) * L) + ε ∧
      ∀ᶠ N in atTop,
        let s := ⌈(τ : ℝ) / W.mesh N⌉₊
        s ≠ 0 ∧ forwardRatioBand ((s : ℝ) * W.mesh N) L U ⊆ forwardRatioBand τ L U' := by
  have hτ' : 0 < (τ : ℝ) := by exact_mod_cast hτ
  have hmesh (N : ℕ) : 0 < W.mesh N := by unfold YangMills.WilsonFamily.mesh; positivity
  let σ (N : ℕ) := (⌈(τ : ℝ) / W.mesh N⌉₊ : ℝ) * W.mesh N
  have hstride : Tendsto σ atTop (𝓝 (τ : ℝ)) := by
    refine (latticeTimeShift_ceiling_tendsto W τ).congr fun N => ?_
    have hcast := Int.natCast_ceil_eq_ceil (div_nonneg hτ'.le (hmesh N).le)
    dsimp [σ]
    rw [← hcast, Int.cast_natCast]
  have hstride_ge (N : ℕ) : (τ : ℝ) ≤ σ N :=
    (div_le_iff₀ (hmesh N)).mp (Nat.le_ceil _)
  let bound (δ : ℝ) := B * (U + δ) ^ 2 * Real.exp (-(2 * t) * L)
  have hcont : Continuous bound := by
    unfold bound
    fun_prop
  obtain ⟨ρ, hρ, hρbound⟩ :=
    Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) (ε) hε
  let δ := min ρ (M₀ - U) / 2
  have hmin : 0 < min ρ (M₀ - U) := lt_min hρ (sub_pos.mpr hUM)
  have hδ : 0 < δ := half_pos hmin
  have hδmin : δ < min ρ (M₀ - U) := half_lt_self hmin
  let U' := U + δ
  have hUU' : U < U' := lt_add_of_pos_right _ hδ
  have hU'M : U' < M₀ := (lt_sub_iff_add_lt'.mp (hδmin.trans_le (min_le_right _ _)))
  have hclose := hρbound (x := δ) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.le]
    exact hδmin.trans_le (min_le_left _ _))
  have hbound : bound δ < bound 0 + ε := by
    rw [Real.dist_eq] at hclose
    linarith only [(abs_lt.mp hclose).2]
  have hσU := (hstride.mul_const U).eventually_lt_const
    (mul_lt_mul_of_pos_left hUU' hτ')
  have hbound' : B * U' ^ 2 * Real.exp (-(2 * t) * L) <
      B * U ^ 2 * Real.exp (-(2 * t) * L) + ε := by
    simpa only [bound, U', add_zero] using hbound
  refine ⟨U', hUU', hU'M, hbound', hσU.mono fun N hNσ => ?_⟩
  let s := ⌈(τ : ℝ) / W.mesh N⌉₊
  have hs : s ≠ 0 := by
    intro hz
    have h := hstride_ge N
    change (τ : ℝ) ≤ (s : ℝ) * W.mesh N at h
    rw [hz, Nat.cast_zero, zero_mul] at h
    exact (not_lt_of_ge h) hτ'
  refine ⟨hs, fun x hx => ?_⟩
  change x ∈ forwardRatioBand (σ N) L U at hx
  exact ⟨(Real.exp_le_exp.mpr (by linarith only [hNσ])).trans hx.1,
    hx.2.trans (Real.exp_le_exp.mpr (by
      have h := mul_le_mul_of_nonneg_right (hstride_ge N) hL.le
      linarith only [h]))⟩

/-- The original normalized physical shell mass is bounded by a larger
stride shell of the same mark, including when the mark is OS-reflected. -/
theorem nativeForwardEnergyMeasure_Icc_real_le_ratioBand
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}
    (mark : ComplexSlabMark (NovSpatialTorus l) w) {d s : ℕ}
    (hfit : 2 * w + d + 2 ≤ l.val)
    {a τ L U U' : ℝ} (ha : 0 < a) (hL : 0 < L) (hs : s ≠ 0)
    (hSub : forwardRatioBand ((s : ℝ) * a) L U ⊆ forwardRatioBand τ L U') :
    (nativeForwardEnergyMeasure l hβ mark d a).real (Icc L U) ≤
      (nativeClippedRatioMeasure l hβ mark d s).real (forwardRatioBand τ L U') := by
  haveI : IsFiniteMeasure (nativeClippedRatioMeasure l hβ mark d s) :=
    nativeClippedRatioMeasure_isFinite l hβ mark hfit s
  rw [measureReal_def, nativeForwardEnergyMeasure_Icc_eq_ratioBand l hβ mark d ha hL hs]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hSub)

/-- On each fixed closed positive shell in actual physical energy the
fitted Wilson mark obeys the sharp quadratic and anchor estimate. The
ordered mesh limit absorbs the one-sided stride rounding. -/
theorem eventually_matched_nativeWard_physicalEnergyBand_le_quadratic_exp
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (hβ : ∀ N J, 0 ≤ (YangMills.wilsonFamily C).beta N J) :
    ∃ B M₀ : ℝ, 0 ≤ B ∧ 0 < M₀ ∧
      ∀ (t τ : ℝ≥0) (ht : 0 < t), 0 < τ →
        ∀ (horizon : ℕ) (L U : ℝ), 0 < L → L ≤ U → U < M₀ → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ j in atTop, ∀ᶠ N in atTop,
          let J := (periods ∘ (refine periods hp).indices) j
          let W := YangMills.wilsonFamily C
          let l := W.period J * W.denominator N
          let s := ⌈(τ : ℝ) / W.mesh N⌉₊
          ∃ (w d : ℕ) (mark : ComplexSlabMark (NovSpatialTorus l) w),
            3 ≤ l.val ∧ 2 ≤ d ∧ 2 * w + d + max 3 horizon * s + 2 ≤ l.val ∧
            (∀ n ≤ max 3 horizon, alignedNativeWordMoment (nativeWardTraceWord F t ht) τ n J N =
              nativeComplexSlabRay l (W.beta N J) mark d s n) ∧
            (nativeForwardEnergyMeasure l (hβ N J) mark d (W.mesh N)).real (Icc L U) <
              B * U ^ 2 * Real.exp (-(2 * (t : ℝ)) * L) + ε := by
  obtain ⟨B, M₀, hB, hM₀, hBand⟩ :=
    eventually_matched_nativeWard_forwardBand_le_quadratic_exp F matched hg hp hChosen hβ
  refine ⟨B, M₀, hB, hM₀, fun t τ ht hτ horizon L U hL hLU hUM ε hε => ?_⟩
  let W := YangMills.wilsonFamily C
  obtain ⟨U', hUU', hU'M, hbound, hPadding⟩ :=
    exists_physicalEnergyBand_upper_padding W hτ (B := B) (t := t) hL hUM (half_pos hε)
  refine (hBand t τ ht hτ horizon L U' hL (hLU.trans hUU'.le) hU'M (ε / 2)
    (half_pos hε)).mono fun j hj => (hj.and hPadding).mono fun N hN => ?_
  let J := (periods ∘ (refine periods hp).indices) j
  let l := W.period J * W.denominator N
  let s := ⌈(τ : ℝ) / W.mesh N⌉₊
  obtain ⟨⟨w, d, mark, hl, hd, hfit, hread, hMass⟩, hs, hSub⟩ := hN
  change 2 * w + d + max 3 horizon * s + 2 ≤ l.val at hfit
  have ha : 0 < W.mesh N := by unfold W YangMills.WilsonFamily.mesh; positivity
  have hMono := nativeForwardEnergyMeasure_Icc_real_le_ratioBand l (hβ N J) mark
    (d := d) (by omega) ha hL hs hSub
  refine ⟨w, d, mark, hl, hd, hfit, hread, hMono.trans_lt (hMass.trans ?_)⟩
  linarith only [hbound]


private theorem clippedRatioPoint_mem_soft_iff {ι : Type*} (D : SpectralPairData ι)
    (i j : ι) :
    clippedRatioPoint D 1 i j ∈ Ioo D.q 1 ↔
      D.q * D.ρ i < D.ρ j ∧ D.ρ j < D.ρ i := by
  by_cases hi : D.ρ i = 0
  · simp [clippedRatioPoint, hi, not_lt_of_ge (D.ρ_nonneg j), not_lt_of_ge D.q_nonneg]
  · have hpos := lt_of_le_of_ne (D.ρ_nonneg i) (Ne.symm hi)
    unfold clippedRatioPoint
    rw [pow_one, mem_Ioo, lt_min_iff, min_lt_iff]
    simp only [lt_self_iff_false, false_or, lt_div_iff₀ hpos, div_lt_iff₀ hpos, one_mul]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h =>
      ⟨⟨(mul_lt_mul_iff_right₀ hpos).mp (by
      simpa only [mul_comm D.q (D.ρ i), mul_one] using h.1.trans h.2),
        h.1⟩, h.2⟩⟩

private theorem clippedRatioMeasure_soft_eq_transitionWindow {ι : Type*} [DecidableEq ι]
    (D : SpectralPairData ι) {L d : ℕ} (hfit : 2 ≤ L - d) {Z : ℝ} (hZ : 0 ≤ Z) :
    clippedRatioMeasure D L d 1 Z (Ioo D.q 1) = ENNReal.ofReal (transitionWindow D L d Z) := by
  let A (i j : ι) := transitionWeight D L d i j / Z
  have hW0 (i j : ι) : 0 ≤ transitionWeight D L d i j := by
    unfold transitionWeight
    split_ifs <;> first | exact pairWeight_nonneg D L d i j | exact le_rfl
  have hW (i j : ι) : transitionWeight D L d i j ≤ pairWeight D L d i j := by
    unfold transitionWeight
    split_ifs <;> first | exact le_rfl | exact pairWeight_nonneg D L d i j
  have ha (i j : ι) : 0 ≤ A i j := div_nonneg (hW0 i j) hZ
  have hs (i : ι) : Summable (A i) :=
    ((summable_pairWeight_row D L d i).of_nonneg_of_le (hW0 i) (hW i)).div_const Z
  have hS : Summable (fun i => ∑' j, A i j) :=
    ((summable_pairWeight_outer D hfit).div_const Z).of_nonneg_of_le
      (fun i => tsum_nonneg (ha i)) (fun i => by
        rw [← tsum_div_const]
        exact (hs i).tsum_le_tsum (fun j => div_le_div_of_nonneg_right (hW i j) hZ)
          ((summable_pairWeight_row D L d i).div_const Z))
  unfold clippedRatioMeasure
  simp only [Measure.sum_apply _ measurableSet_Ioo, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Ioo]
  have hterm (i j : ι) :
      ENNReal.ofReal (pairWeight D L d i j / Z) *
        (Ioo D.q 1).indicator 1 (clippedRatioPoint D 1 i j) = ENNReal.ofReal (A i j) := by
    by_cases h : D.q * D.ρ i < D.ρ j ∧ D.ρ j < D.ρ i
    · simp [A, transitionWeight, h, (clippedRatioPoint_mem_soft_iff D i j).mpr h]
    · simp [A, transitionWeight, h, mt (clippedRatioPoint_mem_soft_iff D i j).mp h]
  simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (ha _) (hs _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => tsum_nonneg (ha i)) hS]
  congr 1
  simp only [A, transitionWindow, tsum_div_const]

private theorem preimage_softEnergy {a M : ℝ} (ha : 0 < a) :
    (fun x : ℝ => -Real.log x / a) ⁻¹' Ioo 0 M ∩ Ioo 0 1 =
      Ioo (Real.exp (-(a * M))) 1 := by
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_Ioo]
  have hlog (hx : 0 < x) : -Real.log x / a < M ↔ Real.exp (-(a * M)) < x := by
    rw [div_lt_iff₀ ha, ← Real.lt_log_iff_exp_lt hx]
    constructor <;> intro h <;> linarith only [h, mul_comm M a]
  constructor
  · exact fun h => ⟨(hlog h.2.1).mp h.1.2, h.2.2⟩
  · intro h
    have hx := (Real.exp_pos _).trans h.1
    exact ⟨⟨div_pos (neg_pos.mpr (Real.log_neg hx h.2)) ha, (hlog hx).mpr h.1⟩, hx, h.2⟩

/-- The entire strictly positive physical window below the cutoff equals
the already normalized marked thermal window when the vacuum gap is
at least the cutoff. Both incoming and outgoing states are then excited. -/
theorem nativeForwardEnergyMeasure_Ioo_eq_thermalWindow
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w d : ℕ}
    (mark : ComplexSlabMark (NovSpatialTorus l) w) (hfit : 2 * w + d + 2 ≤ l.val)
    {a M : ℝ} (ha : 0 < a) (hM : 0 < M) (hgap : PhysTransferGap l hβ (a * M)) :
    nativeForwardEnergyMeasure l hβ mark d a (Ioo 0 M) =
      ENNReal.ofReal (complexTransitionWindow l hβ (mul_nonneg ha.le hM.le) hgap mark d) := by
  have hm : Measurable (fun x : ℝ => -Real.log x / a) := Real.measurable_log.neg.div_const a
  rw [nativeForwardEnergyMeasure, Measure.map_apply hm measurableSet_Ioo,
    Measure.restrict_apply (hm measurableSet_Ioo), preimage_softEnergy ha]
  let D₁ := specData l hβ mark.rePart mark.re_gaugeInvariant (a * M) (mul_nonneg ha.le hM.le) hgap
  let D₂ := specData l hβ mark.imPart mark.im_gaugeInvariant (a * M) (mul_nonneg ha.le hM.le) hgap
  let Z := normPartition l hβ l.val
  have hZ : 0 ≤ Z := tsum_nonneg (fun i => D₁.pow_nonneg' i _)
  have he (D : SpectralPairData (MathIR.YM.SU2PhysicalTransferEigenbasis.physPosIdx
      (NovSpatialTorus l) hβ)) : 0 ≤ transitionWindow D (l.val - 2 * w) d Z := by
    apply div_nonneg _ hZ
    exact tsum_nonneg fun i => tsum_nonneg fun j => by
      unfold transitionWeight
      split_ifs <;> first | exact pairWeight_nonneg D _ _ i j | exact le_rfl
  have hc (D : SpectralPairData (MathIR.YM.SU2PhysicalTransferEigenbasis.physPosIdx
      (NovSpatialTorus l) hβ)) (hv : D.q = Real.exp (-(a * M))) :
      clippedRatioMeasure D (l.val - 2 * w) d 1 Z (Ioo (Real.exp (-(a * M))) 1) =
        ENNReal.ofReal (transitionWindow D (l.val - 2 * w) d Z) := by
    rw [← hv]
    exact clippedRatioMeasure_soft_eq_transitionWindow D (by omega) hZ
  change (clippedRatioMeasure D₁ (l.val - 2 * w) d 1 Z +
    clippedRatioMeasure D₂ (l.val - 2 * w) d 1 Z) _ =
    ENNReal.ofReal (transitionWindow D₁ (l.val - 2 * w) d Z +
      transitionWindow D₂ (l.val - 2 * w) d Z)
  rw [Measure.add_apply, hc D₁ rfl, hc D₂ rfl, ENNReal.ofReal_add (he D₁) (he D₂)]



private theorem clippedRatioMeasure_soft_le_vacuum_add_thermal {ι : Type*} [DecidableEq ι]
    (D : SpectralPairData ι) {L d : ℕ} (hfit : 2 ≤ L - d) {Z : ℝ} (hZ : 0 ≤ Z)
    {r : ℝ} (hr₀ : 0 ≤ r) :
    clippedRatioMeasure D L d 1 Z (Ioo r 1) ≤
      vacuumLaunchRatioMeasure D d 1 Z (Ioo r 1) + ENNReal.ofReal (D.bss (L - d) d / Z) := by
  let K := Ioo r 1
  let A (i j : ι) := ENNReal.ofReal (pairWeight D L d i j / Z) *
    K.indicator 1 (clippedRatioPoint D 1 i j)
  rw [clippedRatioMeasure, Measure.sum_apply _ measurableSet_Ioo]
  simp only [Measure.sum_apply _ measurableSet_Ioo, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Ioo]
  change ∑' i, ∑' j, A i j ≤ _
  have hsplit : (∑' i, ∑' j, A i j) =
      (∑' j, A D.i₀ j) + ∑' i, if i = D.i₀ then 0 else ∑' j, A i j := by
    conv_rhs => rw [← tsum_ite_eq D.i₀ (fun i => ∑' j, A i j), ← ENNReal.tsum_add]
    apply tsum_congr
    intro i
    by_cases hi : i = D.i₀ <;> simp [hi]
  rw [hsplit]
  have hv : ∑' j, A D.i₀ j = vacuumLaunchRatioMeasure D d 1 Z K := by
    unfold vacuumLaunchRatioMeasure
    simp only [K, Measure.sum_apply _ measurableSet_Ioo, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Ioo, A, pairWeight, D.ρ_i₀, one_pow, one_mul,
      clippedRatioPoint, div_one, pow_one, min_eq_right (D.ρ_le_one _)]
  rw [hv]
  refine add_le_add le_rfl ?_
  let R (i : ι) := if i = D.i₀ then 0 else D.ρ i ^ (L - d) * D.exRow d i
  have hr (i : ι) : 0 ≤ R i := by
    by_cases hi : i = D.i₀
    · simp [R, hi]
    · simp only [R, hi, if_false]
      exact mul_nonneg (D.pow_nonneg' i _) (D.exRow_nonneg d i)
  have hR : Summable R := (D.summable_ite
    (fun i => mul_nonneg (D.pow_nonneg' i _) (D.exRow_nonneg d i))
    ((D.summable_pow hfit).mul_right D.B |>.of_nonneg_of_le
      (fun i => mul_nonneg (D.pow_nonneg' i _) (D.exRow_nonneg d i))
      (fun i => mul_le_mul_of_nonneg_left (D.exRow_le d i) (D.pow_nonneg' i _))))
  change _ ≤ ENNReal.ofReal ((∑' i, R i) / Z)
  rw [← tsum_div_const, ENNReal.ofReal_tsum_of_nonneg
    (fun i => div_nonneg (hr i) hZ) (hR.div_const Z)]
  apply ENNReal.tsum_le_tsum
  intro i
  by_cases hi : i = D.i₀
  · simp [hi, R]
  simp only [hi, if_false, R, SpectralPairData.exRow]
  let T (j : ι) := if j = D.i₀ then 0 else D.ρ j ^ d * D.c i j
  have hT (j : ι) : 0 ≤ D.ρ i ^ (L - d) * T j / Z := by
    apply div_nonneg (mul_nonneg (D.pow_nonneg' i _) ?_) hZ
    by_cases hj : j = D.i₀
    · simp [T, hj]
    · simpa [T, hj] using mul_nonneg (D.pow_nonneg' j _) (D.c_nonneg i j)
  have hsT := ((D.summable_ite (fun j => mul_nonneg (D.pow_nonneg' j _) (D.c_nonneg i j))
    (D.summable_row_pow d i)).mul_left (D.ρ i ^ (L - d))).div_const Z
  rw [← tsum_mul_left, ← tsum_div_const, ENNReal.ofReal_tsum_of_nonneg hT hsT]
  apply ENNReal.tsum_le_tsum
  intro j
  by_cases hj : j = D.i₀
  · subst j
    have hx : clippedRatioPoint D 1 i D.i₀ ∉ K := by
      unfold clippedRatioPoint
      rcases (D.ρ_nonneg i).eq_or_lt with hi0 | hi0
      · simp [K, ← hi0, D.ρ_i₀, not_lt_of_ge hr₀]
      · have hi1 : (1 : ℝ) ≤ 1 / D.ρ i :=
          (le_div_iff₀ hi0).mpr (by simpa only [one_mul] using D.ρ_le_one i)
        rw [pow_one, D.ρ_i₀, min_eq_left hi1]
        simp [K]
    simp [A, K, hx, T]
  by_cases hmem : clippedRatioPoint D 1 i j ∈ K
  · simp [A, hmem, T, hj, pairWeight]
  · simp [A, hmem, T, hj]


/-- The soft forward mass on the original Wilson cylinder is bounded
by its exact vacuum mass plus the thermal block, without any spectral
gap premise. An independent incoming energy cutoff splits the latter. -/
theorem nativeForwardEnergyMeasure_soft_le_vacuum_add_shorter
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (hl : 3 ≤ l.val) {w : ℕ}
    (mark : ComplexSlabMark (NovSpatialTorus l) w) {p d m : ℕ}
    (hp : 2 ≤ p)
    (hlen : l.val - 2 * w - d = p + m)
    {a M : ℝ} (ha : 0 < a) (E : ℝ) :
    nativeForwardEnergyMeasure l hβ mark d a (Ioo 0 M) ≤
      nativeVacuumLaunchRatioMeasure l hβ mark d 1 (Ioo (Real.exp (-(a * M))) 1) +
        ENNReal.ofReal (complexLowIncoming l hβ mark d (a * E) +
          Real.exp (-E * (a * (m : ℝ))) * complexShorterMarked l hβ mark p d) := by
  have hm : Measurable (fun x : ℝ => -Real.log x / a) := Real.measurable_log.neg.div_const a
  rw [nativeForwardEnergyMeasure, Measure.map_apply hm measurableSet_Ioo,
    Measure.restrict_apply (hm measurableSet_Ioo), preimage_softEnergy ha]
  let D₁ := unitCapSpecData l hβ mark.rePart mark.re_gaugeInvariant
  let D₂ := unitCapSpecData l hβ mark.imPart mark.im_gaugeInvariant
  let Z := normPartition l hβ l.val
  let L := l.val - 2 * w
  let r := Real.exp (-(a * M))
  have hZ : 0 ≤ Z := tsum_nonneg (fun i => D₁.pow_nonneg' i _)
  have hfit' : 2 ≤ L - d := by dsimp [L]; omega
  have h₁ := clippedRatioMeasure_soft_le_vacuum_add_thermal D₁ hfit' hZ
    (Real.exp_nonneg (-(a * M)))
  have h₂ := clippedRatioMeasure_soft_le_vacuum_add_thermal D₂ hfit' hZ
    (Real.exp_nonneg (-(a * M)))
  have hn (D : SpectralPairData (MathIR.YM.SU2PhysicalTransferEigenbasis.physPosIdx
      (NovSpatialTorus l) hβ)) : 0 ≤ D.bss (L - d) d / Z :=
    div_nonneg (D.bss_nonneg _ _) hZ
  change (clippedRatioMeasure D₁ L d 1 Z + clippedRatioMeasure D₂ L d 1 Z) (Ioo r 1) ≤
    (vacuumLaunchRatioMeasure D₁ d 1 Z + vacuumLaunchRatioMeasure D₂ d 1 Z) (Ioo r 1) + _
  rw [Measure.add_apply, Measure.add_apply]
  refine (add_le_add h₁ h₂).trans ?_
  rw [add_add_add_comm, ← ENNReal.ofReal_add (hn D₁) (hn D₂), ← add_div]
  refine add_le_add le_rfl ?_
  exact ENNReal.ofReal_le_ofReal
    (complexThermalReference_le_lowIncoming_add_shorter l hβ hl mark hp hlen a E)

/-- A relative growth estimate on the same measured window pays for the
high incoming part of the entire physical interval `(0,M)`. The
original Wilson partition is retained at both incoming lengths. -/
theorem nativeForwardEnergyMeasure_soft_real_le_vacuum_add_lowIncoming_add_rate
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w p d m : ℕ}
    (mark : ComplexSlabMark (NovSpatialTorus l) w) (hp : 2 ≤ p)
    (hlen : l.val - 2 * w - d = p + m) (hm : 0 < m)
    {a M E γ : ℝ} (ha : 0 < a) (hE : 0 < E) (hγ : 0 ≤ γ) (hγE : γ ≤ E)
    (hgrowth :
      let A := Ioo (Real.exp (-(a * M))) 1
      (nativeShorterIncomingRatioMeasure l hβ mark p d 1).real A ≤
        Real.exp (γ * (a * (m : ℝ))) * (nativeForwardEnergyMeasure l hβ mark d a).real (Ioo 0 M)) :
    let A := Ioo (Real.exp (-(a * M))) 1
    (nativeForwardEnergyMeasure l hβ mark d a).real (Ioo 0 M) ≤
      (nativeVacuumLaunchRatioMeasure l hβ mark d 1).real A +
        (nativeLowIncomingRatioMeasure l hβ mark d 1 (Real.exp (-(a * E)))).real A +
        (γ / E) * (nativeForwardEnergyMeasure l hβ mark d a).real (Ioo 0 M) := by
  have heq : (nativeForwardEnergyMeasure l hβ mark d a).real (Ioo 0 M) =
      (nativeClippedRatioMeasure l hβ mark d 1).real (Ioo (Real.exp (-(a * M))) 1) := by
    have hlog : Measurable (fun x : ℝ => -Real.log x / a) :=
      Real.measurable_log.neg.div_const a
    rw [measureReal_def, measureReal_def, nativeForwardEnergyMeasure, Measure.map_apply hlog
      measurableSet_Ioo, Measure.restrict_apply (hlog measurableSet_Ioo), preimage_softEnergy ha]
  have htime : 0 < a * (m : ℝ) := mul_pos ha (by exact_mod_cast hm)
  dsimp only at hgrowth ⊢
  rw [heq] at hgrowth ⊢
  exact nativeClippedRatioMeasure_real_le_vacuum_add_lowIncoming_add_rate l hβ mark hp
    hlen hE htime hγ hγE _ hgrowth

/-- The full soft mass is bounded without a decrement weight, keeping
the mark, spatial slice and original normalization. The shortened budget
only removes steps from the incoming arm. -/
theorem nativeForwardEnergyMeasure_soft_le_gap_shorter
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (hl : 3 ≤ l.val) {w : ℕ}
    (mark : ComplexSlabMark (NovSpatialTorus l) w) {p d m : ℕ}
    (hfit : 2 * w + d + 2 ≤ l.val) (hp : 2 ≤ p)
    (hlen : l.val - 2 * w - d = p + m)
    {a M : ℝ} (ha : 0 < a) (hM : 0 < M) (hgap : PhysTransferGap l hβ (a * M)) :
    nativeForwardEnergyMeasure l hβ mark d a (Ioo 0 M) ≤
      ENNReal.ofReal (Real.exp (-M * (a * (m : ℝ))) *
        complexShorterMarked l hβ mark p d) := by
  rw [nativeForwardEnergyMeasure_Ioo_eq_thermalWindow l hβ mark hfit ha hM hgap]
  exact ENNReal.ofReal_le_ofReal
    (complexTransitionWindow_le_gap_shorter l hβ hl mark
      (mul_nonneg ha.le hM.le) hgap hp hlen)

/-- For sufficiently strong coupling, every lattice side at least three
and positive mesh at most one admit the common physical cutoff log 2.
The soft mass costs at most one factor of one half per removed time step
against the same shortened marked reference. -/
theorem nativeForwardEnergyMeasure_soft_le_strongCoupling
    (l : ℕ+) {β : ℝ} (hβ : 0 < β) (hβmax : 14 * β ≤ Real.sqrt 3)
    (hl : 3 ≤ l.val) {w : ℕ} (mark : ComplexSlabMark (NovSpatialTorus l) w)
    {p d m : ℕ} (hfit : 2 * w + d + 2 ≤ l.val) (hp : 2 ≤ p)
    (hlen : l.val - 2 * w - d = p + m) {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    nativeForwardEnergyMeasure l hβ.le mark d a (Ioo 0 (Real.log 2)) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ m * complexShorterMarked l hβ.le mark p d) := by
  have h7 : 7 * β < Real.sqrt 3 := by linarith
  obtain ⟨_, hgap⟩ := physTransferGap_strongCoupling l hl hβ h7
  have hM : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hs := MathIR.YM.SU2PhysicalStrongCouplingGap.scRate_pos hβ
  have hs' : MathIR.YM.SU2PhysicalStrongCouplingGap.scRate β ≤ (1 / 2 : ℝ) := by
    unfold MathIR.YM.SU2PhysicalStrongCouplingGap.scRate
    rw [div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos_of_pos (by norm_num : (0 : ℝ) < 3))]
    linarith only [hβmax]
  let M := Real.log 2 / a
  have hMa : a * M = Real.log 2 := mul_div_cancel₀ _ ha.ne'
  have hpos : 0 < M := div_pos hM ha
  have hscale : a * M ≤ -Real.log (MathIR.YM.SU2PhysicalStrongCouplingGap.scRate β) := by
    rw [hMa, ← neg_le_neg_iff, neg_neg, ← Real.log_inv]
    exact Real.log_le_log hs (by simpa only [one_div] using hs')
  have hh : PhysTransferGap l hβ.le (a * M) := by
    unfold PhysTransferGap at hgap ⊢
    exact hgap.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hscale))
      (physEigenval_zero_pos l hβ.le).le)
  have hMle : Real.log 2 ≤ M :=
    (le_div_iff₀ ha).mpr (mul_le_of_le_one_right hM.le ha₁)
  have hsub : Ioo (0 : ℝ) (Real.log 2) ⊆ Ioo 0 M := Ioo_subset_Ioo_right hMle
  refine (measure_mono hsub).trans ?_
  have hbound := nativeForwardEnergyMeasure_soft_le_gap_shorter
    l hβ.le hl mark hfit hp hlen ha hpos hh
  have hexp : Real.exp (-M * (a * (m : ℝ))) = (1 / 2 : ℝ) ^ m := by
    rw [one_div, ← Real.exp_log (by norm_num : (0 : ℝ) < 2⁻¹), ← Real.exp_nat_mul,
      Real.log_inv, show -M * (a * (m : ℝ)) = (m : ℝ) * -(a * M) by ring, hMa]
  simpa only [hexp] using hbound


/-- For the entire physical interval below the proposed threshold, the
high incoming contribution is charged to the increase of the same
subthreshold mass when the incoming arm is shortened. -/
theorem nativeForwardEnergyMeasure_soft_le_vacuum_add_lowIncoming_add_growth
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w p d m : ℕ}
    (mark : ComplexSlabMark (NovSpatialTorus l) w) (hp : 2 ≤ p)
    (hlen : l.val - 2 * w - d = p + m) {a E : ℝ} (ha : 0 < a)
    (hE : 0 < E) (hm : 0 < m) (M : ℝ) :
    let A := Ioo (Real.exp (-(a * M))) 1
    let V := nativeVacuumLaunchRatioMeasure l hβ mark d 1
    let D := WilsonShorterIncomingShell.nativeLowIncomingRatioMeasure l hβ mark d 1
      (Real.exp (-(a * E)))
    let S := WilsonShorterIncomingShell.nativeShorterIncomingRatioMeasure l hβ mark p d 1
    let W := (nativeForwardEnergyMeasure l hβ mark d a).real (Ioo 0 M)
    W ≤ V.real A + D.real A +
      (S.real A - W) / (Real.exp (E * (a * (m : ℝ))) - 1) := by
  dsimp only
  have hf : Measurable (fun x : ℝ => -Real.log x / a) := Real.measurable_log.neg.div_const a
  simp only [measureReal_def, nativeForwardEnergyMeasure, Measure.map_apply hf measurableSet_Ioo,
    Measure.restrict_apply (hf measurableSet_Ioo), preimage_softEnergy ha]
  exact WilsonShorterIncomingShell.nativeClippedRatioMeasure_le_vacuum_add_lowIncoming_add_growth
    l hβ mark hp hlen ha hE hm _

/-- If shortening makes the soft mass grow by at most half of the
physical incoming cutoff times the removed time, one half of the
original soft mass is bounded by just the vacuum and low incoming
weights in that same interval. -/
theorem nativeForwardEnergyMeasure_half_soft_le_of_relative_growth
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w p d m : ℕ}
    (mark : ComplexSlabMark (NovSpatialTorus l) w) (hp : 2 ≤ p)
    (hlen : l.val - 2 * w - d = p + m) {a E M : ℝ} (ha : 0 < a)
    (hE : 0 < E) (hm : 0 < m) :
    let A := Ioo (Real.exp (-(a * M))) 1
    let V := nativeVacuumLaunchRatioMeasure l hβ mark d 1
    let D := WilsonShorterIncomingShell.nativeLowIncomingRatioMeasure l hβ mark d 1
      (Real.exp (-(a * E)))
    let S := WilsonShorterIncomingShell.nativeShorterIncomingRatioMeasure l hβ mark p d 1
    let W := (nativeForwardEnergyMeasure l hβ mark d a).real (Ioo 0 M)
    S.real A - W ≤ (E * (a * (m : ℝ))) * (W / 2) →
    W / 2 ≤ V.real A + D.real A := by
  intro A V D S W hgrowth
  let t := E * (a * (m : ℝ))
  have ht : 0 < t := by dsimp [t]; positivity
  have hden : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have htden : t ≤ Real.exp t - 1 := by linarith only [Real.add_one_le_exp t]
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  have hhigh : (S.real A - W) / (Real.exp t - 1) ≤ W / 2 := by
    apply (div_le_iff₀ hden).mpr
    calc
      S.real A - W ≤ t * (W / 2) := hgrowth
      _ ≤ (W / 2) * (Real.exp t - 1) := by
        rw [mul_comm t (W / 2)]
        exact mul_le_mul_of_nonneg_left htden (div_nonneg hW (by norm_num))
  have h := nativeForwardEnergyMeasure_soft_le_vacuum_add_lowIncoming_add_growth
    l hβ mark hp hlen ha hE hm M
  change W ≤ V.real A + D.real A + (S.real A - W) / (Real.exp t - 1) at h
  linarith only [h, hhigh]

/-- On a fixed positive physical energy shell, the twice-shortened
incoming contrast replaces the high incoming term. All three shell
readings use the same mark, outgoing separation and partition. -/
theorem nativeForwardEnergyMeasure_band_le_incoming_second_difference
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w p d m : ℕ}
    (mark : ComplexSlabMark (NovSpatialTorus l) w) (hp : 2 ≤ p)
    (hlen : l.val - 2 * w - d = p + (m + m))
    {a E L U : ℝ} (ha : 0 < a) (hE : 0 ≤ E) (hL : 0 < L) :
    let A := forwardRatioBand a L U
    let W := nativeForwardEnergyMeasure l hβ mark d a (Icc L U)
    let S := nativeShorterIncomingRatioMeasure l hβ mark p d 1 A
    let B := nativeShorterIncomingRatioMeasure l hβ mark (p + m) d 1 A
    let V := nativeVacuumLaunchRatioMeasure l hβ mark d 1 A
    let D := nativeLowIncomingRatioMeasure l hβ mark d 1 (Real.exp (-(a * E))) A
    let k := ENNReal.ofReal ((Real.exp (E * (a * (m : ℝ))) - 1)^2)
    B + B + k * W ≤ S + W + k * (V + D) := by
  intro A W S B V D k
  let H := nativeHighIncomingRatioMeasure l hβ mark d 1 (Real.exp (-(a * E))) A
  have hW : W = nativeClippedRatioMeasure l hβ mark d 1 A := by
    dsimp only [W, A]
    simpa only [Nat.cast_one, one_mul] using
      nativeForwardEnergyMeasure_Icc_eq_ratioBand l hβ mark d ha hL (s := 1) (by decide)
  have hsplit : W = V + D + H := by
    rw [hW, nativeClippedRatioMeasure_eq_vacuum_add_low_add_high l hβ mark d 1
      (Real.exp (-(a * E)))]
    simp only [Measure.add_apply, V, D, H]
  have h := nativeHighIncoming_le_second_difference
    l hβ (s := 1) mark hp hlen ha.le hE A
  simp only [two_nsmul, Measure.add_apply, Measure.smul_apply, smul_eq_mul] at h
  change B + B + k * H ≤ S + nativeClippedRatioMeasure l hβ mark d 1 A at h
  rw [← hW] at h
  calc
    _ = B + B + k * H + k * (V + D) := by
      rw [hsplit, mul_add]
      ac_rfl
    _ ≤ _ := add_le_add_left h _

#print axioms nativeForwardEnergyMeasure_band_le_incoming_second_difference

#print axioms nativeForwardEnergyMeasure_half_soft_le_of_relative_growth
#print axioms nativeForwardEnergyMeasure_soft_le_vacuum_add_lowIncoming_add_growth
#print axioms nativeForwardEnergyMeasure_soft_real_le_vacuum_add_lowIncoming_add_rate
#print axioms nativeForwardEnergyMeasure_soft_le_vacuum_add_shorter
#print axioms nativeForwardEnergyMeasure_soft_le_strongCoupling
#print axioms nativeForwardEnergyMeasure_Ioo_eq_thermalWindow
#print axioms nativeForwardEnergyMeasure_Icc_eq_ratioBand
#print axioms eventually_matched_nativeWard_physicalEnergyBand_le_quadratic_exp

end NovemberBridge.NativeWardPhysicalEnergyBand
