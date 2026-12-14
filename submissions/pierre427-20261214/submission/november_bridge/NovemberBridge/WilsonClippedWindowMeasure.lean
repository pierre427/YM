import NovemberBridge.WilsonComplexSlabThermalDecrement
import NovemberBridge.WilsonNativePacketForwardCertificate
import MathIR.YM.ContinuumBernsteinWidderSpectralBridge
import MathIR.YM.CompactUnitIntervalMomentLimit
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The marked spectral weights of a finite Wilson cylinder give a
finite measure on clipped transfer ratios. The same literal mark can
therefore be tested by continuous functions using finitely many of its
moment readouts. -/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonClippedWindowMeasure

open MeasureTheory Set Filter ReflectedSlabTransferTrace WilsonThermalTransitionWindow
  WilsonComplexSlabThermalDecrement WilsonNativePacketBackwardArrival
open MathIR.YM.ContinuumBernsteinWidderSpectralBridge MathIR.YM.CompactUnitIntervalMomentLimit
open MathIR.YM.OsterwalderSeiler
open scoped ENNReal NNReal Topology

variable {ι : Type*} [DecidableEq ι] (D : SpectralPairData ι)

/-- The original periodic partition normalizes the positive marked
coefficients. The atom of a backward transition is placed at one. -/
def clippedRatioMeasure (L d s : ℕ) (Z : ℝ) : Measure ℝ :=
  Measure.sum fun i : ι => Measure.sum fun j : ι =>
    ENNReal.ofReal (pairWeight D L d i j / Z) • Measure.dirac (clippedRatioPoint D s i j)

omit [DecidableEq ι] in
theorem clippedRatioMeasure_support (L d s : ℕ) (Z : ℝ) :
    clippedRatioMeasure D L d s Z (Icc (0 : ℝ) 1)ᶜ = 0 := by
  unfold clippedRatioMeasure
  simp only [Measure.sum_apply _ isClosed_Icc.measurableSet.compl, Measure.smul_apply,
    Measure.dirac_apply' _ isClosed_Icc.measurableSet.compl, Set.indicator,
    mem_compl_iff, clippedRatioPoint_mem_Icc, not_true_eq_false, if_false, smul_zero, tsum_zero]

theorem clippedRatioMeasure_mass {L d : ℕ} (hfit : 2 ≤ L - d) (s : ℕ) {Z : ℝ} (hZ : 0 ≤ Z) :
    clippedRatioMeasure D L d s Z univ =
      ENNReal.ofReal ((∑' i, ∑' j, pairWeight D L d i j) / Z) := by
  have hW (i j : ι) : 0 ≤ pairWeight D L d i j / Z :=
    div_nonneg (pairWeight_nonneg D L d i j) hZ
  have hrow (i : ι) : Summable (fun j => pairWeight D L d i j / Z) :=
    (summable_pairWeight_row D L d i).div_const _
  have hrows (i : ι) :
      ∑' j, ENNReal.ofReal (pairWeight D L d i j / Z) =
      ENNReal.ofReal ((∑' j, pairWeight D L d i j) / Z) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (hW i) (hrow i), tsum_div_const]
  unfold clippedRatioMeasure
  simp only [Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one, hrows]
  rw [← ENNReal.ofReal_tsum_of_nonneg _ ((summable_pairWeight_outer D hfit).div_const Z),
    tsum_div_const]
  exact fun i => div_nonneg (tsum_nonneg (pairWeight_nonneg D L d i)) hZ

theorem clippedRatioMeasure_isFinite {L d : ℕ} (hfit : 2 ≤ L - d) (s : ℕ)
    {Z : ℝ} (hZ : 0 ≤ Z) : IsFiniteMeasure (clippedRatioMeasure D L d s Z) :=
  ⟨by rw [clippedRatioMeasure_mass D hfit s hZ]; exact ENNReal.ofReal_lt_top⟩

theorem integral_clippedRatioMeasure [Countable ι] {L d : ℕ} (hfit : 2 ≤ L - d) (s : ℕ)
    {Z : ℝ} (hZ : 0 ≤ Z) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂clippedRatioMeasure D L d s Z) = clippedRatioEval D L d s Z f := by
  letI := clippedRatioMeasure_isFinite D hfit s hZ
  have hi : Integrable f (clippedRatioMeasure D L d s Z) :=
    integrable_of_continuousOn_Icc (clippedRatioMeasure_support D L d s Z)
      hf.aestronglyMeasurable hf.continuousOn
  unfold clippedRatioMeasure at hi ⊢
  rw [integral_sum_measure hi]
  have hrow (i : ι) :
      (∫ x, f x ∂Measure.sum (fun j =>
        ENNReal.ofReal (pairWeight D L d i j / Z) • Measure.dirac (clippedRatioPoint D s i j))) =
      (∑' j, pairWeight D L d i j * f (clippedRatioPoint D s i j)) / Z := by
    rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
    rw [← tsum_div_const]
    congr 1
    ext j
    have hW : 0 ≤ pairWeight D L d i j := pairWeight_nonneg D L d i j
    rw [ENNReal.toReal_ofReal (div_nonneg hW hZ), smul_eq_mul, div_mul_eq_mul_div]
  simp_rw [hrow]
  rw [tsum_div_const]
  rfl

#print axioms integral_clippedRatioMeasure

section Native

variable (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}

/-- The two real spectral measures from the same native complex slab. -/
def nativeClippedRatioMeasure (F : ComplexSlabMark (NovSpatialTorus l) w)
    (d s : ℕ) : Measure ℝ :=
  clippedRatioMeasure (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant)
      (l.val - 2 * w) d s (normPartition l hβ l.val) +
    clippedRatioMeasure (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant)
      (l.val - 2 * w) d s (normPartition l hβ l.val)

theorem nativeClippedRatioMeasure_support (F : ComplexSlabMark (NovSpatialTorus l) w) (d s : ℕ) :
    nativeClippedRatioMeasure l hβ F d s (Icc (0 : ℝ) 1)ᶜ = 0 := by
  simp [nativeClippedRatioMeasure, Measure.add_apply, clippedRatioMeasure_support]

theorem nativeClippedRatioMeasure_isFinite (F : ComplexSlabMark (NovSpatialTorus l) w)
    {d : ℕ} (hfit : 2 * w + d + 2 ≤ l.val) (s : ℕ) :
    IsFiniteMeasure (nativeClippedRatioMeasure l hβ F d s) := by
  have hZ : 0 ≤ normPartition l hβ l.val := by
    exact tsum_nonneg (fun i => (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant).pow_nonneg' i _)
  unfold nativeClippedRatioMeasure
  letI := clippedRatioMeasure_isFinite (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant)
    (show 2 ≤ l.val - 2 * w - d by omega) s hZ
  letI := clippedRatioMeasure_isFinite (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant)
    (show 2 ≤ l.val - 2 * w - d by omega) s hZ
  infer_instance

theorem integral_nativeClippedRatioMeasure (F : ComplexSlabMark (NovSpatialTorus l) w)
    {d : ℕ} (hfit : 2 * w + d + 2 ≤ l.val) (s : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂nativeClippedRatioMeasure l hβ F d s) = complexClippedRatioEval l hβ F d s f := by
  have hZ : 0 ≤ normPartition l hβ l.val := by
    exact tsum_nonneg (fun i => (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant).pow_nonneg' i _)
  have hfit' : 2 ≤ l.val - 2 * w - d := by omega
  let D₁ := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
  let D₂ := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
  let Z := normPartition l hβ l.val
  let μ₁ := clippedRatioMeasure D₁ (l.val - 2 * w) d s Z
  let μ₂ := clippedRatioMeasure D₂ (l.val - 2 * w) d s Z
  letI : IsFiniteMeasure μ₁ := clippedRatioMeasure_isFinite D₁ hfit' s hZ
  letI : IsFiniteMeasure μ₂ := clippedRatioMeasure_isFinite D₂ hfit' s hZ
  have h₁ : Integrable f μ₁ := integrable_of_continuousOn_Icc
    (clippedRatioMeasure_support D₁ _ _ _ _) hf.aestronglyMeasurable hf.continuousOn
  have h₂ : Integrable f μ₂ := integrable_of_continuousOn_Icc
    (clippedRatioMeasure_support D₂ _ _ _ _) hf.aestronglyMeasurable hf.continuousOn
  change (∫ x, f x ∂(μ₁ + μ₂)) = _
  rw [integral_add_measure h₁ h₂]
  exact congrArg₂ (· + ·) (integral_clippedRatioMeasure D₁ hfit' s hZ hf)
    (integral_clippedRatioMeasure D₂ hfit' s hZ hf)

#print axioms integral_nativeClippedRatioMeasure

end Native

/-- Finitely many native Wilson returns identify the positive signed window
to any precision once their own literal opposite-mark corrections and their
moment errors are small. The horizon is selected before fitting the cylinder. -/
theorem nativeFourOffsetWindow_approx_of_finite_returns {ν : Measure ℝ}
    [IsFiniteMeasure ν] (hsupp : ν (Icc (0 : ℝ) 1)ᶜ = 0)
    {γ : ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 3 ≤ K ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w d s a : ℕ}
        (F : ComplexSlabMark (NovSpatialTorus l) w),
      3 ≤ l.val → 2 ≤ d → 1 ≤ a → 2 * w + d + K * s + a + 2 ≤ l.val →
      ∀ q : ℝ, 0 ≤ q → q ≤ 1 → q ^ (2 * s) = γ →
      (∀ n ≤ K, |nativeComplexSlabRay l β F d s n - ∫ x, x ^ n ∂ν| < δ) →
      (∀ n ≤ K, ∀ h : w + a + w < l.val,
        ((n * s : ℕ) : ℝ) / (((l.val - 2 * w - (d + n * s) - a : ℕ) : ℝ) + 1) *
          nativeReflectedComplexSlabPair l β (reflectComplexSlabMark (NovSpatialTorus l) F) a h ≤ δ) →
      |complexFourOffsetWindow l hβ F d s q -
        ∫ x, max 0 ((x ^ 2 - γ) * (1 - x)) ∂ν| < ε := by
  let f (x : ℝ) := max 0 ((x ^ 2 - γ) * (1 - x))
  have hf : Continuous f :=
    continuous_const.max (((continuous_id.pow 2).sub continuous_const).mul
      (continuous_const.sub continuous_id))
  obtain ⟨K, δ, hδ, htest⟩ := finite_powerMoments_control_integral_Icc hsupp hf hε
  refine ⟨max 3 K, le_max_left _ _, δ / 2, half_pos hδ, ?_⟩
  intro l β hβ w d s a F hl hd ha hfit q hq hq₁ hγ hreturns hclip
  have hnFit : ∀ n ≤ max 3 K, 2 * w + d + n * s + a + 2 ≤ l.val := by
    intro n hn
    have h := Nat.mul_le_mul_right s hn
    omega
  let μ := nativeClippedRatioMeasure l hβ F d s
  letI : IsFiniteMeasure μ := nativeClippedRatioMeasure_isFinite l hβ F (by omega) s
  have htest' := htest μ (nativeClippedRatioMeasure_support l hβ F d s) ?_
  · rw [integral_nativeClippedRatioMeasure l hβ F (by omega) s hf] at htest'
    rw [complexFourOffsetWindow_eq_clippedRatioEval l hβ F (by have := hnFit 3 (le_max_left _ _); omega)
      hq hq₁, hγ]
    exact htest'
  · intro n hn
    have hn' := hn.trans (le_max_right 3 K)
    have hPower : Continuous (fun x : ℝ => x ^ n) := continuous_id.pow n
    change |(∫ x, x ^ n ∂nativeClippedRatioMeasure l hβ F d s) - ∫ x, x ^ n ∂ν| < δ
    rw [integral_nativeClippedRatioMeasure l hβ F (d := d) (by omega) s hPower]
    have hCorr := nativeComplexSlabRay_sub_clippedRatioEval_bounds l hβ hl F hd ha (hnFit n hn')
    have hAbs : |complexClippedRatioEval l hβ F d s (fun x => x ^ n) -
          nativeComplexSlabRay l β F d s n| ≤ δ / 2 := by
      rw [abs_sub_comm, abs_of_nonneg hCorr.1]
      exact hCorr.2.trans (hclip n hn' (by omega))
    rw [show complexClippedRatioEval l hβ F d s (fun x => x ^ n) - ∫ x, x ^ n ∂ν =
      (complexClippedRatioEval l hβ F d s (fun x => x ^ n) - nativeComplexSlabRay l β F d s n) +
      (nativeComplexSlabRay l β F d s n - ∫ x, x ^ n ∂ν) by ring]
    exact (abs_add_le _ _).trans_lt (by linarith [hreturns n hn'])

#print axioms nativeFourOffsetWindow_approx_of_finite_returns

/-- The exact finite ray of the pointwise adjoint packet uses the same
snapped nodes as the original word. -/
def alignedOppositeNativeWordMoment {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    (word : YM.OS.Future C.book YM.timeAxis) (step : ℝ≥0) (n J N : ℕ) : ℝ :=
  let W := YangMills.wilsonFamily C
  (W.finiteMoment N J (nativePacketReflectedTokens C (oppositeTokens C (YM.Word.tokens word.val)))
    (alignedRayNodes W N J (nativePacketReflectedPoints (YM.Word.positions word.val))
      nativePacketReflectionMask step n)).re

private theorem reflectComplexSlabMark_twice {l : ℕ+} {w : ℕ}
    (M : ComplexSlabMark (NovSpatialTorus l) w) :
    reflectComplexSlabMark _ (reflectComplexSlabMark _ M) = M := by
  rcases M with ⟨re, im, hre, him⟩
  cases re
  cases im
  simp only [reflectComplexSlabMark, reflectSlabMark, negSlabMark, Fin.rev_rev, inv_inv, neg_neg]

/-- The same finite fitted packet, including its exact separation, and a
single positive reference bound for both orientations. The common bound
is chosen before the horizon and error tolerance. For co-temporal words
the OS-reflected mark reads the exact aligned pointwise adjoint ray. -/
theorem eventually_nativeClipped_literal_horizon
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (hβ : ∀ N J, 0 ≤ (YangMills.wilsonFamily C).beta N J)
    (word : YM.OS.Future C.book YM.timeAxis) {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hz : ∀ i, lo ≤ YM.Word.positions word.val i YM.timeAxis ∧
      YM.Word.positions word.val i YM.timeAxis ≤ hi)
    {step : ℝ≥0} (hstep : 0 < step) :
    ∃ B : ℝ, 0 < B ∧ ∀ (K : ℕ) (δ : ℝ), 0 < δ →
    ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      let J := (periods ∘ (refine periods hp).indices) j
      let W := YangMills.wilsonFamily C
      let l := W.period J * W.denominator N
      let s := ⌈(step : ℝ) / W.mesh N⌉₊
      ∃ (w d : ℕ) (mark : ComplexSlabMark (NovSpatialTorus l) w),
        3 ≤ l.val ∧ 2 ≤ d ∧ d = 2 * (⌈lo / W.mesh N⌉₊ - nativePacketRadius C (YM.Word.tokens word.val)) ∧ 2 * w + d + K * s + d + 2 ≤ l.val ∧
        NativePacketLiteralMark C (YM.Word.tokens word.val) N J (YM.Word.positions word.val)
          lo hi w d mark ∧
        (∀ n ≤ K, alignedNativeWordMoment word step n J N =
          nativeComplexSlabRay l (W.beta N J) mark d s n) ∧
        (∀ n ≤ K, |nativeComplexSlabRay l (W.beta N J) mark d s n -
          unselectedWordGram S word (n * step)| < δ) ∧
        (∀ n ≤ K, ∀ h : w + d + w < l.val,
          ((n * s : ℕ) : ℝ) / (((l.val - 2 * w - (d + n * s) - d : ℕ) : ℝ) + 1) *
            nativeReflectedComplexSlabPair l (W.beta N J)
              (reflectComplexSlabMark (NovSpatialTorus l) mark) d h ≤ δ) ∧
        (lo = hi → ∀ n ≤ K, alignedOppositeNativeWordMoment word step n J N =
          nativeComplexSlabRay l (W.beta N J) (reflectComplexSlabMark _ mark) d s n) ∧
        (∀ h : w + d + w < l.val,
          nativeReflectedComplexSlabPair l (W.beta N J) mark d h < B ∧
          nativeReflectedComplexSlabPair l (W.beta N J) (reflectComplexSlabMark _ mark) d h < B) ∧
        (∀ n ≤ K, |nativeComplexSlabRay l (W.beta N J) (reflectComplexSlabMark _ mark) d s n -
          complexClippedRatioEval l (hβ N J) (reflectComplexSlabMark _ mark) d s (fun x => x ^ n)| ≤ δ) := by
  let v := YM.Word.tokens word.val
  let z := YM.Word.positions word.val
  let W := YangMills.wilsonFamily C
  let volumes := periods ∘ (refine periods hp).indices
  have hstep' : 0 < (step : ℝ) := by exact_mod_cast hstep
  obtain ⟨Bopp, hBopp, hOpp⟩ := eventually_oppositePacket_return_lt matched hp C rfl v z word.property.1
    hlo (fun i => (hz i).2)
  let B₀ : ℝ := |unselectedWordGram S word 0| + 1
  let B := max B₀ Bopp
  have hB : 0 < B := hBopp.trans_le (le_max_right _ _)
  have hOrig₀ : unselectedWordGram S word ((0 : ℕ) * step) < B₀ := by
    have h := le_abs_self (unselectedWordGram S word 0)
    simp [B₀]
    linarith
  have hOrig := eventually_alignedNativeWordMoment_lt F matched hp hChosen word step 0 hOrig₀
  refine ⟨B, hB, fun K δ hδ => ?_⟩
  obtain ⟨T, hT₀⟩ := exists_nat_gt (B / δ)
  have hT : 0 < (T : ℝ) := (div_pos hB hδ).trans hT₀
  have hBT : B ≤ (T : ℝ) * δ := ((div_lt_iff₀ hδ).mp hT₀).le
  let U := 2 * ⌈lo / (step : ℝ)⌉₊
  let K' := K + T * K + U
  have hFit := eventually_nativePacket_readout_with_mark hg C F.room.cutoff v rfl
    (hp.comp (refine periods hp).increasing) hβ z hlo hhi hstep'.le hz K'
  have hRet (n : Fin (K + 1)) : ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      |alignedNativeWordMoment word step n (volumes j) N - unselectedWordGram S word (n * step)| < δ := by
    exact eventually_alignedNativeWordMoment_abs_sub_lt F matched hp hChosen word step n hδ
  have hRetAll : ∀ᶠ j in atTop, ∀ᶠ N in atTop, ∀ n : Fin (K + 1),
      |alignedNativeWordMoment word step n (volumes j) N - unselectedWordGram S word (n * step)| < δ :=
    (eventually_all.mpr hRet).mono fun _ hj => eventually_all.mpr hj
  filter_upwards [hFit, hOpp, hOrig, hRetAll] with j hj hOppj hOrigj hRetj
  filter_upwards [hj, hOppj, hOrigj, hRetj] with N hN hOppN hOrigN hRetN
  let J := volumes j
  let l := W.period J * W.denominator N
  let s := ⌈(step : ℝ) / W.mesh N⌉₊
  obtain ⟨hl, _, w, d, mark, hd, hspan, hmark, hread⟩ := hN
  change w + (d + K' * s) + w + 2 ≤ l.val at hspan
  have hdU : d ≤ U * s := literal_gap_le_strideMultiple C rfl v hstep' mark hmark
  have hmark₀ : NativePacketLiteralMark C v N J z lo hi w d mark := hmark
  have hGap := hmark₀.2.1
  have hd₂ : 2 ≤ d := by
    change d = 2 * (⌈lo / W.mesh N⌉₊ - nativePacketRadius C v) at hGap
    omega
  have hfit : 2 * w + d + K * s + d + 2 ≤ l.val := by
    rw [show K' * s = K * s + T * K * s + U * s by dsimp [K']; ring] at hspan
    omega
  have hread' (n : ℕ) (hn : n ≤ K) :
      alignedNativeWordMoment word step n J N = nativeComplexSlabRay l (W.beta N J) mark d s n :=
    hread n (show n ≤ K' by dsimp [K']; omega)
  have hRef := oppositeReference_transport C F.room.cutoff rfl v z hlo.le hhi mark hmark
    (show w + d + w < l.val by omega)
  change (W.finiteMoment N J (nativePacketReflectedTokens C (oppositeTokens C v))
    (oppositeNodes W z lo hi N J)).re < Bopp at hOppN
  rw [show (W.finiteMoment N J (nativePacketReflectedTokens C (oppositeTokens C v))
    (oppositeNodes W z lo hi N J)).re = _ from hRef] at hOppN
  have hBoth (hProof : w + d + w < l.val) :
      nativeReflectedComplexSlabPair l (W.beta N J) mark d hProof < B ∧
      nativeReflectedComplexSlabPair l (W.beta N J) (reflectComplexSlabMark _ mark) d hProof < B := by
    rw [hread' 0 (Nat.zero_le _), nativeComplexSlabRay] at hOrigN
    simp only [zero_mul, add_zero, dif_pos hProof] at hOrigN
    exact ⟨hOrigN.trans_le (le_max_left _ _), hOppN.trans_le (le_max_right _ _)⟩
  have hBack (n : ℕ) (hn : n ≤ K) : d + T * (n * s) ≤ l.val - 2 * w - (d + n * s) := by
    have hmul : n * s ≤ K * s := Nat.mul_le_mul_right s hn
    have hmulT : T * (n * s) ≤ T * K * s := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left T hmul
    rw [show K' * s = K * s + T * K * s + U * s by dsimp [K']; ring] at hspan
    omega
  refine ⟨w, d, mark, hl, hd₂, hGap, hfit, hmark₀, hread', ?_, ?_, ?_, hBoth, ?_⟩
  · intro n hn
    rw [← hread' n hn]
    exact hRetN ⟨n, by omega⟩
  · intro n hn hProof
    exact reflectedRatio_le_of_long_leg (hBack n hn) hT hB hBT (hBoth hProof).2.le
  · intro heq n hn
    subst hi
    have htime i := le_antisymm (hz i).2 (hz i).1
    have hnFit : 2 * w + d + n * s + 2 ≤ l.val := by
      have hm := Nat.mul_le_mul_right s hn
      omega
    exact nativePacket_reflectedMark_aligned_read_offset_of_equal_time C F.room.cutoff
      v z hlo.le hstep'.le htime mark hmark₀ hnFit
  · intro n hn
    have hLong : 2 * w + d + n * s + d + 2 ≤ l.val := by
      have hm := Nat.mul_le_mul_right s hn
      omega
    have hCorr := nativeComplexSlabRay_sub_clippedRatioEval_bounds l (hβ N J) hl
      (reflectComplexSlabMark _ mark) hd₂ (by omega : 1 ≤ d) hLong
    rw [reflectComplexSlabMark_twice] at hCorr
    exact (abs_of_nonneg hCorr.1).trans_le <| hCorr.2.trans <|
      reflectedRatio_le_of_long_leg (hBack n hn) hT hB hBT (hBoth (by omega)).1.le

#print axioms eventually_nativeClipped_literal_horizon

/-- One fitted mark approximates a prescribed finite block of continuum
word returns. The same enlarged fit pays for all opposite-mark clipping
errors through the ordered limits. -/
theorem eventually_nativeClipped_horizon_with_gap
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (hβ : ∀ N J, 0 ≤ (YangMills.wilsonFamily C).beta N J)
    (word : YM.OS.Future C.book YM.timeAxis) {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hz : ∀ i, lo ≤ YM.Word.positions word.val i YM.timeAxis ∧
      YM.Word.positions word.val i YM.timeAxis ≤ hi)
    {step : ℝ≥0} (hstep : 0 < step) (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      let J := (periods ∘ (refine periods hp).indices) j
      let W := YangMills.wilsonFamily C
      let l := W.period J * W.denominator N
      let s := ⌈(step : ℝ) / W.mesh N⌉₊
      ∃ (w d : ℕ) (mark : ComplexSlabMark (NovSpatialTorus l) w),
        3 ≤ l.val ∧ 2 ≤ d ∧ d = 2 * (⌈lo / W.mesh N⌉₊ - nativePacketRadius C (YM.Word.tokens word.val)) ∧ 2 * w + d + K * s + d + 2 ≤ l.val ∧
        (∀ n ≤ K, alignedNativeWordMoment word step n J N =
          nativeComplexSlabRay l (W.beta N J) mark d s n) ∧
        (∀ n ≤ K, |nativeComplexSlabRay l (W.beta N J) mark d s n -
          unselectedWordGram S word (n * step)| < δ) ∧
        (∀ n ≤ K, ∀ h : w + d + w < l.val,
          ((n * s : ℕ) : ℝ) / (((l.val - 2 * w - (d + n * s) - d : ℕ) : ℝ) + 1) *
            nativeReflectedComplexSlabPair l (W.beta N J)
              (reflectComplexSlabMark (NovSpatialTorus l) mark) d h ≤ δ) := by
  obtain ⟨B, _, hFit⟩ := eventually_nativeClipped_literal_horizon F matched hg hp hChosen hβ
    word hlo hhi hz hstep
  refine (hFit K δ hδ).mono fun _ hj => hj.mono fun _ hN => ?_
  obtain ⟨w, d, mark, hl, hd, hgap, hfit, _, hread, hret, hclip, _, _, _⟩ := hN
  exact ⟨w, d, mark, hl, hd, hgap, hfit, hread, hret, hclip⟩

/-- The fitted result with the separation identity suppressed. -/
theorem eventually_nativeClipped_horizon
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (hβ : ∀ N J, 0 ≤ (YangMills.wilsonFamily C).beta N J)
    (word : YM.OS.Future C.book YM.timeAxis) {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hz : ∀ i, lo ≤ YM.Word.positions word.val i YM.timeAxis ∧
      YM.Word.positions word.val i YM.timeAxis ≤ hi)
    {step : ℝ≥0} (hstep : 0 < step) (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      let J := (periods ∘ (refine periods hp).indices) j
      let W := YangMills.wilsonFamily C
      let l := W.period J * W.denominator N
      let s := ⌈(step : ℝ) / W.mesh N⌉₊
      ∃ (w d : ℕ) (mark : ComplexSlabMark (NovSpatialTorus l) w),
        3 ≤ l.val ∧ 2 ≤ d ∧ 2 * w + d + K * s + d + 2 ≤ l.val ∧
        (∀ n ≤ K, alignedNativeWordMoment word step n J N =
          nativeComplexSlabRay l (W.beta N J) mark d s n) ∧
        (∀ n ≤ K, |nativeComplexSlabRay l (W.beta N J) mark d s n -
          unselectedWordGram S word (n * step)| < δ) ∧
        (∀ n ≤ K, ∀ h : w + d + w < l.val,
          ((n * s : ℕ) : ℝ) / (((l.val - 2 * w - (d + n * s) - d : ℕ) : ℝ) + 1) *
            nativeReflectedComplexSlabPair l (W.beta N J)
              (reflectComplexSlabMark (NovSpatialTorus l) mark) d h ≤ δ) := by
  have h := eventually_nativeClipped_horizon_with_gap F matched hg hp hChosen hβ word
    hlo hhi hz hstep K hδ
  refine h.mono fun _ hj => hj.mono fun _ hN => ?_
  obtain ⟨w, d, mark, hl, hd, _, hfit, hread, hret, hclip⟩ := hN
  exact ⟨w, d, mark, hl, hd, hfit, hread, hret, hclip⟩


/-- The unselected continuum word moments of the matched SU(2) run
have a finite positive reference measure on the closed unit interval.
Each finite block is realized to any precision by the clipped law of one
literal Wilson packet, and compactness preserves all moments including zero. -/
theorem matchedWord_exists_clippedReferenceMeasure
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (hβ : ∀ N J, 0 ≤ (YangMills.wilsonFamily C).beta N J)
    (word : YM.OS.Future C.book YM.timeAxis) {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hz : ∀ i, lo ≤ YM.Word.positions word.val i YM.timeAxis ∧
      YM.Word.positions word.val i YM.timeAxis ≤ hi)
    {step : ℝ≥0} (hstep : 0 < step) :
    ∃ ν : FiniteMeasure ℝ, ν (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∀ n : ℕ, (∫ x, x ^ n ∂(ν : Measure ℝ)) = unselectedWordGram S word (n * step) := by
  apply exists_finiteMeasure_Icc_of_finite_powerMoment_approximations
  intro K ε hε
  have hNative := eventually_nativeClipped_horizon F matched hg hp hChosen hβ word
    hlo hhi hz hstep K (half_pos hε)
  obtain ⟨j, hj⟩ := hNative.exists
  obtain ⟨N, hN⟩ := hj.exists
  let J := (periods ∘ (refine periods hp).indices) j
  let W := YangMills.wilsonFamily C
  let l := W.period J * W.denominator N
  let s := ⌈(step : ℝ) / W.mesh N⌉₊
  obtain ⟨w, d, mark, hl, hd, hfit, _, hret, hclip⟩ := hN
  change 2 * w + d + K * s + d + 2 ≤ l.val at hfit
  have hfit₀ : 2 * w + d + 2 ≤ l.val := by omega
  let μ : FiniteMeasure ℝ := ⟨nativeClippedRatioMeasure l (hβ N J) mark d s,
    nativeClippedRatioMeasure_isFinite l (hβ N J) mark hfit₀ s⟩
  refine ⟨μ, (FiniteMeasure.null_iff_toMeasure_null _ _).mpr
    (nativeClippedRatioMeasure_support l (hβ N J) mark d s), ?_⟩
  intro n hn
  have hPower : Continuous (fun x : ℝ => x ^ n) := continuous_id.pow n
  change |(∫ x, x ^ n ∂nativeClippedRatioMeasure l (hβ N J) mark d s) -
    unselectedWordGram S word (n * step)| < ε
  rw [integral_nativeClippedRatioMeasure l (hβ N J) mark hfit₀ s hPower]
  have hLong : 2 * w + d + n * s + d + 2 ≤ l.val := by
    have := Nat.mul_le_mul_right s hn
    omega
  have hCorr := nativeComplexSlabRay_sub_clippedRatioEval_bounds l (hβ N J) hl mark hd
    (by omega : 1 ≤ d) hLong
  let c := complexClippedRatioEval l (hβ N J) mark d s (fun x => x ^ n)
  let a := nativeComplexSlabRay l (W.beta N J) mark d s n
  let b := unselectedWordGram S word (n * step)
  have hRefFit : w + d + w < l.val := by omega
  have hClipBound : |c - a| ≤ ε / 2 := by
    rw [abs_sub_comm, abs_of_nonneg hCorr.1]
    exact hCorr.2.trans (hclip n hn hRefFit)
  change |c - b| < ε
  rw [show c - b = (c - a) + (a - b) by ring]
  exact (abs_add_le _ _).trans_lt (by linarith [hret n hn])

#print axioms matchedWord_exists_clippedReferenceMeasure

/-- A continuous test of the clipped ratio measure on a single fitted
Wilson packet approaches the same test of its continuum word measure.
The horizon and the literal opposite-mark correction are chosen before
either cutoff limit. -/
theorem eventually_nativeClipped_integral_approx_of_matched_returns_with_gap
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (hβ : ∀ N J, 0 ≤ (YangMills.wilsonFamily C).beta N J)
    (word : YM.OS.Future C.book YM.timeAxis) {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hz : ∀ i, lo ≤ YM.Word.positions word.val i YM.timeAxis ∧
      YM.Word.positions word.val i YM.timeAxis ≤ hi)
    {step : ℝ≥0} (hstep : 0 < step) (horizon : ℕ)
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hsupp : ν (Icc (0 : ℝ) 1)ᶜ = 0)
    (hmom : ∀ n : ℕ, (∫ x, x ^ n ∂ν) = unselectedWordGram S word (n * step))
    {f : ℝ → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      let J := (periods ∘ (refine periods hp).indices) j
      let W := YangMills.wilsonFamily C
      let l := W.period J * W.denominator N
      let s := ⌈(step : ℝ) / W.mesh N⌉₊
      ∃ (w d : ℕ) (mark : ComplexSlabMark (NovSpatialTorus l) w),
        3 ≤ l.val ∧ 2 ≤ d ∧ d = 2 * (⌈lo / W.mesh N⌉₊ - nativePacketRadius C (YM.Word.tokens word.val)) ∧ 2 * w + d + max 3 horizon * s + 2 ≤ l.val ∧
        (∀ n ≤ max 3 horizon, alignedNativeWordMoment word step n J N =
          nativeComplexSlabRay l (W.beta N J) mark d s n) ∧
        |(∫ x, f x ∂nativeClippedRatioMeasure l (hβ N J) mark d s) - ∫ x, f x ∂ν| < ε := by
  obtain ⟨K, δ, hδ, htest⟩ := finite_powerMoments_control_integral_Icc hsupp hf hε
  let K' := max (max 3 horizon) K
  have hK : max 3 horizon ≤ K' := le_max_left _ _
  have hNative := eventually_nativeClipped_horizon_with_gap F matched hg hp hChosen hβ word
    hlo hhi hz hstep K' (half_pos hδ)
  refine hNative.mono fun j hj => hj.mono fun N hN => ?_
  let J := (periods ∘ (refine periods hp).indices) j
  let W := YangMills.wilsonFamily C
  let l := W.period J * W.denominator N
  let s := ⌈(step : ℝ) / W.mesh N⌉₊
  obtain ⟨w, d, mark, hl, hd, hgap, hfit, hread, hret, hclip⟩ := hN
  change 2 * w + d + K' * s + d + 2 ≤ l.val at hfit
  have hfitsmall : 2 * w + d + max 3 horizon * s + 2 ≤ l.val := by
    have := Nat.mul_le_mul_right s hK
    omega
  let μ := nativeClippedRatioMeasure l (hβ N J) mark d s
  letI : IsFiniteMeasure μ := nativeClippedRatioMeasure_isFinite l (hβ N J) mark (by omega) s
  refine ⟨w, d, mark, hl, hd, hgap, hfitsmall,
    fun n hn => hread n (hn.trans hK), ?_⟩
  apply htest μ (nativeClippedRatioMeasure_support l (hβ N J) mark d s)
  intro n hn
  have hn' : n ≤ K' := hn.trans (le_max_right _ _)
  have hLong : 2 * w + d + n * s + d + 2 ≤ l.val := by
    have := Nat.mul_le_mul_right s hn'
    omega
  have hPower : Continuous (fun x : ℝ => x ^ n) := continuous_id.pow n
  change |(∫ x, x ^ n ∂nativeClippedRatioMeasure l (hβ N J) mark d s) - ∫ x, x ^ n ∂ν| < δ
  rw [integral_nativeClippedRatioMeasure l (hβ N J) mark (by omega) s hPower]
  let c := complexClippedRatioEval l (hβ N J) mark d s (fun x => x ^ n)
  let a := nativeComplexSlabRay l (W.beta N J) mark d s n
  let b := ∫ x, x ^ n ∂ν
  have hCorr := nativeComplexSlabRay_sub_clippedRatioEval_bounds l (hβ N J) hl mark hd
    (by omega : 1 ≤ d) hLong
  have hClipBound : |c - a| ≤ δ / 2 := by
    rw [abs_sub_comm, abs_of_nonneg hCorr.1]
    have hRefFit : w + d + w < l.val := by omega
    exact hCorr.2.trans (hclip n hn' hRefFit)
  have hReturn : |a - b| < δ / 2 := by
    dsimp [a, b]
    rw [hmom]
    exact hret n hn'
  change |c - b| < δ
  rw [show c - b = (c - a) + (a - b) by ring]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- The fitted result with the separation identity suppressed. -/
theorem eventually_nativeClipped_integral_approx_of_matched_returns
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (hβ : ∀ N J, 0 ≤ (YangMills.wilsonFamily C).beta N J)
    (word : YM.OS.Future C.book YM.timeAxis) {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hz : ∀ i, lo ≤ YM.Word.positions word.val i YM.timeAxis ∧
      YM.Word.positions word.val i YM.timeAxis ≤ hi)
    {step : ℝ≥0} (hstep : 0 < step) (horizon : ℕ)
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hsupp : ν (Icc (0 : ℝ) 1)ᶜ = 0)
    (hmom : ∀ n : ℕ, (∫ x, x ^ n ∂ν) = unselectedWordGram S word (n * step))
    {f : ℝ → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      let J := (periods ∘ (refine periods hp).indices) j
      let W := YangMills.wilsonFamily C
      let l := W.period J * W.denominator N
      let s := ⌈(step : ℝ) / W.mesh N⌉₊
      ∃ (w d : ℕ) (mark : ComplexSlabMark (NovSpatialTorus l) w),
        3 ≤ l.val ∧ 2 ≤ d ∧ 2 * w + d + max 3 horizon * s + 2 ≤ l.val ∧
        (∀ n ≤ max 3 horizon, alignedNativeWordMoment word step n J N =
          nativeComplexSlabRay l (W.beta N J) mark d s n) ∧
        |(∫ x, f x ∂nativeClippedRatioMeasure l (hβ N J) mark d s) - ∫ x, f x ∂ν| < ε := by
  have h := eventually_nativeClipped_integral_approx_of_matched_returns_with_gap F
    matched hg hp hChosen hβ word hlo hhi hz hstep horizon hsupp hmom hf hε
  refine h.mono fun _ hj => hj.mono fun _ hN => ?_
  obtain ⟨w, d, mark, hl, hd, _, hfit, hread, htest⟩ := hN
  exact ⟨w, d, mark, hl, hd, hfit, hread, htest⟩

#print axioms eventually_nativeClipped_integral_approx_of_matched_returns

/-- A measure representing the continuum word returns fixes the limiting
signed window of the actual Wilson packet at any requested precision.
The reference reflected return bounds clipping on the same fitted cylinder.
All required offsets are chosen before the period and mesh filters. -/
theorem eventually_nativeFourOffsetWindow_approx_of_matched_returns
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (hβ : ∀ N J, 0 ≤ (YangMills.wilsonFamily C).beta N J)
    (word : YM.OS.Future C.book YM.timeAxis) {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hz : ∀ i, lo ≤ YM.Word.positions word.val i YM.timeAxis ∧
      YM.Word.positions word.val i YM.timeAxis ≤ hi)
    {step : ℝ≥0} {M : ℝ} (hstep : 0 < step) (hM : 0 < M)
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hsupp : ν (Icc (0 : ℝ) 1)ᶜ = 0)
    (hmom : ∀ n : ℕ, (∫ x, x ^ n ∂ν) = unselectedWordGram S word (n * step))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      let J := (periods ∘ (refine periods hp).indices) j
      let W := YangMills.wilsonFamily C
      let l := W.period J * W.denominator N
      let s := ⌈(step : ℝ) / W.mesh N⌉₊
      let q := Real.exp (-((step : ℝ) * M) / (s : ℝ))
      ∃ (w d : ℕ) (mark : ComplexSlabMark (NovSpatialTorus l) w),
        3 ≤ l.val ∧ 2 ≤ d ∧ 2 * w + d + 3 * s + 2 ≤ l.val ∧
        (∀ n ≤ 3, alignedNativeWordMoment word step n J N =
          nativeComplexSlabRay l (W.beta N J) mark d s n) ∧
        |complexFourOffsetWindow l (hβ N J) mark d s q -
          ∫ x, max 0 ((x ^ 2 - Real.exp (-(2 * (step : ℝ) * M))) * (1 - x)) ∂ν| < ε := by
  let γ := Real.exp (-(2 * (step : ℝ) * M))
  let f (x : ℝ) := max 0 ((x ^ 2 - γ) * (1 - x))
  have hf : Continuous f :=
    continuous_const.max (((continuous_id.pow 2).sub continuous_const).mul
      (continuous_const.sub continuous_id))
  refine (eventually_nativeClipped_integral_approx_of_matched_returns F matched hg hp hChosen
    hβ word hlo hhi hz hstep 0 hsupp hmom hf hε).mono fun j hj => hj.mono fun N hN => ?_
  let J := (periods ∘ (refine periods hp).indices) j
  let W := YangMills.wilsonFamily C
  let l := W.period J * W.denominator N
  let s := ⌈(step : ℝ) / W.mesh N⌉₊
  let q := Real.exp (-((step : ℝ) * M) / (s : ℝ))
  obtain ⟨w, d, mark, hl, hd, hfit, hread, hTest⟩ := hN
  change 2 * w + d + 3 * s + 2 ≤ l.val at hfit
  have hstep' : 0 < (step : ℝ) := by exact_mod_cast hstep
  have hStride : 0 < (s : ℝ) := by
    have hMesh : 0 < W.mesh N := by unfold W YangMills.WilsonFamily.mesh; positivity
    exact (div_pos hstep' hMesh).trans_le (Nat.le_ceil _)
  have hq₁ : q ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hstep'.le hM.le)) hStride.le)
  have hq : q ^ (2 * s) = γ := by
    rw [show q = Real.exp (-((step : ℝ) * M) / (s : ℝ)) by rfl, ← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  refine ⟨w, d, mark, hl, hd, hfit, hread, ?_⟩
  rw [integral_nativeClippedRatioMeasure l (hβ N J) mark (by omega) s hf] at hTest
  change |complexFourOffsetWindow l (hβ N J) mark d s q - ∫ x, f x ∂ν| < ε
  rw [complexFourOffsetWindow_eq_clippedRatioEval l (hβ N J) mark hfit (Real.exp_pos _).le hq₁, hq]
  exact hTest

#print axioms eventually_nativeFourOffsetWindow_approx_of_matched_returns

/-- The matched SU(2) word itself supplies the compact reference measure
for the ordered four-offset window. Its signed spectral test is approached
by the original Wilson windows on a fitted literal mark at each cutoff. -/
theorem matchedWord_exists_signedWindow_reference
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (hβ : ∀ N J, 0 ≤ (YangMills.wilsonFamily C).beta N J)
    (word : YM.OS.Future C.book YM.timeAxis) {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hz : ∀ i, lo ≤ YM.Word.positions word.val i YM.timeAxis ∧
      YM.Word.positions word.val i YM.timeAxis ≤ hi)
    {step : ℝ≥0} (hstep : 0 < step) :
    ∃ ν : FiniteMeasure ℝ, ν (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      (∀ n : ℕ, (∫ x, x ^ n ∂(ν : Measure ℝ)) = unselectedWordGram S word (n * step)) ∧
      ∀ M : ℝ, 0 < M → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ j in atTop, ∀ᶠ N in atTop,
          let J := (periods ∘ (refine periods hp).indices) j
          let W := YangMills.wilsonFamily C
          let l := W.period J * W.denominator N
          let s := ⌈(step : ℝ) / W.mesh N⌉₊
          let q := Real.exp (-((step : ℝ) * M) / (s : ℝ))
          ∃ (w d : ℕ) (mark : ComplexSlabMark (NovSpatialTorus l) w),
            3 ≤ l.val ∧ 2 ≤ d ∧ 2 * w + d + 3 * s + 2 ≤ l.val ∧
            (∀ n ≤ 3, alignedNativeWordMoment word step n J N =
              nativeComplexSlabRay l (W.beta N J) mark d s n) ∧
            |complexFourOffsetWindow l (hβ N J) mark d s q -
              ∫ x, max 0 ((x ^ 2 - Real.exp (-(2 * (step : ℝ) * M))) * (1 - x))
                ∂(ν : Measure ℝ)| < ε := by
  obtain ⟨ν, hsupp, hmom⟩ := matchedWord_exists_clippedReferenceMeasure F matched hg
    hp hChosen hβ word hlo hhi hz hstep
  refine ⟨ν, hsupp, hmom, fun M hM ε hε => ?_⟩
  exact eventually_nativeFourOffsetWindow_approx_of_matched_returns F matched hg hp hChosen
    hβ word hlo hhi hz hstep hM ((FiniteMeasure.null_iff_toMeasure_null _ _).mp hsupp) hmom hε

#print axioms matchedWord_exists_signedWindow_reference

end NovemberBridge.WilsonClippedWindowMeasure
