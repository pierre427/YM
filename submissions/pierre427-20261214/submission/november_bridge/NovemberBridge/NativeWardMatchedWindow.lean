import NovemberBridge.NativeWardTraceCompactMeasure
import NovemberBridge.NativeWardTraceWord
import NovemberBridge.WilsonClippedWindowMeasure
import MathIR.YM.ContinuumBernsteinWidderSpectralBridge

/-! The phasewise Ward estimate controls the actual matched SU(2) signed
Wilson window of the same centered grade-four trace word. -/

set_option autoImplicit false
noncomputable section

namespace NovemberBridge.NativeWardMatchedWindow

open YM.Boundary YM.EveryPhase YM.TraceExtension MeasureTheory Set Filter
open NativeWardTraceCompactMeasure NativeWardTraceWord
open WilsonClippedWindowMeasure WilsonThermalTransitionWindow ReflectedSlabTransferTrace
open WilsonComplexSlabThermalDecrement
open MathIR.YM.ContinuumBernsteinWidderSpectralBridge
open MathIR.YM.OsterwalderSeiler
open scoped NNReal Topology

/-- A continuous Ward reference test is bounded by the same phase
upper bound whenever its moments are the centered trace returns. -/
theorem nativeWard_reference_integral_le_of_phaseBound
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {t τ : ℝ≥0} (ht : 0 < t) (L : Almanac F) (hL : Completed F L)
    (μ : F.α.space.X → FiniteMeasure ℝ) (ν : FiniteMeasure ℝ)
    (hν : (ν : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0)
    (hνMom : ∀ n : ℕ, (∫ x, x ^ n ∂(ν : Measure ℝ)) =
      unselectedWordGram S (nativeWardTraceWord F t ht) (n * τ))
    (hμ : ∀ i, (μ i : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0)
    (hμMom : ∀ (i : F.α.space.X) (n : ℕ), (∫ x, x ^ n ∂(μ i : Measure ℝ)) =
      (S.useAt (F.α.ensemble i) (opposed (2 * (t : ℝ) + n * (τ : ℝ)))
        (fun _ => ⟨4, center F⟩)).re)
    {f : ℝ → ℝ} (hf : Continuous f) {K : ℝ}
    (hPhaseBound : ∀ i, (∫ x, f x ∂(μ i : Measure ℝ)) ≤ K) :
    (∫ x, f x ∂(ν : Measure ℝ)) ≤ K := by
  letI := F.phase.phase.decomposition.normalized
  letI (i : F.α.space.X) : IsFiniteMeasure (μ i : Measure ℝ) := (μ i).2
  have hShift (n : ℕ) :
      2 * ((t + (n : ℝ≥0) * τ / 2 : ℝ≥0) : ℝ) = 2 * (t : ℝ) + n * (τ : ℝ) := by
    push_cast
    ring
  have hPoint (n : ℕ) :
      (fun i => ∫ x, x ^ n ∂(μ i : Measure ℝ)) =
      (fun i => (S.useAt (F.α.ensemble i)
        (opposed (2 * ((t + (n : ℝ≥0) * τ / 2 : ℝ≥0) : ℝ)))
          (fun _ => ⟨4, center F⟩)).re) := by
    funext i
    rw [hμMom i n, hShift n]
  have hInt (n : ℕ) : Integrable (fun i => ∫ x, x ^ n ∂(μ i : Measure ℝ)) F.α.space.μ := by
    rw [hPoint n]
    exact (nativeWardTrace_phasePoint_integrable F t ht ((n : ℝ≥0) * τ)).re
  have hAvgMom (n : ℕ) : (∫ x, x ^ n ∂(ν : Measure ℝ)) =
      ∫ i, (∫ x, x ^ n ∂(μ i : Measure ℝ)) ∂F.α.space.μ := by
    rw [hνMom n, hPoint n]
    exact nativeWardTrace_gram_eq_integral_phasePoint F L hL t ht ((n : ℝ≥0) * τ)
  obtain ⟨hTestInt, hTestAvg⟩ :=
    integral_continuous_eq_phase_average_of_powerMoments F.α.space.μ
      (fun i => (μ i : Measure ℝ)) hμ hν
      hInt hAvgMom hf
  rw [hTestAvg]
  simpa using integral_mono hTestInt (integrable_const K) hPhaseBound

/-- A phase test upper bound may include one power moment. Its phase
average is the unselected Ward return of the same insertion. -/
theorem eventually_matched_nativeWard_clippedIntegral_le_of_phaseMomentBound_with_gap
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (hβ : ∀ N J, 0 ≤ (YangMills.wilsonFamily C).beta N J)
    {t τ : ℝ≥0} (ht : 0 < t) (hτ : 0 < τ) (horizon : ℕ)
    (L : Almanac F) (hL : Completed F L) (μ : F.α.space.X → FiniteMeasure ℝ)
    (hμ : ∀ i, (μ i : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0)
    (hμMom : ∀ (i : F.α.space.X) (n : ℕ), (∫ x, x ^ n ∂(μ i : Measure ℝ)) =
      (S.useAt (F.α.ensemble i) (opposed (2 * (t : ℝ) + n * (τ : ℝ)))
        (fun _ => ⟨4, center F⟩)).re)
    {f : ℝ → ℝ} (hf : Continuous f) (k : ℕ) (a : ℝ) {K ε : ℝ} (hε : 0 < ε)
    (hPhaseBound : ∀ i, (∫ x, f x ∂(μ i : Measure ℝ)) ≤ K + a * ∫ x, x ^ k ∂(μ i : Measure ℝ)) :
        ∀ᶠ j in atTop, ∀ᶠ N in atTop,
          let J := (periods ∘ (refine periods hp).indices) j
          let W := YangMills.wilsonFamily C
          let l := W.period J * W.denominator N
          let s := ⌈(τ : ℝ) / W.mesh N⌉₊
          ∃ (w d : ℕ) (mark : ComplexSlabMark (NovSpatialTorus l) w),
            3 ≤ l.val ∧ 2 ≤ d ∧ d = 2 * (⌈(t : ℝ) / W.mesh N⌉₊ -
              nativePacketRadius C (YM.Word.tokens (nativeWardTraceWord F t ht).val)) ∧ 2 * w + d + max 3 horizon * s + 2 ≤ l.val ∧
            (∀ n ≤ max 3 horizon, alignedNativeWordMoment (nativeWardTraceWord F t ht) τ n J N =
              nativeComplexSlabRay l (W.beta N J) mark d s n) ∧
            (∫ x, f x ∂nativeClippedRatioMeasure l (hβ N J) mark d s) <
              K + a * unselectedWordGram S (nativeWardTraceWord F t ht) (k * τ) + ε := by
  let word := nativeWardTraceWord F t ht
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hz : ∀ i, (t : ℝ) ≤ YM.Word.positions word.val i YM.timeAxis ∧
      YM.Word.positions word.val i YM.timeAxis ≤ (t : ℝ) := by
    intro i
    rw [nativeWardTraceWord_time_range F t ht i]
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨ν, hν, hνMom⟩ := matchedWord_exists_clippedReferenceMeasure F
    matched hg hp hChosen hβ word ht' le_rfl hz hτ
  let φ (x : ℝ) := f x - a * x ^ k
  have hφ : Continuous φ := hf.sub (continuous_const.mul (continuous_id.pow k))
  have hsupp := (FiniteMeasure.null_iff_toMeasure_null _ _).mp hν
  have hDiff (ξ : FiniteMeasure ℝ) (hξ : (ξ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0) :
      (∫ x, φ x ∂(ξ : Measure ℝ)) =
        (∫ x, f x ∂(ξ : Measure ℝ)) - a * ∫ x, x ^ k ∂(ξ : Measure ℝ) := by
    letI : IsFiniteMeasure (ξ : Measure ℝ) := ξ.2
    have hi := integrable_of_continuousOn_Icc hξ hf.aestronglyMeasurable hf.continuousOn
    have hp : Continuous (fun x : ℝ => x ^ k) := continuous_id.pow k
    have hj := integrable_of_continuousOn_Icc hξ hp.aestronglyMeasurable hp.continuousOn
    rw [show φ = (fun x => f x - a * x ^ k) from rfl, integral_sub hi (hj.const_mul a),
      integral_const_mul]
  have hBound := nativeWard_reference_integral_le_of_phaseBound F ht L hL μ ν
    hsupp hνMom hμ hμMom hφ (K := K) (fun i => by
      rw [hDiff (μ i) (hμ i)]
      exact sub_le_iff_le_add.mpr (hPhaseBound i))
  rw [hDiff ν hsupp, hνMom k] at hBound
  have hTest := eventually_nativeClipped_integral_approx_of_matched_returns_with_gap F
    matched hg hp hChosen hβ word ht' le_rfl hz hτ horizon
    ((FiniteMeasure.null_iff_toMeasure_null _ _).mp hν) hνMom hf hε
  refine hTest.mono fun j hj => hj.mono fun N hN => ?_
  obtain ⟨w, d, mark, hl, hd, hgap, hfit, hread, hTest⟩ := hN
  refine ⟨w, d, mark, hl, hd, hgap, hfit, hread, ?_⟩
  exact (sub_lt_iff_lt_add.mp ((abs_lt.mp hTest).2)).trans_le
    (by linarith only [hBound])

/-- A common phase upper bound for a continuous function on clipped
ratios controls the same test on the fitted native Ward transition law. -/
theorem eventually_matched_nativeWard_clippedIntegral_le_of_phaseBound_with_gap
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (hβ : ∀ N J, 0 ≤ (YangMills.wilsonFamily C).beta N J)
    {t τ : ℝ≥0} (ht : 0 < t) (hτ : 0 < τ) (horizon : ℕ)
    (L : Almanac F) (hL : Completed F L) (μ : F.α.space.X → FiniteMeasure ℝ)
    (hμ : ∀ i, (μ i : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0)
    (hμMom : ∀ (i : F.α.space.X) (n : ℕ), (∫ x, x ^ n ∂(μ i : Measure ℝ)) =
      (S.useAt (F.α.ensemble i) (opposed (2 * (t : ℝ) + n * (τ : ℝ)))
        (fun _ => ⟨4, center F⟩)).re)
    {f : ℝ → ℝ} (hf : Continuous f) {K ε : ℝ} (hε : 0 < ε)
    (hPhaseBound : ∀ i, (∫ x, f x ∂(μ i : Measure ℝ)) ≤ K) :
        ∀ᶠ j in atTop, ∀ᶠ N in atTop,
          let J := (periods ∘ (refine periods hp).indices) j
          let W := YangMills.wilsonFamily C
          let l := W.period J * W.denominator N
          let s := ⌈(τ : ℝ) / W.mesh N⌉₊
          ∃ (w d : ℕ) (mark : ComplexSlabMark (NovSpatialTorus l) w),
            3 ≤ l.val ∧ 2 ≤ d ∧ d = 2 * (⌈(t : ℝ) / W.mesh N⌉₊ -
              nativePacketRadius C (YM.Word.tokens (nativeWardTraceWord F t ht).val)) ∧ 2 * w + d + max 3 horizon * s + 2 ≤ l.val ∧
            (∀ n ≤ max 3 horizon, alignedNativeWordMoment (nativeWardTraceWord F t ht) τ n J N =
              nativeComplexSlabRay l (W.beta N J) mark d s n) ∧
            (∫ x, f x ∂nativeClippedRatioMeasure l (hβ N J) mark d s) < K + ε := by
  simpa only [zero_mul, add_zero] using
    eventually_matched_nativeWard_clippedIntegral_le_of_phaseMomentBound_with_gap F
      matched hg hp hChosen hβ ht hτ horizon L hL μ hμ hμMom hf 0 0 hε
      (fun i => by simpa only [zero_mul, add_zero] using hPhaseBound i)

/-- The fitted result with the separation identity suppressed. -/
theorem eventually_matched_nativeWard_clippedIntegral_le_of_phaseBound
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (hβ : ∀ N J, 0 ≤ (YangMills.wilsonFamily C).beta N J)
    {t τ : ℝ≥0} (ht : 0 < t) (hτ : 0 < τ) (horizon : ℕ)
    (L : Almanac F) (hL : Completed F L) (μ : F.α.space.X → FiniteMeasure ℝ)
    (hμ : ∀ i, (μ i : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0)
    (hμMom : ∀ (i : F.α.space.X) (n : ℕ), (∫ x, x ^ n ∂(μ i : Measure ℝ)) =
      (S.useAt (F.α.ensemble i) (opposed (2 * (t : ℝ) + n * (τ : ℝ)))
        (fun _ => ⟨4, center F⟩)).re)
    {f : ℝ → ℝ} (hf : Continuous f) {K ε : ℝ} (hε : 0 < ε)
    (hPhaseBound : ∀ i, (∫ x, f x ∂(μ i : Measure ℝ)) ≤ K) :
        ∀ᶠ j in atTop, ∀ᶠ N in atTop,
          let J := (periods ∘ (refine periods hp).indices) j
          let W := YangMills.wilsonFamily C
          let l := W.period J * W.denominator N
          let s := ⌈(τ : ℝ) / W.mesh N⌉₊
          ∃ (w d : ℕ) (mark : ComplexSlabMark (NovSpatialTorus l) w),
            3 ≤ l.val ∧ 2 ≤ d ∧ 2 * w + d + max 3 horizon * s + 2 ≤ l.val ∧
            (∀ n ≤ max 3 horizon, alignedNativeWordMoment (nativeWardTraceWord F t ht) τ n J N =
              nativeComplexSlabRay l (W.beta N J) mark d s n) ∧
            (∫ x, f x ∂nativeClippedRatioMeasure l (hβ N J) mark d s) < K + ε := by
  have h := eventually_matched_nativeWard_clippedIntegral_le_of_phaseBound_with_gap F
    matched hg hp hChosen hβ ht hτ horizon L hL μ hμ hμMom hf hε hPhaseBound
  refine h.mono fun _ hj => hj.mono fun _ hN => ?_
  obtain ⟨w, d, mark, hl, hd, _, hfit, hread, htest⟩ := hN
  exact ⟨w, d, mark, hl, hd, hfit, hread, htest⟩

#print axioms eventually_matched_nativeWard_clippedIntegral_le_of_phaseBound

/-- Transport any common phase upper bound for the same centered-trace
signed test to its fitted native Wilson windows in the ordered limits. -/
theorem eventually_matched_nativeWard_signedWindow_le_of_phaseBound
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (hβ : ∀ N J, 0 ≤ (YangMills.wilsonFamily C).beta N J)
    {t τ : ℝ≥0} (ht : 0 < t) (hτ : 0 < τ)
    (L : Almanac F) (hL : Completed F L) (μ : F.α.space.X → FiniteMeasure ℝ)
    (hμ : ∀ i, (μ i : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0)
    (hμMom : ∀ (i : F.α.space.X) (n : ℕ), (∫ x, x ^ n ∂(μ i : Measure ℝ)) =
      (S.useAt (F.α.ensemble i) (opposed (2 * (t : ℝ) + n * (τ : ℝ)))
        (fun _ => ⟨4, center F⟩)).re)
    {M K ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (hPhaseBound : ∀ i, (∫ x, max 0 ((x ^ 2 - Real.exp (-(2 * (τ : ℝ) * M))) * (1 - x))
      ∂(μ i : Measure ℝ)) ≤ K) :
        ∀ᶠ j in atTop, ∀ᶠ N in atTop,
          let J := (periods ∘ (refine periods hp).indices) j
          let W := YangMills.wilsonFamily C
          let l := W.period J * W.denominator N
          let s := ⌈(τ : ℝ) / W.mesh N⌉₊
          let q := Real.exp (-((τ : ℝ) * M) / (s : ℝ))
          ∃ (w d : ℕ) (mark : ComplexSlabMark (NovSpatialTorus l) w),
            3 ≤ l.val ∧ 2 ≤ d ∧ 2 * w + d + 3 * s + 2 ≤ l.val ∧
            (∀ n ≤ 3, alignedNativeWordMoment (nativeWardTraceWord F t ht) τ n J N =
              nativeComplexSlabRay l (W.beta N J) mark d s n) ∧
            complexFourOffsetWindow l (hβ N J) mark d s q <
              K + ε := by
  let f (x : ℝ) := max 0 ((x ^ 2 - Real.exp (-(2 * (τ : ℝ) * M))) * (1 - x))
  have hf : Continuous f := continuous_const.max
    (((continuous_id.pow 2).sub continuous_const).mul (continuous_const.sub continuous_id))
  have hBound := eventually_matched_nativeWard_clippedIntegral_le_of_phaseBound F
    matched hg hp hChosen hβ ht hτ 0 L hL μ hμ hμMom hf hε hPhaseBound
  refine hBound.mono fun j hj => hj.mono fun N hN => ?_
  let J := (periods ∘ (refine periods hp).indices) j
  let W := YangMills.wilsonFamily C
  let l := W.period J * W.denominator N
  let s := ⌈(τ : ℝ) / W.mesh N⌉₊
  let q := Real.exp (-((τ : ℝ) * M) / (s : ℝ))
  obtain ⟨w, d, mark, hl, hd, hfit, hread, hTest⟩ := hN
  change 2 * w + d + 3 * s + 2 ≤ l.val at hfit
  have hτ' : 0 < (τ : ℝ) := by exact_mod_cast hτ
  have hStride : 0 < (s : ℝ) := by
    have hMesh : 0 < W.mesh N := by unfold W YangMills.WilsonFamily.mesh; positivity
    exact (div_pos hτ' hMesh).trans_le (Nat.le_ceil _)
  have hq₁ : q ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hτ'.le hM.le)) hStride.le)
  have hq : q ^ (2 * s) = Real.exp (-(2 * (τ : ℝ) * M)) := by
    rw [show q = Real.exp (-((τ : ℝ) * M) / (s : ℝ)) by rfl, ← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  refine ⟨w, d, mark, hl, hd, hfit, hread, ?_⟩
  rw [integral_nativeClippedRatioMeasure l (hβ N J) mark (by omega) s hf] at hTest
  change complexFourOffsetWindow l (hβ N J) mark d s q < K + ε
  rw [complexFourOffsetWindow_eq_clippedRatioEval l (hβ N J) mark hfit (Real.exp_pos _).le hq₁, hq]
  exact hTest

/-- At each fixed small physical threshold, the actual matched signed
window of the native centered trace obeys the quartic Ward bound with
arbitrarily small slack along the mesh-then-period extraction.
The cutoffs and fitted marks may depend on the threshold and slack. -/
theorem eventually_matched_nativeWard_signedWindow_le_quartic
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (hβ : ∀ N J, 0 ≤ (YangMills.wilsonFamily C).beta N J)
    {t τ : ℝ≥0} (ht : 0 < t) (hτ : 0 < τ) :
    ∃ B M₀ : ℝ, 0 ≤ B ∧ 0 < M₀ ∧
      ∀ M ∈ Ioc (0 : ℝ) M₀, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ j in atTop, ∀ᶠ N in atTop,
          let J := (periods ∘ (refine periods hp).indices) j
          let W := YangMills.wilsonFamily C
          let l := W.period J * W.denominator N
          let s := ⌈(τ : ℝ) / W.mesh N⌉₊
          let q := Real.exp (-((τ : ℝ) * M) / (s : ℝ))
          ∃ (w d : ℕ) (mark : ComplexSlabMark (NovSpatialTorus l) w),
            3 ≤ l.val ∧ 2 ≤ d ∧ 2 * w + d + 3 * s + 2 ≤ l.val ∧
            (∀ n ≤ 3, alignedNativeWordMoment (nativeWardTraceWord F t ht) τ n J N =
              nativeComplexSlabRay l (W.beta N J) mark d s n) ∧
            complexFourOffsetWindow l (hβ N J) mark d s q <
              B * (τ : ℝ) ^ 2 * M ^ 4 / 2 + ε := by
  obtain ⟨L, hL⟩ := YM.EveryPhase.all_characters F
  obtain ⟨B, M₀, μ, hB, hM₀, hμ, hμMom, hQuartic⟩ :=
    exists_tracePhaseCompact_family F L hL ht hτ
  exact ⟨B, M₀, hB, hM₀, fun M hM ε hε =>
    eventually_matched_nativeWard_signedWindow_le_of_phaseBound F matched hg hp hChosen hβ
      ht hτ L hL μ hμ hμMom hM.1 hε (fun i => hQuartic i M hM)⟩

#print axioms eventually_matched_nativeWard_signedWindow_le_quartic

end NovemberBridge.NativeWardMatchedWindow
