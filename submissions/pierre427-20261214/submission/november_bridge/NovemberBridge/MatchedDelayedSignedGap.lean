import NovemberBridge.WilsonShiftedSignedShellRecovery
import NovemberBridge.MatchedFiniteMomentGapReduction
import MathIR.YM.DelayedSignedCompactGap

/-! A late signed Wilson stencil at the threshold rate is enough for
forward exclusion on a compact reference of every matched future word. -/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.MatchedDelayedSignedGap

open MeasureTheory Set Filter
open WilsonClippedWindowMeasure WilsonShiftedSignedShellRecovery
open MathIR.YM.DelayedSignedCompactGap MathIR.YM.OsterwalderSeiler
open MathIR.YM.ContinuumBernsteinWidderSpectralBridge
open scoped NNReal Topology

theorem exists_word_time_bounds
    {g : YM.Gauge} {C : YM.Family g} (word : YM.OS.Future C.book YM.timeAxis) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧
      ∀ i, lo ≤ YM.Word.positions word.val i YM.timeAxis ∧
        YM.Word.positions word.val i YM.timeAxis ≤ hi := by
  let y (i : Fin word.val.length) := YM.Word.positions word.val i YM.timeAxis
  by_cases h : Nonempty (Fin word.val.length)
  · letI := h
    let lo := Finset.univ.inf' Finset.univ_nonempty y
    let hi := Finset.univ.sup' Finset.univ_nonempty y
    have hLo (i : Fin word.val.length) : lo ≤ y i := Finset.inf'_le _ (Finset.mem_univ i)
    have hHi (i : Fin word.val.length) : y i ≤ hi := Finset.le_sup' _ (Finset.mem_univ i)
    refine ⟨lo, hi, ?_, ?_, fun i => ⟨hLo i, hHi i⟩⟩
    · dsimp [lo]
      rw [Finset.lt_inf'_iff]
      exact fun i _ => word.property.2 _ (List.get_mem _ _)
    · obtain ⟨i⟩ := h
      exact (hLo i).trans (hHi i)
  · exact ⟨1, 1, zero_lt_one, le_rfl, fun i => (h ⟨i⟩).elim⟩

/-- A late threshold-rate bound on the raw signed Wilson stencil need only be
checked on words whose selected GNS plants span densely. Each tested word has
its own compact reference, cutoff samples and constant. The threshold is common. -/
theorem matched_massGap_of_dense_late_aligned_delayedSigned
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (hβ : ∀ N J, 0 ≤ (YangMills.wilsonFamily C).beta N J)
    {τ : ℝ≥0} {M : ℝ} (hτ : 0 < τ) (hM : 0 < M)
    (words : Set (YM.OS.Future C.book YM.timeAxis))
    (hDense : Dense (Submodule.span ℂ (F.α.leaps.GNS.plant '' words) : Set F.α.leaps.H))
    (hLate : ∀ word ∈ words, ∃ A : ℝ,
      ∃ᶠ r : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop, ∃ᶠ N in atTop,
        let J := (periods ∘ (refine periods hp).indices) j
        let q := Real.exp (-(τ : ℝ) * M)
        shiftedSignedReturn r (q ^ 2) (fun k => alignedNativeWordMoment word τ k J N) ≤
          A * q ^ r + ε) :
    MassGap (YangMills.view F.action) M := by
  apply final_massGap_of_dense_unselected_word_firstDiff F hτ hM words hDense
  intro word hw
  obtain ⟨lo, hi, hlo, hhi, hz⟩ := exists_word_time_bounds word
  obtain ⟨ν, hν, hMom⟩ := matchedWord_exists_clippedReferenceMeasure F
    matched hg hp hChosen hβ word hlo hhi hz hτ
  have hSupp : (ν : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0 :=
    (FiniteMeasure.null_iff_toMeasure_null _ _).mp hν
  let q := Real.exp (-(τ : ℝ) * M)
  have hτ' : 0 < (τ : ℝ) := by exact_mod_cast hτ
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hτ') hM)
  obtain ⟨A, hA⟩ := hLate word hw
  have hFreq : ∃ᶠ r : ℕ in atTop,
      (∫ x, delayedSignedKernel q r x ∂(ν : Measure ℝ)) ≤ A * q ^ r := by
    refine hA.mono fun r hr => ?_
    obtain ⟨b₀, h₀, t₀⟩ := alignedNativeWordMoment_ordered_limits F matched hp hChosen word τ r
    obtain ⟨b₁, h₁, t₁⟩ := alignedNativeWordMoment_ordered_limits F matched hp hChosen word τ (r + 1)
    obtain ⟨b₂, h₂, t₂⟩ := alignedNativeWordMoment_ordered_limits F matched hp hChosen word τ (r + 2)
    obtain ⟨b₃, h₃, t₃⟩ := alignedNativeWordMoment_ordered_limits F matched hp hChosen word τ (r + 3)
    have hInner : ∀ᶠ j in atTop,
        Tendsto (fun N => shiftedSignedReturn r (q ^ 2)
          (fun k => alignedNativeWordMoment word τ k ((periods ∘ (refine periods hp).indices) j) N))
          atTop (𝓝 (b₂ j - b₃ j - q ^ 2 * (b₀ j - b₁ j))) := by
      filter_upwards [h₀, h₁, h₂, h₃] with j hi₀ hi₁ hi₂ hi₃
      exact (hi₂.sub hi₃).sub ((hi₀.sub hi₁).const_mul (q ^ 2))
    have hOuter := (t₂.sub t₃).sub ((t₀.sub t₁).const_mul (q ^ 2))
    have hNative : shiftedSignedReturn r (q ^ 2) (fun k =>
        unselectedWordGram S word (k * τ)) ≤ A * q ^ r :=
      le_of_ordered_frequently hInner hOuter hr
    rw [show delayedSignedKernel q r = shiftedSignedKernel r (q ^ 2) by
        funext x
        unfold delayedSignedKernel shiftedSignedKernel
        ring,
      shiftedSigned_integral_eq_shiftedSignedReturn hSupp r (q ^ 2)]
    simpa only [shiftedSignedReturn, hMom] using hNative
  refine ⟨(∫ x, 1 - x ∂(ν : Measure ℝ)), (Eventually.of_forall fun k : ℕ => ?_).frequently⟩
  have hPow (n : ℕ) : Integrable (fun x : ℝ => x ^ n) (ν : Measure ℝ) := by
    have hf : Continuous (fun x : ℝ => x ^ n) := continuous_id.pow n
    exact integrable_of_continuousOn_Icc hSupp hf.aestronglyMeasurable hf.continuousOn
  have hDiff (n : ℕ) : (∫ x, x ^ n * (1 - x) ∂(ν : Measure ℝ)) =
      unselectedWordGram S word (n * τ) - unselectedWordGram S word ((n + 1 : ℕ) * τ) := by
    simp_rw [mul_sub, mul_one, ← pow_succ]
    rw [integral_sub (hPow n) (hPow (n + 1)), hMom, hMom]
  have hBound := integral_delayedDecrement_le_of_frequently_delayedSigned_le hSupp hq.le hq1.le hFreq (2 * k)
  rw [hDiff] at hBound
  have hRate (n : ℕ) : q ^ n = Real.exp (-((n : ℝ) * τ * M)) := by
    unfold q
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hRate] at hBound
  push_cast at hBound
  simpa only [mul_comm (Real.exp _)] using hBound

/-- A late threshold-rate bound on the raw signed Wilson stencil for each
future word excludes positive subthreshold weight on the corresponding
compact reference. The delay can use its own cofinal cutoff samples and
the constant can depend on the word. The physical threshold is common. -/
theorem matched_massGap_of_late_aligned_delayedSigned
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (hβ : ∀ N J, 0 ≤ (YangMills.wilsonFamily C).beta N J)
    {τ : ℝ≥0} {M : ℝ} (hτ : 0 < τ) (hM : 0 < M)
    (hLate : ∀ word : YM.OS.Future C.book YM.timeAxis, ∃ A : ℝ,
      ∃ᶠ r : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop, ∃ᶠ N in atTop,
        let J := (periods ∘ (refine periods hp).indices) j
        let q := Real.exp (-(τ : ℝ) * M)
        shiftedSignedReturn r (q ^ 2) (fun k => alignedNativeWordMoment word τ k J N) ≤
          A * q ^ r + ε) :
    MassGap (YangMills.view F.action) M :=
  matched_massGap_of_dense_late_aligned_delayedSigned F matched hg hp hChosen hβ hτ hM univ
    (by simpa only [image_univ] using F.α.leaps.GNS.dense)
    (fun word _ => hLate word)

/-- A fixed lower bound on the insertion times suffices for the matched Wilson
test. The same selected chamber's heat range supplies density of these plants. -/
theorem matched_massGap_of_late_aligned_delayedSigned_after
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (hβ : ∀ N J, 0 ≤ (YangMills.wilsonFamily C).beta N J)
    {τ : ℝ≥0} {M : ℝ} (hτ : 0 < τ) (hM : 0 < M)
    (anchor : ℝ≥0)
    (hLate : ∀ word : YM.OS.Future C.book YM.timeAxis,
      (∀ z ∈ word.val, (anchor : ℝ) < z.1 YM.timeAxis) → ∃ A : ℝ,
      ∃ᶠ r : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop, ∃ᶠ N in atTop,
        let J := (periods ∘ (refine periods hp).indices) j
        let q := Real.exp (-(τ : ℝ) * M)
        shiftedSignedReturn r (q ^ 2) (fun k => alignedNativeWordMoment word τ k J N) ≤
          A * q ^ r + ε) :
    MassGap (YangMills.view F.action) M :=
  matched_massGap_of_dense_late_aligned_delayedSigned F matched hg hp hChosen hβ hτ hM _
    (final_dense_selected_words_after F anchor) hLate

#print axioms matched_massGap_of_dense_late_aligned_delayedSigned
#print axioms matched_massGap_of_late_aligned_delayedSigned_after
#print axioms matched_massGap_of_late_aligned_delayedSigned

end NovemberBridge.MatchedDelayedSignedGap
