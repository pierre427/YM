import NovemberBridge.WilsonNativePacketGapCertificates
import NovemberBridge.WilsonThermalTransitionRatio

/-! The matched four-offset estimate charges one directed measurement.
The earlier negative thermal and backward vacuum errors share the
cofinal ratio paid by the original reflected native packet. -/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonNativePacketForwardCertificate

open ReflectedSlabTransferTrace WilsonThermalTransitionWindow WilsonComplexSlabThermalDecrement
open WilsonVacuumFourOffsetCertificate WilsonThermalTransitionRatio WilsonNativePacketBackwardArrival
open MathIR.YM.OsterwalderSeiler
open Filter
open scoped NNReal Topology

/-- The vacuum deficit and the one outgoing excited-state decrement of
the original packet on the same cylinder. -/
def forwardOnlyFourOffsetBudget (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (d s : ℕ) (q : ℝ) : ℝ :=
  complexVacuumLowDeficit l hβ F d s q +
    complexOutgoingThermalDecrement l hβ F (l.val-2*w-d) d s

/-- The later positive error uses the forward decrement. The earlier
negative error uses only the reflected positive-lag ratio. -/
theorem nativeComplexSlabRay_fourOffset_le_forwardAndReference
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ} (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {d s : ℕ} (hd : 2 ≤ d)
    (hfit : 2*w+d+3*s+2 ≤ l.val)
    (hBack₀ : d ≤ l.val-2*w-(d+s)) (hBack₂ : d ≤ l.val-2*w-(d+3*s))
    {q γ η : ℝ} (hq : 0 ≤ q) (hγ : q^(2*s) ≤ γ)
    (hE : forwardOnlyFourOffsetBudget l hβ F d s q +
      γ*(((s : ℝ)/((((l.val-2*w-(d+s))-d : ℕ) : ℝ)+1)) *
        nativeReflectedComplexSlabPair l β (reflectComplexSlabMark _ F) d (by omega)) ≤ η) :
    nativeComplexSlabRay l β F d s 2 - nativeComplexSlabRay l β F d s 3 ≤
      γ*(nativeComplexSlabRay l β F d s 0 - nativeComplexSlabRay l β F d s 1) + η := by
  have hEarly := (nativeComplexSlabRay_signed_error_bounds l hβ hl F (d := d) (s := s) (r := 0)
    (show 1 ≤ d by omega) (by simpa only [zero_mul, add_zero] using hd)
    (by simp only [zero_mul, add_zero]; omega) (by simpa only [zero_mul, add_zero] using hBack₀)).2
  simp only [zero_mul, add_zero] at hEarly
  have hLate := (nativeComplexSlabRay_signed_error_bounds l hβ hl F (d := d) (s := s) (r := 2)
    (show 1 ≤ d by omega) (by omega) (by omega) (by omega)).1
  have hnext : d+2*s+s = d+3*s := by omega
  have hSoft := complexVacuumLaunch_fourOffset_le_low_deficit l hβ F d s hq
  rw [← hnext] at hSoft
  let re := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
  let im := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
  have hZ : 0 ≤ normPartition l hβ l.val := tsum_nonneg (fun i => re.pow_nonneg' i l.val)
  have hVac : 0 ≤ complexVacuumLaunch l hβ F d - complexVacuumLaunch l hβ F (d+s) :=
    sub_nonneg.mpr (div_le_div_of_nonneg_right (add_le_add (re.b0s_anti (Nat.le_add_right _ _))
      (im.b0s_anti (Nat.le_add_right _ _))) hZ)
  have hγ₀ : 0 ≤ γ := (pow_nonneg hq _).trans hγ
  have hγVac := mul_le_mul_of_nonneg_right hγ hVac
  have hγEarly := mul_le_mul_of_nonneg_left hEarly hγ₀
  dsimp only [forwardOnlyFourOffsetBudget] at hE
  linarith only [hLate, hSoft, hγVac, hγEarly, hE]

/-- An all-word matched gap criterion requiring only the vacuum deficit
and one forward excited-state decrement to be small. The complementary
leg and the reverse reference estimate hold on the same literal mark. -/
theorem matched_invariantMassGap_of_native_forward_only_certificates
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    {step : ℝ≥0} {M : ℝ} (hstep : 0 < step) (hM : 0 < M)
    (hsize : ∀ word : YM.OS.Future C.book YM.timeAxis,
      let tokens := YM.Word.tokens word.val
      let z := YM.Word.positions word.val
      ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧
        (∀ i : Fin word.val.length, lo ≤ z i YM.timeAxis ∧ z i YM.timeAxis ≤ hi) ∧
        ∀ K : ℕ, 3 ≤ K → ∀ η : ℝ, 0 < η → ∃ᶠ j : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
          let J := (periods ∘ (refine periods hp).indices) j
          let W := YangMills.wilsonFamily C
          let l := W.period J * W.denominator N
          let β := W.beta N J
          let a := W.mesh N
          let s := ⌈(step : ℝ)/a⌉₊
          ∃ (hβ : 0 ≤ β) (w d : ℕ) (mark : ComplexSlabMark (NovSpatialTorus l) w),
            3 ≤ l.val ∧ 2 ≤ d ∧ w+(d+K*s)+w+2 ≤ l.val ∧
            TransportedNativePacketLiteralMark C rfl tokens N J z lo hi w d mark ∧
            (∀ i : ℕ, i ≤ 3 → alignedNativeWordMoment word step i J N =
              nativeComplexSlabRay l β mark d s i) ∧
            forwardOnlyFourOffsetBudget l hβ mark d s (Real.exp (-(a*M))) ≤ η) :
    (YangMills.view F.action).HasMassGap M := by
  apply matched_invariantMassGap_of_aligned_four_offset F matched hp hChosen hstep hM
  intro word η hη
  obtain ⟨lo, hi, hlo, hhi, hz, htest⟩ := hsize word
  let tokens := YM.Word.tokens word.val
  let z := YM.Word.positions word.val
  let γ := Real.exp (-(2*(step : ℝ)*M))
  have hγ : γ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hη' : 0 < η/2 := by positivity
  have hs : 0 < (step : ℝ) := by exact_mod_cast hstep
  obtain ⟨B, hB, hcofinal⟩ := eventually_oppositePacket_return_lt matched hp C rfl
    tokens z word.property.1 hlo (fun i => (hz i).2)
  obtain ⟨T, hThreshold⟩ := exists_nat_gt (B/(η/2))
  have hT : 0 < (T : ℝ) := (div_pos hB hη').trans hThreshold
  have hBT : B < (T : ℝ)*(η/2) := (div_lt_iff₀ hη').mp hThreshold
  let width := 2*⌈lo/(step : ℝ)⌉₊
  let K := 3+T+width
  have hK : 3 ≤ K := by dsimp [K]; omega
  refine ((htest K hK (η/2) hη').and_eventually hcofinal).mono fun j hj => ?_
  refine (hj.1.and_eventually hj.2).mono fun N hN => ?_
  obtain ⟨hβ, w, d, mark, hl, hd, hspan, hmark, hread, hBudget⟩ := hN.1
  let W := YangMills.wilsonFamily C
  let J := (periods ∘ (refine periods hp).indices) j
  let l := W.period J * W.denominator N
  let a := W.mesh N
  let s := ⌈(step : ℝ)/a⌉₊
  let q := Real.exp (-(a*M))
  change w+(d+K*s)+w+2 ≤ l.val at hspan
  have hfit : 2*w+d+3*s+2 ≤ l.val := by
    have hm := Nat.mul_le_mul_right s hK
    omega
  have hdWidth : d ≤ width*s := literal_gap_le_strideMultiple C rfl tokens hs mark hmark
  have hLong₀ := complementary_leg_lower (r := 0) (K₀ := 3) hspan hdWidth (by decide)
  have hLong₂ := complementary_leg_lower (r := 2) (K₀ := 3) hspan hdWidth (by decide)
  simp only [Nat.reduceAdd, one_mul] at hLong₀ hLong₂
  have hBack₀ : d ≤ l.val-2*w-(d+s) := (Nat.le_add_right d (T*s)).trans hLong₀
  have hBack₂ : d ≤ l.val-2*w-(d+3*s) := (Nat.le_add_right d (T*s)).trans hLong₂
  have hReadOpposite := oppositeReference_transport C F.room.cutoff rfl tokens z hlo.le hhi mark hmark
    (show w+d+w < l.val by omega)
  have hOpposite := hN.2
  change ((W.finiteMoment N J (nativePacketReflectedTokens C (oppositeTokens C tokens))
      (oppositeNodes W z lo hi N J)).re : ℝ) < B at hOpposite
  rw [show (W.finiteMoment N J (nativePacketReflectedTokens C (oppositeTokens C tokens))
      (oppositeNodes W z lo hi N J)).re = _ from hReadOpposite] at hOpposite
  have hRef := reflectedRatio_le_of_long_leg hLong₀ hT hB hBT.le hOpposite.le
  have ha : 0 < a := by unfold a YangMills.WilsonFamily.mesh; positivity
  have hlower : (step : ℝ) ≤ a*(s : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have hγq : q^(2*s) ≤ γ := physical_fourOffset_multiplier hM.le hlower
  have hReference : γ*(((s : ℝ)/((((l.val-2*w-(d+s))-d : ℕ) : ℝ)+1)) *
      nativeReflectedComplexSlabPair l (W.beta N J) (reflectComplexSlabMark _ mark) d
        (by omega)) ≤ η/2 :=
    (mul_le_mul_of_nonneg_left hRef (Real.exp_pos _).le).trans
      (mul_le_of_le_one_left hη'.le hγ)
  have hE := (add_le_add hBudget hReference).trans_eq (show η/2+η/2 = η by ring)
  dsimp only
  rw [hread 2 (by decide), hread 3 le_rfl, hread 0 (by decide), hread 1 (by decide)]
  exact nativeComplexSlabRay_fourOffset_le_forwardAndReference l hβ hl mark hd hfit hBack₀ hBack₂
    (Real.exp_pos _).le hγq hE

#print axioms nativeComplexSlabRay_fourOffset_le_forwardAndReference
#print axioms matched_invariantMassGap_of_native_forward_only_certificates

/-- A common physical threshold from the positive part of the signed
transition excess. The same literal slab gives all four aligned moments.
The window is measured with the snapped stride but uses the exact
physical four-offset multiplier. -/
theorem matched_invariantMassGap_of_signed_transition_window
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    {step : ℝ≥0} {M : ℝ} (hstep : 0 < step) (hM : 0 < M)
    (hsize : ∀ (word : YM.OS.Future C.book YM.timeAxis) (η : ℝ), 0 < η →
      ∃ᶠ j : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
        let J := (periods ∘ (refine periods hp).indices) j
        let W := YangMills.wilsonFamily C
        let l := W.period J * W.denominator N
        let β := W.beta N J
        let s := ⌈(step : ℝ) / W.mesh N⌉₊
        let q := Real.exp (-((step : ℝ) * M) / (s : ℝ))
        ∃ (hβ : 0 ≤ β) (w d : ℕ) (mark : ComplexSlabMark (NovSpatialTorus l) w),
          3 ≤ l.val ∧ 1 ≤ d ∧ 2 * w + d + 3 * s + 2 ≤ l.val ∧
          (∀ i : ℕ, i ≤ 3 → alignedNativeWordMoment word step i J N =
            nativeComplexSlabRay l β mark d s i) ∧
          complexFourOffsetWindow l hβ mark d s q ≤ η) :
    (YangMills.view F.action).HasMassGap M := by
  apply matched_invariantMassGap_of_aligned_four_offset F matched hp hChosen hstep hM
  intro word η hη
  refine (hsize word η hη).mono fun j hj => hj.mono fun N hN => ?_
  obtain ⟨hβ, w, d, mark, hl, hd, hfit, hread, hwindow⟩ := hN
  let J := (periods ∘ (refine periods hp).indices) j
  let W := YangMills.wilsonFamily C
  let l := W.period J * W.denominator N
  let s := ⌈(step : ℝ) / W.mesh N⌉₊
  let q := Real.exp (-((step : ℝ) * M) / (s : ℝ))
  have hstep' : 0 < (step : ℝ) := by exact_mod_cast hstep
  have ha : 0 < W.mesh N := by unfold YangMills.WilsonFamily.mesh; positivity
  have hs : 0 < (s : ℝ) :=
    (div_pos hstep' ha).trans_le (Nat.le_ceil _)
  have hq₁ : q ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hstep'.le hM.le)) hs.le)
  have hq : q ^ (2 * s) = Real.exp (-(2 * (step : ℝ) * M)) := by
    rw [show q = Real.exp (-((step : ℝ) * M) / (s : ℝ)) by rfl, ← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have h := nativeComplexSlabRay_fourOffset_le_window l hβ hl mark hd hfit
    (Real.exp_pos _).le hq₁
  replace h := h.trans hwindow
  rw [hq] at h
  dsimp only
  rw [hread 2 (by decide), hread 3 le_rfl, hread 0 (by decide), hread 1 (by decide)]
  linarith only [h]

#print axioms matched_invariantMassGap_of_signed_transition_window

/-- It suffices to control the signed window on every fixed interior
strip. The ordered initial return bounds both removed edges, even if the
literal marks chosen at different tolerances are different. -/
theorem matched_invariantMassGap_of_signed_transition_interiors
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    {step : ℝ≥0} {M : ℝ} (hstep : 0 < step) (hM : 0 < M)
    (hsize : ∀ (word : YM.OS.Future C.book YM.timeAxis) (ε η : ℝ), 0 < ε → 0 < η →
      ∃ᶠ j : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
        let J := (periods ∘ (refine periods hp).indices) j
        let W := YangMills.wilsonFamily C
        let l := W.period J * W.denominator N
        let β := W.beta N J
        let s := ⌈(step : ℝ) / W.mesh N⌉₊
        let q := Real.exp (-((step : ℝ) * M) / (s : ℝ))
        ∃ (hβ : 0 ≤ β) (w d : ℕ) (mark : ComplexSlabMark (NovSpatialTorus l) w),
          3 ≤ l.val ∧ 1 ≤ d ∧ 2 * w + d + 3 * s + 2 ≤ l.val ∧
          (∀ i : ℕ, i ≤ 3 → alignedNativeWordMoment word step i J N =
            nativeComplexSlabRay l β mark d s i) ∧
          complexFourOffsetInteriorWindow l hβ mark d s q ε ≤ η) :
    (YangMills.view F.action).HasMassGap M := by
  apply matched_invariantMassGap_of_signed_transition_window F matched hp hChosen hstep hM
  intro word η hη
  let B := |unselectedWordGram S word 0| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hBcmp : unselectedWordGram S word (0 * step) < B := by
    rw [zero_mul]
    exact (le_abs_self _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hBound := eventually_alignedNativeWordMoment_lt F matched hp hChosen word step 0
    (by simpa only [Nat.cast_zero] using hBcmp)
  let ε := η / 2 / B
  have hε : 0 < ε := div_pos (half_pos hη) hB
  have hεB : ε * B = η / 2 := div_mul_cancel₀ _ hB.ne'
  refine ((hsize word ε (η / 2) hε (half_pos hη)).and_eventually hBound).mono fun j hj =>
    (hj.1.and_eventually hj.2).mono fun N hN => ?_
  obtain ⟨hβ, w, d, mark, hl, hd, hfit, hread, hInterior⟩ := hN.1
  let J := (periods ∘ (refine periods hp).indices) j
  let W := YangMills.wilsonFamily C
  let l := W.period J * W.denominator N
  let s := ⌈(step : ℝ) / W.mesh N⌉₊
  let q := Real.exp (-((step : ℝ) * M) / (s : ℝ))
  have hstep' : 0 < (step : ℝ) := by exact_mod_cast hstep
  have hq₁ : q ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hstep'.le hM.le)) (by positivity))
  have hAnchor : nativeComplexSlabRay l (W.beta N J) mark d s 0 < B := by
    rw [← hread 0 (by decide)]
    exact hN.2
  have h := complexFourOffsetWindow_le_edge_add_interior l hβ hl mark hd hfit
    (Real.exp_pos _).le hq₁ hε.le
  refine ⟨hβ, w, d, mark, hl, hd, hfit, hread, h.trans ?_⟩
  calc
    ε * nativeComplexSlabRay l (W.beta N J) mark d s 0 +
        complexFourOffsetInteriorWindow l hβ mark d s q ε ≤ ε * B + η / 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hAnchor.le hε.le) hInterior
    _ = η := by rw [hεB]; ring

#print axioms matched_invariantMassGap_of_signed_transition_interiors

end NovemberBridge.WilsonNativePacketForwardCertificate
