import NovemberBridge.WilsonVacuumFourOffsetCertificate
import NovemberBridge.WilsonForwardDecrementCurvature

/-!
# A directional error budget for the Wilson four-offset comparison

The later difference needs an upper bound and the earlier difference needs
a lower bound. The negative backward vacuum term only enters at the earlier lag.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonDirectionalFourOffset

open ReflectedSlabTransferTrace WilsonThermalTransitionWindow WilsonNativeSlabSignedContrast
open WilsonComplexSlabThermalDecrement WilsonSamePeriodThermalDecrement
open WilsonVacuumFourOffsetCertificate WilsonForwardDecrementCurvature WilsonFourMarkPressure
open MathIR.YM.OsterwalderSeiler
open Filter
open scoped NNReal Topology

section Wilson

variable (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}

/-- Charge the forward measurement once and the reflected measurement and
early backward loss at the rate multiplier. -/
def directionalFourOffsetBudget (F : ComplexSlabMark (NovSpatialTorus l) w)
    (d s : ℕ) (q γ : ℝ) : ℝ :=
  let A := l.val-2*w-d
  let G := reflectComplexSlabMark (NovSpatialTorus l) F
  complexVacuumLowDeficit l hβ F d s q + complexOutgoingThermalDecrement l hβ F A d s +
    γ*(complexOutgoingThermalDecrement l hβ G A d s + backwardLoss l hβ F d s)

theorem directionalFourOffsetBudget_le_measured (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) (d s : ℕ) (q : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    directionalFourOffsetBudget l hβ F d s q γ ≤ measuredFourOffsetBudget l hβ F d s q γ := by
  have hlate : 0 ≤ backwardLoss l hβ F (d+2*s) s :=
    sub_nonneg.mpr (complexVacuumArrival_antitone l hβ hl F (by omega))
  dsimp only [directionalFourOffsetBudget, measuredFourOffsetBudget]
  exact add_le_add ((add_le_add le_rfl (le_max_left _ _)).trans (le_add_of_nonneg_right hlate))
    (mul_le_mul_of_nonneg_left (add_le_add (le_max_right _ _) le_rfl) hγ)

/-- The two directed budgets consume the same quadratic bare trace
loss and earlier excited blocks on the same cylinder. -/
theorem directionalFourOffsetBudget_le_quadraticTrace_add_earlierThermal
    (hl : 3 ≤ l.val) (F : ComplexSlabMark (NovSpatialTorus l) w) {d s u h : ℕ}
    (hd : 1 ≤ d) (hud : u < d) (hh : 1 ≤ h) (hFour : 4*w+2*d+h+2 ≤ l.val)
    (q : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    let G := reflectComplexSlabMark (NovSpatialTorus l) F
    let envelope (H : ComplexSlabMark (NovSpatialTorus l) w) :=
      Real.sqrt (nativeFourMark l (β := β) H.rePart H.re_gaugeInvariant d h (by omega)) +
        Real.sqrt (nativeFourMark l (β := β) H.imPart H.im_gaugeInvariant d h (by omega))
    directionalFourOffsetBudget l hβ F d s q γ ≤
      complexVacuumLowDeficit l hβ F d s q +
        Real.sqrt (WilsonBareTemporalDecrement.normPartitionQuadraticDrop l hβ l.val s) *
          (envelope F + γ * envelope G) +
        ((s : ℝ) / (Real.exp 1 * ((d-u : ℕ) : ℝ))) *
          (complexThermalReference l hβ F u + γ * complexThermalReference l hβ G u) +
        γ * backwardLoss l hβ F d s := by
  intro G envelope
  have hF := complexOutgoingThermalDecrement_le_quadraticTrace_add_earlierThermal_exp
    l hβ hl F hd hud hh hFour (d := s)
  have hG := complexOutgoingThermalDecrement_le_quadraticTrace_add_earlierThermal_exp
    l hβ hl G hd hud hh hFour (d := s)
  unfold directionalFourOffsetBudget
  exact (add_le_add (add_le_add le_rfl hF)
    (mul_le_mul_of_nonneg_left (add_le_add hG le_rfl) hγ)).trans_eq (by
      dsimp only [envelope]
      ring)

/-- The same positive reference gap pays the excited error with opposite
orientations in the two directions needed by the four-offset inequality. -/
theorem nativeComplexSlabRay_fourOffset_le_directional_budget (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {d s : ℕ} (hd : 2 ≤ d)
    (hfit : 2*w+d+3*s+2 ≤ l.val) (hback : d ≤ l.val-2*w-(d+s))
    {q γ η : ℝ} (hq : 0 ≤ q) (hγ : q^(2*s) ≤ γ)
    (hE : directionalFourOffsetBudget l hβ F d s q γ ≤ η) :
    nativeComplexSlabRay l β F d s 2 - nativeComplexSlabRay l β F d s 3 ≤
      γ*(nativeComplexSlabRay l β F d s 0 - nativeComplexSlabRay l β F d s 1) + η := by
  let R := l.val-2*w-(d+s)
  let G := reflectComplexSlabMark (NovSpatialTorus l) F
  have hR₂ : 2 ≤ R := by dsimp [R]; omega
  have hRnext : R+s = l.val-2*w-d := by dsimp [R]; omega
  have hRfit : 2*w+R+s+2 ≤ l.val := by omega
  have hRev := complexThermalReference_sub_le_samePeriodOutgoing l hβ G
    (u := d) (k := R) (show d ≤ R from hback) hRfit (le_rfl : s ≤ s)
  change complexThermalReference l hβ (reflectComplexSlabMark (NovSpatialTorus l) F) R -
    complexThermalReference l hβ (reflectComplexSlabMark (NovSpatialTorus l) F) (R+s) ≤ _ at hRev
  rw [complexThermalReference_reflect_eq_reverse l hβ F hR₂ (by omega),
    complexThermalReference_reflect_eq_reverse l hβ F (by omega) (by omega),
    show l.val-2*w-R = d+s by dsimp [R]; omega,
    show l.val-2*w-(R+s) = d by rw [hRnext]; omega] at hRev
  have hFwd := complexThermalReference_sub_le_samePeriodOutgoing l hβ F
    (u := d) (k := d+2*s) (by omega) (by omega) (le_rfl : s ≤ s)
  have hnext : d+2*s+s = d+3*s := by omega
  have h₀ := nativeReflectedComplexSlabPair_sub_eq_blocks l hβ hl F
    (k := d) (s := s) (by omega) (by omega)
  have h₂ := nativeReflectedComplexSlabPair_sub_eq_blocks l hβ hl F
    (k := d+2*s) (s := s) (by omega) (by omega)
  have hArrival₀ : nativeComplexSlabRay l β F d s 0 - nativeComplexSlabRay l β F d s 1 =
      complexVacuumLaunch l hβ F d - complexVacuumLaunch l hβ F (d+s) - backwardLoss l hβ F d s +
        (complexThermalReference l hβ F d - complexThermalReference l hβ F (d+s)) := by
    simpa only [nativeComplexSlabRay, zero_mul, add_zero, one_mul, backwardLoss,
      dif_pos (show w+d+w < l.val by omega), dif_pos (show w+(d+s)+w < l.val by omega)] using h₀
  have hArrival₂ : nativeComplexSlabRay l β F d s 2 - nativeComplexSlabRay l β F d s 3 =
      complexVacuumLaunch l hβ F (d+2*s) - complexVacuumLaunch l hβ F (d+2*s+s) -
        backwardLoss l hβ F (d+2*s) s +
        (complexThermalReference l hβ F (d+2*s) - complexThermalReference l hβ F (d+2*s+s)) := by
    simpa only [nativeComplexSlabRay, hnext, backwardLoss,
      dif_pos (show w+(d+2*s)+w < l.val by omega), dif_pos (show w+(d+3*s)+w < l.val by omega)] using h₂
  have hBack₂ : 0 ≤ backwardLoss l hβ F (d+2*s) s :=
    sub_nonneg.mpr (complexVacuumArrival_antitone l hβ hl F (by omega))
  have hEarly : complexVacuumLaunch l hβ F d - complexVacuumLaunch l hβ F (d+s) ≤
      nativeComplexSlabRay l β F d s 0 - nativeComplexSlabRay l β F d s 1 +
        (complexOutgoingThermalDecrement l hβ G (l.val-2*w-d) d s + backwardLoss l hβ F d s) := by
    linarith only [hArrival₀, hRev]
  let re := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
  let im := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
  have hZ : 0 ≤ normPartition l hβ l.val := tsum_nonneg (fun i => re.pow_nonneg' i l.val)
  have hVac : 0 ≤ complexVacuumLaunch l hβ F d - complexVacuumLaunch l hβ F (d+s) :=
    sub_nonneg.mpr (div_le_div_of_nonneg_right (add_le_add (re.b0s_anti (Nat.le_add_right _ _))
      (im.b0s_anti (Nat.le_add_right _ _))) hZ)
  have hSoft := complexVacuumLaunch_fourOffset_le_low_deficit l hβ F d s hq
  rw [← hnext] at hSoft
  have hγ₀ : 0 ≤ γ := (pow_nonneg hq _).trans hγ
  have hγVac := mul_le_mul_of_nonneg_right hγ hVac
  have hγEarly := mul_le_mul_of_nonneg_left hEarly hγ₀
  dsimp only [directionalFourOffsetBudget] at hE
  linarith only [hArrival₂, hBack₂, hSoft, hγVac, hγEarly, hFwd, hE]

end Wilson

/-- The matched gap criterion only needs the early backward loss. The two
directions of the thermal budget are charged separately on each cutoff. -/
theorem matched_invariantMassGap_of_directional_vacuum_certificates
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    {step : ℝ≥0} {M : ℝ} (hstep : 0 < step) (hM : 0 < M)
    (hcert : ∀ (word : YM.OS.Future C.book YM.timeAxis) (η : ℝ), 0 < η →
      ∃ᶠ j : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
        let J := (periods ∘ (refine periods hp).indices) j
        let W := YangMills.wilsonFamily C
        let l := W.period J * W.denominator N
        let β := W.beta N J
        let a := W.mesh N
        let s := ⌈(step : ℝ)/a⌉₊
        let γ := Real.exp (-(2*(step : ℝ)*M))
        ∃ (hβ : 0 ≤ β) (w d : ℕ) (mark : ComplexSlabMark (NovSpatialTorus l) w),
          3 ≤ l.val ∧ 2 ≤ d ∧ 2*w+d+3*s+2 ≤ l.val ∧ d ≤ l.val-2*w-(d+s) ∧
          (∀ i : ℕ, i ≤ 3 → alignedNativeWordMoment word step i J N =
            nativeComplexSlabRay l β mark d s i) ∧
          directionalFourOffsetBudget l hβ mark d s (Real.exp (-(a*M))) γ ≤ η) :
    (YangMills.view F.action).HasMassGap M := by
  apply matched_invariantMassGap_of_aligned_four_offset F matched hp hChosen hstep hM
  intro word η hη
  refine (hcert word η hη).mono fun j hj => hj.mono fun N hN => ?_
  dsimp only at hN ⊢
  obtain ⟨hβ, w, d, mark, hl, hd, hfit, hback, hread, hE⟩ := hN
  rw [hread 2 (by decide), hread 3 le_rfl, hread 0 (by decide), hread 1 (by decide)]
  apply nativeComplexSlabRay_fourOffset_le_directional_budget _ hβ hl mark hd hfit hback
    (Real.exp_pos _).le _ hE
  let a := (YangMills.wilsonFamily C).mesh N
  have ha : 0 < a := by unfold a YangMills.WilsonFamily.mesh; positivity
  let s := ⌈(step : ℝ)/a⌉₊
  have hlower : (step : ℝ) ≤ a*(s : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp (Nat.le_ceil _)
  exact physical_fourOffset_multiplier hM.le hlower

#print axioms directionalFourOffsetBudget_le_quadraticTrace_add_earlierThermal
#print axioms nativeComplexSlabRay_fourOffset_le_directional_budget
#print axioms matched_invariantMassGap_of_directional_vacuum_certificates

end NovemberBridge.WilsonDirectionalFourOffset
