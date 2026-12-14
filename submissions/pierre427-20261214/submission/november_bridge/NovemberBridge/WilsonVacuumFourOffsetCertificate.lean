import NovemberBridge.WilsonNativeWardPhysicalSignal
import NovemberBridge.MatchedNativeFutureWord
import NovemberBridge.MatchedPublicPhaseReadout
import NovemberBridge.WilsonOutgoingMixedPressure

/-!
# Low vacuum energies in the native four-offset criterion

The vacuum launch has a positive spectral measure. Only vacuum-launched
energies below the proposed decay rate give a positive four-offset deficit.
The comparison to the original finite Wilson observations keeps the measured
excited error and the backward vacuum loss explicit.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonVacuumFourOffsetCertificate

open ReflectedSlabTransferTrace WilsonThermalTransitionWindow WilsonNativeSlabSignedContrast
open WilsonComplexSlabThermalDecrement WilsonNativeWardPhysicalSignal WilsonSamePeriodThermalDecrement
open WilsonOutgoingMixedPressure WilsonMarkedShorterPeriod
open MathIR.YM.OsterwalderSeiler
open Filter
open scoped NNReal Topology

section Spectral

variable {ι : Type*} [DecidableEq ι] (D : SpectralPairData ι)

/-- Positive part of the four-offset deficit on the vacuum-launch row.
The excess is supported on the ratios strictly above the proposed cap. -/
def vacuumLowDeficit (d s : ℕ) (q : ℝ) : ℝ :=
  ∑' i, if i = D.i₀ then 0 else
    D.ρ i ^ d * (1-D.ρ i ^ s) * max 0 (D.ρ i ^ (2*s)-q^(2*s)) * D.c D.i₀ i

theorem vacuumLowDeficit_spectral (d s : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    D.b0s (d+2*s) - D.b0s (d+3*s) ≤
      q^(2*s)*(D.b0s d-D.b0s (d+s)) + vacuumLowDeficit D d s q := by
  let W (n : ℕ) (i : ι) := if i = D.i₀ then 0 else D.ρ i ^ n * D.c D.i₀ i
  let L (i : ι) := if i = D.i₀ then 0 else
    D.ρ i ^ d * (1-D.ρ i ^ s) * max 0 (D.ρ i ^ (2*s)-q^(2*s)) * D.c D.i₀ i
  have hW (n : ℕ) : Summable (W n) := D.summable_ite
    (fun i => mul_nonneg (D.pow_nonneg' i n) (D.c_nonneg D.i₀ i)) (D.summable_row_pow n D.i₀)
  have hL : Summable L := (D.row_summable D.i₀).of_nonneg_of_le (fun i => by
    by_cases hi : i = D.i₀
    · simp [L, hi]
    simpa only [L, if_neg hi] using mul_nonneg (mul_nonneg (mul_nonneg (D.pow_nonneg' i d)
      (sub_nonneg.mpr (D.pow_le_one' i s))) (le_max_left _ _)) (D.c_nonneg D.i₀ i)) (fun i => by
    by_cases hi : i = D.i₀
    · simpa [L, hi] using D.c_nonneg D.i₀ i
    simp only [L, if_neg hi]
    have hmax : max 0 (D.ρ i ^ (2*s)-q^(2*s)) ≤ 1 :=
      max_le zero_le_one ((sub_le_self _ (pow_nonneg hq _)).trans (D.pow_le_one' i _))
    have hfactor := mul_le_one₀ (D.pow_le_one' i d) (sub_nonneg.mpr (D.pow_le_one' i s))
      (sub_le_self _ (D.pow_nonneg' i s))
    exact mul_le_of_le_one_left (D.c_nonneg _ _)
      (mul_le_one₀ hfactor (le_max_left _ _) hmax))
  change (∑' i, W (d+2*s) i) - (∑' i, W (d+3*s) i) ≤
    q^(2*s)*((∑' i, W d i)-(∑' i, W (d+s) i)) + ∑' i, L i
  rw [← Summable.tsum_sub (hW (d+2*s)) (hW (d+3*s)),
    ← Summable.tsum_sub (hW d) (hW (d+s)), ← tsum_mul_left,
    ← Summable.tsum_add (((hW d).sub (hW (d+s))).mul_left _) hL]
  apply ((hW (d+2*s)).sub (hW (d+3*s))).tsum_le_tsum _
    ((((hW d).sub (hW (d+s))).mul_left _).add hL)
  intro i
  by_cases hi : i = D.i₀
  · simp [W, L, hi]
  let x := D.ρ i
  let a := D.c D.i₀ i
  have hbase : 0 ≤ x^d*(1-x^s)*a :=
    mul_nonneg (mul_nonneg (D.pow_nonneg' i d) (sub_nonneg.mpr (D.pow_le_one' i s))) (D.c_nonneg _ _)
  simp only [W, L, if_neg hi]
  change x^(d+2*s)*a - x^(d+3*s)*a ≤
    q^(2*s)*(x^d*a-x^(d+s)*a) + x^d*(1-x^s)*max 0 (x^(2*s)-q^(2*s))*a
  rw [show d+3*s = d+2*s+s by omega, pow_add x (d+2*s), pow_add x d (2*s), pow_add x d s]
  have hsoft := mul_le_mul_of_nonneg_left
    (le_max_right 0 (x^(2*s)-q^(2*s))) hbase
  calc
    _ = q^(2*s)*(x^d*a-x^d*x^s*a) + x^d*(1-x^s)*a*(x^(2*s)-q^(2*s)) := by ring
    _ ≤ q^(2*s)*(x^d*a-x^d*x^s*a) + x^d*(1-x^s)*a*max 0 (x^(2*s)-q^(2*s)) :=
      add_le_add_right hsoft _
    _ = _ := by ring

end Spectral

section Wilson

variable (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}

def complexVacuumLowDeficit (F : ComplexSlabMark (NovSpatialTorus l) w) (d s : ℕ) (q : ℝ) : ℝ :=
  (vacuumLowDeficit (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant) d s q +
   vacuumLowDeficit (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant) d s q) /
    normPartition l hβ l.val

theorem complexVacuumLaunch_fourOffset_le_low_deficit (F : ComplexSlabMark (NovSpatialTorus l) w)
    (d s : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    complexVacuumLaunch l hβ F (d+2*s) - complexVacuumLaunch l hβ F (d+3*s) ≤
      q^(2*s)*(complexVacuumLaunch l hβ F d - complexVacuumLaunch l hβ F (d+s)) +
        complexVacuumLowDeficit l hβ F d s q := by
  let re := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
  let im := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
  have hZ : 0 ≤ normPartition l hβ l.val := tsum_nonneg (fun i => re.pow_nonneg' i l.val)
  have hRe := div_le_div_of_nonneg_right (vacuumLowDeficit_spectral re d s hq) hZ
  have hIm := div_le_div_of_nonneg_right (vacuumLowDeficit_spectral im d s hq) hZ
  dsimp only [re, im] at hRe hIm
  simp only [complexVacuumLaunch, complexVacuumLowDeficit, add_div, sub_div,
    ← mul_div_assoc, mul_sub, mul_add] at hRe hIm ⊢
  linarith only [hRe, hIm]

/-- The nonnegative wrap-around loss for a fitted first difference. -/
def backwardLoss (F : ComplexSlabMark (NovSpatialTorus l) w) (k s : ℕ) : ℝ :=
  complexVacuumArrival l hβ F (l.val-2*w-(k+s)) - complexVacuumArrival l hβ F (l.val-2*w-k)

/-- Four-offset slack paid by the low-energy vacuum deficit, the two directed
excited measurements, and the backward losses at the two sampled intervals. -/
def measuredFourOffsetBudget (F : ComplexSlabMark (NovSpatialTorus l) w)
    (d s : ℕ) (q γ : ℝ) : ℝ :=
  let A := l.val-2*w-d
  let B := max (complexOutgoingThermalDecrement l hβ F A d s)
    (complexOutgoingThermalDecrement l hβ (reflectComplexSlabMark (NovSpatialTorus l) F) A d s)
  complexVacuumLowDeficit l hβ F d s q + B + backwardLoss l hβ F (d+2*s) s +
    γ*(B + backwardLoss l hβ F d s)

/-- The allowance adds nonnegative contributions with the same Wilson
partition, so its cutoff smallness cannot come from signed cancellation. -/
theorem measuredFourOffsetBudget_nonneg (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {d s : ℕ} (hfit : 2*w+d+2 ≤ l.val)
    (q : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ measuredFourOffsetBudget l hβ F d s q γ := by
  have hsoft {ι : Type} [DecidableEq ι] (D : SpectralPairData ι) : 0 ≤ vacuumLowDeficit D d s q := by
    apply tsum_nonneg
    intro i
    by_cases hi : i = D.i₀
    · simp [hi]
    simp only [if_neg hi]
    exact mul_nonneg (mul_nonneg (mul_nonneg (D.pow_nonneg' i d)
      (sub_nonneg.mpr (D.pow_le_one' i s))) (le_max_left _ _)) (D.c_nonneg _ _)
  have hZ : 0 ≤ normPartition l hβ l.val := tsum_nonneg (fun i =>
    (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant).pow_nonneg' i l.val)
  have hLow : 0 ≤ complexVacuumLowDeficit l hβ F d s q := div_nonneg (add_nonneg (hsoft _) (hsoft _)) hZ
  have hB : 0 ≤ complexOutgoingThermalDecrement l hβ F (l.val-2*w-d) d s := by
    simpa only [add_zero, sub_self] using complexThermalReference_sub_le_samePeriodOutgoing
      l hβ F (u := d) (k := d) (s := 0) le_rfl (by omega) (Nat.zero_le s)
  have hArrival (k : ℕ) : 0 ≤ backwardLoss l hβ F k s :=
    sub_nonneg.mpr (complexVacuumArrival_antitone l hβ hl F (by omega))
  dsimp only [measuredFourOffsetBudget]
  have hmax : 0 ≤ max (complexOutgoingThermalDecrement l hβ F (l.val-2*w-d) d s)
      (complexOutgoingThermalDecrement l hβ (reflectComplexSlabMark (NovSpatialTorus l) F)
        (l.val-2*w-d) d s) := hB.trans (le_max_left _ _)
  exact add_nonneg (add_nonneg (add_nonneg hLow hmax) (hArrival _))
    (mul_nonneg hγ (add_nonneg hmax (hArrival _)))

/-- Earlier positive-lag low-energy marked mass and the four-cylinder
mixed contrast can pay the two directed terms in the same gap certificate. -/
theorem measuredFourOffsetBudget_le_lowMarked_add_mixed
    (F : ComplexSlabMark (NovSpatialTorus l) w) {d s p a m : ℕ}
    (hp : 2 ≤ p) (hm : 0 < m) (ha : a ≤ d) (hlen : p+m+2*w+d = l.val)
    {cap γ : ℝ} (hc₀ : 0 < cap) (hc₁ : cap < 1) (q : ℝ) (hγ : 0 ≤ γ) :
    let upper (G : ComplexSlabMark (NovSpatialTorus l) w) :=
      ((s : ℝ) / (((d-a : ℕ) : ℝ)+1)) * (cap^(d-a))⁻¹ *
        complexLowIncoming l hβ G a (-Real.log cap) +
      (cap^m / (1-cap^m)) * complexMixedCylinderContrast l hβ G p d m s
    let B := max (upper F) (upper (reflectComplexSlabMark (NovSpatialTorus l) F))
    measuredFourOffsetBudget l hβ F d s q γ ≤
      complexVacuumLowDeficit l hβ F d s q + B + backwardLoss l hβ F (d+2*s) s +
        γ*(B + backwardLoss l hβ F d s) := by
  intro upper B
  have hA : l.val-2*w-d = p+m := by omega
  have hdir (G : ComplexSlabMark (NovSpatialTorus l) w) :
      complexOutgoingThermalDecrement l hβ G (l.val-2*w-d) d s ≤ upper G := by
    rw [hA]
    exact complexOutgoingThermalDecrement_le_lowMarked_add_mixed l hβ G hp hm ha hlen hc₀ hc₁
  have hB := max_le_max (hdir F) (hdir (reflectComplexSlabMark (NovSpatialTorus l) F))
  exact add_le_add (add_le_add (add_le_add le_rfl hB) le_rfl)
    (mul_le_mul_of_nonneg_left (add_le_add hB le_rfl) hγ)

/-- One pair of orientation-specific measurements controls the excited
absolute error at both four-offset differences. The vacuum deficit is paid
only by the part of the launch below the proposed decay threshold. -/
theorem nativeComplexSlabRay_fourOffset_le_certificate (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {d s : ℕ} (hd : 2 ≤ d)
    (hfit : 2*w+d+3*s+2 ≤ l.val) (hback : d ≤ l.val-2*w-(d+3*s))
    {q γ η : ℝ} (hq : 0 ≤ q) (hγ : q^(2*s) ≤ γ)
    (hE : measuredFourOffsetBudget l hβ F d s q γ ≤ η) :
    nativeComplexSlabRay l β F d s 2 - nativeComplexSlabRay l β F d s 3 ≤
      γ*(nativeComplexSlabRay l β F d s 0 - nativeComplexSlabRay l β F d s 1) + η := by
  have hnext : d+2*s+s = d+3*s := by omega
  have hfit₀ : 2*w+(d+0*s)+s+2 ≤ l.val := by omega
  have hback₀ : d ≤ l.val-2*w-(d+0*s+s) := by omega
  have hfit₂ : 2*w+(d+2*s)+s+2 ≤ l.val := by omega
  have hback₂ : d ≤ l.val-2*w-(d+2*s+s) := by omega
  have h₀ := nativeComplexSlabRay_error_le_samePeriod l hβ hl F
    (r := 0) (by simpa using hd) hfit₀ hback₀
  have h₂ := nativeComplexSlabRay_error_le_samePeriod l hβ hl F
    (r := 2) (by omega) hfit₂ hback₂
  simp only [zero_mul, add_zero, Nat.reduceAdd] at h₀ h₂
  have vacNonneg : 0 ≤ complexVacuumLaunch l hβ F d - complexVacuumLaunch l hβ F (d+s) := by
    let re := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
    let im := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
    have hZ : 0 ≤ normPartition l hβ l.val := tsum_nonneg (fun i => re.pow_nonneg' i l.val)
    apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_right (add_le_add (re.b0s_anti (Nat.le_add_right _ _))
      (im.b0s_anti (Nat.le_add_right _ _))) hZ
  have hV := complexVacuumLaunch_fourOffset_le_low_deficit l hβ F d s hq
  rw [← hnext] at hV
  have hγ₀ : 0 ≤ γ := (pow_nonneg hq _).trans hγ
  have hA₀ := (abs_le.mp h₀).1
  have hA₂ := (abs_le.mp h₂).2
  have hγA := mul_le_mul_of_nonneg_left hA₀ hγ₀
  have hγV := mul_le_mul_of_nonneg_right hγ vacNonneg
  simp only [measuredFourOffsetBudget, backwardLoss] at hE
  linarith only [hE, hA₂, hγA, hγV, hV]

end Wilson

/-- Rounding the physical stride upward can only strengthen the proposed
two-stride vacuum contraction factor. -/
theorem physical_fourOffset_multiplier {mesh step M : ℝ} {s : ℕ}
    (hM : 0 ≤ M) (hs : step ≤ mesh*(s : ℝ)) :
    Real.exp (-(mesh*M))^(2*s) ≤ Real.exp (-(2*step*M)) := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right hs hM]

/-- At each tested cutoff all four aligned moments use one slab mark, period,
coupling and mesh. For each future word and positive tolerance, the
allowance fits that tolerance at arbitrarily late chosen periods and
arbitrarily fine meshes within those periods. The proposed rate is common. -/
def HasNativeVacuumFourOffsetCertificates {g : YangMills.GaugeGroup}
    (C : YM.Family g.core) (chosenPeriods : ℕ → ℕ) (step : ℝ≥0) (M : ℝ) : Prop :=
  ∀ (word : YM.OS.Future C.book YM.timeAxis) (η : ℝ), 0 < η →
    ∃ᶠ j : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      let J := chosenPeriods j
      let W := YangMills.wilsonFamily C
      let l := W.period J * W.denominator N
      let β := W.beta N J
      let a := W.mesh N
      let s := ⌈(step : ℝ)/a⌉₊
      let γ := Real.exp (-(2*(step : ℝ)*M))
      ∃ (hβ : 0 ≤ β) (w d : ℕ) (mark : ComplexSlabMark (NovSpatialTorus l) w),
        3 ≤ l.val ∧ 2 ≤ d ∧ 2*w+d+3*s+2 ≤ l.val ∧ d ≤ l.val-2*w-(d+3*s) ∧
        (∀ i : ℕ, i ≤ 3 → alignedNativeWordMoment word step i J N =
          nativeComplexSlabRay l β mark d s i) ∧
        measuredFourOffsetBudget l hβ mark d s (Real.exp (-(a*M))) γ ≤ η

private theorem alignedFourOffsetBound_of_native_vacuum_certificates {g : YangMills.GaugeGroup}
    {C : YM.Family g.core} {chosenPeriods : ℕ → ℕ} {step : ℝ≥0} {M : ℝ} (hM : 0 ≤ M)
    (hcert : HasNativeVacuumFourOffsetCertificates C chosenPeriods step M)
    (word : YM.OS.Future C.book YM.timeAxis) (η : ℝ) (hη : 0 < η) :
    ∃ᶠ j : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      let A (i : ℕ) := alignedNativeWordMoment word step i (chosenPeriods j) N
      A 2 - A 3 ≤ Real.exp (-(2 * (step : ℝ) * M)) * (A 0 - A 1) + η := by
  refine (hcert word η hη).mono fun j hj => hj.mono fun N hN => ?_
  dsimp only at hN ⊢
  obtain ⟨hβ, w, d, mark, hl, hd, hfit, hback, hread, hE⟩ := hN
  rw [hread 2 (by decide), hread 3 le_rfl, hread 0 (by decide), hread 1 (by decide)]
  apply nativeComplexSlabRay_fourOffset_le_certificate _ hβ hl mark hd hfit hback
    (Real.exp_pos _).le _ hE
  let a := (YangMills.wilsonFamily C).mesh N
  have ha : 0 < a := by unfold a YangMills.WilsonFamily.mesh; positivity
  let s := ⌈(step : ℝ)/a⌉₊
  have hlower : (step : ℝ) ≤ a*(s : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp (Nat.le_ceil _)
  exact physical_fourOffset_multiplier hM hlower

section Matched

variable {g : YangMills.GaugeGroup} {C : YM.Family g.core}
  {p : YM.Extraction.Order} {S : YM.Table C.book}

/-- The native slab certificates give the four-offset comparison for any
readout of the same matched Wilson refinement and native table. -/
theorem roundedFourOffsetBound_of_native_vacuum_certificates
    (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (R : NativeRefinementReadout ⟨YangMills.wilsonFamily C, refine⟩ periods hp F)
    {step : ℝ≥0} {M : ℝ} (hM : 0 ≤ M)
    (hcert : HasNativeVacuumFourOffsetCertificates C (periods ∘ (refine periods hp).indices)
      step M) :
    HasRoundedFourOffsetBound R step M := by
  apply (roundedFourOffsetBound_iff_unselected matched R step M).mpr
  intro word
  apply (alignedNativeWord_fourOffset_iff_unselected F matched hp hChosen word step M).mp
  exact alignedFourOffsetBound_of_native_vacuum_certificates hM hcert word

/-- The matched native certificates give the invariant gap for the actor
identified by the native smearing readout. -/
theorem matched_invariantMassGap_of_native_vacuum_certificates
    (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    {step : ℝ≥0} {M : ℝ} (hstep : 0 < step) (hM : 0 < M)
    (hcert : HasNativeVacuumFourOffsetCertificates C (periods ∘ (refine periods hp).indices)
      step M) :
    (YangMills.view F.action).HasMassGap M := by
  exact matched_invariantMassGap_of_aligned_four_offset F matched hp hChosen hstep hM
    (alignedFourOffsetBound_of_native_vacuum_certificates hM.le hcert)

/-- With the dependent actor identified, the same certificates give the gap
in the selected public phase of this very refinement. -/
theorem matched_selected_phase_hasMassGap_of_native_vacuum_certificates
    (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (R : NativeRefinementReadout ⟨YangMills.wilsonFamily C, refine⟩ periods hp F)
    (hActor : MatchesNativeActor (run := ⟨YangMills.wilsonFamily C, refine⟩)
      (refine periods hp).hierarchy F)
    {step : ℝ≥0} {M : ℝ} (hstep : 0 < step) (hM : 0 < M)
    (hcert : HasNativeVacuumFourOffsetCertificates C (periods ∘ (refine periods hp).indices)
      step M) :
    let T := (refine periods hp).hierarchy
    ∃ phases : YangMills.Reconstruction.Phases T,
      (phases.phaseTheory T.selected).2.HasMassGap M :=
  matched_selected_phase_hasMassGap_of_rounded_four_offset matched R hActor hstep hM
    (roundedFourOffsetBound_of_native_vacuum_certificates F matched hp hChosen R hM.le hcert)

end Matched

#print axioms nativeComplexSlabRay_fourOffset_le_certificate
#print axioms physical_fourOffset_multiplier
#print axioms roundedFourOffsetBound_of_native_vacuum_certificates
#print axioms matched_invariantMassGap_of_native_vacuum_certificates
#print axioms matched_selected_phase_hasMassGap_of_native_vacuum_certificates

end NovemberBridge.WilsonVacuumFourOffsetCertificate
