import NovemberBridge.WilsonSamePeriodThermalDecrement
import NovemberBridge.WilsonNativeSlabBackwardArrival

/-!
# A single reflected reference controls the backward Wilson error

The signed losses of the excited-pair and vacuum-launch blocks share a
transition-ratio bound. After reflection this controls the full negative
error with one positive-lag reference on the native period.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonThermalTransitionRatio

open ReflectedSlabTransferTrace WilsonThermalTransitionWindow
open WilsonNativeSlabSignedContrast WilsonComplexSlabThermalDecrement
open WilsonNativeSlabBackwardArrival WilsonSamePeriodThermalDecrement
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.OsterwalderSeiler

variable (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}

/-- Both outgoing-excited blocks pay the same ratio on the original period.
Their combined anchor is dominated by one actual positive-lag return. -/
theorem complexThermalReference_add_launch_sub_le_positiveAnchor
    (hl : 3 ≤ l.val) (F : ComplexSlabMark (NovSpatialTorus l) w)
    {u k s : ℕ} (hu : 1 ≤ u) (huk : u ≤ k) (hfit : 2*w+k+s+2 ≤ l.val) :
    (complexThermalReference l hβ F k + complexVacuumLaunch l hβ F k) -
        (complexThermalReference l hβ F (k+s) + complexVacuumLaunch l hβ F (k+s)) ≤
      ((s : ℝ) / (((k-u : ℕ) : ℝ)+1)) *
        nativeReflectedComplexSlabPair l β F u (by omega) := by
  let L := l.val-2*w
  let c := (s : ℝ)/(((k-u : ℕ) : ℝ)+1)
  let Z := normPartition l hβ l.val
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hgap : PhysTransferGap l hβ 0 := by
    unfold PhysTransferGap
    simpa using (physTransferOpL2_spectral (NovSpatialTorus l) hβ).2.2.1
      (show 0 ≤ (1 : ℕ) by omega)
  have hOne : 1 ≤ Z := one_le_normPartition l hβ F.rePart hl F.re_gaugeInvariant 0 le_rfl hgap
  have hZ : 0 ≤ Z := zero_le_one.trans hOne
  have hSpec {ι : Type} [DecidableEq ι] (D : SpectralPairData ι) :
      (D.bss (L-k) k + D.b0s k) - (D.bss (L-(k+s)) (k+s) + D.b0s (k+s)) ≤
        c * (D.bss (L-u) u + D.b0s u) := by
    have hT := bss_firstDiff_le_polynomial D huk (s := s) (show k+s+2 ≤ L by dsimp [L]; omega)
    have hV := b0s_sub_le_positiveReference D (s := s) huk
    change _ ≤ c * _ at hT hV
    rw [mul_add]
    linarith only [hT, hV]
  let Re := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
  let Im := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
  have hRe := div_le_div_of_nonneg_right (hSpec Re) hZ
  have hIm := div_le_div_of_nonneg_right (hSpec Im) hZ
  have hLocal :
      (complexThermalReference l hβ F k + complexVacuumLaunch l hβ F k) -
          (complexThermalReference l hβ F (k+s) + complexVacuumLaunch l hβ F (k+s)) ≤
        c * (complexThermalReference l hβ F u + complexVacuumLaunch l hβ F u) := by
    unfold complexThermalReference complexVacuumLaunch
    dsimp only [Re, Im, L, Z] at hRe hIm
    simp only [add_div, sub_div, mul_add, mul_div_assoc] at hRe hIm ⊢
    linarith only [hRe, hIm]
  have hRef (M : BoundedSlabMark (NovSpatialTorus l) w)
      (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M) :
      ((unitCapSpecData l hβ M hM).bss (L-u) u + (unitCapSpecData l hβ M hM).b0s u) / Z ≤
        nativeReflectedSlabPair l β M u (by omega) := by
    rw [← reflectedMoment_eq_native l β M u (by omega),
      reflectedMoment_eq_ratio l hβ M hl hM 0 le_rfl hgap hu (by omega)]
    apply div_le_div_of_nonneg_right _ hZ
    let D := unitCapSpecData l hβ M hM
    change D.bss (L-u) u + D.b0s u ≤ D.numer (L-u) u
    have hLu : 2 ≤ L-u := by dsimp [L]; omega
    rw [D.numer_eq_blocks hLu]
    linarith only [D.vac_nonneg, D.bs0_nonneg (L-u)]
  have hAnchor : complexThermalReference l hβ F u + complexVacuumLaunch l hβ F u ≤
      nativeReflectedComplexSlabPair l β F u (by omega) := by
    rw [nativeReflectedComplexSlabPair_eq_add]
    have hRe' := hRef F.rePart F.re_gaugeInvariant
    have hIm' := hRef F.imPart F.im_gaugeInvariant
    unfold complexThermalReference complexVacuumLaunch
    dsimp only [L, Z] at hRe' hIm'
    simp only [add_div] at hRe' hIm' ⊢
    linarith only [hRe', hIm']
  exact hLocal.trans (mul_le_mul_of_nonneg_left hAnchor hc)

private theorem nativeComplexSlabRay_sub_eq_blocks
    (hl : 3 ≤ l.val) (F : ComplexSlabMark (NovSpatialTorus l) w) {d s r : ℕ}
    (hd : 1 ≤ d) (hL : 2*w+(d+r*s)+s+2 ≤ l.val) :
    let t := d+r*s
    let p := l.val-2*w-(t+s)
    nativeComplexSlabRay l β F d s r - nativeComplexSlabRay l β F d s (r+1) =
      (complexVacuumLaunch l hβ F t - complexVacuumLaunch l hβ F (t+s)) -
        (complexVacuumArrival l hβ F p - complexVacuumArrival l hβ F (p+s)) +
          (complexThermalReference l hβ F t - complexThermalReference l hβ F (t+s)) := by
  intro t p
  have hnext : d+(r+1)*s = d+r*s+s := by rw [Nat.add_mul, one_mul, Nat.add_assoc]
  have hFit : 2*w+t+s+2 ≤ l.val := hL
  have hpAdd : p+s = l.val-2*w-t := by dsimp [p]; omega
  have hDiff := nativeReflectedComplexSlabPair_sub_eq_blocks l hβ hl F
    (k := t) (s := s) (by omega) hFit
  rw [hpAdd]
  simpa only [p, t, nativeComplexSlabRay, hnext,
    dif_pos (show w+(d+r*s)+w < l.val by omega),
    dif_pos (show w+(d+r*s+s)+w < l.val by omega)] using hDiff

/-- The forward signed inequality needs only the native forward fit. -/
theorem nativeComplexSlabRay_forward_error_le
    (hl : 3 ≤ l.val) (F : ComplexSlabMark (NovSpatialTorus l) w) {d s r : ℕ}
    (hd : 1 ≤ d) (hL : 2*w+(d+r*s)+s+2 ≤ l.val) :
    let t := d+r*s
    let forward := complexVacuumLaunch l hβ F t - complexVacuumLaunch l hβ F (t+s)
    let difference := nativeComplexSlabRay l β F d s r - nativeComplexSlabRay l β F d s (r+1)
    difference-forward ≤ complexOutgoingThermalDecrement l hβ F (l.val-2*w-d) d s := by
  intro t forward difference
  let p := l.val-2*w-(t+s)
  have hDiff := nativeComplexSlabRay_sub_eq_blocks l hβ hl F hd hL
  change difference = forward -
    (complexVacuumArrival l hβ F p - complexVacuumArrival l hβ F (p+s)) +
      (complexThermalReference l hβ F t - complexThermalReference l hβ F (t+s)) at hDiff
  have hArrival : 0 ≤ complexVacuumArrival l hβ F p - complexVacuumArrival l hβ F (p+s) :=
    sub_nonneg.mpr (complexVacuumArrival_antitone l hβ hl F (Nat.le_add_right _ _))
  have hForward := complexThermalReference_sub_le_samePeriodOutgoing l hβ F
    (u := d) (k := t) (s := s) (d := s) (Nat.le_add_right _ _) hL le_rfl
  linarith only [hDiff, hArrival, hForward]

/-- The positive error uses the corrected forward decrement. The negative
error combines the backward vacuum loss and reversed thermal loss before
charging one positive-lag reflected reference. -/
theorem nativeComplexSlabRay_signed_error_bounds
    (hl : 3 ≤ l.val) (F : ComplexSlabMark (NovSpatialTorus l) w) {d s r : ℕ}
    (hd : 1 ≤ d) (ht : 2 ≤ d+r*s) (hL : 2*w+(d+r*s)+s+2 ≤ l.val)
    (hu : d ≤ l.val-2*w-(d+r*s+s)) :
    let t := d+r*s
    let G := reflectComplexSlabMark (NovSpatialTorus l) F
    let p := l.val-2*w-(t+s)
    let forward := complexVacuumLaunch l hβ F t - complexVacuumLaunch l hβ F (t+s)
    let difference := nativeComplexSlabRay l β F d s r - nativeComplexSlabRay l β F d s (r+1)
    difference-forward ≤ complexOutgoingThermalDecrement l hβ F (l.val-2*w-d) d s ∧
      forward-difference ≤
        ((s : ℝ) / (((p-d : ℕ) : ℝ)+1)) * nativeReflectedComplexSlabPair l β G d (by omega) := by
  intro t G p forward difference
  have hComplement : d ≤ p := hu
  have hp : 2 ≤ p := by dsimp [p]; omega
  have hRevFit : 2*w+p+s+2 ≤ l.val := by dsimp [p, t]; omega
  have hK : l.val-2*w-p = t+s := by dsimp [p]; omega
  have hKs : l.val-2*w-(p+s) = t := by dsimp [p]; omega
  have hDiff' : difference = forward -
      (complexVacuumArrival l hβ F p - complexVacuumArrival l hβ F (p+s)) +
        (complexThermalReference l hβ F t - complexThermalReference l hβ F (t+s)) :=
    nativeComplexSlabRay_sub_eq_blocks l hβ hl F hd hL
  have hLaunch (k : ℕ) : complexVacuumLaunch l hβ G k = complexVacuumArrival l hβ F k :=
    complexVacuumLaunch_reflect_eq_reverse l hβ F k
  have hBack := complexThermalReference_add_launch_sub_le_positiveAnchor l hβ hl G
    (u := d) (k := p) (s := s) hd hComplement hRevFit
  change (complexThermalReference l hβ (reflectComplexSlabMark _ F) p + complexVacuumLaunch l hβ G p) -
    (complexThermalReference l hβ (reflectComplexSlabMark _ F) (p+s) +
      complexVacuumLaunch l hβ G (p+s)) ≤ _ at hBack
  rw [complexThermalReference_reflect_eq_reverse l hβ F hp (by omega),
    complexThermalReference_reflect_eq_reverse l hβ F (by omega)
      (show 2*w+(p+s)+2 ≤ l.val by omega),
    hK, hKs, hLaunch, hLaunch] at hBack
  constructor
  · exact nativeComplexSlabRay_forward_error_le l hβ hl F hd hL
  · linarith only [hDiff', hBack]

/-- A two-sided corollary of the signed estimates. -/
theorem nativeComplexSlabRay_error_le_forward_decrement_max_reflected_ratio
    (hl : 3 ≤ l.val) (F : ComplexSlabMark (NovSpatialTorus l) w) {d s r : ℕ}
    (hd : 1 ≤ d) (ht : 2 ≤ d+r*s) (hL : 2*w+(d+r*s)+s+2 ≤ l.val)
    (hu : d ≤ l.val-2*w-(d+r*s+s)) :
    let t := d+r*s
    let G := reflectComplexSlabMark (NovSpatialTorus l) F
    let p := l.val-2*w-(t+s)
    let forward := complexVacuumLaunch l hβ F t - complexVacuumLaunch l hβ F (t+s)
    let difference := nativeComplexSlabRay l β F d s r - nativeComplexSlabRay l β F d s (r+1)
    |difference-forward| ≤
      max (complexOutgoingThermalDecrement l hβ F (l.val-2*w-d) d s)
        (((s : ℝ) / (((p-d : ℕ) : ℝ)+1)) * nativeReflectedComplexSlabPair l β G d (by omega)) := by
  intro t G p forward difference
  have h := nativeComplexSlabRay_signed_error_bounds l hβ hl F hd ht hL hu
  apply abs_le.mpr
  constructor
  · have hback := h.2.trans (le_max_right
      (complexOutgoingThermalDecrement l hβ F (l.val-2*w-d) d s) _)
    change forward - difference ≤ _ at hback
    linarith only [hback]
  · exact h.1.trans (le_max_left _ _)

#print axioms complexThermalReference_add_launch_sub_le_positiveAnchor
#print axioms nativeComplexSlabRay_forward_error_le
#print axioms nativeComplexSlabRay_signed_error_bounds
#print axioms nativeComplexSlabRay_error_le_forward_decrement_max_reflected_ratio

end NovemberBridge.WilsonThermalTransitionRatio

end
