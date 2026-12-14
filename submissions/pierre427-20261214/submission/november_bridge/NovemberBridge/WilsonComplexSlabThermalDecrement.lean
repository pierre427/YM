import NovemberBridge.WilsonMarkedRectangularPressure

/-!
# Excited-only decrement of the native complex Wilson slab

Hold the incoming leg fixed and extend the outgoing leg on the same spatial
torus. Both rectangular moments and the stationary vacuum launch use the
original partition normalization. OS reflection gives the transpose
coefficients, so the other orientation has its own stationary launch.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonComplexSlabThermalDecrement

open scoped RealInnerProductSpace
open ReflectedSlabTransferTrace WilsonMarkedShorterPeriod WilsonThermalTransitionWindow
open WilsonMarkedRectangularPressure
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap

variable (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}
local notation "S" => NovSpatialTorus l
local notation "Z" => normPartition l hβ

/-- Native coefficients transpose under OS reflection. Complex conjugation
negates the imaginary component before it is squared. -/
theorem reflected_unitCap_c (F : ComplexSlabMark S w) (i j : physPosIdx S hβ) :
    ((unitCapSpecData l hβ (reflectComplexSlabMark S F).rePart
        (reflectComplexSlabMark S F).re_gaugeInvariant).c i j =
      (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant).c j i) ∧
    ((unitCapSpecData l hβ (reflectComplexSlabMark S F).imPart
        (reflectComplexSlabMark S F).im_gaugeInvariant).c i j =
      (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant).c j i) := by
  have h := complexSlabMarkOpL2_matrixElem_reflect S β F
    (physEigenvec S hβ j.val).val (physEigenvec S hβ i.val).val
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  constructor
  · change normCoef l hβ _ _ i j = normCoef l hβ F.rePart F.re_gaugeInvariant j i
    unfold normCoef
    simp only [Submodule.coe_inner, slabMarkPhysOp_apply_coe]
    rw [show ⟪(physEigenvec S hβ j.val).val,
        slabMarkOpL2 S β (reflectComplexSlabMark S F).rePart (physEigenvec S hβ i.val).val⟫ =
      ⟪(physEigenvec S hβ i.val).val, slabMarkOpL2 S β F.rePart
        (physEigenvec S hβ j.val).val⟫ from hre]
  · change normCoef l hβ _ _ i j = normCoef l hβ F.imPart F.im_gaugeInvariant j i
    unfold normCoef
    simp only [Submodule.coe_inner, slabMarkPhysOp_apply_coe]
    rw [show ⟪(physEigenvec S hβ j.val).val,
        slabMarkOpL2 S β (reflectComplexSlabMark S F).imPart (physEigenvec S hβ i.val).val⟫ =
      -⟪(physEigenvec S hβ i.val).val, slabMarkOpL2 S β F.imPart
        (physEigenvec S hβ j.val).val⟫ from him, neg_sq]

/-- Evaluate a function of the clipped transition ratio with both components
of the native complex mark and the original partition. -/
def complexClippedRatioEval (F : ComplexSlabMark S w)
    (d s : ℕ) (f : ℝ → ℝ) : ℝ :=
  clippedRatioEval (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant)
      (l.val - 2 * w) d s (Z l.val) f +
    clippedRatioEval (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant)
      (l.val - 2 * w) d s (Z l.val) f

/-- The exact periodic ray is the clipped moment plus the positive
forward decrement of the reflected mark at the complementary lag. -/
theorem nativeComplexSlabRay_sub_clippedRatioEval_eq_opposite_decrement (hl : 3 ≤ l.val)
    (F : ComplexSlabMark S w) {d s n : ℕ} (hd : 2 ≤ d)
    (hfit : 2 * w + d + n * s + 2 ≤ l.val) :
    nativeComplexSlabRay l β F d s n -
        complexClippedRatioEval l hβ F d s (fun x => x ^ n) =
      complexClippedRatioEval l hβ (reflectComplexSlabMark S F)
        (l.val - 2 * w - (d + n * s)) (n * s) (fun x => 1 - x) := by
  let T := reflectComplexSlabMark S F
  let hgap : PhysTransferGap l hβ 0 := by
    unfold PhysTransferGap
    simpa using (physTransferOpL2_spectral S hβ).2.2.1 (show 0 ≤ (1 : ℕ) by omega)
  have hR := ratio_sub_clippedRatioEval_eq_opposite_decrement
    (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant)
    (unitCapSpecData l hβ T.rePart T.re_gaugeInvariant) rfl
    (fun i j => (reflected_unitCap_c l hβ F i j).1)
    (L := l.val - 2 * w) (d := d) (s := s) (n := n) hd (by omega) (Z l.val)
  have hI := ratio_sub_clippedRatioEval_eq_opposite_decrement
    (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant)
    (unitCapSpecData l hβ T.imPart T.im_gaugeInvariant) rfl
    (fun i j => (reflected_unitCap_c l hβ F i j).2)
    (L := l.val - 2 * w) (d := d) (s := s) (n := n) hd (by omega) (Z l.val)
  dsimp only [unitCapSpecData] at hR hI
  rw [← reflectedMoment_eq_ratio l hβ F.rePart hl F.re_gaugeInvariant 0 le_rfl hgap
      (by omega : 1 ≤ d + n * s) (by omega),
    reflectedMoment_eq_native l β F.rePart _ (by omega)] at hR
  rw [← reflectedMoment_eq_ratio l hβ F.imPart hl F.im_gaugeInvariant 0 le_rfl hgap
      (by omega : 1 ≤ d + n * s) (by omega),
    reflectedMoment_eq_native l β F.imPart _ (by omega)] at hI
  simp only [nativeComplexSlabRay, dif_pos (show w + (d + n * s) + w < l.val by omega),
    nativeReflectedComplexSlabPair_eq_add, complexClippedRatioEval, unitCapSpecData]
  linarith only [hR, hI]

#print axioms nativeComplexSlabRay_sub_clippedRatioEval_eq_opposite_decrement

/-- At each fitted offset, the original Wilson ray and clipped moment
differ by a nonnegative term controlled by the same reflected mark. -/
theorem nativeComplexSlabRay_sub_clippedRatioEval_bounds (hl : 3 ≤ l.val)
    (F : ComplexSlabMark S w) {d s n a : ℕ} (hd : 2 ≤ d) (ha₀ : 1 ≤ a)
    (hfit : 2 * w + d + n * s + a + 2 ≤ l.val) :
    let C := complexClippedRatioEval l hβ F d s (fun x => x ^ n)
    0 ≤ nativeComplexSlabRay l β F d s n - C ∧
      nativeComplexSlabRay l β F d s n - C ≤
        ((n * s : ℕ) : ℝ) / (((l.val - 2 * w - (d + n * s) - a : ℕ) : ℝ) + 1) *
          nativeReflectedComplexSlabPair l β (reflectComplexSlabMark S F) a (by omega) := by
  let T := reflectComplexSlabMark S F
  let hgap : PhysTransferGap l hβ 0 := by
    unfold PhysTransferGap
    simpa using (physTransferOpL2_spectral S hβ).2.2.1 (show 0 ≤ (1 : ℕ) by omega)
  have hZ := zero_lt_one.trans_le (one_le_normPartition l hβ F.rePart hl
    F.re_gaugeInvariant 0 le_rfl hgap)
  have hR := ratio_sub_clippedRatioEval_bounds
    (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant)
    (unitCapSpecData l hβ T.rePart T.re_gaugeInvariant) rfl
    (fun i j => (reflected_unitCap_c l hβ F i j).1)
    (L := l.val - 2 * w) (d := d) (s := s) (n := n) (a := a) hd (by omega) (by omega) hZ
  have hI := ratio_sub_clippedRatioEval_bounds
    (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant)
    (unitCapSpecData l hβ T.imPart T.im_gaugeInvariant) rfl
    (fun i j => (reflected_unitCap_c l hβ F i j).2)
    (L := l.val - 2 * w) (d := d) (s := s) (n := n) (a := a) hd (by omega) (by omega) hZ
  dsimp only [unitCapSpecData] at hR hI
  rw [← reflectedMoment_eq_ratio l hβ F.rePart hl F.re_gaugeInvariant 0 le_rfl hgap
      (by omega : 1 ≤ d + n * s) (by omega),
    ← reflectedMoment_eq_ratio l hβ T.rePart hl T.re_gaugeInvariant 0 le_rfl hgap ha₀ (by omega),
    reflectedMoment_eq_native l β F.rePart _ (by omega),
    reflectedMoment_eq_native l β T.rePart _ (by omega)] at hR
  rw [← reflectedMoment_eq_ratio l hβ F.imPart hl F.im_gaugeInvariant 0 le_rfl hgap
      (by omega : 1 ≤ d + n * s) (by omega),
    ← reflectedMoment_eq_ratio l hβ T.imPart hl T.im_gaugeInvariant 0 le_rfl hgap ha₀ (by omega),
    reflectedMoment_eq_native l β F.imPart _ (by omega),
    reflectedMoment_eq_native l β T.imPart _ (by omega)] at hI
  simp only [nativeComplexSlabRay, dif_pos (show w + (d + n * s) + w < l.val by omega),
    nativeReflectedComplexSlabPair_eq_add, complexClippedRatioEval, unitCapSpecData, mul_add]
  exact ⟨by linarith only [hR.1, hI.1], by linarith only [hR.2, hI.2]⟩

/-- The positive signed window is a clipped evaluation on the same
native mark. -/
theorem complexFourOffsetWindow_eq_clippedRatioEval
    (F : ComplexSlabMark S w) {d s : ℕ} (hfit : 2 * w + d + 3 * s + 2 ≤ l.val)
    {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) :
    complexFourOffsetWindow l hβ F d s q =
      complexClippedRatioEval l hβ F d s (fun x => max 0 ((x ^ 2 - q ^ (2 * s)) * (1 - x))) := by
  unfold complexFourOffsetWindow complexClippedRatioEval
  rw [fourOffsetWindow_eq_clippedRatioEval _ (by omega) hq hq₁,
    fourOffsetWindow_eq_clippedRatioEval _ (by omega) hq hq₁]

#print axioms nativeComplexSlabRay_sub_clippedRatioEval_bounds
#print axioms complexFourOffsetWindow_eq_clippedRatioEval

private def excitedPairWeight {ι : Type*} [DecidableEq ι] (D : SpectralPairData ι)
    (p q : ℕ) (i j : ι) : ℝ :=
  if i = D.i₀ then 0 else if j = D.i₀ then 0 else D.ρ i ^ p * (D.ρ j ^ q * D.c i j)

private theorem tsum_excitedPairWeight {ι : Type*} [DecidableEq ι] (D : SpectralPairData ι)
    (p q : ℕ) (i : ι) :
    (∑' j, excitedPairWeight D p q i j) =
      if i = D.i₀ then 0 else D.ρ i ^ p * D.exRow q i := by
  by_cases hi : i = D.i₀
  · simp [excitedPairWeight, hi]
  · simp only [excitedPairWeight, hi, if_false, SpectralPairData.exRow, ← tsum_mul_left]
    apply tsum_congr
    intro j
    by_cases hj : j = D.i₀ <;> simp [hj]

private theorem summable_excitedPairWeight {ι : Type*} [DecidableEq ι] (D : SpectralPairData ι)
    {p : ℕ} (hp : 2 ≤ p) (q : ℕ) : Summable (Function.uncurry (excitedPairWeight D p q)) := by
  have hpos (i j : ι) : 0 ≤ excitedPairWeight D p q i j := by
    unfold excitedPairWeight
    split_ifs
    · exact le_rfl
    · exact le_rfl
    · exact mul_nonneg (D.pow_nonneg' i _) (mul_nonneg (D.pow_nonneg' j _) (D.c_nonneg i j))
  refine (summable_prod_of_nonneg (fun ij => hpos ij.1 ij.2)).mpr ⟨?_, ?_⟩
  · intro i
    by_cases hi : i = D.i₀
    · simp [excitedPairWeight, hi]
    · simpa [Function.uncurry, excitedPairWeight, hi] using
        D.summable_ite
          (fun j => mul_nonneg (D.pow_nonneg' i _) (mul_nonneg (D.pow_nonneg' j _) (D.c_nonneg i j)))
          ((D.summable_row_pow q i).mul_left (D.ρ i ^ p))
  · change Summable (fun i => ∑' j, excitedPairWeight D p q i j)
    simp_rw [tsum_excitedPairWeight]
    exact D.summable_ite (fun i => mul_nonneg (D.pow_nonneg' i _) (D.exRow_nonneg q i))
      (((D.summable_pow hp).mul_right D.B).of_nonneg_of_le
        (fun i => mul_nonneg (D.pow_nonneg' i _) (D.exRow_nonneg q i))
        (fun i => mul_le_mul_of_nonneg_left (D.exRow_le q i) (D.pow_nonneg' i _)))

private theorem bss_transpose {ι : Type*} [DecidableEq ι] (D D' : SpectralPairData ι)
    (hρ : D'.ρ = D.ρ) (h₀ : D'.i₀ = D.i₀) (hc : ∀ i j, D'.c i j = D.c j i)
    (p : ℕ) {q : ℕ} (hq : 2 ≤ q) : D'.bss p q = D.bss q p := by
  have hswap (i j : ι) : excitedPairWeight D' p q i j = excitedPairWeight D q p j i := by
    simp only [excitedPairWeight, hρ, h₀, hc]
    by_cases hi : i = D.i₀ <;> by_cases hj : j = D.i₀ <;> simp [hi, hj, mul_left_comm]
  unfold SpectralPairData.bss
  simp_rw [← tsum_excitedPairWeight]
  simp_rw [hswap]
  exact (summable_excitedPairWeight D hq p).tsum_comm

/-- Reflecting the slab mark interchanges the two gaps in its exact
excited-to-excited reference mass. Both measurements use the native period. -/
theorem complexThermalReference_reflect_eq_reverse (F : ComplexSlabMark S w)
    {k : ℕ} (hk : 2 ≤ k) (hfit : 2 * w + k + 2 ≤ l.val) :
    complexThermalReference l hβ (reflectComplexSlabMark S F) k =
      complexThermalReference l hβ F (l.val - 2 * w - k) := by
  let A := reflectComplexSlabMark S F
  let Dr := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
  let Di := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
  let Dr' := unitCapSpecData l hβ A.rePart A.re_gaugeInvariant
  let Di' := unitCapSpecData l hβ A.imPart A.im_gaugeInvariant
  let p := l.val - 2 * w - k
  have hre : Dr'.bss p k = Dr.bss k p :=
    bss_transpose Dr Dr' rfl rfl (fun i j => (reflected_unitCap_c l hβ F i j).1) p hk
  have him : Di'.bss p k = Di.bss k p :=
    bss_transpose Di Di' rfl rfl (fun i j => (reflected_unitCap_c l hβ F i j).2) p hk
  change (Dr'.bss p k + Di'.bss p k) / Z l.val =
    (Dr.bss (l.val - 2 * w - p) p + Di.bss (l.val - 2 * w - p) p) / Z l.val
  have hkp : l.val - 2 * w - p = k := by dsimp [p]; omega
  rw [hre, him, hkp]

/-- The outgoing vacuum launch of the OS reflector is exactly the
incoming vacuum-arrival block of the original native mark. -/
theorem complexVacuumLaunch_reflect_eq_reverse (F : ComplexSlabMark S w) (p : ℕ) :
    complexVacuumLaunch l hβ (reflectComplexSlabMark S F) p =
      ((unitCapSpecData l hβ F.rePart F.re_gaugeInvariant).bs0 p +
       (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant).bs0 p) / Z l.val := by
  unfold complexVacuumLaunch
  congr 1
  congr 1
  · apply tsum_congr
    intro i
    change (if i = topIdx l hβ then 0 else normEig l hβ i ^ p *
      (unitCapSpecData l hβ (reflectComplexSlabMark S F).rePart _).c (topIdx l hβ) i) =
      (if i = topIdx l hβ then 0 else normEig l hβ i ^ p *
        (unitCapSpecData l hβ F.rePart _).c i (topIdx l hβ))
    rw [(reflected_unitCap_c l hβ F (topIdx l hβ) i).1]
  · apply tsum_congr
    intro i
    change (if i = topIdx l hβ then 0 else normEig l hβ i ^ p *
      (unitCapSpecData l hβ (reflectComplexSlabMark S F).imPart _).c (topIdx l hβ) i) =
      (if i = topIdx l hβ then 0 else normEig l hβ i ^ p *
        (unitCapSpecData l hβ F.imPart _).c i (topIdx l hβ))
    rw [(reflected_unitCap_c l hβ F (topIdx l hβ) i).2]

/-- The two rectangular numerators retain the same incoming leg and
original partition denominator. Subtract the outgoing vacuum launch. -/
def complexOutgoingThermalDecrement (F : ComplexSlabMark S w) (p q d : ℕ) : ℝ :=
  complexShorterMarked l hβ F p q - complexShorterMarked l hβ F p (q + d) -
    (complexVacuumLaunch l hβ F q - complexVacuumLaunch l hβ F (q + d))

/-- With the incoming leg fixed the vacuum-vacuum and wrap-around blocks
cancel, leaving exactly the real and imaginary excited-to-excited decrements. -/
theorem complexOutgoingThermalDecrement_eq_excited (F : ComplexSlabMark S w)
    {p : ℕ} (hp : 2 ≤ p) (q d : ℕ) :
    complexOutgoingThermalDecrement l hβ F p q d =
      (((unitCapSpecData l hβ F.rePart F.re_gaugeInvariant).bss p q -
        (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant).bss p (q + d)) +
       ((unitCapSpecData l hβ F.imPart F.im_gaugeInvariant).bss p q -
        (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant).bss p (q + d))) /
        Z l.val := by
  unfold complexOutgoingThermalDecrement complexShorterMarked complexVacuumLaunch
  rw [← sub_div, ← sub_div, ← sub_div]
  simp only [SpectralPairData.numer_eq_blocks _ hp]
  congr 1
  ring

/-- The native reflected complex launch and the corresponding real and
imaginary stationary path correlations use the same vacuum index and the
same original partition as the two rectangular measurements. -/
theorem complexOutgoingThermalDecrement_eq_cylinders_sub_stationary {m : ℕ}
    (F : ComplexSlabMark S (m + 1))
    {p q d R T : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q)
    (hR : R = 2 * (m + 1) + q + p) (hT : T = R + d) :
    complexOutgoingThermalDecrement l hβ F p q d =
      (Z R / Z l.val) * complexCylinderPair l (β := β) F R q (by omega) -
        (Z T / Z l.val) * complexCylinderPair l (β := β) F T (q + d) (by omega) -
        (complexStationaryLaunchCorr l (β := β) F q -
          complexStationaryLaunchCorr l (β := β) F (q + d)) / Z l.val := by
  unfold complexOutgoingThermalDecrement
  rw [complexShorterMarked_eq_cylinderPair l hβ F hp hq hR,
    complexShorterMarked_eq_cylinderPair l hβ F hp (by omega) (R := T) (by omega),
    complexVacuumLaunch_sub_eq_stationary l hβ F (by omega)]

open MeasureTheory
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2SlabConfined4DBlocking (slabPathMeasure)

/-- The same subtraction can be read directly on the stationary Wilson
path with fixed spatial slice and coupling. -/
theorem complexOutgoingThermalDecrement_eq_cylinders_sub_path {m : ℕ}
    (F : ComplexSlabMark S (m + 1))
    {p q d R T : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q)
    (hR : R = 2 * (m + 1) + q + p) (hT : T = R + d) :
    letI : NeZero l.val := ⟨l.ne_zero⟩
    let E := canonicalPrincipalEigenpair S β
    let f := slabStationaryLaunch S E F.rePart
    let g := slabStationaryLaunch S E F.imPart
    let C (k : Fin (q + d + 1)) :=
      (∫ path, f (path 0) * f (path k) ∂slabPathMeasure E (q + d)) +
        ∫ path, g (path 0) * g (path k) ∂slabPathMeasure E (q + d)
    complexOutgoingThermalDecrement l hβ F p q d =
      (Z R / Z l.val) * complexCylinderPair l (β := β) F R q (by omega) -
        (Z T / Z l.val) * complexCylinderPair l (β := β) F T (q + d) (by omega) -
        (C ⟨q, by omega⟩ - C ⟨q + d, by omega⟩) / Z l.val := by
  dsimp only
  rw [complexOutgoingThermalDecrement_eq_cylinders_sub_stationary l hβ F hp hq hR hT]
  rw [complexStationaryLaunchCorr_eq_slabPath l F (q + d) ⟨q, by omega⟩,
    complexStationaryLaunchCorr_eq_slabPath l F (q + d) ⟨q + d, by omega⟩]

#print axioms reflected_unitCap_c
#print axioms complexThermalReference_reflect_eq_reverse
#print axioms complexVacuumLaunch_reflect_eq_reverse
#print axioms complexOutgoingThermalDecrement_eq_excited
#print axioms complexOutgoingThermalDecrement_eq_cylinders_sub_path

end NovemberBridge.WilsonComplexSlabThermalDecrement
