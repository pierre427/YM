import MathIR.YM.SU2WilsonWindingBlockVariance
import MathIR.YM.WilsonWeakCouplingLargeFieldSuppression

/-!
# Upper control of the exact Wilson winding block variance

The variance of a translated half-trace is bounded by its squared chord
fluctuation about the staple direction. The exact product refresh therefore
keeps the inverse transverse area, with a correction for weak staples
measured on the same stationary three-slice law.
-/

set_option autoImplicit false

namespace MathIR.YM.SU2WilsonWindingBlockUpper

open MeasureTheory ProbabilityTheory
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.SU2FluctuationDobrushinImprovement (s3Mean)
open MathIR.YM.WilsonWeakCouplingLargeFieldSuppression (one_sub_s3Mean_le_rational_weak)
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2ThreeSliceSingleLinkTilt
open MathIR.YM.SU2VolumeUniformLocalDoobEscape (incidentPlaqs)
open MathIR.YM.SU2WilsonLocalPlaqJumpMoment
  (su2ChordSq su2ChordSq_mul_right su2ChordSq_eq_two_mul_one_sub_halfReTr_inv_mul
    edgeKineticDefect edgeKineticDefect_nonneg updateEdge
    singleEdgeKineticDen singleEdgeKineticNum singleEdgeKineticMean)
open MathIR.YM.SU2WilsonWindingCentreCrossing (meanWindingObs)
open MathIR.YM.SU2WilsonWindingPivotAffine
open MathIR.YM.SU2WilsonWindingPivotDissipation
open MathIR.YM.SU2WilsonWindingPivotPi
open MathIR.YM.SU2WilsonWindingPivotProduct
open MathIR.YM.VacuumThreeSliceLawWitness

noncomputable section

variable {L : ℕ} [NeZero L] {β : ℝ}
local notation "Slice" => spatialTorus3D L
local notation "Cfg" => SpatialConfig Slice
local notation "Triple" => (Cfg × Cfg) × Cfg
local notation "Lines" => Fin L × Fin L
local notation "Edge" => SpatialSlice.Edge (spatialTorus3D L)

private theorem halfReTr_mul_sub_sq_le (g h W : SU2Mat) :
    (halfReTr (g * W) - halfReTr (h * W))^2 ≤ 2 * (1 - halfReTr (h⁻¹ * g)) := by
  rw [← su2ChordSq_eq_two_mul_one_sub_halfReTr_inv_mul h g, ← su2ChordSq_mul_right h g W]
  rw [halfReTr_eq_coord0, halfReTr_eq_coord0]
  change ((su2ToS3 (g * W)).1 0 - (su2ToS3 (h * W)).1 0)^2 ≤
    sqNorm4 (fun i => (su2ToS3 (g * W)).1 i - (su2ToS3 (h * W)).1 i)
  simp only [sqNorm4]
  linarith [sq_nonneg ((su2ToS3 (g * W)).1 1 - (su2ToS3 (h * W)).1 1),
    sq_nonneg ((su2ToS3 (g * W)).1 2 - (su2ToS3 (h * W)).1 2),
    sq_nonneg ((su2ToS3 (g * W)).1 3 - (su2ToS3 (h * W)).1 3)]

private theorem translated_halfReTr_variance_le_one (μ : Measure SU2Mat)
    [IsProbabilityMeasure μ] (W : SU2Mat) : variance (fun g => halfReTr (g * W)) μ ≤ 1 := by
  have hf := (continuous_halfReTr.comp (continuous_mul_const W)).aestronglyMeasurable (μ := μ)
  refine (variance_le_expectation_sq hf).trans ?_
  have hInt : Integrable (fun g => (halfReTr (g * W))^2) μ :=
    ((continuous_halfReTr.comp (continuous_mul_const W)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ _g : SU2Mat, (1 : ℝ) ∂μ := integral_mono hInt (integrable_const _) fun g => by
      have h := halfReTr_mem_Icc (g * W)
      nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (by linarith [h.1] : 0 ≤ 1 + halfReTr (g * W))]
    _ = 1 := by simp

private theorem singleEdgeKineticMean_eq_one_sub_s3Mean (z : ℝ) :
    singleEdgeKineticMean z = 1 - s3Mean z := by
  have h₀ : Continuous (fun x : ℝ => Real.exp (z * x)) := by fun_prop
  have h₁ : Continuous (fun x : ℝ => (1 - x) * Real.exp (z * x)) := by fun_prop
  have hd : singleEdgeKineticDen z = (2 / Real.pi) * s3Moment z 0 := by
    unfold singleEdgeKineticDen
    rw [su2Haar_integral_halfReTr_eq_semicircle h₀]
    simp [s3Moment, s3Weight]
  have hn : singleEdgeKineticNum z = (2 / Real.pi) * (s3Moment z 0 - s3Moment z 1) := by
    unfold singleEdgeKineticNum
    rw [su2Haar_integral_halfReTr_eq_semicircle h₁]
    congr 1
    have heq (x : ℝ) : (1 - x) * Real.exp (z * x) * Real.sqrt (1 - x^2) =
        x^0 * s3Weight z x - x^1 * s3Weight z x := by
      simp [s3Weight]
      ring
    simp_rw [heq]
    exact intervalIntegral.integral_sub (s3Moment_integrable z 0 (-1) 1)
      (s3Moment_integrable z 1 (-1) 1)
  rw [singleEdgeKineticMean, hd, hn, s3Mean]
  have hd0 := (s3Moment_zero_pos z).ne'
  have hπ := Real.pi_ne_zero
  field_simp

private theorem translated_halfReTr_variance_le_aligned (hβ : 0 ≤ β)
    (e : Edge) (U V X : Cfg) (W : SU2Mat) {R : ℝ} (hR : 0 < R)
    (hstrong : R ≤ tiltNorm (singleLinkTiltVec e U V X)) :
    variance (fun g => halfReTr (g * W)) (singleLinkCondLaw β e U V X) ≤ 8 / (β * R + 4) := by
  let μ := singleLinkCondLaw β e U V X
  let h := tiltDir (singleLinkTiltVec e U V X)
  let f : SU2Mat → ℝ := fun g => halfReTr (g * W)
  have hf : Continuous f := continuous_halfReTr.comp (continuous_mul_const W)
  have hInt : Integrable (fun g => (f g - f h)^2) μ :=
    ((hf.sub continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hDef : Integrable (fun g => 1 - halfReTr (h⁻¹ * g)) μ :=
    (continuous_const.sub (continuous_halfReTr.comp (continuous_const_mul _))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hshift : variance f μ = variance (fun g => f g - f h) μ :=
    (variance_sub_const hf.aestronglyMeasurable (f h)).symm
  calc
    variance f μ = variance (fun g => f g - f h) μ := hshift
    _ ≤ ∫ g, (f g - f h)^2 ∂μ := variance_le_expectation_sq (hf.sub continuous_const).aestronglyMeasurable
    _ ≤ ∫ g, 2 * (1 - halfReTr (h⁻¹ * g)) ∂μ :=
      integral_mono hInt (hDef.const_mul 2) fun g => halfReTr_mul_sub_sq_le g h W
    _ ≤ _ := by
      rw [integral_const_mul]
      let Z := tiltNorm (singleLinkTiltVec e U V X)
      have hZ : 0 < Z := hR.trans_le hstrong
      change 2 * (∫ g, 1 - halfReTr ((tiltDir (singleLinkTiltVec e U V X))⁻¹ * g) ∂μ) ≤ _
      rw [singleLinkCondLaw_aligned_defect_eq β e U V X hZ,
        singleEdgeKineticMean_eq_one_sub_s3Mean]
      calc
        _ ≤ 2 * (4 / (β * Z + 4)) :=
          mul_le_mul_of_nonneg_left (one_sub_s3Mean_le_rational_weak (mul_nonneg hβ hZ.le)) (by norm_num)
        _ = 8 / (β * Z + 4) := by ring
        _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (add_le_add (mul_le_mul_of_nonneg_left hstrong hβ) (le_refl _))

/-- Fraction of diagonal pivots with staple amplitude strictly below `R`
on the actual three-slice configuration. -/
def weakPivotFraction (d : Fin 3) (R : ℝ) (p : Triple) : ℝ :=
  (∑ y : Lines, if tiltNorm (singleLinkTiltVec (windingDiagonalPivot d y) p.1.1 p.2 p.1.2) < R
    then (1 : ℝ) else 0) / (L : ℝ)^2

private theorem integrable_weakPivotFraction (E : PrincipalEigenpair Slice β) (d : Fin 3) (R : ℝ) :
    Integrable (weakPivotFraction (L := L) d R) (threeSliceLaw E) := by
  unfold weakPivotFraction
  have hTerm (y : Lines) :
      Integrable (fun p : Triple => if tiltNorm (singleLinkTiltVec (windingDiagonalPivot d y)
        p.1.1 p.2 p.1.2) < R then (1 : ℝ) else 0) (threeSliceLaw E) := by
    let s : Set Triple := {p | tiltNorm (singleLinkTiltVec (windingDiagonalPivot d y)
      p.1.1 p.2 p.1.2) < R}
    have hs : MeasurableSet s :=
      measurableSet_lt (continuous_tiltNorm.comp (continuous_singleLinkTiltVec _)).measurable
        measurable_const
    exact (integrable_const (1 : ℝ)).indicator hs
  exact (integrable_finsetSum _ fun y _ => hTerm y).div_const _

/-- Exact inverse-area variance upper bound with a correction for the
fraction of weak staples in the same midpoint exterior. -/
theorem windingPivotVarianceSum_le_weakPivotFraction (hβ : 0 ≤ β) {R : ℝ} (hR : 0 < R)
    (d : Fin 3) (p : Triple) :
    windingPivotVarianceSum β p d ≤ (8 / (β * R + 4) + weakPivotFraction d R p) / (L : ℝ)^2 := by
  unfold windingPivotVarianceSum weakPivotFraction
  let b (y : Lines) : ℝ := if tiltNorm (singleLinkTiltVec (windingDiagonalPivot d y)
    p.1.1 p.2 p.1.2) < R then 1 else 0
  have hcard : (Fintype.card Lines : ℝ) = (L : ℝ)^2 := by simp [Fintype.card_prod, pow_two]
  have hsum : (∑ y : Lines, variance (linePivotReadout d y p.1.2)
      (singleLinkCondLaw β (windingDiagonalPivot d y) p.1.1 p.2 p.1.2)) ≤
        ∑ y : Lines, (8 / (β * R + 4) + b y) := by
    refine Finset.sum_le_sum fun y _ => ?_
    obtain ⟨W, hW⟩ := halfReTr_windingHol_update_diagonalPivot d p.1.2 y
    have hEq : linePivotReadout d y p.1.2 = fun g => halfReTr (g * W) := funext hW
    rw [hEq]
    by_cases hw : tiltNorm (singleLinkTiltVec (windingDiagonalPivot d y) p.1.1 p.2 p.1.2) < R
    · simp only [b, hw, if_true]
      exact (translated_halfReTr_variance_le_one _ W).trans (le_add_of_nonneg_left (by positivity))
    · simp only [b, hw, if_false, add_zero]
      exact translated_halfReTr_variance_le_aligned hβ _ _ _ _ W hR (le_of_not_gt hw)
  refine (div_le_div_of_nonneg_right hsum (by positivity)).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
  have hL : (L : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (NeZero.pos L))
  change ((L : ℝ)^2 * (8 / (β * R + 4)) + ∑ y, b y) / (L : ℝ)^4 =
    (8 / (β * R + 4) + (∑ y, b y) / (L : ℝ)^2) / (L : ℝ)^2
  field_simp

/-- Actual stationary upper control by the inverse temperature times the
inverse transverse area and the expected fraction of weak pivots. -/
theorem windingPivotDissipation_le_weakPivotFraction (hβ : 0 ≤ β) {R : ℝ} (hR : 0 < R)
    (hL : 2 ≤ L) (E : PrincipalEigenpair Slice β) (d : Fin 3) :
    windingPivotDissipation hL E d (meanWindingObs d) ≤
      (8 / (β * R + 4) + ∫ p, weakPivotFraction d R p ∂threeSliceLaw E) / (L : ℝ)^2 := by
  rw [windingPivotDissipation_meanWinding_eq_variance_sum]
  have hInt := integrable_weakPivotFraction E d R
  calc
    _ ≤ ∫ p, (8 / (β * R + 4) + weakPivotFraction d R p) / (L : ℝ)^2 ∂threeSliceLaw E :=
      integral_mono (integrable_windingPivotVarianceSum hL E d)
        (((integrable_const _).add hInt).div_const _) (windingPivotVarianceSum_le_weakPivotFraction hβ hR d)
    _ = _ := by
      rw [integral_div, integral_add (integrable_const _) hInt, integral_const, probReal_univ, one_smul]

/-- The two temporal plaquettes and the incident spatial plaquettes of the
chosen midpoint link, with the exact Wilson normalization. -/
def midpointLocalDefect (e : Edge) (p : Triple) : ℝ :=
  edgeKineticDefect p.1.1 p.1.2 e + edgeKineticDefect p.2 p.1.2 e +
    ∑ q ∈ incidentPlaqs e, (1 - halfReTr (plaqHolonomy Slice p.1.2 q))

private theorem midpointLocalDefect_nonneg (e : Edge) (p : Triple) :
    0 ≤ midpointLocalDefect e p := by
  exact add_nonneg (add_nonneg (edgeKineticDefect_nonneg _ _ _) (edgeKineticDefect_nonneg _ _ _))
    (Finset.sum_nonneg fun q _ => sub_nonneg.mpr (halfReTr_mem_Icc (plaqHolonomy Slice p.1.2 q)).2)

private theorem midpointLocalDefect_eq_tiltContrast (hL : 2 ≤ L) (e : Edge) (p : Triple) :
    midpointLocalDefect e p = 2 + ((incidentPlaqs e).card : ℝ) -
      quatDot (singleLinkTiltVec e p.1.1 p.2 p.1.2) (su2ToS3 (p.1.2 e)).1 := by
  unfold midpointLocalDefect edgeKineticDefect singleLinkTiltVec
  rw [quatDot_add_left, quatDot_add_left, quatDot_sum_left]
  simp only [← halfReTr_mul_inv_eq_quatDot]
  have hQ (q : (spatialTorus3D L).Plaq) (hq : q ∈ incidentPlaqs e) :
      halfReTr (plaqHolonomy Slice p.1.2 q) = halfReTr (plaqStaple e q p.1.2 * (p.1.2 e)⁻¹) := by
    have h := halfReTr_plaqHolonomy_updateEdge_eq_staple hL e hq p.1.2 (p.1.2 e)
    have hUpdate : updateEdge p.1.2 e (p.1.2 e) = p.1.2 := Function.update_eq_self e p.1.2
    rwa [hUpdate] at h
  rw [show (∑ q ∈ incidentPlaqs e, (1 - halfReTr (plaqHolonomy Slice p.1.2 q))) =
    ∑ q ∈ incidentPlaqs e, (1 - halfReTr (plaqStaple e q p.1.2 * (p.1.2 e)⁻¹)) from
      Finset.sum_congr rfl (fun q hq => by rw [hQ q hq])]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

private theorem projection_le_tiltNorm (W : Fin 4 → ℝ) (g : SU2Mat) :
    quatDot W (su2ToS3 g).1 ≤ tiltNorm W := by
  by_cases h : 0 < tiltNorm W
  · rw [quatDot_eq_tiltNorm_mul_halfReTr h]
    exact mul_le_of_le_one_right h.le (halfReTr_mem_Icc _).2
  · have h₀ : tiltNorm W = 0 := le_antisymm (le_of_not_gt h) (tiltNorm_nonneg W)
    have hW := (tiltNorm_eq_zero_iff W).mp h₀
    unfold quatDot
    simp [h₀, hW]

/-- A pivot with staple norm below one spends at least one unit of its
actual local Wilson plaquette defect. No independence assumption is needed
for the weak-pivot count on the original stationary triple. -/
theorem weakPivotFraction_one_le_localDefects (hL : 2 ≤ L) (d : Fin 3) (p : Triple) :
    weakPivotFraction d 1 p ≤
      (∑ y : Lines, midpointLocalDefect (windingDiagonalPivot d y) p) / (L : ℝ)^2 := by
  unfold weakPivotFraction
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => ?_) (by positivity)
  let e := windingDiagonalPivot d y
  by_cases h : tiltNorm (singleLinkTiltVec e p.1.1 p.2 p.1.2) < 1
  · rw [if_pos h, midpointLocalDefect_eq_tiltContrast hL]
    linarith only [h, projection_le_tiltNorm (singleLinkTiltVec e p.1.1 p.2 p.1.2) (p.1.2 e),
      Nat.cast_nonneg (α := ℝ) (incidentPlaqs e).card]
  · rw [if_neg h]
    exact midpointLocalDefect_nonneg e p

private theorem continuous_midpointLocalDefect (e : Edge) :
    Continuous (midpointLocalDefect e : Triple → ℝ) := by
  unfold midpointLocalDefect edgeKineticDefect
  have hc (j : Triple → Cfg) (hj : Continuous j) : Continuous (fun p => j p e) :=
    (continuous_apply e).comp hj
  have h0 := hc _ (continuous_snd.comp continuous_fst)
  have hm := hc _ (continuous_fst.comp continuous_fst)
  have hp := hc _ continuous_snd
  exact ((continuous_const.sub (continuous_halfReTr.comp (hm.mul h0.inv))).add
    (continuous_const.sub (continuous_halfReTr.comp (hp.mul h0.inv)))).add
    (continuous_finsetSum _ fun q _ => continuous_const.sub
      (continuous_halfReTr.comp ((continuous_plaqHolonomy Slice q).comp
        (continuous_snd.comp continuous_fst))))

/-- The expected block variance is at most an inverse-area thermal term plus
the same-law mean local defect budget over the chosen pivots. -/
theorem windingPivotDissipation_le_midpointLocalDefects (hβ : 0 ≤ β)
    (hL : 2 ≤ L) (E : PrincipalEigenpair Slice β) (d : Fin 3) :
    windingPivotDissipation hL E d (meanWindingObs d) ≤
      (8 / (β + 4) + ∫ p, (∑ y : Lines, midpointLocalDefect (windingDiagonalPivot d y) p) /
        (L : ℝ)^2 ∂threeSliceLaw E) / (L : ℝ)^2 := by
  have hDef (y : Lines) : Integrable (midpointLocalDefect (windingDiagonalPivot d y)) (threeSliceLaw E) :=
    (continuous_midpointLocalDefect _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hD : Integrable (fun p => (∑ y : Lines, midpointLocalDefect (windingDiagonalPivot d y) p) /
        (L : ℝ)^2) (threeSliceLaw E) :=
    (integrable_finsetSum _ fun y _ => hDef y).div_const _
  have hmono := integral_mono (integrable_weakPivotFraction E d 1) hD
    (weakPivotFraction_one_le_localDefects hL d)
  refine (windingPivotDissipation_le_weakPivotFraction hβ (R := 1) (by norm_num) hL E d).trans ?_
  rw [mul_one]
  exact div_le_div_of_nonneg_right (add_le_add (le_refl _) hmono) (by positivity)

/-- The inverse-area upper bound holds on every exterior and for every coupling. -/
theorem windingPivotVarianceSum_le_invArea (d : Fin 3) (p : Triple) :
    windingPivotVarianceSum β p d ≤ 1 / (L : ℝ)^2 := by
  unfold windingPivotVarianceSum
  have hs : (∑ y : Lines, variance (linePivotReadout d y p.1.2)
      (singleLinkCondLaw β (windingDiagonalPivot d y) p.1.1 p.2 p.1.2)) ≤
      ∑ _ : Lines, (1 : ℝ) := by
    refine Finset.sum_le_sum fun y _ => ?_
    obtain ⟨W, hW⟩ := halfReTr_windingHol_update_diagonalPivot d p.1.2 y
    rw [show linePivotReadout d y p.1.2 = fun g => halfReTr (g * W) from funext hW]
    exact translated_halfReTr_variance_le_one _ W
  refine (div_le_div_of_nonneg_right hs (by positivity)).trans_eq ?_
  have hL : (L : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (NeZero.pos L))
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, mul_one]
  field_simp

/-- The stationary block variance has an unconditional inverse-area ceiling. -/
theorem windingPivotDissipation_le_invArea (hL : 2 ≤ L) (E : PrincipalEigenpair Slice β) (d : Fin 3) :
    windingPivotDissipation hL E d (meanWindingObs d) ≤ 1 / (L : ℝ)^2 := by
  rw [windingPivotDissipation_meanWinding_eq_variance_sum]
  calc
    _ ≤ ∫ _p : Triple, 1 / (L : ℝ)^2 ∂threeSliceLaw E :=
      integral_mono (integrable_windingPivotVarianceSum hL E d) (integrable_const _)
        (windingPivotVarianceSum_le_invArea d)
    _ = _ := by simp

#print axioms windingPivotDissipation_le_invArea

#print axioms weakPivotFraction_one_le_localDefects
#print axioms windingPivotDissipation_le_midpointLocalDefects

#print axioms windingPivotVarianceSum_le_weakPivotFraction
#print axioms windingPivotDissipation_le_weakPivotFraction

end
end MathIR.YM.SU2WilsonWindingBlockUpper
