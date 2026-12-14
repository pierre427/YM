import MathIR.YM.SU2WilsonWindingTwoMomentLag
import MathIR.YM.SU2WilsonGoodEndpointLocalization
import MathIR.YM.SU2WilsonLowEnergyExteriorChessboard
import MathIR.YM.SU2ToronCapTwoTime
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Winding threshold flow from the exact projected block variance

The signed winding threshold crossings integrate to the expected absolute
increment of the native stationary pair. The projected block variance gives
a polynomial lower bound at one threshold for every positive even lag.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.R2ZeroModeH2CoarseTransitionBridge
open MathIR.YM.ResamplingTransferComparator (doobMarkovOp_sq_le_inner)
open MathIR.YM.SU2HaarWeylPushforward (halfReTr_mem_Icc)
open MathIR.YM.SU2MultiSliceFiberTemporalGain (doobDissip_two_mul_mono kStepThreeSliceLaw)
open MathIR.YM.SU2ToronCapTwoTime
open MathIR.YM.SU2WilsonGoodEndpointLocalization (doobDissip_eq_half_stationaryPair_diff_sq)
open MathIR.YM.SU2WilsonNestedBlockingInstantiation (doobDissip)
open MathIR.YM.SU2WilsonProjectedPivotVariance (projectedPivotRadius projectedPivotRadius_pos)
open MathIR.YM.SU2WilsonWindingBlockVariance
open MathIR.YM.SU2WilsonWindingCentreCrossing (meanWindingObs)
open MathIR.YM.SU2WilsonWindingOrbitChord
open MathIR.YM.SU2WilsonLowEnergyExteriorChessboard
open MathIR.YM.SU2UnitaryTraceChessboardEscape (chessboardRho2)
open MathIR.YM.SU2WilsonWindingTwoMomentLag (doobDissip_meanWinding_ge_block_at_physicalLag doobDissip_meanWinding_one_ge_block
    doobDissip_ge_geometric_of_firstTwo)

namespace MathIR.YM.SU2WilsonWindingThresholdCoarea

noncomputable section

variable {L : ℕ} [NeZero L] {β : ℝ}
local notation "S" => spatialTorus3D L
local notation "Cfg" => SpatialConfig S

private theorem abs_winding_le_one (d : Fin 3) (U : Cfg) : |meanWinding d U| ≤ 1 := by
  have hL : (0 : ℝ) < (L : ℝ) := by exact_mod_cast NeZero.pos L
  unfold meanWinding
  rw [abs_div, abs_of_pos (sq_pos_of_pos hL), div_le_one₀ (sq_pos_of_pos hL)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin L × Fin L, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ => abs_le.mpr (halfReTr_mem_Icc _)
    _ = _ := by simp [Fintype.card_prod, pow_two]

theorem pair_square_eq_dissipation (E : PrincipalEigenpair S β) (k : ℕ) (f : BoundedMeasurableObs Cfg) :
    (∫ x, (f x.1 - f x.2)^2 ∂stationaryPairLaw E k) =
      2 * doobDissip E k f := by
  let F (x : Cfg × Cfg) := (f x.1 - f x.2)^2
  have hw : Measurable f := f.measurable
  have hF : Measurable F := by fun_prop
  change (∫ x, F x ∂stationaryPairLaw E k) = _
  rw [stationaryPairLaw_eq_map_fst E k, integral_map measurable_fst.aemeasurable
    hF.aestronglyMeasurable, doobDissip_eq_half_stationaryPair_diff_sq]
  change (∫ x, F x.1 ∂kStepThreeSliceLaw E k) =
    2 * ((1 / 2 : ℝ) * ∫ x, F x.1 ∂kStepThreeSliceLaw E k)
  ring

/-- Native flow between levels of a bounded slice test. -/
def separatedObsFlow (E : PrincipalEigenpair S β) (k : ℕ) (f : BoundedMeasurableObs Cfg)
    (r t : ℝ) : ℝ :=
  rectangleFlow E k {U | f U + r ≤ t} {V | t < f V - r}
    (measurableSet_lt measurable_const (f.measurable.sub_const r))

/-- Native flow between winding levels with a margin on each side. -/
def windingSeparatedFlow (E : PrincipalEigenpair S β) (k : ℕ) (d : Fin 3) (r t : ℝ) : ℝ :=
  separatedObsFlow E k (meanWindingObs d) r t

/-- Wilson flow through the signed threshold `meanWinding d = t`, oriented
from the lower side to the strictly higher side. -/
def windingThresholdFlow (E : PrincipalEigenpair S β) (k : ℕ) (d : Fin 3) (t : ℝ) : ℝ :=
  rectangleFlow E k {U | meanWinding d U ≤ t} {V | t < meanWinding d V}
    (measurableSet_lt measurable_const (continuous_meanWinding d).measurable)

private theorem separatedObsCoarea (E : PrincipalEigenpair S β) (k : ℕ)
    (f : BoundedMeasurableObs Cfg) (hf : ∀ U, |f U| ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun t => 2 * separatedObsFlow E k f r t) (Icc (-1 : ℝ) 1) ∧
    (∫ t in Icc (-1 : ℝ) 1, 2 * separatedObsFlow E k f r t) =
      ∫ x, max (|f x.1 - f x.2| - 2*r) 0 ∂stationaryPairLaw E k := by
  let μ := stationaryPairLaw E k
  let I := Icc (-1 : ℝ) 1
  let C : Set ((Cfg × Cfg) × ℝ) :=
    {p | min (f p.1.1) (f p.1.2) + r ≤ p.2 ∧ p.2 < max (f p.1.1) (f p.1.2) - r}
  let g := C.indicator (fun _ => (1 : ℝ))
  have hw := f.measurable
  have hC : MeasurableSet C := by
    exact (measurableSet_le (by fun_prop) measurable_snd).inter
      (measurableSet_lt measurable_snd (by fun_prop))
  have hInt : Integrable g (μ.prod (volume.restrict I)) := by
    apply Integrable.of_bound ((measurable_const.indicator hC).aestronglyMeasurable) 1
    apply Filter.Eventually.of_forall
    intro p
    by_cases hp : p ∈ C <;> simp [hp]
  have hTime (x : Cfg × Cfg) : (∫ t in I, g (x, t)) = max (|f x.1 - f x.2| - 2*r) 0 := by
    let a := min (f x.1) (f x.2) + r
    let b := max (f x.1) (f x.2) - r
    have hJ : Ico a b ⊆ I := by
      intro t ht
      have hl₁ := (abs_le.mp (hf x.1)).1
      have hl₂ := (abs_le.mp (hf x.2)).1
      have hu₁ := (abs_le.mp (hf x.1)).2
      have hu₂ := (abs_le.mp (hf x.2)).2
      have hLo := le_min hl₁ hl₂
      have hHi := max_le hu₁ hu₂
      have ht₁ : min (f x.1) (f x.2) + r ≤ t := ht.1
      have ht₂ : t < max (f x.1) (f x.2) - r := ht.2
      exact ⟨by linarith, by linarith⟩
    have hg : (fun t => g (x, t)) = (Ico a b).indicator (fun _ => (1 : ℝ)) := by
      funext t
      by_cases ht : t ∈ Ico a b
      · change C.indicator (fun _ => (1 : ℝ)) (x,t) = _
        rw [Set.indicator_of_mem (show (x,t) ∈ C from ht), Set.indicator_of_mem ht]
      · change C.indicator (fun _ => (1 : ℝ)) (x,t) = _
        rw [Set.indicator_of_notMem (show (x,t) ∉ C from ht), Set.indicator_of_notMem ht]
    rw [hg, setIntegral_indicator measurableSet_Ico, inter_eq_right.mpr hJ,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ico,
      ENNReal.toReal_ofReal']
    dsimp [a, b]
    by_cases hh : f x.1 ≤ f x.2
    · rw [max_eq_right hh, min_eq_left hh, abs_of_nonpos (sub_nonpos.mpr hh)]
      congr 1
      ring
    · have hh' := le_of_not_ge hh
      rw [max_eq_left hh', min_eq_right hh', abs_of_nonneg (sub_nonneg.mpr hh')]
      congr 1
      ring
  have hSpace (t : ℝ) : (∫ x, g (x,t) ∂μ) = 2 * separatedObsFlow E k f r t := by
    let A : Set Cfg := {U | f U + r ≤ t}
    let B : Set Cfg := {V | t < f V - r}
    have hA : MeasurableSet A := measurableSet_le (hw.add_const r) measurable_const
    have hB : MeasurableSet B := measurableSet_lt measurable_const (hw.sub_const r)
    have hs : Disjoint (A ×ˢ B) (B ×ˢ A) := by
      refine Set.disjoint_left.mpr fun x hx hy => ?_
      have h₁ : f x.1 + r ≤ t := hx.1
      have h₂ : t < f x.1 - r := hy.1
      linarith
    have hSet : {x | (x,t) ∈ C} = (A ×ˢ B) ∪ (B ×ˢ A) := by
      ext x
      change (min (f x.1) (f x.2) + r ≤ t ∧ t < max (f x.1) (f x.2) - r) ↔
        (f x.1 + r ≤ t ∧ t < f x.2 - r) ∨ (t < f x.1 - r ∧ f x.2 + r ≤ t)
      by_cases hh : f x.1 ≤ f x.2
      · rw [min_eq_left hh, max_eq_right hh]
        constructor
        · exact Or.inl
        · rintro (h | h)
          · exact h
          · exfalso
            linarith only [h.1, h.2, hh, hr]
      · have hh' := le_of_not_ge hh
        rw [min_eq_right hh', max_eq_left hh']
        constructor
        · exact fun h => Or.inr ⟨h.2,h.1⟩
        · rintro (h | h)
          · exfalso
            linarith only [h.1, h.2, hh', hr]
          · exact ⟨h.2,h.1⟩
    have hg : (fun x => g (x,t)) = ((A ×ˢ B) ∪ (B ×ˢ A)).indicator (fun _ => (1 : ℝ)) := by
      rw [← hSet]
      funext x
      by_cases hx : (x,t) ∈ C <;> simp [g, hx]
    rw [hg, integral_indicator ((hA.prod hB).union (hB.prod hA)), setIntegral_const,
      smul_eq_mul, mul_one, measureReal_union hs (hB.prod hA)]
    change (stationaryPairLaw E k).real (A ×ˢ B) + (stationaryPairLaw E k).real (B ×ˢ A) = _
    rw [stationaryPairLaw_real_prod E k hA hB, stationaryPairLaw_real_prod E k hB hA,
      rectangleFlow_symm E k B A hB hA]
    change rectangleFlow E k A B hB + rectangleFlow E k A B hB =
      2 * rectangleFlow E k A B hB
    ring
  refine ⟨?_, ?_⟩
  · change Integrable (fun t => 2 * separatedObsFlow E k f r t) (volume.restrict I)
    simpa only [hSpace] using hInt.integral_prod_right
  change (∫ t in I, 2 * separatedObsFlow E k f r t) = ∫ x, max (|f x.1 - f x.2| - 2*r) 0 ∂μ
  calc
    _ = ∫ t in I, (∫ x, g (x,t) ∂μ) := by simp_rw [hSpace]
    _ = ∫ p, g p ∂μ.prod (volume.restrict I) := (integral_prod_symm g hInt).symm
    _ = ∫ x, (∫ t in I, g (x,t)) ∂μ := integral_prod g hInt
    _ = _ := by simp_rw [hTime]

private theorem windingSeparatedCoarea (E : PrincipalEigenpair S β) (k : ℕ) (d : Fin 3)
    {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun t => 2 * windingSeparatedFlow E k d r t) (Icc (-1 : ℝ) 1) ∧
    (∫ t in Icc (-1 : ℝ) 1, 2 * windingSeparatedFlow E k d r t) =
      ∫ x, max (|meanWinding d x.1 - meanWinding d x.2| - 2*r) 0 ∂stationaryPairLaw E k :=
  separatedObsCoarea E k (meanWindingObs d) (abs_winding_le_one d) hr

private theorem windingThresholdCoarea (E : PrincipalEigenpair S β) (k : ℕ) (d : Fin 3) :
    IntegrableOn (fun t => 2 * windingThresholdFlow E k d t) (Icc (-1 : ℝ) 1) ∧
    (∫ t in Icc (-1 : ℝ) 1, 2 * windingThresholdFlow E k d t) =
      ∫ x, |meanWinding d x.1 - meanWinding d x.2| ∂stationaryPairLaw E k := by
  have hzero (t : ℝ) : windingSeparatedFlow E k d 0 t = windingThresholdFlow E k d t := by
    unfold windingSeparatedFlow separatedObsFlow windingThresholdFlow
    change rectangleFlow E k {U | meanWinding d U + 0 ≤ t}
      {V | t < meanWinding d V - 0} _ = _
    simp only [add_zero, sub_zero]
  simpa only [hzero, mul_zero, sub_zero, max_eq_left (abs_nonneg (_ : ℝ))] using
    windingSeparatedCoarea E k d (r := 0) le_rfl

/-- Each pair contributes the length of the thresholds separated from
both endpoints by the prescribed margin. -/
theorem integral_windingSeparatedFlow_eq (E : PrincipalEigenpair S β) (k : ℕ) (d : Fin 3)
    {r : ℝ} (hr : 0 ≤ r) :
    (∫ t in Icc (-1 : ℝ) 1, 2 * windingSeparatedFlow E k d r t) =
      ∫ x, max (|meanWinding d x.1 - meanWinding d x.2| - 2*r) 0 ∂stationaryPairLaw E k :=
  (windingSeparatedCoarea E k d hr).2

/-- Exact coarea for the native two-time law. Each undirected crossing
contributes both orientations. -/
theorem integral_windingThresholdFlow_eq (E : PrincipalEigenpair S β) (k : ℕ) (d : Fin 3) :
    (∫ t in Icc (-1 : ℝ) 1, 2 * windingThresholdFlow E k d t) =
      ∫ x, |meanWinding d x.1 - meanWinding d x.2| ∂stationaryPairLaw E k :=
  (windingThresholdCoarea E k d).2

private theorem projectedBlock_le_even_dissipation (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (hL : 2 ≤ L) (d : Fin 3) {m : ℕ} (hm : 0 < m) :
    projectedPivotRadius β ^ 2 / (4 * (L : ℝ)^2) ≤ doobDissip E (2*m) (meanWindingObs d) := by
  let π := groundStateMeasure E
  let f : BoundedMeasurableObs Cfg := meanWindingObs d
  let P := doobMarkovOp E
  have hBlock := transferDirichlet_meanWinding_ge_projectedBlock hβ hL E d
  rw [doobUnitary_intertwines, doobUnitary_inner, doobUnitary_inner] at hBlock
  have hStep : l2Inner π f f - l2Inner π f (P f) = doobDissip E 1 f := by
    unfold doobDissip
    rw [l2Inner_sub_right, Function.iterate_one]
  have hTwo : doobDissip E 1 f ≤ doobDissip E (2*1) f := by
    unfold doobDissip
    rw [l2Inner_sub_right, l2Inner_sub_right, Function.iterate_one]
    have hIt : P^[2 * 1] f = P (P f) := by
      rw [show 2 * 1 = 1 + 1 by decide, Function.iterate_add_apply, Function.iterate_one]
    have hAA : l2Inner π f (P (P f)) = l2Inner π (P f) (P f) :=
      doobMarkovOp_selfAdjoint E f (P f)
    rw [hIt, hAA]
    exact sub_le_sub_left (doobMarkovOp_sq_le_inner hβ E f) _
  exact (hBlock.trans_eq hStep).trans
    (hTwo.trans (doobDissip_two_mul_mono E f hm))

private theorem exists_winding_flow_of_integral {F : ℝ → ℝ} {c : ℝ}
    (hFint : IntegrableOn F (Icc (-1 : ℝ) 1))
    (hLower : 4*c ≤ ∫ t in Icc (-1 : ℝ) 1, F t) :
    ∃ t ∈ Icc (-1 : ℝ) 1, c ≤ F t / 2 := by
  let I := Icc (-1 : ℝ) 1
  by_contra! hn
  have hPos (t : ℝ) (ht : t ∈ I) : 0 < 2*c - F t := by
    apply sub_pos.mpr
    linarith only [hn t ht]
  have hSupport : Function.support (fun t => 2*c - F t) ∩ I = I := by
    apply inter_eq_right.mpr
    exact fun t ht => (hPos t ht).ne'
  have hVol : volume I = (2 : ℝ≥0∞) := by
    dsimp [I]
    rw [Real.volume_Icc]
    norm_num
  have hStrict : 0 < ∫ t in I, 2*c - F t := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Icc).mpr
        (Filter.Eventually.of_forall fun t ht => (hPos t ht).le))
      ((integrable_const _).sub hFint)).mpr
    rw [hSupport, hVol]
    norm_num
  rw [integral_sub (integrable_const _) hFint, setIntegral_const, smul_eq_mul,
    Measure.real_def, hVol, ENNReal.toReal_ofNat] at hStrict
  linarith only [hLower, hStrict]

/-- Some shifted winding threshold has flow at least one quarter of the
winding Dirichlet form under the same native lag. -/
theorem exists_windingThresholdFlow_ge_dissipation (E : PrincipalEigenpair S β)
    (k : ℕ) (d : Fin 3) :
    ∃ t ∈ Icc (-1 : ℝ) 1, doobDissip E k (meanWindingObs d) / 4 ≤
      windingThresholdFlow E k d t := by
  let J := stationaryPairLaw E k
  let I := Icc (-1 : ℝ) 1
  let w := meanWinding (L := L) d
  let F (t : ℝ) := 2 * windingThresholdFlow E k d t
  let c := doobDissip E k (meanWindingObs d) / 4
  have ⟨hFint, hCoarea⟩ := windingThresholdCoarea E k d
  have hw := (continuous_meanWinding (L := L) d).measurable
  have hA (x : Cfg × Cfg) : |w x.1 - w x.2| ≤ 2 := by
    calc
      _ ≤ |w x.1| + |w x.2| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (abs_winding_le_one d x.1) (abs_winding_le_one d x.2)
      _ = 2 := by norm_num
  have hI (g : ℝ → ℝ) (hg : Measurable g) (hBound : ∀ x : Cfg × Cfg, ‖g (w x.1 - w x.2)‖ ≤ 4) :
      Integrable (fun x : Cfg × Cfg => g (w x.1 - w x.2)) J :=
    Integrable.of_bound (hg.comp ((hw.comp measurable_fst).sub
      (hw.comp measurable_snd))).aestronglyMeasurable 4 (Filter.Eventually.of_forall hBound)
  have hSq := hI (fun u => u^2) (by fun_prop) (fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hA x) 2).trans_eq (by norm_num))
  have hAbs := hI (fun u => 2 * |u|) (by fun_prop) (fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith only [hA x])
  have hCmp := integral_mono hSq hAbs fun (x : Cfg × Cfg) => by
    rw [← sq_abs]
    nlinarith only [mul_nonneg (abs_nonneg (w x.1 - w x.2)) (sub_nonneg.mpr (hA x))]
  rw [integral_const_mul] at hCmp
  change (∫ x, (meanWinding d x.1 - meanWinding d x.2)^2 ∂J) ≤
    2 * ∫ x, |meanWinding d x.1 - meanWinding d x.2| ∂J at hCmp
  have hPair := pair_square_eq_dissipation E k (meanWindingObs d)
  change (∫ x, (meanWinding d x.1 - meanWinding d x.2)^2 ∂J) = _ at hPair
  rw [hPair, ← hCoarea] at hCmp
  have hLower : 4*c ≤ ∫ t in I, F t := by
    change 4 * (doobDissip E k (meanWindingObs d) / 4) ≤
      ∫ t in Icc (-1 : ℝ) 1, 2 * windingThresholdFlow E k d t
    linarith only [hCmp]
  obtain ⟨t, ht, h⟩ := exists_winding_flow_of_integral hFint hLower
  exact ⟨t, ht, by simpa [F] using h⟩

/-- The native flow across a shifted signed winding threshold has an
inverse-area lower bound at every positive even lag. -/
theorem exists_windingThresholdFlow_ge_projectedBlock (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (hL : 2 ≤ L) (d : Fin 3) {m : ℕ} (hm : 0 < m) :
    ∃ t ∈ Icc (-1 : ℝ) 1, projectedPivotRadius β^2 / (16 * (L : ℝ)^2) ≤
      windingThresholdFlow E (2*m) d t := by
  obtain ⟨t, ht, h⟩ := exists_windingThresholdFlow_ge_dissipation E (2*m) d
  refine ⟨t, ht, le_trans ?_ h⟩
  have hLower := div_le_div_of_nonneg_right (projectedBlock_le_even_dissipation E hβ hL d hm)
    (by norm_num : (0 : ℝ) ≤ 4)
  convert hLower using 1
  ring

/-- A snapped positive physical separation has a shifted winding cut with
the same explicit lower bound. -/
theorem exists_windingThresholdFlow_ge_projectedBlock_physical
    (E : PrincipalEigenpair S β) (hβ : 0 ≤ β) (hL : 2 ≤ L) (d : Fin 3)
    {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ∃ t ∈ Icc (-1 : ℝ) 1, projectedPivotRadius β^2 / (16 * (L : ℝ)^2) ≤
      windingThresholdFlow E (2 * Nat.ceil (s / (2*a))) d t :=
  exists_windingThresholdFlow_ge_projectedBlock E hβ hL d
    (Nat.ceil_pos.mpr (div_pos hs (by positivity)))

/-- The relative drift budget raises the winding threshold floor at the
same rounded physical lag used in the stationary two-moment theorem. -/
theorem exists_windingThresholdFlow_ge_amplifiedBlock_physical
    (E : PrincipalEigenpair S β) (hβ : 0 ≤ β) (hL : 2 ≤ L) (d : Fin 3)
    {a s C : ℝ} (ha : 0 < a) (hs : 0 < s) (hC : 0 ≤ C)
    (hDrift : l2NormSq (groundStateMeasure E)
        (meanWindingObs d - doobMarkovOp E (meanWindingObs d)) ≤
      (C * a) * doobDissip E 1 (meanWindingObs d)) :
    ∃ t ∈ Icc (-1 : ℝ) 1,
      (((s / a) * (projectedPivotRadius β ^ 2 / (4 * (L : ℝ)^2))) / (1 + C * s)) / 4 ≤
        windingThresholdFlow E (Nat.ceil (s / a)) d t := by
  obtain ⟨t, ht, hFlow⟩ := exists_windingThresholdFlow_ge_dissipation E (Nat.ceil (s / a)) d
  have hBlock := doobDissip_meanWinding_ge_block_at_physicalLag E hβ hL d ha hs hC hDrift
  exact ⟨t, ht, (div_le_div_of_nonneg_right hBlock (by norm_num)).trans hFlow⟩

/-- Two stationary winding moments certify an actual Wilson crossing
at any lag for some threshold in the range of the observable. -/
theorem exists_windingThresholdFlow_ge_geometric (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (hL : 2 ≤ L) (d : Fin 3) (k : ℕ) :
    let A := doobDissip E 1 (meanWindingObs d)
    let r := (doobDissip E 2 (meanWindingObs d) - A) / A
    ∃ t ∈ Icc (-1 : ℝ) 1,
      (A * (∑ j ∈ Finset.range k, r^j)) / 4 ≤ windingThresholdFlow E k d t := by
  intro A r
  have hA : 0 < A := by
    refine lt_of_lt_of_le ?_ (doobDissip_meanWinding_one_ge_block E hβ hL d)
    have := projectedPivotRadius_pos hβ
    positivity
  obtain ⟨t, ht, hCut⟩ := exists_windingThresholdFlow_ge_dissipation E k d
  exact ⟨t, ht, (div_le_div_of_nonneg_right
    (doobDissip_ge_geometric_of_firstTwo E hβ (meanWindingObs d) hA k)
    (by norm_num : (0 : ℝ) ≤ 4)).trans hCut⟩

/-- A dissipation lower bound for a unit-bounded slice test supplies a native
flow between levels separated by more than the square root of the bound. -/
theorem exists_separatedObsFlow_ge_of_dissipation_lower
    (E : PrincipalEigenpair S β) (k : ℕ) (f : BoundedMeasurableObs Cfg)
    (hf : ∀ U, |f U| ≤ 1) {b : ℝ} (hb : 0 ≤ b) (hD : b ≤ doobDissip E k f) :
    ∃ t ∈ Icc (-1 : ℝ) 1, b / 16 ≤ separatedObsFlow E k f (Real.sqrt b / 2) t := by
  let J := stationaryPairLaw E k
  let q := Real.sqrt b
  let F (t : ℝ) := 2 * separatedObsFlow E k f (q / 2) t
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q^2 = b := Real.sq_sqrt hb
  have hq' : 2 * (q / 2) = q := by ring
  have ⟨hFint, hCoarea⟩ := separatedObsCoarea E k f hf
    (show 0 ≤ q / 2 by positivity)
  rw [hq'] at hCoarea
  let z (x : Cfg × Cfg) := |f x.1 - f x.2|
  have hz₀ (x : Cfg × Cfg) : 0 ≤ z x := abs_nonneg _
  have hz₂ (x : Cfg × Cfg) : z x ≤ 2 := by
    exact (abs_sub _ _).trans ((add_le_add (hf x.1)
      (hf x.2)).trans_eq (by norm_num))
  let G (x : Cfg × Cfg) := max (z x - q) 0
  have hw := f.measurable
  have hz : Measurable z := ((hw.comp measurable_fst).sub (hw.comp measurable_snd)).abs
  have hGm : Measurable G := (hz.sub_const q).max measurable_const
  have hG : Integrable G J := by
    refine Integrable.of_bound hGm.aestronglyMeasurable 2 (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith only [hz₂ x, hq]) (by norm_num)
  have hSq : Integrable (fun x => (f x.1 - f x.2)^2) J := by
    refine Integrable.of_bound (((hw.comp measurable_fst).sub
      (hw.comp measurable_snd)).pow_const 2).aestronglyMeasurable 4
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact (pow_le_pow_left₀ (hz₀ x) (hz₂ x) 2).trans_eq (by norm_num)
  have hCmp := integral_mono hSq ((hG.const_mul 4).add (integrable_const (q^2)))
    (fun x => (show (f x.1 - f x.2)^2 ≤ 4 * G x + q^2 from by
      rw [← sq_abs]
      change z x ^ 2 ≤ 4 * max (z x - q) 0 + q^2
      by_cases h : z x ≤ q
      · rw [max_eq_right (sub_nonpos.mpr h), mul_zero, zero_add]
        exact pow_le_pow_left₀ (hz₀ x) h 2
      · have hqz : q ≤ z x := (lt_of_not_ge h).le
        rw [max_eq_left (sub_nonneg.mpr hqz)]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hqz)
          (show 0 ≤ 4 - z x - q by linarith only [hqz, hz₂ x])]))
  change (∫ x, (f x.1 - f x.2)^2 ∂J) ≤ ∫ x, (4 * G x + q^2) ∂J at hCmp
  rw [integral_add (hG.const_mul 4) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul, hq2, pair_square_eq_dissipation E k f] at hCmp
  change 2 * doobDissip E k f ≤ 4 * (∫ x, G x ∂J) + b at hCmp
  change (∫ t in Icc (-1 : ℝ) 1, F t) = ∫ x, G x ∂J at hCoarea
  rw [← hCoarea] at hCmp
  have hLower : 4 * (b / 16) ≤ ∫ t in Icc (-1 : ℝ) 1, F t := by
    linarith only [hCmp, hD]
  obtain ⟨t, ht, h⟩ := exists_winding_flow_of_integral hFint hLower
  exact ⟨t, ht, by simpa [F] using h⟩

/-- The signed winding observable supplies the unit-range separated flow. -/
theorem exists_windingSeparatedFlow_ge_of_dissipation_lower
    (E : PrincipalEigenpair S β) (k : ℕ) (d : Fin 3) {b : ℝ} (hb : 0 ≤ b)
    (hD : b ≤ doobDissip E k (meanWindingObs d)) :
    ∃ t ∈ Icc (-1 : ℝ) 1, b / 16 ≤ windingSeparatedFlow E k d (Real.sqrt b / 2) t :=
  exists_separatedObsFlow_ge_of_dissipation_lower E k (meanWindingObs d)
    (abs_winding_le_one d) hb hD

/-- At the snapped positive even physical lag, the projected block floor
produces a positive stationary flow between separated winding levels. -/
theorem exists_windingSeparatedFlow_ge_projectedBlock_physical
    (E : PrincipalEigenpair S β) (hβ : 0 ≤ β) (hL : 2 ≤ L) (d : Fin 3)
    {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    let b := projectedPivotRadius β ^ 2 / (4 * (L : ℝ)^2)
    ∃ t ∈ Icc (-1 : ℝ) 1, b / 16 ≤
      windingSeparatedFlow E (2 * Nat.ceil (s / (2*a))) d (Real.sqrt b / 2) t := by
  intro b
  have hb : 0 ≤ b := by dsimp [b]; positivity
  exact exists_windingSeparatedFlow_ge_of_dissipation_lower E _ d hb
    (projectedBlock_le_even_dissipation E hβ hL d (Nat.ceil_pos.mpr (div_pos hs (by positivity))))

private theorem stationaryPairLaw_real_prod_univ (E : PrincipalEigenpair S β) (k : ℕ)
    {C : Set Cfg} (hC : MeasurableSet C) :
    (stationaryPairLaw E k).real (C ×ˢ (Set.univ : Set Cfg)) =
      (groundStateMeasure E).real C := by
  rw [Set.prod_univ, Measure.real_def, Measure.real_def, ← Measure.map_apply measurable_fst hC]
  change ((stationaryPairLaw E k).fst C).toReal = _
  rw [stationaryPairLaw, Measure.fst_compProd]

/-- A crossing between disjoint cells loses at most the stationary
exterior mass when both endpoints are restricted to the same good event. -/
theorem rectangleFlow_inter_good_ge (E : PrincipalEigenpair S β) (k : ℕ)
    {A B G : Set Cfg} (hA : MeasurableSet A) (hB : MeasurableSet B) (hG : MeasurableSet G)
    (hAB : Disjoint A B) :
    rectangleFlow E k A B hB - (groundStateMeasure E).real Gᶜ ≤
      rectangleFlow E k (A ∩ G) (B ∩ G) (hB.inter hG) := by
  let μ := stationaryPairLaw E k
  let π := groundStateMeasure E
  let Sg := (A ∩ G) ×ˢ (B ∩ G)
  let X := (A \ G) ×ˢ (Set.univ : Set Cfg)
  let Y := (Set.univ : Set Cfg) ×ˢ (B \ G)
  have hSub : A ×ˢ B ⊆ Sg ∪ (X ∪ Y) := by
    intro p hp
    by_cases h₁ : p.1 ∈ G
    · by_cases h₂ : p.2 ∈ G
      · exact Or.inl ⟨⟨hp.1, h₁⟩, ⟨hp.2, h₂⟩⟩
      · exact Or.inr (Or.inr ⟨mem_univ _, hp.2, h₂⟩)
    · exact Or.inr (Or.inl ⟨⟨hp.1, h₁⟩, mem_univ _⟩)
  have hX : μ.real X = π.real (A \ G) :=
    stationaryPairLaw_real_prod_univ E k (hA.diff hG)
  have hY : μ.real Y = π.real (B \ G) := by
    dsimp [μ, Y, π]
    rw [stationaryPairLaw_real_prod E k .univ (hB.diff hG),
      rectangleFlow_symm E k _ _ .univ (hB.diff hG),
      ← stationaryPairLaw_real_prod E k (hB.diff hG) .univ,
      stationaryPairLaw_real_prod_univ E k (hB.diff hG)]
  have hDisj : Disjoint (A \ G) (B \ G) :=
    Set.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp hAB hx.1 hy.1
  have hLoss : μ.real (X ∪ Y) ≤ π.real Gᶜ := by
    calc
      _ ≤ μ.real X + μ.real Y := measureReal_union_le _ _
      _ = π.real ((A \ G) ∪ (B \ G)) := by
        rw [hX, hY, measureReal_union hDisj (hB.diff hG)]
      _ ≤ _ := measureReal_mono (fun _ hx => hx.elim And.right And.right)
  have hFlow : μ.real (A ×ˢ B) ≤ μ.real Sg + π.real Gᶜ := calc
    _ ≤ μ.real (Sg ∪ (X ∪ Y)) := measureReal_mono hSub
    _ ≤ μ.real Sg + μ.real (X ∪ Y) := measureReal_union_le _ _
    _ ≤ _ := add_le_add le_rfl hLoss
  change (stationaryPairLaw E k).real (A ×ˢ B) ≤
    (stationaryPairLaw E k).real ((A ∩ G) ×ˢ (B ∩ G)) + π.real Gᶜ at hFlow
  rw [stationaryPairLaw_real_prod E k hA hB,
    stationaryPairLaw_real_prod E k (hA.inter hG) (hB.inter hG)] at hFlow
  linarith only [hFlow]

/-- A separated crossing survives removal of a common bad event with
a single stationary exterior-mass charge. -/
theorem exists_separatedObsFlow_ge_on_good
    (E : PrincipalEigenpair S β) (k : ℕ) (f : BoundedMeasurableObs Cfg)
    (hf : ∀ U, |f U| ≤ 1) {b : ℝ} (hb : 0 ≤ b)
    (hD : b ≤ doobDissip E k f) {G : Set Cfg} (hG : MeasurableSet G) :
    let r := Real.sqrt b / 2
    ∃ t ∈ Icc (-1 : ℝ) 1,
      b / 16 - (groundStateMeasure E).real Gᶜ ≤
        rectangleFlow E k ({U | f U + r ≤ t} ∩ G)
          ({V | t < f V - r} ∩ G)
          ((measurableSet_lt measurable_const
            (f.measurable.sub_const r)).inter hG) := by
  intro r
  obtain ⟨t, ht, hflow⟩ := exists_separatedObsFlow_ge_of_dissipation_lower E k f hf hb hD
  let A : Set Cfg := {U | f U + r ≤ t}
  let B : Set Cfg := {V | t < f V - r}
  have hw := f.measurable
  have hA : MeasurableSet A := measurableSet_le (hw.add_const r) measurable_const
  have hB : MeasurableSet B := measurableSet_lt measurable_const (hw.sub_const r)
  have hAB : Disjoint A B := by
    refine Set.disjoint_left.mpr fun U h₁ h₂ => ?_
    have hr : 0 ≤ r := by dsimp [r]; positivity
    change f U + r ≤ t at h₁
    change t < f U - r at h₂
    linarith only [h₁, h₂, hr]
  exact ⟨t, ht, (sub_le_sub_right hflow _).trans (rectangleFlow_inter_good_ge E k hA hB hG hAB)⟩

theorem exists_windingSeparatedFlow_ge_on_good
    (E : PrincipalEigenpair S β) (k : ℕ) (d : Fin 3) {b : ℝ} (hb : 0 ≤ b)
    (hD : b ≤ doobDissip E k (meanWindingObs d)) {G : Set Cfg} (hG : MeasurableSet G) :
    let r := Real.sqrt b / 2
    ∃ t ∈ Icc (-1 : ℝ) 1,
      b / 16 - (groundStateMeasure E).real Gᶜ ≤
        rectangleFlow E k ({U | meanWinding d U + r ≤ t} ∩ G)
          ({V | t < meanWinding d V - r} ∩ G)
          ((measurableSet_lt measurable_const
            ((continuous_meanWinding d).measurable.sub_const r)).inter hG) :=
  exists_separatedObsFlow_ge_on_good E k (meanWindingObs d) (abs_winding_le_one d) hb hD hG

/-- At the snapped even lag, both separated winding cells can be restricted
to the actual Wilson good-density event. The singleton chessboard estimate
controls the loss from both endpoints by one exterior charge. -/
theorem exists_windingSeparatedFlow_ge_goodDensity_physical
    {n : ℕ} [NeZero (2 * n)] [NeZero (2 * (2*n))] {ε δ : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2*n))) β)
    (hβ : 1 / 30 ≤ β) (hε : 0 < ε) (hδ : 0 < δ) (d : Fin 3)
    (Q : Finset (spatialTorus3D (2 * (2*n))).Plaq)
    {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    let b := projectedPivotRadius β ^ 2 / (4 * ((2 * (2*n) : ℕ) : ℝ)^2)
    let r := Real.sqrt b / 2
    let G := (badPlaquetteDensitySet Q ε δ)ᶜ
    let hG : MeasurableSet G := (measurableSet_badPlaquetteDensitySet Q ε δ).compl
    ∃ t ∈ Icc (-1 : ℝ) 1,
      b / 16 - chessboardRho2 1 β ε / δ ≤
        rectangleFlow E (2 * Nat.ceil (s / (2*a))) ({U | meanWinding d U + r ≤ t} ∩ G)
          ({V | t < meanWinding d V - r} ∩ G)
          ((measurableSet_lt measurable_const
            ((continuous_meanWinding d).measurable.sub_const r)).inter hG) := by
  intro b r G hG
  have hn : 0 < 2 * n := NeZero.pos _
  have hL : 2 ≤ 2 * (2*n) := by omega
  have hβ₀ : 0 ≤ β := by linarith only [hβ]
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hD : b ≤ doobDissip E (2 * Nat.ceil (s / (2*a))) (meanWindingObs d) :=
    projectedBlock_le_even_dissipation E hβ₀ hL d (Nat.ceil_pos.mpr (div_pos hs (by positivity)))
  obtain ⟨t, ht, hflow⟩ := exists_windingSeparatedFlow_ge_on_good E _ d hb hD hG
  have hBad : (groundStateMeasure E).real Gᶜ ≤ chessboardRho2 1 β ε / δ := by
    simpa [G] using badPlaquetteDensity_groundStateMeasure_le E hβ hε hδ Q
  exact ⟨t, ht, (sub_le_sub_left hBad _).trans hflow⟩

#print axioms rectangleFlow_inter_good_ge
#print axioms exists_windingSeparatedFlow_ge_on_good
#print axioms exists_windingSeparatedFlow_ge_goodDensity_physical
#print axioms integral_windingSeparatedFlow_eq
#print axioms exists_windingSeparatedFlow_ge_of_dissipation_lower
#print axioms exists_windingSeparatedFlow_ge_projectedBlock_physical
#print axioms exists_windingThresholdFlow_ge_geometric
#print axioms exists_windingThresholdFlow_ge_amplifiedBlock_physical
#print axioms integral_windingThresholdFlow_eq
#print axioms exists_windingThresholdFlow_ge_dissipation
#print axioms exists_windingThresholdFlow_ge_projectedBlock
#print axioms exists_windingThresholdFlow_ge_projectedBlock_physical

end
end MathIR.YM.SU2WilsonWindingThresholdCoarea
