import MathIR.YM.SU2WilsonWindingPivotAffine
import MathIR.YM.SU2WilsonWindingPivotDissipation
import MathIR.YM.SU2WilsonWindingCentreCrossing
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Probability.Moments.Variance

/-!
# Product measure of the Wilson diagonal pivot draws

Identify the iterated exact Wilson product refresh with a finite product
measure, keeping the frozen tilt of every individual draw.
-/

set_option autoImplicit false

namespace MathIR.YM.SU2WilsonWindingPivotPi

open MeasureTheory ProbabilityTheory
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.BridgeOneSoftModes (windingHol)
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2WilsonWindingCentreCrossing (meanWindingObs)
open MathIR.YM.SU2WilsonWindingOrbitChord (meanWinding)
open MathIR.YM.SU2WilsonWindingPivotDissipation
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2ThreeSliceSingleLinkTilt
open MathIR.YM.SU2VolumeUniformLocalDoobEscape
open MathIR.YM.SU2WilsonLocalPlaqJumpMoment (measurable_updateEdge updateEdge)
open MathIR.YM.SU2WilsonWindingPivotAffine
open MathIR.YM.SU2WilsonWindingPivotProduct

noncomputable section

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Slice" => spatialTorus3D L
local notation "Cfg" => SpatialConfig Slice
local notation "Triple" => (Cfg × Cfg) × Cfg
local notation "Edge" => SpatialSlice.Edge (spatialTorus3D L)

/-- Apply the supplied draws in precisely the order of the sequential
interpretation of the frozen product law. -/
def fillRefresh (q : Triple) : (edges : List Edge) → (Fin edges.length → SU2Mat) → Triple
  | [], _ => q
  | e :: edges, g => fillRefresh (refreshMiddleLink e q (g 0)) edges (fun i => g i.succ)

private theorem measurable_refreshMiddleLink (e : Edge) :
    Measurable (fun z : Triple × SU2Mat => refreshMiddleLink e z.1 z.2) := by
  exact (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
    ((measurable_updateEdge e).comp
      ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd))).prodMk
    (measurable_snd.comp measurable_fst)

theorem measurable_fillRefresh (edges : List Edge) :
    Measurable (fun z : Triple × (Fin edges.length → SU2Mat) => fillRefresh z.1 edges z.2) := by
  induction edges with
  | nil => exact measurable_fst
  | cons e edges ih =>
    let r : Triple × (Fin (e :: edges).length → SU2Mat) →
        Triple × (Fin edges.length → SU2Mat) :=
      fun z => (refreshMiddleLink e z.1 (z.2 0), fun i => z.2 i.succ)
    have hr : Measurable r := ((measurable_refreshMiddleLink e).comp (measurable_fst.prodMk
      ((measurable_pi_apply (0 : Fin (e :: edges).length)).comp measurable_snd))).prodMk
      (measurable_pi_lambda _ fun i => (measurable_pi_apply i.succ).comp measurable_snd)
    exact ih.comp hr

/-- The finite product of the original one-link Wilson conditional laws,
indexed by the ordered list of refreshed links. -/
def indexedPivotLaw (β : ℝ) (p : Triple) (edges : List Edge) :
    Measure (Fin edges.length → SU2Mat) :=
  Measure.pi fun i => singleLinkCondLaw β (edges.get i) p.1.1 p.2 p.1.2

instance indexedPivotLaw_probability (p : Triple) (edges : List Edge) :
    IsProbabilityMeasure (indexedPivotLaw β p edges) := by
  unfold indexedPivotLaw
  infer_instance

/-- Every bounded test of the finite product fill integrates to the exact
frozen nested refresh used on the stationary Wilson three-slice law. -/
theorem productRefresh_eq_integral_indexedPivotLaw (H : BoundedMeasurableObs Triple)
    (p q : Triple) (edges : List Edge) :
    productRefresh (β := β) H p edges q =
      ∫ g, H (fillRefresh q edges g) ∂indexedPivotLaw β p edges := by
  induction edges generalizing q with
  | nil =>
    change H q = ∫ _, H q ∂indexedPivotLaw β p []
    rw [integral_const, probReal_univ, one_smul]
  | cons e edges ih =>
    let μ := singleLinkCondLaw β e p.1.1 p.2 p.1.2
    let ν := indexedPivotLaw β p edges
    let K : SU2Mat × (Fin edges.length → SU2Mat) → ℝ :=
      fun z => H (fillRefresh (refreshMiddleLink e q z.1) edges z.2)
    have hK : Measurable K := H.measurable'.comp ((measurable_fillRefresh edges).comp
      (((measurable_refreshMiddleLink e).comp (measurable_const.prodMk measurable_fst)).prodMk
        measurable_snd))
    have hKi : Integrable K (μ.prod ν) := by
      obtain ⟨M, hM⟩ := H.bounded'
      refine Integrable.of_bound hK.aestronglyMeasurable M (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs]
      exact hM _
    have mp : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (e :: edges).length => SU2Mat) 0)
        (indexedPivotLaw β p (e :: edges)) (μ.prod ν) := by
      have htail : (fun j : Fin edges.length => singleLinkCondLaw β
            ((e :: edges).get ((0 : Fin (e :: edges).length).succAbove j)) p.1.1 p.2 p.1.2) =
          fun j => singleLinkCondLaw β (edges.get j) p.1.1 p.2 p.1.2 := by
        funext j
        rw [Fin.succAbove_zero]
        rfl
      have hm := measurePreserving_piFinSuccAbove
        (fun i => singleLinkCondLaw β ((e :: edges).get i) p.1.1 p.2 p.1.2) 0
      rw [htail] at hm
      exact hm
    calc
      _ = ∫ g, ∫ x, H (fillRefresh (refreshMiddleLink e q g) edges x) ∂ν ∂μ := by
        rw [productRefresh]
        exact integral_congr_ae (ae_of_all _ fun g => ih (refreshMiddleLink e q g))
      _ = ∫ z, K z ∂μ.prod ν := (integral_prod K hKi).symm
      _ = _ := by
        rw [← mp.integral_comp' K]
        rfl

local notation "Lines" => Fin L × Fin L

private def lineList : List Lines := (Finset.univ : Finset Lines).toList

private def lineEquiv (d : Fin 3) : Fin (windingDiagonalPivots (L := L) d).length ≃ Lines :=
  let h : (windingDiagonalPivots (L := L) d).length = (lineList (L := L)).length :=
    List.length_map _
  let c : Fin (windingDiagonalPivots (L := L) d).length ≃ Fin (lineList (L := L)).length :=
    ⟨Fin.cast h, Fin.cast h.symm, fun x => Fin.ext rfl, fun x => Fin.ext rfl⟩
  c.trans (List.Nodup.getEquivOfForallMemList (lineList (L := L)) (Finset.nodup_toList _)
    (fun _ => by simp [lineList]))

private theorem windingDiagonalPivots_get (d : Fin 3)
    (i : Fin (windingDiagonalPivots (L := L) d).length) :
    (windingDiagonalPivots d).get i = windingDiagonalPivot d (lineEquiv d i) := by
  change ((lineList (L := L)).map (windingDiagonalPivot d)).get i =
    windingDiagonalPivot d ((lineList (L := L)).get (Fin.cast (List.length_map _) i))
  simp [List.get_eq_getElem]

private theorem fillRefresh_map_pivots (d : Fin 3) (xs : List Lines) (q : Triple)
    (g : Lines → SU2Mat) :
    fillRefresh q (xs.map (windingDiagonalPivot d))
        (fun i => g (xs.get (Fin.cast (List.length_map _) i))) =
      ((q.1.1, xs.foldl (fun U x => updateEdge U (windingDiagonalPivot d x) (g x)) q.1.2), q.2) := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    change fillRefresh (refreshMiddleLink (windingDiagonalPivot d x) q (g x))
      (xs.map (windingDiagonalPivot d))
      (fun i => g (xs.get (Fin.cast (List.length_map _) i))) = _
    rw [ih]
    rfl

/-- Actual conditional joint law of one draw per labelled winding line. -/
def windingPivotLaw (β : ℝ) (p : Triple) (d : Fin 3) : Measure (Lines → SU2Mat) :=
  Measure.pi fun y => singleLinkCondLaw β (windingDiagonalPivot d y) p.1.1 p.2 p.1.2

instance windingPivotLaw_probability (p : Triple) (d : Fin 3) :
    IsProbabilityMeasure (windingPivotLaw β p d) := by
  unfold windingPivotLaw
  infer_instance

/-- Every bounded test of the diagonal refresh may be computed against the
actual conditional product measure on the parallel winding lines. -/
theorem productRefresh_eq_integral_windingPivotLaw (H : BoundedMeasurableObs Triple)
    (p : Triple) (d : Fin 3) :
    productRefresh (β := β) H p (windingDiagonalPivots d) p =
      ∫ g, H ((p.1.1, windingPivotFill d g p.1.2), p.2) ∂windingPivotLaw β p d := by
  rw [productRefresh_eq_integral_indexedPivotLaw]
  let e := lineEquiv (L := L) d
  have mp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Lines => SU2Mat) e)
      (indexedPivotLaw β p (windingDiagonalPivots d)) (windingPivotLaw β p d) := by
    unfold indexedPivotLaw windingPivotLaw
    simp_rw [windingDiagonalPivots_get]
    exact measurePreserving_piCongrLeft
      (fun y : Lines => singleLinkCondLaw β (windingDiagonalPivot d y) p.1.1 p.2 p.1.2) e
  rw [← mp.integral_comp' (fun g => H ((p.1.1, windingPivotFill d g p.1.2), p.2))]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  let g := MeasurableEquiv.piCongrLeft (fun _ : Lines => SU2Mat) e v
  have hv : (fun i => g (lineEquiv d i)) = v := by
    funext i
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Lines => SU2Mat) e v i
  change H (fillRefresh p (windingDiagonalPivots d) v) = H ((p.1.1, windingPivotFill d g p.1.2), p.2)
  rw [← hv]
  exact congrArg H (fillRefresh_map_pivots d (lineList (L := L)) p g)

/-- The contribution on a single winding line when only its pivot is changed. -/
def linePivotReadout (d : Fin 3) (y : Lines) (U : Cfg) (g : SU2Mat) : ℝ :=
  halfReTr (windingHol d y.1 y.2 (updateEdge U (windingDiagonalPivot d y) g))

private theorem continuous_linePivotReadout (d : Fin 3) (y : Lines) (U : Cfg) :
    Continuous (linePivotReadout d y U) := by
  obtain ⟨W, hW⟩ := halfReTr_windingHol_update_diagonalPivot d U y
  have h : linePivotReadout d y U = fun g => halfReTr (g * W) := funext hW
  exact h.symm ▸ (continuous_halfReTr.comp (continuous_mul_const W))

/-- Sum of the actual sitewise conditional variances in the normalized mean.
The factor `L⁻⁴` is the square of the inverse transverse area. -/
def windingPivotVarianceSum (β : ℝ) (p : Triple) (d : Fin 3) : ℝ :=
  (∑ y : Lines, variance (linePivotReadout d y p.1.2)
    (singleLinkCondLaw β (windingDiagonalPivot d y) p.1.1 p.2 p.1.2)) / (L : ℝ)^4

private theorem meanWinding_windingPivotFill_eq_lineSum (d : Fin 3) (U : Cfg) :
    (fun g => meanWinding d (windingPivotFill d g U)) = fun g =>
      (∑ y : Lines, linePivotReadout d y U (g y)) / (L : ℝ)^2 := by
  funext g
  unfold meanWinding
  congr 1
  exact Finset.sum_congr rfl fun y _ => congrArg halfReTr (windingHol_windingPivotFill d g U y)

/-- Independence makes the covariance terms vanish exactly for the actual
mean after the simultaneous winding pivot fill. -/
theorem variance_meanWinding_windingPivotFill (β : ℝ) (p : Triple) (d : Fin 3) :
    variance (fun g => meanWinding d (windingPivotFill d g p.1.2)) (windingPivotLaw β p d) =
      windingPivotVarianceSum β p d := by
  let μ (y : Lines) := singleLinkCondLaw β (windingDiagonalPivot d y) p.1.1 p.2 p.1.2
  have hLp (y : Lines) : MemLp (linePivotReadout d y p.1.2) 2 (μ y) := by
    refine MemLp.of_bound (continuous_linePivotReadout d y p.1.2).aestronglyMeasurable 1 ?_
    exact ae_of_all _ fun g => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr (halfReTr_mem_Icc _)
  have hvar : variance (fun g => ∑ y : Lines, linePivotReadout d y p.1.2 (g y))
      (windingPivotLaw β p d) = ∑ y : Lines, variance (linePivotReadout d y p.1.2) (μ y) := by
    change variance _ (Measure.pi μ) = _
    have hsum : (fun g : Lines → SU2Mat => ∑ y : Lines, linePivotReadout d y p.1.2 (g y)) =
        ∑ y : Lines, (fun g : Lines → SU2Mat => linePivotReadout d y p.1.2 (g y)) := by
      funext g
      rw [Finset.sum_apply]
    rw [hsum]
    exact variance_sum_pi (μ := μ) (X := fun y : Lines => linePivotReadout d y p.1.2) hLp
  rw [meanWinding_windingPivotFill_eq_lineSum]
  simp_rw [div_eq_inv_mul]
  rw [variance_const_mul, hvar, windingPivotVarianceSum, div_eq_inv_mul, inv_pow, ← pow_mul]

/-- The summand variance formula is a bounded measurable function of the
actual exterior data, by the exact first and second refresh moments. -/
theorem windingPivotVarianceSum_eq_moments (hL : 2 ≤ L) (p : Triple) (d : Fin 3) :
    windingPivotVarianceSum β p d =
      productRefreshObs (β := β) hL (atMiddle (meanWindingObs d) * atMiddle (meanWindingObs d))
        (windingDiagonalPivots d) p -
      (productRefreshObs (β := β) hL (atMiddle (meanWindingObs d)) (windingDiagonalPivots d) p)^2 := by
  let H : BoundedMeasurableObs Triple := atMiddle (meanWindingObs (L := L) d)
  let v : (Lines → SU2Mat) → ℝ := fun g => meanWinding d (windingPivotFill d g p.1.2)
  have hv : Measurable v := by
    change Measurable (fun g => meanWinding d (windingPivotFill d g p.1.2))
    rw [meanWinding_windingPivotFill_eq_lineSum]
    exact (Finset.measurable_sum _ fun y _ =>
      (continuous_linePivotReadout d y p.1.2).measurable.comp (measurable_pi_apply y)).div_const _
  have hLp : MemLp v 2 (windingPivotLaw β p d) := by
    refine MemLp.of_bound hv.aestronglyMeasurable 1 ?_
    exact ae_of_all _ fun g => by
      rw [Real.norm_eq_abs]
      change |meanWinding d (windingPivotFill d g p.1.2)| ≤ 1
      have hpos : 0 < (L : ℝ)^2 := sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos L))
      unfold meanWinding
      rw [abs_div, abs_of_pos hpos, div_le_one₀ hpos]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _ : Lines, (1 : ℝ) := Finset.sum_le_sum fun _ _ => abs_le.mpr (halfReTr_mem_Icc _)
        _ = _ := by simp [Fintype.card_prod, pow_two]
  change windingPivotVarianceSum β p d =
    productRefreshObs (β := β) hL (H * H) (windingDiagonalPivots d) p -
      (productRefreshObs (β := β) hL H (windingDiagonalPivots d) p)^2
  rw [← variance_meanWinding_windingPivotFill, productRefreshObs_apply hL (H * H) _
    (windingDiagonalPivots_pairwise d), productRefreshObs_apply hL H _ (windingDiagonalPivots_pairwise d),
    productRefresh_eq_integral_windingPivotLaw, productRefresh_eq_integral_windingPivotLaw]
  rw [show (fun g => (H * H) ((p.1.1, windingPivotFill d g p.1.2), p.2)) =
    (fun g => (v g)^2) by funext g; exact (pow_two _).symm]
  exact variance_eq_sub hLp

theorem integrable_windingPivotVarianceSum (hL : 2 ≤ L) (E : PrincipalEigenpair Slice β) (d : Fin 3) :
    Integrable (fun p => windingPivotVarianceSum β p d) (threeSliceLaw E) := by
  let H : BoundedMeasurableObs Triple := atMiddle (meanWindingObs (L := L) d)
  let A := productRefreshObs (β := β) hL (H * H) (windingDiagonalPivots d)
  let B := productRefreshObs (β := β) hL H (windingDiagonalPivots d)
  have heq : (fun p => windingPivotVarianceSum β p d) = ((A - B * B) : Triple → ℝ) := by
    funext p
    rw [windingPivotVarianceSum_eq_moments hL p d, pow_two]
    rfl
  rw [heq]
  exact (A - B * B).integrable _

/-- Actual Wilson winding dissipation equals the stationary integral of the
independent pivot variances, with the exact area normalization. -/
theorem windingPivotDissipation_meanWinding_eq_variance_sum (hL : 2 ≤ L)
    (E : PrincipalEigenpair Slice β) (d : Fin 3) :
    windingPivotDissipation hL E d (meanWindingObs d) =
      ∫ p, windingPivotVarianceSum β p d ∂threeSliceLaw E := by
  rw [windingPivotDissipation_eq_integral_moments]
  exact integral_congr_ae (ae_of_all _ fun p => (windingPivotVarianceSum_eq_moments hL p d).symm)

#print axioms variance_meanWinding_windingPivotFill
#print axioms integrable_windingPivotVarianceSum
#print axioms windingPivotDissipation_meanWinding_eq_variance_sum

#print axioms productRefresh_eq_integral_windingPivotLaw

#print axioms productRefresh_eq_integral_indexedPivotLaw

end

end MathIR.YM.SU2WilsonWindingPivotPi
