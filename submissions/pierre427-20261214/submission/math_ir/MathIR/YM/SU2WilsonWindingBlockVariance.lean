import MathIR.YM.SU2WilsonProjectedPivotVariance
import MathIR.YM.SU2WilsonWindingPivotAffine
import MathIR.YM.SU2WilsonWindingPivotPi

/-!
# Quantitative winding variance from all independent Wilson pivots

Summing the one-coordinate floors over the transverse lines recovers one
power of the transverse area in the winding-average variance.
-/

set_option autoImplicit false

namespace MathIR.YM.SU2WilsonWindingBlockVariance

open MeasureTheory ProbabilityTheory
open MathIR.YM.BridgeOneSoftModes (windingHol)
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2ThreeSliceSingleLinkTilt
open MathIR.YM.SU2WilsonLocalPlaqJumpMoment (updateEdge)
open MathIR.YM.SU2WilsonProjectedPivotVariance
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
local notation "Lines" => Fin L × Fin L

/-- The sum of the actual frozen pivot variances, divided by the square
of the number of winding lines, has an inverse-area floor. -/
theorem projectedPivotRadius_sq_div_area_le_variance_sum
    (hβ : 0 ≤ β) (d : Fin 3) (U V X : Cfg) :
    projectedPivotRadius β ^ 2 / (2 * (L : ℝ)^2) ≤
      (∑ y : Lines, variance
        (fun g => halfReTr (windingHol d y.1 y.2 (updateEdge X (windingDiagonalPivot d y) g)))
        (singleLinkCondLaw β (windingDiagonalPivot d y) U V X)) / (L : ℝ)^4 := by
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  let k := projectedPivotRadius β ^ 2 / 2
  have hsum :
      (∑ _ : Lines, k) ≤
        ∑ y : Lines, variance
          (fun g => halfReTr (windingHol d y.1 y.2 (updateEdge X (windingDiagonalPivot d y) g)))
          (singleLinkCondLaw β (windingDiagonalPivot d y) U V X) := by
    refine Finset.sum_le_sum fun y _ => ?_
    obtain ⟨W, hW⟩ := halfReTr_windingHol_update_diagonalPivot d X y
    simp_rw [hW]
    exact singleLinkCondLaw_halfReTr_variance_ge hβ _ U V X W
  refine (le_of_eq ?_).trans (div_le_div_of_nonneg_right hsum (by positivity))
  have hcard : (Fintype.card Lines : ℝ) = (L : ℝ)^2 := by
    simp [Fintype.card_prod, pow_two]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
  dsimp [k]
  field_simp [hL.ne']

/-- The stationary diagonal pivot variance retains its full projected
inverse-area floor before comparison with the transfer. -/
theorem projectedPivotRadius_sq_div_area_le_dissipation (hβ : 0 ≤ β) (hL : 2 ≤ L)
    (E : PrincipalEigenpair Slice β) (d : Fin 3) :
    projectedPivotRadius β ^ 2 / (2 * (L : ℝ)^2) ≤
      windingPivotDissipation hL E d (meanWindingObs d) := by
  rw [windingPivotDissipation_meanWinding_eq_variance_sum]
  calc
    _ = ∫ _p : (Cfg × Cfg) × Cfg, projectedPivotRadius β ^ 2 / (2 * (L : ℝ)^2)
        ∂threeSliceLaw E := by simp
    _ ≤ _ := integral_mono (integrable_const _) (integrable_windingPivotVarianceSum hL E d)
      (fun p => projectedPivotRadius_sq_div_area_le_variance_sum hβ d p.1.1 p.2 p.1.2)

/-- The actual normalized Wilson transfer dissipates the winding mean
in one step with an inverse-area bound. It combines the full independent
pivot variance with the stationary transfer comparison. -/
theorem transferDirichlet_meanWinding_ge_projectedBlock (hβ : 0 ≤ β) (hL : 2 ≤ L)
    (E : PrincipalEigenpair Slice β) (d : Fin 3) :
    projectedPivotRadius β ^ 2 / (4 * (L : ℝ)^2) ≤
      l2Inner (sliceHaar Slice) (E.ψ0 * meanWindingObs d) (E.ψ0 * meanWindingObs d) -
        l2Inner (sliceHaar Slice) (E.ψ0 * meanWindingObs d)
          (transferOpNorm E (E.ψ0 * meanWindingObs d)) := by
  have hb := projectedPivotRadius_sq_div_area_le_dissipation hβ hL E d
  calc
    _ = (1 / 2) * (projectedPivotRadius β ^ 2 / (2 * (L : ℝ)^2)) := by ring
    _ ≤ (1 / 2) * windingPivotDissipation hL E d (meanWindingObs d) :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    _ ≤ _ := half_windingPivotDissipation_le_transferDirichlet hL E d (meanWindingObs d)

#print axioms projectedPivotRadius_sq_div_area_le_variance_sum
#print axioms projectedPivotRadius_sq_div_area_le_dissipation
#print axioms transferDirichlet_meanWinding_ge_projectedBlock

end
end MathIR.YM.SU2WilsonWindingBlockVariance
