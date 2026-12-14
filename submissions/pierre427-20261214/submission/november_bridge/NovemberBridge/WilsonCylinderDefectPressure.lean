import NovemberBridge.WilsonTwoCylinderPressure
import MathIR.YM.SU2PeriodicPlaquetteConcentration

/-!
# Local plaquette defects compute the two-cylinder pressure

Integrating the difference of the mean plaquette defects in the shared
bare coupling computes the all-links pressure with the principal
eigenvalue canceled. Both mean defects are measured on the periods in the
bare pressure ratio.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonCylinderDefectPressure

open ReflectedSlabTransferTrace WilsonMarkedShorterPeriod WilsonTwoCylinderPressure
open WilsonMeshFirstThermalPressure
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.SU2PeriodicPlaquetteConcentration

variable (l : ℕ+) {β : ℝ}
local instance : NeZero l.val := ⟨l.ne_zero⟩
local notation "S" => NovSpatialTorus l

/-- The actual two-cylinder power ratio equals the exponential of the
defect contrast integrated from zero coupling, times the shorter cylinder's
plaquette count. -/
theorem cylinderPartitionRatio_eq_exp_defectContrast (R T : ℕ) [NeZero R] [NeZero T] :
    cylinderPartitionRatio l (β := β) R T =
      Real.exp ((6 * ((R : ℝ) * (l.val : ℝ)^3)) *
        (∫ b in (0 : ℝ)..β, periodicMeanDefect l.val T b - periodicMeanDefect l.val R b)) := by
  have hR := full4DPeriodicWilsonPartition_pos S β R
  have hT := full4DPeriodicWilsonPartition_pos S β T
  let A := full4DPeriodicWilsonPartition S β R
  let B := full4DPeriodicWilsonPartition S β T
  let u := (R : ℝ) / (T : ℝ)
  change A / B^u = _
  rw [← Real.exp_log (div_pos hR (Real.rpow_pos_of_pos hT _)),
    Real.log_div hR.ne' (Real.rpow_pos_of_pos hT _).ne', Real.log_rpow hT]
  congr 1
  exact log_partition_sub_periodRatio_mul_log_partition l.val R T β

/-- The same-period normalization weight for the native thermal estimate
is bounded by the integrated contrast of actual local defect means. -/
theorem normPartition_ratio_le_exp_defectContrast {R T : ℕ} [NeZero R] [NeZero T]
    (hβ : 0 ≤ β) (hR : 2 ≤ R) (hRT : R ≤ T) :
    normPartition l hβ R / normPartition l hβ T ≤
      Real.exp ((6 * ((R : ℝ) * (l.val : ℝ)^3)) *
        (∫ b in (0 : ℝ)..β, periodicMeanDefect l.val T b - periodicMeanDefect l.val R b)) :=
  (normPartition_ratio_le_cylinderPartitionRatio l hβ hR hRT).trans_eq
    (cylinderPartitionRatio_eq_exp_defectContrast l R T)

/-- The purity input to the mesh-first estimate is exactly the integrated
mean-defect contrast at periods `r` and `2*r`. -/
theorem log_cylinderPurity_eq_neg_defectContrast (r : ℕ+) :
    Real.log (cylinderPurity l (β := β) r) =
      -(12 * (r.val : ℝ) * (l.val : ℝ)^3 *
        (∫ b in (0 : ℝ)..β, periodicMeanDefect l.val (2 * r.val) b -
          periodicMeanDefect l.val r.val b)) := by
  letI : NeZero r.val := ⟨r.ne_zero⟩
  letI : NeZero (2 * r.val) := ⟨Nat.mul_ne_zero (by decide) r.ne_zero⟩
  let A := full4DPeriodicWilsonPartition S β (2 * r.val)
  let B := full4DPeriodicWilsonPartition S β r.val
  have hA : 0 < A := full4DPeriodicWilsonPartition_pos S β _
  have hB : 0 < B := full4DPeriodicWilsonPartition_pos S β _
  have hc : (r.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.ne_zero
  have heq : (r.val : ℝ) / ((2 * r.val : ℕ) : ℝ) = 1 / 2 := by
    push_cast
    field_simp
  have h := log_partition_sub_periodRatio_mul_log_partition l.val r.val (2 * r.val) β
  rw [heq] at h
  change Real.log (A / B ^ 2) = _
  rw [Real.log_div hA.ne' (pow_pos hB _).ne', Real.log_pow]
  change Real.log A - (2 : ℝ) * Real.log B = _
  linear_combination -2 * h

theorem exp_neg_le_cylinderPurity_iff_defectContrast (r : ℕ+) (c : ℝ) :
    Real.exp (-c) ≤ cylinderPurity l (β := β) r ↔
      12 * (r.val : ℝ) * (l.val : ℝ)^3 *
        (∫ b in (0 : ℝ)..β, periodicMeanDefect l.val (2 * r.val) b -
          periodicMeanDefect l.val r.val b) ≤ c := by
  letI : NeZero r.val := ⟨r.ne_zero⟩
  letI : NeZero (2 * r.val) := ⟨Nat.mul_ne_zero (by decide) r.ne_zero⟩
  have hpos : 0 < cylinderPurity l (β := β) r := by
    exact div_pos (full4DPeriodicWilsonPartition_pos S β _) (pow_pos
      (full4DPeriodicWilsonPartition_pos S β _) _)
  rw [← Real.le_log_iff_exp_le hpos, log_cylinderPurity_eq_neg_defectContrast, neg_le_neg_iff]

#print axioms cylinderPartitionRatio_eq_exp_defectContrast
#print axioms normPartition_ratio_le_exp_defectContrast
#print axioms exp_neg_le_cylinderPurity_iff_defectContrast

end NovemberBridge.WilsonCylinderDefectPressure
