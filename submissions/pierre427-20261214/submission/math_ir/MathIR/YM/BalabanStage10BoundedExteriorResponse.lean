/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.YM.BalabanStage9ExteriorResponse
import MathIR.YM.BalabanStage10Collar

/-! # Bounded extension of the Stage 10 exterior center -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace MathIR.YM.BalabanStage10BoundedExteriorResponse

open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage7
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage9
open MathIR.YM.BalabanStage9ExteriorResponse
open MathIR.YM.BalabanStage10
open MathIR.YM.SU2WilsonMeasureAndGauge

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-- Clip a patched exterior chart coordinate to the collar's admissible range. -/
noncomputable def boundedExteriorCoord (β p : ℝ) (q : Block d N)
    (j : FreeIdx d s N) (e : EL d s N q → SU2) : ℝ :=
  min p (max (-p) (extU β q (patchE q e) j))

/-- Use the same response coefficients on all exteriors, with clipped inputs. -/
noncomputable def boundedExteriorCenter (β p : ℝ) (q : Block d N)
    (i : FreeIdxB d s N q) (e : EL d s N q → SU2) : ℝ :=
  ∑ j, exteriorResponse q i j * boundedExteriorCoord β p q j e

theorem boundedExteriorCenter_eq_mE (β : ℝ) {p : ℝ} (hp : 0 ≤ p)
    (q : Block d N) (i : FreeIdxB d s N q) {e : EL d s N q → SU2}
    (he : e ∈ GCol β p q) : boundedExteriorCenter β p q i e = mE β q e i := by
  have hpatch := patchE_mem hp q he
  rw [mE_patchE β q e, mE_eq_sum_exteriorResponse]
  unfold boundedExteriorCenter
  refine Finset.sum_congr rfl fun j _ => congrArg (fun x => exteriorResponse q i j * x) ?_
  have hj : |extU β q (patchE q e) j| ≤ p := by
    by_cases hb : blk j.1.1.1 = q
    · simpa only [extU, dif_pos hb, abs_zero] using hp
    · simpa only [extU, dif_neg hb] using (hpatch ⟨flOf j, hb⟩).2 j.1.2
  unfold boundedExteriorCoord
  rw [max_eq_right (abs_le.mp hj).1, min_eq_right (abs_le.mp hj).2]

theorem abs_boundedExteriorCoord_le (β : ℝ) {p : ℝ} (hp : 0 ≤ p)
    (q : Block d N) (j : FreeIdx d s N) (e : EL d s N q → SU2) :
    |boundedExteriorCoord β p q j e| ≤ p := by
  unfold boundedExteriorCoord
  exact abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩

theorem measurable_boundedExteriorCoord (β p : ℝ) (q : Block d N) (j : FreeIdx d s N) :
    Measurable (boundedExteriorCoord β p q j) := by
  have h : Measurable fun e => extU β q (patchE q e) j := by
    by_cases hin : blk j.1.1.1 = q
    · simpa only [extU, dif_pos hin] using
        (measurable_const : Measurable (fun _ : EL d s N q → SU2 => (0 : ℝ)))
    · by_cases hc : InCollar q (blk (flOf j).1.1.1)
      · simp only [extU, dif_neg hin, patchE, if_pos hc]
        exact measurable_const.mul
          ((measurable_pi_apply j.1.2).comp (measurable_chartInv.comp (measurable_pi_apply _)))
      · simp only [extU, dif_neg hin, patchE, if_neg hc]
        exact measurable_const
  exact measurable_const.min (measurable_const.max h)

/-- Covariance of two bounded centers on the same pinned Wilson measure,
expressed in terms of the bounded exterior-coordinate covariances. -/
theorem boundedExteriorCenter_covariance (β : ℝ) {p : ℝ} (hp : 0 ≤ p)
    (q r : Block d N) (i : FreeIdxB d s N q) (k : FreeIdxB d s N r) :
    let μ := condLaw5 (d := d) (s := s) (N := N) β (fun _ => 1)
    covariance (fun W => boundedExteriorCenter β p q i (extOf q W))
      (fun W => boundedExteriorCenter β p r k (extOf r W)) μ =
      ∑ j : FreeIdx d s N, ∑ l : FreeIdx d s N,
        exteriorResponse q i j * (exteriorResponse r k l *
          covariance (fun W => boundedExteriorCoord β p q j (extOf q W))
            (fun W => boundedExteriorCoord β p r l (extOf r W)) μ) := by
  let μ := condLaw5 (d := d) (s := s) (N := N) β (fun _ => 1)
  have hLp (b : Block d N) (j : FreeIdx d s N) :
      MemLp (fun W => boundedExteriorCoord β p b j (extOf b W)) 2 μ :=
    MemLp.of_bound ((measurable_boundedExteriorCoord β p b j).comp
      (measurable_extOf b)).aestronglyMeasurable p
      (Filter.Eventually.of_forall fun W => by
        simpa only [Real.norm_eq_abs] using abs_boundedExteriorCoord_le β hp b j (extOf b W))
  simp only [boundedExteriorCenter]
  rw [covariance_fun_sum_fun_sum
    (fun j => (hLp q j).const_mul (exteriorResponse q i j))
    (fun l => (hLp r l).const_mul (exteriorResponse r k l))]
  simp only [covariance_const_mul_left, covariance_const_mul_right]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
    mul_left_comm _ _ _

theorem boundedExteriorCoord_eq_zero_off_collar (β : ℝ) {p : ℝ} (hp : 0 ≤ p)
    (q : Block d N) (j : FreeIdx d s N) (e : EL d s N q → SU2)
    (hj : ¬ InCollar q (blk j.1.1.1)) :
    boundedExteriorCoord β p q j e = 0 := by
  have h : extU β q (patchE q e) j = 0 := by
    by_cases hin : blk j.1.1.1 = q
    · simp only [extU, dif_pos hin]
    · have hj' : ¬ InCollar q (blk (flOf j).1.1.1) := hj
      simp only [extU, dif_neg hin, patchE, if_neg hj', chartInv_one, Pi.zero_apply, mul_zero]
  unfold boundedExteriorCoord
  rw [h, max_eq_right (by linarith : -p ≤ 0), min_eq_right hp]

/-- A covariance bound between the two collars transfers to the bounded
reference centers at a cost depending only on the block parameters.
All covariances use the same exact pinned identity-coarse law. -/
theorem boundedExteriorCenter_abs_covariance_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) (β : ℝ) {p : ℝ} (hp : 0 ≤ p)
    (q r : Block d N) (i : FreeIdxB d s N q) (k : FreeIdxB d s N r)
    {D : ℝ} (hD : 0 ≤ D)
    (hPair : ∀ j l : FreeIdx d s N, InCollar q (blk j.1.1.1) → InCollar r (blk l.1.1.1) →
      |covariance (fun W => boundedExteriorCoord β p q j (extOf q W))
        (fun W => boundedExteriorCoord β p r l (extOf r W))
        (condLaw5 β (fun _ => 1))| ≤ D) :
    |covariance (fun W => boundedExteriorCenter β p q i (extOf q W))
      (fun W => boundedExteriorCenter β p r k (extOf r W))
      (condLaw5 β (fun _ => 1))| ≤ exteriorResponseRowBound d s ^ 2 * D := by
  classical
  let μ := condLaw5 (d := d) (s := s) (N := N) β (fun _ => 1)
  let X := fun j (W : Link d s N → SU2) => boundedExteriorCoord β p q j (extOf q W)
  let Y := fun l (W : Link d s N → SU2) => boundedExteriorCoord β p r l (extOf r W)
  let A := exteriorResponseRowBound d s
  let U := fun j : FreeIdx d s N => |exteriorResponse q i j|
  let V := fun l : FreeIdx d s N => |exteriorResponse r k l|
  have hCov (j l : FreeIdx d s N) : |covariance (X j) (Y l) μ| ≤ D := by
    by_cases hj : InCollar q (blk j.1.1.1)
    · by_cases hl : InCollar r (blk l.1.1.1)
      · exact hPair j l hj hl
      · have hZero : Y l = 0 :=
          funext fun W => boundedExteriorCoord_eq_zero_off_collar β hp r l (extOf r W) hl
        rw [hZero, covariance_zero_right, abs_zero]
        exact hD
    · have hZero : X j = 0 :=
        funext fun W => boundedExteriorCoord_eq_zero_off_collar β hp q j (extOf q W) hj
      rw [hZero, covariance_zero_left, abs_zero]
      exact hD
  rw [boundedExteriorCenter_covariance β hp q r i k]
  calc
    _ ≤ ∑ j : FreeIdx d s N, ∑ l : FreeIdx d s N, U j * (V l * D) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun l _ => ?_
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hCov j l) (abs_nonneg _)) (abs_nonneg _)
    _ = ((∑ j, U j) * ∑ l, V l) * D := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ ≤ A ^ 2 * D := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (sum_abs_exteriorResponse_le hs hd q i) (sum_abs_exteriorResponse_le hs hd r k)
          (Finset.sum_nonneg fun _ _ => abs_nonneg _) (exteriorResponseRowBound_nonneg hs hd)) hD

#print axioms boundedExteriorCenter_abs_covariance_le

#print axioms boundedExteriorCenter_covariance
#print axioms boundedExteriorCenter_eq_mE

end MathIR.YM.BalabanStage10BoundedExteriorResponse
