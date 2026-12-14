import Mathlib.RingTheory.Polynomial.Chebyshev
import MathIR.YM.SU2FixedPhysicalBadBlockBudgetBridge
import MathIR.YM.SU2MultiPlaquetteHaarPolymerBridge
import MathIR.YM.SU2ProductHaarThermodynamicAndLoopEqBridge
import MathIR.YM.SU2WilsonPathFourierBudget

/-!
# Character envelope for the single-link Wilson conditional density

This uses the normalized density from the finite Wilson disintegration. The
bound is in the character index for a fixed tilt. A density estimate for a
product along a path requires an additional convolution argument.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU2BipartiteDecimationTwoScaleMixing
open MathIR.YM.SU2FixedPhysicalBadBlockBudget
open MathIR.YM.SU2MultiPlaquetteHaarPolymer
open MathIR.YM.SU2WilsonPathFourierBudget

namespace MathIR.YM.SU2WilsonConditionalCharacterBudget

private theorem su2CharPoly_eq_chebyshevU_eval :
    ∀ (n : ℕ) (x : ℝ), su2CharPoly n x = (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x
  | 0, x => by simp [su2CharPoly]
  | 1, x => by simp [su2CharPoly]
  | n + 2, x => by
    simp only [su2CharPoly, Nat.cast_add, Nat.cast_ofNat]
    rw [Polynomial.Chebyshev.U_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
      su2CharPoly_eq_chebyshevU_eval n, su2CharPoly_eq_chebyshevU_eval (n + 1), Nat.cast_add,
      Nat.cast_one]

/-- The local scalar character agrees with Mathlib's second-kind Chebyshev
convention, with the quaternion half-trace as the polynomial argument. -/
theorem su2CharOnSU2_eq_chebyshevU_eval (n : ℕ) (u : SU2) :
    su2CharOnSU2 n u = (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (SU2.halfTr u) :=
  su2CharPoly_eq_chebyshevU_eval n _

/-- A normalized link density has a translated character series with a
six-staple bound uniform in the link variable. -/
def HasSingleLinkCharacterBudget (β : ℝ) (density : SU2 → ℝ) : Prop :=
    ∃ (v : SU2) (z : ℝ), 0 ≤ z ∧ z ≤ 6 * β ∧
      ∀ u : SU2,
        HasSum (fun n : ℕ => plaqSpinCoeff z n * su2CharOnSU2 n (v⁻¹ * u))
          (density u) ∧
        ∀ n : ℕ, |plaqSpinCoeff z n * su2CharOnSU2 n (v⁻¹ * u)| ≤
          (n + 1 : ℝ) ^ 2 * (4 * β / (1 + 4 * β)) ^ n

/-- The normalized conditional density has a pointwise character series in
one translated link variable. Valid for vanishing staple as well. -/
theorem singleLinkCondDensity_character_series {V L : Type*} [DecidableEq L]
    {src dst : L → V} (P : Finset (Plaq src dst)) (I : Finset L)
    (i : L) (U : {l : L // l ∉ I} → SU2) {β : ℝ} (hβ : 0 ≤ β)
    (hdegree : (incPlaqs P i).card ≤ 6)
    (hsimple : ∀ p ∈ incPlaqs P i, PlaqContainsOnce i p) :
    HasSingleLinkCharacterBudget β (singleLinkCondDensity β P I i U) := by
  let W := stapleSum i (incPlaqs P i) (mergeConfig I U (fun _ => 1))
  let z := β * vec4NormReal W
  obtain ⟨v, hv⟩ := exists_su2_align_vec4 W
  have hz : 0 ≤ z := mul_nonneg hβ (vec4NormReal_nonneg W)
  have hw : vec4NormReal W ≤ ((incPlaqs P i).card : ℝ) :=
    vec4NormReal_sum_unit_le _ _ fun p hp => vec4Sq_plaqStapleVec i _ p (hsimple p hp)
  have hcap : z ≤ 6 * β := by
    rw [mul_comm 6 β]
    exact mul_le_mul_of_nonneg_left (hw.trans (by exact_mod_cast hdegree)) hβ
  have harg (u : SU2) :
      β * wilsonLinkAction P I i U u = z * SU2.halfTr (v⁻¹ * u) := by
    change β * SU2.inner4 u W = _
    rw [hv, mul_assoc]
  have hZ : singleLinkCondZ β P I i U = wilsonCharCoeff z 0 := by
    unfold singleLinkCondZ
    simp_rw [harg]
    rw [integral_mul_left_su2Haar v⁻¹ (fun u => Real.exp (z * SU2.halfTr u))]
    rw [← MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.su2HaarOnSU2_eq_su2Haar]
    have hc : Continuous (fun x : ℝ => Real.exp (z * x)) := by fun_prop
    rw [su2HaarOnSU2_integral_halfTr_eq_su2WeylAvg hc]
    simp [wilsonCharCoeff, su2Char]
  refine ⟨v, z, hz, hcap, fun u => ⟨?_, fun n => ?_⟩⟩
  · simpa [singleLinkCondDensity, hZ, harg, div_eq_mul_inv, mul_comm] using
      wilson_exp_halfTr_div_c0_hasSum z (v⁻¹ * u)
  · have hn : 0 ≤ wilsonCharRatio z n := SU2AllOrderCharacterDecay.wilsonCharRatio_nonneg hz n
    have hcoeff := wilsonCharRatio_le_mul_cap_pow n hβ hz hcap
    have hchar := abs_su2CharOnSU2_le n (v⁻¹ * u)
    have hdim : (0 : ℝ) ≤ n + 1 := by positivity
    rw [plaqSpinCoeff, abs_mul, abs_mul, abs_of_nonneg hdim, abs_of_nonneg hn]
    calc
      _ ≤ ((n + 1 : ℝ) * (4 * β / (1 + 4 * β)) ^ n) * (n + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcoeff hdim) hchar (abs_nonneg _) (by positivity)
      _ = _ := by ring

#print axioms su2CharOnSU2_eq_chebyshevU_eval
#print axioms singleLinkCondDensity_character_series

end MathIR.YM.SU2WilsonConditionalCharacterBudget
