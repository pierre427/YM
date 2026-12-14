import MathIR.YM.SU2WilsonCharacterPolymerExpansionBridge
import MathIR.YM.SU2AllOrderCharacterDecayBridge
import MathIR.YM.SU2WilsonConnectedCorrelatorDecayBridge

/-!
# All-order Bessel attenuation for Wilson link tilts

The continuous Poisson integrals give an upper bound strictly below one
at every finite tilt. Products of successive Bessel ratios then have an
upper bound that decays in the representation index.
-/

set_option autoImplicit false

noncomputable section

namespace MathIR.YM.SU2WilsonPathFourierBudget

open MeasureTheory Set
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.ContinuousS3BesselCFBridge
open MathIR.YM.SU2WilsonCharacterPolymerExpansionBridge
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2WilsonConnectedCorrelatorDecay

/-- The elementary bound `1-x² ≤ 2(1-x)` on the semicircle interval,
combined with the continuous integration-by-parts identity. -/
theorem besselRatio_le (m : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    besselRatio m z ≤ (2 * z) / (2 * (m : ℝ) + 3 + 2 * z) := by
  let w (x : ℝ) := (1 - x ^ 2) ^ m * s3Weight z x
  have hW : IntervalIntegrable w volume (-1) 1 := besselPoisson_integrable m z _ _
  have hX : IntervalIntegrable (fun x => x * w x) volume (-1) 1 := by
    convert besselXMoment_integrable m z (-1) 1 using 1
    funext x
    simp only [w]
    ring
  have hR : IntervalIntegrable (fun x => 2 * (w x - x * w x)) volume (-1) 1 :=
    (hW.sub hX).const_mul 2
  have hI : besselPoisson (m + 1) z ≤ 2 * (besselPoisson m z - besselXMoment m z) := by
    have h := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (besselPoisson_integrable (m + 1) z _ _) hR ?_
    · have hr : (∫ x in (-1 : ℝ)..1, 2 * (w x - x * w x)) =
          2 * (besselPoisson m z - besselXMoment m z) := by
        rw [intervalIntegral.integral_const_mul]
        have he : (∫ x in (-1 : ℝ)..1, w x - x * w x) =
            (∫ x in (-1 : ℝ)..1, w x) - ∫ x in (-1 : ℝ)..1, x * w x :=
          intervalIntegral.integral_sub hW hX
        rw [he]
        congr 2
        unfold besselXMoment
        congr 1
        funext x
        simp only [w]
        ring
      exact h.trans_eq hr
    · intro x hx
      have hw : 0 ≤ w x := by
        unfold w s3Weight
        have hleft : 0 ≤ 1 - x := by linarith [hx.2]
        have hright : 0 ≤ 1 + x := by linarith [hx.1]
        have hnon : 0 ≤ 1 - x ^ 2 := by nlinarith only [mul_nonneg hleft hright]
        exact mul_nonneg (pow_nonneg hnon _) (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
      have h := mul_le_mul_of_nonneg_right (show 1 - x ^ 2 ≤ 2 * (1 - x) by
        nlinarith [sq_nonneg (1 - x)]) hw
      simp only [w, pow_succ] at h ⊢
      nlinarith only [h]
  have hJ := besselPoisson_pos m z
  have hden : 0 < 2 * (m : ℝ) + 3 := by positivity
  have hden' : 0 < 2 * (m : ℝ) + 3 + 2 * z := by linarith
  have hibp := besselPoisson_ibp_first m z
  have he : besselRatio m z = besselXMoment m z / besselPoisson m z := by
    unfold besselRatio
    field_simp [hden.ne', hJ.ne']
    linarith only [hibp]
  rw [he, div_le_div_iff₀ hJ hden']
  nlinarith only [hibp, mul_le_mul_of_nonneg_left hI hz]

/-- Uniform coefficient envelope for tilt parameters at most the
six-staple cap. The continuous representation identification is a
separate input when applying this scalar result to a path holonomy. -/
theorem charRatio_le_mul_cap_pow (n : ℕ) {β z : ℝ} (hβ : 0 ≤ β)
    (hz : 0 ≤ z) (hcap : z ≤ 6 * β) :
    su2CharRatioProduct n z ≤ (4 * β / (1 + 4 * β)) ^ n := by
  have hprod : (∏ _i ∈ Finset.range n, (4 * β / (1 + 4 * β))) =
      (4 * β / (1 + 4 * β)) ^ n := by simp [div_pow]
  rw [su2CharRatioProduct, ← hprod]
  refine Finset.prod_le_prod (fun i _ => ?_) fun i _ => ?_
  · rcases hz.eq_or_lt with rfl | h
    · simp [besselRatio]
    · exact (besselRatio_pos i h).le
  · refine (besselRatio_le i hz).trans ?_
    have hden : 0 < 2 * (i : ℝ) + 3 + 2 * z := by positivity
    have hβden : 0 < 1 + 4 * β := by positivity
    rw [div_le_div_iff₀ hden hβden]
    nlinarith only [hcap, mul_nonneg hβ (Nat.cast_nonneg i : 0 ≤ (i : ℝ))]

/-- The sine-power and semicircle integrals use the same unnormalized weight. -/
theorem besselSinPowInt_succ_eq_poisson (m : ℕ) (z : ℝ) :
    besselSinPowInt z (m + 1) = besselPoisson m z := by
  let g (x : ℝ) := (1 - x ^ 2) ^ m * Real.exp (z * x)
  have hg : Continuous g := by unfold g; fun_prop
  have h := MathIR.YM.SU2PhysicalWilson.su2WeylAvg_comp_cos_eq_semicircle g hg
  unfold su2WeylAvg at h
  have h' := mul_left_cancel₀ (div_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero) h
  convert h' using 1
  · unfold besselSinPowInt
    congr 1
    funext θ
    have hsin : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
      nlinarith only [Real.sin_sq_add_cos_sq θ]
    dsimp [g]
    rw [hsin, pow_mul, pow_succ]
    ring
  · unfold besselPoisson s3Weight
    congr 1
    funext x
    dsimp [g]
    ring

private theorem besselCosInt_succ_mul_ratio (m : ℕ) {z : ℝ} (hz : 0 < z) :
    besselCosInt z (m + 1) * besselRatio m z = besselCosInt z (m + 2) := by
  rw [besselCosInt_eq_poisson z (m + 1), besselCosInt_eq_poisson z (m + 2),
    besselSinPowInt_succ_eq_poisson m, besselSinPowInt_succ_eq_poisson (m + 1)]
  have hodd : (oddDoubleFact (m + 1) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (oddDoubleFact_pos (m + 1)) : (0 : ℝ) < _).ne'
  have hcast : (oddDoubleFact (m + 2) : ℝ) =
      (2 * (m : ℝ) + 3) * (oddDoubleFact (m + 1) : ℝ) := by
    simp only [show m + 2 = (m + 1) + 1 by omega]
    push_cast [oddDoubleFact]
    ring
  have hthree : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
  rw [hcast, show z ^ (m + 2) = z ^ (m + 1) * z by rw [← pow_succ]]
  unfold besselRatio
  field_simp [(besselPoisson_pos m z).ne', hodd, hthree]

/-- Identifies the existing normalized Weyl character coefficient with the
continuous Bessel product, including the Haar case at zero tilt. -/
theorem wilsonCharRatio_eq_product (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    wilsonCharRatio z n = su2CharRatioProduct n z := by
  rcases hz.eq_or_lt with rfl | hz
  · cases n with
    | zero => simp [wilsonCharRatio_zero, su2CharRatioProduct]
    | succ n =>
      have hc : wilsonCharCoeff 0 (n + 1) = 0 := by
        simpa [wilsonCharCoeff] using su2WeylAvg_su2Char_eq_zero (n := n + 1) (by omega)
      simp [wilsonCharRatio, hc, su2CharRatioProduct, besselRatio]
  · rw [SU2AllOrderCharacterDecay.wilsonCharRatio_eq_besselCosInt_div hz.ne']
    have hnorm (k : ℕ) : SU2AllOrderCharacterDecay.besselCosInt z k =
        (1 / Real.pi) * besselCosInt z k := by
      simp only [SU2AllOrderCharacterDecay.besselCosInt, besselCosInt, mul_comm]
    rw [hnorm, hnorm, mul_div_mul_left _ _ (div_ne_zero one_ne_zero Real.pi_ne_zero)]
    induction n with
    | zero =>
      simp [su2CharRatioProduct, (besselCosInt_pos hz 1).ne']
    | succ n ih =>
      rw [su2CharRatioProduct, Finset.prod_range_succ, ← su2CharRatioProduct, ← ih,
        ← besselCosInt_succ_mul_ratio n hz]
      ring

/-- Six-staple attenuation for the coefficient of the actual scalar Weyl series. -/
theorem wilsonCharRatio_le_mul_cap_pow (n : ℕ) {β z : ℝ} (hβ : 0 ≤ β)
    (hz : 0 ≤ z) (hcap : z ≤ 6 * β) :
    wilsonCharRatio z n ≤ (4 * β / (1 + 4 * β)) ^ n := by
  rw [wilsonCharRatio_eq_product n hz]
  exact charRatio_le_mul_cap_pow n hβ hz hcap

#print axioms besselRatio_le
#print axioms charRatio_le_mul_cap_pow
#print axioms wilsonCharRatio_eq_product
#print axioms wilsonCharRatio_le_mul_cap_pow

end MathIR.YM.SU2WilsonPathFourierBudget
