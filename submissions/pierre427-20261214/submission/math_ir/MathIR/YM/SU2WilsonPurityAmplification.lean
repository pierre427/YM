import MathIR.YM.SU2WilsonChessboardThermalTail

/-!
# Temporal amplification of measured bare Wilson purity

A purity measurement on the same spatial torus at a reference period
controls the entire normalized excited trace at longer periods. This
allows the logarithmic thermal coefficient to be paid by period separation.
-/

set_option autoImplicit false

noncomputable section

namespace MathIR.YM.SU2WilsonPurityAmplification

open MathIR.YM.BridgeTwoMarkedThermalToVacuum
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2PeriodicCylinderClusterLift
open MathIR.YM.SU2PeriodicGlueballCanonicalMoments
open MathIR.YM.SU2PeriodicGlueballVacuumWindow
open MathIR.YM.SU2PeriodicPartitionPurity
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2UnitaryTraceChessboardEscape
open MathIR.YM.SU2WilsonChessboardThermalTail
open MathIR.YM.SU2WilsonEarlierThermalContrast
open MathIR.YM.SU2WilsonRelativeVarianceThermal
open MathIR.YM.ThermalPartitionPurity

/-- Bare purity at period Q bounds the whole positive excited trace at
every longer period T with its real time-ratio exponent. -/
theorem allLinksZ_purity_controls_excZ_rpow (S : SpatialSlice)
    (hp0 : Function.Injective S.p0) {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) {Q T : ℕ} [NeZero Q] [NeZero (2*Q)] [NeZero T]
    (hQ : 2 ≤ Q) (hQT : Q ≤ T) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (hpur : twoLevelPurity q ≤ allLinksZ S β (2*Q) / (allLinksZ S β Q)^2) :
    excZ (physExcitationEnergy S hβ E) (T : ℝ) (physZeroIdx S hβ E) ≤
      q ^ ((T : ℝ) / (Q : ℝ)) := by
  classical
  let I := physPosIdx S hβ
  let i₀ := physZeroIdx S hβ E
  let e := physExcitationEnergy S hβ E
  let r : ℝ := (T : ℝ) / (Q : ℝ)
  have hQp : 0 < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr : 1 ≤ r := (le_div_iff₀ hQp).mpr (by rw [one_mul]; exact_mod_cast hQT)
  let x (s : ℕ) (i : I) := if i = i₀ then 0 else Real.exp (-((s : ℝ) * e i))
  have hs (s : ℕ) [NeZero s] (hs : 2 ≤ s) : Summable (x s) := by
    apply (physZth_eq_normalized_seamGauge S hβ E s hs).1.of_nonneg_of_le
    · intro i
      dsimp only [x]
      split <;> positivity
    · intro i
      dsimp only [x]
      split <;> [positivity; exact le_rfl]
  have hctrl := allLinksZ_purity_controls_excitation S hp0 hβ E Q hQ hq.le hq₁ hpur
  have hpoint (i : I) : x T i ≤ q ^ (r-1) * x Q i := by
    by_cases hi : i = i₀
    · simp [x, hi]
    · have hseed : 0 < x Q i := by dsimp only [x]; rw [if_neg hi]; positivity
      have hle : x Q i ≤ q := by
        change i ≠ physZeroIdx S hβ E at hi
        simpa only [x, if_neg hi, i₀, e] using hctrl.2 i hi
      have hrepr : x T i = (x Q i) ^ r := by
        dsimp only [x]
        rw [if_neg hi, if_neg hi, ← Real.exp_mul]
        congr 1
        dsimp only [r]
        field_simp
      rw [hrepr]
      conv_lhs => rw [show r = (r-1)+1 by ring, Real.rpow_add hseed, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hseed.le hle (sub_nonneg.mpr hr)) hseed.le
  have hsum := (hs T (hQ.trans hQT)).tsum_le_tsum hpoint ((hs Q hQ).mul_left (q ^ (r-1)))
  rw [tsum_mul_left] at hsum
  have hseed_sum : (∑' i, x Q i) ≤ q := hctrl.1
  change (∑' i, x T i) ≤ q^r
  calc
    _ ≤ q^(r-1) * (∑' i, x Q i) := hsum
    _ ≤ q^(r-1) * q := mul_le_mul_of_nonneg_left hseed_sum (Real.rpow_nonneg hq.le _)
    _ = q^(r-1) * q^(1:ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hq]; congr 1; ring

/-- Sharp excited-weight parameter computed from a certified bare purity
lower bound strictly between one half and one. -/
def purityExcitedCap (p : ℝ) : ℝ := (1-p) / (p + Real.sqrt (2*p-1))

theorem purityExcitedCap_spec {p : ℝ} (hp : 1/2 < p) (hp₁ : p < 1) :
    0 < purityExcitedCap p ∧ purityExcitedCap p < 1 ∧ twoLevelPurity (purityExcitedCap p) = p := by
  let s := Real.sqrt (2*p-1)
  let d := p+s
  let q := purityExcitedCap p
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = 2*p-1 := Real.sq_sqrt (by linarith)
  have hd : 0 < d := by dsimp only [d]; linarith
  change 0 < q ∧ q < 1 ∧ twoLevelPurity q = p
  have hq0 : 0 < q := div_pos (sub_pos.mpr hp₁) hd
  have hq₁ : q < 1 := (div_lt_one hd).mpr (by dsimp only [d]; linarith)
  refine ⟨hq0, hq₁, ?_⟩
  have hnum : 1 + q^2 = (2*p)/d := by
    change 1 + ((1-p)/d)^2 = (2*p)/d
    field_simp
    dsimp only [d]
    nlinarith only [hs2]
  have hden : (1+q)^2 = 2/d := by
    change (1+((1-p)/d))^2 = 2/d
    field_simp
    dsimp only [d]
    nlinarith only [hs2]
  unfold twoLevelPurity
  rw [hnum, hden]
  field_simp

/-- An evaluated purity lower bound gives a fully determined upper bound
on the later excited trace, without searching for a threshold parameter. -/
theorem allLinksZ_excZ_rpow_le_of_observed_purity (S : SpatialSlice)
    (hp0 : Function.Injective S.p0) {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) {Q T : ℕ} [NeZero Q] [NeZero (2*Q)] [NeZero T]
    (hQ : 2 ≤ Q) (hQT : Q ≤ T) {p : ℝ} (hp : 1/2 < p) (hp₁ : p < 1)
    (hpur : p ≤ allLinksZ S β (2*Q) / (allLinksZ S β Q)^2) :
    excZ (physExcitationEnergy S hβ E) (T : ℝ) (physZeroIdx S hβ E) ≤
      (purityExcitedCap p) ^ ((T : ℝ) / (Q : ℝ)) := by
  obtain ⟨h0, h1, heq⟩ := purityExcitedCap_spec hp hp₁
  exact allLinksZ_purity_controls_excZ_rpow S hp0 hβ E hQ hQT h0 h1 (heq.trans_le hpur)

private theorem first_two_rate_pows_le_excZ (S : SpatialSlice) {β : ℝ}
    (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) (Q : ℕ) [NeZero Q]
    (hQ : 2 ≤ Q) (h2 : 0 < physEigenval S hβ 2) :
    (physEigenval S hβ 1 / E.r0)^Q + (physEigenval S hβ 2 / E.r0)^Q ≤
      excZ (physExcitationEnergy S hβ E) (Q : ℝ) (physZeroIdx S hβ E) := by
  classical
  let j₀ := physZeroIdx S hβ E
  let j₁ : physPosIdx S hβ := ⟨1, h2.trans_le ((physTransferOpL2_spectral S hβ).2.2.1 (by decide))⟩
  let j₂ : physPosIdx S hβ := ⟨2, h2⟩
  let x := fun j : physPosIdx S hβ =>
    if j = j₀ then 0 else Real.exp (-((Q : ℝ) * physExcitationEnergy S hβ E j))
  have hx (j : physPosIdx S hβ) : 0 ≤ x j := by
    dsimp only [x]
    split <;> positivity
  have hSum : Summable x := by
    refine (physZth_eq_normalized_seamGauge S hβ E Q hQ).1.of_nonneg_of_le hx ?_
    intro j
    dsimp only [x]
    split <;> [positivity; exact le_rfl]
  have hTerm (j : physPosIdx S hβ) (hj : j ≠ j₀) :
      x j = (physEigenval S hβ j.val / E.r0)^Q := by
    simp only [x, if_neg hj, physExcitationEnergy]
    have hExp : -((Q : ℝ) * -Real.log (physEigenval S hβ j.val / E.r0)) =
        (Q : ℝ) * Real.log (physEigenval S hβ j.val / E.r0) := by ring
    rw [hExp, mul_comm, Real.exp_mul, Real.exp_log (div_pos j.2 E.r0_pos), Real.rpow_natCast]
  have h10 : j₁ ≠ j₀ := fun h => (by decide : (1 : ℕ) ≠ 0) (congrArg Subtype.val h)
  have h20 : j₂ ≠ j₀ := fun h => (by decide : (2 : ℕ) ≠ 0) (congrArg Subtype.val h)
  have h12 : j₁ ≠ j₂ := fun h => (by decide : (1 : ℕ) ≠ 2) (congrArg Subtype.val h)
  have h := hSum.sum_le_tsum ({j₁,j₂} : Finset (physPosIdx S hβ)) (fun j _ => hx j)
  rw [Finset.sum_pair h12, hTerm j₁ h10, hTerm j₂ h20] at h
  exact h

/-- Bare purity caps the second excited rate after charging the excited
trace for a known lower bound on the leading rate. -/
theorem second_ratio_le_of_observed_purity_and_first_lower (S : SpatialSlice)
    (hp0 : Function.Injective S.p0) {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) {Q : ℕ} [NeZero Q] [NeZero (2*Q)]
    (hQ : 2 ≤ Q) {p L c : ℝ} (hp : 1/2 < p) (hp1 : p < 1)
    (hL : 0 ≤ L) (hc : 0 ≤ c)
    (hFirst : L ≤ physEigenval S hβ 1 / E.r0)
    (hpur : p ≤ allLinksZ S β (2*Q) / (allLinksZ S β Q)^2)
    (hBudget : purityExcitedCap p ≤ L^Q + c^Q) :
    physEigenval S hβ 2 / E.r0 ≤ c := by
  rcases ((physTransferOpL2_spectral S hβ).1 2).eq_or_lt with hzero | hpos
  · simpa only [← hzero, zero_div] using hc
  · have hExc := allLinksZ_excZ_rpow_le_of_observed_purity S hp0 hβ E hQ
      (T := Q) le_rfl hp hp1 hpur
    rw [div_self (by exact_mod_cast (show Q ≠ 0 by omega) : (Q : ℝ) ≠ 0),
      Real.rpow_one] at hExc
    have hTwo := (first_two_rate_pows_le_excZ S hβ E Q hQ hpos).trans
      (hExc.trans hBudget)
    have hFirstPow := pow_le_pow_left₀ hL hFirst Q
    apply (pow_le_pow_iff_left₀ (div_nonneg hpos.le E.r0_pos.le) hc (by omega : Q ≠ 0)).mp
    linarith only [hTwo, hFirstPow]

#print axioms second_ratio_le_of_observed_purity_and_first_lower

/-- A β-independent multiple of the square of one plus log β covers the
only logarithmic mark coefficient in the chessboard estimate. -/
def chessboardLogEnvelopeConstant : ℝ := (36 + 2*C_chess^2)^2 + 4*C_chess^2

theorem chessboardThermalLogCoefficient_le_envelope {β : ℝ} (hβ : 1 ≤ β) :
    chessboardThermalLogCoefficient β ≤ chessboardLogEnvelopeConstant * (1+Real.log β)^2 := by
  have hl := Real.log_nonneg hβ
  have hβ₀ := zero_lt_one.trans_le hβ
  have h1 : 1 ≤ β^2 := by nlinarith only [sq_nonneg (β-1), hβ]
  have hdiv : 2*C_chess^2/β^2 ≤ 2*C_chess^2 := div_le_self (by positivity) h1
  have hl1 : 1 ≤ (1+Real.log β)^2 := by nlinarith [sq_nonneg (Real.log β)]
  have hcap : 36*Real.log β + 2*C_chess^2/β^2 ≤ (36+2*C_chess^2)*(1+Real.log β) := by
    nlinarith only [hdiv, sq_nonneg C_chess, mul_nonneg (sq_nonneg C_chess) hl]
  have hsq := pow_le_pow_left₀ (show 0 ≤ 36*Real.log β + 2*C_chess^2/β^2 by positivity) hcap 2
  have htail := (div_le_self (show 0 ≤ 4*C_chess^2 by positivity) hβ).trans
    (le_mul_of_one_le_right (show 0 ≤ 4*C_chess^2 by positivity) hl1)
  unfold chessboardThermalLogCoefficient chessboardLogEnvelopeConstant
  calc
    _ ≤ ((36+2*C_chess^2)*(1+Real.log β))^2 + 4*C_chess^2*(1+Real.log β)^2 := add_le_add hsq htail
    _ = _ := by ring

section Native

variable {n : ℕ} [NeZero (2*n)] [NeZero (2*(2*n))] {β : ℝ}
local notation "S" => spatialTorus3D (2*(2*n))

/-- A measured purity on a shorter Wilson rectangle controls the later
native thermal excess, with an amplified exponent. -/
theorem nativePlaquetteThermalExcess_le_reference_purity
    (hβ : 1 < β) (E : PrincipalEigenpair S β) (p : (spatialTorus3D (2*(2*n))).Plaq)
    {Q R u v : ℕ} [NeZero Q] [NeZero (2*Q)] [NeZero R]
    (hQ : 2 ≤ Q) (hQR : Q ≤ R-2) (hu : 1 ≤ u) (hmid : 2*u+v ≤ R)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (hpur : twoLevelPurity q ≤ allLinksZ S β (2*Q) / (allLinksZ S β Q)^2) :
    nativePlaquetteThermalExcess (zero_le_one.trans hβ.le) E p hu hmid ≤
      ((v : ℝ) / ((u : ℝ)+1)) * chessboardThermalLogCoefficient β *
        q ^ (((R-2 : ℕ) : ℝ) / (Q : ℝ)) := by
  let hβ₀ : 0 ≤ β := zero_le_one.trans hβ.le
  letI : NeZero (R-2) := ⟨by omega⟩
  have h := allLinksZ_purity_controls_excZ_rpow S (spatialTorus3D_p0_injective _) hβ₀ E
    hQ hQR hq hq₁ hpur
  exact (nativePlaquetteThermalExcess_le_logCoefficient_prev_excZ hβ E p (by omega) hu hmid).trans
    (mul_le_mul_of_nonneg_left h (mul_nonneg (by positivity)
      (chessboardThermalLogCoefficient_nonneg (zero_lt_one.trans hβ))))

/-- The fixed purity threshold 5/9 at the reference period pays the whole
logarithmic mark coefficient after the indicated log-log period gap. -/
theorem nativePlaquetteThermalExcess_le_exp_of_reference_half
    (hβ : 1 < β) (E : PrincipalEigenpair S β) (p : (spatialTorus3D (2*(2*n))).Plaq)
    {Q R u v : ℕ} [NeZero Q] [NeZero (2*Q)] [NeZero R]
    (hQ : 2 ≤ Q) (hQR : Q ≤ R-2) (hu : 1 ≤ u) (hmid : 2*u+v ≤ R)
    (hpur : (5/9 : ℝ) ≤ allLinksZ S β (2*Q) / (allLinksZ S β Q)^2)
    (w : ℝ)
    (hclock : 2*Real.log (1+Real.log β) + w ≤
      (((R-2 : ℕ) : ℝ) / (Q : ℝ)) * Real.log 2) :
    nativePlaquetteThermalExcess (zero_le_one.trans hβ.le) E p hu hmid ≤
      ((v : ℝ) / ((u : ℝ)+1)) * chessboardLogEnvelopeConstant * Real.exp (-w) := by
  let r := (((R-2 : ℕ) : ℝ) / (Q : ℝ))
  let a := (v : ℝ) / ((u : ℝ)+1)
  let C := chessboardLogEnvelopeConstant
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hC : 0 ≤ C := by dsimp only [C, chessboardLogEnvelopeConstant]; positivity
  have hln : 0 < 1+Real.log β := by linarith [Real.log_nonneg hβ.le]
  have hhalf : twoLevelPurity (1/2) = 5/9 := by norm_num [twoLevelPurity]
  have hnative := nativePlaquetteThermalExcess_le_reference_purity hβ E p
    hQ hQR hu hmid (show (0:ℝ) < 1/2 by norm_num) (by norm_num) (hhalf.trans_le hpur)
  have hquot : (1/2 : ℝ)^r = Real.exp (-(r*Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 1/2), one_div, Real.log_inv]
    congr 1
    ring
  have hpay : (1+Real.log β)^2 * (1/2 : ℝ)^r ≤ Real.exp (-w) := by
    rw [hquot, ← Real.exp_log hln, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change 2*Real.log (1+Real.log β) + -(r*Real.log 2) ≤ -w
    linarith only [hclock]
  change _ ≤ a*C*Real.exp (-w)
  calc
    _ ≤ a * chessboardThermalLogCoefficient β * (1/2 : ℝ)^r := hnative
    _ ≤ a * (C*(1+Real.log β)^2) * (1/2 : ℝ)^r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (chessboardThermalLogCoefficient_le_envelope hβ.le) ha) (by positivity)
    _ = (a*C)*((1+Real.log β)^2*(1/2 : ℝ)^r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpay (mul_nonneg ha hC)

/-- The unit-variance plaquette thermal error uses the same fixed reference
purity and log-log period separation. -/
theorem cylinderNormalizedPlaquette_thermal_le_exp_of_reference_half
    (hβ : 1 < β) (E : PrincipalEigenpair S β) (p : (spatialTorus3D (2*(2*n))).Plaq)
    {Q R t s u v : ℕ} [NeZero Q] [NeZero (2*Q)] [NeZero R]
    (hQ : 2 ≤ Q) (hQR : Q ≤ R-2) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (ht : u+v-1 ≤ t) (hmid : 2*t+s ≤ R) (hlegs : 2*u+v ≤ 2*t+s)
    (hpur : (5/9 : ℝ) ≤ allLinksZ S β (2*Q) / (allLinksZ S β Q)^2)
    (w : ℝ)
    (hclock : 2*Real.log (1+Real.log β) + w ≤
      (((R-2 : ℕ) : ℝ) / (Q : ℝ)) * Real.log 2) :
    let hβ₀ := zero_le_one.trans hβ.le
    let f := cylinderVarianceNormalizedPlaquette S β R p
    let hf := cylinderVarianceNormalizedPlaquette_gauge (β := β) R p
    let Z := Zth (physExcitationEnergy S hβ₀ E) (R : ℝ)
    excitedPairContrast S hβ₀ E f hf R t s / Z ≤
      (256*(s : ℝ) / ((u : ℝ)+1)) * chessboardLogEnvelopeConstant * Real.exp (-w) := by
  dsimp only
  have hL : 2 ≤ 2*(2*n) := by have := NeZero.pos (2*n); omega
  have hcomp := cylinderNormalizedPlaquette_thermal_le_earlier_native_excess hL hβ.le E p
    hu hv ht hmid hlegs
  have hnat := nativePlaquetteThermalExcess_le_exp_of_reference_half hβ E p hQ hQR hu
    (hlegs.trans hmid) hpur w hclock
  have hv' : (v : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < v)).ne'
  exact hcomp.trans ((mul_le_mul_of_nonneg_left hnat (by positivity)).trans_eq (by field_simp [hv']))

end Native

#print axioms allLinksZ_purity_controls_excZ_rpow
#print axioms nativePlaquetteThermalExcess_le_reference_purity
#print axioms allLinksZ_excZ_rpow_le_of_observed_purity
#print axioms nativePlaquetteThermalExcess_le_exp_of_reference_half
#print axioms cylinderNormalizedPlaquette_thermal_le_exp_of_reference_half

end MathIR.YM.SU2WilsonPurityAmplification
