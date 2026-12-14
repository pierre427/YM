import Mathlib.Analysis.MeanInequalities
import NovemberBridge.WilsonNativePlaquetteShorterThermal

/-!
# Short-to-long Wilson pressure on a matched spatial slice

The normalized trace is logarithmically convex in its time period. This
bounds the pressure difference by a single earlier-period trace on the
same physical transfer. The one-slice purity test then eliminates the
ground-state eigenvalue from the required quantitative input.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonMeshFirstThermalPressure

open Filter Topology
open ReflectedSlabTransferTrace WilsonMarkedShorterPeriod WilsonThermalTransitionWindow
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2PeriodicGlueballVacuumWindow
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.BridgeTwoMarkedThermalToVacuum

variable (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
local notation "S" => NovSpatialTorus l
local notation "Z" => normPartition l hβ

theorem normEig_pos (i : physPosIdx S hβ) : 0 < normEig l hβ i :=
  div_pos i.2 (physEigenval_zero_pos l hβ)

theorem normEig_le_one (i : physPosIdx S hβ) : normEig l hβ i ≤ 1 := by
  apply (div_le_one (physEigenval_zero_pos l hβ)).mpr
  exact (physTransferOpL2_spectral S hβ).2.2.1 (Nat.zero_le i.1)

theorem normPartition_eq_normalizedCylinder (R : ℕ) [NeZero R] (hR : 2 ≤ R) :
    Z R = full4DPeriodicWilsonPartition S β R /
      (canonicalPrincipalEigenpair S β).r0^R := by
  let V := canonicalPrincipalEigenpair S β
  have heq : Z R = Zth (physExcitationEnergy S hβ V) (R : ℝ) := by
    unfold normPartition Zth
    apply tsum_congr
    intro i
    rw [← transferValue_pow, transferValue_eq_ratio, normEig, (physEigenval_zero_eq_r0 _ hβ _).1]
  rw [heq, (physZth_eq_normalized_seamGauge S hβ V R hR).2.1,
    full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral]

theorem summable_normEig_pow {R : ℕ} (hR : 2 ≤ R) :
    Summable (fun i => normEig l hβ i ^ R) := by
  have h := ((physTransferOpL2_spectral S hβ).2.2.2.2.2.1.div_const
    (physEigenval S hβ 0 ^ 2)).congr (fun i => (div_pow _ _ _).symm)
  exact h.of_nonneg_of_le (fun i => pow_nonneg (normEig_pos l hβ i).le _) fun i =>
    pow_le_pow_of_le_one (normEig_pos l hβ i).le (normEig_le_one l hβ i) hR

theorem one_le_normPartition_at {R : ℕ} (hR : 2 ≤ R) : 1 ≤ Z R := by
  have h := (summable_normEig_pow l hβ hR).le_tsum (topIdx l hβ)
    (fun i _ => pow_nonneg (normEig_pos l hβ i).le _)
  change normEig l hβ (topIdx l hβ)^R ≤ Z R at h
  have h1 : normEig l hβ (topIdx l hβ) = 1 := div_self (physEigenval_zero_pos l hβ).ne'
  rwa [h1, one_pow] at h

theorem normPartition_antitone {R T : ℕ} (hR : 2 ≤ R) (hRT : R ≤ T) :
    Z T ≤ Z R := by
  exact (summable_normEig_pow l hβ (hR.trans hRT)).tsum_le_tsum
    (fun i => pow_le_pow_of_le_one (normEig_pos l hβ i).le (normEig_le_one l hβ i) hRT)
    (summable_normEig_pow l hβ hR)

/-- Exact log-convexity of the normalized physical partition in the time
period at fixed spatial geometry and bare coupling. -/
theorem normPartition_le_weighted_geometric {r R T : ℕ}
    (hr : 2 ≤ r) (hR : 2 ≤ R) (hT : 2 ≤ T) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1) (hperiod : (r : ℝ)*u + (T : ℝ)*v = R) :
    Z R ≤ (Z r)^u * (Z T)^v := by
  let A := Z r
  let B := Z T
  let P := A^u * B^v
  have hA : 0 < A := zero_lt_one.trans_le (one_le_normPartition_at l hβ hr)
  have hB : 0 < B := zero_lt_one.trans_le (one_le_normPartition_at l hβ hT)
  have hP : 0 < P := mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)
  let x (i : physPosIdx S hβ) := normEig l hβ i^r / A
  let y (i : physPosIdx S hβ) := normEig l hβ i^T / B
  have hx : Summable x := (summable_normEig_pow l hβ hr).div_const A
  have hy : Summable y := (summable_normEig_pow l hβ hT).div_const B
  have hxt : (∑' i, x i) = 1 := by
    unfold x
    rw [tsum_div_const]
    exact div_self hA.ne'
  have hyt : (∑' i, y i) = 1 := by
    unfold y
    rw [tsum_div_const]
    exact div_self hB.ne'
  have heq (i : physPosIdx S hβ) :
      x i^u * y i^v = normEig l hβ i^R / P := by
    dsimp [x,y,P]
    have hρ := normEig_pos l hβ i
    rw [Real.div_rpow (pow_nonneg hρ.le _) hA.le, Real.div_rpow (pow_nonneg hρ.le _) hB.le,
      ← mul_div_mul_comm, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hρ.le, ← Real.rpow_mul hρ.le, ← Real.rpow_add hρ,
      hperiod, Real.rpow_natCast]
  have hterm (i : physPosIdx S hβ) : normEig l hβ i^R/P ≤ u*x i + v*y i := by
    rw [← heq i]
    exact Real.geom_mean_le_arith_mean2_weighted hu hv
      (div_nonneg (pow_nonneg (normEig_pos l hβ i).le _) hA.le)
      (div_nonneg (pow_nonneg (normEig_pos l hβ i).le _) hB.le) huv
  have hs := ((summable_normEig_pow l hβ hR).div_const P).tsum_le_tsum hterm
    ((hx.mul_left u).add (hy.mul_left v))
  rw [tsum_div_const, (hx.mul_left u).tsum_add (hy.mul_left v), tsum_mul_left,
    tsum_mul_left, hxt, hyt, mul_one, mul_one, huv] at hs
  exact (div_le_one hP).mp hs

/-- The short-to-long Wilson pressure is at most the corresponding chord
from the earlier time period `r`. This is a relative trace inequality. -/
theorem normPartition_ratio_le_earlier_chord {r R T : ℕ}
    (hr : 2 ≤ r) (hrR : r ≤ R) (hRT : R ≤ T) (hrT : r < T) :
    Z R / Z T ≤ (Z r / Z T) ^ (((T : ℝ) - R) / ((T : ℝ) - r)) := by
  let u : ℝ := ((T : ℝ) - R) / ((T : ℝ) - r)
  have ht : 0 < (T : ℝ) - r := sub_pos.mpr (by exact_mod_cast hrT)
  have huv : u + (1-u) = 1 := by ring
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hRT)) ht.le
  have hv : 0 ≤ 1-u := sub_nonneg.mpr ((div_le_one ht).mpr (by
    have h : (r : ℝ) ≤ R := by exact_mod_cast hrR
    linarith))
  have hperiod : (r : ℝ)*u + (T : ℝ)*(1-u) = R := by
    dsimp [u]
    field_simp [ht.ne']
    ring
  have hT : 2 ≤ T := hr.trans hrT.le
  have hB : 0 < Z T := zero_lt_one.trans_le (one_le_normPartition_at l hβ hT)
  have hA : 0 < Z r := zero_lt_one.trans_le (one_le_normPartition_at l hβ hr)
  have h := normPartition_le_weighted_geometric l hβ hr (hr.trans hrR) hT hu hv huv hperiod
  apply (div_le_iff₀ hB).mpr
  refine h.trans_eq ?_
  change Z r^u * Z T^(1-u) = (Z r/Z T)^u * Z T
  rw [Real.rpow_sub hB, Real.rpow_one, Real.div_rpow hA.le hB.le]
  ring

/-- Bare rectangular Wilson purity at periods `r` and `2r`, on the same
spatial slice and at the same bare coupling. -/
def cylinderPurity (r : ℕ+) : ℝ :=
  letI : NeZero r.val := ⟨r.ne_zero⟩
  letI : NeZero (2 * r.val) := ⟨Nat.mul_ne_zero (by decide) r.ne_zero⟩
  full4DPeriodicWilsonPartition S β (2*r.val) / (full4DPeriodicWilsonPartition S β r.val)^2

theorem cylinderPurity_eq_normPartition (r : ℕ+) (hr : 2 ≤ r.val) :
    cylinderPurity l (β := β) r = Z (2*r.val)/(Z r.val)^2 := by
  let V := canonicalPrincipalEigenpair S β
  letI : NeZero r.val := ⟨r.ne_zero⟩
  letI : NeZero (2*r.val) := ⟨by omega⟩
  unfold cylinderPurity
  rw [normPartition_eq_normalizedCylinder l hβ _ (by omega),
    normPartition_eq_normalizedCylinder l hβ _ hr]
  have hpow : V.r0^(2*r.val) = (V.r0^r.val)^2 := by
    rw [Nat.mul_comm, pow_mul]
  change _ = full4DPeriodicWilsonPartition S β (2*r.val) / V.r0^(2*r.val) /
    (full4DPeriodicWilsonPartition S β r.val / V.r0^r.val)^2
  rw [hpow, div_pow]
  field_simp [V.r0_pos.ne', (full4DPeriodicWilsonPartition_pos S β r.val).ne']

/-- A lower bound for actual cylinder purity bounds the complete normalized
trace at the reference period, with no premise on the transfer gap. -/
theorem normPartition_le_invCylinderPurity (r : ℕ+) (hr : 2 ≤ r.val) :
    Z r.val ≤ (cylinderPurity l (β := β) r)⁻¹ := by
  have hZpos : 0 < Z r.val := zero_lt_one.trans_le (one_le_normPartition_at l hβ hr)
  have hZ₂ : 0 < Z (2*r.val) := zero_lt_one.trans_le (one_le_normPartition_at l hβ (by omega))
  rw [cylinderPurity_eq_normPartition l hβ r hr]
  apply (le_inv_comm₀ hZpos (div_pos hZ₂ (sq_pos_of_pos hZpos))).mpr
  apply (div_le_iff₀ (sq_pos_of_pos hZpos)).mpr
  calc
    _ ≤ Z r.val := normPartition_antitone l hβ hr (by omega)
    _ = (Z r.val)⁻¹ * (Z r.val)^2 := by field_simp [hZpos.ne']

open WilsonNativePlaquetteShorterThermal (highIncoming_pressure_le_exp)

/-- The high incoming term for a shortened native plaquette cycle is
suppressed whenever one earlier bare purity pressure grows at a lesser
physical rate than the spectral cutoff. This compares actual cylinders
without an unknown ground-state normalization in the purity hypothesis. -/
theorem highIncoming_le_exp_of_cylinderPurity
    (r : ℕ+) {R T : ℕ} (hr : 2 ≤ r.val) (hrR : r.val ≤ R) (hRT : R ≤ T) (hrT : r.val < T)
    (a E γ : ℝ)
    (hpur : Real.exp (-γ * (a * ((T : ℝ) - r.val))) ≤ cylinderPurity l (β := β) r) :
    Real.exp (-E * (a * ((T : ℝ) - R))) * (Z R / Z T) ≤
      Real.exp (-(E - γ) * (a * ((T : ℝ) - R))) := by
  apply highIncoming_pressure_le_exp
  let u : ℝ := ((T : ℝ) - R) / ((T : ℝ) - r.val)
  have ht : 0 < (T : ℝ) - r.val := sub_pos.mpr (by exact_mod_cast hrT)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hRT)) ht.le
  have hZr : 0 ≤ Z r.val := zero_le_one.trans (one_le_normPartition_at l hβ hr)
  have hZT : 1 ≤ Z T := one_le_normPartition_at l hβ (hr.trans hrT.le)
  have hp := normPartition_le_invCylinderPurity l hβ r hr
  have hpinv : (cylinderPurity l (β := β) r)⁻¹ ≤ Real.exp (γ * (a * ((T : ℝ) - r.val))) := by
    have h := (inv_le_inv₀ ((Real.exp_pos _).trans_le hpur) (Real.exp_pos _)).mpr hpur
    rw [← Real.exp_neg, neg_mul, neg_neg] at h
    exact h
  have hrel : Z r.val / Z T ≤ Real.exp (γ * (a * ((T : ℝ) - r.val))) :=
    (div_le_self hZr hZT).trans (hp.trans hpinv)
  refine (normPartition_ratio_le_earlier_chord l hβ hr hrR hRT hrT).trans ?_
  calc
    _ ≤ (Real.exp (γ * (a * ((T : ℝ) - r.val))))^u :=
      Real.rpow_le_rpow (div_nonneg hZr (zero_le_one.trans hZT)) hrel hu
    _ = _ := by
      rw [← Real.exp_mul]
      congr 1
      dsimp [u]
      field_simp [ht.ne']


/-- An explicit admissible shortening. The original longer period and
outgoing separation remain fixed. At least half of the physical period
is removed from the incoming arm. -/
theorem halfPeriod_shortening_window (L d r : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hd : 2 * (d+2) ≤ L) (hr : 2 ≤ r) (hrL : 2*r ≤ L) :
    let R := L/2
    let p := R-d
    let m := L-R
    2 ≤ p ∧ L-d = p+m ∧ r ≤ R ∧ r < L ∧
      a*(L : ℝ)/2 ≤ a*(m : ℝ) := by
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  have h : L ≤ 2*(L-L/2) := by omega
  have hc : (L : ℝ) ≤ 2*((L-L/2 : ℕ) : ℝ) := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_left hc ha]

/-- Use the bare-purity estimate directly in the native finite plaquette
budget. The low marked block remains on the original period. -/
theorem nativePlaquette_thermal_le_low_add_exp_of_cylinderPurity
    (hl : 3 ≤ l.val) (x : (NovSpatialTorus l).Site) (r : ℕ+) {p d m : ℕ}
    (hp : 2 ≤ p) (hlen : l.val-d = p+m) (hr : 2 ≤ r.val)
    (hrR : r.val ≤ p+d) (hrL : r.val < l.val)
    (a E γ : ℝ)
    (hpur : Real.exp (-γ * (a * ((l.val : ℝ) - r.val))) ≤ cylinderPurity l (β := β) r) :
    let f := spatialPlaqMark l x
    let F := singleSliceToSlabMark f
    let D := unitCapSpecData l hβ F (singleSliceToSlabMark_gaugeInvariant f
      (spatialPlaqMark_gaugeInvariant l x))
    D.bss (l.val-d) d / Z l.val ≤
      lowIncoming D (l.val-d) d (Real.exp (-(a*E))) / Z l.val +
        Real.exp (-(E-γ) * (a * (m : ℝ))) := by
  dsimp only
  have hR : p + d ≤ l.val := by omega
  have hexact : ((l.val : ℝ) - ((p+d : ℕ) : ℝ)) = m := by
    have hcast : ((p+d : ℕ) : ℝ) + (m : ℝ) = l.val := by
      exact_mod_cast (show p+d+m = l.val by omega)
    linarith
  have h := highIncoming_le_exp_of_cylinderPurity l hβ r hr hrR hR hrL a E γ hpur
  rw [hexact] at h
  exact (WilsonNativePlaquetteShorterThermal.nativePlaquette_thermal_le_low_add_shortPartition
    l hβ hl x hp hlen a E).trans (add_le_add le_rfl h)

/-- Period-outer, mesh-inner quantifiers for the high incoming pressure
term. The geometry and earlier bare purity need only hold eventually in
mesh at each sufficiently large physical period. -/
theorem highIncoming_small_meshFirst
    (side r : ℕ → ℕ → ℕ+) (R : ℕ → ℕ → ℕ)
    (coupling mesh : ℕ → ℕ → ℝ) (hc : ∀ t n, 0 ≤ coupling t n)
    {E γ : ℝ} (hE : γ < E)
    (hgeom : ∀ᶠ t in atTop, ∀ᶠ n in atTop,
      2 ≤ (r t n).val ∧ (r t n).val ≤ R t n ∧ R t n ≤ (side t n).val ∧
        (r t n).val < (side t n).val)
    (hpur : ∀ᶠ t in atTop, ∀ᶠ n in atTop,
      Real.exp (-γ * (mesh t n * ((side t n).val - (r t n).val : ℝ))) ≤
        cylinderPurity (side t n) (β := coupling t n) (r t n))
    (htime : ∀ b : ℝ, ∀ᶠ t in atTop, ∀ᶠ n in atTop,
      b ≤ mesh t n * ((side t n).val - R t n : ℝ)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ t in atTop, ∀ᶠ n in atTop,
      Real.exp (-E * (mesh t n * ((side t n).val - R t n : ℝ))) *
        (normPartition (side t n) (hc t n) (R t n) /
          normPartition (side t n) (hc t n) (side t n).val) < δ := by
  intro δ hδ
  let b := (-Real.log δ + 1) / (E-γ)
  have hneg : 0 < E-γ := sub_pos.mpr hE
  have hb : Real.exp (-(E-γ)*b) < δ := by
    rw [← Real.exp_log hδ, Real.exp_lt_exp]
    dsimp only [b]
    rw [neg_mul, mul_comm (E-γ), div_mul_cancel₀ _ hneg.ne']
    linarith
  filter_upwards [hgeom, hpur, htime b] with t hgt hpt htt
  filter_upwards [hgt, hpt, htt] with n hgn hpn htn
  have high := highIncoming_le_exp_of_cylinderPurity (side t n) (hc t n)
    (r t n) hgn.1 hgn.2.1 hgn.2.2.1 hgn.2.2.2 (mesh t n) E γ hpn
  refine high.trans_lt ((Real.exp_le_exp.mpr ?_).trans_lt hb)
  exact mul_le_mul_of_nonpos_left htn (neg_nonpos.mpr hneg.le)

/-- Increasing the physical energy cutoff increases the exact low
incoming marked charge. Sending the cutoff upward is therefore a separate
low-energy assumption, even when that choice suppresses the high arm. -/
theorem lowIncoming_mono_cutoff
    {ι : Type*} [DecidableEq ι] (D : SpectralPairData ι) {p : ℕ} (hp : 2 ≤ p) (d : ℕ)
    {a E₁ E₂ : ℝ} (ha : 0 ≤ a) (hE : E₁ ≤ E₂) :
    lowIncoming D p d (Real.exp (-(a*E₁))) ≤
      lowIncoming D p d (Real.exp (-(a*E₂))) := by
  let row (i : ι) := D.ρ i^p * D.exRow d i
  have hrow (i : ι) : 0 ≤ row i := mul_nonneg (D.pow_nonneg' i _) (D.exRow_nonneg d i)
  have hs : Summable row := ((D.summable_pow hp).mul_right D.B).of_nonneg_of_le hrow
    (fun i => mul_le_mul_of_nonneg_left (D.exRow_le d i) (D.pow_nonneg' i _))
  have hs' (c : ℝ) : Summable (fun i => if i = D.i₀ then 0 else if c < D.ρ i then row i else 0) :=
    hs.of_nonneg_of_le
      (fun i => by split_ifs <;> simp [hrow])
      (fun i => by split_ifs <;> simp [hrow])
  have hcap : Real.exp (-(a*E₂)) ≤ Real.exp (-(a*E₁)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hE ha))
  exact (hs' _).tsum_le_tsum (fun i => by
    by_cases hi : i = D.i₀
    · simp [hi]
    by_cases hx : Real.exp (-(a*E₁)) < D.ρ i
    · simp [hi, hx, lt_of_le_of_lt hcap hx]
    · simp only [if_neg hi, if_neg hx]
      split_ifs
      · exact hrow i
      · exact le_rfl) (hs' _)

end NovemberBridge.WilsonMeshFirstThermalPressure

#print axioms NovemberBridge.WilsonMeshFirstThermalPressure.normPartition_ratio_le_earlier_chord

#print axioms NovemberBridge.WilsonMeshFirstThermalPressure.highIncoming_le_exp_of_cylinderPurity

#print axioms NovemberBridge.WilsonMeshFirstThermalPressure.highIncoming_small_meshFirst
#print axioms NovemberBridge.WilsonMeshFirstThermalPressure.lowIncoming_mono_cutoff

#print axioms NovemberBridge.WilsonMeshFirstThermalPressure.nativePlaquette_thermal_le_low_add_exp_of_cylinderPurity
