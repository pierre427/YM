import MathIR.YM.WilsonDoubledCubeCovarianceBound
import MathIR.YM.SU2FixedSlicePressureAndExcitedTraceBridge

/-! Surface-order estimates for the same-coupling polynomial Haar contrast.
The rectangular transfer trace cancels the principal eigenvalue at each cut. -/

open MathIR.YM.SU2WilsonBoxPurity MathIR.YM.SU2WilsonRectangularAllLinks
open MathIR.YM.SU2PhysicalTransferEigenbasis MathIR.YM.BridgeTwoMarkedThermalToVacuum
open MathIR.YM.SU2FixedSlicePressureAndExcitedTrace
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.WilsonDoubledCubeCovarianceBound MathIR.YM.WilsonCubeDefectResponse

namespace MathIR.YM.WilsonCubeMomentSurface
noncomputable section

/-- The explicit fixed-slice Doeblin ceiling for the excited trace. -/
def traceBudget (R : ℕ) (x : ℝ) : ℝ :=
  (1-Real.exp (-x))^(R-2) * (Real.exp x-1)

theorem rectangular_cut {R X Y Z : ℕ} (hr : 2 ≤ R) (hx : 2 ≤ X)
    (hy : 2 ≤ Y) (hz : 2 ≤ Z) {β : ℝ} (hb : 0 ≤ β) :
    2*Real.log (boxWilsonZ R X Y Z hr hx hy hz β) -
      Real.log (boxWilsonZ X Y Z (2*R) hx hy hz (by omega) β) ≤
      2 * min (24*β*X*Y*Z) (Real.log (1+traceBudget R (24*β*X*Y*Z))) := by
  letI : NeZero R := ⟨by omega⟩
  letI : NeZero X := ⟨by omega⟩
  letI : NeZero Y := ⟨by omega⟩
  letI : NeZero Z := ⟨by omega⟩
  letI : NeZero (2*R) := ⟨by omega⟩
  let S := spatialTorusRect3D X Y Z
  let V := canonicalPrincipalEigenpair S β
  have h2 : 2 ≤ 2*R := by omega
  have hR := physZth_eq_normalized_seamGauge S hb V R hr
  have hD := physZth_eq_normalized_seamGauge S hb V (2*R) h2
  have hc : sliceVolumeCouplingExponent S β = 24*β*X*Y*Z := by
    change 4*β*((Fintype.card ((Fin X × Fin Y × Fin Z) × Fin 3):ℝ) +
      (Fintype.card ((Fin X × Fin Y × Fin Z) × Fin 3):ℝ)) = _
    simp
    ring
  have h := (normalized_seamGauge_sandwich S hb V R hr).2.trans
    (normalized_seamGauge_two_le_exp_volume S hb V).2
  rw [← hR.2.1, hc] at h
  have hlog := Real.log_le_log (zero_lt_one.trans_le hR.2.2) h
  rw [Real.log_exp] at hlog
  have hd := (physExcZ_le_explicit_volume_coupling S hb V R hr).2
  rw [← hR.2.1, hc] at hd
  have htrace : Zth (physExcitationEnergy S hb V) R ≤ 1+traceBudget R (24*β*X*Y*Z) := by
    unfold traceBudget
    linarith only [hd]
  have hmin := le_min hlog (Real.log_le_log (zero_lt_one.trans_le hR.2.2) htrace)
  rw [← boxWilsonZ_cycle h2 hx hy hz, boxWilsonZ_eq_physicalTrace hr hx hy hz hb V,
    boxWilsonZ_eq_physicalTrace h2 hx hy hz hb V,
    Real.log_mul (zero_lt_one.trans_le hR.2.2).ne' (pow_pos V.r0_pos R).ne',
    Real.log_mul (zero_lt_one.trans_le hD.2.2).ne' (pow_pos V.r0_pos _).ne',
    Real.log_pow, Real.log_pow]
  have hnonneg := Real.log_nonneg hD.2.2
  push_cast at hnonneg ⊢
  linarith only [hmin, hnonneg]

/-- The cube deficit costs at most a constant times the spatial slice volume,
uniformly in the bare coupling after extracting its explicit linear factor. -/
theorem cubeDeficit_le_surface {L : ℕ} (h : 2 ≤ L) {β : ℝ} (hb : 0 ≤ β) :
    cubeDeficit L β ≤ 1536*β*(L:ℝ)^3 := by
  have h2 : 2 ≤ 2*L := by omega
  have cut {R X Y Z : ℕ} (hr : 2 ≤ R) (hx : 2 ≤ X) (hy : 2 ≤ Y) (hz : 2 ≤ Z) :=
    (rectangular_cut hr hx hy hz hb).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 2))
  have a := cut h h h h
  have b := cut h h h h2
  have c := cut h h h2 h2
  have d := cut h h2 h2 h2
  change 16*Real.log (partition (cube L) β) - Real.log (partition (cube (2*L)) β) ≤ _
  rw [partition, dif_pos (show ∀ i, 2 ≤ cube L i from fun _ => h),
    partition, dif_pos (show ∀ i, 2 ≤ cube (2*L) i from fun _ => h2)]
  simp only [cube] at *
  push_cast at b c d
  linarith only [a,b,c,d]

/-- On cubes the temporal contraction in the explicit trace estimate cannot
certify a small excited trace once its exponent exceeds twice the side. -/
theorem one_le_traceBudget {L : ℕ} (h : 2 ≤ L) {x : ℝ} (hx : 2*(L:ℝ) ≤ x) :
    1 ≤ traceBudget L x := by
  have hL : (2:ℝ) ≤ L := by exact_mod_cast h
  have hExp : 1 + 2*(L:ℝ) ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hx0 : 0 ≤ x := by linarith
  have he := (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx0))
  have hcount : ((L-2:ℕ):ℝ) ≤ L := by exact_mod_cast (Nat.sub_le L 2)
  have hhalf : ((L-2:ℕ):ℝ)*Real.exp (-x) ≤ 1/2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hstep := one_add_mul_le_pow (by linarith : -(2:ℝ) ≤ -Real.exp (-x)) (L-2)
  have hpow : 1/2 ≤ (1-Real.exp (-x))^(L-2) := by
    rw [sub_eq_add_neg]
    linarith only [hstep,hhalf]
  calc
    1 = (1/2:ℝ)*2 := by norm_num
    _ ≤ traceBudget L x := mul_le_mul hpow (by linarith) (by norm_num) (by linarith)

theorem cube_traceBudget_floor {L : ℕ} (h : 2 ≤ L) {β : ℝ} (hb : 1/24 ≤ β) :
    1 ≤ traceBudget L (24*β*(L:ℝ)^3) := by
  have hL : (2:ℝ) ≤ L := by exact_mod_cast h
  have hm : (1:ℝ) ≤ 24*β := by linarith
  have hh := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (L:ℝ)^3)
  apply one_le_traceBudget h
  nlinarith only [hh, mul_nonneg (by positivity : (0:ℝ) ≤ L) (show 0 ≤ (L:ℝ)^2-2 by nlinarith)]

#print axioms cube_traceBudget_floor

/-- A direct bound on the two Haar moments at the given coupling. It
contains no unknown integral on the right. -/
theorem haar_contrast_le_surface {L : ℕ} (h : 2 ≤ L) {β : ℝ} (hb : 0 ≤ β)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hs : 2*(β*(box L h).P) ≤ n) (hl : 2*(β*(box (2*L) (by omega)).P) ≤ m) :
    16*Real.log (haarBinomial L h β n) -
      Real.log (haarBinomial (2*L) (by omega) β m) ≤
      1536*β*(L:ℝ)^3 + momentError (2*L) (by omega) β m := by
  have H := signed_covariance_moment_lower h hb hn hm hs hl
  rw [← MathIR.YM.WilsonCubeCovarianceShells.cube_eq_classes] at H
  linarith only [H, cubeDeficit_le_surface h hb]

/-- The physical coupling and side determine a positive degree giving additive
log-partition error at most the inverse box volume. -/
def degree (L : ℕ) (h : 2 ≤ L) (β : ℝ) : ℕ :=
  1 + ⌈2*(β*(box L h).P) + 2*(β*(box L h).P)^2*(L:ℝ)^4⌉₊

private theorem degree_bounds {L : ℕ} (h : 2 ≤ L) {β : ℝ} (hb : 0 ≤ β) :
    0 < degree L h β ∧ 2*(β*(box L h).P) ≤ degree L h β ∧
    momentError L h β (degree L h β) ≤ 1/(L:ℝ)^4 := by
  let r : ℝ := β*(box L h).P
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hL : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hp : 0 < degree L h β := by unfold degree; omega
  have hdeg : 2*r + 2*r^2*(L:ℝ)^4 ≤ (degree L h β : ℝ) := by
    unfold degree
    push_cast
    linarith only [Nat.le_ceil (2*r + 2*r^2*(L:ℝ)^4)]
  refine ⟨hp, ?_, ?_⟩
  · change 2*r ≤ _
    linarith only [hdeg, mul_nonneg (by positivity : 0 ≤ 2*r^2) (pow_nonneg hL.le 4)]
  · apply (div_le_div_iff₀ (by exact_mod_cast hp : 0 < (degree L h β:ℝ)) (pow_pos hL 4)).2
    change 2*r^2*(L:ℝ)^4 ≤ 1*_
    linarith

/-- Signed polynomial Haar contrast evaluated at the determined degrees. -/
def momentContrast (L : ℕ) (h : 2 ≤ L) (β : ℝ) : ℝ :=
  16*Real.log (haarBinomial L h β (degree L h β)) -
    Real.log (haarBinomial (2*L) (by omega) β (degree (2*L) (by omega) β))

theorem momentContrast_error {L : ℕ} (h : 2 ≤ L) {β : ℝ} (hb : 0 ≤ β) :
    |momentContrast L h β - cubeDeficit L β| ≤ 16/(L:ℝ)^4 := by
  have a := degree_bounds h hb
  have h2 : 2 ≤ 2*L := by omega
  have b := degree_bounds h2 hb
  have lo := signed_covariance_moment_lower h hb a.1 b.1 a.2.1 b.2.1
  have hi := signed_covariance_moment_upper h hb a.1 b.1 a.2.1 b.2.1
  rw [← MathIR.YM.WilsonCubeCovarianceShells.cube_eq_classes] at lo hi
  have hvol : (L:ℝ)^4 ≤ ((2*L:ℕ):ℝ)^4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show L ≤ 2*L by omega)) _
  have hL : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have he := b.2.2.trans (one_div_le_one_div_of_le (pow_pos hL 4) hvol)
  unfold momentContrast
  rw [abs_le, show 16/(L:ℝ)^4 = 16*(1/(L:ℝ)^4) by ring]
  constructor <;> linarith only [lo,hi,a.2.2,he,one_div_pos.mpr (pow_pos hL 4)]

#print axioms momentContrast_error
#print axioms cubeDeficit_le_surface
#print axioms haar_contrast_le_surface
end
end MathIR.YM.WilsonCubeMomentSurface
