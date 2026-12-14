import MathIR.YM.SU2PeriodicPlaquetteConcentration
import MathIR.YM.SU2PeriodicPressureErrorBridge

/-! Pointwise mean-action contrasts on the original periodic Wilson cylinders,
from a two-period pressure estimate and curvature on the shorter cylinder. -/

open MeasureTheory Set Filter
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PeriodicCylinderClusterLift
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson
open MathIR.YM.SU2ProductHaarWilsonAreaLaw
open MathIR.YM.SU2PeriodicTemporalWindingClusterTrace
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.SU2PeriodicAllLinksHaarBridge
open MathIR.YM.SU2PeriodicPlaquetteConcentration
open MathIR.YM.SU2PeriodicKPInstantiation
open MathIR.YM.SU2PeriodicPressureError

namespace MathIR.YM.SU2WilsonPeriodDefectSecants

noncomputable section

private theorem abs_derivative_sub_le_of_secants {f g : ℝ → ℝ} {f' g' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hfc : ConvexOn ℝ univ f) (hgc : ConvexOn ℝ univ g)
    {b h lower upper K : ℝ} (hh : 0 < h)
    (hl : f (b - h) - g (b - h) ∈ Icc lower upper)
    (hm : f b - g b ∈ Icc lower upper)
    (hr : f (b + h) - g (b + h) ∈ Icc lower upper)
    (hfl : |f' b - f' (b - h)| ≤ K * h) (hfr : |f' (b + h) - f' b| ≤ K * h) :
    |f' b - g' b| ≤ K * h + (upper - lower) / h := by
  have hx : b - h < b := by linarith
  have hy : b < b + h := by linarith
  have h₁ := hfc.le_slope_of_hasDerivAt (mem_univ (b - h)) (mem_univ b) hx (hf (b - h))
  have h₂ := hfc.slope_le_of_hasDerivAt (mem_univ b) (mem_univ (b + h)) hy (hf (b + h))
  have h₃ := hgc.slope_le_of_hasDerivAt (mem_univ (b - h)) (mem_univ b) hx (hg b)
  have h₄ := hgc.le_slope_of_hasDerivAt (mem_univ b) (mem_univ (b + h)) hy (hg b)
  rw [slope_def_field, show b - (b - h) = h by ring] at h₁ h₃
  rw [slope_def_field, show b + h - b = h by ring] at h₂ h₄
  have hleft : (f b - f (b - h)) / h ≤ (g b - g (b - h)) / h + (upper - lower) / h := by
    rw [← add_div, div_le_div_iff_of_pos_right hh]
    linarith [hm.2, hl.1]
  have hright : (g (b + h) - g b) / h ≤ (f (b + h) - f b) / h + (upper - lower) / h := by
    rw [← add_div, div_le_div_iff_of_pos_right hh]
    linarith [hm.2, hr.1]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hfr).2], by linarith [(abs_le.mp hfl).2]⟩

variable (L R T : ℕ) [NeZero L] [NeZero R] [NeZero T]

local notation "spatial" => spatialTorus3D L
local notation "plaquettes" => allPerPlaqs spatial R
local notation "baseHaar" => prodHaar (PerLink spatial R) su2HaarOnSU2

private theorem plaquette_count : (plaquettes).card = 6 * (R * L ^ 3) := by
  rw [allPerPlaqs_card spatial R (spatialTorus3D_p0_injective L),
    (torus3D_plaq_and_edge_counts L).2.2]
  ring

private theorem periodicFreeEnergyPerPlaq_eq :
    periodicFreeEnergyPerPlaq L R = wilsonFreeEnergy baseHaar plaquettes := by
  funext b
  unfold periodicFreeEnergyPerPlaq wilsonFreeEnergy
  rw [← wilsonZ_perLink_eq_full4DPeriodicWilsonPartition spatial R
    (spatialTorus3D_p0_injective L), plaquette_count L R, one_div_mul_eq_div]
  push_cast
  ring


private theorem weighted_expect_abs_le (b : ℝ) (F : (PerLink spatial R → SU2) → ℝ)
    (hF : Measurable F) {M : ℝ} (hM : ∀ U, |F U| ≤ M) :
    |wilsonExpect baseHaar b plaquettes F| ≤ M := by
  let W := wilsonWeight b plaquettes
  have hZ := wilsonZ_pos baseHaar b plaquettes
  have hint : Integrable (fun U => F U * W U) baseHaar := by
    refine Integrable.of_bound (hF.mul (measurable_wilsonWeight b plaquettes)).aestronglyMeasurable
      (M * Real.exp (|b| * ((plaquettes).card : ℝ))) (Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonWeight_pos b plaquettes U)]
    exact mul_le_mul (hM U) (wilsonWeight_pos_and_bounded b plaquettes U).2
      (wilsonWeight_pos b plaquettes U).le ((abs_nonneg _).trans (hM U))
  have hb : |∫ U, F U * W U ∂baseHaar| ≤ M * wilsonZ baseHaar b plaquettes := by
    refine (abs_integral_le_integral_abs).trans ?_
    change _ ≤ M * ∫ U, W U ∂baseHaar
    rw [← integral_const_mul]
    exact integral_mono hint.abs ((integrable_wilsonWeight baseHaar b plaquettes).const_mul M)
      fun U => by
        rw [abs_mul, abs_of_pos (wilsonWeight_pos b plaquettes U)]
        exact mul_le_mul_of_nonneg_right (hM U) (wilsonWeight_pos b plaquettes U).le
  rw [wilsonExpect, abs_mul, abs_of_pos (inv_pos.mpr hZ)]
  calc
    _ ≤ (wilsonZ baseHaar b plaquettes)⁻¹ * (M * wilsonZ baseHaar b plaquettes) :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hZ.le)
    _ = M := by field_simp

private def curvature (b : ℝ) : ℝ :=
    (1 / ((plaquettes).card : ℝ)) * wilsonExpect baseHaar b plaquettes
      (fun U => (wilsonAction plaquettes U -
        wilsonExpect baseHaar b plaquettes (wilsonAction plaquettes)) ^ 2)

private theorem periodic_score_hasDerivAt (b : ℝ) :
    HasDerivAt (fun x => 1 - periodicMeanDefect L R x) (curvature L R b) b := by
  have heq (x : ℝ) : 1 - periodicMeanDefect L R x = avgPlaqExpect baseHaar x plaquettes := by
    apply HasDerivAt.unique (hasDerivAt_periodicFreeEnergyPerPlaq L R x)
    rw [periodicFreeEnergyPerPlaq_eq L R]
    exact hasDerivAt_wilsonFreeEnergy baseHaar plaquettes x
  simp_rw [heq]
  exact hasDerivAt_avgPlaqExpect baseHaar plaquettes b

private theorem curvature_nonneg (b : ℝ) : 0 ≤ curvature L R b :=
  mul_nonneg (by positivity) (wilsonExpect_action_variance_nonneg baseHaar b plaquettes)

private theorem curvature_le (b : ℝ) : curvature L R b ≤ 4 * ((plaquettes).card : ℝ) := by
  let A := wilsonAction plaquettes
  let m := wilsonExpect baseHaar b plaquettes A
  let N : ℝ := (plaquettes).card
  have hm : |m| ≤ N :=
    weighted_expect_abs_le L R b A (measurable_wilsonAction plaquettes) (abs_wilsonAction_le plaquettes)
  have hsq (U : PerLink spatial R → SU2) : |(A U - m)^2| ≤ 4 * N^2 := by
    have hs : |A U - m| ≤ 2 * N := (abs_sub _ _).trans
      (by linarith [abs_wilsonAction_le plaquettes U])
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (A U - m)]
    calc
      _ ≤ (2 * N)^2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
      _ = _ := by ring
  have hbound := weighted_expect_abs_le L R b (fun U => (A U - m)^2)
    (((measurable_wilsonAction plaquettes).sub measurable_const).pow_const 2) hsq
  have hN : 0 < N := by
    dsimp [N]
    rw [plaquette_count L R]
    exact_mod_cast Nat.mul_pos (by decide : 0 < 6)
      (Nat.mul_pos (NeZero.pos R) (Nat.pow_pos (NeZero.pos L)))
  change 1 / N * wilsonExpect baseHaar b plaquettes (fun U => (A U - m)^2) ≤ 4 * N
  rw [one_div_mul_eq_div]
  apply (div_le_iff₀ hN).mpr
  exact (le_abs_self _).trans (hbound.trans_eq (by ring))

private theorem periodicMeanDefect_hasDerivAt (b : ℝ) :
    HasDerivAt (periodicMeanDefect L R) (-curvature L R b) b := by
  simpa only [sub_sub_cancel] using
    (periodic_score_hasDerivAt L R b).const_sub (1 : ℝ)

/-- Continuity of the mean defect along the bare-coupling axis. -/
theorem periodicMeanDefect_continuous : Continuous (periodicMeanDefect L R) :=
  continuous_iff_continuousAt.mpr fun b => (periodicMeanDefect_hasDerivAt L R b).continuousAt

/-- The original cylinder's mean plaquette defect decreases with the common bare coupling. -/
theorem periodicMeanDefect_antitone : Antitone (periodicMeanDefect L R) := by
  have h := periodicMeanDefect_hasDerivAt L R
  apply antitone_of_deriv_nonpos (fun b => (h b).differentiableAt)
  intro b
  rw [(h b).deriv]
  exact neg_nonpos.mpr (curvature_nonneg L R b)

private theorem cylinder_plaquette_count_pos : (0 : ℝ) < 6 * ((R : ℝ) * (L : ℝ)^3) :=
  mul_pos (by norm_num)
    (mul_pos (Nat.cast_pos.mpr (NeZero.pos R)) (pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) _))

/-- The normalized mean defect is nonnegative on the original all-links law. -/
theorem periodicMeanDefect_nonneg (b : ℝ) : 0 ≤ periodicMeanDefect L R b := by
  unfold periodicMeanDefect
  apply div_nonneg _ (mul_pos (cylinder_plaquette_count_pos L R)
    (full4DPeriodicWilsonPartition_pos spatial b R)).le
  apply integral_nonneg
  intro p
  refine mul_nonneg (sub_nonneg.mpr ?_) (Real.exp_pos _).le
  rw [← wilsonAction_full4DToPerLink spatial R (spatialTorus3D_p0_injective L) p]
  have h := (le_abs_self _).trans (abs_wilsonAction_le plaquettes (full4DToPerLink spatial R p))
  rw [plaquette_count L R] at h
  push_cast at h
  exact h

/-- The upper end of the volume-uniform defect interval at weak coupling. -/
theorem periodicMeanDefect_le_uv {b : ℝ} (hb : 1 ≤ b) :
    periodicMeanDefect L R b ≤ uvPlaqDefectBound (2 / 3) b := by
  unfold periodicMeanDefect
  apply (div_le_iff₀ (mul_pos (cylinder_plaquette_count_pos L R)
    (full4DPeriodicWilsonPartition_pos spatial b R))).mpr
  exact (totalDefectIntegral_le L R hb).trans_eq (by ring)

theorem periodicFreeEnergyPerPlaq_convex :
    ConvexOn ℝ univ (periodicFreeEnergyPerPlaq L R) := by
  apply convexOn_univ_of_deriv2_nonneg
  · exact fun b => (hasDerivAt_periodicFreeEnergyPerPlaq L R b).differentiableAt
  · have heq : deriv (periodicFreeEnergyPerPlaq L R) =
        fun b => 1 - periodicMeanDefect L R b :=
      funext fun b => (hasDerivAt_periodicFreeEnergyPerPlaq L R b).deriv
    rw [heq]
    exact fun b => (periodic_score_hasDerivAt L R b).differentiableAt
  · intro b
    have heq : deriv (periodicFreeEnergyPerPlaq L R) =
        fun x => 1 - periodicMeanDefect L R x :=
      funext fun x => (hasDerivAt_periodicFreeEnergyPerPlaq L R x).deriv
    change 0 ≤ deriv (deriv (periodicFreeEnergyPerPlaq L R)) b
    rw [heq, (periodic_score_hasDerivAt L R b).deriv]
    exact curvature_nonneg L R b

private theorem periodic_score_lipschitz (x y : ℝ) :
    |(1 - periodicMeanDefect L R y) - (1 - periodicMeanDefect L R x)| ≤
      (4 * ((plaquettes).card : ℝ)) * |y - x| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun b => 1 - periodicMeanDefect L R b)
    (fun b _ => (periodic_score_hasDerivAt L R b).differentiableAt)
    (fun b _ => by
      rw [(periodic_score_hasDerivAt L R b).deriv, Real.norm_eq_abs,
        abs_of_nonneg (curvature_nonneg L R b)]
      exact curvature_le L R b)
    convex_univ (mem_univ x) (mem_univ y)
  simpa only [Real.norm_eq_abs] using h

/-- The pressure contribution uses the width of an interval containing the
    three signed pressure contrasts. -/
theorem abs_meanDefect_sub_le_of_pressure_range {b h lower upper K : ℝ} (hh : 0 < h)
    (hpress : ∀ x ∈ ({b - h, b, b + h} : Set ℝ),
      periodicFreeEnergyPerPlaq L R x - periodicFreeEnergyPerPlaq L T x ∈ Icc lower upper)
    (hleft : |periodicMeanDefect L R (b - h) - periodicMeanDefect L R b| ≤ K * h)
    (hright : |periodicMeanDefect L R b - periodicMeanDefect L R (b + h)| ≤ K * h) :
    |periodicMeanDefect L T b - periodicMeanDefect L R b| ≤ K * h + (upper - lower) / h := by
  have hdiff (u v : ℝ) : (1 - u) - (1 - v) = v - u := by ring
  have hbound := abs_derivative_sub_le_of_secants
    (hasDerivAt_periodicFreeEnergyPerPlaq L R) (hasDerivAt_periodicFreeEnergyPerPlaq L T)
    (periodicFreeEnergyPerPlaq_convex L R) (periodicFreeEnergyPerPlaq_convex L T)
    hh (hpress (b - h) (by simp)) (hpress b (by simp)) (hpress (b + h) (by simp))
    (by simpa only [hdiff] using hleft) (by simpa only [hdiff] using hright)
  simpa only [hdiff] using hbound

/-- Three pressure readings and two changes in the shorter cylinder's own
    mean action control the pointwise contrast. A local susceptibility bound
    can supply the short-cylinder budget. -/
theorem abs_meanDefect_sub_le_of_pressure_and_score {b h E K : ℝ} (hh : 0 < h)
    (hpress : ∀ x ∈ ({b - h, b, b + h} : Set ℝ),
      |periodicFreeEnergyPerPlaq L R x - periodicFreeEnergyPerPlaq L T x| ≤ E)
    (hleft : |periodicMeanDefect L R (b - h) - periodicMeanDefect L R b| ≤ K * h)
    (hright : |periodicMeanDefect L R b - periodicMeanDefect L R (b + h)| ≤ K * h) :
    |periodicMeanDefect L T b - periodicMeanDefect L R b| ≤ K * h + 2 * E / h := by
  have he (x : ℝ) (hx : x ∈ ({b - h, b, b + h} : Set ℝ)) :
      periodicFreeEnergyPerPlaq L R x - periodicFreeEnergyPerPlaq L T x ∈ Icc (-E) E :=
    abs_le.mp (hpress x hx)
  exact (abs_meanDefect_sub_le_of_pressure_range L R T hh he hleft hright).trans_eq (by ring)

/-- The bounded Wilson plaquette action supplies an unconditional curvature
    budget from the target cylinder alone. -/
theorem abs_meanDefect_sub_le_of_pressure {b h E : ℝ} (hh : 0 < h)
    (hpress : ∀ x ∈ ({b - h, b, b + h} : Set ℝ),
      |periodicFreeEnergyPerPlaq L R x - periodicFreeEnergyPerPlaq L T x| ≤ E) :
    |periodicMeanDefect L T b - periodicMeanDefect L R b| ≤
      (24 * ((R : ℝ) * (L : ℝ)^3)) * h + 2 * E / h := by
  have hl : |b - (b - h)| = h := by rw [show b - (b - h) = h by ring, abs_of_pos hh]
  have hr : |b + h - b| = h := by rw [show b + h - b = h by ring, abs_of_pos hh]
  have hdiff (u v : ℝ) : (1 - u) - (1 - v) = v - u := by ring
  have hbound := abs_meanDefect_sub_le_of_pressure_and_score L R T hh hpress
    (by simpa only [hl, hdiff] using periodic_score_lipschitz L R (b - h) b)
    (by simpa only [hr, hdiff] using periodic_score_lipschitz L R b (b + h))
  rw [plaquette_count L R] at hbound
  push_cast at hbound
  convert hbound using 1
  ring

/-- Strong-coupling pressure comparison per plaquette. Normalizing by the
    common spatial volume removes the volume factor from the cluster bound. -/
theorem abs_pressureContrast_le_strong (hR : 3 ≤ R) (hRT : R ≤ T)
    {r b : ℝ} (hr : 1 < r) (hb : 0 ≤ b) (hbK : b ≤ perKPBeta0 r) :
    |periodicFreeEnergyPerPlaq L R b - periodicFreeEnergyPerPlaq L T b| ≤
      (3 / 200 : ℝ) / (r ^ (R - 2) * (r - 1)) := by
  let D := r ^ (R - 2) * (r - 1)
  let W := 6 * (L : ℝ)^3
  have hW : 0 < W := mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) _)
  have hd :=
    spatialTorus3D_per_period_pressure_diff_le L R T hR hRT hr hb hbK
  simp_rw [← full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral] at hd
  unfold periodicFreeEnergyPerPlaq
  have he (z v : ℝ) : z / (6 * (v * (L : ℝ)^3)) = (z / v) / W := by
    rw [div_div]
    congr 1
    dsimp [W]
    ring
  rw [he, he, ← sub_div, abs_div, abs_of_pos hW]
  apply (div_le_iff₀ hW).mpr
  change _ ≤ ((3 / 200 : ℝ) / D) * W
  calc
    _ ≤ ((9 / 100 : ℝ) * (L : ℝ)^3) / D := hd
    _ = _ := by dsimp [W]; ring

/-- On the original periodic Wilson laws, an interior coupling in the
    strong-coupling cluster window has an explicit pointwise contrast bound,
    uniform in the length of the longer reference period. -/
theorem abs_meanDefect_sub_le_strong (hR : 3 ≤ R) (hRT : R ≤ T)
    {r b h : ℝ} (hr : 1 < r) (hh : 0 < h)
    (hb : 0 ≤ b - h) (hbK : b + h ≤ perKPBeta0 r) :
    |periodicMeanDefect L T b - periodicMeanDefect L R b| ≤
      (24 * ((R : ℝ) * (L : ℝ)^3)) * h +
        (3 / 100 : ℝ) / (r ^ (R - 2) * (r - 1) * h) := by
  have hbound := abs_meanDefect_sub_le_of_pressure L R T (b := b) hh
    (E := (3 / 200 : ℝ) / (r ^ (R - 2) * (r - 1))) (by
      intro x hx
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      apply abs_pressureContrast_le_strong L R T hR hRT hr
      · rcases hx with hx | hx | hx <;> rw [hx] <;> linarith
      · rcases hx with hx | hx | hx <;> rw [hx] <;> linarith)
  refine hbound.trans_eq ?_
  congr 1
  rw [← mul_div_assoc, div_div]
  norm_num

/-- A symmetric coupling margin gives an exponentially decaying bound at
    fixed spatial size, with the rate uniform in the longer period. -/
theorem abs_meanDefect_sub_le_strong_exp (hR : 3 ≤ R) (hRT : R ≤ T)
    {r b d : ℝ} (hr : 1 < r) (hd : 0 < d)
    (hb : 0 ≤ b - d) (hbK : b + d ≤ perKPBeta0 r) :
    |periodicMeanDefect L T b - periodicMeanDefect L R b| ≤
      ((24 * ((R : ℝ) * (L : ℝ)^3)) * d + (3 / 100 : ℝ) / ((r - 1) * d)) /
        Real.sqrt (r ^ (R - 2)) := by
  let q := r ^ (R - 2)
  let s := Real.sqrt q
  have hq : 1 ≤ q := one_le_pow₀ hr.le
  have hs : 1 ≤ s := by simpa [s, Real.sqrt_one] using Real.sqrt_le_sqrt hq
  have hsp : 0 < s := by linarith
  have hs_sq : s ^ 2 = q := Real.sq_sqrt (by linarith)
  have hh : d / s ≤ d := by
    apply (div_le_iff₀ hsp).mpr
    simpa using mul_le_mul_of_nonneg_left hs hd.le
  have he := abs_meanDefect_sub_le_strong L R T hR hRT hr
    (div_pos hd hsp) (show 0 ≤ b - d / s by linarith)
    (show b + d / s ≤ perKPBeta0 r by linarith)
  refine he.trans_eq ?_
  change (24 * ((R : ℝ) * (L : ℝ)^3)) * (d / s) +
      (3 / 100 : ℝ) / (q * (r - 1) * (d / s)) = _ / s
  rw [← hs_sq]
  field_simp [hsp.ne', hd.ne', sub_ne_zero.mpr hr.ne']

end

end MathIR.YM.SU2WilsonPeriodDefectSecants

#print axioms MathIR.YM.SU2WilsonPeriodDefectSecants.abs_meanDefect_sub_le_of_pressure_and_score
#print axioms MathIR.YM.SU2WilsonPeriodDefectSecants.abs_meanDefect_sub_le_of_pressure
#print axioms MathIR.YM.SU2WilsonPeriodDefectSecants.abs_meanDefect_sub_le_strong_exp
