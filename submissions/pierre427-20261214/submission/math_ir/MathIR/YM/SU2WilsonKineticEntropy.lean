import MathIR.YM.SU2FixedSlicePressureAndExcitedTraceBridge
import MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforwardBridge
import MathIR.YM.SU2WilsonConjugatedGroundSmallCoupling
import MathIR.YM.SU2UnitaryTraceChessboardEscapeBridge

/-!
# Temporal kinetic entropy of the original periodic Wilson partition

The normalized temporal kinetic row retains its single-link Haar factors.
The physical excited spectrum then propagates that entropy through all but
two time slices of the actual periodic all-links partition.
-/

set_option autoImplicit false

namespace MathIR.YM.SU2WilsonKineticEntropy

open MeasureTheory
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.SU2FixedSlicePressureAndExcitedTrace
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.SU2PeriodicTemporalWindingClusterTrace
open MathIR.YM.SU2WilsonConjugatedGroundSmallCoupling
open MathIR.YM.SU2UnitaryTraceChessboardEscape
open MathIR.Bridge.CompactGroupOSInstantiation

noncomputable section

/-- The one-link Haar factor with the maximal link energy removed. -/
def defectKineticLinkZ (β : ℝ) : ℝ :=
  Real.exp (-β) * kineticLinkZ β

/-- Subtract the maximum plaquette action in every time slice of the
original all-links periodic Wilson partition. -/
def defectPartition (S : SpatialSlice) (β : ℝ) (R : ℕ) [NeZero R] : ℝ :=
  (kernelCMax S β)⁻¹ ^ R * full4DPeriodicWilsonPartition S β R

private theorem principalValue_le_kinetic_spatialMax (S : SpatialSlice) {β : ℝ}
    (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) :
    E.r0 ≤ kineticZ S β * spatialMax S β := by
  have hk := kineticZ_pos S β
  have h := normalizedGroundValue_eq_integral S β E
  have hi : (∫ U, spatialWeight S β U * meanOneGround S β E U ∂sliceHaar S) ≤
      ∫ U, spatialMax S β * meanOneGround S β E U ∂sliceHaar S := by
    apply integral_mono ((spatialWeight S β * meanOneGround S β E).integrable _)
      ((meanOneGround S β E).integrable _ |>.const_mul _)
    intro U
    apply mul_le_mul_of_nonneg_right _ (meanOneGround_pos S β E U).le
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans (abs_spatialWilsonAction_le S U)) hβ)
  rw [integral_const_mul, meanOneGround_integral, mul_one, ← h] at hi
  simpa only [normalizedGroundValue, mul_comm (spatialMax S β) (kineticZ S β)] using
    (div_le_iff₀ hk).mp hi

/-- After the initial two-slice trace, every further time slice pays one
Haar kinetic factor per spatial edge. This upper bound preserves the
actual all-links periodic partition, including its gauge seam. -/
theorem defectPartition_le_kinetic_pow (S : SpatialSlice) {β : ℝ}
    (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) (R : ℕ) [NeZero R] (hR : 2 ≤ R) :
    defectPartition S β R ≤ defectKineticLinkZ β ^ (Fintype.card S.Edge * (R-2)) := by
  let C := kernelCMax S β
  let r := E.r0
  have hC : 0 < C := Real.exp_pos _
  have hr : 0 < r := E.r0_pos
  have h := (normalized_seamGauge_sandwich S hβ E R hR).2
  rw [← full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral,
    ← full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral] at h
  have h2 := seamGauge_le_kernelCMax_pow S hβ 2 le_rfl
  rw [← full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral] at h2
  have hP : full4DPeriodicWilsonPartition S β R ≤ r^(R-2) * C^2 := by
    have hh := h.trans (div_le_div_of_nonneg_right h2 (pow_nonneg hr.le 2))
    have hpow : r^R = r^(R-2) * r^2 := by
      rw [← pow_add, show R-2+2=R by omega]
    change full4DPeriodicWilsonPartition S β R / r^R ≤ C^2 / r^2 at hh
    rw [div_le_div_iff₀ (pow_pos hr R) (pow_pos hr 2), hpow] at hh
    apply le_of_mul_le_mul_right _ (pow_pos hr 2)
    calc
      _ ≤ _ := hh
      _ = _ := by ring
  have hdim : C = spatialMax S β * Real.exp (β * Fintype.card S.Edge) := by
    unfold C kernelCMax spatialMax
    rw [← Real.exp_add, mul_add]
  have hrate : C⁻¹ * r ≤ defectKineticLinkZ β ^ Fintype.card S.Edge := by
    refine (mul_le_mul_of_nonneg_left (principalValue_le_kinetic_spatialMax S hβ E)
      (inv_nonneg.mpr hC.le)).trans_eq ?_
    rw [hdim, inv_mul', kineticZ, defectKineticLinkZ, mul_pow, ← Real.exp_nat_mul,
      show (Fintype.card S.Edge : ℝ) * -β = -(β * Fintype.card S.Edge) by ring,
      Real.exp_neg]
    have hs : spatialMax S β ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  calc
    _ ≤ C⁻¹ ^ R * (r ^ (R-2) * C ^ 2) :=
      mul_le_mul_of_nonneg_left hP (pow_nonneg (inv_nonneg.mpr hC.le) R)
    _ = (C⁻¹ * r)^(R-2) := by
      have hinvPow : C⁻¹ ^ R = C⁻¹ ^ (R-2) * C⁻¹ ^ 2 := by
        rw [← pow_add, show R-2+2=R by omega]
      rw [hinvPow, mul_pow]
      have hC' : C⁻¹ ^ 2 * C^2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hC.ne', one_pow]
      linear_combination (C⁻¹ ^ (R - 2) * r ^ (R - 2)) * hC'
    _ ≤ _ := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hC.le) hr.le) hrate _

/-- The one-link kinetic entropy has the three-dimensional Haar power
uniformly at every positive inverse coupling. -/
theorem defectKineticLinkZ_le_inverse_beta_sqrt (β : ℝ) (hβ : 0 < β) :
    defectKineticLinkZ β ≤ 8 / (Real.pi * (β * Real.sqrt β)) := by
  let z (x : ℝ) := β / 2 * (1 - x)
  let f (x : ℝ) := Real.exp (-(β*(1-x)))
  let g (x : ℝ) := Real.exp (-z x)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g z; fun_prop
  have hkin : defectKineticLinkZ β = ∫ U, f (halfReTr U) ∂su2Haar := by
    unfold defectKineticLinkZ kineticLinkZ
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with U
    rw [← Real.exp_add]
    unfold f
    congr 1
    ring
  rw [hkin, su2Haar_integral_halfReTr_eq_semicircle hf]
  have hroot : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have hpoint (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
      f x * Real.sqrt (1-x^2) ≤ (2 / Real.sqrt β) * g x := by
    have hx' : 0 ≤ 1-x := sub_nonneg.mpr hx.2
    have hcard : 0 ≤ 1-x^2 := by nlinarith [mul_nonneg hx' (show 0 ≤ 1+x by linarith [hx.1])]
    have hz : 0 ≤ z x := mul_nonneg (by positivity) hx'
    have hsq : Real.sqrt (z x) ≤ Real.exp (z x) :=
      (show Real.sqrt (z x) ≤ z x + 1 by
        nlinarith [Real.sq_sqrt hz, sq_nonneg (Real.sqrt (z x) - 1/2)]).trans
        (Real.add_one_le_exp _)
    have hscale : (1-x^2)*β ≤ 4*z x := by
      dsimp [z]
      nlinarith [mul_nonneg hβ.le (sq_nonneg (x-1))]
    have hr : Real.sqrt (1-x^2) * Real.sqrt β ≤ 2 * Real.exp (z x) := by
      calc
        _ = Real.sqrt ((1-x^2)*β) := (Real.sqrt_mul hcard β).symm
        _ ≤ Real.sqrt (4*z x) := Real.sqrt_le_sqrt hscale
        _ = 2 * Real.sqrt (z x) := by rw [Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ)), show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by norm_num)
    have hr' : Real.sqrt (1-x^2) ≤ (2 / Real.sqrt β) * Real.exp (z x) := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hroot).mpr hr
    calc
      _ ≤ f x * ((2 / Real.sqrt β) * Real.exp (z x)) :=
        mul_le_mul_of_nonneg_left hr' (Real.exp_pos _).le
      _ = _ := by
        have hfg : f x * Real.exp (z x) = g x := by
          dsimp only [f,g,z]
          rw [← Real.exp_add]
          congr 1
          ring
        rw [← hfg]
        ring
  have hint : (∫ x in (-1 : ℝ)..1, f x * Real.sqrt (1-x^2)) ≤
      (2 / Real.sqrt β) * ∫ x in (-1 : ℝ)..1, g x := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((hf.mul (by fun_prop)).intervalIntegrable _ _)
      ((continuous_const.mul hg).intervalIntegrable _ _)
    exact hpoint
  have hderiv (x : ℝ) :
      HasDerivAt (fun y => (2/β) * Real.exp (β/2 * (y-1))) (g x) x := by
    have h := ((hasDerivAt_id x).sub_const 1).const_mul (β/2)
    have h' : HasDerivAt (fun y => (2/β) * Real.exp (β/2 * (y-1)))
        ((2/β) * (Real.exp (β/2 * (x-1)) * (β/2))) x := by
      simpa using h.exp.const_mul (2/β)
    convert h' using 1
    rw [show g x = Real.exp (β/2*(x-1)) by dsimp only [g,z]; congr 1; ring]
    field_simp
  have harea : (∫ x in (-1 : ℝ)..1, g x) ≤ 2/β := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) (hg.intervalIntegrable _ _)]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    exact sub_le_self _ (mul_nonneg (by positivity) (Real.exp_pos _).le)
  calc
    _ ≤ (2 / Real.pi) * ((2 / Real.sqrt β) * (2/β)) :=
      mul_le_mul_of_nonneg_left (hint.trans (mul_le_mul_of_nonneg_left harea (by positivity))) (by positivity)
    _ = _ := by ring

/-- Lower bound on the same periodic partition from small Haar balls after
temporal gauge fixing. The ball count is one per spatial link per time
slice and one seam variable per spatial site. -/
theorem defectPartition_ge_temporalGauge_ball (S : SpatialSlice) {β δ : ℝ}
    (hβ : 0 ≤ β) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (R : ℕ) [NeZero R] :
    Real.exp (-(8 * β * δ^2 *
      ((Fintype.card S.Plaq : ℝ) + Fintype.card S.Edge) * (R : ℝ))) *
      (δ^3/16)^(Fintype.card S.Edge * R + Fintype.card S.Site) ≤ defectPartition S β R := by
  classical
  let H := su2MatBall δ
  let Uball : Set (SpatialConfig S) := Set.univ.pi (fun _ => H)
  let Tball : Set (Fin R → SpatialConfig S) := Set.univ.pi (fun _ => Uball)
  let Gball : Set (GaugeGroup S) := Set.univ.pi (fun _ => H)
  let B := Tball ×ˢ Gball
  let μ := (periodicSliceHaar S R).prod (seamGaugeHaar S)
  let n : ℝ := (Fintype.card S.Plaq : ℝ) + Fintype.card S.Edge
  let C := Real.exp (β * (R : ℝ) * n * (1 - 8 * δ^2))
  let F (p : (Fin R → SpatialConfig S) × GaugeGroup S) :=
    Real.exp (β * seamGaugePeriodicAction S R p.2 p.1)
  have hH : MeasurableSet H := measurableSet_su2MatBall δ
  have hB : MeasurableSet B :=
    (MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => hH).prod
      (MeasurableSet.univ_pi fun _ => hH)
  have hpoint (p : (Fin R → SpatialConfig S) × GaugeGroup S) :
      B.indicator (fun _ => C) p ≤ F p := by
    by_cases hp : p ∈ B
    · rw [Set.indicator_of_mem hp]
      apply Real.exp_le_exp.mpr
      have hU (t : Fin R) (e : S.Edge) : p.1 t e ∈ H :=
        hp.1 t (Set.mem_univ _) e (Set.mem_univ _)
      have hG (x : S.Site) : p.2 x ∈ H := hp.2 x (Set.mem_univ _)
      have hpla (t : Fin R) :
          (Fintype.card S.Plaq : ℝ) * (1 - 8*δ^2) ≤ spatialWilsonAction S (p.1 t) := by
        unfold spatialWilsonAction
        rw [← show (∑ _ : S.Plaq, (1 - 8*δ^2)) = (Fintype.card S.Plaq : ℝ) * (1 - 8*δ^2) by simp [mul_sub]]
        exact Finset.sum_le_sum fun q _ => by
          have hh := one_sub_halfReTr_plaq4_le hδ0.le (hU t (S.p0 q)) (hU t (S.p1 q))
            (hU t (S.p2 q)) (hU t (S.p3 q))
          change _ ≤ halfReTr (p.1 t (S.p0 q) * p.1 t (S.p1 q) *
            (p.1 t (S.p2 q))⁻¹ * (p.1 t (S.p3 q))⁻¹)
          linarith only [hh]
      have hkin (t : Fin R) :
          (Fintype.card S.Edge : ℝ) * (1 - 8*δ^2) ≤
            interSliceKinetic S (p.1 t) (seamNextSlice S R p.2 p.1 t) := by
        unfold interSliceKinetic
        rw [← show (∑ _ : S.Edge, (1 - 8*δ^2)) = (Fintype.card S.Edge : ℝ) * (1 - 8*δ^2) by simp [mul_sub]]
        refine Finset.sum_le_sum fun e _ => ?_
        unfold seamNextSlice
        split_ifs with ht
        · have hh := one_sub_halfReTr_plaq4_le hδ0.le (hU t e) (hG (S.dst e))
            (hU 0 e) (hG (S.src e))
          have he : p.1 t e * (gaugeAct S p.2 (p.1 0) e)⁻¹ =
              p.1 t e * p.2 (S.dst e) * (p.1 0 e)⁻¹ * (p.2 (S.src e))⁻¹ := by
            unfold gaugeAct
            group
          rw [he]
          linarith only [hh]
        · have hh := one_sub_halfReTr_mul_inv_le hδ0.le (hU t e) (hU (t+1) e)
          nlinarith only [hh, sq_nonneg δ]
      have haction : (R : ℝ) * n * (1-8*δ^2) ≤ seamGaugePeriodicAction S R p.2 p.1 := by
        unfold seamGaugePeriodicAction
        rw [← show (∑ _ : Fin R, n * (1 - 8*δ^2)) = (R : ℝ)*n*(1 - 8*δ^2) by simp [mul_assoc]]
        refine Finset.sum_le_sum fun t _ => ?_
        exact (by dsimp only [n]; rw [add_mul] :
          n * (1-8*δ^2) = (Fintype.card S.Plaq : ℝ)*(1-8*δ^2) +
            (Fintype.card S.Edge : ℝ)*(1-8*δ^2)) ▸ add_le_add (hpla t) (hkin t)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left haction hβ
    · rw [Set.indicator_of_notMem hp]
      exact (Real.exp_pos _).le
  have hmono : μ.real B * C ≤ full4DPeriodicWilsonPartition S β R := by
    rw [full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral]
    unfold seamGaugeProjectedCyclicKernelIntegral
    rw [← integral_prod_symm F (integrable_exp_seamGaugePeriodicAction S β R)]
    have heq : μ.real B * C = ∫ p, B.indicator (fun _ => C) p ∂μ := by
      rw [integral_indicator hB, setIntegral_const, smul_eq_mul]
    rw [heq]
    exact integral_mono ((integrable_const C).indicator hB)
      (integrable_exp_seamGaugePeriodicAction S β R) hpoint
  have hvol : (δ^3/16)^(Fintype.card S.Edge * R + Fintype.card S.Site) ≤ μ.real B := by
    have hμ : μ.real B = (su2Haar H).toReal ^ (Fintype.card S.Edge * R + Fintype.card S.Site) := by
      simp only [Measure.real, μ, B, Tball, Uball, Gball, periodicSliceHaar, seamGaugeHaar, sliceHaar,
        Measure.prod_prod, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.toReal_pow, ← pow_mul, ← pow_add]
    rw [hμ]
    exact pow_le_pow_left₀ (by positivity) (su2Haar_su2MatBall_ge hδ0 hδ1) _
  have hl := (mul_le_mul_of_nonneg_right hvol (Real.exp_pos _).le).trans hmono
  have h := mul_le_mul_of_nonneg_left hl (pow_nonneg (inv_nonneg.mpr (Real.exp_pos _).le) R :
    0 ≤ (kernelCMax S β)⁻¹ ^ R)
  refine le_trans ?_ h
  apply le_of_eq
  let w := (δ^3/16)^(Fintype.card S.Edge * R + Fintype.card S.Site)
  change Real.exp (-(8*β*δ^2*n*(R:ℝ))) * w =
    (Real.exp (β*n))⁻¹ ^ R * (w * Real.exp (β*(R:ℝ)*n*(1-8*δ^2)))
  rw [← Real.exp_neg, ← Real.exp_nat_mul]
  calc
    _ = (Real.exp ((R:ℝ)* -(β*n)) * Real.exp (β*(R:ℝ)*n*(1-8*δ^2))) * w := by
      rw [← Real.exp_add]
      congr 2
      ring
    _ = _ := by ring

/-- The half-coupling partition cost of the actual rectangular cylinder.
The bulk logarithmic Haar powers cancel. The only remaining logarithmic
coupling cost is proportional to the spatial slice and seam, independent
of the number of temporal slices. -/
theorem log_defectPartition_half_sub_le (S : SpatialSlice) {β : ℝ} (hβ : 1 ≤ β)
    (E : PrincipalEigenpair S (β/2)) (R : ℕ) [NeZero R] (hR : 2 ≤ R) :
    let e : ℝ := Fintype.card S.Edge
    let p : ℝ := Fintype.card S.Plaq
    let v : ℝ := Fintype.card S.Site
    Real.log (defectPartition S (β/2) R) - Real.log (defectPartition S β R) ≤
      8*(p+e)*(R:ℝ) + e*((R:ℝ)-2)*(Real.log (8/Real.pi) + (3/2)*Real.log 2) +
        (e*(R:ℝ)+v)*Real.log 16 + (3/2)*(2*e+v)*Real.log β := by
  intro e p v
  let δ := (Real.sqrt β)⁻¹
  have hb : 0 < β := zero_lt_one.trans_le hβ
  have hb₂ : 0 < β/2 := by positivity
  have hδ : 0 < δ := inv_pos.mpr (Real.sqrt_pos.2 hb)
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt hβ)
  have hδsq : δ^2 = β⁻¹ := by dsimp only [δ]; rw [inv_pow, Real.sq_sqrt hb.le]
  have hE (b : ℝ) : 0 < defectPartition S b R :=
    mul_pos (pow_pos (inv_pos.mpr (Real.exp_pos _)) _) (full4DPeriodicWilsonPartition_pos S b R)
  have hl := Real.log_le_log (by positivity : 0 <
      Real.exp (-(8 * β * δ^2 * (p + e) * (R:ℝ))) *
      (δ^3/16)^(Fintype.card S.Edge * R + Fintype.card S.Site))
    (defectPartition_ge_temporalGauge_ball S hb.le hδ hδ1 R)
  have hu := Real.log_le_log (hE (β/2))
    ((defectPartition_le_kinetic_pow S hb₂.le E R hR).trans
      (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le
        (integral_nonneg fun _ => (Real.exp_pos _).le))
        (defectKineticLinkZ_le_inverse_beta_sqrt (β/2) hb₂) _))
  have hLowPow : Real.log (δ^3/16) = -((3/2)*Real.log β + Real.log 16) := by
    rw [Real.log_div (pow_pos hδ _).ne' (by norm_num), Real.log_pow]
    dsimp only [δ]
    rw [Real.log_inv, Real.log_sqrt hb.le]
    ring
  have hUpPow : Real.log (8 / (Real.pi * ((β/2) * Real.sqrt (β/2)))) =
      Real.log (8/Real.pi) + (3/2)*Real.log 2 - (3/2)*Real.log β := by
    rw [Real.log_div (by norm_num) (by positivity : Real.pi * ((β/2)*Real.sqrt (β/2)) ≠ 0),
      Real.log_mul Real.pi_pos.ne' (by positivity : β/2*Real.sqrt (β/2) ≠ 0),
      Real.log_mul hb₂.ne' (Real.sqrt_pos.2 hb₂).ne', Real.log_sqrt hb₂.le,
      Real.log_div hb.ne' (by norm_num), Real.log_div (by norm_num) Real.pi_pos.ne']
    ring
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity : (δ^3/16)^(Fintype.card S.Edge*R+Fintype.card S.Site) ≠ 0),
    Real.log_exp, Real.log_pow, hLowPow, hδsq,
    mul_assoc 8 β β⁻¹, mul_inv_cancel₀ hb.ne', mul_one] at hl
  rw [Real.log_pow, hUpPow] at hu
  push_cast [Nat.cast_sub hR] at hl hu
  calc
    _ ≤ _ := sub_le_sub hu hl
    _ = _ := by dsimp only [e,p,v]; ring

end

end MathIR.YM.SU2WilsonKineticEntropy

#print axioms MathIR.YM.SU2WilsonKineticEntropy.defectPartition_le_kinetic_pow
#print axioms MathIR.YM.SU2WilsonKineticEntropy.defectKineticLinkZ_le_inverse_beta_sqrt
#print axioms MathIR.YM.SU2WilsonKineticEntropy.defectPartition_ge_temporalGauge_ball
#print axioms MathIR.YM.SU2WilsonKineticEntropy.log_defectPartition_half_sub_le
