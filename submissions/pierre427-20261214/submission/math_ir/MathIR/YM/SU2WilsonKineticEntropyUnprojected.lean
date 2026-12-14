import MathIR.YM.SU2WilsonKineticEntropy

/-!
# Identity-seam kinetic entropy

The unprojected trace used in the periodic chessboard proof has the same
bulk Haar exponent. Its temporal kernel row gives a direct estimate
without projecting onto the physical gauge sector.
-/

set_option autoImplicit false

namespace MathIR.YM.SU2WilsonKineticEntropyUnprojected

open MeasureTheory Filter
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2UnitaryTraceChessboardEscape
open MathIR.YM.SU2WilsonConjugatedGroundSmallCoupling
open MathIR.YM.SU2WilsonKineticEntropy

noncomputable section

variable (S : SpatialSlice) {β : ℝ}

set_option maxHeartbeats 1000000 in
private theorem kernelRow_le_kinetic (hβ : 0 ≤ β) (U : SpatialConfig S) :
    (∫ V, wilsonTransferKernel S β U V ∂sliceHaar S) ≤ spatialMax S β * kineticZ S β := by
  have hmeas := measurable_wilsonTransferKernel_right S β U
  have hint : Integrable (fun V => wilsonTransferKernel S β U V) (sliceHaar S) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable (kernelCMax S β) (Eventually.of_forall fun V => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (wilsonTransferKernel_pos S β U V)]
    exact (wilsonTransferKernel_bounds S hβ U V).2
  have hkin : Continuous (fun V => Real.exp (β * interSliceKinetic S U V)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_interSliceKinetic_right S U))
  rw [← rawKinetic_integral S β U, ← integral_const_mul]
  apply integral_mono hint
    ((hkin.const_mul _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro V
  change Real.exp (β/2 * spatialWilsonAction S U) *
      Real.exp (β * interSliceKinetic S U V) * Real.exp (β/2 * spatialWilsonAction S V) ≤
    Real.exp (β * Fintype.card S.Plaq) * Real.exp (β * interSliceKinetic S U V)
  rw [mul_right_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
  have hU := (le_abs_self (spatialWilsonAction S U)).trans (abs_spatialWilsonAction_le S U)
  have hV := (le_abs_self (spatialWilsonAction S V)).trans (abs_spatialWilsonAction_le S V)
  nlinarith only [hU, hV, mul_le_mul_of_nonneg_left hU hβ, mul_le_mul_of_nonneg_left hV hβ]

set_option maxHeartbeats 1000000 in
private theorem iterKernel_le_kinetic (hβ : 0 ≤ β) (n : ℕ) (U V : SpatialConfig S) :
    iterKernel S β (n+1) U V ≤
      kernelCMax S β * (spatialMax S β * kineticZ S β)^n := by
  induction n generalizing U with
  | zero =>
      simpa [iterKernel] using (wilsonTransferKernel_bounds S hβ U V).2
  | succ n ih =>
      let C := kernelCMax S β * (spatialMax S β * kineticZ S β)^n
      have hC : 0 ≤ C :=
        mul_nonneg (Real.exp_pos _).le
          (pow_nonneg (mul_nonneg (Real.exp_pos _).le (kineticZ_pos S β).le) _)
      obtain ⟨hmeas, hbd⟩ := iterKernel_bounds_and_meas S β (n+1) (by omega)
      have hK := measurable_wilsonTransferKernel_right S β U
      let φ (W : SpatialConfig S) : SpatialConfig S × SpatialConfig S := (W,V)
      have hφ : Measurable φ := measurable_id.prodMk measurable_const
      have hV : Measurable (fun W : SpatialConfig S => iterKernel S β (n+1) W V) := by
        change Measurable (Function.uncurry (iterKernel S β (n+1)) ∘ φ)
        exact hmeas.comp hφ
      have hI : Integrable (fun W => wilsonTransferKernel S β U W * iterKernel S β (n+1) W V)
          (sliceHaar S) := by
        refine Integrable.of_bound (hK.mul hV).aestronglyMeasurable
          (kernelCMax S β * (kernelCMax S |β|)^(n+1)) (Eventually.of_forall fun W => ?_)
        have hp : 0 ≤ iterKernel S β (n+1) W V :=
          (pow_nonneg (kernelCMin_pos S |β|).le _).trans (hbd W V).1
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wilsonTransferKernel_pos S β U W).le hp)]
        exact mul_le_mul (wilsonTransferKernel_bounds S hβ U W).2 (hbd W V).2 hp (Real.exp_pos _).le
      have hIC : Integrable (fun W => wilsonTransferKernel S β U W * C) (sliceHaar S) := by
        refine Integrable.of_bound (hK.mul measurable_const).aestronglyMeasurable
          (kernelCMax S β * C) (Eventually.of_forall fun W => ?_)
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (wilsonTransferKernel_pos S β U W).le hC)]
        exact mul_le_mul_of_nonneg_right (wilsonTransferKernel_bounds S hβ U W).2 hC
      calc
        iterKernel S β (n+1+1) U V
            = ∫ W, wilsonTransferKernel S β U W * iterKernel S β (n+1) W V ∂sliceHaar S := rfl
        _ ≤ ∫ W, wilsonTransferKernel S β U W * C ∂sliceHaar S :=
          integral_mono hI hIC fun W => mul_le_mul_of_nonneg_left (ih W)
            (wilsonTransferKernel_pos S β U W).le
        _ ≤ (spatialMax S β * kineticZ S β) * C := by
          rw [integral_mul_const]
          exact mul_le_mul_of_nonneg_right (kernelRow_le_kinetic S hβ U) hC
        _ = _ := by dsimp only [C]; rw [pow_succ]; ring

/-- Defect-normalized identity-seam partition used in the actual
unprojected temporal-gauge chessboard law. -/
def defectTempGaugeZ (L : ℕ) [NeZero L] (β : ℝ) (n : ℕ) [NeZero (2*(2*n))] : ℝ :=
  (kernelCMax (spatialTorus3D L) β)⁻¹ ^ (2*(2*n)) * tempGaugeZ L β n

/-- Each time slice after the first pays one kinetic factor per edge in
the unprojected trace. -/
theorem defectTempGaugeZ_le_kinetic_pow {L n : ℕ} [NeZero L] [NeZero (2*(2*n))]
    (hβ : 0 ≤ β) :
    defectTempGaugeZ L β n ≤ defectKineticLinkZ β ^ ((3*L^3)*(2*(2*n)-1)) := by
  let T := spatialTorus3D L
  let R := 2*(2*n)
  let C := kernelCMax T β
  let A := spatialMax T β * kineticZ T β
  have hR : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr (NeZero.ne R)
  have hC : 0 < C := Real.exp_pos _
  have hiter (U : SpatialConfig T) : iterKernel T β R U U ≤ C * A^(R-1) := by
    have h := iterKernel_le_kinetic T hβ (R-1) U U
    rwa [show R-1+1=R by omega] at h
  have hZ : tempGaugeZ L β n ≤ C * A^(R-1) := by
    rw [tempGaugeZ_eq_iterKernel_trace β]
    have h := iterKernel_bounds_and_meas T β R hR
    have hi : Integrable (fun U => iterKernel T β R U U) (sliceHaar T) := by
      refine Integrable.of_bound (h.1.comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable
        (kernelCMax T |β| ^ R) (Eventually.of_forall fun U => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg ((pow_nonneg (kernelCMin_pos T |β|).le _).trans (h.2 U U).1)]
      exact (h.2 U U).2
    simpa using integral_mono hi (integrable_const (C * A^(R-1))) hiter
  have hrate : C⁻¹ * A = defectKineticLinkZ β ^ (3*L^3) := by
    have hdim : C = spatialMax T β * Real.exp (β * Fintype.card T.Edge) := by
      unfold C kernelCMax spatialMax
      rw [← Real.exp_add, mul_add]
    dsimp only [A]
    rw [hdim, inv_mul', kineticZ, defectKineticLinkZ, ← spatialTorus3D_edge_card L,
      mul_pow, ← Real.exp_nat_mul,
      show (Fintype.card T.Edge : ℝ) * -β = -(β * Fintype.card T.Edge) by ring, Real.exp_neg]
    field_simp [(Real.exp_pos _).ne', (show spatialMax T β ≠ 0 from (Real.exp_pos _).ne')]
    rfl
  calc
    _ ≤ C⁻¹ ^ R * (C * A^(R-1)) :=
      mul_le_mul_of_nonneg_left hZ (pow_nonneg (inv_nonneg.mpr hC.le) R)
    _ = (C⁻¹ * A)^(R-1) := by
      have hinvPow : C⁻¹ ^ R = C⁻¹ ^ (R-1) * C⁻¹ := by
        rw [← pow_succ, show R-1+1=R by omega]
      rw [hinvPow]
      calc
        _ = (C⁻¹*C) * (C⁻¹^(R-1)*A^(R-1)) := by ring
        _ = C⁻¹^(R-1)*A^(R-1) := by rw [inv_mul_cancel₀ hC.ne', one_mul]
        _ = _ := (mul_pow C⁻¹ A (R-1)).symm
    _ = _ := by rw [hrate, ← pow_mul]

/-- The same unprojected trace has no seam-link entropy in its
small-field lower bound. -/
theorem defectTempGaugeZ_ge_ball {L n : ℕ} [NeZero L] [NeZero (2*(2*n))]
    {δ : ℝ} (hβ : 0 ≤ β) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.exp (-(30 * β * δ^2 * (L:ℝ)^3 * (2*(2*n) : ℕ))) *
      (δ^3/16)^(3*L^3*(2*(2*n))) ≤ defectTempGaugeZ L β n := by
  let R := 2*(2*n)
  let w := (δ^3/16)^(3*L^3*R)
  have h := tempGaugeZ_ge_ball (L := L) (n := n) hβ hδ0 hδ1
  rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul, show 4*n=R by dsimp only [R]; ring] at h
  have hZ : w * Real.exp (β*(6-30*δ^2)*(L:ℝ)^3*(R:ℝ)) ≤ tempGaugeZ L β n := by
    refine le_trans ?_ h
    dsimp only [w]
    push_cast
    rw [mul_assoc 3]
    apply le_of_eq
    congr 2
    ring
  have hC : kernelCMax (spatialTorus3D L) β = Real.exp (β*6*(L:ℝ)^3) := by
    unfold kernelCMax
    rw [spatialTorus3D_edge_card, spatialTorus3D_plaq_card]
    push_cast
    congr 1
    ring
  have h := mul_le_mul_of_nonneg_left hZ
    (pow_nonneg (inv_nonneg.mpr (Real.exp_pos _).le) R :
      0 ≤ (kernelCMax (spatialTorus3D L) β)⁻¹ ^ R)
  refine le_trans ?_ h
  apply le_of_eq
  change Real.exp (-(30*β*δ^2*(L:ℝ)^3*(R:ℝ))) * w =
    (kernelCMax (spatialTorus3D L) β)⁻¹ ^ R * (w * Real.exp (β*(6-30*δ^2)*(L:ℝ)^3*(R:ℝ)))
  rw [hC, ← Real.exp_neg, ← Real.exp_nat_mul]
  calc
    _ = (Real.exp ((R:ℝ)* -(β*6*(L:ℝ)^3)) *
        Real.exp (β*(6-30*δ^2)*(L:ℝ)^3*(R:ℝ))) * w := by
      rw [← Real.exp_add]
      congr 2
      ring
    _ = _ := by ring

/-- The half-coupling log partition cost on the identity-seam chessboard
law has a volume term with a constant coefficient plus one slice's
logarithmic Haar cost. -/
theorem log_defectTempGaugeZ_half_sub_le {L n : ℕ} [NeZero L] [NeZero (2*(2*n))]
    (hβ : 1 ≤ β) :
    let R := 2*(2*n)
    Real.log (defectTempGaugeZ L (β/2) n) - Real.log (defectTempGaugeZ L β n) ≤
      (L:ℝ)^3 * (30*(R:ℝ) + 3*((R:ℝ)-1)*(Real.log (8/Real.pi)+(3/2)*Real.log 2) +
        3*(R:ℝ)*Real.log 16 + (9/2)*Real.log β) := by
  intro R
  let δ := (Real.sqrt β)⁻¹
  have hb : 0 < β := zero_lt_one.trans_le hβ
  have hb₂ : 0 < β/2 := by positivity
  have hR : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr (NeZero.ne R)
  have hδ : 0 < δ := inv_pos.mpr (Real.sqrt_pos.2 hb)
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt hβ)
  have hδsq : δ^2 = β⁻¹ := by dsimp only [δ]; rw [inv_pow, Real.sq_sqrt hb.le]
  have hZ (b : ℝ) : 0 < defectTempGaugeZ L b n :=
    mul_pos (pow_pos (inv_pos.mpr (Real.exp_pos _)) _) (tempGaugeZ_pos b)
  have hl := Real.log_le_log (by positivity : 0 <
      Real.exp (-(30 * β * δ^2 * (L:ℝ)^3 * (R:ℝ))) * (δ^3/16)^(3*L^3*R))
    (defectTempGaugeZ_ge_ball (L := L) (n := n) hb.le hδ hδ1)
  have hu := Real.log_le_log (hZ (β/2))
    ((defectTempGaugeZ_le_kinetic_pow (L := L) (n := n) hb₂.le).trans
      (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le
        (integral_nonneg fun _ => (Real.exp_pos _).le))
        (defectKineticLinkZ_le_inverse_beta_sqrt (β/2) hb₂) _))
  have ha : Real.log (δ^3/16) = -((3/2)*Real.log β + Real.log 16) := by
    rw [Real.log_div (pow_pos hδ _).ne' (by norm_num), Real.log_pow]
    dsimp only [δ]
    rw [Real.log_inv, Real.log_sqrt hb.le]
    ring
  have hb' : Real.log (8 / (Real.pi * ((β/2) * Real.sqrt (β/2)))) =
      Real.log (8/Real.pi) + (3/2)*Real.log 2 - (3/2)*Real.log β := by
    rw [Real.log_div (by norm_num) (by positivity : Real.pi * ((β/2)*Real.sqrt (β/2)) ≠ 0),
      Real.log_mul Real.pi_pos.ne' (by positivity : β/2*Real.sqrt (β/2) ≠ 0),
      Real.log_mul hb₂.ne' (Real.sqrt_pos.2 hb₂).ne', Real.log_sqrt hb₂.le,
      Real.log_div hb.ne' (by norm_num), Real.log_div (by norm_num) Real.pi_pos.ne']
    ring
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity : (δ^3/16)^(3*L^3*R) ≠ 0),
    Real.log_exp, Real.log_pow, ha, hδsq, mul_assoc 30 β β⁻¹,
    mul_inv_cancel₀ hb.ne', mul_one] at hl
  change _ ≤ Real.log ((8 / (Real.pi * ((β/2) * Real.sqrt (β/2)))) ^ ((3*L^3)*(R-1))) at hu
  rw [Real.log_pow, hb'] at hu
  push_cast [Nat.cast_sub hR] at hl hu
  calc
    _ ≤ _ := sub_le_sub hu hl
    _ = _ := by ring

end

end MathIR.YM.SU2WilsonKineticEntropyUnprojected

#print axioms MathIR.YM.SU2WilsonKineticEntropyUnprojected.defectTempGaugeZ_le_kinetic_pow
#print axioms MathIR.YM.SU2WilsonKineticEntropyUnprojected.log_defectTempGaugeZ_half_sub_le
