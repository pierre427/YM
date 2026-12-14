import MathIR.YM.SU2WilsonClassDensityCrossing
import MathIR.YM.SU2WilsonKineticEntropyUnprojected
import MathIR.YM.SU2WilsonPlaquetteExponentialTail

/-!
# Coupling-uniform stationary plaquette tail

Use the matching entropy estimate on the same identity-seam trace as the
anisotropic chessboard. Its finite-period remainder disappears on the
tail of periods used in the stationary transfer comparison.
-/

set_option autoImplicit false

open MeasureTheory
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.SU2UnitaryTraceChessboardEscape
open MathIR.YM.SU2WilsonClassDensityCrossing (spatialClassPlaqEquiv)
open MathIR.YM.SU2WilsonKineticEntropyUnprojected
open MathIR.YM.SU2WilsonStationaryClassDensity
open MathIR.YM.SU2WilsonNestedBlockingInstantiation (doobDissip)
open MathIR.YM.SU2WilsonPlaquetteExponentialTail (rescaledCenteredPlaquette_relativeDissip_physicalLag_ge_expTail)
open MathIR.YM.SU2WilsonProjectedWindingStrip (projectedStapleConstant)
open MathIR.YM.WilsonTimeMomentCertificate (centeredBarePlaquetteDefect)

namespace MathIR.YM.SU2WilsonStationaryExponentialDefect

noncomputable section

/-- A scale- and volume-independent bound on the per-site half-coupling
entropy cost after dropping the temporal boundary correction. -/
def stationaryDefectEntropyBudget : ℝ :=
  31 + 3 * |Real.log (8/Real.pi) + (3/2) * Real.log 2| + 3 * Real.log 16

/-- The exact normalized half-coupling ratio pays a constant per spatial
class tag once the auxiliary temporal length absorbs the boundary term. -/
theorem tempGauge_half_shift_ratio_root_le {L n : ℕ} [NeZero L] [NeZero (2*(2*n))]
    {β : ℝ} (hβ : 1 ≤ β) (hn : ⌈(9/8:ℝ)*Real.log β⌉₊ ≤ n) :
    (Real.exp ((β/2) * (6*((L^3*(4*n) : ℕ) : ℝ))) * tempGaugeZ L (β-(β/2)) n / tempGaugeZ L β n) ^
      (1 / ((L^3*n : ℕ) : ℝ)) ≤ Real.exp (4*stationaryDefectEntropyBudget) := by
  let R : ℕ := 2*(2*n)
  let A := Real.log (8/Real.pi)+(3/2)*Real.log 2
  let V := ((L^3*n : ℕ) : ℝ)
  let C := stationaryDefectEntropyBudget
  let z := defectTempGaugeZ L (β/2) n / defectTempGaugeZ L β n
  have hZ (b : ℝ) : 0 < defectTempGaugeZ L b n :=
    mul_pos (pow_pos (inv_pos.mpr (kernelCMax_pos _ _)) _) (tempGaugeZ_pos b)
  have hz : 0 < z := div_pos (hZ _) (hZ _)
  have hnpos : 0 < n := by have := NeZero.pos R; dsimp [R] at this; omega
  have hV : 0 < V := by
    dsimp [V]
    exact_mod_cast Nat.mul_pos (pow_pos (NeZero.pos L) 3) hnpos
  have hR : 1 ≤ (R:ℝ) := by
    have h : 1 ≤ R := by dsimp [R]; omega
    exact_mod_cast h
  have hashift : Real.exp ((β/2) * (6*((L^3*(4*n) : ℕ) : ℝ))) *
      tempGaugeZ L (β-(β/2)) n / tempGaugeZ L β n = z := by
    rw [show β-(β/2) = β/2 by ring]
    dsimp [z, defectTempGaugeZ, kernelCMax, R]
    rw [spatialTorus3D_plaq_card, spatialTorus3D_edge_card]
    simp only [← Real.exp_neg, ← Real.exp_nat_mul]
    rw [mul_div_mul_comm, ← Real.exp_sub, mul_div_assoc]
    apply congrArg (fun t : ℝ => Real.exp t * (tempGaugeZ L (β/2) n / tempGaugeZ L β n))
    push_cast
    ring
  have hstep : (9/2:ℝ)*Real.log β ≤ (R:ℝ) := by
    have hceil : (9/8:ℝ)*Real.log β ≤ (n:ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn)
    dsimp [R]
    push_cast
    linarith only [hceil]
  have hA : 3*((R:ℝ)-1)*A ≤ 3*(R:ℝ)*|A| := by
    calc
      _ ≤ 3*((R:ℝ)-1)*|A| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity [sub_nonneg.mpr hR])
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hlog : Real.log z ≤ (4*C)*V := by
    dsimp only [z]
    rw [Real.log_div (hZ _).ne' (hZ _).ne']
    refine (log_defectTempGaugeZ_half_sub_le (L := L) (n := n) hβ).trans ?_
    change (L:ℝ)^3 * (30*(R:ℝ) + 3*((R:ℝ)-1)*A +
        3*(R:ℝ)*Real.log 16 + (9/2)*Real.log β) ≤ _
    calc
      _ ≤ (L:ℝ)^3 * ((R:ℝ)*C) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp only [C, stationaryDefectEntropyBudget, A] at *
        nlinarith only [hA, hstep]
      _ = _ := by dsimp [V,R]; push_cast; ring
  rw [hashift, Real.rpow_def_of_pos hz, mul_one_div]
  exact Real.exp_le_exp.mpr ((div_le_iff₀ hV).mpr (by simpa only [C, mul_comm] using hlog))

/-- All actual tagged stationary plaquettes have a uniform exponential
tail on the inverse-coupling defect scale. The result concerns the
ground-state slice, so the identity-seam finite-period trace is used
only through the stationary comparison. -/
theorem stationary_spatialDefect_tail_le_uniform_exp {m : ℕ}
    [NeZero (2*m)] [NeZero (2*(2*m))] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D (2*(2*m))) β)
    (hβ : 1 ≤ β) (ε : ℝ) (q : (spatialTorus3D (2*(2*m))).Plaq) :
    (groundStateMeasure E).real (badSliceSet {q} ε) ≤
      Real.exp stationaryDefectEntropyBudget * Real.exp (-β*ε/8) := by
  let e := spatialClassPlaqEquiv (m := m)
  let x := e.symm q
  have heq : spatialClassPlaq x.1.1 x.1.2 x.2 = q := e.apply_symm_apply q
  have h := groundStateMeasure_classAllBad_le_of_tail_couplingShift E (by linarith)
    (ε := ε) (s := β/2) (C := Real.exp (4*stationaryDefectEntropyBudget))
    (by positivity) (Real.exp_pos _).le x.1.1 x.1.2 {x.2} ⌈(9/8:ℝ)*Real.log β⌉₊
    (fun n _ _ hn => tempGauge_half_shift_ratio_root_le hβ hn)
  have hset : classAllBad x.1.1 x.1.2 {x.2} ε = badSliceSet {q} ε := by
    ext U
    simp only [classAllBad, Set.mem_setOf_eq, Finset.mem_singleton, forall_eq, heq]
  rw [hset, Finset.card_singleton, pow_one] at h
  refine h.trans_eq ?_
  have hsqrt (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1
    ring
  rw [← Real.exp_add, hsqrt, hsqrt, ← Real.exp_add]
  congr 1
  ring

/-- Each stationary tagged plaquette has a coupling- and volume-independent
relative drop at a positive rounded physical lag. The same ground-state
observable supplies both the norm and the lagged dissipation. -/
theorem rescaledCenteredPlaquette_relativeDissip_physicalLag_ge_uniform
    {m : ℕ} [NeZero (2*m)] [NeZero (2*(2*m))] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D (2*(2*m))) β)
    (hβ : 1 ≤ β) (q : (spatialTorus3D (2*(2*m))).Plaq)
    {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    (3 * (28 * projectedStapleConstant)^2 * (128 * Real.exp stationaryDefectEntropyBudget))⁻¹ *
        l2NormSq (groundStateMeasure E) (β • centeredBarePlaquetteDefect E q) ≤
      doobDissip E (Nat.ceil (s/a)) (β • centeredBarePlaquetteDefect E q) := by
  have hL : 2 ≤ 2*(2*m) := by have := NeZero.pos (2*m); omega
  exact rescaledCenteredPlaquette_relativeDissip_physicalLag_ge_expTail E hβ hL q
    (Real.exp_pos _) (fun x _ => stationary_spatialDefect_tail_le_uniform_exp E hβ x q) ha hs

#print axioms rescaledCenteredPlaquette_relativeDissip_physicalLag_ge_uniform

#print axioms stationary_spatialDefect_tail_le_uniform_exp

end

end MathIR.YM.SU2WilsonStationaryExponentialDefect
