import MathIR.YM.SU2BlockedChessboardDyadicLinkBridge
import MathIR.YM.SU2ToronCapTwoTime

/-!
# The temporal bond chessboard estimate on the stationary Wilson law

Disseminate one fixed spatial edge over the disjoint even temporal
slabs. The same bare bond event transfers to the vacuum stationary
pair via the two-slice trace inequality.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2BlockedChessboardDyadicLink
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2SlabConfined4DBlocking (slabPathMeasure slabPathMeasure_map_zero measurable_fin_snoc)
open MathIR.YM.SU2ThreeSliceWeightedIMSGradient (twoSliceLaw)
open MathIR.YM.SU2UnitaryTraceChessboardEscape
open MathIR.YM.VacuumThreeSliceLawWitness (doobKernelK)
open MathIR.YM.SU2WilsonLocalPlaqJumpMoment
  (edgeKineticDefect edgeKineticDefect_eq_inv_mul edgeKineticDefect_nonneg edgeKineticDefect_le_two
    measurable_edgeKineticDefect)

namespace MathIR.YM.SU2WilsonStationaryTemporalDefect

noncomputable section

variable {m : ℕ} [NeZero (2*m)] [NeZero (2*(2*m))] {β : ℝ}
local notation "L" => (2 * (2 * m))
local notation "S" => spatialTorus3D L
local notation "Cfg" => SpatialConfig S

/-- Bound the dissemination of a fixed temporal bond by the existing
anisotropic chessboard estimate in its single spatial class. -/
theorem tempGaugeExpect_even_bond_le {n : ℕ}
    [NeZero (2*n)] [NeZero (2*(2*n))] {ε : ℝ} (hβ : 1/30 ≤ β) (hε : 0 < ε)
    (e : (spatialTorus3D L).Edge) :
    tempGaugeExpect L β n (fun U => ∏ j : ZMod (2*n),
      indBadTempBond (parityEmbed n 0 j) e ε U) ≤
      (C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * ε)) ^ (2*n) := by
  let c := tempBondToClass (m := m) e
  let f : ZMod (2*n) → _ := fun j => tempBondToIdx (m := m) (n := n) (parityEmbed n 0 j) e
  have hf : Function.Injective f := by
    intro j k h
    exact parityEmbed_injective n 0 (congrArg (fun x => x.2.2.2) h)
  let Ω := Finset.univ.image f
  have hCard : Ω.card = 2*n := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, ZMod.card]
  have hBound := tempGaugeExpect_tempBond_class_subset_le (m := m) (n := n)
    c.1 c.2.1 c.2.2 hβ hε Ω
  rw [hCard] at hBound
  refine le_trans (le_of_eq ?_) hBound
  congr 1
  funext U
  rw [Finset.prod_image hf.injOn]
  apply Finset.prod_congr rfl
  intro j _
  rw [classTempBond_tempBondToClass_tempBondToIdx]

omit [NeZero (2*m)] in
theorem edgeKineticDefect_swap (e : (spatialTorus3D L).Edge) (U V : Cfg) :
    edgeKineticDefect V U e = edgeKineticDefect U V e := by
  rw [edgeKineticDefect_eq_inv_mul V U]
  unfold edgeKineticDefect
  rw [MathIR.YM.SU2WilsonLocalPlaqJumpMoment.halfReTr_mul_comm]

/-- The actual stationary two-slice path inherits the temporal bond tail. -/
theorem slabPathMeasure_temporalDefect_tail_le {ε : ℝ}
    (E : PrincipalEigenpair S β) (hβ : 1/30 ≤ β) (hε : 0 < ε) (e : (spatialTorus3D L).Edge) :
    (slabPathMeasure E 1).real {U | ε < edgeKineticDefect (U 0) (U 1) e} ≤
      Real.sqrt (C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * ε)) := by
  let B : Set (Cfg × Cfg) := {p | ε < edgeKineticDefect p.1 p.2 e}
  have hB : MeasurableSet B := measurableSet_lt measurable_const (measurable_edgeKineticDefect e)
  have hρ : 0 ≤ C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * ε) := by
    have hβ₀ : 0 ≤ β := by linarith only [hβ]
    positivity
  refine twoSlice_event_probability_le E hρ B hB (fun U V => ?_) ?_
  · change ε < edgeKineticDefect V U e ↔ ε < edgeKineticDefect U V e
    rw [edgeKineticDefect_swap]
  · intro n _ _
    refine le_trans (le_of_eq ?_) (tempGaugeExpect_even_bond_le hβ hε e)
    congr 1
    funext U
    apply Finset.prod_congr rfl
    intro j _
    unfold indBadTempBond
    change B.indicator (fun _ => (1 : ℝ))
      (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1)) = _
    rw [Set.indicator_apply]
    change (if ε < edgeKineticDefect (tempSlice U (parityEmbed n 0 j))
        (tempSlice U (parityEmbed n 0 j + 1)) e then 1 else 0) = _
    rw [edgeKineticDefect_eq_inv_mul]
    rfl

omit [NeZero (2*m)] in
/-- The first and last coordinates of the depth-one slab path are exactly
the stationary native two-slice law. -/
theorem map_slabPathMeasure_one_eq_twoSliceLaw (E : PrincipalEigenpair S β) :
    (slabPathMeasure E 1).map (fun U => (U 0, U 1)) = twoSliceLaw E := by
  have hm : Measurable (fun U : Fin 2 → Cfg => (U 0, U 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hproj : (fun U : Fin 2 → Cfg => (U 0, U 1)) ∘
      (fun p : (Fin 1 → Cfg) × Cfg => Fin.snoc (α := fun _ => Cfg) p.1 p.2) =
      fun p => (p.1 0, p.2) := by
    funext p
    have h0 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
    have h1 : (1 : Fin 2) = Fin.last 1 := rfl
    exact Prod.ext (by rw [Function.comp_apply, h0, Fin.snoc_castSucc])
      (by rw [Function.comp_apply, h1, Fin.snoc_last])
  have hs : Measurable (fun p : (Fin 1 → Cfg) × Cfg => (p.1 0, p.2)) :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd
  rw [slabPathMeasure, Measure.map_map hm (measurable_fin_snoc 0), hproj]
  ext C hC
  rw [Measure.map_apply hs hC, Measure.compProd_apply (hC.preimage hs),
    twoSliceLaw, Measure.compProd_apply hC]
  change (∫⁻ x : Fin 1 → Cfg, doobKernelK E (x (Fin.last 0))
    (Prod.mk (x 0) ⁻¹' C) ∂slabPathMeasure E 0) =
      ∫⁻ x : Cfg, doobKernelK E x (Prod.mk x ⁻¹' C) ∂groundStateMeasure E
  rw [show (Fin.last 0 : Fin 1) = 0 by rfl,
    ← lintegral_map (Kernel.measurable_kernel_prodMk_left hC) (measurable_pi_apply 0),
    slabPathMeasure_map_zero]

/-- The temporal tail on the actual consecutive stationary Wilson pair. -/
theorem twoSliceLaw_temporalDefect_tail_le {ε : ℝ}
    (E : PrincipalEigenpair S β) (hβ : 1/30 ≤ β) (hε : 0 < ε)
    (e : (spatialTorus3D L).Edge) :
    (twoSliceLaw E).real {p | ε < edgeKineticDefect p.1 p.2 e} ≤
      Real.sqrt (C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * ε)) := by
  rw [← map_slabPathMeasure_one_eq_twoSliceLaw E, Measure.real_def,
    Measure.map_apply ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
      (measurableSet_lt measurable_const (measurable_edgeKineticDefect e))]
  exact slabPathMeasure_temporalDefect_tail_le E hβ hε e

/-- A temporal bond's mean defect on either native consecutive slice pair. -/
theorem twoSliceLaw_temporalDefect_mean_le {ε : ℝ}
    (E : PrincipalEigenpair S β) (hβ : 1/30 ≤ β) (hε : 0 < ε)
    (e : (spatialTorus3D L).Edge) :
    (∫ p, edgeKineticDefect p.1 p.2 e ∂twoSliceLaw E) ≤
      ε + 2 * Real.sqrt (C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * ε)) := by
  let μ := twoSliceLaw E
  let D : Cfg × Cfg → ℝ := fun p => edgeKineticDefect p.1 p.2 e
  let C : Set (Cfg × Cfg) := {p | ε < D p}
  haveI : IsProbabilityMeasure μ := by unfold μ twoSliceLaw; infer_instance
  have hD : Measurable D := measurable_edgeKineticDefect e
  have hC : MeasurableSet C := measurableSet_lt measurable_const hD
  have hDi : Integrable D μ := by
    refine Integrable.of_bound hD.aestronglyMeasurable 2 (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (edgeKineticDefect_nonneg _ _ _)]
    exact edgeKineticDefect_le_two _ _ _
  let f := C.indicator (fun _ => (1 : ℝ))
  have hf : Integrable f μ := (integrable_const 1).indicator hC
  have h := integral_mono hDi ((integrable_const ε).add (hf.const_mul 2))
    (fun p => (show D p ≤ ε + 2 * f p from by
      dsimp only [f]
      by_cases hp : p ∈ C
      · rw [Set.indicator_of_mem hp]
        linarith only [hε, edgeKineticDefect_le_two p.1 p.2 e]
      · rw [Set.indicator_of_notMem hp, mul_zero, add_zero]
        exact le_of_not_gt hp))
  change (∫ p, D p ∂μ) ≤ ∫ p, (ε + 2 * f p) ∂μ at h
  rw [integral_add (integrable_const ε) (hf.const_mul 2), integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_indicator hC,
    setIntegral_const, smul_eq_mul, mul_one] at h
  exact h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (twoSliceLaw_temporalDefect_tail_le E hβ hε e) (by norm_num)))

/-- The finite-volume stationary temporal defect is bounded uniformly in
the spatial size by a logarithmic inverse-coupling estimate. -/
theorem twoSliceLaw_temporalDefect_mean_le_log
    (E : PrincipalEigenpair S β) (hβ : 1 < β) (e : (spatialTorus3D L).Edge) :
    (∫ p, edgeKineticDefect p.1 p.2 e ∂twoSliceLaw E) ≤
      (20 * Real.log β + 2 * C_chess ^ 6) / β := by
  let ε := 20 * Real.log β / β
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have hε : 0 < ε := div_pos (mul_pos (by norm_num) (Real.log_pos hβ)) hβ₀
  have hproxy := twoSliceLaw_temporalDefect_mean_le E (by linarith only [hβ]) hε e
  have hexp : Real.exp (-β * ε) = β ^ (-20 : ℝ) := by
    rw [Real.rpow_def_of_pos hβ₀]
    congr 1
    dsimp [ε]
    field_simp [hβ₀.ne']
  have hRoot : Real.sqrt (C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * ε)) =
      C_chess ^ 6 / β := by
    have hEq : C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * ε) = (C_chess ^ 6 / β)^2 := by
      rw [hexp, mul_assoc, ← Real.rpow_add hβ₀, show (18 : ℝ) + (-20) = -2 by norm_num,
        Real.rpow_neg hβ₀.le]
      simp only [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      ring
    rw [hEq, Real.sqrt_sq (by positivity)]
  rw [hRoot] at hproxy
  exact hproxy.trans_eq (by dsimp [ε]; ring)

#print axioms twoSliceLaw_temporalDefect_mean_le_log
#print axioms map_slabPathMeasure_one_eq_twoSliceLaw
#print axioms twoSliceLaw_temporalDefect_tail_le
#print axioms twoSliceLaw_temporalDefect_mean_le
#print axioms tempGaugeExpect_even_bond_le
#print axioms slabPathMeasure_temporalDefect_tail_le

end
end MathIR.YM.SU2WilsonStationaryTemporalDefect
