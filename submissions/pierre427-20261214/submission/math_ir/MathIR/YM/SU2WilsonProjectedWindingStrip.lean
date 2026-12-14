import MathIR.YM.SU2HaarOrthogonalDisk
import MathIR.YM.SU2WilsonWindingStripHaar

/-!
# Linear-coupling winding-strip bounds for the stationary Wilson law

The one-link tilt and the winding half-trace lie in a two-dimensional
quaternion plane. The exact uniform Haar disk projection permits Gaussian
integration in the transverse coordinate, improving the interval-density
bound from the three-halves power of coupling to the first power.
-/

set_option autoImplicit false

noncomputable section

namespace MathIR.YM.SU2WilsonProjectedWindingStrip

open Set MeasureTheory
open scoped ENNReal
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2HaarOrthogonalDisk
open MathIR.YM.SU2ThreeSliceSingleLinkTilt
open MathIR.YM.SU2WilsonWindingOrbitChord
open MathIR.YM.SU2WilsonWindingStripHaar

/-- The coefficient of the one-link interval bound at unit reference
staple strength. -/
def projectedStapleConstant : ℝ := 2 * Real.exp 3 * Real.sqrt Real.pi

/-- A translated half-trace of the exact tilted Haar law assigns each
interval mass at most linear in the coupling times its length. -/
theorem singleLinkTiltMeasure_halfReTr_Icc_le
    {β a b : ℝ} (hβ : 0 ≤ β) (hab : a ≤ b) (V : SU2Mat) (w : Fin 4 → ℝ)
    (hw : tiltNorm w ≤ 6) :
    (singleLinkTiltMeasure β w).real {g | halfReTr (g * V) ∈ Icc a b} ≤
      projectedStapleConstant * (1 + 6 * β) * (b - a) := by
  let u := (su2ToS3 V⁻¹).1
  let t := (su2ToS3 (tiltDir w)).1
  let z := β * tiltNorm w
  let s := (1+z)⁻¹
  let Z := singleLinkTiltZ β w
  have hz : 0 ≤ z := mul_nonneg hβ (tiltNorm_nonneg w)
  have hZ : 0 < Z := singleLinkTiltZ_pos β w
  have hs : 0 < s := inv_pos.mpr (by linarith)
  have hs₁ : s ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hzs : z*s ≤ 1 := by
    rw [show z*s = z/(1+z) from (div_eq_mul_inv _ _).symm]
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hden := exp_tilt_sub_one_mul_capLower_le_partition hβ w hs.le hs₁ hzs
  change Real.exp (z-1) * capLower s ≤ Z at hden
  obtain ⟨v, α, γ, hv, huv, hunit, ht⟩ :=
    exists_orthogonalPair_decomposition u t (su2ToS3 V⁻¹).2 (su2ToS3 (tiltDir w)).2
  let F := fun g : SU2Mat => (quatDot u (su2ToS3 g).1, quatDot v (su2ToS3 g).1)
  have hF : Measurable F := (measurable_quatDot_su2ToS3 u).prodMk
    (measurable_quatDot_su2ToS3 v)
  have hmap : Measure.map F su2Haar = uniformDisk :=
    map_orthogonalPair_su2Haar u v (su2ToS3 V⁻¹).2 hv huv
  have hx (g : SU2Mat) : halfReTr (g * V) = (F g).1 := by
    have h := halfReTr_mul_inv_eq_quatDot g V⁻¹
    rw [inv_inv] at h
    rw [h]
    dsimp [F, u]
    unfold quatDot
    ring
  have ht' (g : SU2Mat) : β * quatDot w (su2ToS3 g).1 = z*(α*(F g).1+γ*(F g).2) := by
    have hdot : quatDot w (su2ToS3 g).1 = tiltNorm w * halfReTr ((tiltDir w)⁻¹ * g) := by
      by_cases h : 0 < tiltNorm w
      · exact quatDot_eq_tiltNorm_mul_halfReTr h g
      · have h0 : tiltNorm w = 0 := le_antisymm (not_lt.mp h) (tiltNorm_nonneg w)
        have hW := (tiltNorm_eq_zero_iff w).1 h0
        simp [quatDot, h0, hW]
    have hdecomp : quatDot t (su2ToS3 g).1 = α*(F g).1+γ*(F g).2 := by
      rw [ht]
      unfold F quatDot
      ring
    rw [hdot, halfReTr_inv_mul_eq_quatDot, ← mul_assoc]
    exact congrArg (z * ·) hdecomp
  let J : Set (ℝ × ℝ) := Prod.fst ⁻¹' Icc a b
  let A : Set SU2Mat := {g | halfReTr (g * V) ∈ Icc a b}
  have hJ : MeasurableSet J := measurable_fst measurableSet_Icc
  have hJA : F ⁻¹' J = A := by
    ext g
    change (F g).1 ∈ Icc a b ↔ halfReTr (g * V) ∈ Icc a b
    rw [hx]
  have hA : MeasurableSet A := hJA ▸ hJ.preimage hF
  let f := fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (z*(α*p.1+γ*p.2)))
  have hf : Measurable f := by unfold f; fun_prop
  let M := Real.exp (z+2) / Real.pi * (b-a) * Real.sqrt (2 * Real.pi / (1+z))
  have hm : 0 ≤ M := by unfold M; positivity
  have hnum : (∫⁻ g in A, ENNReal.ofReal (Real.exp (β * quatDot w (su2ToS3 g).1)) ∂su2Haar) ≤
      ENNReal.ofReal M := by
    have hp := lintegral_tiltedDisk_strip_le (α := α) (γ := γ) hz hunit hab
    change (∫⁻ p in J, f p ∂uniformDisk) ≤ ENNReal.ofReal M at hp
    rw [← hmap, ← lintegral_indicator hJ, lintegral_map (hf.indicator hJ) hF] at hp
    have he (g : SU2Mat) :
        A.indicator (fun g => ENNReal.ofReal (Real.exp (β * quatDot w (su2ToS3 g).1))) g =
          J.indicator f (F g) := by
      have hg : F g ∈ J ↔ g ∈ A := by
        change g ∈ F ⁻¹' J ↔ g ∈ A
        rw [hJA]
      by_cases ht : g ∈ A
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hg.mpr ht), ht']
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (fun h => ht (hg.mp h))]
    rw [← lintegral_indicator hA, lintegral_congr he]
    exact hp
  have hprob : (singleLinkTiltMeasure β w) A ≤ ENNReal.ofReal (M/Z) := by
    rw [singleLinkTiltMeasure, withDensity_apply _ hA]
    simp_rw [show singleLinkTiltZ β w = Z from rfl, ENNReal.ofReal_div_of_pos hZ, div_eq_mul_inv]
    rw [lintegral_mul_const _ ((continuous_exp_quatDot β w).measurable.ennreal_ofReal)]
    gcongr
  have hmass : (singleLinkTiltMeasure β w).real A ≤ M/Z := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob
    rw [ENNReal.toReal_ofReal (div_nonneg hm hZ.le)] at hh
    exact hh
  have hc : 0 < capLower s := by unfold capLower; positivity
  have hsqrt : Real.sqrt (2 * Real.pi / (1+z)) = 2 * Real.sqrt Real.pi * Real.sqrt (s/2) := by
    have he : 2 * Real.pi / (1+z) = 2^2 * Real.pi * (s/2) := by
      dsimp only [s]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [he, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ))]
  have hexp : Real.exp (z+2) = Real.exp (z-1) * Real.exp 3 := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hquot : M / (Real.exp (z-1) * capLower s) =
      projectedStapleConstant * (1+z) * (b-a) := by
    calc
      _ = Real.exp 3 * 2 * Real.sqrt Real.pi * (b-a) / s := by
        unfold M capLower
        rw [hsqrt, hexp]
        have hsp : 0 < Real.sqrt (s/2) := by positivity
        field_simp [hs.ne', hsp.ne']
      _ = _ := by
        rw [div_eq_mul_inv, show s⁻¹ = 1+z by simp [s]]
        unfold projectedStapleConstant
        ring
  refine hmass.trans ((div_le_div_of_nonneg_left hm (mul_pos (Real.exp_pos _) hc) hden).trans
    (hquot.le.trans ?_))
  have hz₆ : z ≤ 6*β := by dsimp only [z]; nlinarith only [mul_le_mul_of_nonneg_left hw hβ]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hz₆])
    (by unfold projectedStapleConstant; positivity)) (sub_nonneg.mpr hab)

variable {L : ℕ} [NeZero L]
local notation "Slice" => spatialTorus3D L

/-- The stationary Wilson winding strip at arbitrary levels has a linear
coupling cost and the exact transverse area scaling. -/
theorem groundStateMeasure_meanWinding_Icc_le_linear {β : ℝ} (hβ : 0 ≤ β) (hL : 2 ≤ L)
    (E : PrincipalEigenpair Slice β) (d : Fin 3) {a b : ℝ} (hab : a ≤ b) :
    (groundStateMeasure E).real {U | meanWinding d U ∈ Icc a b} ≤
      projectedStapleConstant * (1 + 6 * β) * ((L : ℝ)^2 * (b-a)) := by
  apply groundStateMeasure_meanWinding_Icc_le_of_linkTilt hL E d hab
  intro w hw V x y hxy
  exact singleLinkTiltMeasure_halfReTr_Icc_le hβ hxy V w hw

/-- At a radius inversely proportional to the coupling and the transverse
area, the stationary mass is bounded uniformly even for a moving threshold. -/
theorem groundStateMeasure_meanWinding_centeredStrip_le_linear {β κ : ℝ}
    (hβ : 0 ≤ β) (hκ : 0 ≤ κ) (hL : 2 ≤ L) (E : PrincipalEigenpair Slice β)
    (d : Fin 3) (t : ℝ) :
    let r := κ / ((1 + 6 * β) * (L : ℝ)^2)
    (groundStateMeasure E).real {U | |meanWinding d U - t| ≤ r} ≤
      2 * projectedStapleConstant * κ := by
  intro r
  have hβ₁ : 0 < 1 + 6 * β := by linarith
  have hL₁ : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have he : {U : SpatialConfig Slice | |meanWinding d U - t| ≤ r} =
      {U | meanWinding d U ∈ Icc (t-r) (t+r)} := by
    ext U
    simp only [mem_setOf_eq, mem_Icc, abs_le]
    constructor <;> intro h <;> exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  rw [he]
  refine (groundStateMeasure_meanWinding_Icc_le_linear hβ hL E d
    (show t-r ≤ t+r by linarith)).trans_eq ?_
  dsimp only [r]
  field_simp [hβ₁.ne', hL₁.ne']
  ring

#print axioms singleLinkTiltMeasure_halfReTr_Icc_le
#print axioms groundStateMeasure_meanWinding_Icc_le_linear
#print axioms groundStateMeasure_meanWinding_centeredStrip_le_linear

end MathIR.YM.SU2WilsonProjectedWindingStrip
