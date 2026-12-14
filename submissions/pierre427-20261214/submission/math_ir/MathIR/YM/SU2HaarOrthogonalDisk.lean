import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import MathIR.YM.SU2ThreeSliceSingleLinkTiltBridge

/-!
# Joint laws of orthogonal SU(2) Haar coordinates

Haar on the quaternion three-sphere projects to uniform area on a disk
along any two orthonormal directions. The proof uses the semicircle
marginal of every one-dimensional projection and uniqueness by
characteristic functions.
-/

set_option autoImplicit false

noncomputable section

namespace MathIR.YM.SU2HaarOrthogonalDisk

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2ThreeSliceSingleLinkTilt

/-- The open unit disk in coordinate form. -/
def unitDisk : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < 1}

theorem measurableSet_unitDisk : MeasurableSet unitDisk :=
  (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet

/-- Unit-disk area divided by `π`. -/
def uniformDisk : Measure (ℝ × ℝ) := ENNReal.ofReal (1 / Real.pi) • volume.restrict unitDisk

private theorem volume_verticalSlice (x : ℝ) :
    (volume : Measure ℝ) {y | (x, y) ∈ unitDisk} =
      ENNReal.ofReal (2 * Real.sqrt (1 - x ^ 2)) := by
  by_cases h : x ^ 2 < 1
  · have hρ : 0 < Real.sqrt (1 - x^2) := Real.sqrt_pos.2 (sub_pos.2 h)
    have hρ₂ : Real.sqrt (1 - x^2)^2 = 1 - x^2 := Real.sq_sqrt (by linarith)
    have he : {y | (x, y) ∈ unitDisk} =
        Ioo (-Real.sqrt (1 - x^2)) (Real.sqrt (1 - x^2)) := by
      ext y
      simp only [Set.mem_setOf_eq, unitDisk, Set.mem_Ioo]
      constructor
      · intro hy
        exact abs_lt_of_sq_lt_sq' (by linarith only [hy, hρ₂]) hρ.le
      · intro hy
        have hy' := sq_lt_sq' hy.1 hy.2
        linarith only [hρ₂, hy']
    rw [he, Real.volume_Ioo]
    congr 1
    ring
  · have he : {y | (x, y) ∈ unitDisk} = (∅ : Set ℝ) := by
      ext y
      simp only [Set.mem_setOf_eq, unitDisk, Set.mem_empty_iff_false, iff_false]
      intro hy
      linarith only [le_of_not_gt h, sq_nonneg y, hy]
    rw [he, measure_empty, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 (le_of_not_gt h)),
      mul_zero, ENNReal.ofReal_zero]

/-- One coordinate of the uniform disk has the semicircular law. -/
theorem map_fst_uniformDisk : Measure.map Prod.fst uniformDisk = weylSemicircleMeasure := by
  ext A hA
  have hpre : MeasurableSet (Prod.fst ⁻¹' A : Set (ℝ × ℝ)) := measurable_fst hA
  have hM := hpre.inter measurableSet_unitDisk
  rw [Measure.map_apply measurable_fst hA, uniformDisk, Measure.smul_apply,
    Measure.restrict_apply hpre, smul_eq_mul, Measure.volume_eq_prod, Measure.prod_apply hM,
    weylSemicircleMeasure, withDensity_apply _ hA]
  have hsec (x : ℝ) :
      (volume : Measure ℝ) {y | (x, y) ∈ Prod.fst ⁻¹' A ∩ unitDisk} =
        A.indicator (fun x => ENNReal.ofReal (2 * Real.sqrt (1 - x^2))) x := by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      have he : {y | (x,y) ∈ Prod.fst ⁻¹' A ∩ unitDisk} = {y | (x,y) ∈ unitDisk} := by
        ext y
        simp [hx]
      exact he ▸ volume_verticalSlice x
    · rw [Set.indicator_of_notMem hx]
      have he : {y | (x,y) ∈ Prod.fst ⁻¹' A ∩ unitDisk} = (∅ : Set ℝ) := by
        ext y
        simp [hx]
      rw [he, measure_empty]
  change ENNReal.ofReal (1 / Real.pi) *
      (∫⁻ x, (volume : Measure ℝ) {y | (x, y) ∈ Prod.fst ⁻¹' A ∩ unitDisk}) = _
  simp_rw [hsec]
  rw [lintegral_indicator hA, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

local instance : IsProbabilityMeasure weylSemicircleMeasure := by
  rw [← map_halfReTr_su2Haar]
  exact Measure.isProbabilityMeasure_map measurable_halfReTr.aemeasurable

instance : IsProbabilityMeasure uniformDisk := by
  have h := congrArg (fun μ : Measure ℝ => μ univ) map_fst_uniformDisk
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h
  exact ⟨h.trans (measure_univ (μ := weylSemicircleMeasure))⟩

private def rot (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (a * p.1 + b * p.2, -b * p.1 + a * p.2)

private theorem continuous_rot (a b : ℝ) : Continuous (rot a b) :=
  ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).prodMk
    ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))

private theorem map_rot_volume (a b : ℝ) (h : a^2 + b^2 = 1) :
    Measure.map (rot a b) (volume : Measure (ℝ × ℝ)) = volume := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![a,b;-b,a]
  let e := MeasurableEquiv.piFinTwo (fun _ => ℝ)
  have hdet : M.det = 1 := by
    simp [M, Matrix.det_fin_two]
    nlinarith only [h]
  have hm : Measurable M.mulVec := (Matrix.toLin' M).continuous_of_finiteDimensional.measurable
  have hM := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := M) (by rw [hdet]; exact one_ne_zero)
  rw [hdet, inv_one, abs_one, ENNReal.ofReal_one, one_smul] at hM
  change Measure.map M.mulVec (volume : Measure (Fin 2 → ℝ)) = volume at hM
  have he := volume_preserving_piFinTwo (fun _ => ℝ)
  have heq : rot a b ∘ e = e ∘ M.mulVec := by
    funext x
    apply Prod.ext <;> simp [rot, e, M, Matrix.mulVec, dotProduct]
  rw [← he.map_eq, Measure.map_map (continuous_rot a b).measurable e.measurable, heq,
    ← Measure.map_map e.measurable hm, hM]

private theorem map_rot_uniformDisk (a b : ℝ) (h : a^2 + b^2 = 1) :
    Measure.map (rot a b) uniformDisk = uniformDisk := by
  have hm := (continuous_rot a b).measurable
  have hd : rot a b ⁻¹' unitDisk = unitDisk := by
    ext ⟨x,y⟩
    have heq : (a*x+b*y)^2+(-b*x+a*y)^2 = x^2+y^2 := by
      linear_combination (x^2 + y^2) * h
    change (a*x+b*y)^2+(-b*x+a*y)^2 < 1 ↔ x^2+y^2 < 1
    rw [heq]
  ext A hA
  have hpre : MeasurableSet (rot a b ⁻¹' A) := hm hA
  rw [Measure.map_apply hm hA, uniformDisk, Measure.smul_apply, Measure.smul_apply,
    Measure.restrict_apply hpre, Measure.restrict_apply hA, smul_eq_mul, smul_eq_mul]
  congr 1
  have he : rot a b ⁻¹' (A ∩ unitDisk) = rot a b ⁻¹' A ∩ unitDisk := by
    rw [Set.preimage_inter, hd]
  rw [← he, ← Measure.map_apply hm (hA.inter measurableSet_unitDisk), map_rot_volume a b h]

private theorem map_linear_uniformDisk (a b : ℝ) :
    Measure.map (fun p : ℝ × ℝ => a * p.1 + b * p.2) uniformDisk =
      Measure.map (fun x : ℝ => Real.sqrt (a^2+b^2) * x) weylSemicircleMeasure := by
  let c := Real.sqrt (a^2+b^2)
  have hc₀ : 0 ≤ c := Real.sqrt_nonneg _
  have hc₂ : c^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
  by_cases hn : c = 0
  · have ha : a = 0 := by rw [hn] at hc₂; nlinarith [sq_nonneg b]
    have hb : b = 0 := by rw [hn] at hc₂; nlinarith [sq_nonneg a]
    simp [ha, hb, Measure.map_const]
  · have hab : (a/c)^2+(b/c)^2 = 1 := by
      rw [div_pow, div_pow, ← add_div, ← hc₂, div_self (pow_ne_zero _ hn)]
    let m := fun x : ℝ => c * x
    have hm : Measurable m := measurable_const.mul measurable_id
    have heq : (fun p : ℝ × ℝ => a * p.1 + b * p.2) =
        (m ∘ Prod.fst) ∘ rot (a/c) (b/c) := by
      funext p
      change _ = c * (a/c*p.1 + b/c*p.2)
      field_simp
    rw [heq, ← Measure.map_map (hm.comp measurable_fst)
      (continuous_rot _ _).measurable, map_rot_uniformDisk _ _ hab,
      ← Measure.map_map hm measurable_fst, map_fst_uniformDisk]

private theorem map_quatDot_su2Haar (w : Fin 4 → ℝ) :
    Measure.map (fun g => quatDot w (su2ToS3 g).1) su2Haar =
      Measure.map (fun x : ℝ => tiltNorm w * x) weylSemicircleMeasure := by
  have hdot (g : SU2Mat) : quatDot w (su2ToS3 g).1 =
      tiltNorm w * halfReTr ((tiltDir w)⁻¹ * g) := by
    by_cases h : 0 < tiltNorm w
    · exact quatDot_eq_tiltNorm_mul_halfReTr h g
    · have hw₀ : tiltNorm w = 0 := le_antisymm (not_lt.mp h) (tiltNorm_nonneg w)
      have hw := (tiltNorm_eq_zero_iff w).1 hw₀
      simp [quatDot, hw₀, hw]
  simp_rw [hdot]
  have hmul := (measurePreserving_mul_left su2Haar ((tiltDir w)⁻¹))
  let m := fun x : ℝ => tiltNorm w * x
  have hm : Measurable m := measurable_const.mul measurable_id
  change Measure.map ((m ∘ halfReTr) ∘ (fun g : SU2Mat => (tiltDir w)⁻¹ * g)) su2Haar = _
  rw [← Measure.map_map (hm.comp measurable_halfReTr) hmul.measurable,
    hmul.map_eq, ← Measure.map_map hm measurable_halfReTr, map_halfReTr_su2Haar]

theorem measurable_quatDot_su2ToS3 (w : Fin 4 → ℝ) :
    Measurable (fun g : SU2Mat => quatDot w (su2ToS3 g).1) := by
  have hcoord (i : Fin 4) : Measurable (fun g : SU2Mat => (su2ToS3 g).1 i) :=
    (measurable_pi_apply i).comp (measurable_subtype_coe.comp su2ToS3Homeomorph.continuous.measurable)
  unfold quatDot
  exact (((measurable_const.mul (hcoord 0)).add (measurable_const.mul (hcoord 1))).add
      (measurable_const.mul (hcoord 2))).add (measurable_const.mul (hcoord 3))

/-- Haar's projection along any orthonormal pair of quaternion directions
is normalized area on the unit disk. -/
theorem map_orthogonalPair_su2Haar (u v : Fin 4 → ℝ)
    (hu : sqNorm4 u = 1) (hv : sqNorm4 v = 1) (huv : quatDot u v = 0) :
    Measure.map (fun g : SU2Mat => (quatDot u (su2ToS3 g).1, quatDot v (su2ToS3 g).1)) su2Haar =
      uniformDisk := by
  let F := fun g : SU2Mat => (quatDot u (su2ToS3 g).1, quatDot v (su2ToS3 g).1)
  have hF : Measurable F := (measurable_quatDot_su2ToS3 u).prodMk (measurable_quatDot_su2ToS3 v)
  haveI : IsFiniteMeasure (Measure.map F su2Haar) := Measure.isFiniteMeasure_map _ _
  change Measure.map F su2Haar = uniformDisk
  apply Measure.ext_of_charFunDual
  funext K
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_map K.continuous.measurable hF]
  let a := K (1,0)
  let b := K (0,1)
  have hk (p : ℝ × ℝ) : K p = a * p.1 + b * p.2 := by
    have he : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
      rcases p with ⟨x,y⟩
      simp [Prod.smul_mk]
    conv_lhs => rw [he, map_add, map_smul, map_smul]
    simp [a, b, smul_eq_mul, mul_comm]
  have hcombine : K ∘ F = fun g => quatDot (fun i => a*u i+b*v i) (su2ToS3 g).1 := by
    funext g
    rw [Function.comp_apply, hk]
    unfold F quatDot
    ring
  have hnorm : tiltNorm (fun i => a*u i+b*v i) = Real.sqrt (a^2+b^2) := by
    unfold tiltNorm
    congr 1
    unfold sqNorm4 at hu hv ⊢
    unfold quatDot at huv
    linear_combination a^2 * hu + b^2 * hv + (2*a*b) * huv
  rw [hcombine, map_quatDot_su2Haar, hnorm, show (K : ℝ × ℝ → ℝ) =
    fun p => a * p.1 + b * p.2 from funext hk, map_linear_uniformDisk]

/-- Complete two quaternion directions to an orthogonal pair in their
span, with a fixed perpendicular choice in the parallel case. -/
theorem exists_orthogonalPair_decomposition (u w : Fin 4 → ℝ)
    (hu : sqNorm4 u = 1) (hw : sqNorm4 w = 1) :
    ∃ (v : Fin 4 → ℝ) (α γ : ℝ), sqNorm4 v = 1 ∧ quatDot u v = 0 ∧
      α ^ 2 + γ ^ 2 = 1 ∧ w = fun i => α * u i + γ * v i := by
  let α := quatDot u w
  let p := fun i => w i - α*u i
  let γ := tiltNorm p
  have hγ : γ ^ 2 = sqNorm4 p := tiltNorm_sq p
  have hp : quatDot u p = 0 := by
    dsimp [p, α]
    unfold quatDot
    unfold sqNorm4 at hu
    linear_combination -(u 0*w 0+u 1*w 1+u 2*w 2+u 3*w 3) * hu
  have hnorm : α^2 + γ^2 = 1 := by
    rw [hγ]
    dsimp [p]
    have ha : α = quatDot u w := rfl
    unfold sqNorm4 at hu hw ⊢
    unfold quatDot at ha
    linear_combination hw + α^2 * hu + 2*α * ha
  by_cases hz : γ = 0
  · let v : Fin 4 → ℝ := ![-u 1,u 0,-u 3,u 2]
    refine ⟨v, α, γ, ?_, ?_, hnorm, ?_⟩
    · unfold sqNorm4 at hu ⊢
      simpa [v, neg_sq, add_comm, add_left_comm, add_assoc] using hu
    · simp [v, quatDot]
      ring
    · have hh := (tiltNorm_eq_zero_iff p).mp hz
      funext i
      have h := hh i
      dsimp [p] at h
      rw [hz, zero_mul, add_zero]
      linarith only [h]
  · let v := fun i => p i / γ
    refine ⟨v, α, γ, ?_, ?_, hnorm, ?_⟩
    · unfold sqNorm4 at hγ ⊢
      dsimp [v]
      simp only [div_pow, ← add_div]
      exact (div_eq_iff (pow_ne_zero _ hz)).2 (by simpa only [one_mul] using hγ.symm)
    · have heq : quatDot u v = quatDot u p / γ := by
        unfold quatDot
        dsimp [v]
        ring
      rw [heq, hp, zero_div]
    · funext i
      dsimp [v, p]
      rw [mul_div_cancel₀ _ hz]
      ring

private theorem lintegral_shiftedGaussian (c y₀ : ℝ) (hc : 0 < c) :
    ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-c * (y - y₀)^2)) =
      ENNReal.ofReal (Real.sqrt (Real.pi / c)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_sq hc).comp_sub_right y₀)
    (ae_of_all _ fun _ => Real.exp_nonneg _),
    integral_sub_right_eq_self (fun y : ℝ => Real.exp (-c*y^2)) y₀, integral_gaussian]

/-- The unnormalized weight on a disk strip is controlled by a shifted
one-dimensional Gaussian. The bound uses the width of that strip. -/
theorem lintegral_tiltedDisk_strip_le {z α γ a b : ℝ} (hz : 0 ≤ z)
    (hunit : α^2+γ^2=1) (hab : a ≤ b) :
    ∫⁻ p in Prod.fst ⁻¹' Icc a b,
        ENNReal.ofReal (Real.exp (z*(α*p.1+γ*p.2))) ∂uniformDisk ≤
      ENNReal.ofReal (Real.exp (z+2) / Real.pi * (b-a) *
        Real.sqrt (2 * Real.pi / (1+z))) := by
  let A : Set (ℝ × ℝ) := Prod.fst ⁻¹' Icc a b
  have hA : MeasurableSet A := measurable_fst measurableSet_Icc
  let c := (1+z)/2
  have hc : 0 < c := by dsimp [c]; linarith
  let G := fun y : ℝ => ENNReal.ofReal (Real.exp (-c*(y-γ)^2))
  have hG : Measurable G := by dsimp [G]; fun_prop
  change ∫⁻ p in A, _ ∂uniformDisk ≤ _
  rw [uniformDisk, Measure.restrict_smul, lintegral_smul_measure,
    Measure.restrict_restrict hA, smul_eq_mul]
  have hpt (p : ℝ × ℝ) (hp : p ∈ unitDisk) :
      Real.exp (z*(α*p.1+γ*p.2)) ≤ Real.exp (z+2) * Real.exp (-c*(p.2-γ)^2) := by
    have hD : p.1^2+p.2^2 < 1 := hp
    have hs : (p.2-γ)^2 ≤ 4 := by
      have hy : |p.2| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith only [hD, sq_nonneg p.1]) zero_le_one
      have hγ : |γ| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith only [hunit, sq_nonneg α]) zero_le_one
      have hsum : |p.2-γ| ≤ 2 := (abs_sub _ _).trans (by linarith only [hy,hγ])
      have hs' := pow_le_pow_left₀ (abs_nonneg _) hsum 2
      simpa only [sq_abs, show (2 : ℝ)^2 = 4 by norm_num] using hs'
    have hlin : α*p.1+γ*p.2 ≤ 1 - (p.2-γ)^2/2 := by
      nlinarith only [hD, hunit, sq_nonneg (p.1-α)]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      dsimp only [c]
      nlinarith only [mul_le_mul_of_nonneg_left hlin hz, hs])
  have hInt : (∫⁻ p in A ∩ unitDisk, ENNReal.ofReal (Real.exp (z*(α*p.1+γ*p.2)))) ≤
      ENNReal.ofReal (Real.exp (z+2)) *
        (ENNReal.ofReal (b-a) * ENNReal.ofReal (Real.sqrt (2*Real.pi/(1+z)))) := by
    calc
      _ ≤ ∫⁻ p in A, ENNReal.ofReal (Real.exp (z+2)) * G p.2 := by
        rw [← lintegral_indicator (hA.inter measurableSet_unitDisk), ← lintegral_indicator hA]
        refine lintegral_mono fun p => ?_
        by_cases h : p ∈ A ∩ unitDisk
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h.1, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hpt p h.2)
        · simp only [Set.indicator_of_notMem h, zero_le]
      _ = _ := by
        have hprod : A = Icc a b ×ˢ (univ : Set ℝ) := by ext p; simp [A]
        have hGG : Measurable (fun p : ℝ × ℝ => G p.2) := hG.comp measurable_snd
        rw [lintegral_const_mul _ hGG, hprod, Measure.volume_eq_prod,
          ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hGG.aemeasurable]
        simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, mul_comm]
        dsimp only [G]
        rw [lintegral_shiftedGaussian c γ hc]
        have he : Real.pi / c = 2*Real.pi/(1+z) := by dsimp [c]; rw [div_div_eq_mul_div]; ring
        rw [he]
        ac_rfl
  calc
    _ ≤ ENNReal.ofReal (1 / Real.pi) * (ENNReal.ofReal (Real.exp (z+2)) *
        (ENNReal.ofReal (b-a) * ENNReal.ofReal (Real.sqrt (2*Real.pi/(1+z))))) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hab), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

#print axioms map_orthogonalPair_su2Haar
#print axioms lintegral_tiltedDisk_strip_le

end MathIR.YM.SU2HaarOrthogonalDisk
