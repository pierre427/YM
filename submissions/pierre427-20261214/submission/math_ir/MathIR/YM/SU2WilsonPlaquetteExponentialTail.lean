import MathIR.YM.SU2WilsonStationaryPlaquetteDirichlet
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Tagged Wilson plaquette moments from a stationary exponential tail

Integrating the strict tail of the actual stationary singleton bad-slice
event gives a uniform squared norm for the coupling-rescaled plaquette.
The existing Dirichlet floor at physical lag then gives a relative drop
for the same centered observable.
-/

set_option autoImplicit false

open MeasureTheory Filter ProbabilityTheory
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2UnitaryTraceChessboardEscape (badSliceSet)
open MathIR.YM.SU2WilsonNestedBlockingInstantiation (doobDissip)
open MathIR.YM.SU2WilsonProjectedWindingStrip (projectedStapleConstant)
open MathIR.YM.SU2WilsonStationaryPlaquetteDirichlet
open MathIR.YM.WilsonTimeMomentCertificate (barePlaquetteDefect centeredBarePlaquetteDefect)

namespace MathIR.YM.SU2WilsonPlaquetteExponentialTail

noncomputable section

private theorem integral_pow_mul_exp_oneEighth (n : ℕ) :
    (∫ t : ℝ in Set.Ioi 0, t ^ n * Real.exp (-t / 8)) = 8 ^ (n+1) * (n.factorial : ℝ) := by
  have ha : (0 : ℝ) < n+1 := by positivity
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ)+1) (r := 1/8)
    ha (by norm_num)
  rw [show (n : ℝ)+1-1 = n by ring, Real.Gamma_nat_eq_factorial] at h
  simp only [Real.rpow_natCast, ← Nat.cast_succ] at h
  have hexp : (fun t : ℝ => t^n * Real.exp (-((1/8)*t))) =
      fun t => t^n * Real.exp (-t/8) := by
    funext t
    congr 2
    ring
  rw [hexp, show (1 / (1 / 8 : ℝ)) = 8 by norm_num] at h
  simpa only [Nat.succ_eq_add_one] using h

private theorem lintegral_exponential_pow_succ (n : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    (∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal (B * Real.exp (-t / 8) * ((n+1)*t^n))) =
      ENNReal.ofReal ((n+1) * (8^(n+1) * (n.factorial : ℝ)) * B) := by
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  let g (t : ℝ) := B * Real.exp (-t / 8) * ((n+1)*t^n)
  have hnn : 0 ≤ᵐ[μ] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (mul_nonneg hB (Real.exp_pos _).le)
      (mul_nonneg (by positivity) (pow_nonneg (show 0 ≤ t from ht.le) _))
  suffices h : (∫ t, g t ∂μ) = (n+1) * (8^(n+1) * (n.factorial : ℝ)) * B by
    rw [← h]
    exact (ofReal_integral_eq_lintegral_ofReal (by
      have hi : Integrable (fun t : ℝ => t^n * Real.exp (-t / 8)) μ :=
        .of_integral_ne_zero (by rw [integral_pow_mul_exp_oneEighth]; positivity)
      convert hi.const_mul ((n+1) * B) using 1
      funext t
      dsimp [g]
      ring) hnn).symm
  calc
    _ = ((n+1)*B) * (∫ t : ℝ in Set.Ioi 0, t^n * Real.exp (-t / 8)) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun t => by dsimp [g]; ring)
    _ = _ := by rw [integral_pow_mul_exp_oneEighth]; ring

/-- A strict exponential tail at scale eight controls every positive
integer moment of a nonnegative measurable real observable. -/
theorem integral_pow_succ_le_of_exponential_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hXm : Measurable X) (hX₀ : ∀ U, 0 ≤ X U) {B : ℝ} (hB : 0 ≤ B)
    (hXt : ∀ t : ℝ, 0 < t → μ.real {U : Ω | t < X U} ≤ B * Real.exp (-t / 8))
    (n : ℕ) :
    (∫ U, X U ^ (n+1) ∂μ) ≤ (n+1) * (8^(n+1) * (n.factorial : ℝ)) * B := by
  have hPrimitive (y : ℝ) : (∫ t in (0 : ℝ)..y, (n+1)*t^n) = y^(n+1) := by
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega : n+1 ≠ 0),
      sub_zero, mul_div_cancel₀ _ (by positivity : (n : ℝ)+1 ≠ 0)]
  have hLayer := lintegral_comp_eq_lintegral_meas_lt_mul μ
    (Eventually.of_forall hX₀) hXm.aemeasurable
    (g := fun t => (n+1)*t^n)
    (fun t _ => (continuous_const.mul (continuous_pow n)).intervalIntegrable 0 t)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (by positivity) (pow_nonneg (show 0 ≤ t from ht.le) _))
  simp only [hPrimitive] at hLayer
  have hCompare : (∫⁻ U, ENNReal.ofReal (X U ^ (n+1)) ∂μ) ≤
      ENNReal.ofReal ((n+1) * (8^(n+1) * (n.factorial : ℝ)) * B) := by
    rw [hLayer, ← lintegral_exponential_pow_succ n B hB]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hμt : μ {U : Ω | t < X U} ≠ ⊤ := measure_ne_top μ _
    rw [← ENNReal.ofReal_toReal hμt, ENNReal.ofReal_mul (mul_nonneg hB (Real.exp_pos _).le)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hXt t ht')) _
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun U => pow_nonneg (hX₀ U) _)
    (hXm.pow_const _).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hCompare).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- On a finite measure, a strict exponential tail at scale eight
controls the second moment of a nonnegative measurable real observable. -/
theorem integral_sq_le_of_exponential_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hXm : Measurable X) (hX₀ : ∀ U, 0 ≤ X U) {B : ℝ} (hB : 0 ≤ B)
    (hXt : ∀ t : ℝ, 0 < t → μ.real {U : Ω | t < X U} ≤ B * Real.exp (-t / 8)) :
    (∫ U, X U ^ 2 ∂μ) ≤ 128 * B := by
  simpa [show (1 + 1 : ℝ) * 8^2 = 128 by norm_num] using
    integral_pow_succ_le_of_exponential_tail μ hXm hX₀ hB hXt 1

variable {L : ℕ} [NeZero L] {β : ℝ}
local notation "S" => spatialTorus3D L
local notation "Cfg" => SpatialConfig S

/-- It suffices to certify the exponential tail below the maximal
single-plaquette defect. The strict bad event is empty at and above two. -/
theorem stationary_singleton_tail_le_exp_of_lt_two
    (E : PrincipalEigenpair S β) (q : (spatialTorus3D L).Plaq) {B : ℝ} (hB : 0 ≤ B)
    (hTail : ∀ x : ℝ, 0 < x → x < 2 →
      (groundStateMeasure E).real (badSliceSet {q} x) ≤ B * Real.exp (-β * x / 8)) :
    ∀ x : ℝ, 0 < x → (groundStateMeasure E).real (badSliceSet {q} x) ≤
      B * Real.exp (-β * x / 8) := by
  intro x hx
  by_cases hx₂ : x < 2
  · exact hTail x hx hx₂
  · have he : badSliceSet {q} x = ∅ := by
      ext U
      simp only [badSliceSet, Set.mem_setOf_eq, Finset.mem_singleton, exists_eq_left,
        Set.mem_empty_iff_false, iff_false]
      have hp := (halfReTr_mem_Icc (plaqHolonomy S U q)).1
      linarith only [hp, le_of_not_gt hx₂]
    rw [he, measureReal_empty]
    exact mul_nonneg hB (Real.exp_pos _).le

/-- The raw coupling-rescaled plaquette inherits the integer moment
bounds from the strict stationary singleton Wilson tail. -/
theorem stationary_rescaledBarePlaquetteDefect_moment_le_expTail
    (E : PrincipalEigenpair S β) (hβ : 0 < β)
    (q : (spatialTorus3D L).Plaq) {B : ℝ} (hB : 0 ≤ B)
    (hTail : ∀ x : ℝ, 0 < x → (groundStateMeasure E).real (badSliceSet {q} x) ≤
      B * Real.exp (-β * x / 8)) (n : ℕ) :
    (∫ U, (β * barePlaquetteDefect q U)^(n+1) ∂groundStateMeasure E) ≤
      (n+1) * (8^(n+1) * (n.factorial : ℝ)) * B := by
  let π := groundStateMeasure E
  let X (U : Cfg) := β * barePlaquetteDefect q U
  have hX₀ (U : Cfg) : 0 ≤ X U := by
    change 0 ≤ β * (1 - halfReTr (plaqHolonomy S U q))
    exact mul_nonneg hβ.le (sub_nonneg.mpr (halfReTr_mem_Icc _).2)
  have hXm : Measurable X := measurable_const.mul (barePlaquetteDefect q).measurable'
  have hXt {t : ℝ} (ht : 0 < t) : π.real {U : Cfg | t < X U} ≤
      B * Real.exp (-t / 8) := by
    have hset : {U : Cfg | t < X U} = badSliceSet {q} (t / β) := by
      ext U
      change t < β * barePlaquetteDefect q U ↔
        ∃ p ∈ ({q} : Finset (spatialTorus3D L).Plaq),
          t / β < 1 - halfReTr (plaqHolonomy S U p)
      simp only [Finset.mem_singleton, exists_eq_left]
      change t < β * barePlaquetteDefect q U ↔ t / β < barePlaquetteDefect q U
      rw [div_lt_iff₀ hβ, mul_comm β]
    rw [hset]
    exact (hTail _ (div_pos ht hβ)).trans_eq (by
      congr 2
      field_simp)
  exact integral_pow_succ_le_of_exponential_tail π hXm hX₀ hB (fun _ ht => hXt ht) n

/-- Under the strict stationary singleton Wilson tail, the raw
coupling-rescaled plaquette second moment is bounded by `128 B`. -/
theorem stationary_rescaledBarePlaquetteDefect_secondMoment_le_expTail
    (E : PrincipalEigenpair S β) (hβ : 0 < β)
    (q : (spatialTorus3D L).Plaq) {B : ℝ} (hB : 0 ≤ B)
    (hTail : ∀ x : ℝ, 0 < x → (groundStateMeasure E).real (badSliceSet {q} x) ≤
      B * Real.exp (-β * x / 8)) :
    (∫ U, (β * barePlaquetteDefect q U)^2 ∂groundStateMeasure E) ≤ 128 * B := by
  simpa [show (1 + 1 : ℝ) * 8^2 = 128 by norm_num] using
    stationary_rescaledBarePlaquetteDefect_moment_le_expTail E hβ q hB hTail 1

#print axioms stationary_rescaledBarePlaquetteDefect_secondMoment_le_expTail

/-- The same bound controls the norm after centering under the same
stationary law as the assumed tail. -/
theorem stationary_rescaledCenteredPlaquette_normSq_le_expTail
    (E : PrincipalEigenpair S β) (hβ : 0 < β)
    (q : (spatialTorus3D L).Plaq) {B : ℝ} (hB : 0 ≤ B)
    (hTail : ∀ x : ℝ, 0 < x → (groundStateMeasure E).real (badSliceSet {q} x) ≤
      B * Real.exp (-β * x / 8)) :
    l2NormSq (groundStateMeasure E) (β • centeredBarePlaquetteDefect E q) ≤ 128 * B := by
  let π := groundStateMeasure E
  let D := barePlaquetteDefect q
  let X (U : Cfg) := β * D U
  have hXm : AEMeasurable X π := (measurable_const.mul D.measurable').aemeasurable
  have hV : l2NormSq π (β • centeredBarePlaquetteDefect E q) = variance X π := by
    rw [variance_eq_integral hXm, l2NormSq]
    apply integral_congr_ae (Eventually.of_forall fun U => ?_)
    change (β * (D U - (∫ V, D V ∂π) * 1))^2 = (β * D U - ∫ V, β * D V ∂π)^2
    rw [integral_const_mul, mul_one, mul_sub]
  rw [hV]
  exact (variance_le_expectation_sq hXm.aestronglyMeasurable).trans
    (stationary_rescaledBarePlaquetteDefect_secondMoment_le_expTail E hβ q hB hTail)

/-- A common exponential-tail prefactor yields a common relative
dissipation floor for the same rescaled, centered observable at the
native rounded physical lag. -/
theorem rescaledCenteredPlaquette_relativeDissip_physicalLag_ge_expTail
    (E : PrincipalEigenpair S β) (hβ : 1 ≤ β) (hL : 2 ≤ L)
    (q : (spatialTorus3D L).Plaq) {B : ℝ} (hB : 0 < B)
    (hTail : ∀ x : ℝ, 0 < x → (groundStateMeasure E).real (badSliceSet {q} x) ≤
      B * Real.exp (-β * x / 8)) {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    (3 * (28 * projectedStapleConstant)^2 * (128 * B))⁻¹ *
        l2NormSq (groundStateMeasure E) (β • centeredBarePlaquetteDefect E q) ≤
      doobDissip E (Nat.ceil (s / a)) (β • centeredBarePlaquetteDefect E q) := by
  let C := 3 * (28 * projectedStapleConstant)^2
  have hC : 0 < C := by dsimp [C]; unfold projectedStapleConstant; positivity
  have hP : 0 < 128 * B := by positivity
  have hnorm := stationary_rescaledCenteredPlaquette_normSq_le_expTail E
    (zero_lt_one.trans_le hβ) q hB.le hTail
  calc
    _ ≤ (C * (128 * B))⁻¹ * (128 * B) :=
      mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (mul_nonneg hC.le hP.le))
    _ = 1 / C := by field_simp
    _ ≤ _ := rescaledCenteredPlaquette_doobDissip_physicalLag_ge hβ hL E q ha hs

#print axioms stationary_rescaledCenteredPlaquette_normSq_le_expTail
#print axioms rescaledCenteredPlaquette_relativeDissip_physicalLag_ge_expTail

end

end MathIR.YM.SU2WilsonPlaquetteExponentialTail
