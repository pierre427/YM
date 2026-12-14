import NovemberBridge.NativeWardTraceLowEnergy
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-! Positive-anchor compact reference measures of the native Ward phases.
Their power moments are exact shifted point returns and their signed test
has the same quartic bound as the original momentum-space measure. -/

set_option autoImplicit false
noncomputable section

namespace NovemberBridge.NativeWardTraceCompactMeasure

open YM YM.Boundary YM.Spec YM.EveryPhase YM.TraceExtension
  NovemberBridge.NativeWardTraceLowEnergy MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

/-- The energy multiplier at physical stride `τ`, clipped at zero energy. -/
def traceRatio (τ : ℝ) (q : E4) : ℝ := Real.exp (-τ * max 0 (time q))

theorem traceRatio_continuous (τ : ℝ) : Continuous (traceRatio τ) := by
  unfold traceRatio time
  exact Real.continuous_exp.comp (continuous_const.mul
    (continuous_const.max (PiLp.continuous_apply 2 _ timeAxis)))

theorem traceRatio_mem_Icc {τ : ℝ} (hτ : 0 ≤ τ) (q : E4) :
    traceRatio τ q ∈ Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ) (le_max_left _ _))⟩

/-- The positive-anchor trace measure pushed to the compact ratio space. -/
def traceCompactMeasure (μ : Measure E4) (t τ : ℝ) : Measure ℝ :=
  (OS.Semigroup.transform timeAxis (2 * t) μ).map (traceRatio τ)

theorem traceCompactMeasure_support (μ : Measure E4) (t : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    traceCompactMeasure μ t τ (Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [traceCompactMeasure, Measure.map_apply (traceRatio_continuous τ).measurable
    isClosed_Icc.measurableSet.compl]
  have hpre : traceRatio τ ⁻¹' (Icc (0 : ℝ) 1)ᶜ = ∅ := by
    ext x
    exact iff_false_intro (fun h => h (traceRatio_mem_Icc hτ x))
  rw [hpre, measure_empty]

theorem traceCompactMeasure_isFinite (μ : Measure E4) (t τ : ℝ)
    [IsFiniteMeasure (OS.Semigroup.transform timeAxis (2 * t) μ)] :
    IsFiniteMeasure (traceCompactMeasure μ t τ) := by
  unfold traceCompactMeasure
  infer_instance

theorem integral_traceCompactMeasure_eq {μ : Measure E4} {t τ : ℝ} (hτ : 0 ≤ τ)
    {f : ℝ → ℝ} (hf : Continuous f) (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) :
    (∫ x, f x ∂traceCompactMeasure μ t τ) =
      (∫⁻ q, ENNReal.ofReal (Real.exp (-(2 * t) * time q) * f (traceRatio τ q)) ∂μ).toReal := by
  have hφ := traceRatio_continuous τ
  unfold traceCompactMeasure
  rw [integral_map hφ.measurable.aemeasurable hf.aestronglyMeasurable]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun q => hpos _ (traceRatio_mem_Icc hτ q))
    (hf.comp hφ).aestronglyMeasurable]
  unfold OS.Semigroup.transform
  have hWeight : Measurable (fun q => (OS.Semigroup.descent timeAxis (2 * t) q : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp (OS.Semigroup.measurable timeAxis (2 * t))
  have hTest : Measurable (fun q => ENNReal.ofReal (f (traceRatio τ q))) :=
    (hf.comp hφ).measurable.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul μ hWeight hTest]
  congr 1
  apply lintegral_congr
  intro q
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hcoe : ENNReal.ofReal (Real.exp (-(2 * t) * time q)) =
      (OS.Semigroup.descent timeAxis (2 * t) q : ℝ≥0∞) := by
    change ENNReal.ofReal (OS.Semigroup.descent timeAxis (2 * t) q : ℝ) = _
    exact ENNReal.ofReal_coe_nnreal
  rw [hcoe]

/-- The late power moment on compact forward ratios converges to the
mass of the endpoint at one. -/
theorem integral_pow_tendsto_one_atom (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ν (Icc (0 : ℝ) 1)ᶜ = 0) :
    Tendsto (fun k : ℕ => ∫ x, x ^ k ∂ν) atTop (𝓝 (ν.real {1})) := by
  have hsupport : ∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 1 := ae_iff.mpr hν
  rw [show ν.real {1} = ∫ x, ({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) x ∂ν by
    rw [integral_indicator (measurableSet_singleton 1)]; simp [Measure.real]]
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun (k : ℕ) (x : ℝ) => x ^ k) (fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · exact Eventually.of_forall fun k => (continuous_id.pow k).aestronglyMeasurable
  · exact Eventually.of_forall fun k => hsupport.mono fun x hx => by
      rw [Real.norm_of_nonneg (pow_nonneg hx.1 _)]
      exact pow_le_one₀ hx.1 hx.2
  · filter_upwards [hsupport] with x hx
    by_cases h : x = 1
    · subst x
      simp only [mem_singleton_iff, indicator_of_mem, one_pow]
      exact tendsto_const_nhds
    · rw [indicator_of_notMem (fun hx => h (mem_singleton_iff.mp hx))]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one hx.1 (lt_of_le_of_ne hx.2 h)

/-- The compact ratio atom at one is the undamped zero-energy atom.
The forward support excludes negative energies, and the time anchor
has unit weight at zero. -/
theorem traceCompactMeasure_apply_one {μ : Measure E4} {t τ : ℝ}
    (hcone : μ Mink.coneᶜ = 0) (hτ : 0 < τ) :
    traceCompactMeasure μ t τ {1} = μ zeroE := by
  rw [traceCompactMeasure, Measure.map_apply (traceRatio_continuous τ).measurable
    (measurableSet_singleton 1), OS.Semigroup.transform,
    withDensity_apply _ ((traceRatio_continuous τ).measurable (measurableSet_singleton 1)),
    ← lintegral_indicator ((traceRatio_continuous τ).measurable (measurableSet_singleton 1)),
    ← setLIntegral_one, ← lintegral_indicator zeroE_m]
  have hconeAE : ∀ᵐ q ∂μ, q ∈ Mink.cone := ae_iff.mpr hcone
  apply lintegral_congr_ae
  filter_upwards [hconeAE] with q hq
  have hE : 0 ≤ time q := (norm_nonneg _).trans hq
  have hmem : q ∈ traceRatio τ ⁻¹' {1} ↔ q ∈ zeroE := by
    change Real.exp (-τ * max 0 (time q)) = 1 ↔ time q = 0
    rw [max_eq_right hE, Real.exp_eq_one_iff, mul_eq_zero]
    simp [hτ.ne']
  by_cases hz : q ∈ zeroE
  · rw [indicator_of_mem (hmem.mpr hz), indicator_of_mem hz]
    have hz' : time q = 0 := hz
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal (Real.exp (-(2 * t) * time q)) = 1
    simp [hz']
  · rw [indicator_of_notMem (fun h => hz (hmem.mp h)), indicator_of_notMem hz]

#print axioms integral_pow_tendsto_one_atom
#print axioms traceCompactMeasure_apply_one

theorem integral_traceCompactMeasure_pow {μ : Measure E4} (hcone : μ Mink.coneᶜ = 0)
    (t : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ) :
    (∫ x, x ^ n ∂traceCompactMeasure μ t τ) =
      (OS.Semigroup.transform timeAxis (2 * t + (n : ℝ) * τ) μ).real univ := by
  have hf : Continuous (fun x : ℝ => x ^ n) := continuous_id.pow n
  rw [integral_traceCompactMeasure_eq hτ hf (fun x hx => pow_nonneg hx.1 _)]
  unfold Measure.real OS.Semigroup.transform
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  congr 1
  apply lintegral_congr_ae
  have hconeAE : ∀ᵐ q ∂μ, q ∈ Mink.cone := by rw [ae_iff]; exact hcone
  filter_upwards [hconeAE] with q hq
  have hE : 0 ≤ time q := (norm_nonneg _).trans hq
  rw [traceRatio, max_eq_right hE, ← Real.exp_nat_mul, ← Real.exp_add]
  rw [show -(2 * t) * time q + (n : ℝ) * (-τ * time q) =
    -(2 * t + (n : ℝ) * τ) * time q by ring]
  change ENNReal.ofReal (OS.Semigroup.descent timeAxis (2 * t + (n : ℝ) * τ) q : ℝ) = _
  exact ENNReal.ofReal_coe_nnreal

theorem integral_traceCompactMeasure_signed_le_bound {μ : Measure E4} {t τ M K : ℝ}
    (hτ : 0 ≤ τ) (hK : 0 ≤ K)
    (h : anchoredSignedTraceIntegral μ t τ M ≤ ENNReal.ofReal (K)) :
    (∫ x, max 0 ((x ^ 2 - Real.exp (-(2 * τ * M))) * (1 - x))
      ∂traceCompactMeasure μ t τ) ≤ K := by
  let f (x : ℝ) := max 0 ((x ^ 2 - Real.exp (-(2 * τ * M))) * (1 - x))
  have hf : Continuous f := continuous_const.max
    (((continuous_id.pow 2).sub continuous_const).mul (continuous_const.sub continuous_id))
  change (∫ x, f x ∂traceCompactMeasure μ t τ) ≤ _
  rw [integral_traceCompactMeasure_eq hτ hf (fun _ _ => le_max_left _ _)]
  have he : (∫⁻ q, ENNReal.ofReal (Real.exp (-(2 * t) * time q) * f (traceRatio τ q)) ∂μ) =
      anchoredSignedTraceIntegral μ t τ M := by
    unfold anchoredSignedTraceIntegral
    simp only [clippedSignedTraceTest_eq_fourOffset]
    rfl
  rw [he]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hK)

theorem integral_traceCompactMeasure_signed_le {μ : Measure E4} {t τ M B : ℝ}
    (hτ : 0 ≤ τ) (hB : 0 ≤ B)
    (h : anchoredSignedTraceIntegral μ t τ M ≤ ENNReal.ofReal (B * τ ^ 2 * M ^ 4 / 2)) :
    (∫ x, max 0 ((x ^ 2 - Real.exp (-(2 * τ * M))) * (1 - x))
      ∂traceCompactMeasure μ t τ) ≤ B * τ ^ 2 * M ^ 4 / 2 :=
  integral_traceCompactMeasure_signed_le_bound hτ (by positivity) h

#print axioms integral_traceCompactMeasure_pow
#print axioms integral_traceCompactMeasure_signed_le

variable {G : Gauge} {C : Family G} {p : Extraction.Order} {S : Table C.book}

/-- The compact moment at degree n is the original trace return at the
anchor plus n steps of positive physical time. -/
theorem integral_traceCompactMeasure_pow_eq_nativePoint
    (F : Final C p S) (i : F.α.space.X) {μ : Measure E4} (hμ : μ Mink.coneᶜ = 0)
    (hPoint : ∀ u : ℝ≥0, 0 < u →
      S.useAt (F.α.ensemble i) (opposed (2 * (u : ℝ))) (fun _ => ⟨4, center F⟩) =
        (↑(((OS.Semigroup.transform timeAxis (2 * (u : ℝ)) μ).real Set.univ : ℝ)) : ℂ))
    {t τ : ℝ≥0} (ht : 0 < t) (n : ℕ) :
    (∫ x, x ^ n ∂traceCompactMeasure μ t τ) =
      (S.useAt (F.α.ensemble i) (opposed (2 * (t : ℝ) + n * (τ : ℝ)))
        (fun _ => ⟨4, center F⟩)).re := by
  rw [integral_traceCompactMeasure_pow hμ _ (by positivity)]
  let u : ℝ≥0 := t + (n : ℝ≥0) * τ / 2
  have hu : 0 < u := by dsimp [u]; positivity
  have huEq : 2 * (u : ℝ) = 2 * (t : ℝ) + n * (τ : ℝ) := by
    dsimp [u]
    push_cast
    ring
  have h := congrArg Complex.re (hPoint u hu)
  rw [huEq] at h
  exact h.symm

/-- One compact measure per native phase supplies every moment of the
same anchored trace return. The small-threshold signed-test constant is
chosen once across phases. -/
theorem exists_tracePhaseCompact_family (F : Final C p S) (L : Almanac F) (hL : Completed F L)
    {t τ : ℝ≥0} (ht : 0 < t) (hτ : 0 < τ) :
    ∃ (B M₀ : ℝ) (ν : F.α.space.X → FiniteMeasure ℝ),
      0 ≤ B ∧ 0 < M₀ ∧
      (∀ i, (ν i : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0) ∧
      (∀ (i : F.α.space.X) (n : ℕ),
        (∫ x, x ^ n ∂(ν i : Measure ℝ)) =
          (S.useAt (F.α.ensemble i) (opposed (2 * (t : ℝ) + n * (τ : ℝ)))
            (fun _ => ⟨4, YM.TraceExtension.center F⟩)).re) ∧
      (∀ (i : F.α.space.X) (M : ℝ), M ∈ Ioc (0 : ℝ) M₀ →
        (∫ x, max 0 ((x ^ 2 - Real.exp (-(2 * (τ : ℝ) * M))) * (1 - x))
          ∂(ν i : Measure ℝ)) ≤ B * (τ : ℝ) ^ 2 * M ^ 4 / 2) := by
  choose μ hTemp hμ hProbe hfinite hPoint using
    fun i => tracePhaseMeasure_withFiniteDamping F L hL i
  let ν (i : F.α.space.X) : FiniteMeasure ℝ :=
    ⟨traceCompactMeasure (μ i) t τ, by
      haveI := hfinite i t ht
      exact traceCompactMeasure_isFinite (μ i) t τ⟩
  obtain ⟨B, M₀, hB, hM₀, hquartic⟩ := uniform_tracePhase_signedIntegral F L hL
  refine ⟨B, M₀, ν, hB, hM₀,
    fun i => traceCompactMeasure_support (μ i) t (by positivity), ?_, ?_⟩
  · exact fun i n => integral_traceCompactMeasure_pow_eq_nativePoint F i (hμ i) (hPoint i) ht n
  · intro i M hM
    have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
    have hτ' : 0 < (τ : ℝ) := by exact_mod_cast hτ
    exact integral_traceCompactMeasure_signed_le hτ'.le hB
      (hquartic i (μ i) (hμ i) (hProbe i) t τ M ht' hτ' hM)

#print axioms exists_tracePhaseCompact_family

end NovemberBridge.NativeWardTraceCompactMeasure
