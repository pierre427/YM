import MathIR.YM.SU2MultiscaleSpectralAssemblyBridge

/-!
# Spectral exclusion from selected late Wilson translates

The lower bound on the hard frequency fraction can hold on arbitrarily late
selected translates, with an exponentially decreasing margin. For a margin
`c * exp(-2 δ t)`, the guaranteed spectral hole reaches `M - δ`. The arithmetic
precedent for selecting a favorable scale is `IsPolar.exists_window_sub_mul_le`
in the compact Alpöge proof. Here the two exponential bounds come from the
positive spectral measure of a packet, rather than the arithmetic transform.
-/

open MeasureTheory Set Filter Topology

namespace MathIR.YM.WilsonLateTranslateSpectralExclusion

/-- A single late translate controls all earlier unshifted band weights below
`M - δ`, with a decay exponent given by their distance from that threshold. -/
theorem bandDissip_le_of_hard_fraction_at_translate (ν : Measure ℝ) [IsFiniteMeasure ν]
    {s M δ c u : ℝ} (hs : 0 ≤ s) (hM : 0 < M) (hc : 0 < c) (t : ℕ)
    (hHard : c * Real.exp (-(2 * (t : ℝ) * δ)) * totalDissip ν s t ≤
      totalDissip ν s t - lowFreqDissip ν s M t) :
    bandDissip ν s u ≤ totalDissip ν s 0 / c *
      Real.exp (-(2 * (t : ℝ) * (M - δ - u))) := by
  have hBand := bandDissip_mul_exp_le_totalDissip ν (u := u) hs t
  have hHigh := totalDissip_sub_lowFreqDissip_le ν hs hM t
  have hCoeff : 0 < c * Real.exp (-(2 * (t : ℝ) * δ)) := mul_pos hc (Real.exp_pos _)
  have hBound := (mul_le_mul_of_nonneg_left hBand hCoeff.le).trans (hHard.trans hHigh)
  have hExp : Real.exp (-(2 * (t : ℝ) * (δ + u))) *
      Real.exp (-(2 * (t : ℝ) * (M - δ - u))) = Real.exp (-(2 * (t : ℝ) * M)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  apply le_of_mul_le_mul_left (a := c * Real.exp (-(2 * (t : ℝ) * (δ + u)))) _
    (mul_pos hc (Real.exp_pos _))
  calc
    _ = c * Real.exp (-(2 * (t : ℝ) * δ)) *
        (Real.exp (-(2 * (t : ℝ) * u)) * bandDissip ν s u) := by
          have hArg : -(2 * (t : ℝ) * (δ + u)) =
              -(2 * (t : ℝ) * δ) + -(2 * (t : ℝ) * u) := by ring
          rw [hArg, Real.exp_add]
          ring
    _ ≤ Real.exp (-(2 * (t : ℝ) * M)) * totalDissip ν s 0 := hBound
    _ = _ := by
      rw [← hExp]
      field_simp

open MathIR.YM.SU2MultiscaleSpectralAssembly in
/-- Absolute bounds on one translated variance and reference dissipation give
an initial band bound. Near zero energy, the factor `dissipWeight s u` makes
the variance route sensitive to the small dissipation of soft states. -/
theorem bandDissip_le_of_absolute_translate_bounds (ν : Measure ℝ) [IsFiniteMeasure ν]
    {s u upperVar upperDissip : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (t : ℕ)
    (hVar : varAtTranslate ν t ≤ upperVar)
    (hDissip : totalDissip ν s t ≤ upperDissip) :
    bandDissip ν s u ≤ Real.exp (2 * (t : ℝ) * u) *
      min (dissipWeight s u * upperVar) upperDissip := by
  let kernel := fun E : ℝ => Real.exp (-(2 * (t : ℝ) * E))
  have hBand : Ioc (0 : ℝ) u ⊆ Ici (0 : ℝ) := fun _ h => h.1.le
  have hInt := integrableOn_exp_translate ν t measurableSet_Ioc hBand
  have hWhole := integrableOn_exp_translate ν t measurableSet_Ioi Ioi_subset_Ici_self
  have hIntegrals : (∫ E in Ioc (0 : ℝ) u, kernel E ∂ν) ≤ varAtTranslate ν t := by
    refine setIntegral_mono_set hWhole (Eventually.of_forall fun _ => (Real.exp_pos _).le) ?_
    exact Eventually.of_forall fun _ h => h.1
  have hLocal : kernel u * bandDissip ν s u ≤
      dissipWeight s u * ∫ E in Ioc (0 : ℝ) u, kernel E ∂ν := by
    unfold bandDissip
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_mono_on
      ((integrableOn_dissipWeight ν hs measurableSet_Ioc hBand).const_mul _)
      (hInt.const_mul _) measurableSet_Ioc fun E hE => ?_
    have hKernel : kernel u ≤ kernel E := Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left hE.2
        (mul_nonneg (by norm_num) (Nat.cast_nonneg t))))
    have hWeight : dissipWeight s E ≤ dissipWeight s u := sub_le_sub_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hE.2 hs))) _
    simpa only [mul_comm (dissipWeight s u)] using
      mul_le_mul hKernel hWeight (dissipWeight_nonneg hs hE.1.le) (Real.exp_pos _).le
  have hBoth : kernel u * bandDissip ν s u ≤
      min (dissipWeight s u * upperVar) upperDissip := le_min
    (hLocal.trans (mul_le_mul_of_nonneg_left (hIntegrals.trans hVar)
      (dissipWeight_nonneg hs hu)))
    ((bandDissip_mul_exp_le_totalDissip ν hs t).trans hDissip)
  have hCancel : Real.exp (2 * (t : ℝ) * u) * kernel u = 1 := by
    rw [show kernel u = Real.exp (-(2 * (t : ℝ) * u)) by rfl, ← Real.exp_add]
    simp
  simpa only [← mul_assoc, hCancel, one_mul] using
    mul_le_mul_of_nonneg_left hBoth (Real.exp_pos (2 * (t : ℝ) * u)).le

private theorem measure_Ioo_zero_of_Ioc_zero {ν : Measure ℝ} {m : ℝ}
    (h : ∀ u < m, ν (Ioc (0 : ℝ) u) = 0) : ν (Ioo (0 : ℝ) m) = 0 := by
  let Cut := {q : ℚ // (q : ℝ) < m}
  have hCover : Ioo (0 : ℝ) m = ⋃ q : Cut, Ioc (0 : ℝ) (q.1 : ℝ) := by
    ext E
    simp only [mem_Ioo, mem_iUnion, mem_Ioc]
    constructor
    · rintro ⟨hE, hEm⟩
      obtain ⟨q, hEq, hqm⟩ := exists_rat_btwn hEm
      exact ⟨⟨q, hqm⟩, hE, hEq.le⟩
    · rintro ⟨q, hE, hEq⟩
      exact ⟨hE, hEq.trans_lt q.2⟩
  rw [hCover]
  exact measure_iUnion_null fun q => h q.1 q.2

/-- A cofinal family of translates with hard fraction at least `c * exp(-2 δ t)`
excludes positive spectral weight below `M - δ`. No division by the translated
dissipation is required, so the assertion includes packets with zero dissipation. -/
theorem spectral_hole_of_frequently_hard_fraction (ν : Measure ℝ) [IsFiniteMeasure ν]
    {s M δ c : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ) (hδM : δ < M) (hc : 0 < c)
    (hHard : ∃ᶠ t : ℕ in atTop,
      c * Real.exp (-(2 * (t : ℝ) * δ)) * totalDissip ν s t ≤
        totalDissip ν s t - lowFreqDissip ν s M t) :
    ν (Ioo (0 : ℝ) (M - δ)) = 0 := by
  refine measure_Ioo_zero_of_Ioc_zero fun u hu => ?_
  have hDist : 0 < M - δ - u := sub_pos.mpr hu
  have hZero : bandDissip ν s u = 0 := by
    refine le_antisymm ?_ (bandDissip_nonneg ν hs.le u)
    by_contra! hPos
    have hLinear : Tendsto (fun t : ℕ => -(2 * (M - δ - u)) * (t : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
    have hLimit : Tendsto (fun t : ℕ => totalDissip ν s 0 / c *
        Real.exp (-(2 * (t : ℝ) * (M - δ - u)))) atTop (𝓝 0) := by
      have hEq (t : ℕ) : -(2 * (t : ℝ) * (M - δ - u)) =
          -(2 * (M - δ - u)) * (t : ℝ) := by ring
      simpa only [hEq, mul_zero, Function.comp_apply] using
        (Real.tendsto_exp_atBot.comp hLinear).const_mul (totalDissip ν s 0 / c)
    obtain ⟨t, htHard, htSmall⟩ :=
      (hHard.and_eventually (hLimit.eventually (gt_mem_nhds hPos))).exists
    exact htSmall.not_ge
      (bandDissip_le_of_hard_fraction_at_translate ν hs.le (hδ.trans_lt hδM) hc t htHard)
  unfold bandDissip at hZero
  have hInt := integrableOn_dissipWeight ν hs.le (A := Ioc 0 u) measurableSet_Ioc
    (fun _ h => h.1.le)
  have hNonneg : 0 ≤ᵐ[ν.restrict (Ioc 0 u)] dissipWeight s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with E hE
    exact dissipWeight_nonneg hs.le hE.1.le
  have hAE := (integral_eq_zero_iff_of_nonneg_ae hNonneg hInt).mp hZero
  have hFalse : ∀ᵐ E ∂ν.restrict (Ioc 0 u), False := by
    filter_upwards [hAE, ae_restrict_mem measurableSet_Ioc] with E hEq hE
    exact (dissipWeight_pos hs hE.1).ne' hEq
  rw [ae_iff] at hFalse
  simpa [Measure.restrict_apply_univ] using hFalse

/-- Cofinal hard-fraction bounds at each arbitrarily small exponential cost
recover the full hole to `M`. Both the prefactor and the cofinal set of sample
times can vary with the cost `δ`. -/
theorem spectral_hole_of_subexponential_hard_fraction (ν : Measure ℝ) [IsFiniteMeasure ν]
    {s M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (hHard : ∀ δ ∈ Ioo (0 : ℝ) M, ∃ c > 0, ∃ᶠ t : ℕ in atTop,
      c * Real.exp (-(2 * (t : ℝ) * δ)) * totalDissip ν s t ≤
        totalDissip ν s t - lowFreqDissip ν s M t) :
    ν (Ioo (0 : ℝ) M) = 0 := by
  refine measure_Ioo_zero_of_Ioc_zero fun u hu => ?_
  let δ := (M - max u 0) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [max_lt hu hM]
  have hδM : δ < M := by dsimp [δ]; linarith [le_max_right u 0]
  have huδ : u < M - δ := by dsimp [δ]; linarith [le_max_left u 0]
  obtain ⟨c, hc, hSample⟩ := hHard δ ⟨hδ, hδM⟩
  have hZero := spectral_hole_of_frequently_hard_fraction ν hs hδ.le hδM hc hSample
  have hSub : Ioc (0 : ℝ) u ⊆ Ioo (0 : ℝ) (M - δ) :=
    fun _ hE => ⟨hE.1, hE.2.trans_lt huδ⟩
  exact measure_mono_null hSub hZero

open MathIR.YM.SU2MultiscaleSpectralAssembly in
/-- The Wilson multiscale variance/dissipation estimate on cofinal translates
gives the same sharp rate as an estimate on every translate, for the same
matched spectral measure and the same physical shift. -/
theorem multiscale_frequently_implies_sharp_spectral_hole
    (ν : Measure ℝ) [IsFiniteMeasure ν] {s γ : ℝ}
    (hs : 0 < s) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hSample : ∃ᶠ t : ℕ in atTop, γ * varAtTranslate ν t ≤ totalDissip ν s t) :
    ν (Ioo (0 : ℝ) (sharpMassThreshold s γ)) = 0 ∧
      ∀ {t : ℝ}, 0 ≤ t →
        (∫ E in Ici (0 : ℝ), Real.exp (-(t * E)) ∂ν) - (ν {(0 : ℝ)}).toReal ≤
          (ν (Ici (sharpMassThreshold s γ))).toReal *
            Real.exp (-(t * sharpMassThreshold s γ)) := by
  have hMstar := sharpMassThreshold_pos hs hγ0 hγ1
  have hHole : ν (Ioo (0 : ℝ) (sharpMassThreshold s γ)) = 0 := by
    refine measure_Ioo_zero_of_Ioc_zero fun u hu => ?_
    obtain ⟨m, hm, hmStar⟩ := exists_between (max_lt hu hMstar)
    have hm0 : 0 < m := (le_max_right u 0).trans_lt hm
    have hC : 0 < 1 - dissipWeight s m / γ :=
      sub_pos.mpr ((div_lt_one hγ0).mpr (dissipWeight_lt_of_lt_sharpMassThreshold hs hγ1 hmStar))
    have hBand := spectral_hole_of_frequently_hard_fraction ν hs (δ := 0) le_rfl hm0 hC
      (hSample.mono fun t hVar => by
        have hRel := (multiscale_var_dissip_implies_relative_bound ν hs hγ0 hγ1
          hm0.le hmStar t hVar).2
        simpa [sub_mul] using sub_le_sub_left hRel (totalDissip ν s t))
    have hSub : Ioc (0 : ℝ) u ⊆ Ioo (0 : ℝ) (m - 0) := by
      intro E hE
      exact ⟨hE.1, by simpa using hE.2.trans_lt ((le_max_left u 0).trans_lt hm)⟩
    exact measure_mono_null hSub hBand
  exact ⟨hHole, fun ht => (spectral_hole_implies_exp_correlator_decay ν hMstar ht hHole).2⟩

/-- Atoms at `M - δ` and `M` attain the exponent loss `δ`. Even a bound on every
translate at this exponential cost cannot imply a hole up to a higher threshold. -/
theorem hard_fraction_exponent_loss_sharp {s M δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hδM : δ < M) :
    let ν := Measure.dirac (M - δ) + Measure.dirac M
    (∀ m > M - δ, ν (Ioo (0 : ℝ) m) ≠ 0) ∧
      ∃ c > 0, ∀ t : ℕ,
        c * Real.exp (-(2 * (t : ℝ) * δ)) * totalDissip ν s t ≤
          totalDissip ν s t - lowFreqDissip ν s M t := by
  classical
  let u := M - δ
  have hu : 0 < u := sub_pos.mpr hδM
  have huM : u < M := sub_lt_self _ hδ
  have hM := hu.trans huM
  let ν := Measure.dirac u + Measure.dirac M
  change (∀ m > u, ν (Ioo (0 : ℝ) m) ≠ 0) ∧ _
  constructor
  · intro m hm
    have hAtom : Measure.dirac u (Ioo (0 : ℝ) m) = 1 :=
      Measure.dirac_apply_of_mem ⟨hu, hm⟩
    change (Measure.dirac u + Measure.dirac M) (Ioo (0 : ℝ) m) ≠ 0
    rw [Measure.add_apply, hAtom]
    simp
  · let W := dissipWeight s u + dissipWeight s M
    have hWM := dissipWeight_pos hs hM
    have hWu := dissipWeight_pos hs hu
    have hW : 0 < W := add_pos hWu hWM
    let c := dissipWeight s M / W
    have hc : 0 < c := div_pos hWM hW
    refine ⟨c, hc, fun t => ?_⟩
    change c * Real.exp (-(2 * (t : ℝ) * δ)) * totalDissip ν s t ≤
      totalDissip ν s t - lowFreqDissip ν s M t
    have hPair {A : Set ℝ} (hA : MeasurableSet A) (hSub : A ⊆ Ici 0) :
        (∫ E in A, transDissipWeight s t E ∂ν) =
          (if u ∈ A then transDissipWeight s t u else 0) +
          (if M ∈ A then transDissipWeight s t M else 0) := by
      dsimp [ν]
      rw [Measure.restrict_add, integral_add_measure
        (integrableOn_transDissipWeight _ hs.le t hA hSub)
        (integrableOn_transDissipWeight _ hs.le t hA hSub)]
      rw [setIntegral_dirac' (continuous_transDissipWeight s t).stronglyMeasurable u hA,
        setIntegral_dirac' (continuous_transDissipWeight s t).stronglyMeasurable M hA]
    have hTotal : totalDissip ν s t = transDissipWeight s t u + transDissipWeight s t M := by
      unfold totalDissip
      rw [hPair measurableSet_Ici Subset.rfl]
      simp [hu.le, hM.le]
    have hHigh : totalDissip ν s t - lowFreqDissip ν s M t = transDissipWeight s t M := by
      rw [totalDissip_sub_lowFreqDissip_eq_high ν hs.le hM t,
        hPair measurableSet_Ici (Ici_subset_Ici.mpr hM.le)]
      simp [huM.not_ge]
    have hExpLe : Real.exp (-(2 * (t : ℝ) * M)) ≤ Real.exp (-(2 * (t : ℝ) * u)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) t, huM.le]
    have hBound : totalDissip ν s t ≤ Real.exp (-(2 * (t : ℝ) * u)) * W := by
      rw [hTotal, transDissipWeight, transDissipWeight]
      dsimp [W]
      rw [mul_add]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hExpLe hWM.le) _
    have hExp : Real.exp (-(2 * (t : ℝ) * δ)) * Real.exp (-(2 * (t : ℝ) * u)) =
        Real.exp (-(2 * (t : ℝ) * M)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [u]
      ring
    rw [hHigh]
    calc
      _ ≤ (c * Real.exp (-(2 * (t : ℝ) * δ))) * (Real.exp (-(2 * (t : ℝ) * u)) * W) :=
        mul_le_mul_of_nonneg_left hBound (mul_nonneg hc.le (Real.exp_pos _).le)
      _ = c * W * (Real.exp (-(2 * (t : ℝ) * δ)) * Real.exp (-(2 * (t : ℝ) * u))) := by ring
      _ = transDissipWeight s t M := by
        rw [hExp, show c * W = dissipWeight s M from div_mul_cancel₀ _ hW.ne']
        exact mul_comm _ _

/-- Dissipation from two physical shifts is bounded by dissipation from
their weighted-average shift. All three weights concern the same spectral packet. -/
theorem weighted_totalDissip_le_mean_shift
    (ν : Measure ℝ) [IsFiniteMeasure ν] {a s₁ s₂ : ℝ}
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (t : ℕ) :
    a * totalDissip ν s₁ t + (1 - a) * totalDissip ν s₂ t ≤
      totalDissip ν (a * s₁ + (1 - a) * s₂) t := by
  let ρ := ν.restrict (Ici (0 : ℝ))
  have hb : 0 ≤ 1 - a := sub_nonneg.mpr ha₁
  have hmean : 0 ≤ a * s₁ + (1 - a) * s₂ :=
    add_nonneg (mul_nonneg ha hs₁) (mul_nonneg hb hs₂)
  have h₁ : Integrable (transDissipWeight s₁ t) ρ :=
    integrableOn_transDissipWeight ν hs₁ t measurableSet_Ici subset_rfl
  have h₂ : Integrable (transDissipWeight s₂ t) ρ :=
    integrableOn_transDissipWeight ν hs₂ t measurableSet_Ici subset_rfl
  have hm : Integrable (transDissipWeight (a * s₁ + (1 - a) * s₂) t) ρ :=
    integrableOn_transDissipWeight ν hmean t measurableSet_Ici subset_rfl
  unfold totalDissip
  change a * (∫ E, transDissipWeight s₁ t E ∂ρ) +
      (1 - a) * (∫ E, transDissipWeight s₂ t E ∂ρ) ≤
      ∫ E, transDissipWeight (a * s₁ + (1 - a) * s₂) t E ∂ρ
  calc
    _ = ∫ E, a * transDissipWeight s₁ t E +
        (1 - a) * transDissipWeight s₂ t E ∂ρ := by
      rw [integral_add (h₁.const_mul a) (h₂.const_mul (1 - a)),
        integral_const_mul, integral_const_mul]
    _ ≤ _ := by
      apply integral_mono_ae ((h₁.const_mul a).add (h₂.const_mul (1 - a))) hm
      exact Filter.Eventually.of_forall fun E => by
        have hexp := convexOn_exp.2 (Set.mem_univ (-(s₁ * E)))
          (Set.mem_univ (-(s₂ * E))) ha hb (by ring : a + (1 - a) = 1)
        simp only [smul_eq_mul] at hexp
        have harg : a * (-(s₁ * E)) + (1 - a) * (-(s₂ * E)) =
            -((a * s₁ + (1 - a) * s₂) * E) := by ring
        rw [harg] at hexp
        have hd : a * dissipWeight s₁ E + (1 - a) * dissipWeight s₂ E ≤
            dissipWeight (a * s₁ + (1 - a) * s₂) E := by
          unfold dissipWeight
          linarith
        simp only [Pi.add_apply, transDissipWeight]
        linear_combination
          mul_le_mul_of_nonneg_left hd (Real.exp_pos (-(2 * (t : ℝ) * E))).le

open MathIR.YM.SU2MultiscaleSpectralAssembly in
/-- Two temporal resolutions can contribute to one cofinal Wilson
dissipation estimate. The effective physical shift is their weighted mean. -/
theorem multiscale_frequently_mixed_shifts_implies_spectral_hole
    (ν : Measure ℝ) [IsFiniteMeasure ν] {a s₁ s₂ γ : ℝ}
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hs : 0 < a * s₁ + (1 - a) * s₂)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hSample : ∃ᶠ t : ℕ in atTop, γ * varAtTranslate ν t ≤
      a * totalDissip ν s₁ t + (1 - a) * totalDissip ν s₂ t) :
    ν (Ioo (0 : ℝ) (sharpMassThreshold (a * s₁ + (1 - a) * s₂) γ)) = 0 :=
  (multiscale_frequently_implies_sharp_spectral_hole ν hs hγ0 hγ1
    (hSample.mono fun t ht => ht.trans
      (weighted_totalDissip_le_mean_shift ν ha ha₁ hs₁ hs₂ t))).1

section ExactMixedShift

open MathIR.YM.SU2MultiscaleSpectralAssembly

private theorem totalDissip_eq_integral_Ioi
    (ν : Measure ℝ) [IsFiniteMeasure ν] {s : ℝ} (hs : 0 ≤ s) (t : ℕ) :
    totalDissip ν s t = ∫ E in Ioi (0 : ℝ), transDissipWeight s t E ∂ν := by
  have hsplit : Ici (0 : ℝ) = ({(0 : ℝ)} : Set ℝ) ∪ Ioi 0 := by
    ext E
    simp only [mem_Ici, mem_union, mem_singleton_iff, mem_Ioi]
    constructor
    · intro h
      rcases eq_or_lt_of_le h with he | hp
      · exact Or.inl he.symm
      · exact Or.inr hp
    · rintro (rfl | h)
      · exact le_rfl
      · exact h.le
  have hsingleton : IntegrableOn (transDissipWeight s t)
      ({(0 : ℝ)} : Set ℝ) ν :=
    integrableOn_transDissipWeight ν hs t (measurableSet_singleton 0) (by simp)
  have hpos : IntegrableOn (transDissipWeight s t) (Ioi (0 : ℝ)) ν :=
    integrableOn_transDissipWeight ν hs t measurableSet_Ioi Ioi_subset_Ici_self
  have hdisj : Disjoint ({(0 : ℝ)} : Set ℝ) (Ioi 0) := by
    simp [Set.disjoint_singleton_left]
  unfold totalDissip
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hsingleton hpos]
  have hz : (∫ E in ({(0 : ℝ)} : Set ℝ), transDissipWeight s t E ∂ν) = 0 := by
    simp [transDissipWeight_zero_E]
  rw [hz, zero_add]
private theorem totalDissip_le_translatedVariance
    (ν : Measure ℝ) [IsFiniteMeasure ν] {s : ℝ} (hs : 0 ≤ s) (t : ℕ) :
    totalDissip ν s t ≤ varAtTranslate ν t := by
  rw [totalDissip_eq_integral_Ioi ν hs t]
  unfold varAtTranslate
  have hpos := integrableOn_transDissipWeight ν hs t measurableSet_Ioi Ioi_subset_Ici_self
  refine setIntegral_mono_on hpos
    (integrableOn_exp_translate ν t measurableSet_Ioi Ioi_subset_Ici_self)
    measurableSet_Ioi fun E _ => ?_
  unfold transDissipWeight
  simpa only [mul_one] using
    (mul_le_mul_of_nonneg_left (dissipWeight_le_one s E)
      (Real.exp_pos (-(2 * (t : ℝ) * E))).le)

/-- For the even shift matching an integer translation, the dissipative
read is exactly the difference between two variances of the same packet. -/
theorem totalDissip_double_shift_eq_varAtTranslate_sub
    (ν : Measure ℝ) [IsFiniteMeasure ν] (t n : ℕ) :
    totalDissip ν (2 * (n : ℝ)) t = varAtTranslate ν t - varAtTranslate ν (t + n) := by
  rw [totalDissip_eq_integral_Ioi ν (by positivity) t]
  unfold varAtTranslate
  rw [← integral_sub
    (integrableOn_exp_translate ν t measurableSet_Ioi Ioi_subset_Ici_self)
    (integrableOn_exp_translate ν (t + n) measurableSet_Ioi Ioi_subset_Ici_self)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro E _
  unfold transDissipWeight dissipWeight
  have hexp : Real.exp (-(2 * ((t + n : ℕ) : ℝ) * E)) =
      Real.exp (-(2 * (t : ℝ) * E)) * Real.exp (-(2 * (n : ℝ) * E)) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  simp only [hexp, mul_sub, mul_one]

/-- Positive spectral mass below a cutoff is bounded by the translated
variance of the same packet, including weight arbitrarily close to zero. -/
theorem softBandMass_le_exp_mul_varAtTranslate
    (ν : Measure ℝ) [IsFiniteMeasure ν] (u : ℝ) (t : ℕ) :
    (ν (Ioc (0 : ℝ) u)).toReal ≤ Real.exp (2 * (t : ℝ) * u) * varAtTranslate ν t := by
  let kernel := fun E : ℝ => Real.exp (-(2 * (t : ℝ) * E))
  have hInt : IntegrableOn kernel (Ioc (0 : ℝ) u) ν :=
    integrableOn_exp_translate ν t measurableSet_Ioc (fun _ hE => hE.1.le)
  have hLocal : kernel u * (ν (Ioc (0 : ℝ) u)).toReal ≤
      ∫ E in Ioc (0 : ℝ) u, kernel E ∂ν := by
    rw [← show (∫ _ in Ioc (0 : ℝ) u, kernel u ∂ν) =
        kernel u * (ν (Ioc (0 : ℝ) u)).toReal by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν _))
      hInt measurableSet_Ioc fun E hE => ?_
    exact Real.exp_le_exp.mpr (by nlinarith [hE.2, Nat.cast_nonneg (α := ℝ) t])
  have hWhole : (∫ E in Ioc (0 : ℝ) u, kernel E ∂ν) ≤ varAtTranslate ν t := by
    exact setIntegral_mono_set (integrableOn_exp_translate ν t measurableSet_Ioi Ioi_subset_Ici_self)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall fun _ hE => hE.1)
  have hCancel : Real.exp (2 * (t : ℝ) * u) * kernel u = 1 := by
    dsimp only [kernel]
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simpa only [← mul_assoc, hCancel, one_mul] using
    mul_le_mul_of_nonneg_left (hLocal.trans hWhole) (Real.exp_pos (2 * (t : ℝ) * u)).le

/-- A variance upper endpoint and a dissipation lower endpoint from one
matched even shift give a bound on the undamped positive spectral mass. -/
theorem softBandMass_le_of_double_shift_interval
    (ν : Measure ℝ) [IsFiniteMeasure ν] (u : ℝ) (t n : ℕ)
    {upperVar lowerDissip : ℝ} (hVar : varAtTranslate ν t ≤ upperVar)
    (hDiss : lowerDissip ≤ totalDissip ν (2 * (n : ℝ)) t) :
    (ν (Ioc (0 : ℝ) u)).toReal ≤ Real.exp (2 * ((t + n : ℕ) : ℝ) * u) *
      (upperVar - lowerDissip) := by
  rw [totalDissip_double_shift_eq_varAtTranslate_sub] at hDiss
  exact (softBandMass_le_exp_mul_varAtTranslate ν u (t + n)).trans
    (mul_le_mul_of_nonneg_left (by linarith only [hDiss, hVar]) (Real.exp_pos _).le)

/-- A cofinal sequence of matched even-shift intervals with exponentially
small residual endpoints excludes the soft window. The starting anchor may
vary, and the exponential rate is measured at the end of each shift. -/
theorem spectral_hole_of_frequently_double_shift_interval
    (ν : Measure ℝ) [IsFiniteMeasure ν] (anchor : ℕ → ℕ) (upperVar lowerDissip : ℕ → ℝ)
    {A M : ℝ} (hA : 0 ≤ A)
    (hSample : ∃ᶠ n : ℕ in atTop,
      varAtTranslate ν (anchor n) ≤ upperVar n ∧
      lowerDissip n ≤ totalDissip ν (2 * (n : ℝ)) (anchor n) ∧
      upperVar n - lowerDissip n ≤ A * Real.exp (-(2 * ((anchor n + n : ℕ) : ℝ) * M))) :
    ν (Ioo (0 : ℝ) M) = 0 := by
  refine measure_Ioo_zero_of_Ioc_zero fun u hu => ?_
  have hDist : 0 < M - u := sub_pos.mpr hu
  have hBound := hSample.mono fun n ⟨hV, hD, hErr⟩ => by
    have hBand := softBandMass_le_of_double_shift_interval ν u (anchor n) n hV hD
    calc
      (ν (Ioc (0 : ℝ) u)).toReal ≤
          Real.exp (2 * ((anchor n + n : ℕ) : ℝ) * u) * (upperVar n - lowerDissip n) := hBand
      _ ≤ Real.exp (2 * ((anchor n + n : ℕ) : ℝ) * u) *
          (A * Real.exp (-(2 * ((anchor n + n : ℕ) : ℝ) * M))) :=
        mul_le_mul_of_nonneg_left hErr (Real.exp_pos _).le
      _ = A * Real.exp (-(2 * ((anchor n + n : ℕ) : ℝ) * (M - u))) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
      _ ≤ A * Real.exp (-(2 * (M - u)) * (n : ℝ)) := by
        gcongr
        have han : (n : ℝ) ≤ ((anchor n + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left n (anchor n)
        nlinarith [mul_nonneg (sub_nonneg.mpr han) hDist.le]
  have hLinear : Tendsto (fun n : ℕ => -(2 * (M - u)) * (n : ℝ)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
  have hLimit : Tendsto (fun n : ℕ => A * Real.exp (-(2 * (M - u)) * (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (Real.tendsto_exp_atBot.comp hLinear).const_mul A
  have hZero : (ν (Ioc (0 : ℝ) u)).toReal = 0 := by
    apply le_antisymm _ ENNReal.toReal_nonneg
    by_contra! h
    obtain ⟨n, hn, hn'⟩ := (hBound.and_eventually (hLimit.eventually (gt_mem_nhds h))).exists
    exact hn'.not_ge hn
  exact ((ENNReal.toReal_eq_zero_iff _).mp hZero).resolve_right (measure_ne_top ν _)

private theorem spectral_hole_of_two_shifts_strict_cutoff
    (ν : Measure ℝ) [IsFiniteMeasure ν] {a s₁ s₂ γ M : ℝ}
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hs : 0 < a * s₁ + (1 - a) * s₂) (hM : 0 < M)
    (hcut : a * dissipWeight s₁ M + (1 - a) * dissipWeight s₂ M < γ)
    (hSample : ∃ᶠ t : ℕ in atTop, γ * varAtTranslate ν t ≤
      a * totalDissip ν s₁ t + (1 - a) * totalDissip ν s₂ t) :
    ν (Ioo (0 : ℝ) M) = 0 := by
  let s := a * s₁ + (1 - a) * s₂
  let c := γ - (a * dissipWeight s₁ M + (1 - a) * dissipWeight s₂ M)
  have hc : 0 < c := sub_pos.mpr hcut
  have hb : 0 ≤ 1 - a := sub_nonneg.mpr ha₁
  have h := spectral_hole_of_frequently_hard_fraction ν (M := M) (δ := 0)
    (c := c) hs le_rfl hM hc
  rw [sub_zero] at h
  apply h
  refine hSample.mono fun t ht => ?_
  have hrestrict (r : ℝ) (hr : 0 ≤ r) :
      totalDissip (ν.restrict (Ici M)) r t =
        totalDissip ν r t - lowFreqDissip ν r M t := by
    rw [totalDissip_sub_lowFreqDissip_eq_high ν hr hM]
    unfold totalDissip
    rw [Measure.restrict_restrict measurableSet_Ici,
      inter_eq_right.mpr (Ici_subset_Ici.mpr hM.le)]
  have hhigh := weighted_totalDissip_le_mean_shift (ν.restrict (Ici M))
    ha ha₁ hs₁ hs₂ t
  rw [hrestrict s₁ hs₁, hrestrict s₂ hs₂, hrestrict s hs.le] at hhigh
  have hl₁ := mul_le_mul_of_nonneg_left
    (lowFreqDissip_le_dissipWeight_mul_varAtTranslate ν hs₁ hM.le t) ha
  have hl₂ := mul_le_mul_of_nonneg_left
    (lowFreqDissip_le_dissipWeight_mul_varAtTranslate ν hs₂ hM.le t) hb
  have hsub : c * varAtTranslate ν t ≤ totalDissip ν s t - lowFreqDissip ν s M t := by
    dsimp only [c]
    linarith only [hl₁, hl₂, ht, hhigh]
  simpa using
    (mul_le_mul_of_nonneg_left (totalDissip_le_translatedVariance ν hs.le t) hc.le).trans hsub

/-- The late-time spectral hole reaches the actual two-shift kernel threshold,
including the threshold defined by equality with the dissipation fraction.
The weighted-mean inequality is used on the high-frequency band only. -/
theorem multiscale_frequently_two_shifts_implies_exact_spectral_hole
    (ν : Measure ℝ) [IsFiniteMeasure ν] {a s₁ s₂ γ M : ℝ}
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hs : 0 < a * s₁ + (1 - a) * s₂) (hM : 0 < M)
    (hcut : a * dissipWeight s₁ M + (1 - a) * dissipWeight s₂ M ≤ γ)
    (hSample : ∃ᶠ t : ℕ in atTop, γ * varAtTranslate ν t ≤
      a * totalDissip ν s₁ t + (1 - a) * totalDissip ν s₂ t) :
    ν (Ioo (0 : ℝ) M) = 0 := by
  refine measure_Ioo_zero_of_Ioc_zero fun u hu => ?_
  obtain ⟨m, hm₀, hmM⟩ := exists_between (max_lt hu hM)
  have hm : 0 < m := (le_max_right u 0).trans_lt hm₀
  have hmono (s : ℝ) (hs : 0 ≤ s) : dissipWeight s m ≤ dissipWeight s M := by
    unfold dissipWeight
    exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left hmM.le hs))) _
  have hstrict (a s : ℝ) (ha : 0 ≤ a) (hs : 0 ≤ s) (has : 0 < a * s) :
      a * dissipWeight s m < a * dissipWeight s M := by
    have ha' : 0 < a := by
      by_contra! h
      exact has.not_ge (mul_nonpos_of_nonpos_of_nonneg h hs)
    have hs' : 0 < s := by
      by_contra! h
      exact has.not_ge (mul_nonpos_of_nonneg_of_nonpos ha h)
    unfold dissipWeight
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg
      (mul_lt_mul_of_pos_left hmM hs'))) _) ha'
  have hb : 0 ≤ 1 - a := sub_nonneg.mpr ha₁
  have hsum : a * dissipWeight s₁ m + (1 - a) * dissipWeight s₂ m <
      a * dissipWeight s₁ M + (1 - a) * dissipWeight s₂ M := by
    by_cases h : 0 < a * s₁
    · exact add_lt_add_of_lt_of_le (hstrict a s₁ ha hs₁ h)
        (mul_le_mul_of_nonneg_left (hmono s₂ hs₂) hb)
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hmono s₁ hs₁) ha)
        (hstrict (1 - a) s₂ hb hs₂ (by linarith only [hs, le_of_not_gt h]))
  have hhole := spectral_hole_of_two_shifts_strict_cutoff ν ha ha₁ hs₁ hs₂ hs hm
    (hsum.trans_le hcut) hSample
  have hSub : Ioc (0 : ℝ) u ⊆ Ioo (0 : ℝ) m :=
    fun _ hE => ⟨hE.1, hE.2.trans_lt ((le_max_left u 0).trans_lt hm₀)⟩
  exact measure_mono_null hSub hhole

/-- A reference shift controls the high-frequency dissipation of
any other nonnegative shift, with a factor depending only on the cutoff. -/
theorem reference_weight_mul_highDissip_le
    (ν : Measure ℝ) [IsFiniteMeasure ν] {r s M : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hM : 0 < M) (t : ℕ) :
    dissipWeight r M * (totalDissip ν s t - lowFreqDissip ν s M t) ≤
      totalDissip ν r t - lowFreqDissip ν r M t := by
  rw [totalDissip_sub_lowFreqDissip_eq_high ν hs hM,
    totalDissip_sub_lowFreqDissip_eq_high ν hr hM, ← integral_const_mul]
  have hsub : Ici M ⊆ Ici (0 : ℝ) := Ici_subset_Ici.mpr hM.le
  refine setIntegral_mono_on
    ((integrableOn_transDissipWeight ν hs t measurableSet_Ici hsub).const_mul _)
    (integrableOn_transDissipWeight ν hr t measurableSet_Ici hsub)
    measurableSet_Ici fun E hE => ?_
  have hw : dissipWeight r M ≤ dissipWeight r E := by
    unfold dissipWeight
    exact sub_le_sub_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left hE hr))) _
  have hprod : dissipWeight r M * dissipWeight s E ≤ dissipWeight r E :=
    (mul_le_mul_of_nonneg_left (dissipWeight_le_one s E)
      (dissipWeight_nonneg hr hM.le)).trans (by simpa using hw)
  unfold transDissipWeight
  simpa only [mul_left_comm] using
    mul_le_mul_of_nonneg_left hprod (Real.exp_pos (-(2 * (t : ℝ) * E))).le

/-- Among the positive-weight shifts, one has signed dissipation excess at least
the weighted excess of the whole window. The cutoff kernel is evaluated at
the same shift as the dissipation. -/
theorem exists_shift_ge_weighted_cutoff_excess
    {ι : Type*} (ν : Measure ℝ) [IsFiniteMeasure ν] (window : Finset ι)
    (weight shift : ι → ℝ) (M : ℝ) (t : ℕ)
    (hw : ∀ i ∈ window, 0 ≤ weight i)
    (hsum : (∑ i ∈ window, weight i) = 1) :
    ∃ i ∈ window, 0 < weight i ∧
      (∑ j ∈ window, weight j *
        (totalDissip ν (shift j) t - dissipWeight (shift j) M * varAtTranslate ν t)) ≤
      totalDissip ν (shift i) t - dissipWeight (shift i) M * varAtTranslate ν t := by
  let excess (i : ι) :=
    totalDissip ν (shift i) t - dissipWeight (shift i) M * varAtTranslate ν t
  let mean := ∑ i ∈ window, weight i * excess i
  change ∃ i ∈ window, 0 < weight i ∧ mean ≤ excess i
  by_contra! h
  obtain ⟨i, hi, hwi⟩ := (Finset.sum_pos_iff_of_nonneg hw).mp (hsum.symm ▸ zero_lt_one)
  have hterm (j : ι) (hj : j ∈ window) : weight j * excess j ≤ weight j * mean := by
    rcases (hw j hj).eq_or_lt with hzero | hpos
    · simp [← hzero]
    · exact mul_le_mul_of_nonneg_left (h j hj hpos).le hpos.le
  have hlt : mean < ∑ j ∈ window, weight j * mean :=
    Finset.sum_lt_sum hterm ⟨i, hi, mul_lt_mul_of_pos_left (h i hi hwi) hwi⟩
  rw [← Finset.sum_mul, hsum, one_mul] at hlt
  exact (lt_irrefl mean) hlt

private theorem adaptive_single_shift_sample_hard_fraction
    (ν : Measure ℝ) [IsFiniteMeasure ν] (t : ℕ)
    {r s M margin : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hM : 0 < M)
    (hmargin : 0 ≤ margin)
    (hExcess : (dissipWeight s M + margin) * varAtTranslate ν t ≤ totalDissip ν s t) :
    margin * dissipWeight r M * totalDissip ν r t ≤
      totalDissip ν r t - lowFreqDissip ν r M t := by
  have hW := dissipWeight_pos hr hM
  have hLow := lowFreqDissip_le_dissipWeight_mul_varAtTranslate ν hs hM.le t
  have hMargin : margin * varAtTranslate ν t ≤
      totalDissip ν s t - lowFreqDissip ν s M t := by
    linarith only [hExcess, hLow]
  have hRef := mul_le_mul_of_nonneg_right (totalDissip_le_translatedVariance ν hr.le t) hmargin
  calc
    _ ≤ dissipWeight r M * (margin * varAtTranslate ν t) := by
      linear_combination mul_le_mul_of_nonneg_left hRef hW.le
    _ ≤ _ := (mul_le_mul_of_nonneg_left hMargin hW.le).trans
      (reference_weight_mul_highDissip_le ν hr.le hs hM t)

private theorem exists_shift_cutoff_excess_of_adaptive_sample
    {ι : Type*} (ν : Measure ℝ) [IsFiniteMeasure ν]
    (window : Finset ι) (weight shift : ι → ℝ) (t : ℕ)
    {M γ margin : ℝ}
    (hpos : ∀ i ∈ window, 0 ≤ weight i ∧ 0 ≤ shift i)
    (hsum : (∑ i ∈ window, weight i) = 1)
    (hvar : γ * varAtTranslate ν t ≤ ∑ i ∈ window, weight i * totalDissip ν (shift i) t)
    (hslack : (∑ i ∈ window, weight i * dissipWeight (shift i) M) + margin ≤ γ) :
    ∃ s : ℝ, 0 ≤ s ∧
      (dissipWeight s M + margin) * varAtTranslate ν t ≤ totalDissip ν s t := by
  obtain ⟨i, hi, _, hbest⟩ := exists_shift_ge_weighted_cutoff_excess
    ν window weight shift M t (fun j hj => (hpos j hj).1) hsum
  refine ⟨shift i, (hpos i hi).2, ?_⟩
  simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul] at hbest
  have hGap := mul_le_mul_of_nonneg_right hslack (varAtTranslate_nonneg ν t)
  linarith only [hvar, hGap, hbest]

/-- At a sample with positive variance, the exponentially small margin
itself bounds the shift. With zero exponent loss this is a uniform bound
independent of the translation time. -/
theorem shift_le_of_cutoff_excess
    (ν : Measure ℝ) [IsFiniteMeasure ν] {s M δ c : ℝ}
    (hs : 0 ≤ s) (hM : 0 < M) (hc : 0 < c) (t : ℕ)
    (hV : 0 < varAtTranslate ν t)
    (hExcess : (dissipWeight s M + c * Real.exp (-(2 * (t : ℝ) * δ))) *
      varAtTranslate ν t ≤ totalDissip ν s t) :
    s ≤ (2 * (t : ℝ) * δ - Real.log c) / M := by
  have hKernel : dissipWeight s M + c * Real.exp (-(2 * (t : ℝ) * δ)) ≤ 1 := by
    apply le_of_mul_le_mul_right _ hV
    simpa only [one_mul] using hExcess.trans (totalDissip_le_translatedVariance ν hs t)
  have hSurvival : c * Real.exp (-(2 * (t : ℝ) * δ)) ≤ Real.exp (-(s * M)) := by
    unfold dissipWeight at hKernel
    linarith only [hKernel]
  rw [← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp] at hSurvival
  apply (le_div_iff₀ hM).2
  linarith only [hSurvival]

/-- A mixed sample of a packet with positive variance always supplies a
single shift obeying the same signed margin and its resulting shift bound. -/
theorem exists_bounded_shift_of_adaptive_sample
    {ι : Type*} (ν : Measure ℝ) [IsFiniteMeasure ν]
    (window : Finset ι) (weight shift : ι → ℝ) (t : ℕ)
    {M γ δ c : ℝ} (hM : 0 < M) (hc : 0 < c) (hV : 0 < varAtTranslate ν t)
    (hpos : ∀ i ∈ window, 0 ≤ weight i ∧ 0 ≤ shift i)
    (hsum : (∑ i ∈ window, weight i) = 1)
    (hvar : γ * varAtTranslate ν t ≤ ∑ i ∈ window, weight i * totalDissip ν (shift i) t)
    (hslack : (∑ i ∈ window, weight i * dissipWeight (shift i) M) +
      c * Real.exp (-(2 * (t : ℝ) * δ)) ≤ γ) :
    ∃ s ∈ Icc (0 : ℝ) ((2 * (t : ℝ) * δ - Real.log c) / M),
      (dissipWeight s M + c * Real.exp (-(2 * (t : ℝ) * δ))) *
        varAtTranslate ν t ≤ totalDissip ν s t := by
  obtain ⟨s, hs, hExcess⟩ :=
    exists_shift_cutoff_excess_of_adaptive_sample ν window weight shift t hpos hsum hvar hslack
  exact ⟨s, ⟨hs, shift_le_of_cutoff_excess ν hs hM hc t hV hExcess⟩, hExcess⟩

/-- One shift at each sampled translate suffices if its signed excess above
its own cutoff kernel meets the common exponential margin. The shifts can
vary with the translate. The hypothesis can be checked without supplying a
shift bound, which follows from the margin when the variance is positive. -/
theorem multiscale_frequently_adaptive_shift_cutoff_excess_implies_spectral_hole
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    {M δ c : ℝ} (hδ : 0 ≤ δ) (hδM : δ < M) (hc : 0 < c)
    (hSample : ∃ᶠ t : ℕ in atTop, ∃ s : ℝ, 0 ≤ s ∧
      (dissipWeight s M + c * Real.exp (-(2 * (t : ℝ) * δ))) * varAtTranslate ν t ≤
        totalDissip ν s t) :
    ν (Ioo (0 : ℝ) (M - δ)) = 0 := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, 0 < r := ⟨1, one_pos⟩
  have hM : 0 < M := hδ.trans_lt hδM
  have hW : 0 < dissipWeight r M := dissipWeight_pos hr hM
  apply spectral_hole_of_frequently_hard_fraction ν hr hδ hδM (mul_pos hc hW)
  refine hSample.mono fun t ⟨s, hs, hExcess⟩ => ?_
  have hHard := adaptive_single_shift_sample_hard_fraction ν t hr hs hM
    (mul_nonneg hc.le (Real.exp_pos _).le) hExcess
  simpa only [mul_assoc, mul_left_comm (dissipWeight r M)] using hHard

/-- One translate bounds the unshifted soft-band dissipation using upper and
lower endpoints for the matched variance and shift dissipations. The
endpoints can come from a joint uncertainty region with simultaneous coverage. -/
theorem bandDissip_le_of_adaptive_shift_interval_sample
    {ι : Type*} (ν : Measure ℝ) [IsFiniteMeasure ν]
    (windows : Finset ι) (weight shift lowerDissip : ι → ℝ) (t : ℕ)
    {r M u margin upperVar : ℝ} (hr : 0 < r) (hM : 0 < M) (hmargin : 0 < margin)
    (hpos : ∀ i ∈ windows, 0 ≤ weight i ∧ 0 ≤ shift i)
    (hsum : (∑ i ∈ windows, weight i) = 1)
    (hVar : varAtTranslate ν t ≤ upperVar)
    (hDiss : ∀ i ∈ windows, lowerDissip i ≤ totalDissip ν (shift i) t)
    (hSample : ((∑ i ∈ windows, weight i * dissipWeight (shift i) M) + margin) *
      upperVar ≤ ∑ i ∈ windows, weight i * lowerDissip i) :
    bandDissip ν r u ≤ totalDissip ν r 0 / (margin * dissipWeight r M) *
      Real.exp (-(2 * (t : ℝ) * (M - u))) := by
  let γ := (∑ i ∈ windows, weight i * dissipWeight (shift i) M) + margin
  have hγ : 0 ≤ γ := add_nonneg
    (Finset.sum_nonneg fun i hi => mul_nonneg (hpos i hi).1
      (dissipWeight_nonneg (hpos i hi).2 hM.le)) hmargin.le
  have hvar : γ * varAtTranslate ν t ≤
      ∑ i ∈ windows, weight i * totalDissip ν (shift i) t :=
    ((mul_le_mul_of_nonneg_left hVar hγ).trans hSample).trans
      (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hDiss i hi) (hpos i hi).1)
  obtain ⟨s, hs, hExcess⟩ :=
    exists_shift_cutoff_excess_of_adaptive_sample ν windows weight shift t hpos hsum hvar le_rfl
  have hHard := adaptive_single_shift_sample_hard_fraction ν t hr hs hM hmargin.le hExcess
  have hHardZero : (margin * dissipWeight r M) * Real.exp (-(2 * (t : ℝ) * 0)) *
      totalDissip ν r t ≤ totalDissip ν r t - lowFreqDissip ν r M t := by
    simpa only [mul_zero, neg_zero, Real.exp_zero, mul_one] using hHard
  simpa only [sub_zero] using bandDissip_le_of_hard_fraction_at_translate ν (u := u)
    hr.le hM (mul_pos hmargin (dissipWeight_pos hr hM)) t hHardZero

/-- The late translates may use different finite mixtures of nonnegative
physical shifts. A margin c·exp(-2tδ) over the weighted cutoff kernel gives a
hole below M−δ on one matched spectral measure. The mixture supplies a
single shift with the same signed margin at each sample. -/
theorem multiscale_frequently_adaptive_shifts_implies_spectral_hole
    {ι : Type*} (ν : Measure ℝ) [IsFiniteMeasure ν]
    (windows : ℕ → Finset ι) (weight shift : ℕ → ι → ℝ)
    {M δ c γ : ℝ} (hδ : 0 ≤ δ) (hδM : δ < M) (hc : 0 < c)
    (hSample : ∃ᶠ t : ℕ in atTop,
      (∀ i ∈ windows t, 0 ≤ weight t i ∧ 0 ≤ shift t i) ∧
      (∑ i ∈ windows t, weight t i) = 1 ∧
      γ * varAtTranslate ν t ≤
        ∑ i ∈ windows t, weight t i * totalDissip ν (shift t i) t ∧
      (∑ i ∈ windows t, weight t i * dissipWeight (shift t i) M) +
        c * Real.exp (-(2 * (t : ℝ) * δ)) ≤ γ) :
    ν (Ioo (0 : ℝ) (M - δ)) = 0 := by
  apply multiscale_frequently_adaptive_shift_cutoff_excess_implies_spectral_hole
    ν hδ hδM hc
  refine hSample.mono fun t ⟨hpos, hsum, hvar, hslack⟩ => ?_
  exact exists_shift_cutoff_excess_of_adaptive_sample
    ν (windows t) (weight t) (shift t) t hpos hsum hvar hslack

#print axioms softBandMass_le_of_double_shift_interval
#print axioms spectral_hole_of_frequently_double_shift_interval
#print axioms totalDissip_double_shift_eq_varAtTranslate_sub
#print axioms shift_le_of_cutoff_excess
#print axioms exists_bounded_shift_of_adaptive_sample
#print axioms bandDissip_le_of_adaptive_shift_interval_sample
#print axioms exists_shift_ge_weighted_cutoff_excess
#print axioms multiscale_frequently_adaptive_shift_cutoff_excess_implies_spectral_hole
#print axioms multiscale_frequently_adaptive_shifts_implies_spectral_hole

end ExactMixedShift

#print axioms multiscale_frequently_two_shifts_implies_exact_spectral_hole

#print axioms weighted_totalDissip_le_mean_shift
#print axioms multiscale_frequently_mixed_shifts_implies_spectral_hole

#print axioms bandDissip_le_of_absolute_translate_bounds
#print axioms bandDissip_le_of_hard_fraction_at_translate
#print axioms spectral_hole_of_frequently_hard_fraction
#print axioms spectral_hole_of_subexponential_hard_fraction
#print axioms multiscale_frequently_implies_sharp_spectral_hole
#print axioms hard_fraction_exponent_loss_sharp

end MathIR.YM.WilsonLateTranslateSpectralExclusion
