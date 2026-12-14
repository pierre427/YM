import NovemberBridge.NativeWardMatchedWindow

/-! The positive signed Wilson window controls the unweighted marked
transition mass in compact bands strictly inside its physical threshold. -/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.NativeWardForwardBandMass

open YM YM.Boundary YM.EveryPhase YM.TraceExtension MeasureTheory Set Filter
open NativeWardTraceLowEnergy NativeWardTraceCompactMeasure
open NativeWardMatchedWindow NativeWardTraceWord WilsonClippedWindowMeasure
  WilsonThermalTransitionWindow ReflectedSlabTransferTrace WilsonComplexSlabThermalDecrement
open MathIR.YM.ContinuumBernsteinWidderSpectralBridge
open MathIR.YM.OsterwalderSeiler
open scoped NNReal ENNReal Topology

/-- At stride τ, physical forward increments between L and U correspond
to this closed interval of clipped transfer ratios. -/
def forwardRatioBand (τ L U : ℝ) : Set ℝ :=
  Icc (Real.exp (-τ * U)) (Real.exp (-τ * L))

/-- A uniform lower bound on the signed test over the interior band. -/
def forwardRatioBandCoefficient (τ L U M : ℝ) : ℝ :=
  (Real.exp (-(2 * τ * U)) - Real.exp (-(2 * τ * M))) *
    (1 - Real.exp (-τ * L))

theorem forwardRatioBandCoefficient_pos {τ L U M : ℝ}
    (hτ : 0 < τ) (hL : 0 < L) (hU : U < M) :
    0 < forwardRatioBandCoefficient τ L U M := by
  apply mul_pos
  · apply sub_pos.mpr
    exact Real.exp_lt_exp.mpr (by nlinarith only [mul_pos hτ (sub_pos.mpr hU)])
  · exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hτ) hL))

private theorem exp_neg_mul_sq (τ E : ℝ) :
    (Real.exp (-τ * E)) ^ 2 = Real.exp (-(2 * τ * E)) := by
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

theorem forwardRatioBandCoefficient_le_signed {τ L U M x : ℝ}
    (hτ : 0 < τ) (hL : 0 < L) (hU : U < M)
    (hx : x ∈ forwardRatioBand τ L U) :
    forwardRatioBandCoefficient τ L U M ≤
      max 0 ((x ^ 2 - Real.exp (-(2 * τ * M))) * (1 - x)) := by
  have h₁ : Real.exp (-(2 * τ * U)) - Real.exp (-(2 * τ * M)) ≤
      x ^ 2 - Real.exp (-(2 * τ * M)) := by
    rw [← exp_neg_mul_sq]
    exact sub_le_sub_right (pow_le_pow_left₀ (Real.exp_pos _).le hx.1 2) _
  have h₂ : 1 - Real.exp (-τ * L) ≤ 1 - x := sub_le_sub_left hx.2 _
  have hp : 0 ≤ Real.exp (-(2 * τ * U)) - Real.exp (-(2 * τ * M)) := by
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith only [mul_pos hτ (sub_pos.mpr hU)]))
  have hL₁ : Real.exp (-τ * L) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ.le) hL.le)
  exact (mul_le_mul h₁ h₂ (sub_nonneg.mpr hL₁) (hp.trans h₁)).trans (le_max_right _ _)

/-- The ordinary mass of an interior interval is charged by the same
signed test, including every marked excited-to-excited forward pair. -/
theorem forwardRatioBand_mass_mul_le_signed_integral {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν (Icc (0 : ℝ) 1)ᶜ = 0) {τ L U M : ℝ}
    (hτ : 0 < τ) (hL : 0 < L) (hU : U < M) :
    forwardRatioBandCoefficient τ L U M * ν.real (forwardRatioBand τ L U) ≤
      ∫ x, max 0 ((x ^ 2 - Real.exp (-(2 * τ * M))) * (1 - x)) ∂ν := by
  let f (x : ℝ) := max 0 ((x ^ 2 - Real.exp (-(2 * τ * M))) * (1 - x))
  let E := forwardRatioBand τ L U
  let c := forwardRatioBandCoefficient τ L U M
  have hE : MeasurableSet E := measurableSet_Icc
  have hf : Continuous f := continuous_const.max
    (((continuous_id.pow 2).sub continuous_const).mul (continuous_const.sub continuous_id))
  have hi : Integrable f ν := integrable_of_continuousOn_Icc hν
    hf.aestronglyMeasurable hf.continuousOn
  calc
    c * ν.real E = ∫ _ in E, c ∂ν := by simp [mul_comm]
    _ ≤ ∫ x in E, f x ∂ν := by
      apply integral_mono_ae (integrable_const c) hi.integrableOn
      filter_upwards [ae_restrict_mem (μ := ν) hE] with x hx
      exact forwardRatioBandCoefficient_le_signed hτ hL hU hx
    _ ≤ ∫ x, f x ∂ν :=
      setIntegral_le_integral hi (ae_of_all _ fun _ => le_max_left _ _)

/-- The quartic estimate controls actual matched cutoff transition mass
on each interior interval. No backward-clipped atom lies in this band. -/
theorem eventually_matched_nativeWard_forwardRatioBand_mul_le_quartic
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (hβ : ∀ N J, 0 ≤ (YangMills.wilsonFamily C).beta N J)
    {t τ : ℝ≥0} (ht : 0 < t) (hτ : 0 < τ) :
    ∃ B M₀ : ℝ, 0 ≤ B ∧ 0 < M₀ ∧
      ∀ M ∈ Ioc (0 : ℝ) M₀, ∀ L U : ℝ, 0 < L → U < M → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ j in atTop, ∀ᶠ N in atTop,
          let J := (periods ∘ (refine periods hp).indices) j
          let W := YangMills.wilsonFamily C
          let l := W.period J * W.denominator N
          let s := ⌈(τ : ℝ) / W.mesh N⌉₊
          ∃ (w d : ℕ) (mark : ComplexSlabMark (NovSpatialTorus l) w),
            3 ≤ l.val ∧ 2 ≤ d ∧ 2 * w + d + 3 * s + 2 ≤ l.val ∧
            (∀ n ≤ 3, alignedNativeWordMoment (nativeWardTraceWord F t ht) τ n J N =
              nativeComplexSlabRay l (W.beta N J) mark d s n) ∧
            forwardRatioBandCoefficient τ L U M *
                (nativeClippedRatioMeasure l (hβ N J) mark d s).real (forwardRatioBand τ L U) <
              B * (τ : ℝ) ^ 2 * M ^ 4 / 2 + ε := by
  obtain ⟨B, M₀, hB, hM₀, hwin⟩ :=
    eventually_matched_nativeWard_signedWindow_le_quartic F matched hg hp hChosen hβ ht hτ
  refine ⟨B, M₀, hB, hM₀, fun M hM L U hL hU ε hε => ?_⟩
  refine (hwin M hM ε hε).mono fun j hj => hj.mono fun N hN => ?_
  let J := (periods ∘ (refine periods hp).indices) j
  let W := YangMills.wilsonFamily C
  let l := W.period J * W.denominator N
  let s := ⌈(τ : ℝ) / W.mesh N⌉₊
  let q := Real.exp (-((τ : ℝ) * M) / (s : ℝ))
  obtain ⟨w, d, mark, hl, hd, hfit, hread, hsmall⟩ := hN
  change 2 * w + d + 3 * s + 2 ≤ l.val at hfit
  change complexFourOffsetWindow l (hβ N J) mark d s q < _ at hsmall
  have hτ' : 0 < (τ : ℝ) := by exact_mod_cast hτ
  have hStride : 0 < (s : ℝ) := by
    have hMesh : 0 < W.mesh N := by unfold W YangMills.WilsonFamily.mesh; positivity
    exact (div_pos hτ' hMesh).trans_le (Nat.le_ceil _)
  have hq₁ : q ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hτ'.le hM.1.le)) hStride.le)
  have hq : q ^ (2 * s) = Real.exp (-(2 * (τ : ℝ) * M)) := by
    rw [show q = Real.exp (-((τ : ℝ) * M) / (s : ℝ)) by rfl, ← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  let ν := nativeClippedRatioMeasure l (hβ N J) mark d s
  letI : IsFiniteMeasure ν := nativeClippedRatioMeasure_isFinite l (hβ N J) mark (by omega) s
  have hν := nativeClippedRatioMeasure_support l (hβ N J) mark d s
  have hband := forwardRatioBand_mass_mul_le_signed_integral hν hτ' hL hU
  have hf : Continuous (fun x : ℝ => max 0 ((x ^ 2 - Real.exp (-(2 * (τ : ℝ) * M))) * (1 - x))) :=
    continuous_const.max (((continuous_id.pow 2).sub continuous_const).mul (continuous_const.sub continuous_id))
  rw [integral_nativeClippedRatioMeasure l (hβ N J) mark (by omega) s hf, ← hq,
    ← complexFourOffsetWindow_eq_clippedRatioEval l (hβ N J) mark hfit (Real.exp_pos _).le hq₁] at hband
  exact ⟨w, d, mark, hl, hd, hfit, hread, hband.trans_lt hsmall⟩

private theorem standard_forwardRatioBandCoefficient_lower {τ M : ℝ}
    (hτ : 0 < τ) (hM : 0 < M) (hs : τ * M ≤ 1) :
    Real.exp (-3) * (τ * M) ^ 2 / 4 ≤
      forwardRatioBandCoefficient τ (M / 4) (M / 2) M := by
  let z := τ * M
  have hz : 0 < z := mul_pos hτ hM
  have h₁ : Real.exp (-2) * z ≤ Real.exp (-z) - Real.exp (-(2 * z)) := by
    have he : Real.exp (-(2 * z)) * Real.exp z = Real.exp (-z) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← he, ← mul_sub_one]
    have hb : Real.exp (-2) ≤ Real.exp (-(2 * z)) := Real.exp_le_exp.mpr (by linarith)
    have ha : z ≤ Real.exp z - 1 := by linarith [Real.add_one_le_exp z]
    exact mul_le_mul hb ha hz.le (Real.exp_pos _).le
  have h₂ : Real.exp (-1) * (z / 4) ≤ 1 - Real.exp (-(z / 4)) := by
    have he : Real.exp (-(z / 4)) * Real.exp (z / 4) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have he' : 1 - Real.exp (-(z / 4)) = Real.exp (-(z / 4)) * (Real.exp (z / 4) - 1) := by
      rw [mul_sub_one, he]
    rw [he']
    have hb : Real.exp (-1) ≤ Real.exp (-(z / 4)) := Real.exp_le_exp.mpr (by linarith)
    have ha : z / 4 ≤ Real.exp (z / 4) - 1 := by linarith [Real.add_one_le_exp (z / 4)]
    exact mul_le_mul hb ha (by positivity) (Real.exp_pos _).le
  have hcoef : forwardRatioBandCoefficient τ (M / 4) (M / 2) M =
      (Real.exp (-z) - Real.exp (-(2 * z))) * (1 - Real.exp (-(z / 4))) := by
    unfold forwardRatioBandCoefficient
    have hstep₁ : -(2 * τ * (M / 2)) = -z := by dsimp [z]; ring
    have hstep₂ : -(2 * τ * M) = -(2 * z) := by dsimp [z]; ring
    have hstep₃ : -τ * (M / 4) = -(z / 4) := by dsimp [z]; ring
    rw [hstep₁, hstep₂, hstep₃]
  have hExp : Real.exp (-2) * Real.exp (-1) = Real.exp (-3) := by
    rw [← Real.exp_add]
    congr 1
    norm_num
  rw [hcoef, ← hExp]
  calc
    _ = Real.exp (-2) * z * (Real.exp (-1) * (z / 4)) := by change _ * z ^ 2 / 4 = _; ring
    _ ≤ _ := mul_le_mul h₁ h₂ (by positivity) ((show 0 ≤ Real.exp (-2) * z by positivity).trans h₁)

/-- On the middle subthreshold band, the ordinary marked transition mass
has a quadratic cutoff bound in physical units, with arbitrary ordered
slack. Diagonal and backward clipped atoms are outside the band. -/
theorem eventually_matched_nativeWard_forwardMiddleBand_le_quadratic
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (hβ : ∀ N J, 0 ≤ (YangMills.wilsonFamily C).beta N J)
    {t τ : ℝ≥0} (ht : 0 < t) (hτ : 0 < τ) :
    ∃ K M₀ : ℝ, 0 ≤ K ∧ 0 < M₀ ∧
      ∀ M ∈ Ioc (0 : ℝ) M₀, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ j in atTop, ∀ᶠ N in atTop,
          let J := (periods ∘ (refine periods hp).indices) j
          let W := YangMills.wilsonFamily C
          let l := W.period J * W.denominator N
          let s := ⌈(τ : ℝ) / W.mesh N⌉₊
          ∃ (w d : ℕ) (mark : ComplexSlabMark (NovSpatialTorus l) w),
            3 ≤ l.val ∧ 2 ≤ d ∧ 2 * w + d + 3 * s + 2 ≤ l.val ∧
            (∀ n ≤ 3, alignedNativeWordMoment (nativeWardTraceWord F t ht) τ n J N =
              nativeComplexSlabRay l (W.beta N J) mark d s n) ∧
            (nativeClippedRatioMeasure l (hβ N J) mark d s).real
              (forwardRatioBand τ (M / 4) (M / 2)) < K * M ^ 2 + ε := by
  obtain ⟨B, M₀, hB, hM₀, hband⟩ :=
    eventually_matched_nativeWard_forwardRatioBand_mul_le_quartic F matched hg hp hChosen hβ ht hτ
  have hτ' : 0 < (τ : ℝ) := by exact_mod_cast hτ
  let K := 2 * B / Real.exp (-3)
  refine ⟨K, min M₀ (1 / (τ : ℝ)), by dsimp [K]; positivity,
    lt_min hM₀ (by positivity), fun M hM ε hε => ?_⟩
  have hM' : M ∈ Ioc (0 : ℝ) M₀ := ⟨hM.1, hM.2.trans (min_le_left _ _)⟩
  have hscaled : (τ : ℝ) * M ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hτ').mp (hM.2.trans (min_le_right _ _))
  let k := Real.exp (-3) * ((τ : ℝ) * M) ^ 2 / 4
  have hk : 0 < k := div_pos (mul_pos (Real.exp_pos _) (pow_pos (mul_pos hτ' hM.1) 2)) (by norm_num)
  have hkC : k ≤ forwardRatioBandCoefficient τ (M / 4) (M / 2) M :=
    standard_forwardRatioBandCoefficient_lower hτ' hM.1 hscaled
  refine (hband M hM' (M / 4) (M / 2) (div_pos hM.1 (by norm_num)) (by linarith [hM.1])
    (k * ε) (mul_pos hk hε)).mono fun j hj => hj.mono fun N hN => ?_
  obtain ⟨w, d, mark, hl, hd, hfit, hread, hsmall⟩ := hN
  refine ⟨w, d, mark, hl, hd, hfit, hread, ?_⟩
  apply (mul_lt_mul_iff_of_pos_left hk).mp
  have hKT : B * (τ : ℝ) ^ 2 * M ^ 4 / 2 + k * ε = k * (K * M ^ 2 + ε) := by
    dsimp [K, k]
    field_simp
    ring
  rw [← hKT]
  exact (mul_le_mul_of_nonneg_right hkC (by positivity)).trans_lt hsmall

#print axioms forwardRatioBand_mass_mul_le_signed_integral
#print axioms eventually_matched_nativeWard_forwardRatioBand_mul_le_quartic
#print axioms eventually_matched_nativeWard_forwardMiddleBand_le_quadratic

/-- Continuous piecewise linear majorant which equals one on the closed
inner interval and vanishes outside the open outer interval. -/
private def bandMajorant (a b c d x : ℝ) : ℝ :=
  min 1 (max 0 (min ((x - a) / (b - a)) ((d - x) / (d - c))))

private theorem bandMajorant_continuous (a b c d : ℝ) :
    Continuous (bandMajorant a b c d) := by
  unfold bandMajorant
  fun_prop

private theorem bandMajorant_nonneg (a b c d x : ℝ) :
    0 ≤ bandMajorant a b c d x := by
  exact le_min zero_le_one (le_max_left _ _)

private theorem bandMajorant_eq_one {a b c d x : ℝ} (hab : a < b) (hcd : c < d)
    (hx : x ∈ Icc b c) : bandMajorant a b c d x = 1 := by
  unfold bandMajorant
  refine min_eq_left ((le_min ?_ ?_).trans (le_max_right _ _))
  · exact (le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith [hx.1])
  · exact (le_div_iff₀ (sub_pos.mpr hcd)).mpr (by linarith [hx.2])

private theorem bandMajorant_eq_zero {a b c d x : ℝ} (hab : a < b) (hcd : c < d)
    (hx : x ∉ Ioo a d) : bandMajorant a b c d x = 0 := by
  unfold bandMajorant
  suffices min ((x - a) / (b - a)) ((d - x) / (d - c)) ≤ 0 by
    rw [max_eq_left this, min_eq_right zero_le_one]
  change ¬(a < x ∧ x < d) at hx
  push Not at hx
  by_cases ha : a < x
  · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hx ha)) (sub_nonneg.mpr hcd.le))
  · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (le_of_not_gt ha)) (sub_nonneg.mpr hab.le))

private theorem mass_le_integral_bandMajorant {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν (Icc (0 : ℝ) 1)ᶜ = 0) {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ν.real (Icc b c) ≤ ∫ x, bandMajorant a b c d x ∂ν := by
  have hf := bandMajorant_continuous a b c d
  have hi := integrable_of_continuousOn_Icc hν hf.aestronglyMeasurable hf.continuousOn
  calc
    ν.real (Icc b c) = ∫ _ in Icc b c, (1 : ℝ) ∂ν := by simp
    _ ≤ ∫ x in Icc b c, bandMajorant a b c d x ∂ν := by
      apply integral_mono_ae (integrable_const _) hi.integrableOn
      filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Icc] with x hx
      exact (bandMajorant_eq_one hab hcd hx).symm.le
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ (bandMajorant_nonneg a b c d))

private theorem exp_neg_mul_strictAnti {τ : ℝ} (hτ : 0 < τ) :
    StrictAnti (fun E : ℝ => Real.exp (-τ * E)) := by
  intro x y hxy
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy (neg_neg_of_pos hτ))

private theorem traceCompactMeasure_integral_bandMajorant_le
    {μ : Measure E4} {t τ l L U u B : ℝ}
    (ht : 0 < t) (hτ : 0 < τ) (hl : 0 < l) (hlL : l < L) (hUu : U < u)
    (hfinite : μ (lowE u) < ∞) (hMass : μ.real (lowE u) ≤ B * u ^ 2) :
    let r (E : ℝ) := Real.exp (-τ * E)
    (∫ x, bandMajorant (r u) (r U) (r L) (r l) x ∂traceCompactMeasure μ t τ) ≤
      B * u ^ 2 * Real.exp (-(2 * t) * l) := by
  let r (E : ℝ) := Real.exp (-τ * E)
  let f := bandMajorant (r u) (r U) (r L) (r l)
  let c := Real.exp (-(2 * t) * l)
  have hr : StrictAnti r := exp_neg_mul_strictAnti hτ
  have hf : Continuous f := bandMajorant_continuous ..
  have hNonneg (x : ℝ) : 0 ≤ f x := bandMajorant_nonneg ..
  change (∫ x, f x ∂traceCompactMeasure μ t τ) ≤ B * u ^ 2 * c
  rw [integral_traceCompactMeasure_eq hτ.le hf (fun x _ => hNonneg x)]
  have hEn : ∀ q : E4, traceRatio τ q ∈ Ioo (r u) (r l) → l < YM.time q ∧ YM.time q ≤ u := by
    intro q hq
    change r u < r (max 0 (YM.time q)) ∧ r (max 0 (YM.time q)) < r l at hq
    have hqL : l < max 0 (YM.time q) := hr.lt_iff_gt.mp hq.2
    have hE : 0 < YM.time q := by
      by_contra! he
      rw [max_eq_left he] at hqL
      exact (not_lt_of_ge hl.le) hqL
    rw [max_eq_right hE.le] at hq hqL
    exact ⟨hqL, (hr.lt_iff_gt.mp hq.1).le⟩
  have hLin :
      (∫⁻ q, ENNReal.ofReal (Real.exp (-(2 * t) * YM.time q) * f (traceRatio τ q)) ∂μ) ≤
        ENNReal.ofReal c * μ (lowE u) := by
    rw [← setLIntegral_const, ← lintegral_indicator (measurable_low u)]
    apply lintegral_mono
    intro q
    change ENNReal.ofReal (Real.exp (-(2 * t) * YM.time q) * f (traceRatio τ q)) ≤ _
    by_cases hq : traceRatio τ q ∈ Ioo (r u) (r l)
    · obtain ⟨hql, hqu⟩ := hEn q hq
      have hLow : q ∈ lowE u := ⟨hl.trans hql, hqu⟩
      rw [Set.indicator_of_mem hLow]
      apply ENNReal.ofReal_le_ofReal
      have hExp : Real.exp (-(2 * t) * YM.time q) ≤ c :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hql.le (by linarith))
      have hOne : f (traceRatio τ q) ≤ 1 := min_le_left _ _
      simpa using mul_le_mul hExp hOne (hNonneg _) (Real.exp_pos _).le
    · rw [show f (traceRatio τ q) = 0 from bandMajorant_eq_zero (hr hUu) (hr hlL) hq,
        mul_zero, ENNReal.ofReal_zero]
      exact bot_le
  have hfinite' : ENNReal.ofReal c * μ (lowE u) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite.ne
  calc
    _ ≤ (ENNReal.ofReal c * μ (lowE u)).toReal := ENNReal.toReal_mono hfinite' hLin
    _ = c * μ.real (lowE u) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
      rfl
    _ ≤ B * u ^ 2 * c := by
      rw [mul_comm _ c]
      exact mul_le_mul_of_nonneg_left hMass (Real.exp_pos _).le

/-- One continuous test majorizes the closed stride-ratio shell and
satisfies the sharp phase bound with any positive additive slack. -/
theorem exists_continuous_forwardBand_majorant_of_phaseMass
    {ι : Type*} (μ : ι → Measure E4) {B M₀ t τ L U ε : ℝ}
    (ht : 0 < t) (hτ : 0 < τ)
    (hL : 0 < L) (hLU : L ≤ U) (hUM : U < M₀) (hε : 0 < ε)
    (hMass : ∀ i u, u ∈ Ioc (0 : ℝ) M₀ → μ i (lowE u) < ∞ ∧ (μ i).real (lowE u) ≤ B * u ^ 2) :
    ∃ f : ℝ → ℝ, Continuous f ∧
      (∀ (ν : Measure ℝ) [IsFiniteMeasure ν], ν (Icc (0 : ℝ) 1)ᶜ = 0 →
        ν.real (forwardRatioBand τ L U) ≤ ∫ x, f x ∂ν) ∧
      ∀ i, (∫ x, f x ∂traceCompactMeasure (μ i) t τ) ≤
        B * U ^ 2 * Real.exp (-(2 * t) * L) + ε := by
  let bound (δ : ℝ) := B * (U + δ) ^ 2 * Real.exp (-(2 * t) * (L - δ))
  have hcont : Continuous bound := by
    unfold bound
    fun_prop
  obtain ⟨ρ, hρ, hρb⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0))
    (ε) hε
  let δ := min ρ (min L (M₀ - U)) / 2
  have hscale : 0 < min ρ (min L (M₀ - U)) :=
    lt_min hρ (lt_min hL (sub_pos.mpr hUM))
  have hδ : 0 < δ := half_pos hscale
  have hδmin : δ < min ρ (min L (M₀ - U)) := half_lt_self hscale
  have hδL : δ < L := hδmin.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδU : δ < M₀ - U := hδmin.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hnear := hρb (x := δ) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.le]
    exact hδmin.trans_le (min_le_left _ _))
  have hbound : bound δ < bound 0 + ε := by
    rw [Real.dist_eq] at hnear
    linarith only [(abs_lt.mp hnear).2]
  let l₀ := L - δ
  let u₀ := U + δ
  have hl₀ : 0 < l₀ := sub_pos.mpr hδL
  have hl₀L : l₀ < L := sub_lt_self _ hδ
  have hUu₀ : U < u₀ := lt_add_of_pos_right _ hδ
  have hu₀ : u₀ ∈ Ioc (0 : ℝ) M₀ := ⟨(hL.trans_le hLU).trans hUu₀,
    (lt_sub_iff_add_lt'.mp hδU).le⟩
  let r (E : ℝ) := Real.exp (-τ * E)
  have hr : StrictAnti r := exp_neg_mul_strictAnti hτ
  let f := bandMajorant (r u₀) (r U) (r L) (r l₀)
  have hf : Continuous f := bandMajorant_continuous ..
  refine ⟨f, hf, ?_, ?_⟩
  · intro ν _ hν
    exact mass_le_integral_bandMajorant hν (hr hUu₀) (hr hl₀L)
  · intro i
    obtain ⟨hFinite, hLow⟩ := hMass i u₀ hu₀
    have h := traceCompactMeasure_integral_bandMajorant_le ht hτ hl₀ hl₀L hUu₀ hFinite hLow
    have hclose : bound δ < B * U ^ 2 * Real.exp (-(2 * t) * L) + ε := by
      simpa only [bound, add_zero, sub_zero] using hbound
    exact h.trans hclose.le

/-- Weight a compact forward shell majorant by the inverse phase damping.
On the shell the weight pays for the time anchor. On the phase
pushforward the inverse factor cancels that damping before integration. -/
theorem exists_continuous_undamped_forwardBand_majorant_of_phaseMass
    {ι : Type*} (μ : ι → Measure E4) {B M₀ t τ L U ε : ℝ}
    (hτ : 0 < τ) (hL : 0 < L) (hLU : L ≤ U) (hUM : U < M₀) (hε : 0 < ε)
    (hMass : ∀ i u, u ∈ Ioc (0 : ℝ) M₀ → μ i (lowE u) < ∞ ∧ (μ i).real (lowE u) ≤ B * u ^ 2) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x ∈ forwardRatioBand τ L U, Real.exp (-(2 * t / τ) * Real.log x) ≤ f x) ∧
      ∀ i, (∫ x, f x ∂traceCompactMeasure (μ i) t τ) ≤ B * U ^ 2 + ε := by
  let bound (δ : ℝ) := B * (U + δ) ^ 2
  have hcont : Continuous bound := by unfold bound; fun_prop
  obtain ⟨η, hη, hnear⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) ε hε
  let δ := min η (M₀ - U) / 2
  have hscale : 0 < min η (M₀ - U) := lt_min hη (sub_pos.mpr hUM)
  have hδ : 0 < δ := half_pos hscale
  have hδmin : δ < min η (M₀ - U) := half_lt_self hscale
  have hUpper := hnear (x := δ) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.le]
    exact hδmin.trans_le (min_le_left _ _))
  let ℓ := L / 2
  let u := U + δ
  have hℓ : 0 < ℓ := half_pos hL
  have hℓL : ℓ < L := half_lt_self hL
  have hUu : U < u := lt_add_of_pos_right _ hδ
  have hu : u ∈ Ioc (0 : ℝ) M₀ := ⟨(hL.trans_le hLU).trans hUu,
    (lt_sub_iff_add_lt'.mp (hδmin.trans_le (min_le_right _ _))).le⟩
  let r (E : ℝ) := Real.exp (-τ * E)
  have hr : StrictAnti r := exp_neg_mul_strictAnti hτ
  let g := bandMajorant (r u) (r U) (r L) (r ℓ)
  let f (x : ℝ) := g x * Real.exp (-(2 * t / τ) * Real.log (max (r u) x))
  have hf : Continuous f := by
    unfold f
    apply (bandMajorant_continuous ..).mul
    apply Real.continuous_exp.comp
    apply continuous_const.mul
    apply Real.continuousOn_log.comp_continuous (s := {0}ᶜ)
      (continuous_const.max continuous_id)
    intro x
    exact (Real.exp_pos _).trans_le (le_max_left _ _) |>.ne'
  have hpos (x : ℝ) : 0 ≤ f x := mul_nonneg (bandMajorant_nonneg ..) (Real.exp_nonneg _)
  refine ⟨f, hf, hpos, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ Icc (r U) (r L) := hx
    have hlb : r u ≤ x := (hr hUu).le.trans hx'.1
    change _ ≤ g x * Real.exp (-(2 * t / τ) * Real.log (max (r u) x))
    rw [show g x = 1 from bandMajorant_eq_one (hr hUu) (hr hℓL) hx', one_mul, max_eq_right hlb]
  · intro i
    obtain ⟨hFinite, hLow⟩ := hMass i u hu
    rw [integral_traceCompactMeasure_eq hτ.le hf (fun x _ => hpos x)]
    have hLin :
        (∫⁻ e, ENNReal.ofReal (Real.exp (-(2 * t) * YM.time e) * f (traceRatio τ e)) ∂μ i) ≤
          μ i (lowE u) := by
      rw [← setLIntegral_one, ← lintegral_indicator (measurable_low u)]
      apply lintegral_mono
      intro e
      change ENNReal.ofReal (Real.exp (-(2 * t) * YM.time e) * f (traceRatio τ e)) ≤ _
      by_cases he : traceRatio τ e ∈ Ioo (r u) (r ℓ)
      · have he' : r u < r (max 0 (YM.time e)) ∧ r (max 0 (YM.time e)) < r ℓ := he
        have heL : ℓ < max 0 (YM.time e) := hr.lt_iff_gt.mp he'.2
        have hepos : 0 < YM.time e := by
          by_contra! h
          exact (not_lt_of_ge hℓ.le) (by simpa only [max_eq_left h] using heL)
        have heR : traceRatio τ e = r (YM.time e) := by
          change r (max 0 (YM.time e)) = _
          rw [max_eq_right hepos.le]
        have heU : YM.time e < u := hr.lt_iff_gt.mp (by simpa only [heR] using he.1)
        rw [indicator_of_mem (show e ∈ lowE u from ⟨hepos, heU.le⟩)]
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        have hExp : Real.exp (-(2 * t) * YM.time e) *
            Real.exp (-(2 * t / τ) * Real.log (max (r u) (traceRatio τ e))) = 1 := by
          rw [max_eq_right he.1.le, heR, show r (YM.time e) = Real.exp (-τ * YM.time e) by rfl,
            Real.log_exp, ← Real.exp_add, ← Real.exp_zero]
          congr 1
          field_simp
          ring
        change Real.exp (-(2 * t) * YM.time e) *
          (g (traceRatio τ e) * Real.exp (-(2 * t / τ) * Real.log (max (r u) (traceRatio τ e)))) ≤ 1
        rw [mul_left_comm, hExp, mul_one]
        exact min_le_left _ _
      · have hg := bandMajorant_eq_zero (hr hUu) (hr hℓL) he
        change ENNReal.ofReal (Real.exp (-(2 * t) * YM.time e) *
          (g (traceRatio τ e) * Real.exp (-(2 * t / τ) * Real.log (max (r u) (traceRatio τ e))))) ≤ _
        rw [show g (traceRatio τ e) = 0 from hg, zero_mul, mul_zero, ENNReal.ofReal_zero]
        exact bot_le
    have hbound : bound δ < B * U ^ 2 + ε := by
      rw [Real.dist_eq] at hUpper
      simpa only [bound, add_zero, add_comm ε] using (sub_lt_iff_lt_add.mp ((abs_lt.mp hUpper).2))
    exact (ENNReal.toReal_mono hFinite.ne hLin).trans (hLow.trans hbound.le)

/-- A single continuous inverse-weight test covers the whole closed soft
interval. Its cost is the undamped quadratic phase bound plus the
zero-energy atom. The atom is kept explicitly at the endpoint. -/
theorem exists_continuous_undamped_softEdge_majorant_of_phaseMass
    {ι : Type*} (μ : ι → Measure E4) {B M₀ t τ U ε : ℝ}
    (hτ : 0 < τ) (hU : 0 < U) (hUM : U < M₀) (hε : 0 < ε)
    (hCone : ∀ i, μ i Mink.coneᶜ = 0) (hAtom : ∀ i, μ i zeroE < ∞)
    (hMass : ∀ i u, u ∈ Ioc (0 : ℝ) M₀ → μ i (lowE u) < ∞ ∧
      (μ i).real (lowE u) ≤ B * u ^ 2) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x ∈ Icc (Real.exp (-τ * U)) 1,
        Real.exp (-(2 * t / τ) * Real.log x) ≤ f x) ∧
      ∀ i, (∫ x, f x ∂traceCompactMeasure (μ i) t τ) ≤
        (μ i).real zeroE + B * U ^ 2 + ε := by
  let bound (δ : ℝ) := B * (U + δ) ^ 2
  have hcont : Continuous bound := by unfold bound; fun_prop
  obtain ⟨η, hη, hnear⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) ε hε
  let δ := min η (M₀ - U) / 2
  have hscale : 0 < min η (M₀ - U) := lt_min hη (sub_pos.mpr hUM)
  have hδ : 0 < δ := half_pos hscale
  have hδmin : δ < min η (M₀ - U) := half_lt_self hscale
  have hUpper := hnear (x := δ) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.le]
    exact hδmin.trans_le (min_le_left _ _))
  let u := U + δ
  have hUu : U < u := lt_add_of_pos_right _ hδ
  have hu : u ∈ Ioc (0 : ℝ) M₀ := ⟨hU.trans hUu,
    (lt_sub_iff_add_lt'.mp (hδmin.trans_le (min_le_right _ _))).le⟩
  let r (E : ℝ) := Real.exp (-τ * E)
  have hr : StrictAnti r := exp_neg_mul_strictAnti hτ
  have hDen : 0 < r U - r u := sub_pos.mpr (hr hUu)
  let g (x : ℝ) := min 1 (max 0 ((x - r u) / (r U - r u)))
  let f (x : ℝ) := g x * Real.exp (-(2 * t / τ) * Real.log (max (r u) x))
  have hgc : Continuous g := by unfold g; fun_prop
  have hf : Continuous f := by
    unfold f
    apply hgc.mul
    apply Real.continuous_exp.comp
    apply continuous_const.mul
    apply Real.continuousOn_log.comp_continuous (s := {0}ᶜ)
      (continuous_const.max continuous_id)
    intro x
    exact ((Real.exp_pos _).trans_le (le_max_left _ _)).ne'
  have hpos (x : ℝ) : 0 ≤ f x :=
    mul_nonneg (le_min zero_le_one (le_max_left _ _)) (Real.exp_nonneg _)
  refine ⟨f, hf, hpos, ?_, ?_⟩
  · intro x hx
    have hxu : r u ≤ x := (hr hUu).le.trans hx.1
    have hratio : 1 ≤ (x - r u) / (r U - r u) :=
      (le_div_iff₀ hDen).mpr (by simpa only [one_mul] using sub_le_sub_right hx.1 (r u))
    change _ ≤ g x * Real.exp (-(2 * t / τ) * Real.log (max (r u) x))
    rw [show g x = 1 from min_eq_left (hratio.trans (le_max_right _ _)),
      one_mul, max_eq_right hxu]
  · intro i
    obtain ⟨hFinite, hLow⟩ := hMass i u hu
    let E := zeroE ∪ lowE u
    have hE : MeasurableSet E := zeroE_m.union (measurable_low u)
    have hDisj : Disjoint zeroE (lowE u) := by
      rw [Set.disjoint_left]
      intro e he hel
      have he0 : time e = 0 := he
      have hepos : 0 < time e := hel.1
      exact hepos.ne' he0
    have hUnion : μ i E = μ i zeroE + μ i (lowE u) :=
      measure_union hDisj (measurable_low u)
    have hEF : μ i E ≠ ∞ := by
      rw [hUnion]
      exact ENNReal.add_ne_top.mpr ⟨(hAtom i).ne, hFinite.ne⟩
    rw [integral_traceCompactMeasure_eq hτ.le hf (fun x _ => hpos x)]
    have hLin :
        (∫⁻ e, ENNReal.ofReal (Real.exp (-(2 * t) * time e) * f (traceRatio τ e)) ∂μ i) ≤
          μ i E := by
      rw [← setLIntegral_one, ← lintegral_indicator hE]
      have hconeAE : ∀ᵐ e ∂μ i, e ∈ Mink.cone := ae_iff.mpr (hCone i)
      apply lintegral_mono_ae
      filter_upwards [hconeAE] with e he
      have hepos : 0 ≤ time e := (norm_nonneg _).trans he
      have heR : traceRatio τ e = r (time e) := by
        change r (max 0 (time e)) = _
        rw [max_eq_right hepos]
      by_cases heX : r u < traceRatio τ e
      · have heU : time e < u := hr.lt_iff_gt.mp (by rwa [heR] at heX)
        have heE : e ∈ E := by
          rcases hepos.eq_or_lt with hz | hp
          · exact Or.inl hz.symm
          · exact Or.inr ⟨hp, heU.le⟩
        rw [indicator_of_mem heE, ← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        have hExp : Real.exp (-(2 * t) * time e) *
            Real.exp (-(2 * t / τ) * Real.log (max (r u) (traceRatio τ e))) = 1 := by
          rw [max_eq_right heX.le, heR, show r (time e) = Real.exp (-τ * time e) by rfl,
            Real.log_exp, ← Real.exp_add, ← Real.exp_zero]
          congr 1
          field_simp
          ring
        change Real.exp (-(2 * t) * time e) *
          (g (traceRatio τ e) * Real.exp (-(2 * t / τ) * Real.log (max (r u) (traceRatio τ e)))) ≤ 1
        rw [mul_left_comm, hExp, mul_one]
        exact min_le_left _ _
      · have hg : g (traceRatio τ e) = 0 := by
          unfold g
          rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.mpr (le_of_not_gt heX)) hDen.le), min_eq_right zero_le_one]
        rw [show f (traceRatio τ e) = 0 by simp only [f, hg, zero_mul],
          mul_zero, ENNReal.ofReal_zero]
        exact bot_le
    have hbound : bound δ < B * U ^ 2 + ε := by
      rw [Real.dist_eq] at hUpper
      simpa only [bound, add_zero, add_comm ε] using (sub_lt_iff_lt_add.mp ((abs_lt.mp hUpper).2))
    have hTest := ENNReal.toReal_mono hEF hLin
    rw [hUnion, ENNReal.toReal_add (hAtom i).ne hFinite.ne] at hTest
    change _ ≤ (μ i).real zeroE + (μ i).real (lowE u) at hTest
    linarith only [hTest, hLow, show B * u ^ 2 < B * U ^ 2 + ε from hbound]

#print axioms exists_continuous_undamped_softEdge_majorant_of_phaseMass

/-- The unclipped forward mass on any fixed positive-energy shell of one
fitted native Ward mark is controlled with the phasewise Boltzmann
factor. The common mass constant and range precede the reference time,
stride, endpoints, and ordered slack. The normalization and the fitted
mark are the ones used by the native word returns. -/
theorem eventually_matched_nativeWard_forwardBand_le_quadratic_exp_with_gap
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (hβ : ∀ N J, 0 ≤ (YangMills.wilsonFamily C).beta N J) :
    ∃ B M₀ : ℝ, 0 ≤ B ∧ 0 < M₀ ∧
      ∀ (t τ : ℝ≥0) (ht : 0 < t), 0 < τ →
        ∀ (horizon : ℕ) (L U : ℝ), 0 < L → L ≤ U → U < M₀ → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ j in atTop, ∀ᶠ N in atTop,
          let J := (periods ∘ (refine periods hp).indices) j
          let W := YangMills.wilsonFamily C
          let l := W.period J * W.denominator N
          let s := ⌈(τ : ℝ) / W.mesh N⌉₊
          ∃ (w d : ℕ) (mark : ComplexSlabMark (NovSpatialTorus l) w),
            3 ≤ l.val ∧ 2 ≤ d ∧ d = 2 * (⌈(t : ℝ) / W.mesh N⌉₊ -
              nativePacketRadius C (YM.Word.tokens (nativeWardTraceWord F t ht).val)) ∧ 2 * w + d + max 3 horizon * s + 2 ≤ l.val ∧
            (∀ n ≤ max 3 horizon, alignedNativeWordMoment (nativeWardTraceWord F t ht) τ n J N =
              nativeComplexSlabRay l (W.beta N J) mark d s n) ∧
            (nativeClippedRatioMeasure l (hβ N J) mark d s).real (forwardRatioBand τ L U) <
              B * U ^ 2 * Real.exp (-(2 * (t : ℝ)) * L) + ε := by
  obtain ⟨A, hA⟩ := YM.EveryPhase.all_characters F
  obtain ⟨B, M₀, hB, hM₀, hMass⟩ := uniform_tracePhase_lowEnergy F A hA
  choose μ hTemp hμ hProbe hfinite hPoint using
    fun i => tracePhaseMeasure_withFiniteDamping F A hA i
  refine ⟨B, M₀, hB, hM₀, fun t τ ht hτ horizon L U hL hLU hUM ε hε => ?_⟩
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hτ' : 0 < (τ : ℝ) := by exact_mod_cast hτ
  obtain ⟨f, hf, hBand, hPhase⟩ :=
    exists_continuous_forwardBand_majorant_of_phaseMass μ ht' hτ' hL hLU hUM (half_pos hε)
      (fun i u hu => hMass i (μ i) (hμ i) (hProbe i) u hu)
  let ν (i : F.α.space.X) : FiniteMeasure ℝ :=
    ⟨traceCompactMeasure (μ i) t τ, by
      haveI := hfinite i t ht
      exact traceCompactMeasure_isFinite (μ i) t τ⟩
  have hCut := eventually_matched_nativeWard_clippedIntegral_le_of_phaseBound_with_gap F
    matched hg hp hChosen hβ ht hτ horizon A hA ν
    (fun i => traceCompactMeasure_support (μ i) t hτ'.le)
    (fun i n => integral_traceCompactMeasure_pow_eq_nativePoint F i (hμ i) (hPoint i) ht n)
    hf (half_pos hε) hPhase
  refine hCut.mono fun j hj => hj.mono fun N hN => ?_
  let J := (periods ∘ (refine periods hp).indices) j
  let W := YangMills.wilsonFamily C
  let l := W.period J * W.denominator N
  let s := ⌈(τ : ℝ) / W.mesh N⌉₊
  obtain ⟨w, d, mark, hl, hd, hgap, hfit, hread, hSmall⟩ := hN
  change 2 * w + d + max 3 horizon * s + 2 ≤ l.val at hfit
  let νNative := nativeClippedRatioMeasure l (hβ N J) mark d s
  letI : IsFiniteMeasure νNative := nativeClippedRatioMeasure_isFinite l (hβ N J) mark (by omega) s
  have hNative := hBand νNative (nativeClippedRatioMeasure_support l (hβ N J) mark d s)
  exact ⟨w, d, mark, hl, hd, hgap, hfit, hread, (hNative.trans_lt hSmall).trans_le (by ring_nf; rfl)⟩

/-- The fitted result with the separation identity suppressed. -/
theorem eventually_matched_nativeWard_forwardBand_le_quadratic_exp
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (hβ : ∀ N J, 0 ≤ (YangMills.wilsonFamily C).beta N J) :
    ∃ B M₀ : ℝ, 0 ≤ B ∧ 0 < M₀ ∧
      ∀ (t τ : ℝ≥0) (ht : 0 < t), 0 < τ →
        ∀ (horizon : ℕ) (L U : ℝ), 0 < L → L ≤ U → U < M₀ → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ j in atTop, ∀ᶠ N in atTop,
          let J := (periods ∘ (refine periods hp).indices) j
          let W := YangMills.wilsonFamily C
          let l := W.period J * W.denominator N
          let s := ⌈(τ : ℝ) / W.mesh N⌉₊
          ∃ (w d : ℕ) (mark : ComplexSlabMark (NovSpatialTorus l) w),
            3 ≤ l.val ∧ 2 ≤ d ∧ 2 * w + d + max 3 horizon * s + 2 ≤ l.val ∧
            (∀ n ≤ max 3 horizon, alignedNativeWordMoment (nativeWardTraceWord F t ht) τ n J N =
              nativeComplexSlabRay l (W.beta N J) mark d s n) ∧
            (nativeClippedRatioMeasure l (hβ N J) mark d s).real (forwardRatioBand τ L U) <
              B * U ^ 2 * Real.exp (-(2 * (t : ℝ)) * L) + ε := by
  obtain ⟨B, M₀, hB, hM₀, hShell⟩ :=
    eventually_matched_nativeWard_forwardBand_le_quadratic_exp_with_gap F
      matched hg hp hChosen hβ
  refine ⟨B, M₀, hB, hM₀, fun t τ ht hτ horizon L U hL hLU hUM ε hε => ?_⟩
  refine (hShell t τ ht hτ horizon L U hL hLU hUM ε hε).mono fun _ hj =>
    hj.mono fun _ hN => ?_
  obtain ⟨w, d, mark, hl, hd, _, hfit, hread, hmass⟩ := hN
  exact ⟨w, d, mark, hl, hd, hfit, hread, hmass⟩

#print axioms eventually_matched_nativeWard_forwardBand_le_quadratic_exp

end NovemberBridge.NativeWardForwardBandMass
