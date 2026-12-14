import YM.EveryPhase.Extension
import YM.TraceExtension.WilsonTrace
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! The phasewise measure and uniform quadratic low-energy bound of the
actual centered point trace in the pinned November construction. -/

noncomputable section
set_option autoImplicit false
namespace NovemberBridge.NativeWardTraceLowEnergy
open YM YM.Boundary YM.Spec YM.EveryPhase YM.TraceExtension
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

variable {G : Gauge} {C : Family G} {p : Extraction.Order} {S : Table C.book}
variable (F : Final C p S) (L : Almanac F) (hL : Completed F L)

private theorem compact_probe_weight_lower :
    ∃ (f : Probe E4) (r : ℝ) (c : ℝ≥0), HasCompactSupport ⇑f ∧ 0 < r ∧ 0 < c ∧
      ∀ q ∈ Metric.ball (0 : E4) r, c ≤ probeWeight f q := by
  let b : ContDiffBump (0 : E4) := ⟨1, 2, by norm_num, by norm_num⟩
  let f : Probe E4 := (b.hasCompactSupport.comp_left (show Complex.ofReal 0 = 0 from rfl)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hf : ∀ x, f x = (b x : ℂ) := fun _ => rfl
  have hzero : testPlus f (0 : E4) = Complex.ofReal (∫ x, (b x : ℝ)) := by
    rw [testPlus_apply]
    simp_rw [Probe.plane_zero, one_mul, hf]
    exact integral_ofReal
  have hne : testPlus f (0 : E4) ≠ 0 := fun h =>
    (Complex.ofReal_ne_zero.mpr (b.integral_pos (μ := volume)).ne') (hzero.symm.trans h)
  have hpos : 0 < probeWeight f (0 : E4) := pow_pos (nnnorm_pos.mpr hne) 2
  let c := probeWeight f (0 : E4) / 2
  have hc : 0 < c := div_pos hpos (by norm_num)
  have hlt : c < probeWeight f (0 : E4) := div_lt_self hpos (by norm_num)
  have hn : {q | c < probeWeight f q} ∈ 𝓝 (0 : E4) :=
    ((isOpen_lt continuous_const (probe_cont f)).mem_nhds hlt)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hn
  have hfComp : HasCompactSupport ⇑f := by
    change HasCompactSupport (Complex.ofReal ∘ b)
    exact b.hasCompactSupport.comp_left Complex.ofReal_zero
  exact ⟨f, r, c, hfComp, hr, hc, fun q hq => (hsub hq).le⟩


include hL in
/-- The undamped centered trace measure in each native character, with its
fixed Fourier normalization and strictly separated point returns. -/
theorem tracePhaseMeasure_withFiniteDamping (i : F.α.space.X) :
    ∃ μ : Measure E4, μ.HasTemperateGrowth ∧ μ Mink.coneᶜ = 0 ∧
      (∀ f : Probe E4, (L.actors i).momentum.diagonal
        (excitation (L.actors i).operators (pinned F) f) =
          μ.withDensity fun q => (probeWeight f q : ℝ≥0∞)) ∧
      (∀ s : ℝ≥0, 0 < s →
        IsFiniteMeasure (OS.Semigroup.transform timeAxis (2 * (s : ℝ)) μ)) ∧
      (∀ s : ℝ≥0, 0 < s →
        S.useAt (F.α.ensemble i) (opposed ((2 : ℝ) * s)) (fun _ => ⟨4, center F⟩) =
          (↑(((OS.Semigroup.transform timeAxis (2 * (s : ℝ)) μ).real Set.univ : ℝ)) : ℂ)) := by
  obtain ⟨Y, hY, hR⟩ := (L.cards i).reveals
  have hCore := (L.cores i).induced
  have he := (hR (L.actors i).J hCore).2
  rw [hY] at he
  let v := pinned F
  let μ := spectralMeasure Y.bits v
  have hm : (L.contours i).waves.Breathes := by rw [← hY]; exact Y.power.1
  have hme := (L.cards i).fromPhase.emerges
  refine ⟨μ, spectral_temperate he hm v, spectral_forward he hm hme (hL.isTheory i) v,
    mass_read he hm hme (hL.isTheory i) v,
    (fun s hs => by
      change IsFiniteMeasure (OS.Semigroup.transform timeAxis (2 * (s : ℝ)) (spectralMeasure Y.bits v))
      rw [damp he v s hs]
      infer_instance), ?_⟩
  intro s hs
  let z : S.Tag := ⟨4, center F⟩
  have hroot := (L.cards i).fromPhase.heat.roots 2 (fun _ => z) 0 (pairH s) (east_pairH hs)
  have hp : trace (0 : Points 2) = 0 := by funext j; simp [trace]
  have hself : (L.actors i).J v = v := by rw [L.letters]; exact self_adjoint F
  have ht : pairV (L.actors i).J v = fun _ => v := by
    funext j; fin_cases j <;> simp [hself]
  have hcont :
      S.useAt (F.α.ensemble i) (opposed ((2 : ℝ) * s)) (fun _ => ⟨4, center F⟩) =
        (L.contours i).waves.restricted (pairV (L.actors i).J v) (pairH s) 0 := by
    rw [ht]
    unfold opposed Waves.restricted
    rw [show (2 * (s : ℝ)) / 2 = s by ring, hp,
      show shift (0 : Points 2) (pairH s) = fun j => (↑(pairH s j) : ℂ) * Complex.I by
        funext j; simp [shift]]
    exact hroot.symm
  rw [hcont, pair_restricted he v s hs, ← damp he v s hs]
  simp [μ]

include hL in
/-- The undamped native phase measure with the original point readout API. -/
theorem tracePhaseMeasure (i : F.α.space.X) :
    ∃ μ : Measure E4, μ.HasTemperateGrowth ∧ μ Mink.coneᶜ = 0 ∧
      (∀ f : Probe E4, (L.actors i).momentum.diagonal
        (excitation (L.actors i).operators (pinned F) f) =
          μ.withDensity fun q => (probeWeight f q : ℝ≥0∞)) ∧
      (∀ s : ℝ≥0, 0 < s →
        S.useAt (F.α.ensemble i) (opposed ((2 : ℝ) * s)) (fun _ => ⟨4, center F⟩) =
          (↑(((OS.Semigroup.transform timeAxis (2 * (s : ℝ)) μ).real Set.univ : ℝ)) : ℂ)) := by
  obtain ⟨μ, hTemperate, hCone, hProbe, _, hPoint⟩ := tracePhaseMeasure_withFiniteDamping F L hL i
  exact ⟨μ, hTemperate, hCone, hProbe, hPoint⟩

include hL in
/-- One compactly supported probe controls low energies in the undamped
point measure in every character, with common constants. -/
theorem uniform_tracePhase_lowEnergy :
    ∃ B u₀ : ℝ, 0 ≤ B ∧ 0 < u₀ ∧
      ∀ (i : F.α.space.X) (μ : Measure E4), μ Mink.coneᶜ = 0 →
        (∀ f : Probe E4, (L.actors i).momentum.diagonal
          (excitation (L.actors i).operators (pinned F) f) =
            μ.withDensity fun q => (probeWeight f q : ℝ≥0∞)) →
        ∀ u ∈ Ioc (0 : ℝ) u₀, μ (lowE u) < ∞ ∧ μ.real (lowE u) ≤ B * u ^ 2 := by
  obtain ⟨f, r, c, hf, hr, hc, hweight⟩ := compact_probe_weight_lower
  let A : SumOfWords S := [(1, [(pinned F, f)])]
  have hA : finite A := by
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    intro b hb
    rcases List.mem_singleton.mp hb with rfl
    exact hf
  obtain ⟨K, hK, hlight⟩ := hL.light A hA
  let u₀ : ℝ := min 1 (r / 3)
  have hcc : 0 < (c : ℝ) := hc
  refine ⟨K / c, u₀, div_nonneg hK hcc.le, lt_min zero_lt_one (by positivity), ?_⟩
  intro i μ hcone hcore u hu
  have h_u₁ : u ≤ 1 := hu.2.trans (min_le_left _ _)
  have h_ur : u ≤ r / 3 := hu.2.trans (min_le_right _ _)
  have hstands : stands (L.actors i).operators A =
      excitation (L.actors i).operators (pinned F) f := by
    unfold A
    rw [stands_cons, one_smul]
    simp [stands, operator, excitation]
  have hlight' := hlight i u ⟨hu.1, h_u₁⟩
  unfold νletter at hlight'
  rw [hstands, hcore] at hlight'
  have hm : MeasurableSet (lowE u) := measurable_low _
  have hconeAE : ∀ᵐ q ∂μ, q ∈ Mink.cone := by rw [ae_iff]; exact hcone
  have hlower : ∀ᵐ q ∂μ.restrict (lowE u),
      (c : ℝ≥0∞) ≤ (probeWeight f q : ℝ≥0∞) := by
    filter_upwards [ae_restrict_of_ae (s := lowE u) hconeAE,
      ae_restrict_mem (μ := μ) hm] with q hq hqu
    have ht : time q ∈ Ioc (0 : ℝ) u := hqu
    have hqn : ‖q‖ ≤ 2 * time q := by
      have hp : ‖spatial q‖ ≤ time q := hq
      nlinarith [Mink.squares q, norm_nonneg q, norm_nonneg (spatial q)]
    have hqr : q ∈ Metric.ball (0 : E4) r := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [hqn, ht.2]
    exact_mod_cast hweight q hqr
  have hmass : (c : ℝ≥0∞) * μ (lowE u) ≤
      (μ.withDensity fun q => (probeWeight f q : ℝ≥0∞)) (lowE u) := by
    rw [withDensity_apply _ hm, ← Measure.restrict_apply_univ,
      ← lintegral_const]
    exact lintegral_mono_ae hlower
  have hweight_ne : (μ.withDensity fun q => (probeWeight f q : ℝ≥0∞)) (lowE u) ≠ ∞ := by
    rw [← hcore]
    exact measure_ne_top _ _
  have hμfinite : μ (lowE u) < ∞ := by
    apply lt_top_iff_ne_top.mpr
    intro h
    have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
    rw [h, ENNReal.mul_top hc0] at hmass
    exact hweight_ne (top_le_iff.mp hmass)
  refine ⟨hμfinite, ?_⟩
  have hreal := ENNReal.toReal_mono hweight_ne hmass
  rw [ENNReal.toReal_mul] at hreal
  change (c : ℝ) * μ.real (lowE u) ≤ _ at hreal
  have hprod := hreal.trans hlight'
  calc
    μ.real (lowE u) ≤ K * u ^ 2 / c :=
      (le_div_iff₀ hcc).mpr (by simpa only [mul_comm] using hprod)
    _ = (K / c) * u ^ 2 := by ring

include hL in
/-- The unselected native centered point return is the average of the same
trace insertion over all reconstructed characters. -/
theorem native_tracePhase_average (s : ℝ≥0) (hs : 0 < s) :
    (∫ i, S.useAt (F.α.ensemble i) (opposed ((2 : ℝ) * s)) (fun _ => ⟨4, center F⟩)
      ∂F.α.space.μ) =
      S.useAt S (opposed ((2 : ℝ) * s)) (fun _ => ⟨4, center F⟩) := by
  let x := opposed ((2 : ℝ) * s)
  let v : Fin 2 → S.Tag := fun _ => ⟨4, center F⟩
  let tokens : Fin 2 → C.book.Token := fun _ => ⟨4, S.representative 4 (center F)⟩
  let w := Word.realize tokens x
  have hx : x = place (0 : SpacePoints 2) (pairH s) := by
    unfold x opposed
    rw [show (2 * (s : ℝ)) / 2 = s by ring]
  have hw : Word.distinct w :=
    (Word.realized ..).mpr (by rw [hx]; exact clear (east_pairH hs) _)
  have hread (T : Table C.book) : S.useAt T x v = T.expect w :=
    (T.readAt tokens x).symm
  change (∫ i, S.useAt (F.α.ensemble i) x v ∂F.α.space.μ) = S.useAt S x v
  simp_rw [hread]
  exact hL.at_words w hw

/-- Positive four-offset spectral excess at a fixed physical stride. The
energy is clipped at zero as in the positive reference transition measure. -/
def clippedSignedTraceTest (τ M E : ℝ) : ℝ :=
  let x := Real.exp (-τ * max 0 E)
  let a := Real.exp (-τ * M)
  max 0 ((x ^ 2 - a ^ 2) * (1 - x))

theorem clippedSignedTraceTest_eq_fourOffset (τ M E : ℝ) :
    clippedSignedTraceTest τ M E =
      let x := Real.exp (-τ * max 0 E)
      max 0 ((x ^ 2 - Real.exp (-(2 * τ * M))) * (1 - x)) := by
  have h : (Real.exp (-τ * M)) ^ 2 = Real.exp (-(2 * τ * M)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simp only [clippedSignedTraceTest, h]

theorem clippedSignedTraceTest_eq_zero {τ M E : ℝ} (hτ : 0 ≤ τ)
    (hM : 0 ≤ M) (hE : E ∉ Ioc (0 : ℝ) M) : clippedSignedTraceTest τ M E = 0 := by
  by_cases he : E ≤ 0
  · simp [clippedSignedTraceTest, max_eq_left he]
  have hME : M < E := lt_of_not_ge fun hh => hE ⟨lt_of_not_ge he, hh⟩
  let x := Real.exp (-τ * max 0 E)
  let a := Real.exp (-τ * M)
  have hx : 0 ≤ x := (Real.exp_pos _).le
  have ha : 0 ≤ a := (Real.exp_pos _).le
  have hxa : x ≤ a := Real.exp_le_exp.mpr (by
    rw [max_eq_right (lt_of_not_ge he).le]
    exact mul_le_mul_of_nonpos_left hME.le (neg_nonpos.mpr hτ))
  have ha₁ : a ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ) hM)
  change max 0 ((x ^ 2 - a ^ 2) * (1 - x)) = 0
  exact max_eq_left (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (pow_le_pow_left₀ hx hxa 2)) (sub_nonneg.mpr (hxa.trans ha₁)))

theorem clippedSignedTraceTest_le {τ M E : ℝ} (hτ : 0 ≤ τ) (hM : 0 ≤ M) :
    clippedSignedTraceTest τ M E ≤ (τ * M) ^ 2 / 2 := by
  let x := Real.exp (-τ * max 0 E)
  let a := Real.exp (-τ * M)
  have hx : 0 ≤ x := (Real.exp_pos _).le
  have ha : 0 ≤ a := (Real.exp_pos _).le
  have hx₁ : x ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ) (le_max_left _ _))
  have ha₁ : a ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ) hM)
  by_cases h : x ≤ a
  · have hs : x ^ 2 - a ^ 2 ≤ 0 := sub_nonpos.mpr (pow_le_pow_left₀ hx h 2)
    change max 0 ((x ^ 2 - a ^ 2) * (1 - x)) ≤ (τ * M) ^ 2 / 2
    rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr hx₁))]
    positivity
  have hax : a ≤ x := (lt_of_not_ge h).le
  have hf : 0 ≤ (x - a) * (1 - x) := mul_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hx₁)
  have hprod : (x - a) * (1 - x) ≤ (1 - a) ^ 2 / 4 := by
    nlinarith [sq_nonneg (2 * x - a - 1)]
  have hexp : 1 - a ≤ τ * M := by
    have he := Real.add_one_le_exp (-τ * M)
    change -τ * M + 1 ≤ a at he
    linarith
  change max 0 ((x ^ 2 - a ^ 2) * (1 - x)) ≤ (τ * M) ^ 2 / 2
  have heq : (x ^ 2 - a ^ 2) * (1 - x) = (x + a) * ((x - a) * (1 - x)) := by ring
  rw [heq, max_eq_right (mul_nonneg (add_nonneg hx ha) hf)]
  calc
    (x + a) * ((x - a) * (1 - x)) ≤ 2 * ((x - a) * (1 - x)) :=
      mul_le_mul_of_nonneg_right (by linarith) hf
    _ ≤ 2 * ((1 - a) ^ 2 / 4) := mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = (1 - a) ^ 2 / 2 := by ring
    _ ≤ (τ * M) ^ 2 / 2 := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr ha₁) hexp 2) (by norm_num)

/-- On the low-energy band the signed kernel retains a factor of the
energy increment. Keeping that factor is useful under time damping. -/
theorem clippedSignedTraceTest_le_energy {τ M E : ℝ}
    (hτ : 0 ≤ τ) (hM : 0 ≤ M) (hE : 0 ≤ E) :
    clippedSignedTraceTest τ M E ≤ 2 * τ ^ 2 * M * E := by
  let x := Real.exp (-τ * max 0 E)
  let a := Real.exp (-τ * M)
  have hx : 0 ≤ x := (Real.exp_pos _).le
  have ha : 0 ≤ a := (Real.exp_pos _).le
  have hx₁ : x ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ) (le_max_left _ _))
  have ha₁ : a ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ) hM)
  have hxE : 1 - x ≤ τ * E := by
    have h := Real.add_one_le_exp (-τ * E)
    have hh : x = Real.exp (-τ * E) := by dsimp [x]; rw [max_eq_right hE]
    rw [hh]
    linarith
  have haM : 1 - a ≤ τ * M := by
    have h := Real.add_one_le_exp (-τ * M)
    change -τ * M + 1 ≤ a at h
    linarith
  change max 0 ((x ^ 2 - a ^ 2) * (1 - x)) ≤ _
  apply max_le (by positivity)
  rw [show x ^ 2 - a ^ 2 = (x + a) * (x - a) by ring, mul_assoc]
  by_cases hxa : a ≤ x
  · calc
      (x + a) * ((x - a) * (1 - x)) ≤ 2 * ((x - a) * (1 - x)) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (sub_nonneg.mpr hxa) (sub_nonneg.mpr hx₁))
      _ ≤ 2 * ((τ * M) * (τ * E)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul ((sub_le_sub_right hx₁ a).trans haM) hxE
          (sub_nonneg.mpr hx₁) (mul_nonneg hτ hM)
      _ = 2 * τ ^ 2 * M * E := by ring
  · exact (mul_nonpos_of_nonneg_of_nonpos (add_nonneg hx ha)
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hxa)) (sub_nonneg.mpr hx₁))).trans
        (by positivity)

/-- The clipped positive test integrated at the strictly positive reference
time in one exact native trace measure. -/
def anchoredSignedTraceIntegral (μ : Measure E4) (t τ M : ℝ) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal (Real.exp (-(2 * t) * time q) *
    clippedSignedTraceTest τ M (time q)) ∂μ

/-- The anchored signed test is dominated by the first energy moment
of the damped measure on the positive low-energy band. -/
theorem anchoredSignedTraceIntegral_le_energyMoment (μ : Measure E4) (t : ℝ)
    {τ M : ℝ} (hτ : 0 ≤ τ) (hM : 0 ≤ M) :
    anchoredSignedTraceIntegral μ t τ M ≤ ENNReal.ofReal (2 * τ ^ 2 * M) *
      ∫⁻ q in lowE M, ENNReal.ofReal (time q * Real.exp (-(2 * t) * time q)) ∂μ := by
  let a := 2 * τ ^ 2 * M
  let f (q : E4) := ENNReal.ofReal (time q * Real.exp (-(2 * t) * time q))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hcont : Continuous time := PiLp.continuous_apply 2 _ timeAxis
  have hf : Measurable f :=
    (hcont.mul (Real.continuous_exp.comp (continuous_const.mul hcont))).measurable.ennreal_ofReal
  calc
    _ ≤ ∫⁻ q, (lowE M).indicator (fun q => ENNReal.ofReal a * f q) q ∂μ := by
      unfold anchoredSignedTraceIntegral
      apply lintegral_mono
      intro q
      by_cases hq : q ∈ lowE M
      · rw [indicator_of_mem hq]
        have htq : 0 ≤ time q := (show time q ∈ Ioc (0 : ℝ) M from hq).1.le
        rw [show ENNReal.ofReal a * f q =
          ENNReal.ofReal (a * (time q * Real.exp (-(2 * t) * time q))) from
          (ENNReal.ofReal_mul ha).symm]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ Real.exp (-(2 * t) * time q) * (a * time q) :=
            mul_le_mul_of_nonneg_left (clippedSignedTraceTest_le_energy hτ hM htq) (Real.exp_pos _).le
          _ = _ := by ring
      · change ENNReal.ofReal (Real.exp (-(2 * t) * time q) *
          clippedSignedTraceTest τ M (time q)) ≤ _
        rw [indicator_of_notMem hq, clippedSignedTraceTest_eq_zero hτ hM hq,
          mul_zero, ENNReal.ofReal_zero]
    _ = _ := by rw [lintegral_indicator (measurable_low M), lintegral_const_mul _ hf]

theorem anchoredSignedTraceIntegral_le {μ : Measure E4} {t τ M B : ℝ}
    (ht : 0 ≤ t) (hτ : 0 ≤ τ) (hM : 0 ≤ M) (hfin : μ (lowE M) < ∞)
    (hB : μ.real (lowE M) ≤ B * M ^ 2) :
    anchoredSignedTraceIntegral μ t τ M ≤ ENNReal.ofReal (B * τ ^ 2 * M ^ 4 / 2) := by
  let k : ℝ := (τ * M) ^ 2 / 2
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hd (q : E4) :
      ENNReal.ofReal (Real.exp (-(2 * t) * time q) * clippedSignedTraceTest τ M (time q)) ≤
        (lowE M).indicator (fun _ => ENNReal.ofReal k) q := by
    by_cases hq : q ∈ lowE M
    · have htime : time q ∈ Ioc (0 : ℝ) M := hq
      have hsmall : Real.exp (-(2 * t) * time q) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (show 0 ≤ (2 : ℝ) * t by positivity)) htime.1.le)
      rw [indicator_of_mem hq]
      apply ENNReal.ofReal_le_ofReal
      calc
        Real.exp (-(2 * t) * time q) * clippedSignedTraceTest τ M (time q) ≤
            clippedSignedTraceTest τ M (time q) :=
          mul_le_of_le_one_left (le_max_left _ _) hsmall
        _ ≤ k := clippedSignedTraceTest_le hτ hM
    · rw [indicator_of_notMem hq, clippedSignedTraceTest_eq_zero hτ hM hq, mul_zero,
        ENNReal.ofReal_zero]
  unfold anchoredSignedTraceIntegral
  calc
    _ ≤ ∫⁻ q, (lowE M).indicator (fun _ => ENNReal.ofReal k) q ∂μ := lintegral_mono hd
    _ = ENNReal.ofReal k * μ (lowE M) := by
      rw [lintegral_indicator (measurable_low M), lintegral_const, Measure.restrict_apply_univ]
    _ = ENNReal.ofReal (k * μ.real (lowE M)) := by
      rw [ENNReal.ofReal_mul hk, measureReal_def, ENNReal.ofReal_toReal hfin.ne]
    _ ≤ ENNReal.ofReal (B * τ ^ 2 * M ^ 4 / 2) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        k * μ.real (lowE M) ≤ k * (B * M ^ 2) := mul_le_mul_of_nonneg_left hB hk
        _ = B * τ ^ 2 * M ^ 4 / 2 := by dsimp [k]; ring

include hL in
/-- The native Ward-trace measure has a uniformly quartic upper bound for
the anchored signed spectral test in every character. -/
theorem uniform_tracePhase_signedIntegral :
    ∃ B M₀ : ℝ, 0 ≤ B ∧ 0 < M₀ ∧
      ∀ (i : F.α.space.X) (μ : Measure E4), μ Mink.coneᶜ = 0 →
        (∀ f : Probe E4, (L.actors i).momentum.diagonal
          (excitation (L.actors i).operators (pinned F) f) =
            μ.withDensity fun q => (probeWeight f q : ℝ≥0∞)) →
        ∀ t τ M : ℝ, 0 < t → 0 < τ → M ∈ Ioc (0 : ℝ) M₀ →
          anchoredSignedTraceIntegral μ t τ M ≤ ENNReal.ofReal (B * τ ^ 2 * M ^ 4 / 2) := by
  obtain ⟨B, M₀, hB, hM₀, hbound⟩ := uniform_tracePhase_lowEnergy F L hL
  refine ⟨B, M₀, hB, hM₀, ?_⟩
  intro i μ hcone hread t τ M ht hτ hM
  obtain ⟨hfin, hmass⟩ := hbound i μ hcone hread M hM
  exact anchoredSignedTraceIntegral_le ht.le hτ.le hM.1.le hfin hmass

#print axioms native_tracePhase_average
#print axioms uniform_tracePhase_signedIntegral
#print axioms tracePhaseMeasure
#print axioms uniform_tracePhase_lowEnergy

end NovemberBridge.NativeWardTraceLowEnergy
