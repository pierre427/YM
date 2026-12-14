import NovemberBridge.WilsonNativeSlabSignedContrast
import NovemberBridge.WilsonComplexSlabThermalDecrement
import NovemberBridge.MatchedNativeWordAlignment

/-! The wrap-around vacuum loss is suppressed by the ratio of the stride
to the complementary leg, using a positive-lag reflected reference. -/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonNativeSlabBackwardArrival

open Filter ReflectedSlabTransferTrace WilsonThermalTransitionWindow
open WilsonNativeSlabSignedContrast WilsonComplexSlabThermalDecrement
open MathIR.YM.SU2PhysicalTransferEigenbasis
open scoped Topology

theorem b0s_sub_le_positiveReference {ι : Type} [DecidableEq ι]
    (D : SpectralPairData ι) {a k s : ℕ} (ha : a ≤ k) :
    D.b0s k - D.b0s (k+s) ≤ ((s : ℝ) / (((k-a : ℕ) : ℝ)+1)) * D.b0s a := by
  let W (n : ℕ) (i : ι) := if i = D.i₀ then 0 else D.ρ i ^ n * D.c D.i₀ i
  have hS (n : ℕ) : Summable (W n) := D.summable_ite
    (fun i => mul_nonneg (D.pow_nonneg' i n) (D.c_nonneg D.i₀ i)) (D.summable_row_pow n D.i₀)
  change (∑' i, W k i) - (∑' i, W (k+s) i) ≤
    ((s : ℝ) / (((k-a : ℕ) : ℝ)+1)) * (∑' i, W a i)
  rw [← Summable.tsum_sub (hS k) (hS (k+s)), ← tsum_mul_left]
  apply ((hS k).sub (hS (k+s))).tsum_le_tsum _ ((hS a).mul_left _)
  intro i
  by_cases hi : i = D.i₀
  · simp [W, hi]
  let x := D.ρ i
  have hx : 0 ≤ x := D.ρ_nonneg i
  simp only [W, if_neg hi]
  change x^k * D.c D.i₀ i - x^(k+s) * D.c D.i₀ i ≤
    ((s : ℝ) / (((k-a : ℕ) : ℝ)+1)) * (x^a * D.c D.i₀ i)
  have hfact : x^k = x^(k-a)*x^a := by rw [← pow_add, Nat.sub_add_cancel ha]
  rw [pow_add x k s, hfact]
  calc
    _ = x^(k-a) * (1-x^s) * (x^a*D.c D.i₀ i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_mul_one_sub_pow_le hx (D.ρ_le_one i) _ _)
      (mul_nonneg (pow_nonneg hx _) (D.c_nonneg _ _))

variable (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}

private theorem unitGap : PhysTransferGap l hβ 0 := by
  unfold PhysTransferGap
  simpa using (physTransferOpL2_spectral (NovSpatialTorus l) hβ).2.2.1 (show 0 ≤ (1 : ℕ) by omega)

theorem complexVacuumLaunch_le_native (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {a : ℕ}
    (ha : 1 ≤ a) (hL : 2*w+a+2 ≤ l.val) :
    complexVacuumLaunch l hβ F a ≤ nativeReflectedComplexSlabPair l β F a (by omega) := by
  let hgap := unitGap l hβ
  have hZ := one_le_normPartition l hβ F.rePart hl F.re_gaugeInvariant 0 le_rfl hgap
  have hOne (G : BoundedSlabMark (NovSpatialTorus l) w)
      (hG : IsSlabGaugeInvariant (NovSpatialTorus l) G) :
      (unitCapSpecData l hβ G hG).b0s a / normPartition l hβ l.val ≤
        nativeReflectedSlabPair l β G a (by omega) := by
    rw [← reflectedMoment_eq_native l β G a (by omega),
      reflectedMoment_eq_ratio l hβ G hl hG 0 le_rfl hgap ha (by omega)]
    apply div_le_div_of_nonneg_right _ (by linarith)
    let D := unitCapSpecData l hβ G hG
    change D.b0s a ≤ D.numer (l.val - 2*w-a) a
    rw [D.numer_eq_blocks (by omega : 2 ≤ l.val-2*w-a)]
    linarith [D.vac_nonneg, D.bs0_nonneg (l.val-2*w-a), D.bss_nonneg (l.val-2*w-a) a]
  rw [complexVacuumLaunch, nativeReflectedComplexSlabPair_eq_add, add_div]
  exact add_le_add (hOne F.rePart F.re_gaugeInvariant) (hOne F.imPart F.im_gaugeInvariant)

/-- The loss in the backward vacuum arm is bounded using a positive-lag
periodic return of the reflected mark. The comparison uses the original partition. -/
theorem backwardVacuumLoss_le_reflected_reference (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {a p s : ℕ}
    (ha : 1 ≤ a) (hap : a ≤ p) (hL : 2*w+a+2 ≤ l.val) :
    let A := complexVacuumArrival l hβ F p - complexVacuumArrival l hβ F (p+s)
    0 ≤ A ∧ A ≤ ((s : ℝ) / (((p-a : ℕ) : ℝ)+1)) *
      nativeReflectedComplexSlabPair l β (reflectComplexSlabMark (NovSpatialTorus l) F) a (by omega) := by
  let G := reflectComplexSlabMark (NovSpatialTorus l) F
  let f : ℝ := (s : ℝ) / (((p-a : ℕ) : ℝ)+1)
  have hf : 0 ≤ f := by dsimp [f]; positivity
  have hZ := one_le_normPartition l hβ G.rePart hl G.re_gaugeInvariant 0 le_rfl (unitGap l hβ)
  have hre := div_le_div_of_nonneg_right
    (b0s_sub_le_positiveReference (unitCapSpecData l hβ G.rePart G.re_gaugeInvariant) (s := s) hap)
    (by linarith : 0 ≤ normPartition l hβ l.val)
  have him := div_le_div_of_nonneg_right
    (b0s_sub_le_positiveReference (unitCapSpecData l hβ G.imPart G.im_gaugeInvariant) (s := s) hap)
    (by linarith : 0 ≤ normPartition l hβ l.val)
  refine ⟨sub_nonneg.mpr (complexVacuumArrival_antitone l hβ hl F (by omega)), ?_⟩
  change complexVacuumArrival l hβ F p - complexVacuumArrival l hβ F (p+s) ≤ f * _
  have heq (k : ℕ) : complexVacuumArrival l hβ F k = complexVacuumLaunch l hβ G k :=
    (complexVacuumLaunch_reflect_eq_reverse l hβ F k).symm
  rw [heq, heq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (complexVacuumLaunch_le_native l hβ hl G ha hL) hf)
  simp only [complexVacuumLaunch, add_div, sub_div, ← mul_div_assoc, mul_add] at hre him ⊢
  dsimp [G, f] at hre him ⊢
  linarith only [hre, him]

section Matched

open YangMills

variable {g : GaugeGroup}

private theorem reflectedMark_transport_reference (D : YM.Family g.core) (hD : D.Makes)
    {C : WilsonFamily g} (H : wilsonFamily D = C) (v : D.book.Token)
    {N p : ℕ} {t step : ℝ} (ht : 0 ≤ t) (hstep : 0 ≤ step) {w d : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus (C.period p * C.denominator N)) w)
    (hmark : TransportedNativeSingletonLiteralMark D H v N p t w d F)
    (hL : w+d+w < (C.period p * C.denominator N).val) :
    (C.finiteMoment N p (H ▸ nativeSingletonReflectedTokens D (D.book.reflectedToken YM.timeAxis v))
      (alignedRayNodes C N p (nativeSingletonReflectedPoints t)
        nativeSingletonReflectionMask step 0)).re =
      nativeReflectedComplexSlabPair (C.period p * C.denominator N) (C.beta N p)
        (reflectComplexSlabMark _ F) d hL := by
  subst C
  exact nativeSingleton_reflectedMark_reference D hD v ht hstep F hmark hL

private theorem literal_gap_le_strideMultiple (D : YM.Family g.core)
    {C : WilsonFamily g} (H : wilsonFamily D = C) (v : D.book.Token)
    {N p : ℕ} {t step : ℝ} (hstep : 0 < step) {w d : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus (C.period p * C.denominator N)) w)
    (hmark : TransportedNativeSingletonLiteralMark D H v N p t w d F) :
    d ≤ (2*⌈t / step⌉₊)*⌈step / C.mesh N⌉₊ := by
  subst C
  obtain ⟨_, hd, _⟩ : NativeSingletonLiteralMark D v N p t w d F := hmark
  let C := wilsonFamily D
  let a := ⌈t / C.mesh N⌉₊
  let c := ⌈t / step⌉₊
  let s := ⌈step / C.mesh N⌉₊
  have hmesh : 0 < C.mesh N := by unfold C WilsonFamily.mesh; positivity
  have hc : t ≤ (c : ℝ)*step := (div_le_iff₀ hstep).mp (Nat.le_ceil _)
  have ha : a ≤ c*s := by
    apply Nat.ceil_le.mpr
    push_cast
    calc
      t / C.mesh N ≤ (c*step) / C.mesh N := div_le_div_of_nonneg_right hc hmesh.le
      _ = c*(step / C.mesh N) := by ring
      _ ≤ c*(s : ℝ) := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
  change d = 2*(a - max 1 (stencilRadius (D.localSection v.1).stencil)) at hd
  rw [hd, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _ |>.trans ha)

/-- The reflected reference times the stride-to-complement ratio is
arbitrarily small on every fixed matched ray horizon. -/
theorem eventually_nativeSingleton_reflectedRatio_small
    {run : Wilson.Construction g} (matched : PerturbativeMatching.MatchedRun run)
    {periods : ℕ → ℕ} (hp : StrictMono periods)
    (D : YM.Family g.core) (H : wilsonFamily D = run.family) (hD : D.Makes) (v : D.book.Token)
    {t step : ℝ} (ht : 0 < t) (hstep : 0 < step) (K₀ : ℕ) {η : ℝ} (hη : 0 < η) :
    let choice := run.refine periods hp
    let volume := periods ∘ choice.indices
    ∃ K : ℕ, K₀ ≤ K ∧ ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      let p := volume j
      let L := run.family.period p * run.family.denominator N
      let s := ⌈step / run.family.mesh N⌉₊
      ∀ (w d : ℕ) (F : ComplexSlabMark (NovSpatialTorus L) w),
        w+(d+K*s)+w+2 ≤ L.val →
        TransportedNativeSingletonLiteralMark D H v N p t w d F →
        ∀ r < K₀,
          d ≤ L.val-2*w-(d+(r+1)*s) ∧
            ((s : ℝ) / (((L.val-2*w-(d+(r+1)*s)-d : ℕ) : ℝ)+1)) *
              nativeComplexSlabRay L (run.family.beta N p) (reflectComplexSlabMark _ F) d s 0 ≤ η := by
  intro choice volume
  let word : Fin 2 → run.family.Token :=
    H ▸ nativeSingletonReflectedTokens D (D.book.reflectedToken YM.timeAxis v)
  let point := reflectedRayPoint (nativeSingletonReflectedPoints t)
    nativeSingletonReflectionMask step 0
  let C₀ := (choice.hierarchy.correlation none (choice.hierarchy.project ∘ word) point).re
  let B := max 1 (C₀+1)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hBound : C₀ < B := (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_right _ _)
  obtain ⟨T, hThreshold⟩ := exists_nat_gt (B/η)
  have hT : 0 < (T : ℝ) := (div_pos hB hη).trans hThreshold
  have hBT : B < (T : ℝ)*η := (div_lt_iff₀ hη).mp hThreshold
  let W := 2*⌈t / step⌉₊
  let K := K₀+T+W
  refine ⟨K, by dsimp [K]; omega, ?_⟩
  obtain ⟨hInner, hOuter⟩ := matchedAlignedRayPointReturns matched hp word
    (nativeSingletonReflectedPoints t) nativeSingletonReflectionMask step 0
    (nativeSingleton_ray_separated ht hstep.le 0)
  have hR := Complex.continuous_re.continuousAt.tendsto.comp hOuter
  filter_upwards [hInner, hR.eventually_lt_const hBound] with j hj hjB
  have hN := Complex.continuous_re.continuousAt.tendsto.comp hj
  filter_upwards [hN.eventually_lt_const hjB] with N hNB
  intro p L s w d F hspan hmark r hr
  have hdW : d ≤ W*s := literal_gap_le_strideMultiple D H v hstep F hmark
  have hrK : r+1 ≤ K₀ := by omega
  have hstepK : (r+1)*s ≤ K₀*s := Nat.mul_le_mul_right s hrK
  have hspan' : w+(d+(K₀*s+T*s+W*s))+w+2 ≤ L.val := by
    simpa only [K, Nat.add_mul] using hspan
  let pBack := L.val-2*w-(d+(r+1)*s)
  have hBack : d+T*s ≤ pBack := by dsimp [pBack]; omega
  have hReference := reflectedMark_transport_reference D hD H v ht.le hstep.le F hmark
    (show w+d+w < L.val by omega)
  change (run.family.finiteMoment N p word (alignedRayNodes run.family N p
    (nativeSingletonReflectedPoints t) nativeSingletonReflectionMask step 0)).re < B at hNB
  rw [show (run.family.finiteMoment N p word (alignedRayNodes run.family N p
    (nativeSingletonReflectedPoints t) nativeSingletonReflectionMask step 0)).re = _
      from hReference] at hNB
  have hRatio : (s : ℝ) / (((pBack-d : ℕ) : ℝ)+1) ≤ 1/(T : ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hT).mpr
    have hMul : (s : ℝ)*(T : ℝ) ≤ ((pBack-d : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, Nat.cast_le]
      rw [Nat.mul_comm]
      omega
    linarith
  refine ⟨show d ≤ pBack by omega, ?_⟩
  have hfit : w+d+w < L.val := by omega
  simp only [nativeComplexSlabRay, Nat.zero_mul, Nat.add_zero, dif_pos hfit]
  calc
    _ ≤ ((s : ℝ) / (((pBack-d : ℕ) : ℝ)+1)) * B :=
      mul_le_mul_of_nonneg_left hNB.le (by positivity)
    _ ≤ 1/(T : ℝ)*B := mul_le_mul_of_nonneg_right hRatio hB.le
    _ ≤ η := by
      rw [one_div, inv_mul_eq_div]
      exact (div_le_iff₀ hT).mpr (by linarith only [hBT])

/-- Any literal cutoff mark fitting a suitably enlarged observation horizon
has arbitrarily small backward vacuum loss at every index of the original
fixed horizon. The reference bound is obtained from the matched return of
the reflected microscopic token, before taking the selected period limit. -/
theorem eventually_nativeSingleton_backwardArrival_small
    {run : Wilson.Construction g} (matched : PerturbativeMatching.MatchedRun run)
    {periods : ℕ → ℕ} (hp : StrictMono periods)
    (D : YM.Family g.core) (H : wilsonFamily D = run.family) (hD : D.Makes) (v : D.book.Token)
    {t step : ℝ} (ht : 0 < t) (hstep : 0 < step) (K₀ : ℕ) {η : ℝ} (hη : 0 < η) :
    let choice := run.refine periods hp
    let volume := periods ∘ choice.indices
    ∃ K : ℕ, K₀ ≤ K ∧ ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      let p := volume j
      let L := run.family.period p * run.family.denominator N
      let s := ⌈step / run.family.mesh N⌉₊
      ∀ (hβ : 0 ≤ run.family.beta N p) (w d : ℕ) (F : ComplexSlabMark (NovSpatialTorus L) w),
        3 ≤ L.val → 0 < d → w+(d+K*s)+w+2 ≤ L.val →
        TransportedNativeSingletonLiteralMark D H v N p t w d F →
        ∀ r < K₀,
          let A := complexVacuumArrival L hβ F (L.val-2*w-(d+(r+1)*s)) -
            complexVacuumArrival L hβ F (L.val-2*w-(d+r*s))
          d ≤ L.val-2*w-(d+(r+1)*s) ∧ 0 ≤ A ∧ A ≤ η := by
  intro choice volume
  obtain ⟨K, hK, hsmall⟩ :=
    eventually_nativeSingleton_reflectedRatio_small matched hp D H hD v ht hstep K₀ hη
  refine ⟨K, hK, ?_⟩
  filter_upwards [hsmall] with j hj
  filter_upwards [hj] with N hN
  intro p L s hβ w d F hl hd hspan hmark r hr
  let pBack := L.val-2*w-(d+(r+1)*s)
  obtain ⟨ha, hbound⟩ := hN w d F hspan hmark r hr
  change d ≤ pBack at ha
  change ((s : ℝ) / (((pBack-d : ℕ) : ℝ)+1)) *
    nativeComplexSlabRay L (run.family.beta N p) (reflectComplexSlabMark _ F) d s 0 ≤ η at hbound
  have hfit : 2*w+d+2 ≤ L.val := by omega
  have hstepFit := Nat.mul_le_mul_right s (show r+1 ≤ K by omega)
  have hnext : pBack+s = L.val-2*w-(d+r*s) := by
    dsimp only [pBack]
    rw [Nat.add_mul, one_mul] at hstepFit ⊢
    omega
  change d ≤ pBack ∧ 0 ≤ complexVacuumArrival L hβ F pBack -
      complexVacuumArrival L hβ F (L.val-2*w-(d+r*s)) ∧
    complexVacuumArrival L hβ F pBack - complexVacuumArrival L hβ F (L.val-2*w-(d+r*s)) ≤ η
  rw [← hnext]
  obtain ⟨h₀, h₁⟩ := backwardVacuumLoss_le_reflected_reference L hβ hl F
    (a := d) (p := pBack) (s := s) hd ha hfit
  have hReadable : w+d+w < L.val := by omega
  simp only [nativeComplexSlabRay, Nat.zero_mul, Nat.add_zero, dif_pos hReadable] at hbound
  exact ⟨ha, h₀, h₁.trans hbound⟩

/-- The backward vacuum loss on the literal matched Ward-trace slab can be
made uniformly small on any fixed physical ray horizon. The same cutoff mark
retains the positive initial observed drop and all the matched observations
in that horizon. -/
theorem matched_nativeGradeFourTrace_backwardArrival_small
    {run : Wilson.Construction g} (matched : PerturbativeMatching.MatchedRun run)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods) :
    let choice := run.refine periods hp
    let volume := periods ∘ choice.indices
    ∃ (D : YM.Family g.core) (H : wilsonFamily D = run.family)
        (v : (wilsonFamily D).Token),
      v.1 = 4 ∧ choice.hierarchy.project (H ▸ v) = ⟨4, choice.hierarchy.centeredTrace⟩ ∧
      ∃ (t step c : ℝ), 0 < t ∧ 0 < step ∧ 0 < c ∧
        ∀ K₀ : ℕ, 2 ≤ K₀ → ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ᶠ N in atTop,
          let p := volume j
          let L := run.family.period p * run.family.denominator N
          let s := ⌈step / run.family.mesh N⌉₊
          let word : Fin 2 → run.family.Token := H ▸ nativeSingletonReflectedTokens D v
          ∃ (hβ : 0 ≤ run.family.beta N p) (w d : ℕ) (F : ComplexSlabMark (NovSpatialTorus L) w),
            3 ≤ L.val ∧ 0 < d ∧ w+(d+K₀*s)+w+2 ≤ L.val ∧
            TransportedNativeSingletonLiteralMark D H v N p t w d F ∧
            (∀ r ≤ K₀, (run.family.finiteMoment N p word
              (alignedRayNodes run.family N p (nativeSingletonReflectedPoints t)
                nativeSingletonReflectionMask step r)).re =
                nativeComplexSlabRay L (run.family.beta N p) F d s r) ∧
            c ≤ nativeComplexSlabRay L (run.family.beta N p) F d s 1 -
              nativeComplexSlabRay L (run.family.beta N p) F d s 2 ∧
            ∀ r < K₀,
              let A := complexVacuumArrival L hβ F (L.val-2*w-(d+(r+1)*s)) -
                complexVacuumArrival L hβ F (L.val-2*w-(d+r*s))
              d ≤ L.val-2*w-(d+(r+1)*s) ∧ 0 ≤ A ∧ A ≤ η := by
  intro choice volume
  obtain ⟨D, H, v, hD, hgrade, hproject, t, step, ht, hstep, hband, _⟩ :=
    matched_nativeGradeFourTrace_literal_thermal_readout matched hg hp
  obtain ⟨E, U, c, _, _, hc, hband⟩ := hband
  refine ⟨D, H, v, hgrade, hproject, t, step, 4*c, ht, hstep, by positivity, ?_⟩
  intro K₀ hK₀ η hη
  obtain ⟨K, hK, hArrival⟩ :=
    eventually_nativeSingleton_backwardArrival_small matched hp D H hD v ht hstep K₀ hη
  filter_upwards [hband K (by omega), hArrival] with j hj hA
  filter_upwards [hj, hA] with N hN hBound
  dsimp only [volume, choice] at hN hBound ⊢
  obtain ⟨hβ, w, d, F, hread, _, hl, hd, hspan, hmark, hEarly⟩ := hN
  have hS := Nat.mul_le_mul_right (⌈step / run.family.mesh N⌉₊) hK
  exact ⟨hβ, w, d, F, hl, hd, by omega, hmark,
    fun r hr => hread r (hr.trans hK), hEarly,
    hBound hβ w d F hl hd hspan hmark⟩

end Matched

#print axioms backwardVacuumLoss_le_reflected_reference
#print axioms eventually_nativeSingleton_reflectedRatio_small
#print axioms eventually_nativeSingleton_backwardArrival_small
#print axioms matched_nativeGradeFourTrace_backwardArrival_small

end NovemberBridge.WilsonNativeSlabBackwardArrival
