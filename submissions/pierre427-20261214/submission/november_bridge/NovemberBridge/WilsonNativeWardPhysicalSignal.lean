import NovemberBridge.WilsonNativeSlabBackwardArrival
import NovemberBridge.WilsonNativeSlabThermalBridge
import NovemberBridge.WilsonSamePeriodThermalDecrement
import NovemberBridge.WilsonThermalTransitionRatio

/-!
# A physical lower bound from a matched Ward-trace margin

The positive-lag Wilson return bounds the vacuum reference. A single physical
energy threshold then pays the large-energy part of the early difference on
every fine cutoff. Only the excited contrast and backward loss need separate
thermal estimates.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonNativeWardPhysicalSignal

open ReflectedSlabTransferTrace WilsonThermalTransitionWindow WilsonNativeSlabSignedContrast
open WilsonComplexSlabThermalDecrement WilsonSamePeriodThermalDecrement WilsonNativeSlabBackwardArrival
open WilsonThermalTransitionRatio
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.OsterwalderSeiler

variable (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}

/-- A physical threshold chosen once from an early margin and a positive-lag
reference bound pays the high-energy part on every fine cutoff. -/
theorem exists_physical_vacuum_truncation {c B step : ℝ} (hc : 0 < c) (hB : 0 < B)
    (hstep : 0 < step) : ∃ E : ℝ, 0 < E ∧ Real.exp (-(step*E))*B ≤ c/4 := by
  let θ := c/(4*B)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  let E := max 1 (-Real.log θ / step)
  have hmul : -(Real.log θ) ≤ E*step :=
    (div_le_iff₀ hstep).mp (le_max_right 1 _)
  have hpow : Real.exp (-(step*E)) ≤ θ := by
    rw [← Real.exp_log hθ]
    exact Real.exp_le_exp.mpr (by linarith only [hmul])
  refine ⟨E, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  apply (mul_le_mul_of_nonneg_right hpow hB.le).trans_eq
  dsimp [θ]
  field_simp

/-- The physical lower bound retains the same constants along every fitted
later ray index. The early directed thermal allowance is measured in the
original cylinder normalization. -/
theorem nativeComplexSlabRay_forwardVacuum_ge_physical (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {d s r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hL : 2*w+(d+r*s)+s+2 ≤ l.val) {c B mesh step E : ℝ}
    (hc : 0 < c) (hE : 0 < E)
    (hstride₀ : step ≤ mesh*(s : ℝ)) (hstride₁ : mesh*(s : ℝ) ≤ 2*step)
    (hcut : Real.exp (-(step*E))*B ≤ c/4)
    (href : nativeComplexSlabRay l β F d s 0 ≤ B)
    (hdrop : c ≤ nativeComplexSlabRay l β F d s 1 - nativeComplexSlabRay l β F d s 2)
    (hthermal : complexThermalReference l hβ F (d+s) - complexThermalReference l hβ F (d+s+s) ≤ c/4) :
    (c/2)*Real.exp (-(2*step*((r-1 : ℕ) : ℝ)*E)) ≤
      complexVacuumLaunch l hβ F (d+r*s) - complexVacuumLaunch l hβ F (d+r*s+s) := by
  let k := d+s
  let t := d+r*s
  let q := Real.exp (-(mesh*E))
  have hq : 0 < q := Real.exp_pos _
  have hsk : s ≤ r*s := by simpa only [one_mul] using Nat.mul_le_mul_right s hr
  have hkt : k ≤ t := Nat.add_le_add_left hsk d
  have hpk : 2*w+k+s+2 ≤ l.val := by dsimp only [k, t] at hkt ⊢; omega
  have hNext (n : ℕ) : d+(n+1)*s = d+n*s+s := by rw [Nat.add_mul, one_mul, Nat.add_assoc]
  have hreturn : complexVacuumLaunch l hβ F d ≤ B := by
    apply (complexVacuumLaunch_le_native l hβ hl F hd (by omega)).trans
    simpa only [nativeComplexSlabRay, zero_mul, add_zero,
      dif_pos (show w+d+w < l.val by omega)] using href
  have hB : 0 ≤ B := by
    exact (div_nonneg (add_nonneg (SpectralPairData.b0s_nonneg _ _)
      (SpectralPairData.b0s_nonneg _ _)) (tsum_nonneg (fun i =>
        (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant).pow_nonneg' i l.val))).trans hreturn
  have hqS : q^s ≤ Real.exp (-(step*E)) := by
    dsimp only [q]
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hstride₀ hE.le])
  have hTail : q^(k-d)*complexVacuumLaunch l hβ F d ≤ c/4 := by
    rw [show k-d = s by dsimp [k]; omega]
    exact ((mul_le_mul_of_nonneg_left hreturn (pow_nonneg hq.le _)).trans
      (mul_le_mul_of_nonneg_right hqS hB)).trans hcut
  have hdiff := nativeReflectedComplexSlabPair_sub_eq_blocks l hβ hl F
    (show 1 ≤ k by dsimp [k]; omega) hpk
  have harrival := complexVacuumArrival_antitone l hβ hl F
    (show l.val-2*w-(k+s) ≤ l.val-2*w-k by omega)
  have hearly : c ≤ nativeReflectedComplexSlabPair l β F k (by omega) -
      nativeReflectedComplexSlabPair l β F (k+s) (by omega) := by
    simpa only [k, nativeComplexSlabRay, hNext, one_mul,
      dif_pos (show w+(d+s)+w < l.val by omega),
      dif_pos (show w+(d+s+s)+w < l.val by omega)] using hdrop
  have hJ : c/2 ≤ complexVacuumLaunch l hβ F k - complexVacuumLaunch l hβ F (k+s) -
      q^(k-d)*complexVacuumLaunch l hβ F d := by
    change complexThermalReference l hβ F k - complexThermalReference l hβ F (k+s) ≤ c/4 at hthermal
    linarith only [hdiff, hthermal, hearly, harrival, hTail]
  have hLater := complexVacuumLaunch_forwardDiff_ge l hβ hl F (s := s)
    (show d ≤ k by dsimp [k]; omega) hkt hq.le
  have hscale : Real.exp (-(2*step*((r-1 : ℕ) : ℝ)*E)) ≤ q^(t-k) := by
    have hsub : t-k = (r-1)*s := by
      dsimp [t, k]
      rw [Nat.add_sub_add_left, Nat.sub_mul, one_mul]
    rw [hsub, show q = Real.exp (-(mesh*E)) from rfl, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstride₁
      (Nat.cast_nonneg (α := ℝ) (r-1))) hE.le
    nlinarith only [h]
  calc
    _ ≤ q^(t-k)*(c/2) := by
      rw [mul_comm (c/2)]
      exact mul_le_mul_of_nonneg_right hscale (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hJ (pow_nonneg hq.le _)).trans hLater

open Filter
open scoped Topology

/-- With the reference fixed at the initial gap, the same two directed
measurements bound the later thermal error. The backward loss is explicit. -/
theorem nativeComplexSlabRay_error_le_samePeriod (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {d s r : ℕ}
    (ht : 2 ≤ d+r*s) (hL : 2*w+(d+r*s)+s+2 ≤ l.val)
    (hu : d ≤ l.val-2*w-(d+r*s+s)) :
    let t := d+r*s
    let G := reflectComplexSlabMark (NovSpatialTorus l) F
    let p := l.val-2*w-(t+s)
    let forward := complexVacuumLaunch l hβ F t - complexVacuumLaunch l hβ F (t+s)
    let arrival := complexVacuumArrival l hβ F p - complexVacuumArrival l hβ F (l.val-2*w-t)
    let A := l.val-2*w-d
    let difference := nativeComplexSlabRay l β F d s r - nativeComplexSlabRay l β F d s (r+1)
    |difference-forward| ≤
      max (complexOutgoingThermalDecrement l hβ F A d s)
        (complexOutgoingThermalDecrement l hβ G A d s) + arrival := by
  intro t G p forward arrival A difference
  have hTherm := abs_complexThermalReference_sub_le_samePeriodOutgoing l hβ F ht
    (Nat.le_add_right d (r*s)) hu hL (le_rfl : s ≤ s)
  have hArr : 0 ≤ arrival := sub_nonneg.mpr (complexVacuumArrival_antitone l hβ hl F (by omega))
  have hdiff := nativeReflectedComplexSlabPair_sub_eq_blocks l hβ hl F (by omega : 1 ≤ d+r*s) hL
  have hnext : d+(r+1)*s = d+r*s+s := by rw [Nat.add_mul, one_mul, Nat.add_assoc]
  have hDifference : difference = forward - arrival +
      (complexThermalReference l hβ F t - complexThermalReference l hβ F (t+s)) := by
    simpa only [difference, forward, arrival, p, t, nativeComplexSlabRay, hnext,
      dif_pos (show w+(d+r*s)+w < l.val by omega),
      dif_pos (show w+(d+r*s+s)+w < l.val by omega)] using hdiff
  calc
    _ = |(complexThermalReference l hβ F t - complexThermalReference l hβ F (t+s)) - arrival| := by
      congr 1
      linarith only [hDifference]
    _ ≤ _ := (abs_sub _ _).trans (add_le_add hTherm (le_of_eq (abs_of_nonneg hArr)))

/-- The forward corrected decrement is the sole thermal measurement
needed for the matched Ward-trace floor and relative error. The opposite
signed loss is paid by a native reflected return at an earlier lag. -/
theorem matched_nativeGradeFourTrace_relative_of_forward_decrement
    {g : YangMills.GaugeGroup} {run : YangMills.Wilson.Construction g}
    (matched : YangMills.PerturbativeMatching.MatchedRun run) (hg : g.core = NovSUtwo)
    {periods : ℕ → ℕ} (hp : StrictMono periods) :
    let C := run.refine periods hp
    let volume := periods ∘ C.indices
    ∃ (D : YM.Family g.core) (H : YangMills.wilsonFamily D = run.family)
        (v : (YangMills.wilsonFamily D).Token),
      v.1 = 4 ∧ C.hierarchy.project (H ▸ v) = ⟨4, C.hierarchy.centeredTrace⟩ ∧
      ∃ b step c E : ℝ, 0 < b ∧ 0 < step ∧ 0 < c ∧ 0 < E ∧
        ∀ K : ℕ, 1 < K → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
          let p := volume j
          let L := run.family.period p * run.family.denominator N
          let s := ⌈step / run.family.mesh N⌉₊
          let word : Fin 2 → run.family.Token := H ▸ nativeSingletonReflectedTokens D v
          let observed (i : ℕ) : ℝ := (run.family.finiteMoment N p word
            (alignedRayNodes run.family N p (nativeSingletonReflectedPoints b)
              nativeSingletonReflectionMask step i)).re
          ∃ (hβ : 0 ≤ run.family.beta N p) (w d : ℕ)
            (F : ComplexSlabMark (NovSpatialTorus L) w),
            TransportedNativeSingletonLiteralMark D H v N p b w d F ∧
            (∀ i : ℕ, i ≤ K → observed i = nativeComplexSlabRay L (run.family.beta N p) F d s i) ∧
            c ≤ observed 1 - observed 2 ∧
            let A := L.val-2*w-d
            let outgoing := complexOutgoingThermalDecrement L hβ F A d s
            (outgoing ≤ c/4 → ∀ r : ℕ, 1 ≤ r → r < K →
              let forward := complexVacuumLaunch L hβ F (d+r*s) - complexVacuumLaunch L hβ F (d+r*s+s)
              (c/2)*Real.exp (-(2*step*((r-1 : ℕ) : ℝ)*E)) ≤ forward ∧
                (outgoing ≤ ε * ((c/2)*Real.exp (-(2*step*((K-1 : ℕ) : ℝ)*E))) →
                  |observed r - observed (r+1) - forward| ≤ ε * forward)) := by
  intro C volume
  obtain ⟨D, H, v, hD, hv, hproject, b, step, hb, hstep, hband, hreturns⟩ :=
    matched_nativeGradeFourTrace_literal_thermal_readout matched hg hp
  obtain ⟨E₀, U₀, c₀, _, _, hc₀, hcofinal⟩ := hband
  let c := 4*c₀
  have hc : 0 < c := by dsimp [c]; positivity
  let G := (C.hierarchy.correlation none (fun _ : Fin 2 => ⟨4, C.hierarchy.centeredTrace⟩)
    (YangMills.Hierarchy.timePair (2*b+↑(0 : ℕ)*step))).re
  let B := max 1 (G+1)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hGB : G < B := (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_right _ _)
  obtain ⟨E, hE, hcut⟩ := exists_physical_vacuum_truncation hc hB hstep
  refine ⟨D, H, v, hv, hproject, b, step, c, E, hb, hstep, hc, hE, ?_⟩
  intro K hK ε hε
  let floorK := (c/2)*Real.exp (-(2*step*((K-1 : ℕ) : ℝ)*E))
  let η := ε * floorK
  have hη : 0 < η := by dsimp [η, floorK]; positivity
  obtain ⟨K', hKK', hback⟩ := eventually_nativeSingleton_reflectedRatio_small
    matched hp D H hD v hb hstep K hη
  obtain ⟨hinner, houter⟩ := hreturns 0
  have houter' := Complex.continuous_re.continuousAt.tendsto.comp houter
  have hmesh (N : ℕ) : 0 < run.family.mesh N := by unfold YangMills.WilsonFamily.mesh; positivity
  have hstride : Tendsto (fun N => run.family.mesh N * (⌈step / run.family.mesh N⌉₊ : ℝ))
      atTop (𝓝 step) := by
    convert latticeTimeShift_ceiling_tendsto run.family step using 1
    funext N
    have heq := Int.natCast_ceil_eq_ceil (div_nonneg hstep.le (hmesh N).le)
    rw [mul_comm, ← heq, Int.cast_natCast]
  have hstep' : step < 2*step := by linarith
  filter_upwards [hcofinal K' (hK.trans_le hKK'), hback, hinner, houter'.eventually_lt_const hGB]
    with j hj hjback hjinner hjbound
  have hA := (Complex.continuous_re.continuousAt.tendsto.comp hjinner).eventually_lt_const hjbound
  filter_upwards [hj, hjback, hA, hstride.eventually_lt_const hstep'] with N hN hNback hNbound hNstride
  dsimp only at hN ⊢
  obtain ⟨hβ, w, d, F, hread, _, hl, hd, hspan, hmark, hEarly⟩ := hN
  refine ⟨hβ, w, d, F, hmark, fun i hi => hread i (hi.trans hKK'), ?_, ?_⟩
  · rw [hread 1 (by omega), hread 2 (by omega)]
    exact hEarly
  · intro hdecrement r hr hrK
    have hZero := hread 0 (Nat.zero_le _)
    simp only [Function.comp_apply] at hZero hNbound
    rw [hZero] at hNbound
    have hstride₀ : step ≤ run.family.mesh N * (⌈step / run.family.mesh N⌉₊ : ℝ) := by
      rw [mul_comm]
      exact (div_le_iff₀ (hmesh N)).mp (Nat.le_ceil _)
    have hRK : r+1 ≤ K' := (Nat.succ_le_of_lt hrK).trans hKK'
    have hfit := Nat.mul_le_mul_right ⌈step / run.family.mesh N⌉₊ hRK
    rw [Nat.add_mul, one_mul] at hfit
    have hearly := Nat.mul_le_mul_right ⌈step / run.family.mesh N⌉₊ hr
    rw [one_mul] at hearly
    have hthermal := (complexThermalReference_sub_le_samePeriodOutgoing _ hβ F
      (k := d+⌈step / run.family.mesh N⌉₊) (Nat.le_add_right _ _) (by omega) le_rfl).trans hdecrement
    have hfloor := nativeComplexSlabRay_forwardVacuum_ge_physical _ hβ hl F (by omega) hr (by omega)
      hc hE hstride₀ hNstride.le hcut hNbound.le hEarly hthermal
    refine ⟨hfloor, ?_⟩
    intro hmeasure
    rw [hread r (hrK.le.trans hKK'), hread (r+1) ((Nat.succ_le_of_lt hrK).trans hKK')]
    let s := ⌈step / run.family.mesh N⌉₊
    have hs : 0 < s := by
      apply Nat.pos_of_ne_zero
      intro hs0
      change step ≤ run.family.mesh N * (s : ℝ) at hstride₀
      rw [hs0, Nat.cast_zero, mul_zero] at hstride₀
      linarith
    have hpositive : 0 < r*s := Nat.mul_pos (by omega) hs
    change r*s+s ≤ K'*s at hfit
    change w+(d+K'*s)+w+2 ≤ _ at hspan
    have hstrideNext : d+(r+1)*s = d+r*s+s := by rw [Nat.add_mul, one_mul, Nat.add_assoc]
    let p := volume j
    let L := run.family.period p * run.family.denominator N
    obtain ⟨hcomplement, hRatio⟩ := hNback w d F hspan hmark r hrK
    change ((s : ℝ) / (((L.val-2*w-(d+(r+1)*s)-d : ℕ) : ℝ)+1)) *
      nativeComplexSlabRay L (run.family.beta N p)
        (reflectComplexSlabMark (NovSpatialTorus L) F) d s 0 ≤ η at hRatio
    change d ≤ L.val-2*w-(d+(r+1)*s) at hcomplement
    rw [hstrideNext] at hcomplement
    have hErr := nativeComplexSlabRay_error_le_forward_decrement_max_reflected_ratio _ hβ hl F
      (s := s) (r := r) hd (by omega) (by omega) hcomplement
    have hReadable : w+d+w < L.val := by omega
    simp only [nativeComplexSlabRay, Nat.zero_mul, Nat.add_zero, dif_pos hReadable,
      hstrideNext] at hRatio
    have hTail : floorK ≤ (c/2)*Real.exp (-(2*step*((r-1 : ℕ) : ℝ)*E)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hindices : ((r-1 : ℕ) : ℝ) ≤ ((K-1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le_sub_right hrK.le 1
      exact neg_le_neg (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hindices (by positivity)) hE.le)
    exact hErr.trans ((max_le hmeasure hRatio).trans
      (mul_le_mul_of_nonneg_left (hTail.trans hfloor) hε.le))

/-- The fixed Ward trace has a physical vacuum floor when its forward thermal
measurement is small. For each horizon and accuracy, the backward loss can
be absorbed in half the error allowance on the same cutoffs. -/
theorem matched_nativeGradeFourTrace_relative_of_two_decrements
    {g : YangMills.GaugeGroup} {run : YangMills.Wilson.Construction g}
    (matched : YangMills.PerturbativeMatching.MatchedRun run) (hg : g.core = NovSUtwo)
    {periods : ℕ → ℕ} (hp : StrictMono periods) :
    let C := run.refine periods hp
    let volume := periods ∘ C.indices
    ∃ (D : YM.Family g.core) (H : YangMills.wilsonFamily D = run.family)
        (v : (YangMills.wilsonFamily D).Token),
      v.1 = 4 ∧ C.hierarchy.project (H ▸ v) = ⟨4, C.hierarchy.centeredTrace⟩ ∧
      ∃ b step c E : ℝ, 0 < b ∧ 0 < step ∧ 0 < c ∧ 0 < E ∧
        ∀ K : ℕ, 1 < K → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
          let p := volume j
          let L := run.family.period p * run.family.denominator N
          let s := ⌈step / run.family.mesh N⌉₊
          let word : Fin 2 → run.family.Token := H ▸ nativeSingletonReflectedTokens D v
          let observed (i : ℕ) : ℝ := (run.family.finiteMoment N p word
            (alignedRayNodes run.family N p (nativeSingletonReflectedPoints b)
              nativeSingletonReflectionMask step i)).re
          ∃ (hβ : 0 ≤ run.family.beta N p) (w d : ℕ)
            (F : ComplexSlabMark (NovSpatialTorus L) w),
            TransportedNativeSingletonLiteralMark D H v N p b w d F ∧
            (∀ i : ℕ, i ≤ K → observed i = nativeComplexSlabRay L (run.family.beta N p) F d s i) ∧
            c ≤ observed 1 - observed 2 ∧
            let A := L.val-2*w-d
            let G := reflectComplexSlabMark (NovSpatialTorus L) F
            let outgoing := complexOutgoingThermalDecrement L hβ F A d s
            let reflected := complexOutgoingThermalDecrement L hβ G A d s
            (outgoing ≤ c/4 → ∀ r : ℕ, 1 ≤ r → r < K →
              let forward := complexVacuumLaunch L hβ F (d+r*s) - complexVacuumLaunch L hβ F (d+r*s+s)
              (c/2)*Real.exp (-(2*step*((r-1 : ℕ) : ℝ)*E)) ≤ forward ∧
                (max outgoing reflected ≤ ε/2 * ((c/2)*Real.exp (-(2*step*((K-1 : ℕ) : ℝ)*E))) →
                  |observed r - observed (r+1) - forward| ≤ ε * forward)) := by
  intro C volume
  obtain ⟨D, H, v, hv, hvCenter, b, step, c, E, hb, hs, hc, hE, hbound⟩ :=
    matched_nativeGradeFourTrace_relative_of_forward_decrement matched hg hp
  refine ⟨D, H, v, hv, hvCenter, b, step, c, E, hb, hs, hc, hE, ?_⟩
  intro K hK ε hε
  filter_upwards [hbound K hK ε hε] with j hj
  filter_upwards [hj] with N hN
  dsimp only at hN ⊢
  obtain ⟨hβ, w, d, F, hmark, hread, hEarly, hErr⟩ := hN
  refine ⟨hβ, w, d, F, hmark, hread, hEarly, ?_⟩
  intro hforward r hr hrK
  obtain ⟨hFloor, hRelative⟩ := hErr hforward r hr hrK
  refine ⟨hFloor, fun hBoth => hRelative ?_⟩
  refine (le_max_left _ _).trans (hBoth.trans ?_)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith

#print axioms nativeComplexSlabRay_forwardVacuum_ge_physical
#print axioms nativeComplexSlabRay_error_le_samePeriod
#print axioms matched_nativeGradeFourTrace_relative_of_forward_decrement
#print axioms matched_nativeGradeFourTrace_relative_of_two_decrements

end NovemberBridge.WilsonNativeWardPhysicalSignal
