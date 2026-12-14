import MathIR.YM.WilsonDirectedThermalDecrement
import NovemberBridge.MatchedNativeWordAlignment
import NovemberBridge.WilsonComplexSlabThermalDecrement
import NovemberBridge.WilsonNativeSlabSignedContrast

/-!
# Measured thermal budgets for the native Wilson slab

The directed estimate uses two rectangular Wilson moments with a common
incoming arm and subtracts the stationary vacuum launch of the same mark.
The reflected mark supplies the reverse estimate at the complementary lag.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonNativeSlabThermalBridge

open ReflectedSlabTransferTrace WilsonThermalTransitionWindow
open WilsonMarkedShorterPeriod WilsonComplexSlabThermalDecrement WilsonNativeSlabSignedContrast
open MathIR.YM.OsterwalderSeiler

variable (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}

/-- A directed excited-pair envelope using a reference reflected moment and
the corrected two-rectangle decrement, with the native partition throughout. -/
def directedThermalEnvelope (F : ComplexSlabMark (NovSpatialTorus l) w)
    (k s k₀ A Q d u : ℕ) (cap : ℝ) : ℝ :=
  (1-cap^s) * complexShorterMarked l hβ F (l.val - 2*w - k₀) k₀ +
    ((s : ℝ) / (((k-u : ℕ) : ℝ)+1)) * (cap^(u-Q)/(1-cap^d)) *
      complexOutgoingThermalDecrement l hβ F A Q d

/-- The actual native complex mark satisfies the directed excited-only
decrement bound without an orientation symmetry hypothesis. -/
theorem complexThermalReference_sub_le_directedEnvelope
    (F : ComplexSlabMark (NovSpatialTorus l) w) {k s k₀ A Q d u : ℕ}
    (hfit : 2*w+k+s+2 ≤ l.val) (hk₀ : k₀ ≤ k) (hAu : A ≤ l.val - 2*w - u)
    (hQu : Q ≤ u) (hu : u ≤ k) (hd : 0 < d) (hA : 2 ≤ A)
    {cap : ℝ} (hcap₀ : 0 ≤ cap) (hcap₁ : cap < 1) :
    complexThermalReference l hβ F k - complexThermalReference l hβ F (k+s) ≤
      directedThermalEnvelope l hβ F k s k₀ A Q d u cap := by
  let L := l.val - 2*w
  have hL : k+s+2 ≤ L := by dsimp [L]; omega
  have hNative {ι : Type} [DecidableEq ι] (D : SpectralPairData ι) :
      D.bss (L-k) k - D.bss (L-(k+s)) (k+s) ≤
        (1-cap^s) * D.numer (L-k₀) k₀ +
        ((s : ℝ) / (((k-u : ℕ) : ℝ)+1)) * (cap^(u-Q)/(1-cap^d)) *
          (D.numer A Q - D.numer A (Q+d) - (D.b0s Q - D.b0s (Q+d))) :=
    MathIR.YM.WilsonDirectedThermalDecrement.excitedFirstDiff_le_positiveAnchor_add_outgoingDecrement
      D.ρ_nonneg D.ρ_le_one D.ρ_i₀ D.sq_summable D.c_nonneg D.row_summable D.row_le
      D.col_summable D.col_le hcap₀ hcap₁ hL hk₀ hAu hQu hu hd (Or.inl hA)
  let re := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
  let im := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
  have hZ : 0 ≤ normPartition l hβ l.val := tsum_nonneg (fun i => re.pow_nonneg' i l.val)
  have hRe := div_le_div_of_nonneg_right (hNative re) hZ
  have hIm := div_le_div_of_nonneg_right (hNative im) hZ
  dsimp only [re, im, L] at hRe hIm
  simp only [directedThermalEnvelope, complexThermalReference, complexShorterMarked,
    complexOutgoingThermalDecrement, complexVacuumLaunch, add_div, sub_div,
    ← mul_div_assoc, mul_add, mul_sub] at hRe hIm ⊢
  linarith only [hRe, hIm]

/-- Direct and reflected certificates give the later absolute thermal bound
at the corresponding complementary lags of the very same native cylinder. -/
theorem abs_complexThermalReference_sub_le_of_reflect
    (F : ComplexSlabMark (NovSpatialTorus l) w) {k s : ℕ}
    (hk : 2 ≤ k) (hfit : 2*w+k+s+2 ≤ l.val) {U : ℝ}
    (hf : complexThermalReference l hβ F k - complexThermalReference l hβ F (k+s) ≤ U)
    (hr : let G := reflectComplexSlabMark (NovSpatialTorus l) F
      let p := l.val - 2*w - (k+s)
      complexThermalReference l hβ G p - complexThermalReference l hβ G (p+s) ≤ U) :
    |complexThermalReference l hβ F k - complexThermalReference l hβ F (k+s)| ≤ U := by
  dsimp only at hr
  rw [complexThermalReference_reflect_eq_reverse l hβ F (by omega) (by omega),
    complexThermalReference_reflect_eq_reverse l hβ F (by omega) (by omega),
    show l.val - 2*w - (l.val - 2*w - (k+s)) = k+s by omega,
    show l.val - 2*w - (l.val - 2*w - (k+s)+s) = k by omega] at hr
  exact abs_le.mpr ⟨by linarith only [hr], hf⟩

/-- The wrap-around loss is a vacuum-launch difference measured in the
opposite OS orientation at complementary positive lags. -/
theorem complexVacuumArrival_eq_reflectedLaunch (F : ComplexSlabMark (NovSpatialTorus l) w)
    (p : ℕ) :
    complexVacuumArrival l hβ F p =
      complexVacuumLaunch l hβ (reflectComplexSlabMark (NovSpatialTorus l) F) p :=
  (complexVacuumLaunch_reflect_eq_reverse l hβ F p).symm

/-- A certified upper budget made from actual positive-lag Wilson references
of one orientation on the fixed spatial slice. -/
def HasDirectedThermalBudget (F : ComplexSlabMark (NovSpatialTorus l) w)
    (k s : ℕ) (U : ℝ) : Prop :=
  ∃ (k₀ A Q d u : ℕ) (cap : ℝ), 1 ≤ k₀ ∧ k₀ ≤ k ∧ 2 ≤ A ∧ A ≤ l.val - 2*w - u ∧
    1 ≤ Q ∧ Q ≤ u ∧ u ≤ k ∧ 0 < d ∧ 0 ≤ cap ∧ cap < 1 ∧
    directedThermalEnvelope l hβ F k s k₀ A Q d u cap ≤ U

theorem complexThermalReference_sub_le_of_budget (F : ComplexSlabMark (NovSpatialTorus l) w)
    {k s : ℕ} (hfit : 2*w+k+s+2 ≤ l.val) {U : ℝ}
    (h : HasDirectedThermalBudget l hβ F k s U) :
    complexThermalReference l hβ F k - complexThermalReference l hβ F (k+s) ≤ U := by
  obtain ⟨k₀, A, Q, d, u, cap, _, hk₀, hA, hAu, _, hQu, hu, hd, hcap₀, hcap₁, hU⟩ := h
  exact (complexThermalReference_sub_le_directedEnvelope l hβ F hfit hk₀ hAu hQu hu hd hA
    hcap₀ hcap₁).trans hU

/-- One positive-margin measurement and three directed budgets on the same
native slab certify a later vacuum signal and a relative error on the measured
Wilson difference. The opposite orientation is used at the complementary gap. -/
theorem nativeReflectedComplexSlabPair_relative_of_directed_budgets (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {a k t s : ℕ}
    (hfirst : 1 ≤ k) (ha : a ≤ k) (hk : k ≤ t) (ht : 2 ≤ t)
    (hL : 2*w+t+s+2 ≤ l.val) {q ε U₀ U₁ : ℝ} (hq : 0 < q) (hε : 0 ≤ ε)
    (h₀ : HasDirectedThermalBudget l hβ F k s U₀)
    (h₁ : HasDirectedThermalBudget l hβ F t s U₁)
    (hrev : HasDirectedThermalBudget l hβ (reflectComplexSlabMark (NovSpatialTorus l) F)
      (l.val - 2*w - (t+s)) s U₁) :
    let early := nativeReflectedComplexSlabPair l β F k (by omega) -
      nativeReflectedComplexSlabPair l β F (k+s) (by omega)
    let J := early - U₀ - q^(k-a)*complexVacuumLaunch l hβ F a
    let G := reflectComplexSlabMark (NovSpatialTorus l) F
    let arrival := complexVacuumLaunch l hβ G (l.val - 2*w - (t+s)) -
      complexVacuumLaunch l hβ G (l.val - 2*w - t)
    let forward := complexVacuumLaunch l hβ F t - complexVacuumLaunch l hβ F (t+s)
    let later := nativeReflectedComplexSlabPair l β F t (by omega) -
      nativeReflectedComplexSlabPair l β F (t+s) (by omega)
    0 < J → arrival + U₁ ≤ ε * q^(t-k) * J →
      0 < forward ∧ |later - forward| ≤ ε * forward := by
  have hUpper := complexThermalReference_sub_le_of_budget l hβ F (by omega) h₀
  have hAbs := abs_complexThermalReference_sub_le_of_reflect l hβ F ht hL
    (complexThermalReference_sub_le_of_budget l hβ F hL h₁)
    (complexThermalReference_sub_le_of_budget l hβ _ (by omega) hrev)
  simpa only [complexVacuumArrival_eq_reflectedLaunch] using
    nativeReflectedComplexSlabPair_relative_of_earlier_margin l hβ hl F hfirst ha hk hL hq hε
      hUpper hAbs

/-- The directed-budget comparison uses the exact rays emitted by the matched
Ward-trace readout, with the same fixed slab and lattice stride at both times. -/
theorem nativeComplexSlabRay_relative_of_directed_budgets (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {a d s i j : ℕ}
    (hd : 1 ≤ d) (hij : i ≤ j) (ha : a ≤ d+i*s) (ht : 2 ≤ d+j*s)
    (hL : 2*w+(d+j*s)+s+2 ≤ l.val) {q ε U₀ U₁ : ℝ} (hq : 0 < q) (hε : 0 ≤ ε)
    (h₀ : HasDirectedThermalBudget l hβ F (d+i*s) s U₀)
    (h₁ : HasDirectedThermalBudget l hβ F (d+j*s) s U₁)
    (hrev : HasDirectedThermalBudget l hβ (reflectComplexSlabMark (NovSpatialTorus l) F)
      (l.val - 2*w - (d+j*s+s)) s U₁) :
    let k := d+i*s
    let t := d+j*s
    let early := nativeComplexSlabRay l β F d s i - nativeComplexSlabRay l β F d s (i+1)
    let J := early - U₀ - q^(k-a)*complexVacuumLaunch l hβ F a
    let G := reflectComplexSlabMark (NovSpatialTorus l) F
    let arrival := complexVacuumLaunch l hβ G (l.val - 2*w - (t+s)) -
      complexVacuumLaunch l hβ G (l.val - 2*w - t)
    let forward := complexVacuumLaunch l hβ F t - complexVacuumLaunch l hβ F (t+s)
    let later := nativeComplexSlabRay l β F d s j - nativeComplexSlabRay l β F d s (j+1)
    0 < J → arrival + U₁ ≤ ε * q^(t-k) * J →
      0 < forward ∧ |later - forward| ≤ ε * forward := by
  have hkt : d+i*s ≤ d+j*s := Nat.add_le_add_left (Nat.mul_le_mul_right s hij) d
  have hNext (r : ℕ) : d+(r+1)*s = d+r*s+s := by rw [Nat.add_mul, one_mul, Nat.add_assoc]
  simp only [nativeComplexSlabRay, hNext,
    dif_pos (show w+(d+i*s)+w < l.val by omega),
    dif_pos (show w+(d+i*s+s)+w < l.val by omega),
    dif_pos (show w+(d+j*s)+w < l.val by omega),
    dif_pos (show w+(d+j*s+s)+w < l.val by omega)]
  exact nativeReflectedComplexSlabPair_relative_of_directed_budgets l hβ hl F (by omega)
    ha hkt ht hL hq hε h₀ h₁ hrev

/-- Finite measurements needed to compare the later ray difference with its
forward vacuum arm. The early difference is taken between indices one and two. -/
def HasRayRelativeThermalBudget (F : ComplexSlabMark (NovSpatialTorus l) w)
    (d s j : ℕ) (ε : ℝ) : Prop :=
  let k := d+s
  let t := d+j*s
  let G := reflectComplexSlabMark (NovSpatialTorus l) F
  ∃ (a : ℕ) (q U₀ U₁ : ℝ), 1 ≤ a ∧ a ≤ k ∧ 0 < q ∧
    HasDirectedThermalBudget l hβ F k s U₀ ∧
    HasDirectedThermalBudget l hβ F t s U₁ ∧
    HasDirectedThermalBudget l hβ G (l.val - 2*w - (t+s)) s U₁ ∧
    let J := nativeComplexSlabRay l β F d s 1 - nativeComplexSlabRay l β F d s 2 -
      U₀ - q^(k-a)*complexVacuumLaunch l hβ F a
    let arrival := complexVacuumLaunch l hβ G (l.val - 2*w - (t+s)) -
      complexVacuumLaunch l hβ G (l.val - 2*w - t)
    0 < J ∧ arrival + U₁ ≤ ε * q^(t-k) * J

open Filter

/-- The relative bound applies to the actual sampled grade-four Ward-trace
moments when the directed budgets hold on their literal mark and its reflection. -/
theorem matched_nativeGradeFourTrace_relative_of_directed_budget
    {g : YangMills.GaugeGroup} {run : YangMills.Wilson.Construction g}
    (matched : YangMills.PerturbativeMatching.MatchedRun run) (hg : g.core = NovSUtwo)
    {periods : ℕ → ℕ} (hp : StrictMono periods) :
    let choice := run.refine periods hp
    let volume := periods ∘ choice.indices
    ∃ (D : YM.Family g.core) (H : YangMills.wilsonFamily D = run.family)
      (v : (YangMills.wilsonFamily D).Token),
    v.1 = 4 ∧ choice.hierarchy.project (H ▸ v) = ⟨4, choice.hierarchy.centeredTrace⟩ ∧
    ∃ (b step c : ℝ), 0 < b ∧ 0 < step ∧ 0 < c ∧
      ∀ r : ℕ, 1 ≤ r → ∀ᶠ j in atTop, ∀ᶠ N in atTop,
        let p := volume j
        let L := run.family.period p * run.family.denominator N
        let s := ⌈step / run.family.mesh N⌉₊
        let word : Fin 2 → run.family.Token := H ▸ nativeSingletonReflectedTokens D v
        let observed i := (run.family.finiteMoment N p word
          (alignedRayNodes run.family N p (nativeSingletonReflectedPoints b)
            nativeSingletonReflectionMask step i)).re
        ∃ (hβ : 0 ≤ run.family.beta N p) (w d : ℕ)
          (F : ComplexSlabMark (NovSpatialTorus L) w),
          TransportedNativeSingletonLiteralMark D H v N p b w d F ∧
          c ≤ observed 1 - observed 2 ∧
          ∀ ε : ℝ, 0 ≤ ε → 2 ≤ d+r*s → HasRayRelativeThermalBudget L hβ F d s r ε →
            let forward := complexVacuumLaunch L hβ F (d+r*s) - complexVacuumLaunch L hβ F (d+r*s+s)
            0 < forward ∧ |observed r - observed (r+1) - forward| ≤ ε * forward := by
  intro choice volume
  obtain ⟨D, H, v, _, hv, hproject, b, step, hb, hstep, hband, _⟩ :=
    matched_nativeGradeFourTrace_literal_thermal_readout matched hg hp
  obtain ⟨E, U, c, _, _, hc, hcofinal⟩ := hband
  refine ⟨D, H, v, hv, hproject, b, step, 4*c, hb, hstep, by positivity, ?_⟩
  intro r hr
  filter_upwards [hcofinal (r+1) (by omega)] with j hj
  filter_upwards [hj] with N hN
  dsimp only at hN ⊢
  obtain ⟨hβ, w, d, F, hread, _, hl, hd, hspan, hmark, hEarly⟩ := hN
  refine ⟨hβ, w, d, F, hmark, ?_, ?_⟩
  · rw [hread 1 (by omega), hread 2 (by omega)]
    exact hEarly
  · intro ε hε ht hBudget
    rw [hread r (by omega), hread (r+1) le_rfl]
    obtain ⟨a, q, U₀, U₁, _, ha, hq, h₀, h₁, hrev, hJ, hmargin⟩ := hBudget
    exact nativeComplexSlabRay_relative_of_directed_budgets _ hβ hl F (i := 1) (by omega) hr
      (by simpa only [one_mul] using ha) ht (by rw [Nat.add_mul, one_mul] at hspan; omega) hq hε
      (by simpa only [one_mul] using h₀) h₁ hrev (by simpa only [one_mul] using hJ)
      (by simpa only [one_mul] using hmargin)

end NovemberBridge.WilsonNativeSlabThermalBridge
