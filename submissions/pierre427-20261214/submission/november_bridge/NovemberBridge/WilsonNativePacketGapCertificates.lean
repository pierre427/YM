import NovemberBridge.WilsonDirectionalFourOffset
import NovemberBridge.WilsonNativePacketBackwardArrival

/-!
# A matched all-word certificate with automatic backward control

The opposite packet identifies the positive-lag reference on the exact
original Wilson slab. Its cofinal backward bound can be intersected with
frequent measurements on the same literal mark.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonNativePacketGapCertificates

open WilsonThermalTransitionWindow WilsonComplexSlabThermalDecrement
open WilsonVacuumFourOffsetCertificate WilsonDirectionalFourOffset
open WilsonNativePacketBackwardArrival
open MathIR.YM.OsterwalderSeiler
open Filter
open scoped NNReal Topology

/-- The directed forward-facing parts of the certificate that require analytic
estimates after matching the opposite packet. -/
def forwardFourOffsetBudget (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (d s : ℕ) (q γ : ℝ) : ℝ :=
  let A := l.val-2*w-d
  let G := reflectComplexSlabMark (NovSpatialTorus l) F
  complexVacuumLowDeficit l hβ F d s q + complexOutgoingThermalDecrement l hβ F A d s +
    γ*complexOutgoingThermalDecrement l hβ G A d s

theorem directionalFourOffsetBudget_eq_forward_add_backward (l : ℕ+)
    {β : ℝ} (hβ : 0 ≤ β) {w : ℕ} (F : ComplexSlabMark (NovSpatialTorus l) w)
    (d s : ℕ) (q γ : ℝ) :
    directionalFourOffsetBudget l hβ F d s q γ =
      forwardFourOffsetBudget l hβ F d s q γ + γ*backwardLoss l hβ F d s := by
  dsimp only [directionalFourOffsetBudget, forwardFourOffsetBudget]
  ring

/-- The only word-dependent size test is now the low-energy vacuum deficit
and the two directed excited-state measurements. The early backward loss
is absorbed using the matched opposite-packet reference on the same slab. -/
theorem matched_invariantMassGap_of_native_forward_certificates
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    {step : ℝ≥0} {M : ℝ} (hstep : 0 < step) (hM : 0 < M)
    (hsize : ∀ word : YM.OS.Future C.book YM.timeAxis,
      let tokens := YM.Word.tokens word.val
      let z := YM.Word.positions word.val
      ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧
        (∀ i : Fin word.val.length, lo ≤ z i YM.timeAxis ∧ z i YM.timeAxis ≤ hi) ∧
        ∀ K : ℕ, 3 ≤ K → ∀ η : ℝ, 0 < η → ∃ᶠ j : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
          let J := (periods ∘ (refine periods hp).indices) j
          let W := YangMills.wilsonFamily C
          let l := W.period J * W.denominator N
          let β := W.beta N J
          let a := W.mesh N
          let s := ⌈(step : ℝ)/a⌉₊
          let γ := Real.exp (-(2*(step : ℝ)*M))
          ∃ (hβ : 0 ≤ β) (w d : ℕ) (mark : ComplexSlabMark (NovSpatialTorus l) w),
            3 ≤ l.val ∧ 2 ≤ d ∧ w+(d+K*s)+w+2 ≤ l.val ∧
            TransportedNativePacketLiteralMark C rfl tokens N J z lo hi w d mark ∧
            (∀ i : ℕ, i ≤ 3 → alignedNativeWordMoment word step i J N =
              nativeComplexSlabRay l β mark d s i) ∧
            forwardFourOffsetBudget l hβ mark d s (Real.exp (-(a*M))) γ ≤ η) :
    (YangMills.view F.action).HasMassGap M := by
  apply matched_invariantMassGap_of_directional_vacuum_certificates F matched hp hChosen hstep hM
  intro word η hη
  obtain ⟨lo, hi, hlo, hhi, hz, htest⟩ := hsize word
  let tokens := YM.Word.tokens word.val
  let z := YM.Word.positions word.val
  let γ := Real.exp (-(2*(step : ℝ)*M))
  have hγ : γ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hη' : 0 < η/2 := by positivity
  have hs : 0 < (step : ℝ) := by exact_mod_cast hstep
  obtain ⟨K, _, hcofinal⟩ := eventually_nativePacket_backwardArrival_small matched hp C rfl
    F.room.cutoff tokens z word.property.1 hlo hhi hz hs 1 hη'
  refine ((htest (max 3 K) (le_max_left _ _) (η/2) hη').and_eventually hcofinal).mono fun j hj => ?_
  refine (hj.1.and_eventually hj.2).mono fun N hN => ?_
  obtain ⟨hβ, w, d, mark, hl, hd, hspan, hmark, hread, hBudget⟩ := hN.1
  let W := YangMills.wilsonFamily C
  let J := (periods ∘ (refine periods hp).indices) j
  let l := W.period J * W.denominator N
  let s := ⌈(step : ℝ) / W.mesh N⌉₊
  have hK := Nat.mul_le_mul_right s (le_max_right 3 K)
  have h₃ := Nat.mul_le_mul_right s (le_max_left 3 K)
  change w+(d+(max 3 K)*s)+w+2 ≤ l.val at hspan
  have hspanK : w+(d+K*s)+w+2 ≤ l.val := by omega
  obtain ⟨hc, hBack₀, hBack⟩ := hN.2 hβ w d mark hl (by omega) hspanK hmark 0 (by decide)
  simp only [zero_mul, add_zero, Nat.reduceAdd, one_mul] at hc hBack₀ hBack
  refine ⟨hβ, w, d, mark, hl, hd, ?_, hc, hread, ?_⟩
  · show 2*w+d+3*s+2 ≤ l.val
    omega
  · rw [directionalFourOffsetBudget_eq_forward_add_backward]
    have hBound : γ*backwardLoss _ hβ mark d s ≤ η/2 :=
      (mul_le_of_le_one_left hBack₀ hγ).trans hBack
    exact (add_le_add hBudget hBound).trans_eq (by ring)

#print axioms matched_invariantMassGap_of_native_forward_certificates

end NovemberBridge.WilsonNativePacketGapCertificates
