import NovemberBridge.MatchedFiniteMomentGapReduction

/-! Conversion of a common native centered decay envelope to the exact
matched-run four-offset obligation through the unselected phase mixture. -/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge

open Filter YangMills
open scoped NNReal

variable {g : GaugeGroup} {run : Wilson.Construction g} {periods : ℕ → ℕ}
  {hP : StrictMono periods} {C : YM.Family g.core} {p : YM.Extraction.Order}
  {S : YM.Table C.book} {F : YM.Spec.Final C p S}

/-- A word-specific centered envelope on the literal native rounded moments.
The two offsets use the same centering reference at each fixed period and
mesh. The prefactor is independent of the shift, refinement, and slack. -/
def HasRoundedCenteredEnvelope
    (R : NativeRefinementReadout run periods hP F) (s : ℝ≥0) (M : ℝ) : Prop :=
  ∀ w : YM.OS.Future C.book YM.timeAxis,
    ∃ (K : ℝ) (center : ℕ → ℕ → ℝ), ∃ᶠ j : ℕ in atTop,
      ∀ η : ℝ, 0 < η → ∃ᶠ k in atTop, ∃ᶠ N in atTop,
        let A (t : ℝ≥0) := (finiteReflectedMoment run periods hP R.token w t k N).re
        |A (2 * j * s) - center k N| + |A ((2 * j + 1) * s) - center k N| ≤
          K * Real.exp (-(2 * j * (s : ℝ) * M)) + η

/-- The existing late finite first-difference envelope implies the exact
four-offset comparison on the same matched readout. -/
theorem hasRoundedFourOffsetBound_of_finiteMoment_firstDiff_envelope
    (matched : PerturbativeMatching.MatchedRun run)
    (R : NativeRefinementReadout run periods hP F) {s : ℝ≥0} {M : ℝ}
    (hs : 0 < s) (hM : 0 < M)
    (hFinite : ∀ w : YM.OS.Future C.book YM.timeAxis, ∃ K : ℝ, ∃ᶠ j : ℕ in atTop,
      ∀ η : ℝ, 0 < η → ∃ᶠ k in atTop, ∃ᶠ N in atTop,
        (finiteReflectedMoment run periods hP R.token w (2 * j * s) k N).re -
            (finiteReflectedMoment run periods hP R.token w ((2 * j + 1) * s) k N).re ≤
          K * Real.exp (-(2 * j * (s : ℝ) * M)) + η) :
    HasRoundedFourOffsetBound R s M := by
  have hDecay := (finiteMoment_firstDiff_iff_unselected matched R s M).mp hFinite
  apply (roundedFourOffsetBound_iff_unselected matched R s M).mpr
  intro w
  have h := unselectedWordGram_firstDiff_ratio_of_decay F hs hM w (hDecay w) 0
  norm_num at h ⊢
  exact h

/-- A time-independent reference cancels between the two literal native
moments before the ordered cutoff limit, even if the reference varies with
the period and mesh. -/
theorem hasRoundedFourOffsetBound_of_centered_envelope
    (matched : PerturbativeMatching.MatchedRun run)
    (R : NativeRefinementReadout run periods hP F) {s : ℝ≥0} {M : ℝ}
    (hs : 0 < s) (hM : 0 < M) (hEnv : HasRoundedCenteredEnvelope R s M) :
    HasRoundedFourOffsetBound R s M := by
  refine hasRoundedFourOffsetBound_of_finiteMoment_firstDiff_envelope matched R hs hM ?_
  intro w
  obtain ⟨K, center, h⟩ := hEnv w
  refine ⟨K, h.mono fun j hj η hη => ?_⟩
  exact (hj η hη).mono fun k hk => hk.mono fun N hN => by
    dsimp only at hN
    linarith [le_abs_self ((finiteReflectedMoment run periods hP R.token w
        (2 * j * s) k N).re - center k N),
      neg_abs_le ((finiteReflectedMoment run periods hP R.token w
        ((2 * j + 1) * s) k N).re - center k N)]

theorem matched_invariantMassGap_of_centered_envelope
    (matched : PerturbativeMatching.MatchedRun run)
    (R : NativeRefinementReadout run periods hP F) {s : ℝ≥0} {M : ℝ}
    (hs : 0 < s) (hM : 0 < M) (hEnv : HasRoundedCenteredEnvelope R s M) :
    (YangMills.view F.action).HasMassGap M :=
  matched_invariantMassGap_of_rounded_four_offset matched R hs hM
    (hasRoundedFourOffsetBound_of_centered_envelope matched R hs hM hEnv)

end NovemberBridge

#print axioms NovemberBridge.hasRoundedFourOffsetBound_of_finiteMoment_firstDiff_envelope
#print axioms NovemberBridge.hasRoundedFourOffsetBound_of_centered_envelope
#print axioms NovemberBridge.matched_invariantMassGap_of_centered_envelope
