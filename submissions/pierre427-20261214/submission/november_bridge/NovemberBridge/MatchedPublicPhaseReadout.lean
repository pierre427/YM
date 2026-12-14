import NovemberBridge.MatchedFiniteMomentGapReduction

/-!
# Chosen public phase and the native reflected readout

The matched finite moments read the unselected phase average. The actor
identified by the gap criterion is the selected phase on the same public
hierarchy, provided the hierarchy has the native actor's dependent type.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge

open MeasureTheory YangMills
open scoped NNReal

variable {g : GaugeGroup} {run : Wilson.Construction g} {periods : ℕ → ℕ}
  {hP : StrictMono periods} {C : YM.Family g.core} {p : YM.Extraction.Order}
  {S : YM.Table C.book} {F : YM.Spec.Final C p S}

/-- The public unselected correlation of a matched reflected word is the
average of the corresponding native complex correlations over characters. -/
theorem NativeRefinementReadout.correlation_eq_phase_average
    (R : NativeRefinementReadout run periods hP F)
    (w : YM.OS.Future C.book YM.timeAxis) (t : ℝ≥0) :
    let T := (run.refine periods hP).hierarchy
    let q := reflectedPair w t
    T.correlation none (T.project ∘ R.token ∘ YM.Word.tokens q) (YM.Word.positions q) =
      ∫ i, S.useAt (F.α.ensemble i) (YM.Word.positions q) (S.classTokens ∘ YM.Word.tokens q)
        ∂F.α.space.μ := by
  dsimp only
  let q := reflectedPair w t
  have hq := YM.Word.twoSides w.property (YM.OS.travel w t).property
  obtain ⟨L, hL⟩ := YM.EveryPhase.all_characters F
  have hPhase (i : F.α.space.X) :
      S.useAt (F.α.ensemble i) (YM.Word.positions q) (S.classTokens ∘ YM.Word.tokens q) =
        (F.α.ensemble i).expect q :=
    S.at_project _ (F.phase.phase.states i).laws.toSymmetric
      (fun d => (F.phase.phase.retains i d).symm.le) hq _
  rw [R.readout w t]
  change S.useAt S (YM.Word.positions q) (S.classTokens ∘ YM.Word.tokens q) = _
  rw [S.at_project S F.room.kernel.laws.toSymmetric (fun _ => le_rfl) hq _]
  refine (hL.at_words q hq).symm.trans ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun i => (hPhase i).symm)

/-- A dependent identity of the Hilbert space, field labels and theory is
the actor information needed to read the gap on a public hierarchy. -/
abbrev MatchesNativeActor (T : Hierarchy run.family) (F : YM.Spec.Final C p S) : Prop :=
  (⟨T.H, T.labels, T.theory⟩ : Σ H : HilbertSpace, Σ L : FieldLabels, WightmanTheory H L) =
    ⟨stateSpace F.action, labelsOf S, view F.action⟩

/-- Transport the four-offset result to the selected phase of the same
matched continuum hierarchy. The phases come from this refinement's
continuum receipt. -/
theorem matched_selected_phase_hasMassGap_of_rounded_four_offset
    (matched : PerturbativeMatching.MatchedRun run) (R : NativeRefinementReadout run periods hP F)
    (hActor : MatchesNativeActor (run.refine periods hP).hierarchy F)
    {s : ℝ≥0} {M : ℝ} (hs : 0 < s) (hM : 0 < M) (hcut : HasRoundedFourOffsetBound R s M) :
    let T := (run.refine periods hP).hierarchy
    ∃ phases : Reconstruction.Phases T, (phases.phaseTheory T.selected).2.HasMassGap M := by
  let T := (run.refine periods hP).hierarchy
  obtain ⟨phases⟩ := (matched.refinement periods hP).continuum.vacuumSectors
  have h := matched_invariantMassGap_of_rounded_four_offset matched R hs hM hcut
  have hGap (a : Σ H : HilbertSpace, Σ L : FieldLabels, WightmanTheory H L)
      (ha : a = ⟨stateSpace F.action, labelsOf S, view F.action⟩) :
      a.2.2.HasMassGap M := ha.symm ▸ h
  exact ⟨phases, phases.selectedTheory.symm ▸ hGap _ hActor⟩

end NovemberBridge

#print axioms NovemberBridge.NativeRefinementReadout.correlation_eq_phase_average
#print axioms NovemberBridge.matched_selected_phase_hasMassGap_of_rounded_four_offset
