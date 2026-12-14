/-
  PublishedReceipts/PublishedNativeReadout.lean
  ---------------------------------------------
  `leanprover/lean4:v4.32.0`, pinned November vendor OpenAI-YM-20261104 @ c1bb5a5.

  The layer identification `NativeRefinementReadout`, checked on the vendor's exact
  `YangMills.WilsonProof.publishedRun`.

  What is proved.
  - `family_eq`: the published run's microscopic family is `wilsonFamily` of the published
    construction's path family, by `rfl`.
  - `hierarchy_eq`: for every strictly increasing period sequence, the published refinement's
    hierarchy is `YangMills.hierarchy` of the native actor `actor g hg periods hP`
    (`(publicPick g hg (ElectedPublication.order periods hP)).pupil.last`), by `rfl`.
  - `periods_eq`: that actor's extraction periods are the published chosen periods
    (the vendor's `ElectedPublication.period`).
  - `readout`: `NativeRefinementReadout (publishedRun g hg) periods hP (actor g hg periods hP)`
    with the identity token map. The readout equation holds by `rfl`.
  - `smearing_hypotheses`: the published run also meets both hypotheses of the general
    `NativeRefinementReadout.of_ordered_smearing`; `readout_of_smearing` builds a readout of the
    same type that way from the vendor's `matchedRun` (token map also `id`; equality with
    `readout` is not stated).
  - `matchesActor`: the published refinement's Hilbert space, labels and Wightman theory are the
    native actor's, by `rfl`.
  - `published_hasMassGap_of_rounded_four_offset` and
    `published_selected_phase_hasMassGap_of_rounded_four_offset`: the four-offset gap criterion
    and its selected-phase transfer, specialised to the published run with the vendor's
    `matchedRun`. Besides `0 < s` and `0 < M`, their only remaining hypothesis is
    `HasRoundedFourOffsetBound` on the published run's literal finite Wilson moments.
  - `NativeRefinementReadout` does not mention its actor argument in its fields, so the actor
    identification is carried by `hierarchy_eq` and `matchesActor`, not by `readout` alone.

  Build scope.  This file is in the non-default `PublishedReceipts` library. It imports
  `YangMills.WilsonProof.Construction`, whose closure is about 37,600 vendor modules, so the
  repository gate (`lake build` of the `NovemberBridge` default target) does not build it.
  It is checked by `lake build PublishedReceipts` from this package; see
  `proofs/reports/published-native-readout.md` for the recorded build.

  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").  classification: bookkeeping (Section 17 class A).

  what_it_does_not_establish:
  - Does NOT prove `HasRoundedFourOffsetBound`, the common positive rate on the published run's
    finite reflected-word moments. That analytic estimate remains the open obligation.
  - Does NOT compare actors across different period sequences: the actor depends on `periods`
    through `publicPick`.
  - Does NOT re-audit the vendor's own theorems (`matchedRun`, `ElectedPublication.period`); it
    uses them as compiled at the pinned revision.
  - Does NOT verify `src/mlx2/` inference runtime code.
-/
import NovemberBridge.MatchedPublicPhaseReadout
import YangMills.WilsonProof.Construction

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.Published

open YangMills
open scoped NNReal

variable (g : GaugeGroup) (hg : g.IsSimple)

/-- The vision the published run selects for the period sequence `periods`. -/
abbrev vision (periods : ℕ → ℕ) (hP : StrictMono periods) :=
  YM.Integration.WilsonGraphPaperPublication.publicPick.{0} g hg
    (YM.Answer.ContinuumLimit.ElectedPublication.order periods hP)

/-- The native `Final` actor of that vision. -/
abbrev actor (periods : ℕ → ℕ) (hP : StrictMono periods) :=
  (vision g hg periods hP).pupil.last

/-- The published run's microscopic family. -/
theorem family_eq :
    (WilsonProof.publishedRun g hg).family =
      wilsonFamily (YM.Integration.WilsonGraphPaperPublication.construction.{0} g hg).paths.family :=
  rfl

/-- The published refinement's hierarchy is the canonical hierarchy of the native actor. -/
theorem hierarchy_eq (periods : ℕ → ℕ) (hP : StrictMono periods) :
    ((WilsonProof.publishedRun g hg).refine periods hP).hierarchy =
      hierarchy (actor g hg periods hP) (vision g hg periods hP).pupil.P :=
  rfl

/-- The native actor's extraction periods are the published chosen periods. -/
theorem periods_eq (periods : ℕ → ℕ) (hP : StrictMono periods) :
    (vision g hg periods hP).pupil.f.per.choose =
      periods ∘ ((WilsonProof.publishedRun g hg).refine periods hP).indices :=
  YM.Answer.ContinuumLimit.ElectedPublication.period (vision g hg periods hP)

/-- **The published native readout.** The identity token map identifies the published
refinement's unselected correlation with the native actor's table on every literal reflected
word. -/
def readout (periods : ℕ → ℕ) (hP : StrictMono periods) :
    NativeRefinementReadout (WilsonProof.publishedRun g hg) periods hP (actor g hg periods hP) :=
  ⟨id, fun _ _ => rfl⟩

theorem readout_token (periods : ℕ → ℕ) (hP : StrictMono periods) :
    (readout g hg periods hP).token = id :=
  rfl

/-- The published run meets both hypotheses of `NativeRefinementReadout.of_ordered_smearing`. -/
theorem smearing_hypotheses (periods : ℕ → ℕ) (hP : StrictMono periods) :
    (WilsonProof.publishedRun g hg).family =
        wilsonFamily (YM.Integration.WilsonGraphPaperPublication.construction.{0} g hg).paths.family ∧
      (vision g hg periods hP).pupil.f.per.choose =
        periods ∘ ((WilsonProof.publishedRun g hg).refine periods hP).indices :=
  ⟨family_eq g hg, periods_eq g hg periods hP⟩

/-- A readout of the same type (token map `id`), derived from the vendor's matched run by
ordered-smearing uniqueness. -/
def readout_of_smearing (periods : ℕ → ℕ) (hP : StrictMono periods) :
    NativeRefinementReadout (WilsonProof.publishedRun g hg) periods hP (actor g hg periods hP) :=
  NativeRefinementReadout.of_ordered_smearing (Classical.choice (WilsonProof.matchedRun g hg))
    (family_eq g hg) (periods_eq g hg periods hP)

/-- The published refinement carries the native actor's Hilbert space, labels and theory. -/
theorem matchesActor (periods : ℕ → ℕ) (hP : StrictMono periods) :
    MatchesNativeActor ((WilsonProof.publishedRun g hg).refine periods hP).hierarchy
      (actor g hg periods hP) :=
  rfl

/-- The four-offset gap criterion on the published run. The hypothesis is stated on the
published run's literal finite rounded Wilson moments. -/
theorem published_hasMassGap_of_rounded_four_offset (periods : ℕ → ℕ) (hP : StrictMono periods)
    {s : ℝ≥0} {M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (hcut : HasRoundedFourOffsetBound (readout g hg periods hP) s M) :
    (view (actor g hg periods hP).action).HasMassGap M :=
  matched_invariantMassGap_of_rounded_four_offset (Classical.choice (WilsonProof.matchedRun g hg))
    (readout g hg periods hP) hs hM hcut

/-- The same conclusion for the selected phase of the published matched hierarchy. -/
theorem published_selected_phase_hasMassGap_of_rounded_four_offset (periods : ℕ → ℕ)
    (hP : StrictMono periods) {s : ℝ≥0} {M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (hcut : HasRoundedFourOffsetBound (readout g hg periods hP) s M) :
    let T := ((WilsonProof.publishedRun g hg).refine periods hP).hierarchy
    ∃ phases : Reconstruction.Phases T, (phases.phaseTheory T.selected).2.HasMassGap M :=
  matched_selected_phase_hasMassGap_of_rounded_four_offset
    (Classical.choice (WilsonProof.matchedRun g hg)) (readout g hg periods hP)
    (matchesActor g hg periods hP) hs hM hcut

end NovemberBridge.Published

end

#print axioms NovemberBridge.Published.family_eq
#print axioms NovemberBridge.Published.hierarchy_eq
#print axioms NovemberBridge.Published.periods_eq
#print axioms NovemberBridge.Published.readout
#print axioms NovemberBridge.Published.readout_token
#print axioms NovemberBridge.Published.smearing_hypotheses
#print axioms NovemberBridge.Published.readout_of_smearing
#print axioms NovemberBridge.Published.matchesActor
#print axioms NovemberBridge.Published.published_hasMassGap_of_rounded_four_offset
#print axioms NovemberBridge.Published.published_selected_phase_hasMassGap_of_rounded_four_offset
