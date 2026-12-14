/-
  NovemberBridge/LorentzInvariantMassGapBridge.lean
  -------------------------------------------------
  Consumer of the imported Lorentz-covariance argument (import, treated as MIT, from
  latticedefect/ym_gap @ 8fa51115, `NovemberBridge.ImportedLorentzGap.*`; see
  `provenance/latticedefect-ym-gap-lorentz-import-20261203.json`).  `leanprover/lean4:v4.32.0`.

  Our `NovemberBridge.MassGap θ Δ` is the ENERGY form of the gap: the energy–momentum projection of
  `gapRegion Δ = {p ≠ 0, time p < Δ}` vanishes (`gapRegion` is definitionally upstream's `energyBelow`).
  The Clay/Jaffe–Witten statement is the Lorentz-INVARIANT form `θ.HasMassGap Δ`: `0 < Δ` and the
  projection of `{p ≠ 0, p² < Δ²}` vanishes.  This module proves that they coincide under `W0`, and
  upgrades the conclusions of our two gap criteria to the invariant form:

  - `massGap_iff_invariantMassGap`: under `W0` and `0 < Δ`, `MassGap θ Δ ↔ θ.HasMassGap Δ`.
  - `invariantMassGap_iff_fieldWord_firstDiff`: under the Wightman axioms, the invariant mass gap `M`
    holds iff every field word has common-rate first-difference decay of its energy Laplace data
    (`massGap_iff_fieldWord_firstDiff` composed with the bridge).
  - `final_invariantMassGap_of_unselected_word_firstDiff`: the common-rate decay hypothesis of
    `final_massGap_of_unselected_word_firstDiff` gives the invariant mass gap of the actual selected
    November actor `YangMills.view F.action` (its `W0` from `YangMills.view_axioms`).

  Naming note: `NovemberBridge.HasMassGap θ` (∃ Δ > 0, energy form) is distinct from the imported
  `YangMills.WightmanTheory.HasMassGap θ Δ` (invariant form at a given `Δ`); `θ.HasMassGap Δ` below is
  always the latter.

  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").  classification: derived_lemma (Section 17 class A: removes the
  energy-vs-invariant-mass gap ambiguity from the November conclusions).

  what_it_does_not_establish:
  - Does NOT prove the decay hypothesis: the common positive decay rate on matched field words for
    the actual weak-coupling trajectory remains the open obligation.
  - Lorentz covariance is the public `PoincareAction` interface of the November submission (`W0`);
    nothing new is proved about the Wilson construction itself.
  - Does NOT verify `src/mlx2/` inference runtime code.
-/
import NovemberBridge.ImportedLorentzGap.LorentzGap
import NovemberBridge.SelectedPhaseGram

set_option autoImplicit false

noncomputable section

namespace NovemberBridge

open MeasureTheory Set Filter YangMills
open scoped Topology InnerProductSpace NNReal

/-- Our energy region is upstream's `energyBelow`, definitionally. -/
theorem gapRegion_eq_energyBelow (Δ : ℝ) : gapRegion Δ = YangMills.energyBelow Δ := rfl

/-- **Energy gap = invariant mass gap (under `W0`).** -/
theorem massGap_iff_invariantMassGap {H : HilbertSpace} {Labels : FieldLabels}
    (θ : WightmanTheory H Labels) (w0 : θ.W0) {Δ : ℝ} (hΔ : 0 < Δ) :
    MassGap θ Δ ↔ θ.HasMassGap Δ :=
  (θ.hasMassGap_iff_energy_gap w0 hΔ).symm

/-- **The field-word criterion for the invariant mass gap.** Under the Wightman axioms, the
Lorentz-invariant mass gap `M` holds iff every field word has common-rate (`e^{-2ksM}`)
first-difference decay of its energy Laplace data. -/
theorem invariantMassGap_iff_fieldWord_firstDiff {H : HilbertSpace} {Labels : FieldLabels}
    (θ : WightmanTheory H Labels) (hax : θ.Axioms) {s M : ℝ} (hs : 0 < s) (hM : 0 < M) :
    θ.HasMassGap M ↔ ∀ word : List (Labels.carrier × TestFunction), ∃ C : ℝ,
      ∀ᶠ k : ℕ in atTop,
        laplace θ (θ.fields.vector word).1 (2 * k * s) -
            laplace θ (θ.fields.vector word).1 ((2 * k + 1) * s) ≤
          C * Real.exp (-(2 * k * s * M)) :=
  (massGap_iff_invariantMassGap θ hax.w0 hM).symm.trans
    (massGap_iff_fieldWord_firstDiff θ hax hs hM)

/-- **The final November conclusion in invariant-mass form.** A common decay rate on the
unselected, separated reflected-word first differences gives the Lorentz-invariant mass gap
`M` of the actual selected November actor. -/
theorem final_invariantMassGap_of_unselected_word_firstDiff {g : YM.Gauge}
    {C : YM.Family g} {p : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C p S) {s : ℝ≥0} {M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (hDecay : ∀ w, ∃ K : ℝ, ∃ᶠ k : ℕ in atTop,
      unselectedWordGram S w (2 * k * s) - unselectedWordGram S w ((2 * k + 1) * s) ≤
        K * Real.exp (-(2 * k * (s : ℝ) * M))) :
    (YangMills.view F.action).HasMassGap M :=
  (massGap_iff_invariantMassGap _ (YangMills.view_axioms F.action F.realization.qt).w0 hM).mp
    (final_massGap_of_unselected_word_firstDiff F hs hM hDecay)

end NovemberBridge

end

#print axioms NovemberBridge.massGap_iff_invariantMassGap
#print axioms NovemberBridge.invariantMassGap_iff_fieldWord_firstDiff
#print axioms NovemberBridge.final_invariantMassGap_of_unselected_word_firstDiff
