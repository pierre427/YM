/-
  NovemberBridge/WilsonCubeSeedCoupling.lean
  ------------------------------------------
  `leanprover/lean4:v4.32.0`, pinned November vendor OpenAI-YM-20261104 @ c1bb5a5.

  Gives a form of the cube-seed gap theorem without its bare-coupling hypothesis.

  What is proved.
  - `beta_gt_half`: for every vendor family `C` with `C.Makes`, every cutoff `N` and period `p`,
    `1/2 < C.beta N p`.  The coupling is `C.path.β N p N`; the selected history places it in the
    band `[hatBeta N / 2, 2 * hatBeta N]` (`Selected.represents`, `Conv.band`) and the calendar
    delays give `1 < hatBeta N` (`Levels.fits.delayed`).
  - `wilsonFamily_beta_nonneg`: the same, as the nonnegativity hypothesis used downstream.
  - `matched_massGap_of_cubeSeed'`: `matched_massGap_of_cubeSeed` with the coupling hypothesis
    discharged from the actor's own `F.room.cutoff`.
    Its remaining hypotheses are the matched run, `g.core = NovSUtwo`, strictly increasing
    periods with the period condition, `0 < ℓ`, and the cube seed.
  - `matched_massGap_of_cubeSeed_sharp'`: the same with the seed threshold `1/200` in place of
    `1/30000` (`WilsonMatchedBoxSeed.matched_massGap_of_cubeSeed_sharp`).

  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").  classification: bookkeeping (Section 17 class A).

  what_it_does_not_establish:
  - Does NOT prove the cube seed. That same-coupling partition estimate on the matched
    weak-coupling trajectory remains the open obligation.
  - Does NOT instantiate the published run; that needs the vendor's `Construction` closure and
    lives in the out-of-gate `PublishedReceipts` library.
  - Does NOT verify `src/mlx2/` inference runtime code.
-/
import NovemberBridge.WilsonMatchedBoxSeed

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonCubeSeedCoupling

open Filter YangMills
open MathIR.YM.SU2WilsonBoxPurity

/-- Every coupling of a constructed vendor family exceeds one half. -/
theorem beta_gt_half {G : YM.Gauge} {C : YM.Family G} (h : C.Makes) (N p : ℕ) :
    (1 : ℝ) / 2 < C.beta N p := by
  have hband := (h.wilson.represents N p N le_rfl).band
  have hdelay := C.path.levels.fits.delayed N
  have hlow : C.path.levels.clock.hatBeta N / 2 ≤ C.path.β N p N := hband.1
  change (1 : ℝ) / 2 < C.path.β N p N
  linarith

/-- The nonnegativity hypothesis of the cube-seed theorem, for every constructed family. -/
theorem wilsonFamily_beta_nonneg {g : GaugeGroup} {D : YM.Family g.core} (h : D.Makes) (N p : ℕ) :
    0 ≤ (PerturbativeMatching.wilsonFamily D).beta N p :=
  le_of_lt (lt_trans (by norm_num) (beta_gt_half h N p))

/-- The cube-seed gap theorem with the coupling hypothesis taken from the actor's own
construction. -/
theorem matched_massGap_of_cubeSeed'
    {g : GaugeGroup} {D : YM.Family g.core}
    {o : YM.Extraction.Order} {S : YM.Table D.book} (F : YM.Spec.Final D o S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      Wilson.VolumeChoice (PerturbativeMatching.wilsonFamily D)}
    (matched : PerturbativeMatching.MatchedRun ⟨PerturbativeMatching.wilsonFamily D, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : o.per.choose = periods ∘ (refine periods hp).indices)
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hSeed : ∃ᶠ j in atTop, ∃ᶠ N in atTop,
      let W := PerturbativeMatching.wilsonFamily D
      let p := (periods ∘ (refine periods hp).indices) j
      let l := (W.period p*W.denominator N).val
      ∃ L : ℕ, 2 ≤ L ∧ L ≤ l ∧ W.mesh N*(L : ℝ) ≤ ℓ ∧
        cubeDeficit L (W.beta N p) ≤ 1/30000) :
    (YangMills.view F.action).HasMassGap (Real.log 2/ℓ) :=
  WilsonMatchedBoxSeed.matched_massGap_of_cubeSeed F matched hg hp hChosen
    (wilsonFamily_beta_nonneg F.room.cutoff) hℓ hSeed

/-- The sharp cube-seed gap theorem (threshold `1/200`) with the coupling hypothesis taken from
the actor's own construction. -/
theorem matched_massGap_of_cubeSeed_sharp'
    {g : GaugeGroup} {D : YM.Family g.core}
    {o : YM.Extraction.Order} {S : YM.Table D.book} (F : YM.Spec.Final D o S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      Wilson.VolumeChoice (PerturbativeMatching.wilsonFamily D)}
    (matched : PerturbativeMatching.MatchedRun ⟨PerturbativeMatching.wilsonFamily D, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : o.per.choose = periods ∘ (refine periods hp).indices)
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hSeed : ∃ᶠ j in atTop, ∃ᶠ N in atTop,
      let W := PerturbativeMatching.wilsonFamily D
      let p := (periods ∘ (refine periods hp).indices) j
      let l := (W.period p*W.denominator N).val
      ∃ L : ℕ, 2 ≤ L ∧ L ≤ l ∧ W.mesh N*(L : ℝ) ≤ ℓ ∧
        cubeDeficit L (W.beta N p) ≤ 1/200) :
    (YangMills.view F.action).HasMassGap (Real.log 2/ℓ) :=
  WilsonMatchedBoxSeed.matched_massGap_of_cubeSeed_sharp F matched hg hp hChosen
    (wilsonFamily_beta_nonneg F.room.cutoff) hℓ hSeed

end NovemberBridge.WilsonCubeSeedCoupling

end

#print axioms NovemberBridge.WilsonCubeSeedCoupling.beta_gt_half
#print axioms NovemberBridge.WilsonCubeSeedCoupling.wilsonFamily_beta_nonneg
#print axioms NovemberBridge.WilsonCubeSeedCoupling.matched_massGap_of_cubeSeed'
#print axioms NovemberBridge.WilsonCubeSeedCoupling.matched_massGap_of_cubeSeed_sharp'
