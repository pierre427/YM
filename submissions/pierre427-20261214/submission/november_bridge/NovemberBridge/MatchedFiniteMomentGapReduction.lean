/-
  NovemberBridge/MatchedFiniteMomentGapReduction.lean
  ---------------------------------------------------
  `leanprover/lean4:v4.32.0`, pinned November vendor OpenAI-YM-20261104 @ c1bb5a5.

  Bookkeeping reduction: move the hypothesis of the selected-actor gap criterion
  `final_invariantMassGap_of_unselected_word_firstDiff` from the continuum unselected Gram to the
  literal finite rounded Wilson moments of a matched run, in the order the November construction
  takes its limits (full mesh at each fixed admissible period first, then the run's chosen period
  refinement).

  What is proved.
  - `le_of_ordered_frequently` / `ordered_eventually_of_le` (pure analysis): for a doubly indexed
    real array whose inner limit exists eventually in the outer index and whose inner limits converge,
    an upper bound `X` on the final limit is equivalent to "for every `η > 0`, frequently in the outer
    index, frequently in the inner index, the array is at most `X + η`", and also to the same with
    both "frequently" replaced by "eventually".
  - `unselectedFirstDiff_le_iff_finite` / `unselectedFirstDiff_le_iff_finite_eventually`: for a
    matched run, a native `Final` actor `F`, and a layer identification `NativeRefinementReadout`
    between the run's chosen refinement and `F`'s table, the unselected first difference of a literal
    reflected future word at any two shifts is at most `X` iff the corresponding rounded finite Wilson
    moment differences (same period, same mesh, both arms) satisfy the ordered `X + η` bound.
  - `matched_invariantMassGap_of_finiteMoment_firstDiff` (headline): a common rate `M > 0` on those
    finite differences, with a word-only prefactor, at arbitrarily late word-dependent shift indices,
    up to any slack vanishing in the declared order, gives the Lorentz-invariant mass gap `M` of the
    selected actor `YangMills.view F.action`.  `matched_massGap_of_finiteMoment_firstDiff` gives the
    energy form; `matched_invariantMassGap_of_finiteMoment_firstDiff_error` accepts an explicit
    cutoff error `ε j k N` vanishing mesh-first, then period.

  The layer identification.
  The gap criterion lives on the native layer (`YM.Spec.Final C p S`, `YM.Table`, `YM.OS.Future`) and
  the point returns on the public layer (`YangMills.Wilson.Construction`, `MatchedRun`, `Hierarchy`).
  `NativeRefinementReadout` is the explicitly named, minimal bridge: a token map and the equality of
  the chosen refinement's unselected correlation on every literal reflected word with `F`'s table
  readout `S.useAt S`. `NativeRefinementReadout.of_ordered_smearing` derives this equality
  from equality of the same microscopic Wilson family and period sequence. It uses uniqueness
  of the matched smeared limits, followed by uniqueness of continuous separated kernels.
  For the published run the readout is also definitional:
  `PreElectedPublication.publication E pick` sets `family := wilsonFamily E.paths.family` (so the
  token map is the identity) and `refine p hp := ⟨_, _, YangMills.hierarchy V.pupil.last V.pupil.P⟩`
  with `V := pick (ElectedPublication.order p hp)`, while `YangMills.hierarchy F Q` has
  `correlation s v x := S.useAt (spectator F s) x v`, `project := S.classTokens`,
  `theory := view F.action`, and `spectator F none = S` by `Option.elim`.  So
  `F := V.pupil.last` discharges the readout by `rfl`.  This module does NOT import that
  construction: `YangMills.WilsonProof.Hierarchy` and the published-run modules
  (`PreElectedPublication`, `WilsonGraphPaperCorrelations`, `PublishedLattice`, `Construction`) are
  outside this package's default build closure.  The identification is checked against the
  vendor definitions in `PublishedReceipts/PublishedNativeReadout.lean` (out-of-gate library
  `PublishedReceipts`; see `proofs/reports/published-native-readout.md`).

  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").  classification: bookkeeping / derived_lemma (Section 17 class A).
  No Wilson-measure estimate is proved here.

  what_it_does_not_establish:
  - Does NOT prove the finite-cutoff common-rate bound.  That estimate on the actual matched Wilson
    moments remains the open obligation; this module only proves that it is exactly as strong as the
    continuum hypothesis of `final_massGap_of_unselected_word_firstDiff` (per word and shift pair).
  - The published-run specialization (vendor `MatchedRun`, family, period sequence and native
    actor) is not in this module; it is in the out-of-gate `PublishedReceipts` library.
  - Does NOT compare the actor `view F.action` with any other run or period sequence: `F` is the actor
    of the single refinement `run.refine periods hP`.
  - Does NOT verify `src/mlx2/` inference runtime code.
-/
import NovemberBridge.MatchedPointReturns
import NovemberBridge.LorentzInvariantMassGapBridge
import YangMills.WilsonProof.WilsonBridge

set_option autoImplicit false

noncomputable section

namespace NovemberBridge

open Filter Set
open scoped NNReal Topology

/-! ### Ordered limits and upper bounds (pure analysis) -/

/-- An upper bound that holds up to every slack, frequently along the outer index and then
frequently along the inner index, passes to the ordered double limit. -/
theorem le_of_ordered_frequently {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ} {c X : ℝ}
    (hab : ∀ᶠ k in atTop, Tendsto (a k) atTop (𝓝 (b k)))
    (hbc : Tendsto b atTop (𝓝 c))
    (h : ∀ η : ℝ, 0 < η → ∃ᶠ k in atTop, ∃ᶠ N in atTop, a k N ≤ X + η) :
    c ≤ X := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hb : ∃ᶠ k in atTop, b k ≤ X + η := by
    refine ((h η hη).and_eventually hab).mono fun k hk => ?_
    exact isClosed_Iic.mem_of_frequently_of_tendsto hk.1 hk.2
  exact isClosed_Iic.mem_of_frequently_of_tendsto hb hbc

/-- Conversely, a bound on the ordered double limit holds up to every slack eventually along the
outer index and then eventually along the inner index. -/
theorem ordered_eventually_of_le {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ} {c X : ℝ}
    (hab : ∀ᶠ k in atTop, Tendsto (a k) atTop (𝓝 (b k)))
    (hbc : Tendsto b atTop (𝓝 c)) (hc : c ≤ X) :
    ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ∀ᶠ N in atTop, a k N ≤ X + η := by
  intro η hη
  have hb : ∀ᶠ k in atTop, b k < X + η / 2 :=
    hbc.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hab, hb] with k hk hbk
  filter_upwards [hk.eventually (gt_mem_nhds (show b k < b k + η / 2 by linarith))] with N hN
  linarith

/-! ### The literal finite rounded moments of a reflected word -/

/-- The concatenated reflected word `θw ++ τ_t w` in the native time direction. -/
abbrev reflectedPair {G : YM.Gauge} {L : YM.Register G}
    (w : YM.OS.Future L YM.timeAxis) (t : ℝ≥0) : L.Word :=
  YM.Word.reflect w.val YM.timeAxis ++ (YM.OS.travel w t).val

/-- The literal finite Wilson moment of `θw ++ τ_t w` at mesh index `N` and at the `k`-th period of
the refinement chosen by `run` for `periods`, with every slot at the ceiling-rounded torus node of its
continuum position. The tokens are carried to the run's family by `token`. -/
def finiteReflectedMoment {g : YangMills.GaugeGroup} (run : YangMills.Wilson.Construction g)
    (periods : ℕ → ℕ) (hP : StrictMono periods) {G : YM.Gauge} {L : YM.Register G}
    (token : L.Token → run.family.Token) (w : YM.OS.Future L YM.timeAxis) (t : ℝ≥0)
    (k N : ℕ) : ℂ :=
  let q := reflectedPair w t
  let m := periods ((run.refine periods hP).indices k)
  run.family.finiteMoment N m (token ∘ YM.Word.tokens q)
    (roundedPointNodes run.family N m (YM.Word.positions q))

/-- **Layer identification (explicit hypothesis).** The native table `S` of the actor `F` reads the
unselected limit of the refinement `run.refine periods hP` on every literal reflected future word,
after carrying native tokens to the run's family by `token`.

For the published run this is definitional (`token := id`, `F := V.pupil.last` with
`V := publicPick g hg (ElectedPublication.order periods hP)`): see the module header. It is stated
as a hypothesis because the published-run construction modules are not in this package's default
build; `PublishedReceipts/PublishedNativeReadout.lean` checks the published instance. -/
structure NativeRefinementReadout {g : YangMills.GaugeGroup}
    (run : YangMills.Wilson.Construction g) (periods : ℕ → ℕ) (hP : StrictMono periods)
    {C : YM.Family g.core} {p : YM.Extraction.Order} {S : YM.Table C.book}
    (_F : YM.Spec.Final C p S) where
  /-- Native word tokens as microscopic tokens of the run's Wilson family. -/
  token : C.book.Token → run.family.Token
  /-- The chosen refinement's unselected correlation is the native table readout. -/
  readout : ∀ (w : YM.OS.Future C.book YM.timeAxis) (t : ℝ≥0),
    (run.refine periods hP).hierarchy.correlation none
        ((run.refine periods hP).hierarchy.project ∘ token ∘ YM.Word.tokens (reflectedPair w t))
        (YM.Word.positions (reflectedPair w t)) =
      S.useAt S (YM.Word.positions (reflectedPair w t))
        (S.classTokens ∘ YM.Word.tokens (reflectedPair w t))

variable {g : YangMills.GaugeGroup} {run : YangMills.Wilson.Construction g}
  {periods : ℕ → ℕ} {hP : StrictMono periods}
  {C : YM.Family g.core} {p : YM.Extraction.Order} {S : YM.Table C.book}
  {F : YM.Spec.Final C p S}

/-- Matching the native and public ordered smearing sequences identifies the readout
on every separated word. The native mesh can be a subsequence, since the public
refinement supplies the full mesh limit at each fixed suitable period. -/
def NativeRefinementReadout.of_ordered_smearing
    (matched : YangMills.PerturbativeMatching.MatchedRun run)
    (hFamily : run.family = YangMills.wilsonFamily C)
    (hPeriods : p.per.choose = periods ∘ (run.refine periods hP).indices) :
    NativeRefinementReadout run periods hP F := by
  cases run with
  | mk family refine =>
    dsimp only at hFamily
    subst family
    let T := (refine periods hP).hierarchy
    have hContinuum := (matched.refinement periods hP).continuum
    have hPoint (n : ℕ) (v : Fin n → C.book.Token) :
        EqOn (T.correlation none (T.project ∘ v)) (fun x => S.read x v) (YM.conf n) := by
      apply (YM.Test.unique_kernel
        ((hContinuum.reconstruction.smooth none (T.project ∘ v)).continuousOn)
        (S.smooth_read F.room.kernel.smooth v).continuousOn).mp
      intro t
      have hNative := F.room.ordered.reads n v t
      have hPublic := hContinuum.smeared n v t
      change p.limits (fun j => YM.Extraction.suitable C.S j t)
        (fun N j => YM.Extraction.Order.smears C N j v t)
        (t.applyTo (fun x => S.read x v)) at hNative
      change (∀ᶠ k in atTop,
          (YangMills.wilsonFamily C).suitable ((periods ∘ (refine periods hP).indices) k) t) ∧
        ∃ row : ℕ → ℂ,
          (∀ j, (YangMills.wilsonFamily C).suitable j t →
            Tendsto (fun N => (YangMills.wilsonFamily C).smear N j v t) atTop (𝓝 (row j))) ∧
          Tendsto (fun k => row ((periods ∘ (refine periods hP).indices) k))
            atTop (𝓝 (t.applyTo (T.correlation none (T.project ∘ v)))) at hPublic
      rw [← hPeriods] at hPublic
      obtain ⟨hSuitable, row, hMesh, hVolume⟩ := hPublic
      apply p.unique _ _ _ hNative
      refine ⟨hSuitable, row, fun j hj => ?_, hVolume⟩
      simpa only [Function.comp_def, YangMills.smear_eq] using
        (hMesh j hj).comp p.mesh.cofinal
    refine ⟨id, fun w t => ?_⟩
    have hSep := reflectedWord_positions_separated w t
    exact (hPoint _ (YM.Word.tokens (reflectedPair w t)) hSep).trans
      (S.at_project S F.room.kernel.laws.toSymmetric (fun _ => le_rfl) hSep
        (YM.Word.tokens (reflectedPair w t))).symm

/-- The ordered limits of the real finite moment of one reflected word: full mesh at each
eventually admissible period, then the run's chosen period refinement, ending at the unselected
reflection Gram of `F`'s table. -/
theorem finiteReflectedMoment_ordered_limits (matched : YangMills.PerturbativeMatching.MatchedRun run)
    (R : NativeRefinementReadout run periods hP F) (w : YM.OS.Future C.book YM.timeAxis)
    (t : ℝ≥0) :
    ∃ b : ℕ → ℝ,
      (∀ᶠ k in atTop, Tendsto (fun N => (finiteReflectedMoment run periods hP R.token w t k N).re)
        atTop (𝓝 (b k))) ∧
      Tendsto b atTop (𝓝 (unselectedWordGram S w t)) := by
  have hz := reflectedWord_positions_separated w t
  obtain ⟨hInner, hOuter⟩ := matchedRoundedPointReturns matched hP
    (R.token ∘ YM.Word.tokens (reflectedPair w t)) hz
  refine ⟨fun k => (YangMills.Wilson.periodValue matched.kernels
      (periods ((run.refine periods hP).indices k))
      (R.token ∘ YM.Word.tokens (reflectedPair w t)) (YM.Word.positions (reflectedPair w t))).re,
    ?_, ?_⟩
  · filter_upwards [hInner] with k hk
    exact (Complex.continuous_re.tendsto _).comp hk
  · have hRe := (Complex.continuous_re.tendsto _).comp hOuter
    rw [final_unselected_gram_eq_correlation F w t, ← R.readout w t]
    exact hRe

/-- The ordered limits of the finite first difference at two shifts, same period and mesh for
both arms. -/
theorem finiteReflectedFirstDiff_ordered_limits
    (matched : YangMills.PerturbativeMatching.MatchedRun run)
    (R : NativeRefinementReadout run periods hP F) (w : YM.OS.Future C.book YM.timeAxis)
    (t₁ t₂ : ℝ≥0) :
    ∃ b : ℕ → ℝ,
      (∀ᶠ k in atTop, Tendsto (fun N => (finiteReflectedMoment run periods hP R.token w t₁ k N).re -
          (finiteReflectedMoment run periods hP R.token w t₂ k N).re) atTop (𝓝 (b k))) ∧
      Tendsto b atTop (𝓝 (unselectedWordGram S w t₁ - unselectedWordGram S w t₂)) := by
  obtain ⟨b₁, h₁, h₁'⟩ := finiteReflectedMoment_ordered_limits matched R w t₁
  obtain ⟨b₂, h₂, h₂'⟩ := finiteReflectedMoment_ordered_limits matched R w t₂
  refine ⟨fun k => b₁ k - b₂ k, ?_, h₁'.sub h₂'⟩
  filter_upwards [h₁, h₂] with k hk₁ hk₂
  exact hk₁.sub hk₂

/-- **Per-word equivalence (frequently form).** The unselected first difference is at most `X`
iff, for every slack `η > 0`, frequently along the chosen refinement and then frequently in the
mesh, the rounded finite Wilson moment difference is at most `X + η`. -/
theorem unselectedFirstDiff_le_iff_finite
    (matched : YangMills.PerturbativeMatching.MatchedRun run)
    (R : NativeRefinementReadout run periods hP F) (w : YM.OS.Future C.book YM.timeAxis)
    (t₁ t₂ : ℝ≥0) (X : ℝ) :
    unselectedWordGram S w t₁ - unselectedWordGram S w t₂ ≤ X ↔
      ∀ η : ℝ, 0 < η → ∃ᶠ k in atTop, ∃ᶠ N in atTop,
        (finiteReflectedMoment run periods hP R.token w t₁ k N).re -
          (finiteReflectedMoment run periods hP R.token w t₂ k N).re ≤ X + η := by
  obtain ⟨b, hab, hbc⟩ := finiteReflectedFirstDiff_ordered_limits matched R w t₁ t₂
  refine ⟨fun hc η hη => ?_, le_of_ordered_frequently hab hbc⟩
  exact ((ordered_eventually_of_le hab hbc hc η hη).mono fun _ hk => hk.frequently).frequently

/-- **Per-word equivalence (eventually form).** The same bound with both "frequently" replaced by
"eventually". -/
theorem unselectedFirstDiff_le_iff_finite_eventually
    (matched : YangMills.PerturbativeMatching.MatchedRun run)
    (R : NativeRefinementReadout run periods hP F) (w : YM.OS.Future C.book YM.timeAxis)
    (t₁ t₂ : ℝ≥0) (X : ℝ) :
    unselectedWordGram S w t₁ - unselectedWordGram S w t₂ ≤ X ↔
      ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ∀ᶠ N in atTop,
        (finiteReflectedMoment run periods hP R.token w t₁ k N).re -
          (finiteReflectedMoment run periods hP R.token w t₂ k N).re ≤ X + η := by
  obtain ⟨b, hab, hbc⟩ := finiteReflectedFirstDiff_ordered_limits matched R w t₁ t₂
  refine ⟨ordered_eventually_of_le hab hbc, fun h => le_of_ordered_frequently hab hbc ?_⟩
  exact fun η hη => ((h η hη).mono fun _ hk => hk.frequently).frequently

/-- The finite-cutoff hypothesis of the headline is exactly the continuum hypothesis of
`final_massGap_of_unselected_word_firstDiff`, word by word. -/
theorem finiteMoment_firstDiff_iff_unselected
    (matched : YangMills.PerturbativeMatching.MatchedRun run)
    (R : NativeRefinementReadout run periods hP F) (s : ℝ≥0) (M : ℝ) :
    (∀ w : YM.OS.Future C.book YM.timeAxis, ∃ K : ℝ, ∃ᶠ j : ℕ in atTop,
      ∀ η : ℝ, 0 < η → ∃ᶠ k in atTop, ∃ᶠ N in atTop,
        (finiteReflectedMoment run periods hP R.token w (2 * j * s) k N).re -
            (finiteReflectedMoment run periods hP R.token w ((2 * j + 1) * s) k N).re ≤
          K * Real.exp (-(2 * j * (s : ℝ) * M)) + η) ↔
    (∀ w : YM.OS.Future C.book YM.timeAxis, ∃ K : ℝ, ∃ᶠ j : ℕ in atTop,
      unselectedWordGram S w (2 * j * s) - unselectedWordGram S w ((2 * j + 1) * s) ≤
        K * Real.exp (-(2 * j * (s : ℝ) * M))) := by
  refine forall_congr' fun w => exists_congr fun K => ?_
  exact frequently_congr (Eventually.of_forall fun j =>
    (unselectedFirstDiff_le_iff_finite matched R w _ _ _).symm)

/-- **Headline (Lorentz-invariant form).** For a matched November run, a native `Final` actor `F`
whose table reads the run's chosen refinement (`NativeRefinementReadout`), and a common rate
`M > 0`: if every literal reflected future word `w` has a prefactor `K` (depending on `w` only) such
that, at arbitrarily late shift indices `j`, the rounded finite Wilson moment difference of
`θw ++ τ_{2js} w` minus `θw ++ τ_{(2j+1)s} w`, at the same mesh and period for both arms, is at most
`K e^{-2jsM}` up to every slack `η > 0` frequently in the chosen period refinement and then
frequently in the mesh, then the selected actor has the invariant mass gap `M`. -/
theorem matched_invariantMassGap_of_finiteMoment_firstDiff
    (matched : YangMills.PerturbativeMatching.MatchedRun run)
    (R : NativeRefinementReadout run periods hP F) {s : ℝ≥0} {M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (hFinite : ∀ w : YM.OS.Future C.book YM.timeAxis, ∃ K : ℝ, ∃ᶠ j : ℕ in atTop,
      ∀ η : ℝ, 0 < η → ∃ᶠ k in atTop, ∃ᶠ N in atTop,
        (finiteReflectedMoment run periods hP R.token w (2 * j * s) k N).re -
            (finiteReflectedMoment run periods hP R.token w ((2 * j + 1) * s) k N).re ≤
          K * Real.exp (-(2 * j * (s : ℝ) * M)) + η) :
    (YangMills.view F.action).HasMassGap M :=
  final_invariantMassGap_of_unselected_word_firstDiff F hs hM
    ((finiteMoment_firstDiff_iff_unselected matched R s M).mp hFinite)

/-- **Headline (energy form).** The same hypothesis gives `MassGap` of the selected actor. -/
theorem matched_massGap_of_finiteMoment_firstDiff
    (matched : YangMills.PerturbativeMatching.MatchedRun run)
    (R : NativeRefinementReadout run periods hP F) {s : ℝ≥0} {M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (hFinite : ∀ w : YM.OS.Future C.book YM.timeAxis, ∃ K : ℝ, ∃ᶠ j : ℕ in atTop,
      ∀ η : ℝ, 0 < η → ∃ᶠ k in atTop, ∃ᶠ N in atTop,
        (finiteReflectedMoment run periods hP R.token w (2 * j * s) k N).re -
            (finiteReflectedMoment run periods hP R.token w ((2 * j + 1) * s) k N).re ≤
          K * Real.exp (-(2 * j * (s : ℝ) * M)) + η) :
    MassGap (YangMills.view F.action) M :=
  final_massGap_of_unselected_word_firstDiff F hs hM
    ((finiteMoment_firstDiff_iff_unselected matched R s M).mp hFinite)

/-- **Explicit cutoff-error form.** A finite bound `K e^{-2jsM} + ε j k N` at every cutoff, where
for each fixed late `j` the error vanishes mesh-first at each eventually-chosen period and then
along the period refinement (`∀ η > 0, ∀ᶠ k, ∀ᶠ N, ε j k N ≤ η`), gives the invariant gap. The
error may depend on the word, the shift index, the period and the mesh; `K` depends on `w` only. -/
theorem matched_invariantMassGap_of_finiteMoment_firstDiff_error
    (matched : YangMills.PerturbativeMatching.MatchedRun run)
    (R : NativeRefinementReadout run periods hP F) {s : ℝ≥0} {M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (hError : ∀ w : YM.OS.Future C.book YM.timeAxis, ∃ K : ℝ, ∃ ε : ℕ → ℕ → ℕ → ℝ,
      ∃ᶠ j : ℕ in atTop, (∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ∀ᶠ N in atTop, ε j k N ≤ η) ∧
        ∀ k N, (finiteReflectedMoment run periods hP R.token w (2 * j * s) k N).re -
            (finiteReflectedMoment run periods hP R.token w ((2 * j + 1) * s) k N).re ≤
          K * Real.exp (-(2 * j * (s : ℝ) * M)) + ε j k N) :
    (YangMills.view F.action).HasMassGap M := by
  refine matched_invariantMassGap_of_finiteMoment_firstDiff matched R hs hM fun w => ?_
  obtain ⟨K, ε, hw⟩ := hError w
  refine ⟨K, hw.mono fun j hj η hη => ?_⟩
  refine ((hj.1 η hη).mono fun k hk => ?_).frequently
  refine (hk.mono fun N hN => ?_).frequently
  linarith [hj.2 k N]

/-- `NativeRefinementReadout` supplies the matching premise `hmatch` of
`final_massGap_of_matched_rounded_ratio` (`MatchedPointReturns`), with `encode := R.token`.
The two reductions therefore share one layer-identification hypothesis. -/
theorem NativeRefinementReadout.hmatch (R : NativeRefinementReadout run periods hP F)
    (w : YM.OS.Future C.book YM.timeAxis) (t : ℝ≥0) :
    let q := YM.Word.reflect w.val YM.timeAxis ++ (YM.OS.travel w t).val
    let z := YM.Word.positions q
    (run.refine periods hP).hierarchy.correlation none
        ((run.refine periods hP).hierarchy.project ∘ R.token ∘ YM.Word.tokens q) z =
      S.useAt S z (S.classTokens ∘ YM.Word.tokens q) :=
  R.readout w t

/-- **Ratio form, invariant mass.** The late consecutive-ratio comparison `HasRoundedWordRatio` on
the literal rounded Wilson moments, passed through the ordered limits by
`final_massGap_of_matched_rounded_ratio`, gives the Lorentz-invariant gap of the selected actor
under the same `NativeRefinementReadout`. -/
theorem matched_invariantMassGap_of_rounded_ratio
    (matched : YangMills.PerturbativeMatching.MatchedRun run)
    (R : NativeRefinementReadout run periods hP F) {s : ℝ≥0} {M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (hcut : HasRoundedWordRatio (periods ∘ (run.refine periods hP).indices) R.token s M) :
    (YangMills.view F.action).HasMassGap M :=
  (massGap_iff_invariantMassGap _ (YangMills.view_axioms F.action F.realization.qt).w0 hM).mp
    (final_massGap_of_matched_rounded_ratio matched hP F R.token hs hM R.hmatch hcut)


/-- A common one-step first-difference comparison on all future words. All four literal
moments use the same period and mesh. The slack is tested in the ordered limit. -/
def HasRoundedFourOffsetBound (R : NativeRefinementReadout run periods hP F) (s : ℝ≥0) (M : ℝ) : Prop :=
  ∀ w : YM.OS.Future C.book YM.timeAxis, ∀ η : ℝ, 0 < η →
    ∃ᶠ k in atTop, ∃ᶠ N in atTop,
      let A (t : ℝ≥0) := (finiteReflectedMoment run periods hP R.token w t k N).re
      A (2 * s) - A (3 * s) ≤ Real.exp (-(2 * (s : ℝ) * M)) * (A 0 - A s) + η

/-- The four-offset comparison is equivalent to the corresponding inequality on the
unselected continuum table, without any lattice translation identity at rounded sites. -/
theorem roundedFourOffsetBound_iff_unselected
    (matched : YangMills.PerturbativeMatching.MatchedRun run)
    (R : NativeRefinementReadout run periods hP F) (s : ℝ≥0) (M : ℝ) :
    HasRoundedFourOffsetBound R s M ↔
      ∀ w : YM.OS.Future C.book YM.timeAxis,
        let A := unselectedWordGram S w
        A (2 * s) - A (3 * s) ≤ Real.exp (-(2 * (s : ℝ) * M)) * (A 0 - A s) := by
  unfold HasRoundedFourOffsetBound
  apply forall_congr' fun w => ?_
  set q := Real.exp (-(2 * (s : ℝ) * M))
  obtain ⟨b₁, h₁, hb₁⟩ := finiteReflectedFirstDiff_ordered_limits matched R w (2 * s) (3 * s)
  obtain ⟨b₀, h₀, hb₀⟩ := finiteReflectedFirstDiff_ordered_limits matched R w 0 s
  have hab := h₁.and h₀ |>.mono fun _ hk => hk.1.sub (hk.2.const_mul q)
  have hbc := hb₁.sub (hb₀.const_mul q)
  constructor
  · intro h
    apply sub_nonpos.mp
    refine le_of_ordered_frequently hab hbc fun η hη => ?_
    exact (h η hη).mono fun k hk => hk.mono fun N hN => by linarith
  · intro h η hη
    have he := ordered_eventually_of_le hab hbc (sub_nonpos.mpr h) η hη
    exact (he.mono fun k hk => (hk.mono fun N hN => by linarith).frequently).frequently

/-- The one-step comparison on every word applies in particular to every time translate of
a word. Translation covariance on the same continuum table then gives the late ratio
criterion and the selected actor's invariant mass gap. -/
theorem matched_invariantMassGap_of_rounded_four_offset
    (matched : YangMills.PerturbativeMatching.MatchedRun run)
    (R : NativeRefinementReadout run periods hP F) {s : ℝ≥0} {M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (hcut : HasRoundedFourOffsetBound R s M) : (YangMills.view F.action).HasMassGap M := by
  apply (massGap_iff_invariantMassGap _ (YangMills.view_axioms F.action F.realization.qt).w0 hM).mp
  apply final_massGap_of_unselected_word_firstDiff_ratio F hs hM
  have h := (roundedFourOffsetBound_iff_unselected matched R s M).mp hcut
  intro w
  apply (Eventually.of_forall fun j => ?_).frequently
  have hshift (a t : ℝ≥0) :
      unselectedWordGram S (YM.OS.travel w a) t = unselectedWordGram S w (2 * a + t) := by
    unfold unselectedWordGram
    rw [YM.OS.sym_time F.room.kernel.translations, YM.OS.advances, YM.OS.advances]
    have he : a + (t + a) = 2 * a + t := by ring
    rw [he]
  have hj := h (YM.OS.travel w (j * s))
  dsimp only at hj ⊢
  simp only [hshift, add_zero] at hj
  have h₀ : (2 : ℝ≥0) * (j * s) = 2 * j * s := by ring
  have h₁ : (2 : ℝ≥0) * (j * s) + s = (2 * j + 1) * s := by ring
  have h₂ : (2 : ℝ≥0) * (j * s) + 2 * s = 2 * (↑(j + 1) : ℝ≥0) * s := by push_cast; ring
  have h₃ : (2 : ℝ≥0) * (j * s) + 3 * s = (2 * (↑(j + 1) : ℝ≥0) + 1) * s := by
    push_cast
    ring
  rw [h₃, h₂, h₁, h₀] at hj
  exact hj

/-- Apply the four-offset criterion using the native and public smearing limits on a shared
Wilson family and period sequence. The literal reflected readout is derived from those data. -/
theorem matched_invariantMassGap_of_ordered_smearing_four_offset
    (matched : YangMills.PerturbativeMatching.MatchedRun run)
    (hFamily : run.family = YangMills.wilsonFamily C)
    (hPeriods : p.per.choose = periods ∘ (run.refine periods hP).indices)
    {s : ℝ≥0} {M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (hcut : HasRoundedFourOffsetBound
      (NativeRefinementReadout.of_ordered_smearing (F := F) matched hFamily hPeriods) s M) :
    (YangMills.view F.action).HasMassGap M :=
  matched_invariantMassGap_of_rounded_four_offset matched
    (NativeRefinementReadout.of_ordered_smearing matched hFamily hPeriods) hs hM hcut

end NovemberBridge

end

#print axioms NovemberBridge.le_of_ordered_frequently
#print axioms NovemberBridge.ordered_eventually_of_le
#print axioms NovemberBridge.finiteReflectedMoment_ordered_limits
#print axioms NovemberBridge.finiteReflectedFirstDiff_ordered_limits
#print axioms NovemberBridge.unselectedFirstDiff_le_iff_finite
#print axioms NovemberBridge.unselectedFirstDiff_le_iff_finite_eventually
#print axioms NovemberBridge.finiteMoment_firstDiff_iff_unselected
#print axioms NovemberBridge.matched_invariantMassGap_of_finiteMoment_firstDiff
#print axioms NovemberBridge.matched_massGap_of_finiteMoment_firstDiff
#print axioms NovemberBridge.matched_invariantMassGap_of_finiteMoment_firstDiff_error
#print axioms NovemberBridge.NativeRefinementReadout.hmatch
#print axioms NovemberBridge.matched_invariantMassGap_of_rounded_ratio
#print axioms NovemberBridge.roundedFourOffsetBound_iff_unselected
#print axioms NovemberBridge.matched_invariantMassGap_of_rounded_four_offset

#print axioms NovemberBridge.NativeRefinementReadout.of_ordered_smearing
#print axioms NovemberBridge.matched_invariantMassGap_of_ordered_smearing_four_offset
