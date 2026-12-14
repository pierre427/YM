/-
  MathIR/YM/BalabanStage13TypicalLocal.lean
  -----------------------------------------
  Bałaban programme, Stage 13 (bridge round 2, 2026-12-02).  Toolchain: the `math_ir` package's
  `leanprover/lean4:v4.32.0`, Mathlib.
  Imports (not edited): `BalabanStage12Bootstrap` (hence Stages 2–11) and
  `BalabanTypicalCoarseFieldCollarMarkovBridge` (the typical-coarse-field collar Markov module).
  Report: `ym_bridge_round2/BALABAN_STAGE13_REPORT.md`.

  Goal: an UNCONDITIONAL local plaquette bound for TYPICAL coarse fields.  For each prescribed
  block `q`, uniformly in the torus size `N`, with high probability under the coarse-field law
  `ν_β = (wilsonGibbs β).map coarseV`, the coarse-conditioned law `condLaw5 β v` has small mean
  deviation on the plaquettes touching `q`.  A typical-`v` plaquette bound already follows from
  peierls' `typical_coarseV_collar_plaq_prob` (`BalabanTypicalCoarseFieldCollarMarkovBridge`)
  combined with the trivial bound of Part B; this module adds the direct route A and records the
  comparison.

  Kernel-checked (axioms `propext, Classical.choice, Quot.sound` at most):
  A. BENCHMARK / DIRECT ROUTE (`lintegral_coarse_condPdev`, `typical_condPdev_prob`,
     `typical_condPdev_benchmark`, `typical_condPdev_collar_prob`).  `pdev_p` is gauge invariant,
     so Stage 5's disintegration gives `∫ E_v[pdev_p] dν_β(v) = E_{wilsonGibbs β}[pdev_p]
     ≤ meanDevBound d s β` (N-uniform; `meanDevBound` carries `s^d` because the Wilson mean bound
     averages over the `N^d` BLOCK translates, not over site translates), and Markov under `ν_β`
     gives `ν_β(E_v[pdev_p] ≤ meanDevBound/δ') ≥ 1 − δ'`; simultaneously over all
     `collarCard d s` collar plaquettes of `q` by a union bound.  No good event, no regularity.
  B. TRIVIAL PER-`v` BOUND (`lintegral_pdev_le_bad_trivial`): every touching plaquette is a
     collar plaquette, so `pdev_p ≤ θ` pointwise off `BadColPlaq q θ` and `≤ 2` on it, hence
     `E_v[pdev_p] ≤ θ + 2·P_v(BadColPlaq q θ)` for EVERY `v`.  The good event contains the
     observable, so this per-`v` content is trivial.  The Gibbs/centred-ball version
     `lintegral_pdev_le_bad` (bound `locBoundP θ ≥ θ`) is kept only as a DOMINATED record;
     `specKV_Tloc_le_near` / `nearBall` (local Gibbs on a Haar ball centred at an arbitrary block
     configuration) are retained as lemmas for future exterior-measurable events.
  C. TYPICAL FORM via peierls' Markov bound (`typical_local_plaq_trivial`):
     `ν_β(E_v[pdev_p] ≤ θ + 2δ) ≥ 1 − etaCol β p / δ`, `θ = plaqThr β p`.  Same β^{-1/2}
     exponent as A at fixed failure probability, worse constant (`collarCard`).
  D. Schedules (`tendsto_meanDevBound`, `tendsto_plaqThr_sched`, `tendsto_trivial_sched`):
     all bounds and failure probabilities → 0.  HEADLINE `stage13_typical_local`.

  classification: derived_lemma.  Classical.
  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - Quantifier order: for each PRESCRIBED `N` and block `q` (and plaquette `p`, or all collar
    plaquettes of `q` at once), high `ν_β`-probability over `v`.  NOT simultaneous control over
    all blocks `q` for one `v` (a union over `N^d` blocks breaks N-uniformity), and NOT a bound for
    a prescribed deterministic curved `v`.
  - Part B's per-`v` bound is trivial (the event contains the observable); its input
    `P_v(BadColPlaq)` is only controlled for typical `v`.  For a prescribed `v`, R1′ in plaquette
    form (an N-uniform bound on `P_v(BadColPlaq)`) remains open and would give `θ + 2η′` directly.
  - The Stage 12 gap "plaquettes with no free link" is covered for TYPICAL `v` only (Part A);
    for a prescribed `v` it stays open.
  - No RG step, multiscale control, or mass gap.
  - Does NOT verify `src/mlx2/` inference runtime code (`scope: "mlx2_runtime"` is separate).
-/
import MathIR.YM.BalabanStage12Bootstrap
import MathIR.YM.BalabanTypicalCoarseFieldCollarMarkovBridge

set_option maxHeartbeats 1000000
set_option autoImplicit false

open scoped BigOperators ENNReal Matrix
open Finset Filter Topology
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BalabanStage13

open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage6
open MathIR.YM.BalabanStage7
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage9
open MathIR.YM.BalabanStage10
open MathIR.YM.BalabanStage12
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar

open MathIR.YM.BalabanTypicalCoarseFieldCollarMarkov
  (BadColPlaq measurableSet_badColPlaq lintegral_wilsonGibbs_pdev_le
    typical_coarseV_collar_plaq_prob)

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-! ## Part A. Direct route: disintegrate the gauge-invariant plaquette deviation -/

/-- The conditional mean deviation of plaquette `(x, μ, ν)` at coarse field `v`. -/
noncomputable def condPdev (β : ℝ) (x : Site d s N) (μ ν : Fin d)
    (v : Block d N × Fin d → SU2) : ℝ≥0∞ :=
  ∫⁻ W, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 β v

theorem measurable_condPdev (β : ℝ) (x : Site d s N) (μ ν : Fin d) :
    Measurable (condPdev (d := d) (s := s) (N := N) β x μ ν) :=
  measurable_condExp β (fun p => ENNReal.ofReal (pdev p.2 x μ ν))
    ((ENNReal.measurable_ofReal.comp (continuous_pdev x μ ν).measurable).comp measurable_snd)

theorem condPdev_le_two (β : ℝ) (x : Site d s N) (μ ν : Fin d) (v : Block d N × Fin d → SU2) :
    condPdev β x μ ν v ≤ 2 := by
  unfold condPdev
  calc ∫⁻ W, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 β v ≤ ∫⁻ _W, (2 : ℝ≥0∞) ∂condLaw5 β v :=
        lintegral_mono fun W => by
          calc ENNReal.ofReal (pdev W x μ ν) ≤ ENNReal.ofReal 2 :=
                ENNReal.ofReal_le_ofReal (pdev_le_two W x μ ν)
            _ = 2 := by simp
    _ = 2 := by rw [lintegral_const, measure_univ, mul_one]

/-- **Exact disintegration of one plaquette's deviation**: averaging the conditional mean
deviation over the coarse-field law gives the Wilson mean deviation. -/
theorem lintegral_coarse_condPdev (β : ℝ) (x : Site d s N) (μ ν : Fin d) :
    ∫⁻ v, condPdev β x μ ν v ∂((wilsonGibbs (d := d) (s := s) (N := N) β).map coarseV) =
      ∫⁻ U, ENNReal.ofReal (pdev U x μ ν) ∂wilsonGibbs (d := d) (s := s) (N := N) β := by
  set F : (Link d s N → SU2) → ℝ≥0∞ := fun U => ENNReal.ofReal (pdev U x μ ν)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (continuous_pdev x μ ν).measurable
  have hinv : ∀ (g : Site d s N → SU2) U, F (gaugeT g U) = F U := fun g U => by
    simp only [F, MathIR.YM.BalabanTypicalCoarseFieldCollarMarkov.pdev_gaugeT]
  have hdis := wilsonGibbs_condExp_gaugeInv (d := d) (s := s) (N := N) β
    (fun _ => (1 : ℝ≥0∞)) measurable_const F hF hinv
  simp only [one_mul] at hdis
  rw [lintegral_map (measurable_condPdev β x μ ν) measurable_coarseV, hdis]
  rfl

/-- **Typical coarse field, one plaquette (direct route, non-asymptotic, N-uniform).**
`ν_β(E_v[pdev_p] ≤ t) ≥ 1 − meanDevBound d s β / t` for every `β ≥ 1`, `t > 0`, `N`, plaquette. -/
theorem typical_condPdev_prob {β t : ℝ} (hβ : 1 ≤ β) (ht : 0 < t) (x : Site d s N) (μ ν : Fin d) :
    1 - meanDevBound d s β / t ≤
      ((wilsonGibbs (d := d) (s := s) (N := N) β).map coarseV
        {v | condPdev β x μ ν v ≤ ENNReal.ofReal t}).toReal := by
  set ν' := (wilsonGibbs (d := d) (s := s) (N := N) β).map coarseV
  haveI : IsProbabilityMeasure ν' := Measure.isProbabilityMeasure_map measurable_coarseV.aemeasurable
  set g := condPdev (d := d) (s := s) (N := N) β x μ ν
  have hg : Measurable g := measurable_condPdev β x μ ν
  set Good := {v : Block d N × Fin d → SU2 | g v ≤ ENNReal.ofReal t}
  have hGm : MeasurableSet Good := measurableSet_le hg measurable_const
  have hsub : Goodᶜ ⊆ {v | ENNReal.ofReal t ≤ g v} := fun v hv => by
    simp only [Good, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hv
    exact hv.le
  have hmk : ENNReal.ofReal t * ν' Goodᶜ ≤ ENNReal.ofReal (meanDevBound d s β) :=
    (mul_le_mul_right (measure_mono hsub) _).trans
      ((mul_meas_ge_le_lintegral₀ hg.aemeasurable _).trans
        ((lintegral_coarse_condPdev β x μ ν).le.trans (lintegral_wilsonGibbs_pdev_le hβ x μ ν)))
  have hmd0 : 0 ≤ meanDevBound d s β := by
    have hsq : 1 ≤ Real.sqrt β := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hβ
    have hlog : 0 ≤ Real.log (6 * Real.sqrt β) := Real.log_nonneg (by linarith)
    have : 0 < β := by linarith
    unfold meanDevBound; positivity
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmk
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le, ENNReal.toReal_ofReal hmd0] at htr
  have hbad : (ν' Goodᶜ).toReal ≤ meanDevBound d s β / t := (le_div_iff₀ ht).mpr (by linarith)
  have hsum : (ν' Good).toReal + (ν' Goodᶜ).toReal = 1 := by
    have h1 : ν' Good + ν' Goodᶜ = 1 := by
      rw [← measure_union disjoint_compl_right hGm.compl, Set.union_compl_self, measure_univ]
    have := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
  linarith

/-- **Typical coarse field, ALL collar plaquettes of `q` at once (direct route, N-uniform).**
`ν_β(∀ i, E_v[pdev_{p_i}] ≤ t) ≥ 1 − collarCard d s · meanDevBound d s β / t`, `i` ranging over the
`collarCard d s` collar plaquettes of `q` (Stage 10's index set, independent of `N`). -/
theorem typical_condPdev_collar_prob {β t : ℝ} (hβ : 1 ≤ β) (ht : 0 < t) (q : Block d N) :
    1 - collarCard d s * (meanDevBound d s β / t) ≤
      ((wilsonGibbs (d := d) (s := s) (N := N) β).map coarseV
        {v | ∀ i : CIdx d s,
          condPdev β (siteI q i) i.2.2.2.2.1 i.2.2.2.2.2 v ≤ ENNReal.ofReal t}).toReal := by
  set ν' := (wilsonGibbs (d := d) (s := s) (N := N) β).map coarseV
  haveI : IsProbabilityMeasure ν' := Measure.isProbabilityMeasure_map measurable_coarseV.aemeasurable
  set G : CIdx d s → Set (Block d N × Fin d → SU2) := fun i =>
    {v | condPdev β (siteI q i) i.2.2.2.2.1 i.2.2.2.2.2 v ≤ ENNReal.ofReal t}
  have hGm : ∀ i, MeasurableSet (G i) := fun i =>
    measurableSet_le (measurable_condPdev β _ _ _) measurable_const
  have hall : {v | ∀ i : CIdx d s,
      condPdev β (siteI q i) i.2.2.2.2.1 i.2.2.2.2.2 v ≤ ENNReal.ofReal t} = ⋂ i, G i := by
    ext v; simp [G]
  rw [hall]
  have hm : MeasurableSet (⋂ i, G i) := MeasurableSet.iInter hGm
  have hc : (⋂ i, G i)ᶜ = ⋃ i, (G i)ᶜ := Set.compl_iInter _
  have hunion : ν' (⋃ i, (G i)ᶜ) ≤ ∑ i, ν' (G i)ᶜ := measure_iUnion_fintype_le ν' _
  have heach : ∀ i, (ν' (G i)ᶜ).toReal ≤ meanDevBound d s β / t := by
    intro i
    have h := typical_condPdev_prob (N := N) hβ ht (siteI q i) i.2.2.2.2.1 i.2.2.2.2.2
    have hsum : (ν' (G i)).toReal + (ν' (G i)ᶜ).toReal = 1 := by
      have h1 : ν' (G i) + ν' (G i)ᶜ = 1 := by
        rw [← measure_union disjoint_compl_right (hGm i).compl, Set.union_compl_self, measure_univ]
      have := congrArg ENNReal.toReal h1
      rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
    have : (ν' (G i)).toReal = ((wilsonGibbs (d := d) (s := s) (N := N) β).map coarseV
        {v | condPdev β (siteI q i) i.2.2.2.2.1 i.2.2.2.2.2 v ≤ ENNReal.ofReal t}).toReal := rfl
    linarith
  have htr := ENNReal.toReal_mono
    (ENNReal.sum_lt_top.mpr fun i _ => measure_lt_top ν' _).ne hunion
  rw [ENNReal.toReal_sum fun i _ => measure_ne_top ν' _] at htr
  have hbad : (ν' (⋂ i, G i)ᶜ).toReal ≤ collarCard d s * (meanDevBound d s β / t) := by
    rw [hc]
    calc _ ≤ ∑ i : CIdx d s, (ν' (G i)ᶜ).toReal := htr
      _ ≤ ∑ _i : CIdx d s, meanDevBound d s β / t := Finset.sum_le_sum fun i _ => heach i
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, card_CIdx, nsmul_eq_mul]
  have hsum : (ν' (⋂ i, G i)).toReal + (ν' (⋂ i, G i)ᶜ).toReal = 1 := by
    have h1 : ν' (⋂ i, G i) + ν' (⋂ i, G i)ᶜ = 1 := by
      rw [← measure_union disjoint_compl_right hm.compl, Set.union_compl_self, measure_univ]
    have := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
  linarith

/-! ## Part B. Plaquette-level bootstrap (no link-level good event, no smallness of `v`) -/

/-- Every plaquette touching `q` is one of the collar plaquettes indexed by `CIdx d s`. -/
theorem tch_mem_collar {q : Block d N} {x : Site d s N} {μ ν : Fin d} (hT : Tch q x μ ν) :
    ∃ i : CIdx d s, siteI q i = x ∧ i.2.2.2.2.1 = μ ∧ i.2.2.2.2.2 = ν := by
  obtain ⟨k, hk⟩ := hT
  have hq : blk (linkPos x μ ν k).1 = q := by
    simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hk; exact hk.2
  have hcol := collar_of_plaq q x μ ν k 0 hq
  have hx0 : (linkPos x μ ν 0).1 = x := by simp [linkPos, plaqPos]
  rw [hx0] at hcol
  obtain ⟨w, hw⟩ := exists_off hcol
  refine ⟨(w, μ, false, cellOf x, μ, ν), ?_, rfl, rfl⟩
  simp only [siteI, Bool.false_eq_true, if_false, add_zero]
  rw [← hw]
  show siteEquiv s N d (((siteEquiv s N d).symm x).1, ((siteEquiv s N d).symm x).2) = x
  exact (siteEquiv s N d).apply_symm_apply x

/-- Off the bad collar event, every touching plaquette deviates by at most `θ`. -/
theorem pdev_le_of_not_bad {q : Block d N} {θ : ℝ} {W : Link d s N → SU2}
    (hW : W ∉ BadColPlaq d s N q θ) {x : Site d s N} {μ ν : Fin d} (hT : Tch q x μ ν) :
    pdev W x μ ν ≤ θ := by
  obtain ⟨i, hx, hμ, hν⟩ := tch_mem_collar hT
  by_contra hlt
  rw [not_le] at hlt
  apply hW
  simp only [BadColPlaq, Set.mem_iUnion, Set.mem_setOf_eq]
  exact ⟨i, by rw [hx, hμ, hν]; exact hlt⟩

/-- **TRIVIAL PER-`v` BOUND.**  For EVERY coarse field `v`, every `θ`, every `N` and every
plaquette touching `q`: `E_{condLaw5 β v}[pdev_p] ≤ θ + 2·P_v(BadColPlaq q θ)`.  Pointwise:
`pdev_p ≤ θ` off the event (touching plaquettes are collar plaquettes), `pdev_p ≤ 2` on it. -/
theorem lintegral_pdev_le_bad_trivial (β θ : ℝ) (v : Block d N × Fin d → SU2)
    (q : Block d N) {x : Site d s N} {μ ν : Fin d} (hT : Tch q x μ ν) :
    ∫⁻ W, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 β v ≤
      ENNReal.ofReal θ + 2 * condLaw5 β v (BadColPlaq d s N q θ) := by
  set B := BadColPlaq d s N q θ
  have hBm : MeasurableSet B := measurableSet_badColPlaq q θ
  have hpt : ∀ W : Link d s N → SU2, ENNReal.ofReal (pdev W x μ ν) ≤
      Bᶜ.indicator (fun _ => ENNReal.ofReal θ) W + B.indicator (fun _ => (2 : ℝ≥0∞)) W := by
    intro W
    by_cases hW : W ∈ B
    · rw [Set.indicator_of_mem hW, Set.indicator_of_notMem (show W ∉ Bᶜ from fun h => h hW),
        zero_add]
      calc ENNReal.ofReal (pdev W x μ ν) ≤ ENNReal.ofReal 2 :=
            ENNReal.ofReal_le_ofReal (pdev_le_two W x μ ν)
        _ = 2 := by simp
    · rw [Set.indicator_of_notMem hW, Set.indicator_of_mem (show W ∈ Bᶜ from hW), add_zero]
      exact ENNReal.ofReal_le_ofReal (pdev_le_of_not_bad hW hT)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left (measurable_const.indicator hBm.compl),
    lintegral_indicator_const hBm.compl, lintegral_indicator_const hBm]
  gcongr
  calc ENNReal.ofReal θ * condLaw5 β v Bᶜ ≤ ENNReal.ofReal θ * 1 := by gcongr; exact prob_le_one
    _ = _ := mul_one _

/-- Off the bad collar event, the local action is at most `θ · 4d|q|`. -/
theorem Tloc_le_of_not_bad {q : Block d N} {θ : ℝ} (hθ : 0 ≤ θ) {W : Link d s N → SU2}
    (hW : W ∉ BadColPlaq d s N q θ) :
    Tloc q W ≤ θ * (4 * d * Fintype.card (BL d s N q)) := by
  have h := sum_touch_le (Bset d s N q)
    (fun x μ ν => if Tch q x μ ν then (if μ < ν then 1 - SU2.halfTr (plaqT W x μ ν) else 0) else 0)
    hθ (fun x μ ν => by
      by_cases hT : Tch q x μ ν
      · simp only [if_pos hT]
        split_ifs
        · exact pdev_le_of_not_bad hW hT
        · exact hθ
      · simp only [if_neg hT]; exact hθ)
    (fun x μ ν hk => by
      have hT : ¬ Tch q x μ ν := fun ⟨k, hk'⟩ => hk k hk'
      simp only [if_neg hT])
  rw [card_Bset] at h
  exact h

/-- Plaquette perturbation: if the block links move by at most `δ`, the local action at most
doubles, up to `16δ²` per touching plaquette. -/
theorem Tloc_mergeV_near {δ : ℝ} (hδ : 0 ≤ δ) (v : Block d N × Fin d → SU2) (q : Block d N)
    (e : EL d s N q → SU2) (a a0 : BL d s N q → SU2) (ha : ∀ c, qd (a c) (a0 c) ≤ δ) :
    Tloc q (mergeV v q a e) ≤
      2 * Tloc q (mergeV v q a0 e) + 16 * δ ^ 2 * (4 * d * Fintype.card (BL d s N q)) := by
  set W := mergeV v q a e with hWdef
  set W0 := mergeV v q a0 e with hW0def
  have hl : ∀ ℓ, qd (W ℓ) (W0 ℓ) ≤ δ := by
    intro ℓ
    by_cases hk : ℓ ∈ Bset d s N q
    · simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [hWdef, hW0def, mergeV_block v q a e ⟨⟨⟨ℓ, hk.1.1⟩, hk.1.2⟩, hk.2⟩,
        mergeV_block v q a0 e ⟨⟨⟨ℓ, hk.1.1⟩, hk.1.2⟩, hk.2⟩]
      exact ha _
    · rw [hWdef, hW0def, mergeV_off v q a a0 e ℓ hk, qd_self]; exact hδ
  have hterm : ∀ x μ ν, (1 - SU2.halfTr (plaqT W x μ ν)) ≤
      2 * (1 - SU2.halfTr (plaqT W0 x μ ν)) + 16 * δ ^ 2 := by
    intro x μ ν
    have hp := MathIR.YM.BalabanStage11.qd_plaqT_le W W0 hl x μ ν
    have htri := qd_triangle (plaqT W x μ ν) (plaqT W0 x μ ν) SU2.one
    have hA := qd_one_sq (plaqT W x μ ν)
    have hB := qd_one_sq (plaqT W0 x μ ν)
    have hA0 := qd_nonneg (plaqT W x μ ν) SU2.one
    have hB0 := qd_nonneg (plaqT W0 x μ ν) SU2.one
    simp only [chord] at hA hB
    simp only [SU2.halfTr]
    have h1 : qd (plaqT W x μ ν) SU2.one ≤ qd (plaqT W0 x μ ν) SU2.one + 4 * δ := by linarith
    have h2 := pow_le_pow_left₀ hA0 h1 2
    nlinarith [sq_nonneg (qd (plaqT W0 x μ ν) SU2.one - 4 * δ)]
  have h := sum_touch_le (Bset d s N q)
    (fun x μ ν => if Tch q x μ ν then (if μ < ν then
      (1 - SU2.halfTr (plaqT W x μ ν)) - 2 * (1 - SU2.halfTr (plaqT W0 x μ ν)) else 0) else 0)
    (M := 16 * δ ^ 2) (by positivity) (fun x μ ν => by
      by_cases hT : Tch q x μ ν
      · simp only [if_pos hT]
        split_ifs
        · linarith [hterm x μ ν]
        · positivity
      · simp only [if_neg hT]; positivity)
    (fun x μ ν hk => by
      have hT : ¬ Tch q x μ ν := fun ⟨k, hk'⟩ => hk k hk'
      simp only [if_neg hT])
  rw [card_Bset] at h
  have hsplit : Tloc q W - 2 * Tloc q W0 =
      ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d, (if Tch q x μ ν then (if μ < ν then
        (1 - SU2.halfTr (plaqT W x μ ν)) - 2 * (1 - SU2.halfTr (plaqT W0 x μ ν)) else 0) else 0) := by
    simp only [Tloc, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun ν _ => ?_
    split_ifs <;> ring
  linarith

/-- Left translation of a block configuration by `a0⁻¹`. -/
noncomputable def shiftInv {q : Block d N} (a0 : BL d s N q → SU2) (a : BL d s N q → SU2) :
    BL d s N q → SU2 := fun c => (a0 c)⁻¹ * a c

theorem measurePreserving_shiftInv {q : Block d N} (a0 : BL d s N q → SU2) :
    MeasurePreserving (shiftInv a0) (prodHaar (BL d s N q)) (prodHaar (BL d s N q)) :=
  measurePreserving_pi (fun _ => su2Haar) (fun _ => su2Haar)
    (fun c => measurePreserving_mul_left (a0 c)⁻¹)

/-- **The Haar ball centred at a block configuration `a0`.** -/
def nearBall {q : Block d N} (a0 : BL d s N q → SU2) (δ : ℝ) : Set (BL d s N q → SU2) :=
  shiftInv a0 ⁻¹' MathIR.YM.BalabanSmallFieldHaarBallVolume.configBall (BL d s N q) δ

theorem measurableSet_nearBall {q : Block d N} (a0 : BL d s N q → SU2) (δ : ℝ) :
    MeasurableSet (nearBall a0 δ) :=
  (measurePreserving_shiftInv a0).measurable
    (MathIR.YM.BalabanSmallFieldHaarBallVolume.measurableSet_configBall _ δ)

theorem mem_nearBall {q : Block d N} (a0 : BL d s N q → SU2) {δ : ℝ} (hδ : 0 ≤ δ)
    (a : BL d s N q → SU2) : a ∈ nearBall a0 δ ↔ ∀ c, qd (a c) (a0 c) ≤ δ := by
  open MathIR.YM.BalabanSmallFieldHaarBallVolume in
  simp only [nearBall, Set.mem_preimage, mem_configBall_iff, mem_su2Ball_iff, su2DistSq_one_eq,
    shiftInv]
  refine forall_congr' fun c => ?_
  have heq : qd ((a0 c)⁻¹ * a c) SU2.one = qd (a c) (a0 c) := by
    rw [← qd_mul_left (a c) (a0 c) (a0 c)⁻¹, BalabanStage4Regularity.mul_def,
      BalabanStage4Regularity.mul_def, inv_mul_cancel, BalabanStage4Regularity.one_def]
  rw [heq]
  exact pow_le_pow_iff_left₀ (qd_nonneg _ _) hδ (by norm_num)

open MathIR.YM.BalabanSmallFieldHaarBallVolume in
theorem prodHaar_nearBall_ge {q : Block d N} (a0 : BL d s N q → SU2) {δ : ℝ} (hδ : 0 < δ) :
    (1 / ((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4)) ^ Fintype.card (BL d s N q) ≤
      (prodHaar (BL d s N q) (nearBall a0 δ)).toReal := by
  rw [nearBall, (measurePreserving_shiftInv a0).measure_preimage
    (measurableSet_configBall _ δ).nullMeasurableSet]
  exact prodHaar_configBall_ge _ hδ

/-- **Local mean bound for the block kernel, ball centred at ANY block configuration `a0`.**
`E_{specKV β v q e}[T_q] ≤ 2 T_q(a0 ∪ e ∪ v) + 16δ²·4d|q| + 4|q| log(⌈4/δ⌉+1)/β`, for every
coarse field `v`, exterior `e`, `δ > 0`.  No smallness of `v` or `e` is assumed: only the local
action at the centre enters.  No condition on `N`. -/
theorem specKV_Tloc_le_near {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    (v : Block d N × Fin d → SU2) (q : Block d N) (e : EL d s N q → SU2)
    (a0 : BL d s N q → SU2) :
    ∫⁻ a, ENNReal.ofReal (Tloc q (mergeV v q a e)) ∂specKV β v q e ≤
      ENNReal.ofReal (2 * Tloc q (mergeV v q a0 e) +
        16 * δ ^ 2 * (4 * d * Fintype.card (BL d s N q)) +
        Fintype.card (BL d s N q) * (4 * Real.log (Nat.ceil (4 / δ) + 1)) / β) := by
  set μ := prodHaar (BL d s N q) with hμ
  set n : ℝ := (Fintype.card (BL d s N q) : ℝ) with hn
  set Mb : ℝ := 2 * Tloc q (mergeV v q a0 e) + 16 * δ ^ 2 * (4 * d * n) with hMb
  set X : ℝ := Nat.ceil (4 / δ) + 1 with hX
  set g : (BL d s N q → SU2) → ℝ := fun a => Tloc q (mergeV v q a e) with hgdef
  have hg : Measurable g := (continuous_Tloc q).measurable.comp (measurable_mergeV_left v q e)
  have h0 : ∀ a, 0 ≤ g a := fun a => Tloc_nonneg q _
  have hM : ∀ a, g a ≤ wdMax d s N := fun a => Tloc_le_wdMax q _
  set Z := ∫ a, Real.exp (-(β * g a)) ∂μ with hZdef
  set I := ∫ a, Real.exp (-(β * g a)) * g a ∂μ with hIdef
  have hum : Measurable fun a => Real.exp (-(β * g a)) := Real.measurable_exp.comp (hg.const_mul β).neg
  have hui : Integrable (fun a => Real.exp (-(β * g a))) μ :=
    Integrable.of_bound hum.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [h0 a]))
  have hugi : Integrable (fun a => Real.exp (-(β * g a)) * g a) μ :=
    Integrable.of_bound (hum.mul hg).aestronglyMeasurable (wdMax d s N)
      (Filter.Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (h0 a))]
        have : Real.exp (-(β * g a)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [h0 a])
        nlinarith [h0 a, hM a, Real.exp_pos (-(β * g a))])
  -- lower bound on the block normaliser from the small-field ball
  have hX1 : (1 : ℝ) ≤ X := by
    have : (0 : ℝ) ≤ Nat.ceil (4 / δ) := Nat.cast_nonneg _
    rw [hX]; linarith
  have hball := prodHaar_nearBall_ge a0 hδ
  have hmeas := measurableSet_nearBall a0 δ
  have hpt : ∀ a, (nearBall a0 δ).indicator (fun _ => Real.exp (-(β * Mb))) a ≤
      Real.exp (-(β * g a)) := by
    intro a
    by_cases ha : a ∈ nearBall a0 δ
    · rw [Set.indicator_of_mem ha]
      refine Real.exp_le_exp.mpr ?_
      have hlink := (mem_nearBall a0 hδ.le a).mp ha
      have := Tloc_mergeV_near hδ.le v q e a a0 hlink
      have : g a ≤ Mb := this
      nlinarith
    · rw [Set.indicator_of_notMem ha]; exact (Real.exp_pos _).le
  have hZge : Real.exp (-(β * Mb)) * (1 / X ^ 4) ^ Fintype.card (BL d s N q) ≤ Z := by
    have h1 := integral_mono ((integrable_const _).indicator hmeas) hui hpt
    rw [integral_indicator_const _ hmeas, smul_eq_mul, measureReal_def] at h1
    have h2 := mul_le_mul_of_nonneg_left hball (Real.exp_pos (-(β * Mb))).le
    rw [hX]
    nlinarith [Real.exp_pos (-(β * Mb))]
  have hbv : 0 < (1 / X ^ 4) ^ Fintype.card (BL d s N q) := by positivity
  have hZpos : 0 < Z := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hbv) hZge
  -- Gibbs
  have hgi := gibbs_ineq μ hg h0 hM hβ.le
  have hIZ : Z⁻¹ * I ≤ -Real.log Z / β := by
    rw [le_div_iff₀ hβ]
    have : Z⁻¹ * I * β = Z⁻¹ * (β * I) := by ring
    rw [this]
    have h2 : Z⁻¹ * (β * I) ≤ Z⁻¹ * (-(Z * Real.log Z)) :=
      mul_le_mul_of_nonneg_left hgi (inv_pos.mpr hZpos).le
    have h3 : Z⁻¹ * (-(Z * Real.log Z)) = -Real.log Z := by field_simp
    linarith
  have hlogZ : -Real.log Z ≤ β * Mb + n * (4 * Real.log X) := by
    have h1 := Real.log_le_log (mul_pos (Real.exp_pos _) hbv) hZge
    rw [Real.log_mul (Real.exp_pos _).ne' hbv.ne', Real.log_exp, Real.log_pow, one_div,
      Real.log_inv, Real.log_pow] at h1
    rw [hn]; push_cast at h1 ⊢; linarith
  have hfinal : Z⁻¹ * I ≤ Mb + n * (4 * Real.log X) / β := by
    have : -Real.log Z / β ≤ (β * Mb + n * (4 * Real.log X)) / β :=
      div_le_div_of_nonneg_right hlogZ hβ.le
    rw [add_div, mul_div_cancel_left₀ _ hβ.ne'] at this
    linarith
  -- the lintegral is `I / Z`
  have hZl : ∫⁻ a, ENNReal.ofReal (Real.exp (-(β * g a))) ∂μ = ENNReal.ofReal Z := by
    rw [hZdef, ofReal_integral_eq_lintegral_ofReal hui
      (Filter.Eventually.of_forall fun a => (Real.exp_pos _).le)]
  have hIl : ∫⁻ a, ENNReal.ofReal (Real.exp (-(β * g a))) * ENNReal.ofReal (g a) ∂μ =
      ENNReal.ofReal I := by
    rw [hIdef, ofReal_integral_eq_lintegral_ofReal hugi
      (Filter.Eventually.of_forall fun a => mul_nonneg (Real.exp_pos _).le (h0 a))]
    refine lintegral_congr fun a => ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hgm' : Measurable fun a => ENNReal.ofReal (Real.exp (-(β * g a))) :=
    ENNReal.measurable_ofReal.comp hum
  have hgl : Measurable fun a => ENNReal.ofReal (g a) := ENNReal.measurable_ofReal.comp hg
  rw [specKV_eq_Tloc, lintegral_smul_measure]
  show (∫⁻ a, ENNReal.ofReal (Real.exp (-(β * g a))) ∂μ)⁻¹ •
    ∫⁻ a, ENNReal.ofReal (g a) ∂μ.withDensity (fun a => ENNReal.ofReal (Real.exp (-(β * g a)))) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul _ hgm' hgl, smul_eq_mul]
  show (∫⁻ a, ENNReal.ofReal (Real.exp (-(β * g a))) ∂μ)⁻¹ *
    ∫⁻ a, ENNReal.ofReal (Real.exp (-(β * g a))) * ENNReal.ofReal (g a) ∂μ ≤ _
  rw [hZl, hIl, ← ENNReal.ofReal_inv_of_pos hZpos, ← ENNReal.ofReal_mul (inv_pos.mpr hZpos).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hMb] at hfinal
  rw [hX] at hfinal
  convert hfinal using 2

/-- **The explicit plaquette-level local constant**:
`locBoundP d s β θ = 2·locBound d s β 0 + 8 d² s^d θ
  = 2(64 d² s^d + 4 d s^d log(6√β))/β + 8 d² s^d θ`. -/
noncomputable def locBoundP (d s : ℕ) (β θ : ℝ) : ℝ :=
  2 * locBound d s β 0 + 8 * (d : ℝ) ^ 2 * (s : ℝ) ^ d * θ

omit [NeZero s] in
theorem locBound_zero_nonneg {β : ℝ} (hβ : 1 ≤ β) : 0 ≤ locBound d s β 0 := by
  have hβ0 : 0 < β := by linarith
  have hsq1 : 1 ≤ Real.sqrt β := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hβ
  have hlog : 0 ≤ Real.log (6 * Real.sqrt β) := Real.log_nonneg (by linarith)
  unfold locBound; positivity

omit [NeZero s] in
theorem locBoundP_nonneg {β θ : ℝ} (hβ : 1 ≤ β) (hθ : 0 ≤ θ) : 0 ≤ locBoundP d s β θ := by
  have := locBound_zero_nonneg (d := d) (s := s) hβ
  unfold locBoundP; positivity

/-- **Conditional form, centred at any block configuration.**  For every coarse field `v`,
exterior `e`, block configuration `a0`, and plaquette touching `q`:
`E_{specKV β v q e}[pdev_p] ≤ 2 T_q(a0 ∪ e ∪ v) + 2·locBound d s β 0`. -/
theorem specKV_pdev_le_near {β : ℝ} (hβ : 1 ≤ β) (v : Block d N × Fin d → SU2) (q : Block d N)
    (e : EL d s N q → SU2) (a0 : BL d s N q → SU2) {x : Site d s N} {μ ν : Fin d}
    (hT : Tch q x μ ν) :
    ∫⁻ a, ENNReal.ofReal (pdev (mergeV v q a e) x μ ν) ∂specKV β v q e ≤
      ENNReal.ofReal (2 * Tloc q (mergeV v q a0 e) + 2 * locBound d s β 0) := by
  have hβ0 : 0 < β := by linarith
  have hδ : 0 < 1 / Real.sqrt β := one_div_pos.mpr (Real.sqrt_pos.mpr hβ0)
  refine le_trans (lintegral_mono fun a => ENNReal.ofReal_le_ofReal
    (halfTr_le_Tloc q (mergeV v q a e) x μ ν hT)) ?_
  refine le_trans (specKV_Tloc_le_near hβ0 hδ v q e a0) (ENNReal.ofReal_le_ofReal ?_)
  have hlb := locBound_ge (d := d) (s := s) (N := N) (ρ := 0) hβ q
  rw [add_zero] at hlb
  set n : ℝ := (Fintype.card (BL d s N q) : ℝ)
  set X : ℝ := Nat.ceil (4 / (1 / Real.sqrt β)) + 1
  have hX1 : 1 ≤ X := by
    have : (0 : ℝ) ≤ Nat.ceil (4 / (1 / Real.sqrt β)) := Nat.cast_nonneg _
    show 1 ≤ (Nat.ceil (4 / (1 / Real.sqrt β)) : ℝ) + 1; linarith
  have hE : 0 ≤ n * (4 * Real.log X) / β := by
    have := Real.log_nonneg hX1; positivity
  have hA : 0 ≤ 8 * (1 / Real.sqrt β) ^ 2 * (4 * d * n) := by positivity
  nlinarith

/-- `condLaw5 β v` lives on configurations rebuilt from their own block and exterior. -/
theorem lintegral_condLaw5_mergeV_self (β : ℝ) (v : Block d N × Fin d → SU2) (q : Block d N)
    (F : (Link d s N → SU2) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ W, F (mergeV v q (blkOf q W) (extOf q W)) ∂condLaw5 β v = ∫⁻ W, F W ∂condLaw5 β v := by
  have hp1 : Measurable fun W : Link d s N → SU2 => blkOf q W := measurable_blkOf q
  have hp2 : Measurable fun W : Link d s N → SU2 => extOf q W := measurable_extOf q
  have hp : Measurable fun W : Link d s N → SU2 => (blkOf q W, extOf q W) := hp1.prodMk hp2
  have hmv : Measurable fun W : Link d s N → SU2 => mergeV v q (blkOf q W) (extOf q W) :=
    Measurable.comp (g := fun z : (BL d s N q → SU2) × (EL d s N q → SU2) => mergeV v q z.1 z.2)
      (f := fun W : Link d s N → SU2 => (blkOf q W, extOf q W)) (measurable_mergeV v q) hp
  have hm : Measurable fun W : Link d s N → SU2 => F (mergeV v q (blkOf q W) (extOf q W)) :=
    hF.comp hmv
  have key : ∀ b : FL d s N → SU2,
      mergeV v q (blkOf q (setAx v (freeCfg b))) (extOf q (setAx v (freeCfg b))) =
        setAx v (freeCfg b) := by
    intro b
    have hb : blkOf q (setAx v (freeCfg b)) = ((eSplitB q) b).1 := by
      funext c
      simp only [blkOf]
      rw [setAx_of_not _ _ c.1.2]
      simp only [eSplitB, MeasurableEquiv.piEquivPiSubtypeProd_apply]
      exact freeCfg_free b ⟨c.1.1.2, c.1.2⟩
    have he : extOf q (setAx v (freeCfg b)) = ((eSplitB q) b).2 := by
      rw [extOf_setAx]; funext c
      simp only [extOf, eSplitB, MeasurableEquiv.piEquivPiSubtypeProd_apply]
      exact freeCfg_free b ⟨c.1.1.2, c.1.2⟩
    have hmerge : mergeV v q ((eSplitB q) b).1 ((eSplitB q) b).2 = setAx v (freeCfg b) := by
      simp only [mergeV, merge, Prod.mk.eta, MeasurableEquiv.symm_apply_apply]
    rw [hb, he, hmerge]
  rw [lintegral_condLaw5_FL_v β v _ hm, lintegral_condLaw5_FL_v β v F hF]
  simp only [key]

/-- **DOMINATED (kept as a record).**  Gibbs/centred-ball form of the per-`v` bound:
`E_{condLaw5 β v}[pdev_p] ≤ locBoundP d s β θ + 2·P_v(BadColPlaq q θ)`.  Since
`locBoundP θ ≥ θ`, it is strictly weaker than `lintegral_pdev_le_bad_trivial` (which needs no
Gibbs inequality, ball or DLR): the event `BadColPlaq` contains the observable.  The argument is
non-circular but uninformative; the centred-ball lemmas it uses are retained for future events
that are measurable in the exterior. -/
theorem lintegral_pdev_le_bad {β θ : ℝ} (hβ : 1 ≤ β) (hθ : 0 ≤ θ) (v : Block d N × Fin d → SU2)
    (q : Block d N) {x : Site d s N} {μ ν : Fin d} (hT : Tch q x μ ν) :
    ∫⁻ W, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 β v ≤
      ENNReal.ofReal (locBoundP d s β θ) + 2 * condLaw5 β v (BadColPlaq d s N q θ) := by
  set B := BadColPlaq d s N q θ with hBdef
  have hBm : MeasurableSet B := measurableSet_badColPlaq q θ
  set Φ : (Link d s N → SU2) → ℝ≥0∞ := fun W =>
    Bᶜ.indicator (fun _ => ENNReal.ofReal (locBoundP d s β θ)) W +
      B.indicator (fun _ => (2 : ℝ≥0∞)) W with hΦ
  have hΦm : Measurable Φ :=
    (measurable_const.indicator hBm.compl).add (measurable_const.indicator hBm)
  have hpF : Measurable fun W : Link d s N → SU2 => ENNReal.ofReal (pdev W x μ ν) :=
    ENNReal.measurable_ofReal.comp (continuous_pdev x μ ν).measurable
  rw [condLaw5_DLR_v β v q _ hpF]
  have hpt : ∀ W : Link d s N → SU2,
      ∫⁻ a, ENNReal.ofReal (pdev (mergeV v q a (extOf q W)) x μ ν) ∂specKV β v q (extOf q W) ≤
        Φ (mergeV v q (blkOf q W) (extOf q W)) := by
    intro W
    set W' := mergeV v q (blkOf q W) (extOf q W)
    by_cases hW : W' ∈ B
    · rw [hΦ]
      simp only [Set.indicator_of_mem hW, Set.indicator_of_notMem (show W' ∉ Bᶜ from fun h => h hW),
        zero_add]
      calc _ ≤ ∫⁻ _a, (2 : ℝ≥0∞) ∂specKV β v q (extOf q W) := lintegral_mono fun a => by
            calc ENNReal.ofReal (pdev (mergeV v q a (extOf q W)) x μ ν) ≤ ENNReal.ofReal 2 :=
                  ENNReal.ofReal_le_ofReal (pdev_le_two _ x μ ν)
              _ = 2 := by simp
        _ = 2 := by rw [lintegral_const, measure_univ, mul_one]
    · rw [hΦ]
      simp only [Set.indicator_of_notMem hW, Set.indicator_of_mem (show W' ∈ Bᶜ from hW),
        add_zero]
      refine (specKV_pdev_le_near hβ v q (extOf q W) (blkOf q W) hT).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have h1 := Tloc_le_of_not_bad hθ hW
      have hn := card_BL_le (d := d) (s := s) (N := N) q
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have h2 : θ * (4 * d * Fintype.card (BL d s N q)) ≤ θ * (4 * d * (d * (s : ℝ) ^ d)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (by positivity)) hθ
      unfold locBoundP
      nlinarith
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_condLaw5_mergeV_self β v q Φ hΦm, hΦ,
    lintegral_add_left (measurable_const.indicator hBm.compl),
    lintegral_indicator_const hBm.compl, lintegral_indicator_const hBm]
  gcongr
  calc ENNReal.ofReal (locBoundP d s β θ) * condLaw5 β v Bᶜ ≤
        ENNReal.ofReal (locBoundP d s β θ) * 1 := by gcongr; exact prob_le_one
    _ = _ := mul_one _

/-! ## Part C. Benchmark form, and composition with the typical-collar Markov bound -/

omit [NeZero s] in
theorem meanDevBound_pos (hs : 1 ≤ s) (hd : 1 ≤ d) {β : ℝ} (hβ : 1 ≤ β) :
    0 < meanDevBound d s β := by
  have hβ0 : 0 < β := by linarith
  have hsq : 1 ≤ Real.sqrt β := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hβ
  have hlog : 0 ≤ Real.log (6 * Real.sqrt β) := Real.log_nonneg (by linarith)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold meanDevBound; positivity

/-- **BENCHMARK (dispatcher's form).**  For every `δ' > 0`, `β ≥ 1`, torus size `N`, plaquette:
`ν_β(E_v[pdev_p] ≤ meanDevBound d s β / δ') ≥ 1 − δ'`.  No good event, no regularity. -/
theorem typical_condPdev_benchmark (hs : 1 ≤ s) (hd : 1 ≤ d) {β δ' : ℝ} (hβ : 1 ≤ β)
    (hδ : 0 < δ') (x : Site d s N) (μ ν : Fin d) :
    1 - δ' ≤ ((wilsonGibbs (d := d) (s := s) (N := N) β).map coarseV
      {v | condPdev β x μ ν v ≤ ENNReal.ofReal (meanDevBound d s β / δ')}).toReal := by
  have hm := meanDevBound_pos (d := d) (s := s) hs hd hβ
  have h := typical_condPdev_prob (N := N) hβ (div_pos hm hδ) x μ ν
  rwa [div_div_cancel₀ hm.ne'] at h

/-- **DOMINATED (kept as a record).**  Typical form of the dominated per-`v` bound; superseded by
`typical_local_plaq_trivial` (bound `plaqThr β p + 2δ ≤ locBoundP(plaqThr β p) + 2δ`). -/
theorem typical_local_plaq_composed (hs : 2 ≤ s) (hd : 2 ≤ d) {β p δ : ℝ} (hβ : 1 ≤ β)
    (hp : 0 < p) (hδ : 0 < δ) (q : Block d N) {x : Site d s N} {μ ν : Fin d}
    (hT : Tch q x μ ν) :
    1 - etaCol d s β p / δ ≤ ((wilsonGibbs (d := d) (s := s) (N := N) β).map coarseV
      {v | condPdev β x μ ν v ≤
        ENNReal.ofReal (locBoundP d s β (plaqThr d s β p) + 2 * δ)}).toReal := by
  have hθ : 0 ≤ plaqThr d s β p := (plaqThr_pos hs hd (by linarith) hp).le
  refine (typical_coarseV_collar_plaq_prob hs hd hβ hp hδ q).trans
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun v hv => ?_))
  simp only [Set.mem_setOf_eq] at hv ⊢
  have hb : condLaw5 β v (BadColPlaq d s N q (plaqThr d s β p)) ≤ ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]; exact ENNReal.ofReal_le_ofReal hv
  refine (lintegral_pdev_le_bad hβ hθ v q hT).trans ?_
  rw [ENNReal.ofReal_add (locBoundP_nonneg hβ hθ) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  gcongr

/-- **TYPICAL FORM (trivial bound ∘ peierls' typical collar Markov bound).**  For `s, d ≥ 2`,
`β ≥ 1`, `p > 0`, `δ > 0`, every `N`, block `q` and plaquette touching `q`:
`ν_β(E_v[pdev_p] ≤ plaqThr d s β p + 2δ) ≥ 1 − etaCol d s β p / δ`. -/
theorem typical_local_plaq_trivial (hs : 2 ≤ s) (hd : 2 ≤ d) {β p δ : ℝ} (hβ : 1 ≤ β)
    (hp : 0 < p) (hδ : 0 < δ) (q : Block d N) {x : Site d s N} {μ ν : Fin d}
    (hT : Tch q x μ ν) :
    1 - etaCol d s β p / δ ≤ ((wilsonGibbs (d := d) (s := s) (N := N) β).map coarseV
      {v | condPdev β x μ ν v ≤ ENNReal.ofReal (plaqThr d s β p + 2 * δ)}).toReal := by
  have hθ : 0 ≤ plaqThr d s β p := (plaqThr_pos hs hd (by linarith) hp).le
  refine (typical_coarseV_collar_plaq_prob hs hd hβ hp hδ q).trans
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun v hv => ?_))
  simp only [Set.mem_setOf_eq] at hv ⊢
  have hb : condLaw5 β v (BadColPlaq d s N q (plaqThr d s β p)) ≤ ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]; exact ENNReal.ofReal_le_ofReal hv
  refine (lintegral_pdev_le_bad_trivial β (plaqThr d s β p) v q hT).trans ?_
  rw [ENNReal.ofReal_add hθ (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  gcongr

/-! ## Part D. Schedules -/

omit [NeZero s] in
theorem meanDevBound_eq {β : ℝ} (hβ : 0 < β) :
    meanDevBound d s β = (8 * (s : ℝ) ^ d * d ^ 2 + 4 * d * (s : ℝ) ^ d * Real.log 6) * β⁻¹ +
      2 * d * (s : ℝ) ^ d * (Real.log β / β) := by
  unfold meanDevBound
  rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hβ).ne', Real.log_sqrt hβ.le]
  field_simp; ring

omit [NeZero s] in
theorem tendsto_meanDevBound : Tendsto (meanDevBound d s) atTop (𝓝 0) := by
  have h1 : Tendsto (fun β : ℝ => β⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h2 : Tendsto (fun β : ℝ => Real.log β / β) atTop (𝓝 0) := by
    have := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    simpa only [Real.rpow_one] using this
  have h := (h1.const_mul (8 * (s : ℝ) ^ d * d ^ 2 + 4 * d * (s : ℝ) ^ d * Real.log 6)).add
    (h2.const_mul (2 * d * (s : ℝ) ^ d))
  rw [mul_zero, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  exact (meanDevBound_eq hβ).symm

omit [NeZero s] in
theorem tendsto_locBound_zero : Tendsto (fun β => locBound d s β 0) atTop (𝓝 0) := by
  have h := (tendsto_meanDevBound (d := d) (s := s)).add
    ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (56 * (d : ℝ) ^ 2 * (s : ℝ) ^ d))
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  unfold locBound meanDevBound
  field_simp; ring

omit [NeZero s] in
theorem tendsto_plaqThr_sched : Tendsto (fun β : ℝ => plaqThr d s β (β ^ (1 / 8 : ℝ))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).const_mul
    ((s : ℝ) ^ 2 / (8 * (regConst d s : ℝ) ^ 2))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  have hp2 : (β ^ (1 / 8 : ℝ)) ^ 2 = β ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le]; norm_num
  have hq : β ^ (-(3 / 4 : ℝ)) = β ^ (1 / 4 : ℝ) / β := by
    rw [show (-(3 / 4 : ℝ)) = 1 / 4 - 1 by norm_num, Real.rpow_sub hβ, Real.rpow_one]
  unfold plaqThr
  rw [hq, div_pow, div_pow, mul_pow, mul_pow, hp2, Real.sq_sqrt hβ.le]
  field_simp; ring

theorem tendsto_locBoundP_sched (hs : 2 ≤ s) (hd : 2 ≤ d) :
    Tendsto (fun β : ℝ => locBoundP d s β (plaqThr d s β (β ^ (1 / 8 : ℝ))) +
      2 * Real.sqrt (etaCol d s β (β ^ (1 / 8 : ℝ)))) atTop (𝓝 0) := by
  have h := (((tendsto_locBound_zero (d := d) (s := s)).const_mul 2).add
    ((tendsto_plaqThr_sched (d := d) (s := s)).const_mul (8 * (d : ℝ) ^ 2 * (s : ℝ) ^ d))).add
    (((tendsto_etaCol hs hd).sqrt).const_mul 2)
  simp only [mul_zero, add_zero, Real.sqrt_zero] at h
  exact h

theorem tendsto_trivial_sched (hs : 2 ≤ s) (hd : 2 ≤ d) :
    Tendsto (fun β : ℝ => plaqThr d s β (β ^ (1 / 8 : ℝ)) +
      2 * Real.sqrt (etaCol d s β (β ^ (1 / 8 : ℝ)))) atTop (𝓝 0) := by
  have h := (tendsto_plaqThr_sched (d := d) (s := s)).add
    (((tendsto_etaCol hs hd).sqrt).const_mul 2)
  simp only [mul_zero, add_zero, Real.sqrt_zero] at h
  exact h

/-! ## Part E. Headline -/

/-- **STAGE 13 HEADLINE: unconditional local plaquette bound for typical coarse fields.**
Quantifier order: for each prescribed `L`, block `q` (and plaquette), high probability over the
coarse field `v ∼ ν_β = (wilsonGibbs β).map coarseV`.  Every rate is an explicit closed form
in `(d, s, β)` and does not depend on `L`.
1. exact disintegration `∫ E_v[pdev_p] dν_β = E_{wilsonGibbs β}[pdev_p]`;
2. DIRECT, all collar plaquettes of `q` simultaneously, `t = √meanDevBound`:
   `ν_β(∀ i, E_v[pdev_{p_i}] ≤ √m(β)) ≥ 1 − collarCard·√m(β)`; every touching plaquette is a
   collar plaquette;
3. TRIVIAL per-`v` bound (the event contains the observable):
   `E_v[pdev_p] ≤ θ + 2 P_v(BadColPlaq θ)`;
4. TYPICAL form via peierls' collar Markov bound:
   `ν_β(E_v[pdev_p] ≤ plaqThr β p + 2δ) ≥ 1 − etaCol β p/δ`;
5. all rates → 0: `collarCard·√m(β)`, and along the composed schedule `p = β^{1/8}`,
   `δ = √etaCol` (failure probability `etaCol/δ = √etaCol`), both the bound and `√etaCol`. -/
theorem stage13_typical_local (hs : 2 ≤ s) (hd : 2 ≤ d) :
    (∀ (L : ℕ) [NeZero L] (β : ℝ) (x : Site d s L) (μ ν : Fin d),
      ∫⁻ v, condPdev β x μ ν v ∂((wilsonGibbs (d := d) (s := s) (N := L) β).map coarseV) =
        ∫⁻ U, ENNReal.ofReal (pdev U x μ ν) ∂wilsonGibbs (d := d) (s := s) (N := L) β) ∧
    (∀ (L : ℕ) [NeZero L] {β : ℝ}, 1 ≤ β → ∀ q : Block d L,
      1 - collarCard d s * Real.sqrt (meanDevBound d s β) ≤
        ((wilsonGibbs (d := d) (s := s) (N := L) β).map coarseV
          {v | ∀ i : CIdx d s, condPdev β (siteI q i) i.2.2.2.2.1 i.2.2.2.2.2 v ≤
            ENNReal.ofReal (Real.sqrt (meanDevBound d s β))}).toReal) ∧
    (∀ (L : ℕ) [NeZero L] (q : Block d L) (x : Site d s L) (μ ν : Fin d), Tch q x μ ν →
      ∃ i : CIdx d s, siteI q i = x ∧ i.2.2.2.2.1 = μ ∧ i.2.2.2.2.2 = ν) ∧
    (∀ (L : ℕ) [NeZero L] (β θ : ℝ) (v : Block d L × Fin d → SU2)
      (q : Block d L) (x : Site d s L) (μ ν : Fin d), Tch q x μ ν →
        ∫⁻ W, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 β v ≤
          ENNReal.ofReal θ + 2 * condLaw5 β v (BadColPlaq d s L q θ)) ∧
    (∀ (L : ℕ) [NeZero L] {β p δ : ℝ}, 1 ≤ β → 0 < p → 0 < δ → ∀ (q : Block d L)
      (x : Site d s L) (μ ν : Fin d), Tch q x μ ν →
        1 - etaCol d s β p / δ ≤ ((wilsonGibbs (d := d) (s := s) (N := L) β).map coarseV
          {v | condPdev β x μ ν v ≤ ENNReal.ofReal (plaqThr d s β p + 2 * δ)}).toReal) ∧
    Tendsto (fun β => collarCard d s * Real.sqrt (meanDevBound d s β)) atTop (𝓝 0) ∧
    Tendsto (fun β : ℝ => plaqThr d s β (β ^ (1 / 8 : ℝ)) +
      2 * Real.sqrt (etaCol d s β (β ^ (1 / 8 : ℝ)))) atTop (𝓝 0) ∧
    Tendsto (fun β : ℝ => Real.sqrt (etaCol d s β (β ^ (1 / 8 : ℝ)))) atTop (𝓝 0) := by
  have hs1 : 1 ≤ s := by omega
  have hd1 : 1 ≤ d := by omega
  refine ⟨fun L _ β x μ ν => lintegral_coarse_condPdev β x μ ν, ?_,
    fun L _ q x μ ν hT => tch_mem_collar hT,
    fun L _ β θ v q x μ ν hT => lintegral_pdev_le_bad_trivial β θ v q hT,
    fun L _ β p δ hβ hp hδ q x μ ν hT => typical_local_plaq_trivial hs hd hβ hp hδ q hT,
    ?_, tendsto_trivial_sched hs hd, ?_⟩
  · intro L _ β hβ q
    have hm := meanDevBound_pos (d := d) (s := s) hs1 hd1 hβ
    have hsq := Real.sqrt_pos.mpr hm
    have h := typical_condPdev_collar_prob (s := s) (N := L) hβ hsq q
    have e : meanDevBound d s β / Real.sqrt (meanDevBound d s β) = Real.sqrt (meanDevBound d s β) := by
      rw [div_eq_iff hsq.ne', Real.mul_self_sqrt hm.le]
    rwa [e] at h
  · have h := (tendsto_meanDevBound (d := d) (s := s)).sqrt.const_mul (collarCard d s : ℝ)
    simpa only [Real.sqrt_zero, mul_zero] using h
  · simpa only [Real.sqrt_zero] using (tendsto_etaCol hs hd).sqrt

end MathIR.YM.BalabanStage13

#print axioms MathIR.YM.BalabanStage13.measurable_condPdev
#print axioms MathIR.YM.BalabanStage13.condPdev_le_two
#print axioms MathIR.YM.BalabanStage13.lintegral_coarse_condPdev
#print axioms MathIR.YM.BalabanStage13.typical_condPdev_prob
#print axioms MathIR.YM.BalabanStage13.typical_condPdev_collar_prob
#print axioms MathIR.YM.BalabanStage13.tch_mem_collar
#print axioms MathIR.YM.BalabanStage13.pdev_le_of_not_bad
#print axioms MathIR.YM.BalabanStage13.lintegral_pdev_le_bad_trivial
#print axioms MathIR.YM.BalabanStage13.Tloc_le_of_not_bad
#print axioms MathIR.YM.BalabanStage13.Tloc_mergeV_near
#print axioms MathIR.YM.BalabanStage13.measurePreserving_shiftInv
#print axioms MathIR.YM.BalabanStage13.measurableSet_nearBall
#print axioms MathIR.YM.BalabanStage13.mem_nearBall
#print axioms MathIR.YM.BalabanStage13.prodHaar_nearBall_ge
#print axioms MathIR.YM.BalabanStage13.specKV_Tloc_le_near
#print axioms MathIR.YM.BalabanStage13.locBound_zero_nonneg
#print axioms MathIR.YM.BalabanStage13.locBoundP_nonneg
#print axioms MathIR.YM.BalabanStage13.specKV_pdev_le_near
#print axioms MathIR.YM.BalabanStage13.lintegral_condLaw5_mergeV_self
#print axioms MathIR.YM.BalabanStage13.lintegral_pdev_le_bad
#print axioms MathIR.YM.BalabanStage13.meanDevBound_pos
#print axioms MathIR.YM.BalabanStage13.typical_condPdev_benchmark
#print axioms MathIR.YM.BalabanStage13.typical_local_plaq_composed
#print axioms MathIR.YM.BalabanStage13.typical_local_plaq_trivial
#print axioms MathIR.YM.BalabanStage13.meanDevBound_eq
#print axioms MathIR.YM.BalabanStage13.tendsto_meanDevBound
#print axioms MathIR.YM.BalabanStage13.tendsto_locBound_zero
#print axioms MathIR.YM.BalabanStage13.tendsto_plaqThr_sched
#print axioms MathIR.YM.BalabanStage13.tendsto_locBoundP_sched
#print axioms MathIR.YM.BalabanStage13.tendsto_trivial_sched
#print axioms MathIR.YM.BalabanStage13.stage13_typical_local
