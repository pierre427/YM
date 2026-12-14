/-
  MathIR/YM/BalabanTypicalCoarseFieldCollarMarkovBridge.lean
  ----------------------------------------------------------
  Route (iii) Fixed-Block Typical-Coarse-Field Collar Plaquette Markov Bound
  (`leanprover/lean4:v4.32.0`, targeted imports via `BalabanStage10Collar`,
  zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero warnings,
  standard axioms `[propext, Classical.choice, Quot.sound]` only).

  Constructive Yang–Mills Progress (Category C — `seq 3696` / `seq 3693`):
  For each prescribed torus size `L ≥ 1` and prescribed block `q : Block d L`, proves
  an `L`-uniform Markov bound showing that under the coarse-field marginal
  `coarseLaw β := (wilsonGibbs β).map coarseV` of the ordinary 4D `SU(2)` Wilson
  Gibbs measure, with high probability over `v`, the exact Stage 5 conditional law
  `condLaw5 β v` puts high probability on the gauge-invariant collar-plaquette
  small-field event `(BadColPlaq d s L q (plaqThr d s β p))ᶜ`:
  1. **Section 1 — Block-Shift Invariance & `Zlow` Lower Bound for `wilsonGibbs β`:**
     - `lintegral_wilsonGibbs_shW`: exact invariance of `wilsonGibbs β` under every
       block translation `shW b`.
     - `wilsonZ_eq_fixedZ`, `wilsonZ_ge`, `Zlow_le_wilsonZ`: Stage 6's `Zlow d s N β`
       bounds the ordinary Wilson partition function `∫⁻ U, boltz β U ∂prodHaar (Link d s N)`
       from below via `fixedHaar` (`comb` on `NT d s N`).
     - `lintegral_wilsonGibbs_wilsonDev_le`, `lintegral_wilsonGibbs_pdev_orbit`,
       `lintegral_wilsonGibbs_pdev_le`: Gibbs' inequality + `N^d` block-translation
       averaging give `E_{wilsonGibbs β}[pdev U x μ ν] ≤ meanDevBound d s β`
       uniformly in `N`, `x`, `μ`, `ν` for all `β ≥ 1`.
  2. **Section 2 — Gauge-Invariant Collar-Plaquette Event & Stage 5 Disintegration:**
     - `BadColPlaq d s N q θ`: finite union over `i : CIdx d s` of
       `{W | θ < pdev W (siteI q i) i.2.2.2.2.1 i.2.2.2.2.2}`.
     - `measurableSet_badColPlaq`, `pdev_gaugeT`, `badColPlaq_gaugeT`: exact
       measurability and fine-gauge invariance.
     - `wilsonGibbs_badColPlaq_le`: `(wilsonGibbs β (BadColPlaq d s N q (plaqThr d s β p))).toReal ≤ etaCol d s β p`
       uniformly in `N` and `q` for `β ≥ 1`, `p > 0`.
     - `wilsonGibbs_badColPlaq_eq_lintegral_condLaw5`: exact disintegration via
       Stage 5's `wilsonGibbs_condExp_gaugeInv` matching `wilsonGibbs β (BadColPlaq ...)`
       to `∫⁻ v, condLaw5 β v (BadColPlaq ...) ∂((wilsonGibbs β).map coarseV)`.
  3. **Section 3 — Fixed-`q`, Typical-Coarse-Field Markov Theorems:**
     - `typical_coarseV_collar_plaq_prob`: for all `β ≥ 1`, `p > 0`, `δ > 0`, `N`, `q`:
       `1 - etaCol d s β p / δ ≤ ((wilsonGibbs β).map coarseV {v | (condLaw5 β v (BadColPlaq ...)).toReal ≤ δ}).toReal`.
     - `typical_coarseV_collar_plaq_uniform`: explicit quantifier order
       `∀ δ > 0, ∀ ε > 0, ∀ᶠ β in atTop, ∀ (L : ℕ) [NeZero L] (q : Block d L), 1 - ε ≤ ...`.
     - `typical_coarseV_collar_plaq_coupled_uniform`: coupled `δ(β) = √(etaCol d s β (β^(1/8))) → 0`,
       giving both conditional failure `≤ δ(β)` and `coarseV`-probability `≥ 1 - δ(β)`
       simultaneously with a single `L`-free `β`-threshold.

  classification: derived_lemma. Classical.
  scope: "exploratory_research". verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - **Quantifier order:** For each *prescribed* `L` and *prescribed* block `q`, high
    `(wilsonGibbs β).map coarseV`-probability over `v` of a good `condLaw5 β v`
    conditional probability on `(BadColPlaq)ᶜ`. It does NOT give simultaneous control
    over all `q ∈ Block d L` for a single `v` (union bound over `L^d` blocks breaks
    `L`-uniformity), nor a bound for a *prescribed deterministic* non-constant curved `v`.
  - **Plaquette event only, not curved-`v` link regularity:** Controls the gauge-invariant
    collar-plaquette event `(BadColPlaq d s L q θ)ᶜ`; converting this to link bounds `GCol`
    when `v ≠ 1` (relative to `v|_{C(q)}`) is separate.
  - **Single scale, no RG step or continuum mass gap:** Does not establish multiscale
    blocking, UV stability, or a 4D continuum Yang–Mills mass gap, and does not verify
    `src/mlx2/` runtime code (`scope: "mlx2_runtime"` is separate).
-/

import MathIR.YM.BalabanStage10Collar

set_option maxHeartbeats 1000000
set_option autoImplicit false

open scoped BigOperators ENNReal
open Finset Filter Topology
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BalabanTypicalCoarseFieldCollarMarkov

open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage6
open MathIR.YM.BalabanStage7
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage9
open MathIR.YM.BalabanStage10
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-! ## Section 1. Block-Shift Invariance & `Zlow` Lower Bound for `wilsonGibbs β` -/

theorem measurePreserving_shW (b : Block d N) :
    MeasurePreserving (shW (d := d) (s := s) (N := N) b)
      (prodHaar (Link d s N)) (prodHaar (Link d s N)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Link d s N => SU2) (shL b).symm)
      (prodHaar (Link d s N)) (prodHaar (Link d s N)) :=
    measurePreserving_piCongrLeft (fun _ : Link d s N => su2Haar) (shL b).symm
  have heq : (MeasurableEquiv.piCongrLeft (fun _ : Link d s N => SU2) (shL b).symm :
      (Link d s N → SU2) → (Link d s N → SU2)) = shW b := by
    funext U ℓ
    change Equiv.piCongrLeft (fun _ => SU2) (shL b).symm U ℓ = U (shL b ℓ)
    have h := Equiv.piCongrLeft_apply_apply (fun _ => SU2) (shL b).symm U (shL b ℓ)
    rw [Equiv.symm_apply_apply] at h
    exact h
  rwa [heq] at h1

theorem lintegral_wilsonGibbs_shW (β : ℝ) (b : Block d N)
    (F : (Link d s N → SU2) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ U, F (shW b U) ∂wilsonGibbs (d := d) (s := s) (N := N) β =
      ∫⁻ U, F U ∂wilsonGibbs β := by
  have hmp := measurePreserving_shW (d := d) (s := s) (N := N) b
  rw [wilsonGibbs, lintegral_gibbsOn _ _ (fun U => F (shW b U)) (hF.comp (measurable_shW b)),
    lintegral_gibbsOn _ _ F hF]
  congr 1
  have hcomp : ∫⁻ U, boltz β (shW b U) * F (shW b U) ∂prodHaar (Link d s N) =
      ∫⁻ U, boltz β U * F U ∂prodHaar (Link d s N) :=
    hmp.lintegral_comp ((measurable_boltz β).mul hF)
  rw [← hcomp]
  refine lintegral_congr fun U => ?_
  simp only [boltz, wilsonDev_shW]

theorem wilsonZ_eq_fixedZ (β : ℝ) :
    ∫⁻ U, boltz β U ∂prodHaar (Link d s N) =
      ∫⁻ c, boltz β (comb c) ∂prodHaar (NT d s N) := by
  rw [← lintegral_fixedHaar _ (measurable_boltz β),
    ← map_gaugeFix_prodHaar, lintegral_map (measurable_boltz β) measurable_gaugeFix]
  simp_rw [boltz_gaugeFix]

theorem wilsonZ_eq_ofReal (β : ℝ) :
    ∫⁻ U, boltz β U ∂prodHaar (Link d s N) =
      ENNReal.ofReal (∫ U, Real.exp (-(β * wilsonDev U)) ∂prodHaar (Link d s N)) := by
  have hg : Measurable (wilsonDev (d := d) (s := s) (N := N)) :=
    continuous_wilsonDev.measurable
  rw [ofReal_integral_eq_lintegral_ofReal]
  · rfl
  · exact Integrable.of_bound (Real.measurable_exp.comp (hg.const_mul β).neg).aestronglyMeasurable
      (Real.exp (|β| * wdMax d s N)) (Filter.Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr ?_
        have h0 := wilsonDev_nonneg U
        have h1 := wilsonDev_le U
        have : |β * wilsonDev U| ≤ |β| * wdMax d s N := by
          rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg β)
        linarith [neg_abs_le (β * wilsonDev U)])
  · exact Filter.Eventually.of_forall fun U => (Real.exp_pos _).le

/-- Small-ball lower bound on the ordinary Wilson partition function via `fixedHaar` (`comb`). -/
theorem wilsonZ_ge {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) :
    Real.exp (-(β * (8 * δ ^ 2 * ((Fintype.card (Site d s N) : ℝ) * d * d)))) *
        (1 / ((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4)) ^ Fintype.card (NT d s N) ≤
      (∫⁻ U, boltz β U ∂prodHaar (Link d s N)).toReal := by
  open MathIR.YM.BalabanSmallFieldHaarBallVolume in
  set B := 8 * δ ^ 2 * ((Fintype.card (Site d s N) : ℝ) * d * d) with hB
  have hball := prodHaar_configBall_ge (NT d s N) hδ
  have hpt : ∀ c ∈ configBall (NT d s N) δ,
      ENNReal.ofReal (Real.exp (-(β * B))) ≤ boltz β (comb c) := by
    intro c hc
    set W := comb c with hWdef
    have hlink : ∀ ℓ, qd (W ℓ) SU2.one ≤ δ := by
      intro ℓ
      by_cases ht : IsTree ℓ
      · rw [hWdef, comb_tree c ht, ← BalabanStage4Regularity.one_def, qd_self]; exact hδ.le
      · rw [hWdef, comb_nt c ht]
        have := (mem_configBall_iff δ c).mp hc ⟨ℓ, ht⟩
        rw [mem_su2Ball_iff, su2DistSq_one_eq] at this
        exact (pow_le_pow_iff_left₀ (qd_nonneg _ _) hδ.le (by norm_num)).mp this
    have hwd : wilsonDev W ≤ B := by
      unfold wilsonDev
      calc _ ≤ ∑ _x : Site d s N, ∑ _μ : Fin d, ∑ _ν : Fin d, 8 * δ ^ 2 := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ =>
              Finset.sum_le_sum fun ν _ => ?_
            split_ifs
            · have hq := qd_plaqT_le_sum W x μ ν
              have h4 : qd (plaqT W x μ ν) SU2.one ≤ 4 * δ := by
                linarith [hlink (x, μ), hlink (x + unitVec μ, ν), hlink (x + unitVec ν, μ),
                  hlink (x, ν)]
              have h16 := pow_le_pow_left₀ (qd_nonneg _ _) h4 2
              rw [qd_one_sq] at h16
              simp only [chord] at h16; simp only [SU2.halfTr]; nlinarith
            · positivity
        _ = B := by rw [hB]; simp [Finset.sum_const, Finset.card_univ]; ring
    rw [boltz]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  have hZ := lintegral_boltz_ne (prodHaar (Link d s N)) β
  have hmeas := measurableSet_configBall (NT d s N) δ
  have hle : ENNReal.ofReal (Real.exp (-(β * B))) * prodHaar (NT d s N) (configBall (NT d s N) δ) ≤
      ∫⁻ U, boltz β U ∂prodHaar (Link d s N) := by
    rw [wilsonZ_eq_fixedZ, ← lintegral_indicator_const hmeas]
    refine lintegral_mono fun c => ?_
    by_cases hc : c ∈ configBall (NT d s N) δ
    · rw [Set.indicator_of_mem hc]; exact hpt c hc
    · rw [Set.indicator_of_notMem hc]; exact zero_le
  have h2 := ENNReal.toReal_mono hZ.2 hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2
  exact le_trans (mul_le_mul_of_nonneg_left hball (Real.exp_pos _).le) h2

/-- Stage 6's `Zlow d s N β` bounds the ordinary Wilson partition function from below. -/
theorem Zlow_le_wilsonZ {β : ℝ} (hβ : 0 < β) :
    Zlow d s N β ≤ (∫⁻ U, boltz β U ∂prodHaar (Link d s N)).toReal := by
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have h := wilsonZ_ge (d := d) (s := s) (N := N) hβ.le (one_div_pos.mpr hsβ)
  have e1 : β * (8 * (1 / Real.sqrt β) ^ 2 * ((Fintype.card (Site d s N) : ℝ) * d * d)) =
      8 * ((Fintype.card (Site d s N) : ℝ) * d * d) := by
    rw [div_pow, Real.sq_sqrt hβ.le]; field_simp
  have e2 : 4 / (1 / Real.sqrt β) = 4 * Real.sqrt β := by field_simp
  rw [e1, e2] at h
  exact h

/-- Gibbs' inequality for the ordinary Wilson measure `wilsonGibbs β`. -/
theorem lintegral_wilsonGibbs_wilsonDev_le {β : ℝ} (hβ : 0 < β) :
    ∫⁻ U : Link d s N → SU2, ENNReal.ofReal (wilsonDev U) ∂wilsonGibbs β ≤
      ENNReal.ofReal (-Real.log (∫⁻ U, boltz β U ∂prodHaar (Link d s N)).toReal / β) := by
  set g : (Link d s N → SU2) → ℝ := wilsonDev with hgdef
  have hg : Measurable g := continuous_wilsonDev.measurable
  have h0 : ∀ U, 0 ≤ g U := wilsonDev_nonneg
  have hM : ∀ U, g U ≤ wdMax d s N := wilsonDev_le
  set Z := ∫ U, Real.exp (-(β * g U)) ∂prodHaar (Link d s N) with hZdef
  set I := ∫ U, Real.exp (-(β * g U)) * g U ∂prodHaar (Link d s N) with hIdef
  have hZe : ∫⁻ U, boltz β U ∂prodHaar (Link d s N) = ENNReal.ofReal Z :=
    wilsonZ_eq_ofReal β
  have hZpos : 0 < Z := by
    have := (lintegral_boltz_ne (prodHaar (Link d s N)) β).1
    rw [hZe] at this
    exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr this)
  have hgi := gibbs_ineq (prodHaar (Link d s N)) hg h0 hM hβ.le
  have hI : ∫⁻ U, boltz β U * ENNReal.ofReal (wilsonDev U) ∂prodHaar (Link d s N) =
      ENNReal.ofReal I := by
    rw [hIdef, ofReal_integral_eq_lintegral_ofReal]
    · refine lintegral_congr fun U => ?_
      rw [boltz, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    · exact Integrable.of_bound ((Real.measurable_exp.comp (hg.const_mul β).neg).mul hg).aestronglyMeasurable
        (wdMax d s N) (Filter.Eventually.of_forall fun U => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (h0 U))]
          have : Real.exp (-(β * g U)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [h0 U])
          nlinarith [h0 U, hM U, Real.exp_pos (-(β * g U))])
    · exact Filter.Eventually.of_forall fun U => mul_nonneg (Real.exp_pos _).le (h0 U)
  rw [wilsonGibbs,
    lintegral_gibbsOn _ _ (fun U => ENNReal.ofReal (g U)) (ENNReal.measurable_ofReal.comp hg),
    hI, hZe, ENNReal.toReal_ofReal hZpos.le, ← ENNReal.ofReal_inv_of_pos hZpos,
    ← ENNReal.ofReal_mul (inv_pos.mpr hZpos).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hβ]
  have : Z⁻¹ * I * β = Z⁻¹ * (β * I) := by ring
  rw [this]
  have h2 : Z⁻¹ * (β * I) ≤ Z⁻¹ * (-(Z * Real.log Z)) :=
    mul_le_mul_of_nonneg_left hgi (inv_pos.mpr hZpos).le
  have h3 : Z⁻¹ * (-(Z * Real.log Z)) = -Real.log Z := by field_simp
  linarith

theorem lintegral_wilsonGibbs_pdev_orbit (β : ℝ) (x : Site d s N) {μ ν : Fin d} (hμν : μ < ν) :
    (N ^ d : ℝ≥0∞) * ∫⁻ U : Link d s N → SU2, ENNReal.ofReal (pdev U x μ ν) ∂wilsonGibbs β ≤
      ∫⁻ U : Link d s N → SU2, ENNReal.ofReal (wilsonDev U) ∂wilsonGibbs β := by
  have hterm : ∀ b : Block d N,
      ∫⁻ U : Link d s N → SU2, ENNReal.ofReal (pdev U (x + tB b) μ ν) ∂wilsonGibbs β =
        ∫⁻ U : Link d s N → SU2, ENNReal.ofReal (pdev U x μ ν) ∂wilsonGibbs β := by
    intro b
    have h := lintegral_wilsonGibbs_shW (d := d) (s := s) (N := N) β b
      (fun U => ENNReal.ofReal (pdev U x μ ν))
      (ENNReal.measurable_ofReal.comp (continuous_pdev x μ ν).measurable)
    rw [← h]
    refine lintegral_congr fun U => ?_
    simp only [pdev, plaqT_shW]
  have hsum : (N ^ d : ℝ≥0∞) * ∫⁻ U, ENNReal.ofReal (pdev U x μ ν) ∂wilsonGibbs β =
      ∫⁻ U, ∑ b : Block d N, ENNReal.ofReal (pdev U (x + tB b) μ ν) ∂wilsonGibbs β := by
    rw [lintegral_finsetSum Finset.univ
      (f := fun b U => ENNReal.ofReal (pdev U (x + tB b) μ ν)) fun b _ =>
      ENNReal.measurable_ofReal.comp (continuous_pdev (x + tB b) μ ν).measurable]
    simp only [hterm, Finset.sum_const, Finset.card_univ, card_block, nsmul_eq_mul, Nat.cast_pow]
  rw [hsum]
  refine lintegral_mono fun U => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => pdev_nonneg U (x + tB b) μ ν]
  exact ENNReal.ofReal_le_ofReal (orbit_pdev_le U x hμν)

/-- **`N`-uniform single-plaquette mean deviation under the ordinary Wilson measure `wilsonGibbs β`:**
for every `β ≥ 1`, torus size `N`, site `x`, and directions `μ, ν`:
`E_{wilsonGibbs β}[1 − ½ tr U_p] ≤ meanDevBound d s β`. -/
theorem lintegral_wilsonGibbs_pdev_le {β : ℝ} (hβ : 1 ≤ β) (x : Site d s N) (μ ν : Fin d) :
    ∫⁻ U : Link d s N → SU2, ENNReal.ofReal (pdev U x μ ν) ∂wilsonGibbs β ≤
      ENNReal.ofReal (meanDevBound d s β) := by
  have hβ0 : 0 < β := by linarith
  have key : ∀ μ ν : Fin d, μ < ν →
      ∫⁻ U : Link d s N → SU2, ENNReal.ofReal (pdev U x μ ν) ∂wilsonGibbs β ≤
        ENNReal.ofReal (meanDevBound d s β) := by
    intro μ ν hμν
    have h1 := (lintegral_wilsonGibbs_pdev_orbit (d := d) (s := s) (N := N) β x hμν).trans
      (lintegral_wilsonGibbs_wilsonDev_le hβ0)
    have hZ : Zlow d s N β ≤ (∫⁻ U, boltz β U ∂prodHaar (Link d s N)).toReal :=
      Zlow_le_wilsonZ hβ0
    have h2 : -Real.log (∫⁻ U, boltz β U ∂prodHaar (Link d s N)).toReal / β ≤
        (N : ℝ) ^ d * meanDevBound d s β := by
      rw [div_le_iff₀ hβ0]
      have := Real.log_le_log (Zlow_pos β) hZ
      have := neg_log_Zlow_le (d := d) (s := s) (N := N) hβ
      nlinarith
    have hN : (0 : ℝ) < (N : ℝ) ^ d := by have := NeZero.pos N; positivity
    have h3 : ENNReal.ofReal ((N : ℝ) ^ d * meanDevBound d s β) =
        (N ^ d : ℝ≥0∞) * ENNReal.ofReal (meanDevBound d s β) := by
      rw [ENNReal.ofReal_mul hN.le]; norm_cast
    have h4 := h1.trans ((ENNReal.ofReal_le_ofReal h2).trans h3.le)
    have hN0 : (N ^ d : ℝ≥0∞) ≠ 0 := by
      have := NeZero.ne N; exact pow_ne_zero _ (by exact_mod_cast this)
    have hNt : (N ^ d : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top N)
    exact (ENNReal.mul_le_mul_iff_right hN0 hNt).mp h4
  rcases lt_trichotomy μ ν with h | h | h
  · exact key μ ν h
  · subst h; simp only [pdev_diag, ENNReal.ofReal_zero, lintegral_zero]; exact zero_le
  · have := key ν μ h
    simpa only [pdev_swap] using this

/-! ## Section 2. Gauge-Invariant Collar-Plaquette Event & Stage 5 Disintegration -/

/-- Exact gauge-invariant collar-plaquette bad event around block `q` at threshold `θ`. -/
def BadColPlaq (d s N : ℕ) [NeZero s] [NeZero N] (q : Block d N) (θ : ℝ) :
    Set (Link d s N → SU2) :=
  ⋃ i : CIdx d s, {W | θ < pdev W (siteI q i) i.2.2.2.2.1 i.2.2.2.2.2}

theorem measurableSet_badColPlaq (q : Block d N) (θ : ℝ) :
    MeasurableSet (BadColPlaq d s N q θ) :=
  MeasurableSet.iUnion fun i =>
    measurableSet_lt measurable_const (continuous_pdev (siteI q i) i.2.2.2.2.1 i.2.2.2.2.2).measurable

omit [NeZero s] [NeZero N] in
theorem pdev_gaugeT (g : Site d s N → SU2) (U : Link d s N → SU2) (x : Site d s N) (μ ν : Fin d) :
    pdev (gaugeT g U) x μ ν = pdev U x μ ν := by
  simp only [pdev, plaqT_gaugeT, halfTr_conj]

theorem badColPlaq_gaugeT (g : Site d s N → SU2) (U : Link d s N → SU2) (q : Block d N) (θ : ℝ) :
    gaugeT g U ∈ BadColPlaq d s N q θ ↔ U ∈ BadColPlaq d s N q θ := by
  simp only [BadColPlaq, Set.mem_iUnion, Set.mem_setOf_eq, pdev_gaugeT]

/-- **`N`-uniform ordinary-Wilson bound on `BadColPlaq`:**
for all `β ≥ 1`, `p > 0`, torus size `N`, and block `q`:
`P_{wilsonGibbs β}(BadColPlaq d s N q (plaqThr d s β p)) ≤ etaCol d s β p`. -/
theorem wilsonGibbs_badColPlaq_le (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 1 ≤ β) (hp : 0 < p)
    (q : Block d N) :
    (wilsonGibbs (d := d) (s := s) (N := N) β
      (BadColPlaq d s N q (plaqThr d s β p))).toReal ≤ etaCol d s β p := by
  have hβ0 : 0 < β := by linarith
  have hθ : 0 < plaqThr d s β p := plaqThr_pos hs hd hβ0 hp
  set θ := plaqThr d s β p
  set μ := wilsonGibbs (d := d) (s := s) (N := N) β
  have heach : ∀ i : CIdx d s,
      (μ {U | θ < pdev U (siteI q i) i.2.2.2.2.1 i.2.2.2.2.2}).toReal ≤
        meanDevBound d s β / θ := by
    intro i
    set f : (Link d s N → SU2) → ℝ≥0∞ :=
      fun U => ENNReal.ofReal (pdev U (siteI q i) i.2.2.2.2.1 i.2.2.2.2.2)
    have hf : Measurable f :=
      ENNReal.measurable_ofReal.comp (continuous_pdev (siteI q i) i.2.2.2.2.1 i.2.2.2.2.2).measurable
    have hsub : {U | θ < pdev U (siteI q i) i.2.2.2.2.1 i.2.2.2.2.2} ⊆
        {U | ENNReal.ofReal θ ≤ f U} := fun U hU => ENNReal.ofReal_le_ofReal (le_of_lt hU)
    have hm1 := mul_meas_ge_le_lintegral₀ (μ := μ) hf.aemeasurable (ENNReal.ofReal θ)
    have hm2 : ENNReal.ofReal θ * μ {U | θ < pdev U (siteI q i) i.2.2.2.2.1 i.2.2.2.2.2} ≤
        ENNReal.ofReal (meanDevBound d s β) :=
      (mul_le_mul_right (measure_mono hsub) _).trans
        (hm1.trans (lintegral_wilsonGibbs_pdev_le hβ _ _ _))
    have hmd0 : 0 ≤ meanDevBound d s β := by
      have hsq : 1 ≤ Real.sqrt β := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hβ
      have hlog : 0 ≤ Real.log (6 * Real.sqrt β) := Real.log_nonneg (by linarith)
      unfold meanDevBound; positivity
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ.le, ENNReal.toReal_ofReal hmd0] at htr
    exact (le_div_iff₀ hθ).mpr (by linarith)
  have hunion : μ (BadColPlaq d s N q θ) ≤
      ∑ i : CIdx d s, μ {U | θ < pdev U (siteI q i) i.2.2.2.2.1 i.2.2.2.2.2} :=
    measure_iUnion_fintype_le μ _
  have htr := ENNReal.toReal_mono
    (ENNReal.sum_lt_top.mpr fun i _ => measure_lt_top μ _).ne hunion
  rw [ENNReal.toReal_sum fun i _ => measure_ne_top μ _] at htr
  calc (μ (BadColPlaq d s N q θ)).toReal
      ≤ ∑ i : CIdx d s, (μ {U | θ < pdev U (siteI q i) i.2.2.2.2.1 i.2.2.2.2.2}).toReal := htr
    _ ≤ ∑ _i : CIdx d s, (meanDevBound d s β / θ) := Finset.sum_le_sum fun i _ => heach i
    _ = etaCol d s β p := by
      simp only [Finset.sum_const, Finset.card_univ, card_CIdx, nsmul_eq_mul, etaCol, θ]

/-- **Exact Stage 5 Disintegration of `BadColPlaq`:**
matching the gauge-invariant event `BadColPlaq d s N q θ` to the coarse-field average of its
conditional probability under `condLaw5 β v`. -/
theorem wilsonGibbs_badColPlaq_eq_lintegral_condLaw5 (β : ℝ) (q : Block d N) (θ : ℝ) :
    wilsonGibbs (d := d) (s := s) (N := N) β (BadColPlaq d s N q θ) =
      ∫⁻ v, condLaw5 (d := d) (s := s) (N := N) β v (BadColPlaq d s N q θ)
        ∂((wilsonGibbs (d := d) (s := s) (N := N) β).map coarseV) := by
  have hB : MeasurableSet (BadColPlaq d s N q θ) := measurableSet_badColPlaq q θ
  set F : (Link d s N → SU2) → ℝ≥0∞ := (BadColPlaq d s N q θ).indicator (fun _ => (1 : ℝ≥0∞))
  have hF : Measurable F := measurable_const.indicator hB
  have hinv : ∀ (g : Site d s N → SU2) U, F (gaugeT g U) = F U := fun g U => by
    simp only [F]
    by_cases hU : U ∈ BadColPlaq d s N q θ
    · rw [Set.indicator_of_mem ((badColPlaq_gaugeT g U q θ).mpr hU), Set.indicator_of_mem hU]
    · rw [Set.indicator_of_notMem (mt (badColPlaq_gaugeT g U q θ).mp hU), Set.indicator_of_notMem hU]
  have hdis := wilsonGibbs_condExp_gaugeInv (d := d) (s := s) (N := N) β
    (fun _ => (1 : ℝ≥0∞)) measurable_const F hF hinv
  simp only [one_mul] at hdis
  have hlhs : ∫⁻ U, F U ∂wilsonGibbs (d := d) (s := s) (N := N) β =
      wilsonGibbs (d := d) (s := s) (N := N) β (BadColPlaq d s N q θ) := by
    simp only [F]; rw [lintegral_indicator hB, setLIntegral_one]
  have hmeas_v : Measurable fun v : Block d N × Fin d → SU2 =>
      condLaw5 (d := d) (s := s) (N := N) β v (BadColPlaq d s N q θ) := by
    have hm := measurable_condExp (d := d) (s := s) (N := N) β (fun p => F p.2)
      (hF.comp measurable_snd)
    have hfun : (fun v : Block d N × Fin d → SU2 => ∫⁻ W', F (v, W').2 ∂condLaw5 β v) =
        fun v => condLaw5 (d := d) (s := s) (N := N) β v (BadColPlaq d s N q θ) := by
      funext v; simp only [F]; rw [lintegral_indicator hB, setLIntegral_one]
    rwa [hfun] at hm
  rw [← hlhs, hdis, lintegral_map hmeas_v measurable_coarseV]
  refine lintegral_congr fun U => ?_
  simp only [F]; rw [lintegral_indicator hB, setLIntegral_one]

/-! ## Section 3. Fixed-`q`, Typical-Coarse-Field Markov Theorems -/

/-- **Fixed-`q`, Typical-Coarse-Field Markov Bound (non-asymptotic, `N`-uniform):**
For every `β ≥ 1`, `p > 0`, `δ > 0`, torus size `N`, and prescribed block `q`, the set of
coarse fields `v` whose conditional law `condLaw5 β v` puts probability `≤ δ` on
`BadColPlaq d s N q (plaqThr d s β p)` has `(wilsonGibbs β).map coarseV`-probability
at least `1 - etaCol d s β p / δ`. -/
theorem typical_coarseV_collar_plaq_prob
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β p δ : ℝ} (hβ : 1 ≤ β) (hp : 0 < p) (hδ : 0 < δ)
    (q : Block d N) :
    1 - etaCol d s β p / δ ≤
      ((wilsonGibbs (d := d) (s := s) (N := N) β).map coarseV
        {v | (condLaw5 (d := d) (s := s) (N := N) β v
          (BadColPlaq d s N q (plaqThr d s β p))).toReal ≤ δ}).toReal := by
  set θ := plaqThr d s β p
  set ν := (wilsonGibbs (d := d) (s := s) (N := N) β).map coarseV
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map measurable_coarseV.aemeasurable
  set g : (Block d N × Fin d → SU2) → ℝ≥0∞ :=
    fun v => condLaw5 (d := d) (s := s) (N := N) β v (BadColPlaq d s N q θ)
  have hB : MeasurableSet (BadColPlaq d s N q θ) := measurableSet_badColPlaq q θ
  have hg : Measurable g := by
    have hm := measurable_condExp (d := d) (s := s) (N := N) β
      (fun p => (BadColPlaq d s N q θ).indicator (fun _ => (1 : ℝ≥0∞)) p.2)
      ((measurable_const.indicator hB).comp measurable_snd)
    have hfun : (fun v : Block d N × Fin d → SU2 =>
        ∫⁻ W', (BadColPlaq d s N q θ).indicator (fun _ => (1 : ℝ≥0∞)) (v, W').2 ∂condLaw5 β v) = g := by
      funext v; simp only [g]; rw [lintegral_indicator hB, setLIntegral_one]
    rwa [hfun] at hm
  set Good := {v : Block d N × Fin d → SU2 | (g v).toReal ≤ δ}
  have hGood_meas : MeasurableSet Good :=
    measurableSet_le (ENNReal.measurable_toReal.comp hg) measurable_const
  have hcompl_sub : Goodᶜ ⊆ {v | ENNReal.ofReal δ ≤ g v} := by
    intro v hv
    simp only [Good, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hv
    have hlt : ENNReal.ofReal δ < g v := by
      have hne : g v ≠ ⊤ := measure_ne_top _ _
      rw [← ENNReal.ofReal_toReal hne]
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ.le |>.mpr hv
    exact le_of_lt hlt
  have hmarkov : ENNReal.ofReal δ * ν Goodᶜ ≤ ∫⁻ v, g v ∂ν :=
    (mul_le_mul_right (measure_mono hcompl_sub) _).trans
      (mul_meas_ge_le_lintegral₀ hg.aemeasurable (ENNReal.ofReal δ))
  have hint_eq : ∫⁻ v, g v ∂ν = wilsonGibbs (d := d) (s := s) (N := N) β (BadColPlaq d s N q θ) :=
    (wilsonGibbs_badColPlaq_eq_lintegral_condLaw5 β q θ).symm
  rw [hint_eq] at hmarkov
  have htr := ENNReal.toReal_mono (measure_ne_top _ _) hmarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le] at htr
  have hbad_le : (ν Goodᶜ).toReal ≤ etaCol d s β p / δ :=
    (le_div_iff₀ hδ).mpr (by linarith [wilsonGibbs_badColPlaq_le hs hd hβ hp q])
  have hsum : (ν Good).toReal + (ν Goodᶜ).toReal = 1 := by
    have h1 : ν Good + ν Goodᶜ = 1 := by
      rw [← measure_union disjoint_compl_right hGood_meas.compl, Set.union_compl_self, measure_univ]
    have := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
    exact this
  linarith

/-- **HEADLINE 1 (Fixed-`q`, Typical-Coarse-Field Uniform Markov Theorem — Explicit Quantifier Order):**
For every conditional failure tolerance `δ > 0` and coarse-field exception tolerance `ε > 0`,
there is ONE `L`-free `β`-threshold such that for every larger `β`, every torus size `L ≥ 1`,
and every *prescribed* block `q : Block d L`, with `(wilsonGibbs β).map coarseV`-probability
at least `1 - ε`, the conditional law `condLaw5 β v` puts probability at most `δ` on
`BadColPlaq d s L q (plaqThr d s β (β ^ (1 / 8 : ℝ)))`. -/
theorem typical_coarseV_collar_plaq_uniform (hs : 2 ≤ s) (hd : 2 ≤ d) :
    ∀ (δ ε : ℝ), 0 < δ → 0 < ε →
      ∀ᶠ β : ℝ in atTop,
        ∀ (L : ℕ) [NeZero L] (q : Block d L),
          1 - ε ≤
            ((wilsonGibbs (d := d) (s := s) (N := L) β).map coarseV
              {v | (condLaw5 (d := d) (s := s) (N := L) β v
                (BadColPlaq d s L q (plaqThr d s β (β ^ (1 / 8 : ℝ))))).toReal ≤ δ}).toReal := by
  intro δ ε hδ hε
  have htend : Tendsto (fun β : ℝ => etaCol d s β (β ^ (1 / 8 : ℝ)) / δ) atTop (𝓝 0) := by
    simpa [zero_div] using (tendsto_etaCol hs hd).div_const δ
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    htend.eventually (gt_mem_nhds hε)] with β hβ hlt
  intro L _ q
  have hβ0 : 0 < β := by linarith
  have hp : 0 < β ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hβ0 _
  have hprob := typical_coarseV_collar_plaq_prob (d := d) (s := s) (N := L) hs hd hβ hp hδ q
  linarith

/-- **HEADLINE 2 (Coupled `δ(β) = √(etaCol)` Simultaneous Vanishing, `L`-Uniform):**
Taking `δ(β) = √(etaCol d s β (β ^ (1 / 8 : ℝ))) → 0`, both the conditional failure threshold
`δ(β)` and the coarse-field exceptional mass `≤ δ(β)` vanish simultaneously as `β → ∞`,
with a single `L`-free `β`-threshold valid for every torus size `L ≥ 1` and prescribed block `q`. -/
theorem typical_coarseV_collar_plaq_coupled_uniform (hs : 2 ≤ s) (hd : 2 ≤ d) :
    Tendsto (fun β : ℝ => Real.sqrt (etaCol d s β (β ^ (1 / 8 : ℝ)))) atTop (𝓝 0) ∧
    ∀ᶠ β : ℝ in atTop,
      ∀ (L : ℕ) [NeZero L] (q : Block d L),
        1 - Real.sqrt (etaCol d s β (β ^ (1 / 8 : ℝ))) ≤
          ((wilsonGibbs (d := d) (s := s) (N := L) β).map coarseV
            {v | (condLaw5 (d := d) (s := s) (N := L) β v
              (BadColPlaq d s L q (plaqThr d s β (β ^ (1 / 8 : ℝ))))).toReal ≤
              Real.sqrt (etaCol d s β (β ^ (1 / 8 : ℝ)))}).toReal := by
  refine ⟨by simpa [Real.sqrt_zero] using (tendsto_etaCol hs hd).sqrt, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
  intro L _ q
  have hβ0 : 0 < β := by linarith
  have hp : 0 < β ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hβ0 _
  have hη_pos : 0 < etaCol d s β (β ^ (1 / 8 : ℝ)) := by
    have hcc : 0 < (collarCard d s : ℝ) := by
      unfold collarCard
      have hd0 : 0 < d := by omega
      have hs0 : 0 < s := by omega
      positivity
    have hθ : 0 < plaqThr d s β (β ^ (1 / 8 : ℝ)) := plaqThr_pos hs hd hβ0 hp
    have hmd : 0 < meanDevBound d s β := by
      have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      have hs0 : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
      have hsq : 1 ≤ Real.sqrt β := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hβ
      have hlog : 0 ≤ Real.log (6 * Real.sqrt β) := Real.log_nonneg (by linarith)
      unfold meanDevBound
      positivity
    unfold etaCol
    positivity
  have hδ : 0 < Real.sqrt (etaCol d s β (β ^ (1 / 8 : ℝ))) := Real.sqrt_pos.mpr hη_pos
  have hprob := typical_coarseV_collar_plaq_prob (d := d) (s := s) (N := L) hs hd hβ hp hδ q
  have hdiv : etaCol d s β (β ^ (1 / 8 : ℝ)) / Real.sqrt (etaCol d s β (β ^ (1 / 8 : ℝ))) =
      Real.sqrt (etaCol d s β (β ^ (1 / 8 : ℝ))) := by
    rw [div_eq_iff hδ.ne', Real.mul_self_sqrt hη_pos.le]
  rwa [hdiv] at hprob

end MathIR.YM.BalabanTypicalCoarseFieldCollarMarkov

#print axioms MathIR.YM.BalabanTypicalCoarseFieldCollarMarkov.Zlow_le_wilsonZ
#print axioms MathIR.YM.BalabanTypicalCoarseFieldCollarMarkov.lintegral_wilsonGibbs_pdev_le
#print axioms MathIR.YM.BalabanTypicalCoarseFieldCollarMarkov.wilsonGibbs_badColPlaq_le
#print axioms MathIR.YM.BalabanTypicalCoarseFieldCollarMarkov.wilsonGibbs_badColPlaq_eq_lintegral_condLaw5
#print axioms MathIR.YM.BalabanTypicalCoarseFieldCollarMarkov.typical_coarseV_collar_plaq_prob
#print axioms MathIR.YM.BalabanTypicalCoarseFieldCollarMarkov.typical_coarseV_collar_plaq_uniform
#print axioms MathIR.YM.BalabanTypicalCoarseFieldCollarMarkov.typical_coarseV_collar_plaq_coupled_uniform
