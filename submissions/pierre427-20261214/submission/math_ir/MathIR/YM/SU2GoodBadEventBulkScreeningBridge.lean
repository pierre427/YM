/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.StatMech.AveragedSeamDeterminant
import MathIR.Techniques.HarrisWeightedContraction
import MathIR.YM.SU2BulkInteriorCovarianceScreening

/-!
# Good/Bad-Event Seam Determinant & Harris Weighted Contraction → Wall 2 Bulk Screening

Wires two general cross-domain `MathIR` engines directly onto the exact pinned 4D `SU(2)`
Wilson bulk-interior screening stack (`condLaw5 β v`, `BulkInteriorScreeningContract`, and
`bulkScreeningThreshold = 1 / 24`):

1. **Averaged Seam Determinant (`MathIR.StatMech.AveragedSeamDeterminant`) → `condLaw5` &
   `BulkInteriorScreeningContract` (Section 1):**
   - `twoExteriorJointLaw β v q r`: exact pushforward probability measure of `condLaw5 β v`
     onto the touching-exterior pair `(EL d s N q → SU2) × (EL d s N r → SU2)`.
   - `touchingExteriorTest_eq_comp_extOf` & `covariance_condLaw5_eq_twoExteriorJointLaw`:
     factors every measurable `IsTouchingExteriorTest` cleanly through `extOf` via the
     measurable section `e ↦ mergeV v q (fun _ => 1) e`.
   - `abs_covariance_condLaw5_le_of_good_bad`: snaps `AveragedSeamDeterminant.abs_covariance_le_of_good_bad`
     directly onto `condLaw5 β v`, replacing worst-case uniform cross-ratio blowup with a typical
     small-field relative defect `2 * ε` on `Bᶜ` plus the exceptional large-field tail
     `∫ w in B, (d w : ℝ) + (c w : ℝ) ∂ρ`.
   - `setIntegral_replica_sum_eq_two_mul_prob_of_cross_invariant`: uses
     `AveragedSeamDeterminant.crossed_measure_eq_on_invariant` so that for any crossing-invariant
     exceptional event `B`, the tail integral equals exactly `2 * ((ν.prod ν) B).toReal`.
   - `bulkInteriorScreeningContract_of_good_bad` & `bulkInteriorScreeningContract_of_crossRatio_invariant`:
     directly constructs `BulkInteriorScreeningContract d s N β v q r` (and hence strict
     `< (1 / 24) * F * G` separated-block covariance decay on `condLaw5 β v` via
     `BulkInteriorScreeningContract.twoBlock_covariance_lt_threshold`) whenever the good/bad
     budget (or `t`-cross-ratio budget via `relative_defect_le_of_crossRatio`) lies strictly
     below `bulkScreeningThreshold = 1 / 24`.

2. **Harris Weighted Contraction Stage 2 (`MathIR.Techniques.HarrisWeightedContraction`) →
   Continuous Gauge-Configuration Markov Kernels with `wilsonDev` Lyapunov Functional (Section 2):**
   - `integrable_wilsonDev_of_isMarkovKernel`: discharges `Integrable wilsonDev (κ W)`
     automatically for every Markov kernel `κ` on `Link d s N → SU2`.
   - `gaugeKernel_harris_two_point_contraction` & `gaugeKernel_harris_canonical_contraction`:
     snaps `harris_pair_bound_kernel` directly onto gauge-configuration Markov kernels with
     Lyapunov defect `V := wilsonDev`, proving explicit weighted two-point contraction with
     rate `ᾱ < 1` under drift + small-field-set `{wilsonDev ≤ R}` minorization only.
   - `gaugeKernel_harris_smallField_osc_bound`: specializes to bounded observables (`|φ| ≤ 1`)
     on the small-field region `{wilsonDev ≤ R}`.

3. **Harris Weighted Contraction Stage 3 (`good_event_minorization_contraction` &
   `good_event_dobrushin`) → Good-Exterior Shell Mixture & Crossing `1 / 24` (Section 3):**
   - `good_exterior_mixture_dobrushin_le` & `good_exterior_mixture_dobrushin_lt_bulkThreshold`:
     proves Dobrushin TV contraction `≤ 1 - p * α` for a revealed-exterior mixture `mixture ρ Q`
     assuming minorization `α` ONLY on a good-exterior event `G` of probability `≥ p` (zero
     minorization on `Gᶜ`).
   - `good_exterior_mixture_iterated_tv_contraction`: iterates `k` good-exterior shell updates
     to TV contraction `≤ (1 - p * α) ^ k`, crossing strictly below `bulkScreeningThreshold = 1 / 24`
     (with concrete rational 3-shell and 7-shell witnesses).

## `what_it_does_not_establish` (Gate-C Honesty)

- Both `AveragedSeamDeterminant` and `HarrisWeightedContraction` are **Abelian-blind** measure-
  theoretic / Markov-kernel engines: they apply identically to Abelian 4D `U(1)` and non-Abelian
  4D `SU(2)`.
- Consequently, this bridge does **not** by itself discharge the good-set cross-ratio `t`,
  small exceptional-tail probability `((ν.prod ν) B).toReal`, small-field minorization `α`, or
  `c_scr < 1 / 24` across the intermediate-coupling canyon `β ∈ [1.5, 15]`. Discharging those
  hypotheses in `β ∈ [1.5, 15]` (past the 4D `U(1)` Coulomb transition `β_c ≈ 1.01`) still
  requires genuinely non-Abelian `SU(2) ≠ U(1)` input.
- This module does not establish the continuum 4D Yang–Mills mass gap or close Wall 1.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Matrix

namespace MathIR.YM.SU2GoodBadEventBulkScreeningBridge

open MathIR.StatMech.AveragedSeamDeterminant
open MathIR.Techniques.HarrisWeightedContraction
open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage7
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage10
open MathIR.YM.BalabanStage12
open MathIR.YM.BalabanStage15
open MathIR.YM.BalabanStage15SeparatedBlocks
open MathIR.YM.BalabanBulkExteriorScreeningBridge
open MathIR.YM.SU2BulkInteriorCovarianceScreening
open MathIR.YM.SU2WilsonMeasureAndGauge

section AveragedSeamBridge

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-- Joint projection of a gauge configuration onto the exterior link configurations of two blocks
    `q` and `r`. -/
def twoExteriorProj (q r : Block d N) (W : Link d s N → SU2) :
    (EL d s N q → SU2) × (EL d s N r → SU2) :=
  (extOf q W, extOf r W)

theorem measurable_twoExteriorProj (q r : Block d N) :
    Measurable (twoExteriorProj (d := d) (s := s) (N := N) q r) :=
  (measurable_extOf q).prodMk (measurable_extOf r)

/-- Exact pushforward probability law of `condLaw5 β v` onto the touching-exterior pair
    `(EL d s N q → SU2) × (EL d s N r → SU2)`. -/
noncomputable def twoExteriorJointLaw (β : ℝ) (v : Block d N × Fin d → SU2) (q r : Block d N) :
    Measure ((EL d s N q → SU2) × (EL d s N r → SU2)) :=
  Measure.map (twoExteriorProj q r) (condLaw5 β v)

instance isProbabilityMeasure_twoExteriorJointLaw (β : ℝ) (v : Block d N × Fin d → SU2)
    (q r : Block d N) :
    IsProbabilityMeasure (twoExteriorJointLaw (d := d) (s := s) (N := N) β v q r) := by
  unfold twoExteriorJointLaw
  exact @Measure.isProbabilityMeasure_map _ _ _ _ (condLaw5 (d := d) (s := s) (N := N) β v)
    inferInstance (twoExteriorProj (d := d) (s := s) (N := N) q r)
    (measurable_twoExteriorProj (d := d) (s := s) (N := N) q r).aemeasurable

/-- Measurable section embedding an exterior link configuration `e : EL d s N q → SU2` into a full
    lattice configuration by setting the block links of `q` to `1`. -/
noncomputable def extSection (v : Block d N × Fin d → SU2) (q : Block d N) (e : EL d s N q → SU2) :
    Link d s N → SU2 :=
  mergeV v q (fun _ => 1) e

theorem measurable_extSection (v : Block d N × Fin d → SU2) (q : Block d N) :
    Measurable (extSection (d := d) (s := s) (N := N) v q) :=
  Measurable.comp
    (g := fun z : (BL d s N q → SU2) × (EL d s N q → SU2) => mergeV v q z.1 z.2)
    (f := fun e : EL d s N q → SU2 => ((fun _ : BL d s N q => (1 : SU2)), e))
    (measurable_mergeV v q) (measurable_const.prodMk measurable_id)

/-- Any touching-exterior test `U` for block `q` factors through `extOf q` via `extSection`. -/
theorem touchingExteriorTest_eq_comp_extOf (v : Block d N × Fin d → SU2) (q : Block d N)
    (U : (Link d s N → SU2) → ℝ) (hU : IsTouchingExteriorTest q U) (W : Link d s N → SU2) :
    U W = U (extSection v q (extOf q W)) :=
  (hU (extSection v q (extOf q W)) W (fun c _ =>
    congrFun (extOf_mergeV v q (fun _ => 1) (extOf q W)) c)).symm

/-- Exact identity rewriting `covariance U V (condLaw5 β v)` for two bounded measurable
    touching-exterior tests `U, V` as the covariance of their factored versions under
    `twoExteriorJointLaw β v q r`. -/
theorem covariance_condLaw5_eq_twoExteriorJointLaw (β : ℝ) (v : Block d N × Fin d → SU2)
    (q r : Block d N) (U V : (Link d s N → SU2) → ℝ)
    (hUm : Measurable U) (hVm : Measurable V)
    (hUl : IsTouchingExteriorTest q U) (hVl : IsTouchingExteriorTest r V)
    (F G : ℝ) (hUb : ∀ W, |U W| ≤ F) (hVb : ∀ W, |V W| ≤ G) :
    covariance U V (condLaw5 β v) =
      (∫ z, U (extSection v q z.1) * V (extSection v r z.2) ∂twoExteriorJointLaw β v q r) -
        (∫ z, U (extSection v q z.1) ∂twoExteriorJointLaw β v q r) *
          (∫ z, V (extSection v r z.2) ∂twoExteriorJointLaw β v q r) := by
  have hU2 : MemLp U 2 (condLaw5 β v) :=
    MemLp.of_bound hUm.aestronglyMeasurable F
      (ae_of_all _ fun W => by simpa [Real.norm_eq_abs] using hUb W)
  have hV2 : MemLp V 2 (condLaw5 β v) :=
    MemLp.of_bound hVm.aestronglyMeasurable G
      (ae_of_all _ fun W => by simpa [Real.norm_eq_abs] using hVb W)
  rw [covariance_eq_sub hU2 hV2]
  have hf : Measurable (fun e => U (extSection v q e)) := hUm.comp (measurable_extSection v q)
  have hg : Measurable (fun e => V (extSection v r e)) := hVm.comp (measurable_extSection v r)
  have h1 : ∫ z, U (extSection v q z.1) * V (extSection v r z.2) ∂twoExteriorJointLaw β v q r =
      ∫ W, U W * V W ∂condLaw5 β v := by
    rw [twoExteriorJointLaw, integral_map (measurable_twoExteriorProj (d := d) (s := s) (N := N) q r).aemeasurable
      (f := fun z => U (extSection v q z.1) * V (extSection v r z.2))
      ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun W => ?_)
    simp only [twoExteriorProj]
    rw [← touchingExteriorTest_eq_comp_extOf v q U hUl W,
      ← touchingExteriorTest_eq_comp_extOf v r V hVl W]
  have h2 : ∫ z, U (extSection v q z.1) ∂twoExteriorJointLaw β v q r =
      ∫ W, U W ∂condLaw5 β v := by
    rw [twoExteriorJointLaw, integral_map (measurable_twoExteriorProj (d := d) (s := s) (N := N) q r).aemeasurable
      (f := fun z => U (extSection v q z.1))
      (hf.comp measurable_fst).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun W => ?_)
    simp only [twoExteriorProj]
    rw [← touchingExteriorTest_eq_comp_extOf v q U hUl W]
  have h3 : ∫ z, V (extSection v r z.2) ∂twoExteriorJointLaw β v q r =
      ∫ W, V W ∂condLaw5 β v := by
    rw [twoExteriorJointLaw, integral_map (measurable_twoExteriorProj (d := d) (s := s) (N := N) q r).aemeasurable
      (f := fun z => V (extSection v r z.2))
      (hg.comp measurable_snd).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun W => ?_)
    simp only [twoExteriorProj]
    rw [← touchingExteriorTest_eq_comp_extOf v r V hVl W]
  rw [h1, h2, h3]
  rfl

/-- **Averaged Seam Determinant on `condLaw5 β v`:**
    Given any good/bad replica decomposition `(ρ, d, c, B, ε)` of `ν := twoExteriorJointLaw β v q r`
    with relative defect `≤ ε` on the typical small-field set `Bᶜ`, every pair of bounded
    measurable touching-exterior tests `U, V` satisfies
    `|covariance U V (condLaw5 β v)| ≤ (2 * ε + ∫ w in B, (d w : ℝ) + (c w : ℝ) ∂ρ) * F * G`. -/
theorem abs_covariance_condLaw5_le_of_good_bad (β : ℝ) (v : Block d N × Fin d → SU2)
    (q r : Block d N)
    (ρ : Measure (((EL d s N q → SU2) × (EL d s N r → SU2)) ×
      ((EL d s N q → SU2) × (EL d s N r → SU2))))
    (d_rep c_rep : (((EL d s N q → SU2) × (EL d s N r → SU2)) ×
      ((EL d s N q → SU2) × (EL d s N r → SU2))) → ℝ≥0)
    (hd : Measurable d_rep) (hc : Measurable c_rep)
    (di : Integrable (fun w => (d_rep w : ℝ)) ρ)
    (ci : Integrable (fun w => (c_rep w : ℝ)) ρ)
    (hD : (twoExteriorJointLaw β v q r).prod (twoExteriorJointLaw β v q r) =
      ρ.withDensity (fun w => (d_rep w : ℝ≥0∞)))
    (hC : Measure.map cross ((twoExteriorJointLaw β v q r).prod (twoExteriorJointLaw β v q r)) =
      ρ.withDensity (fun w => (c_rep w : ℝ≥0∞)))
    {B : Set (((EL d s N q → SU2) × (EL d s N r → SU2)) ×
      ((EL d s N q → SU2) × (EL d s N r → SU2)))}
    (hB : MeasurableSet B) {ε : ℝ} (hε : 0 ≤ ε)
    (hgood : ∀ w ∉ B, |(d_rep w : ℝ) - (c_rep w : ℝ)| ≤
      ε * ((d_rep w : ℝ) + (c_rep w : ℝ)))
    (U V : (Link d s N → SU2) → ℝ)
    (hUm : Measurable U) (hVm : Measurable V)
    (hUl : IsTouchingExteriorTest q U) (hVl : IsTouchingExteriorTest r V)
    (F G : ℝ) (hUb : ∀ W, |U W| ≤ F) (hVb : ∀ W, |V W| ≤ G) :
    |covariance U V (condLaw5 β v)| ≤
      (2 * ε + ∫ w in B, (d_rep w : ℝ) + (c_rep w : ℝ) ∂ρ) * F * G := by
  have hF0 : 0 ≤ F := (abs_nonneg (U (fun _ => 1))).trans (hUb (fun _ => 1))
  have hG0 : 0 ≤ G := (abs_nonneg (V (fun _ => 1))).trans (hVb (fun _ => 1))
  have htail0 : 0 ≤ ∫ w in B, (d_rep w : ℝ) + (c_rep w : ℝ) ∂ρ :=
    setIntegral_nonneg hB fun w _ => add_nonneg NNReal.zero_le_coe NNReal.zero_le_coe
  rcases hF0.eq_or_lt with rfl | hFpos
  · have hU0 : U = fun _ => 0 := funext fun W => abs_nonpos_iff.mp (hUb W)
    subst hU0; simp
  rcases hG0.eq_or_lt with rfl | hGpos
  · have hV0 : V = fun _ => 0 := funext fun W => abs_nonpos_iff.mp (hVb W)
    subst hV0; simp
  set ν : Measure ((EL d s N q → SU2) × (EL d s N r → SU2)) :=
    twoExteriorJointLaw (d := d) (s := s) (N := N) β v q r
  set f : (EL d s N q → SU2) → ℝ := fun e => U (extSection v q e) / F
  set g : (EL d s N r → SU2) → ℝ := fun e => V (extSection v r e) / G
  have hf : Measurable f := (hUm.comp (measurable_extSection v q)).div_const F
  have hg : Measurable g := (hVm.comp (measurable_extSection v r)).div_const G
  have hfb : ∀ e, |f e| ≤ 1 := fun e => by
    simp only [f, abs_div, abs_of_pos hFpos]
    exact (div_le_one hFpos).mpr (hUb _)
  have hgb : ∀ e, |g e| ≤ 1 := fun e => by
    simp only [g, abs_div, abs_of_pos hGpos]
    exact (div_le_one hGpos).mpr (hVb _)
  have hmain := abs_covariance_le_of_good_bad ν f g hf hg hfb hgb ρ d_rep c_rep hd hc di ci
    hD hC hB hε hgood
  have hcov : covariance U V (condLaw5 β v) =
      F * G * ((∫ z, f z.1 * g z.2 ∂ν) - (∫ z, f z.1 ∂ν) * (∫ z, g z.2 ∂ν)) := by
    rw [covariance_condLaw5_eq_twoExteriorJointLaw β v q r U V hUm hVm hUl hVl F G hUb hVb]
    have h1 : ∫ z, f z.1 * g z.2 ∂ν =
        (∫ z, U (extSection v q z.1) * V (extSection v r z.2) ∂ν) / (F * G) := by
      simp only [f, g, div_mul_div_comm, integral_div]
    have h2 : ∫ z, f z.1 ∂ν = (∫ z, U (extSection v q z.1) ∂ν) / F := by
      simp only [f, integral_div]
    have h3 : ∫ z, g z.2 ∂ν = (∫ z, V (extSection v r z.2) ∂ν) / G := by
      simp only [g, integral_div]
    rw [h1, h2, h3]
    have hFne : F ≠ 0 := hFpos.ne'
    have hGne : G ≠ 0 := hGpos.ne'
    field_simp
    ring
  rw [hcov, abs_mul, abs_of_pos (mul_pos hFpos hGpos)]
  have hmul := mul_le_mul_of_nonneg_left hmain (mul_pos hFpos hGpos).le
  linarith

/-- For any crossing-invariant exceptional set `B`, the replica-sum tail integral equals exactly
    twice the direct independent-replica probability `2 * ((ν.prod ν) B).toReal`. -/
theorem setIntegral_replica_sum_eq_two_mul_prob_of_cross_invariant
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure (X × Y)) [IsProbabilityMeasure ν]
    (ρ : Measure ((X × Y) × (X × Y)))
    (d_rep c_rep : (X × Y) × (X × Y) → ℝ≥0)
    (hd : Measurable d_rep) (hc : Measurable c_rep)
    (di : Integrable (fun w => (d_rep w : ℝ)) ρ)
    (ci : Integrable (fun w => (c_rep w : ℝ)) ρ)
    (hD : ν.prod ν = ρ.withDensity (fun w => (d_rep w : ℝ≥0∞)))
    (hC : Measure.map cross (ν.prod ν) = ρ.withDensity (fun w => (c_rep w : ℝ≥0∞)))
    {B : Set ((X × Y) × (X × Y))} (hB : MeasurableSet B)
    (hInv : ∀ w, cross w ∈ B ↔ w ∈ B) :
    ∫ w in B, (d_rep w : ℝ) + (c_rep w : ℝ) ∂ρ = 2 * ((ν.prod ν) B).toReal := by
  have hadd : ∫ w in B, (d_rep w : ℝ) + (c_rep w : ℝ) ∂ρ =
      (∫ w in B, (d_rep w : ℝ) ∂ρ) + ∫ w in B, (c_rep w : ℝ) ∂ρ :=
    integral_add di.integrableOn ci.integrableOn
  have hEval : ∀ (m : Measure ((X × Y) × (X × Y))) (s : (X × Y) × (X × Y) → ℝ≥0),
      Measurable s → m = ρ.withDensity (fun w => (s w : ℝ≥0∞)) →
      ∫ w in B, (s w : ℝ) ∂ρ = (m B).toReal := by
    intro m s hs hm
    rw [← integral_indicator hB]
    have hpt : ∀ w, B.indicator (fun z => (s z : ℝ)) w =
        (s w : ℝ) * B.indicator (1 : ((X × Y) × (X × Y)) → ℝ) w := by
      intro w
      by_cases hw : w ∈ B
      · simp [Set.indicator_of_mem hw]
      · simp [Set.indicator_of_notMem hw]
    simp_rw [hpt]
    have hsmul : ∫ w, (s w : ℝ) * B.indicator (1 : ((X × Y) × (X × Y)) → ℝ) w ∂ρ =
        ∫ w, B.indicator (1 : ((X × Y) × (X × Y)) → ℝ) w ∂ρ.withDensity (fun w => (s w : ℝ≥0∞)) := by
      rw [integral_withDensity_eq_integral_smul hs]
      rfl
    rw [hsmul, ← hm, integral_indicator_one hB, Measure.real_def]
  rw [hadd, hEval (ν.prod ν) d_rep hd hD, hEval (Measure.map cross (ν.prod ν)) c_rep hc hC,
    crossed_measure_eq_on_invariant ν hB hInv]
  ring

/-- **Direct `BulkInteriorScreeningContract` construction from a good/bad replica bound:**
    Whenever the good/bad seam budget `2 * ε + ∫ w in B, (d_rep w + c_rep w) ∂ρ` lies strictly
    below `bulkScreeningThreshold` (`1 / 24`), we obtain a full `BulkInteriorScreeningContract`
    on `condLaw5 β v`, immediately giving `< (1 / 24) * F * G` separated-block covariance decay. -/
noncomputable def bulkInteriorScreeningContract_of_good_bad (β : ℝ)
    (v : Block d N × Fin d → SU2) (q r : Block d N) (hSep : ¬ InCollar q r)
    (ρ : Measure (((EL d s N q → SU2) × (EL d s N r → SU2)) ×
      ((EL d s N q → SU2) × (EL d s N r → SU2))))
    (d_rep c_rep : (((EL d s N q → SU2) × (EL d s N r → SU2)) ×
      ((EL d s N q → SU2) × (EL d s N r → SU2))) → ℝ≥0)
    (hd : Measurable d_rep) (hc : Measurable c_rep)
    (di : Integrable (fun w => (d_rep w : ℝ)) ρ)
    (ci : Integrable (fun w => (c_rep w : ℝ)) ρ)
    (hD : (twoExteriorJointLaw β v q r).prod (twoExteriorJointLaw β v q r) =
      ρ.withDensity (fun w => (d_rep w : ℝ≥0∞)))
    (hC : Measure.map cross ((twoExteriorJointLaw β v q r).prod (twoExteriorJointLaw β v q r)) =
      ρ.withDensity (fun w => (c_rep w : ℝ≥0∞)))
    {B : Set (((EL d s N q → SU2) × (EL d s N r → SU2)) ×
      ((EL d s N q → SU2) × (EL d s N r → SU2)))}
    (hB : MeasurableSet B) {ε : ℝ} (hε : 0 ≤ ε)
    (hgood : ∀ w ∉ B, |(d_rep w : ℝ) - (c_rep w : ℝ)| ≤
      ε * ((d_rep w : ℝ) + (c_rep w : ℝ)))
    (hlt : 2 * ε + ∫ w in B, (d_rep w : ℝ) + (c_rep w : ℝ) ∂ρ < bulkScreeningThreshold) :
    BulkInteriorScreeningContract d s N β v q r where
  hSep := hSep
  c_scr := 2 * ε + ∫ w in B, (d_rep w : ℝ) + (c_rep w : ℝ) ∂ρ
  hc_nonneg := by
    have htail0 : 0 ≤ ∫ w in B, (d_rep w : ℝ) + (c_rep w : ℝ) ∂ρ :=
      setIntegral_nonneg hB fun w _ => add_nonneg NNReal.zero_le_coe NNReal.zero_le_coe
    linarith
  hc_lt := hlt
  hMix := fun U V hUm hVm hUl hVl F G hUb hVb =>
    abs_covariance_condLaw5_le_of_good_bad β v q r ρ d_rep c_rep hd hc di ci hD hC hB hε
      hgood U V hUm hVm hUl hVl F G hUb hVb

/-- **Two-sided cross-ratio + crossing-invariant exceptional set → `BulkInteriorScreeningContract`:**
    Combines `relative_defect_le_of_crossRatio` (no division by densities!) and
    `crossed_measure_eq_on_invariant`: if the crossed/direct densities agree within a factor
    `t ≥ 1` on `Bᶜ`, `B` is crossing-invariant, and
    `2 * ((t - 1) / (t + 1)) + 2 * ((ν.prod ν) B).toReal < 1 / 24`, then
    `BulkInteriorScreeningContract d s N β v q r` holds directly on `condLaw5 β v`. -/
noncomputable def bulkInteriorScreeningContract_of_crossRatio_invariant (β : ℝ)
    (v : Block d N × Fin d → SU2) (q r : Block d N) (hSep : ¬ InCollar q r)
    (ρ : Measure (((EL d s N q → SU2) × (EL d s N r → SU2)) ×
      ((EL d s N q → SU2) × (EL d s N r → SU2))))
    (d_rep c_rep : (((EL d s N q → SU2) × (EL d s N r → SU2)) ×
      ((EL d s N q → SU2) × (EL d s N r → SU2))) → ℝ≥0)
    (hd : Measurable d_rep) (hc : Measurable c_rep)
    (di : Integrable (fun w => (d_rep w : ℝ)) ρ)
    (ci : Integrable (fun w => (c_rep w : ℝ)) ρ)
    (hD : (twoExteriorJointLaw β v q r).prod (twoExteriorJointLaw β v q r) =
      ρ.withDensity (fun w => (d_rep w : ℝ≥0∞)))
    (hC : Measure.map cross ((twoExteriorJointLaw β v q r).prod (twoExteriorJointLaw β v q r)) =
      ρ.withDensity (fun w => (c_rep w : ℝ≥0∞)))
    {B : Set (((EL d s N q → SU2) × (EL d s N r → SU2)) ×
      ((EL d s N q → SU2) × (EL d s N r → SU2)))}
    (hB : MeasurableSet B) (hInv : ∀ w, cross w ∈ B ↔ w ∈ B)
    {t : ℝ} (ht : 1 ≤ t)
    (hCR : ∀ w ∉ B, (d_rep w : ℝ) ≤ t * (c_rep w : ℝ) ∧ (c_rep w : ℝ) ≤ t * (d_rep w : ℝ))
    (hlt : 2 * ((t - 1) / (t + 1)) +
        2 * (((twoExteriorJointLaw β v q r).prod (twoExteriorJointLaw β v q r)) B).toReal <
      bulkScreeningThreshold) :
    BulkInteriorScreeningContract d s N β v q r := by
  have hε : 0 ≤ (t - 1) / (t + 1) := div_nonneg (by linarith) (by linarith)
  have hgood : ∀ w ∉ B, |(d_rep w : ℝ) - (c_rep w : ℝ)| ≤
      ((t - 1) / (t + 1)) * ((d_rep w : ℝ) + (c_rep w : ℝ)) := fun w hw =>
    relative_defect_le_of_crossRatio ht (hCR w hw).1 (hCR w hw).2
  have htail := setIntegral_replica_sum_eq_two_mul_prob_of_cross_invariant
    (twoExteriorJointLaw β v q r) ρ d_rep c_rep hd hc di ci hD hC hB hInv
  exact bulkInteriorScreeningContract_of_good_bad β v q r hSep ρ d_rep c_rep hd hc di ci hD hC
    hB hε hgood (by linarith)

/-- Concrete rational witness: a 1% cross-ratio fluctuation (`t ≤ 101/100`) on the typical set
    and a 1% exceptional-set probability (`p_bad ≤ 1/100`) strictly satisfy the `1 / 24` bulk
    screening threshold (`2 * (1/201) + 2/100 = 602/20100 < 1/24`). -/
theorem good_bad_crossRatio_threshold_witness {t p_bad : ℝ}
    (ht1 : 1 ≤ t) (ht : t ≤ 101 / 100) (hp : p_bad ≤ 1 / 100) :
    2 * ((t - 1) / (t + 1)) + 2 * p_bad < bulkScreeningThreshold := by
  have hden : 0 < t + 1 := by linarith
  have hfrac : (t - 1) / (t + 1) ≤ 1 / 201 := by
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 201)]
    linarith
  unfold bulkScreeningThreshold
  linarith

end AveragedSeamBridge

-- ============================================================================
-- Section 2: Harris Weighted Contraction Stage 2 on Gauge-Configuration Kernels
-- ============================================================================

section HarrisGaugeKernel

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-- The Wilson action defect `wilsonDev` is automatically integrable under every Markov kernel
    on `Link d s N → SU2`, because `0 ≤ wilsonDev W ≤ wdMax d s N`. -/
theorem integrable_wilsonDev_of_isMarkovKernel
    (κ : Kernel (Link d s N → SU2) (Link d s N → SU2)) [IsMarkovKernel κ]
    (W : Link d s N → SU2) :
    Integrable (wilsonDev (d := d) (s := s) (N := N)) (κ W) := by
  refine Integrable.of_bound continuous_wilsonDev.measurable.aestronglyMeasurable
    (wdMax d s N) (ae_of_all _ fun U => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (wilsonDev_nonneg U)]
  exact wilsonDev_le U

/-- **Hairer–Mattingly two-point contraction for any gauge-configuration Markov kernel with
    Lyapunov small-field defect `V := wilsonDev`:**
    Requires minorization ONLY on the small-field sublevel set `{W | wilsonDev W ≤ R}` and a
    Lyapunov drift `∫ wilsonDev ∂(κ W) ≤ γ * wilsonDev W + K`; discharges nonnegativity and
    integrability of `wilsonDev` automatically. -/
theorem gaugeKernel_harris_two_point_contraction
    (κ : Kernel (Link d s N → SU2) (Link d s N → SU2)) [IsMarkovKernel κ]
    (γ K : ℝ) (hK : 0 ≤ K)
    (hdrift : ∀ W, ∫ U, wilsonDev U ∂(κ W) ≤ γ * wilsonDev W + K)
    (R : ℝ) (hR : 0 < R) (α : ℝ) (hα : 0 ≤ α)
    (ν : Measure (Link d s N → SU2)) [IsProbabilityMeasure ν]
    (hmin : ∀ W, wilsonDev W ≤ R → ∀ A, MeasurableSet A → ENNReal.ofReal α * ν A ≤ κ W A)
    (β_hm γ₀ ᾱ : ℝ) (hβ : 0 ≤ β_hm) (hγ₀R : γ * R + 2 * K ≤ γ₀ * R)
    (hᾱ₁ : 1 - α + β_hm * K ≤ ᾱ) (hᾱ₂ : 2 + β_hm * γ₀ * R ≤ ᾱ * (2 + β_hm * R))
    (hγ₀ᾱ : γ₀ ≤ ᾱ)
    (φ : (Link d s N → SU2) → ℝ) (hφm : Measurable φ)
    (hφ : ∀ U, |φ U| ≤ 1 + β_hm * wilsonDev U) (W W' : Link d s N → SU2) :
    |∫ U, φ U ∂(κ W) - ∫ U, φ U ∂(κ W')| ≤
      ᾱ * ((1 + β_hm * wilsonDev W) + (1 + β_hm * wilsonDev W')) :=
  harris_pair_bound_kernel κ wilsonDev wilsonDev_nonneg
    (integrable_wilsonDev_of_isMarkovKernel κ) γ K hK hdrift R hR α hα ν hmin
    β_hm γ₀ ᾱ hβ hγ₀R hᾱ₁ hᾱ₂ hγ₀ᾱ φ hφm hφ W W'

/-- **Canonical Hairer–Mattingly choice on `Link d s N → SU2` with `V := wilsonDev`:**
    Given drift `γ < 1`, `K > 0`, small-field radius `R > 2K / (1 - γ)`, and small-field
    minorization `α > 0`, the canonical rate
    `ᾱ = hmAlphaBar α (α / 2) ((1 + γ + 2 * K / R) / 2) R (hmBeta (α / 2) K)`
    satisfies `ᾱ < 1` and yields strict weighted two-point contraction for all measurable
    observables with `|φ U| ≤ 1 + hmBeta (α / 2) K * wilsonDev U`. -/
theorem gaugeKernel_harris_canonical_contraction
    (κ : Kernel (Link d s N → SU2) (Link d s N → SU2)) [IsMarkovKernel κ]
    (γ K : ℝ) (hγ : γ < 1) (hK : 0 < K)
    (hdrift : ∀ W, ∫ U, wilsonDev U ∂(κ W) ≤ γ * wilsonDev W + K)
    (R : ℝ) (hR : 2 * K / (1 - γ) < R) (α : ℝ) (hα : 0 < α)
    (ν : Measure (Link d s N → SU2)) [IsProbabilityMeasure ν]
    (hmin : ∀ W, wilsonDev W ≤ R → ∀ A, MeasurableSet A → ENNReal.ofReal α * ν A ≤ κ W A) :
    let β_hm := hmBeta (α / 2) K
    let γ₀ := (1 + γ + 2 * K / R) / 2
    let ᾱ := hmAlphaBar α (α / 2) γ₀ R β_hm
    ᾱ < 1 ∧
      ∀ (φ : (Link d s N → SU2) → ℝ), Measurable φ →
        (∀ U, |φ U| ≤ 1 + β_hm * wilsonDev U) →
        ∀ W W' : Link d s N → SU2,
          |∫ U, φ U ∂(κ W) - ∫ U, φ U ∂(κ W')| ≤
            ᾱ * ((1 + β_hm * wilsonDev W) + (1 + β_hm * wilsonDev W')) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hRpos : 0 < R := lt_of_le_of_lt (div_nonneg (by linarith) h1γ.le) hR
  have hlt1 : γ + 2 * K / R < 1 := by
    have h2 : 2 * K < R * (1 - γ) := (div_lt_iff₀ h1γ).1 hR
    have : 2 * K / R < 1 - γ := by rw [div_lt_iff₀ hRpos]; linarith
    linarith
  set β_hm := hmBeta (α / 2) K with hβdef
  set γ₀ := (1 + γ + 2 * K / R) / 2 with hγ₀def
  set ᾱ := hmAlphaBar α (α / 2) γ₀ R β_hm with hᾱdef
  have hβpos : 0 < β_hm := div_pos (by linarith) hK
  have hβK : β_hm * K = α / 2 := by rw [hβdef, hmBeta]; field_simp
  have hRβ : 0 < R * β_hm := mul_pos hRpos hβpos
  have hden : 0 < 2 + R * β_hm := by linarith
  have hγ₀_gt : γ + 2 * K / R < γ₀ := by linarith
  have hγ₀_lt1 : γ₀ < 1 := by linarith
  have hγ₀R : γ * R + 2 * K ≤ γ₀ * R := by
    have : 2 * K / R * R = 2 * K := by field_simp
    nlinarith
  have hγ₀frac : γ₀ ≤ (2 + R * β_hm * γ₀) / (2 + R * β_hm) := by
    rw [le_div_iff₀ hden]; nlinarith
  have hmax2 : (2 + R * β_hm * γ₀) / (2 + R * β_hm) ≤ ᾱ := le_max_right _ _
  have hᾱ₁ : 1 - α + β_hm * K ≤ ᾱ := by
    rw [hβK]
    exact (le_of_eq (by ring)).trans (le_max_left _ _)
  have hᾱ₂ : 2 + β_hm * γ₀ * R ≤ ᾱ * (2 + β_hm * R) := by
    have hfrac : (2 + R * β_hm * γ₀) / (2 + R * β_hm) * (2 + R * β_hm) = 2 + R * β_hm * γ₀ := by
      field_simp
    nlinarith [mul_le_mul_of_nonneg_right hmax2 hden.le]
  refine ⟨?_, fun φ hφm hφ W W' => ?_⟩
  · rw [hmAlphaBar]
    refine max_lt (by linarith) ?_
    rw [div_lt_one hden]; nlinarith
  · exact gaugeKernel_harris_two_point_contraction κ γ K hK.le hdrift R hRpos α hα.le ν hmin
      β_hm γ₀ ᾱ hβpos.le hγ₀R hᾱ₁ hᾱ₂ (hγ₀frac.trans hmax2) φ hφm hφ W W'

/-- Specialization of `gaugeKernel_harris_two_point_contraction` to unit-bounded observables
    (`|φ U| ≤ 1`) evaluated on two small-field configurations (`wilsonDev W ≤ R`,
    `wilsonDev W' ≤ R`). -/
theorem gaugeKernel_harris_smallField_osc_bound
    (κ : Kernel (Link d s N → SU2) (Link d s N → SU2)) [IsMarkovKernel κ]
    (γ K : ℝ) (hK : 0 ≤ K)
    (hdrift : ∀ W, ∫ U, wilsonDev U ∂(κ W) ≤ γ * wilsonDev W + K)
    (R : ℝ) (hR : 0 < R) (α : ℝ) (hα : 0 ≤ α)
    (ν : Measure (Link d s N → SU2)) [IsProbabilityMeasure ν]
    (hmin : ∀ W, wilsonDev W ≤ R → ∀ A, MeasurableSet A → ENNReal.ofReal α * ν A ≤ κ W A)
    (β_hm γ₀ ᾱ : ℝ) (hβ : 0 ≤ β_hm) (hᾱ0 : 0 ≤ ᾱ) (hγ₀R : γ * R + 2 * K ≤ γ₀ * R)
    (hᾱ₁ : 1 - α + β_hm * K ≤ ᾱ) (hᾱ₂ : 2 + β_hm * γ₀ * R ≤ ᾱ * (2 + β_hm * R))
    (hγ₀ᾱ : γ₀ ≤ ᾱ)
    (φ : (Link d s N → SU2) → ℝ) (hφm : Measurable φ) (hφ : ∀ U, |φ U| ≤ 1)
    {W W' : Link d s N → SU2} (hW : wilsonDev W ≤ R) (hW' : wilsonDev W' ≤ R) :
    |∫ U, φ U ∂(κ W) - ∫ U, φ U ∂(κ W')| ≤ 2 * ᾱ * (1 + β_hm * R) := by
  have hφw : ∀ U, |φ U| ≤ 1 + β_hm * wilsonDev U := fun U =>
    (hφ U).trans (by nlinarith [wilsonDev_nonneg U])
  have h := gaugeKernel_harris_two_point_contraction κ γ K hK hdrift R hR α hα ν hmin
    β_hm γ₀ ᾱ hβ hγ₀R hᾱ₁ hᾱ₂ hγ₀ᾱ φ hφm hφw W W'
  nlinarith [mul_le_mul_of_nonneg_left hW hβ, mul_le_mul_of_nonneg_left hW' hβ]

end HarrisGaugeKernel

-- ============================================================================
-- Section 3: Good-Exterior Shell Mixture & Multi-Shell Crossing of `1 / 24`
-- ============================================================================

section GoodExteriorMixture

variable {S Ξ : Type*} [Fintype S] [DecidableEq S] [Fintype Ξ]

/-- **Good-exterior Dobrushin contraction:**
    When a coarse-block update `mixture ρ Q` mixes over revealed exterior environments `ξ ~ ρ`,
    and minorization `α * ν ξ y ≤ Q ξ x y` holds ONLY on a good-exterior event `G` with
    probability `∑ ξ ∈ G, ρ ξ ≥ p` (with zero minorization assumed on bad exteriors `Gᶜ`),
    the one-step Dobrushin TV contraction coefficient is at most `1 - p * α`. -/
theorem good_exterior_mixture_dobrushin_le
    (ρ : Ξ → ℝ) (hρ0 : ∀ ξ, 0 ≤ ρ ξ) (hρ1 : ∑ ξ, ρ ξ = 1)
    (Q : Ξ → Matrix S S ℝ) (hQ : ∀ ξ, Q ξ ∈ Matrix.rowStochastic ℝ S)
    (G : Finset Ξ) (p α : ℝ) (hα : 0 ≤ α) (hp : p ≤ ∑ ξ ∈ G, ρ ξ)
    (ν : Ξ → S → ℝ) (hν1 : ∀ ξ, ∑ y, ν ξ y = 1)
    (hmin : ∀ ξ ∈ G, ∀ x y, α * ν ξ y ≤ Q ξ x y) (x x' : S) :
    (1 / 2) * ∑ w, |mixture ρ Q x w - mixture ρ Q x' w| ≤ 1 - p * α :=
  good_event_dobrushin ρ hρ0 hρ1 Q hQ G p α hα hp ν hν1 hmin x x'

/-- Single-step good-exterior crossing of `bulkScreeningThreshold = 1 / 24`:
    whenever `23 / 24 < p * α`, the one-step Dobrushin contraction is strictly `< 1 / 24`. -/
theorem good_exterior_mixture_dobrushin_lt_bulkThreshold
    (ρ : Ξ → ℝ) (hρ0 : ∀ ξ, 0 ≤ ρ ξ) (hρ1 : ∑ ξ, ρ ξ = 1)
    (Q : Ξ → Matrix S S ℝ) (hQ : ∀ ξ, Q ξ ∈ Matrix.rowStochastic ℝ S)
    (G : Finset Ξ) (p α : ℝ) (hα : 0 ≤ α) (hp : p ≤ ∑ ξ ∈ G, ρ ξ)
    (ν : Ξ → S → ℝ) (hν1 : ∀ ξ, ∑ y, ν ξ y = 1)
    (hmin : ∀ ξ ∈ G, ∀ x y, α * ν ξ y ≤ Q ξ x y)
    (hpa : 23 / 24 < p * α) (x x' : S) :
    (1 / 2) * ∑ w, |mixture ρ Q x w - mixture ρ Q x' w| < bulkScreeningThreshold := by
  have h := good_exterior_mixture_dobrushin_le ρ hρ0 hρ1 Q hQ G p α hα hp ν hν1 hmin x x'
  unfold bulkScreeningThreshold
  linarith

/-- **Multi-shell (`k`-step) good-exterior TV contraction:**
    Iterating `k` good-exterior mixture shell updates contracts total variation by
    `(1 - p * α) ^ k`, even when bad-exterior environments (`Gᶜ`) have zero minorization. -/
theorem good_exterior_mixture_iterated_tv_contraction
    (ρ : Ξ → ℝ) (hρ0 : ∀ ξ, 0 ≤ ρ ξ) (hρ1 : ∑ ξ, ρ ξ = 1)
    (Q : Ξ → Matrix S S ℝ) (hQ : ∀ ξ, Q ξ ∈ Matrix.rowStochastic ℝ S)
    (G : Finset Ξ) (p α : ℝ) (hα : 0 ≤ α) (hp : p ≤ ∑ ξ ∈ G, ρ ξ)
    (hpa1 : p * α ≤ 1)
    (ν : Ξ → S → ℝ) (hν1 : ∀ ξ, ∑ y, ν ξ y = 1)
    (hmin : ∀ ξ ∈ G, ∀ x y, α * ν ξ y ≤ Q ξ x y)
    (μ : S → ℝ) (hμ : ∑ x, μ x = 0) :
    ∀ k : ℕ, ∑ y, |(μ ᵥ* (mixture ρ Q) ^ k) y| ≤ (1 - p * α) ^ k * ∑ x, |μ x| := by
  have hP1 : ∀ i, ∑ j, mixture ρ Q i j = 1 :=
    Matrix.sum_row_of_mem_rowStochastic (mixture_rowStochastic ρ hρ0 hρ1 Q hQ)
  have hsum : ∀ k : ℕ, ∑ x, (μ ᵥ* (mixture ρ Q) ^ k) x = 0 := by
    intro k
    induction k with
    | zero => simp [hμ]
    | succ k ih =>
      rw [pow_succ, ← vecMul_vecMul, sum_vecMul (mixture ρ Q) hP1, ih]
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← vecMul_vecMul, pow_succ']
    have hstep := good_event_minorization_contraction ρ hρ0 hρ1 Q hQ G p α hα hp ν hν1 hmin
      (μ ᵥ* (mixture ρ Q) ^ k) (hsum k)
    calc ∑ y, |((μ ᵥ* (mixture ρ Q) ^ k) ᵥ* mixture ρ Q) y|
        ≤ (1 - p * α) * ∑ x, |(μ ᵥ* (mixture ρ Q) ^ k) x| := hstep
      _ ≤ (1 - p * α) * ((1 - p * α) ^ k * ∑ x, |μ x|) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (1 - p * α) * (1 - p * α) ^ k * ∑ x, |μ x| := by ring

/-- Concrete 3-shell good-exterior witness crossing `bulkScreeningThreshold = 1 / 24`:
    good-exterior probability `p ≥ 9/10` and good-set minorization `α ≥ 3/4` give
    `(1 - p * α) ^ 3 ≤ (13 / 40) ^ 3 = 2197 / 64000 < 1 / 24`. -/
theorem good_exterior_three_shell_witness {p α : ℝ}
    (hp : 9 / 10 ≤ p) (hα : 3 / 4 ≤ α) (hpa1 : p * α ≤ 1) :
    (1 - p * α) ^ 3 < bulkScreeningThreshold := by
  have h1 : 1 - p * α ≤ 13 / 40 := by nlinarith
  have h0 : 0 ≤ 1 - p * α := by linarith
  have hpow : (1 - p * α) ^ 3 ≤ (13 / 40 : ℝ) ^ 3 :=
    pow_le_pow_left₀ h0 h1 3
  unfold bulkScreeningThreshold
  linarith [show ((13 / 40 : ℝ) ^ 3) < 1 / 24 by norm_num]

/-- Concrete 7-shell good-exterior witness crossing `bulkScreeningThreshold = 1 / 24`:
    even modest good-exterior probability `p ≥ 3/4` and good-set minorization `α ≥ 1/2` give
    `(1 - p * α) ^ 7 ≤ (5 / 8) ^ 7 = 78125 / 2097152 < 1 / 24`. -/
theorem good_exterior_seven_shell_witness {p α : ℝ}
    (hp : 3 / 4 ≤ p) (hα : 1 / 2 ≤ α) (hpa1 : p * α ≤ 1) :
    (1 - p * α) ^ 7 < bulkScreeningThreshold := by
  have h1 : 1 - p * α ≤ 5 / 8 := by nlinarith
  have h0 : 0 ≤ 1 - p * α := by linarith
  have hpow : (1 - p * α) ^ 7 ≤ (5 / 8 : ℝ) ^ 7 :=
    pow_le_pow_left₀ h0 h1 7
  unfold bulkScreeningThreshold
  linarith [show ((5 / 8 : ℝ) ^ 7) < 1 / 24 by norm_num]

end GoodExteriorMixture

#print axioms twoExteriorJointLaw
#print axioms touchingExteriorTest_eq_comp_extOf
#print axioms covariance_condLaw5_eq_twoExteriorJointLaw
#print axioms abs_covariance_condLaw5_le_of_good_bad
#print axioms setIntegral_replica_sum_eq_two_mul_prob_of_cross_invariant
#print axioms bulkInteriorScreeningContract_of_good_bad
#print axioms bulkInteriorScreeningContract_of_crossRatio_invariant
#print axioms good_bad_crossRatio_threshold_witness
#print axioms integrable_wilsonDev_of_isMarkovKernel
#print axioms gaugeKernel_harris_two_point_contraction
#print axioms gaugeKernel_harris_canonical_contraction
#print axioms gaugeKernel_harris_smallField_osc_bound
#print axioms good_exterior_mixture_dobrushin_le
#print axioms good_exterior_mixture_dobrushin_lt_bulkThreshold
#print axioms good_exterior_mixture_iterated_tv_contraction
#print axioms good_exterior_three_shell_witness
#print axioms good_exterior_seven_shell_witness

end MathIR.YM.SU2GoodBadEventBulkScreeningBridge
