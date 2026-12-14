/-
  MathIR/YM/BridgeForwardLipschitz.lean
  -------------------------------------
  Chordal-Lipschitz (W₁) Dobrushin contraction on the temporal-gauge 4D SU(2) Wilson slab and
  the resulting volume-uniform transfer-operator contraction on the enlarged window
  `0 < β < √2/7 ≈ 0.2020` (`leanprover/lean4:v4.32.0`, Mathlib).

  Setting.  Reduced temporal-gauge slab `L = slab4DTemporalFixed N hN T hT` (Trunk A: unit
  quaternions, `condExpectLink`, `wilsonCovCan`), chordal distance `chord u v = ‖u − v‖`,
  link-Lipschitz predicate `HasLinkLip f ℓ`:
    `∀ j U u v, |f (U[j ↦ u]) − f (U[j ↦ v])| ≤ ℓ j · chord u v`.
  Transfer side as in `StrongCouplingTransferGap`: `S = spatialTorus3D N`, `E` the
  Perron–Frobenius eigenpair, `T_norm = transferOpNorm E`, `μ = sliceHaar S`.

  Results (all kernel-checked here).
  1. `abs_tiltedExpect_sub_le_of_chordLip`: for staples `W₀ W₁` and continuous `h` with
       `|h u − h v| ≤ L ‖u − v‖`:  `|E_{W₁} h − E_{W₀} h| ≤ (1/(2√2)) · L · ‖W₁ − W₀‖`
     (transport of `SU2WilsonGradientDobrushinMassGap.abs_su2TiltedExpect_sub_le_of_lip`,
     itself resting on the all-coupling tilted bound `Var ≤ L²/2`, through
     `CanonicalSU2WilsonTrunkBridge`).
  2. `tempPlaqStaple_update_sub_le`, `tempLinkStapleSum_update_sub_le`: changing link `j` from
     `u` to `v` moves the staple sum of `i ≠ j` by at most `|β| · shared(i, j) · ‖u − v‖`
     (no diameter factor 2; proof through the exact staple factorization of every plaquette).
  3. `hasLinkLip_condExpectLink_slab`: `HasLinkLip f ℓ` (`ℓ ≥ 0`, `f` continuous) implies
     `HasLinkLip (condExpectLink β L i f) (oscUpdate (gradCoef β L) i ℓ)` with
     `gradCoef β L i j = |β|/(2√2) · shared(i, j)` (`i ≠ j`); row sum `≤ (7/√2)|β|`
     (`gradCoef_row_sum_le`, 14 neighbours).
  4. `hasLinkLipOn_condExpectLink_slab_osc`, `hasLinkLipOn_sweepList_slab`: one sweep over the
     links of a slice turns a continuous `f` with `|f| ≤ M` into a link-Lipschitz function with
     explicit vector (coefficients `|β|/2 · shared(i, j) · M`), so no Lipschitz density argument
     is needed.
  5. `lip_covariance_decay` (generic engine, any `FiniteLattice`): a single-link Lipschitz step
     with nonnegative zero-diagonal matrix `C`, row sums `≤ ρ < 1`, range one for a link metric,
     gives `|Cov(F, G)| ≤ ½ · osc(G) · (Σ ℓ) · ρ^D`.
  6. `slab_lipschitz_covariance_decay`, `lifted_slab_lipschitz_decay`: on the slab, for
     `β ≠ 0`, `7|β| < √2`, continuous slice observables `f` (|f| ≤ M) at slice `a+1` and `g` at
     slice `a+b+2`:
       `|Cov| ≤ ½ · osc(g) · (3N³ · 7|β| M) · ((7/√2)|β|)^b`,
     a constant independent of the slab depths `a, r`.
  7. `lipschitz_slabDecay`: this is `BridgeForwardInterface.SlabDecay hN β ((7/√2)β) f`.
  8. HEADLINE `lipschitz_transfer_gap_physical`: for `N ≥ 3`, `0 < β`, `7β < √2`, and every bounded
     measurable gauge-invariant `φ` with `⟨φ, ψ₀⟩ = 0`:
       `‖T_norm φ‖₂ ≤ (7/√2) β ‖φ‖₂`,
     rate uniform in `N`.  Non-vacuity: `lipschitz_transfer_gap_physical_nonvacuous`.
  9. `one_seventh_lt_sqrt_two_div_seven`, `sqrt_two_div_nine_lt_sqrt_two_div_seven`,
     `one_fifth_in_new_window` (`β = 1/5` is outside the windows `7β < 1` and `9β < √2`, the two
     windows checked at base commit 77fcf781e).

  classification: model_specific_theorem; Category A (strong coupling; the mechanism, a W₁
  Dobrushin argument in the temporal gauge, is classical).
  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").
  Relation to other work.  Commit e556b9a72 (origin/main, not an ancestor of base 77fcf781e)
  proves `SU2UnconditionalW1DobrushinWindowBridge.wilson_4d_slab_full_gauge_invariant_w1_half_exp_decay`,
  covariance decay on the full 4D slab for `0 < |β| < √2/7`, conditional on the tilted Poincaré
  hypothesis `hpoin`; a closed-surface KP window `0 < β ≤ 29/100` (polymer zero-freeness) also
  exists on origin/main.  What is new here is the transfer-operator version of the `√2/7` window,
  unconditional (no `hpoin`), uniform in volume, at base 77fcf781e.

  what_it_does_not_establish:
  - Strong coupling only (`β < √2/7 ≈ 0.202`; physical crossover is near `β ≈ 2.2`).  Nothing at
    intermediate or weak coupling, nothing about a continuum limit.
  - The single-link W₁ Dobrushin method itself cannot pass `β = 2/7` in the temporal gauge (written
    obstruction in FORWARD_REPORT.md: the per-neighbour coefficient is at least `β/4` at a
    configuration with vanishing staple sum); the remaining factor `√2/7 → 2/7` would need the
    sharp transport constant `1/4` in item 1 for every staple.
  - Finite spatial torus for each `N`; uniformity in `N` is of the rate; no infinite-volume
    operator.  Gauge-invariant sector of bounded observables with the repository's `l2Norm`.
-/
import MathIR.YM.BridgeForwardInterface
import MathIR.YM.SU2WilsonGradientDobrushinMassGapBridge
import MathIR.YM.CanonicalSU2WilsonTrunkBridge

set_option maxHeartbeats 400000
set_option autoImplicit false

open MeasureTheory Filter Topology

namespace MathIR.YM.BridgeForwardLipschitz

open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2TiltedS3CovarianceMatrix
open MathIR.YM.SU2WilsonConditionalExpectationOperator
open MathIR.YM.SU2WilsonTemporalGaugeUnconditionalDecay
open MathIR.YM.SU2WilsonS3SharpUnconditionalDecay

noncomputable section

-- ============================================================================
-- Section 1: Chordal-Lipschitz staple sensitivity of the tilted single-link law
-- ============================================================================

section Transport

open MathIR.YM.CanonicalSU2WilsonTrunkBridge

/-- Chordal distance `‖u − v‖` on unit quaternions. -/
def chord (u v : SU2) : ℝ := ‖u.val - v.val‖

lemma chord_nonneg (u v : SU2) : 0 ≤ chord u v := norm_nonneg _

lemma chord_le_two (u v : SU2) : chord u v ≤ 2 := by
  unfold chord
  calc ‖u.val - v.val‖ ≤ ‖u.val‖ + ‖v.val‖ := norm_sub_le _ _
    _ = 2 := by rw [SU2.norm_val, SU2.norm_val]; norm_num

/-- Coordinates of a quaternion as a 4-vector. -/
def quatVec (W : Quaternion ℝ) : Fin 4 → ℝ := ![W.re, W.imI, W.imJ, W.imK]

lemma norm_quat_eq_sqrt (q : Quaternion ℝ) :
    ‖q‖ = Real.sqrt (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) := by
  rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self,
    Real.sqrt_mul_self (norm_nonneg _)]

lemma re_mul_gaugeToPhys (q : SU2Gauge) (W : Quaternion ℝ) :
    ((gaugeToPhys q).val * W).re =
      MathIR.YM.SU2WilsonMeasureAndGauge.SU2.inner4 q (quatVec W) := by
  simp only [gaugeToPhys, Quaternion.re_mul, MathIR.YM.SU2WilsonMeasureAndGauge.SU2.inner4,
    quatVec]
  simp

lemma tiltedZ_eq_su2 (W : Quaternion ℝ) :
    tiltedZ W =
      MathIR.YM.SU2TuranBesselCovarianceAndDoubledMassGap.su2TiltedZ 1 (quatVec W) := by
  unfold tiltedZ MathIR.YM.SU2TuranBesselCovarianceAndDoubledMassGap.su2TiltedZ
  rw [integral_canonicalHaarSU2_eq_su2Haar (fun u => Real.exp ((u.val * W).re))]
  congr 1
  funext q
  rw [re_mul_gaugeToPhys, one_mul]

/-- The repository's two tilted single-link expectations agree under `gaugeToPhys`. -/
lemma tiltedExpect_eq_su2 (W : Quaternion ℝ) (h : SU2 → ℝ) :
    tiltedExpect W h =
      MathIR.YM.SU2TuranBesselCovarianceAndDoubledMassGap.su2TiltedExpect 1 (quatVec W)
        (fun q => h (gaugeToPhys q)) := by
  unfold tiltedExpect MathIR.YM.SU2TuranBesselCovarianceAndDoubledMassGap.su2TiltedExpect
  rw [integral_canonicalHaarSU2_eq_su2Haar (fun u => h u * Real.exp ((u.val * W).re)),
    tiltedZ_eq_su2]
  congr 2
  funext q
  rw [re_mul_gaugeToPhys, one_mul]

lemma chord_gaugeToPhys (a b : SU2Gauge) :
    chord (gaugeToPhys a) (gaugeToPhys b) =
      MathIR.YM.SU2WilsonGradientDobrushinMassGap.su2ChordDist a b := by
  unfold chord MathIR.YM.SU2WilsonGradientDobrushinMassGap.su2ChordDist
    MathIR.YM.SU2WilsonMeasureAndGauge.vec4Norm
    MathIR.YM.SU2TuranBesselCovarianceAndDoubledMassGap.subVec4
  rw [norm_quat_eq_sqrt]
  congr 1
  simp [gaugeToPhys, MathIR.YM.SU2WilsonMeasureAndGauge.SU2.toVec4, Fin.sum_univ_four]
  ring

lemma vec4Norm_quatVec_sub (W₀ W₁ : Quaternion ℝ) :
    MathIR.YM.SU2WilsonMeasureAndGauge.vec4Norm
        (MathIR.YM.SU2TuranBesselCovarianceAndDoubledMassGap.subVec4 (quatVec W₁) (quatVec W₀)) =
      ‖W₁ - W₀‖ := by
  unfold MathIR.YM.SU2WilsonMeasureAndGauge.vec4Norm
    MathIR.YM.SU2TuranBesselCovarianceAndDoubledMassGap.subVec4
  rw [norm_quat_eq_sqrt]
  congr 1
  simp [quatVec, Fin.sum_univ_four]

/-- **Chordal-Lipschitz staple sensitivity of the tilted single-link law** (repository Trunk A
    form).  For every pair of staple quaternions `W₀ W₁` and every continuous `h` with
    `|h u − h v| ≤ L ‖u − v‖`:
      `|E_{W₁} h − E_{W₀} h| ≤ (1 / (2√2)) · L · ‖W₁ − W₀‖`.
    Transported from `SU2WilsonGradientDobrushinMassGap.abs_su2TiltedExpect_sub_le_of_lip`
    (all-coupling tilted variance bound `Var ≤ L²/2`). -/
theorem abs_tiltedExpect_sub_le_of_chordLip (W₀ W₁ : Quaternion ℝ) {h : SU2 → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hh : Continuous h) (hlip : ∀ u v : SU2, |h u - h v| ≤ L * chord u v) :
    |tiltedExpect W₁ h - tiltedExpect W₀ h| ≤ (1 / (2 * Real.sqrt 2)) * L * ‖W₁ - W₀‖ := by
  rw [tiltedExpect_eq_su2, tiltedExpect_eq_su2]
  have hmeas : Measurable (fun q : SU2Gauge => h (gaugeToPhys q)) :=
    hh.measurable.comp su2MeasurableEquiv.measurable
  have key := MathIR.YM.SU2WilsonGradientDobrushinMassGap.abs_su2TiltedExpect_sub_le_of_lip
    1 (quatVec W₀) (quatVec W₁) hL hmeas
    (fun a b => by rw [← chord_gaugeToPhys]; exact hlip _ _)
  rw [abs_one, vec4Norm_quatVec_sub] at key
  exact key

/-- Sup bound for the tilted expectation. -/
lemma abs_tiltedExpect_le (W : Quaternion ℝ) {h : SU2 → ℝ} (hh : Continuous h)
    {C : ℝ} (hC : ∀ u : SU2, |h u| ≤ C) :
    |tiltedExpect W h| ≤ C := by
  have hZpos : 0 < tiltedZ W := tiltedZ_pos W
  have hw : Continuous (fun u : SU2 => Real.exp ((u.val * W).re)) := continuous_tiltedWeight W
  unfold tiltedExpect
  rw [abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos]
  have hint_abs : Integrable (fun u : SU2 => |h u * Real.exp ((u.val * W).re)|) canonicalHaarSU2 :=
    ((hh.mul hw).abs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_rhs : Integrable (fun u : SU2 => C * Real.exp ((u.val * W).re)) canonicalHaarSU2 :=
    (continuous_const.mul hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    |∫ u, h u * Real.exp ((u.val * W).re) ∂canonicalHaarSU2|
        ≤ ∫ u, |h u * Real.exp ((u.val * W).re)| ∂canonicalHaarSU2 := by
          simpa [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm
              (f := fun u : SU2 => h u * Real.exp ((u.val * W).re)) (μ := canonicalHaarSU2))
    _ ≤ ∫ u, C * Real.exp ((u.val * W).re) ∂canonicalHaarSU2 := by
          refine integral_mono hint_abs hint_rhs fun u => ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (hC u) (Real.exp_pos _).le
    _ = C * tiltedZ W := by rw [integral_const_mul]; rfl

end Transport

-- ============================================================================
-- Section 2: Chordal staple shift on the temporal-gauge slab
-- ============================================================================

section Staple

variable (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T)

open MathIR.YM.SU2Wilson4DLatticeGraphDistanceBridge (plaqHasLink)

lemma re_mul_le_norm_mul (x y : Quaternion ℝ) : (x * y).re ≤ ‖x‖ * ‖y‖ := by
  have h1 : |(x * y).re| ≤ ‖x * y‖ := by
    rw [norm_quat_eq_sqrt]
    have hsq : (x * y).re ^ 2 ≤
        (x * y).re ^ 2 + (x * y).imI ^ 2 + (x * y).imJ ^ 2 + (x * y).imK ^ 2 := by
      nlinarith [sq_nonneg (x * y).imI, sq_nonneg (x * y).imJ, sq_nonneg (x * y).imK]
    exact Real.abs_le_sqrt hsq
  rw [← norm_mul]
  exact (le_abs_self _).trans h1

/-- The unit quaternion `star q / ‖q‖` for `q ≠ 0`. -/
def unitStar (q : Quaternion ℝ) (hq : q ≠ 0) : SU2 :=
  ⟨(‖q‖⁻¹ : ℝ) • star q, by
    have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    rw [Quaternion.normSq_eq_norm_mul_self, norm_smul, Quaternion.norm_star, Real.norm_eq_abs,
      abs_inv, abs_norm, inv_mul_cancel₀ hn, one_mul]⟩

lemma re_unitStar_mul (q : Quaternion ℝ) (hq : q ≠ 0) : ((unitStar q hq).val * q).re = ‖q‖ := by
  have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  show ((‖q‖⁻¹ : ℝ) • star q * q).re = ‖q‖
  rw [smul_mul_assoc, Quaternion.star_mul_self, Quaternion.re_smul, Quaternion.re_coe,
    Quaternion.normSq_eq_norm_mul_self, smul_eq_mul]
  field_simp

/-- **Chordal staple shift.**  For a plaquette `p` of the temporal-gauge slab containing two
    distinct links `i, j`, changing link `j` from `u` to `v` moves the staple of `i` by at most
    the chordal distance `‖u − v‖`. -/
theorem tempPlaqStaple_update_sub_le (p : Fin (slab4DTemporalFixed N hN T hT).P)
    {i j : Fin (slab4DTemporalFixed N hN T hT).E} (hij : i ≠ j)
    (hpi : plaqHasLink (slab4DTemporalFixed N hN T hT) p i = true)
    (hpj : plaqHasLink (slab4DTemporalFixed N hN T hT) p j = true)
    (U : GaugeConfig (slab4DTemporalFixed N hN T hT).E) (u v : SU2) :
    ‖(tempPlaqStaple N hN T hT p i (Function.update U j u)).val -
      (tempPlaqStaple N hN T hT p i (Function.update U j v)).val‖ ≤ chord u v := by
  set q := (tempPlaqStaple N hN T hT p i (Function.update U j u)).val -
      (tempPlaqStaple N hN T hT p i (Function.update U j v)).val with hq_def
  have hw : ∀ w : SU2, (w.val * q).re ≤ chord u v := by
    intro w
    have e1 := halfTr_plaqHolonomy_slab4DTemporalFixed_update N hN T hT p i hpi
      (Function.update U j u) w
    have e2 := halfTr_plaqHolonomy_slab4DTemporalFixed_update N hN T hT p i hpi
      (Function.update U j v) w
    rw [Function.update_comm hij.symm u w U] at e1
    rw [Function.update_comm hij.symm v w U] at e2
    have e1' := halfTr_plaqHolonomy_slab4DTemporalFixed_update N hN T hT p j hpj
      (Function.update U i w) u
    have e2' := halfTr_plaqHolonomy_slab4DTemporalFixed_update N hN T hT p j hpj
      (Function.update U i w) v
    set s' := tempPlaqStaple N hN T hT p j (Function.update U i w)
    have hre : (w.val * q).re = ((u.val - v.val) * s'.val).re := by
      rw [hq_def, mul_sub, sub_mul, Quaternion.re_sub, Quaternion.re_sub]
      linarith
    rw [hre]
    calc ((u.val - v.val) * s'.val).re ≤ ‖u.val - v.val‖ * ‖s'.val‖ := re_mul_le_norm_mul _ _
      _ = chord u v := by rw [SU2.norm_val, mul_one]; rfl
  by_cases hq : q = 0
  · rw [hq, norm_zero]; exact chord_nonneg u v
  · have := hw (unitStar q hq)
    rwa [re_unitStar_mul] at this

private lemma tempPlaqStaple_update_of_not_uses'
    (p : Fin (slab4DTemporalFixed N hN T hT).P)
    (i j : Fin (slab4DTemporalFixed N hN T hT).E)
    (hno : plaqHasLink (slab4DTemporalFixed N hN T hT) p j = false)
    (U : GaugeConfig (slab4DTemporalFixed N hN T hT).E) (v : SU2) :
    tempPlaqStaple N hN T hT p i (Function.update U j v) =
      tempPlaqStaple N hN T hT p i U := by
  have hne := (plaqUsesLink_eq_false_iff (slab4DTemporalFixed N hN T hT) p j).mp hno
  cases hpeq : (slabPlaqEquiv N T).symm p with
  | inl _ =>
    simp only [tempPlaqStaple, hpeq]
    rcases hne with ⟨h0, h1, h2, h3⟩
    unfold plaqStaple orientedLink
    simp only [Function.update_of_ne h0, Function.update_of_ne h1,
      Function.update_of_ne h2, Function.update_of_ne h3]
  | inr xtμ =>
    rcases xtμ with ⟨x, t, μ⟩
    simp only [slab4DTemporalFixed, hpeq] at hne
    rcases hne with ⟨h0, h1, _, _⟩
    simp only [tempPlaqStaple, hpeq]
    split_ifs
    · exact congrArg Inv.inv (Function.update_of_ne (f := U) h1 v)
    · exact congrArg Inv.inv (Function.update_of_ne (f := U) h0 v)
    · rfl

/-- **Chordal staple-sum shift:**
    `‖W_i(U[j ↦ u]) − W_i(U[j ↦ v])‖ ≤ |β| · shared(i, j) · ‖u − v‖` for `i ≠ j`. -/
theorem tempLinkStapleSum_update_sub_le (β : ℝ)
    {i j : Fin (slab4DTemporalFixed N hN T hT).E} (hij : i ≠ j)
    (U : GaugeConfig (slab4DTemporalFixed N hN T hT).E) (u v : SU2) :
    ‖tempLinkStapleSum β N hN T hT i (Function.update U j u) -
        tempLinkStapleSum β N hN T hT i (Function.update U j v)‖ ≤
      |β| * (sharedPlaqCount (slab4DTemporalFixed N hN T hT) i j : ℝ) * chord u v := by
  let L := slab4DTemporalFixed N hN T hT
  set U₁ := Function.update U j u
  set U₂ := Function.update U j v
  have hdiff :
      tempLinkStapleSum β N hN T hT i U₁ - tempLinkStapleSum β N hN T hT i U₂ =
        ∑ p ∈ Finset.univ.filter (fun p => plaqHasLink L p i && plaqHasLink L p j),
          β • ((tempPlaqStaple N hN T hT p i U₁).val - (tempPlaqStaple N hN T hT p i U₂).val) := by
    unfold tempLinkStapleSum
    rw [← Finset.sum_sub_distrib]
    have hfilt :
        Finset.univ.filter (fun p : Fin L.P => plaqHasLink L p i && plaqHasLink L p j) =
          (Finset.univ.filter (fun p : Fin L.P => plaqHasLink L p i = true)).filter
            (fun p : Fin L.P => plaqHasLink L p j = true) := by
      ext p; simp [Bool.and_eq_true]
    have hsub_smul :
        ∑ p ∈ Finset.univ.filter (fun p => plaqHasLink L p i),
          (β • (tempPlaqStaple N hN T hT p i U₁).val -
            β • (tempPlaqStaple N hN T hT p i U₂).val) =
        ∑ p ∈ Finset.univ.filter (fun p => plaqHasLink L p i),
          β • ((tempPlaqStaple N hN T hT p i U₁).val -
            (tempPlaqStaple N hN T hT p i U₂).val) :=
      Finset.sum_congr rfl fun p _ => (smul_sub β _ _).symm
    rw [hsub_smul, hfilt]
    symm
    refine Finset.sum_filter_of_ne fun p _ hne => ?_
    by_contra hnot
    have hfalse : plaqHasLink L p j = false := Bool.eq_false_iff.mpr hnot
    have h1 := tempPlaqStaple_update_of_not_uses' N hN T hT p i j hfalse U u
    have h2 := tempPlaqStaple_update_of_not_uses' N hN T hT p i j hfalse U v
    exact hne (by simp [U₁, U₂, h1, h2])
  rw [hdiff]
  calc
    ‖∑ p ∈ Finset.univ.filter (fun p => plaqHasLink L p i && plaqHasLink L p j),
        β • ((tempPlaqStaple N hN T hT p i U₁).val -
          (tempPlaqStaple N hN T hT p i U₂).val)‖
        ≤ ∑ p ∈ Finset.univ.filter (fun p => plaqHasLink L p i && plaqHasLink L p j),
            ‖β • ((tempPlaqStaple N hN T hT p i U₁).val -
              (tempPlaqStaple N hN T hT p i U₂).val)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ Finset.univ.filter (fun p => plaqHasLink L p i && plaqHasLink L p j),
            (|β| * chord u v) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp' := (Finset.mem_filter.mp hp).2
          rw [Bool.and_eq_true] at hp'
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            (tempPlaqStaple_update_sub_le N hN T hT p hij hp'.1 hp'.2 U u v) (abs_nonneg β)
    _ = ((Finset.univ.filter (fun p => plaqHasLink L p i && plaqHasLink L p j)).card : ℝ) *
          (|β| * chord u v) := by simp
    _ = |β| * (sharedPlaqCount L i j : ℝ) * chord u v := by
          have hcard :
              (Finset.univ.filter (fun p => plaqHasLink L p i && plaqHasLink L p j)).card =
                sharedPlaqCount L i j := rfl
          rw [hcard]; ring

end Staple

-- ============================================================================
-- Section 3: Link-Lipschitz seminorms and the two single-link steps
-- ============================================================================

section Steps

/-- Link-wise chordal Lipschitz bound on the links in `R`. -/
def HasLinkLipOn {E : ℕ} (f : GaugeConfig E → ℝ) (ℓ : Fin E → ℝ) (R : Finset (Fin E)) : Prop :=
  ∀ j ∈ R, ∀ (U : GaugeConfig E) (u v : SU2),
    |f (Function.update U j u) - f (Function.update U j v)| ≤ ℓ j * chord u v

/-- Link-wise chordal Lipschitz bound on every link. -/
def HasLinkLip {E : ℕ} (f : GaugeConfig E → ℝ) (ℓ : Fin E → ℝ) : Prop :=
  HasLinkLipOn f ℓ Finset.univ

lemma linkOsc_le_two_mul_of_hasLinkLip {E : ℕ} {f : GaugeConfig E → ℝ} {ℓ : Fin E → ℝ}
    (h : HasLinkLip f ℓ) (j : Fin E) (hℓ : 0 ≤ ℓ j) : linkOsc f j ≤ 2 * ℓ j :=
  linkOsc_le_of_forall j fun U u v =>
    (h j (Finset.mem_univ _) U u v).trans (by nlinarith [chord_le_two u v, chord_nonneg u v])

/-- Gradient Dobrushin coefficients `C_ij = |β| / (2√2) · shared(i, j)` (`i ≠ j`). -/
def gradCoef (β : ℝ) (L : FiniteLattice) : Matrix (Fin L.E) (Fin L.E) ℝ :=
  fun i j => if i = j then 0 else (|β| / (2 * Real.sqrt 2)) * (sharedPlaqCount L i j : ℝ)

lemma gradCoef_nonneg (β : ℝ) (L : FiniteLattice) (i j : Fin L.E) : 0 ≤ gradCoef β L i j := by
  unfold gradCoef; split_ifs
  · exact le_rfl
  · positivity

/-- Oscillation coefficients used to regularize a merely continuous observable. -/
def regCoef (β M : ℝ) (L : FiniteLattice) (i j : Fin L.E) : ℝ :=
  if i = j then 0 else (|β| / 2) * (sharedPlaqCount L i j : ℝ) * M

variable (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T)

open MathIR.YM.SU2WilsonGlauberHeatBathUniformGap (oscUpdate)

/-- **Lipschitz single-link step on the temporal-gauge slab.**  If `f` is continuous and
    link-Lipschitz with vector `ℓ ≥ 0`, then the single-link heat-bath conditional expectation at
    `i` is link-Lipschitz with `oscUpdate (gradCoef β L) i ℓ`
    (`0` at `i`, `ℓ_j + |β|/(2√2) · shared(i, j) · ℓ_i` at `j ≠ i`). -/
theorem hasLinkLip_condExpectLink_slab (β : ℝ) (i : Fin (slab4DTemporalFixed N hN T hT).E)
    {f : GaugeConfig (slab4DTemporalFixed N hN T hT).E → ℝ} (hf : Continuous f)
    {ℓ : Fin (slab4DTemporalFixed N hN T hT).E → ℝ} (hℓ : ∀ j, 0 ≤ ℓ j) (hlip : HasLinkLip f ℓ) :
    HasLinkLip (condExpectLink β (slab4DTemporalFixed N hN T hT) i f)
      (oscUpdate (gradCoef β (slab4DTemporalFixed N hN T hT)) i ℓ) := by
  intro j _ U u v
  unfold oscUpdate
  by_cases hji : j = i
  · subst hji
    rw [condExpectLink_update_self, condExpectLink_update_self, sub_self, abs_zero, if_pos rfl,
      zero_mul]
  · rw [if_neg hji]
    have hij : i ≠ j := Ne.symm hji
    set U₁ := Function.update U j u
    set U₂ := Function.update U j v
    set W₁ := tempLinkStapleSum β N hN T hT i U₁
    set W₂ := tempLinkStapleSum β N hN T hT i U₂
    set g₁ : SU2 → ℝ := fun w => f (Function.update U₁ i w)
    set g₂ : SU2 → ℝ := fun w => f (Function.update U₂ i w)
    have hg₁ : Continuous g₁ := hf.comp (continuous_update_link i U₁)
    have hg₂ : Continuous g₂ := hf.comp (continuous_update_link i U₂)
    rw [condExpectLink_slab4DTemporalFixed_eq_tiltedExpect β N hN T hT i f U₁,
      condExpectLink_slab4DTemporalFixed_eq_tiltedExpect β N hN T hT i f U₂]
    have hterm1 : |tiltedExpect W₁ g₁ - tiltedExpect W₁ g₂| ≤ ℓ j * chord u v := by
      rw [← tiltedExpect_sub W₁ hg₁ hg₂]
      refine abs_tiltedExpect_le W₁ (hg₁.sub hg₂) fun w => ?_
      show |f (Function.update U₁ i w) - f (Function.update U₂ i w)| ≤ ℓ j * chord u v
      simp only [U₁, U₂]
      rw [Function.update_comm hji u w U, Function.update_comm hji v w U]
      exact hlip j (Finset.mem_univ _) (Function.update U i w) u v
    have hterm2 : |tiltedExpect W₁ g₂ - tiltedExpect W₂ g₂| ≤
        (1 / (2 * Real.sqrt 2)) * ℓ i * ‖W₁ - W₂‖ :=
      abs_tiltedExpect_sub_le_of_chordLip W₂ W₁ (hℓ i) hg₂
        (fun w w' => hlip i (Finset.mem_univ _) U₂ w w')
    have hnorm := tempLinkStapleSum_update_sub_le N hN T hT β hij U u v
    have hc := chord_nonneg u v
    have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hcoef : 0 ≤ (1 / (2 * Real.sqrt 2)) * ℓ i := by
      have := hℓ i; positivity
    have h2 : (1 / (2 * Real.sqrt 2)) * ℓ i * ‖W₁ - W₂‖ ≤
        (1 / (2 * Real.sqrt 2)) * ℓ i *
          (|β| * (sharedPlaqCount (slab4DTemporalFixed N hN T hT) i j : ℝ) * chord u v) :=
      mul_le_mul_of_nonneg_left hnorm hcoef
    have htri : |tiltedExpect W₁ g₁ - tiltedExpect W₂ g₂| ≤
        |tiltedExpect W₁ g₁ - tiltedExpect W₁ g₂| + |tiltedExpect W₁ g₂ - tiltedExpect W₂ g₂| := by
      have := abs_add_le (tiltedExpect W₁ g₁ - tiltedExpect W₁ g₂)
        (tiltedExpect W₁ g₂ - tiltedExpect W₂ g₂)
      rwa [sub_add_sub_cancel] at this
    have hgc : gradCoef β (slab4DTemporalFixed N hN T hT) i j =
        (|β| / (2 * Real.sqrt 2)) * (sharedPlaqCount (slab4DTemporalFixed N hN T hT) i j : ℝ) := by
      unfold gradCoef; rw [if_neg hij]
    rw [hgc]
    have hfin : (1 / (2 * Real.sqrt 2)) * ℓ i *
          (|β| * (sharedPlaqCount (slab4DTemporalFixed N hN T hT) i j : ℝ) * chord u v) =
        (|β| / (2 * Real.sqrt 2)) * (sharedPlaqCount (slab4DTemporalFixed N hN T hT) i j : ℝ) *
          ℓ i * chord u v := by
      field_simp
    nlinarith

/-- **Oscillation (regularizing) single-link step on the temporal-gauge slab.**  If `f` is
    continuous with `|f| ≤ M` and link-Lipschitz on `R` with `ℓ ≥ 0`, then the conditional
    expectation at `i` is link-Lipschitz on `insert i R` with `ℓ_j + regCoef β M L i j`. -/
theorem hasLinkLipOn_condExpectLink_slab_osc (β : ℝ)
    (i : Fin (slab4DTemporalFixed N hN T hT).E)
    {f : GaugeConfig (slab4DTemporalFixed N hN T hT).E → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ U, |f U| ≤ M)
    {ℓ : Fin (slab4DTemporalFixed N hN T hT).E → ℝ} (hℓ : ∀ j, 0 ≤ ℓ j)
    {R : Finset (Fin (slab4DTemporalFixed N hN T hT).E)} (hlip : HasLinkLipOn f ℓ R) :
    HasLinkLipOn (condExpectLink β (slab4DTemporalFixed N hN T hT) i f)
      (fun j => ℓ j + regCoef β M (slab4DTemporalFixed N hN T hT) i j) (insert i R) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (fun _ => 1))
  intro j hj U u v
  by_cases hji : j = i
  · subst hji
    rw [condExpectLink_update_self, condExpectLink_update_self, sub_self, abs_zero]
    simp only [regCoef, if_true, add_zero]
    exact mul_nonneg (hℓ j) (chord_nonneg u v)
  · have hjR : j ∈ R := (Finset.mem_insert.mp hj).resolve_left hji
    have hij : i ≠ j := Ne.symm hji
    set U₁ := Function.update U j u
    set U₂ := Function.update U j v
    set W₁ := tempLinkStapleSum β N hN T hT i U₁
    set W₂ := tempLinkStapleSum β N hN T hT i U₂
    set g₁ : SU2 → ℝ := fun w => f (Function.update U₁ i w)
    set g₂ : SU2 → ℝ := fun w => f (Function.update U₂ i w)
    have hg₁ : Continuous g₁ := hf.comp (continuous_update_link i U₁)
    have hg₂ : Continuous g₂ := hf.comp (continuous_update_link i U₂)
    rw [condExpectLink_slab4DTemporalFixed_eq_tiltedExpect β N hN T hT i f U₁,
      condExpectLink_slab4DTemporalFixed_eq_tiltedExpect β N hN T hT i f U₂]
    have hterm1 : |tiltedExpect W₁ g₁ - tiltedExpect W₁ g₂| ≤ ℓ j * chord u v := by
      rw [← tiltedExpect_sub W₁ hg₁ hg₂]
      refine abs_tiltedExpect_le W₁ (hg₁.sub hg₂) fun w => ?_
      show |f (Function.update U₁ i w) - f (Function.update U₂ i w)| ≤ ℓ j * chord u v
      simp only [U₁, U₂]
      rw [Function.update_comm hji u w U, Function.update_comm hji v w U]
      exact hlip j hjR (Function.update U i w) u v
    have hosc : ∀ w w' : SU2, |g₂ w - g₂ w'| ≤ 2 * M := fun w w' => by
      have h1 := hM (Function.update U₂ i w)
      have h2 := hM (Function.update U₂ i w')
      calc |g₂ w - g₂ w'| ≤ |g₂ w| + |g₂ w'| := abs_sub _ _
        _ ≤ 2 * M := by linarith
    have hterm2 := su2_tiltedExpect_linear_shift_le_quarter_norm W₁ W₂ hg₂ hosc
    have hsqrt : Real.sqrt (W₁ - W₂).normSq = ‖W₁ - W₂‖ := by
      rw [Quaternion.normSq_eq_norm_mul_self, Real.sqrt_mul_self (norm_nonneg _)]
    rw [hsqrt] at hterm2
    have hnorm := tempLinkStapleSum_update_sub_le N hN T hT β hij U u v
    have h2 : 1 / 4 * ‖W₁ - W₂‖ * (2 * M) ≤
        1 / 4 * (|β| * (sharedPlaqCount (slab4DTemporalFixed N hN T hT) i j : ℝ) * chord u v) *
          (2 * M) := by
      have := mul_le_mul_of_nonneg_left hnorm (by norm_num : (0 : ℝ) ≤ 1 / 4)
      exact mul_le_mul_of_nonneg_right this (by linarith)
    have htri : |tiltedExpect W₁ g₁ - tiltedExpect W₂ g₂| ≤
        |tiltedExpect W₁ g₁ - tiltedExpect W₁ g₂| + |tiltedExpect W₁ g₂ - tiltedExpect W₂ g₂| := by
      have := abs_add_le (tiltedExpect W₁ g₁ - tiltedExpect W₁ g₂)
        (tiltedExpect W₁ g₂ - tiltedExpect W₂ g₂)
      rwa [sub_add_sub_cancel] at this
    have hrc : regCoef β M (slab4DTemporalFixed N hN T hT) i j =
        (|β| / 2) * (sharedPlaqCount (slab4DTemporalFixed N hN T hT) i j : ℝ) * M := by
      unfold regCoef; rw [if_neg hij]
    show _ ≤ (ℓ j + regCoef β M (slab4DTemporalFixed N hN T hT) i j) * chord u v
    rw [hrc]
    have hfin : 1 / 4 * (|β| * (sharedPlaqCount (slab4DTemporalFixed N hN T hT) i j : ℝ) *
        chord u v) * (2 * M) =
        (|β| / 2) * (sharedPlaqCount (slab4DTemporalFixed N hN T hT) i j : ℝ) * M * chord u v := by
      ring
    nlinarith

end Steps

-- ============================================================================
-- Section 4: Generic Lipschitz Dobrushin engine on any `FiniteLattice`
-- ============================================================================

section Engine

open MathIR.YM.SU2WilsonGlauberHeatBathUniformGap (oscUpdate oscStepOff oscPrefixOff oscSweepOff
  oscPrefixOff_nonneg sum_iter_oscSweepOff_compl_le weighted_sum_iter_oscSweepOff_le)
open MathIR.YM.SU2InfiniteVolumeLimitAndExpDecay (distSet)
open MathIR.YM.SU2WilsonUnconditionalCovarianceDecay (globalOsc globalOsc_nonneg
  globalOsc_le_sum_linkOsc abs_wilsonCovCan_le_quarter_osc)

variable (β : ℝ) (L : FiniteLattice)

/-- One step of the Gauss–Seidel heat-bath sweep that skips the frozen set `S`. -/
def lipStepOff (S : Finset (Fin L.E)) (k : ℕ) (F : GaugeConfig L.E → ℝ) :
    GaugeConfig L.E → ℝ :=
  if h : k < L.E then (if (⟨k, h⟩ : Fin L.E) ∈ S then F else condExpectLink β L ⟨k, h⟩ F) else F

/-- Partial sweep over link indices `0, …, k − 1`, skipping `S`. -/
def lipPrefixOff (S : Finset (Fin L.E)) : ℕ → (GaugeConfig L.E → ℝ) → GaugeConfig L.E → ℝ
  | 0, F => F
  | k + 1, F => lipStepOff β L S k (lipPrefixOff S k F)

/-- Full sweep over every link outside `S` (index order, matching `oscSweepOff`). -/
def lipSweepOff (S : Finset (Fin L.E)) (F : GaugeConfig L.E → ℝ) : GaugeConfig L.E → ℝ :=
  lipPrefixOff β L S L.E F

lemma continuous_lipPrefixOff (S : Finset (Fin L.E)) {F : GaugeConfig L.E → ℝ}
    (hF : Continuous F) : ∀ k, Continuous (lipPrefixOff β L S k F)
  | 0 => hF
  | k + 1 => by
      have ih := continuous_lipPrefixOff S hF k
      show Continuous (lipStepOff β L S k (lipPrefixOff β L S k F))
      unfold lipStepOff
      split_ifs
      · exact ih
      · exact condExpectLink_continuous β L _ ih
      · exact ih

lemma continuous_iter_lipSweepOff (S : Finset (Fin L.E)) {F : GaugeConfig L.E → ℝ}
    (hF : Continuous F) : ∀ m, Continuous ((lipSweepOff β L S)^[m] F)
  | 0 => hF
  | m + 1 => by
      rw [Function.iterate_succ_apply']
      exact continuous_lipPrefixOff β L S (continuous_iter_lipSweepOff S hF m) _

lemma cov_lipPrefixOff (S : Finset (Fin L.E)) {F G : GaugeConfig L.E → ℝ}
    (hF : Continuous F) (hG : Continuous G)
    (hG_indep : ∀ i, i ∉ S → ∀ U u, G (Function.update U i u) = G U) :
    ∀ k, wilsonCovCan β L (lipPrefixOff β L S k F) G = wilsonCovCan β L F G
  | 0 => rfl
  | k + 1 => by
      show wilsonCovCan β L (lipStepOff β L S k (lipPrefixOff β L S k F)) G = _
      rw [← cov_lipPrefixOff S hF hG hG_indep k]
      unfold lipStepOff
      split_ifs with h1 h2
      · rfl
      · exact wilsonCovCan_condExpectLink_left β L _ (continuous_lipPrefixOff β L S hF k) hG
          (hG_indep _ h2)
      · rfl

lemma cov_iter_lipSweepOff (S : Finset (Fin L.E)) {F G : GaugeConfig L.E → ℝ}
    (hF : Continuous F) (hG : Continuous G)
    (hG_indep : ∀ i, i ∉ S → ∀ U u, G (Function.update U i u) = G U) :
    ∀ m, wilsonCovCan β L ((lipSweepOff β L S)^[m] F) G = wilsonCovCan β L F G
  | 0 => rfl
  | m + 1 => by
      rw [Function.iterate_succ_apply']
      rw [show lipSweepOff β L S ((lipSweepOff β L S)^[m] F) =
          lipPrefixOff β L S L.E ((lipSweepOff β L S)^[m] F) from rfl,
        cov_lipPrefixOff β L S (continuous_iter_lipSweepOff β L S hF m) hG hG_indep,
        cov_iter_lipSweepOff S hF hG hG_indep m]

/-- Single-step Lipschitz propagation hypothesis for a lattice and a coefficient matrix. -/
def LipStep (C : Matrix (Fin L.E) (Fin L.E) ℝ) : Prop :=
  ∀ (i : Fin L.E) (f : GaugeConfig L.E → ℝ) (ℓ : Fin L.E → ℝ), Continuous f →
    (∀ j, 0 ≤ ℓ j) → HasLinkLip f ℓ → HasLinkLip (condExpectLink β L i f) (oscUpdate C i ℓ)

lemma hasLinkLip_lipPrefixOff (S : Finset (Fin L.E)) {C : Matrix (Fin L.E) (Fin L.E) ℝ}
    (hC : ∀ a b, 0 ≤ C a b) (hstep : LipStep β L C)
    {F : GaugeConfig L.E → ℝ} (hF : Continuous F) {ℓ : Fin L.E → ℝ} (hℓ : ∀ j, 0 ≤ ℓ j)
    (hlip : HasLinkLip F ℓ) :
    ∀ k, HasLinkLip (lipPrefixOff β L S k F) (oscPrefixOff C S k ℓ)
  | 0 => hlip
  | k + 1 => by
      have ih := hasLinkLip_lipPrefixOff S hC hstep hF hℓ hlip k
      show HasLinkLip (lipStepOff β L S k (lipPrefixOff β L S k F))
        (oscStepOff C S k (oscPrefixOff C S k ℓ))
      unfold lipStepOff oscStepOff
      split_ifs
      · exact ih
      · exact hstep _ _ _ (continuous_lipPrefixOff β L S hF k) (oscPrefixOff_nonneg hC S hℓ k) ih
      · exact ih

lemma hasLinkLip_iter_lipSweepOff (S : Finset (Fin L.E)) {C : Matrix (Fin L.E) (Fin L.E) ℝ}
    (hC : ∀ a b, 0 ≤ C a b) (hstep : LipStep β L C)
    {F : GaugeConfig L.E → ℝ} (hF : Continuous F) {ℓ : Fin L.E → ℝ} (hℓ : ∀ j, 0 ≤ ℓ j)
    (hlip : HasLinkLip F ℓ) :
    ∀ m, HasLinkLip ((lipSweepOff β L S)^[m] F) ((oscSweepOff C S)^[m] ℓ) ∧
      ∀ j, 0 ≤ ((oscSweepOff C S)^[m] ℓ) j
  | 0 => ⟨hlip, hℓ⟩
  | m + 1 => by
      obtain ⟨ih, ihn⟩ := hasLinkLip_iter_lipSweepOff S hC hstep hF hℓ hlip m
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨hasLinkLip_lipPrefixOff β L S hC hstep (continuous_iter_lipSweepOff β L S hF m) ihn ih
          L.E, oscPrefixOff_nonneg hC S ihn L.E⟩

/-- **Generic Lipschitz Dobrushin covariance decay.**  On any `FiniteLattice`, if the
    single-link heat-bath step propagates link-Lipschitz vectors by a nonnegative matrix `C` with
    zero diagonal, row sums `≤ ρ < 1`, and range one for a link metric `dist`, then for continuous
    `F` link-Lipschitz with `ℓ ≥ 0` and continuous `G` depending only on links in `B`,
      `|Cov(F, G)| ≤ ½ · osc(G) · (Σ ℓ) · ρ^D`
    whenever every link `i` with `ℓ i ≠ 0` is at `dist`-distance at least `D` from `B`. -/
theorem lip_covariance_decay {C : Matrix (Fin L.E) (Fin L.E) ℝ}
    (hC : ∀ a b, 0 ≤ C a b) (hdiag : ∀ a, C a a = 0) (hstep : LipStep β L C)
    (dist : Fin L.E → Fin L.E → ℕ) (hdist_self : ∀ a, dist a a = 0)
    (hdist_tri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    (hrange : ∀ a b, 1 < dist a b → C a b = 0)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hrow : ∀ a, ∑ b, C a b ≤ ρ)
    {B : Finset (Fin L.E)} (hB : B.Nonempty)
    {F G : GaugeConfig L.E → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hG_indep : ∀ i, i ∉ B → ∀ U u, G (Function.update U i u) = G U)
    {ℓ : Fin L.E → ℝ} (hℓ : ∀ j, 0 ≤ ℓ j) (hlip : HasLinkLip F ℓ)
    {D : ℕ} (hsep : ∀ i, ℓ i ≠ 0 → D ≤ distSet dist i B) :
    |wilsonCovCan β L F G| ≤ (1 / 2) * globalOsc G * (∑ i, ℓ i) * ρ ^ D := by
  have hG0 := globalOsc_nonneg hG
  have hsum_nn : 0 ≤ ∑ i, ℓ i := Finset.sum_nonneg fun i _ => hℓ i
  have hbound : ∀ m : ℕ, |wilsonCovCan β L F G| ≤
      (1 / 2) * globalOsc G * (∑ i, ℓ i) * (ρ ^ D + ρ ^ m) := by
    intro m
    set F_m := (lipSweepOff β L B)^[m] F
    set ℓ_m := (oscSweepOff C B)^[m] ℓ
    obtain ⟨hlip_m, hℓm⟩ := hasLinkLip_iter_lipSweepOff β L B hC hstep hF hℓ hlip m
    have hFm : Continuous F_m := continuous_iter_lipSweepOff β L B hF m
    have hcov : wilsonCovCan β L F G = wilsonCovCan β L F_m G :=
      (cov_iter_lipSweepOff β L B hF hG hG_indep m).symm
    have hdist_zero : ∀ j ∈ B, distSet dist j B = 0 := fun j hj => by
      unfold distSet
      rw [dif_pos hB]
      exact Nat.eq_zero_of_le_zero ((Finset.inf'_le _ hj).trans (hdist_self j).le)
    have hB_part : ∑ j ∈ B, ℓ_m j ≤ (∑ i, ℓ i) * ρ ^ D := by
      have hmon := weighted_sum_iter_oscSweepOff_le dist hdist_tri hC hdiag hρ0 hρ1.le hrow
        hrange hB hℓ m
      calc
        ∑ j ∈ B, ℓ_m j = ∑ j ∈ B, ρ ^ (distSet dist j B) * ℓ_m j :=
              Finset.sum_congr rfl fun j hj => by rw [hdist_zero j hj, pow_zero, one_mul]
        _ ≤ ∑ j, ρ ^ (distSet dist j B) * ℓ_m j :=
              Finset.sum_le_univ_sum_of_nonneg fun j =>
                mul_nonneg (pow_nonneg hρ0.le _) (hℓm j)
        _ ≤ ∑ i, ρ ^ (distSet dist i B) * ℓ i := hmon
        _ ≤ ∑ i, ρ ^ D * ℓ i := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases h0 : ℓ i = 0
              · simp [h0]
              · exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_of_le_one hρ0.le hρ1.le (hsep i h0)) (hℓ i)
        _ = (∑ i, ℓ i) * ρ ^ D := by rw [← Finset.mul_sum]; ring
    have hBc_part : ∑ j ∈ Bᶜ, ℓ_m j ≤ (∑ i, ℓ i) * ρ ^ m := by
      have hc := (sum_iter_oscSweepOff_compl_le hC hρ0.le hρ1.le hrow B hℓ m).2
      have hle : ∑ j ∈ Bᶜ, ℓ j ≤ ∑ i, ℓ i := Finset.sum_le_univ_sum_of_nonneg hℓ
      calc ∑ j ∈ Bᶜ, ℓ_m j ≤ ρ ^ m * ∑ j ∈ Bᶜ, ℓ j := hc
        _ ≤ ρ ^ m * ∑ i, ℓ i := mul_le_mul_of_nonneg_left hle (pow_nonneg hρ0.le m)
        _ = (∑ i, ℓ i) * ρ ^ m := by ring
    have hosc : globalOsc F_m ≤ 2 * (∑ i, ℓ i) * (ρ ^ D + ρ ^ m) := by
      calc globalOsc F_m ≤ ∑ j, linkOsc F_m j := globalOsc_le_sum_linkOsc hFm
        _ ≤ ∑ j, 2 * ℓ_m j :=
            Finset.sum_le_sum fun j _ => linkOsc_le_two_mul_of_hasLinkLip hlip_m j (hℓm j)
        _ = 2 * ((∑ j ∈ B, ℓ_m j) + ∑ j ∈ Bᶜ, ℓ_m j) := by
            rw [← Finset.mul_sum, Finset.sum_add_sum_compl]
        _ ≤ 2 * ((∑ i, ℓ i) * ρ ^ D + (∑ i, ℓ i) * ρ ^ m) := by linarith
        _ = 2 * (∑ i, ℓ i) * (ρ ^ D + ρ ^ m) := by ring
    have hq := abs_wilsonCovCan_le_quarter_osc β L hFm hG
    rw [hcov]
    calc |wilsonCovCan β L F_m G| ≤ 1 / 4 * globalOsc F_m * globalOsc G := hq
      _ ≤ 1 / 4 * (2 * (∑ i, ℓ i) * (ρ ^ D + ρ ^ m)) * globalOsc G := by
          have := mul_le_mul_of_nonneg_left hosc (by norm_num : (0 : ℝ) ≤ 1 / 4)
          exact mul_le_mul_of_nonneg_right this hG0
      _ = (1 / 2) * globalOsc G * (∑ i, ℓ i) * (ρ ^ D + ρ ^ m) := by ring
  have htend : Tendsto (fun m : ℕ => (1 / 2) * globalOsc G * (∑ i, ℓ i) * (ρ ^ D + ρ ^ m))
      atTop (𝓝 ((1 / 2) * globalOsc G * (∑ i, ℓ i) * ρ ^ D)) := by
    simpa using (tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1)).const_mul
        ((1 / 2) * globalOsc G * ∑ i, ℓ i)
  exact ge_of_tendsto htend (Eventually.of_forall hbound)

end Engine

-- ============================================================================
-- Section 5: Instantiation on the temporal-gauge slab: rate (7/√2)|β|
-- ============================================================================

section Slab

open MathIR.YM.SU2WilsonGlauberHeatBathUniformGap (oscUpdate)
open MathIR.YM.SU2InfiniteVolumeLimitAndExpDecay (distSet)
open MathIR.YM.SU2WilsonUnconditionalCovarianceDecay (globalOsc)
open MathIR.YM.SlabTransferDecay (linkTime linkTime_step_of_shared)

variable (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T)

/-- Time distance between links of the temporal-gauge slab. -/
def tdist (a b : Fin (slab4DTemporalFixed N hN T hT).E) : ℕ :=
  ((linkTime N T a).val - (linkTime N T b).val) + ((linkTime N T b).val - (linkTime N T a).val)

lemma tdist_self (a : Fin (slab4DTemporalFixed N hN T hT).E) : tdist N hN T hT a a = 0 := by
  simp [tdist]

lemma tdist_triangle (a b c : Fin (slab4DTemporalFixed N hN T hT).E) :
    tdist N hN T hT a c ≤ tdist N hN T hT a b + tdist N hN T hT b c := by
  unfold tdist; omega

lemma gradCoef_diag (β : ℝ) (a : Fin (slab4DTemporalFixed N hN T hT).E) :
    gradCoef β (slab4DTemporalFixed N hN T hT) a a = 0 := by
  simp [gradCoef]

/-- Row sum of the gradient coefficients on the temporal-gauge slab: `≤ (7/√2)|β|`
    (14 plaquette neighbours, `slab4DTemporalFixed_sum_sharedPlaqCount_le_14`). -/
lemma gradCoef_row_sum_le (β : ℝ) (a : Fin (slab4DTemporalFixed N hN T hT).E) :
    ∑ b, gradCoef β (slab4DTemporalFixed N hN T hT) a b ≤ (7 / Real.sqrt 2) * |β| := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), gradCoef_diag, zero_add]
  have hcongr : ∀ b ∈ Finset.univ.erase a, gradCoef β (slab4DTemporalFixed N hN T hT) a b =
      (|β| / (2 * Real.sqrt 2)) *
        (sharedPlaqCount (slab4DTemporalFixed N hN T hT) a b : ℝ) := fun b hb => by
    unfold gradCoef; rw [if_neg (Finset.ne_of_mem_erase hb).symm]
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
  have h14 := slab4DTemporalFixed_sum_sharedPlaqCount_le_14 N hN T hT a
  have h14' : (∑ b ∈ Finset.univ.erase a,
      (sharedPlaqCount (slab4DTemporalFixed N hN T hT) a b : ℝ)) ≤ 14 := by exact_mod_cast h14
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  calc (|β| / (2 * Real.sqrt 2)) *
        ∑ b ∈ Finset.univ.erase a, (sharedPlaqCount (slab4DTemporalFixed N hN T hT) a b : ℝ)
      ≤ (|β| / (2 * Real.sqrt 2)) * 14 := mul_le_mul_of_nonneg_left h14' (by positivity)
    _ = (7 / Real.sqrt 2) * |β| := by field_simp; ring

lemma shared_pos_tdist_le {a b : Fin (slab4DTemporalFixed N hN T hT).E}
    (h : 0 < sharedPlaqCount (slab4DTemporalFixed N hN T hT) a b) : tdist N hN T hT a b ≤ 1 := by
  rw [MathIR.YM.SU2WilsonUnconditionalCovarianceDecay.sharedPlaqCount_eq] at h
  have := linkTime_step_of_shared hN hT h
  unfold tdist; omega

lemma gradCoef_range (β : ℝ) (a b : Fin (slab4DTemporalFixed N hN T hT).E)
    (h : 1 < tdist N hN T hT a b) : gradCoef β (slab4DTemporalFixed N hN T hT) a b = 0 := by
  unfold gradCoef
  split_ifs with hab
  · rfl
  · have h0 : sharedPlaqCount (slab4DTemporalFixed N hN T hT) a b = 0 := by
      by_contra hne
      have := shared_pos_tdist_le N hN T hT (Nat.pos_of_ne_zero hne)
      omega
    simp [h0]

lemma lipStep_slab (β : ℝ) :
    LipStep β (slab4DTemporalFixed N hN T hT) (gradCoef β (slab4DTemporalFixed N hN T hT)) :=
  fun i _f _ℓ hf hℓ hlip => hasLinkLip_condExpectLink_slab N hN T hT β i hf hℓ hlip

/-- **Volume-uniform Lipschitz covariance decay on the temporal-gauge slab, window
    `7|β| < √2`.**  For continuous `F` link-Lipschitz with `ℓ ≥ 0` and continuous `G`
    depending only on links in `B`, if every link with `ℓ i ≠ 0` is at time distance at least
    `D` from `B`, then
      `|Cov(F, G)| ≤ ½ · osc(G) · (Σ ℓ) · ((7/√2)|β|)^D`. -/
theorem slab_lipschitz_covariance_decay (β : ℝ) (hβ0 : β ≠ 0) (hβ : 7 * |β| < Real.sqrt 2)
    {B : Finset (Fin (slab4DTemporalFixed N hN T hT).E)} (hB : B.Nonempty)
    {F G : GaugeConfig (slab4DTemporalFixed N hN T hT).E → ℝ} (hF : Continuous F)
    (hG : Continuous G) (hG_indep : ∀ i, i ∉ B → ∀ U u, G (Function.update U i u) = G U)
    {ℓ : Fin (slab4DTemporalFixed N hN T hT).E → ℝ} (hℓ : ∀ j, 0 ≤ ℓ j) (hlip : HasLinkLip F ℓ)
    {D : ℕ} (hsep : ∀ i, ℓ i ≠ 0 → D ≤ distSet (tdist N hN T hT) i B) :
    |wilsonCovCan β (slab4DTemporalFixed N hN T hT) F G| ≤
      (1 / 2) * globalOsc G * (∑ i, ℓ i) * ((7 / Real.sqrt 2) * |β|) ^ D := by
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hρ0 : 0 < (7 / Real.sqrt 2) * |β| := by have := abs_pos.mpr hβ0; positivity
  have hρ1 : (7 / Real.sqrt 2) * |β| < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hsq]; exact hβ
  exact lip_covariance_decay β (slab4DTemporalFixed N hN T hT)
    (gradCoef_nonneg β _) (gradCoef_diag N hN T hT β) (lipStep_slab N hN T hT β)
    (tdist N hN T hT) (tdist_self N hN T hT) (tdist_triangle N hN T hT)
    (gradCoef_range N hN T hT β) hρ0 hρ1 (gradCoef_row_sum_le N hN T hT β) hB hF hG hG_indep
    hℓ hlip hsep

end Slab

-- ============================================================================
-- Section 6: Regularization of slice observables and the transfer contraction
-- ============================================================================

section Lifted

open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.SlabTransferChainBridge
open MathIR.YM.SlabTransferDecay
open MathIR.YM.BridgeForwardInterface
open MathIR.YM.SU2InfiniteVolumeLimitAndExpDecay (distSet)
open MathIR.YM.SU2WilsonUnconditionalCovarianceDecay (globalOsc globalOsc_nonneg sweepList
  wilsonCovCan_sweepList_left sweepList_continuous)

lemma regCoef_nonneg (β M : ℝ) (hM : 0 ≤ M) (L : FiniteLattice) (i j : Fin L.E) :
    0 ≤ regCoef β M L i j := by
  unfold regCoef; split_ifs
  · exact le_rfl
  · positivity

/-- **Regularizing sweep.**  Applying the conditional expectations along a list `ls` to a
    continuous `f` with `|f| ≤ M` that is link-Lipschitz on `R` produces a function that is
    link-Lipschitz on `R ∪ ls` with vector `ℓ + Σ_{i ∈ ls} regCoef β M L i ·`. -/
theorem hasLinkLipOn_sweepList_slab (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T)
    (β M : ℝ) (hM0 : 0 ≤ M) :
    ∀ (ls : List (Fin (slab4DTemporalFixed N hN T hT).E))
      (f : GaugeConfig (slab4DTemporalFixed N hN T hT).E → ℝ), Continuous f →
      (∀ U, |f U| ≤ M) → ∀ (ℓ : Fin (slab4DTemporalFixed N hN T hT).E → ℝ), (∀ j, 0 ≤ ℓ j) →
      ∀ (R : Finset (Fin (slab4DTemporalFixed N hN T hT).E)), HasLinkLipOn f ℓ R →
        HasLinkLipOn (sweepList β (slab4DTemporalFixed N hN T hT) ls f)
          (fun j => ℓ j + (ls.map (fun i => regCoef β M (slab4DTemporalFixed N hN T hT) i j)).sum)
          (R ∪ ls.toFinset)
  | [], f, _, _, ℓ, _, R, h => by
      intro j hj U u v
      simp only [List.map_nil, List.sum_nil, add_zero]
      exact h j (by simpa using hj) U u v
  | i :: is, f, hf, hM, ℓ, hℓ, R, h => by
      have h1 := hasLinkLipOn_condExpectLink_slab_osc N hN T hT β i hf hM hℓ h
      have hf1 := condExpectLink_continuous β (slab4DTemporalFixed N hN T hT) i hf
      have hM1 : ∀ U, |condExpectLink β (slab4DTemporalFixed N hN T hT) i f U| ≤ M := fun U =>
        abs_le.mpr (condExpectLink_bounds β _ i hf.measurable (fun U => abs_le.mp (hM U)) U)
      have hℓ1 : ∀ j, 0 ≤ ℓ j + regCoef β M (slab4DTemporalFixed N hN T hT) i j := fun j =>
        add_nonneg (hℓ j) (regCoef_nonneg β M hM0 _ i j)
      have ih := hasLinkLipOn_sweepList_slab N hN T hT β M hM0 is _ hf1 hM1 _ hℓ1 _ h1
      have hvec : (fun j => (ℓ j + regCoef β M (slab4DTemporalFixed N hN T hT) i j) +
            (is.map (fun k => regCoef β M (slab4DTemporalFixed N hN T hT) k j)).sum) =
          (fun j => ℓ j +
            ((i :: is).map (fun k => regCoef β M (slab4DTemporalFixed N hN T hT) k j)).sum) := by
        funext j; simp only [List.map_cons, List.sum_cons]; ring
      have hset : insert i R ∪ is.toFinset = R ∪ (i :: is).toFinset := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
        tauto
      show HasLinkLipOn (sweepList β _ is (condExpectLink β _ i f)) _ _
      rw [← hvec, ← hset]
      exact ih

variable {N : ℕ} [NeZero N]

/-- **Volume-uniform slab decay at rate `(7/√2)|β|` for continuous slice observables.**
    For `N ≥ 3`, `β ≠ 0`, `7|β| < √2`, continuous bounded measurable `f, g` with `|f| ≤ M`, and
    all `a b r`, the temporal-gauge slab covariance of `f` at slice `a+1` and `g` at slice
    `a+b+2` (slab depth `a+b+r+3`) satisfies
      `|Cov| ≤ ½ · osc(g) · (3N³ · 7|β| M) · ((7/√2)|β|)^b`,
    where `3N³ = card (Site3 N × Fin 3)`.  The constant does not depend on `a, b, r`. -/
theorem lifted_slab_lipschitz_decay (hN : 3 ≤ N) (β : ℝ) (hβ0 : β ≠ 0)
    (hβ : 7 * |β| < Real.sqrt 2)
    (f g : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N)))
    (hf : Continuous f) (hg : Continuous g) {M : ℝ} (hM : ∀ x, |f x| ≤ M) (a b r : ℕ) :
    |wilsonCovCan β (slab4DTemporalFixed N hN (a + b + r + 3) (by omega))
        (liftSlice hN (a + b + r + 3) (by omega) ⟨a + 1, by omega⟩ f ∘
          embedSpatial N (a + b + r + 3))
        (liftSlice hN (a + b + r + 3) (by omega) ⟨a + b + 2, by omega⟩ g ∘
          embedSpatial N (a + b + r + 3))| ≤
      (1 / 2) * sliceOsc (g : SpatialConfig (spatialTorus3D N) → ℝ) *
        ((Fintype.card (Site3 N × Fin 3) : ℝ) * (7 * |β| * M)) *
        ((7 / Real.sqrt 2) * |β|) ^ b := by
  have hT : 1 ≤ a + b + r + 3 := by omega
  set TT := a + b + r + 3 with hTT
  set L := slab4DTemporalFixed N hN TT hT
  set s : Fin (TT + 1) := ⟨a + 1, by omega⟩ with hs
  set s' : Fin (TT + 1) := ⟨a + b + 2, by omega⟩ with hs'
  set F : GaugeConfig L.E → ℝ := liftSlice hN TT hT s f ∘ embedSpatial N TT with hFdef
  set G : GaugeConfig L.E → ℝ := liftSlice hN TT hT s' g ∘ embedSpatial N TT with hGdef
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (fun _ => 1))
  have hFc : Continuous F :=
    (liftSlice_continuous hN TT hT s f hf).comp (continuous_embedSpatial N TT)
  have hGc : Continuous G :=
    (liftSlice_continuous hN TT hT s' g hg).comp (continuous_embedSpatial N TT)
  have hFM : ∀ U, |F U| ≤ M := fun U => by
    simp only [hFdef, Function.comp_apply, liftSlice_embed]
    exact hM _
  set A := sliceLinks hN hT s
  set B := sliceLinks hN hT s'
  have hB : B.Nonempty := sliceLinks_nonempty hN hT s'
  have hG_indep : ∀ i, i ∉ B → ∀ U u, G (Function.update U i u) = G U := fun i hi U u =>
    liftSlice_embed_update_of_ne hN hT s' g hi U u
  -- regularizing sweep over the links of slice `s`
  set ls := A.toList
  have hinit : HasLinkLipOn F (fun _ => 0) Aᶜ := by
    intro j hj U u v
    have hjA : j ∉ A := Finset.mem_compl.mp hj
    have e1 : F (Function.update U j u) = F U := liftSlice_embed_update_of_ne hN hT s f hjA U u
    have e2 : F (Function.update U j v) = F U := liftSlice_embed_update_of_ne hN hT s f hjA U v
    rw [e1, e2, sub_self, abs_zero, zero_mul]
  have hreg := hasLinkLipOn_sweepList_slab N hN TT hT β M hM0 ls F hFc hFM (fun _ => 0)
    (fun _ => le_rfl) Aᶜ hinit
  set ℓs : Fin L.E → ℝ := fun j => ∑ i ∈ A, regCoef β M L i j with hℓs
  have hℓs_eq : (fun j => (0 : ℝ) + (ls.map (fun i => regCoef β M L i j)).sum) = ℓs := by
    funext j; rw [zero_add, Finset.sum_map_toList]
  have hset : Aᶜ ∪ ls.toFinset = Finset.univ := by
    refine Finset.eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ A
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (Finset.mem_toList.mpr hx))
    · exact Finset.mem_union_left _ (Finset.mem_compl.mpr hx)
  rw [hℓs_eq, hset] at hreg
  set F' := sweepList β L ls F
  have hF'c : Continuous F' := sweepList_continuous β L ls hFc
  have hcov : wilsonCovCan β L F' G = wilsonCovCan β L F G := by
    refine wilsonCovCan_sweepList_left β L ls hFc hGc fun i hi U u => hG_indep i ?_ U u
    have hiA : i ∈ A := Finset.mem_toList.mp hi
    intro hiB
    have h1 := linkTime_of_mem_sliceLinks hiA
    have h2 := linkTime_of_mem_sliceLinks hiB
    rw [h1] at h2
    have := congrArg Fin.val h2
    simp only [hs, hs'] at this
    omega
  have hℓs_nn : ∀ j, 0 ≤ ℓs j := fun j =>
    Finset.sum_nonneg fun i _ => regCoef_nonneg β M hM0 L i j
  -- separation: every link carrying Lipschitz weight is within one slice of `s`
  have hsep : ∀ j, ℓs j ≠ 0 → b ≤ distSet (tdist N hN TT hT) j B := by
    intro j hj
    obtain ⟨i, hiA, hij⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    have hne : i ≠ j := by
      intro h; apply hij; simp [regCoef, h]
    have hsh : 0 < sharedPlaqCount L i j := by
      rcases Nat.eq_zero_or_pos (sharedPlaqCount L i j) with h0 | h0
      · exfalso; apply hij; simp [regCoef, hne, h0]
      · exact h0
    have hd := shared_pos_tdist_le N hN TT hT hsh
    have hti := linkTime_of_mem_sliceLinks hiA
    unfold distSet
    rw [dif_pos hB]
    refine Finset.le_inf' hB _ fun k hk => ?_
    have htk := linkTime_of_mem_sliceLinks hk
    unfold tdist at hd ⊢
    rw [hti] at hd
    rw [htk]
    simp only [hs, hs'] at hd ⊢
    omega
  have hdec := slab_lipschitz_covariance_decay N hN TT hT β hβ0 hβ hB hF'c hGc hG_indep hℓs_nn
    hreg hsep
  rw [hcov] at hdec
  -- constants
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hGle := globalOsc_liftSlice_le hN hT s' g
  have hG0 := globalOsc_nonneg hGc
  have hrow : ∀ i : Fin L.E, ∑ j, regCoef β M L i j ≤ 7 * |β| * M := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hd0 : regCoef β M L i i = 0 := by simp [regCoef]
    rw [hd0, zero_add]
    have hcongr : ∀ j ∈ Finset.univ.erase i, regCoef β M L i j =
        (|β| / 2 * M) * (sharedPlaqCount L i j : ℝ) := fun j hj => by
      unfold regCoef; rw [if_neg (Finset.ne_of_mem_erase hj).symm]; ring
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
    have h14 := slab4DTemporalFixed_sum_sharedPlaqCount_le_14 N hN TT hT i
    have h14' : (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ 14 := by
      exact_mod_cast h14
    calc (|β| / 2 * M) * ∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)
        ≤ (|β| / 2 * M) * 14 := mul_le_mul_of_nonneg_left h14' (by positivity)
      _ = 7 * |β| * M := by ring
  have hcardA : (A.card : ℝ) ≤ (Fintype.card (Site3 N × Fin 3) : ℝ) := by
    exact_mod_cast (Finset.card_image_le).trans (le_of_eq (Finset.card_univ))
  have hsum : ∑ j, ℓs j ≤ (Fintype.card (Site3 N × Fin 3) : ℝ) * (7 * |β| * M) := by
    calc ∑ j, ℓs j = ∑ i ∈ A, ∑ j, regCoef β M L i j := Finset.sum_comm
      _ ≤ ∑ _i ∈ A, 7 * |β| * M := Finset.sum_le_sum fun i _ => hrow i
      _ = (A.card : ℝ) * (7 * |β| * M) := by simp
      _ ≤ (Fintype.card (Site3 N × Fin 3) : ℝ) * (7 * |β| * M) :=
          mul_le_mul_of_nonneg_right hcardA (by positivity)
  have hsum0 : 0 ≤ ∑ j, ℓs j := Finset.sum_nonneg fun j _ => hℓs_nn j
  have hρ0 : 0 ≤ ((7 / Real.sqrt 2) * |β|) ^ b := by positivity
  calc |wilsonCovCan β L F G|
      ≤ (1 / 2) * globalOsc G * (∑ i, ℓs i) * ((7 / Real.sqrt 2) * |β|) ^ b := hdec
    _ ≤ (1 / 2) * sliceOsc (g : SpatialConfig (spatialTorus3D N) → ℝ) *
          ((Fintype.card (Site3 N × Fin 3) : ℝ) * (7 * |β| * M)) *
          ((7 / Real.sqrt 2) * |β|) ^ b := by
        have h1 : globalOsc G * (∑ i, ℓs i) ≤
            sliceOsc (g : SpatialConfig (spatialTorus3D N) → ℝ) *
              ((Fintype.card (Site3 N × Fin 3) : ℝ) * (7 * |β| * M)) :=
          mul_le_mul hGle hsum hsum0 (hG0.trans hGle)
        have h2 := mul_le_mul_of_nonneg_right h1 hρ0
        nlinarith

/-- The `(7/√2)β` slab decay as an instance of `BridgeForwardInterface.SlabDecay`. -/
theorem lipschitz_slabDecay (hN : 3 ≤ N) {β : ℝ} (hβ : 0 < β) (h7 : 7 * β < Real.sqrt 2)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N))) (hf : Continuous f) :
    SlabDecay hN β ((7 / Real.sqrt 2) * β) f := by
  obtain ⟨M, hM⟩ := f.bounded'
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hρ0 : 0 < (7 / Real.sqrt 2) * β := by positivity
  refine ⟨(1 / 2) * sliceOsc (f : SpatialConfig (spatialTorus3D N) → ℝ) *
      ((Fintype.card (Site3 N × Fin 3) : ℝ) * (7 * β * M)) / ((7 / Real.sqrt 2) * β),
    fun a b r => ?_⟩
  have h := lifted_slab_lipschitz_decay hN β hβ.ne' (by rw [abs_of_pos hβ]; exact h7) f f hf hf
    hM a b r
  rw [abs_of_pos hβ] at h
  refine h.trans (le_of_eq ?_)
  rw [pow_succ]
  field_simp

/-- **HEADLINE — volume-uniform transfer contraction on the enlarged window `0 < β < √2/7`.**
    For `N ≥ 3`, `0 < β`, `7β < √2`, and every bounded measurable spatially gauge-invariant slice
    observable `φ` with `⟨φ, ψ₀⟩ = 0` in `L²(sliceHaar)`,
      `‖T_norm φ‖₂ ≤ (7/√2) β ‖φ‖₂`.
    The rate does not depend on `N`.  The window `√2/7 ≈ 0.2020` strictly contains the
    previous `1/7 ≈ 0.1429` (`one_seventh_lt_sqrt_two_div_seven`), and the rate is smaller
    by the factor `1/√2` on the old window. -/
theorem lipschitz_transfer_gap_physical (hN : 3 ≤ N) {β : ℝ} (hβ : 0 < β)
    (h7 : 7 * β < Real.sqrt 2)
    (φ : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N)))
    (hφi : IsGaugeInvariantObs (spatialTorus3D N) φ)
    (hφo : l2Inner (sliceHaar (spatialTorus3D N)) φ
      (canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 = 0) :
    l2Norm (sliceHaar (spatialTorus3D N))
        (transferOpNorm (canonicalPrincipalEigenpair (spatialTorus3D N) β) φ) ≤
      (7 / Real.sqrt 2) * β * l2Norm (sliceHaar (spatialTorus3D N)) φ := by
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  exact transfer_gap_of_slabDecay hN hβ.le (by positivity)
    (fun f hf _ => lipschitz_slabDecay hN hβ h7 f hf) φ hφi hφo

/-- Non-vacuity on the enlarged window: a nonzero admissible `φ` exists for every `β`. -/
theorem lipschitz_transfer_gap_physical_nonvacuous (hN : 3 ≤ N) (β : ℝ) :
    ∃ φ : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N)),
      IsGaugeInvariantObs (spatialTorus3D N) φ ∧
      l2Inner (sliceHaar (spatialTorus3D N)) φ
        (canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 = 0 ∧
      0 < l2Norm (sliceHaar (spatialTorus3D N)) φ :=
  MathIR.YM.StrongCouplingTransferGapClosure.strongCoupling_transfer_gap_physical_nonvacuous hN β

end Lifted

-- ============================================================================
-- Section 7: Window comparison
-- ============================================================================

theorem one_seventh_lt_sqrt_two_div_seven : (1 : ℝ) / 7 < Real.sqrt 2 / 7 := by
  have : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem sqrt_two_div_nine_lt_sqrt_two_div_seven : Real.sqrt 2 / 9 < Real.sqrt 2 / 7 := by
  have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith [div_lt_div_of_pos_left this (by norm_num : (0 : ℝ) < 7) (by norm_num : (7 : ℝ) < 9)]

/-- `β = 1/5` lies in the new window `7β < √2` and outside the two windows checked here:
    `7β < 1` (`StrongCouplingTransferGapClosure`) and `9β < √2`
    (`SU2WilsonGradientDobrushinMassGapBridge`), both at base commit 77fcf781e.  No claim is made
    about windows outside that tree (e.g. the conditional `|β| < √2/7` slab result of
    e556b9a72 or closed-surface KP windows). -/
theorem one_fifth_in_new_window : 7 * (1 / 5 : ℝ) < Real.sqrt 2 ∧ ¬ (7 * (1 / 5 : ℝ) < 1) ∧
    ¬ (9 * (1 / 5 : ℝ) < Real.sqrt 2) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  refine ⟨?_, by norm_num, ?_⟩
  · nlinarith
  · intro h; nlinarith

end

end MathIR.YM.BridgeForwardLipschitz

#print axioms MathIR.YM.BridgeForwardLipschitz.abs_tiltedExpect_sub_le_of_chordLip
#print axioms MathIR.YM.BridgeForwardLipschitz.tempLinkStapleSum_update_sub_le
#print axioms MathIR.YM.BridgeForwardLipschitz.hasLinkLip_condExpectLink_slab
#print axioms MathIR.YM.BridgeForwardLipschitz.hasLinkLipOn_condExpectLink_slab_osc
#print axioms MathIR.YM.BridgeForwardLipschitz.lip_covariance_decay
#print axioms MathIR.YM.BridgeForwardLipschitz.slab_lipschitz_covariance_decay
#print axioms MathIR.YM.BridgeForwardLipschitz.lifted_slab_lipschitz_decay
#print axioms MathIR.YM.BridgeForwardLipschitz.lipschitz_slabDecay
#print axioms MathIR.YM.BridgeForwardLipschitz.lipschitz_transfer_gap_physical
#print axioms MathIR.YM.BridgeForwardLipschitz.lipschitz_transfer_gap_physical_nonvacuous
#print axioms MathIR.YM.BridgeForwardLipschitz.one_fifth_in_new_window
