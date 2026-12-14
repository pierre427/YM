/-
  MathIR/YM/BridgeForwardLipschitzThird.lean
  ------------------------------------------
  Chordal-Lipschitz (W₁) Dobrushin contraction on the temporal-gauge 4D SU(2) Wilson slab at the
  sharp tilted variance constant `1/3`, and the resulting volume-uniform transfer-operator
  contraction on the window `0 < β < √3/7 ≈ 0.2474` (`leanprover/lean4:v4.32.0`, Mathlib).

  Setting.  Identical to `BridgeForwardLipschitz`: reduced temporal-gauge slab
  `L = slab4DTemporalFixed N hN T hT` (Trunk A: unit quaternions, `condExpectLink`,
  `wilsonCovCan`), chordal distance `chord u v = ‖u − v‖`, link-Lipschitz predicate
  `HasLinkLip f ℓ`; transfer side `S = spatialTorus3D N`, `E` the Perron–Frobenius eigenpair,
  `T_norm = transferOpNorm E`, `μ = sliceHaar S`.  Only the single-link staple sensitivity
  constant changes; the staple-shift lemma, the generic engine `lip_covariance_decay`, the
  regularizing sweep and the transfer interface are reused unchanged from
  `BridgeForwardLipschitz` / `BridgeForwardInterface`.

  Results (all kernel-checked here).
  1. `abs_su2TiltedExpect_sub_le_of_lip_third`: in the `SU2TuranBesselCovarianceAndDoubledMassGap`
     encoding (`su2TiltedExpect β S`, metric `SU2WilsonGradientDobrushinMassGap.su2ChordDist`),
       `|E_{β,S₁} f − E_{β,S₀} f| ≤ (|β|/(2√3)) · L · ‖S₁ − S₀‖`
     for every measurable `L`-chordal-Lipschitz `f`.  Same mean-value/Cauchy–Schwarz proof as
     `SU2WilsonGradientDobrushinMassGap.abs_su2TiltedExpect_sub_le_of_lip`, with
     `SU2ForwardTiltedLipPoincareAdapter.su2TiltedVar_le_third_lip_sq` (`Var ≤ L²/3`, all `β`,
     all `S`, same `su2TiltedVar`, same `su2ChordDist`) in place of `Var ≤ L²/2`.
  2. `abs_tiltedExpect_sub_le_of_chordLip_third`: the Trunk A form,
       `|E_{W₁} h − E_{W₀} h| ≤ (1/(2√3)) · L · ‖W₁ − W₀‖`,
     transported through the same `gaugeToPhys` / `quatVec` / `chord_gaugeToPhys` identities
     used by `BridgeForwardLipschitz.abs_tiltedExpect_sub_le_of_chordLip`.
  3. `hasLinkLip_condExpectLink_slab_third`: single-link step with
     `gradCoef3 β L i j = |β|/(2√3) · shared(i, j)` (`i ≠ j`); row sum `≤ (7/√3)|β|`
     (`gradCoef3_row_sum_le`, 14 neighbours).
  4. `slab_lipschitz_covariance_decay_third`, `lifted_slab_lipschitz_decay_third`: for `β ≠ 0`,
     `7|β| < √3`, continuous slice observables `f` (|f| ≤ M) at slice `a+1`, `g` at `a+b+2`:
       `|Cov| ≤ ½ · osc(g) · (3N³ · 7|β| M) · ((7/√3)|β|)^b`.
  5. `lipschitz_slabDecay_third`: `BridgeForwardInterface.SlabDecay hN β ((7/√3)β) f`.
  6. HEADLINE `lipschitz_transfer_gap_physical_third`: for `N ≥ 3`, `0 < β`, `7β < √3`, every
     bounded measurable gauge-invariant `φ` with `⟨φ, ψ₀⟩ = 0`:
       `‖T_norm φ‖₂ ≤ (7/√3) β ‖φ‖₂`,
     rate uniform in `N`.  Non-vacuity: `lipschitz_transfer_gap_physical_third_nonvacuous`.
  7. `sqrt_two_div_seven_lt_sqrt_three_div_seven`, `six_twentyfifths_in_third_window`
     (`β = 6/25` satisfies `7β < √3` and not `7β < √2`).

  classification: model_specific_theorem; Category A (strong coupling; the mechanism, a W₁
  Dobrushin argument in the temporal gauge, is classical; the new input is the sharp tilted
  `S³` chordal-Lipschitz variance constant `1/3`).
  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - Strong coupling only (`β < √3/7 ≈ 0.247`; physical crossover is near `β ≈ 2.2`).  Nothing at
    intermediate or weak coupling, nothing about a continuum limit; fixed lattice spacing.
  - A linear-response diagnostic in FORWARD_REPORT.md suggests `β = 2/7` as the single-link W₁
    limit in the temporal gauge (a candidate, not a proved ceiling); closing `√3/7 → 2/7` would
    need the sharp transport constant `1/4` for every staple.
  - Finite spatial torus for each `N`; uniformity in `N` is of the rate; no infinite-volume
    operator.  Gauge-invariant sector of bounded observables with the repository's `l2Norm`.
-/
import MathIR.YM.BridgeForwardLipschitz
import MathIR.YM.SU2ForwardTiltedLipPoincareAdapter

set_option maxHeartbeats 400000
set_option autoImplicit false

open MeasureTheory Filter Topology Set

namespace MathIR.YM.BridgeForwardLipschitzThird

open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2TiltedS3CovarianceMatrix
open MathIR.YM.SU2WilsonConditionalExpectationOperator
open MathIR.YM.SU2WilsonTemporalGaugeUnconditionalDecay
open MathIR.YM.SU2WilsonS3SharpUnconditionalDecay
open MathIR.YM.BridgeForwardLipschitz

noncomputable section

-- ============================================================================
-- Section 1: Staple sensitivity of the tilted single-link law at constant 1/(2√3)
-- ============================================================================

section Transport

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU2TuranBesselCovarianceAndDoubledMassGap
open MathIR.YM.SU2WilsonGradientDobrushinMassGap (su2ChordDist su2ChordDist_le_two)

/-- **Staple sensitivity at the sharp constant** (`SU2TuranBessel` encoding).  For all `β`,
    `S₀ S₁`, and every measurable `L`-chordal-Lipschitz `f`:
      `|E_{β,S₁} f − E_{β,S₀} f| ≤ (|β| / (2√3)) · L · ‖S₁ − S₀‖`.
    Mean value theorem along the segment, Cauchy–Schwarz for the covariance with the linear
    observable, `Var(f) ≤ L²/3` (`su2TiltedVar_le_third_lip_sq`) and `Var(⟨·,Δ⟩) ≤ ‖Δ‖²/4`. -/
theorem abs_su2TiltedExpect_sub_le_of_lip_third (β : ℝ) (S₀ S₁ : Fin 4 → ℝ)
    {f : MathIR.YM.SU2WilsonMeasureAndGauge.SU2 → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf_meas : Measurable f)
    (hf_lip : ∀ u v : MathIR.YM.SU2WilsonMeasureAndGauge.SU2, |f u - f v| ≤ L * su2ChordDist u v) :
    |su2TiltedExpect β S₁ f - su2TiltedExpect β S₀ f| ≤
      (|β| / (2 * Real.sqrt 3)) * L * vec4Norm (subVec4 S₁ S₀) := by
  set φ : ℝ → ℝ := fun s => su2TiltedExpect β (interpVec4 S₀ S₁ s) f
  set Δ := subVec4 S₁ S₀
  set M : ℝ := |f MathIR.YM.SU2WilsonMeasureAndGauge.SU2.one| + 2 * L
  have hM_nn : 0 ≤ M := by positivity
  have hf_bd : ∀ u, |f u| ≤ M := fun u => by
    have h1 := hf_lip u MathIR.YM.SU2WilsonMeasureAndGauge.SU2.one
    have h2 := su2ChordDist_le_two u MathIR.YM.SU2WilsonMeasureAndGauge.SU2.one
    have h3 := abs_sub_abs_le_abs_sub (f u) (f MathIR.YM.SU2WilsonMeasureAndGauge.SU2.one)
    nlinarith
  have hderiv : ∀ t : ℝ, HasDerivAt φ
      (β * su2TiltedCov β (interpVec4 S₀ S₁ t) f (fun u => MathIR.YM.SU2WilsonMeasureAndGauge.SU2.inner4 u Δ)) t :=
    fun t => hasDerivAt_su2TiltedExpect_interp β S₀ S₁ hf_meas hM_nn hf_bd t
  have hcont : ContinuousOn φ (Icc (0 : ℝ) 1) :=
    (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
  have hdiff : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ
      (β * su2TiltedCov β (interpVec4 S₀ S₁ t) f (fun u => MathIR.YM.SU2WilsonMeasureAndGauge.SU2.inner4 u Δ)) t :=
    fun t _ => hderiv t
  rcases exists_hasDerivAt_eq_slope φ _ (by norm_num : (0 : ℝ) < 1) hcont hdiff with
    ⟨c, _, hc_slope⟩
  have hφ0 : φ 0 = su2TiltedExpect β S₀ f := by
    dsimp [φ]; congr 1; funext k; simp [interpVec4]
  have hφ1 : φ 1 = su2TiltedExpect β S₁ f := by
    dsimp [φ]; congr 1; funext k; simp [interpVec4]
  rw [hφ0, hφ1, sub_zero, div_one] at hc_slope
  rw [← hc_slope, abs_mul]
  have hcov_sq := sq_su2TiltedCov_le β (interpVec4 S₀ S₁ c) hf_meas (measurable_inner4 Δ)
    hM_nn (Real.sqrt_nonneg _) hf_bd (fun u => abs_inner4_le_vec4Norm u Δ)
  have hvf := MathIR.YM.SU2ForwardTiltedLipPoincareAdapter.su2TiltedVar_le_third_lip_sq β
    (interpVec4 S₀ S₁ c) hL hf_lip
  have hvg := su2TiltedVar_inner4_le_quarter β (interpVec4 S₀ S₁ c) Δ
  have hvg_nn : 0 ≤ su2TiltedVar β (interpVec4 S₀ S₁ c) (fun u => MathIR.YM.SU2WilsonMeasureAndGauge.SU2.inner4 u Δ) := by
    unfold su2TiltedVar; rw [← integral_su2TiltedMeasure_eq]
    exact integral_nonneg fun _ => sq_nonneg _
  have hsqrt3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hcov_sq_le :
      (su2TiltedCov β (interpVec4 S₀ S₁ c) f (fun u => MathIR.YM.SU2WilsonMeasureAndGauge.SU2.inner4 u Δ)) ^ 2 ≤
        ((1 / (2 * Real.sqrt 3)) * L * vec4Norm Δ) ^ 2 := by
    have hmul : su2TiltedVar β (interpVec4 S₀ S₁ c) f *
        su2TiltedVar β (interpVec4 S₀ S₁ c) (fun u => MathIR.YM.SU2WilsonMeasureAndGauge.SU2.inner4 u Δ) ≤
        ((1 / 3 : ℝ) * L ^ 2) * ((1 / 4 : ℝ) * vec4NormSq Δ) :=
      mul_le_mul hvf hvg hvg_nn (by positivity)
    have hrhs : ((1 / (2 * Real.sqrt 3)) * L * vec4Norm Δ) ^ 2 =
        ((1 / 3 : ℝ) * L ^ 2) * ((1 / 4 : ℝ) * vec4NormSq Δ) := by
      rw [mul_pow, mul_pow, vec4Norm_sq_eq]
      field_simp [hsqrt3_pos.ne']
      rw [hsqrt3_sq]; ring
    linarith [hcov_sq, hmul, hrhs]
  have hcov_abs :
      |su2TiltedCov β (interpVec4 S₀ S₁ c) f (fun u => MathIR.YM.SU2WilsonMeasureAndGauge.SU2.inner4 u Δ)| ≤
        (1 / (2 * Real.sqrt 3)) * L * vec4Norm Δ :=
    abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith)
      (mul_nonneg (mul_nonneg (by positivity) hL) (Real.sqrt_nonneg _)))
  calc
    |β| * |su2TiltedCov β (interpVec4 S₀ S₁ c) f (fun u => MathIR.YM.SU2WilsonMeasureAndGauge.SU2.inner4 u Δ)|
        ≤ |β| * ((1 / (2 * Real.sqrt 3)) * L * vec4Norm Δ) :=
          mul_le_mul_of_nonneg_left hcov_abs (abs_nonneg β)
    _ = (|β| / (2 * Real.sqrt 3)) * L * vec4Norm Δ := by ring

end Transport

section TransportTrunkA

open MathIR.YM.CanonicalSU2WilsonTrunkBridge

/-- **Chordal-Lipschitz staple sensitivity at constant `1/(2√3)`** (Trunk A form).  For every
    pair of staple quaternions `W₀ W₁` and every continuous `h` with `|h u − h v| ≤ L ‖u − v‖`:
      `|E_{W₁} h − E_{W₀} h| ≤ (1 / (2√3)) · L · ‖W₁ − W₀‖`.
    Same transport as `BridgeForwardLipschitz.abs_tiltedExpect_sub_le_of_chordLip`. -/
theorem abs_tiltedExpect_sub_le_of_chordLip_third (W₀ W₁ : Quaternion ℝ) {h : SU2 → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hh : Continuous h) (hlip : ∀ u v : SU2, |h u - h v| ≤ L * chord u v) :
    |tiltedExpect W₁ h - tiltedExpect W₀ h| ≤ (1 / (2 * Real.sqrt 3)) * L * ‖W₁ - W₀‖ := by
  rw [tiltedExpect_eq_su2, tiltedExpect_eq_su2]
  have hmeas : Measurable (fun q : SU2Gauge => h (gaugeToPhys q)) :=
    hh.measurable.comp su2MeasurableEquiv.measurable
  have key := abs_su2TiltedExpect_sub_le_of_lip_third
    1 (quatVec W₀) (quatVec W₁) hL hmeas
    (fun a b => by rw [← chord_gaugeToPhys]; exact hlip _ _)
  rw [abs_one, vec4Norm_quatVec_sub] at key
  exact key

end TransportTrunkA

-- ============================================================================
-- Section 2: The single-link step at coefficient |β|/(2√3)
-- ============================================================================

section Steps

/-- Gradient Dobrushin coefficients `C_ij = |β| / (2√3) · shared(i, j)` (`i ≠ j`). -/
def gradCoef3 (β : ℝ) (L : FiniteLattice) : Matrix (Fin L.E) (Fin L.E) ℝ :=
  fun i j => if i = j then 0 else (|β| / (2 * Real.sqrt 3)) * (sharedPlaqCount L i j : ℝ)

lemma gradCoef3_nonneg (β : ℝ) (L : FiniteLattice) (i j : Fin L.E) : 0 ≤ gradCoef3 β L i j := by
  unfold gradCoef3; split_ifs
  · exact le_rfl
  · positivity

variable (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T)

open MathIR.YM.SU2WilsonGlauberHeatBathUniformGap (oscUpdate)

/-- **Lipschitz single-link step at the sharp constant.**  If `f` is continuous and
    link-Lipschitz with vector `ℓ ≥ 0`, then the single-link heat-bath conditional expectation at
    `i` is link-Lipschitz with `oscUpdate (gradCoef3 β L) i ℓ`
    (`0` at `i`, `ℓ_j + |β|/(2√3) · shared(i, j) · ℓ_i` at `j ≠ i`). -/
theorem hasLinkLip_condExpectLink_slab_third (β : ℝ)
    (i : Fin (slab4DTemporalFixed N hN T hT).E)
    {f : GaugeConfig (slab4DTemporalFixed N hN T hT).E → ℝ} (hf : Continuous f)
    {ℓ : Fin (slab4DTemporalFixed N hN T hT).E → ℝ} (hℓ : ∀ j, 0 ≤ ℓ j) (hlip : HasLinkLip f ℓ) :
    HasLinkLip (condExpectLink β (slab4DTemporalFixed N hN T hT) i f)
      (oscUpdate (gradCoef3 β (slab4DTemporalFixed N hN T hT)) i ℓ) := by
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
        (1 / (2 * Real.sqrt 3)) * ℓ i * ‖W₁ - W₂‖ :=
      abs_tiltedExpect_sub_le_of_chordLip_third W₂ W₁ (hℓ i) hg₂
        (fun w w' => hlip i (Finset.mem_univ _) U₂ w w')
    have hnorm := tempLinkStapleSum_update_sub_le N hN T hT β hij U u v
    have hc := chord_nonneg u v
    have hsq : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hcoef : 0 ≤ (1 / (2 * Real.sqrt 3)) * ℓ i := by
      have := hℓ i; positivity
    have h2 : (1 / (2 * Real.sqrt 3)) * ℓ i * ‖W₁ - W₂‖ ≤
        (1 / (2 * Real.sqrt 3)) * ℓ i *
          (|β| * (sharedPlaqCount (slab4DTemporalFixed N hN T hT) i j : ℝ) * chord u v) :=
      mul_le_mul_of_nonneg_left hnorm hcoef
    have htri : |tiltedExpect W₁ g₁ - tiltedExpect W₂ g₂| ≤
        |tiltedExpect W₁ g₁ - tiltedExpect W₁ g₂| + |tiltedExpect W₁ g₂ - tiltedExpect W₂ g₂| := by
      have := abs_add_le (tiltedExpect W₁ g₁ - tiltedExpect W₁ g₂)
        (tiltedExpect W₁ g₂ - tiltedExpect W₂ g₂)
      rwa [sub_add_sub_cancel] at this
    have hgc : gradCoef3 β (slab4DTemporalFixed N hN T hT) i j =
        (|β| / (2 * Real.sqrt 3)) * (sharedPlaqCount (slab4DTemporalFixed N hN T hT) i j : ℝ) := by
      unfold gradCoef3; rw [if_neg hij]
    rw [hgc]
    have hfin : (1 / (2 * Real.sqrt 3)) * ℓ i *
          (|β| * (sharedPlaqCount (slab4DTemporalFixed N hN T hT) i j : ℝ) * chord u v) =
        (|β| / (2 * Real.sqrt 3)) * (sharedPlaqCount (slab4DTemporalFixed N hN T hT) i j : ℝ) *
          ℓ i * chord u v := by
      field_simp
    nlinarith

end Steps

-- ============================================================================
-- Section 3: Instantiation on the temporal-gauge slab: rate (7/√3)|β|
-- ============================================================================

section Slab

open MathIR.YM.SU2WilsonGlauberHeatBathUniformGap (oscUpdate)
open MathIR.YM.SU2InfiniteVolumeLimitAndExpDecay (distSet)
open MathIR.YM.SU2WilsonUnconditionalCovarianceDecay (globalOsc)

variable (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T)

lemma gradCoef3_diag (β : ℝ) (a : Fin (slab4DTemporalFixed N hN T hT).E) :
    gradCoef3 β (slab4DTemporalFixed N hN T hT) a a = 0 := by
  simp [gradCoef3]

/-- Row sum of the sharp gradient coefficients: `≤ (7/√3)|β|` (14 plaquette neighbours). -/
lemma gradCoef3_row_sum_le (β : ℝ) (a : Fin (slab4DTemporalFixed N hN T hT).E) :
    ∑ b, gradCoef3 β (slab4DTemporalFixed N hN T hT) a b ≤ (7 / Real.sqrt 3) * |β| := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), gradCoef3_diag, zero_add]
  have hcongr : ∀ b ∈ Finset.univ.erase a, gradCoef3 β (slab4DTemporalFixed N hN T hT) a b =
      (|β| / (2 * Real.sqrt 3)) *
        (sharedPlaqCount (slab4DTemporalFixed N hN T hT) a b : ℝ) := fun b hb => by
    unfold gradCoef3; rw [if_neg (Finset.ne_of_mem_erase hb).symm]
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
  have h14 := slab4DTemporalFixed_sum_sharedPlaqCount_le_14 N hN T hT a
  have h14' : (∑ b ∈ Finset.univ.erase a,
      (sharedPlaqCount (slab4DTemporalFixed N hN T hT) a b : ℝ)) ≤ 14 := by exact_mod_cast h14
  have hsq : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  calc (|β| / (2 * Real.sqrt 3)) *
        ∑ b ∈ Finset.univ.erase a, (sharedPlaqCount (slab4DTemporalFixed N hN T hT) a b : ℝ)
      ≤ (|β| / (2 * Real.sqrt 3)) * 14 := mul_le_mul_of_nonneg_left h14' (by positivity)
    _ = (7 / Real.sqrt 3) * |β| := by field_simp; ring

lemma gradCoef3_range (β : ℝ) (a b : Fin (slab4DTemporalFixed N hN T hT).E)
    (h : 1 < tdist N hN T hT a b) : gradCoef3 β (slab4DTemporalFixed N hN T hT) a b = 0 := by
  unfold gradCoef3
  split_ifs with hab
  · rfl
  · have h0 : sharedPlaqCount (slab4DTemporalFixed N hN T hT) a b = 0 := by
      by_contra hne
      have := shared_pos_tdist_le N hN T hT (Nat.pos_of_ne_zero hne)
      omega
    simp [h0]

lemma lipStep_slab_third (β : ℝ) :
    LipStep β (slab4DTemporalFixed N hN T hT) (gradCoef3 β (slab4DTemporalFixed N hN T hT)) :=
  fun i _f _ℓ hf hℓ hlip => hasLinkLip_condExpectLink_slab_third N hN T hT β i hf hℓ hlip

/-- **Volume-uniform Lipschitz covariance decay on the temporal-gauge slab, window
    `7|β| < √3`.**
      `|Cov(F, G)| ≤ ½ · osc(G) · (Σ ℓ) · ((7/√3)|β|)^D`. -/
theorem slab_lipschitz_covariance_decay_third (β : ℝ) (hβ0 : β ≠ 0)
    (hβ : 7 * |β| < Real.sqrt 3)
    {B : Finset (Fin (slab4DTemporalFixed N hN T hT).E)} (hB : B.Nonempty)
    {F G : GaugeConfig (slab4DTemporalFixed N hN T hT).E → ℝ} (hF : Continuous F)
    (hG : Continuous G) (hG_indep : ∀ i, i ∉ B → ∀ U u, G (Function.update U i u) = G U)
    {ℓ : Fin (slab4DTemporalFixed N hN T hT).E → ℝ} (hℓ : ∀ j, 0 ≤ ℓ j) (hlip : HasLinkLip F ℓ)
    {D : ℕ} (hsep : ∀ i, ℓ i ≠ 0 → D ≤ distSet (tdist N hN T hT) i B) :
    |wilsonCovCan β (slab4DTemporalFixed N hN T hT) F G| ≤
      (1 / 2) * globalOsc G * (∑ i, ℓ i) * ((7 / Real.sqrt 3) * |β|) ^ D := by
  have hsq : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hρ0 : 0 < (7 / Real.sqrt 3) * |β| := by have := abs_pos.mpr hβ0; positivity
  have hρ1 : (7 / Real.sqrt 3) * |β| < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hsq]; exact hβ
  exact lip_covariance_decay β (slab4DTemporalFixed N hN T hT)
    (gradCoef3_nonneg β _) (gradCoef3_diag N hN T hT β) (lipStep_slab_third N hN T hT β)
    (tdist N hN T hT) (tdist_self N hN T hT) (tdist_triangle N hN T hT)
    (gradCoef3_range N hN T hT β) hρ0 hρ1 (gradCoef3_row_sum_le N hN T hT β) hB hF hG hG_indep
    hℓ hlip hsep

end Slab

-- ============================================================================
-- Section 4: Regularized slice observables and the transfer contraction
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

variable {N : ℕ} [NeZero N]

/-- **Volume-uniform slab decay at rate `(7/√3)|β|` for continuous slice observables.**
    For `N ≥ 3`, `β ≠ 0`, `7|β| < √3`, continuous bounded measurable `f, g` with `|f| ≤ M`:
      `|Cov| ≤ ½ · osc(g) · (3N³ · 7|β| M) · ((7/√3)|β|)^b`,
    a constant independent of `a, b, r`. -/
theorem lifted_slab_lipschitz_decay_third (hN : 3 ≤ N) (β : ℝ) (hβ0 : β ≠ 0)
    (hβ : 7 * |β| < Real.sqrt 3)
    (f g : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N)))
    (hf : Continuous f) (hg : Continuous g) {M : ℝ} (hM : ∀ x, |f x| ≤ M) (a b r : ℕ) :
    |wilsonCovCan β (slab4DTemporalFixed N hN (a + b + r + 3) (by omega))
        (liftSlice hN (a + b + r + 3) (by omega) ⟨a + 1, by omega⟩ f ∘
          embedSpatial N (a + b + r + 3))
        (liftSlice hN (a + b + r + 3) (by omega) ⟨a + b + 2, by omega⟩ g ∘
          embedSpatial N (a + b + r + 3))| ≤
      (1 / 2) * sliceOsc (g : SpatialConfig (spatialTorus3D N) → ℝ) *
        ((Fintype.card (Site3 N × Fin 3) : ℝ) * (7 * |β| * M)) *
        ((7 / Real.sqrt 3) * |β|) ^ b := by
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
  have hdec := slab_lipschitz_covariance_decay_third N hN TT hT β hβ0 hβ hB hF'c hGc hG_indep
    hℓs_nn hreg hsep
  rw [hcov] at hdec
  have hsq : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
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
  have hρ0 : 0 ≤ ((7 / Real.sqrt 3) * |β|) ^ b := by positivity
  calc |wilsonCovCan β L F G|
      ≤ (1 / 2) * globalOsc G * (∑ i, ℓs i) * ((7 / Real.sqrt 3) * |β|) ^ b := hdec
    _ ≤ (1 / 2) * sliceOsc (g : SpatialConfig (spatialTorus3D N) → ℝ) *
          ((Fintype.card (Site3 N × Fin 3) : ℝ) * (7 * |β| * M)) *
          ((7 / Real.sqrt 3) * |β|) ^ b := by
        have h1 : globalOsc G * (∑ i, ℓs i) ≤
            sliceOsc (g : SpatialConfig (spatialTorus3D N) → ℝ) *
              ((Fintype.card (Site3 N × Fin 3) : ℝ) * (7 * |β| * M)) :=
          mul_le_mul hGle hsum hsum0 (hG0.trans hGle)
        have h2 := mul_le_mul_of_nonneg_right h1 hρ0
        nlinarith

/-- The `(7/√3)β` slab decay as an instance of `BridgeForwardInterface.SlabDecay`. -/
theorem lipschitz_slabDecay_third (hN : 3 ≤ N) {β : ℝ} (hβ : 0 < β) (h7 : 7 * β < Real.sqrt 3)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N))) (hf : Continuous f) :
    SlabDecay hN β ((7 / Real.sqrt 3) * β) f := by
  obtain ⟨M, hM⟩ := f.bounded'
  have hsq : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hρ0 : 0 < (7 / Real.sqrt 3) * β := by positivity
  refine ⟨(1 / 2) * sliceOsc (f : SpatialConfig (spatialTorus3D N) → ℝ) *
      ((Fintype.card (Site3 N × Fin 3) : ℝ) * (7 * β * M)) / ((7 / Real.sqrt 3) * β),
    fun a b r => ?_⟩
  have h := lifted_slab_lipschitz_decay_third hN β hβ.ne' (by rw [abs_of_pos hβ]; exact h7) f f
    hf hf hM a b r
  rw [abs_of_pos hβ] at h
  refine h.trans (le_of_eq ?_)
  rw [pow_succ]
  field_simp

/-- **HEADLINE — volume-uniform transfer contraction on the window `0 < β < √3/7`.**
    For `N ≥ 3`, `0 < β`, `7β < √3`, and every bounded measurable spatially gauge-invariant slice
    observable `φ` with `⟨φ, ψ₀⟩ = 0` in `L²(sliceHaar)`,
      `‖T_norm φ‖₂ ≤ (7/√3) β ‖φ‖₂`.
    Same objects as `BridgeForwardLipschitz.lipschitz_transfer_gap_physical`; the window
    `√3/7 ≈ 0.2474` strictly contains `√2/7 ≈ 0.2020`. -/
theorem lipschitz_transfer_gap_physical_third (hN : 3 ≤ N) {β : ℝ} (hβ : 0 < β)
    (h7 : 7 * β < Real.sqrt 3)
    (φ : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N)))
    (hφi : IsGaugeInvariantObs (spatialTorus3D N) φ)
    (hφo : l2Inner (sliceHaar (spatialTorus3D N)) φ
      (canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 = 0) :
    l2Norm (sliceHaar (spatialTorus3D N))
        (transferOpNorm (canonicalPrincipalEigenpair (spatialTorus3D N) β) φ) ≤
      (7 / Real.sqrt 3) * β * l2Norm (sliceHaar (spatialTorus3D N)) φ := by
  have hsq : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  exact transfer_gap_of_slabDecay hN hβ.le (by positivity)
    (fun f hf _ => lipschitz_slabDecay_third hN hβ h7 f hf) φ hφi hφo

/-- Non-vacuity of the hypothesis class: a nonzero admissible `φ` exists for every `β` (re-export
    of the √2/7 lemma).  Non-emptiness of the window is `six_twentyfifths_in_third_window`. -/
theorem lipschitz_transfer_gap_physical_third_nonvacuous (hN : 3 ≤ N) (β : ℝ) :
    ∃ φ : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N)),
      IsGaugeInvariantObs (spatialTorus3D N) φ ∧
      l2Inner (sliceHaar (spatialTorus3D N)) φ
        (canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 = 0 ∧
      0 < l2Norm (sliceHaar (spatialTorus3D N)) φ :=
  lipschitz_transfer_gap_physical_nonvacuous hN β

end Lifted

-- ============================================================================
-- Section 5: Window comparison
-- ============================================================================

theorem sqrt_two_div_seven_lt_sqrt_three_div_seven : Real.sqrt 2 / 7 < Real.sqrt 3 / 7 :=
  MathIR.YM.SU2UnconditionalW1DobrushinWindow.sqrt_two_div_seven_lt_sqrt_three_div_seven

/-- `β = 6/25 = 0.24` lies in the new window `7β < √3` (`1.68 < 1.732…`) and outside the
    previous window `7β < √2` (`1.68 > 1.414…`). -/
theorem six_twentyfifths_in_third_window :
    0 < (6 / 25 : ℝ) ∧ 7 * (6 / 25 : ℝ) < Real.sqrt 3 ∧ ¬ (7 * (6 / 25 : ℝ) < Real.sqrt 2) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  refine ⟨by norm_num, ?_, ?_⟩
  · nlinarith
  · intro h; nlinarith

section Concrete

open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.SlabTransferChainBridge
open MathIR.YM.SlabTransferDecay

/-- Concrete instance of the headline at `β = 6/25`, a coupling outside `7β < √2`. -/
theorem lipschitz_transfer_gap_physical_six_twentyfifths {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (φ : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N)))
    (hφi : IsGaugeInvariantObs (spatialTorus3D N) φ)
    (hφo : l2Inner (sliceHaar (spatialTorus3D N)) φ
      (canonicalPrincipalEigenpair (spatialTorus3D N) (6 / 25)).ψ0 = 0) :
    l2Norm (sliceHaar (spatialTorus3D N))
        (transferOpNorm (canonicalPrincipalEigenpair (spatialTorus3D N) (6 / 25)) φ) ≤
      (7 / Real.sqrt 3) * (6 / 25) * l2Norm (sliceHaar (spatialTorus3D N)) φ :=
  lipschitz_transfer_gap_physical_third hN six_twentyfifths_in_third_window.1
    six_twentyfifths_in_third_window.2.1 φ hφi hφo

end Concrete

end

end MathIR.YM.BridgeForwardLipschitzThird

#print axioms MathIR.YM.BridgeForwardLipschitzThird.abs_su2TiltedExpect_sub_le_of_lip_third
#print axioms MathIR.YM.BridgeForwardLipschitzThird.abs_tiltedExpect_sub_le_of_chordLip_third
#print axioms MathIR.YM.BridgeForwardLipschitzThird.hasLinkLip_condExpectLink_slab_third
#print axioms MathIR.YM.BridgeForwardLipschitzThird.gradCoef3_row_sum_le
#print axioms MathIR.YM.BridgeForwardLipschitzThird.slab_lipschitz_covariance_decay_third
#print axioms MathIR.YM.BridgeForwardLipschitzThird.lifted_slab_lipschitz_decay_third
#print axioms MathIR.YM.BridgeForwardLipschitzThird.lipschitz_slabDecay_third
#print axioms MathIR.YM.BridgeForwardLipschitzThird.lipschitz_transfer_gap_physical_third
#print axioms MathIR.YM.BridgeForwardLipschitzThird.lipschitz_transfer_gap_physical_third_nonvacuous
#print axioms MathIR.YM.BridgeForwardLipschitzThird.six_twentyfifths_in_third_window
#print axioms MathIR.YM.BridgeForwardLipschitzThird.lipschitz_transfer_gap_physical_six_twentyfifths
