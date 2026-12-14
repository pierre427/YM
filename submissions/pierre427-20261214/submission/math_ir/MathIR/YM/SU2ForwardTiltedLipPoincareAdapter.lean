/-
  MathIR/YM/SU2ForwardTiltedLipPoincareAdapter.lean
  -------------------------------------------------
  Unconditional Single-Link `S³` Tilted Lipschitz Poincaré Adapters (`C_var = 1/2`
  and `C_var = 1/3`) and Unconditional 4D `SU(2)` Slab Exponential
  Covariance Decay on `0 < |β| < √2 / 7` and `0 < |β| < √3 / 7`.

  Toolchain: Lean 4.32.0 (MathIR quarantined Mathlib package, targeted
  `import Mathlib.<Submodule>` only, zero `sorry`/`admit`/`axiom`/`native_decide`,
  zero compiler warnings, standard axioms `[propext, Classical.choice, Quot.sound]`
  only).
  Scope: `exploratory_research` (makes no claim about `src/mlx2/` runtime code).

  Constructive Yang–Mills (Category C — Direct Discharge of `hpoin`):
  1. **Part 1 — Exact `C_var = 1/2` Adapter:**
     - `su2ChordDist_window_eq_gradient`: exact metric equality between
       `SU2UnconditionalW1DobrushinWindow.su2ChordDist` and
       `SU2WilsonGradientDobrushinMassGap.su2ChordDist`.
     - `satisfiesTiltedLipPoincare_half`: directly discharges
       `SatisfiesTiltedLipPoincare (1 / 2) β` for all `β : ℝ` from
       `SU2WilsonGradientDobrushinMassGap.su2TiltedVar_le_half_lip_sq`.
     - `wilson_4d_slab_full_gauge_invariant_w1_half_exp_decay_unconditional`:
       unconditional (zero `hpoin` hypothesis) volume-uniform exponential
       covariance decay on `Slab4D Lx Ly Lz Lt` for `0 < |β| < √2 / 7 ≈ 0.20203`.
  2. **Part 2 — Proof of the `C_var = 1/3` Bound (`λ₁(μ_z) ≥ 3`):**
     - Uses the singularity-free polar-angle parametrization
       `polarAngleToVec4 θ ω = (cos θ, sin θ · ω)` on `[0, π] × S²` and exact
       change of variables `∫_{-1}^1 H(x) s3Weight z x dx = ∫_0^π H(cos θ) vmfWeight z θ dθ`.
     - Decomposes `F(θ, ω) = Fbar(θ) + G(θ, ω)` with slicewise Pythagoras on `μ_S2`.
     - Applies `SU2VonMisesFisherAllCouplingGap.vmf_radial_poincare_ge_three` to
       `Fbar - μ_bar` and `vmf_nonzonal_poincare_ge_three` (`l = 1`) pointwise in
       `ω` to `G(·, ω)`, followed by Fubini on `(Ioc 0 π) × S²` and
       `SU2WilsonGradientDobrushinMassGap.s2_full_poincare_half` on every `θ`-slice,
       where `sin² θ` in `s2GradSq` cancels `1 / sin² θ` in the centrifugal term
       exactly and combines with `(∂_θ F)²` to yield the exact `S³` tangential
       gradient norm squared `|∇_{S³} f|² ≤ L²`.
     - Proves `su2TiltedVar_axis_le_third_lip_sq_smooth`, lifts to ALL
       `L`-chordal-Lipschitz `f : SU2 → ℝ` via `unitStapleSU2` rotation invariance
       and Boltzmann convolution smoothing (`su2Smooth M g → g`), proving
       `su2TiltedVar_le_third_lip_sq`, `satisfiesTiltedLipPoincare_third`
       (`SatisfiesTiltedLipPoincare (1 / 3) β`), and
       `wilson_4d_slab_full_gauge_invariant_w1_third_exp_decay_unconditional`
       (zero `hpoin` hypothesis, valid for `0 < |β| < √3 / 7 ≈ 0.24743`, strictly
       unlocking `β = 6 / 25 = 0.24`).

  `what_it_does_not_establish`:
  - Discharges `hpoin` on `Slab4D` gauge-invariant covariance (`HasSiteLipOsc` /
    `wilson_4d_slab_full_gauge_invariant_w1_*_exp_decay`), NOT yet the
    `Slab4D → spatialTorus3D` transfer-operator conversion.
  - Does not extend the mixing window to intermediate/weak coupling (`β ≥ 1`) or
    establish the 4D continuum limit `a → 0`.
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2UnconditionalW1DobrushinWindowBridge
import MathIR.YM.SU2WilsonGradientDobrushinMassGapBridge
import MathIR.YM.SU2VonMisesFisherAllCouplingGapBridge

set_option maxHeartbeats 800000

open scoped BigOperators ENNReal RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace MathIR.YM.SU2ForwardTiltedLipPoincareAdapter

noncomputable section

open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU2TuranBesselCovarianceAndDoubledMassGap
open MathIR.YM.SU2TiltedS3AllCouplingSpectralGap
open MathIR.YM.SU2TemporalGaugeDobrushinMassGapWindow
open MathIR.YM.SU2InfiniteVolumeLimitAndExpDecay
open MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap (plaqHasLink)
open MathIR.YM.SU2UnconditionalW1DobrushinWindow
open MathIR.YM.SU2VonMisesFisherAllCouplingGap
open MathIR.YM.SU2HaarWeylPushforward (sqNorm4 sqNorm4_nonneg)
open MathIR.YM.GaussianAndS3FullPoincare (isCompact_closedUnitBall4)
open MathIR.YM.CoarseBlockHolleyStroock (probVariance)

-- ============================================================================
-- Part 1: Exact `C_var = 1/2` Adapter and Unconditional `√2 / 7` Window
-- ============================================================================

section HalfAdapter

/-- Exact metric equality between the chordal distances defined in
    `SU2UnconditionalW1DobrushinWindowBridge` and
    `SU2WilsonGradientDobrushinMassGapBridge`. -/
theorem su2ChordDist_window_eq_gradient (u v : SU2) :
    SU2UnconditionalW1DobrushinWindow.su2ChordDist u v =
      SU2WilsonGradientDobrushinMassGap.su2ChordDist u v := by
  rfl

/-- **Exact `C_var = 1/2` Single-Link Tilted Lipschitz Poincaré Adapter:**
    Discharges `SatisfiesTiltedLipPoincare (1 / 2) β` for EVERY `β : ℝ` directly
    from `SU2WilsonGradientDobrushinMassGap.su2TiltedVar_le_half_lip_sq`. -/
theorem satisfiesTiltedLipPoincare_half (β : ℝ) :
    SatisfiesTiltedLipPoincare (1 / 2) β := by
  intro S L f hL _hf_meas hLip
  exact SU2WilsonGradientDobrushinMassGap.su2TiltedVar_le_half_lip_sq β S hL fun u v => by
    rw [← su2ChordDist_window_eq_gradient]
    exact hLip u v

/-- **UNCONDITIONAL HEADLINE COROLLARY 1 (`C_var = 1/2`, `0 < |β| < √2 / 7 ≈ 0.20203`):**
    Zero `hpoin` hypothesis. Volume-uniform exponential covariance decay on the full
    4D `Slab4D Lx Ly Lz Lt` Wilson measure at strictly positive mass
    `m_W1_half β = -Real.log ((7 / √2) * |β|)`. -/
theorem wilson_4d_slab_full_gauge_invariant_w1_half_exp_decay_unconditional
    {Lx Ly Lz Lt : ℕ} (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    {β M_F M_G : ℝ} {D : ℕ}
    (hβ0 : β ≠ 0) (hβ_lt : |β| < Real.sqrt 2 / 7)
    {F G : (Slab4DLink Lx Ly Lz Lt → SU2) → ℝ}
    (hF_meas : Measurable F) (hG_meas : Measurable G)
    (hF_bd : ∀ U, |F U| ≤ M_F) (hG_bd : ∀ U, |G U| ≤ M_G)
    (hF_inv : ∀ g U, F (gaugeTransform (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt) g U) = F U)
    (hG_inv : ∀ g U, G (gaugeTransform (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt) g U) = G U)
    (dist : Fin (slab4DSpatialCard Lx Ly Lz Lt) → Fin (slab4DSpatialCard Lx Ly Lz Lt) → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    (hsp_range : ∀ p ∈ (slab4DTempComplex Lx Ly Lz Lt).spatial, ∀ i j,
      plaqHasLink i p = true → plaqHasLink j p = true → dist i j ≤ 1)
    (htm_range : ∀ q ∈ (slab4DTempComplex Lx Ly Lz Lt).temporal,
      dist q.1 q.2 ≤ 1 ∧ dist q.2 q.1 ≤ 1)
    {lip : Fin (slab4DSpatialCard Lx Ly Lz Lt) → ℝ}
    {S_G : Finset (Fin (slab4DSpatialCard Lx Ly Lz Lt))}
    (hLip : HasSiteLipOsc
      (fun U : Fin (slab4DSpatialCard Lx Ly Lz Lt) → SU2 =>
        F (Sum.elim (U ∘ slab4DSpatialEquiv Lx Ly Lz Lt) (fun _ => SU2.one))) lip)
    (hG_supp : ∀ i, i ∉ S_G → ∀ U u,
      G (Sum.elim ((Function.update U i u) ∘ slab4DSpatialEquiv Lx Ly Lz Lt) (fun _ => SU2.one)) =
        G (Sum.elim (U ∘ slab4DSpatialEquiv Lx Ly Lz Lt) (fun _ => SU2.one)))
    (hsep : ∀ i, lip i ≠ 0 → D ≤ distSet dist i S_G) :
    let E_full := wilsonExpect (prodHaar (Slab4DLink Lx Ly Lz Lt)) β (slab4DPlaqs Lx Ly Lz Lt)
    0 < m_W1_half β ∧
    |E_full (fun U => F U * G U) - E_full F * E_full G| ≤
      2 * M_G * (∑ i, lip i) * Real.exp (-m_W1_half β * (D : ℝ)) :=
  wilson_4d_slab_full_gauge_invariant_w1_half_exp_decay hLx hLy hLz hβ0 hβ_lt
    (satisfiesTiltedLipPoincare_half β) hF_meas hG_meas hF_bd hG_bd hF_inv hG_inv
    dist hdist_self hdist_tri hsp_range htm_range hLip hG_supp hsep

end HalfAdapter

-- ============================================================================
-- Part 2: Proof of the `C_var = 1/3` Bound via Polar-Angle Decomposition,
--         Barta–Picone (`λ₀, λ₁ ≥ 3`), and `S²` Poincaré (`λ_{S²} ≥ 2`)
-- ============================================================================

section ThirdPoincare

open SU2WilsonGradientDobrushinMassGap (sqNorm3 sqNorm3_nonneg μ_S2 μ_S2_ae_sqNorm3_eq_one
  s2GradSq s2GradSq_nonneg s2_full_poincare_half polarToVec4 continuous_polarToVec4
  sqNorm4_polarToVec4 su2TiltedVar_axis_eq_polar_prod s3_tangential_grad_sq_le_of_chordLip)

/-- Singularity-free polar-angle map `(θ, ω) ↦ (cos θ, sin θ · ω) ∈ ℝ⁴`. -/
def polarAngleToVec4 (θ : ℝ) (ω : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![Real.cos θ, Real.sin θ * ω 0, Real.sin θ * ω 1, Real.sin θ * ω 2]

lemma continuous_polarAngleToVec4 :
    Continuous (fun p : ℝ × (Fin 3 → ℝ) => polarAngleToVec4 p.1 p.2) := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact Real.continuous_cos.comp continuous_fst
  · exact (Real.continuous_sin.comp continuous_fst).mul ((continuous_apply 0).comp continuous_snd)
  · exact (Real.continuous_sin.comp continuous_fst).mul ((continuous_apply 1).comp continuous_snd)
  · exact (Real.continuous_sin.comp continuous_fst).mul ((continuous_apply 2).comp continuous_snd)

lemma sqNorm4_polarAngleToVec4 (θ : ℝ) {ω : Fin 3 → ℝ} (hω : sqNorm3 ω = 1) :
    sqNorm4 (polarAngleToVec4 θ ω) = 1 := by
  unfold sqNorm4 polarAngleToVec4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  unfold sqNorm3 at hω
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc
    Real.cos θ ^ 2 + (Real.sin θ * ω 0) ^ 2 + (Real.sin θ * ω 1) ^ 2 + (Real.sin θ * ω 2) ^ 2
        = Real.cos θ ^ 2 + Real.sin θ ^ 2 * (ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2) := by ring
    _ = Real.cos θ ^ 2 + Real.sin θ ^ 2 * 1 := by rw [hω]
    _ = 1 := by linarith

lemma polarToVec4_cos_eq_polarAngleToVec4 {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) Real.pi)
    (ω : Fin 3 → ℝ) :
    polarToVec4 (Real.cos θ) ω = polarAngleToVec4 θ ω := by
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hsqrt : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    rw [h1, Real.sqrt_sq hsin_nn]
  funext i
  fin_cases i <;> simp [polarToVec4, polarAngleToVec4, hsqrt]

/-- Exact change-of-variables identity between `x ∈ [-1, 1]` with `s3Weight z x` and
    `θ ∈ [0, π]` with `vmfWeight z θ = sin² θ · exp(z cos θ)`. -/
lemma integral_s3Weight_eq_vmfWeight (z : ℝ) {H : ℝ → ℝ}
    (hH : ContinuousOn H (Icc (-1 : ℝ) 1)) :
    ∫ x in (-1 : ℝ)..1, H x * s3Weight z x =
      ∫ θ in (0 : ℝ)..Real.pi, H (Real.cos θ) * vmfWeight z θ := by
  have hf_cont : ContinuousOn (fun x => H x * s3Weight z x) (Icc (-1 : ℝ) 1) :=
    hH.mul (s3Weight_continuous z).continuousOn
  have hcos_maps : MapsTo Real.cos (uIcc (0 : ℝ) Real.pi) (Icc (-1 : ℝ) 1) :=
    fun θ _ => ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hcomp := intervalIntegral.integral_comp_mul_deriv'
    (a := (0 : ℝ)) (b := Real.pi)
    (f := Real.cos) (f' := fun θ => -Real.sin θ)
    (g := fun x => H x * s3Weight z x)
    (fun θ _ => Real.hasDerivAt_cos θ)
    Real.continuous_sin.neg.continuousOn
    (hf_cont.mono (Set.image_subset_iff.mpr hcos_maps))
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hcomp
  have hpos := congrArg Neg.neg hcomp
  rw [neg_neg] at hpos
  rw [← hpos, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hsqrt : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    rw [h1, Real.sqrt_sq hsin_nn]
  dsimp only [Function.comp_apply]
  unfold s3Weight vmfWeight
  rw [hsqrt]
  ring

lemma s3Moment_zero_eq_vmfWeight (z : ℝ) :
    s3Moment z 0 = ∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ := by
  unfold s3Moment
  have h := integral_s3Weight_eq_vmfWeight z (H := fun _ => (1 : ℝ)) continuousOn_const
  simpa only [pow_zero, one_mul] using h

private lemma abs_coord3_le_one {ω : Fin 3 → ℝ} (hω : sqNorm3 ω = 1) (j : Fin 3) :
    |ω j| ≤ 1 := by
  unfold sqNorm3 at hω
  fin_cases j
  · change |ω 0| ≤ 1
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (ω 1), sq_nonneg (ω 2)],
      by nlinarith [sq_nonneg (ω 1), sq_nonneg (ω 2)]⟩
  · change |ω 1| ≤ 1
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 2)],
      by nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 2)]⟩
  · change |ω 2| ≤ 1
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1)],
      by nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1)]⟩

private lemma continuous_slice_fst {H : ℝ → (Fin 3 → ℝ) → ℝ}
    (hH : Continuous (fun p : ℝ × (Fin 3 → ℝ) => H p.1 p.2)) (ω : Fin 3 → ℝ) :
    Continuous (fun θ => H θ ω) :=
  hH.comp (continuous_id.prodMk continuous_const)

/-- Continuity of `θ ↦ ∫ ω, H θ ω ∂μ_S2` for bounded continuous `H`. -/
private lemma continuous_integral_μ_S2 {H : ℝ → (Fin 3 → ℝ) → ℝ} {B : ℝ}
    (hH_cont : Continuous (fun p : ℝ × (Fin 3 → ℝ) => H p.1 p.2))
    (hH_bd : ∀ θ : ℝ, ∀ ω : Fin 3 → ℝ, sqNorm3 ω = 1 → |H θ ω| ≤ B) :
    Continuous (fun θ : ℝ => ∫ ω, H θ ω ∂μ_S2) := by
  refine continuous_of_dominated
    (fun θ => (hH_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun θ => μ_S2_ae_sqNorm3_eq_one.mono fun ω hω => by rw [Real.norm_eq_abs]; exact hH_bd θ ω hω)
    (integrable_const B)
    (ae_of_all _ fun ω => hH_cont.comp (continuous_id.prodMk continuous_const))

/-- Integrability of `ω ↦ ∫ θ in 0..π, H θ ω` under `μ_S2` for bounded continuous `H`. -/
private lemma integrable_intervalIntegral_μ_S2 {H : ℝ → (Fin 3 → ℝ) → ℝ} {B : ℝ}
    (hH_cont : Continuous (fun p : ℝ × (Fin 3 → ℝ) => H p.1 p.2))
    (hH_bd : ∀ θ ∈ Icc (0 : ℝ) Real.pi, ∀ ω : Fin 3 → ℝ, sqNorm3 ω = 1 → |H θ ω| ≤ B) :
    Integrable (fun ω => ∫ θ in (0 : ℝ)..Real.pi, H θ ω) μ_S2 := by
  refine Integrable.of_bound ?_ (Real.pi * B) ?_
  · have hcont : Continuous (fun ω => ∫ θ in (0 : ℝ)..Real.pi, H θ ω) := by
      simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
      let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) Real.pi)
      haveI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
      refine continuous_iff_continuousAt.mpr fun ω₀ => ?_
      have hB3 : IsCompact (Icc (0 : ℝ) Real.pi ×ˢ Metric.closedBall ω₀ 1) :=
        isCompact_Icc.prod (isCompact_closedBall ω₀ 1)
      obtain ⟨C, hC⟩ := hB3.exists_bound_of_continuousOn hH_cont.continuousOn
      refine continuousAt_of_dominated (bound := fun _ => C)
        (Eventually.of_forall fun ω => (hH_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
        ?_ (integrable_const C)
        (ae_of_all _ fun θ => (hH_cont.comp (continuous_const.prodMk continuous_id)).continuousAt)
      filter_upwards [Metric.ball_mem_nhds ω₀ zero_lt_one] with ω hω
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      exact hC (θ, ω) ⟨⟨hθ.1.le, hθ.2⟩, Metric.ball_subset_closedBall hω⟩
    exact hcont.aestronglyMeasurable
  · filter_upwards [μ_S2_ae_sqNorm3_eq_one] with ω hω
    rw [Real.norm_eq_abs]
    calc |∫ θ in (0 : ℝ)..Real.pi, H θ ω|
        ≤ ∫ θ in (0 : ℝ)..Real.pi, |H θ ω| :=
          intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
      _ ≤ ∫ _θ in (0 : ℝ)..Real.pi, B :=
          intervalIntegral.integral_mono_on Real.pi_pos.le
            ((hH_cont.comp (continuous_id.prodMk continuous_const)).abs.intervalIntegrable _ _)
            intervalIntegrable_const (fun θ hθ => hH_bd θ hθ ω hω)
      _ = Real.pi * B := by simp

/-- Exact Fubini swap between `∫ θ in 0..π` and `∫ ω ∂μ_S2` for bounded continuous integrands. -/
private lemma integral_vmf_swap_μ_S2 {H : ℝ → (Fin 3 → ℝ) → ℝ} {B : ℝ}
    (hH_cont : Continuous (fun p : ℝ × (Fin 3 → ℝ) => H p.1 p.2))
    (hH_bd : ∀ θ ∈ Icc (0 : ℝ) Real.pi, ∀ ω : Fin 3 → ℝ, sqNorm3 ω = 1 → |H θ ω| ≤ B) :
    ∫ ω, (∫ θ in (0 : ℝ)..Real.pi, H θ ω) ∂μ_S2 =
      ∫ θ in (0 : ℝ)..Real.pi, (∫ ω, H θ ω ∂μ_S2) := by
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) Real.pi)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have hInt : Integrable (Function.uncurry fun ω θ => H θ ω) (μ_S2.prod ν) := by
    refine Integrable.of_bound (hH_cont.comp continuous_swap).aestronglyMeasurable B ?_
    have h1 : ∀ᵐ p ∂(μ_S2.prod ν), sqNorm3 p.1 = 1 :=
      Measure.quasiMeasurePreserving_fst.ae μ_S2_ae_sqNorm3_eq_one
    have h2 : ∀ᵐ p ∂(μ_S2.prod ν), p.2 ∈ Ioc (0 : ℝ) Real.pi :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h1, h2] with p hω hθ
    rw [Real.norm_eq_abs]
    exact hH_bd p.2 ⟨hθ.1.le, hθ.2⟩ p.1 hω
  have hswap := integral_integral_swap hInt
  simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  exact hswap

/-- For any continuous `h : (Fin 4 → ℝ) → ℝ`, the polar product expectation equals the
    `vmfWeight`-weighted `θ ∈ [0, π]` integral of its `S²`-slice averages. -/
private lemma integral_polar_prod_eq_vmf (z : ℝ) {h : (Fin 4 → ℝ) → ℝ} (hh : Continuous h) :
    ∫ p : ℝ × (Fin 3 → ℝ), h (polarToVec4 p.1 p.2) ∂((s3TiltedMeasure z).prod μ_S2) =
      (∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * (∫ ω, h (polarAngleToVec4 θ ω) ∂μ_S2)) /
        s3Moment z 0 := by
  haveI : IsProbabilityMeasure (s3TiltedMeasure z) := isProbabilityMeasure_s3TiltedMeasure z
  have hB4 : IsCompact { u : Fin 4 → ℝ | sqNorm4 u ≤ 1 } := isCompact_closedUnitBall4
  obtain ⟨M, hM⟩ := hB4.exists_bound_of_continuousOn hh.continuousOn
  have hp_int : Integrable (fun p : ℝ × (Fin 3 → ℝ) => h (polarToVec4 p.1 p.2))
      ((s3TiltedMeasure z).prod μ_S2) := by
    refine Integrable.of_bound (hh.comp continuous_polarToVec4).aestronglyMeasurable M ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (s3TiltedMeasure_ae_mem_Icc z),
      Measure.quasiMeasurePreserving_snd.ae μ_S2_ae_sqNorm3_eq_one] with p hx hω
    exact hM _ (by change sqNorm4 (polarToVec4 p.1 p.2) ≤ 1; rw [sqNorm4_polarToVec4 hx hω])
  rw [integral_prod _ hp_int]
  let clamp : ℝ → ℝ := fun x => max (-1 : ℝ) (min 1 x)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ x : ℝ, clamp x ∈ Icc (-1 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_eq : ∀ x ∈ Icc (-1 : ℝ) 1, clamp x = x := fun x hx => by
    dsimp only [clamp]
    rw [min_eq_right hx.2, max_eq_right hx.1]
  let Hc : ℝ → ℝ := fun x => ∫ ω, h (polarToVec4 (clamp x) ω) ∂μ_S2
  have hHc_cont : Continuous Hc :=
    continuous_integral_μ_S2
      (H := fun x ω => h (polarToVec4 (clamp x) ω)) (B := M)
      (hh.comp (continuous_polarToVec4.comp ((hclamp_cont.comp continuous_fst).prodMk continuous_snd)))
      (fun x ω hω => by
        simpa [Real.norm_eq_abs] using hM _ (by
          change sqNorm4 (polarToVec4 (clamp x) ω) ≤ 1; rw [sqNorm4_polarToVec4 (hclamp_mem x) hω]))
  have hae_eq : (fun x : ℝ => ∫ ω, h (polarToVec4 x ω) ∂μ_S2) =ᵐ[s3TiltedMeasure z] Hc := by
    filter_upwards [s3TiltedMeasure_ae_mem_Icc z] with x hx
    dsimp only [Hc]
    rw [hclamp_eq x hx]
  rw [integral_congr_ae hae_eq, integral_s3TiltedMeasure_eq z Hc]
  unfold s3Expect
  rw [integral_s3Weight_eq_vmfWeight z hHc_cont.continuousOn]
  congr 1
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
  have hcos_mem : Real.cos θ ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  dsimp only [Hc]
  rw [mul_comm]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [hclamp_eq (Real.cos θ) hcos_mem, polarToVec4_cos_eq_polarAngleToVec4 hθ ω]

/-- **SMOOTH ALL-COUPLING UNIFORM `S³` LIPSCHITZ POINCARÉ INEQUALITY (`C = 1 / 3`):**
    For EVERY `z : ℝ` and EVERY `C²` function `f : (Fin 4 → ℝ) → ℝ` that is
    `L`-chordal-Lipschitz on `S³`:
      `su2TiltedVar z ![1, 0, 0, 0] (fun u => f (SU2.toVec4 u)) ≤ (1 / 3) * L ^ 2`.

    Proved via singularity-free polar-angle coordinates `θ ∈ [0, π]` +
    `vmf_radial_poincare_ge_three` (`l = 0`) + `vmf_nonzonal_poincare_ge_three` (`l = 1`) +
    `s2_full_poincare_half` (`λ_{S²} ≥ 2`). -/
theorem su2TiltedVar_axis_le_third_lip_sq_smooth (z : ℝ)
    {f : (Fin 4 → ℝ) → ℝ} {df : Fin 4 → (Fin 4 → ℝ) → ℝ}
    {d2f : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_cont : Continuous f)
    (hdf_cont : ∀ α, Continuous (df α))
    (hd2f_cont : ∀ α β, Continuous (d2f α β))
    (hf_fderiv : ∀ u, HasFDerivAt f
      (∑ α : Fin 4, df α u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) α) u)
    (hdf_fderiv : ∀ α u, HasFDerivAt (df α)
      (∑ β : Fin 4, d2f α β u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) β) u)
    (hf_lip : ∀ u v : Fin 4 → ℝ, sqNorm4 u = 1 → sqNorm4 v = 1 →
      |f u - f v| ≤ L * vec4Norm (subVec4 u v)) :
    su2TiltedVar z ![1, 0, 0, 0] (fun u => f (SU2.toVec4 u)) ≤ (1 / 3 : ℝ) * L ^ 2 := by
  haveI : IsProbabilityMeasure (s3TiltedMeasure z) := isProbabilityMeasure_s3TiltedMeasure z
  -- Uniform bounds on `f` and `df` on the compact unit ball `{v | sqNorm4 v ≤ 1}`
  have hB4 : IsCompact { u : Fin 4 → ℝ | sqNorm4 u ≤ 1 } := isCompact_closedUnitBall4
  obtain ⟨M, hM⟩ := hB4.exists_bound_of_continuousOn hf_cont.continuousOn
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg (f 0)) (hM 0 (by simp [sqNorm4]))
  have hK_df : ∃ K : ℝ, 0 ≤ K ∧ ∀ α : Fin 4, ∀ v : Fin 4 → ℝ, sqNorm4 v ≤ 1 → |df α v| ≤ K := by
    have h_each : ∀ α : Fin 4, ∃ C : ℝ, ∀ v ∈ { v : Fin 4 → ℝ | sqNorm4 v ≤ 1 }, |df α v| ≤ C :=
      fun α => by
        obtain ⟨C, hC⟩ := hB4.exists_bound_of_continuousOn (hdf_cont α).continuousOn
        exact ⟨C, fun v hv => by simpa [Real.norm_eq_abs] using hC v hv⟩
    choose C hC using h_each
    refine ⟨max 0 (max (C 0) (max (C 1) (max (C 2) (C 3)))), le_max_left _ _, fun α v hv => ?_⟩
    fin_cases α
    · exact le_trans (hC 0 v hv) (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans (hC 1 v hv) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
    · exact le_trans (hC 2 v hv) (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))
    · exact le_trans (hC 3 v hv) (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))
  obtain ⟨K, hK_nn, hK⟩ := hK_df
  -- Polar-angle observables `F`, `Fθ`, `Fbar`, `Fbar'`, `G`, `Gθ`
  let F : ℝ → (Fin 3 → ℝ) → ℝ := fun θ ω => f (polarAngleToVec4 θ ω)
  let Fθ : ℝ → (Fin 3 → ℝ) → ℝ := fun θ ω =>
    -Real.sin θ * df 0 (polarAngleToVec4 θ ω) +
      Real.cos θ * (df 1 (polarAngleToVec4 θ ω) * ω 0 +
        df 2 (polarAngleToVec4 θ ω) * ω 1 + df 3 (polarAngleToVec4 θ ω) * ω 2)
  let Fbar : ℝ → ℝ := fun θ => ∫ ω, F θ ω ∂μ_S2
  let Fbar' : ℝ → ℝ := fun θ => ∫ ω, Fθ θ ω ∂μ_S2
  let G : ℝ → (Fin 3 → ℝ) → ℝ := fun θ ω => F θ ω - Fbar θ
  let Gθ : ℝ → (Fin 3 → ℝ) → ℝ := fun θ ω => Fθ θ ω - Fbar' θ
  have hF_cont : Continuous (fun p : ℝ × (Fin 3 → ℝ) => F p.1 p.2) :=
    hf_cont.comp continuous_polarAngleToVec4
  have hFθ_cont : Continuous (fun p : ℝ × (Fin 3 → ℝ) => Fθ p.1 p.2) := by
    dsimp only [Fθ]
    refine ((Real.continuous_sin.comp continuous_fst).neg.mul
      ((hdf_cont 0).comp continuous_polarAngleToVec4)).add
      ((Real.continuous_cos.comp continuous_fst).mul ?_)
    refine ((((hdf_cont 1).comp continuous_polarAngleToVec4).mul
        ((continuous_apply 0).comp continuous_snd)).add
      (((hdf_cont 2).comp continuous_polarAngleToVec4).mul
        ((continuous_apply 1).comp continuous_snd))).add
      (((hdf_cont 3).comp continuous_polarAngleToVec4).mul
        ((continuous_apply 2).comp continuous_snd))
  have hF_bd : ∀ θ : ℝ, ∀ ω : Fin 3 → ℝ, sqNorm3 ω = 1 → |F θ ω| ≤ M := fun θ ω hω => by
    have hmem : polarAngleToVec4 θ ω ∈ { v : Fin 4 → ℝ | sqNorm4 v ≤ 1 } := by
      change sqNorm4 (polarAngleToVec4 θ ω) ≤ 1; rw [sqNorm4_polarAngleToVec4 θ hω]
    simpa [F, Real.norm_eq_abs] using hM _ hmem
  have hFθ_bd : ∀ θ : ℝ, ∀ ω : Fin 3 → ℝ, sqNorm3 ω = 1 → |Fθ θ ω| ≤ 4 * K := fun θ ω hω => by
    have hmem : sqNorm4 (polarAngleToVec4 θ ω) ≤ 1 := by rw [sqNorm4_polarAngleToVec4 θ hω]
    have hd0 : |df 0 (polarAngleToVec4 θ ω)| ≤ K := hK 0 _ hmem
    have hd1 : |df 1 (polarAngleToVec4 θ ω)| ≤ K := hK 1 _ hmem
    have hd2 : |df 2 (polarAngleToVec4 θ ω)| ≤ K := hK 2 _ hmem
    have hd3 : |df 3 (polarAngleToVec4 θ ω)| ≤ K := hK 3 _ hmem
    have hs : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have hc : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have h0 : |ω 0| ≤ 1 := abs_coord3_le_one hω 0
    have h1 : |ω 1| ≤ 1 := abs_coord3_le_one hω 1
    have h2 : |ω 2| ≤ 1 := abs_coord3_le_one hω 2
    dsimp only [Fθ]
    have t0 : |-Real.sin θ * df 0 (polarAngleToVec4 θ ω)| ≤ K := by
      rw [abs_mul, abs_neg]
      calc |Real.sin θ| * |df 0 (polarAngleToVec4 θ ω)| ≤ 1 * K :=
            mul_le_mul hs hd0 (abs_nonneg _) zero_le_one
        _ = K := one_mul K
    have t1 : |df 1 (polarAngleToVec4 θ ω) * ω 0| ≤ K := by
      rw [abs_mul]
      calc |df 1 (polarAngleToVec4 θ ω)| * |ω 0| ≤ K * 1 :=
            mul_le_mul hd1 h0 (abs_nonneg _) hK_nn
        _ = K := mul_one K
    have t2 : |df 2 (polarAngleToVec4 θ ω) * ω 1| ≤ K := by
      rw [abs_mul]
      calc |df 2 (polarAngleToVec4 θ ω)| * |ω 1| ≤ K * 1 :=
            mul_le_mul hd2 h1 (abs_nonneg _) hK_nn
        _ = K := mul_one K
    have t3 : |df 3 (polarAngleToVec4 θ ω) * ω 2| ≤ K := by
      rw [abs_mul]
      calc |df 3 (polarAngleToVec4 θ ω)| * |ω 2| ≤ K * 1 :=
            mul_le_mul hd3 h2 (abs_nonneg _) hK_nn
        _ = K := mul_one K
    have tsum : |df 1 (polarAngleToVec4 θ ω) * ω 0 + df 2 (polarAngleToVec4 θ ω) * ω 1 +
        df 3 (polarAngleToVec4 θ ω) * ω 2| ≤ 3 * K := by
      calc |df 1 (polarAngleToVec4 θ ω) * ω 0 + df 2 (polarAngleToVec4 θ ω) * ω 1 +
              df 3 (polarAngleToVec4 θ ω) * ω 2|
          ≤ |df 1 (polarAngleToVec4 θ ω) * ω 0 + df 2 (polarAngleToVec4 θ ω) * ω 1| +
              |df 3 (polarAngleToVec4 θ ω) * ω 2| := abs_add_le _ _
        _ ≤ |df 1 (polarAngleToVec4 θ ω) * ω 0| + |df 2 (polarAngleToVec4 θ ω) * ω 1| +
              |df 3 (polarAngleToVec4 θ ω) * ω 2| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ K + K + K := by linarith
        _ = 3 * K := by ring
    have tcos : |Real.cos θ * (df 1 (polarAngleToVec4 θ ω) * ω 0 +
        df 2 (polarAngleToVec4 θ ω) * ω 1 + df 3 (polarAngleToVec4 θ ω) * ω 2)| ≤ 3 * K := by
      rw [abs_mul]
      calc |Real.cos θ| * |df 1 (polarAngleToVec4 θ ω) * ω 0 + df 2 (polarAngleToVec4 θ ω) * ω 1 +
              df 3 (polarAngleToVec4 θ ω) * ω 2|
          ≤ 1 * (3 * K) := mul_le_mul hc tsum (abs_nonneg _) zero_le_one
        _ = 3 * K := one_mul _
    calc |-Real.sin θ * df 0 (polarAngleToVec4 θ ω) +
            Real.cos θ * (df 1 (polarAngleToVec4 θ ω) * ω 0 +
              df 2 (polarAngleToVec4 θ ω) * ω 1 + df 3 (polarAngleToVec4 θ ω) * ω 2)|
        ≤ |-Real.sin θ * df 0 (polarAngleToVec4 θ ω)| +
            |Real.cos θ * (df 1 (polarAngleToVec4 θ ω) * ω 0 +
              df 2 (polarAngleToVec4 θ ω) * ω 1 + df 3 (polarAngleToVec4 θ ω) * ω 2)| :=
            abs_add_le _ _
      _ ≤ K + 3 * K := add_le_add t0 tcos
      _ = 4 * K := by ring
  -- Pointwise `θ`-derivative of `F` everywhere on `ℝ` (NO singularity at `0` or `π`!)
  have hF_deriv : ∀ θ : ℝ, ∀ ω : Fin 3 → ℝ, HasDerivAt (fun t => F t ω) (Fθ θ ω) θ := by
    intro θ ω
    have hu_deriv : HasDerivAt (fun t => polarAngleToVec4 t ω)
        ![-Real.sin θ, Real.cos θ * ω 0, Real.cos θ * ω 1, Real.cos θ * ω 2] θ := by
      rw [hasDerivAt_pi]
      intro i; fin_cases i
      · simpa [polarAngleToVec4] using Real.hasDerivAt_cos θ
      · simpa [polarAngleToVec4] using (Real.hasDerivAt_sin θ).mul_const (ω 0)
      · simpa [polarAngleToVec4] using (Real.hasDerivAt_sin θ).mul_const (ω 1)
      · simpa [polarAngleToVec4] using (Real.hasDerivAt_sin θ).mul_const (ω 2)
    have hcomp := (hf_fderiv (polarAngleToVec4 θ ω)).comp_hasDerivAt θ hu_deriv
    refine hcomp.congr_deriv ?_
    simp only [Fin.sum_univ_four, Fθ]
    change df 0 (polarAngleToVec4 θ ω) * (-Real.sin θ) +
      df 1 (polarAngleToVec4 θ ω) * (Real.cos θ * ω 0) +
      df 2 (polarAngleToVec4 θ ω) * (Real.cos θ * ω 1) +
      df 3 (polarAngleToVec4 θ ω) * (Real.cos θ * ω 2) = _
    ring
  -- Dominated differentiation of `Fbar` on ALL of `ℝ`, plus continuity of `Fbar` and `Fbar'`
  have hF_int_S2 : ∀ θ : ℝ, Integrable (F θ) μ_S2 := fun θ =>
    Integrable.of_bound (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable M
      (μ_S2_ae_sqNorm3_eq_one.mono fun ω hω => by rw [Real.norm_eq_abs]; exact hF_bd θ ω hω)
  have hFθ_int_S2 : ∀ θ : ℝ, Integrable (Fθ θ) μ_S2 := fun θ =>
    Integrable.of_bound (hFθ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable (4 * K)
      (μ_S2_ae_sqNorm3_eq_one.mono fun ω hω => by rw [Real.norm_eq_abs]; exact hFθ_bd θ ω hω)
  have hFbar_deriv : ∀ θ : ℝ, HasDerivAt Fbar (Fbar' θ) θ := fun θ =>
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := Fθ) (x₀ := θ) (s := univ) (bound := fun _ => 4 * K)
      Filter.univ_mem
      (Eventually.of_forall fun t => (hF_int_S2 t).aestronglyMeasurable)
      (hF_int_S2 θ)
      (hFθ_int_S2 θ).aestronglyMeasurable
      (μ_S2_ae_sqNorm3_eq_one.mono fun ω hω t _ => by rw [Real.norm_eq_abs]; exact hFθ_bd t ω hω)
      (integrable_const (4 * K))
      (ae_of_all _ fun ω t _ => hF_deriv t ω)).2
  have hFbar_cont : Continuous Fbar :=
    continuous_iff_continuousAt.mpr fun θ => (hFbar_deriv θ).continuousAt
  have hFbar'_cont : Continuous Fbar' :=
    continuous_integral_μ_S2 hFθ_cont hFθ_bd
  have hFbar_bd : ∀ θ : ℝ, |Fbar θ| ≤ M := fun θ => by
    calc |∫ ω, F θ ω ∂μ_S2| ≤ ∫ ω, |F θ ω| ∂μ_S2 := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, M ∂μ_S2 := integral_mono_ae (hF_int_S2 θ).abs (integrable_const M)
            (μ_S2_ae_sqNorm3_eq_one.mono fun ω hω => hF_bd θ ω hω)
      _ = M := by simp
  have hFbar'_bd : ∀ θ : ℝ, |Fbar' θ| ≤ 4 * K := fun θ => by
    calc |∫ ω, Fθ θ ω ∂μ_S2| ≤ ∫ ω, |Fθ θ ω| ∂μ_S2 := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, (4 * K) ∂μ_S2 := integral_mono_ae (hFθ_int_S2 θ).abs (integrable_const (4 * K))
            (μ_S2_ae_sqNorm3_eq_one.mono fun ω hω => hFθ_bd θ ω hω)
      _ = 4 * K := by simp
  have hG_deriv : ∀ θ : ℝ, ∀ ω : Fin 3 → ℝ, HasDerivAt (fun t => G t ω) (Gθ θ ω) θ :=
    fun θ ω => (hF_deriv θ ω).sub (hFbar_deriv θ)
  have hG_cont : Continuous (fun p : ℝ × (Fin 3 → ℝ) => G p.1 p.2) :=
    hF_cont.sub (hFbar_cont.comp continuous_fst)
  have hGθ_cont : Continuous (fun p : ℝ × (Fin 3 → ℝ) => Gθ p.1 p.2) :=
    hFθ_cont.sub (hFbar'_cont.comp continuous_fst)
  have hG_bd : ∀ θ : ℝ, ∀ ω : Fin 3 → ℝ, sqNorm3 ω = 1 → |G θ ω| ≤ 2 * M := fun θ ω hω => by
    dsimp only [G]
    calc |F θ ω - Fbar θ| ≤ |F θ ω| + |Fbar θ| := abs_sub _ _
      _ ≤ M + M := add_le_add (hF_bd θ ω hω) (hFbar_bd θ)
      _ = 2 * M := by ring
  have hGθ_bd : ∀ θ : ℝ, ∀ ω : Fin 3 → ℝ, sqNorm3 ω = 1 → |Gθ θ ω| ≤ 8 * K := fun θ ω hω => by
    dsimp only [Gθ]
    calc |Fθ θ ω - Fbar' θ| ≤ |Fθ θ ω| + |Fbar' θ| := abs_sub _ _
      _ ≤ 4 * K + 4 * K := add_le_add (hFθ_bd θ ω hω) (hFbar'_bd θ)
      _ = 8 * K := by ring
  -- Slicewise Pythagoras for `F - μ_bar` and for `Fθ`
  set μ_bar : ℝ := (∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * Fbar θ) / s3Moment z 0
  have hpyth_F : ∀ θ : ℝ,
      ∫ ω, (F θ ω - μ_bar) ^ 2 ∂μ_S2 = (Fbar θ - μ_bar) ^ 2 + ∫ ω, G θ ω ^ 2 ∂μ_S2 := by
    intro θ
    have hG_int : Integrable (G θ) μ_S2 := (hF_int_S2 θ).sub (integrable_const (Fbar θ))
    have hG2_int : Integrable (fun ω => G θ ω ^ 2) μ_S2 :=
      Integrable.of_bound ((hG_cont.comp (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable
        ((2 * M) ^ 2) (μ_S2_ae_sqNorm3_eq_one.mono fun ω hω => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hb := hG_bd θ ω hω
          nlinarith [abs_nonneg (G θ ω), sq_abs (G θ ω)])
    have hG_zero : ∫ ω, G θ ω ∂μ_S2 = 0 := by
      dsimp only [G, Fbar]
      rw [integral_sub (hF_int_S2 θ) (integrable_const _)]
      simp
    have hrew : (fun ω => (F θ ω - μ_bar) ^ 2) =
        fun ω => (Fbar θ - μ_bar) ^ 2 + 2 * (Fbar θ - μ_bar) * G θ ω + G θ ω ^ 2 := by
      funext ω; dsimp only [G]; ring
    have hlin_int : Integrable (fun ω => 2 * (Fbar θ - μ_bar) * G θ ω) μ_S2 :=
      hG_int.const_mul (2 * (Fbar θ - μ_bar))
    have h12_int : Integrable (fun ω => (Fbar θ - μ_bar) ^ 2 + 2 * (Fbar θ - μ_bar) * G θ ω) μ_S2 :=
      (integrable_const _).add hlin_int
    rw [hrew, integral_add h12_int hG2_int, integral_add (integrable_const _) hlin_int,
      integral_const_mul, hG_zero]
    simp
  have hpyth_Fθ : ∀ θ : ℝ,
      ∫ ω, Fθ θ ω ^ 2 ∂μ_S2 = Fbar' θ ^ 2 + ∫ ω, Gθ θ ω ^ 2 ∂μ_S2 := by
    intro θ
    have hGθ_int : Integrable (Gθ θ) μ_S2 := (hFθ_int_S2 θ).sub (integrable_const (Fbar' θ))
    have hGθ2_int : Integrable (fun ω => Gθ θ ω ^ 2) μ_S2 :=
      Integrable.of_bound ((hGθ_cont.comp (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable
        ((8 * K) ^ 2) (μ_S2_ae_sqNorm3_eq_one.mono fun ω hω => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hb := hGθ_bd θ ω hω
          nlinarith [abs_nonneg (Gθ θ ω), sq_abs (Gθ θ ω)])
    have hGθ_zero : ∫ ω, Gθ θ ω ∂μ_S2 = 0 := by
      dsimp only [Gθ, Fbar']
      rw [integral_sub (hFθ_int_S2 θ) (integrable_const _)]
      simp
    have hrew : (fun ω => Fθ θ ω ^ 2) =
        fun ω => Fbar' θ ^ 2 + 2 * Fbar' θ * Gθ θ ω + Gθ θ ω ^ 2 := by
      funext ω; dsimp only [Gθ]; ring
    have hlin_int : Integrable (fun ω => 2 * Fbar' θ * Gθ θ ω) μ_S2 :=
      hGθ_int.const_mul (2 * Fbar' θ)
    have h12_int : Integrable (fun ω => Fbar' θ ^ 2 + 2 * Fbar' θ * Gθ θ ω) μ_S2 :=
      (integrable_const _).add hlin_int
    rw [hrew, integral_add h12_int hGθ2_int, integral_add (integrable_const _) hlin_int,
      integral_const_mul, hGθ_zero]
    simp
  -- Step 1: Rewrite `su2TiltedVar` in `θ ∈ [0, π]` with `vmfWeight z θ`
  have hVar_eq_vmf :
      su2TiltedVar z ![1, 0, 0, 0] (fun u => f (SU2.toVec4 u)) =
        (∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * ((Fbar θ - μ_bar) ^ 2 + ∫ ω, G θ ω ^ 2 ∂μ_S2)) /
          s3Moment z 0 := by
    rw [su2TiltedVar_axis_eq_polar_prod z hf_cont]
    unfold probVariance
    have hmean : ∫ p : ℝ × (Fin 3 → ℝ), f (polarToVec4 p.1 p.2) ∂((s3TiltedMeasure z).prod μ_S2) =
        μ_bar := integral_polar_prod_eq_vmf z hf_cont
    rw [hmean]
    have hsq := integral_polar_prod_eq_vmf z (h := fun v => (f v - μ_bar) ^ 2)
      ((hf_cont.sub continuous_const).pow 2)
    simpa only [F, hpyth_F] using hsq
  -- Step 2: Radial (`l = 0`) Poincaré inequality `vmf_radial_poincare_ge_three`
  have hRad_poincare :
      3 * (∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * (Fbar θ - μ_bar) ^ 2) ≤
        ∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * Fbar' θ ^ 2 := by
    refine vmf_radial_poincare_ge_three z (f := fun θ => Fbar θ - μ_bar) (f' := Fbar')
      (hFbar_cont.sub continuous_const).continuousOn
      hFbar'_cont.continuousOn
      (fun θ _ => (hFbar_deriv θ).sub_const μ_bar) ?_
    have hsub : (fun θ => vmfWeight z θ * (Fbar θ - μ_bar)) =
        fun θ => vmfWeight z θ * Fbar θ - μ_bar * vmfWeight z θ := funext fun θ => by ring
    have hi1 : IntervalIntegrable (fun θ => vmfWeight z θ * Fbar θ) volume 0 Real.pi :=
      ((continuous_vmfWeight z).mul hFbar_cont).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ => μ_bar * vmfWeight z θ) volume 0 Real.pi :=
      ((continuous_vmfWeight z).const_mul μ_bar).intervalIntegrable _ _
    rw [hsub, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, ← s3Moment_zero_eq_vmfWeight z]
    have hm0_ne : s3Moment z 0 ≠ 0 := (s3Moment_zero_pos z).ne'
    dsimp only [μ_bar]
    field_simp [hm0_ne]
    ring
  -- Step 3: Non-zonal (`l = 1`) Poincaré inequality pointwise in `ω`
  have hNonzonal_pt : ∀ ω : Fin 3 → ℝ,
      3 * (∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * G θ ω ^ 2) ≤
        (∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * Gθ θ ω ^ 2) +
          ∫ θ in (0 : ℝ)..Real.pi, 2 * Real.exp (z * Real.cos θ) * G θ ω ^ 2 := by
    intro ω
    have hg_cont : Continuous (fun θ => G θ ω) := continuous_slice_fst hG_cont ω
    have hg'_cont : Continuous (fun θ => Gθ θ ω) := continuous_slice_fst hGθ_cont ω
    have hvmf := vmf_nonzonal_poincare_ge_three z (l := 1) (le_refl 1)
      hg_cont.continuousOn hg'_cont.continuousOn (fun θ _ => hG_deriv θ ω)
    have htwo : (((1 * (1 + 1) : ℕ) : ℝ)) = 2 := by norm_num
    rw [htwo] at hvmf
    have hRHS_eq :
        ∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * (Gθ θ ω ^ 2 + 2 / Real.sin θ ^ 2 * G θ ω ^ 2) =
          (∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * Gθ θ ω ^ 2) +
            ∫ θ in (0 : ℝ)..Real.pi, 2 * Real.exp (z * Real.cos θ) * G θ ω ^ 2 := by
      have hae : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
          vmfWeight z θ * (Gθ θ ω ^ 2 + 2 / Real.sin θ ^ 2 * G θ ω ^ 2) =
            vmfWeight z θ * Gθ θ ω ^ 2 + 2 * Real.exp (z * Real.cos θ) * G θ ω ^ 2 := by
        intro θ hθ
        have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
        unfold vmfWeight
        field_simp [hsin_ne]
      have hcongr :
          ∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * (Gθ θ ω ^ 2 + 2 / Real.sin θ ^ 2 * G θ ω ^ 2) =
            ∫ θ in (0 : ℝ)..Real.pi,
              (vmfWeight z θ * Gθ θ ω ^ 2 + 2 * Real.exp (z * Real.cos θ) * G θ ω ^ 2) := by
        rw [intervalIntegral.integral_of_le Real.pi_pos.le,
          intervalIntegral.integral_of_le Real.pi_pos.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo,
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hae
      rw [hcongr]
      exact intervalIntegral.integral_add
        (((continuous_vmfWeight z).mul (hg'_cont.pow 2)).intervalIntegrable _ _)
        (((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos))).mul
          (hg_cont.pow 2)).intervalIntegrable _ _)
    linarith
  -- Step 4: Integrate `hNonzonal_pt` over `ω ∈ S²` and swap integrals via Fubini
  have hwt_bd : ∀ θ : ℝ, |vmfWeight z θ| ≤ Real.exp |z| := fun θ => by
    rw [abs_of_nonneg (vmfWeight_nonneg z θ)]
    unfold vmfWeight
    have hs2 : Real.sin θ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
    have hexp : Real.exp (z * Real.cos θ) ≤ Real.exp |z| := by
      refine Real.exp_le_exp.mpr ?_
      calc z * Real.cos θ ≤ |z * Real.cos θ| := le_abs_self _
        _ = |z| * |Real.cos θ| := abs_mul z (Real.cos θ)
        _ ≤ |z| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg z)
        _ = |z| := mul_one _
    calc Real.sin θ ^ 2 * Real.exp (z * Real.cos θ)
        ≤ 1 * Real.exp |z| := mul_le_mul hs2 hexp (Real.exp_pos _).le zero_le_one
      _ = Real.exp |z| := one_mul _
  have hexp_bd : ∀ θ : ℝ, |2 * Real.exp (z * Real.cos θ)| ≤ 2 * Real.exp |z| := fun θ => by
    rw [abs_of_pos (by positivity)]
    have hexp : Real.exp (z * Real.cos θ) ≤ Real.exp |z| := by
      refine Real.exp_le_exp.mpr ?_
      calc z * Real.cos θ ≤ |z * Real.cos θ| := le_abs_self _
        _ = |z| * |Real.cos θ| := abs_mul z (Real.cos θ)
        _ ≤ |z| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg z)
        _ = |z| := mul_one _
    linarith
  have hNonzonal_int :
      3 * (∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * (∫ ω, G θ ω ^ 2 ∂μ_S2)) ≤
        (∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * (∫ ω, Gθ θ ω ^ 2 ∂μ_S2)) +
          ∫ θ in (0 : ℝ)..Real.pi, 2 * Real.exp (z * Real.cos θ) * (∫ ω, G θ ω ^ 2 ∂μ_S2) := by
    have hL_cont : Continuous (fun p : ℝ × (Fin 3 → ℝ) => vmfWeight z p.1 * G p.1 p.2 ^ 2) :=
      ((continuous_vmfWeight z).comp continuous_fst).mul (hG_cont.pow 2)
    have hR1_cont : Continuous (fun p : ℝ × (Fin 3 → ℝ) => vmfWeight z p.1 * Gθ p.1 p.2 ^ 2) :=
      ((continuous_vmfWeight z).comp continuous_fst).mul (hGθ_cont.pow 2)
    have hR2_cont : Continuous (fun p : ℝ × (Fin 3 → ℝ) =>
        2 * Real.exp (z * Real.cos p.1) * G p.1 p.2 ^ 2) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (Real.continuous_cos.comp continuous_fst)))).mul (hG_cont.pow 2)
    have hL_bd : ∀ θ ∈ Icc (0 : ℝ) Real.pi, ∀ ω : Fin 3 → ℝ, sqNorm3 ω = 1 →
        |vmfWeight z θ * G θ ω ^ 2| ≤ Real.exp |z| * (2 * M) ^ 2 := fun θ _ ω hω => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (G θ ω))]
      have hg2 : G θ ω ^ 2 ≤ (2 * M) ^ 2 := by
        have hb := hG_bd θ ω hω; nlinarith [abs_nonneg (G θ ω), sq_abs (G θ ω)]
      exact mul_le_mul (hwt_bd θ) hg2 (sq_nonneg _) (Real.exp_pos _).le
    have hR1_bd : ∀ θ ∈ Icc (0 : ℝ) Real.pi, ∀ ω : Fin 3 → ℝ, sqNorm3 ω = 1 →
        |vmfWeight z θ * Gθ θ ω ^ 2| ≤ Real.exp |z| * (8 * K) ^ 2 := fun θ _ ω hω => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (Gθ θ ω))]
      have hg2 : Gθ θ ω ^ 2 ≤ (8 * K) ^ 2 := by
        have hb := hGθ_bd θ ω hω; nlinarith [abs_nonneg (Gθ θ ω), sq_abs (Gθ θ ω)]
      exact mul_le_mul (hwt_bd θ) hg2 (sq_nonneg _) (Real.exp_pos _).le
    have hR2_bd : ∀ θ ∈ Icc (0 : ℝ) Real.pi, ∀ ω : Fin 3 → ℝ, sqNorm3 ω = 1 →
        |2 * Real.exp (z * Real.cos θ) * G θ ω ^ 2| ≤ (2 * Real.exp |z|) * (2 * M) ^ 2 :=
      fun θ _ ω hω => by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (G θ ω))]
        have hg2 : G θ ω ^ 2 ≤ (2 * M) ^ 2 := by
          have hb := hG_bd θ ω hω; nlinarith [abs_nonneg (G θ ω), sq_abs (G θ ω)]
        exact mul_le_mul (hexp_bd θ) hg2 (sq_nonneg _) (by positivity)
    have hL_swap := integral_vmf_swap_μ_S2 hL_cont hL_bd
    have hR1_swap := integral_vmf_swap_μ_S2 hR1_cont hR1_bd
    have hR2_swap := integral_vmf_swap_μ_S2 hR2_cont hR2_bd
    have hL_int_ω : Integrable (fun ω => ∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * G θ ω ^ 2) μ_S2 :=
      integrable_intervalIntegral_μ_S2 hL_cont hL_bd
    have hR1_int_ω : Integrable (fun ω => ∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * Gθ θ ω ^ 2) μ_S2 :=
      integrable_intervalIntegral_μ_S2 hR1_cont hR1_bd
    have hR2_int_ω : Integrable (fun ω => ∫ θ in (0 : ℝ)..Real.pi,
        2 * Real.exp (z * Real.cos θ) * G θ ω ^ 2) μ_S2 :=
      integrable_intervalIntegral_μ_S2 hR2_cont hR2_bd
    have hL3_int : Integrable (fun ω => 3 * ∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * G θ ω ^ 2) μ_S2 :=
      hL_int_ω.const_mul 3
    have hR12_int : Integrable (fun ω =>
        (∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * Gθ θ ω ^ 2) +
          ∫ θ in (0 : ℝ)..Real.pi, 2 * Real.exp (z * Real.cos θ) * G θ ω ^ 2) μ_S2 :=
      hR1_int_ω.add hR2_int_ω
    have hmono := integral_mono hL3_int hR12_int hNonzonal_pt
    rw [integral_const_mul, integral_add hR1_int_ω hR2_int_ω, hL_swap, hR1_swap, hR2_swap] at hmono
    simp_rw [integral_const_mul] at hmono
    exact hmono
  -- Step 5: Apply `s2_full_poincare_half` on every `θ ∈ [0, π]` slice (`sin² θ` cancels `1 / sin² θ`!)
  let angGradSq : ℝ → (Fin 3 → ℝ) → ℝ := fun θ ω =>
    let u := polarAngleToVec4 θ ω
    (df 1 u) ^ 2 + (df 2 u) ^ 2 + (df 3 u) ^ 2 -
      (ω 0 * df 1 u + ω 1 * df 2 u + ω 2 * df 3 u) ^ 2
  have hS2_slice : ∀ θ : ℝ,
      2 * Real.exp (z * Real.cos θ) * (∫ ω, G θ ω ^ 2 ∂μ_S2) ≤
        vmfWeight z θ * (∫ ω, angGradSq θ ω ∂μ_S2) := by
    intro θ
    let gSlice : (Fin 3 → ℝ) → ℝ := fun ω => F θ ω
    let dgSlice : Fin 3 → (Fin 3 → ℝ) → ℝ := fun α ω =>
      Real.sin θ * df α.succ (polarAngleToVec4 θ ω)
    let d2gSlice : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ := fun α β ω =>
      Real.sin θ ^ 2 * d2f α.succ β.succ (polarAngleToVec4 θ ω)
    have hpoin_s2 : probVariance μ_S2 gSlice ≤ (1 / 2 : ℝ) * ∫ ω, s2GradSq dgSlice ω ∂μ_S2 := by
      refine s2_full_poincare_half (g := gSlice) (dg := dgSlice) (d2g := d2gSlice) ?_ ?_ ?_ ?_ ?_
      · exact hF_cont.comp (continuous_const.prodMk continuous_id)
      · intro α
        exact continuous_const.mul ((hdf_cont α.succ).comp
          (continuous_polarAngleToVec4.comp (continuous_const.prodMk continuous_id)))
      · intro α β
        exact continuous_const.mul ((hd2f_cont α.succ β.succ).comp
          (continuous_polarAngleToVec4.comp (continuous_const.prodMk continuous_id)))
      · intro ω
        have hu_fd : HasFDerivAt (fun v : Fin 3 → ℝ => polarAngleToVec4 θ v)
            (ContinuousLinearMap.pi fun i : Fin 4 =>
              match i with
              | ⟨0, _⟩ => 0
              | ⟨1, _⟩ => Real.sin θ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0
              | ⟨2, _⟩ => Real.sin θ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1
              | ⟨3, _⟩ => Real.sin θ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) ω := by
          rw [hasFDerivAt_pi]
          intro i; fin_cases i
          · exact hasFDerivAt_const _ _
          · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt.const_mul (Real.sin θ)
          · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt.const_mul (Real.sin θ)
          · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt.const_mul (Real.sin θ)
        refine ((hf_fderiv (polarAngleToVec4 θ ω)).comp ω hu_fd).congr_fderiv ?_
        ext v
        simp [dgSlice, Fin.sum_univ_four, Fin.sum_univ_three]
        ring
      · intro α ω
        have hu_fd : HasFDerivAt (fun v : Fin 3 → ℝ => polarAngleToVec4 θ v)
            (ContinuousLinearMap.pi fun i : Fin 4 =>
              match i with
              | ⟨0, _⟩ => 0
              | ⟨1, _⟩ => Real.sin θ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0
              | ⟨2, _⟩ => Real.sin θ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1
              | ⟨3, _⟩ => Real.sin θ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) ω := by
          rw [hasFDerivAt_pi]
          intro i; fin_cases i
          · exact hasFDerivAt_const _ _
          · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt.const_mul (Real.sin θ)
          · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt.const_mul (Real.sin θ)
          · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt.const_mul (Real.sin θ)
        refine (((hdf_fderiv α.succ (polarAngleToVec4 θ ω)).comp ω hu_fd).const_mul (Real.sin θ)).congr_fderiv ?_
        ext v
        simp [d2gSlice, Fin.sum_univ_four, Fin.sum_univ_three]
        ring
    have hs2_eq : ∀ ω, s2GradSq dgSlice ω = Real.sin θ ^ 2 * angGradSq θ ω := fun ω => by
      unfold s2GradSq
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      change (Real.sin θ * df 1 (polarAngleToVec4 θ ω)) ^ 2 +
          (Real.sin θ * df 2 (polarAngleToVec4 θ ω)) ^ 2 +
          (Real.sin θ * df 3 (polarAngleToVec4 θ ω)) ^ 2 -
          (ω 0 * (Real.sin θ * df 1 (polarAngleToVec4 θ ω)) +
            ω 1 * (Real.sin θ * df 2 (polarAngleToVec4 θ ω)) +
            ω 2 * (Real.sin θ * df 3 (polarAngleToVec4 θ ω))) ^ 2 =
        Real.sin θ ^ 2 * ((df 1 (polarAngleToVec4 θ ω)) ^ 2 +
          (df 2 (polarAngleToVec4 θ ω)) ^ 2 + (df 3 (polarAngleToVec4 θ ω)) ^ 2 -
          (ω 0 * df 1 (polarAngleToVec4 θ ω) + ω 1 * df 2 (polarAngleToVec4 θ ω) +
            ω 2 * df 3 (polarAngleToVec4 θ ω)) ^ 2)
      ring
    have hvar_eq : probVariance μ_S2 gSlice = ∫ ω, G θ ω ^ 2 ∂μ_S2 := rfl
    rw [hvar_eq] at hpoin_s2
    simp_rw [hs2_eq, integral_const_mul] at hpoin_s2
    have hmul := mul_le_mul_of_nonneg_left hpoin_s2 (by positivity : 0 ≤ 2 * Real.exp (z * Real.cos θ))
    have hrew : 2 * Real.exp (z * Real.cos θ) * ((1 / 2 : ℝ) * (Real.sin θ ^ 2 * ∫ ω, angGradSq θ ω ∂μ_S2)) =
        vmfWeight z θ * ∫ ω, angGradSq θ ω ∂μ_S2 := by
      unfold vmfWeight; ring
    linarith
  -- Step 6: Pointwise `S³` tangential gradient identity `Fθ² + angGradSq = |∇_{S³} f|² ≤ L²`
  have hang_cont : Continuous (fun p : ℝ × (Fin 3 → ℝ) => angGradSq p.1 p.2) := by
    dsimp only [angGradSq]
    refine (((((hdf_cont 1).comp continuous_polarAngleToVec4).pow 2).add
      (((hdf_cont 2).comp continuous_polarAngleToVec4).pow 2)).add
      (((hdf_cont 3).comp continuous_polarAngleToVec4).pow 2)).sub ?_
    refine (((((continuous_apply 0).comp continuous_snd).mul ((hdf_cont 1).comp continuous_polarAngleToVec4)).add
      (((continuous_apply 1).comp continuous_snd).mul ((hdf_cont 2).comp continuous_polarAngleToVec4))).add
      (((continuous_apply 2).comp continuous_snd).mul ((hdf_cont 3).comp continuous_polarAngleToVec4))).pow 2
  have hang_bd : ∀ θ : ℝ, ∀ ω : Fin 3 → ℝ, sqNorm3 ω = 1 → |angGradSq θ ω| ≤ 12 * K ^ 2 :=
    fun θ ω hω => by
      have hmem : sqNorm4 (polarAngleToVec4 θ ω) ≤ 1 := by rw [sqNorm4_polarAngleToVec4 θ hω]
      have hd1 : |df 1 (polarAngleToVec4 θ ω)| ≤ K := hK 1 _ hmem
      have hd2 : |df 2 (polarAngleToVec4 θ ω)| ≤ K := hK 2 _ hmem
      have hd3 : |df 3 (polarAngleToVec4 θ ω)| ≤ K := hK 3 _ hmem
      have h0 : |ω 0| ≤ 1 := abs_coord3_le_one hω 0
      have h1 : |ω 1| ≤ 1 := abs_coord3_le_one hω 1
      have h2 : |ω 2| ≤ 1 := abs_coord3_le_one hω 2
      have hs1 : df 1 (polarAngleToVec4 θ ω) ^ 2 ≤ K ^ 2 := by
        nlinarith [abs_nonneg (df 1 (polarAngleToVec4 θ ω)), sq_abs (df 1 (polarAngleToVec4 θ ω))]
      have hs2 : df 2 (polarAngleToVec4 θ ω) ^ 2 ≤ K ^ 2 := by
        nlinarith [abs_nonneg (df 2 (polarAngleToVec4 θ ω)), sq_abs (df 2 (polarAngleToVec4 θ ω))]
      have hs3 : df 3 (polarAngleToVec4 θ ω) ^ 2 ≤ K ^ 2 := by
        nlinarith [abs_nonneg (df 3 (polarAngleToVec4 θ ω)), sq_abs (df 3 (polarAngleToVec4 θ ω))]
      have hdot : |ω 0 * df 1 (polarAngleToVec4 θ ω) + ω 1 * df 2 (polarAngleToVec4 θ ω) +
          ω 2 * df 3 (polarAngleToVec4 θ ω)| ≤ 3 * K := by
        have a0 : |ω 0 * df 1 (polarAngleToVec4 θ ω)| ≤ K := by
          rw [abs_mul]; exact (mul_le_mul h0 hd1 (abs_nonneg _) zero_le_one).trans (by ring_nf; rfl)
        have a1 : |ω 1 * df 2 (polarAngleToVec4 θ ω)| ≤ K := by
          rw [abs_mul]; exact (mul_le_mul h1 hd2 (abs_nonneg _) zero_le_one).trans (by ring_nf; rfl)
        have a2 : |ω 2 * df 3 (polarAngleToVec4 θ ω)| ≤ K := by
          rw [abs_mul]; exact (mul_le_mul h2 hd3 (abs_nonneg _) zero_le_one).trans (by ring_nf; rfl)
        calc _ ≤ |ω 0 * df 1 (polarAngleToVec4 θ ω) + ω 1 * df 2 (polarAngleToVec4 θ ω)| +
              |ω 2 * df 3 (polarAngleToVec4 θ ω)| := abs_add_le _ _
          _ ≤ |ω 0 * df 1 (polarAngleToVec4 θ ω)| + |ω 1 * df 2 (polarAngleToVec4 θ ω)| +
              |ω 2 * df 3 (polarAngleToVec4 θ ω)| := add_le_add (abs_add_le _ _) le_rfl
          _ ≤ 3 * K := by linarith
      have hdot2 : (ω 0 * df 1 (polarAngleToVec4 θ ω) + ω 1 * df 2 (polarAngleToVec4 θ ω) +
          ω 2 * df 3 (polarAngleToVec4 θ ω)) ^ 2 ≤ 9 * K ^ 2 := by
        have : (ω 0 * df 1 (polarAngleToVec4 θ ω) + ω 1 * df 2 (polarAngleToVec4 θ ω) +
            ω 2 * df 3 (polarAngleToVec4 θ ω)) ^ 2 ≤ (3 * K) ^ 2 := by
          nlinarith [abs_nonneg (ω 0 * df 1 (polarAngleToVec4 θ ω) +
            ω 1 * df 2 (polarAngleToVec4 θ ω) + ω 2 * df 3 (polarAngleToVec4 θ ω)),
            sq_abs (ω 0 * df 1 (polarAngleToVec4 θ ω) +
            ω 1 * df 2 (polarAngleToVec4 θ ω) + ω 2 * df 3 (polarAngleToVec4 θ ω))]
        linarith
      dsimp only [angGradSq]
      rw [abs_le]
      constructor
      · nlinarith [sq_nonneg (df 1 (polarAngleToVec4 θ ω)),
          sq_nonneg (df 2 (polarAngleToVec4 θ ω)), sq_nonneg (df 3 (polarAngleToVec4 θ ω))]
      · nlinarith [sq_nonneg (ω 0 * df 1 (polarAngleToVec4 θ ω) +
          ω 1 * df 2 (polarAngleToVec4 θ ω) + ω 2 * df 3 (polarAngleToVec4 θ ω))]
  have hpt_grad_le : ∀ θ : ℝ, ∀ ω : Fin 3 → ℝ, sqNorm3 ω = 1 →
      Fθ θ ω ^ 2 + angGradSq θ ω ≤ L ^ 2 := by
    intro θ ω hω
    set u := polarAngleToVec4 θ ω
    have hu1 : sqNorm4 u = 1 := sqNorm4_polarAngleToVec4 θ hω
    have htot_eq :
        Fθ θ ω ^ 2 + angGradSq θ ω =
          (∑ α : Fin 4, (df α u) ^ 2) - (∑ α : Fin 4, u α * df α u) ^ 2 := by
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      have hu0 : u 0 = Real.cos θ := rfl
      have hu1' : u 1 = Real.sin θ * ω 0 := rfl
      have hu2' : u 2 = Real.sin θ * ω 1 := rfl
      have hu3' : u 3 = Real.sin θ * ω 2 := rfl
      rw [hu0, hu1', hu2', hu3']
      dsimp only [Fθ, angGradSq]
      have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      linear_combination
        (df 0 u ^ 2 + (df 1 u * ω 0 + df 2 u * ω 1 + df 3 u * ω 2) ^ 2) * hsc
    rw [htot_eq]
    exact s3_tangential_grad_sq_le_of_chordLip hL hf_fderiv hf_lip hu1
  -- Step 7: Combine everything on `[0, π]`!
  have hG2_avg_cont : Continuous (fun θ : ℝ => ∫ ω, G θ ω ^ 2 ∂μ_S2) :=
    continuous_integral_μ_S2 (B := (2 * M) ^ 2) (hG_cont.pow 2) fun θ ω hω => by
      rw [abs_of_nonneg (sq_nonneg (G θ ω))]
      have hb := hG_bd θ ω hω; nlinarith [abs_nonneg (G θ ω), sq_abs (G θ ω)]
  have hGθ2_avg_cont : Continuous (fun θ : ℝ => ∫ ω, Gθ θ ω ^ 2 ∂μ_S2) :=
    continuous_integral_μ_S2 (B := (8 * K) ^ 2) (hGθ_cont.pow 2) fun θ ω hω => by
      rw [abs_of_nonneg (sq_nonneg (Gθ θ ω))]
      have hb := hGθ_bd θ ω hω; nlinarith [abs_nonneg (Gθ θ ω), sq_abs (Gθ θ ω)]
  have hang_avg_cont : Continuous (fun θ : ℝ => ∫ ω, angGradSq θ ω ∂μ_S2) :=
    continuous_integral_μ_S2 hang_cont hang_bd
  have hS2_int_le :
      ∫ θ in (0 : ℝ)..Real.pi, 2 * Real.exp (z * Real.cos θ) * (∫ ω, G θ ω ^ 2 ∂μ_S2) ≤
        ∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * (∫ ω, angGradSq θ ω ∂μ_S2) :=
    intervalIntegral.integral_mono_on Real.pi_pos.le
      (((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos))).mul
        hG2_avg_cont).intervalIntegrable _ _)
      (((continuous_vmfWeight z).mul hang_avg_cont).intervalIntegrable _ _)
      (fun θ _ => hS2_slice θ)
  have hslice_energy_le : ∀ θ : ℝ,
      Fbar' θ ^ 2 + (∫ ω, Gθ θ ω ^ 2 ∂μ_S2) + (∫ ω, angGradSq θ ω ∂μ_S2) ≤ L ^ 2 := by
    intro θ
    rw [← hpyth_Fθ θ]
    have hFθ2_int : Integrable (fun ω => Fθ θ ω ^ 2) μ_S2 :=
      Integrable.of_bound ((hFθ_cont.comp (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable
        ((4 * K) ^ 2) (μ_S2_ae_sqNorm3_eq_one.mono fun ω hω => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hb := hFθ_bd θ ω hω; nlinarith [abs_nonneg (Fθ θ ω), sq_abs (Fθ θ ω)])
    have hang_int : Integrable (angGradSq θ) μ_S2 :=
      Integrable.of_bound (hang_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (12 * K ^ 2) (μ_S2_ae_sqNorm3_eq_one.mono fun ω hω => by rw [Real.norm_eq_abs]; exact hang_bd θ ω hω)
    rw [← integral_add hFθ2_int hang_int]
    calc ∫ ω, (Fθ θ ω ^ 2 + angGradSq θ ω) ∂μ_S2
        ≤ ∫ _ω, L ^ 2 ∂μ_S2 := integral_mono_ae (hFθ2_int.add hang_int) (integrable_const _)
          (μ_S2_ae_sqNorm3_eq_one.mono fun ω hω => hpt_grad_le θ ω hω)
      _ = L ^ 2 := by simp
  have hTotal_energy_le :
      (∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * Fbar' θ ^ 2) +
        (∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * (∫ ω, Gθ θ ω ^ 2 ∂μ_S2)) +
        (∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * (∫ ω, angGradSq θ ω ∂μ_S2)) ≤
        L ^ 2 * s3Moment z 0 := by
    have i1 : IntervalIntegrable (fun θ => vmfWeight z θ * Fbar' θ ^ 2) volume 0 Real.pi :=
      ((continuous_vmfWeight z).mul (hFbar'_cont.pow 2)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ => vmfWeight z θ * ∫ ω, Gθ θ ω ^ 2 ∂μ_S2) volume 0 Real.pi :=
      ((continuous_vmfWeight z).mul hGθ2_avg_cont).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun θ => vmfWeight z θ * ∫ ω, angGradSq θ ω ∂μ_S2) volume 0 Real.pi :=
      ((continuous_vmfWeight z).mul hang_avg_cont).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_add (i1.add i2) i3,
      s3Moment_zero_eq_vmfWeight z, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on Real.pi_pos.le ((i1.add i2).add i3)
      (((continuous_vmfWeight z).const_mul (L ^ 2)).intervalIntegrable _ _) fun θ _ => ?_
    have hfac : vmfWeight z θ * Fbar' θ ^ 2 + vmfWeight z θ * (∫ ω, Gθ θ ω ^ 2 ∂μ_S2) +
        vmfWeight z θ * (∫ ω, angGradSq θ ω ∂μ_S2) =
        vmfWeight z θ * (Fbar' θ ^ 2 + (∫ ω, Gθ θ ω ^ 2 ∂μ_S2) + (∫ ω, angGradSq θ ω ∂μ_S2)) := by
      ring
    rw [hfac, mul_comm (L ^ 2)]
    exact mul_le_mul_of_nonneg_left (hslice_energy_le θ) (vmfWeight_nonneg z θ)
  have hVar_split :
      ∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * ((Fbar θ - μ_bar) ^ 2 + ∫ ω, G θ ω ^ 2 ∂μ_S2) =
        (∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * (Fbar θ - μ_bar) ^ 2) +
          ∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * (∫ ω, G θ ω ^ 2 ∂μ_S2) := by
    have hrew : (fun θ => vmfWeight z θ * ((Fbar θ - μ_bar) ^ 2 + ∫ ω, G θ ω ^ 2 ∂μ_S2)) =
        fun θ => vmfWeight z θ * (Fbar θ - μ_bar) ^ 2 + vmfWeight z θ * ∫ ω, G θ ω ^ 2 ∂μ_S2 :=
      funext fun θ => by ring
    rw [hrew]
    exact intervalIntegral.integral_add
      (((continuous_vmfWeight z).mul ((hFbar_cont.sub continuous_const).pow 2)).intervalIntegrable _ _)
      (((continuous_vmfWeight z).mul hG2_avg_cont).intervalIntegrable _ _)
  have h3Var :
      3 * (∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * ((Fbar θ - μ_bar) ^ 2 + ∫ ω, G θ ω ^ 2 ∂μ_S2)) ≤
        L ^ 2 * s3Moment z 0 := by
    rw [hVar_split]
    linarith [hRad_poincare, hNonzonal_int, hS2_int_le, hTotal_energy_le]
  rw [hVar_eq_vmf]
  have hm0_pos : 0 < s3Moment z 0 := s3Moment_zero_pos z
  rw [div_le_iff₀ hm0_pos]
  linarith

-- ----------------------------------------------------------------------------
-- Generic Rotation + Boltzmann Convolution Smoothing Lift (`C²` axis → ALL Lip)
-- ----------------------------------------------------------------------------

/-- Generic lift from smooth `C²` axis-aligned Poincaré bound (`C_var * L²`) to ALL
    `L`-chordal-Lipschitz functions `f : SU2 → ℝ` and ALL staple vectors `S : Fin 4 → ℝ`
    via `SU2WilsonGradientDobrushinMassGap.su2TiltedVar_le_of_axis_smooth`. -/
theorem su2TiltedVar_le_of_axis_smooth {C_var : ℝ} (β : ℝ) (S : Fin 4 → ℝ)
    {f : SU2 → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : ∀ u v : SU2, |f u - f v| ≤ L * SU2WilsonGradientDobrushinMassGap.su2ChordDist u v)
    (haxis_smooth : ∀ (z : ℝ) (g : (Fin 4 → ℝ) → ℝ) (dg : Fin 4 → (Fin 4 → ℝ) → ℝ)
      (d2g : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ),
      Continuous g → (∀ α, Continuous (dg α)) → (∀ α β, Continuous (d2g α β)) →
      (∀ u, HasFDerivAt g
        (∑ α : Fin 4, dg α u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) α) u) →
      (∀ α u, HasFDerivAt (dg α)
        (∑ β : Fin 4, d2g α β u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) β) u) →
      (∀ u v : Fin 4 → ℝ, sqNorm4 u = 1 → sqNorm4 v = 1 →
        |g u - g v| ≤ L * vec4Norm (subVec4 u v)) →
      su2TiltedVar z ![1, 0, 0, 0] (fun u => g (SU2.toVec4 u)) ≤ C_var * L ^ 2) :
    su2TiltedVar β S f ≤ C_var * L ^ 2 :=
  SU2WilsonGradientDobrushinMassGap.su2TiltedVar_le_of_axis_smooth β S hL hf_lip haxis_smooth

/-- **ALL-COUPLING UNIFORM `S³` CHORDAL-LIPSCHITZ VARIANCE BOUND (`C = 1 / 3`):**
    For EVERY coupling `β : ℝ`, EVERY staple vector `S : Fin 4 → ℝ`, and EVERY
    `L`-chordal-Lipschitz function `f : SU2 → ℝ` (`0 ≤ L`):
      `su2TiltedVar β S f ≤ (1 / 3) * L ^ 2`. -/
theorem su2TiltedVar_le_third_lip_sq (β : ℝ) (S : Fin 4 → ℝ)
    {f : SU2 → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : ∀ u v : SU2, |f u - f v| ≤ L * SU2WilsonGradientDobrushinMassGap.su2ChordDist u v) :
    su2TiltedVar β S f ≤ (1 / 3 : ℝ) * L ^ 2 :=
  SU2WilsonGradientDobrushinMassGap.su2TiltedVar_le_of_axis_smooth β S hL hf_lip
    fun z _g _dg _d2g hg hdg hd2g hfg hdfg hglip =>
      su2TiltedVar_axis_le_third_lip_sq_smooth z hL hg hdg hd2g hfg hdfg hglip

/-- **Single-Link Tilted Lipschitz Variance Bound with `C_var = 1/3`:**
    Discharges `SatisfiesTiltedLipPoincare (1 / 3) β` for EVERY `β : ℝ`! -/
theorem satisfiesTiltedLipPoincare_third (β : ℝ) :
    SatisfiesTiltedLipPoincare (1 / 3) β := by
  intro S L f hL _hf_meas hLip
  exact su2TiltedVar_le_third_lip_sq β S hL fun u v => by
    rw [← su2ChordDist_window_eq_gradient]
    exact hLip u v

/-- **UNCONDITIONAL HEADLINE COROLLARY 2 (`C_var = 1/3`, `0 < |β| < √3 / 7 ≈ 0.24743`):**
    Zero `hpoin` hypothesis. Volume-uniform exponential covariance decay on the full
    4D `Slab4D Lx Ly Lz Lt` Wilson measure at strictly positive mass
    `m_W1_third β = -Real.log ((7 / √3) * |β|)`, strictly unlocking `β = 6 / 25 = 0.24`. -/
theorem wilson_4d_slab_full_gauge_invariant_w1_third_exp_decay_unconditional
    {Lx Ly Lz Lt : ℕ} (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    {β M_F M_G : ℝ} {D : ℕ}
    (hβ0 : β ≠ 0) (hβ_lt : |β| < Real.sqrt 3 / 7)
    {F G : (Slab4DLink Lx Ly Lz Lt → SU2) → ℝ}
    (hF_meas : Measurable F) (hG_meas : Measurable G)
    (hF_bd : ∀ U, |F U| ≤ M_F) (hG_bd : ∀ U, |G U| ≤ M_G)
    (hF_inv : ∀ g U, F (gaugeTransform (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt) g U) = F U)
    (hG_inv : ∀ g U, G (gaugeTransform (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt) g U) = G U)
    (dist : Fin (slab4DSpatialCard Lx Ly Lz Lt) → Fin (slab4DSpatialCard Lx Ly Lz Lt) → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    (hsp_range : ∀ p ∈ (slab4DTempComplex Lx Ly Lz Lt).spatial, ∀ i j,
      plaqHasLink i p = true → plaqHasLink j p = true → dist i j ≤ 1)
    (htm_range : ∀ q ∈ (slab4DTempComplex Lx Ly Lz Lt).temporal,
      dist q.1 q.2 ≤ 1 ∧ dist q.2 q.1 ≤ 1)
    {lip : Fin (slab4DSpatialCard Lx Ly Lz Lt) → ℝ}
    {S_G : Finset (Fin (slab4DSpatialCard Lx Ly Lz Lt))}
    (hLip : HasSiteLipOsc
      (fun U : Fin (slab4DSpatialCard Lx Ly Lz Lt) → SU2 =>
        F (Sum.elim (U ∘ slab4DSpatialEquiv Lx Ly Lz Lt) (fun _ => SU2.one))) lip)
    (hG_supp : ∀ i, i ∉ S_G → ∀ U u,
      G (Sum.elim ((Function.update U i u) ∘ slab4DSpatialEquiv Lx Ly Lz Lt) (fun _ => SU2.one)) =
        G (Sum.elim (U ∘ slab4DSpatialEquiv Lx Ly Lz Lt) (fun _ => SU2.one)))
    (hsep : ∀ i, lip i ≠ 0 → D ≤ distSet dist i S_G) :
    let E_full := wilsonExpect (prodHaar (Slab4DLink Lx Ly Lz Lt)) β (slab4DPlaqs Lx Ly Lz Lt)
    0 < m_W1_third β ∧
    |E_full (fun U => F U * G U) - E_full F * E_full G| ≤
      2 * M_G * (∑ i, lip i) * Real.exp (-m_W1_third β * (D : ℝ)) :=
  wilson_4d_slab_full_gauge_invariant_w1_third_exp_decay hLx hLy hLz hβ0 hβ_lt
    (satisfiesTiltedLipPoincare_third β) hF_meas hG_meas hF_bd hG_bd hF_inv hG_inv
    dist hdist_self hdist_tri hsp_range htm_range hLip hG_supp hsep

end ThirdPoincare

end

-- ============================================================================
-- Kernel Axiom Audits (Standard Lean Axioms Only)
-- ============================================================================

#print axioms su2ChordDist_window_eq_gradient
#print axioms satisfiesTiltedLipPoincare_half
#print axioms wilson_4d_slab_full_gauge_invariant_w1_half_exp_decay_unconditional
#print axioms su2TiltedVar_axis_le_third_lip_sq_smooth
#print axioms su2TiltedVar_le_third_lip_sq
#print axioms satisfiesTiltedLipPoincare_third
#print axioms wilson_4d_slab_full_gauge_invariant_w1_third_exp_decay_unconditional

end MathIR.YM.SU2ForwardTiltedLipPoincareAdapter
