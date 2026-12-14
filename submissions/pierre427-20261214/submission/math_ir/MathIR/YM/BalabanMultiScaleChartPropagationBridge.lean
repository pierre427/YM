/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.YM.BalabanWilsonChartConcentration
import MathIR.YM.BalabanStage10BoundedExteriorResponse
import MathIR.YM.BalabanStage16SmallField
import MathIR.YM.BalabanStage17BackgroundField

/-!
# Multi-Scale Chart Propagation & Non-Flat Background Small-Field Bridge

This module snaps together four proved Bucket-B modules on the exact `SU2WilsonMeasureAndGauge.SU2`
type:

1. `MathIR.YM.BalabanWilsonChartConcentration` (`LocalBridgeE.lipschitz_tail`,
   `LocalBridgeE.coordinate_tail`, `LocalBridgeE.clipped_coordinate_tail`,
   `eventually_wilson_clipped_coordinate_tail`),
2. `MathIR.YM.BalabanStage10BoundedExteriorResponse` (`boundedExteriorCenter_eq_mE`),
3. `MathIR.YM.BalabanStage16SmallField` (`a0_mul_sym`, `lintegral_exp_ge`, `specKV_tail_sharp`,
   `specKR_tail_sharp`, `condLaw5_bigT_good_sharp`),
4. `MathIR.YM.BalabanStage17BackgroundField` (`link_le_bAct`, `bAct_le_Tloc`).

## What this module establishes

- **Part A (Lipschitz coarse-link defect concentration onto `γ_link = 1 / 73728`):**
  For any `L_V`-Lipschitz coarse-link map `V_c : EuclideanSpace ℝ (FreeIdxB d s N q) → SU2`
  (in quaternion Euclidean distance `qd`), the link-deviation observable
  `f(x) = 1 - SU2.halfTr (V_c x)` is `L_V`-Lipschitz. Applying `LocalBridgeE.lipschitz_tail`
  yields volume-uniform sub-Gaussian concentration of `f(x)` around its shifted-Gaussian mean,
  including explicit exceedance bounds onto `γ_link = 1 / 73728` (matching the full
  gauge-covariant Balaban link threshold) and an `atTop`-uniform version over all ambient tori `N`,
  blocks `q`, and small-field exteriors `e ∈ ExtSmall β (β ^ (1 / 8)) q`.

- **Part B (Bounded exterior center compatibility):**
  On collar-admissible exteriors `e ∈ GCol β p q`, `boundedExteriorCenter_eq_mE` transfers both
  `LocalBridgeE.coordinate_tail` and `LocalBridgeE.clipped_coordinate_tail` verbatim from `mE` to
  the globally bounded exterior center `boundedExteriorCenter`.

- **Part C (Non-flat curved-background normalizer & link-defect tail control):**
  Using `a0_mul_sym` / `symmQuad_mergeV` and `lintegral_exp_ge`, we record the exact non-flat
  block normalizer lower bound centered at any curved coarse background `v` and any reference
  filling `a0`. Combining `BalabanStage17.link_le_bAct` with `bAct_le_Tloc` and
  `qd p SU2.one ^ 2 = 2 * (1 - SU2.halfTr p)` gives the exact quadratic link-defect inequality
  `1 - SU2.halfTr (W link) ≤ 2 * (1 - SU2.halfTr (W axLink)) + 2 * regLen d s * s * Tloc b W`,
  which snaps with `BalabanStage16.specKV_tail_sharp` to bound the exact one-block conditional
  probability that a link in block `q` exceeds any small-field threshold (including `1 / 73728`)
  around an arbitrary curved coarse background `v`.

- **Part D (Multi-scale `j → j + 1` recursive tail-budget telescoping):**
  An explicit finite-horizon induction lemma showing that if each RG step `j → j + 1` satisfies
  the one-step small-field tail recursion `ε_{j+1} ≤ C_j * tail_j + ε_j`, then the cumulative
  large-field budget at scale `J` is bounded by `ε_0 + ∑_{j < J} C_j * tail_j`.

## `what_it_does_not_establish`

- This module does **not** prove the full multi-scale Balaban UV RG iteration or close Wall 1
  unconditionally:
  1. In Part A, the Lipschitz constant `L_V`, covariance capacity `K`, and shifted-Gaussian mean
     bound `∫ (1 - SU2.halfTr (V_c y)) ∂gaussE ≤ γ - t` are explicit hypotheses for a given
     blocking map `V_c`, not derived here for the full nonlinear gauge-covariant Balaban block
     averaging map across all scales `j`.
  2. In Part A (`localBridge_uniform`), the exterior probability `P(extOf q W ∈ ExtSmall)` tends
     to `1` as `β → ∞` for each fixed torus size `N`, not uniformly in `N` at fixed `β`.
  3. In Part C, `specKV_nonflat_link_defect_tail` controls the one-block conditional probability
     given an exterior `e` and certificate `a0`; closing the unconditional `N`-uniform small-field
     contour Peierls sum across all scales still requires bridging the Stage 16/17 intermediate
     band (`θ_L` vs `θ_S`) or integrating into a single-threshold chessboard polymer expansion.
  4. This module does not touch Wall 2 (intermediate-coupling `β ∈ [1.5, 15]` bulk interior
     screening) or establish a 4D continuum Yang–Mills mass gap.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped MatrixOrder NNReal BigOperators

namespace MathIR.YM.BalabanMultiScaleChartPropagationBridge

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage2FreeGaussianRG (matCLM)
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage7
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage9
open MathIR.YM.BalabanStage10
open MathIR.YM.BalabanStage10BoundedExteriorResponse
open MathIR.YM.BalabanStage12
open MathIR.YM.BalabanStage15
open MathIR.YM.BalabanStage16
open MathIR.YM.BalabanStage17

/-! ## Part A. Lipschitz coarse-link defect concentration onto `γ_link = 1 / 73728` -/

/-- The concrete small-field coarse-link defect threshold `1 / 73728` matching the full
gauge-covariant Balaban blocking operator contract. -/
noncomputable def balabanFullCovariantLinkThreshold : ℝ := 1 / 73728

theorem balabanFullCovariantLinkThreshold_pos : 0 < balabanFullCovariantLinkThreshold := by
  unfold balabanFullCovariantLinkThreshold
  norm_num

/-- Exact identity relating quaternion Euclidean distance to `SU2.one` and the Wilson link defect
`1 - SU2.halfTr u`. -/
theorem halfTr_defect_eq_half_qd_sq (u : SU2) :
    1 - SU2.halfTr u = (1 / 2 : ℝ) * qd u SU2.one ^ 2 := by
  have h := qd_one_sq u
  simp only [chord, SU2.halfTr] at h ⊢
  linarith

/-- The link defect `1 - SU2.halfTr u` is `1`-Lipschitz in the quaternion Euclidean metric `qd`. -/
theorem abs_halfTr_defect_sub_le_qd (u v : SU2) :
    |(1 - SU2.halfTr u) - (1 - SU2.halfTr v)| ≤ qd u v := by
  have hsq : (u.a0 - v.a0) ^ 2 ≤ qd u v ^ 2 := by
    rw [qd_sq]
    nlinarith [sq_nonneg (u.a1 - v.a1), sq_nonneg (u.a2 - v.a2), sq_nonneg (u.a3 - v.a3)]
  have habs : |u.a0 - v.a0| ≤ qd u v := by
    have h1 := Real.abs_le_sqrt hsq
    rwa [Real.sqrt_sq (qd_nonneg u v)] at h1
  have heq : (1 - SU2.halfTr u) - (1 - SU2.halfTr v) = -(u.a0 - v.a0) := by
    simp only [SU2.halfTr]
    ring
  rw [heq, abs_neg]
  exact habs

/-- Any `L_V`-Lipschitz chart-to-`SU2` coarse-link map `V_c` induces an `L_V`-Lipschitz real
observable `f(x) = 1 - SU2.halfTr (V_c x)`. -/
theorem halfTr_defect_lipschitz_of_chart_map {d s N : ℕ} [NeZero s] [NeZero N] {q : Block d N}
    {V_c : EuclideanSpace ℝ (FreeIdxB d s N q) → SU2} {L_V : ℝ≥0}
    (hV : ∀ x y, qd (V_c x) (V_c y) ≤ (L_V : ℝ) * dist x y) :
    LipschitzWith L_V (fun x => 1 - SU2.halfTr (V_c x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq]
  exact (abs_halfTr_defect_sub_le_qd (V_c x) (V_c y)).trans (hV x y)

/-- Sub-Gaussian concentration of the coarse-link defect `f(x) = 1 - SU2.halfTr (V_c x)` under the
exact exterior-conditioned Wilson chart law `locLawE β q e`. -/
theorem localBridgeE_coarseLinkDefect_tail {d s N : ℕ} [NeZero s] [NeZero N]
    {β P δ ε : ℝ} {q : Block d N} {e : EL d s N q → SU2}
    (B : LocalBridgeE d s N q β e P δ ε) (hε : ε < 1)
    (hn : 0 < Fintype.card (FreeIdxB d s N q))
    {V_c : EuclideanSpace ℝ (FreeIdxB d s N q) → SU2} {L_V K : ℝ≥0}
    (hV : ∀ x y, qd (V_c x) (V_c y) ≤ (L_V : ℝ) * dist x y)
    (hK : 0 < K) (hcap : L_V * ‖matCLM (CFC.sqrt ((Kq d s N q)⁻¹))‖₊ ≤ K)
    {t : ℝ} (ht : 0 < t) :
    let f := fun x => 1 - SU2.halfTr (V_c x)
    (locLawE β q e {x | t ≤ |f x - ∫ y, f y ∂gaussE β q e|}).toReal ≤
      (Real.exp (2 * δ) / (1 - ε)) * (2 * Real.exp (-t ^ 2 / (2 * (K : ℝ) ^ 2))) + ε := by
  exact B.lipschitz_tail hε hn (halfTr_defect_lipschitz_of_chart_map hV) hK hcap ht

/-- Small-field exceedance bound for `1 - SU2.halfTr (V_c x) ≥ γ` whenever the shifted-Gaussian
mean lies at least `t > 0` below the threshold `γ`. -/
theorem localBridgeE_coarseLinkDefect_exceedance_le {d s N : ℕ} [NeZero s] [NeZero N]
    {β P δ ε : ℝ} {q : Block d N} {e : EL d s N q → SU2}
    (B : LocalBridgeE d s N q β e P δ ε) (hε : ε < 1)
    (hn : 0 < Fintype.card (FreeIdxB d s N q))
    {V_c : EuclideanSpace ℝ (FreeIdxB d s N q) → SU2} {L_V K : ℝ≥0}
    (hV : ∀ x y, qd (V_c x) (V_c y) ≤ (L_V : ℝ) * dist x y)
    (hK : 0 < K) (hcap : L_V * ‖matCLM (CFC.sqrt ((Kq d s N q)⁻¹))‖₊ ≤ K)
    {γ t : ℝ} (ht : 0 < t)
    (hmean : (∫ y, (1 - SU2.halfTr (V_c y)) ∂gaussE β q e) + t ≤ γ) :
    (locLawE β q e {x | γ ≤ 1 - SU2.halfTr (V_c x)}).toReal ≤
      (Real.exp (2 * δ) / (1 - ε)) * (2 * Real.exp (-t ^ 2 / (2 * (K : ℝ) ^ 2))) + ε := by
  let f := fun x => 1 - SU2.halfTr (V_c x)
  let μ := ∫ y, f y ∂gaussE β q e
  have hsub : {x | γ ≤ f x} ⊆ {x | t ≤ |f x - μ|} := by
    intro x hx
    change t ≤ |f x - μ|
    have h1 : t ≤ f x - μ := by linarith [show γ ≤ f x from hx, hmean]
    exact h1.trans (le_abs_self _)
  have hmono : (locLawE β q e {x | γ ≤ f x}).toReal ≤
      (locLawE β q e {x | t ≤ |f x - μ|}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  exact hmono.trans (localBridgeE_coarseLinkDefect_tail B hε hn hV hK hcap ht)

/-- Concrete specialization to the full gauge-covariant Balaban small-field link threshold
`γ_link = 1 / 73728`, splitting the budget symmetrically at `μ ≤ 1 / 147456` and `t = 1 / 147456`. -/
theorem localBridgeE_coarseLinkDefect_fullCovariantThreshold {d s N : ℕ} [NeZero s] [NeZero N]
    {β P δ ε : ℝ} {q : Block d N} {e : EL d s N q → SU2}
    (B : LocalBridgeE d s N q β e P δ ε) (hε : ε < 1)
    (hn : 0 < Fintype.card (FreeIdxB d s N q))
    {V_c : EuclideanSpace ℝ (FreeIdxB d s N q) → SU2} {L_V K : ℝ≥0}
    (hV : ∀ x y, qd (V_c x) (V_c y) ≤ (L_V : ℝ) * dist x y)
    (hK : 0 < K) (hcap : L_V * ‖matCLM (CFC.sqrt ((Kq d s N q)⁻¹))‖₊ ≤ K)
    (hmean : ∫ y, (1 - SU2.halfTr (V_c y)) ∂gaussE β q e ≤ 1 / 147456) :
    (locLawE β q e {x | balabanFullCovariantLinkThreshold ≤ 1 - SU2.halfTr (V_c x)}).toReal ≤
      (Real.exp (2 * δ) / (1 - ε)) *
        (2 * Real.exp (-(1 / 147456 : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2))) + ε := by
  have ht : (0 : ℝ) < 1 / 147456 := by norm_num
  have hgap : (∫ y, (1 - SU2.halfTr (V_c y)) ∂gaussE β q e) + (1 / 147456 : ℝ) ≤
      balabanFullCovariantLinkThreshold := by
    unfold balabanFullCovariantLinkThreshold
    linarith
  exact localBridgeE_coarseLinkDefect_exceedance_le B hε hn hV hK hcap ht hgap

/-- Volume-uniform (`N`-uniform) large-`β` propagation onto the concrete small-field threshold
`1 / 73728` for every ambient torus `N`, block `q`, and small-field exterior
`e ∈ ExtSmall β (β ^ (1 / 8)) q`. -/
theorem eventually_uniform_coarseLinkDefect_fullCovariantThreshold {d s : ℕ} [NeZero s]
    (hs : 2 ≤ s) (hd : 2 ≤ d) :
    ∀ᶠ β : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (q : Block d N)
      (e : EL d s N q → SU2), e ∈ ExtSmall β (β ^ (1 / 8 : ℝ)) q →
      (0 < Fintype.card (FreeIdxB d s N q)) →
      ∀ (V_c : EuclideanSpace ℝ (FreeIdxB d s N q) → SU2) (L_V K : ℝ≥0),
      (∀ x y, qd (V_c x) (V_c y) ≤ (L_V : ℝ) * dist x y) →
      0 < K → L_V * ‖matCLM (CFC.sqrt ((Kq d s N q)⁻¹))‖₊ ≤ K →
      (∫ y, (1 - SU2.halfTr (V_c y)) ∂gaussE β q e ≤ 1 / 147456) →
      let δ := deltaE d s β (boxScale d s * β ^ (1 / 8 : ℝ))
      let ε := epsE d s β (β ^ (1 / 8 : ℝ))
      (locLawE β q e {x | balabanFullCovariantLinkThreshold ≤ 1 - SU2.halfTr (V_c x)}).toReal ≤
        (Real.exp (2 * δ) / (1 - ε)) *
          (2 * Real.exp (-(1 / 147456 : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2))) + ε := by
  have h := localBridge_uniform (d := d) (s := s) hs hd
  filter_upwards [h.1, h.2.2.1.eventually_lt_const zero_lt_one] with β hb hε
  intro N _ q e he hn V_c L_V K hV hK hcap hmean
  exact localBridgeE_coarseLinkDefect_fullCovariantThreshold (hb N q e he).1 hε hn hV hK hcap hmean

/-! ## Part B. Bounded exterior center compatibility (`BalabanStage10BoundedExteriorResponse`) -/

/-- On collar-admissible exteriors `e ∈ GCol β p q`, the shifted-Gaussian coordinate excursion bound
transfers verbatim to the globally bounded exterior center `boundedExteriorCenter`. -/
theorem localBridgeE_boundedExteriorCenter_coordinate_tail {d s N : ℕ} [NeZero s] [NeZero N]
    {β p P δ ε : ℝ} {q : Block d N} {e : EL d s N q → SU2}
    (B : LocalBridgeE d s N q β e P δ ε) (hε : ε < 1) (hs : 2 ≤ s) (hd : 2 ≤ d)
    (hp : 0 ≤ p) (he : e ∈ GCol β p q) (i : FreeIdxB d s N q) {t : ℝ} (ht : 0 ≤ t) :
    (locLawE β q e {x | t ≤ |x.ofLp i - boundedExteriorCenter β p q i e|}).toReal ≤
      (Real.exp (2 * δ) / (1 - ε)) *
        (2 * Real.exp (-(coercLoc d s * t ^ 2 / 2))) + ε := by
  rw [boundedExteriorCenter_eq_mE β hp q i he]
  exact B.coordinate_tail hε hs hd i ht

/-- Clipped finite-block Wilson kernel version of `localBridgeE_boundedExteriorCenter_coordinate_tail`
on `specK β q e`. -/
theorem localBridgeE_boundedExteriorCenter_clipped_tail {d s N : ℕ} [NeZero s] [NeZero N]
    {β p P δ ε : ℝ} {q : Block d N} {e : EL d s N q → SU2}
    (B : LocalBridgeE d s N q β e P δ ε) (hε : ε < 1) (hs : 2 ≤ s) (hd : 2 ≤ d)
    (hp : 0 ≤ p) (he : e ∈ GCol β p q) (i : FreeIdxB d s N q)
    {t R : ℝ} (ht : 0 ≤ t) (hR : t ≤ R) :
    (specK β q e {a | t ≤ min R |(locChart β q a).ofLp i - boundedExteriorCenter β p q i e|}).toReal ≤
      (Real.exp (2 * δ) / (1 - ε)) *
        (2 * Real.exp (-(coercLoc d s * t ^ 2 / 2))) + ε := by
  rw [boundedExteriorCenter_eq_mE β hp q i he]
  exact B.clipped_coordinate_tail hε hs hd i ht hR

/-! ## Part C. Non-flat curved-background normalizer & link-defect tail control -/

/-- Exact non-flat background normalizer lower bound on a single block `q`, centered at ANY curved
coarse background `v`, ANY exterior `e`, and ANY reference filling `a0`. Proved via the
derivative-free `SU(2)` symmetrization `BalabanStage16.a0_mul_sym` / `symmQuad_mergeV` and
`BalabanStage16.lintegral_exp_ge`. -/
theorem specKV_nonflat_normalizer_lower_bound {d s N : ℕ} [NeZero s] [NeZero N]
    (hs : 2 ≤ s) {β : ℝ} (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (q : Block d N) (e : EL d s N q → SU2)
    (a0 : BL d s N q → SU2) :
    ENNReal.ofReal (Real.exp (-(β * wilsonDev (mergeV v q a0 e)))) *
        zetaH (β * (4 * d)) ^ Fintype.card (BL d s N q) ≤
      ∫⁻ y, ENNReal.ofReal (Real.exp (-(β * wilsonDev (mergeV v q y e))))
        ∂prodHaar (BL d s N q) := by
  have hΦ : Measurable fun a : BL d s N q → SU2 => wilsonDev (mergeV v q a e) :=
    continuous_wilsonDev.measurable.comp (measurable_mergeV_left v q e)
  exact lintegral_exp_ge hβ hΦ (symmQuad_mergeV hs v q e) a0

/-- Quadratic link-defect regularity on a tree-gauge-fixed block `b` with arbitrary non-flat axial
link `W (axLink (b, α))`, derived from `BalabanStage17.link_le_bAct` and
`halfTr_defect_eq_half_qd_sq`. -/
theorem link_halfTr_defect_le_of_bAct {d s N : ℕ} [NeZero s] [NeZero N]
    (W : Link d s N → SU2) (hT : ∀ ℓ, IsTree ℓ → W ℓ = 1) (b : Block d N)
    (P : Site d s N → Fin d → Fin d → Prop) (hPs : ∀ y κ μ, P y μ κ → P y κ μ)
    (hPint : ∀ (r : Cell d s) (κ μ : Fin d), (r κ).val + 1 < s → (r μ).val + 1 < s →
      ¬ P (siteEquiv s N d (b, r)) κ μ)
    (hPstr : ∀ (α : Fin d) (r : Cell d s) (κ : Fin d), κ ≠ α → (r α).val + 1 = s →
      (r κ).val + 1 < s → (∀ j < κ, j ≠ α → (r j).val = 0) → ¬ P (siteEquiv s N d (b, r)) κ α)
    (r : Cell d s) (α : Fin d) :
    1 - SU2.halfTr (W (siteEquiv s N d (b, r), α)) ≤
      2 * (1 - SU2.halfTr (W (axLink (b, α)))) + 2 * regLen d s * s * bAct W b P := by
  have hlin := link_le_bAct W hT b P hPs hPint hPstr r α
  have hA : 0 ≤ qd (W (siteEquiv s N d (b, r), α)) SU2.one := qd_nonneg _ _
  have hB : 0 ≤ qd (W (axLink (b, α))) SU2.one := qd_nonneg _ _
  have hact_nn : 0 ≤ 2 * (regLen d s : ℝ) * s * bAct W b P := by
    have hb := bAct_nonneg W b P
    positivity
  have hsq : qd (W (siteEquiv s N d (b, r), α)) SU2.one ^ 2 ≤
      (qd (W (axLink (b, α))) SU2.one + Real.sqrt (2 * regLen d s * s * bAct W b P)) ^ 2 :=
    pow_le_pow_left₀ hA hlin 2
  have hcs : (qd (W (axLink (b, α))) SU2.one + Real.sqrt (2 * regLen d s * s * bAct W b P)) ^ 2 ≤
      2 * qd (W (axLink (b, α))) SU2.one ^ 2 +
        2 * (Real.sqrt (2 * regLen d s * s * bAct W b P)) ^ 2 := by
    nlinarith [sq_nonneg (qd (W (axLink (b, α))) SU2.one -
      Real.sqrt (2 * regLen d s * s * bAct W b P))]
  have hsq2 : qd (W (siteEquiv s N d (b, r), α)) SU2.one ^ 2 ≤
      2 * qd (W (axLink (b, α))) SU2.one ^ 2 + 4 * regLen d s * s * bAct W b P := by
    have hsqrt : (Real.sqrt (2 * regLen d s * s * bAct W b P)) ^ 2 =
        2 * regLen d s * s * bAct W b P := Real.sq_sqrt hact_nn
    linarith [hsq.trans hcs]
  rw [halfTr_defect_eq_half_qd_sq, halfTr_defect_eq_half_qd_sq]
  linarith

/-- Unconditional (empty excluded set `P := False`) link-defect bound in terms of the block local
action `Tloc b W` and the non-flat axial link `W (axLink (b, α))`. -/
theorem link_halfTr_defect_le_Tloc {d s N : ℕ} [NeZero s] [NeZero N]
    (W : Link d s N → SU2) (hT : ∀ ℓ, IsTree ℓ → W ℓ = 1) (b : Block d N)
    (r : Cell d s) (α : Fin d) :
    1 - SU2.halfTr (W (siteEquiv s N d (b, r), α)) ≤
      2 * (1 - SU2.halfTr (W (axLink (b, α)))) + 2 * regLen d s * s * Tloc b W := by
  have h1 := link_halfTr_defect_le_of_bAct W hT b (fun _ _ _ => False)
    (fun _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h) r α
  have h2 : bAct W b (fun _ _ _ => False) ≤ Tloc b W := bAct_le_Tloc W b _
  have hcoef : (0 : ℝ) ≤ 2 * (regLen d s : ℝ) * s := by positivity
  nlinarith

/-- **Non-flat background link-defect tail bound.** Under the exact one-block Wilson specification
`specKV β v q e` with ANY curved coarse background `v`, ANY exterior `e`, and ANY reference
filling `a0`, the probability that a link `(siteEquiv s N d (q, r), α)` in block `q` exceeds the
curved-background threshold `2 * (1 - SU2.halfTr (v (q, α))) + 2 * regLen d s * s * (Tloc q (mergeV v q a0 e) + t)`
is bounded by `ENNReal.ofReal (sharpBound d s β t)`, uniformly in ambient torus size `N`. -/
theorem specKV_nonflat_link_defect_tail {d s N : ℕ} [NeZero s] [NeZero N]
    (hs : 2 ≤ s) (hd : 1 ≤ d) {β t : ℝ} (hβ : 0 < β)
    (v : Block d N × Fin d → SU2) (q : Block d N) (e : EL d s N q → SU2)
    (a0 : BL d s N q → SU2) (r : Cell d s) (α : Fin d) :
    specKV β v q e
      {a | 2 * (1 - SU2.halfTr (v (q, α))) +
            2 * regLen d s * s * (Tloc q (mergeV v q a0 e) + t) <
          1 - SU2.halfTr ((mergeV v q a e) (siteEquiv s N d (q, r), α))} ≤
      ENNReal.ofReal (sharpBound d s β t) := by
  have hsub :
      {a : BL d s N q → SU2 |
        2 * (1 - SU2.halfTr (v (q, α))) +
            2 * regLen d s * s * (Tloc q (mergeV v q a0 e) + t) <
          1 - SU2.halfTr ((mergeV v q a e) (siteEquiv s N d (q, r), α))} ⊆
      {a : BL d s N q → SU2 | Tloc q (mergeV v q a0 e) + t < Tloc q (mergeV v q a e)} := by
    intro a ha
    change Tloc q (mergeV v q a0 e) + t < Tloc q (mergeV v q a e)
    have hlink := link_halfTr_defect_le_Tloc (mergeV v q a e)
      (fun ℓ hℓ => mergeV_tree v q a e hℓ) q r α
    rw [mergeV_axLink v q a e (q, α)] at hlink
    have hcoef : (0 : ℝ) ≤ 2 * (regLen d s : ℝ) * s := by positivity
    by_contra hle
    push Not at hle
    have hmul : 2 * (regLen d s : ℝ) * s * Tloc q (mergeV v q a e) ≤
        2 * (regLen d s : ℝ) * s * (Tloc q (mergeV v q a0 e) + t) :=
      mul_le_mul_of_nonneg_left hle hcoef
    linarith [show 2 * (1 - SU2.halfTr (v (q, α))) +
        2 * regLen d s * s * (Tloc q (mergeV v q a0 e) + t) <
        1 - SU2.halfTr ((mergeV v q a e) (siteEquiv s N d (q, r), α)) from ha]
  exact (measure_mono hsub).trans (specKV_tail_sharp hs hd hβ v q e a0)

/-- Specialization of `specKV_nonflat_link_defect_tail` to the concrete full-covariant Balaban
threshold `1 / 73728` whenever the curved coarse background `v (q, α)` and reference filling `a0`
satisfy the explicit budget inequality. -/
theorem specKV_nonflat_link_defect_fullCovariantThreshold {d s N : ℕ} [NeZero s] [NeZero N]
    (hs : 2 ≤ s) (hd : 1 ≤ d) {β t : ℝ} (hβ : 0 < β)
    (v : Block d N × Fin d → SU2) (q : Block d N) (e : EL d s N q → SU2)
    (a0 : BL d s N q → SU2) (r : Cell d s) (α : Fin d)
    (hbudget : 2 * (1 - SU2.halfTr (v (q, α))) +
      2 * regLen d s * s * (Tloc q (mergeV v q a0 e) + t) ≤
        balabanFullCovariantLinkThreshold) :
    specKV β v q e
      {a | balabanFullCovariantLinkThreshold <
          1 - SU2.halfTr ((mergeV v q a e) (siteEquiv s N d (q, r), α))} ≤
      ENNReal.ofReal (sharpBound d s β t) := by
  have hsub :
      {a : BL d s N q → SU2 |
        balabanFullCovariantLinkThreshold <
          1 - SU2.halfTr ((mergeV v q a e) (siteEquiv s N d (q, r), α))} ⊆
      {a : BL d s N q → SU2 |
        2 * (1 - SU2.halfTr (v (q, α))) +
            2 * regLen d s * s * (Tloc q (mergeV v q a0 e) + t) <
          1 - SU2.halfTr ((mergeV v q a e) (siteEquiv s N d (q, r), α))} := by
    intro a ha
    exact lt_of_le_of_lt hbudget ha
  exact (measure_mono hsub).trans (specKV_nonflat_link_defect_tail hs hd hβ v q e a0 r α)

/-! ## Part D. Multi-scale `j → j + 1` recursive tail-budget telescoping -/

/-- Recursive multi-scale small-field tail budget across RG scales `j = 0, 1, ..., J`.
Captures the exact one-step propagation inequality `ε (j + 1) ≤ C j * tail j + ε j` produced by
`LocalBridgeE.lipschitz_tail` / `localBridgeE_coarseLinkDefect_fullCovariantThreshold`. -/
structure MultiScaleChartTailBudget where
  eps : ℕ → ℝ
  factor : ℕ → ℝ
  tail : ℕ → ℝ
  step : ∀ j, eps (j + 1) ≤ factor j * tail j + eps j

/-- Telescoping cumulative large-field tail bound after `J` RG chart-propagation steps. -/
theorem MultiScaleChartTailBudget.cumulative_le (B : MultiScaleChartTailBudget) (J : ℕ) :
    B.eps J ≤ B.eps 0 + ∑ j ∈ Finset.range J, B.factor j * B.tail j := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    linarith [B.step J]

#print axioms balabanFullCovariantLinkThreshold_pos
#print axioms halfTr_defect_eq_half_qd_sq
#print axioms abs_halfTr_defect_sub_le_qd
#print axioms halfTr_defect_lipschitz_of_chart_map
#print axioms localBridgeE_coarseLinkDefect_tail
#print axioms localBridgeE_coarseLinkDefect_exceedance_le
#print axioms localBridgeE_coarseLinkDefect_fullCovariantThreshold
#print axioms eventually_uniform_coarseLinkDefect_fullCovariantThreshold
#print axioms localBridgeE_boundedExteriorCenter_coordinate_tail
#print axioms localBridgeE_boundedExteriorCenter_clipped_tail
#print axioms specKV_nonflat_normalizer_lower_bound
#print axioms link_halfTr_defect_le_of_bAct
#print axioms link_halfTr_defect_le_Tloc
#print axioms specKV_nonflat_link_defect_tail
#print axioms specKV_nonflat_link_defect_fullCovariantThreshold
#print axioms MultiScaleChartTailBudget.cumulative_le

end MathIR.YM.BalabanMultiScaleChartPropagationBridge
