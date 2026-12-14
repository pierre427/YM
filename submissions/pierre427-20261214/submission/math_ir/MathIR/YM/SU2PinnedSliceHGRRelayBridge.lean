/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Measurable L² Conditional-Expectation HGR Relay, Product Minorization, and Pinned Central-Slice Separator Identities

Lean 4.32.0 / MathIR (`scope: exploratory_research`).

## What This Module Establishes

Extends `MathIR.Techniques.MaximalCorrelationRelay` from finite-state spaces to arbitrary
measurable probability spaces `(Ω, m₀, μ)` using Mathlib's `L²` conditional expectation `μ[f | m]`,
establishes the bounded first milestone that product-of-marginals minorization yields
`HGR ≤ 1 - ε` under any pinned law, and proves the geometric separator and integrated
relay identities for spatial subblocks under the normalized pinned weight of the central `SU(2)` Wilson slice with
both neighboring time slices `(U₋, U₊)` and the spatial exterior pinned:

1. **Measurable `L²` HGR maximal correlation & conditional-expectation relay:**
   - `l2Mean μ f`, `l2Var μ f`, `l2Cov μ f g`, `HGRLe μ mX mZ ε`, `CondIndepL2 μ mX mY mZ`.
   - `hgrLe_iff_condExp_var_le`: exact operator characterization on `L²(μ)` — for `ε ≥ 0`,
     `HGRLe μ mX mZ ε ↔ ∀ f, MemLp f 2 μ → StronglyMeasurable[mX] f → l2Var μ (μ[f | mZ]) ≤ ε² * l2Var μ f`.
   - `hgrLe_markov_mul`, `hgrLe_chain`, `hgrLe_chain_pow`: measurable `L²` Witsenhausen–Rényi
     relay: `CondIndepL2 μ mX mY mZ`, `HGRLe μ mX mY ε₁`, `HGRLe μ mY mZ ε₂` ⇒
     `HGRLe μ mX mZ (ε₁ * ε₂)`, and `∏_{k < n} ε k` / `ρ₀ ^ n` along an `n`-step chain.

2. **Bounded milestone — product-of-marginals minorization implies `HGR ≤ 1 - ε`:**
   - `hgrLe_prod_one_sub_of_minorization`: on any product measurable space `(α × β, μ)` with
     `IsProbabilityMeasure μ` and `ENNReal.ofReal ε • (μ.fst.prod μ.snd) ≤ μ` (`0 ≤ ε ≤ 1`),
     proves `HGRLe μ (comap Prod.fst) (comap Prod.snd) (1 - ε)` via the nonnegative quadratic
     `(t · u(x) - t⁻¹ · v(z))²` (no measure subtraction or finite-state assumption needed).
   - `abs_l2Cov_comp_le_one_sub_of_prod_minorization`: pullback form for arbitrary measurable maps
     `X : Ω → α`, `Z : Ω → β` on any probability space `(Ω, μ)` (in particular any pinned law).

3. **Exact separator identities for the pinned central `SU(2)` Wilson slice (`spatialTorus3D L`):**
   - On `SpatialConfig (spatialTorus3D L)` with neighboring slices `(U₋, U₊)` and spatial exterior
     `E_ext` pinned (`ψ₀(U₀)²` cancels identically in the three-slice conditional weight, and each
     inter-slice temporal link `halfReTr(U₀ e · (U_± e)⁻¹)` depends on a single middle-slice edge `e`),
     partition the active edges into disjoint sets `P ∪ Q ∪ R`.
   - Exact geometric separator condition `NoStraddlingPlaq L P R`:
     `∀ p : (spatialTorus3D L).Plaq, ¬ (PlaqHits L P p ∧ PlaqHits L R p)`.
   - `pinnedCentralSliceWeight_factorizes`: proves that under `NoStraddlingPlaq L P R`, the exact
     pinned central-slice Boltzmann weight factors identically as `F(U_P, U_Q) * G(U_Q, U_R)`.
   - `condIndepL2_of_prod_weight_factorization`: proves via Fubini on any product probability space
     `(α × β × γ, μ_P ⊗ μ_Q ⊗ μ_R)` that any positive-partition-function Gibbs law with factored
     weight `F(x, y) * G(y, z)` satisfies `CondIndepL2` across the collar `y`, wiring directly into
     `hgrLe_markov_mul`.

## Remaining Wilson-law inputs

- Identify `pinnedCentralSliceMeasure` with a regular conditional law of the stationary
  `threeSliceLaw E` given its two neighbors and the spatial exterior.

- It does **NOT** assert factorization or HGR bounds on the **unpinned vacuum law**
  `groundStateMeasure E` (where the principal eigenfunction `ψ₀(U₀)²` is nonlocal and requires
  separate evidence).
- It does **NOT** prove a cutoff-uniform (`L → ∞, β → ∞`) Wilson HGR bound `ρ₀ < 1` (explicitly
  left **OPEN**).
- It does **NOT** overlap Stage 16 (prescribed-fiber small-field dynamics), Wave 7 (killed
  survival), or canonical-chain (two-shift variance).
- It does **NOT** verify any `mlx2` runtime code.
-/

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.CanonicalTransferOperatorVacuum

set_option maxHeartbeats 500000
set_option autoImplicit false

namespace MathIR.YM.SU2PinnedSliceHGRRelay

open MeasureTheory Filter Topology
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.Bridge.CompactGroupOSInstantiation

noncomputable section

-- ============================================================================
-- Section 1: Measurable `L²` HGR Maximal Correlation & Conditional-Expectation Relay
-- ============================================================================

section MeasurableHGR

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- `L²` mean `E_μ[f]`. -/
def l2Mean (f : Ω → ℝ) : ℝ := ∫ ω, f ω ∂μ

/-- `L²` variance `Var_μ(f) = E_μ[(f - E_μ[f])²]`. -/
def l2Var (f : Ω → ℝ) : ℝ := ∫ ω, (f ω - l2Mean μ f) ^ 2 ∂μ

/-- `L²` covariance `Cov_μ(f, g) = E_μ[(f - E_μ[f])(g - E_μ[g])]`. -/
def l2Cov (f g : Ω → ℝ) : ℝ := ∫ ω, (f ω - l2Mean μ f) * (g ω - l2Mean μ g) ∂μ

omit [IsProbabilityMeasure μ] in
lemma l2Var_nonneg (f : Ω → ℝ) : 0 ≤ l2Var μ f :=
  integral_nonneg fun _ => sq_nonneg _

omit [IsProbabilityMeasure μ] in
lemma l2Var_eq_l2Cov (f : Ω → ℝ) : l2Var μ f = l2Cov μ f f := by
  unfold l2Var l2Cov
  congr 1; funext ω; ring

omit [IsProbabilityMeasure μ] in
lemma l2Cov_comm (f g : Ω → ℝ) : l2Cov μ f g = l2Cov μ g f := by
  unfold l2Cov
  congr 1; funext ω; ring

lemma memLp_sub_const {f : Ω → ℝ} (hf : MemLp f 2 μ) (c : ℝ) :
    MemLp (fun ω => f ω - c) 2 μ :=
  hf.sub (memLp_const c)

omit [IsProbabilityMeasure μ] in
lemma integrable_mul_of_memLp {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω => f ω * g ω) μ :=
  hf.integrable_mul hg

lemma l2Cov_eq_integral_mul_sub_mul_mean {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    l2Cov μ f g = ∫ ω, f ω * g ω ∂μ - l2Mean μ f * l2Mean μ g := by
  have hfi : Integrable f μ := hf.integrable one_le_two
  have hgi : Integrable g μ := hg.integrable one_le_two
  have hfg : Integrable (fun ω => f ω * g ω) μ := hf.integrable_mul hg
  set mf := l2Mean μ f
  set mg := l2Mean μ g
  have hexp : (fun ω => (f ω - mf) * (g ω - mg)) =
      fun ω => ((f ω * g ω - f ω * mg) - mf * g ω) + mf * mg := by
    funext ω; ring
  unfold l2Cov
  rw [hexp]
  have h1 : Integrable (fun ω => f ω * mg) μ := hfi.mul_const mg
  have h2 : Integrable (fun ω => mf * g ω) μ := hgi.const_mul mf
  have hfg1 : Integrable (fun ω => f ω * g ω - f ω * mg) μ := hfg.sub h1
  have hfg12 : Integrable (fun ω => (f ω * g ω - f ω * mg) - mf * g ω) μ := hfg1.sub h2
  rw [integral_add hfg12 (integrable_const (mf * mg)),
    integral_sub hfg1 h2, integral_sub hfg h1,
    integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul]
  change ∫ ω, f ω * g ω ∂μ - mf * mg - mf * mg + mf * mg = ∫ ω, f ω * g ω ∂μ - mf * mg
  ring

/-- Cauchy–Schwarz inequality for `l2Cov` and `l2Var`. -/
theorem abs_l2Cov_le_sqrt_mul_sqrt {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |l2Cov μ f g| ≤ Real.sqrt (l2Var μ f) * Real.sqrt (l2Var μ g) := by
  set fc : Ω → ℝ := fun ω => f ω - l2Mean μ f
  set gc : Ω → ℝ := fun ω => g ω - l2Mean μ g
  have hfc : MemLp fc 2 μ := memLp_sub_const μ hf _
  have hgc : MemLp gc 2 μ := memLp_sub_const μ hg _
  have hfg : Integrable (fun ω => fc ω * gc ω) μ := hfc.integrable_mul hgc
  have hff : Integrable (fun ω => fc ω ^ 2) μ := by
    have h1 : Integrable (fun ω => fc ω * fc ω) μ := hfc.integrable_mul hfc
    simpa [sq] using h1
  have hgg : Integrable (fun ω => gc ω ^ 2) μ := by
    have h1 : Integrable (fun ω => gc ω * gc ω) μ := hgc.integrable_mul hgc
    simpa [sq] using h1
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * l2Var μ f + 2 * t * l2Cov μ f g + l2Var μ g := by
    intro t
    have hnn : 0 ≤ ∫ ω, (t * fc ω + gc ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun ω => (t * fc ω + gc ω) ^ 2) =
        fun ω => (t ^ 2 * fc ω ^ 2 + 2 * t * (fc ω * gc ω)) + gc ω ^ 2 := by
      funext ω; ring
    have ht1 : Integrable (fun ω => t ^ 2 * fc ω ^ 2) μ := hff.const_mul (t ^ 2)
    have ht2 : Integrable (fun ω => 2 * t * (fc ω * gc ω)) μ := hfg.const_mul (2 * t)
    have ht12 : Integrable (fun ω => t ^ 2 * fc ω ^ 2 + 2 * t * (fc ω * gc ω)) μ := ht1.add ht2
    rw [hexp, integral_add ht12 hgg, integral_add ht1 ht2,
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hdisc : (l2Cov μ f g) ^ 2 ≤ l2Var μ f * l2Var μ g := by
    by_cases hvf : l2Var μ f = 0
    · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * l2Cov μ f g + l2Var μ g := by
        intro t; simpa [hvf] using hquad t
      have hcov0 : l2Cov μ f g = 0 := by
        by_contra hc
        have h := hlin (-(l2Var μ g + 1) / (2 * l2Cov μ f g))
        have hmul : 2 * (-(l2Var μ g + 1) / (2 * l2Cov μ f g)) * l2Cov μ f g = -(l2Var μ g + 1) := by
          field_simp [hc]
        linarith
      rw [hcov0, hvf]; norm_num
    · have hvf_pos : 0 < l2Var μ f := lt_of_le_of_ne (l2Var_nonneg μ f) (Ne.symm hvf)
      have hmin := hquad (-l2Cov μ f g / l2Var μ f)
      have hsimp : (-l2Cov μ f g / l2Var μ f) ^ 2 * l2Var μ f +
          2 * (-l2Cov μ f g / l2Var μ f) * l2Cov μ f g + l2Var μ g =
          l2Var μ g - (l2Cov μ f g) ^ 2 / l2Var μ f := by
        field_simp [hvf_pos.ne']; ring
      rw [hsimp] at hmin
      have hle : (l2Cov μ f g) ^ 2 / l2Var μ f ≤ l2Var μ g := by linarith
      simpa [mul_comm] using (div_le_iff₀ hvf_pos).mp hle
  rw [← Real.sqrt_mul (l2Var_nonneg μ f), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hdisc

/-- **Measurable `L²` HGR Maximal Correlation Bound (`HGRLe μ mX mZ ε`):**
    For all `L²(μ)` functions `f` (`mX`-measurable) and `g` (`mZ`-measurable),
    `|Cov_μ(f, g)| ≤ ε · √Var_μ(f) · √Var_μ(g)`. -/
def HGRLe (mX mZ : MeasurableSpace Ω) (ε : ℝ) : Prop :=
  ∀ (f g : Ω → ℝ), MemLp f 2 μ → MemLp g 2 μ →
    StronglyMeasurable[mX] f → StronglyMeasurable[mZ] g →
      |l2Cov μ f g| ≤ ε * Real.sqrt (l2Var μ f) * Real.sqrt (l2Var μ g)

/-- **Integrated pair identity for the `L²` relay (`CondIndepL2 μ mX mY mZ`):**
    For all `f ∈ L²(mX)` and `g ∈ L²(mZ)`,
    `∫ f · g dμ = ∫ μ[f | mY] · g dμ` (i.e. `E[f g] = E[E[f | mY] g]`). -/
def CondIndepL2 (mX mY mZ : MeasurableSpace Ω) : Prop :=
  ∀ (f g : Ω → ℝ), MemLp f 2 μ → MemLp g 2 μ →
    StronglyMeasurable[mX] f → StronglyMeasurable[mZ] g →
      ∫ ω, f ω * g ω ∂μ = ∫ ω, (μ[f | mY] ω) * g ω ∂μ

/-- `L²` projection identity for conditional expectation:
    for `hm : m ≤ m₀`, `f ∈ L²(μ)`, and `m`-measurable `g ∈ L²(μ)`,
    `∫ f · g dμ = ∫ μ[f | m] · g dμ`. -/
lemma integral_mul_eq_integral_condExp_mul {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hgm : StronglyMeasurable[m] g) :
    ∫ ω, f ω * g ω ∂μ = ∫ ω, (μ[f | m] ω) * g ω ∂μ := by
  have hfi : Integrable f μ := hf.integrable one_le_two
  have hgf : Integrable (g * f) μ := hg.integrable_mul hf
  have hmul : (fun ω => (μ[f | m] ω) * g ω) = fun ω => g ω * (μ[f | m] ω) := by
    funext ω; ring
  have hmul' : (fun ω => f ω * g ω) = fun ω => g ω * f ω := by
    funext ω; ring
  rw [hmul, hmul']
  have hpull : μ[fun ω => g ω * f ω | m] =ᵐ[μ] fun ω => g ω * μ[f | m] ω :=
    condExp_mul_of_stronglyMeasurable_left hgm hgf hfi
  have hint : ∫ ω, μ[fun ω => g ω * f ω | m] ω ∂μ = ∫ ω, g ω * f ω ∂μ :=
    integral_condExp hm
  rw [← hint]
  exact integral_congr_ae hpull

/-- Exact `L²` covariance projection: for `hm : m ≤ m₀`, `f ∈ L²`, `m`-measurable `g ∈ L²`,
    `l2Cov μ f g = l2Cov μ (μ[f | m]) g`. -/
lemma l2Cov_eq_l2Cov_condExp {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hgm : StronglyMeasurable[m] g) :
    l2Cov μ f g = l2Cov μ (μ[f | m]) g := by
  have hce_lp : MemLp (μ[f | m]) 2 μ := hf.condExp one_le_two
  rw [l2Cov_eq_integral_mul_sub_mul_mean μ hf hg,
    l2Cov_eq_integral_mul_sub_mul_mean μ hce_lp hg]
  have hmean : l2Mean μ (μ[f | m]) = l2Mean μ f := integral_condExp hm
  rw [hmean, integral_mul_eq_integral_condExp_mul μ hm hf hg hgm]

/-- **Exact Conditional-Expectation Operator Characterization of `HGRLe`:**
    For `hmX : mX ≤ m₀`, `hmZ : mZ ≤ m₀`, and `0 ≤ ε`:
    `HGRLe μ mX mZ ε` holds if and only if for every `mX`-measurable `f ∈ L²(μ)`,
    `l2Var μ (μ[f | mZ]) ≤ ε² * l2Var μ f`. -/
theorem hgrLe_iff_condExp_var_le {mX mZ : MeasurableSpace Ω} (_hmX : mX ≤ m₀) (hmZ : mZ ≤ m₀)
    {ε : ℝ} (hε : 0 ≤ ε) :
    HGRLe μ mX mZ ε ↔
      ∀ (f : Ω → ℝ), MemLp f 2 μ → StronglyMeasurable[mX] f →
        l2Var μ (μ[f | mZ]) ≤ ε ^ 2 * l2Var μ f := by
  constructor
  · intro hHGR f hf hfm
    set g : Ω → ℝ := μ[f | mZ]
    have hg_lp : MemLp g 2 μ := hf.condExp one_le_two
    have hgm : StronglyMeasurable[mZ] g := stronglyMeasurable_condExp
    have hproj : l2Cov μ f g = l2Var μ g := by
      rw [l2Cov_eq_l2Cov_condExp μ hmZ hf hg_lp hgm, ← l2Var_eq_l2Cov]
    have hbd := hHGR f g hf hg_lp hfm hgm
    rw [hproj, abs_of_nonneg (l2Var_nonneg μ g)] at hbd
    by_cases hvg : l2Var μ g = 0
    · rw [hvg]; exact mul_nonneg (sq_nonneg ε) (l2Var_nonneg μ f)
    · have hvg_pos : 0 < l2Var μ g := lt_of_le_of_ne (l2Var_nonneg μ g) (Ne.symm hvg)
      have hsq_pos : 0 < Real.sqrt (l2Var μ g) := Real.sqrt_pos.mpr hvg_pos
      have hle_sqrt : Real.sqrt (l2Var μ g) ≤ ε * Real.sqrt (l2Var μ f) := by
        have h1 : Real.sqrt (l2Var μ g) * Real.sqrt (l2Var μ g) ≤
            (ε * Real.sqrt (l2Var μ f)) * Real.sqrt (l2Var μ g) := by
          rwa [Real.mul_self_sqrt (l2Var_nonneg μ g)]
        exact le_of_mul_le_mul_right h1 hsq_pos
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_sqrt 2
      rw [Real.sq_sqrt (l2Var_nonneg μ g), mul_pow, Real.sq_sqrt (l2Var_nonneg μ f)] at hsq
      exact hsq
  · intro hVar f g hf hg hfm hgm
    have hce_lp : MemLp (μ[f | mZ]) 2 μ := hf.condExp one_le_two
    rw [l2Cov_eq_l2Cov_condExp μ hmZ hf hg hgm]
    have hcs := abs_l2Cov_le_sqrt_mul_sqrt μ hce_lp hg
    have hvf := hVar f hf hfm
    have hsqrt : Real.sqrt (l2Var μ (μ[f | mZ])) ≤ ε * Real.sqrt (l2Var μ f) := by
      calc
        Real.sqrt (l2Var μ (μ[f | mZ])) ≤ Real.sqrt (ε ^ 2 * l2Var μ f) := Real.sqrt_le_sqrt hvf
        _ = ε * Real.sqrt (l2Var μ f) := by
            rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε]
    exact hcs.trans (mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _))

/-- **Measurable `L²` HGR Relay (Witsenhausen–Rényi):**
    If `mX ⊥ mZ | mY` in `L²(μ)`, `HGRLe μ mX mY ε₁`, and `HGRLe μ mY mZ ε₂` (`0 ≤ ε₁, ε₂`),
    then `HGRLe μ mX mZ (ε₁ * ε₂)`. -/
theorem hgrLe_markov_mul {mX mY mZ : MeasurableSpace Ω}
    (hmX : mX ≤ m₀) (hmY : mY ≤ m₀) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hci : CondIndepL2 μ mX mY mZ)
    (h1 : HGRLe μ mX mY ε₁) (h2 : HGRLe μ mY mZ ε₂) :
    HGRLe μ mX mZ (ε₁ * ε₂) := by
  intro f g hf hg hfm hgm
  set u : Ω → ℝ := μ[f | mY]
  have hu_lp : MemLp u 2 μ := hf.condExp one_le_two
  have hum : StronglyMeasurable[mY] u := stronglyMeasurable_condExp
  have hcov : l2Cov μ f g = l2Cov μ u g := by
    rw [l2Cov_eq_integral_mul_sub_mul_mean μ hf hg,
      l2Cov_eq_integral_mul_sub_mul_mean μ hu_lp hg]
    have hmean : l2Mean μ u = l2Mean μ f := integral_condExp hmY
    rw [hmean, hci f g hf hg hfm hgm]
  rw [hcov]
  have h2_bd := h2 u g hu_lp hg hum hgm
  have h1_var := (hgrLe_iff_condExp_var_le μ hmX hmY hε₁).mp h1 f hf hfm
  have h1_sqrt : Real.sqrt (l2Var μ u) ≤ ε₁ * Real.sqrt (l2Var μ f) := by
    calc
      Real.sqrt (l2Var μ u) ≤ Real.sqrt (ε₁ ^ 2 * l2Var μ f) := Real.sqrt_le_sqrt h1_var
      _ = ε₁ * Real.sqrt (l2Var μ f) := by
          rw [Real.sqrt_mul (sq_nonneg ε₁), Real.sqrt_sq hε₁]
  calc
    |l2Cov μ u g| ≤ ε₂ * Real.sqrt (l2Var μ u) * Real.sqrt (l2Var μ g) := h2_bd
    _ ≤ ε₂ * (ε₁ * Real.sqrt (l2Var μ f)) * Real.sqrt (l2Var μ g) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1_sqrt hε₂) (Real.sqrt_nonneg _)
    _ = (ε₁ * ε₂) * Real.sqrt (l2Var μ f) * Real.sqrt (l2Var μ g) := by ring

lemma hgrLe_self (mX : MeasurableSpace Ω) : HGRLe μ mX mX 1 := by
  intro f g hf hg _ _
  simpa using abs_l2Cov_le_sqrt_mul_sqrt μ hf hg

/-- **Measurable `L²` HGR Chain Relay:**
    Along an `n`-step chain of sub-σ-algebras `m 0, …, m n` with `m 0 ⊥ m (k+1) | m k` and
    `HGRLe μ (m k) (m (k+1)) (ε k)` (`0 ≤ ε k`), `HGRLe μ (m 0) (m n) (∏ k < n, ε k)`. -/
theorem hgrLe_chain (m : ℕ → MeasurableSpace Ω) (hm : ∀ k, m k ≤ m₀) (ε : ℕ → ℝ)
    (hε : ∀ k, 0 ≤ ε k) :
    ∀ n : ℕ,
      (∀ k < n, CondIndepL2 μ (m 0) (m k) (m (k + 1))) →
      (∀ k < n, HGRLe μ (m k) (m (k + 1)) (ε k)) →
      HGRLe μ (m 0) (m n) (∏ k ∈ Finset.range n, ε k)
  | 0, _, _ => by simpa using hgrLe_self μ (m 0)
  | n + 1, hci, hstep => by
    rw [Finset.prod_range_succ]
    have hprod_nn : 0 ≤ ∏ k ∈ Finset.range n, ε k :=
      Finset.prod_nonneg fun k _ => hε k
    exact hgrLe_markov_mul μ (hm 0) (hm n) hprod_nn (hε n)
      (hci n (Nat.lt_succ_self n))
      (hgrLe_chain m hm ε hε n (fun k hk => hci k (Nat.lt_succ_of_lt hk))
        (fun k hk => hstep k (Nat.lt_succ_of_lt hk)))
      (hstep n (Nat.lt_succ_self n))

theorem hgrLe_chain_pow (m : ℕ → MeasurableSpace Ω) (hm : ∀ k, m k ≤ m₀) {ρ₀ : ℝ}
    (hρ : 0 ≤ ρ₀) (n : ℕ)
    (hci : ∀ k < n, CondIndepL2 μ (m 0) (m k) (m (k + 1)))
    (hstep : ∀ k < n, HGRLe μ (m k) (m (k + 1)) ρ₀) :
    HGRLe μ (m 0) (m n) (ρ₀ ^ n) := by
  simpa [Finset.prod_const, Finset.card_range] using
    hgrLe_chain μ m hm (fun _ => ρ₀) (fun _ => hρ) n hci hstep

end MeasurableHGR

-- ============================================================================
-- Section 2: Bounded First Milestone — Product Minorization ⇒ HGR ≤ 1 - ε
-- ============================================================================

section ProductMinorization

/-- **Product-of-Marginals Minorization Implies `HGR ≤ 1 - ε` (Product Space Form):**
    For any probability measure `μ` on `α × β` satisfying
    `ENNReal.ofReal ε • (μ.fst.prod μ.snd) ≤ μ` with `0 ≤ ε ≤ 1`,
    for all `L²(μ)` functions `u : α → ℝ` and `v : β → ℝ`:
    `|Cov_μ(u ∘ fst, v ∘ snd)| ≤ (1 - ε) * √Var_μ(u ∘ fst) * √Var_μ(v ∘ snd)`. -/
theorem abs_l2Cov_prod_le_one_sub_of_minorization
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure (α × β)) [IsProbabilityMeasure μ]
    {ε : ℝ} (hε0 : 0 ≤ ε) (_hε1 : ε ≤ 1)
    (hmin : ENNReal.ofReal ε • (μ.fst.prod μ.snd) ≤ μ)
    {u : α → ℝ} {v : β → ℝ}
    (hu_m : Measurable u) (hv_m : Measurable v)
    (hu : MemLp (u ∘ Prod.fst) 2 μ) (hv : MemLp (v ∘ Prod.snd) 2 μ) :
    |l2Cov μ (u ∘ Prod.fst) (v ∘ Prod.snd)| ≤
      (1 - ε) * Real.sqrt (l2Var μ (u ∘ Prod.fst)) * Real.sqrt (l2Var μ (v ∘ Prod.snd)) := by
  set uc : α → ℝ := fun x => u x - l2Mean μ (u ∘ Prod.fst)
  set vc : β → ℝ := fun z => v z - l2Mean μ (v ∘ Prod.snd)
  have huc : MemLp (uc ∘ Prod.fst) 2 μ := memLp_sub_const μ hu _
  have hvc : MemLp (vc ∘ Prod.snd) 2 μ := memLp_sub_const μ hv _
  have huc_m : Measurable uc := hu_m.sub measurable_const
  have hvc_m : Measurable vc := hv_m.sub measurable_const
  have huc_fst : MemLp uc 2 μ.fst :=
    (memLp_map_measure_iff huc_m.aestronglyMeasurable measurable_fst.aemeasurable).mpr huc
  have hvc_snd : MemLp vc 2 μ.snd :=
    (memLp_map_measure_iff hvc_m.aestronglyMeasurable measurable_snd.aemeasurable).mpr hvc
  have huc_mean : ∫ x, uc x ∂μ.fst = 0 := by
    have h1 : ∫ x, uc x ∂μ.fst = ∫ p, uc p.1 ∂μ :=
      integral_map measurable_fst.aemeasurable (huc_fst.aestronglyMeasurable)
    rw [h1]
    have hfi : Integrable (u ∘ Prod.fst) μ := hu.integrable one_le_two
    change ∫ p, ((u ∘ Prod.fst) p - l2Mean μ (u ∘ Prod.fst)) ∂μ = 0
    rw [integral_sub hfi (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  have hvc_mean : ∫ z, vc z ∂μ.snd = 0 := by
    have h1 : ∫ z, vc z ∂μ.snd = ∫ p, vc p.2 ∂μ :=
      integral_map measurable_snd.aemeasurable (hvc_snd.aestronglyMeasurable)
    rw [h1]
    have hgi : Integrable (v ∘ Prod.snd) μ := hv.integrable one_le_two
    change ∫ p, ((v ∘ Prod.snd) p - l2Mean μ (v ∘ Prod.snd)) ∂μ = 0
    rw [integral_sub hgi (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  have huc_sq_eq : ∫ x, uc x ^ 2 ∂μ.fst = l2Var μ (u ∘ Prod.fst) :=
    integral_map measurable_fst.aemeasurable (huc_fst.aestronglyMeasurable.pow 2)
  have hvc_sq_eq : ∫ z, vc z ^ 2 ∂μ.snd = l2Var μ (v ∘ Prod.snd) :=
    integral_map measurable_snd.aemeasurable (hvc_snd.aestronglyMeasurable.pow 2)
  have hprod_int_uc2 : Integrable (fun p : α × β => uc p.1 ^ 2) (μ.fst.prod μ.snd) := by
    have h0 : Integrable (fun x => uc x * uc x) μ.fst := huc_fst.integrable_mul huc_fst
    have h1 : Integrable (fun x => uc x ^ 2) μ.fst := by simpa [sq] using h0
    exact h1.comp_fst μ.snd
  have hprod_int_vc2 : Integrable (fun p : α × β => vc p.2 ^ 2) (μ.fst.prod μ.snd) := by
    have h0 : Integrable (fun z => vc z * vc z) μ.snd := hvc_snd.integrable_mul hvc_snd
    have h1 : Integrable (fun z => vc z ^ 2) μ.snd := by simpa [sq] using h0
    exact h1.comp_snd μ.fst
  have hprod_int_uv : Integrable (fun p : α × β => uc p.1 * vc p.2) (μ.fst.prod μ.snd) :=
    (huc_fst.integrable one_le_two).mul_prod (hvc_snd.integrable one_le_two)
  have hprod_uv_zero : ∫ p : α × β, uc p.1 * vc p.2 ∂(μ.fst.prod μ.snd) = 0 := by
    rw [integral_prod_mul, huc_mean, hvc_mean, mul_zero]
  have hprod_uc2_eq : ∫ p : α × β, uc p.1 ^ 2 ∂(μ.fst.prod μ.snd) = l2Var μ (u ∘ Prod.fst) := by
    rw [integral_prod _ hprod_int_uc2]
    simp [integral_const, probReal_univ, huc_sq_eq]
  have hprod_vc2_eq : ∫ p : α × β, vc p.2 ^ 2 ∂(μ.fst.prod μ.snd) = l2Var μ (v ∘ Prod.snd) := by
    rw [integral_prod _ hprod_int_vc2]
    simp [integral_const, probReal_univ, hvc_sq_eq]
  have hμ_uc2 : Integrable (fun p : α × β => uc p.1 ^ 2) μ := by
    have h0 : Integrable (fun p : α × β => uc p.1 * uc p.1) μ := huc.integrable_mul huc
    simpa [sq] using h0
  have hμ_vc2 : Integrable (fun p : α × β => vc p.2 ^ 2) μ := by
    have h0 : Integrable (fun p : α × β => vc p.2 * vc p.2) μ := hvc.integrable_mul hvc
    simpa [sq] using h0
  have hμ_uv : Integrable (fun p : α × β => uc p.1 * vc p.2) μ := huc.integrable_mul hvc
  -- Key quadratic minorization: for all `s, t : ℝ`,
  -- `2 * s * t * Cov ≤ (1 - ε) * (s² Var(u) + t² Var(v))`.
  have hquad : ∀ s t : ℝ,
      2 * s * t * l2Cov μ (u ∘ Prod.fst) (v ∘ Prod.snd) ≤
        (1 - ε) * (s ^ 2 * l2Var μ (u ∘ Prod.fst) + t ^ 2 * l2Var μ (v ∘ Prod.snd)) := by
    intro s t
    set h : α × β → ℝ := fun p => (s * uc p.1 - t * vc p.2) ^ 2
    have hh_exp : h = fun p =>
        (s ^ 2 * uc p.1 ^ 2 - 2 * s * t * (uc p.1 * vc p.2)) + t ^ 2 * vc p.2 ^ 2 := by
      funext p; dsimp only [h]; ring
    have hμ1 : Integrable (fun p : α × β => s ^ 2 * uc p.1 ^ 2) μ := hμ_uc2.const_mul (s ^ 2)
    have hμ2 : Integrable (fun p : α × β => 2 * s * t * (uc p.1 * vc p.2)) μ :=
      hμ_uv.const_mul (2 * s * t)
    have hμ3 : Integrable (fun p : α × β => t ^ 2 * vc p.2 ^ 2) μ := hμ_vc2.const_mul (t ^ 2)
    have hμ12 : Integrable (fun p : α × β => s ^ 2 * uc p.1 ^ 2 - 2 * s * t * (uc p.1 * vc p.2)) μ :=
      hμ1.sub hμ2
    have hh_int_μ : Integrable h μ := by
      rw [hh_exp]; exact hμ12.add hμ3
    have hmono := integral_mono_measure hmin (Eventually.of_forall fun p => sq_nonneg (s * uc p.1 - t * vc p.2))
      hh_int_μ
    rw [integral_smul_measure, ENNReal.toReal_ofReal hε0, smul_eq_mul] at hmono
    have hp1 : Integrable (fun p : α × β => s ^ 2 * uc p.1 ^ 2) (μ.fst.prod μ.snd) :=
      hprod_int_uc2.const_mul (s ^ 2)
    have hp2 : Integrable (fun p : α × β => 2 * s * t * (uc p.1 * vc p.2)) (μ.fst.prod μ.snd) :=
      hprod_int_uv.const_mul (2 * s * t)
    have hp3 : Integrable (fun p : α × β => t ^ 2 * vc p.2 ^ 2) (μ.fst.prod μ.snd) :=
      hprod_int_vc2.const_mul (t ^ 2)
    have hp12 : Integrable (fun p : α × β => s ^ 2 * uc p.1 ^ 2 - 2 * s * t * (uc p.1 * vc p.2))
        (μ.fst.prod μ.snd) := hp1.sub hp2
    have hLHS : ∫ p, h p ∂(μ.fst.prod μ.snd) =
        s ^ 2 * l2Var μ (u ∘ Prod.fst) + t ^ 2 * l2Var μ (v ∘ Prod.snd) := by
      rw [hh_exp, integral_add hp12 hp3, integral_sub hp1 hp2,
        integral_const_mul, integral_const_mul, integral_const_mul,
        hprod_uc2_eq, hprod_uv_zero, hprod_vc2_eq]
      ring
    have hRHS : ∫ p, h p ∂μ =
        s ^ 2 * l2Var μ (u ∘ Prod.fst) - 2 * s * t * l2Cov μ (u ∘ Prod.fst) (v ∘ Prod.snd) +
          t ^ 2 * l2Var μ (v ∘ Prod.snd) := by
      rw [hh_exp, integral_add hμ12 hμ3, integral_sub hμ1 hμ2,
        integral_const_mul, integral_const_mul, integral_const_mul]
      rfl
    rw [hLHS, hRHS] at hmono
    linarith
  -- Optimize `(s, t) = (±√√(Var v), √√(Var u))` (and handle zero-variance degenerate cases).
  set Vu : ℝ := l2Var μ (u ∘ Prod.fst)
  set Vv : ℝ := l2Var μ (v ∘ Prod.snd)
  set C : ℝ := l2Cov μ (u ∘ Prod.fst) (v ∘ Prod.snd)
  have hVu0 : 0 ≤ Vu := l2Var_nonneg μ _
  have hVv0 : 0 ≤ Vv := l2Var_nonneg μ _
  by_cases hzero : Vu = 0 ∨ Vv = 0
  · have hcs := abs_l2Cov_le_sqrt_mul_sqrt μ hu hv
    rcases hzero with hVu | hVv
    · have hC0 : C = 0 := by
        have : |C| ≤ 0 := by simpa [C, Vu, hVu] using hcs
        exact abs_nonpos_iff.mp this
      simp [C, Vu, hC0, hVu]
    · have hC0 : C = 0 := by
        have : |C| ≤ 0 := by simpa [C, Vv, hVv] using hcs
        exact abs_nonpos_iff.mp this
      simp [C, Vv, hC0, hVv]
  · push Not at hzero
    have hVu_pos : 0 < Vu := lt_of_le_of_ne hVu0 (Ne.symm hzero.1)
    have hVv_pos : 0 < Vv := lt_of_le_of_ne hVv0 (Ne.symm hzero.2)
    set s0 : ℝ := Real.sqrt Vv
    set t0 : ℝ := Real.sqrt Vu
    have hs0_sq : s0 ^ 2 = Vv := Real.sq_sqrt hVv0
    have ht0_sq : t0 ^ 2 = Vu := Real.sq_sqrt hVu0
    have hst_pos : 0 < s0 * t0 :=
      mul_pos (Real.sqrt_pos.mpr hVv_pos) (Real.sqrt_pos.mpr hVu_pos)
    have hsum_eq : s0 ^ 2 * Vu + t0 ^ 2 * Vv =
        2 * (s0 * t0) * (Real.sqrt Vu * Real.sqrt Vv) := by
      rw [hs0_sq, ht0_sq]
      have hmul : (s0 * t0) * (Real.sqrt Vu * Real.sqrt Vv) = Vu * Vv := by
        dsimp only [s0, t0]
        calc (Real.sqrt Vv * Real.sqrt Vu) * (Real.sqrt Vu * Real.sqrt Vv)
            = (Real.sqrt Vu * Real.sqrt Vu) * (Real.sqrt Vv * Real.sqrt Vv) := by ring
          _ = Vu * Vv := by rw [Real.mul_self_sqrt hVu0, Real.mul_self_sqrt hVv0]
      linarith
    have hpos : C ≤ (1 - ε) * Real.sqrt Vu * Real.sqrt Vv := by
      have hq := hquad s0 t0
      change 2 * s0 * t0 * C ≤ (1 - ε) * (s0 ^ 2 * Vu + t0 ^ 2 * Vv) at hq
      rw [hsum_eq] at hq
      nlinarith
    have hneg : -C ≤ (1 - ε) * Real.sqrt Vu * Real.sqrt Vv := by
      have hq := hquad (-s0) t0
      change 2 * (-s0) * t0 * C ≤ (1 - ε) * ((-s0) ^ 2 * Vu + t0 ^ 2 * Vv) at hq
      have hsq : (-s0) ^ 2 = s0 ^ 2 := neg_sq s0
      rw [hsq, hsum_eq] at hq
      nlinarith
    exact abs_le.mpr ⟨by linarith, hpos⟩

/-- Elementary factorization lemma: any real-valued function measurable with respect to
    `MeasurableSpace.comap π inferInstance` for a surjective map `π : Ω → α` factors as `u ∘ π`
    for a measurable `u : α → ℝ`. -/
lemma exists_measurable_comp_of_comap {Ω α : Type*} [MeasurableSpace α]
    {π : Ω → α} (hπ : Function.Surjective π) {f : Ω → ℝ}
    (hf : Measurable[MeasurableSpace.comap π inferInstance] f) :
    ∃ u : α → ℝ, Measurable u ∧ f = u ∘ π := by
  choose s hs using hπ
  refine ⟨f ∘ s, ?_, ?_⟩
  · intro B hB
    rcases hf hB with ⟨A, hA, hpre⟩
    have heq : (f ∘ s) ⁻¹' B = A := by
      ext x
      change s x ∈ f ⁻¹' B ↔ x ∈ A
      rw [← hpre]
      simp [hs x]
    rw [heq]
    exact hA
  · funext ω
    have hsing : MeasurableSet ({f ω} : Set ℝ) := measurableSet_singleton (f ω)
    rcases hf hsing with ⟨A, _, hpre⟩
    have hω : π ω ∈ A := by
      have : ω ∈ π ⁻¹' A := by rw [hpre]; exact Set.mem_singleton (f ω)
      exact this
    have hsω : s (π ω) ∈ f ⁻¹' {f ω} := by
      rw [← hpre]
      change π (s (π ω)) ∈ A
      rw [hs (π ω)]
      exact hω
    exact (Set.mem_singleton_iff.mp hsω).symm

/-- **Bounded milestone (product space form):** on any product probability space `(α × β, μ)`,
    product-of-marginals minorization `ε • (μ.fst ⊗ μ.snd) ≤ μ` (`0 ≤ ε ≤ 1`) implies
    `HGRLe μ (comap Prod.fst) (comap Prod.snd) (1 - ε)`. -/
theorem hgrLe_prod_one_sub_of_minorization
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure (α × β)) [IsProbabilityMeasure μ]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hmin : ENNReal.ofReal ε • (μ.fst.prod μ.snd) ≤ μ) :
    HGRLe μ (MeasurableSpace.comap Prod.fst inferInstance)
      (MeasurableSpace.comap Prod.snd inferInstance) (1 - ε) := by
  have hne : Nonempty (α × β) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : μ Set.univ = 0 := by simp [Set.eq_empty_of_isEmpty (Set.univ : Set (α × β))]
    have h1 : μ Set.univ = 1 := measure_univ
    exact zero_ne_one (h0.symm.trans h1)
  rcases hne with ⟨⟨x0, z0⟩⟩
  have hfst_surj : Function.Surjective (Prod.fst : α × β → α) := fun x => ⟨(x, z0), rfl⟩
  have hsnd_surj : Function.Surjective (Prod.snd : α × β → β) := fun z => ⟨(x0, z), rfl⟩
  intro f g hf hg hfm hgm
  rcases exists_measurable_comp_of_comap hfst_surj hfm.measurable with ⟨u, hu_m, rfl⟩
  rcases exists_measurable_comp_of_comap hsnd_surj hgm.measurable with ⟨v, hv_m, rfl⟩
  exact abs_l2Cov_prod_le_one_sub_of_minorization μ hε0 hε1 hmin hu_m hv_m hf hg

/-- **Bounded milestone (general probability-space pullback form):** for any measurable
    observables `X : Ω → α`, `Z : Ω → β` on any probability space `(Ω, m₀, μ)` (in particular any
    pinned law), if the joint law `(X, Z)_* μ` is minorized by `ε • (X_* μ ⊗ Z_* μ)` with
    `0 ≤ ε ≤ 1`, then `|l2Cov μ (u ∘ X) (v ∘ Z)| ≤ (1 - ε) * √(l2Var μ (u ∘ X)) * √(l2Var μ (v ∘ Z))`
    for all measurable `u : α → ℝ`, `v : β → ℝ` in `L²(μ)`. -/
theorem abs_l2Cov_comp_le_one_sub_of_prod_minorization
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → α} {Z : Ω → β} (hX : Measurable X) (hZ : Measurable Z)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hmin : ENNReal.ofReal ε • ((μ.map X).prod (μ.map Z)) ≤ μ.map (fun ω => (X ω, Z ω)))
    {u : α → ℝ} {v : β → ℝ} (hu_m : Measurable u) (hv_m : Measurable v)
    (hu : MemLp (u ∘ X) 2 μ) (hv : MemLp (v ∘ Z) 2 μ) :
    |l2Cov μ (u ∘ X) (v ∘ Z)| ≤
      (1 - ε) * Real.sqrt (l2Var μ (u ∘ X)) * Real.sqrt (l2Var μ (v ∘ Z)) := by
  let XZ : Ω → α × β := fun ω => (X ω, Z ω)
  have hXZ : Measurable XZ := hX.prodMk hZ
  let ν : Measure (α × β) := μ.map XZ
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hXZ.aemeasurable
  have hν_fst : ν.fst = μ.map X := by
    change (μ.map XZ).map Prod.fst = μ.map X
    rw [Measure.map_map measurable_fst hXZ]
    rfl
  have hν_snd : ν.snd = μ.map Z := by
    change (μ.map XZ).map Prod.snd = μ.map Z
    rw [Measure.map_map measurable_snd hXZ]
    rfl
  have hmin' : ENNReal.ofReal ε • (ν.fst.prod ν.snd) ≤ ν := by
    rwa [hν_fst, hν_snd]
  have hu_ν : MemLp (u ∘ Prod.fst) 2 ν :=
    (memLp_map_measure_iff (hu_m.comp measurable_fst).aestronglyMeasurable hXZ.aemeasurable).mpr hu
  have hv_ν : MemLp (v ∘ Prod.snd) 2 ν :=
    (memLp_map_measure_iff (hv_m.comp measurable_snd).aestronglyMeasurable hXZ.aemeasurable).mpr hv
  have hmean_u : l2Mean ν (u ∘ Prod.fst) = l2Mean μ (u ∘ X) :=
    integral_map hXZ.aemeasurable (hu_m.comp measurable_fst).aestronglyMeasurable
  have hmean_v : l2Mean ν (v ∘ Prod.snd) = l2Mean μ (v ∘ Z) :=
    integral_map hXZ.aemeasurable (hv_m.comp measurable_snd).aestronglyMeasurable
  have hvar_u : l2Var ν (u ∘ Prod.fst) = l2Var μ (u ∘ X) := by
    unfold l2Var
    rw [hmean_u]
    exact integral_map hXZ.aemeasurable
      (((hu_m.comp measurable_fst).sub measurable_const).pow_const 2).aestronglyMeasurable
  have hvar_v : l2Var ν (v ∘ Prod.snd) = l2Var μ (v ∘ Z) := by
    unfold l2Var
    rw [hmean_v]
    exact integral_map hXZ.aemeasurable
      (((hv_m.comp measurable_snd).sub measurable_const).pow_const 2).aestronglyMeasurable
  have hcov : l2Cov ν (u ∘ Prod.fst) (v ∘ Prod.snd) = l2Cov μ (u ∘ X) (v ∘ Z) := by
    unfold l2Cov
    rw [hmean_u, hmean_v]
    exact integral_map hXZ.aemeasurable
      (((hu_m.comp measurable_fst).sub measurable_const).mul
        ((hv_m.comp measurable_snd).sub measurable_const)).aestronglyMeasurable
  have hres := abs_l2Cov_prod_le_one_sub_of_minorization ν hε0 hε1 hmin' hu_m hv_m hu_ν hv_ν
  rwa [hcov, hvar_u, hvar_v] at hres

end ProductMinorization

-- ============================================================================
-- Section 3: Exact Pinned Central-Slice Wilson Separator & Fubini CondIndepL2
-- ============================================================================

section PinnedCentralSliceSeparator

/-- The exact unnormalized central-slice Boltzmann weight on `SpatialConfig S` when both
    neighboring time slices `(U_prev, U_next)` are pinned:
    `W(U₀) = exp(β S_spatial(U₀) + β K_kin(U_prev, U₀) + β K_kin(U₀, U_next))`. -/
def pinnedCentralSliceWeight (S : SpatialSlice) (β : ℝ)
    (U_prev U_next U0 : SpatialConfig S) : ℝ :=
  Real.exp (β * spatialWilsonAction S U0 +
    β * interSliceKinetic S U_prev U0 +
    β * interSliceKinetic S U0 U_next)

lemma pinnedCentralSliceWeight_pos (S : SpatialSlice) (β : ℝ)
    (U_prev U_next U0 : SpatialConfig S) :
    0 < pinnedCentralSliceWeight S β U_prev U_next U0 :=
  Real.exp_pos _

/-- Exact three-slice transfer-kernel factorization:
    `K(U_prev, U₀) * K(U₀, U_next)` equals a `(U_prev, U_next)`-only prefactor times
    `pinnedCentralSliceWeight S β U_prev U_next U₀`.
    In the stationary three-slice law `ψ₀(U_prev) K(U_prev, U₀) K(U₀, U_next) ψ₀(U_next)`,
    the nonlocal principal eigenfunction `ψ₀(U₀)` does not appear at all (equivalently, it
    cancels identically in the two-step Doob kernel). -/
theorem wilsonTransferKernel_mul_wilsonTransferKernel
    (S : SpatialSlice) (β : ℝ) (U_prev U0 U_next : SpatialConfig S) :
    wilsonTransferKernel S β U_prev U0 * wilsonTransferKernel S β U0 U_next =
      Real.exp ((β / 2) * spatialWilsonAction S U_prev +
        (β / 2) * spatialWilsonAction S U_next) *
        pinnedCentralSliceWeight S β U_prev U_next U0 := by
  unfold wilsonTransferKernel pinnedCentralSliceWeight
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- A plaquette `p` hits an edge subset `A : Finset S.Edge` if at least one of its four
    boundary edges `p0, p1, p2, p3` belongs to `A`. -/
def PlaqHits (S : SpatialSlice) (A : Finset S.Edge) (p : S.Plaq) : Prop :=
  S.p0 p ∈ A ∨ S.p1 p ∈ A ∨ S.p2 p ∈ A ∨ S.p3 p ∈ A

instance instDecidablePlaqHits (S : SpatialSlice) (A : Finset S.Edge) (p : S.Plaq) :
    Decidable (PlaqHits S A p) := by
  unfold PlaqHits; infer_instance

/-- Exact geometric separator condition on a spatial slice `S`: no spatial plaquette straddles
    both `P` and `R` (so every plaquette hitting `P` avoids `R`, and vice versa). -/
def NoStraddlingPlaq (S : SpatialSlice) (P R : Finset S.Edge) : Prop :=
  ∀ p : S.Plaq, ¬ (PlaqHits S P p ∧ PlaqHits S R p)

/-- Patch active-block link variables `(x, y, z)` on disjoint edge sets `P, Q, R` into a
    full spatial configuration with pinned spatial exterior `U_ext` on `(P ∪ Q ∪ R)ᶜ`. -/
def patchEdges (S : SpatialSlice) (P Q R : Finset S.Edge)
    (U_ext : SpatialConfig S)
    (x : P → SU2Mat) (y : Q → SU2Mat) (z : R → SU2Mat) : SpatialConfig S :=
  fun e =>
    if hP : e ∈ P then x ⟨e, hP⟩
    else if hQ : e ∈ Q then y ⟨e, hQ⟩
    else if hR : e ∈ R then z ⟨e, hR⟩
    else U_ext e

lemma patchEdges_eq_of_not_mem_R {S : SpatialSlice} {P Q R : Finset S.Edge}
    (U_ext : SpatialConfig S) (x : P → SU2Mat) (y : Q → SU2Mat) (z z' : R → SU2Mat)
    {e : S.Edge} (heR : e ∉ R) :
    patchEdges S P Q R U_ext x y z e = patchEdges S P Q R U_ext x y z' e := by
  unfold patchEdges
  by_cases hP : e ∈ P
  · simp only [dif_pos hP]
  · simp only [dif_neg hP]
    by_cases hQ : e ∈ Q
    · simp only [dif_pos hQ]
    · simp only [dif_neg hQ, dif_neg heR]

lemma patchEdges_eq_of_not_mem_P {S : SpatialSlice} {P Q R : Finset S.Edge}
    (U_ext : SpatialConfig S) (x x' : P → SU2Mat) (y : Q → SU2Mat) (z : R → SU2Mat)
    {e : S.Edge} (heP : e ∉ P) :
    patchEdges S P Q R U_ext x y z e = patchEdges S P Q R U_ext x' y z e := by
  unfold patchEdges
  simp only [dif_neg heP]

lemma plaqHolonomy_patchEdges_indep_R {S : SpatialSlice} {P Q R : Finset S.Edge}
    (U_ext : SpatialConfig S) (x : P → SU2Mat) (y : Q → SU2Mat) (z z' : R → SU2Mat)
    {p : S.Plaq} (hpR : ¬ PlaqHits S R p) :
    plaqHolonomy S (patchEdges S P Q R U_ext x y z) p =
      plaqHolonomy S (patchEdges S P Q R U_ext x y z') p := by
  unfold PlaqHits at hpR
  push Not at hpR
  rcases hpR with ⟨h0, h1, h2, h3⟩
  unfold plaqHolonomy
  rw [patchEdges_eq_of_not_mem_R U_ext x y z z' h0,
    patchEdges_eq_of_not_mem_R U_ext x y z z' h1,
    patchEdges_eq_of_not_mem_R U_ext x y z z' h2,
    patchEdges_eq_of_not_mem_R U_ext x y z z' h3]

lemma plaqHolonomy_patchEdges_indep_P {S : SpatialSlice} {P Q R : Finset S.Edge}
    (U_ext : SpatialConfig S) (x x' : P → SU2Mat) (y : Q → SU2Mat) (z : R → SU2Mat)
    {p : S.Plaq} (hpP : ¬ PlaqHits S P p) :
    plaqHolonomy S (patchEdges S P Q R U_ext x y z) p =
      plaqHolonomy S (patchEdges S P Q R U_ext x' y z) p := by
  unfold PlaqHits at hpP
  push Not at hpP
  rcases hpP with ⟨h0, h1, h2, h3⟩
  unfold plaqHolonomy
  rw [patchEdges_eq_of_not_mem_P U_ext x x' y z h0,
    patchEdges_eq_of_not_mem_P U_ext x x' y z h1,
    patchEdges_eq_of_not_mem_P U_ext x x' y z h2,
    patchEdges_eq_of_not_mem_P U_ext x x' y z h3]

/-- The `(P, Q)`-factor of the pinned central-slice Boltzmann weight (absorbing all spatial
    plaquettes hitting `P` and all temporal links on `P`). -/
def pinnedSliceFactorPQ (S : SpatialSlice) (β : ℝ) (P Q R : Finset S.Edge)
    (U_prev U_next U_ext : SpatialConfig S)
    (x : P → SU2Mat) (y : Q → SU2Mat) : ℝ :=
  Real.exp (
    β * (∑ p ∈ Finset.univ.filter (fun p => PlaqHits S P p),
          halfReTr (plaqHolonomy S (patchEdges S P Q R U_ext x y (fun _ => 1)) p)) +
    β * (∑ e ∈ P, halfReTr (U_prev e * (patchEdges S P Q R U_ext x y (fun _ => 1) e)⁻¹)) +
    β * (∑ e ∈ P, halfReTr (patchEdges S P Q R U_ext x y (fun _ => 1) e * (U_next e)⁻¹)))

/-- The `(Q, R)`-factor of the pinned central-slice Boltzmann weight (absorbing all spatial
    plaquettes avoiding `P` and all temporal links outside `P`). -/
def pinnedSliceFactorQR (S : SpatialSlice) (β : ℝ) (P Q R : Finset S.Edge)
    (U_prev U_next U_ext : SpatialConfig S)
    (y : Q → SU2Mat) (z : R → SU2Mat) : ℝ :=
  Real.exp (
    β * (∑ p ∈ Finset.univ.filter (fun p => ¬ PlaqHits S P p),
          halfReTr (plaqHolonomy S (patchEdges S P Q R U_ext (fun _ => 1) y z) p)) +
    β * (∑ e ∈ Pᶜ, halfReTr (U_prev e * (patchEdges S P Q R U_ext (fun _ => 1) y z e)⁻¹)) +
    β * (∑ e ∈ Pᶜ, halfReTr (patchEdges S P Q R U_ext (fun _ => 1) y z e * (U_next e)⁻¹)))

lemma pinnedSliceFactorPQ_pos (S : SpatialSlice) (β : ℝ) (P Q R : Finset S.Edge)
    (U_prev U_next U_ext : SpatialConfig S) (x : P → SU2Mat) (y : Q → SU2Mat) :
    0 < pinnedSliceFactorPQ S β P Q R U_prev U_next U_ext x y :=
  Real.exp_pos _

lemma pinnedSliceFactorQR_pos (S : SpatialSlice) (β : ℝ) (P Q R : Finset S.Edge)
    (U_prev U_next U_ext : SpatialConfig S) (y : Q → SU2Mat) (z : R → SU2Mat) :
    0 < pinnedSliceFactorQR S β P Q R U_prev U_next U_ext y z :=
  Real.exp_pos _

/-- **Exact pinned central-slice weight factorization:** on any spatial slice `S` (in particular
    `spatialTorus3D L`) with neighboring time slices `(U_prev, U_next)` and spatial exterior
    `U_ext` pinned, if no spatial plaquette straddles `P` and `R` (`NoStraddlingPlaq S P R`),
    then the exact central-slice Wilson weight factors identically as `F(x, y) * G(y, z)`. -/
theorem pinnedCentralSliceWeight_factorizes
    (S : SpatialSlice) (β : ℝ) (P Q R : Finset S.Edge)
    (hsep : NoStraddlingPlaq S P R)
    (U_prev U_next U_ext : SpatialConfig S)
    (x : P → SU2Mat) (y : Q → SU2Mat) (z : R → SU2Mat) :
    pinnedCentralSliceWeight S β U_prev U_next (patchEdges S P Q R U_ext x y z) =
      pinnedSliceFactorPQ S β P Q R U_prev U_next U_ext x y *
        pinnedSliceFactorQR S β P Q R U_prev U_next U_ext y z := by
  unfold pinnedCentralSliceWeight pinnedSliceFactorPQ pinnedSliceFactorQR
  rw [← Real.exp_add]
  congr 1
  have hact : spatialWilsonAction S (patchEdges S P Q R U_ext x y z) =
      (∑ p ∈ Finset.univ.filter (fun p => PlaqHits S P p),
        halfReTr (plaqHolonomy S (patchEdges S P Q R U_ext x y (fun _ => 1)) p)) +
      (∑ p ∈ Finset.univ.filter (fun p => ¬ PlaqHits S P p),
        halfReTr (plaqHolonomy S (patchEdges S P Q R U_ext (fun _ => 1) y z) p)) := by
    unfold spatialWilsonAction
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => PlaqHits S P p)]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hpP : PlaqHits S P p := (Finset.mem_filter.mp hp).2
      have hpR : ¬ PlaqHits S R p := fun hR => hsep p ⟨hpP, hR⟩
      rw [plaqHolonomy_patchEdges_indep_R U_ext x y z (fun _ => 1) hpR]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hpP : ¬ PlaqHits S P p := (Finset.mem_filter.mp hp).2
      rw [plaqHolonomy_patchEdges_indep_P U_ext x (fun _ => 1) y z hpP]
  have hkin1 : interSliceKinetic S U_prev (patchEdges S P Q R U_ext x y z) =
      (∑ e ∈ P, halfReTr (U_prev e * (patchEdges S P Q R U_ext x y (fun _ => 1) e)⁻¹)) +
      (∑ e ∈ Pᶜ, halfReTr (U_prev e * (patchEdges S P Q R U_ext (fun _ => 1) y z e)⁻¹)) := by
    unfold interSliceKinetic
    rw [← Finset.sum_add_sum_compl P]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun e he => ?_
      have hp : patchEdges S P Q R U_ext x y z e =
          patchEdges S P Q R U_ext x y (fun _ => 1) e := by
        unfold patchEdges; rw [dif_pos he, dif_pos he]
      rw [hp]
    · refine Finset.sum_congr rfl fun e he => ?_
      have heP : e ∉ P := Finset.mem_compl.mp he
      rw [patchEdges_eq_of_not_mem_P U_ext x (fun _ => 1) y z heP]
  have hkin2 : interSliceKinetic S (patchEdges S P Q R U_ext x y z) U_next =
      (∑ e ∈ P, halfReTr (patchEdges S P Q R U_ext x y (fun _ => 1) e * (U_next e)⁻¹)) +
      (∑ e ∈ Pᶜ, halfReTr (patchEdges S P Q R U_ext (fun _ => 1) y z e * (U_next e)⁻¹)) := by
    unfold interSliceKinetic
    rw [← Finset.sum_add_sum_compl P]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun e he => ?_
      have hp : patchEdges S P Q R U_ext x y z e =
          patchEdges S P Q R U_ext x y (fun _ => 1) e := by
        unfold patchEdges; rw [dif_pos he, dif_pos he]
      rw [hp]
    · refine Finset.sum_congr rfl fun e he => ?_
      have heP : e ∉ P := Finset.mem_compl.mp he
      rw [patchEdges_eq_of_not_mem_P U_ext x (fun _ => 1) y z heP]
  rw [hact, hkin1, hkin2]
  ring

/-- **Fubini conditional independence from factored Gibbs weight:** on any product probability
    space `(α × β × γ, μ_P ⊗ (μ_Q ⊗ μ_R))`, if `ν` is a probability measure with density
    `p ↦ F(p.1, p.2.1) * G(p.2.1, p.2.2) / Z` (`F ≥ 0, G ≥ 0, Z > 0`, `F, G` measurable and
    product-integrable), then the `α`-coordinate and `γ`-coordinate are conditionally independent
    given the `β`-coordinate in `L²(ν)` (`CondIndepL2 ν mP mQ mR`). -/
theorem condIndepL2_of_prod_weight_factorization
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μP : Measure α) (μQ : Measure β) (μR : Measure γ)
    [IsProbabilityMeasure μP] [IsProbabilityMeasure μQ] [IsProbabilityMeasure μR]
    {F : α → β → ℝ} {G : β → γ → ℝ} {Z : ℝ}
    (hF_m : Measurable (Function.uncurry F)) (hG_m : Measurable (Function.uncurry G))
    (hF_nn : ∀ x y, 0 ≤ F x y) (hG_nn : ∀ y z, 0 ≤ G y z)
    (hZ_pos : 0 < Z)
    (hW_int : Integrable (fun p : α × β × γ => F p.1 p.2.1 * G p.2.1 p.2.2)
      (μP.prod (μQ.prod μR)))
    (hZ_eq : ∫ p : α × β × γ, F p.1 p.2.1 * G p.2.1 p.2.2 ∂(μP.prod (μQ.prod μR)) = Z) :
    CondIndepL2
      ((μP.prod (μQ.prod μR)).withDensity
        (fun p => ENNReal.ofReal (F p.1 p.2.1 * G p.2.1 p.2.2 / Z)))
      (MeasurableSpace.comap (fun p : α × β × γ => p.1) inferInstance)
      (MeasurableSpace.comap (fun p : α × β × γ => p.2.1) inferInstance)
      (MeasurableSpace.comap (fun p : α × β × γ => p.2.2) inferInstance) := by
  set μProd : Measure (α × β × γ) := μP.prod (μQ.prod μR)
  set ν : Measure (α × β × γ) :=
    μProd.withDensity (fun p => ENNReal.ofReal (F p.1 p.2.1 * G p.2.1 p.2.2 / Z))
  haveI : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hnn : 0 ≤ᵐ[μProd] fun p : α × β × γ => F p.1 p.2.1 * G p.2.1 p.2.2 / Z :=
      Eventually.of_forall fun p => div_nonneg (mul_nonneg (hF_nn _ _) (hG_nn _ _)) hZ_pos.le
    rw [← ofReal_integral_eq_lintegral_ofReal (hW_int.div_const Z) hnn,
      integral_div, hZ_eq, div_self hZ_pos.ne', ENNReal.ofReal_one]
  have hmQ_le : MeasurableSpace.comap (fun p : α × β × γ => p.2.1) (inferInstance : MeasurableSpace β) ≤
      (inferInstance : MeasurableSpace (α × β × γ)) := by
    show MeasurableSpace.comap (Prod.fst ∘ Prod.snd) _ ≤ _
    exact (measurable_fst.comp measurable_snd).comap_le
  -- Nonemptiness of `α`, `β`, `γ` from `IsProbabilityMeasure`.
  have hne_P : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact zero_ne_one ((by simp [Set.eq_empty_of_isEmpty (Set.univ : Set α)] : μP Set.univ = 0).symm.trans measure_univ)
  have hne_Q : Nonempty β := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact zero_ne_one ((by simp [Set.eq_empty_of_isEmpty (Set.univ : Set β)] : μQ Set.univ = 0).symm.trans measure_univ)
  have hne_R : Nonempty γ := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact zero_ne_one ((by simp [Set.eq_empty_of_isEmpty (Set.univ : Set γ)] : μR Set.univ = 0).symm.trans measure_univ)
  rcases hne_P with ⟨x0⟩
  rcases hne_Q with ⟨y0⟩
  rcases hne_R with ⟨z0⟩
  have hP_surj : Function.Surjective (fun p : α × β × γ => p.1) := fun x => ⟨(x, y0, z0), rfl⟩
  have hR_surj : Function.Surjective (fun p : α × β × γ => p.2.2) := fun z => ⟨(x0, y0, z), rfl⟩
  -- Density `w(p) = F(x, y) * G(y, z) / Z`.
  let w : α × β × γ → ℝ := fun p => F p.1 p.2.1 * G p.2.1 p.2.2 / Z
  have hw_m : Measurable w := by
    have hF' : Measurable (fun p : α × β × γ => F p.1 p.2.1) :=
      hF_m.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hG' : Measurable (fun p : α × β × γ => G p.2.1 p.2.2) :=
      hG_m.comp measurable_snd
    exact (hF'.mul hG').div_const Z
  have hw_nn : ∀ p, 0 ≤ w p := fun p => div_nonneg (mul_nonneg (hF_nn _ _) (hG_nn _ _)) hZ_pos.le
  have hw_int : Integrable w μProd := hW_int.div_const Z
  -- Now prove `CondIndepL2 ν mP mQ mR`.
  intro f hR_fn hf hhR hfm hhRm
  rcases exists_measurable_comp_of_comap hP_surj hfm.measurable with ⟨u, hu_m, rfl⟩
  rcases exists_measurable_comp_of_comap hR_surj hhRm.measurable with ⟨v, hv_m, rfl⟩
  have hf_int : Integrable (u ∘ fun p : α × β × γ => p.1) ν := hf.integrable one_le_two
  -- Explicit `mQ`-measurable candidate `g(y) := (∫ x, u x * F x y ∂μP) / (∫ x, F x y ∂μP)`.
  let num : β → ℝ := fun y => ∫ x, u x * F x y ∂μP
  let den : β → ℝ := fun y => ∫ x, F x y ∂μP
  let g : β → ℝ := fun y => num y / den y
  have hnum_m : Measurable num := by
    have h1 : Measurable (fun q : β × α => u q.2 * F q.2 q.1) :=
      (hu_m.comp measurable_snd).mul (hF_m.comp measurable_swap)
    exact h1.stronglyMeasurable.integral_prod_right.measurable
  have hden_m : Measurable den := by
    have h1 : Measurable (fun q : β × α => F q.2 q.1) := hF_m.comp measurable_swap
    exact h1.stronglyMeasurable.integral_prod_right.measurable
  have hg_m : Measurable g := hnum_m.div hden_m
  let gLift : α × β × γ → ℝ := fun p => g p.2.1
  have hgLift_mQ : StronglyMeasurable[MeasurableSpace.comap (fun p : α × β × γ => p.2.1) inferInstance] gLift :=
    (hg_m.comp (comap_measurable (fun p : α × β × γ => p.2.1))).stronglyMeasurable
  -- Integrability of `w * u` on `μProd` from `hf_int`.
  have hwu_int : Integrable (fun p : α × β × γ => w p * u p.1) μProd := by
    have h1 := (integrable_withDensity_iff_integrable_smul₀ hw_m.real_toNNReal.aemeasurable).mp hf_int
    refine h1.congr (Eventually.of_forall fun p => ?_)
    simp [NNReal.smul_def, Real.coe_toNNReal _ (hw_nn p), smul_eq_mul]
  -- Fubini slice properties on `(μQ.prod μR)`.
  have hwu_fub := (integrable_prod_iff' hwu_int.aestronglyMeasurable).mp hwu_int
  have hw_fub := (integrable_prod_iff' hw_int.aestronglyMeasurable).mp hw_int
  -- For a.e. `q = (y, z)`:
  -- (a) `x ↦ w (x, q) * g q.1` is `μP`-integrable,
  -- (b) `∫ x, ‖w (x, q) * g q.1‖ ∂μP ≤ ∫ x, ‖w (x, q) * u x‖ ∂μP`,
  -- (c) `∫ x, w (x, q) * g q.1 ∂μP = ∫ x, w (x, q) * u x ∂μP`.
  have hae_slice : ∀ᵐ q : β × γ ∂(μQ.prod μR),
      Integrable (fun x => w (x, q) * g q.1) μP ∧
      (∫ x, ‖w (x, q) * g q.1‖ ∂μP ≤ ∫ x, ‖w (x, q) * u x‖ ∂μP) ∧
      (∫ x, w (x, q) * g q.1 ∂μP = ∫ x, w (x, q) * u x ∂μP) := by
    filter_upwards [hwu_fub.1, hw_fub.1] with q hwu_q hw_q
    rcases q with ⟨y, z⟩
    have hwg_q : Integrable (fun x => w (x, y, z) * g y) μP := hw_q.mul_const (g y)
    refine ⟨hwg_q, ?_, ?_⟩
    · by_cases hG0 : G y z = 0
      · have hz1 : (fun x => ‖w (x, y, z) * g y‖) = fun _ => 0 := by
          funext x; simp [w, hG0]
        have hz2 : (fun x => ‖w (x, y, z) * u x‖) = fun _ => 0 := by
          funext x; simp [w, hG0]
        rw [hz1, hz2]
      · have hGpos : 0 < G y z := lt_of_le_of_ne (hG_nn y z) (Ne.symm hG0)
        have hF_q : Integrable (fun x => F x y) μP := by
          have h1 : (fun x => F x y) = fun x => (Z / G y z) * w (x, y, z) := by
            funext x; dsimp only [w]; field_simp [hZ_pos.ne', hGpos.ne']
          rw [h1]; exact hw_q.const_mul _
        have hden_nn : 0 ≤ den y := integral_nonneg fun x => hF_nn x y
        by_cases hden0 : den y = 0
        · have hg0 : g y = 0 := by simp [g, hden0]
          have hz1 : (fun x => ‖w (x, y, z) * g y‖) = fun _ => 0 := by
            funext x; simp [hg0]
          rw [hz1, integral_zero]
          exact integral_nonneg fun _ => norm_nonneg _
        · have hden_pos : 0 < den y := lt_of_le_of_ne hden_nn (Ne.symm hden0)
          have hLHS : ∫ x, ‖w (x, y, z) * g y‖ ∂μP = (G y z / Z) * |num y| := by
            have heq : (fun x => ‖w (x, y, z) * g y‖) =
                fun x => (G y z / Z * |g y|) * F x y := by
              funext x
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn (x, y, z))]
              dsimp only [w]; ring
            rw [heq, integral_const_mul]
            change (G y z / Z * |num y / den y|) * den y = (G y z / Z) * |num y|
            rw [abs_div, abs_of_pos hden_pos]
            field_simp [hden_pos.ne']
          have hRHS : ∫ x, ‖w (x, y, z) * u x‖ ∂μP =
              (G y z / Z) * ∫ x, |u x * F x y| ∂μP := by
            have heq : (fun x => ‖w (x, y, z) * u x‖) =
                fun x => (G y z / Z) * |u x * F x y| := by
              funext x
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn (x, y, z)),
                abs_mul, abs_of_nonneg (hF_nn x y)]
              dsimp only [w]; ring
            rw [heq, integral_const_mul]
          rw [hLHS, hRHS]
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hGpos.le hZ_pos.le)
          have hnorm := norm_integral_le_integral_norm (fun x => u x * F x y) (μ := μP)
          simpa [num, Real.norm_eq_abs] using hnorm
    · by_cases hG0 : G y z = 0
      · have hz1 : (fun x => w (x, y, z) * g y) = fun _ => 0 := by
          funext x; simp [w, hG0]
        have hz2 : (fun x => w (x, y, z) * u x) = fun _ => 0 := by
          funext x; simp [w, hG0]
        rw [hz1, hz2]
      · have hGpos : 0 < G y z := lt_of_le_of_ne (hG_nn y z) (Ne.symm hG0)
        have hF_q : Integrable (fun x => F x y) μP := by
          have h1 : (fun x => F x y) = fun x => (Z / G y z) * w (x, y, z) := by
            funext x; dsimp only [w]; field_simp [hZ_pos.ne', hGpos.ne']
          rw [h1]; exact hw_q.const_mul _
        have hden_nn : 0 ≤ den y := integral_nonneg fun x => hF_nn x y
        by_cases hden0 : den y = 0
        · have hF_ae0 : (fun x => F x y) =ᵐ[μP] 0 :=
            (integral_eq_zero_iff_of_nonneg (fun x => hF_nn x y) hF_q).mp hden0
          have hg0 : g y = 0 := by simp [g, hden0]
          have h1 : (fun x => w (x, y, z) * g y) = fun _ => 0 := by
            funext x; simp [hg0]
          have h2 : (fun x => w (x, y, z) * u x) =ᵐ[μP] fun _ => 0 := by
            filter_upwards [hF_ae0] with x hx
            simp [w, hx]
          rw [h1, integral_zero, integral_congr_ae h2, integral_zero]
        · have hden_pos : 0 < den y := lt_of_le_of_ne hden_nn (Ne.symm hden0)
          have hL : (fun x => w (x, y, z) * g y) = fun x => (G y z / Z * g y) * F x y := by
            funext x; dsimp only [w]; ring
          have hR : (fun x => w (x, y, z) * u x) = fun x => (G y z / Z) * (u x * F x y) := by
            funext x; dsimp only [w]; ring
          rw [hL, hR, integral_const_mul, integral_const_mul]
          change (G y z / Z * (num y / den y)) * den y = (G y z / Z) * num y
          field_simp [hden_pos.ne']
  -- Conclude `w * gLift` is `μProd`-integrable via `integrable_prod_iff'`.
  have hwg_int : Integrable (fun p : α × β × γ => w p * gLift p) μProd := by
    have hmeas : AEStronglyMeasurable (fun p : α × β × γ => w p * gLift p) μProd :=
      (hw_m.mul (hg_m.comp (measurable_fst.comp measurable_snd))).aestronglyMeasurable
    refine (integrable_prod_iff' hmeas).mpr ⟨hae_slice.mono fun _ h => h.1, ?_⟩
    refine hwu_fub.2.mono' ?_ ?_
    · exact (hw_m.mul (hg_m.comp (measurable_fst.comp measurable_snd))).norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable
    · filter_upwards [hae_slice] with q hq
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hq.2.1
  have hgLift_int_ν : Integrable gLift ν := by
    refine (integrable_withDensity_iff_integrable_smul₀ hw_m.real_toNNReal.aemeasurable).mpr ?_
    refine hwg_int.congr (Eventually.of_forall fun p => ?_)
    simp [NNReal.smul_def, Real.coe_toNNReal _ (hw_nn p), smul_eq_mul]
  -- Prove `gLift =ᵐ[ν] ν[u ∘ Prod.fst | mQ]` via `ae_eq_condExp_of_forall_setIntegral_eq`.
  have hgLift_eq_ce : gLift =ᵐ[ν]
      ν[u ∘ fun p : α × β × γ => p.1 | MeasurableSpace.comap (fun p : α × β × γ => p.2.1) inferInstance] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hmQ_le hf_int
      (fun s _ _ => hgLift_int_ν.integrableOn) ?_ hgLift_mQ.aestronglyMeasurable
    intro s hs _
    have hs_all : MeasurableSet s := hmQ_le s hs
    rcases hs with ⟨B, hB, rfl⟩
    let t : Set (β × γ) := Prod.fst ⁻¹' B
    have ht : MeasurableSet t := measurable_fst hB
    have hs_eq : (fun p : α × β × γ => p.2.1) ⁻¹' B = Prod.snd ⁻¹' t := rfl
    have hν_eq : ν = μProd.withDensity (fun p => ((w p).toNNReal : ENNReal)) := rfl
    rw [hν_eq, setIntegral_withDensity_eq_setIntegral_smul hw_m.real_toNNReal _ hs_all,
      setIntegral_withDensity_eq_setIntegral_smul hw_m.real_toNNReal _ hs_all]
    have hL : ∫ p in (fun p : α × β × γ => p.2.1) ⁻¹' B, (w p).toNNReal • gLift p ∂μProd =
        ∫ p, (Prod.snd ⁻¹' t).indicator (fun p => w p * gLift p) p ∂μProd := by
      rw [← integral_indicator hs_all, hs_eq]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      by_cases hp : p ∈ Prod.snd ⁻¹' t
      · simp [hp, NNReal.smul_def, hw_nn p]
      · simp [hp]
    have hR : ∫ p in (fun p : α × β × γ => p.2.1) ⁻¹' B, (w p).toNNReal • (u ∘ fun p => p.1) p ∂μProd =
        ∫ p, (Prod.snd ⁻¹' t).indicator (fun p => w p * u p.1) p ∂μProd := by
      rw [← integral_indicator hs_all, hs_eq]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      by_cases hp : p ∈ Prod.snd ⁻¹' t
      · simp [hp, NNReal.smul_def, hw_nn p]
      · simp [hp]
    rw [hL, hR]
    have hL_int : Integrable ((Prod.snd ⁻¹' t).indicator (fun p : α × β × γ => w p * gLift p)) μProd :=
      hwg_int.indicator (measurable_snd ht)
    have hR_int : Integrable ((Prod.snd ⁻¹' t).indicator (fun p : α × β × γ => w p * u p.1)) μProd :=
      hwu_int.indicator (measurable_snd ht)
    rw [integral_prod_symm _ hL_int, integral_prod_symm _ hR_int]
    refine integral_congr_ae ?_
    filter_upwards [hae_slice] with q hq
    by_cases hqt : q ∈ t
    · have h1 : (fun x => (Prod.snd ⁻¹' t).indicator (fun p : α × β × γ => w p * gLift p) (x, q)) =
          fun x => w (x, q) * g q.1 := by funext x; simp [hqt, gLift]
      have h2 : (fun x => (Prod.snd ⁻¹' t).indicator (fun p : α × β × γ => w p * u p.1) (x, q)) =
          fun x => w (x, q) * u x := by funext x; simp [hqt]
      rw [h1, h2, hq.2.2]
    · have h1 : (fun x => (Prod.snd ⁻¹' t).indicator (fun p : α × β × γ => w p * gLift p) (x, q)) =
          fun _ => 0 := by funext x; simp [hqt]
      have h2 : (fun x => (Prod.snd ⁻¹' t).indicator (fun p : α × β × γ => w p * u p.1) (x, q)) =
          fun _ => 0 := by funext x; simp [hqt]
      rw [h1, h2]
  -- Now prove `∫ p, u p.1 * v p.2.2 ∂ν = ∫ p, (ν[u ∘ fst | mQ] p) * v p.2.2 ∂ν` by Fubini!
  have hce_lp : MemLp (ν[u ∘ fun p : α × β × γ => p.1 |
      MeasurableSpace.comap (fun p : α × β × γ => p.2.1) inferInstance]) 2 ν :=
    hf.condExp one_le_two
  have hgLift_lp : MemLp gLift 2 ν := hce_lp.ae_eq hgLift_eq_ce.symm
  have huv_int_ν : Integrable (fun p : α × β × γ => u p.1 * v p.2.2) ν := hf.integrable_mul hhR
  have hgv_int_ν : Integrable (fun p : α × β × γ => gLift p * v p.2.2) ν := hgLift_lp.integrable_mul hhR
  have hwuv_int : Integrable (fun p : α × β × γ => w p * (u p.1 * v p.2.2)) μProd := by
    have h1 := (integrable_withDensity_iff_integrable_smul₀ hw_m.real_toNNReal.aemeasurable).mp huv_int_ν
    refine h1.congr (Eventually.of_forall fun p => ?_)
    simp [NNReal.smul_def, Real.coe_toNNReal _ (hw_nn p), smul_eq_mul]
  have hwgv_int : Integrable (fun p : α × β × γ => w p * (gLift p * v p.2.2)) μProd := by
    have h1 := (integrable_withDensity_iff_integrable_smul₀ hw_m.real_toNNReal.aemeasurable).mp hgv_int_ν
    refine h1.congr (Eventually.of_forall fun p => ?_)
    simp [NNReal.smul_def, Real.coe_toNNReal _ (hw_nn p), smul_eq_mul]
  have hstep1 : ∫ p : α × β × γ, (u ∘ fun p => p.1) p * (v ∘ fun p => p.2.2) p ∂ν =
      ∫ p : α × β × γ, gLift p * (v ∘ fun p => p.2.2) p ∂ν := by
    have hν_eq : ν = μProd.withDensity (fun p => ((w p).toNNReal : ENNReal)) := rfl
    rw [hν_eq, integral_withDensity_eq_integral_smul hw_m.real_toNNReal,
      integral_withDensity_eq_integral_smul hw_m.real_toNNReal]
    have hL : (fun p : α × β × γ => (w p).toNNReal • (u p.1 * v p.2.2)) =
        fun p => w p * (u p.1 * v p.2.2) := by
      funext p; simp [NNReal.smul_def, Real.coe_toNNReal _ (hw_nn p), smul_eq_mul]
    have hR : (fun p : α × β × γ => (w p).toNNReal • (gLift p * v p.2.2)) =
        fun p => w p * (gLift p * v p.2.2) := by
      funext p; simp [NNReal.smul_def, Real.coe_toNNReal _ (hw_nn p), smul_eq_mul]
    change ∫ p, (w p).toNNReal • (u p.1 * v p.2.2) ∂μProd =
      ∫ p, (w p).toNNReal • (gLift p * v p.2.2) ∂μProd
    rw [hL, hR, integral_prod_symm _ hwuv_int, integral_prod_symm _ hwgv_int]
    refine integral_congr_ae ?_
    filter_upwards [hae_slice] with q hq
    have h1 : (fun x => w (x, q) * (u x * v q.2)) = fun x => (w (x, q) * u x) * v q.2 := by
      funext x; ring
    have h2 : (fun x => w (x, q) * (gLift (x, q) * v q.2)) = fun x => (w (x, q) * g q.1) * v q.2 := by
      funext x; simp only [gLift]; ring
    rw [h1, h2, integral_mul_const, integral_mul_const, hq.2.2]
  rw [hstep1]
  refine integral_congr_ae ?_
  filter_upwards [hgLift_eq_ce] with p hp
  rw [hp]

/-- Product Haar probability measure on a finite subset of spatial links `A : Finset S.Edge`. -/
def pinnedBlockHaar (S : SpatialSlice) (A : Finset S.Edge) : Measure (A → SU2Mat) :=
  Measure.pi (fun _ : A => su2Haar)

instance isProbabilityMeasure_pinnedBlockHaar (S : SpatialSlice) (A : Finset S.Edge) :
    IsProbabilityMeasure (pinnedBlockHaar S A) := by
  unfold pinnedBlockHaar; infer_instance

instance isOpenPosMeasure_pinnedBlockHaar (S : SpatialSlice) (A : Finset S.Edge) :
    Measure.IsOpenPosMeasure (pinnedBlockHaar S A) := by
  unfold pinnedBlockHaar; infer_instance

lemma continuous_patchEdges (S : SpatialSlice) (P Q R : Finset S.Edge)
    (U_ext : SpatialConfig S) :
    Continuous (fun p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) =>
      patchEdges S P Q R U_ext p.1 p.2.1 p.2.2) := by
  refine continuous_pi fun e => ?_
  unfold patchEdges
  split_ifs with hP hQ hR
  · exact (continuous_apply (⟨e, hP⟩ : P)).comp continuous_fst
  · exact (continuous_apply (⟨e, hQ⟩ : Q)).comp (continuous_fst.comp continuous_snd)
  · exact (continuous_apply (⟨e, hR⟩ : R)).comp (continuous_snd.comp continuous_snd)
  · exact continuous_const

lemma continuous_pinnedSliceFactorPQ (S : SpatialSlice) (β : ℝ) (P Q R : Finset S.Edge)
    (U_prev U_next U_ext : SpatialConfig S) :
    Continuous (Function.uncurry (pinnedSliceFactorPQ S β P Q R U_prev U_next U_ext)) := by
  have hpatch : Continuous (fun q : (P → SU2Mat) × (Q → SU2Mat) =>
      patchEdges S P Q R U_ext q.1 q.2 (fun _ => 1)) := by
    have h1 := continuous_patchEdges S P Q R U_ext
    have h2 : Continuous (fun q : (P → SU2Mat) × (Q → SU2Mat) =>
        (q.1, q.2, (fun _ : R => (1 : SU2Mat)))) :=
      continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
    exact h1.comp h2
  unfold Function.uncurry pinnedSliceFactorPQ
  refine Real.continuous_exp.comp ?_
  refine ((continuous_const.mul ?_).add (continuous_const.mul ?_)).add (continuous_const.mul ?_)
  · refine continuous_finsetSum _ fun p _ => ?_
    exact continuous_halfReTr.comp ((continuous_plaqHolonomy S p).comp hpatch)
  · refine continuous_finsetSum _ fun e _ => ?_
    exact continuous_halfReTr.comp (continuous_const.mul (((continuous_apply e).comp hpatch).inv))
  · refine continuous_finsetSum _ fun e _ => ?_
    exact continuous_halfReTr.comp (((continuous_apply e).comp hpatch).mul continuous_const)

lemma continuous_pinnedSliceFactorQR (S : SpatialSlice) (β : ℝ) (P Q R : Finset S.Edge)
    (U_prev U_next U_ext : SpatialConfig S) :
    Continuous (Function.uncurry (pinnedSliceFactorQR S β P Q R U_prev U_next U_ext)) := by
  have hpatch : Continuous (fun q : (Q → SU2Mat) × (R → SU2Mat) =>
      patchEdges S P Q R U_ext (fun _ => 1) q.1 q.2) := by
    have h1 := continuous_patchEdges S P Q R U_ext
    have h2 : Continuous (fun q : (Q → SU2Mat) × (R → SU2Mat) =>
        ((fun _ : P => (1 : SU2Mat)), q.1, q.2)) :=
      continuous_const.prodMk (continuous_fst.prodMk continuous_snd)
    exact h1.comp h2
  unfold Function.uncurry pinnedSliceFactorQR
  refine Real.continuous_exp.comp ?_
  refine ((continuous_const.mul ?_).add (continuous_const.mul ?_)).add (continuous_const.mul ?_)
  · refine continuous_finsetSum _ fun p _ => ?_
    exact continuous_halfReTr.comp ((continuous_plaqHolonomy S p).comp hpatch)
  · refine continuous_finsetSum _ fun e _ => ?_
    exact continuous_halfReTr.comp (continuous_const.mul (((continuous_apply e).comp hpatch).inv))
  · refine continuous_finsetSum _ fun e _ => ?_
    exact continuous_halfReTr.comp (((continuous_apply e).comp hpatch).mul continuous_const)

/-- Exact partition function of the pinned central-slice `SU(2)` Wilson law on `(P, Q, R)`. -/
def pinnedCentralSliceZ (S : SpatialSlice) (β : ℝ) (P Q R : Finset S.Edge)
    (U_prev U_next U_ext : SpatialConfig S) : ℝ :=
  ∫ p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat),
    pinnedCentralSliceWeight S β U_prev U_next (patchEdges S P Q R U_ext p.1 p.2.1 p.2.2)
    ∂((pinnedBlockHaar S P).prod ((pinnedBlockHaar S Q).prod (pinnedBlockHaar S R)))

/-- Exact pinned central-slice `SU(2)` Wilson probability measure on `(P, Q, R)` with
    neighboring time slices `(U_prev, U_next)` and spatial exterior `U_ext` pinned. -/
def pinnedCentralSliceMeasure (S : SpatialSlice) (β : ℝ) (P Q R : Finset S.Edge)
    (U_prev U_next U_ext : SpatialConfig S) :
    Measure ((P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat)) :=
  let μProd := (pinnedBlockHaar S P).prod ((pinnedBlockHaar S Q).prod (pinnedBlockHaar S R))
  let Z := pinnedCentralSliceZ S β P Q R U_prev U_next U_ext
  μProd.withDensity fun p =>
    ENNReal.ofReal (pinnedCentralSliceWeight S β U_prev U_next
      (patchEdges S P Q R U_ext p.1 p.2.1 p.2.2) / Z)

lemma continuous_pinnedCentralSliceWeight_patched (S : SpatialSlice) (β : ℝ) (P Q R : Finset S.Edge)
    (U_prev U_next U_ext : SpatialConfig S) :
    Continuous (fun p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) =>
      pinnedCentralSliceWeight S β U_prev U_next (patchEdges S P Q R U_ext p.1 p.2.1 p.2.2)) := by
  have hpatch := continuous_patchEdges S P Q R U_ext
  unfold pinnedCentralSliceWeight
  refine Real.continuous_exp.comp ?_
  refine ((continuous_const.mul ?_).add (continuous_const.mul ?_)).add (continuous_const.mul ?_)
  · unfold spatialWilsonAction
    refine continuous_finsetSum _ fun p _ =>
      continuous_halfReTr.comp ((continuous_plaqHolonomy S p).comp hpatch)
  · unfold interSliceKinetic
    refine continuous_finsetSum _ fun e _ =>
      continuous_halfReTr.comp (continuous_const.mul (((continuous_apply e).comp hpatch).inv))
  · unfold interSliceKinetic
    refine continuous_finsetSum _ fun e _ =>
      continuous_halfReTr.comp (((continuous_apply e).comp hpatch).mul continuous_const)

lemma pinnedCentralSliceZ_pos (S : SpatialSlice) (β : ℝ) (P Q R : Finset S.Edge)
    (U_prev U_next U_ext : SpatialConfig S) :
    0 < pinnedCentralSliceZ S β P Q R U_prev U_next U_ext := by
  unfold pinnedCentralSliceZ
  have hcont := continuous_pinnedCentralSliceWeight_patched S β P Q R U_prev U_next U_ext
  haveI : Nonempty ((P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat)) :=
    ⟨(fun _ => 1, fun _ => 1, fun _ => 1)⟩
  obtain ⟨p0, _, hp0_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hmin_pos : 0 < pinnedCentralSliceWeight S β U_prev U_next
      (patchEdges S P Q R U_ext p0.1 p0.2.1 p0.2.2) :=
    pinnedCentralSliceWeight_pos S β U_prev U_next _
  set μProd := (pinnedBlockHaar S P).prod ((pinnedBlockHaar S Q).prod (pinnedBlockHaar S R))
  have hint : Integrable (fun p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) =>
      pinnedCentralSliceWeight S β U_prev U_next (patchEdges S P Q R U_ext p.1 p.2.1 p.2.2)) μProd :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle : pinnedCentralSliceWeight S β U_prev U_next
      (patchEdges S P Q R U_ext p0.1 p0.2.1 p0.2.2) ≤
      ∫ p, pinnedCentralSliceWeight S β U_prev U_next
        (patchEdges S P Q R U_ext p.1 p.2.1 p.2.2) ∂μProd := by
    have hconst : ∫ _ : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat),
        pinnedCentralSliceWeight S β U_prev U_next
          (patchEdges S P Q R U_ext p0.1 p0.2.1 p0.2.2) ∂μProd =
        pinnedCentralSliceWeight S β U_prev U_next
          (patchEdges S P Q R U_ext p0.1 p0.2.1 p0.2.2) := by
      simp [integral_const, probReal_univ]
    rw [← hconst]
    exact integral_mono (integrable_const _) hint fun p => hp0_min (Set.mem_univ p)
  exact lt_of_lt_of_le hmin_pos hle

instance isProbabilityMeasure_pinnedCentralSliceMeasure (S : SpatialSlice) (β : ℝ)
    (P Q R : Finset S.Edge) (U_prev U_next U_ext : SpatialConfig S) :
    IsProbabilityMeasure (pinnedCentralSliceMeasure S β P Q R U_prev U_next U_ext) := by
  unfold pinnedCentralSliceMeasure
  set μProd := (pinnedBlockHaar S P).prod ((pinnedBlockHaar S Q).prod (pinnedBlockHaar S R))
  set Z := pinnedCentralSliceZ S β P Q R U_prev U_next U_ext
  have hZ_pos : 0 < Z := pinnedCentralSliceZ_pos S β P Q R U_prev U_next U_ext
  have hcont := continuous_pinnedCentralSliceWeight_patched S β P Q R U_prev U_next U_ext
  have hint : Integrable (fun p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) =>
      pinnedCentralSliceWeight S β U_prev U_next (patchEdges S P Q R U_ext p.1 p.2.1 p.2.2)) μProd :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hnn : 0 ≤ᵐ[μProd] fun p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) =>
      pinnedCentralSliceWeight S β U_prev U_next (patchEdges S P Q R U_ext p.1 p.2.1 p.2.2) / Z :=
    Eventually.of_forall fun p => div_nonneg (pinnedCentralSliceWeight_pos S β U_prev U_next _).le hZ_pos.le
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.div_const Z) hnn, integral_div]
  change ENNReal.ofReal (Z / Z) = 1
  rw [div_self hZ_pos.ne', ENNReal.ofReal_one]

/-- **Exact pinned central-slice relay identity (`CondIndepL2`):**
    On any spatial slice `S` (in particular `spatialTorus3D L`) with neighboring time slices
    `(U_prev, U_next)` and spatial exterior `U_ext` pinned, if no spatial plaquette straddles
    `P` and `R` (`NoStraddlingPlaq S P R`), the integrated pair identity holds through the separating collar `Q` in
    `L²(pinnedCentralSliceMeasure S β P Q R U_prev U_next U_ext)`. -/
theorem pinnedCentralSlice_condIndepL2
    (S : SpatialSlice) (β : ℝ) (P Q R : Finset S.Edge)
    (hsep : NoStraddlingPlaq S P R)
    (U_prev U_next U_ext : SpatialConfig S) :
    CondIndepL2 (pinnedCentralSliceMeasure S β P Q R U_prev U_next U_ext)
      (MeasurableSpace.comap (fun p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) => p.1) inferInstance)
      (MeasurableSpace.comap (fun p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) => p.2.1) inferInstance)
      (MeasurableSpace.comap (fun p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) => p.2.2) inferInstance) := by
  let F := pinnedSliceFactorPQ S β P Q R U_prev U_next U_ext
  let G := pinnedSliceFactorQR S β P Q R U_prev U_next U_ext
  let Z := pinnedCentralSliceZ S β P Q R U_prev U_next U_ext
  let μProd := (pinnedBlockHaar S P).prod ((pinnedBlockHaar S Q).prod (pinnedBlockHaar S R))
  have hfac : ∀ p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat),
      pinnedCentralSliceWeight S β U_prev U_next (patchEdges S P Q R U_ext p.1 p.2.1 p.2.2) =
        F p.1 p.2.1 * G p.2.1 p.2.2 :=
    fun p => pinnedCentralSliceWeight_factorizes S β P Q R hsep U_prev U_next U_ext p.1 p.2.1 p.2.2
  have hW_int : Integrable (fun p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) =>
      F p.1 p.2.1 * G p.2.1 p.2.2) μProd := by
    have hcont := continuous_pinnedCentralSliceWeight_patched S β P Q R U_prev U_next U_ext
    have h1 : Integrable (fun p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) =>
        pinnedCentralSliceWeight S β U_prev U_next (patchEdges S P Q R U_ext p.1 p.2.1 p.2.2)) μProd :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine h1.congr (Eventually.of_forall fun p => hfac p)
  have hZ_eq : ∫ p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat),
      F p.1 p.2.1 * G p.2.1 p.2.2 ∂μProd = Z := by
    unfold Z pinnedCentralSliceZ
    refine integral_congr_ae (Eventually.of_forall fun p => (hfac p).symm)
  have hmeas_eq : pinnedCentralSliceMeasure S β P Q R U_prev U_next U_ext =
      μProd.withDensity (fun p => ENNReal.ofReal (F p.1 p.2.1 * G p.2.1 p.2.2 / Z)) := by
    dsimp only [pinnedCentralSliceMeasure, μProd, Z]
    congr 1; funext p; rw [hfac p]
  rw [hmeas_eq]
  exact condIndepL2_of_prod_weight_factorization
    (pinnedBlockHaar S P) (pinnedBlockHaar S Q) (pinnedBlockHaar S R)
    (continuous_pinnedSliceFactorPQ S β P Q R U_prev U_next U_ext).measurable
    (continuous_pinnedSliceFactorQR S β P Q R U_prev U_next U_ext).measurable
    (fun x y => (pinnedSliceFactorPQ_pos S β P Q R U_prev U_next U_ext x y).le)
    (fun y z => (pinnedSliceFactorQR_pos S β P Q R U_prev U_next U_ext y z).le)
    (pinnedCentralSliceZ_pos S β P Q R U_prev U_next U_ext)
    hW_int hZ_eq

/-- **Pinned Central-Slice `SU(2)` HGR Relay:**
    Wires the exact geometric separator conditional-independence theorem
    `pinnedCentralSlice_condIndepL2` directly into the measurable `L²` Witsenhausen–Rényi relay
    `hgrLe_markov_mul`: under `NoStraddlingPlaq S P R`, any HGR bounds `ε₁` on `(P, Q)` and `ε₂`
    on `(Q, R)` under `pinnedCentralSliceMeasure` yield `HGRLe` bound `ε₁ * ε₂` on `(P, R)`. -/
theorem pinnedCentralSlice_hgrLe_relay
    (S : SpatialSlice) (β : ℝ) (P Q R : Finset S.Edge)
    (hsep : NoStraddlingPlaq S P R)
    (U_prev U_next U_ext : SpatialConfig S)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hPQ : HGRLe (pinnedCentralSliceMeasure S β P Q R U_prev U_next U_ext)
      (MeasurableSpace.comap (fun p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) => p.1) inferInstance)
      (MeasurableSpace.comap (fun p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) => p.2.1) inferInstance)
      ε₁)
    (hQR : HGRLe (pinnedCentralSliceMeasure S β P Q R U_prev U_next U_ext)
      (MeasurableSpace.comap (fun p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) => p.2.1) inferInstance)
      (MeasurableSpace.comap (fun p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) => p.2.2) inferInstance)
      ε₂) :
    HGRLe (pinnedCentralSliceMeasure S β P Q R U_prev U_next U_ext)
      (MeasurableSpace.comap (fun p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) => p.1) inferInstance)
      (MeasurableSpace.comap (fun p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) => p.2.2) inferInstance)
      (ε₁ * ε₂) :=
  hgrLe_markov_mul (pinnedCentralSliceMeasure S β P Q R U_prev U_next U_ext)
    measurable_fst.comap_le (measurable_fst.comp measurable_snd).comap_le hε₁ hε₂
    (pinnedCentralSlice_condIndepL2 S β P Q R hsep U_prev U_next U_ext)
    hPQ hQR

end PinnedCentralSliceSeparator

end

-- Explicit axiom verification on all headline theorems
#print axioms hgrLe_iff_condExp_var_le
#print axioms hgrLe_markov_mul
#print axioms hgrLe_chain
#print axioms hgrLe_chain_pow
#print axioms abs_l2Cov_prod_le_one_sub_of_minorization
#print axioms hgrLe_prod_one_sub_of_minorization
#print axioms abs_l2Cov_comp_le_one_sub_of_prod_minorization
#print axioms wilsonTransferKernel_mul_wilsonTransferKernel
#print axioms pinnedCentralSliceWeight_factorizes
#print axioms condIndepL2_of_prod_weight_factorization
#print axioms pinnedCentralSlice_condIndepL2
#print axioms pinnedCentralSlice_hgrLe_relay

end MathIR.YM.SU2PinnedSliceHGRRelay
