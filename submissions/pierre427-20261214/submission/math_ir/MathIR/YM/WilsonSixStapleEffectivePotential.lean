/-
  MathIR/YM/WilsonSixStapleEffectivePotential.lean
  ------------------------------------------------
  Priority B — Full Six-Staple Effective Interaction `V_eff = V_elementary + R_Λ`
  from the Physical 4D `SU(2)` Wilson Lattice Gauge Marginal.

  Alignment note (2026-12-03): every statement here is over ABSTRACT spaces and
  actions: `(Ω_S, μ_S)`, `(Ω_R, μ_R)` are arbitrary probability spaces and
  `S_elem`, `S_ext` arbitrary bounded measurable functions. "Physical 6-staple
  Wilson marginal" below means the product model `Ω_S × Ω_R` with these data; the
  instantiation to the 4D `SU(2)` Wilson measure `exp(β/2 Σ_p ReTr U_p) Π dH` on
  `SU(2)^links` is not constructed in this module.

  Mathematical scope (exploratory_research — Yang–Mills Priority B):
    1. **Exact Effective Potential Decomposition from the Physical Wilson Marginal:**
       - `fullMarginalZ`, `elemMarginalZ`, `effectivePotential`, `elementaryPotential`,
         `residualPotential`: given a 6-staple space `(Ω_S, μ_S)` and a rest-of-lattice
         space `(Ω_R, μ_R)` (arbitrary finite volume `|Λ|` and boundary conditions) with
         total Wilson action `S_full(s, r) = S_elem(s, r) + S_ext(s, r)`, defines
         `V_eff(s) = -log ∫ exp(-S_elem(s, r) - S_ext(s, r)) dμ_R(r)`,
         `V_elementary(s) = -log ∫ exp(-S_elem(s, r)) dμ_R(r)`, and
         `R_Λ(s) = -log E_{elem|s}[exp(-S_ext(s, ·))]`.
       - `effectivePotential_eq_add_residual`: proves the exact cumulant / free-energy
         decomposition `V_eff(s) = V_elementary(s) + R_Λ(s)`.
       - `gibbsExpect_prod_eq_marginal_effectivePotential`,
         `gibbsVariance_prod_eq_marginal_effectivePotential`,
         `elementaryMarginalMeasure`, `isProbabilityMeasure_elementaryMarginalMeasure`,
         `gibbsExpect_elementaryMarginal_residual_eq_full`,
         `gibbsVariance_elementaryMarginal_residual_eq_full`,
         `gibbsRelEntropy_elementaryMarginal_residual_eq_full`:
         rigorously identifies the 6-staple marginal of the full finite-volume Wilson
         Gibbs measure on `Ω_S × Ω_R` with the `R_Λ`-perturbed elementary 6-staple
         marginal measure `μ_elem` on `Ω_S`.

    2. **Exact Enclosure, Jensen, Bulk-Decoupling, and Holley–Stroock Bounds on `R_Λ`:**
       - `residualPotential_bounds`, `residualPotential_osc_le`: pointwise enclosure
         `m_ext ≤ R_Λ(s) ≤ M_ext` and uniform oscillation bound `osc(R_Λ) ≤ M_ext - m_ext`
         independent of the rest-of-lattice integration variables.
       - `residualPotential_le_expect`: exact Gibbs–Bogoliubov / Jensen upper bound
         `R_Λ(s) ≤ E_{elem|s}[S_ext(s, ·)]`.
       - `residualPotential_bulk_decoupled_eq`, `residualPotential_bulk_decoupled_bounds`:
         when `S_elem(s, r) = V_0(s) + S_bulk(r)` separates the `O(|Λ|)` bulk plaquettes
         `S_bulk(r)` not touching the 6 staples from the boundary coupling `S_ext(s, r)`,
         `S_bulk(r)` cancels from the oscillation bound, yielding volume- and
         boundary-condition-uniform enclosure `m_ext ≤ R_Λ(s) ≤ M_ext`.
       - `wilsonExternalAction_residual_bounds`: for `M` external Wilson plaquettes with
         normalized traces in `[-1, 1]` and coupling `β ≥ 0`, `-β * M ≤ R_Λ(s) ≤ β * M`
         (`osc(R_Λ) ≤ 2 * β * M`).
       - `sixStaple_full_poincare_holley_stroock`, `sixStaple_full_lsi_holley_stroock`,
         `sixStaple_full_poincare_M_plaquettes`: combining with
         `CoarseBlockHolleyStroock.holley_stroock_poincare` and `holley_stroock_lsi`,
         derives the exact spectral-gap perturbation bound
         `Λ_6^{full} ≥ exp(-osc(R_Λ)) * Λ_6^{elem}` (and `≥ exp(-2 * β * M) * Λ_6^{elem}`).

    3. **Exact First-Derivative and Cross-Hessian Covariance Representation of `R_Λ`:**
       - `gibbsCov`, `gibbsCov_eq_expect_centered`, `gibbsCov_self_eq_variance`,
         `sq_gibbsCov_le_mul_variance`, `abs_gibbsCov_le_sqrt_mul_variance`,
         `gibbsVariance_le_popoviciu`, `abs_gibbsCov_le_popoviciu`:
         conditional covariance, Cauchy–Schwarz, and Popoviciu bounds.
       - `hasDerivAt_freeEnergy`: exact Leibniz differentiation of
         `R(t) = -log ∫ exp(-S(t, r)) dν(r)` yielding `∂_t R(t₀) = E_{rest|s}[∂_t S(t₀, ·)]`.
       - `hasDerivAt_firstDeriv_eq_expect_sub_cov`: exact mixed-partial / cross-Hessian
         representation
         `∂_j ∂_i R_Λ = E_{rest|s}[∂_j ∂_i S_ext] - Cov_{rest|s}(∂_i S_ext, ∂_j S_ext)`
         (equivalently `-∂_j ∂_i R_Λ = Cov_{rest|s}(∂_i S_ext, ∂_j S_ext) - E_{rest|s}[∂_j ∂_i S_ext]`).
       - `hasDerivAt_crossHessian_separable`: when no single external plaquette touches
         both staples `s_i` and `s_j` (`∂_j ∂_i S_ext = 0`), the cross-Hessian equals
         `-Cov_{rest|s}(∂_i S_ext, ∂_j S_ext)` identically.

    4. **Quantitative Survival Window for the Regime II Six-Staple Target `Λ_6 ≥ 139/54`:**
       - `elemGapLower_div_regimeIITarget`: exact ratio `(2626/1000) / (139/54) = 35451/34750`.
       - `exp_rational_window_le_ratio`, `rational_window_le_log_ratio`: certified rational
         lower bound `1977 / 100000 ≤ log (35451 / 34750)` (via `Real.add_one_le_exp`).
       - `sixStaple_holley_stroock_survival_exact`,
         `sixStaple_holley_stroock_survival_rational`,
         `sixStaple_M_plaquette_beta_survival`: exact Holley–Stroock oscillation threshold
         `osc(R_Λ) ≤ log (35451 / 34750)` (certified window `osc(R_Λ) ≤ 1977 / 100000`)
         guaranteeing `Λ_6^{full} ≥ 139/54` uniformly in `|Λ|` and boundary conditions.
       - `sixStaple_crossHessian_survival`, `sixStaple_conditional_covariance_survival`,
         `sixStaple_pure_offdiag_covariance_survival`: exact additive Bakry–Émery /
         Gershgorin survival budget `δ_diag + 5 * δ_off ≤ 701 / 13500` (`≈ 0.051926`),
         giving the exact off-diagonal conditional cross-covariance threshold
         `|Cov_{rest|s}(∂_i S_ext, ∂_j S_ext)| ≤ 701 / 67500` (`≈ 0.010385`).

  what_it_does_not_establish:
    - Does not prove that the physical 4D `SU(2)` Wilson rest-of-lattice conditional
      measure at intermediate coupling `β ∈ [1, 2]` actually satisfies either
      `osc(R_Λ) ≤ 1977/100000` or `|Cov_{rest|s}(∂_i S_ext, ∂_j S_ext)| ≤ 701/67500`
      uniformly in `|Λ|`; deriving that conditional covariance decay from the 4D Wilson
      measure in Regime II remains the principal residual Priority B analytical obligation.
    - Does not re-prove the elementary `K_{2,2,2}` spectral gap lower bound
      `Λ_6^{elem} ≥ 2626/1000` on `SU(2)^6` (taken as an explicit hypothesis from the
      elementary model certificate).
    - Does not establish the full 4D infinite-volume mass gap or continuum limit.
-/

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MathIR.YM.CoarseBlockHolleyStroockBridge
import MathIR.YM.S3PoincareTensorizationBridge

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.S3PoincareTensorization

namespace MathIR.YM.WilsonSixStapleEffectivePotential

-- ============================================================================
-- 1. Exact Effective Potential Decomposition from the Physical Wilson Marginal
-- ============================================================================

section EffectivePotentialDecomposition

variable {Ω_S Ω_R : Type*} [MeasurableSpace Ω_S] [MeasurableSpace Ω_R]

/-- Full 6-staple marginal partition function at fixed staple configuration `s`:
    `Z_full(s) = ∫ r, exp (-(S_elem s r + S_ext s r)) ∂μ_R`. -/
noncomputable def fullMarginalZ (μ_R : Measure Ω_R)
    (S_elem S_ext : Ω_S → Ω_R → ℝ) (s : Ω_S) : ℝ :=
  gibbsZ μ_R (fun r => S_elem s r + S_ext s r)

/-- Elementary 6-staple marginal partition function at fixed staple configuration `s`:
    `Z_elem(s) = ∫ r, exp (-S_elem s r) ∂μ_R`. -/
noncomputable def elemMarginalZ (μ_R : Measure Ω_R)
    (S_elem : Ω_S → Ω_R → ℝ) (s : Ω_S) : ℝ :=
  gibbsZ μ_R (S_elem s)

/-- Full 6-staple marginal effective potential:
    `V_eff(s) = -log ∫ r, exp (-S_elem s r - S_ext s r) ∂μ_R`. -/
noncomputable def effectivePotential (μ_R : Measure Ω_R)
    (S_elem S_ext : Ω_S → Ω_R → ℝ) (s : Ω_S) : ℝ :=
  -Real.log (fullMarginalZ μ_R S_elem S_ext s)

/-- Elementary 6-staple marginal effective potential:
    `V_elementary(s) = -log ∫ r, exp (-S_elem s r) ∂μ_R`. -/
noncomputable def elementaryPotential (μ_R : Measure Ω_R)
    (S_elem : Ω_S → Ω_R → ℝ) (s : Ω_S) : ℝ :=
  -Real.log (elemMarginalZ μ_R S_elem s)

/-- Residual external-plaquette effective potential:
    `R_Λ(s) = -log E_{elem|s}[exp (-S_ext s ·)]`. -/
noncomputable def residualPotential (μ_R : Measure Ω_R)
    (S_elem S_ext : Ω_S → Ω_R → ℝ) (s : Ω_S) : ℝ :=
  -Real.log (gibbsExpect μ_R (S_elem s) (fun r => Real.exp (-S_ext s r)))

omit [MeasurableSpace Ω_S] in
/-- **Exact Multiplicative Factorization of the Marginal Partition Function:**
    `Z_full(s) = Z_elem(s) * E_{elem|s}[exp (-S_ext s ·)]`. -/
theorem fullMarginalZ_eq_elemMarginalZ_mul_expect (μ_R : Measure Ω_R) [IsProbabilityMeasure μ_R]
    {S_elem S_ext : Ω_S → Ω_R → ℝ} {m_e M_e : ℝ} (s : Ω_S)
    (hSe_meas : AEStronglyMeasurable (S_elem s) μ_R)
    (hSe_lo : ∀ r, m_e ≤ S_elem s r) (hSe_hi : ∀ r, S_elem s r ≤ M_e) :
    fullMarginalZ μ_R S_elem S_ext s =
      elemMarginalZ μ_R S_elem s *
        gibbsExpect μ_R (S_elem s) (fun r => Real.exp (-S_ext s r)) := by
  have hZe_pos : 0 < elemMarginalZ μ_R S_elem s :=
    gibbsZ_pos μ_R hSe_meas hSe_lo hSe_hi
  have hZe_ne : gibbsZ μ_R (S_elem s) ≠ 0 := ne_of_gt hZe_pos
  unfold fullMarginalZ elemMarginalZ gibbsExpect gibbsZ
  have hexp : (fun r => Real.exp (-(S_elem s r + S_ext s r))) =
      fun r => Real.exp (-S_ext s r) * Real.exp (-S_elem s r) := by
    funext r
    rw [← Real.exp_add]
    congr 1; ring
  rw [hexp]
  change ∫ r, Real.exp (-S_ext s r) * Real.exp (-S_elem s r) ∂μ_R =
    gibbsZ μ_R (S_elem s) *
      ((∫ r, Real.exp (-S_ext s r) * Real.exp (-S_elem s r) ∂μ_R) / gibbsZ μ_R (S_elem s))
  field_simp [hZe_ne]

omit [MeasurableSpace Ω_S] in
/-- **Positivity of the Conditional Exponential Expectation:**
    `0 < E_{elem|s}[exp (-S_ext s ·)]` for bounded measurable `S_elem`, `S_ext`. -/
theorem conditional_exp_expect_pos (μ_R : Measure Ω_R) [IsProbabilityMeasure μ_R]
    {S_elem S_ext : Ω_S → Ω_R → ℝ} {m_e M_e m_x M_x : ℝ} (s : Ω_S)
    (hSe_meas : AEStronglyMeasurable (S_elem s) μ_R)
    (hSe_lo : ∀ r, m_e ≤ S_elem s r) (hSe_hi : ∀ r, S_elem s r ≤ M_e)
    (hSx_meas : AEStronglyMeasurable (S_ext s) μ_R)
    (hSx_lo : ∀ r, m_x ≤ S_ext s r) (hSx_hi : ∀ r, S_ext s r ≤ M_x) :
    0 < gibbsExpect μ_R (S_elem s) (fun r => Real.exp (-S_ext s r)) := by
  have hZe_pos : 0 < gibbsZ μ_R (S_elem s) := gibbsZ_pos μ_R hSe_meas hSe_lo hSe_hi
  have hZf_pos : 0 < fullMarginalZ μ_R S_elem S_ext s :=
    gibbsZ_pos μ_R (hSe_meas.add hSx_meas)
      (fun r => add_le_add (hSe_lo r) (hSx_lo r))
      (fun r => add_le_add (hSe_hi r) (hSx_hi r))
  have hfac := fullMarginalZ_eq_elemMarginalZ_mul_expect μ_R (S_ext := S_ext) s hSe_meas hSe_lo hSe_hi
  unfold elemMarginalZ at hfac
  nlinarith [div_pos hZf_pos hZe_pos,
    show gibbsExpect μ_R (S_elem s) (fun r => Real.exp (-S_ext s r)) =
      fullMarginalZ μ_R S_elem S_ext s / gibbsZ μ_R (S_elem s) by
      field_simp [ne_of_gt hZe_pos]; linarith]

omit [MeasurableSpace Ω_S] in
/-- **Exact Cumulant / Free-Energy Decomposition of the 6-Staple Wilson Marginal:**
    `V_eff(s) = V_elementary(s) + R_Λ(s)`
    where `R_Λ(s) = -log E_{elem|s}[exp (-S_ext(s, ·))]`. -/
theorem effectivePotential_eq_add_residual (μ_R : Measure Ω_R) [IsProbabilityMeasure μ_R]
    {S_elem S_ext : Ω_S → Ω_R → ℝ} {m_e M_e m_x M_x : ℝ} (s : Ω_S)
    (hSe_meas : AEStronglyMeasurable (S_elem s) μ_R)
    (hSe_lo : ∀ r, m_e ≤ S_elem s r) (hSe_hi : ∀ r, S_elem s r ≤ M_e)
    (hSx_meas : AEStronglyMeasurable (S_ext s) μ_R)
    (hSx_lo : ∀ r, m_x ≤ S_ext s r) (hSx_hi : ∀ r, S_ext s r ≤ M_x) :
    effectivePotential μ_R S_elem S_ext s =
      elementaryPotential μ_R S_elem s + residualPotential μ_R S_elem S_ext s := by
  have hZe_pos : 0 < elemMarginalZ μ_R S_elem s :=
    gibbsZ_pos μ_R hSe_meas hSe_lo hSe_hi
  have hE_pos : 0 < gibbsExpect μ_R (S_elem s) (fun r => Real.exp (-S_ext s r)) :=
    conditional_exp_expect_pos μ_R s hSe_meas hSe_lo hSe_hi hSx_meas hSx_lo hSx_hi
  unfold effectivePotential elementaryPotential residualPotential
  rw [fullMarginalZ_eq_elemMarginalZ_mul_expect μ_R (S_ext := S_ext) s hSe_meas hSe_lo hSe_hi,
    Real.log_mul (ne_of_gt hZe_pos) (ne_of_gt hE_pos)]
  ring

omit [MeasurableSpace Ω_S] in
/-- `exp (-V_eff(s)) = Z_full(s)` for bounded measurable `S_elem`, `S_ext`. -/
lemma exp_neg_effectivePotential (μ_R : Measure Ω_R) [IsProbabilityMeasure μ_R]
    {S_elem S_ext : Ω_S → Ω_R → ℝ} {m_e M_e m_x M_x : ℝ} (s : Ω_S)
    (hSe_meas : AEStronglyMeasurable (S_elem s) μ_R)
    (hSe_lo : ∀ r, m_e ≤ S_elem s r) (hSe_hi : ∀ r, S_elem s r ≤ M_e)
    (hSx_meas : AEStronglyMeasurable (S_ext s) μ_R)
    (hSx_lo : ∀ r, m_x ≤ S_ext s r) (hSx_hi : ∀ r, S_ext s r ≤ M_x) :
    Real.exp (-effectivePotential μ_R S_elem S_ext s) = fullMarginalZ μ_R S_elem S_ext s := by
  have hZf_pos : 0 < fullMarginalZ μ_R S_elem S_ext s :=
    gibbsZ_pos μ_R (hSe_meas.add hSx_meas)
      (fun r => add_le_add (hSe_lo r) (hSx_lo r))
      (fun r => add_le_add (hSe_hi r) (hSx_hi r))
  unfold effectivePotential
  rw [neg_neg, Real.exp_log hZf_pos]

omit [MeasurableSpace Ω_S] in
/-- `exp (-V_elementary(s)) = Z_elem(s)` for bounded measurable `S_elem`. -/
lemma exp_neg_elementaryPotential (μ_R : Measure Ω_R) [IsProbabilityMeasure μ_R]
    {S_elem : Ω_S → Ω_R → ℝ} {m_e M_e : ℝ} (s : Ω_S)
    (hSe_meas : AEStronglyMeasurable (S_elem s) μ_R)
    (hSe_lo : ∀ r, m_e ≤ S_elem s r) (hSe_hi : ∀ r, S_elem s r ≤ M_e) :
    Real.exp (-elementaryPotential μ_R S_elem s) = elemMarginalZ μ_R S_elem s := by
  have hZe_pos : 0 < elemMarginalZ μ_R S_elem s := gibbsZ_pos μ_R hSe_meas hSe_lo hSe_hi
  unfold elementaryPotential
  rw [neg_neg, Real.exp_log hZe_pos]

/-- **Exact Marginal Partition Function Identity via Fubini:**
    Integrating out the rest-of-lattice variables `r ∈ Ω_R` gives
    `Z_{μ_S × μ_R}(S_elem + S_ext) = Z_{μ_S}(V_eff)`. -/
theorem gibbsZ_prod_eq_marginal_effectivePotential
    (μ_S : Measure Ω_S) (μ_R : Measure Ω_R)
    [IsProbabilityMeasure μ_S] [IsProbabilityMeasure μ_R]
    {S_elem S_ext : Ω_S → Ω_R → ℝ} {m_e M_e m_x M_x : ℝ}
    (hSe_prod : AEStronglyMeasurable (fun p : Ω_S × Ω_R => S_elem p.1 p.2) (μ_S.prod μ_R))
    (hSx_prod : AEStronglyMeasurable (fun p : Ω_S × Ω_R => S_ext p.1 p.2) (μ_S.prod μ_R))
    (hSe_s : ∀ s, AEStronglyMeasurable (S_elem s) μ_R)
    (hSx_s : ∀ s, AEStronglyMeasurable (S_ext s) μ_R)
    (hSe_lo : ∀ s r, m_e ≤ S_elem s r) (hSe_hi : ∀ s r, S_elem s r ≤ M_e)
    (hSx_lo : ∀ s r, m_x ≤ S_ext s r) (hSx_hi : ∀ s r, S_ext s r ≤ M_x) :
    gibbsZ (μ_S.prod μ_R) (fun p => S_elem p.1 p.2 + S_ext p.1 p.2) =
      gibbsZ μ_S (effectivePotential μ_R S_elem S_ext) := by
  have hint : Integrable (fun p : Ω_S × Ω_R => Real.exp (-(S_elem p.1 p.2 + S_ext p.1 p.2)))
      (μ_S.prod μ_R) :=
    integrable_gibbsWeight (μ_S.prod μ_R) (hSe_prod.add hSx_prod)
      (fun p => add_le_add (hSe_lo p.1 p.2) (hSx_lo p.1 p.2))
      (fun p => add_le_add (hSe_hi p.1 p.2) (hSx_hi p.1 p.2))
  unfold gibbsZ
  rw [integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  exact (exp_neg_effectivePotential μ_R s (hSe_s s) (hSe_lo s) (hSe_hi s)
    (hSx_s s) (hSx_lo s) (hSx_hi s)).symm

/-- **Exact Marginal Expectation Identity for 6-Staple Observables:**
    For any `μ_S`-integrable 6-staple observable `f : Ω_S → ℝ`, its expectation under
    the full finite-volume Wilson Gibbs measure on `Ω_S × Ω_R` equals its expectation
    under the 6-staple marginal Gibbs measure with effective potential `V_eff`. -/
theorem gibbsExpect_prod_eq_marginal_effectivePotential
    (μ_S : Measure Ω_S) (μ_R : Measure Ω_R)
    [IsProbabilityMeasure μ_S] [IsProbabilityMeasure μ_R]
    {S_elem S_ext : Ω_S → Ω_R → ℝ} {m_e M_e m_x M_x : ℝ}
    (hSe_prod : AEStronglyMeasurable (fun p : Ω_S × Ω_R => S_elem p.1 p.2) (μ_S.prod μ_R))
    (hSx_prod : AEStronglyMeasurable (fun p : Ω_S × Ω_R => S_ext p.1 p.2) (μ_S.prod μ_R))
    (hSe_s : ∀ s, AEStronglyMeasurable (S_elem s) μ_R)
    (hSx_s : ∀ s, AEStronglyMeasurable (S_ext s) μ_R)
    (hSe_lo : ∀ s r, m_e ≤ S_elem s r) (hSe_hi : ∀ s r, S_elem s r ≤ M_e)
    (hSx_lo : ∀ s r, m_x ≤ S_ext s r) (hSx_hi : ∀ s r, S_ext s r ≤ M_x)
    {f : Ω_S → ℝ} (hf : Integrable f μ_S) :
    gibbsExpect (μ_S.prod μ_R) (fun p => S_elem p.1 p.2 + S_ext p.1 p.2) (fun p => f p.1) =
      gibbsExpect μ_S (effectivePotential μ_R S_elem S_ext) f := by
  have hf_prod : Integrable (fun p : Ω_S × Ω_R => f p.1) (μ_S.prod μ_R) := hf.comp_fst μ_R
  have hnum_int : Integrable
      (fun p : Ω_S × Ω_R => f p.1 * Real.exp (-(S_elem p.1 p.2 + S_ext p.1 p.2)))
      (μ_S.prod μ_R) :=
    integrable_mul_gibbsWeight (μ_S.prod μ_R) (hSe_prod.add hSx_prod)
      (fun p => add_le_add (hSe_lo p.1 p.2) (hSx_lo p.1 p.2))
      (fun p => add_le_add (hSe_hi p.1 p.2) (hSx_hi p.1 p.2)) hf_prod
  unfold gibbsExpect
  rw [gibbsZ_prod_eq_marginal_effectivePotential μ_S μ_R hSe_prod hSx_prod hSe_s hSx_s
    hSe_lo hSe_hi hSx_lo hSx_hi]
  congr 1
  rw [integral_prod _ hnum_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  rw [integral_const_mul,
    exp_neg_effectivePotential μ_R s (hSe_s s) (hSe_lo s) (hSe_hi s)
      (hSx_s s) (hSx_lo s) (hSx_hi s)]
  rfl

/-- **Exact Marginal Variance Identity for 6-Staple Observables:**
    `Var_{full}(f(s)) = Var_{V_eff}(f)`. -/
theorem gibbsVariance_prod_eq_marginal_effectivePotential
    (μ_S : Measure Ω_S) (μ_R : Measure Ω_R)
    [IsProbabilityMeasure μ_S] [IsProbabilityMeasure μ_R]
    {S_elem S_ext : Ω_S → Ω_R → ℝ} {m_e M_e m_x M_x : ℝ}
    (hSe_prod : AEStronglyMeasurable (fun p : Ω_S × Ω_R => S_elem p.1 p.2) (μ_S.prod μ_R))
    (hSx_prod : AEStronglyMeasurable (fun p : Ω_S × Ω_R => S_ext p.1 p.2) (μ_S.prod μ_R))
    (hSe_s : ∀ s, AEStronglyMeasurable (S_elem s) μ_R)
    (hSx_s : ∀ s, AEStronglyMeasurable (S_ext s) μ_R)
    (hSe_lo : ∀ s r, m_e ≤ S_elem s r) (hSe_hi : ∀ s r, S_elem s r ≤ M_e)
    (hSx_lo : ∀ s r, m_x ≤ S_ext s r) (hSx_hi : ∀ s r, S_ext s r ≤ M_x)
    {f : Ω_S → ℝ} (hf : Integrable f μ_S) (hf2 : Integrable (fun s => (f s) ^ 2) μ_S) :
    gibbsVariance (μ_S.prod μ_R) (fun p => S_elem p.1 p.2 + S_ext p.1 p.2) (fun p => f p.1) =
      gibbsVariance μ_S (effectivePotential μ_R S_elem S_ext) f := by
  unfold gibbsVariance
  rw [gibbsExpect_prod_eq_marginal_effectivePotential μ_S μ_R hSe_prod hSx_prod hSe_s hSx_s
    hSe_lo hSe_hi hSx_lo hSx_hi hf]
  set c : ℝ := gibbsExpect μ_S (effectivePotential μ_R S_elem S_ext) f
  have hsq : Integrable (fun s => (f s - c) ^ 2) μ_S := by
    have hexp : (fun s => (f s - c) ^ 2) = fun s => ((f s) ^ 2 - (2 * c) * f s) + c ^ 2 := by
      funext s; ring
    rw [hexp]
    exact (hf2.sub (hf.const_mul (2 * c))).add (integrable_const (c ^ 2))
  exact gibbsExpect_prod_eq_marginal_effectivePotential μ_S μ_R hSe_prod hSx_prod hSe_s hSx_s
    hSe_lo hSe_hi hSx_lo hSx_hi hsq

-- ----------------------------------------------------------------------------
-- Normalized Elementary 6-Staple Marginal Probability Measure `μ_elem`
-- ----------------------------------------------------------------------------

/-- Normalized Gibbs probability measure on `Ω_S` with potential `V : Ω_S → ℝ`
    relative to base probability measure `μ_S`:
    `dμ_V(s) = (exp (-V s) / Z_V) dμ_S(s)`. -/
noncomputable def gibbsProbabilityMeasure (μ_S : Measure Ω_S) (V : Ω_S → ℝ) : Measure Ω_S :=
  μ_S.withDensity (fun s => ENNReal.ofReal (Real.exp (-V s) / gibbsZ μ_S V))

/-- `gibbsProbabilityMeasure μ_S V` is a probability measure for any bounded
    measurable potential `m ≤ V ≤ M`. -/
lemma isProbabilityMeasure_gibbsProbabilityMeasure (μ_S : Measure Ω_S) [IsProbabilityMeasure μ_S]
    {V : Ω_S → ℝ} {m M : ℝ}
    (hV_meas : Measurable V)
    (hV_lo : ∀ s, m ≤ V s) (hV_hi : ∀ s, V s ≤ M) :
    IsProbabilityMeasure (gibbsProbabilityMeasure μ_S V) := by
  have hZ_pos : 0 < gibbsZ μ_S V := gibbsZ_pos μ_S hV_meas.aestronglyMeasurable hV_lo hV_hi
  have hint_w : Integrable (fun s => Real.exp (-V s)) μ_S :=
    integrable_gibbsWeight μ_S hV_meas.aestronglyMeasurable hV_lo hV_hi
  have hint_d : Integrable (fun s => Real.exp (-V s) / gibbsZ μ_S V) μ_S :=
    hint_w.div_const (gibbsZ μ_S V)
  have hnonneg : 0 ≤ᵐ[μ_S] (fun s => Real.exp (-V s) / gibbsZ μ_S V) :=
    Filter.Eventually.of_forall fun s => div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ_pos)
  constructor
  unfold gibbsProbabilityMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint_d hnonneg,
    integral_div]
  change ENNReal.ofReal (gibbsZ μ_S V / gibbsZ μ_S V) = 1
  rw [div_self (ne_of_gt hZ_pos), ENNReal.ofReal_one]

/-- Exact integration identity for `gibbsProbabilityMeasure μ_S V`:
    `∫ s, g s ∂(gibbsProbabilityMeasure μ_S V) = gibbsExpect μ_S V g`. -/
theorem integral_gibbsProbabilityMeasure (μ_S : Measure Ω_S) [IsProbabilityMeasure μ_S]
    {V : Ω_S → ℝ} {m M : ℝ}
    (hV_meas : Measurable V)
    (hV_lo : ∀ s, m ≤ V s) (hV_hi : ∀ s, V s ≤ M) (g : Ω_S → ℝ) :
    ∫ s, g s ∂(gibbsProbabilityMeasure μ_S V) = gibbsExpect μ_S V g := by
  have hZ_pos : 0 < gibbsZ μ_S V := gibbsZ_pos μ_S hV_meas.aestronglyMeasurable hV_lo hV_hi
  have hdens_meas : Measurable (fun s => ENNReal.ofReal (Real.exp (-V s) / gibbsZ μ_S V)) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((Real.continuous_exp.measurable.comp hV_meas.neg).div_const (gibbsZ μ_S V))
  unfold gibbsProbabilityMeasure gibbsExpect
  rw [integral_withDensity_eq_integral_toReal_smul hdens_meas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hsimp : (fun s => (ENNReal.ofReal (Real.exp (-V s) / gibbsZ μ_S V)).toReal • g s) =
      fun s => (g s * Real.exp (-V s)) / gibbsZ μ_S V := by
    funext s
    rw [ENNReal.toReal_ofReal (div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ_pos)),
      smul_eq_mul]
    ring
  rw [hsimp, integral_div]

/-- Integrability transfer between `μ_S` and `gibbsProbabilityMeasure μ_S V` for bounded `V`. -/
lemma integrable_gibbsProbabilityMeasure_of_integrable (μ_S : Measure Ω_S) [IsProbabilityMeasure μ_S]
    {V : Ω_S → ℝ} {m M : ℝ}
    (hV_meas : Measurable V)
    (hV_lo : ∀ s, m ≤ V s) (hV_hi : ∀ s, V s ≤ M)
    {g : Ω_S → ℝ} (hg : Integrable g μ_S) :
    Integrable g (gibbsProbabilityMeasure μ_S V) := by
  have hZ_pos : 0 < gibbsZ μ_S V := gibbsZ_pos μ_S hV_meas.aestronglyMeasurable hV_lo hV_hi
  have hdens_meas : Measurable (fun s => ENNReal.ofReal (Real.exp (-V s) / gibbsZ μ_S V)) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((Real.continuous_exp.measurable.comp hV_meas.neg).div_const (gibbsZ μ_S V))
  unfold gibbsProbabilityMeasure
  rw [integrable_withDensity_iff hdens_meas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hsimp : (fun s => g s * (ENNReal.ofReal (Real.exp (-V s) / gibbsZ μ_S V)).toReal) =
      fun s => (g s * Real.exp (-V s)) / gibbsZ μ_S V := by
    funext s
    rw [ENNReal.toReal_ofReal (div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ_pos))]
    ring
  rw [hsimp]
  exact (integrable_mul_gibbsWeight μ_S hV_meas.aestronglyMeasurable hV_lo hV_hi hg).div_const _

/-- **Exact Chained-Tilting Identity for Gibbs Expectations:**
    Tilting `gibbsProbabilityMeasure μ_S V₁` by `V₂` yields the exact same expectation
    as tilting `μ_S` directly by `V₁ + V₂`. -/
theorem gibbsExpect_gibbsProbabilityMeasure_eq_add (μ_S : Measure Ω_S) [IsProbabilityMeasure μ_S]
    {V₁ V₂ : Ω_S → ℝ} {m₁ M₁ : ℝ}
    (hV₁_meas : Measurable V₁) (hV₁_lo : ∀ s, m₁ ≤ V₁ s) (hV₁_hi : ∀ s, V₁ s ≤ M₁)
    (g : Ω_S → ℝ) :
    gibbsExpect (gibbsProbabilityMeasure μ_S V₁) V₂ g =
      gibbsExpect μ_S (fun s => V₁ s + V₂ s) g := by
  have hZ₁_pos : 0 < gibbsZ μ_S V₁ := gibbsZ_pos μ_S hV₁_meas.aestronglyMeasurable hV₁_lo hV₁_hi
  have hZ₁_ne : gibbsZ μ_S V₁ ≠ 0 := ne_of_gt hZ₁_pos
  unfold gibbsExpect gibbsZ
  rw [integral_gibbsProbabilityMeasure μ_S hV₁_meas hV₁_lo hV₁_hi,
    integral_gibbsProbabilityMeasure μ_S hV₁_meas hV₁_lo hV₁_hi]
  unfold gibbsExpect
  have hnum : (fun s => g s * Real.exp (-V₂ s) * Real.exp (-V₁ s)) =
      fun s => g s * Real.exp (-(V₁ s + V₂ s)) := by
    funext s
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hden : (fun s => Real.exp (-V₂ s) * Real.exp (-V₁ s)) =
      fun s => Real.exp (-(V₁ s + V₂ s)) := by
    funext s
    rw [← Real.exp_add]
    congr 1; ring
  rw [hnum, hden, div_div_div_cancel_right₀ hZ₁_ne]

/-- **Exact Chained-Tilting Identity for Gibbs Variance:**
    `Var_{(μ_V₁)_V₂}(f) = Var_{μ_{V₁ + V₂}}(f)`. -/
theorem gibbsVariance_gibbsProbabilityMeasure_eq_add (μ_S : Measure Ω_S) [IsProbabilityMeasure μ_S]
    {V₁ V₂ : Ω_S → ℝ} {m₁ M₁ : ℝ}
    (hV₁_meas : Measurable V₁) (hV₁_lo : ∀ s, m₁ ≤ V₁ s) (hV₁_hi : ∀ s, V₁ s ≤ M₁)
    (f : Ω_S → ℝ) :
    gibbsVariance (gibbsProbabilityMeasure μ_S V₁) V₂ f =
      gibbsVariance μ_S (fun s => V₁ s + V₂ s) f := by
  unfold gibbsVariance
  rw [gibbsExpect_gibbsProbabilityMeasure_eq_add μ_S hV₁_meas hV₁_lo hV₁_hi,
    gibbsExpect_gibbsProbabilityMeasure_eq_add μ_S hV₁_meas hV₁_lo hV₁_hi]

/-- **Exact Chained-Tilting Identity for Gibbs Relative Entropy:**
    `Ent_{(μ_V₁)_V₂}(g) = Ent_{μ_{V₁ + V₂}}(g)`. -/
theorem gibbsRelEntropy_gibbsProbabilityMeasure_eq_add (μ_S : Measure Ω_S) [IsProbabilityMeasure μ_S]
    {V₁ V₂ : Ω_S → ℝ} {m₁ M₁ : ℝ}
    (hV₁_meas : Measurable V₁) (hV₁_lo : ∀ s, m₁ ≤ V₁ s) (hV₁_hi : ∀ s, V₁ s ≤ M₁)
    (g : Ω_S → ℝ) :
    gibbsRelEntropy (gibbsProbabilityMeasure μ_S V₁) V₂ g =
      gibbsRelEntropy μ_S (fun s => V₁ s + V₂ s) g := by
  unfold gibbsRelEntropy
  rw [gibbsExpect_gibbsProbabilityMeasure_eq_add μ_S hV₁_meas hV₁_lo hV₁_hi,
    gibbsExpect_gibbsProbabilityMeasure_eq_add μ_S hV₁_meas hV₁_lo hV₁_hi]

/-- The elementary 6-staple marginal probability measure `μ_elem` on `Ω_S`:
    `dμ_elem(s) = (exp (-V_elementary s) / Z_elem_S) dμ_S(s)`. -/
noncomputable def elementaryMarginalMeasure (μ_S : Measure Ω_S) (μ_R : Measure Ω_R)
    (S_elem : Ω_S → Ω_R → ℝ) : Measure Ω_S :=
  gibbsProbabilityMeasure μ_S (elementaryPotential μ_R S_elem)

omit [MeasurableSpace Ω_S] in
/-- Pointwise bounds on `elementaryPotential`: `m_e ≤ V_elementary(s) ≤ M_e`. -/
lemma elementaryPotential_bounds (μ_R : Measure Ω_R) [IsProbabilityMeasure μ_R]
    {S_elem : Ω_S → Ω_R → ℝ} {m_e M_e : ℝ} (s : Ω_S)
    (hSe_meas : AEStronglyMeasurable (S_elem s) μ_R)
    (hSe_lo : ∀ r, m_e ≤ S_elem s r) (hSe_hi : ∀ r, S_elem s r ≤ M_e) :
    m_e ≤ elementaryPotential μ_R S_elem s ∧ elementaryPotential μ_R S_elem s ≤ M_e := by
  have hb := gibbsZ_bounds μ_R hSe_meas hSe_lo hSe_hi
  unfold elementaryPotential elemMarginalZ
  constructor
  · have hlog : Real.log (gibbsZ μ_R (S_elem s)) ≤ -m_e := by
      have h := Real.log_le_log (gibbsZ_pos μ_R hSe_meas hSe_lo hSe_hi) hb.2
      rwa [Real.log_exp] at h
    linarith
  · have hlog : -M_e ≤ Real.log (gibbsZ μ_R (S_elem s)) := by
      have h := Real.log_le_log (Real.exp_pos (-M_e)) hb.1
      rwa [Real.log_exp] at h
    linarith

/-- **Full Wilson 6-Staple Marginal = `R_Λ`-Perturbed Elementary Marginal (Expectation):** -/
theorem gibbsExpect_elementaryMarginal_residual_eq_full
    (μ_S : Measure Ω_S) (μ_R : Measure Ω_R)
    [IsProbabilityMeasure μ_S] [IsProbabilityMeasure μ_R]
    {S_elem S_ext : Ω_S → Ω_R → ℝ} {m_e M_e m_x M_x : ℝ}
    (hVe_meas : Measurable (elementaryPotential μ_R S_elem))
    (hSe_prod : AEStronglyMeasurable (fun p : Ω_S × Ω_R => S_elem p.1 p.2) (μ_S.prod μ_R))
    (hSx_prod : AEStronglyMeasurable (fun p : Ω_S × Ω_R => S_ext p.1 p.2) (μ_S.prod μ_R))
    (hSe_s : ∀ s, AEStronglyMeasurable (S_elem s) μ_R)
    (hSx_s : ∀ s, AEStronglyMeasurable (S_ext s) μ_R)
    (hSe_lo : ∀ s r, m_e ≤ S_elem s r) (hSe_hi : ∀ s r, S_elem s r ≤ M_e)
    (hSx_lo : ∀ s r, m_x ≤ S_ext s r) (hSx_hi : ∀ s r, S_ext s r ≤ M_x)
    {f : Ω_S → ℝ} (hf : Integrable f μ_S) :
    gibbsExpect (elementaryMarginalMeasure μ_S μ_R S_elem)
      (residualPotential μ_R S_elem S_ext) f =
    gibbsExpect (μ_S.prod μ_R) (fun p => S_elem p.1 p.2 + S_ext p.1 p.2) (fun p => f p.1) := by
  have hVe_lo : ∀ s, m_e ≤ elementaryPotential μ_R S_elem s :=
    fun s => (elementaryPotential_bounds μ_R s (hSe_s s) (hSe_lo s) (hSe_hi s)).1
  have hVe_hi : ∀ s, elementaryPotential μ_R S_elem s ≤ M_e :=
    fun s => (elementaryPotential_bounds μ_R s (hSe_s s) (hSe_lo s) (hSe_hi s)).2
  unfold elementaryMarginalMeasure
  rw [gibbsExpect_gibbsProbabilityMeasure_eq_add μ_S hVe_meas hVe_lo hVe_hi]
  have hdecomp : (fun s => elementaryPotential μ_R S_elem s + residualPotential μ_R S_elem S_ext s) =
      effectivePotential μ_R S_elem S_ext := by
    funext s
    exact (effectivePotential_eq_add_residual μ_R s (hSe_s s) (hSe_lo s) (hSe_hi s)
      (hSx_s s) (hSx_lo s) (hSx_hi s)).symm
  rw [hdecomp,
    gibbsExpect_prod_eq_marginal_effectivePotential μ_S μ_R hSe_prod hSx_prod hSe_s hSx_s
      hSe_lo hSe_hi hSx_lo hSx_hi hf]

/-- **Full Wilson 6-Staple Marginal = `R_Λ`-Perturbed Elementary Marginal (Variance):** -/
theorem gibbsVariance_elementaryMarginal_residual_eq_full
    (μ_S : Measure Ω_S) (μ_R : Measure Ω_R)
    [IsProbabilityMeasure μ_S] [IsProbabilityMeasure μ_R]
    {S_elem S_ext : Ω_S → Ω_R → ℝ} {m_e M_e m_x M_x : ℝ}
    (hVe_meas : Measurable (elementaryPotential μ_R S_elem))
    (hSe_prod : AEStronglyMeasurable (fun p : Ω_S × Ω_R => S_elem p.1 p.2) (μ_S.prod μ_R))
    (hSx_prod : AEStronglyMeasurable (fun p : Ω_S × Ω_R => S_ext p.1 p.2) (μ_S.prod μ_R))
    (hSe_s : ∀ s, AEStronglyMeasurable (S_elem s) μ_R)
    (hSx_s : ∀ s, AEStronglyMeasurable (S_ext s) μ_R)
    (hSe_lo : ∀ s r, m_e ≤ S_elem s r) (hSe_hi : ∀ s r, S_elem s r ≤ M_e)
    (hSx_lo : ∀ s r, m_x ≤ S_ext s r) (hSx_hi : ∀ s r, S_ext s r ≤ M_x)
    {f : Ω_S → ℝ} (hf : Integrable f μ_S) (hf2 : Integrable (fun s => (f s) ^ 2) μ_S) :
    gibbsVariance (elementaryMarginalMeasure μ_S μ_R S_elem)
      (residualPotential μ_R S_elem S_ext) f =
    gibbsVariance (μ_S.prod μ_R) (fun p => S_elem p.1 p.2 + S_ext p.1 p.2) (fun p => f p.1) := by
  have hVe_lo : ∀ s, m_e ≤ elementaryPotential μ_R S_elem s :=
    fun s => (elementaryPotential_bounds μ_R s (hSe_s s) (hSe_lo s) (hSe_hi s)).1
  have hVe_hi : ∀ s, elementaryPotential μ_R S_elem s ≤ M_e :=
    fun s => (elementaryPotential_bounds μ_R s (hSe_s s) (hSe_lo s) (hSe_hi s)).2
  unfold elementaryMarginalMeasure
  rw [gibbsVariance_gibbsProbabilityMeasure_eq_add μ_S hVe_meas hVe_lo hVe_hi]
  have hdecomp : (fun s => elementaryPotential μ_R S_elem s + residualPotential μ_R S_elem S_ext s) =
      effectivePotential μ_R S_elem S_ext := by
    funext s
    exact (effectivePotential_eq_add_residual μ_R s (hSe_s s) (hSe_lo s) (hSe_hi s)
      (hSx_s s) (hSx_lo s) (hSx_hi s)).symm
  rw [hdecomp,
    gibbsVariance_prod_eq_marginal_effectivePotential μ_S μ_R hSe_prod hSx_prod hSe_s hSx_s
      hSe_lo hSe_hi hSx_lo hSx_hi hf hf2]

end EffectivePotentialDecomposition

-- ============================================================================
-- 2. Exact Enclosure, Jensen, Bulk-Decoupling & Holley–Stroock Bounds on `R_Λ`
-- ============================================================================

section ResidualPotentialBounds

variable {Ω_S Ω_R : Type*} [MeasurableSpace Ω_S] [MeasurableSpace Ω_R]

omit [MeasurableSpace Ω_S] in
/-- **Pointwise Enclosure of the Residual Effective Potential `R_Λ`:**
    If `m_x ≤ S_ext s r ≤ M_x` for all rest-of-lattice configurations `r ∈ Ω_R`, then
    `m_x ≤ R_Λ(s) ≤ M_x` uniformly in the rest-of-lattice measure and integration variables. -/
theorem residualPotential_bounds (μ_R : Measure Ω_R) [IsProbabilityMeasure μ_R]
    {S_elem S_ext : Ω_S → Ω_R → ℝ} {m_e M_e m_x M_x : ℝ} (s : Ω_S)
    (hSe_meas : AEStronglyMeasurable (S_elem s) μ_R)
    (hSe_lo : ∀ r, m_e ≤ S_elem s r) (hSe_hi : ∀ r, S_elem s r ≤ M_e)
    (hSx_meas : AEStronglyMeasurable (S_ext s) μ_R)
    (hSx_lo : ∀ r, m_x ≤ S_ext s r) (hSx_hi : ∀ r, S_ext s r ≤ M_x) :
    m_x ≤ residualPotential μ_R S_elem S_ext s ∧
      residualPotential μ_R S_elem S_ext s ≤ M_x := by
  have hZe_pos : 0 < gibbsZ μ_R (S_elem s) := gibbsZ_pos μ_R hSe_meas hSe_lo hSe_hi
  have hw_e : Integrable (fun r => Real.exp (-S_elem s r)) μ_R :=
    integrable_gibbsWeight μ_R hSe_meas hSe_lo hSe_hi
  have hw_x : Integrable (fun r => Real.exp (-S_ext s r)) μ_R :=
    integrable_gibbsWeight μ_R hSx_meas hSx_lo hSx_hi
  have hmul_int : Integrable (fun r => Real.exp (-S_ext s r) * Real.exp (-S_elem s r)) μ_R :=
    integrable_mul_gibbsWeight μ_R hSe_meas hSe_lo hSe_hi hw_x
  have hE_lo : Real.exp (-M_x) ≤ gibbsExpect μ_R (S_elem s) (fun r => Real.exp (-S_ext s r)) := by
    unfold gibbsExpect
    have hnum : ∫ r, Real.exp (-M_x) * Real.exp (-S_elem s r) ∂μ_R ≤
        ∫ r, Real.exp (-S_ext s r) * Real.exp (-S_elem s r) ∂μ_R :=
      integral_mono (hw_e.const_mul (Real.exp (-M_x))) hmul_int fun r =>
        mul_le_mul_of_nonneg_right (gibbsWeight_bounds hSx_lo hSx_hi r).1
          (le_of_lt (Real.exp_pos _))
    rw [integral_const_mul] at hnum
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hZe_pos)
    change Real.exp (-M_x) * gibbsZ μ_R (S_elem s) / gibbsZ μ_R (S_elem s) ≤ _ at hdiv
    rwa [mul_div_cancel_right₀ _ (ne_of_gt hZe_pos)] at hdiv
  have hE_hi : gibbsExpect μ_R (S_elem s) (fun r => Real.exp (-S_ext s r)) ≤ Real.exp (-m_x) := by
    unfold gibbsExpect
    have hnum : ∫ r, Real.exp (-S_ext s r) * Real.exp (-S_elem s r) ∂μ_R ≤
        ∫ r, Real.exp (-m_x) * Real.exp (-S_elem s r) ∂μ_R :=
      integral_mono hmul_int (hw_e.const_mul (Real.exp (-m_x))) fun r =>
        mul_le_mul_of_nonneg_right (gibbsWeight_bounds hSx_lo hSx_hi r).2
          (le_of_lt (Real.exp_pos _))
    rw [integral_const_mul] at hnum
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hZe_pos)
    change _ ≤ Real.exp (-m_x) * gibbsZ μ_R (S_elem s) / gibbsZ μ_R (S_elem s) at hdiv
    rwa [mul_div_cancel_right₀ _ (ne_of_gt hZe_pos)] at hdiv
  have hE_pos : 0 < gibbsExpect μ_R (S_elem s) (fun r => Real.exp (-S_ext s r)) :=
    lt_of_lt_of_le (Real.exp_pos (-M_x)) hE_lo
  unfold residualPotential
  constructor
  · have hlog := Real.log_le_log hE_pos hE_hi
    rw [Real.log_exp] at hlog
    linarith
  · have hlog := Real.log_le_log (Real.exp_pos (-M_x)) hE_lo
    rw [Real.log_exp] at hlog
    linarith

omit [MeasurableSpace Ω_S] in
/-- **Uniform Oscillation Bound:** `osc(R_Λ) ≤ osc(S_ext) = M_x - m_x`. -/
theorem residualPotential_osc_le (μ_R : Measure Ω_R) [IsProbabilityMeasure μ_R]
    {S_elem S_ext : Ω_S → Ω_R → ℝ} {m_e M_e m_x M_x : ℝ} (s₁ s₂ : Ω_S)
    (hSe₁ : AEStronglyMeasurable (S_elem s₁) μ_R)
    (hSe₂ : AEStronglyMeasurable (S_elem s₂) μ_R)
    (hSe_lo : ∀ s r, m_e ≤ S_elem s r) (hSe_hi : ∀ s r, S_elem s r ≤ M_e)
    (hSx₁ : AEStronglyMeasurable (S_ext s₁) μ_R)
    (hSx₂ : AEStronglyMeasurable (S_ext s₂) μ_R)
    (hSx_lo : ∀ s r, m_x ≤ S_ext s r) (hSx_hi : ∀ s r, S_ext s r ≤ M_x) :
    residualPotential μ_R S_elem S_ext s₁ - residualPotential μ_R S_elem S_ext s₂ ≤ M_x - m_x := by
  have hb₁ := residualPotential_bounds μ_R s₁ hSe₁ (hSe_lo s₁) (hSe_hi s₁) hSx₁ (hSx_lo s₁) (hSx_hi s₁)
  have hb₂ := residualPotential_bounds μ_R s₂ hSe₂ (hSe_lo s₂) (hSe_hi s₂) hSx₂ (hSx_lo s₂) (hSx_hi s₂)
  linarith

omit [MeasurableSpace Ω_S] in
/-- **Exact Gibbs–Bogoliubov / Jensen Upper Bound on `R_Λ`:**
    `R_Λ(s) ≤ E_{elem|s}[S_ext(s, ·)]`
    (proved directly from `1 + x ≤ exp x`). -/
theorem residualPotential_le_expect (μ_R : Measure Ω_R) [IsProbabilityMeasure μ_R]
    {S_elem S_ext : Ω_S → Ω_R → ℝ} {m_e M_e m_x M_x : ℝ} (s : Ω_S)
    (hSe_meas : AEStronglyMeasurable (S_elem s) μ_R)
    (hSe_lo : ∀ r, m_e ≤ S_elem s r) (hSe_hi : ∀ r, S_elem s r ≤ M_e)
    (hSx_meas : AEStronglyMeasurable (S_ext s) μ_R)
    (hSx_lo : ∀ r, m_x ≤ S_ext s r) (hSx_hi : ∀ r, S_ext s r ≤ M_x) :
    residualPotential μ_R S_elem S_ext s ≤ gibbsExpect μ_R (S_elem s) (S_ext s) := by
  have hZe_pos : 0 < gibbsZ μ_R (S_elem s) := gibbsZ_pos μ_R hSe_meas hSe_lo hSe_hi
  have hZe_ne : gibbsZ μ_R (S_elem s) ≠ 0 := ne_of_gt hZe_pos
  set μ_bar : ℝ := gibbsExpect μ_R (S_elem s) (S_ext s)
  have hw_e : Integrable (fun r => Real.exp (-S_elem s r)) μ_R :=
    integrable_gibbsWeight μ_R hSe_meas hSe_lo hSe_hi
  have hSx_int : Integrable (S_ext s) μ_R := by
    refine (integrable_const (max |m_x| |M_x|)).mono' hSx_meas (Filter.Eventually.of_forall fun r => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [hSx_lo r, neg_abs_le m_x, le_max_left |m_x| |M_x|]
    · linarith [hSx_hi r, le_abs_self M_x, le_max_right |m_x| |M_x|]
  have hSxw_int : Integrable (fun r => S_ext s r * Real.exp (-S_elem s r)) μ_R :=
    integrable_mul_gibbsWeight μ_R hSe_meas hSe_lo hSe_hi hSx_int
  have hw_x : Integrable (fun r => Real.exp (-S_ext s r)) μ_R :=
    integrable_gibbsWeight μ_R hSx_meas hSx_lo hSx_hi
  have hexpw_int : Integrable (fun r => Real.exp (-S_ext s r) * Real.exp (-S_elem s r)) μ_R :=
    integrable_mul_gibbsWeight μ_R hSe_meas hSe_lo hSe_hi hw_x
  -- Pointwise tangent-line inequality: `exp (-μ_bar) * (1 - (S_ext s r - μ_bar)) ≤ exp (-S_ext s r)`
  have hpt : ∀ r,
      (Real.exp (-μ_bar) * (1 - (S_ext s r - μ_bar))) * Real.exp (-S_elem s r) ≤
        Real.exp (-S_ext s r) * Real.exp (-S_elem s r) := by
    intro r
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
    have h1 := Real.add_one_le_exp (-(S_ext s r - μ_bar))
    have h2 : Real.exp (-μ_bar) * (1 - (S_ext s r - μ_bar)) ≤
        Real.exp (-μ_bar) * Real.exp (-(S_ext s r - μ_bar)) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (Real.exp_pos _))
    rw [← Real.exp_add] at h2
    have harg : -μ_bar + -(S_ext s r - μ_bar) = -S_ext s r := by ring
    rwa [harg] at h2
  have hlhs_eq : (fun r => (Real.exp (-μ_bar) * (1 - (S_ext s r - μ_bar))) * Real.exp (-S_elem s r)) =
      fun r => (Real.exp (-μ_bar) * (1 + μ_bar)) * Real.exp (-S_elem s r) -
        Real.exp (-μ_bar) * (S_ext s r * Real.exp (-S_elem s r)) := by
    funext r; ring
  have hlhs_int : Integrable
      (fun r => (Real.exp (-μ_bar) * (1 - (S_ext s r - μ_bar))) * Real.exp (-S_elem s r)) μ_R := by
    rw [hlhs_eq]
    exact (hw_e.const_mul _).sub (hSxw_int.const_mul _)
  have hint_le := integral_mono hlhs_int hexpw_int hpt
  rw [hlhs_eq, integral_sub (hw_e.const_mul _) (hSxw_int.const_mul _),
    integral_const_mul, integral_const_mul] at hint_le
  have hS_int_eq : ∫ r, S_ext s r * Real.exp (-S_elem s r) ∂μ_R = μ_bar * gibbsZ μ_R (S_elem s) := by
    unfold μ_bar gibbsExpect
    field_simp [hZe_ne]
  change (Real.exp (-μ_bar) * (1 + μ_bar)) * gibbsZ μ_R (S_elem s) -
      Real.exp (-μ_bar) * (∫ r, S_ext s r * Real.exp (-S_elem s r) ∂μ_R) ≤
    ∫ r, Real.exp (-S_ext s r) * Real.exp (-S_elem s r) ∂μ_R at hint_le
  rw [hS_int_eq] at hint_le
  have hsimp : Real.exp (-μ_bar) * gibbsZ μ_R (S_elem s) ≤
      ∫ r, Real.exp (-S_ext s r) * Real.exp (-S_elem s r) ∂μ_R := by linarith
  have hdiv := div_le_div_of_nonneg_right hsimp (le_of_lt hZe_pos)
  rw [mul_div_cancel_right₀ _ hZe_ne] at hdiv
  have hlog := Real.log_le_log (Real.exp_pos (-μ_bar)) hdiv
  rw [Real.log_exp] at hlog
  unfold residualPotential gibbsExpect
  linarith

omit [MeasurableSpace Ω_S] in
/-- **Exact Bulk-Decoupling Theorem (Volume-Uniform Elimination of `O(|Λ|)` Bulk Plaquettes):**
    When the elementary action splits as `S_elem(s, r) = V_0(s) + S_bulk(r)` (where `S_bulk(r)`
    collects ALL `O(|Λ|)` bulk plaquettes not touching the 6 staples `s`), the staple-only
    potential `V_0(s)` cancels identically from `R_Λ(s)`:
    `R_Λ(s) = -log E_{bulk}[exp (-S_ext(s, ·))]`. -/
theorem residualPotential_bulk_decoupled_eq (μ_R : Measure Ω_R) [IsProbabilityMeasure μ_R]
    {V_0 : Ω_S → ℝ} {S_bulk : Ω_R → ℝ} {S_ext : Ω_S → Ω_R → ℝ}
    (s : Ω_S) :
    residualPotential μ_R (fun s' r => V_0 s' + S_bulk r) S_ext s =
      -Real.log (gibbsExpect μ_R S_bulk (fun r => Real.exp (-S_ext s r))) := by
  unfold residualPotential gibbsExpect gibbsZ
  have hnum : (fun r => Real.exp (-S_ext s r) * Real.exp (-(V_0 s + S_bulk r))) =
      fun r => Real.exp (-V_0 s) * (Real.exp (-S_ext s r) * Real.exp (-S_bulk r)) := by
    funext r
    have h1 : Real.exp (-(V_0 s + S_bulk r)) = Real.exp (-V_0 s) * Real.exp (-S_bulk r) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1]; ring
  have hden : (fun r => Real.exp (-(V_0 s + S_bulk r))) =
      fun r => Real.exp (-V_0 s) * Real.exp (-S_bulk r) := by
    funext r
    rw [← Real.exp_add]; congr 1; ring
  rw [hnum, hden, integral_const_mul, integral_const_mul,
    mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos (-V_0 s)))]

omit [MeasurableSpace Ω_S] in
/-- **Volume- and Boundary-Condition-Uniform Enclosure under Bulk Decoupling:**
    The enclosure `m_x ≤ R_Λ(s) ≤ M_x` depends ONLY on the external boundary-plaquette
    coupling `S_ext(s, r)` and is completely independent of the `O(|Λ|)` bulk action
    `S_bulk(r)` (even if `S_bulk` grows linearly with lattice volume `|Λ|`). -/
theorem residualPotential_bulk_decoupled_bounds (μ_R : Measure Ω_R) [IsProbabilityMeasure μ_R]
    {V_0 : Ω_S → ℝ} {S_bulk : Ω_R → ℝ} {S_ext : Ω_S → Ω_R → ℝ}
    {m_b M_b m_x M_x : ℝ} (s : Ω_S)
    (hSb_meas : AEStronglyMeasurable S_bulk μ_R)
    (hSb_lo : ∀ r, m_b ≤ S_bulk r) (hSb_hi : ∀ r, S_bulk r ≤ M_b)
    (hSx_meas : AEStronglyMeasurable (S_ext s) μ_R)
    (hSx_lo : ∀ r, m_x ≤ S_ext s r) (hSx_hi : ∀ r, S_ext s r ≤ M_x) :
    m_x ≤ residualPotential μ_R (fun s' r => V_0 s' + S_bulk r) S_ext s ∧
      residualPotential μ_R (fun s' r => V_0 s' + S_bulk r) S_ext s ≤ M_x := by
  exact residualPotential_bounds μ_R (S_elem := fun s' r => V_0 s' + S_bulk r) (S_ext := S_ext)
    (m_e := V_0 s + m_b) (M_e := V_0 s + M_b) s
    (aestronglyMeasurable_const.add hSb_meas)
    (fun r => add_le_add le_rfl (hSb_lo r))
    (fun r => add_le_add le_rfl (hSb_hi r))
    hSx_meas hSx_lo hSx_hi

omit [MeasurableSpace Ω_S] in
/-- **M-Plaquette External Wilson Interaction Bounds on `R_Λ`:**
    When `S_ext(s, r) = -β * ∑_{p : Fin M} trExt p s r` consists of `M` external
    plaquettes with normalized traces `-1 ≤ trExt p s r ≤ 1` and `0 ≤ β`,
    `-β * M ≤ R_Λ(s) ≤ β * M` (so `osc(R_Λ) ≤ 2 * β * M`) uniformly in `|Λ|`. -/
theorem wilsonExternalAction_residual_bounds (μ_R : Measure Ω_R) [IsProbabilityMeasure μ_R]
    {M : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {S_elem : Ω_S → Ω_R → ℝ} {trExt : Fin M → Ω_S → Ω_R → ℝ}
    {m_e M_e : ℝ} (s : Ω_S)
    (hSe_meas : AEStronglyMeasurable (S_elem s) μ_R)
    (hSe_lo : ∀ r, m_e ≤ S_elem s r) (hSe_hi : ∀ r, S_elem s r ≤ M_e)
    (htr_meas : ∀ p, AEStronglyMeasurable (trExt p s) μ_R)
    (htr_lo : ∀ p r, -1 ≤ trExt p s r) (htr_hi : ∀ p r, trExt p s r ≤ 1) :
    -(β * (M : ℝ)) ≤
        residualPotential μ_R S_elem (fun s' r => wilsonBlockAction β (fun p => trExt p s') r) s ∧
      residualPotential μ_R S_elem (fun s' r => wilsonBlockAction β (fun p => trExt p s') r) s ≤
        β * (M : ℝ) := by
  exact residualPotential_bounds μ_R s hSe_meas hSe_lo hSe_hi
    (wilsonBlockAction_aestronglyMeasurable μ_R β htr_meas)
    (fun r => (wilsonBlockAction_bounds hβ htr_lo htr_hi r).1)
    (fun r => (wilsonBlockAction_bounds hβ htr_lo htr_hi r).2)

/-- **Full Six-Staple Wilson Marginal Spectral Gap Perturbation (Holley–Stroock):**
    If the elementary 6-staple marginal `μ_elem` satisfies the spectral gap inequality
    with gap `Λ_elem > 0` (`Var_{μ_elem}(f) ≤ (1 / Λ_elem) * E_{μ_elem}[Γf]`) and
    `m_R ≤ R_Λ(s) ≤ M_R` for all `s`, then the FULL (abstract product-model) 6-staple marginal
    on `Ω_S × Ω_R` satisfies the spectral gap inequality with perturbed gap
    `Λ_6^{full} ≥ exp (-(M_R - m_R)) * Λ_elem`. -/
theorem sixStaple_full_poincare_holley_stroock
    (μ_S : Measure Ω_S) (μ_R : Measure Ω_R)
    [IsProbabilityMeasure μ_S] [IsProbabilityMeasure μ_R]
    {S_elem S_ext : Ω_S → Ω_R → ℝ} {m_e M_e m_x M_x m_R M_R Λ_elem : ℝ}
    {f Γf : Ω_S → ℝ}
    (hΛ : 0 < Λ_elem)
    (hVe_meas : Measurable (elementaryPotential μ_R S_elem))
    (hR_meas : AEStronglyMeasurable (residualPotential μ_R S_elem S_ext)
      (elementaryMarginalMeasure μ_S μ_R S_elem))
    (hR_lo : ∀ s, m_R ≤ residualPotential μ_R S_elem S_ext s)
    (hR_hi : ∀ s, residualPotential μ_R S_elem S_ext s ≤ M_R)
    (hSe_prod : AEStronglyMeasurable (fun p : Ω_S × Ω_R => S_elem p.1 p.2) (μ_S.prod μ_R))
    (hSx_prod : AEStronglyMeasurable (fun p : Ω_S × Ω_R => S_ext p.1 p.2) (μ_S.prod μ_R))
    (hSe_s : ∀ s, AEStronglyMeasurable (S_elem s) μ_R)
    (hSx_s : ∀ s, AEStronglyMeasurable (S_ext s) μ_R)
    (hSe_lo : ∀ s r, m_e ≤ S_elem s r) (hSe_hi : ∀ s r, S_elem s r ≤ M_e)
    (hSx_lo : ∀ s r, m_x ≤ S_ext s r) (hSx_hi : ∀ s r, S_ext s r ≤ M_x)
    (hf : Integrable f μ_S) (hf2 : Integrable (fun s => (f s) ^ 2) μ_S)
    (hΓ : Integrable Γf μ_S) (hΓ_nn : ∀ s, 0 ≤ Γf s)
    (hPI_elem : probVariance (elementaryMarginalMeasure μ_S μ_R S_elem) f ≤
      (1 / Λ_elem) * ∫ s, Γf s ∂(elementaryMarginalMeasure μ_S μ_R S_elem)) :
    gibbsVariance (μ_S.prod μ_R) (fun p => S_elem p.1 p.2 + S_ext p.1 p.2) (fun p => f p.1) ≤
      (1 / (Real.exp (-(M_R - m_R)) * Λ_elem)) *
        gibbsExpect (μ_S.prod μ_R) (fun p => S_elem p.1 p.2 + S_ext p.1 p.2) (fun p => Γf p.1) := by
  have hVe_lo : ∀ s, m_e ≤ elementaryPotential μ_R S_elem s :=
    fun s => (elementaryPotential_bounds μ_R s (hSe_s s) (hSe_lo s) (hSe_hi s)).1
  have hVe_hi : ∀ s, elementaryPotential μ_R S_elem s ≤ M_e :=
    fun s => (elementaryPotential_bounds μ_R s (hSe_s s) (hSe_lo s) (hSe_hi s)).2
  letI : IsProbabilityMeasure (elementaryMarginalMeasure μ_S μ_R S_elem) :=
    isProbabilityMeasure_gibbsProbabilityMeasure μ_S hVe_meas hVe_lo hVe_hi
  have hf_elem : Integrable f (elementaryMarginalMeasure μ_S μ_R S_elem) :=
    integrable_gibbsProbabilityMeasure_of_integrable μ_S hVe_meas hVe_lo hVe_hi hf
  have hf2_elem : Integrable (fun s => (f s) ^ 2) (elementaryMarginalMeasure μ_S μ_R S_elem) :=
    integrable_gibbsProbabilityMeasure_of_integrable μ_S hVe_meas hVe_lo hVe_hi hf2
  have hΓ_elem : Integrable Γf (elementaryMarginalMeasure μ_S μ_R S_elem) :=
    integrable_gibbsProbabilityMeasure_of_integrable μ_S hVe_meas hVe_lo hVe_hi hΓ
  have hhs := holley_stroock_poincare (elementaryMarginalMeasure μ_S μ_R S_elem)
    hR_meas hR_lo hR_hi (by positivity) hf_elem hf2_elem hΓ_elem hΓ_nn hPI_elem
  rw [gibbsVariance_elementaryMarginal_residual_eq_full μ_S μ_R hVe_meas hSe_prod hSx_prod
    hSe_s hSx_s hSe_lo hSe_hi hSx_lo hSx_hi hf hf2,
    gibbsExpect_elementaryMarginal_residual_eq_full μ_S μ_R hVe_meas hSe_prod hSx_prod
    hSe_s hSx_s hSe_lo hSe_hi hSx_lo hSx_hi hΓ] at hhs
  have hconst : (1 / Λ_elem) * Real.exp (M_R - m_R) =
      1 / (Real.exp (-(M_R - m_R)) * Λ_elem) := by
    rw [Real.exp_neg]
    field_simp [ne_of_gt hΛ, ne_of_gt (Real.exp_pos (M_R - m_R))]
  rwa [hconst] at hhs

/-- **Full Six-Staple Wilson Marginal Log-Sobolev Perturbation (Holley–Stroock):**
    If `μ_elem` satisfies LSI with constant `C_LSI ≥ 0` and `m_R ≤ R_Λ(s) ≤ M_R`, then
    the full (abstract product-model) 6-staple marginal satisfies LSI with constant `C_LSI * exp (M_R - m_R)`. -/
theorem sixStaple_full_lsi_holley_stroock
    (μ_S : Measure Ω_S) (μ_R : Measure Ω_R)
    [IsProbabilityMeasure μ_S] [IsProbabilityMeasure μ_R]
    {S_elem S_ext : Ω_S → Ω_R → ℝ} {m_e M_e m_x M_x m_R M_R C_LSI : ℝ}
    {g Γg : Ω_S → ℝ}
    (hC : 0 ≤ C_LSI)
    (hVe_meas : Measurable (elementaryPotential μ_R S_elem))
    (hR_meas : AEStronglyMeasurable (residualPotential μ_R S_elem S_ext)
      (elementaryMarginalMeasure μ_S μ_R S_elem))
    (hR_lo : ∀ s, m_R ≤ residualPotential μ_R S_elem S_ext s)
    (hR_hi : ∀ s, residualPotential μ_R S_elem S_ext s ≤ M_R)
    (hSe_s : ∀ s, AEStronglyMeasurable (S_elem s) μ_R)
    (hSx_s : ∀ s, AEStronglyMeasurable (S_ext s) μ_R)
    (hSe_lo : ∀ s r, m_e ≤ S_elem s r) (hSe_hi : ∀ s r, S_elem s r ≤ M_e)
    (hSx_lo : ∀ s r, m_x ≤ S_ext s r) (hSx_hi : ∀ s r, S_ext s r ≤ M_x)
    (hg_nn : ∀ s, 0 ≤ g s)
    (hg : Integrable g μ_S) (hglog : Integrable (fun s => g s * Real.log (g s)) μ_S)
    (hΓ : Integrable Γg μ_S) (hΓ_nn : ∀ s, 0 ≤ Γg s)
    (hLSI_elem : relEntropy (elementaryMarginalMeasure μ_S μ_R S_elem) g ≤
      C_LSI * ∫ s, Γg s ∂(elementaryMarginalMeasure μ_S μ_R S_elem)) :
    gibbsRelEntropy μ_S (effectivePotential μ_R S_elem S_ext) g ≤
      (C_LSI * Real.exp (M_R - m_R)) *
        gibbsExpect μ_S (effectivePotential μ_R S_elem S_ext) Γg := by
  have hVe_lo : ∀ s, m_e ≤ elementaryPotential μ_R S_elem s :=
    fun s => (elementaryPotential_bounds μ_R s (hSe_s s) (hSe_lo s) (hSe_hi s)).1
  have hVe_hi : ∀ s, elementaryPotential μ_R S_elem s ≤ M_e :=
    fun s => (elementaryPotential_bounds μ_R s (hSe_s s) (hSe_lo s) (hSe_hi s)).2
  letI : IsProbabilityMeasure (elementaryMarginalMeasure μ_S μ_R S_elem) :=
    isProbabilityMeasure_gibbsProbabilityMeasure μ_S hVe_meas hVe_lo hVe_hi
  have hg_elem : Integrable g (elementaryMarginalMeasure μ_S μ_R S_elem) :=
    integrable_gibbsProbabilityMeasure_of_integrable μ_S hVe_meas hVe_lo hVe_hi hg
  have hglog_elem : Integrable (fun s => g s * Real.log (g s))
      (elementaryMarginalMeasure μ_S μ_R S_elem) :=
    integrable_gibbsProbabilityMeasure_of_integrable μ_S hVe_meas hVe_lo hVe_hi hglog
  have hΓ_elem : Integrable Γg (elementaryMarginalMeasure μ_S μ_R S_elem) :=
    integrable_gibbsProbabilityMeasure_of_integrable μ_S hVe_meas hVe_lo hVe_hi hΓ
  have hhs := holley_stroock_lsi (elementaryMarginalMeasure μ_S μ_R S_elem)
    hR_meas hR_lo hR_hi hC hg_nn hg_elem hglog_elem hΓ_elem hΓ_nn hLSI_elem
  have hdecomp : (fun s => elementaryPotential μ_R S_elem s + residualPotential μ_R S_elem S_ext s) =
      effectivePotential μ_R S_elem S_ext := by
    funext s
    exact (effectivePotential_eq_add_residual μ_R s (hSe_s s) (hSe_lo s) (hSe_hi s)
      (hSx_s s) (hSx_lo s) (hSx_hi s)).symm
  unfold elementaryMarginalMeasure at hhs
  rw [gibbsRelEntropy_gibbsProbabilityMeasure_eq_add μ_S hVe_meas hVe_lo hVe_hi,
    gibbsExpect_gibbsProbabilityMeasure_eq_add μ_S hVe_meas hVe_lo hVe_hi, hdecomp] at hhs
  exact hhs

/-- **M-Plaquette Specialization of `sixStaple_full_poincare_holley_stroock`:**
    For `M` external plaquettes bounded in `[-β, β]`, the full 6-staple marginal clears
    spectral gap `exp (-2 * β * M) * Λ_elem` uniformly in `|Λ|` and boundary conditions. -/
theorem sixStaple_full_poincare_M_plaquettes
    (μ_S : Measure Ω_S) (μ_R : Measure Ω_R)
    [IsProbabilityMeasure μ_S] [IsProbabilityMeasure μ_R]
    {M : ℕ} {β m_e M_e Λ_elem : ℝ} (hβ : 0 ≤ β) (hΛ : 0 < Λ_elem)
    {S_elem : Ω_S → Ω_R → ℝ} {trExt : Fin M → Ω_S → Ω_R → ℝ}
    {f Γf : Ω_S → ℝ}
    (hVe_meas : Measurable (elementaryPotential μ_R S_elem))
    (hR_meas : AEStronglyMeasurable
      (residualPotential μ_R S_elem (fun s r => wilsonBlockAction β (fun p => trExt p s) r))
      (elementaryMarginalMeasure μ_S μ_R S_elem))
    (hSe_prod : AEStronglyMeasurable (fun p : Ω_S × Ω_R => S_elem p.1 p.2) (μ_S.prod μ_R))
    (htr_prod : ∀ p, AEStronglyMeasurable (fun q : Ω_S × Ω_R => trExt p q.1 q.2) (μ_S.prod μ_R))
    (hSe_s : ∀ s, AEStronglyMeasurable (S_elem s) μ_R)
    (htr_s : ∀ p s, AEStronglyMeasurable (trExt p s) μ_R)
    (hSe_lo : ∀ s r, m_e ≤ S_elem s r) (hSe_hi : ∀ s r, S_elem s r ≤ M_e)
    (htr_lo : ∀ p s r, -1 ≤ trExt p s r) (htr_hi : ∀ p s r, trExt p s r ≤ 1)
    (hf : Integrable f μ_S) (hf2 : Integrable (fun s => (f s) ^ 2) μ_S)
    (hΓ : Integrable Γf μ_S) (hΓ_nn : ∀ s, 0 ≤ Γf s)
    (hPI_elem : probVariance (elementaryMarginalMeasure μ_S μ_R S_elem) f ≤
      (1 / Λ_elem) * ∫ s, Γf s ∂(elementaryMarginalMeasure μ_S μ_R S_elem)) :
    gibbsVariance (μ_S.prod μ_R)
      (fun p => S_elem p.1 p.2 + wilsonBlockAction β (fun q => trExt q p.1) p.2)
      (fun p => f p.1) ≤
      (1 / (Real.exp (-(2 * β * (M : ℝ))) * Λ_elem)) *
        gibbsExpect (μ_S.prod μ_R)
          (fun p => S_elem p.1 p.2 + wilsonBlockAction β (fun q => trExt q p.1) p.2)
          (fun p => Γf p.1) := by
  have hSx_prod : AEStronglyMeasurable
      (fun p : Ω_S × Ω_R => wilsonBlockAction β (fun q => trExt q p.1) p.2) (μ_S.prod μ_R) := by
    unfold wilsonBlockAction
    exact (Finset.aestronglyMeasurable_fun_sum Finset.univ fun p _ => htr_prod p).const_mul (-β)
  have hSx_s : ∀ s, AEStronglyMeasurable
      (fun r => wilsonBlockAction β (fun q => trExt q s) r) μ_R :=
    fun s => wilsonBlockAction_aestronglyMeasurable μ_R β (fun p => htr_s p s)
  have hR_lo : ∀ s, -(β * (M : ℝ)) ≤
      residualPotential μ_R S_elem (fun s' r => wilsonBlockAction β (fun q => trExt q s') r) s :=
    fun s => (wilsonExternalAction_residual_bounds μ_R hβ s (hSe_s s) (hSe_lo s) (hSe_hi s)
      (fun p => htr_s p s) (fun p r => htr_lo p s r) (fun p r => htr_hi p s r)).1
  have hR_hi : ∀ s,
      residualPotential μ_R S_elem (fun s' r => wilsonBlockAction β (fun q => trExt q s') r) s ≤
        β * (M : ℝ) :=
    fun s => (wilsonExternalAction_residual_bounds μ_R hβ s (hSe_s s) (hSe_lo s) (hSe_hi s)
      (fun p => htr_s p s) (fun p r => htr_lo p s r) (fun p r => htr_hi p s r)).2
  have h := sixStaple_full_poincare_holley_stroock μ_S μ_R hΛ hVe_meas hR_meas hR_lo hR_hi
    hSe_prod hSx_prod hSe_s hSx_s hSe_lo hSe_hi
    (fun s r => (wilsonBlockAction_bounds hβ (fun p r' => htr_lo p s r')
      (fun p r' => htr_hi p s r') r).1)
    (fun s r => (wilsonBlockAction_bounds hβ (fun p r' => htr_lo p s r')
      (fun p r' => htr_hi p s r') r).2)
    hf hf2 hΓ hΓ_nn hPI_elem
  have hosc : β * (M : ℝ) - -(β * (M : ℝ)) = 2 * β * (M : ℝ) := by ring
  rwa [hosc] at h

end ResidualPotentialBounds

-- ============================================================================
-- 3. Exact First-Derivative and Cross-Hessian Covariance Representation of `R_Λ`
-- ============================================================================

section CrossHessianCovariance

variable {Ω_R : Type*} [MeasurableSpace Ω_R]

/-- Conditional covariance under the Gibbs measure `(ν, V)`:
    `Cov_V(A, B) = E_V[A * B] - E_V[A] * E_V[B]`. -/
noncomputable def gibbsCov (ν : Measure Ω_R) (V A B : Ω_R → ℝ) : ℝ :=
  gibbsExpect ν V (fun r => A r * B r) - gibbsExpect ν V A * gibbsExpect ν V B

/-- **Centered Representation of Gibbs Covariance:**
    `Cov_V(A, B) = E_V[(A - E_V[A]) * (B - E_V[B])]`. -/
theorem gibbsCov_eq_expect_centered (ν : Measure Ω_R) [IsProbabilityMeasure ν]
    {V A B : Ω_R → ℝ} {m M : ℝ}
    (hV_meas : AEStronglyMeasurable V ν)
    (hV_lo : ∀ r, m ≤ V r) (hV_hi : ∀ r, V r ≤ M)
    (hA : Integrable A ν) (hB : Integrable B ν)
    (hAB : Integrable (fun r => A r * B r) ν) :
    gibbsCov ν V A B =
      gibbsExpect ν V (fun r => (A r - gibbsExpect ν V A) * (B r - gibbsExpect ν V B)) := by
  set a : ℝ := gibbsExpect ν V A
  set b : ℝ := gibbsExpect ν V B
  have hZ_ne : gibbsZ ν V ≠ 0 := ne_of_gt (gibbsZ_pos ν hV_meas hV_lo hV_hi)
  have hw := integrable_gibbsWeight ν hV_meas hV_lo hV_hi
  have hAw := integrable_mul_gibbsWeight ν hV_meas hV_lo hV_hi hA
  have hBw := integrable_mul_gibbsWeight ν hV_meas hV_lo hV_hi hB
  have hABw := integrable_mul_gibbsWeight ν hV_meas hV_lo hV_hi hAB
  unfold gibbsCov gibbsExpect
  have hexp : (fun r => (A r - a) * (B r - b) * Real.exp (-V r)) =
      fun r => ((A r * B r * Real.exp (-V r) - b * (A r * Real.exp (-V r))) -
        a * (B r * Real.exp (-V r))) + (a * b) * Real.exp (-V r) := by
    funext r; ring
  rw [hexp]
  have h1 : Integrable (fun r => b * (A r * Real.exp (-V r))) ν := hAw.const_mul b
  have h2 : Integrable (fun r => A r * B r * Real.exp (-V r) - b * (A r * Real.exp (-V r))) ν :=
    hABw.sub h1
  have h3 : Integrable (fun r => a * (B r * Real.exp (-V r))) ν := hBw.const_mul a
  have h4 : Integrable (fun r => (A r * B r * Real.exp (-V r) - b * (A r * Real.exp (-V r))) -
      a * (B r * Real.exp (-V r))) ν := h2.sub h3
  have h5 : Integrable (fun r => (a * b) * Real.exp (-V r)) ν := hw.const_mul (a * b)
  rw [integral_add h4 h5, integral_sub h2 h3, integral_sub hABw h1,
    integral_const_mul, integral_const_mul, integral_const_mul]
  change _ = ((∫ r, A r * B r * Real.exp (-V r) ∂ν) -
      b * (∫ r, A r * Real.exp (-V r) ∂ν) -
      a * (∫ r, B r * Real.exp (-V r) ∂ν) + (a * b) * gibbsZ ν V) / gibbsZ ν V
  have ha_def : ∫ r, A r * Real.exp (-V r) ∂ν = a * gibbsZ ν V := by
    unfold a gibbsExpect; field_simp [hZ_ne]
  have hb_def : ∫ r, B r * Real.exp (-V r) ∂ν = b * gibbsZ ν V := by
    unfold b gibbsExpect; field_simp [hZ_ne]
  rw [ha_def, hb_def]
  field_simp [hZ_ne]
  ring

/-- `Cov_V(A, A) = Var_V(A)`. -/
theorem gibbsCov_self_eq_variance (ν : Measure Ω_R) [IsProbabilityMeasure ν]
    {V A : Ω_R → ℝ} {m M : ℝ}
    (hV_meas : AEStronglyMeasurable V ν)
    (hV_lo : ∀ r, m ≤ V r) (hV_hi : ∀ r, V r ≤ M)
    (hA : Integrable A ν) (hA2 : Integrable (fun r => (A r) ^ 2) ν) :
    gibbsCov ν V A A = gibbsVariance ν V A := by
  have hAA : Integrable (fun r => A r * A r) ν := by
    simpa [sq] using hA2
  rw [gibbsCov_eq_expect_centered ν hV_meas hV_lo hV_hi hA hA hAA]
  unfold gibbsVariance
  congr 1; funext r; ring

/-- **Cauchy–Schwarz Inequality for Gibbs Covariance:**
    `(Cov_V(A, B))^2 ≤ Var_V(A) * Var_V(B)`. -/
theorem sq_gibbsCov_le_mul_variance (ν : Measure Ω_R) [IsProbabilityMeasure ν]
    {V A B : Ω_R → ℝ} {m M : ℝ}
    (hV_meas : AEStronglyMeasurable V ν)
    (hV_lo : ∀ r, m ≤ V r) (hV_hi : ∀ r, V r ≤ M)
    (hA : Integrable A ν) (hA2 : Integrable (fun r => (A r) ^ 2) ν)
    (hB : Integrable B ν) (hB2 : Integrable (fun r => (B r) ^ 2) ν)
    (hAB : Integrable (fun r => A r * B r) ν) :
    (gibbsCov ν V A B) ^ 2 ≤ gibbsVariance ν V A * gibbsVariance ν V B := by
  set a : ℝ := gibbsExpect ν V A
  set b : ℝ := gibbsExpect ν V B
  set vA : ℝ := gibbsVariance ν V A
  set vB : ℝ := gibbsVariance ν V B
  set cAB : ℝ := gibbsCov ν V A B
  have hZ_pos : 0 < gibbsZ ν V := gibbsZ_pos ν hV_meas hV_lo hV_hi
  have hZ_ne : gibbsZ ν V ≠ 0 := ne_of_gt hZ_pos
  have hw := integrable_gibbsWeight ν hV_meas hV_lo hV_hi
  have hAw := integrable_mul_gibbsWeight ν hV_meas hV_lo hV_hi hA
  have hA2w := integrable_mul_gibbsWeight ν hV_meas hV_lo hV_hi hA2
  have hBw := integrable_mul_gibbsWeight ν hV_meas hV_lo hV_hi hB
  have hB2w := integrable_mul_gibbsWeight ν hV_meas hV_lo hV_hi hB2
  have hABw := integrable_mul_gibbsWeight ν hV_meas hV_lo hV_hi hAB
  -- For every `t : ℝ`, `0 ≤ E_V[((A - a) - t * (B - b))^2] = vA - 2 * t * cAB + t^2 * vB`
  have hquad : ∀ t : ℝ, 0 ≤ vA - 2 * t * cAB + t ^ 2 * vB := by
    intro t
    have hnn : 0 ≤ gibbsExpect ν V (fun r => ((A r - a) - t * (B r - b)) ^ 2) :=
      gibbsExpect_nonneg ν hV_meas hV_lo hV_hi (fun r => sq_nonneg _)
    have hA_c : Integrable (fun r => (A r - a) ^ 2 * Real.exp (-V r)) ν := by
      have hexp : (fun r => (A r - a) ^ 2 * Real.exp (-V r)) =
          fun r => ((A r) ^ 2 * Real.exp (-V r) - (2 * a) * (A r * Real.exp (-V r))) +
            a ^ 2 * Real.exp (-V r) := by funext r; ring
      rw [hexp]; exact (hA2w.sub (hAw.const_mul _)).add (hw.const_mul _)
    have hB_c : Integrable (fun r => (B r - b) ^ 2 * Real.exp (-V r)) ν := by
      have hexp : (fun r => (B r - b) ^ 2 * Real.exp (-V r)) =
          fun r => ((B r) ^ 2 * Real.exp (-V r) - (2 * b) * (B r * Real.exp (-V r))) +
            b ^ 2 * Real.exp (-V r) := by funext r; ring
      rw [hexp]; exact (hB2w.sub (hBw.const_mul _)).add (hw.const_mul _)
    have hAB_c : Integrable (fun r => (A r - a) * (B r - b) * Real.exp (-V r)) ν := by
      have hexp : (fun r => (A r - a) * (B r - b) * Real.exp (-V r)) =
          fun r => ((A r * B r * Real.exp (-V r) - b * (A r * Real.exp (-V r))) -
            a * (B r * Real.exp (-V r))) + (a * b) * Real.exp (-V r) := by funext r; ring
      rw [hexp]; exact ((hABw.sub (hAw.const_mul _)).sub (hBw.const_mul _)).add (hw.const_mul _)
    have hexp_t : (fun r => ((A r - a) - t * (B r - b)) ^ 2 * Real.exp (-V r)) =
        fun r => ((A r - a) ^ 2 * Real.exp (-V r) -
          (2 * t) * ((A r - a) * (B r - b) * Real.exp (-V r))) +
          t ^ 2 * ((B r - b) ^ 2 * Real.exp (-V r)) := by
      funext r; ring
    have heq : gibbsExpect ν V (fun r => ((A r - a) - t * (B r - b)) ^ 2) =
        vA - 2 * t * cAB + t ^ 2 * vB := by
      rw [show cAB = gibbsExpect ν V (fun r => (A r - a) * (B r - b)) from
        gibbsCov_eq_expect_centered ν hV_meas hV_lo hV_hi hA hB hAB]
      unfold vA vB gibbsVariance gibbsExpect
      have hsub_t : Integrable (fun r => (A r - a) ^ 2 * Real.exp (-V r) -
          (2 * t) * ((A r - a) * (B r - b) * Real.exp (-V r))) ν :=
        hA_c.sub (hAB_c.const_mul (2 * t))
      have hmul_t : Integrable (fun r => t ^ 2 * ((B r - b) ^ 2 * Real.exp (-V r))) ν :=
        hB_c.const_mul (t ^ 2)
      rw [hexp_t, integral_add hsub_t hmul_t, integral_sub hA_c (hAB_c.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
      change ((∫ r, (A r - a) ^ 2 * Real.exp (-V r) ∂ν) -
          2 * t * (∫ r, (A r - a) * (B r - b) * Real.exp (-V r) ∂ν) +
          t ^ 2 * (∫ r, (B r - b) ^ 2 * Real.exp (-V r) ∂ν)) / gibbsZ ν V =
        (∫ r, (A r - a) ^ 2 * Real.exp (-V r) ∂ν) / gibbsZ ν V -
          2 * t * ((∫ r, (A r - a) * (B r - b) * Real.exp (-V r) ∂ν) / gibbsZ ν V) +
          t ^ 2 * ((∫ r, (B r - b) ^ 2 * Real.exp (-V r) ∂ν) / gibbsZ ν V)
      field_simp [hZ_ne]
    linarith
  have hvB_nn : 0 ≤ vB := gibbsExpect_nonneg ν hV_meas hV_lo hV_hi (fun _ => sq_nonneg _)
  rcases eq_or_lt_of_le hvB_nn with hvB0 | hvB_pos
  · -- If `vB = 0`, then `0 ≤ vA - 2 * t * cAB` for all `t`, forcing `cAB = 0`.
    have hc0 : cAB = 0 := by
      by_contra hne
      have h := hquad ((vA + 1) / (2 * cAB))
      rw [← hvB0] at h
      have hmul : 2 * ((vA + 1) / (2 * cAB)) * cAB = vA + 1 := by
        field_simp [hne]
      linarith
    rw [hc0, ← hvB0]; simp
  · have h := hquad (cAB / vB)
    have hsimp : vA - 2 * (cAB / vB) * cAB + (cAB / vB) ^ 2 * vB =
        (vA * vB - cAB ^ 2) / vB := by
      field_simp [ne_of_gt hvB_pos]; ring
    rw [hsimp] at h
    rcases div_nonneg_iff.mp h with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- **Square-Root Cauchy–Schwarz Bound:** `|Cov_V(A, B)| ≤ √(Var_V(A) * Var_V(B))`. -/
theorem abs_gibbsCov_le_sqrt_mul_variance (ν : Measure Ω_R) [IsProbabilityMeasure ν]
    {V A B : Ω_R → ℝ} {m M : ℝ}
    (hV_meas : AEStronglyMeasurable V ν)
    (hV_lo : ∀ r, m ≤ V r) (hV_hi : ∀ r, V r ≤ M)
    (hA : Integrable A ν) (hA2 : Integrable (fun r => (A r) ^ 2) ν)
    (hB : Integrable B ν) (hB2 : Integrable (fun r => (B r) ^ 2) ν)
    (hAB : Integrable (fun r => A r * B r) ν) :
    |gibbsCov ν V A B| ≤ Real.sqrt (gibbsVariance ν V A * gibbsVariance ν V B) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_gibbsCov_le_mul_variance ν hV_meas hV_lo hV_hi hA hA2 hB hB2 hAB)

/-- **Popoviciu Variance Bound under a Gibbs Measure:**
    If `m_A ≤ A r ≤ M_A`, then `Var_V(A) ≤ ((M_A - m_A) / 2)^2`. -/
theorem gibbsVariance_le_popoviciu (ν : Measure Ω_R) [IsProbabilityMeasure ν]
    {V A : Ω_R → ℝ} {m M m_A M_A : ℝ}
    (hV_meas : AEStronglyMeasurable V ν)
    (hV_lo : ∀ r, m ≤ V r) (hV_hi : ∀ r, V r ≤ M)
    (hA : Integrable A ν) (hA2 : Integrable (fun r => (A r) ^ 2) ν)
    (hA_lo : ∀ r, m_A ≤ A r) (hA_hi : ∀ r, A r ≤ M_A) :
    gibbsVariance ν V A ≤ ((M_A - m_A) / 2) ^ 2 := by
  set c : ℝ := (m_A + M_A) / 2
  have h1 := gibbsVariance_le_sq_sub ν hV_meas hV_lo hV_hi A c hA hA2
  have hZ_pos : 0 < gibbsZ ν V := gibbsZ_pos ν hV_meas hV_lo hV_hi
  have hw := integrable_gibbsWeight ν hV_meas hV_lo hV_hi
  have hAw := integrable_mul_gibbsWeight ν hV_meas hV_lo hV_hi hA
  have hA2w := integrable_mul_gibbsWeight ν hV_meas hV_lo hV_hi hA2
  have hsqw : Integrable (fun r => (A r - c) ^ 2 * Real.exp (-V r)) ν := by
    have hexp : (fun r => (A r - c) ^ 2 * Real.exp (-V r)) =
        fun r => ((A r) ^ 2 * Real.exp (-V r) - (2 * c) * (A r * Real.exp (-V r))) +
          c ^ 2 * Real.exp (-V r) := by funext r; ring
    rw [hexp]; exact (hA2w.sub (hAw.const_mul _)).add (hw.const_mul _)
  have h2 : gibbsExpect ν V (fun r => (A r - c) ^ 2) ≤ ((M_A - m_A) / 2) ^ 2 := by
    unfold gibbsExpect
    have hnum : ∫ r, (A r - c) ^ 2 * Real.exp (-V r) ∂ν ≤
        ∫ r, ((M_A - m_A) / 2) ^ 2 * Real.exp (-V r) ∂ν := by
      refine integral_mono hsqw (hw.const_mul _) fun r =>
        mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
      have habs : |A r - c| ≤ (M_A - m_A) / 2 := by
        rw [abs_le]
        dsimp only [c]
        constructor <;> linarith [hA_lo r, hA_hi r]
      have hsq_le : |A r - c| ^ 2 ≤ ((M_A - m_A) / 2) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (A r - c), hA_lo r, hA_hi r]) habs
      simpa [sq_abs] using hsq_le
    rw [integral_const_mul] at hnum
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hZ_pos)
    change _ ≤ ((M_A - m_A) / 2) ^ 2 * gibbsZ ν V / gibbsZ ν V at hdiv
    rwa [mul_div_cancel_right₀ _ (ne_of_gt hZ_pos)] at hdiv
  linarith

/-- **Popoviciu Covariance Bound under a Gibbs Measure:**
    `|Cov_V(A, B)| ≤ (M_A - m_A) * (M_B - m_B) / 4`. -/
theorem abs_gibbsCov_le_popoviciu (ν : Measure Ω_R) [IsProbabilityMeasure ν]
    {V A B : Ω_R → ℝ} {m M m_A M_A m_B M_B : ℝ}
    (hV_meas : AEStronglyMeasurable V ν)
    (hV_lo : ∀ r, m ≤ V r) (hV_hi : ∀ r, V r ≤ M)
    (hA : Integrable A ν) (hA2 : Integrable (fun r => (A r) ^ 2) ν)
    (hB : Integrable B ν) (hB2 : Integrable (fun r => (B r) ^ 2) ν)
    (hAB : Integrable (fun r => A r * B r) ν)
    (hA_lo : ∀ r, m_A ≤ A r) (hA_hi : ∀ r, A r ≤ M_A)
    (hB_lo : ∀ r, m_B ≤ B r) (hB_hi : ∀ r, B r ≤ M_B)
    (hmA : m_A ≤ M_A) (hmB : m_B ≤ M_B) :
    |gibbsCov ν V A B| ≤ (M_A - m_A) * (M_B - m_B) / 4 := by
  have hvA := gibbsVariance_le_popoviciu ν hV_meas hV_lo hV_hi hA hA2 hA_lo hA_hi
  have hvB := gibbsVariance_le_popoviciu ν hV_meas hV_lo hV_hi hB hB2 hB_lo hB_hi
  have hvA_nn : 0 ≤ gibbsVariance ν V A :=
    gibbsExpect_nonneg ν hV_meas hV_lo hV_hi (fun _ => sq_nonneg _)
  have hcs := abs_gibbsCov_le_sqrt_mul_variance ν hV_meas hV_lo hV_hi hA hA2 hB hB2 hAB
  have hprod : gibbsVariance ν V A * gibbsVariance ν V B ≤
      (((M_A - m_A) * (M_B - m_B)) / 4) ^ 2 := by
    have h := mul_le_mul hvA hvB
      (gibbsExpect_nonneg ν hV_meas hV_lo hV_hi (fun _ => sq_nonneg _))
      (sq_nonneg _)
    have heq : ((M_A - m_A) / 2) ^ 2 * ((M_B - m_B) / 2) ^ 2 =
        (((M_A - m_A) * (M_B - m_B)) / 4) ^ 2 := by ring
    linarith
  have hsqrt := Real.sqrt_le_sqrt hprod
  rw [Real.sqrt_sq (by nlinarith)] at hsqrt
  linarith

-- ----------------------------------------------------------------------------
-- Exact First Derivative & Mixed-Partial Cross-Hessian of the Free Energy `R_Λ`
-- ----------------------------------------------------------------------------

/-- Parameterized free energy `F(t) = -log ∫ r, exp (-S t r) ∂ν`. -/
noncomputable def freeEnergy (ν : Measure Ω_R) (S : ℝ → Ω_R → ℝ) (t : ℝ) : ℝ :=
  -Real.log (gibbsZ ν (S t))

/-- **Exact First Derivative of `R_Λ` (Leibniz Rule under the Integral Sign):**
    For a locally dominated differentiable family of external actions `S(t, r)` with
    derivative `dS(t, r)`,
    `d/dt (-log ∫ exp (-S(t, r)) dν) |_{t₀} = E_{rest|t₀}[dS(t₀, ·)]`. -/
theorem hasDerivAt_freeEnergy (ν : Measure Ω_R) [IsProbabilityMeasure ν]
    {S dS : ℝ → Ω_R → ℝ} {s : Set ℝ} {t₀ m M : ℝ} {bound : Ω_R → ℝ}
    (hs : s ∈ 𝓝 t₀)
    (hS_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (S t) ν)
    (hS_lo : ∀ t ∈ s, ∀ r, m ≤ S t r) (hS_hi : ∀ t ∈ s, ∀ r, S t r ≤ M)
    (hdS_meas : AEStronglyMeasurable (dS t₀) ν)
    (hdiff : ∀ᵐ r ∂ν, ∀ t ∈ s, HasDerivAt (fun u => S u r) (dS t r) t)
    (hbound : ∀ᵐ r ∂ν, ∀ t ∈ s, ‖(-dS t r) * Real.exp (-S t r)‖ ≤ bound r)
    (hbound_int : Integrable bound ν) :
    HasDerivAt (freeEnergy ν S) (gibbsExpect ν (S t₀) (dS t₀)) t₀ := by
  have ht₀ : t₀ ∈ s := mem_of_mem_nhds hs
  have hS_t₀_meas : AEStronglyMeasurable (S t₀) ν := hS_meas.self_of_nhds
  have hZ_pos : 0 < gibbsZ ν (S t₀) := gibbsZ_pos ν hS_t₀_meas (hS_lo t₀ ht₀) (hS_hi t₀ ht₀)
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun r => Real.exp (-S t r)) ν :=
    hS_meas.mono fun t ht => Real.continuous_exp.comp_aestronglyMeasurable ht.neg
  have hF_int : Integrable (fun r => Real.exp (-S t₀ r)) ν :=
    integrable_gibbsWeight ν hS_t₀_meas (hS_lo t₀ ht₀) (hS_hi t₀ ht₀)
  have hF'_meas : AEStronglyMeasurable (fun r => (-dS t₀ r) * Real.exp (-S t₀ r)) ν :=
    hdS_meas.neg.mul (Real.continuous_exp.comp_aestronglyMeasurable hS_t₀_meas.neg)
  have hF_diff : ∀ᵐ r ∂ν, ∀ t ∈ s,
      HasDerivAt (fun u => Real.exp (-S u r)) ((-dS t r) * Real.exp (-S t r)) t := by
    filter_upwards [hdiff] with r hr t ht
    have h1 : HasDerivAt (fun u => -S u r) (-dS t r) t := (hr t ht).neg
    have h2 : HasDerivAt (fun u => Real.exp (-S u r)) (Real.exp (-S t r) * (-dS t r)) t :=
      h1.exp
    simpa [mul_comm] using h2
  have hZ_deriv : HasDerivAt (fun t => gibbsZ ν (S t))
      (∫ r, (-dS t₀ r) * Real.exp (-S t₀ r) ∂ν) t₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
      hbound hbound_int hF_diff).2
  have hlog_deriv : HasDerivAt (fun t => -Real.log (gibbsZ ν (S t)))
      (-((∫ r, (-dS t₀ r) * Real.exp (-S t₀ r) ∂ν) / gibbsZ ν (S t₀))) t₀ :=
    (hZ_deriv.log (ne_of_gt hZ_pos)).neg
  have hneg : -((∫ r, (-dS t₀ r) * Real.exp (-S t₀ r) ∂ν) / gibbsZ ν (S t₀)) =
      gibbsExpect ν (S t₀) (dS t₀) := by
    unfold gibbsExpect
    have hfn : (fun r => (-dS t₀ r) * Real.exp (-S t₀ r)) =
        fun r => -(dS t₀ r * Real.exp (-S t₀ r)) := by
      funext r; ring
    rw [hfn, integral_neg, neg_div, neg_neg]
  rwa [hneg] at hlog_deriv

/-- **Exact Mixed-Partial / Cross-Hessian Covariance Representation of `R_Λ`:**
    Differentiating the first partial derivative `∂_i R_Λ(u) = E_{rest|u}[∂_i S_ext(u, ·)]`
    with respect to a second staple coordinate `u` (along `s_j`) gives the exact identity:
    $$\frac{\partial^2 R_\Lambda}{\partial s_j \partial s_i}
      = E_{\text{rest}|s}[\partial_j \partial_i S_{\text{ext}}]
        - \mathrm{Cov}_{\text{rest}|s}(\partial_i S_{\text{ext}}, \partial_j S_{\text{ext}}).$$
    Equivalently,
    `-(∂_j ∂_i R_Λ) = Cov_{rest|s}(∂_i S_ext, ∂_j S_ext) - E_{rest|s}[∂_j ∂_i S_ext]`. -/
theorem hasDerivAt_firstDeriv_eq_expect_sub_cov (ν : Measure Ω_R) [IsProbabilityMeasure ν]
    {S diS djS djiS : ℝ → Ω_R → ℝ} {s : Set ℝ} {u₀ m M : ℝ} {boundZ boundN : Ω_R → ℝ}
    (hs : s ∈ 𝓝 u₀)
    (hS_meas : ∀ᶠ u in 𝓝 u₀, AEStronglyMeasurable (S u) ν)
    (hdiS_meas : ∀ᶠ u in 𝓝 u₀, AEStronglyMeasurable (diS u) ν)
    (hS_lo : ∀ u ∈ s, ∀ r, m ≤ S u r) (hS_hi : ∀ u ∈ s, ∀ r, S u r ≤ M)
    (hdiS_int : Integrable (diS u₀) ν)
    (hdjS_meas : AEStronglyMeasurable (djS u₀) ν)
    (hdjiS_meas : AEStronglyMeasurable (djiS u₀) ν)
    (hdjiS_int : Integrable (djiS u₀) ν)
    (hprod_int : Integrable (fun r => diS u₀ r * djS u₀ r) ν)
    (hdiffS : ∀ᵐ r ∂ν, ∀ u ∈ s, HasDerivAt (fun v => S v r) (djS u r) u)
    (hdiffDi : ∀ᵐ r ∂ν, ∀ u ∈ s, HasDerivAt (fun v => diS v r) (djiS u r) u)
    (hboundZ : ∀ᵐ r ∂ν, ∀ u ∈ s, ‖(-djS u r) * Real.exp (-S u r)‖ ≤ boundZ r)
    (hboundZ_int : Integrable boundZ ν)
    (hboundN : ∀ᵐ r ∂ν, ∀ u ∈ s,
      ‖(djiS u r - diS u r * djS u r) * Real.exp (-S u r)‖ ≤ boundN r)
    (hboundN_int : Integrable boundN ν) :
    HasDerivAt (fun u => gibbsExpect ν (S u) (diS u))
      (gibbsExpect ν (S u₀) (djiS u₀) - gibbsCov ν (S u₀) (diS u₀) (djS u₀)) u₀ := by
  have hu₀ : u₀ ∈ s := mem_of_mem_nhds hs
  have hS_u₀_meas : AEStronglyMeasurable (S u₀) ν := hS_meas.self_of_nhds
  have hdiS_u₀_meas : AEStronglyMeasurable (diS u₀) ν := hdiS_meas.self_of_nhds
  have hZ_pos : 0 < gibbsZ ν (S u₀) := gibbsZ_pos ν hS_u₀_meas (hS_lo u₀ hu₀) (hS_hi u₀ hu₀)
  have hZ_ne : gibbsZ ν (S u₀) ≠ 0 := ne_of_gt hZ_pos
  -- 1. Derivative of the denominator `Z(u) = ∫ exp (-S u r) dν`
  have hZ_F_meas : ∀ᶠ u in 𝓝 u₀, AEStronglyMeasurable (fun r => Real.exp (-S u r)) ν :=
    hS_meas.mono fun u hu => Real.continuous_exp.comp_aestronglyMeasurable hu.neg
  have hZ_F_int : Integrable (fun r => Real.exp (-S u₀ r)) ν :=
    integrable_gibbsWeight ν hS_u₀_meas (hS_lo u₀ hu₀) (hS_hi u₀ hu₀)
  have hZ_F'_meas : AEStronglyMeasurable (fun r => (-djS u₀ r) * Real.exp (-S u₀ r)) ν :=
    hdjS_meas.neg.mul (Real.continuous_exp.comp_aestronglyMeasurable hS_u₀_meas.neg)
  have hZ_diff : ∀ᵐ r ∂ν, ∀ u ∈ s,
      HasDerivAt (fun v => Real.exp (-S v r)) ((-djS u r) * Real.exp (-S u r)) u := by
    filter_upwards [hdiffS] with r hr u hu
    simpa [mul_comm] using (hr u hu).neg.exp
  have hZ_deriv : HasDerivAt (fun u => gibbsZ ν (S u))
      (∫ r, (-djS u₀ r) * Real.exp (-S u₀ r) ∂ν) u₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hZ_F_meas hZ_F_int hZ_F'_meas
      hboundZ hboundZ_int hZ_diff).2
  -- 2. Derivative of the numerator `N(u) = ∫ diS u r * exp (-S u r) dν`
  have hN_F_meas : ∀ᶠ u in 𝓝 u₀,
      AEStronglyMeasurable (fun r => diS u r * Real.exp (-S u r)) ν :=
    (hdiS_meas.and hS_meas).mono fun u ⟨h1, h2⟩ =>
      h1.mul (Real.continuous_exp.comp_aestronglyMeasurable h2.neg)
  have hN_F_int : Integrable (fun r => diS u₀ r * Real.exp (-S u₀ r)) ν :=
    integrable_mul_gibbsWeight ν hS_u₀_meas (hS_lo u₀ hu₀) (hS_hi u₀ hu₀) hdiS_int
  have hN_F'_meas : AEStronglyMeasurable
      (fun r => (djiS u₀ r - diS u₀ r * djS u₀ r) * Real.exp (-S u₀ r)) ν :=
    (hdjiS_meas.sub (hdiS_u₀_meas.mul hdjS_meas)).mul
      (Real.continuous_exp.comp_aestronglyMeasurable hS_u₀_meas.neg)
  have hN_diff : ∀ᵐ r ∂ν, ∀ u ∈ s,
      HasDerivAt (fun v => diS v r * Real.exp (-S v r))
        ((djiS u r - diS u r * djS u r) * Real.exp (-S u r)) u := by
    filter_upwards [hdiffS, hdiffDi] with r hS_r hDi_r u hu
    have h1 : HasDerivAt (fun v => diS v r * Real.exp (-S v r))
        (djiS u r * Real.exp (-S u r) + diS u r * (Real.exp (-S u r) * -djS u r)) u :=
      (hDi_r u hu).mul (hS_r u hu).neg.exp
    have h2 : djiS u r * Real.exp (-S u r) + diS u r * (Real.exp (-S u r) * -djS u r) =
        (djiS u r - diS u r * djS u r) * Real.exp (-S u r) := by ring
    rwa [h2] at h1
  have hN_deriv : HasDerivAt (fun u => ∫ r, diS u r * Real.exp (-S u r) ∂ν)
      (∫ r, (djiS u₀ r - diS u₀ r * djS u₀ r) * Real.exp (-S u₀ r) ∂ν) u₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hN_F_meas hN_F_int hN_F'_meas
      hboundN hboundN_int hN_diff).2
  -- 3. Quotient rule on `N(u) / Z(u)`
  have hq : HasDerivAt (fun u => gibbsExpect ν (S u) (diS u))
      (((∫ r, (djiS u₀ r - diS u₀ r * djS u₀ r) * Real.exp (-S u₀ r) ∂ν) * gibbsZ ν (S u₀) -
        (∫ r, diS u₀ r * Real.exp (-S u₀ r) ∂ν) *
          (∫ r, (-djS u₀ r) * Real.exp (-S u₀ r) ∂ν)) /
        (gibbsZ ν (S u₀)) ^ 2) u₀ :=
    hN_deriv.div hZ_deriv hZ_ne
  -- 4. Simplify the quotient-rule derivative to `E[∂_j ∂_i S] - Cov(∂_i S, ∂_j S)`
  have hdji_w : Integrable (fun r => djiS u₀ r * Real.exp (-S u₀ r)) ν :=
    integrable_mul_gibbsWeight ν hS_u₀_meas (hS_lo u₀ hu₀) (hS_hi u₀ hu₀) hdjiS_int
  have hprod_w : Integrable (fun r => (diS u₀ r * djS u₀ r) * Real.exp (-S u₀ r)) ν :=
    integrable_mul_gibbsWeight ν hS_u₀_meas (hS_lo u₀ hu₀) (hS_hi u₀ hu₀) hprod_int
  have hN'_eq : ∫ r, (djiS u₀ r - diS u₀ r * djS u₀ r) * Real.exp (-S u₀ r) ∂ν =
      (∫ r, djiS u₀ r * Real.exp (-S u₀ r) ∂ν) -
        ∫ r, (diS u₀ r * djS u₀ r) * Real.exp (-S u₀ r) ∂ν := by
    have hexp : (fun r => (djiS u₀ r - diS u₀ r * djS u₀ r) * Real.exp (-S u₀ r)) =
        fun r => djiS u₀ r * Real.exp (-S u₀ r) -
          (diS u₀ r * djS u₀ r) * Real.exp (-S u₀ r) := by
      funext r; ring
    rw [hexp, integral_sub hdji_w hprod_w]
  have hZ'_eq : ∫ r, (-djS u₀ r) * Real.exp (-S u₀ r) ∂ν =
      -(∫ r, djS u₀ r * Real.exp (-S u₀ r) ∂ν) := by
    have hexp : (fun r => (-djS u₀ r) * Real.exp (-S u₀ r)) =
        fun r => -(djS u₀ r * Real.exp (-S u₀ r)) := by
      funext r; ring
    rw [hexp, integral_neg]
  have halg :
      (((∫ r, (djiS u₀ r - diS u₀ r * djS u₀ r) * Real.exp (-S u₀ r) ∂ν) * gibbsZ ν (S u₀) -
        (∫ r, diS u₀ r * Real.exp (-S u₀ r) ∂ν) *
          (∫ r, (-djS u₀ r) * Real.exp (-S u₀ r) ∂ν)) /
        (gibbsZ ν (S u₀)) ^ 2) =
      gibbsExpect ν (S u₀) (djiS u₀) - gibbsCov ν (S u₀) (diS u₀) (djS u₀) := by
    rw [hN'_eq, hZ'_eq]
    unfold gibbsCov gibbsExpect
    field_simp [hZ_ne]
    ring
  rwa [halg] at hq

/-- **Separable External Plaquette Cross-Hessian Corollary:**
    When no single external plaquette touches both staples `s_i` and `s_j`
    (`djiS u₀ r = 0` for all `r`), the induced cross-Hessian between staples `s_i` and `s_j`
    is PURELY the negative conditional covariance `-Cov_{rest|s}(∂_i S_ext, ∂_j S_ext)`. -/
theorem hasDerivAt_crossHessian_separable (ν : Measure Ω_R) [IsProbabilityMeasure ν]
    {S diS djS : ℝ → Ω_R → ℝ} {s : Set ℝ} {u₀ m M : ℝ} {boundZ boundN : Ω_R → ℝ}
    (hs : s ∈ 𝓝 u₀)
    (hS_meas : ∀ᶠ u in 𝓝 u₀, AEStronglyMeasurable (S u) ν)
    (hdiS_meas : ∀ᶠ u in 𝓝 u₀, AEStronglyMeasurable (diS u) ν)
    (hS_lo : ∀ u ∈ s, ∀ r, m ≤ S u r) (hS_hi : ∀ u ∈ s, ∀ r, S u r ≤ M)
    (hdiS_int : Integrable (diS u₀) ν)
    (hdjS_meas : AEStronglyMeasurable (djS u₀) ν)
    (hprod_int : Integrable (fun r => diS u₀ r * djS u₀ r) ν)
    (hdiffS : ∀ᵐ r ∂ν, ∀ u ∈ s, HasDerivAt (fun v => S v r) (djS u r) u)
    (hdiffDi : ∀ᵐ r ∂ν, ∀ u ∈ s, HasDerivAt (fun v => diS v r) 0 u)
    (hboundZ : ∀ᵐ r ∂ν, ∀ u ∈ s, ‖(-djS u r) * Real.exp (-S u r)‖ ≤ boundZ r)
    (hboundZ_int : Integrable boundZ ν)
    (hboundN : ∀ᵐ r ∂ν, ∀ u ∈ s,
      ‖(-(diS u r * djS u r)) * Real.exp (-S u r)‖ ≤ boundN r)
    (hboundN_int : Integrable boundN ν) :
    HasDerivAt (fun u => gibbsExpect ν (S u) (diS u))
      (-gibbsCov ν (S u₀) (diS u₀) (djS u₀)) u₀ := by
  have h := hasDerivAt_firstDeriv_eq_expect_sub_cov ν (djiS := fun _ _ => (0 : ℝ))
    hs hS_meas hdiS_meas hS_lo hS_hi hdiS_int hdjS_meas
    aestronglyMeasurable_const (integrable_const 0) hprod_int
    hdiffS hdiffDi hboundZ hboundZ_int
    (by filter_upwards [hboundN] with r hr u hu; simpa using hr u hu) hboundN_int
  have hzero : gibbsExpect ν (S u₀) (fun _ => (0 : ℝ)) = 0 := by
    unfold gibbsExpect; simp
  rwa [hzero, zero_sub] at h

end CrossHessianCovariance

-- ============================================================================
-- 4. Quantitative Survival Window for the Regime II Target `Λ_6 ≥ 139/54`
-- ============================================================================

section RegimeIISurvivalWindow

/-- Elementary `K_{2,2,2}` 6-staple spectral gap lower bound (`2.626`). -/
noncomputable def elemGapLower : ℝ := 2626 / 1000

/-- Regime II 6-staple spectral gap target (`139 / 54 ≈ 2.574074`). -/
noncomputable def regimeIITarget : ℝ := 139 / 54

/-- Exact multiplicative margin `(2626 / 1000) / (139 / 54) = 35451 / 34750`. -/
noncomputable def holleyStroockRatio : ℝ := 35451 / 34750

/-- Exact additive Hessian margin `(2626 / 1000) - (139 / 54) = 701 / 13500`. -/
noncomputable def hessianAdditiveBudget : ℝ := 701 / 13500

/-- Exact per-pair off-diagonal covariance threshold `(701 / 13500) / 5 = 701 / 67500`. -/
noncomputable def offDiagCovThreshold : ℝ := 701 / 67500

theorem elemGapLower_div_regimeIITarget :
    elemGapLower / regimeIITarget = holleyStroockRatio := by
  unfold elemGapLower regimeIITarget holleyStroockRatio
  norm_num

theorem elemGapLower_sub_regimeIITarget :
    elemGapLower - regimeIITarget = hessianAdditiveBudget := by
  unfold elemGapLower regimeIITarget hessianAdditiveBudget
  norm_num

/-- **Certified Rational Lower Bound on the Exact Holley–Stroock Threshold:**
    `exp (1977 / 100000) ≤ 35451 / 34750`, hence `1977 / 100000 ≤ log (35451 / 34750)`.
    Proved directly from `1 - x ≤ exp (-x)` (`Real.add_one_le_exp`). -/
theorem exp_rational_window_le_ratio :
    Real.exp (1977 / 100000 : ℝ) ≤ holleyStroockRatio := by
  unfold holleyStroockRatio
  have h1 : (1 - (1977 / 100000 : ℝ)) ≤ Real.exp (-(1977 / 100000 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1977 / 100000 : ℝ))]
  have hpos : (0 : ℝ) < 1 - (1977 / 100000 : ℝ) := by norm_num
  have h2 : Real.exp (1977 / 100000 : ℝ) ≤ (1 - (1977 / 100000 : ℝ))⁻¹ := by
    rw [← inv_inv (Real.exp (1977 / 100000 : ℝ)), ← Real.exp_neg]
    exact inv_anti₀ hpos h1
  have h3 : (1 - (1977 / 100000 : ℝ))⁻¹ ≤ (35451 / 34750 : ℝ) := by norm_num
  linarith

theorem rational_window_le_log_ratio :
    (1977 / 100000 : ℝ) ≤ Real.log holleyStroockRatio := by
  have h := Real.log_le_log (Real.exp_pos (1977 / 100000 : ℝ)) exp_rational_window_le_ratio
  rwa [Real.log_exp] at h

/-- **Exact Holley–Stroock Survival Theorem for the Regime II Target `Λ_6 ≥ 139/54`:**
    Whenever `Λ_elem ≥ 2626/1000` and `osc(R_Λ) = M_R - m_R ≤ log (35451 / 34750)`
    (in particular, `osc(R_Λ) ≤ 1977 / 100000`), the perturbed gap satisfies
    `exp (-(M_R - m_R)) * Λ_elem ≥ 139 / 54`, and the FULL (abstract product-model) 6-staple
    marginal on `Ω_S × Ω_R` clears `Λ_6^{full} ≥ 139 / 54` uniformly in `|Λ|` and
    boundary conditions. -/
theorem sixStaple_holley_stroock_survival_exact
    {Ω_S Ω_R : Type*} [MeasurableSpace Ω_S] [MeasurableSpace Ω_R]
    (μ_S : Measure Ω_S) (μ_R : Measure Ω_R)
    [IsProbabilityMeasure μ_S] [IsProbabilityMeasure μ_R]
    {S_elem S_ext : Ω_S → Ω_R → ℝ} {m_e M_e m_x M_x m_R M_R Λ_elem : ℝ}
    {f Γf : Ω_S → ℝ}
    (hΛ : elemGapLower ≤ Λ_elem)
    (hosc : M_R - m_R ≤ Real.log holleyStroockRatio)
    (hVe_meas : Measurable (elementaryPotential μ_R S_elem))
    (hR_meas : AEStronglyMeasurable (residualPotential μ_R S_elem S_ext)
      (elementaryMarginalMeasure μ_S μ_R S_elem))
    (hR_lo : ∀ s, m_R ≤ residualPotential μ_R S_elem S_ext s)
    (hR_hi : ∀ s, residualPotential μ_R S_elem S_ext s ≤ M_R)
    (hSe_prod : AEStronglyMeasurable (fun p : Ω_S × Ω_R => S_elem p.1 p.2) (μ_S.prod μ_R))
    (hSx_prod : AEStronglyMeasurable (fun p : Ω_S × Ω_R => S_ext p.1 p.2) (μ_S.prod μ_R))
    (hSe_s : ∀ s, AEStronglyMeasurable (S_elem s) μ_R)
    (hSx_s : ∀ s, AEStronglyMeasurable (S_ext s) μ_R)
    (hSe_lo : ∀ s r, m_e ≤ S_elem s r) (hSe_hi : ∀ s r, S_elem s r ≤ M_e)
    (hSx_lo : ∀ s r, m_x ≤ S_ext s r) (hSx_hi : ∀ s r, S_ext s r ≤ M_x)
    (hf : Integrable f μ_S) (hf2 : Integrable (fun s => (f s) ^ 2) μ_S)
    (hΓ : Integrable Γf μ_S) (hΓ_nn : ∀ s, 0 ≤ Γf s)
    (hPI_elem : probVariance (elementaryMarginalMeasure μ_S μ_R S_elem) f ≤
      (1 / Λ_elem) * ∫ s, Γf s ∂(elementaryMarginalMeasure μ_S μ_R S_elem)) :
    gibbsVariance (μ_S.prod μ_R) (fun p => S_elem p.1 p.2 + S_ext p.1 p.2) (fun p => f p.1) ≤
      (1 / regimeIITarget) *
        gibbsExpect (μ_S.prod μ_R) (fun p => S_elem p.1 p.2 + S_ext p.1 p.2) (fun p => Γf p.1) := by
  have hΛ_pos : 0 < Λ_elem := lt_of_lt_of_le (by unfold elemGapLower; norm_num) hΛ
  have hhs := sixStaple_full_poincare_holley_stroock μ_S μ_R hΛ_pos hVe_meas hR_meas hR_lo hR_hi
    hSe_prod hSx_prod hSe_s hSx_s hSe_lo hSe_hi hSx_lo hSx_hi hf hf2 hΓ hΓ_nn hPI_elem
  have hratio_pos : 0 < holleyStroockRatio := by unfold holleyStroockRatio; norm_num
  have hexp_le : Real.exp (M_R - m_R) ≤ holleyStroockRatio := by
    calc Real.exp (M_R - m_R) ≤ Real.exp (Real.log holleyStroockRatio) := Real.exp_le_exp.mpr hosc
      _ = holleyStroockRatio := Real.exp_log hratio_pos
  have hgap_ge : regimeIITarget ≤ Real.exp (-(M_R - m_R)) * Λ_elem := by
    rw [Real.exp_neg]
    have h1 : regimeIITarget * Real.exp (M_R - m_R) ≤ regimeIITarget * holleyStroockRatio :=
      mul_le_mul_of_nonneg_left hexp_le (by unfold regimeIITarget; norm_num)
    have h2 : regimeIITarget * holleyStroockRatio = elemGapLower := by
      unfold regimeIITarget holleyStroockRatio elemGapLower; norm_num
    have h3 : regimeIITarget * Real.exp (M_R - m_R) ≤ Λ_elem := by linarith
    have hpos := Real.exp_pos (M_R - m_R)
    calc regimeIITarget = (regimeIITarget * Real.exp (M_R - m_R)) * (Real.exp (M_R - m_R))⁻¹ := by
          field_simp [ne_of_gt hpos]
      _ ≤ Λ_elem * (Real.exp (M_R - m_R))⁻¹ :=
          mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr (le_of_lt hpos))
      _ = (Real.exp (M_R - m_R))⁻¹ * Λ_elem := by ring
  have hinv_le : 1 / (Real.exp (-(M_R - m_R)) * Λ_elem) ≤ 1 / regimeIITarget :=
    one_div_le_one_div_of_le (by unfold regimeIITarget; norm_num) hgap_ge
  have hEΓ_nn : 0 ≤ gibbsExpect (μ_S.prod μ_R)
      (fun p => S_elem p.1 p.2 + S_ext p.1 p.2) (fun p => Γf p.1) :=
    gibbsExpect_nonneg (μ_S.prod μ_R) (hSe_prod.add hSx_prod)
      (fun p => add_le_add (hSe_lo p.1 p.2) (hSx_lo p.1 p.2))
      (fun p => add_le_add (hSe_hi p.1 p.2) (hSx_hi p.1 p.2))
      (fun p => hΓ_nn p.1)
  exact le_trans hhs (mul_le_mul_of_nonneg_right hinv_le hEΓ_nn)

/-- **Certified Rational Holley–Stroock Survival Window (`osc(R_Λ) ≤ 1977 / 100000`):** -/
theorem sixStaple_holley_stroock_survival_rational
    {Ω_S Ω_R : Type*} [MeasurableSpace Ω_S] [MeasurableSpace Ω_R]
    (μ_S : Measure Ω_S) (μ_R : Measure Ω_R)
    [IsProbabilityMeasure μ_S] [IsProbabilityMeasure μ_R]
    {S_elem S_ext : Ω_S → Ω_R → ℝ} {m_e M_e m_x M_x m_R M_R Λ_elem : ℝ}
    {f Γf : Ω_S → ℝ}
    (hΛ : elemGapLower ≤ Λ_elem)
    (hosc : M_R - m_R ≤ 1977 / 100000)
    (hVe_meas : Measurable (elementaryPotential μ_R S_elem))
    (hR_meas : AEStronglyMeasurable (residualPotential μ_R S_elem S_ext)
      (elementaryMarginalMeasure μ_S μ_R S_elem))
    (hR_lo : ∀ s, m_R ≤ residualPotential μ_R S_elem S_ext s)
    (hR_hi : ∀ s, residualPotential μ_R S_elem S_ext s ≤ M_R)
    (hSe_prod : AEStronglyMeasurable (fun p : Ω_S × Ω_R => S_elem p.1 p.2) (μ_S.prod μ_R))
    (hSx_prod : AEStronglyMeasurable (fun p : Ω_S × Ω_R => S_ext p.1 p.2) (μ_S.prod μ_R))
    (hSe_s : ∀ s, AEStronglyMeasurable (S_elem s) μ_R)
    (hSx_s : ∀ s, AEStronglyMeasurable (S_ext s) μ_R)
    (hSe_lo : ∀ s r, m_e ≤ S_elem s r) (hSe_hi : ∀ s r, S_elem s r ≤ M_e)
    (hSx_lo : ∀ s r, m_x ≤ S_ext s r) (hSx_hi : ∀ s r, S_ext s r ≤ M_x)
    (hf : Integrable f μ_S) (hf2 : Integrable (fun s => (f s) ^ 2) μ_S)
    (hΓ : Integrable Γf μ_S) (hΓ_nn : ∀ s, 0 ≤ Γf s)
    (hPI_elem : probVariance (elementaryMarginalMeasure μ_S μ_R S_elem) f ≤
      (1 / Λ_elem) * ∫ s, Γf s ∂(elementaryMarginalMeasure μ_S μ_R S_elem)) :
    gibbsVariance (μ_S.prod μ_R) (fun p => S_elem p.1 p.2 + S_ext p.1 p.2) (fun p => f p.1) ≤
      (1 / regimeIITarget) *
        gibbsExpect (μ_S.prod μ_R) (fun p => S_elem p.1 p.2 + S_ext p.1 p.2) (fun p => Γf p.1) :=
  sixStaple_holley_stroock_survival_exact μ_S μ_R hΛ
    (le_trans hosc rational_window_le_log_ratio)
    hVe_meas hR_meas hR_lo hR_hi hSe_prod hSx_prod hSe_s hSx_s
    hSe_lo hSe_hi hSx_lo hSx_hi hf hf2 hΓ hΓ_nn hPI_elem

-- ----------------------------------------------------------------------------
-- Exact Bakry–Émery / Gershgorin Cross-Hessian & Conditional-Covariance Window
-- ----------------------------------------------------------------------------

/-- **Exact 6×6 Quadratic-Form Gershgorin Lower Bound for `H_R`:**
    If `H_R : Matrix (Fin 6) (Fin 6) ℝ` satisfies diagonal lower bound
    `-δ_diag ≤ H_R i i` and off-diagonal magnitude bound `|H_R i j| ≤ δ_off` (`i ≠ j`),
    then for every vector `v : Fin 6 → ℝ`,
    `-(δ_diag + 5 * δ_off) * ∑ i, (v i)^2 ≤ ∑ i, ∑ j, v i * H_R i j * v j`. -/
theorem quadForm_gershgorin_lower_fin6
    {H_R : Matrix (Fin 6) (Fin 6) ℝ} {δ_diag δ_off : ℝ}
    (hdiag : ∀ i : Fin 6, -δ_diag ≤ H_R i i)
    (hoff : ∀ i j : Fin 6, i ≠ j → |H_R i j| ≤ δ_off)
    (v : Fin 6 → ℝ) :
    -(δ_diag + 5 * δ_off) * (∑ i : Fin 6, (v i) ^ 2) ≤
      ∑ i : Fin 6, ∑ j : Fin 6, v i * H_R i j * v j := by
  -- Bound each `(i, j)` term: for `i = j`, `-δ_diag * (v i)^2 ≤ v i * H_R i i * v i`;
  -- for `i ≠ j`, `-δ_off * ((v i)^2 + (v j)^2) / 2 ≤ v i * H_R i j * v j`.
  have hterm : ∀ i j : Fin 6,
      (if i = j then -δ_diag * (v i) ^ 2
       else -(δ_off / 2) * ((v i) ^ 2 + (v j) ^ 2)) ≤ v i * H_R i j * v j := by
    intro i j
    split_ifs with hij
    · subst hij
      have h1 : -δ_diag * (v i) ^ 2 ≤ H_R i i * (v i) ^ 2 :=
        mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg _)
      linarith [show v i * H_R i i * v i = H_R i i * (v i) ^ 2 by ring]
    · have hH : |H_R i j| ≤ δ_off := hoff i j hij
      have hδ_nn : 0 ≤ δ_off := le_trans (abs_nonneg _) hH
      have habs_v : |v i * v j| ≤ ((v i) ^ 2 + (v j) ^ 2) / 2 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (v i + v j), sq_nonneg (v i - v j)]
      have hprod : |v i * H_R i j * v j| ≤ (δ_off / 2) * ((v i) ^ 2 + (v j) ^ 2) := by
        have hrew : |v i * H_R i j * v j| = |H_R i j| * |v i * v j| := by
          rw [show v i * H_R i j * v j = H_R i j * (v i * v j) by ring, abs_mul]
        rw [hrew]
        have hmul := mul_le_mul hH habs_v (abs_nonneg _) hδ_nn
        linarith
      linarith [(abs_le.mp hprod).1]
  have hsum_le :
      (∑ i : Fin 6, ∑ j : Fin 6,
        if i = j then -δ_diag * (v i) ^ 2
        else -(δ_off / 2) * ((v i) ^ 2 + (v j) ^ 2)) ≤
      ∑ i : Fin 6, ∑ j : Fin 6, v i * H_R i j * v j :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
  have hlhs_eq :
      (∑ i : Fin 6, ∑ j : Fin 6,
        if i = j then -δ_diag * (v i) ^ 2
        else -(δ_off / 2) * ((v i) ^ 2 + (v j) ^ 2)) =
      -(δ_diag + 5 * δ_off) * (∑ i : Fin 6, (v i) ^ 2) := by
    simp only [Fin.sum_univ_six, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  linarith

/-- **Exact Six-Staple Cross-Hessian Survival Window for `Λ_6 ≥ 139/54`:**
    If the elementary `K_{2,2,2}` Hessian satisfies `vᵀ H_elem v ≥ (2626/1000) * ‖v‖²`
    and the residual Hessian `H_R` satisfies `-δ_diag ≤ H_R i i` and
    `|H_R i j| ≤ δ_off` (`i ≠ j`) with
    `δ_diag + 5 * δ_off ≤ 701 / 13500` (`≈ 0.051926`),
    then the FULL effective Hessian `H_elem + H_R` clears the Regime II target
    `139 / 54` on all of `ℝ⁶`:
    `(139 / 54) * ‖v‖² ≤ vᵀ (H_elem + H_R) v`. -/
theorem sixStaple_crossHessian_survival
    {H_elem H_R : Matrix (Fin 6) (Fin 6) ℝ} {δ_diag δ_off : ℝ}
    (helem : ∀ v : Fin 6 → ℝ,
      elemGapLower * (∑ i : Fin 6, (v i) ^ 2) ≤
        ∑ i : Fin 6, ∑ j : Fin 6, v i * H_elem i j * v j)
    (hdiag : ∀ i : Fin 6, -δ_diag ≤ H_R i i)
    (hoff : ∀ i j : Fin 6, i ≠ j → |H_R i j| ≤ δ_off)
    (hbudget : δ_diag + 5 * δ_off ≤ hessianAdditiveBudget)
    (v : Fin 6 → ℝ) :
    regimeIITarget * (∑ i : Fin 6, (v i) ^ 2) ≤
      ∑ i : Fin 6, ∑ j : Fin 6, v i * (H_elem i j + H_R i j) * v j := by
  have h1 := helem v
  have h2 := quadForm_gershgorin_lower_fin6 hdiag hoff v
  have hsplit : (∑ i : Fin 6, ∑ j : Fin 6, v i * (H_elem i j + H_R i j) * v j) =
      (∑ i : Fin 6, ∑ j : Fin 6, v i * H_elem i j * v j) +
        (∑ i : Fin 6, ∑ j : Fin 6, v i * H_R i j * v j) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hnorm_nn : 0 ≤ ∑ i : Fin 6, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hmargin : regimeIITarget ≤ elemGapLower - (δ_diag + 5 * δ_off) := by
    have := elemGapLower_sub_regimeIITarget
    linarith
  have hmul : regimeIITarget * (∑ i : Fin 6, (v i) ^ 2) ≤
      (elemGapLower - (δ_diag + 5 * δ_off)) * (∑ i : Fin 6, (v i) ^ 2) :=
    mul_le_mul_of_nonneg_right hmargin hnorm_nn
  linarith

/-- **Conditional-Covariance Survival Window for the (Abstract) 6-Staple Wilson Marginal:**
    Instantiating `H_R i j = E_{rest|s}[∂_j ∂_i S_ext] - Cov_{rest|s}(∂_i S_ext, ∂_j S_ext)`
    from `hasDerivAt_firstDeriv_eq_expect_sub_cov`:
    if the conditional diagonal curvature loss is at most `δ_diag` and each off-diagonal
    mixed-partial minus conditional covariance has magnitude at most `δ_off` with
    `δ_diag + 5 * δ_off ≤ 701 / 13500`, then the full 6-staple effective Hessian clears
    `139 / 54` uniformly in lattice volume `|Λ|` and boundary conditions. -/
theorem sixStaple_conditional_covariance_survival
    {Ω_R : Type*} [MeasurableSpace Ω_R] (ν : Measure Ω_R)
    {V : Ω_R → ℝ} {dS : Fin 6 → Ω_R → ℝ} {d2S : Fin 6 → Fin 6 → Ω_R → ℝ}
    {H_elem : Matrix (Fin 6) (Fin 6) ℝ} {δ_diag δ_off : ℝ}
    (helem : ∀ v : Fin 6 → ℝ,
      elemGapLower * (∑ i : Fin 6, (v i) ^ 2) ≤
        ∑ i : Fin 6, ∑ j : Fin 6, v i * H_elem i j * v j)
    (hdiag : ∀ i : Fin 6,
      -δ_diag ≤ gibbsExpect ν V (d2S i i) - gibbsCov ν V (dS i) (dS i))
    (hoff : ∀ i j : Fin 6, i ≠ j →
      |gibbsExpect ν V (d2S i j) - gibbsCov ν V (dS i) (dS j)| ≤ δ_off)
    (hbudget : δ_diag + 5 * δ_off ≤ hessianAdditiveBudget)
    (v : Fin 6 → ℝ) :
    let H_R : Matrix (Fin 6) (Fin 6) ℝ :=
      Matrix.of fun i j => gibbsExpect ν V (d2S i j) - gibbsCov ν V (dS i) (dS j)
    regimeIITarget * (∑ i : Fin 6, (v i) ^ 2) ≤
      ∑ i : Fin 6, ∑ j : Fin 6, v i * (H_elem i j + H_R i j) * v j := by
  intro H_R
  exact sixStaple_crossHessian_survival helem hdiag hoff hbudget v

/-- **Pure Off-Diagonal Conditional Cross-Covariance Threshold (`701 / 67500 ≈ 0.010385`):**
    When diagonal residual curvature is nonnegative (`E[∂_i^2 S_ext] ≥ Var(∂_i S_ext)`)
    and external plaquettes are separable across distinct staples (`∂_j ∂_i S_ext = 0` for
    `i ≠ j`), the exact uniform per-pair conditional cross-covariance threshold
    `|Cov_{rest|s}(∂_i S_ext, ∂_j S_ext)| ≤ 701 / 67500` suffices to clear `Λ_6 ≥ 139/54`. -/
theorem sixStaple_pure_offdiag_covariance_survival
    {Ω_R : Type*} [MeasurableSpace Ω_R] (ν : Measure Ω_R)
    {V : Ω_R → ℝ} {dS : Fin 6 → Ω_R → ℝ} {d2S_diag : Fin 6 → Ω_R → ℝ}
    {H_elem : Matrix (Fin 6) (Fin 6) ℝ}
    (helem : ∀ v : Fin 6 → ℝ,
      elemGapLower * (∑ i : Fin 6, (v i) ^ 2) ≤
        ∑ i : Fin 6, ∑ j : Fin 6, v i * H_elem i j * v j)
    (hdiag_nn : ∀ i : Fin 6,
      0 ≤ gibbsExpect ν V (d2S_diag i) - gibbsCov ν V (dS i) (dS i))
    (hcov : ∀ i j : Fin 6, i ≠ j → |gibbsCov ν V (dS i) (dS j)| ≤ offDiagCovThreshold)
    (v : Fin 6 → ℝ) :
    let H_R : Matrix (Fin 6) (Fin 6) ℝ :=
      Matrix.of fun i j =>
        if i = j then gibbsExpect ν V (d2S_diag i) - gibbsCov ν V (dS i) (dS i)
        else -gibbsCov ν V (dS i) (dS j)
    regimeIITarget * (∑ i : Fin 6, (v i) ^ 2) ≤
      ∑ i : Fin 6, ∑ j : Fin 6, v i * (H_elem i j + H_R i j) * v j := by
  intro H_R
  refine sixStaple_crossHessian_survival (δ_diag := 0) (δ_off := offDiagCovThreshold) helem ?_ ?_ ?_ v
  · intro i
    simpa [H_R] using hdiag_nn i
  · intro i j hij
    simpa [H_R, hij, abs_neg] using hcov i j hij
  · unfold offDiagCovThreshold hessianAdditiveBudget
    norm_num

end RegimeIISurvivalWindow

-- ============================================================================
-- Axiom Audits on Headline Theorems
-- ============================================================================

#print axioms effectivePotential_eq_add_residual
#print axioms gibbsVariance_elementaryMarginal_residual_eq_full
#print axioms residualPotential_bounds
#print axioms residualPotential_le_expect
#print axioms residualPotential_bulk_decoupled_bounds
#print axioms sixStaple_full_poincare_holley_stroock
#print axioms sixStaple_full_poincare_M_plaquettes
#print axioms hasDerivAt_freeEnergy
#print axioms hasDerivAt_firstDeriv_eq_expect_sub_cov
#print axioms hasDerivAt_crossHessian_separable
#print axioms sixStaple_holley_stroock_survival_exact
#print axioms sixStaple_holley_stroock_survival_rational
#print axioms sixStaple_conditional_covariance_survival
#print axioms sixStaple_pure_offdiag_covariance_survival

end MathIR.YM.WilsonSixStapleEffectivePotential
