/-
  MathIR/YM/SU2RS7FixedPhysicalCubeDobrushinBridge.lean
  -----------------------------------------------------
  RS-7 (`seq 3320` + `seq 3328`): Fixed Physical 4D Wilson Cube `Q_L` (`L = ⌈ℓ/a(β)⌉`)
  Dobrushin–Shlosman Mixing Audit, Sourced First-Order Centering Defect & Hypothesis `(S)`
  vs. Vacuum Transport (`π = h² · Haar`), and Late-Translate Matched Stress-Insertion
  Acceptance Test.

  Toolchain: `leanprover/lean4:v4.32.0` (MathIR quarantined Mathlib package, targeted
  `import Mathlib.<Submodule>` only, `-DwarningAsError=true` clean, zero `sorry`/`admit`/
  `axiom`/`native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

  ## Section Summary

  1. **Section 1 — Fixed Physical 4D Wilson Cube `Q_L` (`L = ⌈ℓ/a(β)⌉`) Dobrushin–Shlosman
     Criterion & Boundary-Influence Scaling Audit:**
     - Exact 4D hypercube vertex cardinality `Fintype.card (BoxV L) = (L + 1) ^ 4` and exact
       face-index type `CubeBoundaryPlaq L` (`Fintype.card (CubeBoundaryPlaq L) = 24 * L ^ 3`,
       representing the `24 L^3` boundary plaquette faces; connecting this face-index type to
       the actual Wilson boundary-perturbation geometry is an explicit external premise).
     - Positive conditional theorem (`ds_coarse_decay_to_physical_exp_decay`,
       `ds_influence_iteration_contraction`): given the contraction recurrence `hstep` (and
       starting from `|cov| ≤ C * ρ^n` on coarse cubes of physical side `ℓ > 0`, with the
       conditional-law/influence identification as an additional premise), coarse-cube decay
       yields uniform physical mass `m_phys = (-Real.log ρ) / ℓ > 0` and exponential decay
       `≤ (C / ρ) * exp(-m_phys * d_phys)` uniformly in lattice spacing `a → 0` and volume.
     - Sharp quantitative obstruction (`naive_ds_sum_lower_bound`,
       `naive_ds_sum_diverges_continuum`, `naive_ds_criterion_fails_eventually`): any uniform
       `O(1)` pointwise lower bound `c_0 > 0` at every boundary face forces
       `α_DS(Q_L, β) ≥ 24 * c_0 * L^3 ≥ 24 * c_0 * (ℓ / a)^3 → +∞` as `a → 0⁺`, refuting the
       naive un-screened boundary sum for all sufficiently small `a > 0`.
     - Exact isolation of the smallest missing interacting inequality `H_screen`
       (`InteriorScreeningHypothesis` and the strictly weaker `AveragedScreeningHypothesis`):
       either pointwise `sup_y influence(y → core) ≤ c_scr / L^3` or averaged
       `(1 / (24 L^3)) ∑_y influence(y → core) ≤ c_scr / L^3` with `24 * c_scr < 1` discharges
       `DobrushinShlosmanCondition` uniformly for all `L ≥ 1`
       (`interior_screening_discharges_ds`, `averaged_screening_discharges_ds`). Conversely,
       `screening_rate_necessary_for_ds` takes a pointwise lower bound `c_scr / L^3 ≤ infl y`
       at every face with `24 * c_scr ≥ 1` (a large upper bound alone does not imply failure).

  2. **Section 2 — Sourced First-Order Centering Defect & Hypothesis `(S)` Conditional
     Control (Liu v5 Candidate) vs. Vacuum Transport (`π = h² · Haar`):**
     - Exact second-order cumulant Taylor remainder bound
       (`centeringDefect_second_order_cumulant_bound`,
       `centeringDefect_second_order_cumulant_bound_abs`):
       `|E_{Q_L, J}[f] - E_{Q_L, 0}[f] - J * Cov_{Q_L, 0}(f, S_src)| ≤ (J^2 / 2) * K_3`,
       where `K_3 = sup_{s ∈ [0, J]} |κ_3(f, S_src; s)|`.
     - Explicit `HypothesisS_Split` (never hiding `H_E / H_V`, `p_bad`, or `C_good`) and genuine
       measure-theoretic two-piece conditional variance bound (`condVar_good_bad_split_prob`,
       `hypothesisS_two_piece_condVar_bound`):
       `Var_μ(f) ≤ C_good * D_total + (μ Gᶜ).toReal * M_osc ^ 2`.
     - Explicit vacuum transport (`π = ψ₀² · Haar`) vs. open/fixed-boundary `Q_L` comparison
       wired directly to `ResamplingTransferComparator.vacuum_condVar_le_three_halves_dirichlet`
       (RS-1), `BridgeOneSoftModes.toron_total_variance`, and
       `BridgeOneSoftModes.fixedBox_kappa_little_o` (RS-4): proves
       `direct_R_comparison_hits_soft_mode_bottleneck` — the lower-bound certificate furnished
       by the `E_T ≥ (2/3) E_R` comparison on a fixed physical box is `o(a)` as `a → 0⁺` under
       the stated RS-4/RS-2 premises (giving no upper bound for the physical transfer gap, but
       showing that augmented or direct-`T` moves are needed to certify an `Ω(a)` lower bound).

  3. **Section 3 — Late-Translate Matched Stress-Insertion Acceptance Test (Wired Directly
     to `WilsonLateTranslateSpectralExclusionBridge` & `WilsonStressMultipletInfrared`):**
     - Wires `m_phys = dsPhysicalMass ρ ℓ` directly into
       `uniform_relative_dissipation_bound_forces_spectral_hole` and
       `spectral_hole_implies_exp_correlator_decay` (`cube_ds_uniform_decay_excludes_soft_spectrum`):
       given a separate `hlate` hypothesis `B_{F_t}(m_phys) ≤ b * Q_{F_t}` (`b < 1`, `t` fixed
       through each mesh-then-volume pass) on a finite measure `ν`, forces `ν((0, m_phys)) = 0`
       and exponential correlator decay at rate `m_phys`. (Note: `rs7_fixed_physical_cube_audit_chain`
       takes `hscreen` and `hlate` as separate premises; it does NOT derive `hlate` from
       screening or instantiate `ν` on the matched stress source.)
     - Wires `WilsonStressInfrared.massive_soft_le_hard` (`stress_shell_ratio_strictly_lt_one`):
       at `soft ≤ radius / 2`, the fixed-packet infrared shell ratio is `5 / 18 < 1`.
     - Degrading-constant counterexample (`degrading_constant_late_translate_counterexample`):
       explicit two-atom measure `ν = δ_u + δ_{2M}` (`0 < u < M`) with `b_t < 1` for all `t`,
       `B_{F_t}(M) ≤ b_t * Q_{F_t}` for all `t`, `b_t → 1` exponentially (`1 - b_t = O(e^{-2t(M-u)})`),
       yet `ν((0, M)) ≠ 0` — proving that degrading constants `b_t → 1`, fixed-packet bounds,
       Gaussian control, or compactness alone do NOT exclude `(0, M)`.

  4. **Section 4 — Explicit Scope, Normalization, Order-of-Limits, & Irreducible Missing
     Inequality Manifest:**
     - Typed `RS7ScopeManifest` and end-to-end conditional chain
       `rs7_fixed_physical_cube_audit_chain` connecting `H_screen` → `m_phys` → late-translate
       spectral hole & exponential correlator decay.

  ## Normalization, Conventions, Order of Limits & `what_it_does_not_establish`

  - **Physical target:** 4D pure `SU(2)` Wilson lattice gauge theory with plaquette action
    `(β / 2) ReTr(U_p) = β · halfReTr(U_p)` on hypercubic cubes `Q_L = {0, ..., L}^4`
    (`L = ⌈ℓ / a(β)⌉₊`, open/fixed boundary) and periodic 3D spatial slices `spatialTorus3D L`
    with temporal-gauge transfer operator `T` and vacuum law `π = ψ₀² · Haar`.
  - **Order of limits:**
    1. Late-translate acceptance test: fix integer translate `t : ℕ`, take mesh-then-volume
       limit (`a → 0`, `L_vol → ∞`) keeping `b < 1` uniform in `t`, then send `t → ∞`.
    2. Fixed-physical-box soft-mode obstruction (RS-4): fix physical side `ℓ > 0`, set
       `L(a) = ⌈ℓ / a⌉₊`, send `a → 0⁺` with `β(a) → ∞`.
  - **Classification:** Category C/D diagnostic + conditional bridge (isolates `H_screen`,
    quantifies the `Θ(L^3)` boundary obstruction, proves the exact 2nd-order cumulant
    centering remainder and Hypothesis `(S)` variance split, wires RS-1/RS-4 soft-mode
    bottleneck and late-translate spectral exclusion).
  - **Scope:** `scope: "exploratory_research"`, `verification_level: 2` (`audited: false`,
    `bridge_status: "unassessed"`). Makes no claim about `src/mlx2/` runtime code.
  - **`what_it_does_not_establish`:**
    - Does NOT prove the interior screening inequality `H_screen` (`influence(y → core) ≤ c / L^3`)
      for the interacting 4D `SU(2)` Wilson measure as `β(a) → ∞`.
    - Does NOT discharge Hypothesis `(S)` (`C_good`, `p_bad`, `H_E / H_V`) or bound the
      third cumulant `κ_3` uniformly on the 4D `SU(2)` Wilson measure.
    - Does NOT construct the continuum limit of 4D `SU(2)` Yang–Mills theory or establish an
      unconditional continuum mass gap.
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.BridgeOneSoftModes
import MathIR.YM.ResamplingTransferComparator
import MathIR.YM.WilsonLateTranslateSpectralExclusionBridge
import MathIR.YM.WilsonStressMultipletInfrared

set_option maxHeartbeats 600000
set_option autoImplicit false

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set
open MathIR.YM.SU2GeneralLBlockAxialCoercivity
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.BridgeOneSoftModes
open MathIR.YM.ResamplingTransferComparator
open MathIR.YM.WilsonLateTranslateSpectralExclusion
open MathIR.YM.WilsonStressInfrared

namespace MathIR.YM.SU2RS7FixedPhysicalCubeDobrushin

noncomputable section

-- ============================================================================
-- Section 1: Fixed Physical 4D Wilson Cube `Q_L` (`L = ⌈ℓ/a(β)⌉`)
--            Dobrushin–Shlosman Criterion & Boundary-Influence Scaling Audit
-- ============================================================================

section FixedPhysicalCubeDS

/-- Exact vertex count of the 4D hypercube `BoxV L = {0, ..., L}^4`: `(L + 1)^4`. -/
theorem card_boxV (L : ℕ) : Fintype.card (BoxV L) = (L + 1) ^ 4 := by
  unfold BoxV
  simp [Fintype.card_pi, Fintype.card_fin]

/-- Boundary-plaquette index type on the 8 three-dimensional faces of `Q_L = {0, ..., L}^4`:
    `(faceAxis, sideBool, plaqOrientation, c0, c1, c2)` where `faceAxis : Fin 4`,
    `sideBool : Bool` (`0` vs `L`), `plaqOrientation : Fin 3`, and `c0, c1, c2 : Fin L`
    index the `L^3` boundary unit cells per face. Exact cardinality is `24 * L^3`. -/
abbrev CubeBoundaryPlaq (L : ℕ) : Type :=
  Fin 4 × Bool × Fin 3 × Fin L × Fin L × Fin L

/-- Exact boundary plaquette cardinality `|∂Q_L| = 24 * L^3`. -/
theorem card_cubeBoundaryPlaq (L : ℕ) :
    Fintype.card (CubeBoundaryPlaq L) = 24 * L ^ 3 := by
  simp only [CubeBoundaryPlaq, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- Dobrushin–Shlosman finite-volume boundary influence sum
    `α_DS(Q_L, β) := ∑_{y ∈ ∂Q_L} infl(y)` (where `infl(y)` is the single-boundary-link
    TV or `W_1` influence `sup_{ω = ω' off y} d(μ_{Q_L}(· | ω), μ_{Q_L}(· | ω'))`). -/
def dsInfluenceSum {Bdy : Type*} [Fintype Bdy] (infl : Bdy → ℝ) : ℝ :=
  ∑ y : Bdy, infl y

/-- Dobrushin–Shlosman finite-volume mixing condition on `Q_L` with contraction parameter
    `ρ < 1`: every boundary influence is nonnegative and `α_DS(Q_L, β) ≤ ρ < 1`. -/
def DobrushinShlosmanCondition {Bdy : Type*} [Fintype Bdy] (infl : Bdy → ℝ) (ρ : ℝ) : Prop :=
  (∀ y : Bdy, 0 ≤ infl y) ∧ dsInfluenceSum infl ≤ ρ ∧ ρ < 1

/-- Physical mass rate `m_phys(ρ, ℓ) := (-Real.log ρ) / ℓ` induced by a coarse-cube
    Dobrushin–Shlosman contraction factor `0 < ρ < 1` on cubes of physical side `ℓ > 0`. -/
def dsPhysicalMass (ρ ℓ : ℝ) : ℝ :=
  (-Real.log ρ) / ℓ

/-- Strict positivity of the cube-derived physical mass `m_phys = (-Real.log ρ) / ℓ > 0`
    whenever `0 < ρ < 1` and `ℓ > 0`. -/
theorem dsPhysicalMass_pos {ρ ℓ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hℓ : 0 < ℓ) :
    0 < dsPhysicalMass ρ ℓ := by
  unfold dsPhysicalMass
  have hlog : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  exact div_pos (neg_pos.mpr hlog) hℓ

/-- Exact identity `ρ ^ n = exp(-m_phys * (n * ℓ))` on the coarse lattice of spacing `ℓ`. -/
theorem rho_pow_eq_exp_neg_physMass {ρ ℓ : ℝ} (hρ0 : 0 < ρ) (hℓ : 0 < ℓ) (n : ℕ) :
    ρ ^ n = Real.exp (-(dsPhysicalMass ρ ℓ * ((n : ℝ) * ℓ))) := by
  unfold dsPhysicalMass
  have harg : -((-Real.log ρ) / ℓ * ((n : ℝ) * ℓ)) = (n : ℝ) * Real.log ρ := by
    field_simp [hℓ.ne']
  rw [harg, Real.exp_nat_mul, Real.exp_log hρ0]

/-- **Section 1(a) — Coarse-Cube Iteration Contraction:**
    If a coarse-cube oscillation/covariance envelope `δ : ℕ → ℝ` contracts by the
    Dobrushin–Shlosman sum `dsInfluenceSum infl` across each shell of physical width `ℓ > 0`,
    and `DobrushinShlosmanCondition infl ρ` holds (`0 < ρ < 1`), then
    `δ n ≤ exp(-m_phys * (n * ℓ)) * δ 0` uniformly in lattice spacing `a` and volume. -/
theorem ds_influence_iteration_contraction {Bdy : Type*} [Fintype Bdy]
    {infl : Bdy → ℝ} {ρ ℓ : ℝ} (hρ0 : 0 < ρ) (hℓ : 0 < ℓ)
    (hDS : DobrushinShlosmanCondition infl ρ)
    {δ : ℕ → ℝ} (hδ_nn : ∀ k, 0 ≤ δ k)
    (hstep : ∀ k, δ (k + 1) ≤ dsInfluenceSum infl * δ k) (n : ℕ) :
    δ n ≤ Real.exp (-(dsPhysicalMass ρ ℓ * ((n : ℝ) * ℓ))) * δ 0 := by
  rw [← rho_pow_eq_exp_neg_physMass hρ0 hℓ n]
  induction n with
  | zero => simp
  | succ k ih =>
    calc
      δ (k + 1) ≤ dsInfluenceSum infl * δ k := hstep k
      _ ≤ ρ * δ k := mul_le_mul_of_nonneg_right hDS.2.1 (hδ_nn k)
      _ ≤ ρ * (ρ ^ k * δ 0) := mul_le_mul_of_nonneg_left ih hρ0.le
      _ = ρ ^ (k + 1) * δ 0 := by rw [pow_succ']; ring

/-- **Section 1(a) — Exact DS-to-Exponential-Decay Implication (Positive Conditional Theorem):**
    If a fixed physical cube `Q_L` (`L = ⌈ℓ / a⌉₊`) satisfies `α_DS(Q_L, β) ≤ ρ < 1`
    uniformly along `β(a) → ∞` and yields coarse-lattice connected correlation decay
    `|Cov(F, G)| ≤ C * ρ ^ n` across `n` disjoint coarse cubes separating `F` and `G`
    (with `d_phys / ℓ - 1 ≤ n`, e.g. `n = ⌊d_phys / ℓ⌋₊`), then connected correlations decay
    exponentially at physical mass `m_phys = (-Real.log ρ) / ℓ > 0`:
      `|Cov(F, G)| ≤ (C / ρ) * exp(-m_phys * d_phys)`
    uniformly in lattice spacing `a > 0` and total lattice volume. -/
theorem ds_coarse_decay_to_physical_exp_decay {ρ ℓ C cov d_phys : ℝ} {n : ℕ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hℓ : 0 < ℓ) (hC : 0 ≤ C)
    (hsep : d_phys / ℓ - 1 ≤ (n : ℝ))
    (hcov : |cov| ≤ C * ρ ^ n) :
    0 < dsPhysicalMass ρ ℓ ∧
      |cov| ≤ (C / ρ) * Real.exp (-(dsPhysicalMass ρ ℓ * d_phys)) := by
  have hm_pos : 0 < dsPhysicalMass ρ ℓ := dsPhysicalMass_pos hρ0 hρ1 hℓ
  refine ⟨hm_pos, ?_⟩
  have hmul_sep : d_phys - ℓ ≤ (n : ℝ) * ℓ := by
    have h1 := mul_le_mul_of_nonneg_right hsep hℓ.le
    have h2 : (d_phys / ℓ - 1) * ℓ = d_phys - ℓ := by field_simp [hℓ.ne']
    linarith
  have hexp_le :
      Real.exp (-(dsPhysicalMass ρ ℓ * ((n : ℝ) * ℓ))) ≤
        Real.exp (-(dsPhysicalMass ρ ℓ * (d_phys - ℓ))) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hexp_split :
      Real.exp (-(dsPhysicalMass ρ ℓ * (d_phys - ℓ))) =
        ρ⁻¹ * Real.exp (-(dsPhysicalMass ρ ℓ * d_phys)) := by
    have hml : dsPhysicalMass ρ ℓ * ℓ = -Real.log ρ := by
      unfold dsPhysicalMass
      field_simp [hℓ.ne']
    have harg : -(dsPhysicalMass ρ ℓ * (d_phys - ℓ)) =
        -Real.log ρ + -(dsPhysicalMass ρ ℓ * d_phys) := by
      linarith [hml]
    rw [harg, Real.exp_add, Real.exp_neg, Real.exp_log hρ0]
  calc
    |cov| ≤ C * ρ ^ n := hcov
    _ = C * Real.exp (-(dsPhysicalMass ρ ℓ * ((n : ℝ) * ℓ))) := by
        rw [rho_pow_eq_exp_neg_physMass hρ0 hℓ n]
    _ ≤ C * Real.exp (-(dsPhysicalMass ρ ℓ * (d_phys - ℓ))) :=
        mul_le_mul_of_nonneg_left hexp_le hC
    _ = C * (ρ⁻¹ * Real.exp (-(dsPhysicalMass ρ ℓ * d_phys))) := by rw [hexp_split]
    _ = (C / ρ) * Real.exp (-(dsPhysicalMass ρ ℓ * d_phys)) := by
        rw [div_eq_mul_inv, mul_assoc]

/-- **Section 1(b) — Naive Un-Screened Boundary-Influence Lower Bound:**
    If every boundary plaquette/link perturbation `y ∈ CubeBoundaryPlaq L` has naive TV/$W_1$
    influence at least `c_0`, then the un-screened boundary sum satisfies
    `24 * c_0 * L^3 ≤ dsInfluenceSum infl`. -/
theorem naive_ds_sum_lower_bound (L : ℕ) (infl : CubeBoundaryPlaq L → ℝ) {c₀ : ℝ}
    (hlow : ∀ y : CubeBoundaryPlaq L, c₀ ≤ infl y) :
    24 * c₀ * (L : ℝ) ^ 3 ≤ dsInfluenceSum infl := by
  unfold dsInfluenceSum
  have h1 : ∑ _y : CubeBoundaryPlaq L, c₀ ≤ ∑ y : CubeBoundaryPlaq L, infl y :=
    Finset.sum_le_sum fun y _ => hlow y
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cubeBoundaryPlaq] at h1
  push_cast at h1
  linarith

/-- **Section 1(b) — Continuum Divergence of Naive Un-Screened Boundary Sum:**
    Along `a → 0⁺` with fixed physical cube side `ℓ > 0` and `L(a) = ⌈ℓ / a⌉₊`, any uniform
    `O(1)` single-boundary-link lower bound `c₀ > 0` forces `α_DS(Q_{L(a)}, β(a)) → +∞` as
    `a → 0⁺` (at rate `Θ((ℓ / a)^3)`). -/
theorem naive_ds_sum_diverges_continuum {ℓ c₀ : ℝ} (hℓ : 0 < ℓ) (hc₀ : 0 < c₀)
    (infl : ∀ a : ℝ, CubeBoundaryPlaq ⌈ℓ / a⌉₊ → ℝ)
    (hlow : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ y : CubeBoundaryPlaq ⌈ℓ / a⌉₊, c₀ ≤ infl a y) :
    Tendsto (fun a : ℝ => dsInfluenceSum (infl a)) (𝓝[>] 0) atTop := by
  have hinv : Tendsto (fun a : ℝ => a⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hdiv : Tendsto (fun a : ℝ => ℓ / a) (𝓝[>] 0) atTop := by
    have : (fun a : ℝ => ℓ / a) = fun a : ℝ => ℓ * a⁻¹ := by
      funext a; rw [div_eq_mul_inv]
    rw [this]
    exact Tendsto.const_mul_atTop hℓ hinv
  have hcube : Tendsto (fun a : ℝ => (ℓ / a) ^ 3) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hdiv
  have hscaled : Tendsto (fun a : ℝ => (24 * c₀) * (ℓ / a) ^ 3) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop (by positivity) hcube
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hscaled
  have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  filter_upwards [hlow, hpos] with a hlow_a ha
  have hceil : ℓ / a ≤ (⌈ℓ / a⌉₊ : ℝ) := Nat.le_ceil _
  have hpow : (ℓ / a) ^ 3 ≤ ((⌈ℓ / a⌉₊ : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (div_nonneg hℓ.le ha.le) hceil 3
  have hsum : 24 * c₀ * ((⌈ℓ / a⌉₊ : ℝ)) ^ 3 ≤ dsInfluenceSum (infl a) :=
    naive_ds_sum_lower_bound ⌈ℓ / a⌉₊ (infl a) hlow_a
  nlinarith

/-- **Section 1(b) — Refutation of Naive Un-Screened DS Criterion as `a → 0⁺`:**
    Under any uniform `O(1)` boundary-link influence lower bound `c₀ > 0`, the naive
    un-screened Dobrushin–Shlosman condition `α_DS(Q_{⌈ℓ/a⌉}, β(a)) < 1` fails for all
    sufficiently small lattice spacings `a > 0`. -/
theorem naive_ds_criterion_fails_eventually {ℓ c₀ : ℝ} (hℓ : 0 < ℓ) (hc₀ : 0 < c₀)
    (infl : ∀ a : ℝ, CubeBoundaryPlaq ⌈ℓ / a⌉₊ → ℝ)
    (hlow : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ y : CubeBoundaryPlaq ⌈ℓ / a⌉₊, c₀ ≤ infl a y) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ¬ ∃ ρ : ℝ, DobrushinShlosmanCondition (infl a) ρ := by
  have hdiv := naive_ds_sum_diverges_continuum hℓ hc₀ infl hlow
  filter_upwards [hdiv.eventually_ge_atTop (1 : ℝ)] with a ha
  rintro ⟨ρ, _, hle, hlt⟩
  linarith

/-- **Exact Smallest Missing Interacting Inequality (`H_screen`) for Fixed-Cube DS:**
    Boundary-to-core interior screening at rate `O(L^{-3})`: every boundary perturbation
    `y ∈ ∂Q_L` has interior-core influence at most `c_scr / L^3`. -/
def InteriorScreeningHypothesis (L : ℕ) (infl_core : CubeBoundaryPlaq L → ℝ) (c_scr : ℝ) : Prop :=
  (∀ y : CubeBoundaryPlaq L, 0 ≤ infl_core y) ∧
    (∀ y : CubeBoundaryPlaq L, infl_core y ≤ c_scr / ((L : ℝ) ^ 3))

/-- **Sufficiency of `H_screen` (`24 * c_scr < 1`):**
    For EVERY `L ≥ 1`, interior boundary-to-core screening `H_screen` with `24 * c_scr ≤ ρ < 1`
    discharges `DobrushinShlosmanCondition infl_core ρ` uniformly in `L` (and hence uniformly
    along `L(a) = ⌈ℓ / a⌉₊ → ∞`). -/
theorem interior_screening_discharges_ds {L : ℕ} (hL : 1 ≤ L)
    {infl_core : CubeBoundaryPlaq L → ℝ} {c_scr ρ : ℝ}
    (hscreen : InteriorScreeningHypothesis L infl_core c_scr)
    (hρ : 24 * c_scr ≤ ρ) (hρ1 : ρ < 1) :
    DobrushinShlosmanCondition infl_core ρ := by
  refine ⟨hscreen.1, ?_, hρ1⟩
  unfold dsInfluenceSum
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hL3 : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos hLpos 3
  have hsum : ∑ y : CubeBoundaryPlaq L, infl_core y ≤
      ∑ _y : CubeBoundaryPlaq L, (c_scr / ((L : ℝ) ^ 3)) :=
    Finset.sum_le_sum fun y _ => hscreen.2 y
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cubeBoundaryPlaq] at hsum
  push_cast at hsum
  have hcancel : (24 : ℝ) * (L : ℝ) ^ 3 * (c_scr / (L : ℝ) ^ 3) = 24 * c_scr := by
    field_simp [hL3.ne']
  linarith

/-- **Sharpness of the `1 / 24` Screening Threshold:**
    If boundary-to-core influence decays only as `c_scr / L^3` from below with `24 * c_scr ≥ 1`,
    then `dsInfluenceSum infl_core ≥ 1` and `DobrushinShlosmanCondition` fails for every `L ≥ 1`. -/
theorem screening_rate_necessary_for_ds {L : ℕ} (hL : 1 ≤ L)
    {infl_core : CubeBoundaryPlaq L → ℝ} {c_scr : ℝ}
    (hlow : ∀ y : CubeBoundaryPlaq L, c_scr / ((L : ℝ) ^ 3) ≤ infl_core y)
    (hc : 1 ≤ 24 * c_scr) :
    1 ≤ dsInfluenceSum infl_core ∧ ¬ ∃ ρ : ℝ, DobrushinShlosmanCondition infl_core ρ := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hL3 : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos hLpos 3
  have h1 := naive_ds_sum_lower_bound L infl_core hlow
  have hcancel : 24 * (c_scr / (L : ℝ) ^ 3) * (L : ℝ) ^ 3 = 24 * c_scr := by
    field_simp [hL3.ne']
  have hge1 : 1 ≤ dsInfluenceSum infl_core := by linarith
  refine ⟨hge1, ?_⟩
  rintro ⟨ρ, _, hle, hlt⟩
  linarith

/-- **Averaged Boundary Screening Hypothesis (Strictly Weaker than Pointwise `H_screen`):**
    Requires only that the *average* boundary-to-core influence over the `24 L^3` boundary faces
    decays as `≤ c_scr / L^3`, allowing isolated bad boundary faces provided their average stays
    below `1 / (24 L^3)`. -/
def AveragedScreeningHypothesis {L : ℕ} (infl_core : CubeBoundaryPlaq L → ℝ) (c_scr : ℝ) : Prop :=
  (∀ y, 0 ≤ infl_core y) ∧
    (1 / ((24 * L ^ 3 : ℕ) : ℝ)) * (∑ y : CubeBoundaryPlaq L, infl_core y) ≤
      c_scr / ((L : ℝ) ^ 3)

/-- Pointwise interior screening implies averaged boundary screening. -/
theorem averagedScreening_of_pointwise {L : ℕ} (hL : 1 ≤ L)
    {infl_core : CubeBoundaryPlaq L → ℝ} {c_scr : ℝ}
    (hscreen : InteriorScreeningHypothesis L infl_core c_scr) :
    AveragedScreeningHypothesis infl_core c_scr := by
  refine ⟨hscreen.1, ?_⟩
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hden : (0 : ℝ) < ((24 * L ^ 3 : ℕ) : ℝ) := by positivity
  have hsum : ∑ y : CubeBoundaryPlaq L, infl_core y ≤
      ∑ _y : CubeBoundaryPlaq L, (c_scr / ((L : ℝ) ^ 3)) :=
    Finset.sum_le_sum fun y _ => hscreen.2 y
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cubeBoundaryPlaq] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / ((24 * L ^ 3 : ℕ) : ℝ))
  have hcancel : (1 / ((24 * L ^ 3 : ℕ) : ℝ)) * (((24 * L ^ 3 : ℕ) : ℝ) * (c_scr / (L : ℝ) ^ 3)) =
      c_scr / (L : ℝ) ^ 3 := by
    field_simp [hden.ne']
  linarith

/-- **Averaged Boundary Screening Already Discharges Dobrushin–Shlosman (`24 * c_scr < 1`):**
    Pointwise screening at every boundary face is NOT necessary for `DobrushinShlosmanCondition`;
    averaged boundary screening with `24 * c_scr ≤ ρ < 1` already gives `dsInfluenceSum ≤ ρ < 1`. -/
theorem averaged_screening_discharges_ds {L : ℕ} (hL : 1 ≤ L)
    {infl_core : CubeBoundaryPlaq L → ℝ} {c_scr ρ : ℝ}
    (havg : AveragedScreeningHypothesis infl_core c_scr)
    (hρ : 24 * c_scr ≤ ρ) (hρ1 : ρ < 1) :
    DobrushinShlosmanCondition infl_core ρ := by
  refine ⟨havg.1, ?_, hρ1⟩
  unfold dsInfluenceSum
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hL3 : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos hLpos 3
  have hden : (0 : ℝ) < ((24 * L ^ 3 : ℕ) : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left havg.2 hden.le
  have hlhs : ((24 * L ^ 3 : ℕ) : ℝ) *
      ((1 / ((24 * L ^ 3 : ℕ) : ℝ)) * ∑ y : CubeBoundaryPlaq L, infl_core y) =
      ∑ y : CubeBoundaryPlaq L, infl_core y := by
    field_simp [hden.ne']
  have hrhs : ((24 * L ^ 3 : ℕ) : ℝ) * (c_scr / (L : ℝ) ^ 3) = 24 * c_scr := by
    push_cast; field_simp [hL3.ne']
  linarith

end FixedPhysicalCubeDS

-- ============================================================================
-- Section 2: Sourced First-Order Centering Defect & Hypothesis `(S)`
--            Conditional Control (Liu v5 Candidate) vs. Vacuum Transport
-- ============================================================================

section CenteringDefectAndHypothesisS

/-- First-order centering defect of a sourced conditional expectation `s ↦ E_{Q_L, s}[f | ω]`
    at source strength `J`:
    `δ_center(f, J) := E_{Q_L, J}[f] - E_{Q_L, 0}[f] - J * Cov_{Q_L, 0}(f, S_src)`. -/
def centeringDefect (E_s : ℝ → ℝ) (cov0 J : ℝ) : ℝ :=
  E_s J - E_s 0 - J * cov0

/-- **Exact Second-Order Cumulant Taylor Remainder Bound (`J ≥ 0`):**
    If `E_s'(s) = κ_2(s)` (sourced covariance) and `κ_2'(s) = κ_3(s)` (sourced 3rd cumulant)
    for all `s ∈ [0, J]` with `|κ_3(s)| ≤ K3`, then
    `|centeringDefect E_s (κ_2 0) J| ≤ (J^2 / 2) * K3`. -/
theorem centeringDefect_second_order_cumulant_bound
    {E_s κ₂ κ₃ : ℝ → ℝ} {J K3 : ℝ} (hJ : 0 ≤ J) (hK3 : 0 ≤ K3)
    (hE' : ∀ s ∈ Set.Icc (0 : ℝ) J, HasDerivAt E_s (κ₂ s) s)
    (hκ' : ∀ s ∈ Set.Icc (0 : ℝ) J, HasDerivAt κ₂ (κ₃ s) s)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) J, |κ₃ s| ≤ K3) :
    |centeringDefect E_s (κ₂ 0) J| ≤ (J ^ 2 / 2) * K3 := by
  -- Step 1: First-order bound on `κ₂ s - κ₂ 0` for `s ∈ [0, J]`.
  have hκ_upper : ∀ s ∈ Set.Icc (0 : ℝ) J, κ₂ s - κ₂ 0 ≤ K3 * s := by
    have hmono : MonotoneOn (fun s => K3 * s - (κ₂ s - κ₂ 0)) (Set.Icc (0 : ℝ) J) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 J)
      · intro s hs
        have hc1 : ContinuousAt (fun t => K3 * t) s := continuousAt_const.mul continuousAt_id
        have hc2 : ContinuousAt (fun t => κ₂ t - κ₂ 0) s :=
          (hκ' s hs).continuousAt.sub continuousAt_const
        exact (hc1.sub hc2).continuousWithinAt
      · intro s hs
        have hsIcc : s ∈ Set.Icc (0 : ℝ) J := interior_subset hs
        have hd : HasDerivAt (fun t => K3 * t - (κ₂ t - κ₂ 0)) (K3 - κ₃ s) s := by
          have hd1 : HasDerivAt (fun t => K3 * t) K3 s := by
            simpa using (hasDerivAt_id s).const_mul K3
          have hd2 : HasDerivAt (fun t => κ₂ t - κ₂ 0) (κ₃ s) s :=
            (hκ' s hsIcc).sub_const (κ₂ 0)
          exact hd1.sub hd2
        exact hd.differentiableAt.differentiableWithinAt
      · intro s hs
        have hsIcc : s ∈ Set.Icc (0 : ℝ) J := interior_subset hs
        have hd : HasDerivAt (fun t => K3 * t - (κ₂ t - κ₂ 0)) (K3 - κ₃ s) s := by
          have hd1 : HasDerivAt (fun t => K3 * t) K3 s := by
            simpa using (hasDerivAt_id s).const_mul K3
          have hd2 : HasDerivAt (fun t => κ₂ t - κ₂ 0) (κ₃ s) s :=
            (hκ' s hsIcc).sub_const (κ₂ 0)
          exact hd1.sub hd2
        rw [hd.deriv]
        linarith [(abs_le.mp (hbound s hsIcc)).2]
    intro s hs
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) J := ⟨le_rfl, hJ⟩
    have hm := hmono h0 hs hs.1
    simp only [mul_zero, sub_self] at hm
    linarith
  have hκ_lower : ∀ s ∈ Set.Icc (0 : ℝ) J, -(K3 * s) ≤ κ₂ s - κ₂ 0 := by
    have hmono : MonotoneOn (fun s => (κ₂ s - κ₂ 0) + K3 * s) (Set.Icc (0 : ℝ) J) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 J)
      · intro s hs
        have hc1 : ContinuousAt (fun t => κ₂ t - κ₂ 0) s :=
          (hκ' s hs).continuousAt.sub continuousAt_const
        have hc2 : ContinuousAt (fun t => K3 * t) s := continuousAt_const.mul continuousAt_id
        exact (hc1.add hc2).continuousWithinAt
      · intro s hs
        have hsIcc : s ∈ Set.Icc (0 : ℝ) J := interior_subset hs
        have hd : HasDerivAt (fun t => (κ₂ t - κ₂ 0) + K3 * t) (κ₃ s + K3) s := by
          have hd1 : HasDerivAt (fun t => κ₂ t - κ₂ 0) (κ₃ s) s :=
            (hκ' s hsIcc).sub_const (κ₂ 0)
          have hd2 : HasDerivAt (fun t => K3 * t) K3 s := by
            simpa using (hasDerivAt_id s).const_mul K3
          exact hd1.add hd2
        exact hd.differentiableAt.differentiableWithinAt
      · intro s hs
        have hsIcc : s ∈ Set.Icc (0 : ℝ) J := interior_subset hs
        have hd : HasDerivAt (fun t => (κ₂ t - κ₂ 0) + K3 * t) (κ₃ s + K3) s := by
          have hd1 : HasDerivAt (fun t => κ₂ t - κ₂ 0) (κ₃ s) s :=
            (hκ' s hsIcc).sub_const (κ₂ 0)
          have hd2 : HasDerivAt (fun t => K3 * t) K3 s := by
            simpa using (hasDerivAt_id s).const_mul K3
          exact hd1.add hd2
        rw [hd.deriv]
        linarith [(abs_le.mp (hbound s hsIcc)).1]
    intro s hs
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) J := ⟨le_rfl, hJ⟩
    have hm := hmono h0 hs hs.1
    simp only [mul_zero, sub_self, add_zero] at hm
    linarith
  -- Step 2: Integrate to obtain the second-order bound on `centeringDefect`.
  have hdef_deriv : ∀ s ∈ Set.Icc (0 : ℝ) J,
      HasDerivAt (fun t => E_s t - E_s 0 - t * κ₂ 0) (κ₂ s - κ₂ 0) s := by
    intro s hs
    have hd1 : HasDerivAt (fun t => E_s t - E_s 0) (κ₂ s) s := (hE' s hs).sub_const (E_s 0)
    have hd2 : HasDerivAt (fun t => t * κ₂ 0) (κ₂ 0) s := by
      simpa using (hasDerivAt_id s).mul_const (κ₂ 0)
    exact hd1.sub hd2
  have hquad_deriv : ∀ s : ℝ, HasDerivAt (fun t => (t ^ 2 / 2) * K3) (K3 * s) s := by
    intro s
    have hd1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    have hd2 : HasDerivAt (fun t : ℝ => (t ^ 2 / 2) * K3) ((2 * s / 2) * K3) s :=
      (hd1.div_const 2).mul_const K3
    convert hd2 using 1
    ring
  have hupper : centeringDefect E_s (κ₂ 0) J ≤ (J ^ 2 / 2) * K3 := by
    have hmono : MonotoneOn (fun t => (t ^ 2 / 2) * K3 - (E_s t - E_s 0 - t * κ₂ 0))
        (Set.Icc (0 : ℝ) J) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 J)
      · intro s hs
        exact ((hquad_deriv s).continuousAt.sub (hdef_deriv s hs).continuousAt).continuousWithinAt
      · intro s hs
        have hsIcc : s ∈ Set.Icc (0 : ℝ) J := interior_subset hs
        exact ((hquad_deriv s).sub (hdef_deriv s hsIcc)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hsIcc : s ∈ Set.Icc (0 : ℝ) J := interior_subset hs
        have hd : HasDerivAt (fun t => (t ^ 2 / 2) * K3 - (E_s t - E_s 0 - t * κ₂ 0))
            (K3 * s - (κ₂ s - κ₂ 0)) s := (hquad_deriv s).sub (hdef_deriv s hsIcc)
        rw [hd.deriv]
        linarith [hκ_upper s hsIcc]
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) J := ⟨le_rfl, hJ⟩
    have hJmem : J ∈ Set.Icc (0 : ℝ) J := ⟨hJ, le_rfl⟩
    have hm := hmono h0 hJmem hJ
    unfold centeringDefect
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul,
      sub_self] at hm
    linarith
  have hlower : -((J ^ 2 / 2) * K3) ≤ centeringDefect E_s (κ₂ 0) J := by
    have hmono : MonotoneOn (fun t => (E_s t - E_s 0 - t * κ₂ 0) + (t ^ 2 / 2) * K3)
        (Set.Icc (0 : ℝ) J) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 J)
      · intro s hs
        exact ((hdef_deriv s hs).continuousAt.add (hquad_deriv s).continuousAt).continuousWithinAt
      · intro s hs
        have hsIcc : s ∈ Set.Icc (0 : ℝ) J := interior_subset hs
        exact ((hdef_deriv s hsIcc).add (hquad_deriv s)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hsIcc : s ∈ Set.Icc (0 : ℝ) J := interior_subset hs
        have hd : HasDerivAt (fun t => (E_s t - E_s 0 - t * κ₂ 0) + (t ^ 2 / 2) * K3)
            ((κ₂ s - κ₂ 0) + K3 * s) s := (hdef_deriv s hsIcc).add (hquad_deriv s)
        rw [hd.deriv]
        linarith [hκ_lower s hsIcc]
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) J := ⟨le_rfl, hJ⟩
    have hJmem : J ∈ Set.Icc (0 : ℝ) J := ⟨hJ, le_rfl⟩
    have hm := hmono h0 hJmem hJ
    unfold centeringDefect
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul,
      sub_self, add_zero] at hm
    linarith
  have _ := hK3
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- **Explicit Hypothesis `(S)` Conditional Small-Field / Large-Field Split (Liu v5 Candidate):**
    Packages the open analytical hypotheses (`p_bad`, `C_good`, good-field Poincaré `H_E / H_V`,
    and bad-event envelope `M_osc`) explicitly as typed inputs — never hidden inside definitions. -/
structure HypothesisS_Split {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (G : Set Ω) (f gradSq : Ω → ℝ) (c_G C_good M_osc : ℝ) : Prop where
  meas_G : MeasurableSet G
  C_good_nonneg : 0 ≤ C_good
  M_osc_nonneg : 0 ≤ M_osc
  gradSq_nonneg : ∀ ω, 0 ≤ gradSq ω
  int_gradSq : Integrable gradSq μ
  bad_envelope : ∀ ω, ω ∉ G → |f ω - c_G| ≤ M_osc
  good_poincare : ∫ ω in G, (f ω - c_G) ^ 2 ∂μ ≤ C_good * ∫ ω in G, gradSq ω ∂μ

/-- **Genuine Measure-Theoretic Two-Piece Conditional Variance Bound under Hypothesis `(S)`:**
    For any probability measure `μ` (e.g., the conditional Wilson law on `Q_L`) and any
    `f ∈ L²(μ)` satisfying `HypothesisS_Split μ G f gradSq c_G C_good M_osc`,
      `Var[f; μ] ≤ C_good * ∫ gradSq ∂μ + (μ Gᶜ).toReal * M_osc ^ 2`.
    This separates cleanly the good-field Poincaré term `C_good * D_total` from the
    connected large-field defect penalty `p_bad(Q_L, β) * M_osc ^ 2`. -/
theorem hypothesisS_two_piece_condVar_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : Set Ω} {f gradSq : Ω → ℝ} {c_G C_good M_osc : ℝ}
    (hf : MemLp f 2 μ)
    (hS : HypothesisS_Split μ G f gradSq c_G C_good M_osc) :
    Var[f; μ] ≤ C_good * (∫ ω, gradSq ω ∂μ) + (μ Gᶜ).toReal * M_osc ^ 2 := by
  -- Step 1: `Var[f; μ] ≤ ∫ (f - c_G)^2 ∂μ` (mean minimizes L² distance).
  have hmean_min : Var[f; μ] ≤ ∫ ω, (f ω - c_G) ^ 2 ∂μ := by
    have hvar_eq : Var[f; μ] = ∫ ω, (f ω - μ[f]) ^ 2 ∂μ :=
      variance_eq_integral hf.aemeasurable
    rw [hvar_eq]
    have hdiff_int : Integrable (fun ω => f ω - μ[f]) μ :=
      (hf.integrable one_le_two).sub (integrable_const _)
    have hsq1 : Integrable (fun ω => (f ω - μ[f]) ^ 2) μ :=
      (hf.sub (memLp_const (μ[f]))).integrable_sq
    have hsq2 : Integrable (fun ω => (f ω - c_G) ^ 2) μ :=
      (hf.sub (memLp_const c_G)).integrable_sq
    have hexp : (fun ω => (f ω - c_G) ^ 2) =
        fun ω => ((f ω - μ[f]) ^ 2 + 2 * (μ[f] - c_G) * (f ω - μ[f])) + (μ[f] - c_G) ^ 2 := by
      funext ω; ring
    have hcross_zero : ∫ ω, (f ω - μ[f]) ∂μ = 0 := by
      rw [integral_sub (hf.integrable one_le_two) (integrable_const _)]
      simp [integral_const]
    have hsplit : ∫ ω, (f ω - c_G) ^ 2 ∂μ =
        (∫ ω, (f ω - μ[f]) ^ 2 ∂μ) + (μ[f] - c_G) ^ 2 := by
      rw [hexp]
      have h1 : Integrable (fun ω => 2 * (μ[f] - c_G) * (f ω - μ[f])) μ :=
        hdiff_int.const_mul (2 * (μ[f] - c_G))
      have hsum1 : Integrable (fun ω => (f ω - μ[f]) ^ 2 + 2 * (μ[f] - c_G) * (f ω - μ[f])) μ :=
        hsq1.add h1
      have e1 : ∫ ω, ((f ω - μ[f]) ^ 2 + 2 * (μ[f] - c_G) * (f ω - μ[f])) + (μ[f] - c_G) ^ 2 ∂μ =
          (∫ ω, (f ω - μ[f]) ^ 2 + 2 * (μ[f] - c_G) * (f ω - μ[f]) ∂μ) +
            ∫ _ω, (μ[f] - c_G) ^ 2 ∂μ :=
        integral_add hsum1 (integrable_const _)
      have e2 : ∫ ω, (f ω - μ[f]) ^ 2 + 2 * (μ[f] - c_G) * (f ω - μ[f]) ∂μ =
          (∫ ω, (f ω - μ[f]) ^ 2 ∂μ) + ∫ ω, 2 * (μ[f] - c_G) * (f ω - μ[f]) ∂μ :=
        integral_add hsq1 h1
      rw [e1, e2, integral_const_mul, hcross_zero, mul_zero, add_zero]
      simp [integral_const]
    rw [hsplit]
    linarith [sq_nonneg (μ[f] - c_G)]
  -- Step 2: Split `∫ (f - c_G)^2` over `G` and `Gᶜ`.
  have hsq_int : Integrable (fun ω => (f ω - c_G) ^ 2) μ :=
    (hf.sub (memLp_const c_G)).integrable_sq
  have hsplit_G : ∫ ω, (f ω - c_G) ^ 2 ∂μ =
      (∫ ω in G, (f ω - c_G) ^ 2 ∂μ) + ∫ ω in Gᶜ, (f ω - c_G) ^ 2 ∂μ := by
    rw [← setIntegral_union disjoint_compl_right hS.meas_G.compl
      hsq_int.integrableOn hsq_int.integrableOn, union_compl_self, setIntegral_univ]
  -- Step 3: Bound the good piece via `hS.good_poincare` + monotonicity of `∫ gradSq`.
  have hgood_le : ∫ ω in G, (f ω - c_G) ^ 2 ∂μ ≤ C_good * ∫ ω, gradSq ω ∂μ := by
    have hmono : ∫ ω in G, gradSq ω ∂μ ≤ ∫ ω, gradSq ω ∂μ :=
      setIntegral_le_integral hS.int_gradSq (Eventually.of_forall hS.gradSq_nonneg)
    exact hS.good_poincare.trans (mul_le_mul_of_nonneg_left hmono hS.C_good_nonneg)
  -- Step 4: Bound the bad piece via `hS.bad_envelope`.
  have hbad_le : ∫ ω in Gᶜ, (f ω - c_G) ^ 2 ∂μ ≤ (μ Gᶜ).toReal * M_osc ^ 2 := by
    have h1 : ∫ ω in Gᶜ, (f ω - c_G) ^ 2 ∂μ ≤ ∫ _ in Gᶜ, M_osc ^ 2 ∂μ := by
      refine setIntegral_mono_on hsq_int.integrableOn
        (integrableOn_const (hs := measure_ne_top μ Gᶜ)) hS.meas_G.compl fun ω hω => ?_
      have habs : |f ω - c_G| ≤ M_osc := hS.bad_envelope ω hω
      have hsq : |f ω - c_G| ^ 2 ≤ M_osc ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa [sq_abs] using hsq
    simpa [setIntegral_const, smul_eq_mul, Measure.real] using h1
  linarith

/-- **Vacuum Transport (`π = ψ₀² · Haar`) vs. Open/Fixed-Boundary Cube `Q_L` & RS-1/RS-2/RS-4
    Soft-Mode Bottleneck:**
    Combines:
    1. RS-1 (`ResamplingTransferComparator.vacuum_condVar_le_three_halves_dirichlet`): on the
       infinite-time vacuum law `π = groundStateMeasure E`, any colour-resampling conditional
       variance `∫ Var[f(Y₀) | m] ≤ (3/2) * E_T(f)` where `E_T(f) = ⟨ψ, (1 - T_norm) ψ⟩`,
       so any colour-resampling coercivity `κ_R * Var_π(f) ≤ E_R(f)` transports to a transfer
       gap lower bound `γ_T ≥ (2/3) * κ_R` (with RS-2 exterior factor `C_ext ≥ 1` scaling
       `κ_R = κ_cube / C_ext` when transported from open/fixed-boundary `Q_L`).
    2. RS-4 (`BridgeOneSoftModes.fixedBox_kappa_little_o`): on a fixed physical box
       `L(a) = ⌈ℓ / a⌉₊` as `a → 0⁺` with `β(a) → ∞`, if the colour coercivity satisfies the
       heat-bath soft-mode upper bound `κ_R(a) * v₀ * β(a) * ⌈ℓ / a⌉₊ ≤ K`, then the
       RS-1/RS-2 transported lower-bound certificate `(2 / 3) * (κ_R(a) / C_ext)` is **`o(a)`**
       (`∀ c > 0, ∀ᶠ a in 𝓝[>] 0, (2 / 3) * (κ_R(a) / C_ext) < c * a`). This shows that the
       lower-bound certificate furnished by direct comparison via `E_T ≥ (2/3) E_R` is `o(a)`
       under these premises; it gives no upper bound on the physical transfer gap itself. -/
theorem direct_R_comparison_hits_soft_mode_bottleneck
    {κ_R β : ℝ → ℝ} {K ℓ v₀ C_ext : ℝ}
    (hK : 0 ≤ K) (hℓ : 0 < ℓ) (hv : 0 < v₀) (hCext : 1 ≤ C_ext)
    (hβ : Tendsto β (𝓝[>] 0) atTop)
    (hbound : ∀ᶠ a in 𝓝[>] 0, κ_R a * v₀ * β a * (⌈ℓ / a⌉₊ : ℝ) ≤ K) :
    ∀ c : ℝ, 0 < c → ∀ᶠ a in 𝓝[>] 0, (2 / 3 : ℝ) * (κ_R a / C_ext) < c * a := by
  intro c hc
  have hlittle := fixedBox_kappa_little_o hK hℓ hv hβ hbound ((3 / 2 : ℝ) * C_ext * c) (by positivity)
  filter_upwards [hlittle] with a ha
  have hCpos : 0 < C_ext := by linarith
  have h1 : κ_R a / C_ext < (3 / 2 : ℝ) * c * a := by
    rw [div_lt_iff₀ hCpos]
    linarith
  linarith

/-- Explicit wiring of RS-1 (`vacuum_condVar_le_three_halves_dirichlet`) and RS-4
    (`toron_total_variance`) on the canonical periodic spatial torus `spatialTorus3D L`:
    for any vacuum three-slice law `hY` and bounded measurable `f` with `σ(Yₘ, Y₁) ⊆ m`,
    the total vacuum variance splits into hard + toron-soft pieces via `toron_total_variance`,
    while the conditional resampling variance is bounded by `(3/2) * E_T(f)`. -/
theorem vacuum_toron_split_and_transfer_comparator
    {L : ℕ} [NeZero L] {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) {Ym Y0 Y1 : Ω → SpatialConfig (spatialTorus3D L)}
    (hY : VacuumThreeSliceLaw E μ Ym Y0 Y1)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))
    (hXmm : StronglyMeasurable[m] (fun ω => f (Ym ω)))
    (hX1m : StronglyMeasurable[m] (fun ω => f (Y1 ω))) :
    (groundStateMeasure E)[Var[f; groundStateMeasure E | toronSigma]] +
        Var[(groundStateMeasure E)[f | toronSigma]; groundStateMeasure E] =
      Var[f; groundStateMeasure E] ∧
    ∫ ω, Var[(fun ω => f (Y0 ω)); μ | m] ω ∂μ ≤
      (3 / 2) * (l2Inner (sliceHaar (spatialTorus3D L)) (E.ψ0 * f) (E.ψ0 * f) -
        l2Inner (sliceHaar (spatialTorus3D L)) (E.ψ0 * f) (transferOpNorm E (E.ψ0 * f))) := by
  haveI : IsProbabilityMeasure (groundStateMeasure E) :=
    isProbabilityMeasure_groundStateMeasure E
  have hf_memLp : MemLp f 2 (groundStateMeasure E) := by
    obtain ⟨M, hM⟩ := f.bounded'
    exact MemLp.of_bound f.measurable'.aestronglyMeasurable M
      (Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hM U)
  exact ⟨toron_total_variance (groundStateMeasure E) hf_memLp,
    vacuum_condVar_le_three_halves_dirichlet hm hβ E hY f hXmm hX1m⟩

end CenteringDefectAndHypothesisS

-- ============================================================================
-- Section 3: Late-Translate Matched Stress-Insertion Acceptance Test
--            (Wired Directly to `WilsonLateTranslateSpectralExclusionBridge`
--             & `WilsonStressMultipletInfrared`)
-- ============================================================================

section LateTranslateAcceptanceTest

/-- **Section 3(a) — Cube-Derived Physical Mass Wired to Late-Translate Spectral Exclusion:**
    Given a fixed-physical-cube contraction `0 < ρ < 1` on physical side `ℓ > 0` yielding
    physical mass `M = dsPhysicalMass ρ ℓ = (-Real.log ρ) / ℓ > 0`, if a matched stress
    packet family (spectral measure `ν`, fixed physical shift `s > 0`, with each integer
    translate `t : ℕ` held fixed through the mesh-then-volume pass) satisfies the uniform
    relative low-frequency dissipation bound `B_{F_t}(M) ≤ b * Q_{F_t}` with a single `b < 1`
    across ALL `t : ℕ`, then:
    1. `ν((0, M)) = 0` (zero dissipative spectral weight on `(0, M)`), AND
    2. The Euclidean two-point correlator decays exponentially at physical mass `M` for all
       `τ ≥ 0`. -/
theorem cube_ds_uniform_decay_excludes_soft_spectrum
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    {ρ ℓ s b : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hℓ : 0 < ℓ) (hs : 0 < s) (hb : b < 1)
    (hbound : ∀ t : ℕ,
      lowFreqDissip ν s (dsPhysicalMass ρ ℓ) t ≤ b * totalDissip ν s t) :
    ν (Ioo (0 : ℝ) (dsPhysicalMass ρ ℓ)) = 0 ∧
      ∀ τ : ℝ, 0 ≤ τ →
        0 ≤ (∫ E in Ici (0 : ℝ), Real.exp (-(τ * E)) ∂ν) - (ν {(0 : ℝ)}).toReal ∧
        (∫ E in Ici (0 : ℝ), Real.exp (-(τ * E)) ∂ν) - (ν {(0 : ℝ)}).toReal ≤
          (ν (Ici (dsPhysicalMass ρ ℓ))).toReal * Real.exp (-(τ * dsPhysicalMass ρ ℓ)) := by
  have hM : 0 < dsPhysicalMass ρ ℓ := dsPhysicalMass_pos hρ0 hρ1 hℓ
  have hhole : ν (Ioo (0 : ℝ) (dsPhysicalMass ρ ℓ)) = 0 :=
    uniform_relative_dissipation_bound_forces_spectral_hole ν hs hM hb hbound
  exact ⟨hhole, fun τ hτ => spectral_hole_implies_exp_correlator_decay ν hM hτ hhole⟩

/-- **Matched Stress-Multiplet Fixed-Packet Shell Ratio (`WilsonStressInfrared` Wiring):**
    When `mass ≤ soft ≤ radius / 2`, the conserved stress-multiplet infrared bound
    `WilsonStressInfrared.massive_soft_le_hard` achieves a strict fixed-packet ratio
    `(160 / 9) * (soft / radius)^6 ≤ 5 / 18 < 1`. This illustrates concretely how a single
    fixed-`t` shell estimate clears `b < 1` without yet ruling out late-translate degradation. -/
theorem stress_shell_ratio_strictly_lt_one (mass soft radius : ℝ)
    (hm : 0 < mass) (hms : mass ≤ soft) (hs : soft ≤ radius / 2) :
    (160 / 9 : ℝ) * (soft / radius) ^ 6 ≤ 5 / 18 ∧
      (∫ e in 0..soft, (4 * (e / mass) ^ 4) * WilsonTraceInfrared.shellDensity mass e) ≤
        (5 / 18 : ℝ) *
          (∫ e in radius..(2 * radius),
            ((2 / 15) * ((e ^ 2 - mass ^ 2) / mass ^ 2) ^ 2) *
              WilsonTraceInfrared.shellDensity mass e) := by
  have hr₀ : 0 < radius := by linarith
  have hs₀ : 0 < soft := hm.trans_le hms
  have hquot : soft / radius ≤ 1 / 2 := by
    rw [div_le_iff₀ hr₀]; linarith
  have hpow : (soft / radius) ^ 6 ≤ (1 / 2 : ℝ) ^ 6 :=
    pow_le_pow_left₀ (div_nonneg hs₀.le hr₀.le) hquot 6
  have hratio_le : (160 / 9 : ℝ) * (soft / radius) ^ 6 ≤ 5 / 18 := by
    have hnum : (160 / 9 : ℝ) * (1 / 2 : ℝ) ^ 6 = 5 / 18 := by norm_num
    nlinarith
  have hhard_nn : 0 ≤ ∫ e in radius..(2 * radius),
      ((2 / 15) * ((e ^ 2 - mass ^ 2) / mass ^ 2) ^ 2) *
        WilsonTraceInfrared.shellDensity mass e := by
    refine intervalIntegral.integral_nonneg (by linarith) fun e _ => ?_
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hmain := massive_soft_le_hard mass soft radius hm hms hs
  refine ⟨hratio_le, hmain.trans (mul_le_mul_of_nonneg_right hratio_le hhard_nn)⟩

/-- **Section 3(b) — Degrading-Constant Counterexample / Acceptance Check:**
    For ANY `s > 0`, `M > 0`, and `0 < u < M`, there exists a finite positive Borel spectral
    measure `ν` supported on `[0, ∞)` (explicitly `ν = δ_u + δ_{2M}`) and a sequence of
    strictly sub-unit constants `b : ℕ → ℝ` satisfying:
    1. `∀ t : ℕ, b t < 1`,
    2. `∀ t : ℕ, lowFreqDissip ν s M t ≤ b t * totalDissip ν s t`,
    3. `1 - b t ≤ (totalDissip ν s 0 / bandDissip ν s u) * exp(-2 t (M - u))` and
       `Tendsto b atTop (𝓝 1)` (the constant degrades exponentially to `1` as `t → ∞`),
    4. YET `ν((0, M)) ≠ 0` (strictly positive soft-band spectral weight!).

    This proves rigorously why any cube/packet bound whose relative constant `b_t` degrades
    toward `1` with translate `t` (or cube side `L` without screening), as well as fixed-packet
    bounds, Gaussian control, or compactness alone, does NOT exclude `(0, M)`. -/
theorem degrading_constant_late_translate_counterexample
    {s u M : ℝ} (hs : 0 < s) (hu : 0 < u) (huM : u < M) :
    ∃ (ν : Measure ℝ) (b : ℕ → ℝ),
      IsFiniteMeasure ν ∧
      ν (Ici (0 : ℝ))ᶜ = 0 ∧
      (∀ t : ℕ, b t < 1) ∧
      (∀ t : ℕ, lowFreqDissip ν s M t ≤ b t * totalDissip ν s t) ∧
      (∀ t : ℕ, 1 - b t ≤
        (totalDissip ν s 0 / bandDissip ν s u) * Real.exp (-(2 * (t : ℝ) * (M - u)))) ∧
      Tendsto b atTop (𝓝 1) ∧
      ν (Ioo (0 : ℝ) M) ≠ 0 := by
  have hM : 0 < M := hu.trans huM
  let ν : Measure ℝ := Measure.dirac u + Measure.dirac (2 * M)
  haveI : IsFiniteMeasure ν := ⟨by dsimp [ν]; simp⟩
  let b : ℕ → ℝ := fun t => lowFreqDissip ν s M t / totalDissip ν s t
  -- Exact evaluation of `bandDissip ν s u`, `lowFreqDissip ν s M t`, and `totalDissip ν s t`.
  have hband : bandDissip ν s u = dissipWeight s u := by
    unfold bandDissip
    dsimp [ν]
    have hadd := integral_add_measure
      (μ := (Measure.dirac u).restrict (Ioc (0 : ℝ) u))
      (ν := (Measure.dirac (2 * M)).restrict (Ioc (0 : ℝ) u))
      (integrableOn_dissipWeight (Measure.dirac u) hs.le measurableSet_Ioc (fun _ h => h.1.le))
      (integrableOn_dissipWeight (Measure.dirac (2 * M)) hs.le measurableSet_Ioc (fun _ h => h.1.le))
    rw [Measure.restrict_add, hadd,
      setIntegral_dirac' (continuous_dissipWeight s).stronglyMeasurable u measurableSet_Ioc,
      setIntegral_dirac' (continuous_dissipWeight s).stronglyMeasurable (2 * M) measurableSet_Ioc]
    simp only [mem_Ioc]
    rw [if_pos ⟨hu, le_rfl⟩, if_neg (by intro h; linarith), add_zero]
  have hw_pos : 0 < bandDissip ν s u := by
    rw [hband]
    exact dissipWeight_pos hs hu
  have hlow_eq : ∀ t : ℕ, lowFreqDissip ν s M t = transDissipWeight s t u := by
    intro t
    unfold lowFreqDissip
    dsimp [ν]
    have hadd := integral_add_measure
      (μ := (Measure.dirac u).restrict (Ioo (0 : ℝ) M))
      (ν := (Measure.dirac (2 * M)).restrict (Ioo (0 : ℝ) M))
      (integrableOn_transDissipWeight (Measure.dirac u) hs.le t measurableSet_Ioo (fun _ h => h.1.le))
      (integrableOn_transDissipWeight (Measure.dirac (2 * M)) hs.le t measurableSet_Ioo (fun _ h => h.1.le))
    rw [Measure.restrict_add, hadd,
      setIntegral_dirac' (continuous_transDissipWeight s t).stronglyMeasurable u measurableSet_Ioo,
      setIntegral_dirac' (continuous_transDissipWeight s t).stronglyMeasurable (2 * M) measurableSet_Ioo]
    simp only [mem_Ioo]
    rw [if_pos ⟨hu, huM⟩, if_neg (by intro h; linarith), add_zero]
  have htot_eq : ∀ t : ℕ,
      totalDissip ν s t = transDissipWeight s t u + transDissipWeight s t (2 * M) := by
    intro t
    unfold totalDissip
    dsimp [ν]
    have hadd := integral_add_measure
      (μ := (Measure.dirac u).restrict (Ici (0 : ℝ)))
      (ν := (Measure.dirac (2 * M)).restrict (Ici (0 : ℝ)))
      (integrableOn_transDissipWeight (Measure.dirac u) hs.le t measurableSet_Ici Subset.rfl)
      (integrableOn_transDissipWeight (Measure.dirac (2 * M)) hs.le t measurableSet_Ici Subset.rfl)
    rw [Measure.restrict_add, hadd,
      setIntegral_dirac' (continuous_transDissipWeight s t).stronglyMeasurable u measurableSet_Ici,
      setIntegral_dirac' (continuous_transDissipWeight s t).stronglyMeasurable (2 * M) measurableSet_Ici]
    simp only [mem_Ici]
    rw [if_pos hu.le, if_pos (by linarith)]
  have hbt_lt_one : ∀ t : ℕ, b t < 1 := by
    intro t
    dsimp [b]
    rw [hlow_eq t, htot_eq t]
    have h1 : 0 < transDissipWeight s t u :=
      mul_pos (Real.exp_pos _) (dissipWeight_pos hs hu)
    have h2 : 0 < transDissipWeight s t (2 * M) :=
      mul_pos (Real.exp_pos _) (dissipWeight_pos hs (by linarith))
    rw [div_lt_one (by linarith)]
    linarith
  have hbt_bound : ∀ t : ℕ, lowFreqDissip ν s M t ≤ b t * totalDissip ν s t := by
    intro t
    have hQpos : 0 < totalDissip ν s t :=
      (late_translate_dissipation_gap_ratio_le ν hs.le hu huM hw_pos t).1
    dsimp [b]
    rw [div_mul_cancel₀ _ hQpos.ne']
  have hgap_bound : ∀ t : ℕ, 1 - b t ≤
      (totalDissip ν s 0 / bandDissip ν s u) * Real.exp (-(2 * (t : ℝ) * (M - u))) := fun t =>
    (late_translate_dissipation_gap_ratio_le ν hs.le hu huM hw_pos t).2
  have htend : Tendsto b atTop (𝓝 1) := by
    have htend_rhs : Tendsto (fun t : ℕ =>
        (totalDissip ν s 0 / bandDissip ν s u) * Real.exp (-(2 * (t : ℝ) * (M - u))))
        atTop (𝓝 0) := by
      have hlin : Tendsto (fun t : ℕ => -(2 * (M - u)) * (t : ℝ)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
      have hexp : Tendsto (fun t : ℕ => Real.exp (-(2 * (t : ℝ) * (M - u)))) atTop (𝓝 0) := by
        have harg : (fun t : ℕ => Real.exp (-(2 * (t : ℝ) * (M - u)))) =
            fun t : ℕ => Real.exp (-(2 * (M - u)) * (t : ℝ)) := by
          funext t; congr 1; ring
        rw [harg]
        exact Real.tendsto_exp_atBot.comp hlin
      simpa using hexp.const_mul (totalDissip ν s 0 / bandDissip ν s u)
    have h1sub : Tendsto (fun t : ℕ => 1 - b t) atTop (𝓝 0) :=
      squeeze_zero (fun t => by linarith [hbt_lt_one t]) hgap_bound htend_rhs
    have hrew : b = fun t : ℕ => 1 - (1 - b t) := by funext t; ring
    rw [hrew]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1sub
  refine ⟨ν, b, inferInstance, ?_, hbt_lt_one, hbt_bound, hgap_bound, htend, ?_⟩
  · -- Support inside `[0, ∞)`
    dsimp [ν]
    simp
    exact ⟨hu.le, by linarith⟩
  · -- Strictly positive spectral weight in `(0, M)`
    dsimp [ν]
    have hu_Ioo : u ∈ Ioo (0 : ℝ) M := ⟨hu, huM⟩
    simp [Measure.dirac_apply' _ measurableSet_Ioo, hu_Ioo]

end LateTranslateAcceptanceTest

-- ============================================================================
-- Section 4: Explicit Scope, Normalization, Order-of-Limits, & Irreducible
--            Missing Inequality Manifest
-- ============================================================================

section ManifestAndChain

/-- Explicit typed manifest recording the scale, normalization, overlap/volume constants,
    and order-of-limits parameters for the RS-7 fixed-physical-cube audit. -/
structure RS7ScopeManifest where
  /-- Fixed physical cube side `ℓ > 0`. -/
  physSide : ℝ
  physSide_pos : 0 < physSide
  /-- Lattice cube side `L ≥ 2` (`L = ⌈ℓ / a(β)⌉₊`). -/
  latticeSide : ℕ
  latticeSide_ge_two : 2 ≤ latticeSide
  /-- Interior screening constant `c_scr > 0` in `H_screen` (`influence(y → core) ≤ c_scr / L^3`). -/
  screeningConst : ℝ
  screeningConst_pos : 0 < screeningConst
  /-- Strict DS contraction threshold `24 * c_scr < 1`. -/
  screening_lt_threshold : 24 * screeningConst < 1
  /-- Physical time shift `s > 0` for matched stress-insertion dissipation. -/
  dissipShift : ℝ
  dissipShift_pos : 0 < dissipShift

/-- **End-to-End RS-7 Conditional Audit Chain (`H_screen` + `hlate` → DS + Spectral Hole):**
    Combines Sections 1 and 3 as two separate explicit premises (`hscreen` and `hlate`, NOT
    asserting that `hscreen` implies `hlate`): if a fixed physical cube `Q_L` (`L ≥ 2`)
    satisfies `H_screen` (`InteriorScreeningHypothesis L infl_core c_scr` with
    `0 < 24 * c_scr < 1`), AND separately a finite spectral measure `ν` satisfies the uniform
    late-translate relative dissipation bound `hlate` (`B_{F_t}(m_phys) ≤ b * Q_{F_t}`, `b < 1`,
    for all `t : ℕ`) at `m_phys = dsPhysicalMass (24 * c_scr) ℓ > 0`, then:
    1. `DobrushinShlosmanCondition infl_core (24 * c_scr)` holds on `Q_L`,
    2. `0 < dsPhysicalMass (24 * c_scr) ℓ`,
    3. `ν((0, m_phys)) = 0` (zero dissipative spectral weight below `m_phys`), and
    4. Euclidean two-point correlators decay exponentially at rate `m_phys` for all `τ ≥ 0`.
    The bridge from `hscreen` (cube DS contraction) to `hlate` (uniform late-translate relative
    dissipation on the matched stress source) remains an explicit open analytical obligation. -/
theorem rs7_fixed_physical_cube_audit_chain
    (M : RS7ScopeManifest)
    (infl_core : CubeBoundaryPlaq M.latticeSide → ℝ)
    (hscreen : InteriorScreeningHypothesis M.latticeSide infl_core M.screeningConst)
    (ν : Measure ℝ) [IsFiniteMeasure ν] {b : ℝ} (hb : b < 1)
    (hlate : ∀ t : ℕ,
      lowFreqDissip ν M.dissipShift (dsPhysicalMass (24 * M.screeningConst) M.physSide) t ≤
        b * totalDissip ν M.dissipShift t) :
    DobrushinShlosmanCondition infl_core (24 * M.screeningConst) ∧
    0 < dsPhysicalMass (24 * M.screeningConst) M.physSide ∧
    ν (Ioo (0 : ℝ) (dsPhysicalMass (24 * M.screeningConst) M.physSide)) = 0 ∧
    ∀ τ : ℝ, 0 ≤ τ →
      (∫ E in Ici (0 : ℝ), Real.exp (-(τ * E)) ∂ν) - (ν {(0 : ℝ)}).toReal ≤
        (ν (Ici (dsPhysicalMass (24 * M.screeningConst) M.physSide))).toReal *
          Real.exp (-(τ * dsPhysicalMass (24 * M.screeningConst) M.physSide)) := by
  have hL1 : 1 ≤ M.latticeSide := le_trans (by decide : 1 ≤ 2) M.latticeSide_ge_two
  have hρ0 : 0 < 24 * M.screeningConst := by linarith [M.screeningConst_pos]
  have hDS : DobrushinShlosmanCondition infl_core (24 * M.screeningConst) :=
    interior_screening_discharges_ds hL1 hscreen le_rfl M.screening_lt_threshold
  have hm_pos : 0 < dsPhysicalMass (24 * M.screeningConst) M.physSide :=
    dsPhysicalMass_pos hρ0 M.screening_lt_threshold M.physSide_pos
  obtain ⟨hhole, hdecay⟩ := cube_ds_uniform_decay_excludes_soft_spectrum
    ν hρ0 M.screening_lt_threshold M.physSide_pos M.dissipShift_pos hb hlate
  exact ⟨hDS, hm_pos, hhole, fun τ hτ => (hdecay τ hτ).2⟩

end ManifestAndChain

end

/-! ## Axiom Audit (must be strictly `[propext, Classical.choice, Quot.sound]`) -/

#print axioms card_boxV
#print axioms card_cubeBoundaryPlaq
#print axioms dsPhysicalMass_pos
#print axioms ds_influence_iteration_contraction
#print axioms ds_coarse_decay_to_physical_exp_decay
#print axioms naive_ds_sum_lower_bound
#print axioms naive_ds_sum_diverges_continuum
#print axioms naive_ds_criterion_fails_eventually
#print axioms interior_screening_discharges_ds
#print axioms averagedScreening_of_pointwise
#print axioms averaged_screening_discharges_ds
#print axioms screening_rate_necessary_for_ds
#print axioms centeringDefect_second_order_cumulant_bound
#print axioms hypothesisS_two_piece_condVar_bound
#print axioms direct_R_comparison_hits_soft_mode_bottleneck
#print axioms vacuum_toron_split_and_transfer_comparator
#print axioms cube_ds_uniform_decay_excludes_soft_spectrum
#print axioms stress_shell_ratio_strictly_lt_one
#print axioms degrading_constant_late_translate_counterexample
#print axioms rs7_fixed_physical_cube_audit_chain

end MathIR.YM.SU2RS7FixedPhysicalCubeDobrushin
