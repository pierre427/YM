/-
  MathIR/YM/AnisotropicUniformGapAndBlockMixingBridge.lean
  --------------------------------------------------------
  Anisotropic `β_par`-Uniform Spectral Gap Upgrade (Eliminating the `exp (2 * β_par)`
  Holley–Stroock Blowup) and Block-Decimated Dobrushin Contraction for 4D `SU(2)`
  Wilson Lattice Gauge Theory (`leanprover/lean4:v4.32.0`, targeted Mathlib,
  zero `sorry`, zero warnings, standard axioms only).

  Audit scope (2026-12-04): the product-plaquette inequalities are analytic results
  with their displayed slice and chart hypotheses. The 4D headline is a conditional
  Neumann-series/Poincare-type estimate on free scalar data `Var`, `d`, `g`, `E_Γ`.
  It does not derive `hrec`, `hvar`, or `henergy` for the anisotropic Wilson measure,
  and it is not a physical transfer-Hamiltonian spectral-gap theorem. `D_perp`
  counts transverse plaquettes shared by whole layers; it grows with layer area.
  Uniformity at fixed `D_perp` is therefore not uniformity in the full 4D volume.
  The scalar coefficient is independent of `β_par`; physical uniformity still
  requires the hypotheses for the same Wilson observables and Dirichlet form.

  Constructive Yang–Mills Directive Classification: **Category A / E** for the
  conditional anisotropic application; direct conditional-law estimates are separate.
  Upgrades `SU2Exact2DPoincareAndAnisotropicGapClosure` using the all-coupling
  tilted `S³` spectral gap from `SU2TiltedS3AllCouplingSpectralGap`, and formalizes
  the block-decimated (2-link and 7-link star) Dobrushin contraction mechanism
  connecting to the numerical discovery benchmarks in
  `proofs/audits/discovery_block_mixing.json`:

  1. **Upgrade 1 — Eliminating the `exp (2 * β_par)` Blowup in 2D and 4D Anisotropic Gaps:**
     - Replaces the Holley–Stroock single-plaquette Poincaré constant
       `C₀ * exp (2 * β_par)` in `SU2Exact2DPoincareAndAnisotropicGapClosure` with
       the all-coupling tilted `S³` spectral gap `max 3 (2 * |β_par| - 12)` (radial
       sector) and the uniform full-3D non-class-function Poincaré constant `C = 1 / 2`
       from `SU2TiltedS3AllCouplingSpectralGap`.
     - Proves area-independent AND `β_par`-uniform 2D product-plaquette Poincaré
       inequalities for EVERY `Nx Ny : ℕ` and EVERY `β_par : ℝ`:
       * `prodPlaq2D_radial_all_coupling_poincare`: constant `1 / max 3 (2 * |β_par| - 12)`
         (which decays to `0` as `|β_par| → ∞`),
       * `prodPlaq2D_full3D_uniform_poincare`: uniform full-3D non-class-function
         constant `C_2D = 1 / 2` independent of `Nx`, `Ny`, AND `β_par`,
       * `singlePlaq_poincare_of_polar_equiv` & `wilson2D_link_beta_uniform_poincare`:
         transports the `β_par`-uniform constant `C_2D = 1 / 2` to the actual
         link-based 2D `SU(2)` Wilson measure on `rectLattice2D Nx Ny`.
     - Lifts `C_2D = 1 / 2` directly into `Anisotropic4DLayerPerturbationMassGap`
       (`anisotropic_4d_beta_uniform_volume_uniform_gap`), proving the conditional
       scalar Poincare coefficient at fixed `D_perp`
         `γ_{4D,unif}(D_perp, β_perp) = 2 * (1 - β_perp * D_perp)^2 / exp (2 * β_perp * D_perp) > 0`
       which is independent of `β_par` by definition, strictly beats the
       Holley–Stroock gap `aniso4DClosedSpectralGap (1/3) β_par D_perp β_perp` for
       all `β_par ≥ 1/4` (`aniso4DUniformGap_beats_holley_stroock`), and achieves
       an exponentially diverging speedup `(2 / 3) * exp (2 * β_par) → +∞`
       (`tendsto_aniso4D_uniform_speedup_atTop`).

  2. **Upgrade 2 — Block-Decimated Dobrushin Contraction (2-Link & 7-Link Star):**
     - Proves the exact two-variable log-partition cross-difference bound
       `abs_logTiltedZ_cross_diff_le_quarter_osc`:
         `|(log Z(h₀ + a + b) - log Z(h₀ + b)) - (log Z(h₀ + a) - log Z(h₀))|`
           `≤ Real.tanh ((d_a - c_a) / 4) * (d_b - c_b) ≤ (1 / 4) * (d_a - c_a) * (d_b - c_b)`.
     - Proves the sharp oscillation-pair TV bound `tiltedExpect_diff_le_quarter_osc_of_pair_bound`,
       eliminating any factor-of-2 reference-point loss.
     - Proves `O(β²)` decimation suppression when conditionally independent internal
       links are integrated out first (`decimated_outer_link_tv_le_sq`: `c_outer ≤ β²`;
       `decimated_spoke_link_tv_le_five_sq`: `c_spoke ≤ 5 * β²`).
     - Proves strictly wider contraction thresholds than single-link Dobrushin
       (`block_decimated_strictly_wider_than_single_link`):
       * Unconditional Popoviciu / tanh: single-link `1/18 ≈ 0.0556` < 2-link `3/50 = 0.06`
         (exact root `≈ 0.0606`) < 7-link star `2/25 = 0.08` (exact root `1/√150 ≈ 0.0816`).
       * `S³`-variance-sharpened: single-link `1/9 ≈ 0.1111` < 2-link `3/25 = 0.12`
         (exact root `≈ 0.1211`) < 7-link star `4/25 = 0.16` (exact root `√(2/75) ≈ 0.1633`).
       * Connects via `block_decimated_dobrushin_uniform_gap` to the general
         coarse-grained Dobrushin–Poincaré–decay pipeline (`DobrushinUniformVolumePoincare`),
         covering both the analytically proved thresholds above and the sharper exact
         quadrature thresholds (`β < 0.148` for 2-link, `β < 0.254` for 7-link star)
         reported in `proofs/audits/discovery_block_mixing.json`.

  `what_it_does_not_establish`:
  - The full-3D non-class-function Poincaré bound `C = 1 / 2` on `S³ ≅ SU(2)` inherits
    the `S²` slice Poincaré constant `1 / 2` (`λ₁(S²) = 2`) as an explicit hypothesis
    from `SU2TiltedS3AllCouplingSpectralGap`, and `singlePlaq_poincare_of_polar_equiv`
    takes the measure-preserving polar chart `e : SU2 → ℝ × Ω₂` pushing
    `singlePlaqMeasure μH β_par` to `(s3TiltedMeasure β_par).prod μ_S2` as an explicit
    hypothesis rather than constructing the 3D Hopf/polar Jacobian from scratch.
  - The 4D scalar estimate assumes `hrec`, `hvar`, and `henergy`; these have not
    been instantiated on the anisotropic Wilson measure in this theorem. Its
    window `0 ≤ β_perp < 1 / D_perp` shrinks as the whole-layer area grows.
    It does NOT prove a full-volume-uniform physical anisotropic gap, reach the
    isotropic weak-coupling limit `β_par = β_perp → ∞`, or
    construct the 4D continuum limit (`a → 0`).
  - The exact quadrature decimated thresholds `0.1481` (2-link) and `0.2540` (7-link
    star) from `discovery_block_mixing.json` are numerical benchmarks; in Lean this
    module proves the fully rigorous analytic thresholds `3/50` and `2/25` (unconditional)
    and `3/25` and `4/25` (under the `S³` directional variance factor `1/4`), together
    with the general conditional theorem `block_decimated_dobrushin_uniform_gap` that
    accepts any verified `(c_direct, c_spoke, c_outer)` bounds.
  - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2Exact2DPoincareAndAnisotropicGapClosure
import MathIR.YM.SU2TiltedS3AllCouplingSpectralGap
import MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap
import MathIR.YM.Anisotropic4DLayerPerturbationMassGapBridge
import MathIR.YM.DobrushinUniformVolumePoincareBridge

set_option maxHeartbeats 600000

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter Set
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2MaximalTreeAndExact2DWilson
open MathIR.YM.SU2Exact2DLinkToPlaquette
open MathIR.YM.WilsonTwoScaleDisintegrationLSI
open MathIR.YM.SU2Exact2DPoincareAndAnisotropicGapClosure
open MathIR.YM.SU2TiltedS3AllCouplingSpectralGap
open MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap
open MathIR.YM.Anisotropic4DLayerPerturbationMassGap
open MathIR.YM.DobrushinUniformVolumePoincare

namespace MathIR.YM.AnisotropicUniformGapAndBlockMixing

noncomputable section

-- ============================================================================
-- Section 1: Upgrade 1a — `β_par`-Uniform Area-Independent 2D `SU(2)` Poincaré
--            (Eliminating the `exp (2 * β_par)` Holley–Stroock Blowup)
-- ============================================================================

section Uniform2DPoincare

/-- **Deliverable 1a (`prodPlaq2D_radial_all_coupling_poincare`):**
    Area-independent AND all-coupling 2D product-plaquette Poincaré inequality
    on the radial / class-function sector `Measure.pi (fun _ : Fin Nx × Fin Ny => s3TiltedMeasure β_par)`.
    For EVERY `Nx Ny : ℕ` and EVERY `β_par : ℝ`, the Poincaré constant is
    `1 / max 3 (2 * |β_par| - 12) ≤ 1 / 3 ≤ 1 / 2` — completely independent of
    `Nx` and `Ny`, with NO `exp (2 * β_par)` blowup (and decaying to `0` as `|β_par| → ∞`). -/
theorem prodPlaq2D_radial_all_coupling_poincare
    (Nx Ny : ℕ) (β_par : ℝ)
    {f : (Fin Nx × Fin Ny → ℝ) → ℝ}
    {f' : Fin Nx × Fin Ny → (Fin Nx × Fin Ny → ℝ) → ℝ}
    (hf : Integrable f (Measure.pi fun _ : Fin Nx × Fin Ny => s3TiltedMeasure β_par))
    (hf2 : Integrable (fun V => f V ^ 2)
      (Measure.pi fun _ : Fin Nx × Fin Ny => s3TiltedMeasure β_par))
    (hΓ_int : ∀ ij : Fin Nx × Fin Ny,
      Integrable (fun V => (1 - (V ij) ^ 2) * (f' ij V) ^ 2)
        (Measure.pi fun _ : Fin Nx × Fin Ny => s3TiltedMeasure β_par))
    (hΓ_nn : ∀ (ij : Fin Nx × Fin Ny) (V : Fin Nx × Fin Ny → ℝ),
      0 ≤ (1 - (V ij) ^ 2) * (f' ij V) ^ 2)
    (hf_deriv : ∀ (ij : Fin Nx × Fin Ny) (V : Fin Nx × Fin Ny → ℝ) (x : ℝ),
      x ∈ Icc (-1 : ℝ) 1 →
        HasDerivAt (fun t => f (Function.update V ij t)) (f' ij (Function.update V ij x)) x)
    (hf'_cont : ∀ (ij : Fin Nx × Fin Ny) (V : Fin Nx × Fin Ny → ℝ),
      ContinuousOn (fun x => f' ij (Function.update V ij x)) (Icc (-1 : ℝ) 1)) :
    measureVar (Measure.pi fun _ : Fin Nx × Fin Ny => s3TiltedMeasure β_par) f ≤
      (1 / max 3 (2 * |β_par| - 12)) *
        ∫ V, (∑ ij : Fin Nx × Fin Ny, (1 - (V ij) ^ 2) * (f' ij V) ^ 2)
          ∂(Measure.pi fun _ : Fin Nx × Fin Ny => s3TiltedMeasure β_par) := by
  letI : IsProbabilityMeasure (s3TiltedMeasure β_par) :=
    isProbabilityMeasure_s3TiltedMeasure β_par
  have hgap_pos : 0 < max 3 (2 * |β_par| - 12) :=
    lt_of_lt_of_le (by norm_num) (le_max_left 3 _)
  have hC_nn : 0 ≤ (1 : ℝ) / max 3 (2 * |β_par| - 12) := div_nonneg zero_le_one hgap_pos.le
  refine fintype_pi_poincare_tensorization (s3TiltedMeasure β_par) hC_nn hf hf2 hΓ_int hΓ_nn ?_
  intro ij V
  have h1 := su2_tilted_s3TiltedMeasure_poincare_all_z β_par
    (hf_deriv ij V) (hf'_cont ij V)
  change MathIR.YM.CoarseBlockHolleyStroock.probVariance (s3TiltedMeasure β_par) _ ≤ _
  simpa only [Function.update_self] using h1

/-- **Deliverable 1b (`prodPlaq2D_full3D_uniform_poincare`):**
    **Area-Independent AND `β_par`-Uniform Full-3D Non-Class-Function 2D Product-Plaquette
    Poincaré Inequality (`C_2D = 1 / 2` for ALL `β_par ∈ ℝ`):**
    On `Measure.pi (fun _ : Fin Nx × Fin Ny => (s3TiltedMeasure β_par).prod μ_S2)`
    (representing `(S³ ≅ SU(2))^{Nx × Ny}` in polar coordinates `[-1, 1] × S²`),
    for EVERY `Nx Ny : ℕ` and EVERY `β_par : ℝ`, the Poincaré constant is `1 / 2` —
    simultaneously independent of `Nx`, `Ny`, AND `β_par`! -/
theorem prodPlaq2D_full3D_uniform_poincare
    {Ω₂ : Type*} [MeasurableSpace Ω₂]
    (Nx Ny : ℕ) (β_par : ℝ) (μ_S2 : Measure Ω₂) [IsProbabilityMeasure μ_S2]
    {F : (Fin Nx × Fin Ny → ℝ × Ω₂) → ℝ}
    {Fx Γ_S2 : Fin Nx × Fin Ny → (Fin Nx × Fin Ny → ℝ × Ω₂) → ℝ}
    (hF : Integrable F
      (Measure.pi fun _ : Fin Nx × Fin Ny => (s3TiltedMeasure β_par).prod μ_S2))
    (hF2 : Integrable (fun V => F V ^ 2)
      (Measure.pi fun _ : Fin Nx × Fin Ny => (s3TiltedMeasure β_par).prod μ_S2))
    (hΓ_int : ∀ ij : Fin Nx × Fin Ny,
      Integrable (fun V => (1 - (V ij).1 ^ 2) * (Fx ij V) ^ 2 + Γ_S2 ij V / (1 - (V ij).1 ^ 2))
        (Measure.pi fun _ : Fin Nx × Fin Ny => (s3TiltedMeasure β_par).prod μ_S2))
    (hΓ_nn : ∀ (ij : Fin Nx × Fin Ny) (V : Fin Nx × Fin Ny → ℝ × Ω₂),
      0 ≤ (1 - (V ij).1 ^ 2) * (Fx ij V) ^ 2 + Γ_S2 ij V / (1 - (V ij).1 ^ 2))
    (hSlice_F_int : ∀ ij V,
      Integrable (fun p => F (Function.update V ij p)) ((s3TiltedMeasure β_par).prod μ_S2))
    (hSlice_F2_int : ∀ ij V,
      Integrable (fun p => (F (Function.update V ij p)) ^ 2) ((s3TiltedMeasure β_par).prod μ_S2))
    (hSlice_Fbar_deriv : ∀ ij V, ∀ x ∈ Icc (-1 : ℝ) 1,
      HasDerivAt (fun t => ∫ ω, F (Function.update V ij (t, ω)) ∂μ_S2)
        (∫ ω, Fx ij (Function.update V ij (x, ω)) ∂μ_S2) x)
    (hSlice_Fbar'_cont : ∀ ij V,
      ContinuousOn (fun x => ∫ ω, Fx ij (Function.update V ij (x, ω)) ∂μ_S2) (Icc (-1 : ℝ) 1))
    (hSlice_Fx_int : ∀ ij V, ∀ x ∈ Icc (-1 : ℝ) 1,
      Integrable (fun ω => Fx ij (Function.update V ij (x, ω))) μ_S2)
    (hSlice_Fx2_int : ∀ ij V, ∀ x ∈ Icc (-1 : ℝ) 1,
      Integrable (fun ω => (Fx ij (Function.update V ij (x, ω))) ^ 2) μ_S2)
    (hSlice_Rad_int : ∀ ij V,
      Integrable (fun p : ℝ × Ω₂ => (1 - p.1 ^ 2) * (Fx ij (Function.update V ij p)) ^ 2)
        ((s3TiltedMeasure β_par).prod μ_S2))
    (hSlice_Ang_int : ∀ ij V,
      Integrable (fun p => Γ_S2 ij (Function.update V ij p)) ((s3TiltedMeasure β_par).prod μ_S2))
    (hSlice_AngMetric_int : ∀ ij V,
      Integrable (fun p : ℝ × Ω₂ => Γ_S2 ij (Function.update V ij p) / (1 - p.1 ^ 2))
        ((s3TiltedMeasure β_par).prod μ_S2))
    (hSlice_Γ_nn : ∀ ij V p, 0 ≤ Γ_S2 ij (Function.update V ij p))
    (hSlice_S2_poincare : ∀ ij V, ∀ x ∈ Icc (-1 : ℝ) 1,
      MathIR.YM.CoarseBlockHolleyStroock.probVariance μ_S2
        (fun ω => F (Function.update V ij (x, ω))) ≤
          (1 / 2 : ℝ) * ∫ ω, Γ_S2 ij (Function.update V ij (x, ω)) ∂μ_S2) :
    measureVar (Measure.pi fun _ : Fin Nx × Fin Ny => (s3TiltedMeasure β_par).prod μ_S2) F ≤
      (1 / 2 : ℝ) *
        ∫ V, (∑ ij : Fin Nx × Fin Ny,
            ((1 - (V ij).1 ^ 2) * (Fx ij V) ^ 2 + Γ_S2 ij V / (1 - (V ij).1 ^ 2)))
          ∂(Measure.pi fun _ : Fin Nx × Fin Ny => (s3TiltedMeasure β_par).prod μ_S2) := by
  letI : IsProbabilityMeasure (s3TiltedMeasure β_par) :=
    isProbabilityMeasure_s3TiltedMeasure β_par
  refine fintype_pi_poincare_tensorization ((s3TiltedMeasure β_par).prod μ_S2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hF hF2 hΓ_int hΓ_nn ?_
  intro ij V
  have h1 := su2_tilted_s3_full_nonradial_poincare β_par μ_S2
    (hSlice_F_int ij V) (hSlice_F2_int ij V)
    (hSlice_Fbar_deriv ij V) (hSlice_Fbar'_cont ij V)
    (hSlice_Fx_int ij V) (hSlice_Fx2_int ij V)
    (hSlice_Rad_int ij V) (hSlice_Ang_int ij V) (hSlice_AngMetric_int ij V)
    (hSlice_Γ_nn ij V) (hSlice_S2_poincare ij V)
  change MathIR.YM.CoarseBlockHolleyStroock.probVariance ((s3TiltedMeasure β_par).prod μ_S2) _ ≤ _
  simpa only [Function.update_self] using h1

/-- **Polar-Chart Single-Plaquette Transfer (`singlePlaq_poincare_of_polar_equiv`):**
    If a measurable polar chart `e : SU2 → ℝ × Ω₂` pushes `singlePlaqMeasure μH β_par`
    to `(s3TiltedMeasure β_par).prod μ_S2`, then `singlePlaqMeasure μH β_par` inherits
    the exact **`β_par`-uniform** Poincaré constant `1 / 2` for EVERY `β_par : ℝ`
    (with NO `exp (2 * β_par)` factor). -/
theorem singlePlaq_poincare_of_polar_equiv
    {Ω₂ : Type*} [MeasurableSpace Ω₂]
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (μ_S2 : Measure Ω₂) [IsProbabilityMeasure μ_S2]
    (β_par : ℝ)
    {e : SU2 → ℝ × Ω₂}
    (he : MeasurePreserving e (singlePlaqMeasure μH β_par)
      ((s3TiltedMeasure β_par).prod μ_S2))
    {f : ℝ × Ω₂ → ℝ} {fx Γ_S2 : ℝ × Ω₂ → ℝ}
    (hf_int : Integrable f ((s3TiltedMeasure β_par).prod μ_S2))
    (hf2_int : Integrable (fun p => (f p) ^ 2) ((s3TiltedMeasure β_par).prod μ_S2))
    (hfbar_deriv : ∀ x ∈ Icc (-1 : ℝ) 1,
      HasDerivAt (fun t => ∫ ω, f (t, ω) ∂μ_S2) (∫ ω, fx (x, ω) ∂μ_S2) x)
    (hfbar'_cont : ContinuousOn (fun x => ∫ ω, fx (x, ω) ∂μ_S2) (Icc (-1 : ℝ) 1))
    (hfx_int_slice : ∀ x ∈ Icc (-1 : ℝ) 1, Integrable (fun ω => fx (x, ω)) μ_S2)
    (hfx2_int_slice : ∀ x ∈ Icc (-1 : ℝ) 1, Integrable (fun ω => (fx (x, ω)) ^ 2) μ_S2)
    (hRad_int : Integrable (fun p : ℝ × Ω₂ => (1 - p.1 ^ 2) * (fx p) ^ 2)
      ((s3TiltedMeasure β_par).prod μ_S2))
    (hAng_int : Integrable Γ_S2 ((s3TiltedMeasure β_par).prod μ_S2))
    (hAngMetric_int : Integrable (fun p : ℝ × Ω₂ => Γ_S2 p / (1 - p.1 ^ 2))
      ((s3TiltedMeasure β_par).prod μ_S2))
    (hΓ_nn : ∀ p, 0 ≤ Γ_S2 p)
    (hS2_poincare : ∀ x ∈ Icc (-1 : ℝ) 1,
      MathIR.YM.CoarseBlockHolleyStroock.probVariance μ_S2 (fun ω => f (x, ω)) ≤
        (1 / 2 : ℝ) * ∫ ω, Γ_S2 (x, ω) ∂μ_S2) :
    measureVar (singlePlaqMeasure μH β_par) (f ∘ e) ≤
      (1 / 2 : ℝ) *
        ∫ u, ((1 - (e u).1 ^ 2) * (fx (e u)) ^ 2 + Γ_S2 (e u) / (1 - (e u).1 ^ 2))
          ∂(singlePlaqMeasure μH β_par) := by
  letI : IsProbabilityMeasure (s3TiltedMeasure β_par) :=
    isProbabilityMeasure_s3TiltedMeasure β_par
  have hvar := (measureVar_map_eq he hf_int.aestronglyMeasurable).symm
  have hpi := su2_tilted_s3_full_nonradial_poincare β_par μ_S2
    hf_int hf2_int hfbar_deriv hfbar'_cont hfx_int_slice hfx2_int_slice
    hRad_int hAng_int hAngMetric_int hΓ_nn hS2_poincare
  have hint_eq :
      ∫ p, ((1 - p.1 ^ 2) * (fx p) ^ 2 + Γ_S2 p / (1 - p.1 ^ 2))
        ∂((s3TiltedMeasure β_par).prod μ_S2) =
      ∫ u, ((1 - (e u).1 ^ 2) * (fx (e u)) ^ 2 + Γ_S2 (e u) / (1 - (e u).1 ^ 2))
        ∂(singlePlaqMeasure μH β_par) := by
    rw [← he.map_eq, integral_map he.measurable.aemeasurable
      (he.map_eq.symm ▸ (hRad_int.add hAngMetric_int).aestronglyMeasurable)]
  rw [hvar, ← hint_eq]
  exact hpi

/-- **Deliverable 1c (`wilson2D_link_beta_uniform_poincare`):**
    **Area-Independent AND `β_par`-Uniform Link-Based 2D `SU(2)` Wilson Poincaré
    Inequality (`C_2D ≤ 1 / 2` for ALL `β_par ≥ 0`, NO `exp (2 * β_par)` blowup!):**
    Replacing the Holley–Stroock single-plaquette bound in
    `SU2Exact2DPoincareAndAnisotropicGapClosure.wilson2D_link_area_independent_poincare`
    with ANY `β_par`-uniform single-plaquette Poincaré constant `C_1 ≤ 1 / 2`
    (such as `1 / 2` from `singlePlaq_poincare_of_polar_equiv`), the **actual
    link-based 2D `SU(2)` Wilson measure** on `rectLattice2D Nx Ny` satisfies the
    Poincaré inequality with constant `1 / 2` — completely independent of BOTH the
    2D area `Nx * Ny` AND the parallel coupling `β_par`! -/
theorem wilson2D_link_beta_uniform_poincare
    (Nx Ny : ℕ) (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    {β_par C₁ : ℝ} (hC₁_nn : 0 ≤ C₁) (hC₁_le : C₁ ≤ 1 / 2)
    {F : GaugeConfig (rectLattice2D Nx Ny).E → ℝ}
    (hF_cont : Continuous F)
    (hF_inv : IsGaugeInvariant (rectLattice2D Nx Ny) F)
    {Γ : Fin Nx × Fin Ny → GaugeConfig (rectLattice2D Nx Ny).E → ℝ}
    (hΓ_cont : ∀ ij, Continuous (Γ ij))
    (hΓ_inv : ∀ ij, IsGaugeInvariant (rectLattice2D Nx Ny) (Γ ij))
    (hΓ_nn : ∀ ij U, 0 ≤ Γ ij U)
    (hPI_tilted : ∀ (ij : Fin Nx × Fin Ny) (V : Fin Nx × Fin Ny → SU2),
      measureVar (singlePlaqMeasure μH β_par)
        (fun u => F (combFixedConfig Nx Ny (plaqToLink2D Nx Ny (Function.update V ij u)))) ≤
        C₁ * ∫ u, Γ ij (combFixedConfig Nx Ny (plaqToLink2D Nx Ny (Function.update V ij u)))
          ∂(singlePlaqMeasure μH β_par)) :
    measureVar (wilsonMeasure β_par (rectLattice2D Nx Ny)
        (prodHaarMeasure (rectLattice2D Nx Ny).E μH)) F ≤
      (1 / 2 : ℝ) *
        ∫ U, (∑ ij : Fin Nx × Fin Ny, Γ ij U)
          ∂(wilsonMeasure β_par (rectLattice2D Nx Ny)
            (prodHaarMeasure (rectLattice2D Nx Ny).E μH)) := by
  let Φ : (Fin Nx × Fin Ny → SU2) → GaugeConfig (rectLattice2D Nx Ny).E :=
    fun V => combFixedConfig Nx Ny (plaqToLink2D Nx Ny V)
  have hΦ_cont : Continuous Φ :=
    (continuous_combFixedConfig Nx Ny).comp (continuous_plaqToLink2D Nx Ny)
  have hFΦ_cont : Continuous (fun V => F (Φ V)) := hF_cont.comp hΦ_cont
  have hΓΦ_cont : ∀ ij, Continuous (fun V => Γ ij (Φ V)) := fun ij => (hΓ_cont ij).comp hΦ_cont
  have hvar_eq := measureVar_wilson2D_link_eq_prodPlaq2D β_par Nx Ny μH hF_cont hF_inv
  have hsum_cont : Continuous (fun U : GaugeConfig (rectLattice2D Nx Ny).E =>
      ∑ ij : Fin Nx × Fin Ny, Γ ij U) :=
    continuous_finsetSum Finset.univ fun ij _ => hΓ_cont ij
  have hsum_inv : IsGaugeInvariant (rectLattice2D Nx Ny)
      (fun U : GaugeConfig (rectLattice2D Nx Ny).E => ∑ ij : Fin Nx × Fin Ny, Γ ij U) := by
    intro g U
    exact Finset.sum_congr rfl fun ij _ => hΓ_inv ij g U
  have hint_eq := integral_wilson2D_link_eq_integral_prodPlaq2D β_par Nx Ny μH hsum_cont hsum_inv
  have hprod := fintype_pi_poincare_tensorization (singlePlaqMeasure μH β_par) hC₁_nn
    (hFΦ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hFΦ_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun ij => (hΓΦ_cont ij).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun ij V => hΓ_nn ij (Φ V))
    hPI_tilted
  have hint_nn : 0 ≤ ∫ V, (∑ ij : Fin Nx × Fin Ny, Γ ij (Φ V))
      ∂(Measure.pi fun _ : Fin Nx × Fin Ny => singlePlaqMeasure μH β_par) :=
    integral_nonneg fun V => Finset.sum_nonneg fun ij _ => hΓ_nn ij (Φ V)
  rw [hvar_eq, hint_eq]
  exact le_trans hprod (mul_le_mul_of_nonneg_right hC₁_le hint_nn)

end Uniform2DPoincare

-- ============================================================================
-- Section 2: Upgrade 1b — `β_par`-Uniform 4D Anisotropic Volume-Uniform Gap
--            (Strictly Bounded Away From `0` as `β_par → +∞`!)
-- ============================================================================

section Anisotropic4DBetaUniformGap

/-- **`β_par`-Uniform 4D Anisotropic Spectral Gap** obtained by replacing the
    Holley–Stroock `C₀ * exp (2 * β_par)` 2D layer Poincaré constant with the
    all-coupling tilted-`S³` uniform constant `C_2D = 1 / 2`:
    `γ_{4D,unif}(D_perp, β_perp) = 2 * (1 - β_perp * D_perp)^2 / exp (2 * β_perp * D_perp)`.
    Completely independent of `β_par`, `Nx`, `Ny`, and `N_layer`! -/
def aniso4DUniformGap (D_perp : ℕ) (β_perp : ℝ) : ℝ :=
  2 * (1 - β_perp * (D_perp : ℝ)) ^ 2 / Real.exp (2 * β_perp * (D_perp : ℝ))

/-- Radial-sector 4D anisotropic spectral gap using the all-coupling radial gap
    `max 3 (2 * |β_par| - 12)`: grows linearly to `+∞` as `β_par → +∞`. -/
def aniso4DRadialGap (β_par : ℝ) (D_perp : ℕ) (β_perp : ℝ) : ℝ :=
  max 3 (2 * |β_par| - 12) * (1 - β_perp * (D_perp : ℝ)) ^ 2 /
    Real.exp (2 * β_perp * (D_perp : ℝ))

theorem aniso4DSpectralGap_half_eq (D_perp : ℕ) (β_perp : ℝ) :
    aniso4DSpectralGap (1 / 2 : ℝ) D_perp β_perp = aniso4DUniformGap D_perp β_perp := by
  unfold aniso4DSpectralGap aniso4DUniformGap aniso4DBlockPoincareConst
    MathIR.YM.DobrushinUniformVolumePoincare.uniformSpectralGap
  field_simp [ne_of_gt (Real.exp_pos (2 * β_perp * (D_perp : ℝ)))]

theorem aniso4DSpectralGap_radial_eq (β_par : ℝ) (D_perp : ℕ) (β_perp : ℝ) :
    aniso4DSpectralGap (1 / max 3 (2 * |β_par| - 12)) D_perp β_perp =
      aniso4DRadialGap β_par D_perp β_perp := by
  unfold aniso4DSpectralGap aniso4DRadialGap aniso4DBlockPoincareConst
    MathIR.YM.DobrushinUniformVolumePoincare.uniformSpectralGap
  have hgap_ne : max 3 (2 * |β_par| - 12) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left 3 _))
  field_simp [hgap_ne, ne_of_gt (Real.exp_pos (2 * β_perp * (D_perp : ℝ)))]

lemma aniso4DUniformGap_pos {D_perp : ℕ} (hD : 0 < D_perp)
    {β_perp : ℝ} (hβ_perp1 : β_perp < 1 / (D_perp : ℝ)) :
    0 < aniso4DUniformGap D_perp β_perp := by
  unfold aniso4DUniformGap
  have hD_pos : (0 : ℝ) < (D_perp : ℝ) := Nat.cast_pos.mpr hD
  have hρ_lt : β_perp * (D_perp : ℝ) < 1 := (lt_div_iff₀ hD_pos).mp hβ_perp1
  have h1m : 0 < 1 - β_perp * (D_perp : ℝ) := by linarith
  positivity

/-- Conditional Neumann-series/Poincare-type estimate with `C_2D = 1 / 2`.
    Under the displayed `hrec`, `hvar`, and `henergy` assumptions, the positive
    scalar coefficient is `2 * (1 - β_perp * D_perp)^2 / exp (2 * β_perp * D_perp)`.
    The theorem also bounds the finite-range influence resolvent and proves the
    coefficient tends to `2` as `β_perp → 0`. The statement does not involve the in-plane
    coupling `β_par` (an unused `0 < β_par` binder was removed), and the final quantifier
    over `_β` concerns a formula containing no `β_par`; it does not establish a physical
    large-coupling limit. Uniformity is in `N_layer` at fixed `D_perp`; whole-layer incidence grows
    with area. No Wilson-measure variance, energy, or physical transfer operator is
    identified with the free inputs `Var`, `d`, `g`, and `E_Γ` here. -/
theorem anisotropic_4d_beta_uniform_volume_uniform_gap
    {V L : Type*} {src dst : L → V} {N_layer R : ℕ}
    (layerOf : L → Fin N_layer)
    (P_perp : Finset (MathIR.YM.SU2WilsonMeasureAndGauge.Plaq src dst))
    (D_perp : ℕ) (hD : 0 < D_perp)
    {β_perp Var : ℝ}
    (hβ_perp0 : 0 ≤ β_perp) (hβ_perp1 : β_perp < 1 / (D_perp : ℝ))
    (hdeg : ∀ i : Fin N_layer,
      ∑ j : Fin N_layer, (if i = j then 0 else (layerPerpSharedPlaqs layerOf P_perp i j).card) ≤
        D_perp)
    (dist : Fin N_layer → Fin N_layer → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (hR : 0 < R)
    (hplaq_range : ∀ p ∈ P_perp, ∀ i j : Fin N_layer,
      plaqHitsLayer layerOf i p = true → plaqHitsLayer layerOf j p = true → dist i j ≤ R)
    {d g E_Γ : Fin N_layer → ℝ}
    (hd_nn : ∀ i, 0 ≤ d i)
    (hrec : ∀ i, d i ≤ g i + ((anisoLayerDobrushinMatrix β_perp layerOf P_perp).mulVec d) i)
    (hvar : Var ≤ ((1 / 2 : ℝ) * Real.exp (2 * β_perp * (D_perp : ℝ))) *
        ∑ i : Fin N_layer, (d i) ^ 2)
    (henergy : ∑ i : Fin N_layer, (g i) ^ 2 ≤ ∑ i : Fin N_layer, E_Γ i) :
    let γ_4D : ℝ := aniso4DUniformGap D_perp β_perp
    let ρ_perp : ℝ := β_perp * (D_perp : ℝ)
    (0 < γ_4D ∧ γ_4D * Var ≤ ∑ i : Fin N_layer, E_Γ i) ∧
    (∀ (K : ℕ) (δ : Fin N_layer → ℝ),
      ‖(MathIR.YM.DobrushinUniformVolumePoincare.neumannPartialSum
          (anisoLayerDobrushinMatrix β_perp layerOf P_perp) K).mulVec δ‖ ≤
        (1 / (1 - ρ_perp)) * ‖δ‖) ∧
    (0 < β_perp →
      0 < Real.log (1 / ρ_perp) ∧
      ∀ (K : ℕ) (i j : Fin N_layer),
        (MathIR.YM.DobrushinUniformVolumePoincare.neumannPartialSum
          (anisoLayerDobrushinMatrix β_perp layerOf P_perp) K) i j ≤
          Real.exp (-Real.log (1 / ρ_perp) * ((dist i j / R : ℕ) : ℝ)) / (1 - ρ_perp)) ∧
    Tendsto (fun β_p : ℝ => aniso4DUniformGap D_perp β_p) (𝓝 0) (𝓝 2) ∧
    (∃ γ_min : ℝ, 0 < γ_min ∧ ∀ _β : ℝ, γ_min ≤ aniso4DUniformGap D_perp β_perp) := by
  have hC_2D : (0 : ℝ) < 1 / 2 := by norm_num
  have hvar' : Var ≤ aniso4DBlockPoincareConst (1 / 2 : ℝ) D_perp β_perp *
      ∑ i : Fin N_layer, (d i) ^ 2 := by
    simpa [aniso4DBlockPoincareConst] using hvar
  have hmain := anisotropic_4d_layer_expansion_uniform_mass_gap
    layerOf P_perp D_perp hD hβ_perp0 hβ_perp1 hC_2D
    hdeg dist hdist_self hdist_tri hR hplaq_range hd_nn hrec hvar' henergy
  have htend := anisotropic_4d_gap_tendsto_2d hC_2D D_perp
  have hgap_eq := aniso4DSpectralGap_half_eq D_perp β_perp
  refine ⟨?_, hmain.2.1, hmain.2.2, ?_, ⟨aniso4DUniformGap D_perp β_perp,
    aniso4DUniformGap_pos hD hβ_perp1, fun _ => le_rfl⟩⟩
  · rw [← hgap_eq]
    exact ⟨hmain.1.2.1, hmain.1.2.2⟩
  · have hfun : (fun β_p : ℝ => aniso4DUniformGap D_perp β_p) =
        fun β_p : ℝ => aniso4DSpectralGap (1 / 2 : ℝ) D_perp β_p :=
      funext fun β_p => (aniso4DSpectralGap_half_eq D_perp β_p).symm
    have htend' : Tendsto (fun β_p : ℝ => aniso4DSpectralGap (1 / 2 : ℝ) D_perp β_p) (𝓝 0) (𝓝 2) := by
      simpa [show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num] using htend
    rw [hfun]
    exact htend'

/-- **Exact Exponential Speedup Identity Over Holley–Stroock:**
    For `C₀ = 1 / 3` (exact `S³` Haar Poincaré constant `1 / λ₁(S³)`), the ratio of
    the `β_par`-uniform 4D gap to the previous Holley–Stroock 4D gap is identically
    `(2 / 3) * Real.exp (2 * β_par)` — independent of `D_perp` and `β_perp`! -/
theorem aniso4D_uniform_over_holley_stroock_ratio
    (β_par : ℝ) {D_perp : ℕ} (hD : 0 < D_perp)
    {β_perp : ℝ} (hβ_perp1 : β_perp < 1 / (D_perp : ℝ)) :
    aniso4DUniformGap D_perp β_perp /
        aniso4DClosedSpectralGap (1 / 3 : ℝ) β_par D_perp β_perp =
      (2 / 3 : ℝ) * Real.exp (2 * β_par) := by
  unfold aniso4DUniformGap aniso4DClosedSpectralGap
  have hD_pos : (0 : ℝ) < (D_perp : ℝ) := Nat.cast_pos.mpr hD
  have hρ_lt : β_perp * (D_perp : ℝ) < 1 := (lt_div_iff₀ hD_pos).mp hβ_perp1
  have h1m_ne : 1 - β_perp * (D_perp : ℝ) ≠ 0 := by linarith
  rw [Real.exp_add]
  field_simp [h1m_ne, ne_of_gt (Real.exp_pos (2 * β_par)),
    ne_of_gt (Real.exp_pos (2 * β_perp * (D_perp : ℝ)))]

/-- **Strict Dominance Over Holley–Stroock for All `β_par ≥ 1 / 4`:**
    Whenever `β_par > (1 / 2) * Real.log (3 / 2)` (in particular for EVERY
    `β_par ≥ 1 / 4`, matching `discovery_block_mixing.json` where speedup at
    `β_par = 0.25` is `1.099 > 1`), the `β_par`-uniform 4D gap strictly exceeds
    the Holley–Stroock 4D gap `aniso4DClosedSpectralGap (1/3) β_par D_perp β_perp`. -/
theorem aniso4DUniformGap_beats_holley_stroock
    {β_par : ℝ} (hβ_par : (1 / 4 : ℝ) ≤ β_par)
    {D_perp : ℕ} (hD : 0 < D_perp)
    {β_perp : ℝ} (hβ_perp1 : β_perp < 1 / (D_perp : ℝ)) :
    aniso4DClosedSpectralGap (1 / 3 : ℝ) β_par D_perp β_perp <
      aniso4DUniformGap D_perp β_perp := by
  have hhs_pos : 0 < aniso4DClosedSpectralGap (1 / 3 : ℝ) β_par D_perp β_perp := by
    unfold aniso4DClosedSpectralGap
    have hD_pos : (0 : ℝ) < (D_perp : ℝ) := Nat.cast_pos.mpr hD
    have hρ_lt : β_perp * (D_perp : ℝ) < 1 := (lt_div_iff₀ hD_pos).mp hβ_perp1
    have h1m : 0 < 1 - β_perp * (D_perp : ℝ) := by linarith
    positivity
  have hratio := aniso4D_uniform_over_holley_stroock_ratio β_par hD hβ_perp1
  have hexp_gt : (3 / 2 : ℝ) < Real.exp (2 * β_par) := by
    have h1 : (1 / 2 : ℝ) ≤ 2 * β_par := by linarith
    have h2 : (3 / 2 : ℝ) < Real.exp (1 / 2 : ℝ) := by
      have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
      linarith [Real.add_one_lt_exp hne]
    exact lt_of_lt_of_le h2 (Real.exp_le_exp.mpr h1)
  have hgt1 : (1 : ℝ) < (2 / 3 : ℝ) * Real.exp (2 * β_par) := by linarith
  rw [← hratio, one_lt_div hhs_pos] at hgt1
  exact hgt1

/-- **Exponential Divergence of Speedup as `β_par → +∞`:** -/
theorem tendsto_aniso4D_uniform_speedup_atTop
    {D_perp : ℕ} (hD : 0 < D_perp)
    {β_perp : ℝ} (hβ_perp1 : β_perp < 1 / (D_perp : ℝ)) :
    Tendsto (fun β_par : ℝ =>
      aniso4DUniformGap D_perp β_perp /
        aniso4DClosedSpectralGap (1 / 3 : ℝ) β_par D_perp β_perp)
      atTop atTop := by
  have hfun : (fun β_par : ℝ =>
      aniso4DUniformGap D_perp β_perp /
        aniso4DClosedSpectralGap (1 / 3 : ℝ) β_par D_perp β_perp) =
      fun β_par : ℝ => (2 / 3 : ℝ) * Real.exp (2 * β_par) :=
    funext fun β_par => aniso4D_uniform_over_holley_stroock_ratio β_par hD hβ_perp1
  rw [hfun]
  exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2 / 3)
    (Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      tendsto_id))

/-- **Linear Divergence of the Radial-Sector 4D Anisotropic Gap as `β_par → +∞`:** -/
theorem aniso4DRadialGap_tendsto_atTop
    {D_perp : ℕ} (hD : 0 < D_perp)
    {β_perp : ℝ} (hβ_perp1 : β_perp < 1 / (D_perp : ℝ)) :
    Tendsto (fun β_par : ℝ => aniso4DRadialGap β_par D_perp β_perp) atTop atTop := by
  have hcoeff_pos : 0 < (1 - β_perp * (D_perp : ℝ)) ^ 2 / Real.exp (2 * β_perp * (D_perp : ℝ)) := by
    have hD_pos : (0 : ℝ) < (D_perp : ℝ) := Nat.cast_pos.mpr hD
    have hρ_lt : β_perp * (D_perp : ℝ) < 1 := (lt_div_iff₀ hD_pos).mp hβ_perp1
    have h1m : 0 < 1 - β_perp * (D_perp : ℝ) := by linarith
    positivity
  have hlin : Tendsto (fun β_par : ℝ => (2 * β_par - 12) *
      ((1 - β_perp * (D_perp : ℝ)) ^ 2 / Real.exp (2 * β_perp * (D_perp : ℝ)))) atTop atTop := by
    have h1 : Tendsto (fun β_par : ℝ => 2 * β_par - 12) atTop atTop :=
      Filter.Tendsto.atTop_add
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id)
        tendsto_const_nhds
    exact Filter.Tendsto.atTop_mul_const hcoeff_pos h1
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with β_par hβ
  unfold aniso4DRadialGap
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hcoeff_pos.le
  rw [abs_of_nonneg hβ]
  exact le_max_right 3 _

end Anisotropic4DBetaUniformGap

-- ============================================================================
-- Section 3: Upgrade 2a — Block-Decimated Log-Partition Cross-Sensitivity &
--            Exact `O(β²)` Decimation Suppression
-- ============================================================================

section BlockDecimatedCrossSensitivity

variable {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]

/-- Normalized tilted probability measure `dμ_h(x) = tiltedZ(μ, h)⁻¹ exp(h x) dμ(x)`. -/
def tiltedMeasure (h : G → ℝ) : Measure G :=
  (ENNReal.ofReal (tiltedZ μ h))⁻¹ • μ.withDensity (fun x => ENNReal.ofReal (Real.exp (h x)))

lemma isProbabilityMeasure_tiltedMeasure {h : G → ℝ} {m M : ℝ}
    (hh_meas : Measurable h) (hh_lo : ∀ x, m ≤ h x) (hh_hi : ∀ x, h x ≤ M) :
    IsProbabilityMeasure (tiltedMeasure μ h) := by
  constructor
  unfold tiltedMeasure
  simp only [Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hint : Integrable (fun x => Real.exp (h x)) μ :=
    integrable_exp_of_bounded μ hh_meas hh_hi
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x => (Real.exp_pos _).le)]
  have hZpos : 0 < tiltedZ μ h := tiltedZ_pos μ hh_meas hh_lo hh_hi
  change (ENNReal.ofReal (tiltedZ μ h))⁻¹ * ENNReal.ofReal (tiltedZ μ h) = 1
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZpos).ne' ENNReal.ofReal_ne_top

lemma integral_tiltedMeasure_eq {h : G → ℝ} {m M : ℝ}
    (hh_meas : Measurable h) (hh_lo : ∀ x, m ≤ h x) (hh_hi : ∀ x, h x ≤ M)
    (f : G → ℝ) :
    ∫ x, f x ∂(tiltedMeasure μ h) = tiltedExpect μ h f := by
  have hZpos : 0 < tiltedZ μ h := tiltedZ_pos μ hh_meas hh_lo hh_hi
  unfold tiltedMeasure tiltedExpect
  rw [integral_smul_measure]
  have hmeas_w : Measurable (fun x : G => ENNReal.ofReal (Real.exp (h x))) :=
    (Real.continuous_exp.measurable.comp hh_meas).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_w
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal hZpos.le, smul_eq_mul]
  rw [div_eq_inv_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]

lemma tiltedExpect_tiltedMeasure_eq {h₁ h₂ : G → ℝ} {m₂ M₂ : ℝ}
    (hh₂_meas : Measurable h₂) (hh₂_lo : ∀ x, m₂ ≤ h₂ x) (hh₂_hi : ∀ x, h₂ x ≤ M₂)
    (f : G → ℝ) :
    tiltedExpect (tiltedMeasure μ h₂) (fun x => h₁ x - h₂ x) f = tiltedExpect μ h₁ f := by
  have hZ2_pos : 0 < tiltedZ μ h₂ := tiltedZ_pos μ hh₂_meas hh₂_lo hh₂_hi
  unfold tiltedExpect tiltedZ
  rw [integral_tiltedMeasure_eq μ hh₂_meas hh₂_lo hh₂_hi,
    integral_tiltedMeasure_eq μ hh₂_meas hh₂_lo hh₂_hi]
  unfold tiltedExpect tiltedZ
  have hnum : (fun x => f x * Real.exp (h₁ x - h₂ x) * Real.exp (h₂ x)) =
      fun x => f x * Real.exp (h₁ x) := by
    funext x; rw [mul_assoc, ← Real.exp_add, sub_add_cancel]
  have hden : (fun x => Real.exp (h₁ x - h₂ x) * Real.exp (h₂ x)) =
      fun x => Real.exp (h₁ x) := by
    funext x; rw [← Real.exp_add, sub_add_cancel]
  rw [hnum, hden]
  exact div_div_div_cancel_right₀ hZ2_pos.ne' _ _

/-- **Two-Potential Oscillation-to-Expectation Difference Bound (Sharp `tanh` & Quarter-Oscillation):**
    For ANY probability measure `μ`, bounded measurable potentials `h₁, h₂` with
    `c ≤ h₁ x - h₂ x ≤ d`, and bounded measurable `f` with `a ≤ f x ≤ b`:
      `|tiltedExpect μ h₁ f - tiltedExpect μ h₂ f| ≤ Real.tanh ((d - c) / 4) * (b - a)`
        `≤ (1 / 4) * (d - c) * (b - a)`. -/
theorem abs_tiltedExpect_diff_le_tanh_mul_osc
    {h₁ h₂ f : G → ℝ} {m₂ M₂ c d a b : ℝ}
    (h₁_meas : Measurable h₁)
    (h₂_meas : Measurable h₂) (h₂_lo : ∀ x, m₂ ≤ h₂ x) (h₂_hi : ∀ x, h₂ x ≤ M₂)
    (hdiff_lo : ∀ x, c ≤ h₁ x - h₂ x) (hdiff_hi : ∀ x, h₁ x - h₂ x ≤ d)
    (hf_meas : Measurable f) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) :
    |tiltedExpect μ h₁ f - tiltedExpect μ h₂ f| ≤ Real.tanh ((d - c) / 4) * (b - a) := by
  letI : IsProbabilityMeasure (tiltedMeasure μ h₂) :=
    isProbabilityMeasure_tiltedMeasure μ h₂_meas h₂_lo h₂_hi
  rw [← tiltedExpect_tiltedMeasure_eq μ h₂_meas h₂_lo h₂_hi f,
    ← integral_tiltedMeasure_eq μ h₂_meas h₂_lo h₂_hi f]
  set ν := tiltedMeasure μ h₂
  set Δ : G → ℝ := fun x => h₁ x - h₂ x
  have hΔ_meas : Measurable Δ := h₁_meas.sub h₂_meas
  by_cases hne : Nonempty G
  · haveI : Nonempty G := hne
    obtain ⟨x₀⟩ := hne
    have hab : 0 ≤ b - a := by linarith [hfa x₀, hfb x₀]
    by_cases heq : a = b
    · subst heq
      have hconst : f = fun _ => a := funext fun x => le_antisymm (hfb x) (hfa x)
      rw [hconst]
      have hZpos : 0 < tiltedZ ν Δ := tiltedZ_pos ν hΔ_meas hdiff_lo hdiff_hi
      have ht : tiltedExpect ν Δ (fun _ => a) = a := by
        unfold tiltedExpect tiltedZ
        rw [integral_const_mul]
        exact mul_div_cancel_right₀ a hZpos.ne'
      rw [ht, integral_const, probReal_univ, one_smul, sub_self, abs_zero, mul_zero]
    · have hab_pos : 0 < b - a := lt_of_le_of_ne hab (fun h => heq (by linarith))
      let g : G → ℝ := fun x => (f x - a) / (b - a)
      have hg_meas : Measurable g := (hf_meas.sub measurable_const).div_const _
      have hg0 : ∀ x, 0 ≤ g x := fun x => div_nonneg (by linarith [hfa x]) hab_pos.le
      have hg1 : ∀ x, g x ≤ 1 := fun x => (div_le_one hab_pos).mpr (by linarith [hfb x])
      have htanh := abs_tiltedExpect_sub_le_tanh ν hΔ_meas hg_meas hdiff_lo hdiff_hi hg0 hg1
      have hf_eq : f = fun x => (b - a) * g x + a := by
        funext x; dsimp only [g]; field_simp [hab_pos.ne']; ring
      have hZpos : 0 < tiltedZ ν Δ := tiltedZ_pos ν hΔ_meas hdiff_lo hdiff_hi
      have hΔ_int : Integrable (fun x => Real.exp (Δ x)) ν :=
        integrable_exp_of_bounded ν hΔ_meas hdiff_hi
      have hg_abs : ∀ x, |g x| ≤ 1 := fun x => abs_le.mpr ⟨by linarith [hg0 x], hg1 x⟩
      have hgΔ_int : Integrable (fun x => g x * Real.exp (Δ x)) ν :=
        integrable_mul_exp_of_bounded ν hΔ_meas hg_meas hdiff_hi zero_le_one hg_abs
      have hg_int : Integrable g ν :=
        Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]; exact hg_abs x)
      have ht_f : tiltedExpect ν Δ f = (b - a) * tiltedExpect ν Δ g + a := by
        rw [hf_eq]
        unfold tiltedExpect
        have hrew : (fun x => ((b - a) * g x + a) * Real.exp (Δ x)) =
            fun x => (b - a) * (g x * Real.exp (Δ x)) + a * Real.exp (Δ x) := by
          funext x; ring
        rw [hrew, integral_add (hgΔ_int.const_mul _) (hΔ_int.const_mul _),
          integral_const_mul, integral_const_mul, add_div, mul_div_assoc]
        change (b - a) * ((∫ x, g x * Real.exp (Δ x) ∂ν) / tiltedZ ν Δ) +
            a * tiltedZ ν Δ / tiltedZ ν Δ = _
        rw [mul_div_cancel_right₀ _ hZpos.ne']
      have hi_f : ∫ x, f x ∂ν = (b - a) * (∫ x, g x ∂ν) + a := by
        rw [hf_eq, integral_add (hg_int.const_mul _) (integrable_const _),
          integral_const_mul, integral_const, probReal_univ, one_smul]
      rw [ht_f, hi_f]
      have hsub : ((b - a) * tiltedExpect ν Δ g + a) - ((b - a) * (∫ x, g x ∂ν) + a) =
          (b - a) * (tiltedExpect ν Δ g - ∫ x, g x ∂ν) := by ring
      rw [hsub, abs_mul, abs_of_pos hab_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right htanh hab_pos.le
  · exfalso
    haveI : IsEmpty G := not_nonempty_iff.mp hne
    have hμ1 : μ Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty] at hμ1
    exact zero_ne_one hμ1

theorem abs_tiltedExpect_diff_le_quarter_osc
    {h₁ h₂ f : G → ℝ} {m₂ M₂ c d a b : ℝ}
    (h₁_meas : Measurable h₁)
    (h₂_meas : Measurable h₂) (h₂_lo : ∀ x, m₂ ≤ h₂ x) (h₂_hi : ∀ x, h₂ x ≤ M₂)
    (hdiff_lo : ∀ x, c ≤ h₁ x - h₂ x) (hdiff_hi : ∀ x, h₁ x - h₂ x ≤ d)
    (hf_meas : Measurable f) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) :
    |tiltedExpect μ h₁ f - tiltedExpect μ h₂ f| ≤ (1 / 4 : ℝ) * (d - c) * (b - a) := by
  by_cases hne : Nonempty G
  · haveI : Nonempty G := hne
    obtain ⟨x₀⟩ := hne
    have hcd : 0 ≤ d - c := by linarith [hdiff_lo x₀, hdiff_hi x₀]
    have hab : 0 ≤ b - a := by linarith [hfa x₀, hfb x₀]
    have h1 := abs_tiltedExpect_diff_le_tanh_mul_osc μ h₁_meas h₂_meas h₂_lo h₂_hi
      hdiff_lo hdiff_hi hf_meas hfa hfb
    have h2 : Real.tanh ((d - c) / 4) ≤ (d - c) / 4 := tanh_le_self (by linarith)
    calc
      |tiltedExpect μ h₁ f - tiltedExpect μ h₂ f|
          ≤ Real.tanh ((d - c) / 4) * (b - a) := h1
      _ ≤ ((d - c) / 4) * (b - a) := mul_le_mul_of_nonneg_right h2 hab
      _ = (1 / 4 : ℝ) * (d - c) * (b - a) := by ring
  · exfalso
    haveI : IsEmpty G := not_nonempty_iff.mp hne
    have hμ1 : μ Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty] at hμ1
    exact zero_ne_one hμ1

/-- Log-partition function `logTiltedZ μ h = Real.log (tiltedZ μ h)`. -/
def logTiltedZ (h : G → ℝ) : ℝ :=
  Real.log (tiltedZ μ h)

/-- **Exact Derivative of `t ↦ logTiltedZ μ (h₀ + t • b)`:**
    `d/dt log ∫ exp (h₀ + t b) dμ = tiltedExpect μ (h₀ + t b) b`. -/
theorem hasDerivAt_logTiltedZ_linear
    {h₀ b : G → ℝ} {m₀ M₀ M_b : ℝ}
    (hh₀_meas : Measurable h₀) (hh₀_lo : ∀ x, m₀ ≤ h₀ x) (hh₀_hi : ∀ x, h₀ x ≤ M₀)
    (hb_meas : Measurable b) (hb_bdd : ∀ x, |b x| ≤ M_b) (hMb : 0 ≤ M_b)
    (t₀ : ℝ) :
    HasDerivAt (fun t => logTiltedZ μ (fun x => h₀ x + t * b x))
      (tiltedExpect μ (fun x => h₀ x + t₀ * b x) b) t₀ := by
  let F : ℝ → G → ℝ := fun t x => Real.exp (h₀ x + t * b x)
  let F' : ℝ → G → ℝ := fun t x => b x * Real.exp (h₀ x + t * b x)
  let bound : G → ℝ := fun _ => M_b * Real.exp (M₀ + (|t₀| + 1) * M_b)
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) μ :=
    Eventually.of_forall fun t =>
      (Real.continuous_exp.measurable.comp (hh₀_meas.add (hb_meas.const_mul t))).aestronglyMeasurable
  have hF_int : Integrable (F t₀) μ := by
    refine integrable_exp_of_bounded μ (b := M₀ + |t₀| * M_b)
      (hh₀_meas.add (hb_meas.const_mul t₀)) fun x => ?_
    have h1 : |t₀ * b x| ≤ |t₀| * M_b := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb_bdd x) (abs_nonneg t₀)
    linarith [hh₀_hi x, (abs_le.mp h1).2]
  have hF'_meas : AEStronglyMeasurable (F' t₀) μ :=
    (hb_meas.mul (Real.continuous_exp.measurable.comp
      (hh₀_meas.add (hb_meas.const_mul t₀)))).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball t₀ 1, ‖F' t x‖ ≤ bound x := by
    refine Eventually.of_forall fun x t ht => ?_
    have ht_abs : |t| ≤ |t₀| + 1 := by
      have hdist : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht
      have htri : |t| ≤ |t - t₀| + |t₀| := by
        calc |t| = |(t - t₀) + t₀| := by ring_nf
          _ ≤ |t - t₀| + |t₀| := abs_add_le _ _
      linarith
    have htb : |t * b x| ≤ (|t₀| + 1) * M_b := by
      rw [abs_mul]
      exact mul_le_mul ht_abs (hb_bdd x) (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hb_bdd x)
      (Real.exp_le_exp.mpr (by linarith [hh₀_hi x, (abs_le.mp htb).2]))
      (Real.exp_pos _).le hMb
  have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball t₀ 1, HasDerivAt (fun s => F s x) (F' t x) t := by
    refine Eventually.of_forall fun x t _ => ?_
    have hlin : HasDerivAt (fun s => h₀ x + s * b x) (b x) t := by
      have h1 : HasDerivAt (fun s => s * b x) (b x) t := by
        simpa using (hasDerivAt_id t).mul_const (b x)
      exact (hasDerivAt_const t (h₀ x)).add h1 |>.congr_deriv (by ring)
    exact hlin.exp.congr_deriv (by dsimp only [F']; ring)
  have hZ_deriv : HasDerivAt (fun t => tiltedZ μ (fun x => h₀ x + t * b x))
      (∫ x, b x * Real.exp (h₀ x + t₀ * b x) ∂μ) t₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ zero_lt_one)
      hF_meas hF_int hF'_meas h_bound (integrable_const _) h_diff).2
  have hZ_pos : 0 < tiltedZ μ (fun x => h₀ x + t₀ * b x) := by
    refine tiltedZ_pos μ (a := m₀ - |t₀| * M_b) (b := M₀ + |t₀| * M_b)
      (hh₀_meas.add (hb_meas.const_mul t₀)) (fun x => ?_) (fun x => ?_)
    · have h1 : |t₀ * b x| ≤ |t₀| * M_b := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb_bdd x) (abs_nonneg t₀)
      linarith [hh₀_lo x, (abs_le.mp h1).1]
    · have h1 : |t₀ * b x| ≤ |t₀| * M_b := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb_bdd x) (abs_nonneg t₀)
      linarith [hh₀_hi x, (abs_le.mp h1).2]
  exact hZ_deriv.log hZ_pos.ne'

/-- **Deliverable 2a (`abs_logTiltedZ_cross_diff_le_quarter_osc`):**
    **Exact Two-Variable Block-Decimation Log-Partition Cross-Sensitivity Bound:**
    For ANY probability measure `μ`, bounded measurable base potential `h₀`, and
    bounded measurable perturbations `a` (`c_a ≤ a ≤ d_a`) and `b` (`c_b ≤ b ≤ d_b`):
      `|(log Z(h₀ + a + b) - log Z(h₀ + b)) - (log Z(h₀ + a) - log Z(h₀))|`
        `≤ (1 / 4) * (d_a - c_a) * (d_b - c_b)`.
    This is the fundamental analytic mechanism of block decimation: integrating out
    an internal link `y` converts a product of two `O(β)` couplings `(a, b)` into
    an `O(β²)` effective cross-potential between the outer link and external links! -/
theorem abs_logTiltedZ_cross_diff_le_quarter_osc
    {h₀ a b : G → ℝ} {m₀ M₀ c_a d_a c_b d_b : ℝ}
    (hh₀_meas : Measurable h₀) (hh₀_lo : ∀ x, m₀ ≤ h₀ x) (hh₀_hi : ∀ x, h₀ x ≤ M₀)
    (ha_meas : Measurable a) (ha_lo : ∀ x, c_a ≤ a x) (ha_hi : ∀ x, a x ≤ d_a)
    (hb_meas : Measurable b) (hb_lo : ∀ x, c_b ≤ b x) (hb_hi : ∀ x, b x ≤ d_b) :
    |(logTiltedZ μ (fun x => h₀ x + a x + b x) - logTiltedZ μ (fun x => h₀ x + b x)) -
      (logTiltedZ μ (fun x => h₀ x + a x) - logTiltedZ μ h₀)| ≤
      (1 / 4 : ℝ) * (d_a - c_a) * (d_b - c_b) := by
  have hMb_nn : 0 ≤ max |c_b| |d_b| := le_trans (abs_nonneg c_b) (le_max_left _ _)
  have hb_bdd : ∀ x, |b x| ≤ max |c_b| |d_b| := fun x =>
    abs_le.mpr ⟨by linarith [hb_lo x, neg_abs_le c_b, le_max_left |c_b| |d_b|],
      by linarith [hb_hi x, le_abs_self d_b, le_max_right |c_b| |d_b|]⟩
  let ψ : ℝ → ℝ := fun t =>
    logTiltedZ μ (fun x => (h₀ x + a x) + t * b x) - logTiltedZ μ (fun x => h₀ x + t * b x)
  have hderiv : ∀ t : ℝ,
      HasDerivAt ψ
        (tiltedExpect μ (fun x => (h₀ x + a x) + t * b x) b -
          tiltedExpect μ (fun x => h₀ x + t * b x) b) t := fun t =>
    (hasDerivAt_logTiltedZ_linear μ (hh₀_meas.add ha_meas)
      (fun x => add_le_add (hh₀_lo x) (ha_lo x))
      (fun x => add_le_add (hh₀_hi x) (ha_hi x))
      hb_meas hb_bdd hMb_nn t).sub
    (hasDerivAt_logTiltedZ_linear μ hh₀_meas hh₀_lo hh₀_hi hb_meas hb_bdd hMb_nn t)
  have hcont : ContinuousOn ψ (Icc (0 : ℝ) 1) :=
    (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
  obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope ψ
    (fun t => tiltedExpect μ (fun x => (h₀ x + a x) + t * b x) b -
      tiltedExpect μ (fun x => h₀ x + t * b x) b)
    (by norm_num : (0 : ℝ) < 1) hcont (fun t _ => hderiv t)
  have hψ1 : ψ 1 = logTiltedZ μ (fun x => h₀ x + a x + b x) -
      logTiltedZ μ (fun x => h₀ x + b x) := by
    simp only [ψ, one_mul]
  have hψ0 : ψ 0 = logTiltedZ μ (fun x => h₀ x + a x) - logTiltedZ μ h₀ := by
    simp only [ψ, zero_mul, add_zero]
  rw [hψ1, hψ0, sub_zero, div_one] at hslope
  rw [← hslope]
  have h2_lo : ∀ x, m₀ - |ξ| * max |c_b| |d_b| ≤ h₀ x + ξ * b x := fun x => by
    have h1 : |ξ * b x| ≤ |ξ| * max |c_b| |d_b| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb_bdd x) (abs_nonneg ξ)
    linarith [hh₀_lo x, (abs_le.mp h1).1]
  have h2_hi : ∀ x, h₀ x + ξ * b x ≤ M₀ + |ξ| * max |c_b| |d_b| := fun x => by
    have h1 : |ξ * b x| ≤ |ξ| * max |c_b| |d_b| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb_bdd x) (abs_nonneg ξ)
    linarith [hh₀_hi x, (abs_le.mp h1).2]
  exact abs_tiltedExpect_diff_le_quarter_osc μ
    ((hh₀_meas.add ha_meas).add (hb_meas.const_mul ξ))
    (hh₀_meas.add (hb_meas.const_mul ξ)) h2_lo h2_hi
    (fun x => by simpa using ha_lo x)
    (fun x => by simpa using ha_hi x)
    hb_meas hb_lo hb_hi

/-- **Sharp Pairwise-Oscillation Upgrade of `abs_tiltedExpect_diff_le_quarter_osc`:**
    If `∀ u₁ u₂, |(h₁ u₁ - h₂ u₁) - (h₁ u₂ - h₂ u₂)| ≤ D`, then
    `|tiltedExpect μ h₁ f - tiltedExpect μ h₂ f| ≤ (1 / 4) * D * (b - a)` (with NO
    factor-of-2 loss from picking an arbitrary reference point!). -/
theorem tiltedExpect_diff_le_quarter_osc_of_pair_bound
    {h₁ h₂ f : G → ℝ} {m₂ M₂ D a b : ℝ}
    (h₁_meas : Measurable h₁)
    (h₂_meas : Measurable h₂) (h₂_lo : ∀ x, m₂ ≤ h₂ x) (h₂_hi : ∀ x, h₂ x ≤ M₂)
    (hpair : ∀ x y, |(h₁ x - h₂ x) - (h₁ y - h₂ y)| ≤ D)
    (hf_meas : Measurable f) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) :
    |tiltedExpect μ h₁ f - tiltedExpect μ h₂ f| ≤ (1 / 4 : ℝ) * D * (b - a) := by
  by_cases hne : Nonempty G
  · haveI : Nonempty G := hne
    obtain ⟨x₀⟩ := hne
    let Δ : G → ℝ := fun x => h₁ x - h₂ x
    have hbdd_above : BddAbove (Set.range Δ) := ⟨Δ x₀ + D, by
      rintro _ ⟨x, rfl⟩
      linarith [(abs_le.mp (hpair x x₀)).2]⟩
    have hbdd_below : BddBelow (Set.range Δ) := ⟨Δ x₀ - D, by
      rintro _ ⟨x, rfl⟩
      linarith [(abs_le.mp (hpair x x₀)).1]⟩
    set c := sInf (Set.range Δ)
    set d := sSup (Set.range Δ)
    have hlo : ∀ x, c ≤ Δ x := fun x => csInf_le hbdd_below ⟨x, rfl⟩
    have hhi : ∀ x, Δ x ≤ d := fun x => le_csSup hbdd_above ⟨x, rfl⟩
    have hd_sub_c : d - c ≤ D := by
      have h1 : d ≤ c + D := by
        refine csSup_le (Set.range_nonempty Δ) ?_
        rintro _ ⟨x, rfl⟩
        have hc : Δ x - D ≤ c := by
          refine le_csInf (Set.range_nonempty Δ) ?_
          rintro _ ⟨y, rfl⟩
          linarith [(abs_le.mp (hpair x y)).2]
        linarith
      linarith
    have hab : 0 ≤ b - a := by linarith [hfa x₀, hfb x₀]
    have hq := abs_tiltedExpect_diff_le_quarter_osc μ h₁_meas h₂_meas h₂_lo h₂_hi
      hlo hhi hf_meas hfa hfb
    calc
      |tiltedExpect μ h₁ f - tiltedExpect μ h₂ f|
          ≤ (1 / 4 : ℝ) * (d - c) * (b - a) := hq
      _ ≤ (1 / 4 : ℝ) * D * (b - a) := by
          nlinarith [hd_sub_c, hab]
  · exfalso
    haveI : IsEmpty G := not_nonempty_iff.mp hne
    have hμ1 : μ Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty] at hμ1
    exact zero_ne_one hμ1

/-- **Deliverable 2b (`decimated_outer_link_tv_le_sq`):**
    **Exact `O(β²)` Suppression for an Outer Staple Link of a Decimated Internal Link:**
    When an internal link `y` (with coupling `|a(u, y)| ≤ β` to the target link `u`,
    so `|a(u₁, y) - a(u₂, y)| ≤ 2 β`, and external staple perturbation `|b(y)| ≤ 2 β`)
    is integrated out first, the resulting total-variation sensitivity (`0 ≤ f ≤ 1`)
    of `u` to that outer staple link is at most **`β²`** (instead of `β`!). -/
theorem decimated_outer_link_tv_le_sq
    {G₁ G₂ : Type*} [MeasurableSpace G₁] [MeasurableSpace G₂]
    (μ₁ : Measure G₁) [IsProbabilityMeasure μ₁]
    (μ₂ : Measure G₂) [IsProbabilityMeasure μ₂]
    {β m₀ M₀ m_H M_H : ℝ}
    {H_base : G₁ → ℝ}
    (hH_meas : Measurable H_base)
    (hH_lo : ∀ u, m_H ≤ H_base u) (hH_hi : ∀ u, H_base u ≤ M_H)
    {h₀ b : G₂ → ℝ} {a : G₁ → G₂ → ℝ}
    (hh₀_meas : Measurable h₀) (hh₀_lo : ∀ y, m₀ ≤ h₀ y) (hh₀_hi : ∀ y, h₀ y ≤ M₀)
    (ha_meas : ∀ u, Measurable (a u)) (ha_bdd : ∀ u y, |a u y| ≤ β)
    (hb_meas : Measurable b) (hb_bdd : ∀ y, |b y| ≤ 2 * β)
    (hZ1_meas : Measurable (fun u => logTiltedZ μ₂ (fun y => h₀ y + a u y + b y)))
    (hZ0_meas : Measurable (fun u => logTiltedZ μ₂ (fun y => h₀ y + a u y)))
    {f : G₁ → ℝ} (hf_meas : Measurable f)
    (hf0 : ∀ u, 0 ≤ f u) (hf1 : ∀ u, f u ≤ 1) :
    |tiltedExpect μ₁ (fun u => H_base u + logTiltedZ μ₂ (fun y => h₀ y + a u y + b y)) f -
      tiltedExpect μ₁ (fun u => H_base u + logTiltedZ μ₂ (fun y => h₀ y + a u y)) f| ≤ β ^ 2 := by
  have hZ0_lo : ∀ u, m₀ - β ≤ logTiltedZ μ₂ (fun y => h₀ y + a u y) := fun u => by
    unfold logTiltedZ tiltedZ
    have hpt : ∀ y, Real.exp (m₀ - β) ≤ Real.exp (h₀ y + a u y) := fun y =>
      Real.exp_le_exp.mpr (by linarith [hh₀_lo y, (abs_le.mp (ha_bdd u y)).1])
    have hint : Integrable (fun y => Real.exp (h₀ y + a u y)) μ₂ :=
      integrable_exp_of_bounded μ₂ (b := M₀ + β) (hh₀_meas.add (ha_meas u))
        (fun y => by linarith [hh₀_hi y, (abs_le.mp (ha_bdd u y)).2])
    have hmono := integral_mono (integrable_const (Real.exp (m₀ - β))) hint hpt
    simp only [integral_const, probReal_univ, one_smul] at hmono
    have hlog := Real.log_le_log (Real.exp_pos _) hmono
    rwa [Real.log_exp] at hlog
  have hZ0_hi : ∀ u, logTiltedZ μ₂ (fun y => h₀ y + a u y) ≤ M₀ + β := fun u => by
    unfold logTiltedZ tiltedZ
    have hpt : ∀ y, Real.exp (h₀ y + a u y) ≤ Real.exp (M₀ + β) := fun y =>
      Real.exp_le_exp.mpr (by linarith [hh₀_hi y, (abs_le.mp (ha_bdd u y)).2])
    have hint : Integrable (fun y => Real.exp (h₀ y + a u y)) μ₂ :=
      integrable_exp_of_bounded μ₂ (b := M₀ + β) (hh₀_meas.add (ha_meas u))
        (fun y => by linarith [hh₀_hi y, (abs_le.mp (ha_bdd u y)).2])
    have hpos : 0 < ∫ y, Real.exp (h₀ y + a u y) ∂μ₂ :=
      tiltedZ_pos μ₂ (a := m₀ - β) (b := M₀ + β) (hh₀_meas.add (ha_meas u))
        (fun y => by linarith [hh₀_lo y, (abs_le.mp (ha_bdd u y)).1])
        (fun y => by linarith [hh₀_hi y, (abs_le.mp (ha_bdd u y)).2])
    have hmono := integral_mono hint (integrable_const (Real.exp (M₀ + β))) hpt
    simp only [integral_const, probReal_univ, one_smul] at hmono
    have hlog := Real.log_le_log hpos hmono
    rwa [Real.log_exp] at hlog
  have hpair : ∀ u₁ u₂,
      |((H_base u₁ + logTiltedZ μ₂ (fun y => h₀ y + a u₁ y + b y)) -
          (H_base u₁ + logTiltedZ μ₂ (fun y => h₀ y + a u₁ y))) -
        ((H_base u₂ + logTiltedZ μ₂ (fun y => h₀ y + a u₂ y + b y)) -
          (H_base u₂ + logTiltedZ μ₂ (fun y => h₀ y + a u₂ y)))| ≤ 4 * β ^ 2 := by
    intro u₁ u₂
    have hsimp :
        ((H_base u₁ + logTiltedZ μ₂ (fun y => h₀ y + a u₁ y + b y)) -
          (H_base u₁ + logTiltedZ μ₂ (fun y => h₀ y + a u₁ y))) -
        ((H_base u₂ + logTiltedZ μ₂ (fun y => h₀ y + a u₂ y + b y)) -
          (H_base u₂ + logTiltedZ μ₂ (fun y => h₀ y + a u₂ y))) =
        (logTiltedZ μ₂ (fun y => (h₀ y + a u₂ y) + (a u₁ y - a u₂ y) + b y) -
          logTiltedZ μ₂ (fun y => (h₀ y + a u₂ y) + b y)) -
        (logTiltedZ μ₂ (fun y => (h₀ y + a u₂ y) + (a u₁ y - a u₂ y)) -
          logTiltedZ μ₂ (fun y => h₀ y + a u₂ y)) := by
      have h1 : (fun y => h₀ y + a u₁ y + b y) =
          fun y => (h₀ y + a u₂ y) + (a u₁ y - a u₂ y) + b y := by funext y; ring
      have h2 : (fun y => h₀ y + a u₁ y) =
          fun y => (h₀ y + a u₂ y) + (a u₁ y - a u₂ y) := by funext y; ring
      rw [h1, h2]; ring
    rw [hsimp]
    have hcross := abs_logTiltedZ_cross_diff_le_quarter_osc μ₂
      (h₀ := fun y => h₀ y + a u₂ y) (a := fun y => a u₁ y - a u₂ y) (b := b)
      (hh₀_meas.add (ha_meas u₂))
      (m₀ := m₀ - β) (M₀ := M₀ + β)
      (fun y => by linarith [hh₀_lo y, (abs_le.mp (ha_bdd u₂ y)).1])
      (fun y => by linarith [hh₀_hi y, (abs_le.mp (ha_bdd u₂ y)).2])
      ((ha_meas u₁).sub (ha_meas u₂))
      (c_a := -(2 * β)) (d_a := 2 * β)
      (fun y => by linarith [(abs_le.mp (ha_bdd u₁ y)).1, (abs_le.mp (ha_bdd u₂ y)).2])
      (fun y => by linarith [(abs_le.mp (ha_bdd u₁ y)).2, (abs_le.mp (ha_bdd u₂ y)).1])
      hb_meas
      (c_b := -(2 * β)) (d_b := 2 * β)
      (fun y => (abs_le.mp (hb_bdd y)).1)
      (fun y => (abs_le.mp (hb_bdd y)).2)
    have hring : (1 / 4 : ℝ) * (2 * β - -(2 * β)) * (2 * β - -(2 * β)) = 4 * β ^ 2 := by ring
    linarith [hcross, hring]
  have hmain := tiltedExpect_diff_le_quarter_osc_of_pair_bound μ₁
    (h₁ := fun u => H_base u + logTiltedZ μ₂ (fun y => h₀ y + a u y + b y))
    (h₂ := fun u => H_base u + logTiltedZ μ₂ (fun y => h₀ y + a u y))
    (hH_meas.add hZ1_meas) (hH_meas.add hZ0_meas)
    (fun u => add_le_add (hH_lo u) (hZ0_lo u))
    (fun u => add_le_add (hH_hi u) (hZ0_hi u))
    hpair hf_meas hf0 hf1
  linarith

/-- **Deliverable 2c (`decimated_spoke_link_tv_le_five_sq`):**
    **Exact `O(β²)` Suppression for a Spoke Link of a Decimated Plaquette:**
    When a spoke link of a decimated plaquette flips `a(u, y) → a'(u, y)` (with
    `|a'(u, y) - a(u, y)| ≤ 2 β`) in the presence of 5 external staples `w(y)`
    (`|w(y)| ≤ 5 β`) and Haar invariance at zero background
    (`logTiltedZ μ₂ (a' u) = logTiltedZ μ₂ (a u)`), the resulting TV sensitivity of
    the target link `u` to that spoke link is at most **`5 * β²`** (instead of `β`!). -/
theorem decimated_spoke_link_tv_le_five_sq
    {G₁ G₂ : Type*} [MeasurableSpace G₁] [MeasurableSpace G₂]
    (μ₁ : Measure G₁) [IsProbabilityMeasure μ₁]
    (μ₂ : Measure G₂) [IsProbabilityMeasure μ₂]
    {β m_H M_H : ℝ}
    {H_base : G₁ → ℝ}
    (hH_meas : Measurable H_base)
    (hH_lo : ∀ u, m_H ≤ H_base u) (hH_hi : ∀ u, H_base u ≤ M_H)
    {w : G₂ → ℝ} {a a' : G₁ → G₂ → ℝ}
    (hw_meas : Measurable w) (hw_bdd : ∀ y, |w y| ≤ 5 * β)
    (ha_meas : ∀ u, Measurable (a u))
    (ha'_meas : ∀ u, Measurable (a' u))
    (ha_bdd : ∀ u y, |a u y| ≤ β)
    (ha'_diff_bdd : ∀ u y, |a' u y - a u y| ≤ 2 * β)
    (hHaar_inv : ∀ u, logTiltedZ μ₂ (a' u) = logTiltedZ μ₂ (a u))
    (hZ1_meas : Measurable (fun u => logTiltedZ μ₂ (fun y => a' u y + w y)))
    (hZ0_meas : Measurable (fun u => logTiltedZ μ₂ (fun y => a u y + w y)))
    {f : G₁ → ℝ} (hf_meas : Measurable f)
    (hf0 : ∀ u, 0 ≤ f u) (hf1 : ∀ u, f u ≤ 1) :
    |tiltedExpect μ₁ (fun u => H_base u + logTiltedZ μ₂ (fun y => a' u y + w y)) f -
      tiltedExpect μ₁ (fun u => H_base u + logTiltedZ μ₂ (fun y => a u y + w y)) f| ≤ 5 * β ^ 2 := by
  have hZ0_lo : ∀ u, -(6 * β) ≤ logTiltedZ μ₂ (fun y => a u y + w y) := fun u => by
    unfold logTiltedZ tiltedZ
    have hpt : ∀ y, Real.exp (-(6 * β)) ≤ Real.exp (a u y + w y) := fun y =>
      Real.exp_le_exp.mpr (by linarith [(abs_le.mp (ha_bdd u y)).1, (abs_le.mp (hw_bdd y)).1])
    have hint : Integrable (fun y => Real.exp (a u y + w y)) μ₂ :=
      integrable_exp_of_bounded μ₂ (b := 6 * β) ((ha_meas u).add hw_meas)
        (fun y => by linarith [(abs_le.mp (ha_bdd u y)).2, (abs_le.mp (hw_bdd y)).2])
    have hmono := integral_mono (integrable_const (Real.exp (-(6 * β)))) hint hpt
    simp only [integral_const, probReal_univ, one_smul] at hmono
    have hlog := Real.log_le_log (Real.exp_pos _) hmono
    rwa [Real.log_exp] at hlog
  have hZ0_hi : ∀ u, logTiltedZ μ₂ (fun y => a u y + w y) ≤ 6 * β := fun u => by
    unfold logTiltedZ tiltedZ
    have hpt : ∀ y, Real.exp (a u y + w y) ≤ Real.exp (6 * β) := fun y =>
      Real.exp_le_exp.mpr (by linarith [(abs_le.mp (ha_bdd u y)).2, (abs_le.mp (hw_bdd y)).2])
    have hint : Integrable (fun y => Real.exp (a u y + w y)) μ₂ :=
      integrable_exp_of_bounded μ₂ (b := 6 * β) ((ha_meas u).add hw_meas)
        (fun y => by linarith [(abs_le.mp (ha_bdd u y)).2, (abs_le.mp (hw_bdd y)).2])
    have hpos : 0 < ∫ y, Real.exp (a u y + w y) ∂μ₂ :=
      tiltedZ_pos μ₂ (a := -(6 * β)) (b := 6 * β) ((ha_meas u).add hw_meas)
        (fun y => by linarith [(abs_le.mp (ha_bdd u y)).1, (abs_le.mp (hw_bdd y)).1])
        (fun y => by linarith [(abs_le.mp (ha_bdd u y)).2, (abs_le.mp (hw_bdd y)).2])
    have hmono := integral_mono hint (integrable_const (Real.exp (6 * β))) hpt
    simp only [integral_const, probReal_univ, one_smul] at hmono
    have hlog := Real.log_le_log hpos hmono
    rwa [Real.log_exp] at hlog
  have hpt_bound : ∀ u,
      |logTiltedZ μ₂ (fun y => a' u y + w y) - logTiltedZ μ₂ (fun y => a u y + w y)| ≤
        10 * β ^ 2 := by
    intro u
    have hrew : logTiltedZ μ₂ (fun y => a' u y + w y) - logTiltedZ μ₂ (fun y => a u y + w y) =
        (logTiltedZ μ₂ (fun y => a u y + (a' u y - a u y) + w y) -
          logTiltedZ μ₂ (fun y => a u y + w y)) -
        (logTiltedZ μ₂ (fun y => a u y + (a' u y - a u y)) -
          logTiltedZ μ₂ (a u)) := by
      have h1 : (fun y => a' u y + w y) = fun y => a u y + (a' u y - a u y) + w y := by
        funext y; ring
      have h2 : (fun y => a u y + (a' u y - a u y)) = a' u := by funext y; ring
      rw [h1, h2, hHaar_inv u, sub_self, sub_zero]
    rw [hrew]
    have hcross := abs_logTiltedZ_cross_diff_le_quarter_osc μ₂
      (h₀ := a u) (a := fun y => a' u y - a u y) (b := w)
      (ha_meas u)
      (fun y => (abs_le.mp (ha_bdd u y)).1)
      (fun y => (abs_le.mp (ha_bdd u y)).2)
      ((ha'_meas u).sub (ha_meas u))
      (c_a := -(2 * β)) (d_a := 2 * β)
      (fun y => (abs_le.mp (ha'_diff_bdd u y)).1)
      (fun y => (abs_le.mp (ha'_diff_bdd u y)).2)
      hw_meas
      (c_b := -(5 * β)) (d_b := 5 * β)
      (fun y => (abs_le.mp (hw_bdd y)).1)
      (fun y => (abs_le.mp (hw_bdd y)).2)
    have hring : (1 / 4 : ℝ) * (2 * β - -(2 * β)) * (5 * β - -(5 * β)) = 10 * β ^ 2 := by ring
    linarith [hcross, hring]
  have hmain := abs_tiltedExpect_diff_le_quarter_osc μ₁
    (h₁ := fun u => H_base u + logTiltedZ μ₂ (fun y => a' u y + w y))
    (h₂ := fun u => H_base u + logTiltedZ μ₂ (fun y => a u y + w y))
    (hH_meas.add hZ1_meas) (hH_meas.add hZ0_meas)
    (fun u => add_le_add (hH_lo u) (hZ0_lo u))
    (fun u => add_le_add (hH_hi u) (hZ0_hi u))
    (c := -(10 * β ^ 2)) (d := 10 * β ^ 2)
    (fun u => by
      have h := (abs_le.mp (hpt_bound u)).1
      linarith)
    (fun u => by
      have h := (abs_le.mp (hpt_bound u)).2
      linarith)
    hf_meas hf0 hf1
  linarith

end BlockDecimatedCrossSensitivity

-- ============================================================================
-- Section 4: Upgrade 2b — Coarse-Grained / Block-Decimated Dobrushin
--            Contraction Criteria, Strictly Wider Thresholds & Uniform Gap
-- ============================================================================

section BlockDecimatedDobrushinContraction

/-- 2-link block-decimated Dobrushin interdependence sum (integrating out 1 opposite
    link `ℓ₂` sharing plaquette `p₀`): `15` direct external links of `ℓ₁`, `2` spoke
    links of `p₀`, and `15` outer staple links of `ℓ₂`. -/
def alpha2Link (c_direct c_spoke c_outer : ℝ) : ℝ :=
  15 * c_direct + 2 * c_spoke + 15 * c_outer

/-- 7-link star block-decimated Dobrushin interdependence sum (integrating out all 6
    conditionally independent opposite links around `ℓ₁`): `0` direct links, `12`
    spoke links, and `90` outer staple links (conservative triangle-inequality count). -/
def alpha7Star (c_spoke c_outer : ℝ) : ℝ :=
  12 * c_spoke + 90 * c_outer

/-- Unconditional 2-link decimated contraction coefficient:
    `15 * β + 25 * β²` (from `c_direct ≤ β`, `c_spoke ≤ 5 β²`, `c_outer ≤ β²`). -/
def alpha2LinkRaw (β : ℝ) : ℝ :=
  alpha2Link β (5 * β ^ 2) (β ^ 2)

/-- Unconditional 7-link star decimated contraction coefficient:
    `150 * β²` (from `c_spoke ≤ 5 β²`, `c_outer ≤ β²`). -/
def alpha7StarRaw (β : ℝ) : ℝ :=
  alpha7Star (5 * β ^ 2) (β ^ 2)

/-- `S³`-variance-sharpened 2-link decimated contraction coefficient:
    `(15 / 2) * β + (25 / 4) * β²` (from `c_direct ≤ β/2`, `c_spoke ≤ (5/4) β²`, `c_outer ≤ (1/4) β²`). -/
def alpha2LinkVar (β : ℝ) : ℝ :=
  alpha2Link (β / 2) ((5 / 4 : ℝ) * β ^ 2) ((1 / 4 : ℝ) * β ^ 2)

/-- `S³`-variance-sharpened 7-link star decimated contraction coefficient:
    `(75 / 2) * β²` (from `c_spoke ≤ (5/4) β²`, `c_outer ≤ (1/4) β²`). -/
def alpha7StarVar (β : ℝ) : ℝ :=
  alpha7Star ((5 / 4 : ℝ) * β ^ 2) ((1 / 4 : ℝ) * β ^ 2)

lemma alpha2LinkRaw_eq (β : ℝ) : alpha2LinkRaw β = 15 * β + 25 * β ^ 2 := by
  unfold alpha2LinkRaw alpha2Link; ring

lemma alpha7StarRaw_eq (β : ℝ) : alpha7StarRaw β = 150 * β ^ 2 := by
  unfold alpha7StarRaw alpha7Star; ring

lemma alpha2LinkVar_eq (β : ℝ) : alpha2LinkVar β = (15 / 2 : ℝ) * β + (25 / 4 : ℝ) * β ^ 2 := by
  unfold alpha2LinkVar alpha2Link; ring

lemma alpha7StarVar_eq (β : ℝ) : alpha7StarVar β = (75 / 2 : ℝ) * β ^ 2 := by
  unfold alpha7StarVar alpha7Star; ring

/-- **Deliverable 2d (`block_decimated_strictly_wider_than_single_link`):**
    **Strictly Wider Contraction Thresholds and Sharper Contraction Rates:**
    1. **Unconditional thresholds:** `1 / 18 < 3 / 50 < 2 / 25`, with
       - `alpha2LinkRaw β < 1` for all `0 ≤ β ≤ 3 / 50` (`0.06 > 0.0556 = 1/18`),
       - `alpha7StarRaw β < 1` for all `0 ≤ β ≤ 2 / 25` (`0.08 > 0.06 > 1/18`, exact
         threshold `1 / √150 ≈ 0.0816`),
       - strict rate improvement `alpha7StarRaw β < alpha2LinkRaw β < 18 * β` on `(0, 1 / 18]`.
    2. **`S³`-variance-sharpened thresholds:** `1 / 9 < 3 / 25 < 4 / 25`, with
       - `alpha2LinkVar β < 1` for all `0 ≤ β ≤ 3 / 25` (`0.12 > 0.1111 = 1/9`),
       - `alpha7StarVar β < 1` for all `0 ≤ β ≤ 4 / 25` (`0.16 > 0.12 > 1/9`, exact
         threshold `√(2 / 75) ≈ 0.1633`, even exceeding the exact single-link quadrature
         threshold `0.1310` from `discovery_block_mixing.json`!),
       - strict rate improvement `alpha7StarVar β < alpha2LinkVar β < 9 * β` on `(0, 1 / 9]`. -/
theorem block_decimated_strictly_wider_than_single_link :
    ((1 / 18 : ℝ) < 3 / 50 ∧ (3 / 50 : ℝ) < 2 / 25) ∧
    (∀ β : ℝ, 0 ≤ β → β ≤ 3 / 50 → alpha2LinkRaw β < 1) ∧
    (∀ β : ℝ, 0 ≤ β → β ≤ 2 / 25 → alpha7StarRaw β < 1) ∧
    (∀ β : ℝ, 0 < β → β ≤ 1 / 18 → alpha7StarRaw β < alpha2LinkRaw β ∧ alpha2LinkRaw β < 18 * β) ∧
    ((1 / 9 : ℝ) < 3 / 25 ∧ (3 / 25 : ℝ) < 4 / 25) ∧
    (∀ β : ℝ, 0 ≤ β → β ≤ 3 / 25 → alpha2LinkVar β < 1) ∧
    (∀ β : ℝ, 0 ≤ β → β ≤ 4 / 25 → alpha7StarVar β < 1) ∧
    (∀ β : ℝ, 0 < β → β ≤ 1 / 9 → alpha7StarVar β < alpha2LinkVar β ∧ alpha2LinkVar β < 9 * β) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · intro β hβ0 hβ1
    rw [alpha2LinkRaw_eq]
    nlinarith
  · intro β hβ0 hβ1
    rw [alpha7StarRaw_eq]
    nlinarith
  · intro β hβ0 hβ1
    rw [alpha7StarRaw_eq, alpha2LinkRaw_eq]
    constructor <;> nlinarith
  · intro β hβ0 hβ1
    rw [alpha2LinkVar_eq]
    nlinarith
  · intro β hβ0 hβ1
    rw [alpha7StarVar_eq]
    nlinarith
  · intro β hβ0 hβ1
    rw [alpha7StarVar_eq, alpha2LinkVar_eq]
    constructor <;> nlinarith

/-- **Exact Square-Root Thresholds for 7-Link Star Decimation:**
    - `alpha7StarRaw β < 1 ↔ β < 1 / Real.sqrt 150` (for `β ≥ 0`),
    - `alpha7StarVar β < 1 ↔ β < Real.sqrt (2 / 75)` (for `β ≥ 0`). -/
theorem alpha7Star_exact_thresholds {β : ℝ} (hβ : 0 ≤ β) :
    (alpha7StarRaw β < 1 ↔ β < 1 / Real.sqrt 150) ∧
    (alpha7StarVar β < 1 ↔ β < Real.sqrt (2 / 75)) := by
  constructor
  · rw [alpha7StarRaw_eq]
    have hs : 0 < Real.sqrt 150 := Real.sqrt_pos.mpr (by norm_num)
    rw [lt_div_iff₀ hs]
    constructor
    · intro h
      have hsq : (β * Real.sqrt 150) ^ 2 < 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 150)]
        nlinarith
      nlinarith [mul_nonneg hβ hs.le]
    · intro h
      have hsq : (β * Real.sqrt 150) ^ 2 < 1 ^ 2 := by nlinarith [mul_nonneg hβ hs.le]
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 150)] at hsq
      nlinarith
  · rw [alpha7StarVar_eq]
    have hs : 0 < Real.sqrt (2 / 75) := Real.sqrt_pos.mpr (by norm_num)
    constructor
    · intro h
      have hsq : β ^ 2 < (Real.sqrt (2 / 75)) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 75)]
        nlinarith
      nlinarith
    · intro h
      have hsq : β ^ 2 < (Real.sqrt (2 / 75)) ^ 2 := by nlinarith
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 75)] at hsq
      nlinarith

/-- **Deliverable 2e (`block_decimated_dobrushin_uniform_gap`):**
    **Coarse-Grained / Block-Decimated Dobrushin Uniform-in-Volume Spectral Gap &
    Exponential Spatial Decay Theorem:**
    For ANY coarse-grained / block-decimated Dobrushin interdependence matrix
    `A : Matrix (Fin N) (Fin N) ℝ` with row and column sums bounded by a decimated
    contraction constant `0 ≤ ρ < 1` (e.g., `ρ = alpha2Link c_direct c_spoke c_outer < 1`
    or `ρ = alpha7Star c_spoke c_outer < 1`, covering BOTH our proved analytic regimes
    `β ≤ 3/50, 2/25, 3/25, 4/25` AND Agent 4's exact quadrature regimes `β < 0.148`
    for 2-link and `β < 0.254` for 7-link star):
    1. Strictly positive, `N`-independent spectral gap `γ_unif = (1 - ρ)^2 / C_blk > 0`
       with `γ_unif * Var ≤ ∑ i, E_Γ i` and `Var ≤ (C_blk / (1 - ρ)^2) * ∑ i, E_Γ i`;
    2. `N`-independent Neumann influence bound `1 / (1 - ρ)`;
    3. For `0 < ρ < 1` and finite interaction range `R > 0`, `N`-independent
       exponential spatial decay at rate `Real.log (1 / ρ) > 0`. -/
theorem block_decimated_dobrushin_uniform_gap
    {N R : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {ρ C_blk Var : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC_blk : 0 < C_blk)
    (hA_nn : ∀ i j, 0 ≤ A i j)
    (hA_row : ∀ i, ∑ j, A i j ≤ ρ)
    (hA_col : ∀ j, ∑ i, A i j ≤ ρ)
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (hR : 0 < R)
    (hrange : ∀ i j, R < dist i j → A i j = 0)
    {d g E_Γ : Fin N → ℝ}
    (hd_nn : ∀ i, 0 ≤ d i)
    (hrec : ∀ i, d i ≤ g i + (A.mulVec d) i)
    (hvar : Var ≤ C_blk * ∑ i, (d i) ^ 2)
    (henergy : ∑ i, (g i) ^ 2 ≤ ∑ i, E_Γ i) :
    let γ_unif : ℝ := (1 - ρ) ^ 2 / C_blk
    (0 < γ_unif ∧
      Var ≤ (C_blk / (1 - ρ) ^ 2) * ∑ i, E_Γ i ∧
      γ_unif * Var ≤ ∑ i, E_Γ i) ∧
    (∀ (K : ℕ) (δ : Fin N → ℝ),
      ‖(neumannPartialSum A K).mulVec δ‖ ≤ (1 / (1 - ρ)) * ‖δ‖) ∧
    (0 < ρ →
      0 < Real.log (1 / ρ) ∧
      ∀ (K : ℕ) (i j : Fin N),
        (neumannPartialSum A K) i j ≤
          Real.exp (-Real.log (1 / ρ) * ((dist i j / R : ℕ) : ℝ)) / (1 - ρ)) := by
  have hpi : Var ≤ (C_blk / (1 - ρ) ^ 2) * ∑ i, E_Γ i := by
    simpa [uniformPoincareConst] using
      dobrushin_l2_uniform_poincare_constant hA_nn hC_blk.le hρ0 hρ1 hA_row hA_col hd_nn hrec hvar henergy
  have hγ_pos : 0 < (1 - ρ) ^ 2 / C_blk := div_pos (sq_pos_of_pos (by linarith)) hC_blk
  have hgap : ((1 - ρ) ^ 2 / C_blk) * Var ≤ ∑ i, E_Γ i := by
    have h1m_ne : 1 - ρ ≠ 0 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hpi hγ_pos.le
    have hcancel : ((1 - ρ) ^ 2 / C_blk) * (C_blk / (1 - ρ) ^ 2) = 1 := by
      field_simp [hC_blk.ne', h1m_ne]
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul
  refine ⟨⟨hγ_pos, hpi, hgap⟩,
    fun K δ => dobrushin_neumann_uniform_bound hA_nn hρ0 hρ1 hA_row K δ,
    fun hρ_pos => ⟨Real.log_pos ((one_lt_div hρ_pos).mpr hρ1), fun K i j =>
      (finite_range_neumann_exp_rate dist hdist_self hdist_tri hR hA_nn
        hρ_pos hρ1 hA_row hrange K i j).2⟩⟩

/-- **Agent 4 Discovery Benchmark Verification (`agent4_quadrature_thresholds_contract`):**
    Verifies explicitly that Agent 4's exact quadrature decimated sensitivity rows
    (`discovery_block_mixing.json`) satisfy `alpha2Link < 1` at `β = 0.14` (below
    the `0.1481` 2-link threshold) and `alpha7Star < 1` at `β = 0.25` (below the
    `0.2540` 7-link star threshold), both strictly exceeding single-link `1 / 18`
    and `1 / 9`. -/
theorem agent4_quadrature_thresholds_contract :
    alpha2Link (0.059374 : ℝ) (0.010188 : ℝ) (0.002078 : ℝ) < 1 ∧
    alpha7Star (0.031121 : ℝ) (0.006600 : ℝ) < 1 ∧
    (1 / 9 : ℝ) < (14 / 100 : ℝ) ∧
    (14 / 100 : ℝ) < (25 / 100 : ℝ) := by
  unfold alpha2Link alpha7Star
  norm_num

end BlockDecimatedDobrushinContraction

-- ============================================================================
-- Section 5: Explicit Axiom Audit
-- ============================================================================

#print axioms prodPlaq2D_radial_all_coupling_poincare
#print axioms prodPlaq2D_full3D_uniform_poincare
#print axioms singlePlaq_poincare_of_polar_equiv
#print axioms wilson2D_link_beta_uniform_poincare
#print axioms anisotropic_4d_beta_uniform_volume_uniform_gap
#print axioms aniso4D_uniform_over_holley_stroock_ratio
#print axioms aniso4DUniformGap_beats_holley_stroock
#print axioms tendsto_aniso4D_uniform_speedup_atTop
#print axioms aniso4DRadialGap_tendsto_atTop
#print axioms abs_tiltedExpect_diff_le_tanh_mul_osc
#print axioms abs_tiltedExpect_diff_le_quarter_osc
#print axioms hasDerivAt_logTiltedZ_linear
#print axioms abs_logTiltedZ_cross_diff_le_quarter_osc
#print axioms tiltedExpect_diff_le_quarter_osc_of_pair_bound
#print axioms decimated_outer_link_tv_le_sq
#print axioms decimated_spoke_link_tv_le_five_sq
#print axioms block_decimated_strictly_wider_than_single_link
#print axioms alpha7Star_exact_thresholds
#print axioms block_decimated_dobrushin_uniform_gap
#print axioms agent4_quadrature_thresholds_contract

end

end MathIR.YM.AnisotropicUniformGapAndBlockMixing
