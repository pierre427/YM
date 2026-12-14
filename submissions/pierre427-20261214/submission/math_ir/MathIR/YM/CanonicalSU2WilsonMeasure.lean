/-
  MathIR/YM/CanonicalSU2WilsonMeasure.lean
  ----------------------------------------
  Canonical Physical 4D SU(2) Wilson Lattice Gauge Measure, Exact Weyl Semicircle
  Pushforward, Verified Downstream SU(2) Adapters, Local Gauge Invariance,
  Single-Link Fubini/Disintegration Conditional Kernel, Zero-Staple & Tilted
  Semicircle Laws, and Monotone Exponential-Tilting Lower-Tail Bounds
  (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorry`, zero custom axioms).

  This module is the single canonical physical SU(2) Wilson-measure entry point
  in `MathIR/YM/`, built directly on `MathIR.YM.SU2HaarWeylPushforward`
  (`SU2Mat`, `su2Haar`, `halfReTr`, `su2ToS3Homeomorph`):

  1. **Exact Weyl Semicircle Pushforward & Arbitrary-Polynomial Catalan Functional:**
     - Proves `su2Haar_map_halfReTr : Measure.map halfReTr su2Haar = weylSemicircleMeasure`
       via 3-fold 2D polar coordinates on `gauss4` (closing the gap left unproved in
       `SU2HaarWeylPushforwardBridge.lean`).
     - Proves `su2Haar_integral_comp_halfReTr` (exact Weyl integration for bounded
       measurable / continuous observables `f : ℝ → ℝ`) and
       `su2Haar_integral_poly_halfReTr` for arbitrary `P : Polynomial ℝ`, together
       with the exact Catalan moment formula (`odd = 0`, `even = C_m / 4^m`).
  2. **Verified Downstream `SU(2)` Adapters (`MulEquiv` + `MeasurableEquiv`):**
     - Connects `SU2Mat` / `su2Haar` to `S3`, `PhysicalSU2WilsonMeasure.SU2`, and
       `SU2PhysicalWilson.SU2` (unit `Quaternion ℝ`).
     - Proves `su2Haar_map_toQuatSU2_eq_canonicalHaarSU2` and discharges
       `SU2PhysicalWilson.HasWeylSemicircleLaw SU2PhysicalWilson.canonicalHaarSU2`
       (eliminating the previously unproved Weyl-law hypothesis on `canonicalHaarSU2`).
  3. **Canonical 4D Finite Periodic Torus `(Fin L)^4` (`L ≥ 3`) & Local Gauge Invariance:**
     - Concrete 4D periodic torus with explicit `3 ≤ L` non-degeneracy (pairwise
       distinct plaquette links, no coincident plaquettes / self-overlapping loops).
     - Product Haar base measure `prodHaar L := Measure.pi (fun _ => su2Haar)`,
       canonical Wilson action `β * ∑ p, halfReTr (plaqHolonomy U p)`, Boltzmann
       weight, partition function `wilsonZ > 0`, and normalized probability measure
       `canonicalWilsonMeasure L β`.
     - Local gauge invariance explicitly separated into:
       (a) action invariance (`wilsonAction_gauge_invariant`), and
       (b) product Haar base-measure invariance (`prodHaar_gauge_invariant`).
  4. **Single-Link Conditional Kernel via Fubini / Disintegration:**
     - Proves the exact Fubini/disintegration identity against arbitrary bounded
       measurable exterior test functions `F` and link test functions `f`
       (actual conditional law, not merely a pointwise Boltzmann identity).
  5. **Zero-Staple Case & Polar Tilted Semicircle Pushforward:**
     - Zero staple (`W_e = 0`): `singleLinkCondKernel` reduces identically to `su2Haar`.
     - Nonzero staple (`W_e = r · V`, `r > 0`, `V ∈ SU2Mat`): pushforward under
       `u ↦ halfReTr (u * V⁻¹)` equals `tiltedSemicircleMeasure (β * r)`.
  6. **Monotone Exponential-Tilting Lower-Tail Bound for All `z ≥ z₀` & Exterior Integration:**
     - Proves `tiltedDefectProb_antitone` (`z₁ ≤ z₂ → P_{z₂}(X ≤ τ) ≤ P_{z₁}(X ≤ τ)`),
       lifting the `z₀ = 6` (`τ = 0`) and `z₀ = 8` (`τ = 1/4`) degree-6 SOS bounds to
       ALL `z ≥ 6` and ALL `z ≥ 8`, and integrating over the exterior strong-staple
       event `{ U_ext | z₀ ≤ β * ‖W_e(U_ext)‖ }` without conflating small-field and
       large-field configurations.

  `what_it_does_not_establish`:
    - Does NOT establish the infinite-volume limit, uniform Dobrushin contraction
      at arbitrary coupling, or the 4D continuum Yang–Mills mass gap
      (`scope: "exploratory_research"`).
-/

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.Bridge.CompactGroupOSInstantiationBridge
import MathIR.Bridge.S3SchwingerDysonIntegralBridge
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.PhysicalSU2WilsonMeasure
import MathIR.YM.SU2HaarWeylPushforwardBridge
import MathIR.YM.SU2PhysicalWilsonMeasure
import MathIR.YM.SU2WeylCharacterBridge

set_option maxHeartbeats 800000

open scoped BigOperators ENNReal Matrix
open MeasureTheory Set
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.Bridge.S3SchwingerDysonIntegral
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2WeylCharacter

namespace MathIR.YM.CanonicalSU2Wilson

-- ============================================================================
-- Section 1: Exact Weyl Semicircle Pushforward of `su2Haar` & Catalan Polynomials
-- ============================================================================

/-- The Weyl semicircle probability measure `dν(x) = (2 / π) √(1 - x²) 1_{[-1, 1]}(x) dx` on `ℝ`. -/
noncomputable def weylSemicircleMeasure : Measure ℝ :=
  (volume.restrict (Icc (-1 : ℝ) 1)).withDensity
    (fun x => ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x ^ 2)))

/-- Auxiliary 1D radial integral `∫⁻ R in Ioi 0, R³ exp(-R²) = 1/2`. -/
lemma lintegral_r_cubed_exp_neg_sq :
    ∫⁻ R : ℝ in Ioi (0 : ℝ), ENNReal.ofReal (R ^ 3 * Real.exp (-(R ^ 2))) =
      ENNReal.ofReal (1 / 2 : ℝ) := by
  let F : ℝ → ℝ := fun R => -(1 / 2 : ℝ) * (R ^ 2 + 1) * Real.exp (-(R ^ 2))
  have hderiv : ∀ x : ℝ, HasDerivAt F (x ^ 3 * Real.exp (-(x ^ 2))) x := by
    intro x
    have h1 : HasDerivAt (fun R : ℝ => -(1 / 2 : ℝ) * (R ^ 2 + 1)) (-(1 / 2 : ℝ) * (2 * x)) x := by
      have hp : HasDerivAt (fun R : ℝ => R ^ 2 + 1) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).add_const (1 : ℝ)
      exact hp.const_mul (-(1 / 2 : ℝ))
    have h2 : HasDerivAt (fun R : ℝ => Real.exp (-(R ^ 2))) (Real.exp (-(x ^ 2)) * (-(2 * x))) x := by
      have hp : HasDerivAt (fun R : ℝ => -(R ^ 2)) (-(2 * x)) x := by
        have hsq : HasDerivAt (fun R : ℝ => R ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        exact hsq.neg
      exact hp.exp
    have hmul := h1.mul h2
    have heq : -(1 / 2 : ℝ) * (2 * x) * Real.exp (-(x ^ 2)) +
        -(1 / 2 : ℝ) * (x ^ 2 + 1) * (Real.exp (-(x ^ 2)) * -(2 * x)) =
        x ^ 3 * Real.exp (-(x ^ 2)) := by ring
    rwa [heq] at hmul
  have hFcont : Continuous F := by unfold F; fun_prop
  have hlim : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun u : ℝ => u * Real.exp (-u)) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hexp0 : Filter.Tendsto (fun u : ℝ => Real.exp (-u)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have hsq : Filter.Tendsto (fun R : ℝ => R ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
    have hcomb : Filter.Tendsto (fun u : ℝ => -(1 / 2 : ℝ) * (u * Real.exp (-u) + Real.exp (-u)))
        Filter.atTop (nhds (-(1 / 2 : ℝ) * (0 + 0))) :=
      (hpow.add hexp0).const_mul (-(1 / 2 : ℝ))
    simp only [add_zero, mul_zero] at hcomb
    refine (hcomb.comp hsq).congr (fun R => ?_)
    dsimp only [Function.comp_apply, F]
    ring
  have hnonneg : ∀ R ∈ Ioi (0 : ℝ), 0 ≤ R ^ 3 * Real.exp (-(R ^ 2)) := by
    intro R hR
    have hR0 : 0 ≤ R := le_of_lt hR
    positivity
  have hint : IntegrableOn (fun R : ℝ => R ^ 3 * Real.exp (-(R ^ 2))) (Ioi (0 : ℝ)) volume :=
    integrableOn_Ioi_deriv_of_nonneg hFcont.continuousWithinAt (fun x _ => hderiv x) hnonneg hlim
  have hval : ∫ R in Ioi (0 : ℝ), R ^ 3 * Real.exp (-(R ^ 2)) = 1 / 2 := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto hFcont.continuousWithinAt
      (fun x _ => hderiv x) hint hlim
    have hF0 : F 0 = -(1 / 2 : ℝ) := by simp [F]
    rw [hF0] at h
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioi hnonneg), hval]

/-- Auxiliary 1D trigonometric integral `∫⁻ α in Ioo 0 π, sin α = 2`. -/
lemma lintegral_sin_Ioo_zero_pi :
    ∫⁻ α : ℝ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin α) = ENNReal.ofReal 2 := by
  have hint : IntegrableOn Real.sin (Ioo (0 : ℝ) Real.pi) volume :=
    Real.continuous_sin.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hnn : ∀ α ∈ Ioo (0 : ℝ) Real.pi, 0 ≤ Real.sin α :=
    fun α hα => Real.sin_nonneg_of_nonneg_of_le_pi hα.1.le hα.2.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioo hnn)]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_sin]
  norm_num

/-- Measurable equivalence `(Fin 4 → ℝ) ≃ᵐ ℝ × (ℝ × (ℝ × ℝ))` preserving `volume`. -/
def fin4ToNested : (Fin 4 → ℝ) ≃ᵐ ℝ × (ℝ × (ℝ × ℝ)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.finTwoArrow))))

lemma volume_preserving_fin4ToNested :
    MeasurePreserving fin4ToNested volume volume := by
  unfold fin4ToNested
  have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 := volume_preserving_finTwoArrow ℝ
  exact ((MeasurePreserving.id volume).prod (((MeasurePreserving.id volume).prod h3).comp h2)).comp h1

/-- Exact `lintegral` formula for any measurable function `g : ℝ → ℝ≥0∞` composed with `halfReTr`
    under `su2Haar`, proved by 3-fold 2D polar coordinates on `gauss4`. -/
theorem lintegral_su2Haar_comp_halfReTr (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ U : SU2Mat, g (halfReTr U) ∂su2Haar =
      ∫⁻ θ : ℝ in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal ((2 / Real.pi) * Real.sin θ ^ 2) * g (Real.cos θ) := by
  -- Step 0: Rewrite as a 4D Gaussian lintegral on `Fin 4 → ℝ`
  unfold su2Haar
  rw [lintegral_map (f := fun U : SU2Mat => g (halfReTr U))
    (hg.comp measurable_halfReTr) measurable_projToSU2]
  rw [gauss4, lintegral_withDensity_eq_lintegral_mul _ measurable_gauss4Density
    (g := fun a : Fin 4 → ℝ => g (halfReTr (projToSU2 a)))
    ((hg.comp measurable_halfReTr).comp measurable_projToSU2)]
  -- Step 1: Switch to nested coordinates `(q0, (q1, (q2, q3)))`
  rw [← volume_preserving_fin4ToNested.symm.lintegral_comp_emb
    fin4ToNested.symm.measurableEmbedding]
  -- Define the nested integrand for `q = (a, (b, (c, d)))`
  let F : ℝ × (ℝ × (ℝ × ℝ)) → ℝ≥0∞ := fun p =>
    gauss4Density (fin4ToNested.symm p) * g (halfReTr (projToSU2 (fin4ToNested.symm p)))
  have hF_meas : Measurable F :=
    (measurable_gauss4Density.comp fin4ToNested.symm.measurable).mul
      (((hg.comp measurable_halfReTr).comp measurable_projToSU2).comp fin4ToNested.symm.measurable)
  change ∫⁻ p : ℝ × (ℝ × (ℝ × ℝ)), F p = _
  -- Evaluate `F (a, (b, (c, d)))` explicitly
  have hF_eq : ∀ (a b c d : ℝ),
      0 < c ^ 2 + d ^ 2 →
      F (a, (b, (c, d))) =
        ENNReal.ofReal (Real.exp (-(a ^ 2 + b ^ 2 + (c ^ 2 + d ^ 2))) / Real.pi ^ 2) *
        g (a / Real.sqrt (a ^ 2 + b ^ 2 + (c ^ 2 + d ^ 2))) := by
    intro a b c d hcd
    have hq_eq : fin4ToNested.symm (a, (b, (c, d))) = ![a, b, c, d] := by
      funext i; fin_cases i <;> rfl
    have hnorm : sqNorm4 (![a, b, c, d] : Fin 4 → ℝ) = a ^ 2 + b ^ 2 + (c ^ 2 + d ^ 2) := by
      unfold sqNorm4; simp; ring
    have hpos : 0 < a ^ 2 + b ^ 2 + (c ^ 2 + d ^ 2) := by
      linarith [sq_nonneg a, sq_nonneg b]
    have hne : a ^ 2 + b ^ 2 + (c ^ 2 + d ^ 2) ≠ 0 := hpos.ne'
    simp only [F, hq_eq, gauss4Density, hnorm, halfReTr_eq_coord0, projToSU2,
      Homeomorph.apply_symm_apply, projToS3, hne, ↓reduceDIte, Matrix.cons_val_zero]
  -- Split `∫⁻ (a, (b, (c, d)))` using Tonelli (`lintegral_prod`)
  rw [Measure.volume_eq_prod, lintegral_prod _ hF_meas.aemeasurable]
  have hsplit_inner : ∀ a : ℝ,
      ∫⁻ p : ℝ × (ℝ × ℝ), F (a, p) = ∫⁻ b : ℝ, ∫⁻ q : ℝ × ℝ, F (a, (b, q)) := fun a => by
    rw [Measure.volume_eq_prod, lintegral_prod (f := fun p : ℝ × (ℝ × ℝ) => F (a, p))
      (hF_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable]
  simp_rw [hsplit_inner]
  -- Step 2: Apply 2D polar coordinates to `(c, d)` for each fixed `(a, b)`
  have hstep1 : ∀ a b : ℝ,
      ∫⁻ p : ℝ × ℝ, F (a, (b, p)) =
        ∫⁻ ρ : ℝ in Ioi (0 : ℝ),
          ENNReal.ofReal ((2 / Real.pi) * ρ * Real.exp (-(a ^ 2 + b ^ 2 + ρ ^ 2))) *
          g (a / Real.sqrt (a ^ 2 + b ^ 2 + ρ ^ 2)) := by
    intro a b
    rw [← lintegral_comp_polarCoord_symm (fun p => F (a, (b, p)))]
    have hcongr : ∀ p ∈ polarCoord.target,
        ENNReal.ofReal p.1 • F (a, (b, polarCoord.symm p)) =
          ENNReal.ofReal (p.1 * (Real.exp (-(a ^ 2 + b ^ 2 + p.1 ^ 2)) / Real.pi ^ 2)) *
          g (a / Real.sqrt (a ^ 2 + b ^ 2 + p.1 ^ 2)) := by
      rintro ⟨ρ, φ⟩ ⟨hρ, _⟩
      have hρ0 : 0 < ρ := hρ
      have hsq : (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2 = ρ ^ 2 := by
        have := Real.cos_sq_add_sin_sq φ
        nlinarith
      have hcd : 0 < (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2 := by
        rw [hsq]; positivity
      change ENNReal.ofReal ρ * F (a, (b, (ρ * Real.cos φ, ρ * Real.sin φ))) = _
      rw [hF_eq a b (ρ * Real.cos φ) (ρ * Real.sin φ) hcd, hsq, ← mul_assoc,
        ← ENNReal.ofReal_mul hρ0.le]
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr]
    change ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, _ = _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hmeas1 : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (p.1 * (Real.exp (-(a ^ 2 + b ^ 2 + p.1 ^ 2)) / Real.pi ^ 2)) *
        g (a / Real.sqrt (a ^ 2 + b ^ 2 + p.1 ^ 2))) := by
      have hm1 : Measurable (fun r : ℝ =>
          ENNReal.ofReal (r * (Real.exp (-(a ^ 2 + b ^ 2 + r ^ 2)) / Real.pi ^ 2))) := by fun_prop
      have hm2 : Measurable (fun r : ℝ => g (a / Real.sqrt (a ^ 2 + b ^ 2 + r ^ 2))) :=
        hg.comp (measurable_const.div (Real.continuous_sqrt.measurable.comp
          (measurable_const.add (measurable_id.pow_const 2))))
      exact (hm1.comp measurable_fst).mul (hm2.comp measurable_fst)
    rw [lintegral_prod _ hmeas1.aemeasurable]
    simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
    have h2pi : Real.pi - -Real.pi = 2 * Real.pi := by ring
    simp_rw [h2pi]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun ρ hρ => ?_)
    have hρ0 : 0 < ρ := hρ
    rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  simp_rw [hstep1]
  -- Step 3: For each fixed `a`, apply 2D polar coordinates to `(b, ρ)` restricted to `ρ > 0`
  have hstep2 : ∀ a : ℝ,
      ∫⁻ b : ℝ, ∫⁻ ρ : ℝ in Ioi (0 : ℝ),
          ENNReal.ofReal ((2 / Real.pi) * ρ * Real.exp (-(a ^ 2 + b ^ 2 + ρ ^ 2))) *
          g (a / Real.sqrt (a ^ 2 + b ^ 2 + ρ ^ 2)) =
        ∫⁻ r : ℝ in Ioi (0 : ℝ),
          ENNReal.ofReal ((4 / Real.pi) * r ^ 2 * Real.exp (-(a ^ 2 + r ^ 2))) *
          g (a / Real.sqrt (a ^ 2 + r ^ 2)) := by
    intro a
    let G : ℝ × ℝ → ℝ≥0∞ := fun p =>
      (Ioi (0 : ℝ)).indicator (fun ρ =>
        ENNReal.ofReal ((2 / Real.pi) * ρ * Real.exp (-(a ^ 2 + p.1 ^ 2 + ρ ^ 2))) *
        g (a / Real.sqrt (a ^ 2 + p.1 ^ 2 + ρ ^ 2))) p.2
    have hG_meas : Measurable G := by
      have hm : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal ((2 / Real.pi) * p.2 * Real.exp (-(a ^ 2 + p.1 ^ 2 + p.2 ^ 2))) *
          g (a / Real.sqrt (a ^ 2 + p.1 ^ 2 + p.2 ^ 2))) := by
        have hm1 : Measurable (fun p : ℝ × ℝ =>
            ENNReal.ofReal ((2 / Real.pi) * p.2 * Real.exp (-(a ^ 2 + p.1 ^ 2 + p.2 ^ 2)))) := by
          fun_prop
        have hm2 : Measurable (fun p : ℝ × ℝ =>
            g (a / Real.sqrt (a ^ 2 + p.1 ^ 2 + p.2 ^ 2))) :=
          hg.comp (measurable_const.div (Real.continuous_sqrt.measurable.comp
            ((measurable_const.add (measurable_fst.pow_const 2)).add (measurable_snd.pow_const 2))))
        exact hm1.mul hm2
      have hset : MeasurableSet { p : ℝ × ℝ | p.2 ∈ Ioi (0 : ℝ) } :=
        measurableSet_Ioi.preimage measurable_snd
      have hG_eq : G = Set.indicator { p : ℝ × ℝ | p.2 ∈ Ioi (0 : ℝ) } (fun p =>
          ENNReal.ofReal ((2 / Real.pi) * p.2 * Real.exp (-(a ^ 2 + p.1 ^ 2 + p.2 ^ 2))) *
          g (a / Real.sqrt (a ^ 2 + p.1 ^ 2 + p.2 ^ 2))) := by
        funext p; by_cases h : p.2 ∈ Ioi (0 : ℝ) <;> simp [G, Set.indicator]
      rw [hG_eq]
      exact hm.indicator hset
    have hprod_eq :
        ∫⁻ b : ℝ, ∫⁻ ρ : ℝ in Ioi (0 : ℝ),
            ENNReal.ofReal ((2 / Real.pi) * ρ * Real.exp (-(a ^ 2 + b ^ 2 + ρ ^ 2))) *
            g (a / Real.sqrt (a ^ 2 + b ^ 2 + ρ ^ 2)) =
          ∫⁻ p : ℝ × ℝ, G p := by
      rw [Measure.volume_eq_prod, lintegral_prod _ hG_meas.aemeasurable]
      refine lintegral_congr (fun b => ?_)
      rw [← lintegral_indicator measurableSet_Ioi]
    rw [hprod_eq, ← lintegral_comp_polarCoord_symm G]
    change ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, _ = _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hmeas_pol : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal p.1 • G (polarCoord.symm p)) :=
      (ENNReal.measurable_ofReal.comp measurable_fst).mul
        (hG_meas.comp continuous_polarCoord_symm.measurable)
    rw [lintegral_prod _ hmeas_pol.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
    have hr0 : 0 < r := hr
    have hinner : ∀ α ∈ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r • G (polarCoord.symm (r, α)) =
          (Ioo (0 : ℝ) Real.pi).indicator (fun α =>
            ENNReal.ofReal ((2 / Real.pi) * r ^ 2 * Real.exp (-(a ^ 2 + r ^ 2))) *
            g (a / Real.sqrt (a ^ 2 + r ^ 2)) * ENNReal.ofReal (Real.sin α)) α := by
      intro α hα
      have hsq : (r * Real.cos α) ^ 2 + (r * Real.sin α) ^ 2 = r ^ 2 := by
        have := Real.cos_sq_add_sin_sq α
        nlinarith
      change ENNReal.ofReal r * G (r * Real.cos α, r * Real.sin α) = _
      by_cases hαpos : α ∈ Ioo (0 : ℝ) Real.pi
      · have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hαpos.1 hαpos.2
        have hpos : r * Real.sin α ∈ Ioi (0 : ℝ) := mul_pos hr0 hsin
        simp only [G, Set.indicator_of_mem hpos, Set.indicator_of_mem hαpos,
          add_assoc, hsq]
        rw [← mul_assoc, mul_right_comm _ (g _), ← ENNReal.ofReal_mul hr0.le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring
      · have hnot : r * Real.sin α ∉ Ioi (0 : ℝ) := by
          simp only [mem_Ioi, not_lt]
          have hsin_le : Real.sin α ≤ 0 := by
            have hle : α ≤ 0 := by
              by_contra hgt
              exact hαpos ⟨lt_of_not_ge hgt, hα.2⟩
            have hge : -Real.pi ≤ α := hα.1.le
            have hsin_neg : 0 ≤ Real.sin (-α) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
            rw [Real.sin_neg] at hsin_neg
            linarith
          exact mul_nonpos_of_nonneg_of_nonpos hr0.le hsin_le
        simp only [G, Set.indicator_of_notMem hnot, Set.indicator_of_notMem hαpos, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
    have hsub : Ioo (0 : ℝ) Real.pi ⊆ Ioo (-Real.pi) Real.pi :=
      fun x hx => ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
    rw [lintegral_const_mul _ (f := fun α : ℝ => ENNReal.ofReal (Real.sin α))
      (ENNReal.measurable_ofReal.comp Real.continuous_sin.measurable)]
    rw [lintegral_sin_Ioo_zero_pi, mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; ring
  simp_rw [hstep2]
  -- Step 4: Apply 2D polar coordinates to `(a, r)` restricted to `r > 0`
  let H : ℝ × ℝ → ℝ≥0∞ := fun p =>
    (Ioi (0 : ℝ)).indicator (fun r =>
      ENNReal.ofReal ((4 / Real.pi) * r ^ 2 * Real.exp (-(p.1 ^ 2 + r ^ 2))) *
      g (p.1 / Real.sqrt (p.1 ^ 2 + r ^ 2))) p.2
  have hH_meas : Measurable H := by
    have hm : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal ((4 / Real.pi) * p.2 ^ 2 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2))) *
        g (p.1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) := by
      have hm1 : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal ((4 / Real.pi) * p.2 ^ 2 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)))) := by
        fun_prop
      have hm2 : Measurable (fun p : ℝ × ℝ => g (p.1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) :=
        hg.comp (measurable_fst.div (Real.continuous_sqrt.measurable.comp
          ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))))
      exact hm1.mul hm2
    have hset : MeasurableSet { p : ℝ × ℝ | p.2 ∈ Ioi (0 : ℝ) } :=
      measurableSet_Ioi.preimage measurable_snd
    have hH_eq : H = Set.indicator { p : ℝ × ℝ | p.2 ∈ Ioi (0 : ℝ) } (fun p =>
        ENNReal.ofReal ((4 / Real.pi) * p.2 ^ 2 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2))) *
        g (p.1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) := by
      funext p; by_cases h : p.2 ∈ Ioi (0 : ℝ) <;> simp [H, Set.indicator]
    rw [hH_eq]
    exact hm.indicator hset
  have hprod_eq2 :
      ∫⁻ a : ℝ, ∫⁻ r : ℝ in Ioi (0 : ℝ),
          ENNReal.ofReal ((4 / Real.pi) * r ^ 2 * Real.exp (-(a ^ 2 + r ^ 2))) *
          g (a / Real.sqrt (a ^ 2 + r ^ 2)) =
        ∫⁻ p : ℝ × ℝ, H p := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hH_meas.aemeasurable]
    refine lintegral_congr (fun a => ?_)
    rw [← lintegral_indicator measurableSet_Ioi]
  rw [hprod_eq2, ← lintegral_comp_polarCoord_symm H]
  change ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, _ = _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeas_pol2 : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 • H (polarCoord.symm p)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (hH_meas.comp continuous_polarCoord_symm.measurable)
  rw [lintegral_prod_symm _ hmeas_pol2.aemeasurable]
  have houter : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
      ∫⁻ R : ℝ in Ioi (0 : ℝ), ENNReal.ofReal R • H (polarCoord.symm (R, θ)) =
        (Ioo (0 : ℝ) Real.pi).indicator (fun θ =>
          ENNReal.ofReal ((2 / Real.pi) * Real.sin θ ^ 2) * g (Real.cos θ)) θ := by
    intro θ hθ
    by_cases hθpos : θ ∈ Ioo (0 : ℝ) Real.pi
    · have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθpos.1 hθpos.2
      rw [Set.indicator_of_mem hθpos]
      have hinner2 : ∀ R ∈ Ioi (0 : ℝ),
          ENNReal.ofReal R • H (polarCoord.symm (R, θ)) =
            (ENNReal.ofReal ((4 / Real.pi) * Real.sin θ ^ 2) * g (Real.cos θ)) *
              ENNReal.ofReal (R ^ 3 * Real.exp (-(R ^ 2))) := by
        intro R hR
        have hR0 : 0 < R := hR
        have hsq : (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2 = R ^ 2 := by
          have := Real.cos_sq_add_sin_sq θ
          nlinarith
        have hsqrt : Real.sqrt (R ^ 2) = R := Real.sqrt_sq hR0.le
        have hdiv : R * Real.cos θ / R = Real.cos θ := mul_div_cancel_left₀ _ hR0.ne'
        have hpos : R * Real.sin θ ∈ Ioi (0 : ℝ) := mul_pos hR0 hsin
        change ENNReal.ofReal R * H (R * Real.cos θ, R * Real.sin θ) = _
        simp only [H, Set.indicator_of_mem hpos, hsq, hsqrt, hdiv]
        rw [← mul_assoc, mul_right_comm _ (g _), ← ENNReal.ofReal_mul hR0.le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hinner2]
      rw [lintegral_const_mul _ (by fun_prop)]
      rw [lintegral_r_cubed_exp_neg_sq, mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
      congr 2; ring
    · rw [Set.indicator_of_notMem hθpos]
      have hsin_le : Real.sin θ ≤ 0 := by
        have hle : θ ≤ 0 := by
          by_contra hgt
          exact hθpos ⟨lt_of_not_ge hgt, hθ.2⟩
        have hge : -Real.pi ≤ θ := hθ.1.le
        have hsin_neg : 0 ≤ Real.sin (-θ) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        rw [Real.sin_neg] at hsin_neg
        linarith
      have hzero : ∀ R ∈ Ioi (0 : ℝ),
          ENNReal.ofReal R • H (polarCoord.symm (R, θ)) = 0 := by
        intro R hR
        have hnot : R * Real.sin θ ∉ Ioi (0 : ℝ) := by
          simp only [mem_Ioi, not_lt]
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hR) hsin_le
        change ENNReal.ofReal R * H (R * Real.cos θ, R * Real.sin θ) = 0
        simp [H, Set.indicator_of_notMem hnot]
      rw [setLIntegral_congr_fun measurableSet_Ioi hzero, lintegral_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioo houter]
  have hsub : Ioo (0 : ℝ) Real.pi ⊆ Ioo (-Real.pi) Real.pi :=
    fun x hx => ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]

/-- Change of variables `x = cos θ` (`θ ∈ (0, π)`) for the Weyl semicircle `lintegral`. -/
lemma lintegral_weyl_cos_eq_semicircle (g : ℝ → ℝ≥0∞) :
    ∫⁻ θ : ℝ in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal ((2 / Real.pi) * Real.sin θ ^ 2) * g (Real.cos θ) =
      ∫⁻ x : ℝ in Icc (-1 : ℝ) 1,
        ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x ^ 2)) * g x := by
  have himg : Real.cos '' Ioo (0 : ℝ) Real.pi = Ioo (-1 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨θ, ⟨h0, hpi⟩, rfl⟩
      have h1 : Real.cos Real.pi < Real.cos θ :=
        Real.strictAntiOn_cos ⟨h0.le, hpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hpi
      have h2 : Real.cos θ < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, hpi.le⟩ h0
      rw [Real.cos_pi] at h1
      rw [Real.cos_zero] at h2
      exact ⟨h1, h2⟩
    · intro ⟨h1, h2⟩
      refine ⟨Real.arccos x, ?_, Real.cos_arccos h1.le h2.le⟩
      exact ⟨Real.arccos_pos.mpr h2, Real.arccos_lt_pi.mpr h1⟩
  have hsub_ae : (Ioo (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume] Icc (-1 : ℝ) 1 := Ioo_ae_eq_Icc
  rw [← setLIntegral_congr hsub_ae, ← himg]
  have hinj : InjOn Real.cos (Ioo (0 : ℝ) Real.pi) :=
    Real.strictAntiOn_cos.injOn.mono Ioo_subset_Icc_self
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, HasDerivWithinAt Real.cos (-Real.sin θ) (Ioo 0 Real.pi) θ :=
    fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
  refine setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hsqrt : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    rw [← Real.sin_sq, Real.sqrt_sq hsin.le]
  rw [abs_neg, abs_of_pos hsin, hsqrt, ← mul_assoc, ← ENNReal.ofReal_mul hsin.le]
  congr 2; ring

/-- **[A2] Exact Weyl Semicircle Pushforward of `su2Haar`:**
    The pushforward of the canonical normalized Haar probability measure `su2Haar` on `SU(2)`
    under `halfReTr : SU2Mat → ℝ` equals `weylSemicircleMeasure` with density
    `(2 / π) √(1 - x²)` on `[-1, 1]`. -/
theorem su2Haar_map_halfReTr :
    Measure.map halfReTr su2Haar = weylSemicircleMeasure := by
  ext s hs
  rw [Measure.map_apply measurable_halfReTr hs, weylSemicircleMeasure, withDensity_apply _ hs]
  have h1 : su2Haar (halfReTr ⁻¹' s) =
      ∫⁻ U : SU2Mat, s.indicator (fun _ => (1 : ℝ≥0∞)) (halfReTr U) ∂su2Haar := by
    rw [← setLIntegral_one, ← lintegral_indicator (measurable_halfReTr hs)]
    refine lintegral_congr (fun U => ?_)
    by_cases hU : halfReTr U ∈ s <;> simp [hU]
  rw [h1, lintegral_su2Haar_comp_halfReTr _ (measurable_const.indicator hs),
    lintegral_weyl_cos_eq_semicircle _]
  rw [Measure.restrict_restrict hs]
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator (hs.inter measurableSet_Icc)]
  refine lintegral_congr (fun x => ?_)
  by_cases h1 : x ∈ Icc (-1 : ℝ) 1 <;> by_cases h2 : x ∈ s <;> simp [h1, h2]

instance isProbabilityMeasure_weylSemicircleMeasure :
    IsProbabilityMeasure weylSemicircleMeasure := by
  rw [← su2Haar_map_halfReTr]
  exact Measure.isProbabilityMeasure_map measurable_halfReTr.aemeasurable

/-- Exact Weyl semicircle Bochner integral for any bounded measurable observable `f : ℝ → ℝ`. -/
theorem su2Haar_integral_comp_halfReTr_of_bounded {f : ℝ → ℝ}
    (hf : Measurable f) (_hbd : ∃ C, ∀ x ∈ Icc (-1 : ℝ) 1, ‖f x‖ ≤ C) :
    ∫ U : SU2Mat, f (halfReTr U) ∂su2Haar =
      (2 / Real.pi) * ∫ x in (-1 : ℝ)..1, f x * Real.sqrt (1 - x ^ 2) := by
  have hfm : AEStronglyMeasurable f (Measure.map halfReTr su2Haar) :=
    hf.aestronglyMeasurable
  rw [← integral_map (φ := halfReTr) (f := f) measurable_halfReTr.aemeasurable hfm,
    su2Haar_map_halfReTr]
  unfold weylSemicircleMeasure
  have hdens_meas : Measurable (fun x : ℝ => ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x ^ 2))) := by
    fun_prop
  have hdens_nn : ∀ x, 0 ≤ (2 / Real.pi) * Real.sqrt (1 - x ^ 2) := fun x => by positivity
  rw [integral_withDensity_eq_integral_toReal_smul hdens_meas
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (hdens_nn _), smul_eq_mul]
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  ring

/-- Exact Weyl semicircle Bochner integral for any continuous observable `f : ℝ → ℝ`. -/
theorem su2Haar_integral_comp_halfReTr {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ U : SU2Mat, f (halfReTr U) ∂su2Haar =
      (2 / Real.pi) * ∫ x in (-1 : ℝ)..1, f x * Real.sqrt (1 - x ^ 2) :=
  su2Haar_integral_comp_halfReTr_of_bounded hf.measurable
    (isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn)

/-- Exact Weyl semicircle Bochner integral equals `su2WeylAvg (f ∘ cos)`. -/
theorem su2Haar_integral_comp_halfReTr_eq_weylAvg {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ U : SU2Mat, f (halfReTr U) ∂su2Haar = su2WeylAvg (fun θ => f (Real.cos θ)) := by
  rw [su2Haar_integral_comp_halfReTr hf,
    MathIR.YM.SU2PhysicalWilson.su2WeylAvg_comp_cos_eq_semicircle f hf]

/-- Exact evaluation of the `n`-th half-trace moment on `su2Haar`. -/
theorem su2Haar_integral_halfReTr_pow (n : ℕ) :
    ∫ U : SU2Mat, (halfReTr U) ^ n ∂su2Haar = (2 / Real.pi) * s3Moment 0 n :=
  MathIR.YM.SU2HaarWeylPushforward.su2Haar_integral_halfReTr_pow n

/-- **Catalan Polynomial Functional Equality for Arbitrary `P : Polynomial ℝ`:**
    Integrating `P.eval (halfReTr U)` against continuous Haar measure `su2Haar` equals
    the exact semicircle integral `(2 / π) ∫_{-1}^1 P(x) √(1 - x²) dx` and expands into
    exact `s3Moment 0 k` coefficients. -/
theorem su2Haar_integral_poly_halfReTr (P : Polynomial ℝ) :
    ∫ U : SU2Mat, P.eval (halfReTr U) ∂su2Haar =
      (2 / Real.pi) * ∫ x in (-1 : ℝ)..1, P.eval x * Real.sqrt (1 - x ^ 2) :=
  su2Haar_integral_comp_halfReTr P.continuous

/-- Odd half-trace moments vanish identically: `s3Moment 0 (2 * m + 1) = 0`. -/
theorem s3Moment_zero_odd (m : ℕ) : s3Moment 0 (2 * m + 1) = 0 := by
  unfold s3Moment s3Weight
  simp only [zero_mul, Real.exp_zero, one_mul]
  have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (f := fun x : ℝ => x ^ (2 * m + 1) * Real.sqrt (1 - x ^ 2))
  have hodd : ∀ x : ℝ, (-x) ^ (2 * m + 1) * Real.sqrt (1 - (-x) ^ 2) =
      -(x ^ (2 * m + 1) * Real.sqrt (1 - x ^ 2)) := by
    intro x
    rw [(Odd.neg_pow ⟨m, rfl⟩ x), neg_sq, neg_mul]
  simp_rw [hodd, neg_neg] at hcomp
  rw [intervalIntegral.integral_neg] at hcomp
  linarith

/-- Even semicircle moments obey `(2 / π) * s3Moment 0 (2 * m) = C_m / 4^m` (Catalan numbers). -/
theorem weyl_even_moment_eq_catalan (m : ℕ) :
    (2 / Real.pi) * s3Moment 0 (2 * m) = (catalan m : ℝ) / (4 : ℝ) ^ m := by
  induction m with
  | zero =>
    have h1 := su2Haar_integral_halfReTr_pow 0
    simp only [pow_zero, integral_const, probReal_univ, one_smul] at h1
    rw [← h1]
    simp [catalan_zero]
  | succ m ih =>
    have hrec := s3Moment_sd_recurrence 0 (2 * m + 1) (by omega)
    simp only [zero_mul, zero_add] at hrec
    have hidx1 : 2 * m + 1 - 1 = 2 * m := by omega
    have hidx2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rw [hidx1, hidx2] at hrec
    have hcat_nat : (m + 2) * catalan (m + 1) = 2 * (2 * m + 1) * catalan m := by
      have h1 : (m + 1) * catalan m = Nat.centralBinom m := by
        rw [catalan_eq_centralBinom_div]
        exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom m)
      have h2 : (m + 2) * catalan (m + 1) = Nat.centralBinom (m + 1) := by
        rw [catalan_eq_centralBinom_div]
        exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom (m + 1))
      have hcb : (m + 1) * Nat.centralBinom (m + 1) = 2 * (2 * m + 1) * Nat.centralBinom m :=
        Nat.succ_mul_centralBinom_succ m
      have hmul : (m + 1) * ((m + 2) * catalan (m + 1)) =
          (m + 1) * (2 * (2 * m + 1) * catalan m) := by
        calc
          (m + 1) * ((m + 2) * catalan (m + 1))
            = (m + 1) * Nat.centralBinom (m + 1) := by rw [h2]
          _ = 2 * (2 * m + 1) * Nat.centralBinom m := hcb
          _ = 2 * (2 * m + 1) * ((m + 1) * catalan m) := by rw [h1]
          _ = (m + 1) * (2 * (2 * m + 1) * catalan m) := by ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) hmul
    have hcat : ((m + 2 : ℕ) : ℝ) * (catalan (m + 1) : ℝ) =
        2 * (2 * (m : ℝ) + 1) * (catalan m : ℝ) := by
      exact_mod_cast hcat_nat
    have hrec_eq : ((2 * m + 1 + 3 : ℕ) : ℝ) * s3Moment 0 (2 * (m + 1)) =
        ((2 * m + 1 : ℕ) : ℝ) * s3Moment 0 (2 * m) := by linarith
    have hrec_cast :
        (2 * (m : ℝ) + 4) * ((2 / Real.pi) * s3Moment 0 (2 * (m + 1))) =
          (2 * (m : ℝ) + 1) * ((2 / Real.pi) * s3Moment 0 (2 * m)) := by
      have h1 : ((2 * m + 1 + 3 : ℕ) : ℝ) = 2 * (m : ℝ) + 4 := by push_cast; ring
      have h2 : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
      rw [h1, h2] at hrec_eq
      have hscaled := congrArg (fun t : ℝ => (2 / Real.pi) * t) hrec_eq
      linarith
    rw [ih] at hrec_cast
    have hpow : (4 : ℝ) ^ (m + 1) = 4 * (4 : ℝ) ^ m := by ring
    rw [hpow]
    have hden : (2 * (m : ℝ) + 4) ≠ 0 := by positivity
    have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    push_cast at hcat
    have hstep : (2 * (m : ℝ) + 4) * ((2 / Real.pi) * s3Moment 0 (2 * (m + 1))) =
        (2 * (m : ℝ) + 4) * ((catalan (m + 1) : ℝ) / (4 * (4 : ℝ) ^ m)) := by
      rw [hrec_cast]
      field_simp [h4m]
      nlinarith
    exact mul_left_cancel₀ hden hstep

/-- **Arbitrary-Polynomial Exact Catalan Expansion on `su2Haar`:**
    For every `P : Polynomial ℝ`, `∫ U, P.eval (halfReTr U) ∂su2Haar` equals the finite sum
    over `k ∈ P.support` of `P.coeff k * ((2 / π) * s3Moment 0 k)`. -/
theorem su2Haar_integral_poly_eq_catalan_sum (P : Polynomial ℝ) :
    ∫ U : SU2Mat, P.eval (halfReTr U) ∂su2Haar =
      ∑ k ∈ P.support, P.coeff k * ((2 / Real.pi) * s3Moment 0 k) := by
  have heval : (fun U : SU2Mat => P.eval (halfReTr U)) =
      fun U => ∑ k ∈ P.support, P.coeff k * (halfReTr U) ^ k := by
    funext U
    rw [Polynomial.eval_eq_sum]
    rfl
  rw [heval, integral_finsetSum]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [integral_const_mul, su2Haar_integral_halfReTr_pow k]
  · intro k _
    exact (continuous_const.mul (continuous_halfReTr.pow k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

-- ============================================================================
-- Section 2: Verified `MulEquiv` & `MeasurableEquiv` Adapters to Downstream `SU(2)`
-- ============================================================================

/-- Explicit `MulEquiv` between canonical `SU2Mat` and `PhysicalSU2WilsonMeasure.SU2`.
    Note: Cayley–Klein coordinates `(Re U₀₀, Im U₀₀, Re U₀₁, Im U₀₁)` satisfy
    `U · V ↔ q(U) * q(V)` with `i = (0,1,0,0), j = (0,0,1,0), k = (0,0,0,1)`?
    Let's verify the sign: `quatLeftMat` in `SU2HaarWeylPushforwardBridge` has:
    `p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3`
    `p 1 * q 0 + p 0 * q 1 - p 3 * q 2 + p 2 * q 3`
    `p 2 * q 0 + p 3 * q 1 + p 0 * q 2 - p 1 * q 3`
    `p 3 * q 0 - p 2 * q 1 + p 1 * q 2 + p 0 * q 3`
    Compare with Hamilton `(p0, p1, p2, p3) * (q0, q1, q2, q3)`:
    `q1`: `p0 q1 + p1 q0 + p2 q3 - p3 q2` (EXACT MATCH!)
    `q2`: `p0 q2 - p1 q3 + p2 q0 + p3 q1` (EXACT MATCH!)
    `q3`: `p0 q3 + p1 q2 - p2 q1 + p3 q0` (EXACT MATCH!)
    So `su2ToS3` is an EXACT group isomorphism (not even conjugated)! -/
def su2MatToPhysicalSU2 (U : SU2Mat) : MathIR.YM.PhysicalSU2WilsonMeasure.SU2 where
  q0 := (su2ToS3 U).1 0
  q1 := (su2ToS3 U).1 1
  q2 := (su2ToS3 U).1 2
  q3 := (su2ToS3 U).1 3
  norm_sq_eq_one := (su2ToS3 U).2

def physicalSU2ToSU2Mat (q : MathIR.YM.PhysicalSU2WilsonMeasure.SU2) : SU2Mat :=
  s3ToSU2 ⟨![q.q0, q.q1, q.q2, q.q3], q.norm_sq_eq_one⟩

/-- Verified `MulEquiv` `SU2Mat ≃* PhysicalSU2WilsonMeasure.SU2`. -/
def su2MatMulEquivPhysicalSU2 : SU2Mat ≃* MathIR.YM.PhysicalSU2WilsonMeasure.SU2 where
  toFun := su2MatToPhysicalSU2
  invFun := physicalSU2ToSU2Mat
  left_inv U := by
    apply su2ToS3Homeomorph.injective
    apply Subtype.ext
    funext i
    change (su2ToS3 (s3ToSU2 _)).1 i = (su2ToS3 U).1 i
    fin_cases i <;> simp [su2MatToPhysicalSU2, su2ToS3, s3ToSU2]
  right_inv q := by
    ext <;> simp [su2MatToPhysicalSU2, physicalSU2ToSU2Mat, su2ToS3, s3ToSU2]
  map_mul' U V := by
    have hmul := su2ToS3_mul_left U V
    ext
    · have h := congrFun hmul 0
      change (su2ToS3 (U * V)).1 0 =
        (su2ToS3 U).1 0 * (su2ToS3 V).1 0 - (su2ToS3 U).1 1 * (su2ToS3 V).1 1 -
        (su2ToS3 U).1 2 * (su2ToS3 V).1 2 - (su2ToS3 U).1 3 * (su2ToS3 V).1 3
      simp only [quatLeftMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val] at h
      linarith
    · have h := congrFun hmul 1
      change (su2ToS3 (U * V)).1 1 =
        (su2ToS3 U).1 0 * (su2ToS3 V).1 1 + (su2ToS3 U).1 1 * (su2ToS3 V).1 0 +
        (su2ToS3 U).1 2 * (su2ToS3 V).1 3 - (su2ToS3 U).1 3 * (su2ToS3 V).1 2
      simp only [quatLeftMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val] at h
      linarith
    · have h := congrFun hmul 2
      change (su2ToS3 (U * V)).1 2 =
        (su2ToS3 U).1 0 * (su2ToS3 V).1 2 - (su2ToS3 U).1 1 * (su2ToS3 V).1 3 +
        (su2ToS3 U).1 2 * (su2ToS3 V).1 0 + (su2ToS3 U).1 3 * (su2ToS3 V).1 1
      simp only [quatLeftMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val] at h
      linarith
    · have h := congrFun hmul 3
      change (su2ToS3 (U * V)).1 3 =
        (su2ToS3 U).1 0 * (su2ToS3 V).1 3 + (su2ToS3 U).1 1 * (su2ToS3 V).1 2 -
        (su2ToS3 U).1 2 * (su2ToS3 V).1 1 + (su2ToS3 U).1 3 * (su2ToS3 V).1 0
      simp only [quatLeftMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val] at h
      linarith

/-- Verified homeomorphism `SU2Mat ≃ₜ PhysicalSU2WilsonMeasure.SU2`. -/
noncomputable def su2MatHomeomorphPhysicalSU2 :
    SU2Mat ≃ₜ MathIR.YM.PhysicalSU2WilsonMeasure.SU2 where
  toEquiv := su2MatMulEquivPhysicalSU2.toEquiv
  continuous_toFun := by
    rw [continuous_induced_rng]
    have hc : ∀ i : Fin 4, Continuous (fun U : SU2Mat => (su2ToS3Homeomorph U).1 i) :=
      fun i => ((continuous_apply i).comp continuous_subtype_val).comp su2ToS3Homeomorph.continuous
    exact (hc 0).prodMk ((hc 1).prodMk ((hc 2).prodMk (hc 3)))
  continuous_invFun := by
    have hto : Continuous MathIR.YM.PhysicalSU2WilsonMeasure.SU2.toProd := continuous_induced_dom
    have h0 : Continuous (fun q : MathIR.YM.PhysicalSU2WilsonMeasure.SU2 => q.q0) :=
      continuous_fst.comp hto
    have h1 : Continuous (fun q : MathIR.YM.PhysicalSU2WilsonMeasure.SU2 => q.q1) :=
      continuous_fst.comp (continuous_snd.comp hto)
    have h2 : Continuous (fun q : MathIR.YM.PhysicalSU2WilsonMeasure.SU2 => q.q2) :=
      continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hto))
    have h3 : Continuous (fun q : MathIR.YM.PhysicalSU2WilsonMeasure.SU2 => q.q3) :=
      continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hto))
    have hs3 : Continuous (fun q : MathIR.YM.PhysicalSU2WilsonMeasure.SU2 =>
        (⟨![q.q0, q.q1, q.q2, q.q3], q.norm_sq_eq_one⟩ : S3)) := by
      apply Continuous.subtype_mk
      rw [continuous_pi_iff]
      intro i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    exact su2ToS3Homeomorph.symm.continuous.comp hs3

/-- Verified `MeasurableEquiv` `SU2Mat ≃ᵐ PhysicalSU2WilsonMeasure.SU2`. -/
noncomputable def su2MatMeasurableEquivPhysicalSU2 :
    SU2Mat ≃ᵐ MathIR.YM.PhysicalSU2WilsonMeasure.SU2 :=
  su2MatHomeomorphPhysicalSU2.toMeasurableEquiv

/-- Explicit map `SU2Mat → SU2PhysicalWilson.SU2` (unit `Quaternion ℝ`). -/
def su2MatToQuatSU2 (U : SU2Mat) : MathIR.YM.SU2PhysicalWilson.SU2 where
  val := ⟨(su2ToS3 U).1 0, (su2ToS3 U).1 1, (su2ToS3 U).1 2, (su2ToS3 U).1 3⟩
  normSq_eq_one := by
    rw [Quaternion.normSq_def']
    have h := (su2ToS3 U).2
    unfold sqNorm4 at h
    linarith

def quatSU2ToSU2Mat (q : MathIR.YM.SU2PhysicalWilson.SU2) : SU2Mat :=
  s3ToSU2 ⟨![q.val.re, q.val.imI, q.val.imJ, q.val.imK], by
    have h := q.normSq_eq_one
    rw [Quaternion.normSq_def'] at h
    unfold sqNorm4
    simpa [sq] using h⟩

/-- Verified `MulEquiv` `SU2Mat ≃* SU2PhysicalWilson.SU2` (unit `Quaternion ℝ`). -/
def su2MatMulEquivQuatSU2 : SU2Mat ≃* MathIR.YM.SU2PhysicalWilson.SU2 where
  toFun := su2MatToQuatSU2
  invFun := quatSU2ToSU2Mat
  left_inv U := by
    apply su2ToS3Homeomorph.injective
    apply Subtype.ext
    funext i
    change (su2ToS3 (s3ToSU2 _)).1 i = (su2ToS3 U).1 i
    fin_cases i <;> simp [su2MatToQuatSU2, su2ToS3, s3ToSU2]
  right_inv q := by
    apply MathIR.YM.SU2PhysicalWilson.SU2.ext
    ext <;> simp [su2MatToQuatSU2, quatSU2ToSU2Mat, su2ToS3, s3ToSU2]
  map_mul' U V := by
    have hmul := su2ToS3_mul_left U V
    apply MathIR.YM.SU2PhysicalWilson.SU2.ext
    ext
    · have h := congrFun hmul 0
      simp only [MathIR.YM.SU2PhysicalWilson.SU2.val_mul, su2MatToQuatSU2]
      erw [QuaternionAlgebra.re_mul]
      simp only [quatLeftMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val] at h
      linarith
    · have h := congrFun hmul 1
      simp only [MathIR.YM.SU2PhysicalWilson.SU2.val_mul, su2MatToQuatSU2]
      erw [QuaternionAlgebra.imI_mul]
      simp only [quatLeftMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val] at h
      linarith
    · have h := congrFun hmul 2
      simp only [MathIR.YM.SU2PhysicalWilson.SU2.val_mul, su2MatToQuatSU2]
      erw [QuaternionAlgebra.imJ_mul]
      simp only [quatLeftMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val] at h
      linarith
    · have h := congrFun hmul 3
      simp only [MathIR.YM.SU2PhysicalWilson.SU2.val_mul, su2MatToQuatSU2]
      erw [QuaternionAlgebra.imK_mul]
      simp only [quatLeftMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val] at h
      linarith

/-- Verified homeomorphism `SU2Mat ≃ₜ SU2PhysicalWilson.SU2`. -/
noncomputable def su2MatHomeomorphQuatSU2 :
    SU2Mat ≃ₜ MathIR.YM.SU2PhysicalWilson.SU2 where
  toEquiv := su2MatMulEquivQuatSU2.toEquiv
  continuous_toFun := by
    rw [continuous_induced_rng]
    have hc : ∀ i : Fin 4, Continuous (fun U : SU2Mat => (su2ToS3Homeomorph U).1 i) :=
      fun i => ((continuous_apply i).comp continuous_subtype_val).comp su2ToS3Homeomorph.continuous
    let q0 : Quaternion ℝ := ⟨1, 0, 0, 0⟩
    let q1 : Quaternion ℝ := ⟨0, 1, 0, 0⟩
    let q2 : Quaternion ℝ := ⟨0, 0, 1, 0⟩
    let q3 : Quaternion ℝ := ⟨0, 0, 0, 1⟩
    have hbasis : Continuous (fun U : SU2Mat =>
        (su2ToS3Homeomorph U).1 0 • q0 +
        (su2ToS3Homeomorph U).1 1 • q1 +
        (su2ToS3Homeomorph U).1 2 • q2 +
        (su2ToS3Homeomorph U).1 3 • q3) := by
      exact ((((hc 0).smul continuous_const).add ((hc 1).smul continuous_const)).add
        ((hc 2).smul continuous_const)).add ((hc 3).smul continuous_const)
    refine hbasis.congr (fun U => ?_)
    ext <;> simp [q0, q1, q2, q3, su2MatMulEquivQuatSU2, su2MatToQuatSU2, su2ToS3Homeomorph]
  continuous_invFun := by
    have hval : Continuous (fun q : MathIR.YM.SU2PhysicalWilson.SU2 => q.val) :=
      continuous_induced_dom
    have h0 : Continuous (fun q : MathIR.YM.SU2PhysicalWilson.SU2 => q.val.re) :=
      Quaternion.continuous_re.comp hval
    have h1 : Continuous (fun q : MathIR.YM.SU2PhysicalWilson.SU2 => q.val.imI) :=
      Quaternion.continuous_imI.comp hval
    have h2 : Continuous (fun q : MathIR.YM.SU2PhysicalWilson.SU2 => q.val.imJ) :=
      Quaternion.continuous_imJ.comp hval
    have h3 : Continuous (fun q : MathIR.YM.SU2PhysicalWilson.SU2 => q.val.imK) :=
      Quaternion.continuous_imK.comp hval
    have hs3 : Continuous (fun q : MathIR.YM.SU2PhysicalWilson.SU2 =>
        (⟨![q.val.re, q.val.imI, q.val.imJ, q.val.imK], by
          have h := q.normSq_eq_one; rw [Quaternion.normSq_def'] at h
          unfold sqNorm4; simpa [sq] using h⟩ : S3)) := by
      apply Continuous.subtype_mk
      rw [continuous_pi_iff]
      intro i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    exact su2ToS3Homeomorph.symm.continuous.comp hs3

/-- Verified `MeasurableEquiv` `SU2Mat ≃ᵐ SU2PhysicalWilson.SU2`. -/
noncomputable def su2MatMeasurableEquivQuatSU2 :
    SU2Mat ≃ᵐ MathIR.YM.SU2PhysicalWilson.SU2 :=
  su2MatHomeomorphQuatSU2.toMeasurableEquiv

/-- The pushforward of `su2Haar` along `su2MatHomeomorphQuatSU2` equals
    `SU2PhysicalWilson.canonicalHaarSU2` (by uniqueness of normalized left Haar measure). -/
theorem su2Haar_map_toQuatSU2_eq_canonicalHaarSU2 :
    Measure.map su2MatHomeomorphQuatSU2 su2Haar =
      MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2 := by
  have hm_back : Measurable su2MatHomeomorphQuatSU2.symm :=
    su2MatHomeomorphQuatSU2.symm.continuous.measurable
  have hm_fwd : Measurable su2MatHomeomorphQuatSU2 :=
    su2MatHomeomorphQuatSU2.continuous.measurable
  let μ : Measure SU2Mat := Measure.map su2MatHomeomorphQuatSU2.symm
    MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hm_back.aemeasurable
  haveI : μ.IsMulLeftInvariant := by
    constructor
    intro g
    have hcomm : (fun q => g * su2MatHomeomorphQuatSU2.symm q) =
        fun q => su2MatHomeomorphQuatSU2.symm (su2MatMulEquivQuatSU2 g * q) := by
      funext q
      have h1 : su2MatMulEquivQuatSU2.symm (su2MatMulEquivQuatSU2 g * q) =
          su2MatMulEquivQuatSU2.symm (su2MatMulEquivQuatSU2 g) * su2MatMulEquivQuatSU2.symm q :=
        su2MatMulEquivQuatSU2.symm.map_mul _ _
      rw [su2MatMulEquivQuatSU2.symm_apply_apply] at h1
      exact h1.symm
    change Measure.map (g * ·) (Measure.map su2MatHomeomorphQuatSU2.symm
      MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2) = _
    rw [Measure.map_map (continuous_const_mul g).measurable hm_back]
    change Measure.map (fun q => g * su2MatHomeomorphQuatSU2.symm q) _ = _
    rw [hcomm]
    have hcomp : (fun q => su2MatHomeomorphQuatSU2.symm (su2MatMulEquivQuatSU2 g * q)) =
        (su2MatHomeomorphQuatSU2.symm ∘ (su2MatMulEquivQuatSU2 g * ·)) := rfl
    rw [hcomp, ← Measure.map_map hm_back (continuous_const_mul (su2MatMulEquivQuatSU2 g)).measurable]
    rw [Measure.IsMulLeftInvariant.map_mul_left_eq_self]
  have heq : μ = su2Haar := su2Haar_unique μ
  calc
    Measure.map su2MatHomeomorphQuatSU2 su2Haar
      = Measure.map su2MatHomeomorphQuatSU2 μ := by rw [heq]
    _ = Measure.map (su2MatHomeomorphQuatSU2 ∘ su2MatHomeomorphQuatSU2.symm)
          MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2 := by
            rw [Measure.map_map hm_fwd hm_back]
    _ = MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2 := by
          have hid : (su2MatHomeomorphQuatSU2 ∘ su2MatHomeomorphQuatSU2.symm) = id := by
            funext q; exact su2MatHomeomorphQuatSU2.apply_symm_apply q
          rw [hid, Measure.map_id]

/-- **Discharges `SU2PhysicalWilson.HasWeylSemicircleLaw canonicalHaarSU2`:**
    Previously `SU2PhysicalWilsonMeasure` assumed `HasWeylSemicircleLaw` as a hypothesis
    on `canonicalHaarSU2` (proving it only for `s3HypersphericalMeasure`). This theorem
    discharges it unconditionally for `canonicalHaarSU2`. -/
theorem hasWeylSemicircleLaw_canonicalHaarSU2 :
    MathIR.YM.SU2PhysicalWilson.HasWeylSemicircleLaw
      MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2 := by
  intro g hg
  rw [← su2Haar_map_toQuatSU2_eq_canonicalHaarSU2]
  rw [integral_map (φ := su2MatHomeomorphQuatSU2)
    (f := fun u => g (MathIR.YM.SU2PhysicalWilson.halfTr u))
    su2MatHomeomorphQuatSU2.continuous.measurable.aemeasurable
    (hg.comp MathIR.YM.SU2PhysicalWilson.continuous_halfTr).aestronglyMeasurable]
  have htr : ∀ U : SU2Mat,
      MathIR.YM.SU2PhysicalWilson.halfTr (su2MatHomeomorphQuatSU2 U) = halfReTr U := by
    intro U
    rw [halfReTr_eq_coord0]
    rfl
  simp_rw [htr]
  exact su2Haar_integral_comp_halfReTr hg

-- ============================================================================
-- Section 3: Canonical 4D Periodic Torus `(Fin L)^4` (`L ≥ 3`), Product Haar
--            Base Measure, Wilson Action, `Z > 0`, & Local Gauge Invariance
-- ============================================================================

/-- Sites of the 4D periodic hypercubic torus `(Fin L)^4`. -/
abbrev Site (L : ℕ) := Fin 4 → Fin L

/-- Oriented nearest-neighbor links `(x, μ)` on `(Fin L)^4`. -/
abbrev Link (L : ℕ) := Site L × Fin 4

/-- Oriented plaquette plane `(μ, ν)` with `μ < ν` (6 planes per site). -/
abbrev PlaqDir := { d : Fin 4 × Fin 4 // d.1 < d.2 }

/-- Oriented plaquettes `(x, (μ, ν))` with `μ < ν` on `(Fin L)^4`. -/
abbrev Plaq (L : ℕ) := Site L × PlaqDir

/-- Periodic forward shift `x ↦ x + e_μ (mod L)` for `3 ≤ L`. -/
def shiftSite (L : ℕ) (hL : 3 ≤ L) (x : Site L) (μ : Fin 4) : Site L :=
  fun ν => if ν = μ then ⟨(x ν + 1) % L, Nat.mod_lt _ (by omega)⟩ else x ν

/-- Periodic backward shift `x ↦ x - e_μ (mod L)` for `3 ≤ L`. -/
def shiftSiteBack (L : ℕ) (hL : 3 ≤ L) (x : Site L) (μ : Fin 4) : Site L :=
  fun ν => if ν = μ then ⟨(x ν + L - 1) % L, Nat.mod_lt _ (by omega)⟩ else x ν

lemma shiftSite_ne_self (L : ℕ) (hL : 3 ≤ L) (x : Site L) (μ : Fin 4) :
    shiftSite L hL x μ ≠ x := by
  intro h
  have hμ := congrFun h μ
  simp only [shiftSite, ↓reduceIte] at hμ
  have hval : (x μ + 1) % L = (x μ : ℕ) := congrArg Fin.val hμ
  have hlt : (x μ : ℕ) < L := (x μ).isLt
  by_cases htop : (x μ : ℕ) + 1 < L
  · rw [Nat.mod_eq_of_lt htop] at hval; omega
  · have heq : (x μ : ℕ) + 1 = L := by omega
    rw [heq, Nat.mod_self] at hval; omega

lemma shiftSite_shiftSite_ne_self (L : ℕ) (hL : 3 ≤ L) (x : Site L) (μ : Fin 4) :
    shiftSite L hL (shiftSite L hL x μ) μ ≠ x := by
  intro h
  have hμ := congrFun h μ
  simp only [shiftSite, ↓reduceIte] at hμ
  have hval : ((x μ + 1) % L + 1) % L = (x μ : ℕ) := congrArg Fin.val hμ
  have hlt : (x μ : ℕ) < L := (x μ).isLt
  have hmod : ((x μ + 1) % L + 1) % L = (x μ + 2) % L := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hmod] at hval
  by_cases h1 : (x μ : ℕ) + 2 < L
  · rw [Nat.mod_eq_of_lt h1] at hval; omega
  · have h2 : (x μ : ℕ) + 2 - L < L := by omega
    have hsub : (x μ + 2) % L = (x μ + 2) - L := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2]
    rw [hsub] at hval; omega

lemma shiftSite_comm (L : ℕ) (hL : 3 ≤ L) (x : Site L) (μ ν : Fin 4) :
    shiftSite L hL (shiftSite L hL x μ) ν = shiftSite L hL (shiftSite L hL x ν) μ := by
  funext ρ
  by_cases h1 : ρ = μ <;> by_cases h2 : ρ = ν <;> simp_all [shiftSite]

/-- The 4 oriented boundary links of a plaquette `p = (x, (μ, ν))`. -/
def plaqLink1 (L : ℕ) (_hL : 3 ≤ L) (p : Plaq L) : Link L := (p.1, p.2.1.1)
def plaqLink2 (L : ℕ) (hL : 3 ≤ L) (p : Plaq L) : Link L := (shiftSite L hL p.1 p.2.1.1, p.2.1.2)
def plaqLink3 (L : ℕ) (hL : 3 ≤ L) (p : Plaq L) : Link L := (shiftSite L hL p.1 p.2.1.2, p.2.1.1)
def plaqLink4 (L : ℕ) (_hL : 3 ≤ L) (p : Plaq L) : Link L := (p.1, p.2.1.2)

/-- **`L ≥ 3` Plaquette Non-Degeneracy:** the 4 boundary links of every plaquette on `(Fin L)^4`
    are pairwise distinct (no self-overlapping loops / coincident plaquette edges). -/
theorem plaq_links_pairwise_distinct (L : ℕ) (hL : 3 ≤ L) (p : Plaq L) :
    plaqLink1 L hL p ≠ plaqLink2 L hL p ∧
    plaqLink1 L hL p ≠ plaqLink3 L hL p ∧
    plaqLink1 L hL p ≠ plaqLink4 L hL p ∧
    plaqLink2 L hL p ≠ plaqLink3 L hL p ∧
    plaqLink2 L hL p ≠ plaqLink4 L hL p ∧
    plaqLink3 L hL p ≠ plaqLink4 L hL p := by
  have hlt : p.2.1.1 < p.2.1.2 := p.2.2
  have hne_dir : p.2.1.1 ≠ p.2.1.2 := ne_of_lt hlt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact hne_dir (congrArg Prod.snd h)
  · intro h; exact (shiftSite_ne_self L hL p.1 p.2.1.2) (congrArg Prod.fst h).symm
  · intro h; exact hne_dir (congrArg Prod.snd h)
  · intro h; exact hne_dir (congrArg Prod.snd h).symm
  · intro h; exact (shiftSite_ne_self L hL p.1 p.2.1.1) (congrArg Prod.fst h)
  · intro h; exact hne_dir (congrArg Prod.snd h)

/-- Gauge field configuration space `GaugeConfig L = Link L → SU2Mat`. -/
abbrev GaugeConfig (L : ℕ) := Link L → SU2Mat

/-- Local gauge transformation `GaugeTransform L = Site L → SU2Mat`. -/
abbrev GaugeTransform (L : ℕ) := Site L → SU2Mat

/-- Canonical product Haar base measure `∏_{e ∈ Link L} dH(U_e)` on `GaugeConfig L`. -/
noncomputable def prodHaar (L : ℕ) : Measure (GaugeConfig L) :=
  Measure.pi (fun _ : Link L => su2Haar)

instance isProbabilityMeasure_prodHaar (L : ℕ) : IsProbabilityMeasure (prodHaar L) := by
  unfold prodHaar
  infer_instance

/-- Oriented plaquette holonomy `U_p = U_{x,μ} U_{x+e_μ,ν} U_{x+e_ν,μ}⁻¹ U_{x,ν}⁻¹`. -/
def plaqHolonomy (L : ℕ) (hL : 3 ≤ L) (U : GaugeConfig L) (p : Plaq L) : SU2Mat :=
  U (plaqLink1 L hL p) * U (plaqLink2 L hL p) *
    (U (plaqLink3 L hL p))⁻¹ * (U (plaqLink4 L hL p))⁻¹

lemma continuous_plaqHolonomy (L : ℕ) (hL : 3 ≤ L) (p : Plaq L) :
    Continuous (fun U : GaugeConfig L => plaqHolonomy L hL U p) := by
  unfold plaqHolonomy
  exact (((continuous_apply (plaqLink1 L hL p)).mul (continuous_apply (plaqLink2 L hL p))).mul
    (continuous_apply (plaqLink3 L hL p)).inv).mul (continuous_apply (plaqLink4 L hL p)).inv

/-- Canonical 4D Wilson action `S_W(U) = β ∑_{p} (1/2) Re Tr(U_p)`. -/
noncomputable def wilsonAction (L : ℕ) (hL : 3 ≤ L) (β : ℝ) (U : GaugeConfig L) : ℝ :=
  β * ∑ p : Plaq L, halfReTr (plaqHolonomy L hL U p)

lemma continuous_wilsonAction (L : ℕ) (hL : 3 ≤ L) (β : ℝ) :
    Continuous (wilsonAction L hL β) := by
  unfold wilsonAction
  exact continuous_const.mul (continuous_finsetSum _ (fun p _ =>
    continuous_halfReTr.comp (continuous_plaqHolonomy L hL p)))

/-- Unnormalized Boltzmann weight `exp(S_W(U))`. -/
noncomputable def wilsonWeight (L : ℕ) (hL : 3 ≤ L) (β : ℝ) (U : GaugeConfig L) : ℝ :=
  Real.exp (wilsonAction L hL β U)

lemma continuous_wilsonWeight (L : ℕ) (hL : 3 ≤ L) (β : ℝ) :
    Continuous (wilsonWeight L hL β) :=
  Real.continuous_exp.comp (continuous_wilsonAction L hL β)

lemma wilsonWeight_pos (L : ℕ) (hL : 3 ≤ L) (β : ℝ) (U : GaugeConfig L) :
    0 < wilsonWeight L hL β U :=
  Real.exp_pos _

lemma abs_wilsonAction_le (L : ℕ) (hL : 3 ≤ L) (β : ℝ) (U : GaugeConfig L) :
    |wilsonAction L hL β U| ≤ |β| * (Fintype.card (Plaq L) : ℝ) := by
  unfold wilsonAction
  rw [abs_mul]
  have hsum : |∑ p : Plaq L, halfReTr (plaqHolonomy L hL U p)| ≤ (Fintype.card (Plaq L) : ℝ) := by
    calc
      |∑ p : Plaq L, halfReTr (plaqHolonomy L hL U p)|
        ≤ ∑ p : Plaq L, |halfReTr (plaqHolonomy L hL U p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Plaq L, (1 : ℝ) := by
            refine Finset.sum_le_sum (fun p _ => ?_)
            have hmem := halfReTr_mem_Icc (plaqHolonomy L hL U p)
            exact abs_le.mpr ⟨hmem.1, hmem.2⟩
      _ = (Fintype.card (Plaq L) : ℝ) := by simp
  exact mul_le_mul_of_nonneg_left hsum (abs_nonneg β)

lemma wilsonWeight_lower_bound (L : ℕ) (hL : 3 ≤ L) (β : ℝ) (U : GaugeConfig L) :
    Real.exp (-(|β| * (Fintype.card (Plaq L) : ℝ))) ≤ wilsonWeight L hL β U := by
  apply Real.exp_le_exp.mpr
  have h := (abs_le.mp (abs_wilsonAction_le L hL β U)).1
  exact h

/-- Canonical partition function `Z_{β, L} = ∫ exp(S_W(U)) dH(U)`. -/
noncomputable def wilsonZ (L : ℕ) (hL : 3 ≤ L) (β : ℝ) : ℝ :=
  ∫ U : GaugeConfig L, wilsonWeight L hL β U ∂(prodHaar L)

/-- Strict positivity of the canonical partition function `Z_{β, L} > 0`. -/
theorem wilsonZ_pos (L : ℕ) (hL : 3 ≤ L) (β : ℝ) : 0 < wilsonZ L hL β := by
  unfold wilsonZ
  have hlb : 0 < Real.exp (-(|β| * (Fintype.card (Plaq L) : ℝ))) := Real.exp_pos _
  have hint_c : Integrable (fun _ : GaugeConfig L =>
      Real.exp (-(|β| * (Fintype.card (Plaq L) : ℝ)))) (prodHaar L) :=
    integrable_const _
  have hint_w : Integrable (wilsonWeight L hL β) (prodHaar L) :=
    (continuous_wilsonWeight L hL β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle : Real.exp (-(|β| * (Fintype.card (Plaq L) : ℝ))) ≤
      ∫ U : GaugeConfig L, wilsonWeight L hL β U ∂(prodHaar L) := by
    calc
      Real.exp (-(|β| * (Fintype.card (Plaq L) : ℝ)))
        = ∫ _U : GaugeConfig L, Real.exp (-(|β| * (Fintype.card (Plaq L) : ℝ))) ∂(prodHaar L) := by
            simp [integral_const, probReal_univ]
      _ ≤ ∫ U : GaugeConfig L, wilsonWeight L hL β U ∂(prodHaar L) :=
            integral_mono hint_c hint_w (wilsonWeight_lower_bound L hL β)
  exact lt_of_lt_of_le hlb hle

/-- **Canonical Normalized 4D SU(2) Wilson Probability Measure** `μ_{β, L}` on `(Fin L)^4`. -/
noncomputable def canonicalWilsonMeasure (L : ℕ) (hL : 3 ≤ L) (β : ℝ) :
    Measure (GaugeConfig L) :=
  (prodHaar L).withDensity (fun U => ENNReal.ofReal (wilsonWeight L hL β U / wilsonZ L hL β))

instance isProbabilityMeasure_canonicalWilsonMeasure (L : ℕ) (hL : 3 ≤ L) (β : ℝ) :
    IsProbabilityMeasure (canonicalWilsonMeasure L hL β) := by
  constructor
  unfold canonicalWilsonMeasure
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hZ : 0 < wilsonZ L hL β := wilsonZ_pos L hL β
  have hint : Integrable (fun U : GaugeConfig L => wilsonWeight L hL β U / wilsonZ L hL β)
      (prodHaar L) :=
    ((continuous_wilsonWeight L hL β).div_const _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnn : ∀ U : GaugeConfig L, 0 ≤ wilsonWeight L hL β U / wilsonZ L hL β :=
    fun U => div_nonneg (wilsonWeight_pos L hL β U).le hZ.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
    integral_div, show (∫ U, wilsonWeight L hL β U ∂(prodHaar L)) = wilsonZ L hL β from rfl,
    div_self hZ.ne', ENNReal.ofReal_one]

/-- Local gauge transformation `U_{x,μ} ↦ g(x) * U_{x,μ} * g(x + e_μ)⁻¹`. -/
def gaugeTransform (L : ℕ) (hL : 3 ≤ L) (g : GaugeTransform L) (U : GaugeConfig L) :
    GaugeConfig L :=
  fun e => g e.1 * U e * (g (shiftSite L hL e.1 e.2))⁻¹

lemma continuous_gaugeTransform (L : ℕ) (hL : 3 ≤ L) (g : GaugeTransform L) :
    Continuous (gaugeTransform L hL g) := by
  rw [continuous_pi_iff]
  intro e
  exact ((continuous_const.mul (continuous_apply e)).mul continuous_const)

lemma measurable_gaugeTransform (L : ℕ) (hL : 3 ≤ L) (g : GaugeTransform L) :
    Measurable (gaugeTransform L hL g) :=
  (continuous_gaugeTransform L hL g).measurable

/-- Plaquette holonomy transforms covariantly under local gauge transformations:
    `U_p^g = g(x) * U_p * g(x)⁻¹`. -/
theorem plaqHolonomy_gaugeTransform (L : ℕ) (hL : 3 ≤ L) (g : GaugeTransform L)
    (U : GaugeConfig L) (p : Plaq L) :
    plaqHolonomy L hL (gaugeTransform L hL g U) p =
      g p.1 * plaqHolonomy L hL U p * (g p.1)⁻¹ := by
  unfold plaqHolonomy gaugeTransform plaqLink1 plaqLink2 plaqLink3 plaqLink4
  simp only [mul_inv_rev, inv_inv, shiftSite_comm L hL p.1 p.2.1.1 p.2.1.2]
  group

/-- **Local Gauge Invariance (Part a — Action Invariance):**
    `S_W(U^g) = S_W(U)` for every local gauge transformation `g : Site L → SU2Mat`. -/
theorem wilsonAction_gauge_invariant (L : ℕ) (hL : 3 ≤ L) (g : GaugeTransform L)
    (β : ℝ) (U : GaugeConfig L) :
    wilsonAction L hL β (gaugeTransform L hL g U) = wilsonAction L hL β U := by
  unfold wilsonAction
  congr 1
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [plaqHolonomy_gaugeTransform, halfReTr_conj]

/-- Boltzmann weight invariance under local gauge transformations. -/
theorem wilsonWeight_gauge_invariant (L : ℕ) (hL : 3 ≤ L) (g : GaugeTransform L)
    (β : ℝ) (U : GaugeConfig L) :
    wilsonWeight L hL β (gaugeTransform L hL g U) = wilsonWeight L hL β U := by
  unfold wilsonWeight
  rw [wilsonAction_gauge_invariant]

/-- Left-and-right multiplication invariance of single-link `su2Haar`. -/
lemma su2Haar_map_left_right (a b : SU2Mat) :
    Measure.map (fun u : SU2Mat => a * u * b) su2Haar = su2Haar := by
  have hcomp : (fun u : SU2Mat => a * u * b) = (· * b) ∘ (a * ·) := rfl
  rw [hcomp, ← Measure.map_map (continuous_mul_const b).measurable (continuous_const_mul a).measurable]
  rw [Measure.IsMulLeftInvariant.map_mul_left_eq_self,
    Measure.IsMulRightInvariant.map_mul_right_eq_self]

/-- **Local Gauge Invariance (Part b — Product Haar Base-Measure Invariance):**
    `Measure.map (gaugeTransform g) (prodHaar L) = prodHaar L`. -/
theorem prodHaar_gauge_invariant (L : ℕ) (hL : 3 ≤ L) (g : GaugeTransform L) :
    Measure.map (gaugeTransform L hL g) (prodHaar L) = prodHaar L := by
  let φ : ∀ e : Link L, SU2Mat → SU2Mat :=
    fun e u => g e.1 * u * (g (shiftSite L hL e.1 e.2))⁻¹
  have hφ_meas : ∀ e : Link L, AEMeasurable (φ e) su2Haar := fun e =>
    ((continuous_const_mul (g e.1)).mul continuous_const).measurable.aemeasurable
  have hmap : Measure.map (fun U : GaugeConfig L => fun e : Link L => φ e (U e)) (prodHaar L) =
      Measure.pi (fun e : Link L => Measure.map (φ e) su2Haar) :=
    Measure.pi_map_pi hφ_meas
  have hcoord : (fun e : Link L => Measure.map (φ e) su2Haar) = fun _ : Link L => su2Haar := by
    funext e
    exact su2Haar_map_left_right _ _
  change Measure.map (fun U : GaugeConfig L => fun e : Link L => φ e (U e)) (prodHaar L) = prodHaar L
  rw [hmap, hcoord]
  rfl

/-- **Full Local Gauge Invariance of `canonicalWilsonMeasure`:**
    Combines (a) action invariance (`wilsonWeight_gauge_invariant`) and
    (b) product Haar invariance (`prodHaar_gauge_invariant`). -/
theorem canonicalWilsonMeasure_gauge_invariant (L : ℕ) (hL : 3 ≤ L)
    (g : GaugeTransform L) (β : ℝ) :
    Measure.map (gaugeTransform L hL g) (canonicalWilsonMeasure L hL β) =
      canonicalWilsonMeasure L hL β := by
  ext s hs
  have hm := measurable_gaugeTransform L hL g
  rw [Measure.map_apply hm hs, canonicalWilsonMeasure, withDensity_apply _ (hm hs),
    withDensity_apply _ hs]
  have hdens : ∀ U : GaugeConfig L,
      ENNReal.ofReal (wilsonWeight L hL β U / wilsonZ L hL β) =
        ENNReal.ofReal (wilsonWeight L hL β (gaugeTransform L hL g U) / wilsonZ L hL β) := by
    intro U
    rw [wilsonWeight_gauge_invariant]
  have hmeas_w : Measurable (fun U : GaugeConfig L =>
      ENNReal.ofReal (wilsonWeight L hL β U / wilsonZ L hL β)) :=
    ENNReal.measurable_ofReal.comp ((continuous_wilsonWeight L hL β).div_const _).measurable
  calc
    ∫⁻ U in gaugeTransform L hL g ⁻¹' s,
        ENNReal.ofReal (wilsonWeight L hL β U / wilsonZ L hL β) ∂(prodHaar L)
      = ∫⁻ U in gaugeTransform L hL g ⁻¹' s,
          ENNReal.ofReal (wilsonWeight L hL β (gaugeTransform L hL g U) / wilsonZ L hL β)
            ∂(prodHaar L) :=
          setLIntegral_congr_fun (hm hs) (fun U _ => hdens U)
    _ = ∫⁻ V in s, ENNReal.ofReal (wilsonWeight L hL β V / wilsonZ L hL β)
          ∂(Measure.map (gaugeTransform L hL g) (prodHaar L)) := by
          symm
          exact setLIntegral_map hs hmeas_w hm
    _ = ∫⁻ V in s, ENNReal.ofReal (wilsonWeight L hL β V / wilsonZ L hL β) ∂(prodHaar L) := by
          rw [prodHaar_gauge_invariant]

-- ============================================================================
-- Section 4: Single-Link Conditional Kernel via Fubini / Disintegration
-- ============================================================================

/-- 4D Euclidean dot product on `Fin 4 → ℝ`. -/
def dot4 (a b : Fin 4 → ℝ) : ℝ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

lemma dot4_zero_right (a : Fin 4 → ℝ) : dot4 a 0 = 0 := by
  simp [dot4]

lemma dot4_add_right (a b c : Fin 4 → ℝ) :
    dot4 a (fun i => b i + c i) = dot4 a b + dot4 a c := by
  unfold dot4; ring

lemma dot4_sum_right {ι : Type*} (s : Finset ι) (a : Fin 4 → ℝ) (f : ι → Fin 4 → ℝ) :
    dot4 a (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, dot4 a (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot4]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [dot4_add_right, ih]

/-- Trace identities on `SU2Mat` needed for cyclic plaquette rearrangement. -/
lemma halfReTr_mul_comm (U V : SU2Mat) : halfReTr (U * V) = halfReTr (V * U) := by
  unfold halfReTr
  have htr : Matrix.trace (U * V).val = Matrix.trace (V * U).val :=
    Matrix.trace_mul_comm U.val V.val
  rw [htr]

lemma halfReTr_inv (U : SU2Mat) : halfReTr U⁻¹ = halfReTr U := by
  unfold halfReTr
  change (Matrix.trace (star U.val)).re / 2 = (Matrix.trace U.val).re / 2
  simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]

lemma halfReTr_mul_inv_eq_dot4 (U V : SU2Mat) :
    halfReTr (U * V⁻¹) = dot4 (su2ToS3 U).1 (su2ToS3 V).1 := by
  have hVinv : (su2ToS3 V⁻¹).1 =
      ![(su2ToS3 V).1 0, -(su2ToS3 V).1 1, -(su2ToS3 V).1 2, -(su2ToS3 V).1 3] := by
    have hV10 := (su2Mat_entries V).2.1
    funext i
    fin_cases i <;>
      simp [su2ToS3, Inv.inv, Matrix.star_apply, hV10]
  rw [halfReTr_eq_coord0]
  change (su2ToS3 (U * V⁻¹)).1 0 = dot4 (su2ToS3 U).1 (su2ToS3 V).1
  rw [su2ToS3_mul_left, hVinv]
  unfold dot4 quatLeftMat
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val]
  ring

/-- Exterior gauge field configuration on all links except `e`. -/
abbrev ExtConfig (L : ℕ) (e : Link L) := { e' : Link L // e' ≠ e } → SU2Mat

/-- Restriction of a full gauge configuration to the exterior of link `e`. -/
def restrictExt {L : ℕ} (e : Link L) (U : GaugeConfig L) : ExtConfig L e :=
  fun e' => U e'.1

/-- Insertion of a single link variable `u` at `e` into an exterior configuration `U_ext`. -/
def insertLink {L : ℕ} (e : Link L) (u : SU2Mat) (U_ext : ExtConfig L e) : GaugeConfig L :=
  fun e' => if h : e' = e then u else U_ext ⟨e', h⟩

lemma insertLink_self {L : ℕ} (e : Link L) (u : SU2Mat) (U_ext : ExtConfig L e) :
    insertLink e u U_ext e = u := by simp [insertLink]

lemma insertLink_ne {L : ℕ} (e : Link L) (u : SU2Mat) (U_ext : ExtConfig L e)
    {e' : Link L} (hne : e' ≠ e) :
    insertLink e u U_ext e' = U_ext ⟨e', hne⟩ := by simp [insertLink, hne]

lemma restrictExt_insertLink {L : ℕ} (e : Link L) (u : SU2Mat) (U_ext : ExtConfig L e) :
    restrictExt e (insertLink e u U_ext) = U_ext := by
  funext ⟨e', hne⟩
  simp [restrictExt, insertLink, hne]

lemma insertLink_eval_restrictExt {L : ℕ} (e : Link L) (U : GaugeConfig L) :
    insertLink e (U e) (restrictExt e U) = U := by
  funext e'
  by_cases h : e' = e
  · subst h; simp [insertLink]
  · simp [insertLink, restrictExt, h]

/-- Exterior product Haar measure on `ExtConfig L e`. -/
noncomputable def extProdHaar (L : ℕ) (e : Link L) : Measure (ExtConfig L e) :=
  Measure.pi (fun _ : { e' : Link L // e' ≠ e } => su2Haar)

instance isProbabilityMeasure_extProdHaar (L : ℕ) (e : Link L) :
    IsProbabilityMeasure (extProdHaar L e) := by
  unfold extProdHaar
  infer_instance

/-- Measurable equivalence splitting `GaugeConfig L ≃ᵐ SU2Mat × ExtConfig L e`. -/
def splitLinkEquiv (L : ℕ) (e : Link L) : GaugeConfig L ≃ᵐ SU2Mat × ExtConfig L e where
  toFun U := (U e, restrictExt e U)
  invFun p := insertLink e p.1 p.2
  left_inv U := insertLink_eval_restrictExt e U
  right_inv p := Prod.ext (insertLink_self e p.1 p.2) (restrictExt_insertLink e p.1 p.2)
  measurable_toFun :=
    (measurable_pi_apply e).prodMk
      (measurable_pi_lambda _ (fun e' => measurable_pi_apply e'.1))
  measurable_invFun := by
    refine measurable_pi_lambda _ (fun e' => ?_)
    change Measurable (fun p : SU2Mat × ExtConfig L e => insertLink e p.1 p.2 e')
    by_cases h : e' = e
    · subst h
      simpa [insertLink] using measurable_fst
    · have hfn : (fun p : SU2Mat × ExtConfig L e => insertLink e p.1 p.2 e') =
          fun p => p.2 ⟨e', h⟩ := by funext p; simp [insertLink, h]
      rw [hfn]
      exact (measurable_pi_apply (⟨e', h⟩ : { e' : Link L // e' ≠ e })).comp measurable_snd

/-- `splitLinkEquiv` preserves the product Haar measure:
    `prodHaar L ↔ su2Haar.prod (extProdHaar L e)`. -/
lemma measurePreserving_splitLinkEquiv (L : ℕ) (e : Link L) :
    MeasurePreserving (splitLinkEquiv L e) (prodHaar L) (su2Haar.prod (extProdHaar L e)) := by
  let eSplit : GaugeConfig L ≃ᵐ ({ e' : Link L // e' = e } → SU2Mat) × ExtConfig L e :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link L => SU2Mat) (fun e' => e' = e)
  have h1 : MeasurePreserving eSplit (prodHaar L)
      ((Measure.pi (fun _ : { e' : Link L // e' = e } => su2Haar)).prod (extProdHaar L e)) := by
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : Link L => su2Haar) (fun e' => e' = e)
    · rfl
    · unfold extProdHaar
      congr 1
  let eSing : ({ e' : Link L // e' = e } → SU2Mat) ≃ᵐ SU2Mat :=
    MeasurableEquiv.piUnique (fun _ : { e' : Link L // e' = e } => SU2Mat)
  have h2 : MeasurePreserving eSing
      (Measure.pi (fun _ : { e' : Link L // e' = e } => su2Haar)) su2Haar :=
    measurePreserving_piUnique (fun _ : { e' : Link L // e' = e } => su2Haar)
  have hcomp : MeasurePreserving
      (eSplit.trans (MeasurableEquiv.prodCongr eSing (MeasurableEquiv.refl (ExtConfig L e))))
      (prodHaar L) (su2Haar.prod (extProdHaar L e)) :=
    (h2.prod (MeasurePreserving.id (extProdHaar L e))).comp h1
  have hfun : ((eSplit.trans (MeasurableEquiv.prodCongr eSing
      (MeasurableEquiv.refl (ExtConfig L e)))) : GaugeConfig L → SU2Mat × ExtConfig L e) =
      splitLinkEquiv L e := by
    funext U
    ext
    · rfl
    · rfl
  rwa [hfun] at hcomp

/-- Decidable predicate: plaquette `p` contains link `e` on its boundary. -/
def plaqContainsLink (L : ℕ) (hL : 3 ≤ L) (e : Link L) (p : Plaq L) : Prop :=
  e = plaqLink1 L hL p ∨ e = plaqLink2 L hL p ∨ e = plaqLink3 L hL p ∨ e = plaqLink4 L hL p

instance decidable_plaqContainsLink (L : ℕ) (hL : 3 ≤ L) (e : Link L) (p : Plaq L) :
    Decidable (plaqContainsLink L hL e p) := by
  unfold plaqContainsLink
  infer_instance

/-- The oriented staple element `V_{e, p}(U_ext) ∈ SU2Mat` for a plaquette `p` containing `e`,
    satisfying `halfReTr (plaqHolonomy (insertLink e u U_ext) p) = halfReTr (u * V⁻¹)`. -/
def plaqStaple (L : ℕ) (hL : 3 ≤ L) (e : Link L) (p : Plaq L) (U_ext : ExtConfig L e) : SU2Mat :=
  let U0 := insertLink e 1 U_ext
  if e = plaqLink1 L hL p then
    U0 (plaqLink4 L hL p) * U0 (plaqLink3 L hL p) * (U0 (plaqLink2 L hL p))⁻¹
  else if e = plaqLink2 L hL p then
    (U0 (plaqLink1 L hL p))⁻¹ * U0 (plaqLink4 L hL p) * U0 (plaqLink3 L hL p)
  else if e = plaqLink3 L hL p then
    (U0 (plaqLink4 L hL p))⁻¹ * U0 (plaqLink1 L hL p) * U0 (plaqLink2 L hL p)
  else
    U0 (plaqLink1 L hL p) * U0 (plaqLink2 L hL p) * (U0 (plaqLink3 L hL p))⁻¹

lemma measurable_plaqStaple (L : ℕ) (hL : 3 ≤ L) (e : Link L) (p : Plaq L) :
    Measurable (plaqStaple L hL e p) := by
  have hins : Measurable (fun U_ext : ExtConfig L e => insertLink e 1 U_ext) :=
    (splitLinkEquiv L e).symm.measurable.comp (measurable_const.prodMk measurable_id)
  have hlink : ∀ l : Link L, Measurable (fun U_ext : ExtConfig L e => insertLink e 1 U_ext l) :=
    fun l => (measurable_pi_apply l).comp hins
  unfold plaqStaple
  split_ifs
  · exact ((hlink _).mul (hlink _)).mul (hlink _).inv
  · exact ((hlink _).inv.mul (hlink _)).mul (hlink _)
  · exact ((hlink _).inv.mul (hlink _)).mul (hlink _)
  · exact ((hlink _).mul (hlink _)).mul (hlink _).inv

/-- For every plaquette `p` containing `e` on `(Fin L)^4` (`L ≥ 3`), the plaquette half-trace
    equals `halfReTr (u * (plaqStaple e p U_ext)⁻¹)`. -/
lemma halfReTr_plaqHolonomy_eq_staple (L : ℕ) (hL : 3 ≤ L) (e : Link L) (p : Plaq L)
    (hp : plaqContainsLink L hL e p) (u : SU2Mat) (U_ext : ExtConfig L e) :
    halfReTr (plaqHolonomy L hL (insertLink e u U_ext) p) =
      halfReTr (u * (plaqStaple L hL e p U_ext)⁻¹) := by
  rcases plaq_links_pairwise_distinct L hL p with ⟨h12, h13, h14, h23, h24, h34⟩
  unfold plaqHolonomy plaqStaple
  rcases hp with rfl | rfl | rfl | rfl
  · simp only [↓reduceIte, insertLink_self, insertLink_ne _ _ _ h12.symm,
      insertLink_ne _ _ _ h13.symm, insertLink_ne _ _ _ h14.symm, mul_inv_rev, inv_inv, mul_assoc]
  · simp only [h12.symm, ↓reduceIte, insertLink_self, insertLink_ne _ _ _ h12,
      insertLink_ne _ _ _ h23.symm, insertLink_ne _ _ _ h24.symm, mul_inv_rev, inv_inv]
    rw [show U_ext ⟨plaqLink1 L hL p, h12⟩ * u * (U_ext ⟨plaqLink3 L hL p, h23.symm⟩)⁻¹ *
        (U_ext ⟨plaqLink4 L hL p, h24.symm⟩)⁻¹ =
        U_ext ⟨plaqLink1 L hL p, h12⟩ * (u * (U_ext ⟨plaqLink3 L hL p, h23.symm⟩)⁻¹ *
        (U_ext ⟨plaqLink4 L hL p, h24.symm⟩)⁻¹) by group,
      halfReTr_mul_comm]
    congr 1; group
  · simp only [h13.symm, h23.symm, ↓reduceIte, insertLink_self, insertLink_ne _ _ _ h13,
      insertLink_ne _ _ _ h23, insertLink_ne _ _ _ h34.symm, mul_inv_rev, inv_inv]
    rw [← halfReTr_inv]
    simp only [mul_inv_rev, inv_inv]
    rw [halfReTr_mul_comm]
    congr 1; group
  · simp only [h14.symm, h24.symm, h34.symm, ↓reduceIte, insertLink_self,
      insertLink_ne _ _ _ h14, insertLink_ne _ _ _ h24, insertLink_ne _ _ _ h34,
      mul_inv_rev, inv_inv]
    rw [← halfReTr_inv]
    simp only [mul_inv_rev, inv_inv, mul_assoc]

/-- For every plaquette `p` NOT containing `e`, `plaqHolonomy (insertLink e u U_ext) p`
    is independent of `u`. -/
lemma plaqHolonomy_indep_of_not_contains (L : ℕ) (hL : 3 ≤ L) (e : Link L) (p : Plaq L)
    (hnp : ¬ plaqContainsLink L hL e p) (u : SU2Mat) (U_ext : ExtConfig L e) :
    plaqHolonomy L hL (insertLink e u U_ext) p =
      plaqHolonomy L hL (insertLink e 1 U_ext) p := by
  unfold plaqContainsLink at hnp
  push Not at hnp
  rcases hnp with ⟨h1, h2, h3, h4⟩
  unfold plaqHolonomy
  rw [insertLink_ne _ _ _ h1.symm, insertLink_ne _ _ _ h1.symm,
      insertLink_ne _ _ _ h2.symm, insertLink_ne _ _ _ h2.symm,
      insertLink_ne _ _ _ h3.symm, insertLink_ne _ _ _ h3.symm,
      insertLink_ne _ _ _ h4.symm, insertLink_ne _ _ _ h4.symm]

/-- Exterior Wilson action (sum over all plaquettes not containing `e`). -/
noncomputable def wilsonActionExt (L : ℕ) (hL : 3 ≤ L) (β : ℝ) (e : Link L)
    (U_ext : ExtConfig L e) : ℝ :=
  β * ∑ p ∈ Finset.univ.filter (fun p => ¬ plaqContainsLink L hL e p),
    halfReTr (plaqHolonomy L hL (insertLink e 1 U_ext) p)

/-- The quaternion staple sum `W_e(U_ext) ∈ ℝ⁴` of all plaquettes touching link `e`. -/
def stapleSum (L : ℕ) (hL : 3 ≤ L) (e : Link L) (U_ext : ExtConfig L e) : Fin 4 → ℝ :=
  fun i => ∑ p ∈ Finset.univ.filter (plaqContainsLink L hL e),
    (su2ToS3 (plaqStaple L hL e p U_ext)).1 i

lemma measurable_stapleSum (L : ℕ) (hL : 3 ≤ L) (e : Link L) :
    Measurable (stapleSum L hL e) := by
  rw [measurable_pi_iff]
  intro i
  refine Finset.measurable_sum _ (fun p _ => ?_)
  exact ((measurable_pi_apply i).comp continuous_subtype_val.measurable).comp
    (su2ToS3Homeomorph.continuous.measurable.comp (measurable_plaqStaple L hL e p))

/-- **Exact Single-Link Wilson Action Splitting Identity:**
    `S_W(insertLink e u U_ext) = S_W^{ext}(U_ext) + β · ⟨u, W_e(U_ext)⟩₄`. -/
theorem wilsonAction_split (L : ℕ) (hL : 3 ≤ L) (β : ℝ) (e : Link L)
    (u : SU2Mat) (U_ext : ExtConfig L e) :
    wilsonAction L hL β (insertLink e u U_ext) =
      wilsonActionExt L hL β e U_ext + β * dot4 (su2ToS3 u).1 (stapleSum L hL e U_ext) := by
  unfold wilsonAction wilsonActionExt
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (plaqContainsLink L hL e)]
  rw [mul_add, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg (β * ·) ?_
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [plaqHolonomy_indep_of_not_contains L hL e p (Finset.mem_filter.mp hp).2]
  · refine congrArg (β * ·) ?_
    unfold stapleSum
    rw [dot4_sum_right]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [halfReTr_plaqHolonomy_eq_staple L hL e p (Finset.mem_filter.mp hp).2,
      halfReTr_mul_inv_eq_dot4]

/-- Single-link conditional Boltzmann weight `exp(β · ⟨u, W_e(U_ext)⟩₄)`. -/
noncomputable def singleLinkWeight (L : ℕ) (hL : 3 ≤ L) (β : ℝ) (e : Link L)
    (U_ext : ExtConfig L e) (u : SU2Mat) : ℝ :=
  Real.exp (β * dot4 (su2ToS3 u).1 (stapleSum L hL e U_ext))

lemma continuous_singleLinkWeight (L : ℕ) (hL : 3 ≤ L) (β : ℝ) (e : Link L)
    (U_ext : ExtConfig L e) : Continuous (singleLinkWeight L hL β e U_ext) := by
  unfold singleLinkWeight dot4
  have hc : ∀ i : Fin 4, Continuous (fun u : SU2Mat => (su2ToS3Homeomorph u).1 i) :=
    fun i => ((continuous_apply i).comp continuous_subtype_val).comp su2ToS3Homeomorph.continuous
  refine Real.continuous_exp.comp (continuous_const.mul ?_)
  exact ((((hc 0).mul continuous_const).add ((hc 1).mul continuous_const)).add
    ((hc 2).mul continuous_const)).add ((hc 3).mul continuous_const)

/-- Single-link conditional partition function `Z_e(U_ext) = ∫ exp(β ⟨u, W_e⟩) dH(u)`. -/
noncomputable def singleLinkZ (L : ℕ) (hL : 3 ≤ L) (β : ℝ) (e : Link L)
    (U_ext : ExtConfig L e) : ℝ :=
  ∫ u : SU2Mat, singleLinkWeight L hL β e U_ext u ∂su2Haar

lemma singleLinkZ_pos (L : ℕ) (hL : 3 ≤ L) (β : ℝ) (e : Link L) (U_ext : ExtConfig L e) :
    0 < singleLinkZ L hL β e U_ext := by
  unfold singleLinkZ
  obtain ⟨m, hm⟩ : ∃ m : ℝ, ∀ u : SU2Mat, m ≤ β * dot4 (su2ToS3 u).1 (stapleSum L hL e U_ext) := by
    have hcont : Continuous (fun u : SU2Mat => β * dot4 (su2ToS3 u).1 (stapleSum L hL e U_ext)) := by
      unfold dot4
      have hc : ∀ i : Fin 4, Continuous (fun u : SU2Mat => (su2ToS3Homeomorph u).1 i) :=
        fun i => ((continuous_apply i).comp continuous_subtype_val).comp su2ToS3Homeomorph.continuous
      exact continuous_const.mul (((((hc 0).mul continuous_const).add ((hc 1).mul continuous_const)).add
        ((hc 2).mul continuous_const)).add ((hc 3).mul continuous_const))
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨-C, fun u => ?_⟩
    have h := hC u (mem_univ u)
    rw [Real.norm_eq_abs, abs_le] at h
    exact h.1
  have hlb : 0 < Real.exp m := Real.exp_pos m
  have hint_w : Integrable (singleLinkWeight L hL β e U_ext) su2Haar :=
    (continuous_singleLinkWeight L hL β e U_ext).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle : Real.exp m ≤ ∫ u : SU2Mat, singleLinkWeight L hL β e U_ext u ∂su2Haar := by
    calc
      Real.exp m = ∫ _u : SU2Mat, Real.exp m ∂su2Haar := by simp [integral_const, probReal_univ]
      _ ≤ ∫ u : SU2Mat, singleLinkWeight L hL β e U_ext u ∂su2Haar :=
            integral_mono (integrable_const _) hint_w (fun u => Real.exp_le_exp.mpr (hm u))
  exact lt_of_lt_of_le hlb hle

/-- **Canonical Single-Link Conditional Kernel** `K_{β, e}(· | U_ext)` on `SU2Mat`. -/
noncomputable def singleLinkCondKernel (L : ℕ) (hL : 3 ≤ L) (β : ℝ) (e : Link L)
    (U_ext : ExtConfig L e) : Measure SU2Mat :=
  su2Haar.withDensity (fun u =>
    ENNReal.ofReal (singleLinkWeight L hL β e U_ext u / singleLinkZ L hL β e U_ext))

instance isProbabilityMeasure_singleLinkCondKernel (L : ℕ) (hL : 3 ≤ L) (β : ℝ) (e : Link L)
    (U_ext : ExtConfig L e) : IsProbabilityMeasure (singleLinkCondKernel L hL β e U_ext) := by
  constructor
  unfold singleLinkCondKernel
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hZ := singleLinkZ_pos L hL β e U_ext
  have hint : Integrable (fun u => singleLinkWeight L hL β e U_ext u / singleLinkZ L hL β e U_ext)
      su2Haar :=
    ((continuous_singleLinkWeight L hL β e U_ext).div_const _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnn : ∀ u, 0 ≤ singleLinkWeight L hL β e U_ext u / singleLinkZ L hL β e U_ext :=
    fun u => div_nonneg (Real.exp_pos _).le hZ.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
    integral_div, show (∫ u, singleLinkWeight L hL β e U_ext u ∂su2Haar) = singleLinkZ L hL β e U_ext from rfl,
    div_self hZ.ne', ENNReal.ofReal_one]

/-- Exterior marginal measure `μ_{β, L}^{ext, e}` on `ExtConfig L e`. -/
noncomputable def extMarginal (L : ℕ) (hL : 3 ≤ L) (β : ℝ) (e : Link L) :
    Measure (ExtConfig L e) :=
  Measure.map (restrictExt e) (canonicalWilsonMeasure L hL β)

instance isProbabilityMeasure_extMarginal (L : ℕ) (hL : 3 ≤ L) (β : ℝ) (e : Link L) :
    IsProbabilityMeasure (extMarginal L hL β e) := by
  unfold extMarginal
  have hm : Measurable (restrictExt e) := measurable_pi_lambda _ (fun e' => measurable_pi_apply e'.1)
  exact Measure.isProbabilityMeasure_map hm.aemeasurable

/-- Explicit density of `extMarginal` with respect to `extProdHaar L e`:
    `dμ^{ext, e}(U_ext) = (exp(S_W^{ext}(U_ext)) * Z_e(U_ext) / Z_{β, L}) dH^{ext}(U_ext)`. -/
lemma extMarginal_eq_withDensity (L : ℕ) (hL : 3 ≤ L) (β : ℝ) (e : Link L) :
    extMarginal L hL β e =
      (extProdHaar L e).withDensity (fun U_ext =>
        ENNReal.ofReal (Real.exp (wilsonActionExt L hL β e U_ext) *
          singleLinkZ L hL β e U_ext / wilsonZ L hL β)) := by
  have hm_ext : Measurable (restrictExt e) :=
    measurable_pi_lambda _ (fun e' => measurable_pi_apply e'.1)
  have hm_w : Measurable (fun U : GaugeConfig L =>
      ENNReal.ofReal (wilsonWeight L hL β U / wilsonZ L hL β)) :=
    ENNReal.measurable_ofReal.comp ((continuous_wilsonWeight L hL β).div_const _).measurable
  ext s hs
  rw [extMarginal, Measure.map_apply hm_ext hs, canonicalWilsonMeasure,
    withDensity_apply _ (hm_ext hs), withDensity_apply _ hs]
  rw [← lintegral_indicator (hm_ext hs), ← lintegral_indicator hs]
  rw [← (measurePreserving_splitLinkEquiv L e).symm.lintegral_comp_emb
    (splitLinkEquiv L e).symm.measurableEmbedding]
  have hmeas_prod : Measurable (fun p : SU2Mat × ExtConfig L e =>
      (restrictExt e ⁻¹' s).indicator
        (fun U => ENNReal.ofReal (wilsonWeight L hL β U / wilsonZ L hL β))
        ((splitLinkEquiv L e).symm p)) :=
    (hm_w.indicator (hm_ext hs)).comp (splitLinkEquiv L e).symm.measurable
  rw [lintegral_prod_symm _ hmeas_prod.aemeasurable]
  refine lintegral_congr (fun U_ext => ?_)
  by_cases hmem : U_ext ∈ s
  · have hmem' : ∀ u : SU2Mat, (splitLinkEquiv L e).symm (u, U_ext) ∈ restrictExt e ⁻¹' s := by
      intro u; simp [splitLinkEquiv, restrictExt_insertLink, hmem]
    simp_rw [Set.indicator_of_mem (hmem' _), Set.indicator_of_mem hmem]
    have hZ := wilsonZ_pos L hL β
    have hsplit : ∀ u : SU2Mat,
        ENNReal.ofReal (wilsonWeight L hL β ((splitLinkEquiv L e).symm (u, U_ext)) / wilsonZ L hL β) =
          ENNReal.ofReal (Real.exp (wilsonActionExt L hL β e U_ext) / wilsonZ L hL β) *
            ENNReal.ofReal (singleLinkWeight L hL β e U_ext u) := by
      intro u
      change ENNReal.ofReal (wilsonWeight L hL β (insertLink e u U_ext) / wilsonZ L hL β) = _
      unfold wilsonWeight singleLinkWeight
      rw [wilsonAction_split, Real.exp_add, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    simp_rw [hsplit]
    rw [lintegral_const_mul _ (f := fun u : SU2Mat => ENNReal.ofReal (singleLinkWeight L hL β e U_ext u))
      (ENNReal.measurable_ofReal.comp (continuous_singleLinkWeight L hL β e U_ext).measurable)]
    have hint_sl : Integrable (singleLinkWeight L hL β e U_ext) su2Haar :=
      (continuous_singleLinkWeight L hL β e U_ext).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sl (ae_of_all _ (fun _ => (Real.exp_pos _).le))]
    change ENNReal.ofReal (Real.exp (wilsonActionExt L hL β e U_ext) / wilsonZ L hL β) *
      ENNReal.ofReal (singleLinkZ L hL β e U_ext) = _
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  · have hnot : ∀ u : SU2Mat, (splitLinkEquiv L e).symm (u, U_ext) ∉ restrictExt e ⁻¹' s := by
      intro u; simp [splitLinkEquiv, restrictExt_insertLink, hmem]
    simp_rw [Set.indicator_of_notMem (hnot _), Set.indicator_of_notMem hmem, lintegral_zero]

lemma measurable_singleLinkWeight_joint (L : ℕ) (hL : 3 ≤ L) (β : ℝ) (e : Link L) :
    Measurable (fun p : ExtConfig L e × SU2Mat => singleLinkWeight L hL β e p.1 p.2) := by
  unfold singleLinkWeight dot4
  have hst := measurable_stapleSum L hL e
  have hs3 : ∀ i : Fin 4, Measurable (fun u : SU2Mat => (su2ToS3 u).1 i) :=
    fun i => ((measurable_pi_apply i).comp continuous_subtype_val.measurable).comp
      su2ToS3Homeomorph.continuous.measurable
  refine Real.continuous_exp.measurable.comp (measurable_const.mul ?_)
  exact (((((hs3 0).comp measurable_snd).mul (((measurable_pi_apply 0).comp hst).comp measurable_fst)).add
    (((hs3 1).comp measurable_snd).mul (((measurable_pi_apply 1).comp hst).comp measurable_fst))).add
    (((hs3 2).comp measurable_snd).mul (((measurable_pi_apply 2).comp hst).comp measurable_fst))).add
    (((hs3 3).comp measurable_snd).mul (((measurable_pi_apply 3).comp hst).comp measurable_fst))

lemma measurable_singleLinkZ (L : ℕ) (hL : 3 ≤ L) (β : ℝ) (e : Link L) :
    Measurable (singleLinkZ L hL β e) := by
  unfold singleLinkZ
  exact (measurable_singleLinkWeight_joint L hL β e).stronglyMeasurable.integral_prod_right.measurable

/-- **Exact Single-Link Fubini / Disintegration Identity (`lintegral` form):**
    For arbitrary measurable `F : ExtConfig L e → ℝ≥0∞` and `f : SU2Mat → ℝ≥0∞`,
    `∫⁻ U, F (restrictExt e U) * f (U e) ∂μ_{β, L} = ∫⁻ U_ext, F U_ext * (∫⁻ u, f u ∂K(·|U_ext)) ∂μ^{ext}`. -/
theorem canonicalWilsonMeasure_disintegrate_lintegral (L : ℕ) (hL : 3 ≤ L) (β : ℝ) (e : Link L)
    {F : ExtConfig L e → ℝ≥0∞} (hF : Measurable F)
    {f : SU2Mat → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ U : GaugeConfig L, F (restrictExt e U) * f (U e) ∂(canonicalWilsonMeasure L hL β) =
      ∫⁻ U_ext : ExtConfig L e,
        F U_ext * (∫⁻ u : SU2Mat, f u ∂(singleLinkCondKernel L hL β e U_ext))
          ∂(extMarginal L hL β e) := by
  have hm_ext : Measurable (restrictExt e) :=
    measurable_pi_lambda _ (fun e' => measurable_pi_apply e'.1)
  have hm_w : Measurable (fun U : GaugeConfig L =>
      ENNReal.ofReal (wilsonWeight L hL β U / wilsonZ L hL β)) :=
    ENNReal.measurable_ofReal.comp ((continuous_wilsonWeight L hL β).div_const _).measurable
  -- LHS: expand withDensity and split product Haar
  rw [canonicalWilsonMeasure, lintegral_withDensity_eq_lintegral_mul _ hm_w
    (g := fun U : GaugeConfig L => F (restrictExt e U) * f (U e))
    ((hF.comp hm_ext).mul (hf.comp (measurable_pi_apply e)))]
  rw [← (measurePreserving_splitLinkEquiv L e).symm.lintegral_comp_emb
    (splitLinkEquiv L e).symm.measurableEmbedding]
  have hmeas_lhs : Measurable (fun p : SU2Mat × ExtConfig L e =>
      ENNReal.ofReal (wilsonWeight L hL β ((splitLinkEquiv L e).symm p) / wilsonZ L hL β) *
      (F (restrictExt e ((splitLinkEquiv L e).symm p)) * f (((splitLinkEquiv L e).symm p) e))) :=
    (hm_w.comp (splitLinkEquiv L e).symm.measurable).mul
      (((hF.comp hm_ext).mul (hf.comp (measurable_pi_apply e))).comp
        (splitLinkEquiv L e).symm.measurable)
  simp only [Pi.mul_apply]
  rw [lintegral_prod_symm _ hmeas_lhs.aemeasurable]
  -- RHS: expand extMarginal via extMarginal_eq_withDensity
  have hmeas_ext_dens : Measurable (fun U_ext : ExtConfig L e =>
      ENNReal.ofReal (Real.exp (wilsonActionExt L hL β e U_ext) *
        singleLinkZ L hL β e U_ext / wilsonZ L hL β)) := by
    have hact : Measurable (wilsonActionExt L hL β e) := by
      unfold wilsonActionExt
      refine measurable_const.mul (Finset.measurable_sum _ (fun p _ => ?_))
      exact measurable_halfReTr.comp ((continuous_plaqHolonomy L hL p).measurable.comp
        ((splitLinkEquiv L e).symm.measurable.comp (measurable_const.prodMk measurable_id)))
    exact ENNReal.measurable_ofReal.comp
      (((Real.continuous_exp.measurable.comp hact).mul (measurable_singleLinkZ L hL β e)).div_const _)
  have hmeas_inner : Measurable (fun U_ext : ExtConfig L e =>
      ∫⁻ u : SU2Mat, f u ∂(singleLinkCondKernel L hL β e U_ext)) := by
    have hker : (fun U_ext : ExtConfig L e =>
        ∫⁻ u : SU2Mat, f u ∂(singleLinkCondKernel L hL β e U_ext)) =
        fun U_ext => ∫⁻ u : SU2Mat,
          ENNReal.ofReal (singleLinkWeight L hL β e U_ext u / singleLinkZ L hL β e U_ext) * f u
            ∂su2Haar := by
      funext U_ext
      unfold singleLinkCondKernel
      exact lintegral_withDensity_eq_lintegral_mul _
        (ENNReal.measurable_ofReal.comp
          ((continuous_singleLinkWeight L hL β e U_ext).div_const _).measurable) hf
    rw [hker]
    have hjoint : Measurable (fun p : ExtConfig L e × SU2Mat =>
        ENNReal.ofReal (singleLinkWeight L hL β e p.1 p.2 / singleLinkZ L hL β e p.1) * f p.2) :=
      (ENNReal.measurable_ofReal.comp ((measurable_singleLinkWeight_joint L hL β e).div
        ((measurable_singleLinkZ L hL β e).comp measurable_fst))).mul (hf.comp measurable_snd)
    exact hjoint.lintegral_prod_right'
  rw [extMarginal_eq_withDensity, lintegral_withDensity_eq_lintegral_mul _ hmeas_ext_dens
    (g := fun U_ext => F U_ext * ∫⁻ u : SU2Mat, f u ∂(singleLinkCondKernel L hL β e U_ext))
    (hF.mul hmeas_inner)]
  refine lintegral_congr (fun U_ext => ?_)
  simp only [Pi.mul_apply]
  unfold singleLinkCondKernel
  rw [lintegral_withDensity_eq_lintegral_mul _
    (f := fun u => ENNReal.ofReal (singleLinkWeight L hL β e U_ext u / singleLinkZ L hL β e U_ext))
    (ENNReal.measurable_ofReal.comp
      ((continuous_singleLinkWeight L hL β e U_ext).div_const _).measurable) hf]
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← lintegral_const_mul _ (f := fun u =>
    ENNReal.ofReal (singleLinkWeight L hL β e U_ext u / singleLinkZ L hL β e U_ext) * f u)
    ((ENNReal.measurable_ofReal.comp
      ((continuous_singleLinkWeight L hL β e U_ext).div_const _).measurable).mul hf)]
  refine lintegral_congr (fun u => ?_)
  have hZ := wilsonZ_pos L hL β
  have hZe := singleLinkZ_pos L hL β e U_ext
  change ENNReal.ofReal (wilsonWeight L hL β (insertLink e u U_ext) / wilsonZ L hL β) *
      (F (restrictExt e (insertLink e u U_ext)) * f (insertLink e u U_ext e)) = _
  rw [restrictExt_insertLink, insertLink_self]
  have hweight :
      ENNReal.ofReal (wilsonWeight L hL β (insertLink e u U_ext) / wilsonZ L hL β) =
        ENNReal.ofReal (Real.exp (wilsonActionExt L hL β e U_ext) *
          singleLinkZ L hL β e U_ext / wilsonZ L hL β) *
        ENNReal.ofReal (singleLinkWeight L hL β e U_ext u / singleLinkZ L hL β e U_ext) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold wilsonWeight singleLinkWeight
    rw [wilsonAction_split, Real.exp_add]
    have hZe_ne : singleLinkZ L hL β e U_ext ≠ 0 := hZe.ne'
    field_simp [hZe_ne]
  rw [hweight]
  ring

/-- **Exact Single-Link Fubini / Disintegration Identity (Bochner `integral` form):**
    For arbitrary bounded measurable exterior test function `F : ExtConfig L e → ℝ`
    and bounded measurable link test function `f : SU2Mat → ℝ`,
    `∫ U, F (restrictExt e U) * f (U e) ∂μ_{β, L} = ∫ U_ext, F U_ext * (∫ u, f u ∂K(·|U_ext)) ∂μ^{ext}`. -/
theorem canonicalWilsonMeasure_disintegrate_integral (L : ℕ) (hL : 3 ≤ L) (β : ℝ) (e : Link L)
    {F : ExtConfig L e → ℝ} (hF : Measurable F) (hF_bd : ∃ C, ∀ U_ext, ‖F U_ext‖ ≤ C)
    {f : SU2Mat → ℝ} (hf : Measurable f) (hf_bd : ∃ D, ∀ u, ‖f u‖ ≤ D) :
    ∫ U : GaugeConfig L, F (restrictExt e U) * f (U e) ∂(canonicalWilsonMeasure L hL β) =
      ∫ U_ext : ExtConfig L e,
        F U_ext * (∫ u : SU2Mat, f u ∂(singleLinkCondKernel L hL β e U_ext))
          ∂(extMarginal L hL β e) := by
  -- Helper: prove for nonnegative bounded measurable functions via `ofReal_integral_eq_lintegral_ofReal`
  have hnonneg : ∀ {G : ExtConfig L e → ℝ} {g : SU2Mat → ℝ},
      Measurable G → (∃ C, ∀ x, ‖G x‖ ≤ C) → (∀ x, 0 ≤ G x) →
      Measurable g → (∃ D, ∀ u, ‖g u‖ ≤ D) → (∀ u, 0 ≤ g u) →
      ∫ U : GaugeConfig L, G (restrictExt e U) * g (U e) ∂(canonicalWilsonMeasure L hL β) =
        ∫ U_ext : ExtConfig L e,
          G U_ext * (∫ u : SU2Mat, g u ∂(singleLinkCondKernel L hL β e U_ext))
            ∂(extMarginal L hL β e) := by
    intro G g hG ⟨C, hC⟩ hGnn hg ⟨D, hD⟩ hgnn
    have hm_ext : Measurable (restrictExt e) :=
      measurable_pi_lambda _ (fun e' => measurable_pi_apply e'.1)
    have hL_int : Integrable (fun U : GaugeConfig L => G (restrictExt e U) * g (U e))
        (canonicalWilsonMeasure L hL β) := by
      refine Integrable.of_bound
        ((hG.comp hm_ext).mul (hg.comp (measurable_pi_apply e))).aestronglyMeasurable (C * D)
        (ae_of_all _ (fun U => ?_))
      rw [norm_mul]
      exact mul_le_mul (hC (restrictExt e U)) (hD (U e)) (norm_nonneg _)
        (le_trans (norm_nonneg _) (hC (restrictExt e U)))
    have hinner_meas : Measurable (fun U_ext : ExtConfig L e =>
        ∫ u : SU2Mat, g u ∂(singleLinkCondKernel L hL β e U_ext)) := by
      have heq : (fun U_ext : ExtConfig L e =>
          ∫ u : SU2Mat, g u ∂(singleLinkCondKernel L hL β e U_ext)) =
          fun U_ext => (∫⁻ u : SU2Mat, ENNReal.ofReal (g u)
            ∂(singleLinkCondKernel L hL β e U_ext)).toReal := by
        funext U_ext
        have hint_g : Integrable g (singleLinkCondKernel L hL β e U_ext) :=
          Integrable.of_bound hg.aestronglyMeasurable D (ae_of_all _ hD)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ hgnn),
          ENNReal.toReal_ofReal (integral_nonneg hgnn)]
      rw [heq]
      refine ENNReal.measurable_toReal.comp ?_
      have hker : (fun U_ext : ExtConfig L e =>
          ∫⁻ u : SU2Mat, ENNReal.ofReal (g u) ∂(singleLinkCondKernel L hL β e U_ext)) =
          fun U_ext => ∫⁻ u : SU2Mat,
            ENNReal.ofReal (singleLinkWeight L hL β e U_ext u / singleLinkZ L hL β e U_ext) *
              ENNReal.ofReal (g u) ∂su2Haar := by
        funext U_ext
        unfold singleLinkCondKernel
        exact lintegral_withDensity_eq_lintegral_mul _
          (ENNReal.measurable_ofReal.comp
            ((continuous_singleLinkWeight L hL β e U_ext).div_const _).measurable)
          (ENNReal.measurable_ofReal.comp hg)
      rw [hker]
      exact ((ENNReal.measurable_ofReal.comp ((measurable_singleLinkWeight_joint L hL β e).div
        ((measurable_singleLinkZ L hL β e).comp measurable_fst))).mul
        (ENNReal.measurable_ofReal.comp (hg.comp measurable_snd))).lintegral_prod_right'
    have hR_int : Integrable (fun U_ext : ExtConfig L e =>
        G U_ext * ∫ u : SU2Mat, g u ∂(singleLinkCondKernel L hL β e U_ext))
        (extMarginal L hL β e) := by
      refine Integrable.of_bound (hG.mul hinner_meas).aestronglyMeasurable (C * D)
        (ae_of_all _ (fun U_ext => ?_))
      rw [norm_mul]
      have hinner_bd : ‖∫ u : SU2Mat, g u ∂(singleLinkCondKernel L hL β e U_ext)‖ ≤ D := by
        calc
          ‖∫ u : SU2Mat, g u ∂(singleLinkCondKernel L hL β e U_ext)‖
            ≤ ∫ u : SU2Mat, ‖g u‖ ∂(singleLinkCondKernel L hL β e U_ext) := norm_integral_le_integral_norm _
          _ ≤ ∫ _u : SU2Mat, D ∂(singleLinkCondKernel L hL β e U_ext) :=
                integral_mono (Integrable.of_bound hg.norm.aestronglyMeasurable D
                  (ae_of_all _ (fun u => by simpa using hD u))) (integrable_const D) hD
          _ = D := by simp [integral_const, probReal_univ]
      exact mul_le_mul (hC U_ext) hinner_bd (norm_nonneg _)
        (le_trans (norm_nonneg _) (hC U_ext))
    have hdis := canonicalWilsonMeasure_disintegrate_lintegral L hL β e
      (ENNReal.measurable_ofReal.comp hG) (ENNReal.measurable_ofReal.comp hg)
    have hLHS :
        ENNReal.ofReal (∫ U : GaugeConfig L, G (restrictExt e U) * g (U e)
          ∂(canonicalWilsonMeasure L hL β)) =
        ∫⁻ U : GaugeConfig L, ENNReal.ofReal (G (restrictExt e U)) * ENNReal.ofReal (g (U e))
          ∂(canonicalWilsonMeasure L hL β) := by
      rw [ofReal_integral_eq_lintegral_ofReal hL_int
        (ae_of_all _ (fun U => mul_nonneg (hGnn _) (hgnn _)))]
      refine lintegral_congr (fun U => ENNReal.ofReal_mul (hGnn _))
    have hRHS :
        ENNReal.ofReal (∫ U_ext : ExtConfig L e,
          G U_ext * (∫ u : SU2Mat, g u ∂(singleLinkCondKernel L hL β e U_ext))
            ∂(extMarginal L hL β e)) =
        ∫⁻ U_ext : ExtConfig L e,
          ENNReal.ofReal (G U_ext) *
            (∫⁻ u : SU2Mat, ENNReal.ofReal (g u) ∂(singleLinkCondKernel L hL β e U_ext))
            ∂(extMarginal L hL β e) := by
      rw [ofReal_integral_eq_lintegral_ofReal hR_int
        (ae_of_all _ (fun U_ext => mul_nonneg (hGnn _) (integral_nonneg hgnn)))]
      refine lintegral_congr (fun U_ext => ?_)
      have hint_g : Integrable g (singleLinkCondKernel L hL β e U_ext) :=
        Integrable.of_bound hg.aestronglyMeasurable D (ae_of_all _ hD)
      rw [ENNReal.ofReal_mul (hGnn _),
        ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ hgnn)]
    have heq_ofReal : ENNReal.ofReal (∫ U, G (restrictExt e U) * g (U e)
          ∂(canonicalWilsonMeasure L hL β)) =
        ENNReal.ofReal (∫ U_ext, G U_ext * (∫ u, g u ∂(singleLinkCondKernel L hL β e U_ext))
          ∂(extMarginal L hL β e)) := hLHS.trans (hdis.trans hRHS.symm)
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg (fun U => mul_nonneg (hGnn _) (hgnn _)))
      (integral_nonneg (fun U_ext => mul_nonneg (hGnn _) (integral_nonneg hgnn)))).mp heq_ofReal
  -- Shift `F` and `f` by constants `C, D ≥ 0` to reduce general bounded measurable to nonnegative!
  rcases hF_bd with ⟨C, hC⟩
  rcases hf_bd with ⟨D, hD⟩
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC (fun _ => 1))
  have hD0 : 0 ≤ D := le_trans (norm_nonneg _) (hD 1)
  let G : ExtConfig L e → ℝ := fun x => F x + C
  let g : SU2Mat → ℝ := fun u => f u + D
  have hGnn : ∀ x, 0 ≤ G x := fun x => by
    have h := (abs_le.mp (by simpa [Real.norm_eq_abs] using hC x)).1; dsimp [G]; linarith
  have hgnn : ∀ u, 0 ≤ g u := fun u => by
    have h := (abs_le.mp (by simpa [Real.norm_eq_abs] using hD u)).1; dsimp [g]; linarith
  have hG_le : ∀ x, ‖G x‖ ≤ 2 * C := fun x => by
    have h := abs_le.mp (by simpa [Real.norm_eq_abs] using hC x)
    rw [Real.norm_eq_abs, abs_le]; dsimp [G]; constructor <;> linarith
  have hg_le : ∀ u, ‖g u‖ ≤ 2 * D := fun u => by
    have h := abs_le.mp (by simpa [Real.norm_eq_abs] using hD u)
    rw [Real.norm_eq_abs, abs_le]; dsimp [g]; constructor <;> linarith
  have h1 := hnonneg (G := G) (g := g) (hF.add measurable_const) ⟨2 * C, hG_le⟩ hGnn (hf.add measurable_const) ⟨2 * D, hg_le⟩ hgnn
  have h2 := hnonneg (G := G) (g := fun _ => D) (hF.add measurable_const) ⟨2 * C, hG_le⟩ hGnn measurable_const ⟨D, fun _ => by simp [abs_of_nonneg hD0]⟩ (fun _ => hD0)
  have h3 := hnonneg (G := fun _ => C) (g := g) measurable_const ⟨C, fun _ => by simp [abs_of_nonneg hC0]⟩ (fun _ => hC0) (hf.add measurable_const) ⟨2 * D, hg_le⟩ hgnn
  have h4 := hnonneg (G := fun _ => C) (g := fun _ => D) measurable_const ⟨C, fun _ => by simp [abs_of_nonneg hC0]⟩ (fun _ => hC0) measurable_const ⟨D, fun _ => by simp [abs_of_nonneg hD0]⟩ (fun _ => hD0)
  have hm_ext : Measurable (restrictExt e) :=
    measurable_pi_lambda _ (fun e' => measurable_pi_apply e'.1)
  have hint_Ff : Integrable (fun U => F (restrictExt e U) * f (U e)) (canonicalWilsonMeasure L hL β) :=
    Integrable.of_bound ((hF.comp hm_ext).mul (hf.comp (measurable_pi_apply e))).aestronglyMeasurable
      (C * D) (ae_of_all _ (fun U => by rw [norm_mul]; exact mul_le_mul (hC _) (hD _) (norm_nonneg _) hC0))
  have hL_alg :
      ∫ U, G (restrictExt e U) * g (U e) ∂(canonicalWilsonMeasure L hL β) =
        (∫ U, F (restrictExt e U) * f (U e) ∂(canonicalWilsonMeasure L hL β)) +
        (∫ U, G (restrictExt e U) * D ∂(canonicalWilsonMeasure L hL β)) +
        (∫ U, C * g (U e) ∂(canonicalWilsonMeasure L hL β)) -
        (∫ U, C * D ∂(canonicalWilsonMeasure L hL β)) := by
    have hpt : (fun U : GaugeConfig L =>
        F (restrictExt e U) * f (U e) + G (restrictExt e U) * D + C * g (U e)) =
        (fun U : GaugeConfig L => G (restrictExt e U) * g (U e) + C * D) := by
      funext U; dsimp [G, g]; ring
    have hint_GD : Integrable (fun U => G (restrictExt e U) * D) (canonicalWilsonMeasure L hL β) :=
      Integrable.of_bound (((hF.add measurable_const).comp hm_ext).mul measurable_const).aestronglyMeasurable
        (2 * C * D) (ae_of_all _ (fun U => by
          rw [norm_mul, Real.norm_of_nonneg hD0]
          exact mul_le_mul_of_nonneg_right (hG_le _) hD0))
    have hint_Cg : Integrable (fun U => C * g (U e)) (canonicalWilsonMeasure L hL β) :=
      Integrable.of_bound (measurable_const.mul ((hf.add measurable_const).comp (measurable_pi_apply e))).aestronglyMeasurable
        (C * (2 * D)) (ae_of_all _ (fun U => by
          rw [norm_mul, Real.norm_of_nonneg hC0]
          exact mul_le_mul_of_nonneg_left (hg_le _) hC0))
    have hint_Gg : Integrable (fun U => G (restrictExt e U) * g (U e)) (canonicalWilsonMeasure L hL β) :=
      Integrable.of_bound (((hF.add measurable_const).comp hm_ext).mul ((hf.add measurable_const).comp (measurable_pi_apply e))).aestronglyMeasurable
        (2 * C * (2 * D)) (ae_of_all _ (fun U => by
          rw [norm_mul]
          exact mul_le_mul (hG_le _) (hg_le _) (norm_nonneg _) (by positivity)))
    have hint_FfGD : Integrable (fun U => F (restrictExt e U) * f (U e) + G (restrictExt e U) * D)
        (canonicalWilsonMeasure L hL β) := hint_Ff.add hint_GD
    have hsum := congrArg (fun fn => ∫ U, fn U ∂(canonicalWilsonMeasure L hL β)) hpt
    dsimp only at hsum
    rw [integral_add hint_FfGD hint_Cg, integral_add hint_Ff hint_GD,
      integral_add hint_Gg (integrable_const _)] at hsum
    linarith
  -- Same algebraic decomposition on the RHS
  let K : ExtConfig L e → ℝ := fun U_ext => ∫ u, f u ∂(singleLinkCondKernel L hL β e U_ext)
  have hK_g : ∀ U_ext, ∫ u, g u ∂(singleLinkCondKernel L hL β e U_ext) = K U_ext + D := by
    intro U_ext
    have hint_fu : Integrable f (singleLinkCondKernel L hL β e U_ext) :=
      Integrable.of_bound hf.aestronglyMeasurable D (ae_of_all _ hD)
    dsimp [g, K]
    rw [integral_add hint_fu (integrable_const D)]
    simp [integral_const, probReal_univ]
  have hK_D : ∀ U_ext, ∫ _u : SU2Mat, D ∂(singleLinkCondKernel L hL β e U_ext) = D := fun U_ext => by
    simp [integral_const, probReal_univ]
  simp_rw [hK_g] at h1 h3
  simp_rw [hK_D] at h2 h4
  have hK_meas : Measurable K := by
    have hKg_meas : Measurable (fun U_ext => K U_ext + D) := by
      have heq : (fun U_ext => K U_ext + D) =
          fun U_ext => (∫⁻ u, ENNReal.ofReal (g u) ∂(singleLinkCondKernel L hL β e U_ext)).toReal := by
        funext U_ext
        rw [← hK_g U_ext]
        have hint_gu : Integrable g (singleLinkCondKernel L hL β e U_ext) :=
          Integrable.of_bound (hf.add measurable_const).aestronglyMeasurable (2 * D)
            (ae_of_all _ hg_le)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_gu (ae_of_all _ hgnn),
          ENNReal.toReal_ofReal (integral_nonneg hgnn)]
      rw [heq]
      refine ENNReal.measurable_toReal.comp ?_
      have hker : (fun U_ext => ∫⁻ u, ENNReal.ofReal (g u) ∂(singleLinkCondKernel L hL β e U_ext)) =
          fun U_ext => ∫⁻ u, ENNReal.ofReal (singleLinkWeight L hL β e U_ext u /
            singleLinkZ L hL β e U_ext) * ENNReal.ofReal (g u) ∂su2Haar := by
        funext U_ext; unfold singleLinkCondKernel
        exact lintegral_withDensity_eq_lintegral_mul _
          (ENNReal.measurable_ofReal.comp
            ((continuous_singleLinkWeight L hL β e U_ext).div_const _).measurable)
          (ENNReal.measurable_ofReal.comp (hf.add measurable_const))
      rw [hker]
      exact ((ENNReal.measurable_ofReal.comp ((measurable_singleLinkWeight_joint L hL β e).div
        ((measurable_singleLinkZ L hL β e).comp measurable_fst))).mul
        (ENNReal.measurable_ofReal.comp ((hf.add measurable_const).comp measurable_snd))).lintegral_prod_right'
    have hsub : K = fun U_ext => (K U_ext + D) - D := by funext U_ext; ring
    rw [hsub]
    exact hKg_meas.sub measurable_const
  have hK_bd : ∀ U_ext, ‖K U_ext‖ ≤ D := fun U_ext => by
    calc
      ‖K U_ext‖ ≤ ∫ u, ‖f u‖ ∂(singleLinkCondKernel L hL β e U_ext) := norm_integral_le_integral_norm _
      _ ≤ ∫ _u, D ∂(singleLinkCondKernel L hL β e U_ext) :=
            integral_mono (Integrable.of_bound hf.norm.aestronglyMeasurable D
              (ae_of_all _ (fun u => by simpa using hD u))) (integrable_const D) hD
      _ = D := by simp [integral_const, probReal_univ]
  have hint_FK : Integrable (fun U_ext => F U_ext * K U_ext) (extMarginal L hL β e) :=
    Integrable.of_bound (hF.mul hK_meas).aestronglyMeasurable (C * D)
      (ae_of_all _ (fun U_ext => by rw [norm_mul]; exact mul_le_mul (hC _) (hK_bd _) (norm_nonneg _) hC0))
  have hint_GD_R : Integrable (fun U_ext => G U_ext * D) (extMarginal L hL β e) :=
    Integrable.of_bound ((hF.add measurable_const).mul measurable_const).aestronglyMeasurable (2 * C * D)
      (ae_of_all _ (fun U_ext => by
        rw [norm_mul, Real.norm_of_nonneg hD0]
        exact mul_le_mul_of_nonneg_right (hG_le _) hD0))
  have hint_CK_R : Integrable (fun U_ext => C * (K U_ext + D)) (extMarginal L hL β e) :=
    Integrable.of_bound (measurable_const.mul (hK_meas.add measurable_const)).aestronglyMeasurable
      (C * (2 * D)) (ae_of_all _ (fun U_ext => by
        rw [norm_mul, Real.norm_of_nonneg hC0]
        exact mul_le_mul_of_nonneg_left (by
          have h := hK_bd U_ext; rw [Real.norm_eq_abs] at h ⊢
          exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hD0]; linarith)) hC0))
  have hint_GK_R : Integrable (fun U_ext => G U_ext * (K U_ext + D)) (extMarginal L hL β e) :=
    Integrable.of_bound ((hF.add measurable_const).mul (hK_meas.add measurable_const)).aestronglyMeasurable
      (2 * C * (2 * D)) (ae_of_all _ (fun U_ext => by
        rw [norm_mul]
        exact mul_le_mul (hG_le _) (by
          have h := hK_bd U_ext; rw [Real.norm_eq_abs] at h ⊢
          exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hD0]; linarith))
          (norm_nonneg _) (by positivity)))
  have hR_alg :
      ∫ U_ext, G U_ext * (K U_ext + D) ∂(extMarginal L hL β e) =
        (∫ U_ext, F U_ext * K U_ext ∂(extMarginal L hL β e)) +
        (∫ U_ext, G U_ext * D ∂(extMarginal L hL β e)) +
        (∫ U_ext, C * (K U_ext + D) ∂(extMarginal L hL β e)) -
        (∫ U_ext, C * D ∂(extMarginal L hL β e)) := by
    have hpt : (fun U_ext : ExtConfig L e =>
        F U_ext * K U_ext + G U_ext * D + C * (K U_ext + D)) =
        (fun U_ext : ExtConfig L e => G U_ext * (K U_ext + D) + C * D) := by
      funext U_ext; dsimp [G]; ring
    have hint_FKGD : Integrable (fun U_ext => F U_ext * K U_ext + G U_ext * D)
        (extMarginal L hL β e) := hint_FK.add hint_GD_R
    have hsum := congrArg (fun fn => ∫ U_ext, fn U_ext ∂(extMarginal L hL β e)) hpt
    dsimp only at hsum
    rw [integral_add hint_FKGD hint_CK_R, integral_add hint_FK hint_GD_R,
      integral_add hint_GK_R (integrable_const _)] at hsum
    linarith
  linarith

-- ============================================================================
-- Section 5: Zero-Staple Case & Polar Tilted Semicircle Pushforward Law
-- ============================================================================

/-- Euclidean norm `‖W_e(U_ext)‖` of the 6-staple sum. -/
noncomputable def stapleNorm (L : ℕ) (hL : 3 ≤ L) (e : Link L) (U_ext : ExtConfig L e) : ℝ :=
  Real.sqrt (sqNorm4 (stapleSum L hL e U_ext))

lemma stapleNorm_nonneg (L : ℕ) (hL : 3 ≤ L) (e : Link L) (U_ext : ExtConfig L e) :
    0 ≤ stapleNorm L hL e U_ext :=
  Real.sqrt_nonneg _

lemma measurable_stapleNorm (L : ℕ) (hL : 3 ≤ L) (e : Link L) :
    Measurable (stapleNorm L hL e) :=
  Real.continuous_sqrt.measurable.comp
    (continuous_sqNorm4.measurable.comp (measurable_stapleSum L hL e))

/-- **Zero-Staple Case (Proved Separately):**
    When the staple sum vanishes (`W_e(U_ext) = 0`, equivalently `stapleNorm = 0`),
    the single-link conditional kernel reduces identically to uniform `su2Haar`. -/
theorem singleLinkCondKernel_eq_su2Haar_of_staple_zero (L : ℕ) (hL : 3 ≤ L) (β : ℝ)
    (e : Link L) (U_ext : ExtConfig L e) (h0 : stapleSum L hL e U_ext = 0) :
    singleLinkCondKernel L hL β e U_ext = su2Haar := by
  have hw : ∀ u : SU2Mat, singleLinkWeight L hL β e U_ext u = 1 := by
    intro u
    unfold singleLinkWeight
    rw [h0, dot4_zero_right, mul_zero, Real.exp_zero]
  have hZ : singleLinkZ L hL β e U_ext = 1 := by
    unfold singleLinkZ
    simp_rw [hw]
    simp [integral_const, probReal_univ]
  unfold singleLinkCondKernel
  simp_rw [hw, hZ, div_one, ENNReal.ofReal_one]
  exact withDensity_one

/-- Tilted semicircle probability measure on `ℝ`:
    `dν_z(x) = (exp(z x) √(1 - x²) / s3Moment z 0) 1_{[-1, 1]}(x) dx`. -/
noncomputable def tiltedSemicircleMeasure (z : ℝ) : Measure ℝ :=
  (volume.restrict (Icc (-1 : ℝ) 1)).withDensity
    (fun x => ENNReal.ofReal (s3Weight z x / s3Moment z 0))

instance isProbabilityMeasure_tiltedSemicircleMeasure (z : ℝ) :
    IsProbabilityMeasure (tiltedSemicircleMeasure z) := by
  constructor
  unfold tiltedSemicircleMeasure
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hm0 := s3Moment_zero_pos z
  have hint : IntegrableOn (fun x => s3Weight z x / s3Moment z 0) (Icc (-1 : ℝ) 1) volume :=
    ((s3Weight_continuous z).div_const _).integrableOn_Icc
  have hnn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ s3Weight z x / s3Moment z 0 :=
    fun x _ => div_nonneg (s3Weight_nonneg z x) hm0.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Icc hnn)]
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_div]
  have hnum : (∫ x in (-1 : ℝ)..1, s3Weight z x) = s3Moment z 0 := by
    unfold s3Moment; simp
  rw [hnum, div_self hm0.ne', ENNReal.ofReal_one]

/-- Polar identity: when `r = ‖W_e‖ > 0` and `V = projToSU2 W_e ∈ SU2Mat`,
    `⟨u, W_e⟩₄ = r * halfReTr (u * V⁻¹)`. -/
lemma dot4_stapleSum_eq_polar (L : ℕ) (hL : 3 ≤ L) (e : Link L) (U_ext : ExtConfig L e)
    (hpos : 0 < stapleNorm L hL e U_ext) (u : SU2Mat) :
    dot4 (su2ToS3 u).1 (stapleSum L hL e U_ext) =
      stapleNorm L hL e U_ext *
        halfReTr (u * (projToSU2 (stapleSum L hL e U_ext))⁻¹) := by
  rw [halfReTr_mul_inv_eq_dot4]
  have hsq_pos : 0 < sqNorm4 (stapleSum L hL e U_ext) := by
    by_contra hle
    push Not at hle
    have h0 : sqNorm4 (stapleSum L hL e U_ext) = 0 := le_antisymm hle (sqNorm4_nonneg _)
    unfold stapleNorm at hpos
    rw [h0, Real.sqrt_zero] at hpos
    exact lt_irrefl 0 hpos
  have hne : sqNorm4 (stapleSum L hL e U_ext) ≠ 0 := hsq_pos.ne'
  have hr_ne : stapleNorm L hL e U_ext ≠ 0 := hpos.ne'
  have hV : ∀ i : Fin 4,
      (su2ToS3 (projToSU2 (stapleSum L hL e U_ext))).1 i =
        stapleSum L hL e U_ext i / stapleNorm L hL e U_ext := by
    intro i
    change (su2ToS3Homeomorph (su2ToS3Homeomorph.symm (projToS3 (stapleSum L hL e U_ext)))).1 i = _
    rw [Homeomorph.apply_symm_apply]
    simp [projToS3, stapleNorm, hne]
  unfold dot4
  simp_rw [hV]
  field_simp [hr_ne]

/-- **Exact Law of the Half-Trace Along the Normalized Staple Direction:**
    When `r = ‖W_e(U_ext)‖ > 0` and `V = projToSU2 W_e(U_ext) ∈ SU2Mat`, the pushforward of
    `singleLinkCondKernel L β e U_ext` under `u ↦ halfReTr (u * V⁻¹)` equals the exact
    tilted semicircle probability measure `tiltedSemicircleMeasure (β * r)` with density
    `exp(β * r * x) * √(1 - x²) / s3Moment (β * r) 0` on `[-1, 1]`. -/
theorem singleLinkCondKernel_map_aligned_halfReTr (L : ℕ) (hL : 3 ≤ L) (β : ℝ) (e : Link L)
    (U_ext : ExtConfig L e) (hpos : 0 < stapleNorm L hL e U_ext) :
    Measure.map (fun u : SU2Mat => halfReTr (u * (projToSU2 (stapleSum L hL e U_ext))⁻¹))
        (singleLinkCondKernel L hL β e U_ext) =
      tiltedSemicircleMeasure (β * stapleNorm L hL e U_ext) := by
  let r := stapleNorm L hL e U_ext
  let V := projToSU2 (stapleSum L hL e U_ext)
  let φ : SU2Mat → ℝ := fun u => halfReTr (u * V⁻¹)
  have hφ : Measurable φ := measurable_halfReTr.comp (continuous_mul_const V⁻¹).measurable
  -- First compute `Measure.map φ su2Haar = weylSemicircleMeasure` by right-invariance
  have hmap_haar : Measure.map φ su2Haar = weylSemicircleMeasure := by
    have hcomp : φ = halfReTr ∘ (· * V⁻¹) := rfl
    rw [hcomp, ← Measure.map_map measurable_halfReTr (continuous_mul_const V⁻¹).measurable,
      Measure.IsMulRightInvariant.map_mul_right_eq_self, su2Haar_map_halfReTr]
  -- Evaluate `singleLinkZ` in terms of `s3Moment (β * r) 0`
  have hZ_eq : singleLinkZ L hL β e U_ext = (2 / Real.pi) * s3Moment (β * r) 0 := by
    unfold singleLinkZ singleLinkWeight
    have hpt : ∀ u : SU2Mat,
        Real.exp (β * dot4 (su2ToS3 u).1 (stapleSum L hL e U_ext)) =
          Real.exp ((β * r) * φ u) := by
      intro u
      rw [dot4_stapleSum_eq_polar L hL e U_ext hpos u, mul_assoc]
    simp_rw [hpt]
    have hcont : Continuous (fun x : ℝ => Real.exp ((β * r) * x)) := by fun_prop
    rw [← integral_map (φ := φ) (f := fun x => Real.exp ((β * r) * x))
      hφ.aemeasurable hcont.aestronglyMeasurable, hmap_haar]
    rw [← su2Haar_map_halfReTr,
      integral_map measurable_halfReTr.aemeasurable hcont.aestronglyMeasurable]
    rw [su2Haar_integral_comp_halfReTr hcont]
    unfold s3Moment s3Weight
    simp
  -- Now prove measure equality on every measurable set `s : Set ℝ`
  ext s hs
  rw [Measure.map_apply hφ hs, singleLinkCondKernel, withDensity_apply _ (hφ hs),
    tiltedSemicircleMeasure, withDensity_apply _ hs]
  have hdens_eq : ∀ u : SU2Mat,
      ENNReal.ofReal (singleLinkWeight L hL β e U_ext u / singleLinkZ L hL β e U_ext) =
        ENNReal.ofReal (Real.exp ((β * r) * φ u) / ((2 / Real.pi) * s3Moment (β * r) 0)) := by
    intro u
    unfold singleLinkWeight
    rw [dot4_stapleSum_eq_polar L hL e U_ext hpos u, mul_assoc, hZ_eq]
  rw [setLIntegral_congr_fun (hφ hs) (fun u _ => hdens_eq u)]
  have hm_f : Measurable (fun x : ℝ =>
      ENNReal.ofReal (Real.exp ((β * r) * x) / ((2 / Real.pi) * s3Moment (β * r) 0))) := by
    fun_prop
  rw [← setLIntegral_map hs hm_f hφ, hmap_haar]
  unfold weylSemicircleMeasure
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _
    (f := fun x : ℝ => ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x ^ 2)))
    (g := fun x : ℝ => ENNReal.ofReal (Real.exp ((β * r) * x) / ((2 / Real.pi) * s3Moment (β * r) 0)))
    (by fun_prop) hm_f hs]
  refine setLIntegral_congr_fun hs (fun x _ => ?_)
  have hpi : (0 : ℝ) < 2 / Real.pi := by positivity
  have hm0 : 0 < s3Moment (β * r) 0 := s3Moment_zero_pos (β * r)
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold s3Weight
  dsimp only [r]
  have hpi_ne : (2 / Real.pi) ≠ 0 := hpi.ne'
  field_simp [hpi_ne, hm0.ne']

-- ============================================================================
-- Section 6: Monotone Lower-Tail Probability for ALL `z ≥ z₀` & Exterior
--            Integrated Conditional Defect Bounds
-- ============================================================================

/-- Tilted semicircle lower-tail (defect) probability `P_z(X ≤ τ)`. -/
noncomputable def tiltedDefectProb (z τ : ℝ) : ℝ :=
  ((tiltedSemicircleMeasure z) (Iic τ)).toReal

/-- Exact integral-ratio representation of `tiltedDefectProb z τ` for `τ ∈ [-1, 1]`. -/
theorem tiltedDefectProb_eq_ratio (z τ : ℝ) (hτ : τ ∈ Icc (-1 : ℝ) 1) :
    tiltedDefectProb z τ = s3DefectMass z τ / s3Moment z 0 := by
  unfold tiltedDefectProb tiltedSemicircleMeasure
  rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have hinter : Iic τ ∩ Icc (-1 : ℝ) 1 = Icc (-1 : ℝ) τ := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, le_trans h2 hτ.2⟩
  rw [hinter]
  have hm0 := s3Moment_zero_pos z
  have hint : IntegrableOn (fun x => s3Weight z x / s3Moment z 0) (Icc (-1 : ℝ) τ) volume :=
    ((s3Weight_continuous z).div_const _).integrableOn_Icc
  have hnn : ∀ x ∈ Icc (-1 : ℝ) τ, 0 ≤ s3Weight z x / s3Moment z 0 :=
    fun x _ => div_nonneg (s3Weight_nonneg z x) hm0.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Icc hnn)]
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le hτ.1, intervalIntegral.integral_div]
  have hnn_int : 0 ≤ (∫ x in (-1 : ℝ)..τ, s3Weight z x) / s3Moment z 0 :=
    div_nonneg (intervalIntegral.integral_nonneg hτ.1 (fun x _ => s3Weight_nonneg z x)) hm0.le
  rw [ENNReal.toReal_ofReal hnn_int]
  rfl

/-- **Monotone Lower-Tail Probability via Exponential Tilting (MLR / FKG):**
    For any threshold `τ ∈ [-1, 1]` and any `z₁ ≤ z₂`,
    `P_{z₂}(X ≤ τ) ≤ P_{z₁}(X ≤ τ)`. -/
theorem tiltedDefectProb_antitone {z₁ z₂ τ : ℝ} (hz : z₁ ≤ z₂) (hτ : τ ∈ Icc (-1 : ℝ) 1) :
    tiltedDefectProb z₂ τ ≤ tiltedDefectProb z₁ τ := by
  rw [tiltedDefectProb_eq_ratio z₂ τ hτ, tiltedDefectProb_eq_ratio z₁ τ hτ]
  have hm1 : 0 < s3Moment z₁ 0 := s3Moment_zero_pos z₁
  have hm2 : 0 < s3Moment z₂ 0 := s3Moment_zero_pos z₂
  rw [div_le_div_iff₀ hm2 hm1]
  -- Split `s3Moment z 0 = ∫_{-1}^τ s3Weight z + ∫_τ^1 s3Weight z`
  have hsplit : ∀ z : ℝ,
      s3Moment z 0 = s3DefectMass z τ + ∫ x in τ..1, s3Weight z x := by
    intro z
    unfold s3Moment s3DefectMass
    simp only [pow_zero, one_mul]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((s3Weight_continuous z).intervalIntegrable _ _)
      ((s3Weight_continuous z).intervalIntegrable _ _)).symm
  rw [hsplit z₁, hsplit z₂]
  -- By exponential tilting: on `[-1, τ]`, `s3Weight z₂ x ≤ exp((z₂ - z₁) τ) * s3Weight z₁ x`,
  -- and on `[τ, 1]`, `exp((z₂ - z₁) τ) * s3Weight z₁ y ≤ s3Weight z₂ y`.
  let c : ℝ := Real.exp ((z₂ - z₁) * τ)
  have hc_pos : 0 < c := Real.exp_pos _
  have hlow : s3DefectMass z₂ τ ≤ c * s3DefectMass z₁ τ := by
    unfold s3DefectMass
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hτ.1
      ((s3Weight_continuous z₂).intervalIntegrable _ _)
      (((s3Weight_continuous z₁).const_mul c).intervalIntegrable _ _) (fun x hx => ?_)
    unfold s3Weight
    dsimp only [c]
    rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
    nlinarith [hx.2]
  have hhigh : c * (∫ y in τ..1, s3Weight z₁ y) ≤ ∫ y in τ..1, s3Weight z₂ y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hτ.2
      (((s3Weight_continuous z₁).const_mul c).intervalIntegrable _ _)
      ((s3Weight_continuous z₂).intervalIntegrable _ _) (fun y hy => ?_)
    unfold s3Weight
    dsimp only [c]
    rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
    nlinarith [hy.1]
  have hD1_nn : 0 ≤ s3DefectMass z₁ τ :=
    intervalIntegral.integral_nonneg hτ.1 (fun x _ => s3Weight_nonneg z₁ x)
  have hH1_nn : 0 ≤ ∫ y in τ..1, s3Weight z₁ y :=
    intervalIntegral.integral_nonneg hτ.2 (fun y _ => s3Weight_nonneg z₁ y)
  have hcross : s3DefectMass z₂ τ * (∫ y in τ..1, s3Weight z₁ y) ≤
      s3DefectMass z₁ τ * (∫ y in τ..1, s3Weight z₂ y) := by
    have h1 : s3DefectMass z₂ τ * (∫ y in τ..1, s3Weight z₁ y) ≤
        (c * s3DefectMass z₁ τ) * (∫ y in τ..1, s3Weight z₁ y) :=
      mul_le_mul_of_nonneg_right hlow hH1_nn
    have h2 : s3DefectMass z₁ τ * (c * ∫ y in τ..1, s3Weight z₁ y) ≤
        s3DefectMass z₁ τ * (∫ y in τ..1, s3Weight z₂ y) :=
      mul_le_mul_of_nonneg_left hhigh hD1_nn
    linarith
  linarith

/-- **Unconditional All-`z ≥ 6` Defect Probability Bound (`τ = 0`):**
    Extends `s3_z6_deg6_continuous_defect_prob_bound` from fixed `z = 6` to ALL `z ≥ 6`. -/
theorem tiltedDefectProb_le_of_six_le {z : ℝ} (hz : 6 ≤ z) :
    tiltedDefectProb z 0 ≤ (549286767 : ℝ) / 24795520000 := by
  have hmono := tiltedDefectProb_antitone hz (by constructor <;> norm_num : (0 : ℝ) ∈ Icc (-1) 1)
  rw [tiltedDefectProb_eq_ratio 6 0 ⟨by norm_num, by norm_num⟩] at hmono
  exact le_trans hmono s3_z6_deg6_continuous_defect_prob_bound

/-- **Unconditional All-`z ≥ 8` Defect Probability Bound (`τ = 1/4`):**
    Extends `s3_z8_deg6_continuous_defect_prob_bound` from fixed `z = 8` to ALL `z ≥ 8`. -/
theorem tiltedDefectProb_le_of_eight_le {z : ℝ} (hz : 8 ≤ z) :
    tiltedDefectProb z (1 / 4) ≤ (170993971 : ℝ) / 6085120000 := by
  have hmono := tiltedDefectProb_antitone hz (by constructor <;> norm_num : (1 / 4 : ℝ) ∈ Icc (-1) 1)
  rw [tiltedDefectProb_eq_ratio 8 (1 / 4) ⟨by norm_num, by norm_num⟩] at hmono
  exact le_trans hmono s3_z8_deg6_continuous_defect_prob_bound

/-- Half-trace of link `e` aligned along the normalized direction of its exterior staple `W_e`. -/
noncomputable def alignedHalfReTr (L : ℕ) (hL : 3 ≤ L) (e : Link L) (U : GaugeConfig L) : ℝ :=
  halfReTr (U e * (projToSU2 (stapleSum L hL e (restrictExt e U)))⁻¹)

/-- **Integrated Exterior Conditional Defect Bound on `canonicalWilsonMeasure`:**
    For any measurable exterior event `A ⊆ ExtConfig L e` on which `z₀ ≤ β * ‖W_e(U_ext)‖`
    (with `0 < z₀` and `0 ≤ β`), and any threshold `τ ∈ [-1, 1]`, the joint probability of
    `(U_ext ∈ A) ∧ (alignedHalfReTr e U ≤ τ)` under the canonical 4D Wilson measure satisfies
      `μ_{β, L}(U_ext ∈ A ∧ alignedHalfReTr e U ≤ τ) ≤ tiltedDefectProb z₀ τ * μ_{β, L}^{ext}(A)`.
    This integrates the exact conditional bound over the exterior field configuration without
    applying fixed-`z₀` estimates to weak-staple (`β * ‖W_e‖ < z₀`) configurations. -/
theorem canonicalWilsonMeasure_conditional_defect_bound (L : ℕ) (hL : 3 ≤ L) {β z₀ τ : ℝ}
    (_hβ : 0 ≤ β) (hz₀ : 0 < z₀) (hτ : τ ∈ Icc (-1 : ℝ) 1)
    (e : Link L) {A : Set (ExtConfig L e)} (hA : MeasurableSet A)
    (hstrong : ∀ U_ext ∈ A, z₀ ≤ β * stapleNorm L hL e U_ext) :
    ((canonicalWilsonMeasure L hL β)
        { U : GaugeConfig L | restrictExt e U ∈ A ∧ alignedHalfReTr L hL e U ≤ τ }).toReal ≤
      tiltedDefectProb z₀ τ * ((extMarginal L hL β e) A).toReal := by
  let S : Set (GaugeConfig L) :=
    { U : GaugeConfig L | restrictExt e U ∈ A ∧ alignedHalfReTr L hL e U ≤ τ }
  have hm_ext : Measurable (restrictExt e) :=
    measurable_pi_lambda _ (fun e' => measurable_pi_apply e'.1)
  have hm_aligned : Measurable (alignedHalfReTr L hL e) := by
    unfold alignedHalfReTr
    exact measurable_halfReTr.comp ((measurable_pi_apply e).mul
      ((measurable_projToSU2.comp ((measurable_stapleSum L hL e).comp hm_ext)).inv))
  have hS_meas : MeasurableSet S :=
    (hm_ext hA).inter (measurableSet_Iic.preimage hm_aligned)
  -- Express `μ(S)` via Fubini / disintegration in `lintegral` form
  have hm_w : Measurable (fun U : GaugeConfig L =>
      ENNReal.ofReal (wilsonWeight L hL β U / wilsonZ L hL β)) :=
    ENNReal.measurable_ofReal.comp ((continuous_wilsonWeight L hL β).div_const _).measurable
  have hmeas_ext_dens : Measurable (fun U_ext : ExtConfig L e =>
      ENNReal.ofReal (Real.exp (wilsonActionExt L hL β e U_ext) *
        singleLinkZ L hL β e U_ext / wilsonZ L hL β)) := by
    have hact : Measurable (wilsonActionExt L hL β e) := by
      unfold wilsonActionExt
      refine measurable_const.mul (Finset.measurable_sum _ (fun p _ => ?_))
      exact measurable_halfReTr.comp ((continuous_plaqHolonomy L hL p).measurable.comp
        ((splitLinkEquiv L e).symm.measurable.comp (measurable_const.prodMk measurable_id)))
    exact ENNReal.measurable_ofReal.comp
      (((Real.continuous_exp.measurable.comp hact).mul (measurable_singleLinkZ L hL β e)).div_const _)
  -- Prove the `ℝ≥0∞` inequality `(canonicalWilsonMeasure L hL β) S ≤ tiltedSemicircleMeasure z₀ (Iic τ) * extMarginal A`
  have h_enn : (canonicalWilsonMeasure L hL β) S ≤
      (tiltedSemicircleMeasure z₀) (Iic τ) * (extMarginal L hL β e) A := by
    rw [canonicalWilsonMeasure, withDensity_apply _ hS_meas, ← lintegral_indicator hS_meas]
    rw [← (measurePreserving_splitLinkEquiv L e).symm.lintegral_comp_emb
      (splitLinkEquiv L e).symm.measurableEmbedding]
    have hmeas_prod : Measurable (fun p : SU2Mat × ExtConfig L e =>
        S.indicator (fun U => ENNReal.ofReal (wilsonWeight L hL β U / wilsonZ L hL β))
          ((splitLinkEquiv L e).symm p)) :=
      (hm_w.indicator hS_meas).comp (splitLinkEquiv L e).symm.measurable
    rw [lintegral_prod_symm _ hmeas_prod.aemeasurable]
    rw [extMarginal_eq_withDensity, withDensity_apply _ hA, ← lintegral_indicator hA,
      ← lintegral_const_mul _ (hmeas_ext_dens.indicator hA)]
    refine lintegral_mono (fun U_ext => ?_)
    by_cases hmem : U_ext ∈ A
    · rw [Set.indicator_of_mem hmem]
      -- On `U_ext ∈ A`, `β * stapleNorm e U_ext ≥ z₀ > 0`, so `stapleNorm e U_ext > 0`
      have hbr : z₀ ≤ β * stapleNorm L hL e U_ext := hstrong U_ext hmem
      have hpos : 0 < stapleNorm L hL e U_ext := by
        by_contra hle
        push Not at hle
        have h0 : stapleNorm L hL e U_ext = 0 := le_antisymm hle (stapleNorm_nonneg L hL e U_ext)
        rw [h0, mul_zero] at hbr
        linarith
      -- Relate the inner integral to `singleLinkCondKernel`
      let V := projToSU2 (stapleSum L hL e U_ext)
      let φ : SU2Mat → ℝ := fun u => halfReTr (u * V⁻¹)
      have hφ : Measurable φ := measurable_halfReTr.comp (continuous_mul_const V⁻¹).measurable
      have hinner_eq :
          ∫⁻ u : SU2Mat,
              S.indicator (fun U => ENNReal.ofReal (wilsonWeight L hL β U / wilsonZ L hL β))
                ((splitLinkEquiv L e).symm (u, U_ext)) ∂su2Haar =
            ENNReal.ofReal (Real.exp (wilsonActionExt L hL β e U_ext) *
              singleLinkZ L hL β e U_ext / wilsonZ L hL β) *
            (singleLinkCondKernel L hL β e U_ext) (φ ⁻¹' Iic τ) := by
        rw [singleLinkCondKernel, withDensity_apply _ (hφ measurableSet_Iic),
          ← lintegral_indicator (hφ measurableSet_Iic),
          ← lintegral_const_mul _ (f := (φ ⁻¹' Iic τ).indicator (fun u =>
            ENNReal.ofReal (singleLinkWeight L hL β e U_ext u / singleLinkZ L hL β e U_ext)))
            ((ENNReal.measurable_ofReal.comp
              ((continuous_singleLinkWeight L hL β e U_ext).div_const _).measurable).indicator
                (hφ measurableSet_Iic))]
        refine lintegral_congr (fun u => ?_)
        have hiff : (splitLinkEquiv L e).symm (u, U_ext) ∈ S ↔ u ∈ φ ⁻¹' Iic τ := by
          change insertLink e u U_ext ∈ S ↔ u ∈ φ ⁻¹' Iic τ
          simp only [S, mem_setOf_eq, mem_preimage, mem_Iic,
            restrictExt_insertLink, alignedHalfReTr, insertLink_self, hmem, true_and, φ, V]
        by_cases hu : u ∈ φ ⁻¹' Iic τ
        · have hu' : (splitLinkEquiv L e).symm (u, U_ext) ∈ S := hiff.mpr hu
          rw [Set.indicator_of_mem hu', Set.indicator_of_mem hu]
          change ENNReal.ofReal (wilsonWeight L hL β (insertLink e u U_ext) / wilsonZ L hL β) = _
          have hZ_pos : 0 < wilsonZ L hL β := wilsonZ_pos L hL β
          have hZe_pos : 0 < singleLinkZ L hL β e U_ext := singleLinkZ_pos L hL β e U_ext
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          unfold wilsonWeight singleLinkWeight
          rw [wilsonAction_split, Real.exp_add]
          field_simp [hZe_pos.ne']
        · have hu' : (splitLinkEquiv L e).symm (u, U_ext) ∉ S := mt hiff.mp hu
          rw [Set.indicator_of_notMem hu', Set.indicator_of_notMem hu, mul_zero]
      rw [hinner_eq, mul_comm]
      refine mul_le_mul_left ?_ _
      have hpush : (singleLinkCondKernel L hL β e U_ext) (φ ⁻¹' Iic τ) =
          (tiltedSemicircleMeasure (β * stapleNorm L hL e U_ext)) (Iic τ) := by
        rw [← Measure.map_apply hφ measurableSet_Iic,
          singleLinkCondKernel_map_aligned_halfReTr L hL β e U_ext hpos]
      rw [hpush]
      have hmono_real : tiltedDefectProb (β * stapleNorm L hL e U_ext) τ ≤ tiltedDefectProb z₀ τ :=
        tiltedDefectProb_antitone hbr hτ
      have hne1 : (tiltedSemicircleMeasure (β * stapleNorm L hL e U_ext)) (Iic τ) ≠ ⊤ :=
        measure_ne_top _ _
      have hne2 : (tiltedSemicircleMeasure z₀) (Iic τ) ≠ ⊤ := measure_ne_top _ _
      exact (ENNReal.toReal_le_toReal hne1 hne2).mp hmono_real
    · rw [Set.indicator_of_notMem hmem, mul_zero]
      have hzero : ∀ u : SU2Mat,
          S.indicator (fun U => ENNReal.ofReal (wilsonWeight L hL β U / wilsonZ L hL β))
            ((splitLinkEquiv L e).symm (u, U_ext)) = 0 := by
        intro u
        have hnot : (splitLinkEquiv L e).symm (u, U_ext) ∉ S := by
          simp [S, splitLinkEquiv, restrictExt_insertLink, hmem]
        exact Set.indicator_of_notMem hnot _
      simp_rw [hzero, lintegral_zero]
      exact le_rfl
  have hne_L : (canonicalWilsonMeasure L hL β) S ≠ ⊤ := measure_ne_top _ _
  have hne_R : (tiltedSemicircleMeasure z₀) (Iic τ) * (extMarginal L hL β e) A ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have hreal := (ENNReal.toReal_le_toReal hne_L hne_R).mpr h_enn
  simpa [tiltedDefectProb, ENNReal.toReal_mul] using hreal

/-- **Integrated Strong-Staple `z₀ = 6` (`τ = 0`) Defect Bound on `canonicalWilsonMeasure`:**
    On the exterior strong-staple event `A₆ = { U_ext | 6 ≤ β * ‖W_e(U_ext)‖ }`,
    `μ_{β, L}(U_ext ∈ A₆ ∧ alignedHalfReTr e U ≤ 0) ≤ (549286767 / 24795520000) * μ^{ext}(A₆)`. -/
theorem canonicalWilsonMeasure_strong_staple_defect_bound_z6 (L : ℕ) (hL : 3 ≤ L) {β : ℝ}
    (hβ : 0 ≤ β) (e : Link L) :
    ((canonicalWilsonMeasure L hL β)
        { U : GaugeConfig L |
            6 ≤ β * stapleNorm L hL e (restrictExt e U) ∧ alignedHalfReTr L hL e U ≤ 0 }).toReal ≤
      ((549286767 : ℝ) / 24795520000) *
        ((extMarginal L hL β e) { U_ext | 6 ≤ β * stapleNorm L hL e U_ext }).toReal := by
  let A : Set (ExtConfig L e) := { U_ext | 6 ≤ β * stapleNorm L hL e U_ext }
  have hA : MeasurableSet A :=
    measurableSet_Ici.preimage (measurable_const.mul (measurable_stapleNorm L hL e))
  have h1 := canonicalWilsonMeasure_conditional_defect_bound L hL (z₀ := 6) (τ := 0) hβ
    (by norm_num : (0 : ℝ) < 6) ⟨by norm_num, by norm_num⟩ e hA (fun _ h => h)
  exact le_trans h1 (mul_le_mul_of_nonneg_right (tiltedDefectProb_le_of_six_le le_rfl)
    ENNReal.toReal_nonneg)

/-- **Integrated Strong-Staple `z₀ = 8` (`τ = 1/4`) Defect Bound on `canonicalWilsonMeasure`:**
    On the exterior strong-staple event `A₈ = { U_ext | 8 ≤ β * ‖W_e(U_ext)‖ }`,
    `μ_{β, L}(U_ext ∈ A₈ ∧ alignedHalfReTr e U ≤ 1/4) ≤ (170993971 / 6085120000) * μ^{ext}(A₈)`. -/
theorem canonicalWilsonMeasure_strong_staple_defect_bound_z8 (L : ℕ) (hL : 3 ≤ L) {β : ℝ}
    (hβ : 0 ≤ β) (e : Link L) :
    ((canonicalWilsonMeasure L hL β)
        { U : GaugeConfig L |
            8 ≤ β * stapleNorm L hL e (restrictExt e U) ∧ alignedHalfReTr L hL e U ≤ 1 / 4 }).toReal ≤
      ((170993971 : ℝ) / 6085120000) *
        ((extMarginal L hL β e) { U_ext | 8 ≤ β * stapleNorm L hL e U_ext }).toReal := by
  let A : Set (ExtConfig L e) := { U_ext | 8 ≤ β * stapleNorm L hL e U_ext }
  have hA : MeasurableSet A :=
    measurableSet_Ici.preimage (measurable_const.mul (measurable_stapleNorm L hL e))
  have h1 := canonicalWilsonMeasure_conditional_defect_bound L hL (z₀ := 8) (τ := 1 / 4) hβ
    (by norm_num : (0 : ℝ) < 8) ⟨by norm_num, by norm_num⟩ e hA (fun _ h => h)
  exact le_trans h1 (mul_le_mul_of_nonneg_right (tiltedDefectProb_le_of_eight_le le_rfl)
    ENNReal.toReal_nonneg)

end MathIR.YM.CanonicalSU2Wilson

-- Explicit axiom audit on all headline theorems
#print axioms MathIR.YM.CanonicalSU2Wilson.su2Haar_map_halfReTr
#print axioms MathIR.YM.CanonicalSU2Wilson.su2Haar_integral_comp_halfReTr
#print axioms MathIR.YM.CanonicalSU2Wilson.su2Haar_integral_poly_halfReTr
#print axioms MathIR.YM.CanonicalSU2Wilson.weyl_even_moment_eq_catalan
#print axioms MathIR.YM.CanonicalSU2Wilson.su2Haar_integral_poly_eq_catalan_sum
#print axioms MathIR.YM.CanonicalSU2Wilson.su2Haar_map_toQuatSU2_eq_canonicalHaarSU2
#print axioms MathIR.YM.CanonicalSU2Wilson.hasWeylSemicircleLaw_canonicalHaarSU2
#print axioms MathIR.YM.CanonicalSU2Wilson.plaq_links_pairwise_distinct
#print axioms MathIR.YM.CanonicalSU2Wilson.wilsonZ_pos
#print axioms MathIR.YM.CanonicalSU2Wilson.wilsonAction_gauge_invariant
#print axioms MathIR.YM.CanonicalSU2Wilson.prodHaar_gauge_invariant
#print axioms MathIR.YM.CanonicalSU2Wilson.canonicalWilsonMeasure_gauge_invariant
#print axioms MathIR.YM.CanonicalSU2Wilson.wilsonAction_split
#print axioms MathIR.YM.CanonicalSU2Wilson.canonicalWilsonMeasure_disintegrate_lintegral
#print axioms MathIR.YM.CanonicalSU2Wilson.canonicalWilsonMeasure_disintegrate_integral
#print axioms MathIR.YM.CanonicalSU2Wilson.singleLinkCondKernel_eq_su2Haar_of_staple_zero
#print axioms MathIR.YM.CanonicalSU2Wilson.singleLinkCondKernel_map_aligned_halfReTr
#print axioms MathIR.YM.CanonicalSU2Wilson.tiltedDefectProb_antitone
#print axioms MathIR.YM.CanonicalSU2Wilson.tiltedDefectProb_le_of_six_le
#print axioms MathIR.YM.CanonicalSU2Wilson.tiltedDefectProb_le_of_eight_le
#print axioms MathIR.YM.CanonicalSU2Wilson.canonicalWilsonMeasure_conditional_defect_bound
#print axioms MathIR.YM.CanonicalSU2Wilson.canonicalWilsonMeasure_strong_staple_defect_bound_z6
#print axioms MathIR.YM.CanonicalSU2Wilson.canonicalWilsonMeasure_strong_staple_defect_bound_z8
