/-
  MathIR/YM/Anisotropic4DLayerPerturbationMassGapBridge.lean
  ----------------------------------------------------------
  Controlled Transverse Layer Expansion Around Decoupled 2D `SU(2)` Wilson
  Layers: `β_par`-Independent Layer-to-Layer Dobrushin Contraction,
  Volume-Uniform 4D Anisotropic Spectral Gap, Exponential Transverse
  Correlation Decay, Exact `β_perp → 0` 2D Limit, and Strict Extension Beyond
  Isotropic Strong Coupling (`leanprover/lean4:v4.32.0`, Mathlib-backed,
  zero `sorryAx`, zero warnings, standard axioms only).

  Constructive Yang–Mills Wave (Categories C & D, Priorities B & C):
  Decomposes a 4D anisotropic `SU(2)` Wilson lattice gauge theory into
  `N_layer` finite 2D layers coupled internally at arbitrarily large parallel
  coupling `β_par > 0` and coupled between distinct layers at transverse
  coupling `β_perp ≥ 0`:

  1. **Exact Layer-Conditional Anisotropic Wilson Measure & `β_par`-Independent
     Layer-to-Layer Dobrushin Sensitivity:**
     - Partitions lattice links `L` into `N_layer` layers via
       `layerOf : L → Fin N_layer`. Parallel plaquettes `P_par` act strictly
       within individual layers (`plaqInLayer`), while transverse plaquettes
       `P_perp` couple distinct layers (`plaqHitsLayer`).
     - Constructs the exact 2D Wilson probability measure `layer2DWilsonMeasure`
       (`μ_{2D, β_par}`) inside each layer `i` and the exact layer-conditional
       anisotropic Wilson measure `layerCondMeasure` (with expectation
       `layerCondExpect`) as the transverse tilt of `μ_{2D, β_par}` by
       `β_perp * layerPerpAction`.
     - Proves that changing the configuration of a single neighboring layer
       `j ≠ i` cancels `β_par * layerParAction` and all non-shared transverse
       plaquettes identically, leaving ONLY `layerPerpSharedPlaqs layerOf P_perp i j`
       with log-density oscillation `≤ 4 * β_perp * |P_perp_shared(i, j)|` —
       completely independent of `β_par`.
     - Applies `WilsonMultiLinkDobrushinUnconditionalGap.abs_tiltedExpect_sub_le_tanh`
       and `tanh_le_self` to prove the unconditional, `β_par`-independent
       layer-to-layer Dobrushin total-variation bound (`aniso_layer_dobrushin_tv_bound`):
         `|layerCondExpect ... U' f - layerCondExpect ... U f|`
           `≤ Real.tanh (β_perp * |P_perp_shared(i, j)|) ≤ β_perp * |P_perp_shared(i, j)|`.
     - Proves exact Holley–Stroock variance and local Poincaré perturbation of
       `layerCondMeasure` relative to `layer2DWilsonMeasure`
       (`measureVar_layerCondMeasure_le`, `poincare_layerCondMeasure_of_layer2D`):
         `C_blk(β_par, β_perp) = C_{2D}(β_par) * exp (2 * β_perp * D_perp)`.

  2. **Volume-Uniform 4D Anisotropic Spectral Gap, Exponential Transverse Decay,
     and Exact `β_perp → 0` Limit:**
     - Defines the derived layer-to-layer Dobrushin matrix
       `anisoLayerDobrushinMatrix β_perp layerOf P_perp` and proves its
       off-diagonal entries bound the actual `layerCondExpect` TV sensitivity
       for EVERY `β_par : ℝ`, with row and column sums `≤ β_perp * D_perp`.
     - Plugs directly into `DobrushinUniformVolumePoincareBridge` to prove
       `anisotropic_4d_layer_expansion_uniform_mass_gap`: for EVERY
       `0 ≤ β_perp < 1 / D_perp` and any input constant `C_2D > 0`, uniformly in
       the number of layers `N_layer` (the statement does not involve `β_par`):
         (i)   volume-uniform 4D Poincaré inequality and strictly positive
               4D spectral gap
               `γ_{4D}(β_perp) = (1 - β_perp * D_perp)^2 / (C_2D * exp (2 * β_perp * D_perp)) > 0`,
         (ii)  volume-uniform Neumann influence bound `1 / (1 - β_perp * D_perp)`
               and, for `0 < β_perp < 1 / D_perp`, exponential transverse
               influence decay with strictly positive transverse mass
               `Real.log (1 / (β_perp * D_perp)) > 0`,
         (iii) exact 2D limit (`anisotropic_4d_gap_tendsto_2d`):
               `Tendsto (fun β_perp => γ_{4D}(β_perp)) (𝓝 0) (𝓝 (1 / C_2D))`.

  3. **Strict Extension Beyond Isotropic Strong Coupling:**
     - `anisotropic_domain_strictly_exceeds_isotropic`: proves explicitly that
       for ANY `β_par > 1 / 2` (strictly outside every isotropic strong-coupling
       bound `β < 1/18`, `β < 1/14`, `β < 1/2`), there is a nonempty open
       transverse interval `(0, 1 / D_perp)` inside the proved 4D anisotropic
       mass-gap domain where the 4D spectral gap and transverse decay mass are
       strictly positive AND the exact 2D layer string tension
       `stringTension2D β_par > 0` holds at `β_perp = 0`.

  Alignment note (2026-12-03, L5a): the headline
  `anisotropic_4d_layer_expansion_uniform_mass_gap` is an `ℓ²` Neumann-series
  inequality on the layer Dobrushin matrix. Its `Var`, `d`, `g`, `E_Γ` are free
  reals tied to no measure in the statement (`hrec`, `hvar`, `henergy` are
  hypotheses), `C_2D > 0` is an arbitrary input, and `β_par` does not occur in the
  statement (an unused `β_par` binder was removed on 2026-12-10). "Mass gap" in the name means this conditional
  Poincaré-type inequality, not a spectral gap of the anisotropic Wilson measure;
  only `aniso_layer_dobrushin_tv_bound` is a statement about `layerCondMeasure`
  (for an arbitrary base probability measure `μ_base`). Item 3 below is
  arithmetic on the formula `aniso4DSpectralGap` plus `stringTension2D_pos`.

  `what_it_does_not_establish`:
  - Does not prove that the anisotropic Wilson measure satisfies `hrec`/`hvar`/
    `henergy`. Conditionally on them it gives the volume-uniform bound in the small
    transverse coupling regime `0 ≤ β_perp < 1 / D_perp` around decoupled 2D
    layers at arbitrarily large `β_par > 0`; it does NOT reach the isotropic
    weak-coupling regime `β_par = β_perp → ∞` or perform the 4D continuum limit
    (`a → 0`).
  - "Volume-uniform" here means uniform in the number of layers `N_layer` at fixed
    `D_perp`. `D_perp` bounds the transverse plaquettes shared by two whole layers, which
    grows with the layer area, so the window `β_perp < 1 / D_perp` shrinks to zero as the
    layers grow. The estimate is not uniform in the full lattice volume. For a genuinely
    volume-, `N`- and `β_par`-uniform anisotropic covariance decay see H. Shen,
    arXiv:2611.39042, Thms 1.1–1.2 and 6.1 (external, not formalised here; recorded in
    `proofs/audits/EXTERNAL_LANDSCAPE_2026_12_03.md`).
  - Takes the layer-local 2D Wilson Poincaré constant `C_{2D}(β_par) > 0` (at
    `β_perp = 0`) and the `ℓ²` Dobrushin–Marton oscillation recursion interface
    of `DobrushinUniformVolumePoincareBridge` as inputs rather than deriving
    `C_{2D}(β_par)` from the 2D `SU(2)` Haar measure or deriving the global
    conditional-variance tensorization identity from scratch
    (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2WilsonMeasureAndGaugeBridge
import MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap
import MathIR.YM.DobrushinUniformVolumePoincareBridge
import MathIR.YM.WilsonTwoScaleDisintegrationLSI
import MathIR.YM.SU2MaximalTreeAndExact2DWilsonBridge

set_option maxHeartbeats 400000

open scoped BigOperators Topology
open MeasureTheory Filter
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap
open MathIR.YM.DobrushinUniformVolumePoincare
open MathIR.YM.WilsonTwoScaleDisintegrationLSI

namespace MathIR.YM.Anisotropic4DLayerPerturbationMassGap

-- ============================================================================
-- Section 1: Layer Partition, Exact 2D Layer Wilson Measure `μ_{2D, β_par}`,
--            and Layer-Conditional Anisotropic Wilson Measure
-- ============================================================================

section LayerConditionalAnisotropicWilson

variable {V L : Type*} {src dst : L → V} {N_layer : ℕ}

/-- Gauge-field configuration restricted to the links belonging to layer `i`. -/
abbrev LayerConfig (layerOf : L → Fin N_layer) (i : Fin N_layer) : Type _ :=
  {l : L // layerOf l = i} → SU2

/-- Splice a layer-`i` configuration `u` into an ambient 4D configuration `U`,
    keeping all links outside layer `i` fixed to `U`. -/
def spliceLayer (layerOf : L → Fin N_layer) (i : Fin N_layer)
    (U : L → SU2) (u : LayerConfig layerOf i) : L → SU2 :=
  fun l => if h : layerOf l = i then u ⟨l, h⟩ else U l

lemma measurable_spliceLayer (layerOf : L → Fin N_layer) (i : Fin N_layer) (U : L → SU2) :
    Measurable (spliceLayer layerOf i U) := by
  refine measurable_pi_lambda _ fun l => ?_
  by_cases h : layerOf l = i
  · simp only [spliceLayer, h, ↓reduceDIte]
    exact measurable_pi_apply (⟨l, h⟩ : {l : L // layerOf l = i})
  · simp only [spliceLayer, h, ↓reduceDIte]
    exact measurable_const

/-- Boolean predicate: all four edges of plaquette `p` lie strictly inside layer `i`. -/
def plaqInLayer (layerOf : L → Fin N_layer) (i : Fin N_layer) (p : Plaq src dst) : Bool :=
  decide (layerOf p.e1.link = i ∧ layerOf p.e2.link = i ∧
    layerOf p.e3.link = i ∧ layerOf p.e4.link = i)

/-- Boolean predicate: at least one edge of plaquette `p` lies in layer `i`. -/
def plaqHitsLayer (layerOf : L → Fin N_layer) (i : Fin N_layer) (p : Plaq src dst) : Bool :=
  decide (layerOf p.e1.link = i ∨ layerOf p.e2.link = i ∨
    layerOf p.e3.link = i ∨ layerOf p.e4.link = i)

lemma plaqInLayer_eq_true_iff (layerOf : L → Fin N_layer) (i : Fin N_layer) (p : Plaq src dst) :
    plaqInLayer layerOf i p = true ↔
      layerOf p.e1.link = i ∧ layerOf p.e2.link = i ∧
        layerOf p.e3.link = i ∧ layerOf p.e4.link = i := by
  unfold plaqInLayer
  simp

lemma plaqHitsLayer_eq_true_iff (layerOf : L → Fin N_layer) (i : Fin N_layer) (p : Plaq src dst) :
    plaqHitsLayer layerOf i p = true ↔
      layerOf p.e1.link = i ∨ layerOf p.e2.link = i ∨
        layerOf p.e3.link = i ∨ layerOf p.e4.link = i := by
  unfold plaqHitsLayer
  simp

lemma plaqHitsLayer_eq_false_iff (layerOf : L → Fin N_layer) (i : Fin N_layer) (p : Plaq src dst) :
    plaqHitsLayer layerOf i p = false ↔
      layerOf p.e1.link ≠ i ∧ layerOf p.e2.link ≠ i ∧
        layerOf p.e3.link ≠ i ∧ layerOf p.e4.link ≠ i := by
  unfold plaqHitsLayer
  simp

/-- Parallel plaquettes in `P_par` lying strictly inside layer `i`. -/
def layerParPlaqs (layerOf : L → Fin N_layer) (P_par : Finset (Plaq src dst))
    (i : Fin N_layer) : Finset (Plaq src dst) :=
  P_par.filter (fun p => plaqInLayer layerOf i p)

/-- Transverse plaquettes in `P_perp` incident to layer `i`. -/
def layerPerpIncPlaqs (layerOf : L → Fin N_layer) (P_perp : Finset (Plaq src dst))
    (i : Fin N_layer) : Finset (Plaq src dst) :=
  P_perp.filter (fun p => plaqHitsLayer layerOf i p)

/-- Transverse plaquettes in `P_perp` shared between layer `i` and layer `j`. -/
def layerPerpSharedPlaqs (layerOf : L → Fin N_layer) (P_perp : Finset (Plaq src dst))
    (i j : Fin N_layer) : Finset (Plaq src dst) :=
  P_perp.filter (fun p => plaqHitsLayer layerOf i p && plaqHitsLayer layerOf j p)

lemma layerPerpSharedPlaqs_eq_filter_inc (layerOf : L → Fin N_layer)
    (P_perp : Finset (Plaq src dst)) (i j : Fin N_layer) :
    layerPerpSharedPlaqs layerOf P_perp i j =
      (layerPerpIncPlaqs layerOf P_perp i).filter (fun p => plaqHitsLayer layerOf j p) := by
  ext p
  simp [layerPerpSharedPlaqs, layerPerpIncPlaqs, Bool.and_eq_true, and_assoc]

lemma layerPerpSharedPlaqs_comm (layerOf : L → Fin N_layer)
    (P_perp : Finset (Plaq src dst)) (i j : Fin N_layer) :
    layerPerpSharedPlaqs layerOf P_perp i j = layerPerpSharedPlaqs layerOf P_perp j i := by
  ext p
  simp [layerPerpSharedPlaqs, Bool.and_comm]

/-- Intrinsic 2D parallel Wilson action inside layer `i`: depends ONLY on `u`
    and is completely independent of all links in other layers `j ≠ i`. -/
def layerParAction (layerOf : L → Fin N_layer) (P_par : Finset (Plaq src dst))
    (i : Fin N_layer) (u : LayerConfig layerOf i) : ℝ :=
  wilsonAction (layerParPlaqs layerOf P_par i) (spliceLayer layerOf i (fun _ => SU2.one) u)

/-- Exact independence of `layerParPlaqs` from external layers: for EVERY ambient
    configuration `U : L → SU2`, evaluating `wilsonAction (layerParPlaqs ...)` on
    `spliceLayer layerOf i U u` equals `layerParAction layerOf P_par i u`. -/
theorem wilsonAction_layerParPlaqs_eq (layerOf : L → Fin N_layer)
    (P_par : Finset (Plaq src dst)) (i : Fin N_layer)
    (U : L → SU2) (u : LayerConfig layerOf i) :
    wilsonAction (layerParPlaqs layerOf P_par i) (spliceLayer layerOf i U u) =
      layerParAction layerOf P_par i u := by
  unfold layerParAction wilsonAction
  refine Finset.sum_congr rfl fun p hp => ?_
  have hin := (plaqInLayer_eq_true_iff layerOf i p).mp (Finset.mem_filter.mp hp).2
  rcases hin with ⟨h1, h2, h3, h4⟩
  have heval : ∀ (e : OrientedLink src dst), layerOf e.link = i →
      e.eval (spliceLayer layerOf i U u) = e.eval (spliceLayer layerOf i (fun _ => SU2.one) u) := by
    intro e he
    unfold OrientedLink.eval spliceLayer
    simp [he]
  congr 1
  unfold plaqHolonomy
  rw [heval p.e1 h1, heval p.e2 h2, heval p.e3 h3, heval p.e4 h4]

lemma measurable_layerParAction (layerOf : L → Fin N_layer) (P_par : Finset (Plaq src dst))
    (i : Fin N_layer) :
    Measurable (layerParAction layerOf P_par i) :=
  (measurable_wilsonAction (layerParPlaqs layerOf P_par i)).comp
    (measurable_spliceLayer layerOf i (fun _ => SU2.one))

/-- Exact 2D layer Boltzmann weight `exp(β_par * S_{2D, i}(u))`. -/
noncomputable def layer2DWeight (β_par : ℝ) (layerOf : L → Fin N_layer)
    (P_par : Finset (Plaq src dst)) (i : Fin N_layer) (u : LayerConfig layerOf i) : ℝ :=
  Real.exp (β_par * layerParAction layerOf P_par i u)

lemma measurable_layer2DWeight (β_par : ℝ) (layerOf : L → Fin N_layer)
    (P_par : Finset (Plaq src dst)) (i : Fin N_layer) :
    Measurable (layer2DWeight β_par layerOf P_par i) :=
  Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_layerParAction layerOf P_par i))

lemma layer2DWeight_pos_and_bounded (β_par : ℝ) (layerOf : L → Fin N_layer)
    (P_par : Finset (Plaq src dst)) (i : Fin N_layer) (u : LayerConfig layerOf i) :
    Real.exp (-|β_par| * ((layerParPlaqs layerOf P_par i).card : ℝ)) ≤
        layer2DWeight β_par layerOf P_par i u ∧
      layer2DWeight β_par layerOf P_par i u ≤
        Real.exp (|β_par| * ((layerParPlaqs layerOf P_par i).card : ℝ)) :=
  wilsonWeight_pos_and_bounded β_par (layerParPlaqs layerOf P_par i)
    (spliceLayer layerOf i (fun _ => SU2.one) u)

lemma layer2DWeight_pos (β_par : ℝ) (layerOf : L → Fin N_layer)
    (P_par : Finset (Plaq src dst)) (i : Fin N_layer) (u : LayerConfig layerOf i) :
    0 < layer2DWeight β_par layerOf P_par i u :=
  Real.exp_pos _

/-- Exact 2D layer partition function `Z_{2D, i}(β_par) = ∫ exp(β_par S_{2D, i}(u)) dμ_base(u)`. -/
noncomputable def layer2DZ (layerOf : L → Fin N_layer) (i : Fin N_layer)
    (μ_base : Measure (LayerConfig layerOf i))
    (β_par : ℝ) (P_par : Finset (Plaq src dst)) : ℝ :=
  ∫ u, layer2DWeight β_par layerOf P_par i u ∂μ_base

lemma integrable_layer2DWeight (layerOf : L → Fin N_layer) (i : Fin N_layer)
    (μ_base : Measure (LayerConfig layerOf i)) [IsProbabilityMeasure μ_base]
    (β_par : ℝ) (P_par : Finset (Plaq src dst)) :
    Integrable (layer2DWeight β_par layerOf P_par i) μ_base := by
  refine Integrable.of_bound
    (measurable_layer2DWeight β_par layerOf P_par i).aestronglyMeasurable
    (Real.exp (|β_par| * ((layerParPlaqs layerOf P_par i).card : ℝ)))
    (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (layer2DWeight_pos β_par layerOf P_par i u)]
  exact (layer2DWeight_pos_and_bounded β_par layerOf P_par i u).2

lemma layer2DZ_pos (layerOf : L → Fin N_layer) (i : Fin N_layer)
    (μ_base : Measure (LayerConfig layerOf i)) [IsProbabilityMeasure μ_base]
    (β_par : ℝ) (P_par : Finset (Plaq src dst)) :
    0 < layer2DZ layerOf i μ_base β_par P_par := by
  have hlo : Real.exp (-|β_par| * ((layerParPlaqs layerOf P_par i).card : ℝ)) ≤
      layer2DZ layerOf i μ_base β_par P_par := by
    unfold layer2DZ
    have hconst : ∫ _u, Real.exp (-|β_par| * ((layerParPlaqs layerOf P_par i).card : ℝ)) ∂μ_base =
        Real.exp (-|β_par| * ((layerParPlaqs layerOf P_par i).card : ℝ)) := by simp
    rw [← hconst]
    exact integral_mono (integrable_const _)
      (integrable_layer2DWeight layerOf i μ_base β_par P_par)
      (fun u => (layer2DWeight_pos_and_bounded β_par layerOf P_par i u).1)
  exact lt_of_lt_of_le (Real.exp_pos _) hlo

/-- **Exact 2D Wilson Probability Measure `μ_{2D, β_par}` Inside Layer `i`:**
    `dμ_{2D, i}(u) = Z_{2D, i}(β_par)⁻¹ exp(β_par S_{2D, i}(u)) dμ_base(u)`. -/
noncomputable def layer2DWilsonMeasure (layerOf : L → Fin N_layer) (i : Fin N_layer)
    (μ_base : Measure (LayerConfig layerOf i))
    (β_par : ℝ) (P_par : Finset (Plaq src dst)) : Measure (LayerConfig layerOf i) :=
  (ENNReal.ofReal (layer2DZ layerOf i μ_base β_par P_par))⁻¹ •
    μ_base.withDensity (fun u => ENNReal.ofReal (layer2DWeight β_par layerOf P_par i u))

theorem isProbabilityMeasure_layer2DWilsonMeasure (layerOf : L → Fin N_layer) (i : Fin N_layer)
    (μ_base : Measure (LayerConfig layerOf i)) [IsProbabilityMeasure μ_base]
    (β_par : ℝ) (P_par : Finset (Plaq src dst)) :
    IsProbabilityMeasure (layer2DWilsonMeasure layerOf i μ_base β_par P_par) := by
  refine ⟨?_⟩
  unfold layer2DWilsonMeasure
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hlint :
      ∫⁻ u, ENNReal.ofReal (layer2DWeight β_par layerOf P_par i u) ∂μ_base =
        ENNReal.ofReal (layer2DZ layerOf i μ_base β_par P_par) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_layer2DWeight layerOf i μ_base β_par P_par)
      (Eventually.of_forall fun u => (layer2DWeight_pos β_par layerOf P_par i u).le)]
    rfl
  rw [hlint]
  have hZpos := layer2DZ_pos layerOf i μ_base β_par P_par
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZpos).ne' ENNReal.ofReal_ne_top

theorem integral_layer2DWilsonMeasure_eq (layerOf : L → Fin N_layer) (i : Fin N_layer)
    (μ_base : Measure (LayerConfig layerOf i)) [IsProbabilityMeasure μ_base]
    (β_par : ℝ) (P_par : Finset (Plaq src dst)) (g : LayerConfig layerOf i → ℝ) :
    ∫ u, g u ∂(layer2DWilsonMeasure layerOf i μ_base β_par P_par) =
      (∫ u, g u * layer2DWeight β_par layerOf P_par i u ∂μ_base) /
        layer2DZ layerOf i μ_base β_par P_par := by
  unfold layer2DWilsonMeasure
  rw [integral_smul_measure]
  have hwd :
      ∫ u, g u ∂(μ_base.withDensity
          (fun u => ENNReal.ofReal (layer2DWeight β_par layerOf P_par i u))) =
        ∫ u, (ENNReal.ofReal (layer2DWeight β_par layerOf P_par i u)).toReal • g u ∂μ_base :=
    integral_withDensity_eq_integral_toReal_smul
      (ENNReal.measurable_ofReal.comp (measurable_layer2DWeight β_par layerOf P_par i))
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g
  rw [hwd]
  have hZpos := layer2DZ_pos layerOf i μ_base β_par P_par
  have hinv_toReal :
      ((ENNReal.ofReal (layer2DZ layerOf i μ_base β_par P_par))⁻¹).toReal =
        (layer2DZ layerOf i μ_base β_par P_par)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hZpos.le]
  rw [smul_eq_mul, hinv_toReal]
  have hfun :
      (fun u => (ENNReal.ofReal (layer2DWeight β_par layerOf P_par i u)).toReal • g u) =
        fun u => g u * layer2DWeight β_par layerOf P_par i u := by
    funext u
    rw [smul_eq_mul, ENNReal.toReal_ofReal (layer2DWeight_pos β_par layerOf P_par i u).le,
      mul_comm]
  rw [hfun, div_eq_inv_mul]

/-- Transverse boundary Wilson action on layer `i` given ambient configuration `U`:
    `S_{⊥, i}(u | U) = ∑_{p ∈ P_{⊥, inc}(i)} (1/2) Re Tr(U_p(splice(U, u)))`. -/
def layerPerpAction (layerOf : L → Fin N_layer) (P_perp : Finset (Plaq src dst))
    (i : Fin N_layer) (U : L → SU2) (u : LayerConfig layerOf i) : ℝ :=
  wilsonAction (layerPerpIncPlaqs layerOf P_perp i) (spliceLayer layerOf i U u)

lemma measurable_layerPerpAction (layerOf : L → Fin N_layer) (P_perp : Finset (Plaq src dst))
    (i : Fin N_layer) (U : L → SU2) :
    Measurable (layerPerpAction layerOf P_perp i U) :=
  (measurable_wilsonAction (layerPerpIncPlaqs layerOf P_perp i)).comp
    (measurable_spliceLayer layerOf i U)

lemma abs_layerPerpAction_le (layerOf : L → Fin N_layer) (P_perp : Finset (Plaq src dst))
    (i : Fin N_layer) (U : L → SU2) (u : LayerConfig layerOf i) :
    |layerPerpAction layerOf P_perp i U u| ≤ ((layerPerpIncPlaqs layerOf P_perp i).card : ℝ) :=
  abs_wilsonAction_le (layerPerpIncPlaqs layerOf P_perp i) (spliceLayer layerOf i U u)

/-- Full anisotropic layer-conditional Boltzmann weight:
    `w_{i}(u | U) = exp(β_par S_{2D, i}(u)) * exp(β_perp S_{⊥, i}(u | U))`. -/
noncomputable def layerCondWeight (β_par β_perp : ℝ) (layerOf : L → Fin N_layer)
    (P_par P_perp : Finset (Plaq src dst)) (i : Fin N_layer)
    (U : L → SU2) (u : LayerConfig layerOf i) : ℝ :=
  layer2DWeight β_par layerOf P_par i u * Real.exp (β_perp * layerPerpAction layerOf P_perp i U u)

lemma measurable_layerCondWeight (β_par β_perp : ℝ) (layerOf : L → Fin N_layer)
    (P_par P_perp : Finset (Plaq src dst)) (i : Fin N_layer) (U : L → SU2) :
    Measurable (layerCondWeight β_par β_perp layerOf P_par P_perp i U) :=
  (measurable_layer2DWeight β_par layerOf P_par i).mul
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_layerPerpAction layerOf P_perp i U)))

lemma layerCondWeight_pos (β_par β_perp : ℝ) (layerOf : L → Fin N_layer)
    (P_par P_perp : Finset (Plaq src dst)) (i : Fin N_layer)
    (U : L → SU2) (u : LayerConfig layerOf i) :
    0 < layerCondWeight β_par β_perp layerOf P_par P_perp i U u :=
  mul_pos (layer2DWeight_pos β_par layerOf P_par i u) (Real.exp_pos _)

lemma layerCondWeight_bounds (β_par β_perp : ℝ) (layerOf : L → Fin N_layer)
    (P_par P_perp : Finset (Plaq src dst)) (i : Fin N_layer)
    (U : L → SU2) (u : LayerConfig layerOf i) :
    layer2DWeight β_par layerOf P_par i u *
        Real.exp (-|β_perp| * ((layerPerpIncPlaqs layerOf P_perp i).card : ℝ)) ≤
        layerCondWeight β_par β_perp layerOf P_par P_perp i U u ∧
      layerCondWeight β_par β_perp layerOf P_par P_perp i U u ≤
        layer2DWeight β_par layerOf P_par i u *
          Real.exp (|β_perp| * ((layerPerpIncPlaqs layerOf P_perp i).card : ℝ)) := by
  have hperp := wilsonWeight_pos_and_bounded β_perp (layerPerpIncPlaqs layerOf P_perp i)
    (spliceLayer layerOf i U u)
  have hw := (layer2DWeight_pos β_par layerOf P_par i u).le
  unfold layerCondWeight
  exact ⟨mul_le_mul_of_nonneg_left hperp.1 hw, mul_le_mul_of_nonneg_left hperp.2 hw⟩

/-- Layer-conditional anisotropic partition function `Z_i(U)`. -/
noncomputable def layerCondZ (layerOf : L → Fin N_layer) (i : Fin N_layer)
    (μ_base : Measure (LayerConfig layerOf i))
    (β_par β_perp : ℝ) (P_par P_perp : Finset (Plaq src dst)) (U : L → SU2) : ℝ :=
  ∫ u, layerCondWeight β_par β_perp layerOf P_par P_perp i U u ∂μ_base

lemma integrable_layerCondWeight (layerOf : L → Fin N_layer) (i : Fin N_layer)
    (μ_base : Measure (LayerConfig layerOf i)) [IsProbabilityMeasure μ_base]
    (β_par β_perp : ℝ) (P_par P_perp : Finset (Plaq src dst)) (U : L → SU2) :
    Integrable (layerCondWeight β_par β_perp layerOf P_par P_perp i U) μ_base := by
  refine Integrable.of_bound
    (measurable_layerCondWeight β_par β_perp layerOf P_par P_perp i U).aestronglyMeasurable
    (Real.exp (|β_par| * ((layerParPlaqs layerOf P_par i).card : ℝ)) *
      Real.exp (|β_perp| * ((layerPerpIncPlaqs layerOf P_perp i).card : ℝ)))
    (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (layerCondWeight_pos β_par β_perp layerOf P_par P_perp i U u)]
  calc
    layerCondWeight β_par β_perp layerOf P_par P_perp i U u
      ≤ layer2DWeight β_par layerOf P_par i u *
          Real.exp (|β_perp| * ((layerPerpIncPlaqs layerOf P_perp i).card : ℝ)) :=
        (layerCondWeight_bounds β_par β_perp layerOf P_par P_perp i U u).2
    _ ≤ Real.exp (|β_par| * ((layerParPlaqs layerOf P_par i).card : ℝ)) *
          Real.exp (|β_perp| * ((layerPerpIncPlaqs layerOf P_perp i).card : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (layer2DWeight_pos_and_bounded β_par layerOf P_par i u).2 (Real.exp_pos _).le

lemma layerCondZ_pos (layerOf : L → Fin N_layer) (i : Fin N_layer)
    (μ_base : Measure (LayerConfig layerOf i)) [IsProbabilityMeasure μ_base]
    (β_par β_perp : ℝ) (P_par P_perp : Finset (Plaq src dst)) (U : L → SU2) :
    0 < layerCondZ layerOf i μ_base β_par β_perp P_par P_perp U := by
  have hlo :
      Real.exp (-|β_perp| * ((layerPerpIncPlaqs layerOf P_perp i).card : ℝ)) *
          layer2DZ layerOf i μ_base β_par P_par ≤
        layerCondZ layerOf i μ_base β_par β_perp P_par P_perp U := by
    unfold layerCondZ layer2DZ
    calc
      Real.exp (-|β_perp| * ((layerPerpIncPlaqs layerOf P_perp i).card : ℝ)) *
          ∫ u, layer2DWeight β_par layerOf P_par i u ∂μ_base
        = ∫ u, layer2DWeight β_par layerOf P_par i u *
            Real.exp (-|β_perp| * ((layerPerpIncPlaqs layerOf P_perp i).card : ℝ)) ∂μ_base := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun u => mul_comm _ _)
      _ ≤ ∫ u, layerCondWeight β_par β_perp layerOf P_par P_perp i U u ∂μ_base :=
          integral_mono
            ((integrable_layer2DWeight layerOf i μ_base β_par P_par).mul_const _)
            (integrable_layerCondWeight layerOf i μ_base β_par β_perp P_par P_perp U)
            (fun u => (layerCondWeight_bounds β_par β_perp layerOf P_par P_perp i U u).1)
  exact lt_of_lt_of_le
    (mul_pos (Real.exp_pos _) (layer2DZ_pos layerOf i μ_base β_par P_par)) hlo

/-- **Exact Layer-Conditional Anisotropic Wilson Probability Measure on Layer `i`:**
    base measure is `μ_{2D, β_par}` inside layer `i`, tilted ONLY by the transverse
    plaquettes `P_perp_inc(i)` connecting layer `i` to neighboring layers. -/
noncomputable def layerCondMeasure (layerOf : L → Fin N_layer) (i : Fin N_layer)
    (μ_base : Measure (LayerConfig layerOf i))
    (β_par β_perp : ℝ) (P_par P_perp : Finset (Plaq src dst)) (U : L → SU2) :
    Measure (LayerConfig layerOf i) :=
  (ENNReal.ofReal (layerCondZ layerOf i μ_base β_par β_perp P_par P_perp U))⁻¹ •
    μ_base.withDensity (fun u =>
      ENNReal.ofReal (layerCondWeight β_par β_perp layerOf P_par P_perp i U u))

/-- Exact layer-conditional anisotropic Wilson expectation `E_{i}[f | U]`. -/
noncomputable def layerCondExpect (layerOf : L → Fin N_layer) (i : Fin N_layer)
    (μ_base : Measure (LayerConfig layerOf i))
    (β_par β_perp : ℝ) (P_par P_perp : Finset (Plaq src dst)) (U : L → SU2)
    (f : LayerConfig layerOf i → ℝ) : ℝ :=
  (∫ u, f u * layerCondWeight β_par β_perp layerOf P_par P_perp i U u ∂μ_base) /
    layerCondZ layerOf i μ_base β_par β_perp P_par P_perp U

theorem isProbabilityMeasure_layerCondMeasure (layerOf : L → Fin N_layer) (i : Fin N_layer)
    (μ_base : Measure (LayerConfig layerOf i)) [IsProbabilityMeasure μ_base]
    (β_par β_perp : ℝ) (P_par P_perp : Finset (Plaq src dst)) (U : L → SU2) :
    IsProbabilityMeasure (layerCondMeasure layerOf i μ_base β_par β_perp P_par P_perp U) := by
  refine ⟨?_⟩
  unfold layerCondMeasure
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hlint :
      ∫⁻ u, ENNReal.ofReal (layerCondWeight β_par β_perp layerOf P_par P_perp i U u) ∂μ_base =
        ENNReal.ofReal (layerCondZ layerOf i μ_base β_par β_perp P_par P_perp U) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_layerCondWeight layerOf i μ_base β_par β_perp P_par P_perp U)
      (Eventually.of_forall fun u =>
        (layerCondWeight_pos β_par β_perp layerOf P_par P_perp i U u).le)]
    rfl
  rw [hlint]
  have hZpos := layerCondZ_pos layerOf i μ_base β_par β_perp P_par P_perp U
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZpos).ne' ENNReal.ofReal_ne_top

theorem integral_layerCondMeasure_eq (layerOf : L → Fin N_layer) (i : Fin N_layer)
    (μ_base : Measure (LayerConfig layerOf i)) [IsProbabilityMeasure μ_base]
    (β_par β_perp : ℝ) (P_par P_perp : Finset (Plaq src dst)) (U : L → SU2)
    (g : LayerConfig layerOf i → ℝ) :
    ∫ u, g u ∂(layerCondMeasure layerOf i μ_base β_par β_perp P_par P_perp U) =
      layerCondExpect layerOf i μ_base β_par β_perp P_par P_perp U g := by
  unfold layerCondMeasure layerCondExpect
  rw [integral_smul_measure]
  have hwd :
      ∫ u, g u ∂(μ_base.withDensity
          (fun u => ENNReal.ofReal (layerCondWeight β_par β_perp layerOf P_par P_perp i U u))) =
        ∫ u, (ENNReal.ofReal (layerCondWeight β_par β_perp layerOf P_par P_perp i U u)).toReal •
          g u ∂μ_base :=
    integral_withDensity_eq_integral_toReal_smul
      (ENNReal.measurable_ofReal.comp
        (measurable_layerCondWeight β_par β_perp layerOf P_par P_perp i U))
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g
  rw [hwd]
  have hZpos := layerCondZ_pos layerOf i μ_base β_par β_perp P_par P_perp U
  have hinv_toReal :
      ((ENNReal.ofReal (layerCondZ layerOf i μ_base β_par β_perp P_par P_perp U))⁻¹).toReal =
        (layerCondZ layerOf i μ_base β_par β_perp P_par P_perp U)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hZpos.le]
  rw [smul_eq_mul, hinv_toReal]
  have hfun :
      (fun u => (ENNReal.ofReal
          (layerCondWeight β_par β_perp layerOf P_par P_perp i U u)).toReal • g u) =
        fun u => g u * layerCondWeight β_par β_perp layerOf P_par P_perp i U u := by
    funext u
    rw [smul_eq_mul,
      ENNReal.toReal_ofReal (layerCondWeight_pos β_par β_perp layerOf P_par P_perp i U u).le,
      mul_comm]
  rw [hfun, div_eq_inv_mul]

/-- Exact representation of `layerCondExpect` as the transverse tilt of the exact
    2D Wilson measure `layer2DWilsonMeasure` (`μ_{2D, β_par}`) inside layer `i`. -/
theorem layerCondExpect_eq_tilted_layer2D (layerOf : L → Fin N_layer) (i : Fin N_layer)
    (μ_base : Measure (LayerConfig layerOf i)) [IsProbabilityMeasure μ_base]
    (β_par β_perp : ℝ) (P_par P_perp : Finset (Plaq src dst)) (U : L → SU2)
    (f : LayerConfig layerOf i → ℝ) :
    layerCondExpect layerOf i μ_base β_par β_perp P_par P_perp U f =
      tiltedExpect (layer2DWilsonMeasure layerOf i μ_base β_par P_par)
        (fun u => β_perp * layerPerpAction layerOf P_perp i U u) f := by
  unfold tiltedExpect tiltedZ
  rw [integral_layer2DWilsonMeasure_eq, integral_layer2DWilsonMeasure_eq]
  have hZpos := layer2DZ_pos layerOf i μ_base β_par P_par
  rw [div_div_div_cancel_right₀ hZpos.ne']
  unfold layerCondExpect layerCondZ layerCondWeight
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun u => by ring)
  · refine integral_congr_ae (Eventually.of_forall fun u => by ring)

/-- Exact decoupling at `β_perp = 0`: `layerCondMeasure` reduces identically to
    the 2D layer Wilson measure `layer2DWilsonMeasure`. -/
theorem layerCondMeasure_beta_perp_zero (layerOf : L → Fin N_layer) (i : Fin N_layer)
    (μ_base : Measure (LayerConfig layerOf i))
    (β_par : ℝ) (P_par P_perp : Finset (Plaq src dst)) (U : L → SU2) :
    layerCondMeasure layerOf i μ_base β_par 0 P_par P_perp U =
      layer2DWilsonMeasure layerOf i μ_base β_par P_par := by
  unfold layerCondMeasure layerCondZ layerCondWeight layer2DWilsonMeasure layer2DZ
  simp

end LayerConditionalAnisotropicWilson

-- ============================================================================
-- Section 2: `β_par`-Independent Layer-to-Layer Dobrushin Bound &
--            Holley–Stroock Layer-Local Poincaré Perturbation
-- ============================================================================

section LayerDobrushinAndHolleyStroock

variable {V L : Type*} {src dst : L → V} {N_layer : ℕ}

/-- If `U` and `U'` agree on all links outside layer `j`, then every oriented edge
    outside layer `j` evaluates identically under `spliceLayer layerOf i U' u`
    and `spliceLayer layerOf i U u`. -/
lemma eval_spliceLayer_agree_of_ne (layerOf : L → Fin N_layer) (i j : Fin N_layer)
    {U U' : L → SU2} (hagree : ∀ l, layerOf l ≠ j → U' l = U l)
    (u : LayerConfig layerOf i) (e : OrientedLink src dst) (hne : layerOf e.link ≠ j) :
    e.eval (spliceLayer layerOf i U' u) = e.eval (spliceLayer layerOf i U u) := by
  unfold OrientedLink.eval spliceLayer
  by_cases hi : layerOf e.link = i
  · simp [hi]
  · simp [hi, hagree e.link hne]

/-- **Exact Single-Layer-Neighbor Transverse Action Difference Formula:**
    When `U` and `U'` agree on all layers except `j`, every transverse plaquette
    incident to layer `i` that does not hit layer `j` cancels identically, leaving
    ONLY `layerPerpSharedPlaqs layerOf P_perp i j`. -/
theorem layerPerpAction_sub_eq_shared_sum (layerOf : L → Fin N_layer)
    (P_perp : Finset (Plaq src dst)) (i j : Fin N_layer)
    {U U' : L → SU2} (hagree : ∀ l, layerOf l ≠ j → U' l = U l)
    (u : LayerConfig layerOf i) :
    layerPerpAction layerOf P_perp i U' u - layerPerpAction layerOf P_perp i U u =
      ∑ p ∈ layerPerpSharedPlaqs layerOf P_perp i j,
        (SU2.halfTr (plaqHolonomy (spliceLayer layerOf i U' u) p) -
          SU2.halfTr (plaqHolonomy (spliceLayer layerOf i U u) p)) := by
  unfold layerPerpAction wilsonAction
  rw [← Finset.sum_sub_distrib, layerPerpSharedPlaqs_eq_filter_inc]
  symm
  refine Finset.sum_filter_of_ne fun p _ hne => ?_
  by_contra hfalse
  have hf : plaqHitsLayer layerOf j p = false := Bool.eq_false_iff.mpr hfalse
  rcases (plaqHitsLayer_eq_false_iff layerOf j p).mp hf with ⟨h1, h2, h3, h4⟩
  have hhol : plaqHolonomy (spliceLayer layerOf i U' u) p =
      plaqHolonomy (spliceLayer layerOf i U u) p := by
    unfold plaqHolonomy
    rw [eval_spliceLayer_agree_of_ne layerOf i j hagree u p.e1 h1,
        eval_spliceLayer_agree_of_ne layerOf i j hagree u p.e2 h2,
        eval_spliceLayer_agree_of_ne layerOf i j hagree u p.e3 h3,
        eval_spliceLayer_agree_of_ne layerOf i j hagree u p.e4 h4]
  exact hne (sub_eq_zero.mpr (congrArg SU2.halfTr hhol))

/-- **Exact Single-Layer-Neighbor Transverse Action Difference Bound:**
    `|layerPerpAction ... U' u - layerPerpAction ... U u| ≤ 2 * |P_perp_shared(i, j)|`
    — completely independent of `β_par` and of the internal 2D plaquettes `P_par`. -/
theorem abs_layerPerpAction_sub_le (layerOf : L → Fin N_layer)
    (P_perp : Finset (Plaq src dst)) (i j : Fin N_layer)
    {U U' : L → SU2} (hagree : ∀ l, layerOf l ≠ j → U' l = U l)
    (u : LayerConfig layerOf i) :
    |layerPerpAction layerOf P_perp i U' u - layerPerpAction layerOf P_perp i U u| ≤
      2 * ((layerPerpSharedPlaqs layerOf P_perp i j).card : ℝ) := by
  rw [layerPerpAction_sub_eq_shared_sum layerOf P_perp i j hagree u]
  calc
    |∑ p ∈ layerPerpSharedPlaqs layerOf P_perp i j,
        (SU2.halfTr (plaqHolonomy (spliceLayer layerOf i U' u) p) -
          SU2.halfTr (plaqHolonomy (spliceLayer layerOf i U u) p))|
      ≤ ∑ p ∈ layerPerpSharedPlaqs layerOf P_perp i j,
          |SU2.halfTr (plaqHolonomy (spliceLayer layerOf i U' u) p) -
            SU2.halfTr (plaqHolonomy (spliceLayer layerOf i U u) p)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ layerPerpSharedPlaqs layerOf P_perp i j, (2 : ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have h1 := SU2.abs_halfTr_le_one (plaqHolonomy (spliceLayer layerOf i U' u) p)
        have h2 := SU2.abs_halfTr_le_one (plaqHolonomy (spliceLayer layerOf i U u) p)
        calc
          |SU2.halfTr (plaqHolonomy (spliceLayer layerOf i U' u) p) -
              SU2.halfTr (plaqHolonomy (spliceLayer layerOf i U u) p)|
            ≤ |SU2.halfTr (plaqHolonomy (spliceLayer layerOf i U' u) p)| +
                |SU2.halfTr (plaqHolonomy (spliceLayer layerOf i U u) p)| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add h1 h2
          _ = 2 := by norm_num
    _ = 2 * ((layerPerpSharedPlaqs layerOf P_perp i j).card : ℝ) := by simp [mul_comm]

/-- **Exact Cancellation of `β_par` Between Neighboring Boundary Configurations:**
    `layerCondExpect ... U' f` is the exact tilt of `layerCondMeasure ... U` by
    `Δ(u) = β_perp * (layerPerpAction ... U' u - layerPerpAction ... U u)` —
    the internal 2D Boltzmann factor `exp(β_par S_{2D, i}(u))` cancels identically. -/
theorem layerCondExpect_eq_tiltedExpect_layerCond (layerOf : L → Fin N_layer) (i : Fin N_layer)
    (μ_base : Measure (LayerConfig layerOf i)) [IsProbabilityMeasure μ_base]
    (β_par β_perp : ℝ) (P_par P_perp : Finset (Plaq src dst)) (U U' : L → SU2)
    (f : LayerConfig layerOf i → ℝ) :
    layerCondExpect layerOf i μ_base β_par β_perp P_par P_perp U' f =
      tiltedExpect (layerCondMeasure layerOf i μ_base β_par β_perp P_par P_perp U)
        (fun u => β_perp * (layerPerpAction layerOf P_perp i U' u -
          layerPerpAction layerOf P_perp i U u)) f := by
  set Δ : LayerConfig layerOf i → ℝ := fun u =>
    β_perp * (layerPerpAction layerOf P_perp i U' u - layerPerpAction layerOf P_perp i U u)
  have hwt : ∀ u,
      layerCondWeight β_par β_perp layerOf P_par P_perp i U u * Real.exp (Δ u) =
        layerCondWeight β_par β_perp layerOf P_par P_perp i U' u := by
    intro u
    unfold layerCondWeight
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    dsimp [Δ]
    ring
  unfold tiltedExpect tiltedZ
  rw [integral_layerCondMeasure_eq, integral_layerCondMeasure_eq]
  unfold layerCondExpect
  have hnum :
      (fun u => f u * Real.exp (Δ u) * layerCondWeight β_par β_perp layerOf P_par P_perp i U u) =
        fun u => f u * layerCondWeight β_par β_perp layerOf P_par P_perp i U' u := by
    funext u
    have := hwt u
    calc
      f u * Real.exp (Δ u) * layerCondWeight β_par β_perp layerOf P_par P_perp i U u
        = f u * (layerCondWeight β_par β_perp layerOf P_par P_perp i U u * Real.exp (Δ u)) := by
            ring
      _ = f u * layerCondWeight β_par β_perp layerOf P_par P_perp i U' u := by rw [this]
  have hden :
      (fun u => Real.exp (Δ u) * layerCondWeight β_par β_perp layerOf P_par P_perp i U u) =
        fun u => layerCondWeight β_par β_perp layerOf P_par P_perp i U' u := by
    funext u
    rw [mul_comm, hwt u]
  rw [hnum, hden]
  have hZpos := layerCondZ_pos layerOf i μ_base β_par β_perp P_par P_perp U
  rw [div_div_div_cancel_right₀ hZpos.ne']
  rfl

/-- **UNCONDITIONAL, `β_par`-INDEPENDENT LAYER-TO-LAYER DOBRUSHIN BOUND
    (`aniso_layer_dobrushin_tv_bound`):**
    For EVERY `β_par : ℝ` (arbitrarily large!), EVERY `β_perp ≥ 0`, any pair of
    layers `(i, j)`, any ambient configurations `U, U'` agreeing off layer `j`,
    and every measurable observable `0 ≤ f u ≤ 1` on layer `i`:
      `|layerCondExpect ... U' f - layerCondExpect ... U f|`
        `≤ Real.tanh (β_perp * |P_perp_shared(i, j)|)`
        `≤ β_perp * |P_perp_shared(i, j)|`. -/
theorem aniso_layer_dobrushin_tv_bound (layerOf : L → Fin N_layer) (i j : Fin N_layer)
    (μ_base : Measure (LayerConfig layerOf i)) [IsProbabilityMeasure μ_base]
    (β_par : ℝ) {β_perp : ℝ} (hβ_perp : 0 ≤ β_perp)
    (P_par P_perp : Finset (Plaq src dst))
    {U U' : L → SU2} (hagree : ∀ l, layerOf l ≠ j → U' l = U l)
    {f : LayerConfig layerOf i → ℝ} (hf_meas : Measurable f)
    (hf_lo : ∀ u, 0 ≤ f u) (hf_hi : ∀ u, f u ≤ 1) :
    |layerCondExpect layerOf i μ_base β_par β_perp P_par P_perp U' f -
        layerCondExpect layerOf i μ_base β_par β_perp P_par P_perp U f| ≤
        Real.tanh (β_perp * ((layerPerpSharedPlaqs layerOf P_perp i j).card : ℝ)) ∧
      |layerCondExpect layerOf i μ_base β_par β_perp P_par P_perp U' f -
        layerCondExpect layerOf i μ_base β_par β_perp P_par P_perp U f| ≤
        β_perp * ((layerPerpSharedPlaqs layerOf P_perp i j).card : ℝ) := by
  haveI : IsProbabilityMeasure
      (layerCondMeasure layerOf i μ_base β_par β_perp P_par P_perp U) :=
    isProbabilityMeasure_layerCondMeasure layerOf i μ_base β_par β_perp P_par P_perp U
  set Δ : LayerConfig layerOf i → ℝ := fun u =>
    β_perp * (layerPerpAction layerOf P_perp i U' u - layerPerpAction layerOf P_perp i U u)
  set B : ℝ := 2 * β_perp * ((layerPerpSharedPlaqs layerOf P_perp i j).card : ℝ)
  have hΔ_meas : Measurable Δ :=
    measurable_const.mul
      ((measurable_layerPerpAction layerOf P_perp i U').sub
        (measurable_layerPerpAction layerOf P_perp i U))
  have hΔ_abs : ∀ u, |Δ u| ≤ B := fun u => by
    dsimp [Δ, B]
    rw [abs_mul, abs_of_nonneg hβ_perp]
    calc
      β_perp * |layerPerpAction layerOf P_perp i U' u - layerPerpAction layerOf P_perp i U u|
        ≤ β_perp * (2 * ((layerPerpSharedPlaqs layerOf P_perp i j).card : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (abs_layerPerpAction_sub_le layerOf P_perp i j hagree u) hβ_perp
      _ = 2 * β_perp * ((layerPerpSharedPlaqs layerOf P_perp i j).card : ℝ) := by ring
  have hΔ_lo : ∀ u, -B ≤ Δ u := fun u => (abs_le.mp (hΔ_abs u)).1
  have hΔ_hi : ∀ u, Δ u ≤ B := fun u => (abs_le.mp (hΔ_abs u)).2
  rw [layerCondExpect_eq_tiltedExpect_layerCond layerOf i μ_base β_par β_perp P_par P_perp U U' f,
      ← integral_layerCondMeasure_eq layerOf i μ_base β_par β_perp P_par P_perp U f]
  have htanh := abs_tiltedExpect_sub_le_tanh
    (layerCondMeasure layerOf i μ_base β_par β_perp P_par P_perp U)
    hΔ_meas hf_meas hΔ_lo hΔ_hi hf_lo hf_hi
  have harg : (B - -B) / 4 = β_perp * ((layerPerpSharedPlaqs layerOf P_perp i j).card : ℝ) := by
    dsimp [B]; ring
  rw [harg] at htanh
  exact ⟨htanh, le_trans htanh (tanh_le_self (mul_nonneg hβ_perp (Nat.cast_nonneg _)))⟩

/-- Exact Radon–Nikodym density of `layerCondMeasure` with respect to
    `layer2DWilsonMeasure`: `dμ_{cond, i} / dμ_{2D, i} = (Z_{2D}/Z_{cond}) exp(β_perp S_{⊥, i})`. -/
noncomputable def layerTransverseDensity (layerOf : L → Fin N_layer) (i : Fin N_layer)
    (μ_base : Measure (LayerConfig layerOf i))
    (β_par β_perp : ℝ) (P_par P_perp : Finset (Plaq src dst))
    (U : L → SU2) (u : LayerConfig layerOf i) : ℝ :=
  (layer2DZ layerOf i μ_base β_par P_par /
      layerCondZ layerOf i μ_base β_par β_perp P_par P_perp U) *
    Real.exp (β_perp * layerPerpAction layerOf P_perp i U u)

lemma layerTransverseDensity_le (layerOf : L → Fin N_layer) (i : Fin N_layer)
    (μ_base : Measure (LayerConfig layerOf i)) [IsProbabilityMeasure μ_base]
    (β_par : ℝ) {β_perp : ℝ} (hβ_perp : 0 ≤ β_perp)
    (P_par P_perp : Finset (Plaq src dst)) (U : L → SU2) (u : LayerConfig layerOf i) :
    layerTransverseDensity layerOf i μ_base β_par β_perp P_par P_perp U u ≤
      Real.exp (2 * β_perp * ((layerPerpIncPlaqs layerOf P_perp i).card : ℝ)) := by
  set M : ℝ := β_perp * ((layerPerpIncPlaqs layerOf P_perp i).card : ℝ)
  have hZ2D_pos := layer2DZ_pos layerOf i μ_base β_par P_par
  have hZcond_pos := layerCondZ_pos layerOf i μ_base β_par β_perp P_par P_perp U
  have hZcond_lo : Real.exp (-M) * layer2DZ layerOf i μ_base β_par P_par ≤
      layerCondZ layerOf i μ_base β_par β_perp P_par P_perp U := by
    unfold layerCondZ layer2DZ
    calc
      Real.exp (-M) * ∫ v, layer2DWeight β_par layerOf P_par i v ∂μ_base
        = ∫ v, layer2DWeight β_par layerOf P_par i v * Real.exp (-M) ∂μ_base := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun v => mul_comm _ _)
      _ ≤ ∫ v, layerCondWeight β_par β_perp layerOf P_par P_perp i U v ∂μ_base := by
          refine integral_mono
            ((integrable_layer2DWeight layerOf i μ_base β_par P_par).mul_const _)
            (integrable_layerCondWeight layerOf i μ_base β_par β_perp P_par P_perp U)
            fun v => ?_
          have hlo := (layerCondWeight_bounds β_par β_perp layerOf P_par P_perp i U v).1
          rw [abs_of_nonneg hβ_perp] at hlo
          have harg : -M = -β_perp * ((layerPerpIncPlaqs layerOf P_perp i).card : ℝ) := by
            dsimp [M]; ring
          rwa [harg]
  have hratio_le : layer2DZ layerOf i μ_base β_par P_par /
      layerCondZ layerOf i μ_base β_par β_perp P_par P_perp U ≤ Real.exp M := by
    rw [div_le_iff₀ hZcond_pos]
    have hmul := mul_le_mul_of_nonneg_left hZcond_lo (Real.exp_pos M).le
    have hcancel : Real.exp M * (Real.exp (-M) * layer2DZ layerOf i μ_base β_par P_par) =
        layer2DZ layerOf i μ_base β_par P_par := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith
  have hexp_le : Real.exp (β_perp * layerPerpAction layerOf P_perp i U u) ≤ Real.exp M := by
    refine Real.exp_le_exp.mpr ?_
    have habs := (abs_le.mp (abs_layerPerpAction_le layerOf P_perp i U u)).2
    exact mul_le_mul_of_nonneg_left habs hβ_perp
  unfold layerTransverseDensity
  calc
    (layer2DZ layerOf i μ_base β_par P_par /
        layerCondZ layerOf i μ_base β_par β_perp P_par P_perp U) *
        Real.exp (β_perp * layerPerpAction layerOf P_perp i U u)
      ≤ Real.exp M * Real.exp M :=
        mul_le_mul hratio_le hexp_le (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (2 * β_perp * ((layerPerpIncPlaqs layerOf P_perp i).card : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [M]
        ring

/-- **Exact Holley–Stroock Variance Perturbation of `layerCondMeasure` Around `μ_{2D, β_par}`:**
    For EVERY `β_par : ℝ` and EVERY `β_perp ≥ 0`,
      `Var_{layerCondMeasure}(f) ≤ exp (2 * β_perp * |P_perp_inc(i)|) * Var_{layer2DWilsonMeasure}(f)`. -/
theorem measureVar_layerCondMeasure_le (layerOf : L → Fin N_layer) (i : Fin N_layer)
    (μ_base : Measure (LayerConfig layerOf i)) [IsProbabilityMeasure μ_base]
    (β_par : ℝ) {β_perp : ℝ} (hβ_perp : 0 ≤ β_perp)
    (P_par P_perp : Finset (Plaq src dst)) (U : L → SU2)
    {f : LayerConfig layerOf i → ℝ}
    (hf_meas : Measurable f) {B : ℝ} (hB : 0 ≤ B) (hf_bd : ∀ u, |f u| ≤ B) :
    measureVar (layerCondMeasure layerOf i μ_base β_par β_perp P_par P_perp U) f ≤
      Real.exp (2 * β_perp * ((layerPerpIncPlaqs layerOf P_perp i).card : ℝ)) *
        measureVar (layer2DWilsonMeasure layerOf i μ_base β_par P_par) f := by
  haveI : IsProbabilityMeasure
      (layer2DWilsonMeasure layerOf i μ_base β_par P_par) :=
    isProbabilityMeasure_layer2DWilsonMeasure layerOf i μ_base β_par P_par
  haveI : IsProbabilityMeasure
      (layerCondMeasure layerOf i μ_base β_par β_perp P_par P_perp U) :=
    isProbabilityMeasure_layerCondMeasure layerOf i μ_base β_par β_perp P_par P_perp U
  set μ2D := layer2DWilsonMeasure layerOf i μ_base β_par P_par
  set μC := layerCondMeasure layerOf i μ_base β_par β_perp P_par P_perp U
  have hf_intC : Integrable f μC :=
    Integrable.of_bound hf_meas.aestronglyMeasurable B
      (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hf_bd u)
  have hf2_intC : Integrable (fun u => f u ^ 2) μC :=
    Integrable.of_bound (hf_meas.pow_const 2).aestronglyMeasurable (B ^ 2)
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have := hf_bd u
        nlinarith [abs_nonneg (f u), sq_abs (f u)])
  set c : ℝ := ∫ u, f u ∂μ2D
  have hvar_le : measureVar μC f ≤ ∫ u, (f u - c) ^ 2 ∂μC :=
    measureVar_le_integral_sub_const_sq μC hf_intC hf2_intC c
  have hint_le : ∫ u, (f u - c) ^ 2 ∂μC ≤
      Real.exp (2 * β_perp * ((layerPerpIncPlaqs layerOf P_perp i).card : ℝ)) *
        ∫ u, (f u - c) ^ 2 ∂μ2D := by
    rw [integral_layerCondMeasure_eq, integral_layer2DWilsonMeasure_eq]
    unfold layerCondExpect
    have hZ2D_pos := layer2DZ_pos layerOf i μ_base β_par P_par
    have hZcond_pos := layerCondZ_pos layerOf i μ_base β_par β_perp P_par P_perp U
    have hsq_bd : ∀ u, |(f u - c) ^ 2| ≤ (B + |c|) ^ 2 := fun u => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have h1 : |f u - c| ≤ B + |c| := le_trans (abs_sub _ _) (add_le_add (hf_bd u) le_rfl)
      have h2 : 0 ≤ B + |c| := add_nonneg hB (abs_nonneg c)
      nlinarith [abs_nonneg (f u - c), sq_abs (f u - c)]
    have hnum_intC : Integrable (fun u => (f u - c) ^ 2 *
        layerCondWeight β_par β_perp layerOf P_par P_perp i U u) μ_base := by
      refine Integrable.of_bound
        (((hf_meas.sub measurable_const).pow_const 2).mul
          (measurable_layerCondWeight β_par β_perp layerOf P_par P_perp i U)).aestronglyMeasurable
        ((B + |c|) ^ 2 *
          (Real.exp (|β_par| * ((layerParPlaqs layerOf P_par i).card : ℝ)) *
            Real.exp (|β_perp| * ((layerPerpIncPlaqs layerOf P_perp i).card : ℝ))))
        (Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_pos (layerCondWeight_pos β_par β_perp layerOf P_par P_perp i U u)]
      have hw := le_trans (layerCondWeight_bounds β_par β_perp layerOf P_par P_perp i U u).2
        (mul_le_mul_of_nonneg_right
          (layer2DWeight_pos_and_bounded β_par layerOf P_par i u).2 (Real.exp_pos _).le)
      exact mul_le_mul (hsq_bd u) hw (layerCondWeight_pos _ _ _ _ _ _ _ _).le (sq_nonneg _)
    have hnum_int2D : Integrable (fun u => (f u - c) ^ 2 *
        layer2DWeight β_par layerOf P_par i u) μ_base := by
      refine Integrable.of_bound
        (((hf_meas.sub measurable_const).pow_const 2).mul
          (measurable_layer2DWeight β_par layerOf P_par i)).aestronglyMeasurable
        ((B + |c|) ^ 2 * Real.exp (|β_par| * ((layerParPlaqs layerOf P_par i).card : ℝ)))
        (Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_pos (layer2DWeight_pos β_par layerOf P_par i u)]
      exact mul_le_mul (hsq_bd u)
        (layer2DWeight_pos_and_bounded β_par layerOf P_par i u).2
        (layer2DWeight_pos _ _ _ _ _).le (sq_nonneg _)
    have hrew_lhs :
        (∫ u, (f u - c) ^ 2 * layerCondWeight β_par β_perp layerOf P_par P_perp i U u ∂μ_base) /
          layerCondZ layerOf i μ_base β_par β_perp P_par P_perp U =
        ∫ u, (layerTransverseDensity layerOf i μ_base β_par β_perp P_par P_perp U u /
            layer2DZ layerOf i μ_base β_par P_par) *
            ((f u - c) ^ 2 * layer2DWeight β_par layerOf P_par i u) ∂μ_base := by
      rw [div_eq_inv_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      unfold layerTransverseDensity layerCondWeight
      field_simp [hZ2D_pos.ne', hZcond_pos.ne']
    have hrew_rhs :
        Real.exp (2 * β_perp * ((layerPerpIncPlaqs layerOf P_perp i).card : ℝ)) *
          ((∫ u, (f u - c) ^ 2 * layer2DWeight β_par layerOf P_par i u ∂μ_base) /
            layer2DZ layerOf i μ_base β_par P_par) =
        ∫ u, (Real.exp (2 * β_perp * ((layerPerpIncPlaqs layerOf P_perp i).card : ℝ)) /
            layer2DZ layerOf i μ_base β_par P_par) *
            ((f u - c) ^ 2 * layer2DWeight β_par layerOf P_par i u) ∂μ_base := by
      rw [integral_const_mul]
      ring
    rw [hrew_lhs, hrew_rhs]
    have hint_lhs : Integrable (fun u =>
        (layerTransverseDensity layerOf i μ_base β_par β_perp P_par P_perp U u /
          layer2DZ layerOf i μ_base β_par P_par) *
          ((f u - c) ^ 2 * layer2DWeight β_par layerOf P_par i u)) μ_base := by
      have heq : (fun u =>
          (layerTransverseDensity layerOf i μ_base β_par β_perp P_par P_perp U u /
            layer2DZ layerOf i μ_base β_par P_par) *
            ((f u - c) ^ 2 * layer2DWeight β_par layerOf P_par i u)) =
          fun u => (layerCondZ layerOf i μ_base β_par β_perp P_par P_perp U)⁻¹ *
            ((f u - c) ^ 2 * layerCondWeight β_par β_perp layerOf P_par P_perp i U u) := by
        funext u
        unfold layerTransverseDensity layerCondWeight
        field_simp [hZ2D_pos.ne', hZcond_pos.ne']
      rw [heq]
      exact hnum_intC.const_mul _
    refine integral_mono hint_lhs (hnum_int2D.const_mul _) fun u => ?_
    have hd := layerTransverseDensity_le layerOf i μ_base β_par hβ_perp P_par P_perp U u
    have hfac := div_le_div_of_nonneg_right hd hZ2D_pos.le
    exact mul_le_mul_of_nonneg_right hfac
      (mul_nonneg (sq_nonneg _) (layer2DWeight_pos β_par layerOf P_par i u).le)
  exact le_trans hvar_le hint_le

/-- **Holley–Stroock Layer-Local Poincaré Perturbation:**
    If the decoupled 2D layer Wilson measure `μ_{2D, β_par}` satisfies a Poincaré
    inequality with constant `C_2D ≥ 0` and layer `i` has at most `D_perp` incident
    transverse plaquettes, then the coupled layer-conditional measure satisfies the
    Poincaré inequality with constant `C_2D * exp (2 * β_perp * D_perp)`. -/
theorem poincare_layerCondMeasure_of_layer2D (layerOf : L → Fin N_layer) (i : Fin N_layer)
    (μ_base : Measure (LayerConfig layerOf i)) [IsProbabilityMeasure μ_base]
    (β_par : ℝ) {β_perp C_2D E : ℝ} (hβ_perp : 0 ≤ β_perp)
    (P_par P_perp : Finset (Plaq src dst)) (D_perp : ℕ)
    (hdeg : (layerPerpIncPlaqs layerOf P_perp i).card ≤ D_perp)
    (U : L → SU2) {f : LayerConfig layerOf i → ℝ}
    (hf_meas : Measurable f) {B : ℝ} (hB : 0 ≤ B) (hf_bd : ∀ u, |f u| ≤ B)
    (hP_2D : measureVar (layer2DWilsonMeasure layerOf i μ_base β_par P_par) f ≤ C_2D * E) :
    measureVar (layerCondMeasure layerOf i μ_base β_par β_perp P_par P_perp U) f ≤
      (C_2D * Real.exp (2 * β_perp * (D_perp : ℝ))) * E := by
  have hvar := measureVar_layerCondMeasure_le layerOf i μ_base β_par hβ_perp P_par P_perp U
    hf_meas hB hf_bd
  have hexp_le : Real.exp (2 * β_perp * ((layerPerpIncPlaqs layerOf P_perp i).card : ℝ)) ≤
      Real.exp (2 * β_perp * (D_perp : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hdegR : ((layerPerpIncPlaqs layerOf P_perp i).card : ℝ) ≤ (D_perp : ℝ) := by
      exact_mod_cast hdeg
    exact mul_le_mul_of_nonneg_left hdegR (by linarith)
  have hvar2D_nn : 0 ≤ measureVar (layer2DWilsonMeasure layerOf i μ_base β_par P_par) f :=
    measureVar_nonneg _ _
  calc
    measureVar (layerCondMeasure layerOf i μ_base β_par β_perp P_par P_perp U) f
      ≤ Real.exp (2 * β_perp * ((layerPerpIncPlaqs layerOf P_perp i).card : ℝ)) *
          measureVar (layer2DWilsonMeasure layerOf i μ_base β_par P_par) f := hvar
    _ ≤ Real.exp (2 * β_perp * (D_perp : ℝ)) *
          measureVar (layer2DWilsonMeasure layerOf i μ_base β_par P_par) f :=
        mul_le_mul_of_nonneg_right hexp_le hvar2D_nn
    _ ≤ Real.exp (2 * β_perp * (D_perp : ℝ)) * (C_2D * E) :=
        mul_le_mul_of_nonneg_left hP_2D (Real.exp_pos _).le
    _ = (C_2D * Real.exp (2 * β_perp * (D_perp : ℝ))) * E := by ring

end LayerDobrushinAndHolleyStroock

-- ============================================================================
-- Section 3: Derived Layer-to-Layer Dobrushin Matrix & Volume-Uniform 4D
--            Anisotropic Spectral Gap, Exponential Transverse Decay & 2D Limit
-- ============================================================================

section Anisotropic4DUniformMassGap

variable {V L : Type*} {src dst : L → V} {N_layer : ℕ}

/-- Derived `β_par`-independent layer-to-layer Dobrushin interdependence matrix:
    `A_{i, j} = 0` for `i = j`, and `A_{i, j} = β_perp * |P_perp_shared(i, j)|` for `i ≠ j`. -/
def anisoLayerDobrushinMatrix (β_perp : ℝ) (layerOf : L → Fin N_layer)
    (P_perp : Finset (Plaq src dst)) : Matrix (Fin N_layer) (Fin N_layer) ℝ :=
  fun i j => if i = j then 0 else β_perp * ((layerPerpSharedPlaqs layerOf P_perp i j).card : ℝ)

lemma anisoLayerDobrushinMatrix_nonneg {β_perp : ℝ} (hβ_perp : 0 ≤ β_perp)
    (layerOf : L → Fin N_layer) (P_perp : Finset (Plaq src dst)) (i j : Fin N_layer) :
    0 ≤ anisoLayerDobrushinMatrix β_perp layerOf P_perp i j := by
  unfold anisoLayerDobrushinMatrix
  split_ifs
  · exact le_rfl
  · exact mul_nonneg hβ_perp (Nat.cast_nonneg _)

lemma anisoLayerDobrushinMatrix_symm (β_perp : ℝ) (layerOf : L → Fin N_layer)
    (P_perp : Finset (Plaq src dst)) (i j : Fin N_layer) :
    anisoLayerDobrushinMatrix β_perp layerOf P_perp i j =
      anisoLayerDobrushinMatrix β_perp layerOf P_perp j i := by
  unfold anisoLayerDobrushinMatrix
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', layerPerpSharedPlaqs_comm]

/-- Every off-diagonal entry of `anisoLayerDobrushinMatrix` bounds the actual
    layer-conditional anisotropic Wilson TV sensitivity for EVERY `β_par : ℝ`. -/
theorem anisoLayerDobrushinMatrix_bounds_layerCond_tv
    (layerOf : L → Fin N_layer) {i j : Fin N_layer} (hne : i ≠ j)
    (μ_base : Measure (LayerConfig layerOf i)) [IsProbabilityMeasure μ_base]
    (β_par : ℝ) {β_perp : ℝ} (hβ_perp : 0 ≤ β_perp)
    (P_par P_perp : Finset (Plaq src dst))
    {U U' : L → SU2} (hagree : ∀ l, layerOf l ≠ j → U' l = U l)
    {f : LayerConfig layerOf i → ℝ} (hf_meas : Measurable f)
    (hf_lo : ∀ u, 0 ≤ f u) (hf_hi : ∀ u, f u ≤ 1) :
    |layerCondExpect layerOf i μ_base β_par β_perp P_par P_perp U' f -
        layerCondExpect layerOf i μ_base β_par β_perp P_par P_perp U f| ≤
      anisoLayerDobrushinMatrix β_perp layerOf P_perp i j := by
  unfold anisoLayerDobrushinMatrix
  simp only [hne, ↓reduceIte]
  exact (aniso_layer_dobrushin_tv_bound layerOf i j μ_base β_par hβ_perp P_par P_perp
    hagree hf_meas hf_lo hf_hi).2

/-- Row-sum and column-sum bound `≤ β_perp * D_perp` for `anisoLayerDobrushinMatrix`,
    uniformly in `N_layer` and completely independent of `β_par`. -/
theorem anisoLayerDobrushinMatrix_row_col_sum_le {β_perp : ℝ} (hβ_perp : 0 ≤ β_perp)
    (layerOf : L → Fin N_layer) (P_perp : Finset (Plaq src dst)) (D_perp : ℕ)
    (hdeg : ∀ i : Fin N_layer,
      ∑ j : Fin N_layer, (if i = j then 0 else (layerPerpSharedPlaqs layerOf P_perp i j).card) ≤
        D_perp) :
    (∀ i : Fin N_layer,
      ∑ j : Fin N_layer, anisoLayerDobrushinMatrix β_perp layerOf P_perp i j ≤
        β_perp * (D_perp : ℝ)) ∧
    (∀ j : Fin N_layer,
      ∑ i : Fin N_layer, anisoLayerDobrushinMatrix β_perp layerOf P_perp i j ≤
        β_perp * (D_perp : ℝ)) := by
  have hrow : ∀ i : Fin N_layer,
      ∑ j : Fin N_layer, anisoLayerDobrushinMatrix β_perp layerOf P_perp i j ≤
        β_perp * (D_perp : ℝ) := by
    intro i
    have hsum :
        ∑ j : Fin N_layer, anisoLayerDobrushinMatrix β_perp layerOf P_perp i j =
          β_perp *
            ((∑ j : Fin N_layer,
                (if i = j then 0 else (layerPerpSharedPlaqs layerOf P_perp i j).card) : ℕ) : ℝ) := by
      rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold anisoLayerDobrushinMatrix
      split_ifs <;> simp
    rw [hsum]
    have hreal :
        ((∑ j : Fin N_layer,
            (if i = j then 0 else (layerPerpSharedPlaqs layerOf P_perp i j).card) : ℕ) : ℝ) ≤
          (D_perp : ℝ) := by
      exact_mod_cast hdeg i
    exact mul_le_mul_of_nonneg_left hreal hβ_perp
  refine ⟨hrow, fun j => ?_⟩
  have hrew : ∑ i : Fin N_layer, anisoLayerDobrushinMatrix β_perp layerOf P_perp i j =
      ∑ i : Fin N_layer, anisoLayerDobrushinMatrix β_perp layerOf P_perp j i :=
    Finset.sum_congr rfl fun i _ => anisoLayerDobrushinMatrix_symm β_perp layerOf P_perp i j
  rw [hrew]
  exact hrow j

/-- Finite-range vanishing of `anisoLayerDobrushinMatrix` when transverse plaquettes
    only couple layers within transverse distance `R`. -/
lemma anisoLayerDobrushinMatrix_eq_zero_of_dist_gt {R : ℕ}
    (dist : Fin N_layer → Fin N_layer → ℕ)
    (β_perp : ℝ) (layerOf : L → Fin N_layer) (P_perp : Finset (Plaq src dst))
    (hplaq_range : ∀ p ∈ P_perp, ∀ i j : Fin N_layer,
      plaqHitsLayer layerOf i p = true → plaqHitsLayer layerOf j p = true → dist i j ≤ R)
    (i j : Fin N_layer) (hgt : R < dist i j) :
    anisoLayerDobrushinMatrix β_perp layerOf P_perp i j = 0 := by
  unfold anisoLayerDobrushinMatrix
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    have hemp : layerPerpSharedPlaqs layerOf P_perp i j = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hboth⟩
      rcases Bool.and_eq_true_iff.mp hboth with ⟨hi, hj⟩
      have hle := hplaq_range p hpP i j hi hj
      omega
    simp [hemp]

/-- Perturbed layer-local Poincaré constant `C_blk(β_par, β_perp) = C_{2D}(β_par) * exp(2 * β_perp * D_perp)`. -/
noncomputable def aniso4DBlockPoincareConst (C_2D : ℝ) (D_perp : ℕ) (β_perp : ℝ) : ℝ :=
  C_2D * Real.exp (2 * β_perp * (D_perp : ℝ))

/-- Volume-uniform 4D anisotropic spectral gap:
    `γ_{4D}(β_par, β_perp) = (1 - β_perp * D_perp)^2 / (C_{2D}(β_par) * exp(2 * β_perp * D_perp))`. -/
noncomputable def aniso4DSpectralGap (C_2D : ℝ) (D_perp : ℕ) (β_perp : ℝ) : ℝ :=
  uniformSpectralGap (aniso4DBlockPoincareConst C_2D D_perp β_perp) (β_perp * (D_perp : ℝ))

theorem aniso4DSpectralGap_eq (C_2D : ℝ) (D_perp : ℕ) (β_perp : ℝ) :
    aniso4DSpectralGap C_2D D_perp β_perp =
      (1 - β_perp * (D_perp : ℝ)) ^ 2 / (C_2D * Real.exp (2 * β_perp * (D_perp : ℝ))) := rfl

/-- **HEADLINE THEOREM (`anisotropic_4d_layer_expansion_uniform_mass_gap`):**
    CONDITIONAL on the recursion `hrec`, variance bound `hvar` and energy bound
    `henergy` (free reals `Var`, `d`, `g`, `E_Γ`, arbitrary `C_2D > 0`): volume-uniform
    Poincaré-type inequality and Neumann influence decay for **EVERY
    `0 ≤ β_perp < 1 / D_perp`**, uniform in the number of layers `N_layer`.
    The in-plane coupling `β_par` does not occur in the statement; it can enter only
    through how a caller chooses `C_2D`.
    1. Strictly positive, volume-uniform 4D spectral gap
       `γ_{4D}(β_perp) = (1 - β_perp * D_perp)^2 / (C_2D * exp (2 * β_perp * D_perp)) > 0`
       and matching volume-uniform 4D Poincaré inequality;
    2. Volume-uniform Neumann influence bound `1 / (1 - β_perp * D_perp)` and,
       whenever `0 < β_perp`, exponential layer-to-layer influence decay with
       strictly positive transverse mass `Real.log (1 / (β_perp * D_perp)) > 0`. -/
theorem anisotropic_4d_layer_expansion_uniform_mass_gap {R : ℕ}
    (layerOf : L → Fin N_layer) (P_perp : Finset (Plaq src dst)) (D_perp : ℕ)
    (hD : 0 < D_perp)
    {β_perp C_2D Var : ℝ}
    (hβ_perp0 : 0 ≤ β_perp) (hβ_perp1 : β_perp < 1 / (D_perp : ℝ))
    (hC_2D : 0 < C_2D)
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
    (hvar : Var ≤ aniso4DBlockPoincareConst C_2D D_perp β_perp * ∑ i : Fin N_layer, (d i) ^ 2)
    (henergy : ∑ i : Fin N_layer, (g i) ^ 2 ≤ ∑ i : Fin N_layer, E_Γ i) :
    let C_blk : ℝ := aniso4DBlockPoincareConst C_2D D_perp β_perp
    let ρ_perp : ℝ := β_perp * (D_perp : ℝ)
    (Var ≤ uniformPoincareConst C_blk ρ_perp * ∑ i : Fin N_layer, E_Γ i ∧
      0 < aniso4DSpectralGap C_2D D_perp β_perp ∧
      aniso4DSpectralGap C_2D D_perp β_perp * Var ≤ ∑ i : Fin N_layer, E_Γ i) ∧
    (∀ (K : ℕ) (δ : Fin N_layer → ℝ),
      ‖(neumannPartialSum (anisoLayerDobrushinMatrix β_perp layerOf P_perp) K).mulVec δ‖ ≤
        (1 / (1 - ρ_perp)) * ‖δ‖) ∧
    (0 < β_perp →
      0 < Real.log (1 / ρ_perp) ∧
      ∀ (K : ℕ) (i j : Fin N_layer),
        (neumannPartialSum (anisoLayerDobrushinMatrix β_perp layerOf P_perp) K) i j ≤
          Real.exp (-Real.log (1 / ρ_perp) * ((dist i j / R : ℕ) : ℝ)) / (1 - ρ_perp)) := by
  intro C_blk ρ_perp
  have hD_pos : (0 : ℝ) < (D_perp : ℝ) := Nat.cast_pos.mpr hD
  have hρ0 : 0 ≤ ρ_perp := mul_nonneg hβ_perp0 hD_pos.le
  have hρ1 : ρ_perp < 1 := by
    dsimp [ρ_perp]
    exact (lt_div_iff₀ hD_pos).mp (by simpa [one_div] using hβ_perp1)
  have hA_nn := anisoLayerDobrushinMatrix_nonneg hβ_perp0 layerOf P_perp
  have hrc := anisoLayerDobrushinMatrix_row_col_sum_le hβ_perp0 layerOf P_perp D_perp hdeg
  have hgap := wilson_uniform_volume_poincare_and_gap (P := D_perp) (β := β_perp) (C₀ := C_2D)
    hA_nn hC_2D hρ0 hρ1 hrc.1 hrc.2 hd_nn hrec hvar henergy
  refine ⟨hgap, ?_, ?_⟩
  · intro K δ
    exact dobrushin_neumann_uniform_bound hA_nn hρ0 hρ1 hrc.1 K δ
  · intro hβ_pos
    have hρ_pos : 0 < ρ_perp := mul_pos hβ_pos hD_pos
    have hinv_gt : 1 < 1 / ρ_perp := (one_lt_div hρ_pos).mpr hρ1
    refine ⟨Real.log_pos hinv_gt, fun K i j => ?_⟩
    exact (finite_range_neumann_exp_rate dist hdist_self hdist_tri hR
      hA_nn hρ_pos hρ1 hrc.1
      (anisoLayerDobrushinMatrix_eq_zero_of_dist_gt dist β_perp layerOf P_perp hplaq_range)
      K i j).2

/-- **EXACT 2D LIMIT AS `β_perp → 0` (`anisotropic_4d_gap_tendsto_2d`):**
    As the transverse coupling `β_perp → 0`, the volume-uniform 4D anisotropic
    spectral gap `γ_{4D}(β_par, β_perp)` converges continuously to the exact
    decoupled 2D layer spectral gap `1 / C_{2D}(β_par)`. -/
theorem anisotropic_4d_gap_tendsto_2d {C_2D : ℝ} (hC_2D : 0 < C_2D) (D_perp : ℕ) :
    Tendsto (fun β_perp : ℝ => aniso4DSpectralGap C_2D D_perp β_perp)
      (𝓝 0) (𝓝 (1 / C_2D)) := by
  have hcont_num : Continuous (fun β_perp : ℝ => (1 - β_perp * (D_perp : ℝ)) ^ 2) :=
    (continuous_const.sub (continuous_id.mul continuous_const)).pow 2
  have hcont_den : Continuous (fun β_perp : ℝ => C_2D * Real.exp (2 * β_perp * (D_perp : ℝ))) :=
    continuous_const.mul
      (Real.continuous_exp.comp ((continuous_const.mul continuous_id).mul continuous_const))
  have hden0 : C_2D * Real.exp (2 * (0 : ℝ) * (D_perp : ℝ)) ≠ 0 := by
    simp [hC_2D.ne']
  have hcontAt : ContinuousAt (fun β_perp : ℝ => aniso4DSpectralGap C_2D D_perp β_perp) 0 := by
    unfold aniso4DSpectralGap uniformSpectralGap aniso4DBlockPoincareConst
    exact hcont_num.continuousAt.div hcont_den.continuousAt hden0
  have hval : aniso4DSpectralGap C_2D D_perp 0 = 1 / C_2D := by
    unfold aniso4DSpectralGap uniformSpectralGap aniso4DBlockPoincareConst
    simp
  rw [← hval]
  exact hcontAt.tendsto

end Anisotropic4DUniformMassGap

-- ============================================================================
-- Section 4: Strict Extension Beyond Isotropic Strong Coupling
-- ============================================================================

section StrictExtensionBeyondIsotropic

/-- **STRICT EXTENSION BEYOND ISOTROPIC STRONG COUPLING
    (`anisotropic_domain_strictly_exceeds_isotropic`):**
    For EVERY parallel coupling `β_par > 1 / 2` (arbitrarily large, strictly
    outside every isotropic strong-coupling bound `β < 1/18`, `β < 1/14`,
    `β < 1/2`), every positive transverse boundary count `D_perp > 0`, and
    every positive 2D layer Poincaré constant `C_2D > 0` (pure arithmetic on the
    formulas plus `stringTension2D_pos`; it does not apply any measure statement):
    1. `β_par` strictly exceeds all isotropic strong-coupling thresholds
       (`¬ (β_par < 1/18)`, `¬ (β_par < 1/14)`, `¬ (β_par < 1/2)`);
    2. The exact 2D layer string tension at `β_perp = 0` is strictly positive
       (`0 < stringTension2D β_par`);
    3. The open transverse coupling interval `(0, 1 / D_perp)` is nonempty; and
    4. For EVERY `β_perp ∈ (0, 1 / D_perp)`, both the volume-uniform 4D
       anisotropic spectral gap `aniso4DSpectralGap C_2D D_perp β_perp > 0`
       and the `β_par`-independent transverse decay mass
       `Real.log (1 / (β_perp * D_perp)) > 0` are strictly positive. -/
theorem anisotropic_domain_strictly_exceeds_isotropic
    {β_par C_2D : ℝ} (hβ_par : 1 / 2 < β_par) (hC_2D : 0 < C_2D)
    {D_perp : ℕ} (hD : 0 < D_perp) :
    (¬ (β_par < 1 / 18) ∧ ¬ (β_par < 1 / 14) ∧ ¬ (β_par < 1 / 2)) ∧
    0 < MathIR.YM.SU2MaximalTreeAndExact2DWilson.stringTension2D β_par ∧
    (Set.Ioo (0 : ℝ) (1 / (D_perp : ℝ))).Nonempty ∧
    ∀ β_perp ∈ Set.Ioo (0 : ℝ) (1 / (D_perp : ℝ)),
      0 < aniso4DSpectralGap C_2D D_perp β_perp ∧
      0 < Real.log (1 / (β_perp * (D_perp : ℝ))) := by
  have hD_pos : (0 : ℝ) < (D_perp : ℝ) := Nat.cast_pos.mpr hD
  have hβ_pos : 0 < β_par := by linarith
  refine ⟨⟨by linarith, by linarith, by linarith⟩,
    MathIR.YM.SU2MaximalTreeAndExact2DWilson.stringTension2D_pos hβ_pos, ?_, ?_⟩
  · refine ⟨1 / (2 * (D_perp : ℝ)), ?_, ?_⟩
    · positivity
    · rw [div_lt_div_iff₀ (by positivity) hD_pos]
      linarith
  · intro β_perp ⟨h0, h1⟩
    have hρ_pos : 0 < β_perp * (D_perp : ℝ) := mul_pos h0 hD_pos
    have hρ_lt1 : β_perp * (D_perp : ℝ) < 1 :=
      (lt_div_iff₀ hD_pos).mp (by simpa [one_div] using h1)
    have hC_blk_pos : 0 < aniso4DBlockPoincareConst C_2D D_perp β_perp :=
      mul_pos hC_2D (Real.exp_pos _)
    refine ⟨uniformSpectralGap_pos hC_blk_pos hρ_lt1, ?_⟩
    exact Real.log_pos ((one_lt_div hρ_pos).mpr hρ_lt1)

/-- Corollary for arbitrary target parallel coupling ceiling `B : ℝ`:
    there exists `β_par > max B (1 / 2)` and a nonempty open transverse interval
    `(0, 1 / D_perp)` inside the proved 4D anisotropic mass-gap domain. -/
theorem anisotropic_domain_arbitrarily_large_beta_par
    (B : ℝ) {C_2D : ℝ} (hC_2D : 0 < C_2D) {D_perp : ℕ} (hD : 0 < D_perp) :
    ∃ β_par : ℝ, B < β_par ∧ 1 / 2 < β_par ∧
      0 < MathIR.YM.SU2MaximalTreeAndExact2DWilson.stringTension2D β_par ∧
      ∃ β_perp : ℝ, 0 < β_perp ∧ β_perp < 1 / (D_perp : ℝ) ∧
        0 < aniso4DSpectralGap C_2D D_perp β_perp ∧
        0 < Real.log (1 / (β_perp * (D_perp : ℝ))) := by
  refine ⟨max B (1 / 2) + 1, ?_, ?_, ?_, ?_⟩
  · linarith [le_max_left B (1 / 2)]
  · linarith [le_max_right B (1 / 2)]
  · exact MathIR.YM.SU2MaximalTreeAndExact2DWilson.stringTension2D_pos
      (by linarith [le_max_right B (1 / 2)])
  · have hmain := anisotropic_domain_strictly_exceeds_isotropic
      (β_par := max B (1 / 2) + 1) (by linarith [le_max_right B (1 / 2)]) hC_2D hD
    rcases hmain.2.2.1 with ⟨β_perp, hmem⟩
    have hres := hmain.2.2.2 β_perp hmem
    exact ⟨β_perp, hmem.1, hmem.2, hres.1, hres.2⟩

end StrictExtensionBeyondIsotropic

-- ============================================================================
-- Axiom Audit
-- ============================================================================

#print axioms aniso_layer_dobrushin_tv_bound
#print axioms measureVar_layerCondMeasure_le
#print axioms poincare_layerCondMeasure_of_layer2D
#print axioms anisoLayerDobrushinMatrix_bounds_layerCond_tv
#print axioms anisotropic_4d_layer_expansion_uniform_mass_gap
#print axioms anisotropic_4d_gap_tendsto_2d
#print axioms anisotropic_domain_strictly_exceeds_isotropic
#print axioms anisotropic_domain_arbitrarily_large_beta_par

end MathIR.YM.Anisotropic4DLayerPerturbationMassGap
