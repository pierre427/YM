/-
  MathIR/YM/SU2WilsonGlauberHeatBathUniformGapBridge.lean
  -------------------------------------------------------
  Exact Single-Link Heat-Bath (Glauber) Operator, DLR Invariance, Sequential
  Sweep Contraction, and Unconditional Volume-Uniform Exponential Decay of
  Connected Covariances Directly on the Actual Finite-Volume 4D `SU(2)`
  Wilson Lattice Gauge Measure (`leanprover/lean4:v4.32.0`, Mathlib-backed,
  zero `sorry`, zero `axiom`, zero warnings, standard axioms only).

  Constructive Yang–Mills Wave (Categories C & D, Priorities C & E):
  Unconditionally discharges the coupling / covariance hypotheses (`hcpl_exists`
  in `WilsonDobrushinCovarianceAndUniquenessBridge` and `hcov` in
  `SU2InfiniteVolumeLimitAndExpDecayBridge`) directly on the actual finite-volume
  4D `SU(2)` Wilson measure `wilsonMeasure (prodHaar (Fin N)) β P` via exact
  single-link heat-bath (Glauber) dynamics:

  1. **Exact Single-Link Heat-Bath Operator & DLR Invariance on `wilsonMeasure`:**
     - Defines `heatBathOp μ_single β P i F U := condWilsonExpect μ_single β P i U (fun u => F (Function.update U i u))`.
     - Proves coordinate-`i` independence (`heatBathOp_update_self`), measurability
       (`measurable_heatBathOp`), bound preservation, constants, linearity, and
       factorization `heatBathOp (F * G) = heatBathOp F * G` whenever `G` is
       independent of link `i`.
     - Proves **exact DLR invariance** directly on `wilsonMeasure (Measure.pi (fun _ => μ_single)) β P`
       via `Measure.pi` single-coordinate splitting (`measurePreserving_piEquivPiSubtypeProd`)
       and Fubini (`integral_prod`), yielding exact covariance invariance
       `cov μ_W (heatBathOp ... i F) G = cov μ_W F G` for every `i ∉ supp(G)`.
  2. **Sharp `tanh` Dobrushin Matrix & Exact Single-Link Oscillation Update:**
     - Extends the single-neighbor conditional total-variation bound to all `β : ℝ`:
       `|condWilsonExpect ... U' f - condWilsonExpect ... U f| ≤ Real.tanh (|β| * |sharedPlaqs P i j|)`.
       (For general `μ_single`, the potential shift oscillation is `ω = 4 * |β| * k`,
       so `Real.tanh (ω / 4) = Real.tanh (|β| * k)` is sharp and attained on
       two-point antipodal measures.)
     - Defines `sharpDobrushin β P i j := if i = j then 0 else Real.tanh (|β| * |sharedPlaqs P i j|)`.
       Using subadditivity `Real.tanh (n * x) ≤ n * Real.tanh x` (`x ≥ 0`), proves
       every row and column sum on a 4D lattice (`(incidentPlaqs P i).card ≤ 6`)
       is at most `18 * Real.tanh |β|`.
     - Proves the exact coordinate oscillation update `hasSiteOsc_heatBathOp`
       (using `sInf (Set.range g)` so no factor of `2` is lost):
       `osc' i = 0` and `osc' j = osc j + sharpDobrushin β P i j * osc i` for `j ≠ i`.
  3. **Full & Complement Sequential Sweeps, Gauss–Seidel Contraction, and
     Uniform Convergence to `wilsonExpect`:**
     - Defines `heatBathSweepOff μ_single β P S` (sequential single-link heat-bath
       sweep skipping `S`) and full sweep `heatBathSweep := heatBathSweepOff ∅`.
     - Proves exact Gauss–Seidel `ℓ¹` contraction off `S`:
       `∑ j ∉ S, oscSweepOff C S osc j ≤ ρ * ∑ j ∉ S, osc j` (for `0 ≤ ρ ≤ 1`).
     - Proves uniform convergence of iterated full sweeps to `wilsonExpect`:
       `|(heatBathSweep μ_single β P)^[k] F U - wilsonExpect μ₀ β P F| ≤ (∑ i, osc i) * ρ ^ k`.
     - Proves monotonicity of the exponentially weighted oscillation potential
       `Φ(osc) = ∑ j, ρ ^ (distSet dist j S) * osc j` under every single-link update.
  4. **Unconditional Volume-Uniform Exponential Covariance Decay on 4D `SU(2)`
     Product-Haar Wilson Measure & Infinite-Volume Limit Corollary:**
     - Combining covariance invariance `cov μ_W F G = cov μ_W ((heatBathSweepOff S_G)^[m] F) G`,
       weighted-potential monotonicity, complement contraction `→ 0` as `m → ∞`,
       and `cov_eq_half_symmetrized`, proves **unconditionally** on
       `wilsonMeasure (prodHaar (Fin N)) β P` for all `β ≠ 0` with `18 * Real.tanh |β| < 1`:
         `0 < -Real.log (18 * Real.tanh |β|)` and
         `|cov (wilsonMeasure (prodHaar (Fin N)) β P) F G|`
           `≤ M_G * (∑ i, osc i) * Real.exp (-(-Real.log (18 * Real.tanh |β|)) * D)`,
       completely uniform in lattice volume `N` and with ZERO coupling hypothesis.
     - Directly instantiates `SU2InfiniteVolumeLimitAndExpDecayBridge` to obtain
       an infinite-volume subsequential limiting expectation functional with strictly
       positive exponential decay mass `wilsonLatticeMass β = -Real.log (18 * Real.tanh β) > 0`.
       Only the covariance hypothesis is discharged: OS positivity of the limit is passed
       through from the hypothesis `hOS` (finite-volume positivity of the `osProd` Gram
       forms of the supplied observable family), which is not derived here.

  `what_it_does_not_establish`:
  - Establishes the unconditional strong-coupling Dobrushin contraction regime
    `18 * Real.tanh |β| < 1` (`|β| < atanh(1/18) ≈ 0.05561`); does not extend to
    intermediate or weak coupling (`β → ∞`) or perform the continuum limit `a → 0`.
  - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/`
    runtime code.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2WilsonMeasureAndGaugeBridge
import MathIR.YM.SU2ProductHaarWilsonMeasure
import MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap
import MathIR.YM.WilsonDobrushinCovarianceAndUniquenessBridge
import MathIR.YM.SU2InfiniteVolumeLimitAndExpDecayBridge
import MathIR.Core.RealTanh

set_option maxHeartbeats 600000

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap
open MathIR.YM.WilsonDobrushinCovarianceAndUniqueness
open MathIR.YM.SU2InfiniteVolumeLimitAndExpDecay

namespace MathIR.YM.SU2WilsonGlauberHeatBathUniformGap

-- ============================================================================
-- Section 1: Exact Single-Link Heat-Bath Operator & DLR Invariance
-- ============================================================================

section HeatBathOperator

variable {V : Type*} {N : ℕ} {src dst : Fin N → V}

/-- Plaquettes in `P` not containing link `i`. -/
def nonIncidentPlaqs (P : Finset (Plaq src dst)) (i : Fin N) : Finset (Plaq src dst) :=
  P.filter (fun p => !plaqHasLink i p)

/-- Exact disjoint split of `wilsonAction P` into `incidentPlaqs P i` and `nonIncidentPlaqs P i`. -/
lemma wilsonAction_split_link (P : Finset (Plaq src dst)) (i : Fin N) (U : Fin N → SU2) :
    wilsonAction P U =
      wilsonAction (incidentPlaqs P i) U + wilsonAction (nonIncidentPlaqs P i) U := by
  unfold wilsonAction incidentPlaqs nonIncidentPlaqs
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p => plaqHasLink i p = true)]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p; simp

/-- `wilsonAction (nonIncidentPlaqs P i)` does not depend on coordinate `i`. -/
lemma wilsonAction_nonIncident_update (P : Finset (Plaq src dst)) (i : Fin N)
    (U : Fin N → SU2) (u : SU2) :
    wilsonAction (nonIncidentPlaqs P i) (Function.update U i u) =
      wilsonAction (nonIncidentPlaqs P i) U := by
  refine wilsonAction_update_eq_of_disjoint i u (nonIncidentPlaqs P i) U fun p hp => ?_
  have hfalse : plaqHasLink i p = false := by
    have hmem := (Finset.mem_filter.mp hp).2
    simpa using hmem
  exact (plaqHasLink_eq_false_iff i p).mp hfalse

/-- Exact multiplicative splitting of the full Wilson Boltzmann weight at link `i`:
    `wilsonWeight β P (update U i u) = condWilsonWeight β P i U u * wilsonWeight β (nonIncidentPlaqs P i) U`. -/
theorem wilsonWeight_split_link (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N)
    (U : Fin N → SU2) (u : SU2) :
    wilsonWeight β P (Function.update U i u) =
      condWilsonWeight β P i U u * wilsonWeight β (nonIncidentPlaqs P i) U := by
  unfold wilsonWeight condWilsonWeight condWilsonAction
  rw [wilsonAction_split_link P i (Function.update U i u),
      wilsonAction_nonIncident_update P i U u, mul_add, Real.exp_add]

/-- **Exact Single-Link Heat-Bath (Glauber) Operator on `Fin N → SU2`:**
    `(heatBathOp μ_single β P i F) U = ∫ F(U[i ↦ u]) dκ_i(u | U)`. -/
noncomputable def heatBathOp (μ_single : Measure SU2) (β : ℝ) (P : Finset (Plaq src dst))
    (i : Fin N) (F : (Fin N → SU2) → ℝ) (U : Fin N → SU2) : ℝ :=
  condWilsonExpect μ_single β P i U (fun u => F (Function.update U i u))

/-- Updating coordinate `i` does not change `heatBathOp μ_single β P i F`. -/
theorem heatBathOp_update_self (μ_single : Measure SU2) (β : ℝ) (P : Finset (Plaq src dst))
    (i : Fin N) (F : (Fin N → SU2) → ℝ) (U : Fin N → SU2) (u : SU2) :
    heatBathOp μ_single β P i F (Function.update U i u) =
      heatBathOp μ_single β P i F U := by
  unfold heatBathOp condWilsonExpect condWilsonZ condWilsonWeight condWilsonAction
  simp only [Function.update_idem]

/-- Joint measurability of `(U, u) ↦ Function.update U i u`. -/
lemma measurable_update_pair (i : Fin N) :
    Measurable (fun p : (Fin N → SU2) × SU2 => Function.update p.1 i p.2) := by
  refine measurable_pi_lambda _ fun k => ?_
  by_cases hk : k = i
  · subst hk
    simp only [Function.update_self]
    exact measurable_snd
  · simp only [Function.update_of_ne hk]
    exact (measurable_pi_apply k).comp measurable_fst

/-- Measurability of `heatBathOp μ_single β P i F` for every measurable observable `F`. -/
theorem measurable_heatBathOp (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N)
    {F : (Fin N → SU2) → ℝ} (hF : Measurable F) :
    Measurable (heatBathOp μ_single β P i F) := by
  unfold heatBathOp condWilsonExpect condWilsonZ
  have hwt_meas : Measurable (fun p : (Fin N → SU2) × SU2 => condWilsonWeight β P i p.1 p.2) := by
    unfold condWilsonWeight condWilsonAction
    exact Real.continuous_exp.measurable.comp
      (measurable_const.mul ((measurable_wilsonAction (incidentPlaqs P i)).comp
        (measurable_update_pair i)))
  have hnum_meas : Measurable (fun p : (Fin N → SU2) × SU2 =>
      F (Function.update p.1 i p.2) * condWilsonWeight β P i p.1 p.2) :=
    (hF.comp (measurable_update_pair i)).mul hwt_meas
  have hnum : Measurable (fun U : Fin N → SU2 =>
      ∫ u, F (Function.update U i u) * condWilsonWeight β P i U u ∂μ_single) :=
    hnum_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hden : Measurable (fun U : Fin N → SU2 =>
      ∫ u, condWilsonWeight β P i U u ∂μ_single) :=
    hwt_meas.stronglyMeasurable.integral_prod_right'.measurable
  exact hnum.div hden

/-- Helper: integrability of a bounded measurable function under `condWilsonMeasure`. -/
lemma integrable_condWilsonMeasure_of_bound (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N) (U : Fin N → SU2)
    {f : SU2 → ℝ} {M : ℝ} (hf : Measurable f) (hf_bd : ∀ u, |f u| ≤ M) :
    Integrable f (condWilsonMeasure μ_single β P i U) := by
  haveI : IsProbabilityMeasure (condWilsonMeasure μ_single β P i U) :=
    isProbabilityMeasure_condWilsonMeasure μ_single β P i U
  exact Integrable.of_bound hf.aestronglyMeasurable M
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hf_bd u)

/-- `heatBathOp` preserves constants. -/
theorem heatBathOp_const (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N) (c : ℝ) (U : Fin N → SU2) :
    heatBathOp μ_single β P i (fun _ => c) U = c := by
  haveI : IsProbabilityMeasure (condWilsonMeasure μ_single β P i U) :=
    isProbabilityMeasure_condWilsonMeasure μ_single β P i U
  unfold heatBathOp
  rw [← integral_condWilsonMeasure_eq]
  simp

/-- `heatBathOp` is linear on bounded measurable observables. -/
theorem heatBathOp_linear (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N)
    {F G : (Fin N → SU2) → ℝ} {MF MG : ℝ}
    (hF : Measurable F) (hG : Measurable G)
    (hF_bd : ∀ U, |F U| ≤ MF) (hG_bd : ∀ U, |G U| ≤ MG)
    (a b : ℝ) (U : Fin N → SU2) :
    heatBathOp μ_single β P i (fun W => a * F W + b * G W) U =
      a * heatBathOp μ_single β P i F U + b * heatBathOp μ_single β P i G U := by
  have hFi : Integrable (fun u => F (Function.update U i u)) (condWilsonMeasure μ_single β P i U) :=
    integrable_condWilsonMeasure_of_bound μ_single β P i U
      (hF.comp (measurable_update_link i U)) (fun u => hF_bd _)
  have hGi : Integrable (fun u => G (Function.update U i u)) (condWilsonMeasure μ_single β P i U) :=
    integrable_condWilsonMeasure_of_bound μ_single β P i U
      (hG.comp (measurable_update_link i U)) (fun u => hG_bd _)
  unfold heatBathOp
  rw [← integral_condWilsonMeasure_eq, ← integral_condWilsonMeasure_eq,
      ← integral_condWilsonMeasure_eq,
      integral_add (hFi.const_mul a) (hGi.const_mul b),
      integral_const_mul, integral_const_mul]

/-- `heatBathOp` preserves two-sided bounds `m ≤ F ≤ M`. -/
theorem heatBathOp_bounds (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N)
    {F : (Fin N → SU2) → ℝ} {m M : ℝ}
    (hF : Measurable F) (hlo : ∀ U, m ≤ F U) (hhi : ∀ U, F U ≤ M) (U : Fin N → SU2) :
    m ≤ heatBathOp μ_single β P i F U ∧ heatBathOp μ_single β P i F U ≤ M := by
  haveI : IsProbabilityMeasure (condWilsonMeasure μ_single β P i U) :=
    isProbabilityMeasure_condWilsonMeasure μ_single β P i U
  have hFi : Integrable (fun u => F (Function.update U i u)) (condWilsonMeasure μ_single β P i U) :=
    integrable_condWilsonMeasure_of_bound μ_single β P i U
      (hF.comp (measurable_update_link i U))
      (fun u => abs_le.mpr ⟨by linarith [hlo (Function.update U i u), le_max_left (-m) M],
        le_trans (hhi (Function.update U i u)) (le_max_right (-m) M)⟩)
  unfold heatBathOp
  rw [← integral_condWilsonMeasure_eq]
  constructor
  · have hm : ∫ _u, m ∂(condWilsonMeasure μ_single β P i U) = m := by simp
    rw [← hm]
    exact integral_mono (integrable_const m) hFi fun u => hlo _
  · have hM : ∫ _u, M ∂(condWilsonMeasure μ_single β P i U) = M := by simp
    rw [← hM]
    exact integral_mono hFi (integrable_const M) fun u => hhi _

/-- `heatBathOp` preserves uniform absolute bounds `|F| ≤ M`. -/
theorem abs_heatBathOp_le (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N)
    {F : (Fin N → SU2) → ℝ} {M : ℝ}
    (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M) (U : Fin N → SU2) :
    |heatBathOp μ_single β P i F U| ≤ M := by
  have hb := heatBathOp_bounds μ_single β P i hF
    (fun W => (abs_le.mp (hF_bd W)).1) (fun W => (abs_le.mp (hF_bd W)).2) U
  exact abs_le.mpr hb

/-- Factorization of `heatBathOp` across an observable `G` independent of coordinate `i`. -/
theorem heatBathOp_mul_of_indep (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N)
    (F G : (Fin N → SU2) → ℝ)
    (hG_indep : ∀ U u, G (Function.update U i u) = G U) (U : Fin N → SU2) :
    heatBathOp μ_single β P i (fun W => F W * G W) U =
      heatBathOp μ_single β P i F U * G U := by
  unfold heatBathOp
  rw [← integral_condWilsonMeasure_eq, ← integral_condWilsonMeasure_eq]
  have hfun : (fun u => F (Function.update U i u) * G (Function.update U i u)) =
      fun u => F (Function.update U i u) * G U := by
    funext u; rw [hG_indep U u]
  rw [hfun, integral_mul_const]

/-- Bochner integral under `wilsonMeasure μ₀ β P` equals `wilsonExpect μ₀ β P`. -/
theorem integral_wilsonMeasure_eq_wilsonExpect (μ₀ : Measure (Fin N → SU2))
    [IsProbabilityMeasure μ₀] (β : ℝ) (P : Finset (Plaq src dst)) (F : (Fin N → SU2) → ℝ) :
    ∫ U, F U ∂(wilsonMeasure μ₀ β P) = wilsonExpect μ₀ β P F := by
  unfold wilsonMeasure wilsonExpect
  rw [integral_smul_measure]
  have hwd :
      ∫ U, F U ∂(μ₀.withDensity (fun U => ENNReal.ofReal (wilsonWeight β P U))) =
        ∫ U, (ENNReal.ofReal (wilsonWeight β P U)).toReal • F U ∂μ₀ :=
    integral_withDensity_eq_integral_toReal_smul
      (ENNReal.measurable_ofReal.comp (measurable_wilsonWeight β P))
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F
  rw [hwd]
  have hZpos : 0 < wilsonZ μ₀ β P := wilsonZ_pos μ₀ β P
  have hinv : ((ENNReal.ofReal (wilsonZ μ₀ β P))⁻¹).toReal = (wilsonZ μ₀ β P)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hZpos.le]
  rw [smul_eq_mul, hinv]
  congr 1
  have hfun : (fun U => (ENNReal.ofReal (wilsonWeight β P U)).toReal • F U) =
      fun U => F U * wilsonWeight β P U := by
    funext U
    rw [smul_eq_mul, ENNReal.toReal_ofReal (wilsonWeight_pos β P U).le, mul_comm]
  rw [hfun]

/-- Single-coordinate measurable equivalence splitting `Fin N → SU2` into coordinate `i`
    and the remaining coordinates `{k : Fin N // k ≠ i} → SU2`. -/
private def splitLinkEquiv (i : Fin N) :
    (Fin N → SU2) ≃ᵐ SU2 × ({k : Fin N // k ≠ i} → SU2) := by
  letI : Unique {k : Fin N // k = i} :=
    ⟨⟨⟨i, rfl⟩⟩, fun ⟨_, hk⟩ => Subtype.ext hk⟩
  exact (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => SU2) (fun k => k = i)).trans
    ((MeasurableEquiv.piUnique (fun _ : {k : Fin N // k = i} => SU2)).prodCongr
      (MeasurableEquiv.refl _))

private lemma splitLinkEquiv_measurePreserving (μ_single : Measure SU2)
    [IsProbabilityMeasure μ_single] (i : Fin N) :
    MeasurePreserving (splitLinkEquiv i)
      (Measure.pi (fun _ : Fin N => μ_single))
      (μ_single.prod (Measure.pi (fun _ : {k : Fin N // k ≠ i} => μ_single))) := by
  letI : Unique {k : Fin N // k = i} :=
    ⟨⟨⟨i, rfl⟩⟩, fun ⟨_, hk⟩ => Subtype.ext hk⟩
  have h1 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin N => μ_single) (fun k => k = i)
  have h2 : MeasurePreserving
      (MeasurableEquiv.piUnique (fun _ : {k : Fin N // k = i} => SU2))
      (@Measure.pi {k : Fin N // k = i} (fun _ => SU2) (Subtype.fintype (fun k => k = i))
        _ (fun _ => μ_single)) μ_single :=
    @MeasureTheory.measurePreserving_piUnique {k : Fin N // k = i} (Subtype.fintype (fun k => k = i))
      (fun _ => SU2) _ _ (fun _ => μ_single)
  have h3 := h2.prod (MeasurePreserving.id (Measure.pi (fun _ : {k : Fin N // k ≠ i} => μ_single)))
  exact h3.comp h1

private lemma splitLinkEquiv_symm_update (i : Fin N)
    (u v : SU2) (V : {k : Fin N // k ≠ i} → SU2) :
    Function.update ((splitLinkEquiv i).symm (u, V)) i v = (splitLinkEquiv i).symm (v, V) := by
  apply (splitLinkEquiv i).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · change Function.update ((splitLinkEquiv i).symm (u, V)) i v i = v
    simp
  · funext ⟨k, hk⟩
    change Function.update ((splitLinkEquiv i).symm (u, V)) i v k = V ⟨k, hk⟩
    rw [Function.update_of_ne hk]
    have h := congrFun (congrArg Prod.snd ((splitLinkEquiv i).apply_symm_apply (u, V))) ⟨k, hk⟩
    exact h

/-- **Exact DLR Invariance of `heatBathOp` under `wilsonExpect`:**
    For any single-link base probability measure `μ_single` on `SU(2)`, any coupling `β : ℝ`,
    any finite plaquette complex `P`, any link `i : Fin N`, and any bounded measurable
    observable `F : (Fin N → SU2) → ℝ`:
      `wilsonExpect (Measure.pi (fun _ => μ_single)) β P (heatBathOp μ_single β P i F)`
        `= wilsonExpect (Measure.pi (fun _ => μ_single)) β P F`. -/
theorem wilsonExpect_heatBathOp (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N)
    {F : (Fin N → SU2) → ℝ} {M : ℝ}
    (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M) :
    wilsonExpect (Measure.pi (fun _ : Fin N => μ_single)) β P (heatBathOp μ_single β P i F) =
      wilsonExpect (Measure.pi (fun _ : Fin N => μ_single)) β P F := by
  set μ₀ : Measure (Fin N → SU2) := Measure.pi (fun _ : Fin N => μ_single)
  set μ_rest : Measure ({k : Fin N // k ≠ i} → SU2) :=
    Measure.pi (fun _ : {k : Fin N // k ≠ i} => μ_single)
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hF_bd (fun _ => SU2.one))
  unfold wilsonExpect
  congr 1
  have hmp := splitLinkEquiv_measurePreserving μ_single i
  have hmeas_PF : Measurable (heatBathOp μ_single β P i F) :=
    measurable_heatBathOp μ_single β P i hF
  have hbd_PF : ∀ U, |heatBathOp μ_single β P i F U| ≤ M :=
    fun U => abs_heatBathOp_le μ_single β P i hF hF_bd U
  -- Transport both integrals to `μ_single.prod μ_rest` via `(splitLinkEquiv i).symm`.
  have htrans : ∀ (G : (Fin N → SU2) → ℝ),
      ∫ U, G U * wilsonWeight β P U ∂μ₀ =
        ∫ p : SU2 × ({k : Fin N // k ≠ i} → SU2),
          G ((splitLinkEquiv i).symm p) * wilsonWeight β P ((splitLinkEquiv i).symm p)
          ∂(μ_single.prod μ_rest) := fun G => by
    have h := hmp.integral_comp (splitLinkEquiv i).measurableEmbedding
      (fun p => G ((splitLinkEquiv i).symm p) * wilsonWeight β P ((splitLinkEquiv i).symm p))
    simpa [Function.comp_def] using h
  rw [htrans (heatBathOp μ_single β P i F), htrans F]
  -- Integrability on the product space for Fubini (`integral_prod_symm`).
  have hint_prod : ∀ (G : (Fin N → SU2) → ℝ), Measurable G → (∀ U, |G U| ≤ M) →
      Integrable (fun p : SU2 × ({k : Fin N // k ≠ i} → SU2) =>
        G ((splitLinkEquiv i).symm p) * wilsonWeight β P ((splitLinkEquiv i).symm p))
        (μ_single.prod μ_rest) := fun G hG hG_bd => by
    refine Integrable.of_bound
      ((hG.comp (splitLinkEquiv i).symm.measurable).mul
        ((measurable_wilsonWeight β P).comp (splitLinkEquiv i).symm.measurable)).aestronglyMeasurable
      (M * Real.exp (|β| * (P.card : ℝ))) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonWeight_pos β P _)]
    exact mul_le_mul (hG_bd _) (wilsonWeight_pos_and_bounded β P _).2 (wilsonWeight_pos _ _ _).le hM_nn
  rw [integral_prod_symm _ (hint_prod (heatBathOp μ_single β P i F) hmeas_PF hbd_PF),
      integral_prod_symm _ (hint_prod F hF hF_bd)]
  -- For each fixed environment `V`, the inner `u`-integrals are identically equal!
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  set U₀ : Fin N → SU2 := (splitLinkEquiv i).symm (SU2.one, V)
  have hU_eq : ∀ u : SU2, (splitLinkEquiv i).symm (u, V) = Function.update U₀ i u := fun u =>
    (splitLinkEquiv_symm_update i SU2.one u V).symm
  have hPF_const : ∀ u : SU2,
      heatBathOp μ_single β P i F ((splitLinkEquiv i).symm (u, V)) =
        heatBathOp μ_single β P i F U₀ := fun u => by
    rw [hU_eq u, heatBathOp_update_self]
  have hwt_split : ∀ u : SU2,
      wilsonWeight β P ((splitLinkEquiv i).symm (u, V)) =
        condWilsonWeight β P i U₀ u * wilsonWeight β (nonIncidentPlaqs P i) U₀ := fun u => by
    rw [hU_eq u, wilsonWeight_split_link]
  have hlhs :
      ∫ u, heatBathOp μ_single β P i F ((splitLinkEquiv i).symm (u, V)) *
          wilsonWeight β P ((splitLinkEquiv i).symm (u, V)) ∂μ_single =
        (heatBathOp μ_single β P i F U₀ * wilsonWeight β (nonIncidentPlaqs P i) U₀) *
          condWilsonZ μ_single β P i U₀ := by
    have hfun :
        (fun u => heatBathOp μ_single β P i F ((splitLinkEquiv i).symm (u, V)) *
          wilsonWeight β P ((splitLinkEquiv i).symm (u, V))) =
        fun u => (heatBathOp μ_single β P i F U₀ * wilsonWeight β (nonIncidentPlaqs P i) U₀) *
          condWilsonWeight β P i U₀ u := by
      funext u
      rw [hPF_const u, hwt_split u]
      ring
    rw [hfun, integral_const_mul]
    rfl
  have hrhs :
      ∫ u, F ((splitLinkEquiv i).symm (u, V)) *
          wilsonWeight β P ((splitLinkEquiv i).symm (u, V)) ∂μ_single =
        (∫ u, F (Function.update U₀ i u) * condWilsonWeight β P i U₀ u ∂μ_single) *
          wilsonWeight β (nonIncidentPlaqs P i) U₀ := by
    have hfun :
        (fun u => F ((splitLinkEquiv i).symm (u, V)) *
          wilsonWeight β P ((splitLinkEquiv i).symm (u, V))) =
        fun u => (F (Function.update U₀ i u) * condWilsonWeight β P i U₀ u) *
          wilsonWeight β (nonIncidentPlaqs P i) U₀ := by
      funext u
      rw [hU_eq u, wilsonWeight_split_link]
      ring
    rw [hfun, integral_mul_const]
  dsimp only
  rw [hlhs, hrhs]
  unfold heatBathOp condWilsonExpect
  have hZne : condWilsonZ μ_single β P i U₀ ≠ 0 := (condWilsonZ_pos μ_single β P i U₀).ne'
  field_simp [hZne]

/-- **Exact DLR Invariance of `heatBathOp` under `wilsonMeasure`:**
    `∫ U, heatBathOp μ_single β P i F U ∂(wilsonMeasure μ₀ β P) = ∫ U, F U ∂(wilsonMeasure μ₀ β P)`. -/
theorem integral_wilsonMeasure_heatBathOp (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N)
    {F : (Fin N → SU2) → ℝ} {M : ℝ}
    (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M) :
    ∫ U, heatBathOp μ_single β P i F U ∂(wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P) =
      ∫ U, F U ∂(wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P) := by
  rw [integral_wilsonMeasure_eq_wilsonExpect, integral_wilsonMeasure_eq_wilsonExpect]
  exact wilsonExpect_heatBathOp μ_single β P i hF hF_bd

/-- **Exact Covariance Invariance under Single-Link Heat-Bath off `supp(G)`:**
    If `G` does not depend on link `i`, then `cov μ_W (heatBathOp μ_single β P i F) G = cov μ_W F G`. -/
theorem cov_wilsonMeasure_heatBathOp_eq (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N)
    {F G : (Fin N → SU2) → ℝ} {MF MG : ℝ}
    (hF : Measurable F) (hG : Measurable G)
    (hF_bd : ∀ U, |F U| ≤ MF) (hG_bd : ∀ U, |G U| ≤ MG)
    (hG_indep : ∀ U u, G (Function.update U i u) = G U) :
    cov (wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P)
        (heatBathOp μ_single β P i F) G =
      cov (wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P) F G := by
  set μ_W := wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P
  haveI : IsProbabilityMeasure μ_W := isProbabilityMeasure_wilsonMeasure _ β P
  have hMF : 0 ≤ MF := le_trans (abs_nonneg _) (hF_bd (fun _ => SU2.one))
  have hMG : 0 ≤ MG := le_trans (abs_nonneg _) (hG_bd (fun _ => SU2.one))
  have hPF_meas : Measurable (heatBathOp μ_single β P i F) :=
    measurable_heatBathOp μ_single β P i hF
  have hPF_bd : ∀ U, |heatBathOp μ_single β P i F U| ≤ MF :=
    fun U => abs_heatBathOp_le μ_single β P i hF hF_bd U
  have hG_int : Integrable G μ_W :=
    Integrable.of_bound hG.aestronglyMeasurable MG
      (Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hG_bd U)
  have hFG_int : Integrable (fun U => F U * G U) μ_W :=
    Integrable.of_bound (hF.mul hG).aestronglyMeasurable (MF * MG)
      (Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hF_bd U) (hG_bd U) (abs_nonneg _) hMF)
  have hPFG_int : Integrable (fun U => heatBathOp μ_single β P i F U * G U) μ_W :=
    Integrable.of_bound (hPF_meas.mul hG).aestronglyMeasurable (MF * MG)
      (Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hPF_bd U) (hG_bd U) (abs_nonneg _) hMF)
  rw [cov_eq_expect_mul_sub μ_W hPFG_int hG_int, cov_eq_expect_mul_sub μ_W hFG_int hG_int]
  unfold expect
  have h1 : ∫ U, heatBathOp μ_single β P i F U ∂μ_W = ∫ U, F U ∂μ_W :=
    integral_wilsonMeasure_heatBathOp μ_single β P i hF hF_bd
  have h2 : ∫ U, heatBathOp μ_single β P i F U * G U ∂μ_W = ∫ U, F U * G U ∂μ_W := by
    have hfun : (fun U => heatBathOp μ_single β P i F U * G U) =
        heatBathOp μ_single β P i (fun W => F W * G W) := by
      funext U
      exact (heatBathOp_mul_of_indep μ_single β P i F G hG_indep U).symm
    rw [hfun]
    exact integral_wilsonMeasure_heatBathOp μ_single β P i (hF.mul hG) (fun U => by
      rw [abs_mul]; exact mul_le_mul (hF_bd U) (hG_bd U) (abs_nonneg _) hMF)
  rw [h1, h2]

end HeatBathOperator

-- ============================================================================
-- Section 2: Sharp `tanh` Dobrushin Matrix & Single-Link Oscillation Update
-- ============================================================================

section SharpDobrushinAndOscUpdate

variable {V : Type*} {N : ℕ} {src dst : Fin N → V}

/-- Nonnegativity of `Real.tanh x` for `0 ≤ x`. -/
lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x :=
  MathIR.RealTanh.tanh_nonneg hx

/-- Strict positivity of `Real.tanh x` for `0 < x`. -/
lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x :=
  MathIR.RealTanh.tanh_pos hx

/-- Subadditivity of `Real.tanh` on `[0, ∞)`: `Real.tanh (a + b) ≤ Real.tanh a + Real.tanh b`. -/
theorem tanh_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.tanh (a + b) ≤ Real.tanh a + Real.tanh b := by
  rw [tanh_eq_exp_ratio, tanh_eq_exp_ratio, tanh_eq_exp_ratio]
  set ea := Real.exp (2 * a)
  set eb := Real.exp (2 * b)
  have hea : 1 ≤ ea := Real.one_le_exp (by linarith)
  have heb : 1 ≤ eb := Real.one_le_exp (by linarith)
  have hab : Real.exp (2 * (a + b)) = ea * eb := by
    have : 2 * (a + b) = 2 * a + 2 * b := by ring
    rw [this, Real.exp_add]
  rw [hab]
  have hda : 0 < ea + 1 := by linarith
  have hdb : 0 < eb + 1 := by linarith
  have hdab : 0 < ea * eb + 1 := by nlinarith
  rw [div_add_div _ _ hda.ne' hdb.ne', div_le_div_iff₀ hdab (mul_pos hda hdb)]
  have hdiff :
      ((ea - 1) * (eb + 1) + (ea + 1) * (eb - 1)) * (ea * eb + 1) -
        (ea * eb - 1) * ((ea + 1) * (eb + 1)) =
      (ea - 1) * (eb - 1) * (ea * eb - 1) := by ring
  have hprod_nn : 0 ≤ (ea - 1) * (eb - 1) * (ea * eb - 1) := by
    have h1 : 0 ≤ ea - 1 := by linarith
    have h2 : 0 ≤ eb - 1 := by linarith
    have h3 : 0 ≤ ea * eb - 1 := by nlinarith
    exact mul_nonneg (mul_nonneg h1 h2) h3
  linarith

/-- Natural-multiple subadditivity: `Real.tanh (x * n) ≤ n * Real.tanh x` for `0 ≤ x`. -/
theorem tanh_mul_nat_le {x : ℝ} (hx : 0 ≤ x) :
    ∀ n : ℕ, Real.tanh (x * (n : ℝ)) ≤ (n : ℝ) * Real.tanh x
  | 0 => by simp
  | n + 1 => by
      have hrew : x * ((n + 1 : ℕ) : ℝ) = x * (n : ℝ) + x := by push_cast; ring
      rw [hrew]
      have hsub := tanh_add_le (mul_nonneg hx (Nat.cast_nonneg n)) hx
      have ih := tanh_mul_nat_le hx n
      push_cast
      linarith

/-- **Single-Neighbor Conditional Total-Variation Bound for All Real Couplings `β : ℝ`:**
    `|condWilsonExpect μ_single β P i U' f - condWilsonExpect μ_single β P i U f| ≤ Real.tanh (|β| * |sharedPlaqs P i j|)`. -/
theorem condWilsonExpect_single_neighbor_tanh_abs_bound
    (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (i j : Fin N) {U U' : Fin N → SU2}
    (hagree : ∀ k, k ≠ j → U' k = U k)
    {f : SU2 → ℝ} (hf_meas : Measurable f)
    (hf_lo : ∀ u, 0 ≤ f u) (hf_hi : ∀ u, f u ≤ 1) :
    |condWilsonExpect μ_single β P i U' f - condWilsonExpect μ_single β P i U f| ≤
      Real.tanh (|β| * ((sharedPlaqs P i j).card : ℝ)) := by
  haveI : IsProbabilityMeasure (condWilsonMeasure μ_single β P i U) :=
    isProbabilityMeasure_condWilsonMeasure μ_single β P i U
  set Δ : SU2 → ℝ := fun u => β * (condWilsonAction P i U' u - condWilsonAction P i U u)
  set B : ℝ := 2 * |β| * ((sharedPlaqs P i j).card : ℝ)
  have hΔ_meas : Measurable Δ :=
    measurable_const.mul ((measurable_condWilsonAction P i U').sub (measurable_condWilsonAction P i U))
  have hΔ_abs : ∀ u, |Δ u| ≤ B := fun u => by
    dsimp [Δ, B]
    rw [abs_mul]
    calc
      |β| * |condWilsonAction P i U' u - condWilsonAction P i U u|
        ≤ |β| * (2 * ((sharedPlaqs P i j).card : ℝ)) :=
          mul_le_mul_of_nonneg_left (abs_condWilsonAction_sub_le P i j hagree u) (abs_nonneg β)
      _ = 2 * |β| * ((sharedPlaqs P i j).card : ℝ) := by ring
  rw [condWilsonExpect_eq_tiltedExpect μ_single β P i U U' f,
      ← integral_condWilsonMeasure_eq μ_single β P i U f]
  have hbound := abs_tiltedExpect_sub_le_tanh (condWilsonMeasure μ_single β P i U)
    hΔ_meas hf_meas (fun u => (abs_le.mp (hΔ_abs u)).1) (fun u => (abs_le.mp (hΔ_abs u)).2)
    hf_lo hf_hi
  have harg : (B - -B) / 4 = |β| * ((sharedPlaqs P i j).card : ℝ) := by dsimp [B]; ring
  rwa [harg] at hbound

/-- **Sharp 4D `SU(2)` Wilson Dobrushin Interdependence Matrix (`tanh` form):**
    `sharpDobrushin β P i j = 0` for `i = j` and `Real.tanh (|β| * |sharedPlaqs P i j|)` for `i ≠ j`. -/
noncomputable def sharpDobrushin (β : ℝ) (P : Finset (Plaq src dst)) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if i = j then 0 else Real.tanh (|β| * ((sharedPlaqs P i j).card : ℝ))

lemma sharpDobrushin_nonneg (β : ℝ) (P : Finset (Plaq src dst)) (i j : Fin N) :
    0 ≤ sharpDobrushin β P i j := by
  unfold sharpDobrushin
  split_ifs
  · exact le_rfl
  · exact tanh_nonneg_of_nonneg (mul_nonneg (abs_nonneg β) (Nat.cast_nonneg _))

lemma sharpDobrushin_diag (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N) :
    sharpDobrushin β P i i = 0 := by
  simp [sharpDobrushin]

lemma sharpDobrushin_symm (β : ℝ) (P : Finset (Plaq src dst)) (i j : Fin N) :
    sharpDobrushin β P i j = sharpDobrushin β P j i := by
  unfold sharpDobrushin
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h, sharedPlaqs_comm]

/-- General-dimension row-sum bound for `sharpDobrushin`:
    if every link lies in at most `d_plaq` plaquettes, then every row sum is at most
    `(3 * d_plaq) * Real.tanh |β|`. -/
theorem sharpDobrushin_row_sum_le (β : ℝ) (P : Finset (Plaq src dst)) (d_plaq : ℕ)
    (hdeg : ∀ i : Fin N, (incidentPlaqs P i).card ≤ d_plaq) (i : Fin N) :
    ∑ j : Fin N, sharpDobrushin β P i j ≤ (3 * d_plaq : ℝ) * Real.tanh |β| := by
  have hstep :
      ∑ j : Fin N, sharpDobrushin β P i j ≤
        ∑ j : Fin N, ((if i = j then 0 else (sharedPlaqs P i j).card : ℕ) : ℝ) * Real.tanh |β| := by
    refine Finset.sum_le_sum fun j _ => ?_
    unfold sharpDobrushin
    by_cases h : i = j
    · simp [h]
    · simp only [h, ↓reduceIte]
      exact tanh_mul_nat_le (abs_nonneg β) (sharedPlaqs P i j).card
  have hnat : ∑ j : Fin N, (if i = j then 0 else (sharedPlaqs P i j).card) ≤ 3 * d_plaq :=
    le_trans (sum_sharedPlaqs_card_le_three_mul_incident P i) (Nat.mul_le_mul_left 3 (hdeg i))
  have hreal : ((∑ j : Fin N, (if i = j then 0 else (sharedPlaqs P i j).card) : ℕ) : ℝ) ≤
      (3 * d_plaq : ℝ) := by exact_mod_cast hnat
  calc
    ∑ j : Fin N, sharpDobrushin β P i j
        ≤ ∑ j : Fin N, ((if i = j then 0 else (sharedPlaqs P i j).card : ℕ) : ℝ) * Real.tanh |β| :=
          hstep
    _ = ((∑ j : Fin N, (if i = j then 0 else (sharedPlaqs P i j).card) : ℕ) : ℝ) * Real.tanh |β| := by
          rw [← Finset.sum_mul, Nat.cast_sum]
    _ ≤ (3 * d_plaq : ℝ) * Real.tanh |β| :=
          mul_le_mul_of_nonneg_right hreal (tanh_nonneg_of_nonneg (abs_nonneg β))

/-- 4D hypercubic specialization (`d_plaq = 6`): every row sum of `sharpDobrushin β P` is
    at most `18 * Real.tanh |β|`. -/
theorem sharpDobrushin_4d_row_sum_le (β : ℝ) (P : Finset (Plaq src dst))
    (h4d : ∀ i : Fin N, (incidentPlaqs P i).card ≤ 6) (i : Fin N) :
    ∑ j : Fin N, sharpDobrushin β P i j ≤ 18 * Real.tanh |β| := by
  have h := sharpDobrushin_row_sum_le β P 6 h4d i
  norm_num at h
  exact h

/-- Finite-range vanishing of `sharpDobrushin β P`. -/
lemma sharpDobrushin_eq_zero_of_dist_gt {R : ℕ}
    (dist : Fin N → Fin N → ℕ) (β : ℝ) (P : Finset (Plaq src dst))
    (hplaq_range : ∀ p ∈ P, ∀ i j : Fin N,
      plaqHasLink i p = true → plaqHasLink j p = true → dist i j ≤ R)
    (i j : Fin N) (hgt : R < dist i j) :
    sharpDobrushin β P i j = 0 := by
  unfold sharpDobrushin
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    have hemp : sharedPlaqs P i j = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hboth⟩
      rcases Bool.and_eq_true_iff.mp hboth with ⟨hi, hj⟩
      have hle := hplaq_range p hpP i j hi hj
      omega
    simp [hemp]

/-- Single-site oscillation update map induced by `heatBathOp` at site `i`:
    resets coordinate `i` to `0` and propagates `C i j * osc i` to every `j ≠ i`. -/
def oscUpdate (C : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) (osc : Fin N → ℝ) (j : Fin N) : ℝ :=
  if j = i then 0 else osc j + C i j * osc i

lemma oscUpdate_nonneg {C : Matrix (Fin N) (Fin N) ℝ} (hC : ∀ a b, 0 ≤ C a b)
    (i : Fin N) {osc : Fin N → ℝ} (hosc : ∀ j, 0 ≤ osc j) (j : Fin N) :
    0 ≤ oscUpdate C i osc j := by
  unfold oscUpdate
  split_ifs
  · exact le_rfl
  · exact add_nonneg (hosc j) (mul_nonneg (hC i j) (hosc i))

/-- **Exact Single-Link Oscillation Update for `heatBathOp`:**
    If `F` is measurable with `HasSiteOsc F osc`, then `heatBathOp μ_single β P i F`
    satisfies `HasSiteOsc (heatBathOp μ_single β P i F) (oscUpdate (sharpDobrushin β P) i osc)` —
    zero oscillation at `i`, and `≤ osc j + sharpDobrushin β P i j * osc i` at every `j ≠ i`
    (sharp, with NO factor-of-2 loss). -/
theorem hasSiteOsc_heatBathOp (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N)
    {F : (Fin N → SU2) → ℝ} {osc : Fin N → ℝ}
    (hF : Measurable F) (hOsc : HasSiteOsc F osc) :
    HasSiteOsc (heatBathOp μ_single β P i F) (oscUpdate (sharpDobrushin β P) i osc) := by
  intro j U U' hagree
  unfold oscUpdate
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte]
    have hU' : U' = Function.update U j (U' j) := by
      funext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [Function.update_of_ne hk, (hagree k hk).symm]
    rw [hU', heatBathOp_update_self, sub_self, abs_zero]
  · simp only [hji, ↓reduceIte]
    have hij : i ≠ j := Ne.symm hji
    -- Split `P_i F U - P_i F U'` into observable variation (Term 1) and kernel variation (Term 2).
    set gU : SU2 → ℝ := fun u => F (Function.update U i u)
    set gU' : SU2 → ℝ := fun u => F (Function.update U' i u)
    have hsplit :
        heatBathOp μ_single β P i F U - heatBathOp μ_single β P i F U' =
          (condWilsonExpect μ_single β P i U' gU - condWilsonExpect μ_single β P i U' gU') +
          (condWilsonExpect μ_single β P i U gU - condWilsonExpect μ_single β P i U' gU) := by
      unfold heatBathOp; ring
    have hgU_meas : Measurable gU := hF.comp (measurable_update_link i U)
    have hgU'_meas : Measurable gU' := hF.comp (measurable_update_link i U')
    have hosc_i_nn : 0 ≤ osc i := hasSiteOsc_nonneg hOsc U i
    have hosc_j_nn : 0 ≤ osc j := hasSiteOsc_nonneg hOsc U j
    have hgU_osc : ∀ u v : SU2, |gU u - gU v| ≤ osc i := fun u v => by
      refine hOsc i (Function.update U i u) (Function.update U i v) fun k hk => ?_
      simp [Function.update_of_ne hk]
    have hgU'_osc : ∀ u v : SU2, |gU' u - gU' v| ≤ osc i := fun u v => by
      refine hOsc i (Function.update U' i u) (Function.update U' i v) fun k hk => ?_
      simp [Function.update_of_ne hk]
    have hgU_bd : ∀ u, |gU u| ≤ |gU SU2.one| + osc i := fun u => by
      have := hgU_osc u SU2.one
      have htri := abs_sub_abs_le_abs_sub (gU u) (gU SU2.one)
      linarith
    have hgU'_bd : ∀ u, |gU' u| ≤ |gU' SU2.one| + osc i := fun u => by
      have := hgU'_osc u SU2.one
      have htri := abs_sub_abs_le_abs_sub (gU' u) (gU' SU2.one)
      linarith
    -- Term 1: `|κ_i(gU | U') - κ_i(gU' | U')| ≤ osc j`.
    have hterm1 :
        |condWilsonExpect μ_single β P i U' gU - condWilsonExpect μ_single β P i U' gU'| ≤ osc j := by
      haveI : IsProbabilityMeasure (condWilsonMeasure μ_single β P i U') :=
        isProbabilityMeasure_condWilsonMeasure μ_single β P i U'
      rw [← integral_condWilsonMeasure_eq, ← integral_condWilsonMeasure_eq]
      have hi1 := integrable_condWilsonMeasure_of_bound μ_single β P i U' hgU_meas hgU_bd
      have hi2 := integrable_condWilsonMeasure_of_bound μ_single β P i U' hgU'_meas hgU'_bd
      rw [← integral_sub hi1 hi2]
      calc
        |∫ u, (gU u - gU' u) ∂(condWilsonMeasure μ_single β P i U')|
            ≤ ∫ u, |gU u - gU' u| ∂(condWilsonMeasure μ_single β P i U') :=
              abs_integral_le_integral_abs
        _ ≤ ∫ _u, osc j ∂(condWilsonMeasure μ_single β P i U') := by
              refine integral_mono (hi1.sub hi2).abs (integrable_const _) fun u => ?_
              refine hOsc j (Function.update U i u) (Function.update U' i u) fun k hk => ?_
              by_cases hki : k = i
              · subst hki; simp
              · simp [Function.update_of_ne hki, hagree k hk]
        _ = osc j := by simp
    -- Term 2: `|κ_i(gU | U) - κ_i(gU | U')| ≤ sharpDobrushin β P i j * osc i`.
    have hterm2 :
        |condWilsonExpect μ_single β P i U gU - condWilsonExpect μ_single β P i U' gU| ≤
          sharpDobrushin β P i j * osc i := by
      rcases eq_or_lt_of_le hosc_i_nn with hzero | hpos
      · have hconst : ∀ u, gU u = gU SU2.one := fun u => by
          have h := hgU_osc u SU2.one
          rw [← hzero] at h
          linarith [abs_nonpos_iff.mp h]
        haveI : IsProbabilityMeasure (condWilsonMeasure μ_single β P i U) :=
          isProbabilityMeasure_condWilsonMeasure μ_single β P i U
        haveI : IsProbabilityMeasure (condWilsonMeasure μ_single β P i U') :=
          isProbabilityMeasure_condWilsonMeasure μ_single β P i U'
        rw [← integral_condWilsonMeasure_eq, ← integral_condWilsonMeasure_eq]
        simp [hconst, ← hzero]
      · -- Shift and rescale `gU` to `[0, 1]` using `m = sInf (Set.range gU)`.
        have hbdd : BddBelow (Set.range gU) := by
          refine ⟨gU SU2.one - osc i, ?_⟩
          rintro _ ⟨u, rfl⟩
          have := (abs_le.mp (hgU_osc u SU2.one)).1
          linarith
        have hne : (Set.range gU).Nonempty := ⟨gU SU2.one, SU2.one, rfl⟩
        set m : ℝ := sInf (Set.range gU)
        have hm_le : ∀ u, m ≤ gU u := fun u => csInf_le hbdd ⟨u, rfl⟩
        have hle_m : ∀ u, gU u ≤ m + osc i := fun u => by
          have hlb : gU u - osc i ≤ m := by
            refine le_csInf hne ?_
            rintro _ ⟨v, rfl⟩
            have := (abs_le.mp (hgU_osc u v)).2
            linarith
          linarith
        set h : SU2 → ℝ := fun u => (gU u - m) / osc i
        have hh_meas : Measurable h := (hgU_meas.sub measurable_const).div_const (osc i)
        have hh_lo : ∀ u, 0 ≤ h u := fun u => div_nonneg (by linarith [hm_le u]) hpos.le
        have hh_hi : ∀ u, h u ≤ 1 := fun u => (div_le_one hpos).mpr (by linarith [hle_m u])
        have hg_rew : ∀ u, gU u = m + osc i * h u := fun u => by
          dsimp [h]; field_simp [hpos.ne']; ring
        have hkappa_rew : ∀ W : Fin N → SU2,
            condWilsonExpect μ_single β P i W gU =
              m + osc i * condWilsonExpect μ_single β P i W h := fun W => by
          haveI : IsProbabilityMeasure (condWilsonMeasure μ_single β P i W) :=
            isProbabilityMeasure_condWilsonMeasure μ_single β P i W
          have hhi_int : Integrable h (condWilsonMeasure μ_single β P i W) :=
            integrable_condWilsonMeasure_of_bound μ_single β P i W hh_meas
              (fun u => abs_le.mpr ⟨by linarith [hh_lo u], hh_hi u⟩)
          rw [← integral_condWilsonMeasure_eq, ← integral_condWilsonMeasure_eq]
          simp_rw [hg_rew]
          rw [integral_add (integrable_const m) (hhi_int.const_mul (osc i)),
              integral_const_mul]
          simp
        rw [hkappa_rew U, hkappa_rew U']
        have hdiff_eq :
            (m + osc i * condWilsonExpect μ_single β P i U h) -
              (m + osc i * condWilsonExpect μ_single β P i U' h) =
            osc i * (condWilsonExpect μ_single β P i U h -
              condWilsonExpect μ_single β P i U' h) := by ring
        rw [hdiff_eq, abs_mul, abs_of_pos hpos, abs_sub_comm]
        have htv := condWilsonExpect_single_neighbor_tanh_abs_bound μ_single β P i j
          (fun k hk => (hagree k hk).symm) hh_meas hh_lo hh_hi
        have hC_eq : sharpDobrushin β P i j = Real.tanh (|β| * ((sharedPlaqs P i j).card : ℝ)) := by
          unfold sharpDobrushin; simp [hij]
        rw [hC_eq, mul_comm]
        exact mul_le_mul_of_nonneg_right htv hpos.le
    calc
      |heatBathOp μ_single β P i F U - heatBathOp μ_single β P i F U'|
          = |(condWilsonExpect μ_single β P i U' gU - condWilsonExpect μ_single β P i U' gU') +
              (condWilsonExpect μ_single β P i U gU - condWilsonExpect μ_single β P i U' gU)| := by
            rw [hsplit]
      _ ≤ |condWilsonExpect μ_single β P i U' gU - condWilsonExpect μ_single β P i U' gU'| +
            |condWilsonExpect μ_single β P i U gU - condWilsonExpect μ_single β P i U' gU| :=
            abs_add_le _ _
      _ ≤ osc j + sharpDobrushin β P i j * osc i := add_le_add hterm1 hterm2

end SharpDobrushinAndOscUpdate

-- ============================================================================
-- Section 3: Sequential Heat-Bath Sweep, Gauss–Seidel Contraction & Convergence
-- ============================================================================

section HeatBathSweep

variable {V : Type*} {N : ℕ} {src dst : Fin N → V}

/-- Single step of a sequential heat-bath sweep skipping a frozen support `S : Finset (Fin N)`. -/
noncomputable def heatBathStepOff (μ_single : Measure SU2) (β : ℝ) (P : Finset (Plaq src dst))
    (S : Finset (Fin N)) (k : ℕ) (F : (Fin N → SU2) → ℝ) : (Fin N → SU2) → ℝ :=
  if h : k < N then
    if ⟨k, h⟩ ∈ S then F else heatBathOp μ_single β P ⟨k, h⟩ F
  else F

/-- Partial sequential heat-bath sweep over sites `0, ..., k - 1` skipping `S`. -/
noncomputable def heatBathPrefixOff (μ_single : Measure SU2) (β : ℝ) (P : Finset (Plaq src dst))
    (S : Finset (Fin N)) : ℕ → ((Fin N → SU2) → ℝ) → ((Fin N → SU2) → ℝ)
  | 0, F => F
  | k + 1, F => heatBathStepOff μ_single β P S k (heatBathPrefixOff μ_single β P S k F)

/-- Full sequential heat-bath sweep over all links `i ∉ S`. -/
noncomputable def heatBathSweepOff (μ_single : Measure SU2) (β : ℝ) (P : Finset (Plaq src dst))
    (S : Finset (Fin N)) (F : (Fin N → SU2) → ℝ) : (Fin N → SU2) → ℝ :=
  heatBathPrefixOff μ_single β P S N F

/-- Full sequential heat-bath sweep over all `N` links (`S = ∅`). -/
noncomputable def heatBathSweep (μ_single : Measure SU2) (β : ℝ) (P : Finset (Plaq src dst))
    (F : (Fin N → SU2) → ℝ) : (Fin N → SU2) → ℝ :=
  heatBathSweepOff μ_single β P ∅ F

/-- Matching oscillation-vector step skipping `S`. -/
def oscStepOff (C : Matrix (Fin N) (Fin N) ℝ) (S : Finset (Fin N)) (k : ℕ)
    (osc : Fin N → ℝ) : Fin N → ℝ :=
  if h : k < N then
    if ⟨k, h⟩ ∈ S then osc else oscUpdate C ⟨k, h⟩ osc
  else osc

/-- Matching partial oscillation sweep over `0, ..., k - 1` skipping `S`. -/
def oscPrefixOff (C : Matrix (Fin N) (Fin N) ℝ) (S : Finset (Fin N)) :
    ℕ → (Fin N → ℝ) → (Fin N → ℝ)
  | 0, osc => osc
  | k + 1, osc => oscStepOff C S k (oscPrefixOff C S k osc)

/-- Matching full oscillation sweep over all links `i ∉ S`. -/
def oscSweepOff (C : Matrix (Fin N) (Fin N) ℝ) (S : Finset (Fin N))
    (osc : Fin N → ℝ) : Fin N → ℝ :=
  oscPrefixOff C S N osc

lemma measurable_heatBathStepOff (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (S : Finset (Fin N)) (k : ℕ)
    {F : (Fin N → SU2) → ℝ} (hF : Measurable F) :
    Measurable (heatBathStepOff μ_single β P S k F) := by
  unfold heatBathStepOff
  split_ifs
  · exact hF
  · exact measurable_heatBathOp μ_single β P _ hF
  · exact hF

lemma measurable_heatBathPrefixOff (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (S : Finset (Fin N))
    {F : (Fin N → SU2) → ℝ} (hF : Measurable F) :
    ∀ k, Measurable (heatBathPrefixOff μ_single β P S k F)
  | 0 => hF
  | k + 1 => measurable_heatBathStepOff μ_single β P S k
      (measurable_heatBathPrefixOff μ_single β P S hF k)

lemma measurable_heatBathSweepOff (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (S : Finset (Fin N))
    {F : (Fin N → SU2) → ℝ} (hF : Measurable F) :
    Measurable (heatBathSweepOff μ_single β P S F) :=
  measurable_heatBathPrefixOff μ_single β P S hF N

lemma abs_heatBathPrefixOff_le (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (S : Finset (Fin N))
    {F : (Fin N → SU2) → ℝ} {M : ℝ} (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M) :
    ∀ k U, |heatBathPrefixOff μ_single β P S k F U| ≤ M
  | 0, U => hF_bd U
  | k + 1, U => by
      dsimp [heatBathPrefixOff, heatBathStepOff]
      split_ifs
      · exact abs_heatBathPrefixOff_le μ_single β P S hF hF_bd k U
      · exact abs_heatBathOp_le μ_single β P _
          (measurable_heatBathPrefixOff μ_single β P S hF k)
          (abs_heatBathPrefixOff_le μ_single β P S hF hF_bd k) U
      · exact abs_heatBathPrefixOff_le μ_single β P S hF hF_bd k U

lemma abs_heatBathSweepOff_le (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (S : Finset (Fin N))
    {F : (Fin N → SU2) → ℝ} {M : ℝ} (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M) (U : Fin N → SU2) :
    |heatBathSweepOff μ_single β P S F U| ≤ M :=
  abs_heatBathPrefixOff_le μ_single β P S hF hF_bd N U

/-- Exact oscillation propagation through `heatBathPrefixOff`. -/
lemma hasSiteOsc_heatBathPrefixOff (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (S : Finset (Fin N))
    {F : (Fin N → SU2) → ℝ} {osc : Fin N → ℝ}
    (hF : Measurable F) (hOsc : HasSiteOsc F osc) :
    ∀ k, HasSiteOsc (heatBathPrefixOff μ_single β P S k F)
      (oscPrefixOff (sharpDobrushin β P) S k osc)
  | 0 => hOsc
  | k + 1 => by
      dsimp [heatBathPrefixOff, heatBathStepOff, oscPrefixOff, oscStepOff]
      split_ifs
      · exact hasSiteOsc_heatBathPrefixOff μ_single β P S hF hOsc k
      · exact hasSiteOsc_heatBathOp μ_single β P _
          (measurable_heatBathPrefixOff μ_single β P S hF k)
          (hasSiteOsc_heatBathPrefixOff μ_single β P S hF hOsc k)
      · exact hasSiteOsc_heatBathPrefixOff μ_single β P S hF hOsc k

/-- Exact oscillation propagation through `heatBathSweepOff`. -/
theorem hasSiteOsc_heatBathSweepOff (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (S : Finset (Fin N))
    {F : (Fin N → SU2) → ℝ} {osc : Fin N → ℝ}
    (hF : Measurable F) (hOsc : HasSiteOsc F osc) :
    HasSiteOsc (heatBathSweepOff μ_single β P S F) (oscSweepOff (sharpDobrushin β P) S osc) :=
  hasSiteOsc_heatBathPrefixOff μ_single β P S hF hOsc N

/-- Exact DLR invariance of `heatBathSweepOff` under `wilsonExpect`. -/
theorem wilsonExpect_heatBathSweepOff (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (S : Finset (Fin N))
    {F : (Fin N → SU2) → ℝ} {M : ℝ} (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M) :
    wilsonExpect (Measure.pi (fun _ : Fin N => μ_single)) β P (heatBathSweepOff μ_single β P S F) =
      wilsonExpect (Measure.pi (fun _ : Fin N => μ_single)) β P F := by
  have hrec : ∀ k,
      wilsonExpect (Measure.pi (fun _ : Fin N => μ_single)) β P
        (heatBathPrefixOff μ_single β P S k F) =
      wilsonExpect (Measure.pi (fun _ : Fin N => μ_single)) β P F := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      dsimp [heatBathPrefixOff, heatBathStepOff]
      split_ifs
      · exact ih
      · rw [wilsonExpect_heatBathOp μ_single β P _
          (measurable_heatBathPrefixOff μ_single β P S hF k)
          (abs_heatBathPrefixOff_le μ_single β P S hF hF_bd k), ih]
      · exact ih
  exact hrec N

/-- Exact invariance of connected covariance under `heatBathSweepOff S` whenever `G` is
    supported on `S`. -/
theorem cov_wilsonMeasure_heatBathSweepOff_eq (μ_single : Measure SU2)
    [IsProbabilityMeasure μ_single] (β : ℝ) (P : Finset (Plaq src dst)) (S : Finset (Fin N))
    {F G : (Fin N → SU2) → ℝ} {MF MG : ℝ}
    (hF : Measurable F) (hG : Measurable G)
    (hF_bd : ∀ U, |F U| ≤ MF) (hG_bd : ∀ U, |G U| ≤ MG)
    (hG_supp : ∀ i : Fin N, i ∉ S → ∀ U u, G (Function.update U i u) = G U) :
    cov (wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P)
        (heatBathSweepOff μ_single β P S F) G =
      cov (wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P) F G := by
  have hrec : ∀ k,
      cov (wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P)
        (heatBathPrefixOff μ_single β P S k F) G =
      cov (wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P) F G := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      dsimp [heatBathPrefixOff, heatBathStepOff]
      split_ifs with hlt hmem
      · exact ih
      · rw [cov_wilsonMeasure_heatBathOp_eq μ_single β P ⟨k, hlt⟩
          (measurable_heatBathPrefixOff μ_single β P S hF k) hG
          (abs_heatBathPrefixOff_le μ_single β P S hF hF_bd k) hG_bd
          (hG_supp ⟨k, hlt⟩ hmem), ih]
      · exact ih
  exact hrec N

/-- Iterated `heatBathSweepOff` preserves measurability, bounds, oscillation, and covariance. -/
lemma iter_heatBathSweepOff_props (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (S : Finset (Fin N))
    {F : (Fin N → SU2) → ℝ} {osc : Fin N → ℝ} {MF : ℝ}
    (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ MF) (hOsc : HasSiteOsc F osc) :
    ∀ m : ℕ,
      Measurable ((heatBathSweepOff μ_single β P S)^[m] F) ∧
      (∀ U, |((heatBathSweepOff μ_single β P S)^[m] F) U| ≤ MF) ∧
      HasSiteOsc ((heatBathSweepOff μ_single β P S)^[m] F)
        ((oscSweepOff (sharpDobrushin β P) S)^[m] osc) ∧
      wilsonExpect (Measure.pi (fun _ : Fin N => μ_single)) β P
        ((heatBathSweepOff μ_single β P S)^[m] F) =
        wilsonExpect (Measure.pi (fun _ : Fin N => μ_single)) β P F
  | 0 => ⟨hF, hF_bd, hOsc, rfl⟩
  | m + 1 => by
      rcases iter_heatBathSweepOff_props μ_single β P S hF hF_bd hOsc m with
        ⟨hm, hbd, hosc, hexp⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine ⟨measurable_heatBathSweepOff μ_single β P S hm,
        abs_heatBathSweepOff_le μ_single β P S hm hbd,
        hasSiteOsc_heatBathSweepOff μ_single β P S hm hosc, ?_⟩
      rw [wilsonExpect_heatBathSweepOff μ_single β P S hm hbd, hexp]

lemma cov_iter_heatBathSweepOff_eq (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (S : Finset (Fin N))
    {F G : (Fin N → SU2) → ℝ} {osc : Fin N → ℝ} {MF MG : ℝ}
    (hF : Measurable F) (hG : Measurable G)
    (hF_bd : ∀ U, |F U| ≤ MF) (hG_bd : ∀ U, |G U| ≤ MG)
    (hOsc : HasSiteOsc F osc)
    (hG_supp : ∀ i : Fin N, i ∉ S → ∀ U u, G (Function.update U i u) = G U) :
    ∀ m : ℕ,
      cov (wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P)
        ((heatBathSweepOff μ_single β P S)^[m] F) G =
      cov (wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P) F G
  | 0 => rfl
  | m + 1 => by
      rcases iter_heatBathSweepOff_props μ_single β P S hF hF_bd hOsc m with ⟨hm, hbd, _, _⟩
      rw [Function.iterate_succ_apply',
          cov_wilsonMeasure_heatBathSweepOff_eq μ_single β P S hm hG hbd hG_bd hG_supp,
          cov_iter_heatBathSweepOff_eq μ_single β P S hF hG hF_bd hG_bd hOsc hG_supp m]

-- ----------------------------------------------------------------------------
-- Exact Gauss–Seidel `ℓ¹` Contraction & Weighted Exponential Potential
-- ----------------------------------------------------------------------------

lemma oscPrefixOff_nonneg {C : Matrix (Fin N) (Fin N) ℝ} (hC : ∀ a b, 0 ≤ C a b)
    (S : Finset (Fin N)) {osc : Fin N → ℝ} (hosc : ∀ j, 0 ≤ osc j) :
    ∀ k j, 0 ≤ oscPrefixOff C S k osc j
  | 0, j => hosc j
  | k + 1, j => by
      dsimp [oscPrefixOff, oscStepOff]
      split_ifs
      · exact oscPrefixOff_nonneg hC S hosc k j
      · exact oscUpdate_nonneg hC _ (oscPrefixOff_nonneg hC S hosc k) j
      · exact oscPrefixOff_nonneg hC S hosc k j

lemma oscSweepOff_nonneg {C : Matrix (Fin N) (Fin N) ℝ} (hC : ∀ a b, 0 ≤ C a b)
    (S : Finset (Fin N)) {osc : Fin N → ℝ} (hosc : ∀ j, 0 ≤ osc j) (j : Fin N) :
    0 ≤ oscSweepOff C S osc j :=
  oscPrefixOff_nonneg hC S hosc N j

/-- Active oscillation `a_k` popped at site `k` during one `oscSweepOff` pass
    (`0` if `k ∈ S`, otherwise `oscPrefixOff C S k.val osc k`). -/
private def sweepPopped (C : Matrix (Fin N) (Fin N) ℝ) (S : Finset (Fin N))
    (osc : Fin N → ℝ) (k : Fin N) : ℝ :=
  if k ∈ S then 0 else oscPrefixOff C S k.val osc k

private lemma sweepPopped_nonneg {C : Matrix (Fin N) (Fin N) ℝ} (hC : ∀ a b, 0 ≤ C a b)
    (S : Finset (Fin N)) {osc : Fin N → ℝ} (hosc : ∀ j, 0 ≤ osc j) (k : Fin N) :
    0 ≤ sweepPopped C S osc k := by
  unfold sweepPopped
  split_ifs
  · exact le_rfl
  · exact oscPrefixOff_nonneg hC S hosc k.val k

/-- Exact explicit formula for `oscPrefixOff C S m osc j` in terms of `sweepPopped`:
    - Before site `j` is visited (`m ≤ j.val`), `osc^(m) j = osc j + ∑_{k < m} C k j * a_k`.
    - After site `j ∉ S` is visited (`j.val < m`), `osc^(m) j = ∑_{j < k < m} C k j * a_k`. -/
private lemma oscPrefixOff_eq_before {C : Matrix (Fin N) (Fin N) ℝ}
    (S : Finset (Fin N)) (osc : Fin N → ℝ) (j : Fin N) :
    ∀ m : ℕ, m ≤ j.val →
      oscPrefixOff C S m osc j =
        osc j + ∑ k : Fin N, if k.val < m then C k j * sweepPopped C S osc k else 0
  | 0, _ => by simp [oscPrefixOff]
  | m + 1, hm => by
      have hm_lt : m < N := lt_of_lt_of_le (Nat.lt_succ_self m) (le_trans hm j.isLt.le)
      have hne : j ≠ ⟨m, hm_lt⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have ih := oscPrefixOff_eq_before (C := C) S osc j m (by omega)
      have hstep :
          oscPrefixOff C S (m + 1) osc j =
            oscPrefixOff C S m osc j + C ⟨m, hm_lt⟩ j * sweepPopped C S osc ⟨m, hm_lt⟩ := by
        dsimp [oscPrefixOff, oscStepOff, sweepPopped]
        rw [dif_pos hm_lt]
        split_ifs with hmem
        · simp
        · simp [oscUpdate, hne]
      rw [hstep, ih, add_assoc]
      congr 1
      have hsplit :
          ∑ k : Fin N, (if k.val < m + 1 then C k j * sweepPopped C S osc k else 0) =
            (∑ k : Fin N, if k.val < m then C k j * sweepPopped C S osc k else 0) +
              C ⟨m, hm_lt⟩ j * sweepPopped C S osc ⟨m, hm_lt⟩ := by
        have hterm :
            ∀ k : Fin N,
              (if k.val < m + 1 then C k j * sweepPopped C S osc k else 0) =
                (if k.val < m then C k j * sweepPopped C S osc k else 0) +
                  (if k = ⟨m, hm_lt⟩ then C k j * sweepPopped C S osc k else 0) := by
          intro k
          by_cases hk : k = ⟨m, hm_lt⟩
          · subst hk; simp
          · have hkv : k.val ≠ m := fun hv => hk (Fin.ext hv)
            have hiff : k.val < m + 1 ↔ k.val < m := by omega
            simp [hk, hiff]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib]
        simp
      rw [hsplit]

private lemma oscPrefixOff_eq_after {C : Matrix (Fin N) (Fin N) ℝ}
    (S : Finset (Fin N)) (osc : Fin N → ℝ) {j : Fin N} (hj : j ∉ S) :
    ∀ m : ℕ, j.val < m → m ≤ N →
      oscPrefixOff C S m osc j =
        ∑ k : Fin N, if j.val < k.val ∧ k.val < m then C k j * sweepPopped C S osc k else 0
  | 0, hlt, _ => by omega
  | m + 1, hlt, hle => by
      have hm_lt : m < N := by omega
      by_cases hjm : j.val = m
      · have hjeq : j = ⟨m, hm_lt⟩ := Fin.ext hjm
        dsimp [oscPrefixOff, oscStepOff]
        rw [dif_pos hm_lt, ← hjeq, if_neg hj]
        have hzero : oscUpdate C j (oscPrefixOff C S m osc) j = 0 := by simp [oscUpdate]
        rw [hzero]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        have hnot : ¬ (j.val < k.val ∧ k.val < m + 1) := by omega
        rw [if_neg hnot]
      · have hgt : j.val < m := by omega
        have hne : j ≠ ⟨m, hm_lt⟩ := fun h => hjm (congrArg Fin.val h)
        have ih := oscPrefixOff_eq_after (C := C) S osc hj m hgt (by omega)
        have hstep :
            oscPrefixOff C S (m + 1) osc j =
              oscPrefixOff C S m osc j + C ⟨m, hm_lt⟩ j * sweepPopped C S osc ⟨m, hm_lt⟩ := by
          dsimp [oscPrefixOff, oscStepOff, sweepPopped]
          rw [dif_pos hm_lt]
          split_ifs with hmem
          · simp
          · simp [oscUpdate, hne]
        rw [hstep, ih]
        have hsplit :
            ∑ k : Fin N, (if j.val < k.val ∧ k.val < m + 1 then C k j * sweepPopped C S osc k else 0) =
              (∑ k : Fin N, if j.val < k.val ∧ k.val < m then C k j * sweepPopped C S osc k else 0) +
                C ⟨m, hm_lt⟩ j * sweepPopped C S osc ⟨m, hm_lt⟩ := by
          have hterm :
              ∀ k : Fin N,
                (if j.val < k.val ∧ k.val < m + 1 then C k j * sweepPopped C S osc k else 0) =
                  (if j.val < k.val ∧ k.val < m then C k j * sweepPopped C S osc k else 0) +
                    (if k = ⟨m, hm_lt⟩ then C k j * sweepPopped C S osc k else 0) := by
            intro k
            by_cases hk : k = ⟨m, hm_lt⟩
            · subst hk; simp [hgt]
            · have hkv : k.val ≠ m := fun hv => hk (Fin.ext hv)
              have hiff : (j.val < k.val ∧ k.val < m + 1) ↔ (j.val < k.val ∧ k.val < m) := by omega
              simp only [hk, ↓reduceIte, add_zero, hiff]
          simp_rw [hterm]
          rw [Finset.sum_add_distrib]
          simp
        rw [hsplit]

/-- **Exact Gauss–Seidel `ℓ¹` Contraction off `S`:**
    For any nonnegative matrix `C` with `C k k = 0` and row sums `∑ j, C k j ≤ ρ` (`0 ≤ ρ ≤ 1`),
    and any nonnegative oscillation vector `osc`:
      `∑ j ∈ Sᶜ, oscSweepOff C S osc j ≤ ρ * ∑ j ∈ Sᶜ, osc j`. -/
theorem sum_oscSweepOff_compl_le {C : Matrix (Fin N) (Fin N) ℝ} {ρ : ℝ}
    (hC : ∀ a b, 0 ≤ C a b) (hρ1 : ρ ≤ 1)
    (hrow : ∀ k : Fin N, ∑ j : Fin N, C k j ≤ ρ)
    (S : Finset (Fin N)) {osc : Fin N → ℝ} (hosc : ∀ j, 0 ≤ osc j) :
    ∑ j ∈ Sᶜ, oscSweepOff C S osc j ≤ ρ * ∑ j ∈ Sᶜ, osc j := by
  set a : Fin N → ℝ := sweepPopped C S osc
  have ha_nn : ∀ k, 0 ≤ a k := sweepPopped_nonneg hC S hosc
  -- Step 1: `a j = osc j + ∑_{k < j} C k j * a k` for every `j ∈ Sᶜ`.
  have ha_eq : ∀ j ∈ Sᶜ, a j = osc j + ∑ k : Fin N, if k.val < j.val then C k j * a k else 0 := by
    intro j hj
    have hj_not : j ∉ S := Finset.mem_compl.mp hj
    dsimp [a, sweepPopped]
    rw [if_neg hj_not]
    exact oscPrefixOff_eq_before S osc j j.val le_rfl
  -- Step 2: `oscSweepOff C S osc j = ∑_{j < k} C k j * a k` for every `j ∈ Sᶜ`.
  have hend_eq : ∀ j ∈ Sᶜ,
      oscSweepOff C S osc j = ∑ k : Fin N, if j.val < k.val then C k j * a k else 0 := by
    intro j hj
    have hj_not : j ∉ S := Finset.mem_compl.mp hj
    unfold oscSweepOff
    rw [oscPrefixOff_eq_after S osc hj_not N j.isLt le_rfl]
    refine Finset.sum_congr rfl fun k _ => by simp [k.isLt, a]
  -- Define upper/lower row sums restricted to `Sᶜ`.
  set x : Fin N → ℝ := fun k => ∑ j ∈ Sᶜ, if k.val < j.val then C k j else 0
  set y : Fin N → ℝ := fun k => ∑ j ∈ Sᶜ, if j.val < k.val then C k j else 0
  have hx_nn : ∀ k, 0 ≤ x k := fun k => Finset.sum_nonneg fun j _ => by
    split_ifs; exact hC k j; exact le_rfl
  have hxy_le : ∀ k, x k + y k ≤ ρ := fun k => by
    have hsum : x k + y k = ∑ j ∈ Sᶜ, if j ≠ k then C k j else 0 := by
      dsimp [x, y]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hnot : ¬ (k.val < j.val) := by omega
          simp [hjk, hlt, hnot]
        · have hnot : ¬ (j.val < k.val) := by omega
          simp [hjk, hgt, hnot]
    rw [hsum]
    calc
      ∑ j ∈ Sᶜ, (if j ≠ k then C k j else 0)
          ≤ ∑ j ∈ Sᶜ, C k j := Finset.sum_le_sum fun j _ => by split_ifs; exact le_rfl; exact hC k j
      _ ≤ ∑ j : Fin N, C k j := Finset.sum_le_univ_sum_of_nonneg (fun j => hC k j)
      _ ≤ ρ := hrow k
  -- Step 3: Sum `ha_eq` and `hend_eq` over `j ∈ Sᶜ` and swap sums.
  have hsum_a : ∑ k : Fin N, a k = (∑ j ∈ Sᶜ, osc j) + ∑ k : Fin N, x k * a k := by
    have hcompl : ∑ k : Fin N, a k = ∑ j ∈ Sᶜ, a j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      have hkS : k ∈ S := by simpa using hk
      simp [a, sweepPopped, hkS]
    rw [hcompl]
    calc
      ∑ j ∈ Sᶜ, a j
          = ∑ j ∈ Sᶜ, (osc j + ∑ k : Fin N, if k.val < j.val then C k j * a k else 0) :=
            Finset.sum_congr rfl fun j hj => ha_eq j hj
      _ = (∑ j ∈ Sᶜ, osc j) + ∑ j ∈ Sᶜ, ∑ k : Fin N, if k.val < j.val then C k j * a k else 0 :=
            Finset.sum_add_distrib
      _ = (∑ j ∈ Sᶜ, osc j) + ∑ k : Fin N, x k * a k := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp [x]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have hsum_end : ∑ j ∈ Sᶜ, oscSweepOff C S osc j = ∑ k : Fin N, y k * a k := by
    calc
      ∑ j ∈ Sᶜ, oscSweepOff C S osc j
          = ∑ j ∈ Sᶜ, ∑ k : Fin N, if j.val < k.val then C k j * a k else 0 :=
            Finset.sum_congr rfl fun j hj => hend_eq j hj
      _ = ∑ k : Fin N, ∑ j ∈ Sᶜ, if j.val < k.val then C k j * a k else 0 := Finset.sum_comm
      _ = ∑ k : Fin N, y k * a k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp [y]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  -- Step 4: Since `y_k ≤ ρ - x_k ≤ ρ * (1 - x_k)`, conclude in one line!
  have hpoint : ∀ k : Fin N, y k * a k ≤ ρ * a k - ρ * (x k * a k) := fun k => by
    have h1 : y k ≤ ρ - ρ * x k := by nlinarith [hxy_le k, hx_nn k, hρ1]
    have h2 : y k * a k ≤ (ρ - ρ * x k) * a k := mul_le_mul_of_nonneg_right h1 (ha_nn k)
    linarith
  calc
    ∑ j ∈ Sᶜ, oscSweepOff C S osc j
        = ∑ k : Fin N, y k * a k := hsum_end
    _ ≤ ∑ k : Fin N, (ρ * a k - ρ * (x k * a k)) := Finset.sum_le_sum fun k _ => hpoint k
    _ = ρ * (∑ k : Fin N, a k) - ρ * (∑ k : Fin N, x k * a k) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = ρ * ∑ j ∈ Sᶜ, osc j := by rw [hsum_a]; ring

/-- Iterated complement-sweep contraction:
    `∑ j ∈ Sᶜ, (oscSweepOff C S)^[m] osc j ≤ ρ ^ m * ∑ j ∈ Sᶜ, osc j`. -/
theorem sum_iter_oscSweepOff_compl_le {C : Matrix (Fin N) (Fin N) ℝ} {ρ : ℝ}
    (hC : ∀ a b, 0 ≤ C a b) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hrow : ∀ k : Fin N, ∑ j : Fin N, C k j ≤ ρ)
    (S : Finset (Fin N)) {osc : Fin N → ℝ} (hosc : ∀ j, 0 ≤ osc j) :
    ∀ m : ℕ,
      (∀ j, 0 ≤ ((oscSweepOff C S)^[m] osc) j) ∧
      ∑ j ∈ Sᶜ, ((oscSweepOff C S)^[m] osc) j ≤ ρ ^ m * ∑ j ∈ Sᶜ, osc j
  | 0 => ⟨hosc, by simp⟩
  | m + 1 => by
      rcases sum_iter_oscSweepOff_compl_le hC hρ0 hρ1 hrow S hosc m with ⟨hnn, hle⟩
      rw [Function.iterate_succ_apply']
      refine ⟨oscSweepOff_nonneg hC S hnn, ?_⟩
      calc
        ∑ j ∈ Sᶜ, oscSweepOff C S ((oscSweepOff C S)^[m] osc) j
            ≤ ρ * ∑ j ∈ Sᶜ, ((oscSweepOff C S)^[m] osc) j :=
              sum_oscSweepOff_compl_le hC hρ1 hrow S hnn
        _ ≤ ρ * (ρ ^ m * ∑ j ∈ Sᶜ, osc j) := mul_le_mul_of_nonneg_left hle hρ0
        _ = ρ ^ (m + 1) * ∑ j ∈ Sᶜ, osc j := by rw [pow_succ']; ring

/-- **Uniform Convergence of Iterated Full Heat-Bath Sweeps to `wilsonExpect`:**
    For any bounded measurable `F` with `HasSiteOsc F osc`, if `sharpDobrushin β P` has
    row sums `≤ ρ` (`0 ≤ ρ ≤ 1`), then for ALL `k : ℕ` and ALL `U : Fin N → SU2`:
      `|(heatBathSweep μ_single β P)^[k] F U - wilsonExpect μ₀ β P F| ≤ (∑ i, osc i) * ρ ^ k`. -/
theorem abs_iter_heatBathSweep_sub_wilsonExpect_le
    (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hrow : ∀ i : Fin N, ∑ j : Fin N, sharpDobrushin β P i j ≤ ρ)
    {F : (Fin N → SU2) → ℝ} {osc : Fin N → ℝ}
    (hF : Measurable F) (hOsc : HasSiteOsc F osc)
    (k : ℕ) (U : Fin N → SU2) :
    |((heatBathSweep μ_single β P)^[k] F) U -
        wilsonExpect (Measure.pi (fun _ : Fin N => μ_single)) β P F| ≤
      (∑ i : Fin N, osc i) * ρ ^ k := by
  set μ₀ : Measure (Fin N → SU2) := Measure.pi (fun _ : Fin N => μ_single)
  set μ_W : Measure (Fin N → SU2) := wilsonMeasure μ₀ β P
  haveI : IsProbabilityMeasure μ_W := isProbabilityMeasure_wilsonMeasure μ₀ β P
  have hosc_nn : ∀ i, 0 ≤ osc i := fun i => hasSiteOsc_nonneg hOsc U i
  -- `HasSiteOsc F osc` automatically bounds `F` uniformly.
  have hF_bd : ∀ W, |F W| ≤ |F U| + ∑ i : Fin N, osc i := fun W => by
    have hdiff := le_trans (telescoping_diff_le_sum_osc hOsc W U).1
      (telescoping_diff_le_sum_osc hOsc W U).2
    have htri := abs_sub_abs_le_abs_sub (F W) (F U)
    linarith
  rcases iter_heatBathSweepOff_props μ_single β P ∅ hF hF_bd hOsc k with ⟨hm, hbd, hosc_k, hexp⟩
  have hcontr := (sum_iter_oscSweepOff_compl_le (sharpDobrushin_nonneg β P)
    hρ0 hρ1 hrow ∅ hosc_nn k).2
  simp only [Finset.compl_empty] at hcontr
  -- Rewrite `wilsonExpect μ₀ β P F` as `∫ U', F_k U' ∂μ_W`.
  have hexp_eq : wilsonExpect μ₀ β P F = ∫ U', ((heatBathSweep μ_single β P)^[k] F) U' ∂μ_W := by
    rw [integral_wilsonMeasure_eq_wilsonExpect]
    exact hexp.symm
  rw [hexp_eq]
  have hFk_int : Integrable ((heatBathSweep μ_single β P)^[k] F) μ_W :=
    Integrable.of_bound hm.aestronglyMeasurable (|F U| + ∑ i : Fin N, osc i)
      (Eventually.of_forall fun W => by rw [Real.norm_eq_abs]; exact hbd W)
  have hconst_sub :
      ((heatBathSweep μ_single β P)^[k] F) U - ∫ U', ((heatBathSweep μ_single β P)^[k] F) U' ∂μ_W =
        ∫ U', (((heatBathSweep μ_single β P)^[k] F) U - ((heatBathSweep μ_single β P)^[k] F) U') ∂μ_W := by
    rw [integral_sub (integrable_const _) hFk_int]
    simp
  rw [hconst_sub]
  calc
    |∫ U', (((heatBathSweep μ_single β P)^[k] F) U - ((heatBathSweep μ_single β P)^[k] F) U') ∂μ_W|
        ≤ ∫ U', |((heatBathSweep μ_single β P)^[k] F) U -
            ((heatBathSweep μ_single β P)^[k] F) U'| ∂μ_W := abs_integral_le_integral_abs
    _ ≤ ∫ _U', (∑ i : Fin N, ((oscSweepOff (sharpDobrushin β P) ∅)^[k] osc) i) ∂μ_W := by
          refine integral_mono ((integrable_const _).sub hFk_int).abs (integrable_const _) fun U' => ?_
          exact le_trans (telescoping_diff_le_sum_osc hosc_k U U').1
            (telescoping_diff_le_sum_osc hosc_k U U').2
    _ = ∑ i : Fin N, ((oscSweepOff (sharpDobrushin β P) ∅)^[k] osc) i := by simp
    _ ≤ ρ ^ k * ∑ i : Fin N, osc i := hcontr
    _ = (∑ i : Fin N, osc i) * ρ ^ k := by ring

-- ----------------------------------------------------------------------------
-- Exponentially Weighted Oscillation Potential Monotonicity
-- ----------------------------------------------------------------------------

/-- Triangle inequality for `distSet`: if `S.Nonempty`, `distSet dist i S ≤ dist i j + distSet dist j S`. -/
lemma distSet_triangle {dist : Fin N → Fin N → ℕ}
    (hdist_tri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    {S : Finset (Fin N)} (hS : S.Nonempty) (i j : Fin N) :
    distSet dist i S ≤ dist i j + distSet dist j S := by
  unfold distSet
  rw [dif_pos hS, dif_pos hS]
  rcases Finset.exists_mem_eq_inf' hS (dist j) with ⟨s, hs, hjs⟩
  rw [hjs]
  exact le_trans (Finset.inf'_le (dist i) hs) (hdist_tri i j s)

/-- **Weighted Exponential Potential Monotonicity under a Single Heat-Bath Step:**
    With `w j := ρ ^ (distSet dist j S)` (`0 < ρ ≤ 1`), if `C` is nonnegative, range-1
    (`1 < dist a b → C a b = 0`), and has row sums `≤ ρ`, then for every `i : Fin N`:
      `∑ j, w j * oscUpdate C i osc j ≤ ∑ j, w j * osc j`. -/
theorem weighted_sum_oscUpdate_le
    (dist : Fin N → Fin N → ℕ)
    (hdist_tri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    {C : Matrix (Fin N) (Fin N) ℝ} {ρ : ℝ}
    (hC : ∀ a b, 0 ≤ C a b) (hC_diag : ∀ a, C a a = 0)
    (hρ_pos : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hrow : ∀ a : Fin N, ∑ b : Fin N, C a b ≤ ρ)
    (hrange : ∀ a b : Fin N, 1 < dist a b → C a b = 0)
    {S : Finset (Fin N)} (hS : S.Nonempty)
    (i : Fin N) {osc : Fin N → ℝ} (hosc_i : 0 ≤ osc i) :
    ∑ j : Fin N, ρ ^ (distSet dist j S) * oscUpdate C i osc j ≤
      ∑ j : Fin N, ρ ^ (distSet dist j S) * osc j := by
  set w : Fin N → ℝ := fun j => ρ ^ (distSet dist j S)
  -- Key step: `∑ j, w j * C i j ≤ w i`.
  have hwC : ∑ j : Fin N, w j * C i j ≤ w i := by
    have hpt : ∀ j : Fin N, w j * C i j ≤ (w i / ρ) * C i j := by
      intro j
      by_cases hC0 : C i j = 0
      · simp [hC0]
      · have hle1 : dist i j ≤ 1 := by
          by_contra hgt
          push Not at hgt
          exact hC0 (hrange i j hgt)
        have htri : distSet dist i S ≤ distSet dist j S + 1 := by
          have := distSet_triangle hdist_tri hS i j
          omega
        have hpow : ρ ^ (distSet dist j S + 1) ≤ ρ ^ (distSet dist i S) :=
          pow_le_pow_of_le_one hρ_pos.le hρ1 htri
        have hwj : w j ≤ w i / ρ := by
          rw [le_div_iff₀ hρ_pos]
          dsimp [w]
          rw [← pow_succ]
          exact hpow
        exact mul_le_mul_of_nonneg_right hwj (hC i j)
    calc
      ∑ j : Fin N, w j * C i j
          ≤ ∑ j : Fin N, (w i / ρ) * C i j := Finset.sum_le_sum fun j _ => hpt j
      _ = (w i / ρ) * ∑ j : Fin N, C i j := by rw [← Finset.mul_sum]
      _ ≤ (w i / ρ) * ρ := mul_le_mul_of_nonneg_left (hrow i) (div_nonneg (pow_nonneg hρ_pos.le _) hρ_pos.le)
      _ = w i := div_mul_cancel₀ _ hρ_pos.ne'
  -- Expand `∑ j, w j * oscUpdate C i osc j`.
  have hexp :
      ∑ j : Fin N, w j * oscUpdate C i osc j =
        (∑ j : Fin N, w j * osc j) - w i * osc i + (∑ j : Fin N, w j * C i j) * osc i := by
    have h1 :
        ∑ j : Fin N, w j * oscUpdate C i osc j =
          (∑ j : Fin N, if j = i then 0 else w j * osc j) +
            (∑ j : Fin N, if j = i then 0 else w j * C i j * osc i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold oscUpdate
      split_ifs <;> ring
    have h2 :
        (∑ j : Fin N, if j = i then 0 else w j * osc j) =
          (∑ j : Fin N, w j * osc j) - w i * osc i := by
      have hadd :
          (∑ j : Fin N, if j = i then 0 else w j * osc j) + w i * osc i =
            ∑ j : Fin N, w j * osc j := by
        have : w i * osc i = ∑ j : Fin N, if j = i then w j * osc j else 0 := by simp
        rw [this, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      linarith
    have h3 :
        (∑ j : Fin N, if j = i then 0 else w j * C i j * osc i) =
          (∑ j : Fin N, w j * C i j) * osc i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · subst hji; simp [hC_diag]
      · simp [hji]
    rw [h1, h2, h3]
  rw [hexp]
  have hmul : (∑ j : Fin N, w j * C i j) * osc i ≤ w i * osc i :=
    mul_le_mul_of_nonneg_right hwC hosc_i
  linarith

/-- Weighted exponential potential is nonincreasing across `oscSweepOff` and all its iterates. -/
theorem weighted_sum_iter_oscSweepOff_le
    (dist : Fin N → Fin N → ℕ)
    (hdist_tri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    {C : Matrix (Fin N) (Fin N) ℝ} {ρ : ℝ}
    (hC : ∀ a b, 0 ≤ C a b) (hC_diag : ∀ a, C a a = 0)
    (hρ_pos : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hrow : ∀ a : Fin N, ∑ b : Fin N, C a b ≤ ρ)
    (hrange : ∀ a b : Fin N, 1 < dist a b → C a b = 0)
    {S : Finset (Fin N)} (hS : S.Nonempty)
    {osc : Fin N → ℝ} (hosc : ∀ j, 0 ≤ osc j) :
    ∀ m : ℕ,
      ∑ j : Fin N, ρ ^ (distSet dist j S) * ((oscSweepOff C S)^[m] osc) j ≤
        ∑ j : Fin N, ρ ^ (distSet dist j S) * osc j := by
  have hone : ∀ (v : Fin N → ℝ), (∀ j, 0 ≤ v j) →
      ∑ j : Fin N, ρ ^ (distSet dist j S) * oscSweepOff C S v j ≤
        ∑ j : Fin N, ρ ^ (distSet dist j S) * v j := by
    intro v hv
    have hpref : ∀ k,
        ∑ j : Fin N, ρ ^ (distSet dist j S) * oscPrefixOff C S k v j ≤
          ∑ j : Fin N, ρ ^ (distSet dist j S) * v j := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        dsimp [oscPrefixOff, oscStepOff]
        split_ifs
        · exact ih
        · exact le_trans
            (weighted_sum_oscUpdate_le dist hdist_tri hC hC_diag hρ_pos hρ1 hrow hrange hS
              _ (oscPrefixOff_nonneg hC S hv k _)) ih
        · exact ih
    exact hpref N
  intro m
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    have hnn : ∀ j, 0 ≤ ((oscSweepOff C S)^[m] osc) j :=
      (sum_iter_oscSweepOff_compl_le hC hρ_pos.le hρ1 hrow S hosc m).1
    rw [Function.iterate_succ_apply']
    exact le_trans (hone _ hnn) ih

end HeatBathSweep

-- ============================================================================
-- Section 4: Unconditional Volume-Uniform Connected Covariance Exponential Decay
--            Directly on the Actual 4D `SU(2)` Wilson Measure
-- ============================================================================

section UnconditionalCovarianceDecay

variable {V : Type*} {N : ℕ} {src dst : Fin N → V}

/-- **UNCONDITIONAL VOLUME-UNIFORM CONNECTED COVARIANCE EXPONENTIAL DECAY
    (General Single-Link Base Measure `μ_single`):**
    On the actual finite-volume `SU(2)` Wilson measure `μ_W = wilsonMeasure (Measure.pi (fun _ => μ_single)) β P`,
    with ZERO coupling or covariance hypothesis:
    if `sharpDobrushin β P` has range `1` under `dist` and row sums `≤ ρ` (`0 < ρ < 1`),
    `F` is measurable with `HasSiteOsc F osc`, `G` is measurable with `|G U| ≤ M_G` and
    supported on `S_G`, and `osc` is supported at distance `≥ D` from `S_G`, then:
      `|cov μ_W F G| ≤ M_G * (∑ i, osc i) * ρ ^ D`. -/
theorem wilson_unconditional_covariance_exp_decay
    (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    (β : ℝ) (P : Finset (Plaq src dst)) {ρ M_G : ℝ} {D : ℕ}
    (hρ_pos : 0 < ρ) (hρ1 : ρ < 1)
    (hrow : ∀ i : Fin N, ∑ j : Fin N, sharpDobrushin β P i j ≤ ρ)
    (hrange : ∀ i j : Fin N, 1 < dist i j → sharpDobrushin β P i j = 0)
    {F G : (Fin N → SU2) → ℝ} {osc : Fin N → ℝ} {S_G : Finset (Fin N)}
    (hF : Measurable F) (hG : Measurable G)
    (hOsc : HasSiteOsc F osc)
    (hG_bd : ∀ U, |G U| ≤ M_G)
    (hG_supp : ∀ i : Fin N, i ∉ S_G → ∀ U u, G (Function.update U i u) = G U)
    (hsep : ∀ i : Fin N, osc i ≠ 0 → D ≤ distSet dist i S_G) :
    |cov (wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P) F G| ≤
      M_G * (∑ i : Fin N, osc i) * ρ ^ D := by
  set μ₀ : Measure (Fin N → SU2) := Measure.pi (fun _ : Fin N => μ_single)
  set μ_W : Measure (Fin N → SU2) := wilsonMeasure μ₀ β P
  haveI : IsProbabilityMeasure μ_W := isProbabilityMeasure_wilsonMeasure μ₀ β P
  have hMG_nn : 0 ≤ M_G := le_trans (abs_nonneg _) (hG_bd (fun _ => SU2.one))
  have hosc_nn : ∀ i, 0 ≤ osc i := fun i => hasSiteOsc_nonneg hOsc (fun _ => SU2.one) i
  have hsum_osc_nn : 0 ≤ ∑ i : Fin N, osc i := Finset.sum_nonneg fun i _ => hosc_nn i
  -- Case 1: `S_G = ∅` ⇒ `G` is constant ⇒ `cov μ_W F G = 0`.
  by_cases hSG : S_G.Nonempty
  · -- Case 2: `S_G.Nonempty`.
    set U₀ : Fin N → SU2 := fun _ => SU2.one
    set MF : ℝ := |F U₀| + ∑ i : Fin N, osc i
    have hF_bd : ∀ W, |F W| ≤ MF := fun W => by
      have hdiff := le_trans (telescoping_diff_le_sum_osc hOsc W U₀).1
        (telescoping_diff_le_sum_osc hOsc W U₀).2
      have htri := abs_sub_abs_le_abs_sub (F W) (F U₀)
      linarith
    have hMF_nn : 0 ≤ MF := le_trans (abs_nonneg _) (hF_bd U₀)
    -- For every `m : ℕ`, prove `|cov μ_W F G| ≤ M_G * (∑ i, osc i) * (ρ ^ D + ρ ^ m)`.
    have hbound_m : ∀ m : ℕ,
        |cov μ_W F G| ≤ M_G * (∑ i : Fin N, osc i) * (ρ ^ D + ρ ^ m) := by
      intro m
      set F_m := (heatBathSweepOff μ_single β P S_G)^[m] F
      set osc_m := (oscSweepOff (sharpDobrushin β P) S_G)^[m] osc
      rcases iter_heatBathSweepOff_props μ_single β P S_G hF hF_bd hOsc m with
        ⟨hFm_meas, hFm_bd, hFm_osc, _⟩
      have hcov_eq : cov μ_W F G = cov μ_W F_m G :=
        (cov_iter_heatBathSweepOff_eq μ_single β P S_G hF hG hF_bd hG_bd hOsc hG_supp m).symm
      -- Bound `∑ j ∈ S_G, osc_m j` using the exponentially weighted potential `Φ`.
      have hSG_osc : ∑ j ∈ S_G, osc_m j ≤ (∑ i : Fin N, osc i) * ρ ^ D := by
        have hosc_m_nn : ∀ j, 0 ≤ osc_m j :=
          (sum_iter_oscSweepOff_compl_le (sharpDobrushin_nonneg β P)
            hρ_pos.le hρ1.le hrow S_G hosc_nn m).1
        have hmon := weighted_sum_iter_oscSweepOff_le dist hdist_tri
          (sharpDobrushin_nonneg β P) (sharpDobrushin_diag β P) hρ_pos hρ1.le hrow hrange hSG hosc_nn m
        have hdist_zero : ∀ j ∈ S_G, distSet dist j S_G = 0 := fun j hj =>
          Nat.eq_zero_of_le_zero (by
            have hle := distSet_le_of_mem (dist := dist) (e := j) hj
            rwa [hdist_self j] at hle)
        calc
          ∑ j ∈ S_G, osc_m j
              = ∑ j ∈ S_G, ρ ^ (distSet dist j S_G) * osc_m j :=
                Finset.sum_congr rfl fun j hj => by rw [hdist_zero j hj, pow_zero, one_mul]
          _ ≤ ∑ j : Fin N, ρ ^ (distSet dist j S_G) * osc_m j :=
                Finset.sum_le_univ_sum_of_nonneg fun j =>
                  mul_nonneg (pow_nonneg hρ_pos.le _) (hosc_m_nn j)
          _ ≤ ∑ i : Fin N, ρ ^ (distSet dist i S_G) * osc i := hmon
          _ ≤ ∑ i : Fin N, ρ ^ D * osc i := by
                refine Finset.sum_le_sum fun i _ => ?_
                by_cases h0 : osc i = 0
                · simp [h0]
                · exact mul_le_mul_of_nonneg_right
                    (pow_le_pow_of_le_one hρ_pos.le hρ1.le (hsep i h0)) (hosc_nn i)
          _ = (∑ i : Fin N, osc i) * ρ ^ D := by rw [← Finset.mul_sum]; ring
      -- Bound `∑ j ∈ S_Gᶜ, osc_m j` using Gauss–Seidel contraction.
      have hcompl_osc : ∑ j ∈ S_Gᶜ, osc_m j ≤ (∑ i : Fin N, osc i) * ρ ^ m := by
        have hc := (sum_iter_oscSweepOff_compl_le (sharpDobrushin_nonneg β P)
          hρ_pos.le hρ1.le hrow S_G hosc_nn m).2
        have hle : ∑ j ∈ S_Gᶜ, osc j ≤ ∑ i : Fin N, osc i :=
          Finset.sum_le_univ_sum_of_nonneg hosc_nn
        calc
          ∑ j ∈ S_Gᶜ, osc_m j
              ≤ ρ ^ m * ∑ j ∈ S_Gᶜ, osc j := hc
          _ ≤ ρ ^ m * ∑ i : Fin N, osc i :=
                mul_le_mul_of_nonneg_left hle (pow_nonneg hρ_pos.le m)
          _ = (∑ i : Fin N, osc i) * ρ ^ m := by ring
      -- Total oscillation bound `∑ i, osc_m i ≤ (∑ i, osc i) * (ρ ^ D + ρ ^ m)`.
      have htot_osc : ∑ i : Fin N, osc_m i ≤ (∑ i : Fin N, osc i) * (ρ ^ D + ρ ^ m) := by
        have hpart : ∑ i : Fin N, osc_m i = (∑ j ∈ S_G, osc_m j) + ∑ j ∈ S_Gᶜ, osc_m j :=
          (Finset.sum_add_sum_compl S_G osc_m).symm
        rw [hpart]
        linarith
      -- Symmetrized covariance bound on `F_m` and `G`.
      have hFm_int : Integrable F_m μ_W :=
        Integrable.of_bound hFm_meas.aestronglyMeasurable MF
          (Eventually.of_forall fun W => by rw [Real.norm_eq_abs]; exact hFm_bd W)
      have hG_int : Integrable G μ_W :=
        Integrable.of_bound hG.aestronglyMeasurable M_G
          (Eventually.of_forall fun W => by rw [Real.norm_eq_abs]; exact hG_bd W)
      have hFmG_int : Integrable (fun W => F_m W * G W) μ_W :=
        Integrable.of_bound (hFm_meas.mul hG).aestronglyMeasurable (MF * M_G)
          (Eventually.of_forall fun W => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hFm_bd W) (hG_bd W) (abs_nonneg _) hMF_nn)
      rw [hcov_eq, cov_eq_half_symmetrized μ_W hFm_int hG_int hFmG_int,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hprod_int : Integrable
          (fun p : (Fin N → SU2) × (Fin N → SU2) => (F_m p.1 - F_m p.2) * (G p.1 - G p.2))
          (μ_W.prod μ_W) := by
        have hm1 : Measurable (fun p : (Fin N → SU2) × (Fin N → SU2) => F_m p.1 - F_m p.2) :=
          (hFm_meas.comp measurable_fst).sub (hFm_meas.comp measurable_snd)
        have hm2 : Measurable (fun p : (Fin N → SU2) × (Fin N → SU2) => G p.1 - G p.2) :=
          (hG.comp measurable_fst).sub (hG.comp measurable_snd)
        refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable ((2 * MF) * (2 * M_G))
          (Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |F_m p.1 - F_m p.2| ≤ 2 * MF := by
          linarith [abs_sub (F_m p.1) (F_m p.2), hFm_bd p.1, hFm_bd p.2]
        have h2 : |G p.1 - G p.2| ≤ 2 * M_G := by
          linarith [abs_sub (G p.1) (G p.2), hG_bd p.1, hG_bd p.2]
        exact mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
      have hpt_bd : ∀ p : (Fin N → SU2) × (Fin N → SU2),
          |(F_m p.1 - F_m p.2) * (G p.1 - G p.2)| ≤
            ((∑ i : Fin N, osc i) * (ρ ^ D + ρ ^ m)) * (2 * M_G) := fun p => by
        rw [abs_mul]
        have h1 : |F_m p.1 - F_m p.2| ≤ (∑ i : Fin N, osc i) * (ρ ^ D + ρ ^ m) :=
          le_trans (le_trans (telescoping_diff_le_sum_osc hFm_osc p.1 p.2).1
            (telescoping_diff_le_sum_osc hFm_osc p.1 p.2).2) htot_osc
        have h2 : |G p.1 - G p.2| ≤ 2 * M_G := by
          linarith [abs_sub (G p.1) (G p.2), hG_bd p.1, hG_bd p.2]
        exact mul_le_mul h1 h2 (abs_nonneg _)
          (mul_nonneg hsum_osc_nn (add_nonneg (pow_nonneg hρ_pos.le D) (pow_nonneg hρ_pos.le m)))
      have hint_le :
          |∫ p : (Fin N → SU2) × (Fin N → SU2), (F_m p.1 - F_m p.2) * (G p.1 - G p.2) ∂(μ_W.prod μ_W)| ≤
            ((∑ i : Fin N, osc i) * (ρ ^ D + ρ ^ m)) * (2 * M_G) := by
        calc
          |∫ p, (F_m p.1 - F_m p.2) * (G p.1 - G p.2) ∂(μ_W.prod μ_W)|
              ≤ ∫ p, |(F_m p.1 - F_m p.2) * (G p.1 - G p.2)| ∂(μ_W.prod μ_W) :=
                abs_integral_le_integral_abs
          _ ≤ ∫ _p, (((∑ i : Fin N, osc i) * (ρ ^ D + ρ ^ m)) * (2 * M_G)) ∂(μ_W.prod μ_W) :=
                integral_mono hprod_int.abs (integrable_const _) hpt_bd
          _ = ((∑ i : Fin N, osc i) * (ρ ^ D + ρ ^ m)) * (2 * M_G) := by simp
      linarith
    -- Take `m → ∞` to eliminate `ρ ^ m`.
    have htend : Tendsto (fun m : ℕ => M_G * (∑ i : Fin N, osc i) * (ρ ^ D + ρ ^ m))
        atTop (𝓝 (M_G * (∑ i : Fin N, osc i) * ρ ^ D)) := by
      have hpow : Tendsto (fun m : ℕ => ρ ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ1
      have hadd : Tendsto (fun m : ℕ => ρ ^ D + ρ ^ m) atTop (𝓝 (ρ ^ D + 0)) :=
        tendsto_const_nhds.add hpow
      simpa using hadd.const_mul (M_G * ∑ i : Fin N, osc i)
    exact ge_of_tendsto htend (Eventually.of_forall hbound_m)
  · -- `S_G = ∅`: `G` is constant, so `cov μ_W F G = 0`.
    have hemp : S_G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSG
    have hG_osc : HasSiteOsc G (fun _ => 0) := by
      intro i U U' hagree
      have hU' : U' = Function.update U i (U' i) := by
        funext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [Function.update_of_ne hk, (hagree k hk).symm]
      rw [hU', hG_supp i (by simp [hemp]) U (U' i), sub_self, abs_zero]
    have hG_const : ∀ U, G U = G (fun _ => SU2.one) := fun U => by
      have h := le_trans (telescoping_diff_le_sum_osc hG_osc U (fun _ => SU2.one)).1
        (telescoping_diff_le_sum_osc hG_osc U (fun _ => SU2.one)).2
      simp only [Finset.sum_const_zero] at h
      linarith [abs_nonpos_iff.mp h]
    have hcov0 : cov μ_W F G = 0 := by
      unfold cov expect
      have hfun : (fun U => (F U - ∫ W, F W ∂μ_W) * G U) =
          fun U => (F U - ∫ W, F W ∂μ_W) * G (fun _ => SU2.one) := by
        funext U; rw [hG_const U]
      rw [hfun, integral_mul_const]
      set U₀ : Fin N → SU2 := fun _ => SU2.one
      have hF_bd : ∀ W, |F W| ≤ |F U₀| + ∑ i : Fin N, osc i := fun W => by
        have hdiff := le_trans (telescoping_diff_le_sum_osc hOsc W U₀).1
          (telescoping_diff_le_sum_osc hOsc W U₀).2
        have htri := abs_sub_abs_le_abs_sub (F W) (F U₀)
        linarith
      have hF_int : Integrable F μ_W :=
        Integrable.of_bound hF.aestronglyMeasurable (|F U₀| + ∑ i : Fin N, osc i)
          (Eventually.of_forall fun W => by rw [Real.norm_eq_abs]; exact hF_bd W)
      rw [integral_sub hF_int (integrable_const _)]
      simp
    rw [hcov0, abs_zero]
    exact mul_nonneg (mul_nonneg hMG_nn hsum_osc_nn) (pow_nonneg hρ_pos.le D)

/-- Sharp 4D `SU(2)` lattice mass for any nonzero coupling `β` in the Dobrushin window
    `18 * Real.tanh |β| < 1`: `sharpWilson4DMass β = -Real.log (18 * Real.tanh |β|)`. -/
noncomputable def sharpWilson4DMass (β : ℝ) : ℝ :=
  -Real.log (18 * Real.tanh |β|)

theorem sharpWilson4DMass_pos {β : ℝ} (hβ0 : β ≠ 0) (hβ_lt : 18 * Real.tanh |β| < 1) :
    0 < sharpWilson4DMass β := by
  unfold sharpWilson4DMass
  have hρ_pos : 0 < 18 * Real.tanh |β| :=
    mul_pos (by norm_num) (tanh_pos_of_pos (abs_pos.mpr hβ0))
  exact neg_pos.mpr (Real.log_neg hρ_pos hβ_lt)

/-- For `β > 0`, `sharpWilson4DMass β` equals `SU2InfiniteVolumeLimitAndExpDecay.wilsonLatticeMass β`. -/
lemma sharpWilson4DMass_eq_wilsonLatticeMass {β : ℝ} (hβ : 0 < β) :
    sharpWilson4DMass β = wilsonLatticeMass β := by
  unfold sharpWilson4DMass wilsonLatticeMass
  rw [abs_of_pos hβ]

/-- **HEADLINE THEOREM (CATEGORIES C & D) — UNCONDITIONAL VOLUME-UNIFORM EXPONENTIAL
    DECAY OF CONNECTED COVARIANCES ON THE ACTUAL 4D `SU(2)` PRODUCT-HAAR WILSON MEASURE:**
    For ANY finite 4D lattice volume `N`, ANY plaquette complex `P` with at most `6`
    plaquettes per link and plaquette diameter `≤ 1` under `dist`, ANY coupling `β ≠ 0`
    with `18 * Real.tanh |β| < 1`, and ANY two bounded measurable observables
    `F, G : (Fin N → SU2) → ℝ` with `HasSiteOsc F osc`, `|G U| ≤ M_G`, `G` supported
    on `S_G`, and `supp(osc)` separated from `S_G` by distance `≥ D`:
      `0 < sharpWilson4DMass β` and
      `|cov (wilsonMeasure (prodHaar (Fin N)) β P) F G|`
        `≤ M_G * (∑ i, osc i) * Real.exp (-sharpWilson4DMass β * (D : ℝ))`,
    completely independent of lattice volume `N`, with ZERO coupling/covariance hypothesis. -/
theorem wilson_4d_su2_haar_unconditional_covariance_exp_decay
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    {β M_G : ℝ} {D : ℕ}
    (hβ0 : β ≠ 0) (hβ_lt : 18 * Real.tanh |β| < 1)
    (P : Finset (Plaq src dst))
    (h4d : ∀ i : Fin N, (incidentPlaqs P i).card ≤ 6)
    (hplaq_range : ∀ p ∈ P, ∀ i j : Fin N,
      plaqHasLink i p = true → plaqHasLink j p = true → dist i j ≤ 1)
    {F G : (Fin N → SU2) → ℝ} {osc : Fin N → ℝ} {S_G : Finset (Fin N)}
    (hF : Measurable F) (hG : Measurable G)
    (hOsc : HasSiteOsc F osc)
    (hG_bd : ∀ U, |G U| ≤ M_G)
    (hG_supp : ∀ i : Fin N, i ∉ S_G → ∀ U u, G (Function.update U i u) = G U)
    (hsep : ∀ i : Fin N, osc i ≠ 0 → D ≤ distSet dist i S_G) :
    0 < sharpWilson4DMass β ∧
    |cov (wilsonMeasure (prodHaar (Fin N)) β P) F G| ≤
      M_G * (∑ i : Fin N, osc i) * Real.exp (-sharpWilson4DMass β * (D : ℝ)) := by
  have hρ_pos : 0 < 18 * Real.tanh |β| :=
    mul_pos (by norm_num) (tanh_pos_of_pos (abs_pos.mpr hβ0))
  have hmain := wilson_unconditional_covariance_exp_decay su2Haar dist hdist_self hdist_tri
    β P hρ_pos hβ_lt (sharpDobrushin_4d_row_sum_le β P h4d)
    (sharpDobrushin_eq_zero_of_dist_gt dist β P hplaq_range)
    hF hG hOsc hG_bd hG_supp hsep
  have hexp : Real.exp (-sharpWilson4DMass β * (D : ℝ)) = (18 * Real.tanh |β|) ^ D := by
    unfold sharpWilson4DMass
    rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hρ_pos]
  refine ⟨sharpWilson4DMass_pos hβ0 hβ_lt, ?_⟩
  rw [hexp]
  exact hmain

end UnconditionalCovarianceDecay

-- ============================================================================
-- Section 5: Unconditional Infinite-Volume Limit Corollary
--            (Direct Instantiation of `SU2InfiniteVolumeLimitAndExpDecayBridge`)
-- ============================================================================

section UnconditionalInfiniteVolumeLimit

/-- **UNCONDITIONAL INFINITE-VOLUME 4D `SU(2)` WILSON LIMIT WITH OS REFLECTION POSITIVITY
    AND EXPONENTIAL DECAY:**
    Given a sequence of actual finite-volume 4D `SU(2)` product-Haar Wilson measures
    `μ_n := wilsonMeasure (prodHaar (Fin (N n))) β (P n)` (`0 < β`, `18 * Real.tanh β < 1`)
    and a countable algebra of bounded measurable local observables `obs n k : (Fin (N n) → SU2) → ℝ`
    with expectations `E n k := ∫ U, obs n k U ∂μ_n`:
    whenever a separated pair `(k_F, k_G, k_FG)` eventually realizes `obs n k_FG = obs n k_F * obs n k_G`
    with `HasSiteOsc (obs n k_F) (osc_n)` (`∑ i, osc_n i ≤ Osc_F`), `|obs n k_G| ≤ M_G`, and
    support separation `≥ d_FG`, Section 4 **unconditionally discharges** `hcorr` in
    `SU2InfiniteVolumeLimitAndExpDecay.su2_wilson_infinite_volume_limit_with_os_and_exp_decay`,
    producing a strictly increasing subsequence `φ : ℕ → ℕ` and an infinite-volume limiting
    expectation functional `E_inf : ℕ → ℝ` with OS reflection positivity and strictly positive
    infinite-volume exponential decay mass `wilsonLatticeMass β = -Real.log (18 * Real.tanh β) > 0`.
    The reflection positivity of `E_inf` is inherited from the hypothesis `hOS` (it is not
    derived from the Wilson measure here). -/
theorem su2_wilson_unconditional_infinite_volume_limit_with_os_and_exp_decay
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : 18 * Real.tanh β < 1)
    (V : ℕ → Type*) (N : ℕ → ℕ)
    (src dst : ∀ n, Fin (N n) → V n)
    (P : ∀ n, Finset (Plaq (src n) (dst n)))
    (h4d : ∀ n (i : Fin (N n)), (incidentPlaqs (P n) i).card ≤ 6)
    (dist : ∀ n, Fin (N n) → Fin (N n) → ℕ)
    (hdist_self : ∀ n (i : Fin (N n)), dist n i i = 0)
    (hdist_tri : ∀ n (a b c : Fin (N n)), dist n a c ≤ dist n a b + dist n b c)
    (hplaq_range : ∀ n, ∀ p ∈ P n, ∀ i j : Fin (N n),
      plaqHasLink i p = true → plaqHasLink j p = true → dist n i j ≤ 1)
    (B : ℕ → ℝ) (obs : ∀ n, ℕ → (Fin (N n) → SU2) → ℝ)
    (hobs_meas : ∀ n k, Measurable (obs n k))
    (hobs_bdd : ∀ n k U, |obs n k U| ≤ B k)
    (k_one : ℕ) (hnorm : ∀ᶠ n in atTop, ∀ U, obs n k_one U = 1)
    (isNonneg : ℕ → Prop)
    (hpos : ∀ k, isNonneg k → ∀ᶠ n in atTop, ∀ U, 0 ≤ obs n k U)
    (gaugeEq : ℕ → ℕ → Prop)
    (hgauge : ∀ k k_g, gaugeEq k k_g →
      ∀ᶠ n in atTop,
        ∫ U, obs n k_g U ∂(wilsonMeasure (prodHaar (Fin (N n))) β (P n)) =
          ∫ U, obs n k U ∂(wilsonMeasure (prodHaar (Fin (N n))) β (P n)))
    (linRel : ℕ → ℕ → ℕ → ℝ → ℝ → Prop)
    (hlin : ∀ k_lin k₁ k₂ a b, linRel k_lin k₁ k₂ a b →
      ∀ᶠ n in atTop, ∀ U, obs n k_lin U = a * obs n k₁ U + b * obs n k₂ U)
    (osProd : ℕ → ℕ → ℕ)
    (hOS : ∀ (s : Finset ℕ) (c : ℕ → ℝ),
      ∀ᶠ n in atTop,
        0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j *
          ∫ U, obs n (osProd i j) U ∂(wilsonMeasure (prodHaar (Fin (N n))) β (P n)))
    (corrSpec : ℕ → ℕ → ℕ → ℝ → ℕ → Prop)
    (hsep_spec : ∀ k_F k_G k_FG Osc_F d_FG, corrSpec k_F k_G k_FG Osc_F d_FG →
      ∀ᶠ n in atTop,
        (∀ U, obs n k_FG U = obs n k_F U * obs n k_G U) ∧
        ∃ (osc : Fin (N n) → ℝ) (S_G : Finset (Fin (N n))),
          HasSiteOsc (obs n k_F) osc ∧
          (∑ i : Fin (N n), osc i ≤ Osc_F) ∧
          (∀ i : Fin (N n), i ∉ S_G → ∀ U u, obs n k_G (Function.update U i u) = obs n k_G U) ∧
          (∀ i : Fin (N n), osc i ≠ 0 → d_FG ≤ distSet (dist n) i S_G)) :
    let E : ℕ → ℕ → ℝ :=
      fun n k => ∫ U, obs n k U ∂(wilsonMeasure (prodHaar (Fin (N n))) β (P n))
    0 < wilsonLatticeMass β ∧
    ∃ (E_inf : ℕ → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ k : ℕ, |E_inf k| ≤ B k) ∧
      (∀ k : ℕ, Tendsto (fun n => E (φ n) k) atTop (𝓝 (E_inf k))) ∧
      E_inf k_one = 1 ∧
      (∀ k, isNonneg k → 0 ≤ E_inf k) ∧
      (∀ k k_g, gaugeEq k k_g → E_inf k_g = E_inf k) ∧
      (∀ k_lin k₁ k₂ a b, linRel k_lin k₁ k₂ a b →
        E_inf k_lin = a * E_inf k₁ + b * E_inf k₂) ∧
      (∀ (s : Finset ℕ) (c : ℕ → ℝ),
        0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * E_inf (osProd i j)) ∧
      (∀ k_F k_G k_FG Osc_F d_FG, corrSpec k_F k_G k_FG Osc_F d_FG →
        |E_inf k_FG - E_inf k_F * E_inf k_G| ≤
          (B k_G * Osc_F) * Real.exp (-wilsonLatticeMass β * (d_FG : ℝ))) := by
  intro E
  have hprob : ∀ n, IsProbabilityMeasure (wilsonMeasure (prodHaar (Fin (N n))) β (P n)) :=
    fun n => isProbabilityMeasure_wilsonMeasure (prodHaar (Fin (N n))) β (P n)
  have hint : ∀ n k, Integrable (obs n k) (wilsonMeasure (prodHaar (Fin (N n))) β (P n)) :=
    fun n k => by
      haveI := hprob n
      exact Integrable.of_bound (hobs_meas n k).aestronglyMeasurable (B k)
        (Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hobs_bdd n k U)
  have hE_bdd : ∀ n k, |E n k| ≤ B k := fun n k => by
    haveI := hprob n
    dsimp [E]
    calc
      |∫ U, obs n k U ∂(wilsonMeasure (prodHaar (Fin (N n))) β (P n))|
          ≤ ∫ U, |obs n k U| ∂(wilsonMeasure (prodHaar (Fin (N n))) β (P n)) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _U, B k ∂(wilsonMeasure (prodHaar (Fin (N n))) β (P n)) :=
            integral_mono (hint n k).abs (integrable_const _) (fun U => hobs_bdd n k U)
      _ = B k := by simp
  have hnormE : ∀ᶠ n in atTop, E n k_one = 1 :=
    hnorm.mono fun n hn => by
      haveI := hprob n
      dsimp [E]
      simp [hn]
  have hposE : ∀ k, isNonneg k → ∀ᶠ n in atTop, 0 ≤ E n k := fun k hk =>
    (hpos k hk).mono fun n hn => integral_nonneg hn
  have hlinE : ∀ k_lin k₁ k₂ a b, linRel k_lin k₁ k₂ a b →
      ∀ᶠ n in atTop, E n k_lin = a * E n k₁ + b * E n k₂ := fun k_lin k₁ k₂ a b hr =>
    (hlin k_lin k₁ k₂ a b hr).mono fun n hn => by
      dsimp [E]
      have hfun : obs n k_lin = fun U => a * obs n k₁ U + b * obs n k₂ U := funext hn
      rw [hfun, integral_add ((hint n k₁).const_mul a) ((hint n k₂).const_mul b),
          integral_const_mul, integral_const_mul]
  -- Discharge `hcorr` UNCONDITIONALLY from `wilson_4d_su2_haar_unconditional_covariance_exp_decay`!
  let corrSpec' : ℕ → ℕ → ℕ → ℝ → ℕ → Prop :=
    fun k_F k_G k_FG C_FG d_FG => ∃ Osc_F, C_FG = B k_G * Osc_F ∧ corrSpec k_F k_G k_FG Osc_F d_FG
  have hcorrE : ∀ k_F k_G k_FG C_FG d_FG, corrSpec' k_F k_G k_FG C_FG d_FG →
      ∀ᶠ n in atTop,
        |E n k_FG - E n k_F * E n k_G| ≤ C_FG * Real.exp (-wilsonLatticeMass β * (d_FG : ℝ)) := by
    rintro k_F k_G k_FG C_FG d_FG ⟨Osc_F, rfl, hsp⟩
    refine (hsep_spec k_F k_G k_FG Osc_F d_FG hsp).mono fun n hn => ?_
    rcases hn with ⟨hprod_eq, osc, S_G, hOsc, hsum_le, hG_supp, hsep⟩
    haveI := hprob n
    have hcov_id :
        E n k_FG - E n k_F * E n k_G =
          cov (wilsonMeasure (prodHaar (Fin (N n))) β (P n)) (obs n k_F) (obs n k_G) := by
      have hFG_int : Integrable (fun U => obs n k_F U * obs n k_G U)
          (wilsonMeasure (prodHaar (Fin (N n))) β (P n)) := by
        have hrew : (fun U => obs n k_F U * obs n k_G U) = obs n k_FG :=
          funext fun U => (hprod_eq U).symm
        rw [hrew]; exact hint n k_FG
      rw [cov_eq_expect_mul_sub _ hFG_int (hint n k_G)]
      dsimp [E, expect]
      simp_rw [hprod_eq]
    rw [hcov_id]
    have hβ_abs_lt : 18 * Real.tanh |β| < 1 := by rwa [abs_of_pos hβ_pos]
    have hdec := (wilson_4d_su2_haar_unconditional_covariance_exp_decay
      (dist n) (hdist_self n) (hdist_tri n) hβ_pos.ne' hβ_abs_lt (P n) (h4d n) (hplaq_range n)
      (hobs_meas n k_F) (hobs_meas n k_G) hOsc (hobs_bdd n k_G) hG_supp hsep).2
    rw [sharpWilson4DMass_eq_wilsonLatticeMass hβ_pos] at hdec
    have hBG_nn : 0 ≤ B k_G := le_trans (abs_nonneg _) (hobs_bdd n k_G (fun _ => SU2.one))
    have hexp_nn : 0 ≤ Real.exp (-wilsonLatticeMass β * (d_FG : ℝ)) := (Real.exp_pos _).le
    calc
      |cov (wilsonMeasure (prodHaar (Fin (N n))) β (P n)) (obs n k_F) (obs n k_G)|
          ≤ B k_G * (∑ i : Fin (N n), osc i) * Real.exp (-wilsonLatticeMass β * (d_FG : ℝ)) := hdec
      _ ≤ (B k_G * Osc_F) * Real.exp (-wilsonLatticeMass β * (d_FG : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le hBG_nn) hexp_nn
  rcases su2_wilson_infinite_volume_limit_with_os_and_exp_decay hβ_pos hβ_lt B E hE_bdd
      k_one hnormE isNonneg hposE gaugeEq hgauge linRel hlinE osProd hOS corrSpec' hcorrE with
    ⟨hm_pos, E_inf, φ, hφ, hbdd, hlim, h1, h2, h3, h4, h5, h6⟩
  exact ⟨hm_pos, E_inf, φ, hφ, hbdd, hlim, h1, h2, h3, h4, h5,
    fun k_F k_G k_FG Osc_F d_FG hsp => h6 k_F k_G k_FG (B k_G * Osc_F) d_FG ⟨Osc_F, rfl, hsp⟩⟩

end UnconditionalInfiniteVolumeLimit

-- ============================================================================
-- Axiom Audits (Standard Lean Axioms Only)
-- ============================================================================

#print axioms wilsonExpect_heatBathOp
#print axioms integral_wilsonMeasure_heatBathOp
#print axioms cov_wilsonMeasure_heatBathOp_eq
#print axioms hasSiteOsc_heatBathOp
#print axioms sum_oscSweepOff_compl_le
#print axioms abs_iter_heatBathSweep_sub_wilsonExpect_le
#print axioms weighted_sum_oscUpdate_le
#print axioms wilson_unconditional_covariance_exp_decay
#print axioms wilson_4d_su2_haar_unconditional_covariance_exp_decay
#print axioms su2_wilson_unconditional_infinite_volume_limit_with_os_and_exp_decay

end MathIR.YM.SU2WilsonGlauberHeatBathUniformGap
