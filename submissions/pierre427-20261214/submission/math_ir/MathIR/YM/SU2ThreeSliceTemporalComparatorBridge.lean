/-
  MathIR/YM/SU2ThreeSliceTemporalComparatorBridge.lean
  ----------------------------------------------------
  P0 #1 temporal prediction-loss comparator (dispatch seq 3889; owner claude-mlx2-main-ym).
  (`leanprover/lean4:v4.32.0`, Mathlib.)

  On the actual stationary three-slice Wilson law `threeSliceLaw E`:
  `D₁(f) = ‖f‖² − ‖P f‖² = E (f(Y₀) − P f(Y₋))²` (one-sided loss, `oneSidedLoss`) and
  `D₂(f) = E Var(f(Y₀) | Y₋, Y₊)` (two-sided loss, `twoSidedLoss`).  Target: `D₂ ≥ c_time D₁`.

  KERNEL-CHECKED:
  * `integral_sq_sub_eq_condVar_add` (abstract conditional Pythagoras): for `G` `m`-measurable,
    `∫(X − G)² = ∫ Var[X | m] + ∫(E[X | m] − G)²`; `integral_condVar_ge_of_gain_le`.
  * `twoSidedLoss_eq`: EXACT decomposition `D₂(f) = D₁(f) − Gain(f)`,
    `Gain(f) = ∫ (E[f(Y₀) | Y₋, Y₊] − (P f)(Y₋))²` (`twoSidedGain`), with no identification of
    `E[f(Y₀) | Y₋]` needed (predictor `P f(Y₋)` + `integral_predResidual_eq_oneStep_dirichlet`);
    `twoSidedLoss_le_oneSidedLoss`.
  * `twoSidedLoss_ge_of_gain_le`: the criterion `Gain(f) ≤ ρ² D₁(f) ⇒ D₂(f) ≥ (1 − ρ²) D₁(f)`.
  * `twoSidedLoss_ge_finiteScale` (`β ≥ 0`, `B ≥ 4`, `m ≥ 1`, `L = 2mB`):
    `D₂(f) ≥ (e^{−48 |β| L³}/8) D₁(f)` for every bounded measurable `f` (the proof gives the
    stronger `twoSidedLoss_ge_finiteScale_var`, with `Var_π f` in place of `D₁(f)`) — a checked finite-scale
    `c_time` with an explicit VOLUME-EXPONENTIAL loss (via `σ(Y₋, Y₊) ⊆ 𝒢_s` and the merged
    exterior comparator `avgExteriorCondVar_ge_finiteScale_dirichlet`).
  * Section C, counterexample: `chainD1`, `chainD2` (finite formulas of `D₁`, `D₂` for a stationary
    3-state chain); a reversible (`ce_reversible`), stochastic, positive-semidefinite (`ce_psd`, Gram
    kernel through two latent states) chain with `ce_D2_le : D₂ ≤ D₁ / 400` and `D₁ > 0`. This rules out universal constants
    greater than `1/400`.

  WRITTEN (computer-algebra verified, sympy; not in Lean):
  * The counterexample is the member `ε = 1/1000` of the family `π = (1 − 2ε, ε, ε)` (bulk, sticky
    trap, rare transit), latent weights `a = [[0, π₀], [π₁, 0], [ε π₂, (1 − ε) π₂]]`, `g` the
    centred trap indicator: `D₁ = 2ε²/(1 + ε)²` exactly and `D₂ / D₁ = 2ε + O(ε²) → 0`. This family rules out a positive universal
    constant for reversible positive-semidefinite Markov transfer.
    Mechanism: one neighbour cannot tell the trap from the transit state, two neighbours can
    (a transit visit is pinned by "trap on one side, bulk on the other").
  * The strictly positive perturbation `(1 − δ) P + δ 𝟙πᵀ` remains reversible and PSD.
    For sufficiently small positive `δ`, continuity of the finite variance formulas
    preserves `D₂/D₁ < 1/400`.
    A uniform Doeblin floor is one sufficient input for a temporal comparison.
  * Gaussian AR(1) diagnostic (one-step correlation `t` on a mode): for linear `f`,
    `Gain = t²/(1 + t²) · D₁`; for Hermite `Hₙ` (Mehler-diagonal) `D₂/D₁ = (1 − vⁿ)/(1 − uⁿ)`,
    `u = t²`, `v = 2u/(1 + u)`, minimised at `n = 1`, so over all `f`
    `c_time = 1/(1 + t²) ≥ 1/2` uniformly in `t`, in particular as `t → 1` (`1 − t ~ a`).  In the
    Gaussian diagnostic the constant survives `a → 0`. Its use on the interacting Wilson law
    would require a comparison theorem.

  WHAT THE ACTUAL WILSON INPUT MUST BE (written): a cutoff- and volume-uniform bound
  `Gain(f) ≤ ρ² D₁(f)`, `ρ < 1`, on the centred low-energy sector. This is an integrated, residual-weighted comparison. A
  pointwise HGR contraction over previous-slice fibers is a stronger sufficient input. The
  finite-scale bound above loses `e^{−48βL³}`.

  classification: derived_lemma.  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Any cutoff- or volume-uniform `c_time` on the actual Wilson law: the uniform `Gain ≤ ρ² D₁`
    is an OPEN input; only the volume-exponential finite-scale constant is proved.
  - The identification `E[f(Y₀) | Y₋] = P f(Y₋)` (not needed here).
  - The interpretation of `chainD1`, `chainD2` as conditional variances of the stationary chain is
    the standard finite formula, stated in the docstrings, not derived from Mathlib `condVar`.
  - The ε-family and Gaussian statements are written / CAS-verified, not kernel-checked.
-/
import MathIR.YM.SU2WilsonExteriorLowerComparatorBridge

set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.ResamplingTransferComparator
open MathIR.YM.FullSliceHeatBathComparator
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2ThreeSliceBadExteriorVariance
open MathIR.YM.SU2WilsonBadExteriorEscape
open MathIR.YM.SU2WilsonExteriorLowerComparator

namespace MathIR.YM.SU2ThreeSliceTemporalComparator

noncomputable section

/-! ## Section A — conditional Pythagoras and the abstract criterion -/

section Abstract

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}

/-- **Conditional Pythagoras:** for `X, G ∈ L²` with `G` `m`-measurable,
`∫ (X − G)² = ∫ Var[X | m] + ∫ (E[X | m] − G)²`. -/
theorem integral_sq_sub_eq_condVar_add [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {X G : Ω → ℝ} (hX : MemLp X 2 μ) (hG : MemLp G 2 μ) (hGm : StronglyMeasurable[m] G) :
    ∫ ω, (X ω - G ω) ^ 2 ∂μ =
      ∫ ω, Var[X; μ | m] ω ∂μ + ∫ ω, (μ[X | m] ω - G ω) ^ 2 ∂μ := by
  set E := μ[X | m] with hEdef
  have hE2 : MemLp E 2 μ := hX.condExp one_le_two
  have hEm : StronglyMeasurable[m] E := stronglyMeasurable_condExp
  have hVar : ∫ ω, Var[X; μ | m] ω ∂μ = ∫ ω, (X ω - E ω) ^ 2 ∂μ := by
    unfold condVar
    rw [integral_condExp hm]
    rfl
  set H : Ω → ℝ := fun ω => E ω - G ω with hHdef
  have hH2 : MemLp H 2 μ := hE2.sub hG
  have hHm : StronglyMeasurable[m] H := hEm.sub hGm
  have hXE2 : MemLp (fun ω => X ω - E ω) 2 μ := hX.sub hE2
  have hHX : Integrable (H * X) μ := hH2.integrable_mul hX
  have hHE : Integrable (H * E) μ := hH2.integrable_mul hE2
  have horth : ∫ ω, (H * X) ω ∂μ = ∫ ω, (H * E) ω ∂μ := by
    rw [← integral_condExp hm (f := H * X)]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hHm hHX
      (hX.integrable one_le_two))
  have hcross : ∫ ω, H ω * (X ω - E ω) ∂μ = 0 := by
    have : (fun ω => H ω * (X ω - E ω)) = fun ω => (H * X) ω - (H * E) ω := by
      funext ω; simp [Pi.mul_apply]; ring
    rw [this, integral_sub hHX hHE, horth, sub_self]
  have hI1 : Integrable (fun ω => (X ω - E ω) ^ 2) μ := hXE2.integrable_sq
  have hI2 : Integrable (fun ω => H ω * (X ω - E ω)) μ := hH2.integrable_mul hXE2
  have hI3 : Integrable (fun ω => H ω ^ 2) μ := hH2.integrable_sq
  have hexp : (fun ω => (X ω - G ω) ^ 2) =
      fun ω => ((X ω - E ω) ^ 2 + 2 * (H ω * (X ω - E ω))) + H ω ^ 2 := by
    funext ω; simp only [hHdef]; ring
  have hsplit : ∫ ω, ((X ω - E ω) ^ 2 + 2 * (H ω * (X ω - E ω))) + H ω ^ 2 ∂μ =
      (∫ ω, (X ω - E ω) ^ 2 ∂μ + 2 * ∫ ω, H ω * (X ω - E ω) ∂μ) + ∫ ω, H ω ^ 2 ∂μ := by
    have hA : Integrable (fun ω => (X ω - E ω) ^ 2 + 2 * (H ω * (X ω - E ω))) μ :=
      hI1.add (hI2.const_mul 2)
    rw [integral_add hA hI3, integral_add hI1 (hI2.const_mul 2), integral_const_mul]
  rw [hVar, hexp, hsplit, hcross]
  ring

private theorem sq_midpoint_error (x a b : ℝ) :
    (x - (a+b)/2)^2 = ((x-a)^2+(x-b)^2)/2 - (a-b)^2/4 := by ring

/-- Conditioning on an exterior that knows the two endpoints bounds the
central conditional loss by the exact two-lag midpoint prediction error. -/
theorem condVar_le_midpoint_dissipation [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {X A B : Ω → ℝ} (hX : MemLp X 2 μ) (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hAm : StronglyMeasurable[m] A) (hBm : StronglyMeasurable[m] B) :
    (∫ ω, Var[X; μ | m] ω ∂μ) ≤
      ((∫ ω, (X ω - A ω)^2 ∂μ) + (∫ ω, (X ω - B ω)^2 ∂μ))/2 -
        (∫ ω, (A ω - B ω)^2 ∂μ)/4 := by
  let G : Ω → ℝ := fun ω => (A ω + B ω)/2
  have hG : MemLp G 2 μ := by
    change MemLp (fun ω => (A ω + B ω) / (2:ℝ)) 2 μ
    simp_rw [div_eq_mul_inv, mul_comm _ ((2:ℝ)⁻¹)]
    exact (hA.add hB).const_mul _
  have hGm : StronglyMeasurable[m] G := by
    change StronglyMeasurable[m] (fun ω => (A ω + B ω) / (2:ℝ))
    simp_rw [div_eq_mul_inv]
    exact (hAm.add hBm).mul stronglyMeasurable_const
  have hbest := integral_sq_sub_eq_condVar_add hm hX hG hGm
  have hI : (∫ ω, (X ω-G ω)^2 ∂μ) =
      ((∫ ω, (X ω-A ω)^2 ∂μ) + (∫ ω, (X ω-B ω)^2 ∂μ))/2 -
        (∫ ω, (A ω-B ω)^2 ∂μ)/4 := by
    simp_rw [G, sq_midpoint_error]
    have hiA : Integrable (fun ω => (X ω-A ω)^2) μ := (hX.sub hA).integrable_sq
    have hiB : Integrable (fun ω => (X ω-B ω)^2) μ := (hX.sub hB).integrable_sq
    have hiAB : Integrable (fun ω => (A ω-B ω)^2) μ := (hA.sub hB).integrable_sq
    have hi1 : Integrable (fun ω => ((X ω-A ω)^2+(X ω-B ω)^2)/2) μ :=
      (hiA.add hiB).div_const 2
    have hi2 : Integrable (fun ω => (A ω-B ω)^2/4) μ := hiAB.div_const 4
    rw [integral_sub hi1 hi2, integral_div, integral_add hiA hiB, integral_div]
  rw [hI] at hbest
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _) |>.trans_eq hbest.symm

/-- **Abstract criterion:** if the gain of `m` over the predictor `G` is at most `ρ²` times the
predictor residual, then `∫ Var[X | m] ≥ (1 − ρ²) ∫ (X − G)²`. -/
theorem integral_condVar_ge_of_gain_le [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {X G : Ω → ℝ} (hX : MemLp X 2 μ) (hG : MemLp G 2 μ) (hGm : StronglyMeasurable[m] G)
    {ρsq : ℝ} (hgain : ∫ ω, (μ[X | m] ω - G ω) ^ 2 ∂μ ≤ ρsq * ∫ ω, (X ω - G ω) ^ 2 ∂μ) :
    (1 - ρsq) * ∫ ω, (X ω - G ω) ^ 2 ∂μ ≤ ∫ ω, Var[X; μ | m] ω ∂μ := by
  have h := integral_sq_sub_eq_condVar_add hm hX hG hGm
  linarith

end Abstract

/-! ## Section B — the actual stationary three-slice Wilson law -/

section Wilson

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)

lemma memLp_obs_Ym' (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) :
    MemLp (fun p : ThreeSliceConfig (spatialTorus3D L) => f (Ym p)) 2 (threeSliceLaw E) := by
  obtain ⟨M, hM⟩ := f.bounded'
  have hmeas : Measurable (fun p : ThreeSliceConfig (spatialTorus3D L) => f (Ym p)) :=
    f.measurable'.comp (measurable_fst.comp measurable_fst)
  exact MemLp.of_bound hmeas.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun p => by
      change ‖f (Ym p)‖ ≤ M
      rw [Real.norm_eq_abs]
      exact hM (Ym p))

/-- Two-sided temporal prediction loss `D₂(f) = E Var(f(Y₀) | Y₋, Y₊)`. -/
def twoSidedLoss (E : PrincipalEigenpair (spatialTorus3D L) β) (f : BoundedMeasurableObs Cfg) :
    ℝ :=
  ∫ p, Var[(fun p => f (Y0 p)); threeSliceLaw E |
    neighbourSigma (Ym (S := spatialTorus3D L)) (Y1 (S := spatialTorus3D L))] p ∂(threeSliceLaw E)

/-- One-step Dirichlet scale `D₁(f) = ‖f‖² − ‖P f‖²` (the one-sided prediction loss). -/
def oneSidedLoss (E : PrincipalEigenpair (spatialTorus3D L) β) (f : BoundedMeasurableObs Cfg) :
    ℝ :=
  l2NormSq (groundStateMeasure E) f - l2NormSq (groundStateMeasure E) (doobMarkovOp E f)

/-- The two-sided gain over the one-sided predictor `P f(Y₋)`:
`Gain(f) = ∫ (E[f(Y₀) | Y₋, Y₊] − (P f)(Y₋))²`. -/
def twoSidedGain (E : PrincipalEigenpair (spatialTorus3D L) β) (f : BoundedMeasurableObs Cfg) :
    ℝ :=
  ∫ p, ((threeSliceLaw E)[(fun p => f (Y0 p)) |
      neighbourSigma (Ym (S := spatialTorus3D L)) (Y1 (S := spatialTorus3D L))] p -
    doobMarkovOp E f (Ym p)) ^ 2 ∂(threeSliceLaw E)

/-- **Exact temporal decomposition:** `D₂(f) = D₁(f) − Gain(f)` on the actual stationary
three-slice Wilson law (every `L`, `β`, eigenpair, bounded measurable `f`). -/
theorem twoSidedLoss_eq (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) :
    twoSidedLoss E f = oneSidedLoss E f - twoSidedGain E f := by
  have hm := neighbourSigma_le (S := spatialTorus3D L) (vacuumThreeSliceLaw_threeSliceLaw E).meas_m
    (vacuumThreeSliceLaw_threeSliceLaw E).meas_1
  have h := integral_sq_sub_eq_condVar_add hm (memLp_obs_Y0 E f)
    (memLp_obs_Ym' E (doobMarkovOp E f))
    (stronglyMeasurable_obs_left (Ym (S := spatialTorus3D L)) (Y1 (S := spatialTorus3D L))
      (doobMarkovOp E f))
  have hres := integral_predResidual_eq_oneStep_dirichlet E f
  unfold twoSidedLoss oneSidedLoss twoSidedGain
  change ∫ p, (f (Y0 p) - doobMarkovOp E f (Ym p)) ^ 2 ∂(threeSliceLaw E) = _ at hres
  linarith

lemma twoSidedGain_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) : 0 ≤ twoSidedGain E f :=
  integral_nonneg fun _ => sq_nonneg _

/-- `D₂ ≤ D₁` (conditioning on both neighbours can only help). -/
theorem twoSidedLoss_le_oneSidedLoss (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) : twoSidedLoss E f ≤ oneSidedLoss E f := by
  rw [twoSidedLoss_eq]; linarith [twoSidedGain_nonneg E f]

/-- **Temporal comparator criterion:** a conditional-correlation bound `Gain(f) ≤ ρ² D₁(f)` gives
`D₂(f) ≥ (1 − ρ²) D₁(f)`, i.e. `c_time = 1 − ρ²`. -/
theorem twoSidedLoss_ge_of_gain_le (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) {ρsq : ℝ} (hgain : twoSidedGain E f ≤ ρsq * oneSidedLoss E f) :
    (1 - ρsq) * oneSidedLoss E f ≤ twoSidedLoss E f := by
  rw [twoSidedLoss_eq]; linarith

/-- **Finite-scale temporal comparator (checked, volume-exponential loss):** for `β ≥ 0`,
`B ≥ 4`, `m ≥ 1`, `L = 2 m B`, `D₂(f) ≥ (e^{−48 β L³}/8) D₁(f)`, by
`exterior ⊇ σ(Y₋, Y₊)` and the merged finite-scale exterior comparator. -/
theorem twoSidedLoss_ge_finiteScale {B m : ℕ} (hβ : 0 ≤ β) (hB : 4 ≤ B) (hm : 1 ≤ m)
    (hL : L = 2 * m * B) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) :
    (Real.exp (-48 * |β| * (L : ℝ) ^ 3) / 8) * oneSidedLoss E f ≤ twoSidedLoss E f :=
  (avgExteriorCondVar_ge_finiteScale_dirichlet hB hm hL E f).trans
    (avgExteriorCondVar_le_fullSlice_le_dirichlet hβ E B m f).1

/-- The finite-scale comparator also bounds the full stationary variance with the same loss. -/
theorem twoSidedLoss_ge_finiteScale_var {B m : ℕ} (hβ : 0 ≤ β) (hB : 4 ≤ B) (hm : 1 ≤ m)
    (hL : L = 2 * m * B) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) :
    (Real.exp (-48 * |β| * (L : ℝ) ^ 3) / 8) *
        (∫ U, (f U - ∫ V, f V ∂(groundStateMeasure E)) ^ 2 ∂(groundStateMeasure E)) ≤
      twoSidedLoss E f :=
  (avgExteriorCondVar_ge_finiteScale_var hB hm hL E f).trans
    (avgExteriorCondVar_le_fullSlice_le_dirichlet hβ E B m f).1

end Wilson

/-! ## Section C — a finite example with small temporal comparator

A 3-state reversible chain with positive semidefinite transfer (a Gram kernel through two latent
states) on which `D₂ / D₁ ≤ 1/400`.  For a stationary chain `(Y₋, Y₀, Y₊)` with law
`π(y) P(y,x) P(x,z)`, the finite formulas below are `D₁ = E Var(g(Y₀) | Y₋)` (any `g`) and
`D₂ = E Var(g(Y₀) | Y₋, Y₊)` (bridge law `π(y)P(y,x)P(x,z) / Σ_x …`). -/

section Counterexample

/-- One-sided loss of a finite chain: `Σ π g² − Σ π (P g)²`. -/
def chainD1 (π : Fin 3 → ℝ) (P : Fin 3 → Fin 3 → ℝ) (g : Fin 3 → ℝ) : ℝ :=
  ∑ x, π x * g x ^ 2 - ∑ x, π x * (∑ y, P x y * g y) ^ 2

/-- Two-sided loss of a finite chain: `Σ π g² − Σ_{y,z} (Σ_x w g)² / Σ_x w`,
`w = π(y) P(y,x) P(x,z)`. -/
def chainD2 (π : Fin 3 → ℝ) (P : Fin 3 → Fin 3 → ℝ) (g : Fin 3 → ℝ) : ℝ :=
  ∑ x, π x * g x ^ 2 -
    ∑ y, ∑ z, (∑ x, π y * P y x * P x z * g x) ^ 2 / (∑ x, π y * P y x * P x z)

/-- Stationary law: bulk, trap, transit. -/
def cePi : Fin 3 → ℝ := ![499 / 500, 1 / 1000, 1 / 1000]

/-- Transition matrix (Gram kernel through two latent states). -/
def ceP : Fin 3 → Fin 3 → ℝ :=
  ![![998000 / 998999, 0, 999 / 998999],
    ![0, 1000 / 1001, 1 / 1001],
    ![997002 / 998999, 1 / 1001, 999998 / 999997999]]

/-- Centred trap indicator. -/
def ceG : Fin 3 → ℝ := ![-1 / 1000, 999 / 1000, -1 / 1000]

theorem ce_stochastic : ∀ x, ∑ y, ceP x y = 1 := by
  intro x; fin_cases x <;> simp [ceP, Fin.sum_univ_three] <;> norm_num

theorem ce_reversible : ∀ x y, cePi x * ceP x y = cePi y * ceP y x := by
  intro x y; fin_cases x <;> fin_cases y <;> simp [cePi, ceP] <;> norm_num

theorem ce_nonneg : ∀ x y, 0 ≤ ceP x y := by
  intro x y; fin_cases x <;> fin_cases y <;> simp [ceP] <;> norm_num

/-- Positive semidefinite transfer, via the Gram decomposition through the two latent states
(`a = [[0, 499/500], [1/1000, 0], [1/10⁶, 999/10⁶]]`, `ν = (1001/10⁶, 998999/10⁶)`). -/
theorem ce_psd (h : Fin 3 → ℝ) : 0 ≤ ∑ x, ∑ y, cePi x * ceP x y * h x * h y := by
  have key : ∑ x, ∑ y, cePi x * ceP x y * h x * h y =
      (1 / 1000 * h 1 + 1 / 1000000 * h 2) ^ 2 / (1001 / 1000000) +
        (499 / 500 * h 0 + 999 / 1000000 * h 2) ^ 2 / (998999 / 1000000) := by
    simp only [Fin.sum_univ_three, cePi, ceP]
    simp
    ring
  rw [key]; positivity

theorem ce_centered : ∑ x, cePi x * ceG x = 0 := by
  simp [cePi, ceG, Fin.sum_univ_three]; norm_num

theorem ce_D1_pos : 0 < chainD1 cePi ceP ceG := by
  unfold chainD1; simp [cePi, ceP, ceG, Fin.sum_univ_three]; norm_num

/-- On this reversible positive-semidefinite chain, `D₂ ≤ D₁ / 400`. -/
theorem ce_D2_le : chainD2 cePi ceP ceG ≤ (1 / 400) * chainD1 cePi ceP ceG := by
  unfold chainD1 chainD2; simp [cePi, ceP, ceG, Fin.sum_univ_three]; norm_num

end Counterexample

end

end MathIR.YM.SU2ThreeSliceTemporalComparator

#print axioms MathIR.YM.SU2ThreeSliceTemporalComparator.condVar_le_midpoint_dissipation
#print axioms MathIR.YM.SU2ThreeSliceTemporalComparator.integral_sq_sub_eq_condVar_add
#print axioms MathIR.YM.SU2ThreeSliceTemporalComparator.integral_condVar_ge_of_gain_le
#print axioms MathIR.YM.SU2ThreeSliceTemporalComparator.twoSidedLoss_eq
#print axioms MathIR.YM.SU2ThreeSliceTemporalComparator.twoSidedLoss_le_oneSidedLoss
#print axioms MathIR.YM.SU2ThreeSliceTemporalComparator.twoSidedLoss_ge_of_gain_le
#print axioms MathIR.YM.SU2ThreeSliceTemporalComparator.twoSidedLoss_ge_finiteScale
#print axioms MathIR.YM.SU2ThreeSliceTemporalComparator.twoSidedLoss_ge_finiteScale_var
#print axioms MathIR.YM.SU2ThreeSliceTemporalComparator.ce_reversible
#print axioms MathIR.YM.SU2ThreeSliceTemporalComparator.ce_stochastic
#print axioms MathIR.YM.SU2ThreeSliceTemporalComparator.ce_nonneg
#print axioms MathIR.YM.SU2ThreeSliceTemporalComparator.ce_centered
#print axioms MathIR.YM.SU2ThreeSliceTemporalComparator.ce_psd
#print axioms MathIR.YM.SU2ThreeSliceTemporalComparator.ce_D1_pos
#print axioms MathIR.YM.SU2ThreeSliceTemporalComparator.ce_D2_le
