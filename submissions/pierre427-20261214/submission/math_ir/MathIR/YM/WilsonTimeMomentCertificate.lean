import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import MathIR.YM.CanonicalTwoTimeWindow
import MathIR.YM.SU2ProjectedWilsonMoves
import MathIR.YM.SU2PolarPatchDefectDensity
import MathIR.YM.SU2ThreeSliceSingleLinkTiltBridge
import MathIR.YM.SU2WilsonAllCouplingPolynomialVarianceBridge
import MathIR.YM.SU2WindingPolyakovTerminalDiagnosticBridge
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Probability.Moments.Variance

set_option autoImplicit false

namespace MathIR.YM.WilsonTimeMomentCertificate

open MeasureTheory Polynomial
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.CanonicalTwoTimeWindow
open MathIR.YM.ResamplingTransferComparator
open MathIR.YM.SU2WindingPolyakovTerminalDiagnostic
  (doobUnitary_intertwines_iter doobMarkovOp_iter_l2Norm_le)

noncomputable section

/-- Evaluate a polynomial against correlations sampled at integer multiples of one time stride. -/
def timeMomentPairing (G : ℕ → ℝ) (t : ℕ) (q : Polynomial ℝ) : ℝ :=
  ∑ k ∈ q.support, q.coeff k * G (t * k)

/-- A constant term in the correlation sequence is an atom at transfer value one. -/
theorem timeMomentPairing_add_const (G : ℕ → ℝ) (t : ℕ) (q : Polynomial ℝ) (c : ℝ) :
    timeMomentPairing (fun k => G k + c) t q =
      timeMomentPairing G t q + c * q.eval 1 := by
  unfold timeMomentPairing
  have heval : q.eval 1 = ∑ k ∈ q.support, q.coeff k := by
    rw [Polynomial.eval_eq_sum]
    change (∑ k ∈ q.support, q.coeff k * (1 : ℝ) ^ k) = _
    simp
  rw [heval, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem canonTimeMomentPairing_eq_integral {S : SpatialSlice} {β : ℝ}
    (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (t : ℕ) (q : Polynomial ℝ) :
    timeMomentPairing (canonCorr E f) t q =
      ∫ x in Set.Icc (0 : ℝ) 1, q.eval (x ^ t) ∂(canonSpec hβ E f) := by
  have heval : (fun x : ℝ => q.eval (x ^ t)) =
      fun x => ∑ k ∈ q.support, q.coeff k * x ^ (t * k) := by
    funext x
    rw [Polynomial.eval_eq_sum]
    change (∑ k ∈ q.support, q.coeff k * (x ^ t) ^ k) = _
    simp only [pow_mul]
  rw [heval, integral_finsetSum]
  · unfold timeMomentPairing
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [integral_const_mul, canonCorr_eq_moment hβ E f]
  · intro k _
    exact (continuous_const.mul (continuous_pow _)).continuousOn.integrableOn_compact
      isCompact_Icc

/-- The transfer input of the moment pairing is the ground-state weighted slice observable. -/
theorem canonCorr_groundState_eq_doob {S : SpatialSlice} {β : ℝ}
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S)) (n : ℕ) :
    canonCorr E (E.ψ0 * f) n =
      l2Inner (groundStateMeasure E) f ((doobMarkovOp E)^[n] f) := by
  rw [canonCorr, Module.End.pow_apply, doobUnitary_intertwines_iter, doobUnitary_inner]

open MathIR.YM.SU2ProjectedWilsonMoves MathIR.YM.SU2SlabConfined4DBlocking

/-- A finite stationary 4D Wilson slab furnishes the exact transfer moment at each
separation retained by the slab. -/
theorem canonCorr_groundState_eq_slab {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) (N : ℕ)
    (k : Fin (N + 1)) :
    canonCorr E (E.ψ0 * f) k.val =
      ∫ path, f (path 0) * f (path k) ∂slabPathMeasure E N := by
  rw [canonCorr_groundState_eq_doob, integral_slab_anchor_slice E N k f f]
  rfl

open MathIR.YM.SU2WilsonNestedBlockingInstantiation (doobDissip)

/-- An exact transfer spectral representation of the dissipation of the
same stationary slice test used in the slab predictor. -/
theorem doobDissip_eq_canonical_spectral_moment {L : ℕ} [NeZero L] {β : ℝ}
    (hβ : 0 ≤ β) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) (k : ℕ) :
    doobDissip E k f =
      ∫ x in Set.Icc (0 : ℝ) 1, (1 - x ^ k) ∂(canonSpec hβ E (E.ψ0 * f)) := by
  have hzero := canonCorr_groundState_eq_doob E f 0
  have hk := canonCorr_groundState_eq_doob E f k
  simp only [Function.iterate_zero, id_eq] at hzero
  have h1 := canonCorr_eq_moment hβ E (E.ψ0 * f) 0
  have h2 := canonCorr_eq_moment hβ E (E.ψ0 * f) k
  simp only [pow_zero] at h1
  rw [hzero] at h1
  rw [hk] at h2
  unfold doobDissip
  rw [l2Inner_sub_right, h1, h2]
  exact (integral_sub (integrable_const (1 : ℝ))
    ((continuous_pow k).continuousOn.integrableOn_compact isCompact_Icc)).symm

/-- The positive spectral support of the very same test controls the
one-step dissipation by the longer-lag dissipation. -/
theorem doobDissip_one_le_many_of_canonical_band {L : ℕ} [NeZero L] {β : ℝ}
    (hβ : 0 ≤ β) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) (k : ℕ)
    {r : ℝ} (hr : 0 ≤ r)
    (hband : ∀ᵐ x ∂(canonSpec hβ E (E.ψ0 * f)).restrict (Set.Icc 0 1), r ≤ x) :
    ((k : ℝ) * r ^ k) * doobDissip E 1 f ≤ doobDissip E k f := by
  let ν := (canonSpec hβ E (E.ψ0 * f)).restrict (Set.Icc (0 : ℝ) 1)
  have hmono : ∀ᵐ x ∂ν, ((k : ℝ) * r ^ k) * (1 - x ^ 1) ≤ 1 - x ^ k := by
    filter_upwards [hband, ae_restrict_mem (μ := canonSpec hβ E (E.ψ0 * f)) measurableSet_Icc]
      with x hx h01
    simpa only [pow_one] using
      MathIR.YM.SU2PolarPatchDefectDensity.spectral_one_step_le_many hr hx h01.2 k
  have hI (n : ℕ) : Integrable (fun x : ℝ => 1 - x ^ n) ν :=
    (integrable_const (1 : ℝ)).sub ((continuous_pow n).continuousOn.integrableOn_compact isCompact_Icc)
  have h := integral_mono_ae ((hI 1).const_mul ((k : ℝ) * r ^ k)) (hI k) hmono
  rw [integral_const_mul] at h
  rw [doobDissip_eq_canonical_spectral_moment hβ E f 1, doobDissip_eq_canonical_spectral_moment hβ E f k]
  exact h

/-- On the released-anchor slab, slow spectral support gives a relative
bound for the complete guard and failure reveal and the retained variance. -/
theorem sixSlice_guard_failure_budget_of_canonical_band {L : ℕ} [NeZero L] {β : ℝ}
    (hβ : 0 ≤ β) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) (k : ℕ)
    {r : ℝ} (hr : 0 ≤ r)
    (hband : ∀ᵐ x ∂(canonSpec hβ E (E.ψ0 * f)).restrict (Set.Icc 0 1), r ≤ x)
    {base reveal : MeasurableSpace (Fin 6 → SpatialConfig (spatialTorus3D L))}
    (hbr : base ≤ reveal)
    (hambient : reveal ≤ (MeasurableSpace.pi :
      MeasurableSpace (Fin 6 → SpatialConfig (spatialTorus3D L))))
    (hpin : Measurable[base] (fun p : Fin 6 → SpatialConfig (spatialTorus3D L) => p 0)) :
    let μ := slabPathMeasure E 5
    let F := fun p : Fin 6 → SpatialConfig (spatialTorus3D L) => (f (p 2) + f (p 3)) / 2
    ((k : ℝ) * r ^ k) *
      ((∫ p, (μ[F | reveal] p - μ[F | base] p) ^ 2 ∂μ) +
        (∫ p, (F p - μ[F | reveal] p) ^ 2 ∂μ)) ≤ 5 * doobDissip E k f := by
  have hlocal := sixSlice_guard_failure_reveal_budget E f hbr hambient hpin
  dsimp only at hlocal ⊢
  calc
    _ ≤ ((k : ℝ) * r ^ k) * (5 * doobDissip E 1 f) :=
      mul_le_mul_of_nonneg_left hlocal
        (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hr k))
    _ = 5 * (((k : ℝ) * r ^ k) * doobDissip E 1 f) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (doobDissip_one_le_many_of_canonical_band hβ E f k hr hband) (by norm_num)

#print axioms sixSlice_guard_failure_budget_of_canonical_band

/-- For any finite measure, a compactly controlled integrand bounded above by a scaled
indicator gives a lower bound on the mass of that window. -/
private theorem window_mass_bound (ν : Measure ℝ) [IsFiniteMeasure ν]
    (g : ℝ → ℝ) (hg : Continuous g) (W : Set ℝ) (hW : MeasurableSet W)
    {M : ℝ} (hM : 0 ≤ M)
    (hpoint : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x ≤ W.indicator (fun _ => M) x) :
    (∫ x in Set.Icc (0 : ℝ) 1, g x ∂ν) ≤ M * (ν W).toReal := by
  have hind : Integrable (W.indicator (fun _ => M)) ν :=
    (integrable_const M).indicator hW
  calc
    _ ≤ ∫ x in Set.Icc (0 : ℝ) 1, W.indicator (fun _ => M) x ∂ν :=
      setIntegral_mono_on (hg.continuousOn.integrableOn_compact isCompact_Icc)
        hind.integrableOn measurableSet_Icc hpoint
    _ ≤ ∫ x, W.indicator (fun _ => M) x ∂ν :=
      setIntegral_le_integral hind
        (Filter.Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => hM) x)
    _ = M * (ν W).toReal := by
      rw [integral_indicator hW, setIntegral_const, smul_eq_mul, mul_comm]
      rfl

/-- An interval localizer. Both endpoints, including a possible vacuum endpoint, give zero. -/
def intervalLocalizer (r u : ℝ) (p : Polynomial ℝ) : Polynomial ℝ :=
  (X - C r) * (C u - X) * p ^ 2

@[simp] theorem eval_intervalLocalizer (r u y : ℝ) (p : Polynomial ℝ) :
    (intervalLocalizer r u p).eval y = (y - r) * (u - y) * (p.eval y) ^ 2 := by
  simp [intervalLocalizer]

/-- A root at one in the test polynomial removes a constant vacuum contribution from
raw time correlations, even when the energy window has a positive lower endpoint. -/
theorem intervalLocalizer_vacuum_invariant (G : ℕ → ℝ) (t : ℕ) (r u c : ℝ)
    (p : Polynomial ℝ) (hp : p.eval 1 = 0) :
    timeMomentPairing (fun k => G k + c) t (intervalLocalizer r u p) =
      timeMomentPairing G t (intervalLocalizer r u p) := by
  rw [timeMomentPairing_add_const]
  simp [hp]

private theorem intervalLocalizer_le_indicator {r u y B : ℝ} (hru : r ≤ u)
    (p : Polynomial ℝ) (hp : |p.eval y| ≤ B) :
    (intervalLocalizer r u p).eval y ≤
      (Set.Ioo r u).indicator (fun _ => (u - r)^2 * B^2 / 4) y := by
  rw [eval_intervalLocalizer]
  by_cases hy : y ∈ Set.Ioo r u
  · rw [Set.indicator_of_mem hy]
    have hshape : (y - r) * (u - y) ≤ (u - r) ^ 2 / 4 := by
      nlinarith [sq_nonneg (2 * y - r - u)]
    have hp2 : (p.eval y) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (p.eval y)]
      exact pow_le_pow_left₀ (abs_nonneg _) hp _
    calc
      _ ≤ ((u - r) ^ 2 / 4) * (p.eval y) ^ 2 :=
        mul_le_mul_of_nonneg_right hshape (sq_nonneg _)
      _ ≤ ((u - r) ^ 2 / 4) * B ^ 2 :=
        mul_le_mul_of_nonneg_left hp2 (by positivity)
      _ = _ := by ring
  · rw [Set.indicator_of_notMem hy]
    apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    by_cases hyr : y ≤ r
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hyr)
        (sub_nonneg.mpr (hyr.trans hru))
    · have hyu : u ≤ y := le_of_not_gt (fun h => hy ⟨lt_of_not_ge hyr, h⟩)
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (le_of_not_ge hyr))
        (sub_nonpos.mpr hyu)

/-- The three-time certificate also works on signed transition energies.
For positive time strides and nonnegative endpoints, backward transitions
contribute nonpositively. The estimate consumes the raw moments of the periodic trace. -/
theorem signedEnergy_threeTime_band_bound (ν : Measure ℝ) [IsFiniteMeasure ν]
    {s δ : ℝ} (hδ : δ ≤ 1 / 2)
    (h₁ : Integrable (fun ω => Real.exp (-(s * ω))) ν)
    (h₂ : Integrable (fun ω => Real.exp (-(2 * s * ω))) ν) :
    let W := {ω : ℝ | Real.exp (-(s * ω)) ∈ Set.Ioo δ (1 - δ)}
    (∫ ω, Real.exp (-(s * ω)) ∂ν) - (∫ ω, Real.exp (-(2 * s * ω)) ∂ν) -
      δ * (1 - δ) * (ν Set.univ).toReal ≤ ((1 - 2 * δ)^2 / 4) * (ν W).toReal := by
  let y (ω : ℝ) := Real.exp (-(s * ω))
  let W := {ω : ℝ | y ω ∈ Set.Ioo δ (1 - δ)}
  let C := (1 - 2 * δ)^2 / 4
  have hcy : Continuous y := Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg)
  have hW : MeasurableSet W := hcy.measurable measurableSet_Ioo
  have hy₂ (ω : ℝ) : y ω ^ 2 = Real.exp (-(2 * s * ω)) := by
    unfold y
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hpoint (ω : ℝ) : y ω - Real.exp (-(2 * s * ω)) - δ * (1 - δ) ≤
      W.indicator (fun _ => C) ω := by
    rw [← hy₂]
    have hp : |(1 : Polynomial ℝ).eval (y ω)| ≤ 1 := by simp
    have hb := intervalLocalizer_le_indicator (show δ ≤ 1 - δ by linarith) (1 : Polynomial ℝ) hp
    rw [eval_intervalLocalizer] at hb
    have hq : (y ω - δ) * (1 - δ - y ω) * ((1 : Polynomial ℝ).eval (y ω))^2 =
        y ω - y ω^2 - δ * (1 - δ) := by simp; ring
    rw [hq] at hb
    by_cases hω : ω ∈ W
    · rw [Set.indicator_of_mem hω]
      have hy : y ω ∈ Set.Ioo δ (1 - δ) := hω
      rw [Set.indicator_of_mem hy] at hb
      have hc : (1 - δ - δ)^2 * (1 : ℝ)^2 / 4 = C := by
        unfold C
        ring
      rwa [hc] at hb
    · rw [Set.indicator_of_notMem hω]
      have hy : y ω ∉ Set.Ioo δ (1 - δ) := hω
      rw [Set.indicator_of_notMem hy] at hb
      exact hb
  change _ ≤ C * (ν W).toReal
  have hi := integral_mono ((h₁.sub h₂).sub (integrable_const _))
    ((integrable_const C).indicator hW) hpoint
  have hc : (∫ _ : ℝ, δ * (1 - δ) ∂ν) = δ * (1 - δ) * (ν Set.univ).toReal := by
    rw [integral_const, smul_eq_mul, mul_comm, Measure.real]
  have hd : Integrable (fun ω => Real.exp (-(s * ω)) - Real.exp (-(2 * s * ω))) ν :=
    h₁.sub h₂
  rw [← integral_sub h₁ h₂, ← hc, ← integral_sub hd (integrable_const (δ * (1 - δ)))]
  calc
    _ ≤ ∫ ω, W.indicator (fun _ => C) ω ∂ν := hi
    _ = _ := by rw [integral_indicator hW, setIntegral_const, smul_eq_mul, mul_comm, Measure.real]

/-- The raw certificate permits independent absolute errors on its three
moments. The energy-window deduction does not assume one-sided frequencies. -/
theorem signedEnergy_threeTime_band_bound_of_errors (ν : Measure ℝ) [IsFiniteMeasure ν]
    {s δ ε d₀ d₁ d₂ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (h₁ : Integrable (fun ω => Real.exp (-(s * ω))) ν)
    (h₂ : Integrable (fun ω => Real.exp (-(2 * s * ω))) ν)
    (e₀ : |d₀ - (ν Set.univ).toReal| ≤ ε)
    (e₁ : |d₁ - ∫ ω, Real.exp (-(s * ω)) ∂ν| ≤ ε)
    (e₂ : |d₂ - ∫ ω, Real.exp (-(2 * s * ω)) ∂ν| ≤ ε) :
    let W := {ω : ℝ | Real.exp (-(s * ω)) ∈ Set.Ioo δ (1 - δ)}
    d₁ - d₂ - δ * (1 - δ) * d₀ - (2 + δ * (1 - δ)) * ε ≤
      ((1 - 2 * δ)^2 / 4) * (ν W).toReal := by
  have h := signedEnergy_threeTime_band_bound ν hδ h₁ h₂
  have hcoef : 0 ≤ δ * (1 - δ) := mul_nonneg hδ₀ (by linarith)
  have he₀ := mul_le_mul_of_nonneg_left (abs_le.mp e₀).1 hcoef
  change _ ≤ _ at h
  nlinarith only [h, he₀, (abs_le.mp e₁).2, (abs_le.mp e₂).1]

/-- A positive bounded band has a uniformly order-mesh step loss for
the energy-difference multiplier. This is a filtered transition statement. -/
theorem signedEnergy_band_stepLoss (ν : Measure ℝ) [IsFiniteMeasure ν]
    {a l u : ℝ} (ha : 0 ≤ a) :
    let W := Set.Icc l u
    (1 - Real.exp (-(a * l))) * (ν W).toReal ≤
      (∫ ω in W, (1 - Real.exp (-(a * ω))) ∂ν) ∧
    (∫ ω in W, (1 - Real.exp (-(a * ω))) ∂ν) ≤ (a * u) * (ν W).toReal := by
  let W := Set.Icc l u
  let F (ω : ℝ) := 1 - Real.exp (-(a * ω))
  have hi : IntegrableOn F W ν :=
    (continuous_const.sub (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).neg))).continuousOn.integrableOn_compact isCompact_Icc
  have hlo : (∫ _ in W, 1 - Real.exp (-(a * l)) ∂ν) ≤ ∫ ω in W, F ω ∂ν := by
    apply setIntegral_mono_on ((integrable_const _).integrableOn)
      hi measurableSet_Icc
    intro ω hω
    exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hω.1 ha))) _
  have hhi : (∫ ω in W, F ω ∂ν) ≤ ∫ _ in W, a * u ∂ν := by
    apply setIntegral_mono_on hi ((integrable_const _).integrableOn) measurableSet_Icc
    intro ω hω
    exact (show F ω ≤ a * ω by dsimp only [F]; linarith [Real.add_one_le_exp (-(a * ω))]).trans
      (mul_le_mul_of_nonneg_left hω.2 ha)
  rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- The three real signed-frequency samples, in the order zero, one stride,
and two strides. -/
def signedEnergySample (ν : Measure ℝ) (s : ℝ) : Fin 3 → ℝ :=
  ![(ν Set.univ).toReal, (∫ ω, Real.exp (-(s * ω)) ∂ν),
    (∫ ω, Real.exp (-(2 * s * ω)) ∂ν)]

open Filter in
private theorem eventually_nested_abs_error (G : ℕ → ℕ → ℝ) (row : ℕ → ℝ)
    (d ε : ℝ) (hε : 0 < ε)
    (hinner : ∀ᶠ k in atTop, Tendsto (G k) atTop (nhds (row k)))
    (houter : Tendsto row atTop (nhds d)) :
    ∀ᶠ k in atTop, ∀ᶠ N in atTop, |d - G k N| ≤ ε := by
  have hhalf : 0 < ε / 2 := by positivity
  filter_upwards [hinner, Metric.tendsto_nhds.mp houter _ hhalf] with k hk hkd
  filter_upwards [Metric.tendsto_nhds.mp hk _ hhalf] with N hN
  have h₁ : |d - row k| < ε / 2 := by rwa [dist_comm] at hkd
  have h₂ : |row k - G k N| < ε / 2 := by rwa [dist_comm] at hN
  exact (abs_sub_le d (row k) (G k N)).trans (by linarith)

open Filter in
/-- The signed three-time lower certificate is preserved by a full inner mesh
limit at each suitable period and then an outer period refinement. No common
mesh threshold in the outer index is required. -/
theorem signedEnergy_matched_threeTime_eventual_band
    (ν : ℕ → ℕ → Measure ℝ) [∀ k N, IsFiniteMeasure (ν k N)]
    (row : ℕ → Fin 3 → ℝ) (d : Fin 3 → ℝ)
    {s δ ε b : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hε : 0 < ε)
    (hscore : b + (2 + δ * (1 - δ)) * ε ≤ d 1 - d 2 - δ * (1 - δ) * d 0)
    (hinner : ∀ i, ∀ᶠ k in atTop,
      Tendsto (fun N => signedEnergySample (ν k N) s i) atTop (nhds (row k i)))
    (houter : ∀ i, Tendsto (fun k => row k i) atTop (nhds (d i)))
    (hint : ∀ᶠ k in atTop, ∀ᶠ N in atTop,
      Integrable (fun ω => Real.exp (-(s * ω))) (ν k N) ∧
      Integrable (fun ω => Real.exp (-(2 * s * ω))) (ν k N)) :
    ∀ᶠ k in atTop, ∀ᶠ N in atTop,
      4*b ≤ (ν k N {ω : ℝ | Real.exp (-(s * ω)) ∈ Set.Ioo δ (1 - δ)}).toReal := by
  have err (i : Fin 3) := eventually_nested_abs_error
    (fun k N => signedEnergySample (ν k N) s i) (fun k => row k i)
    (d i) ε hε (hinner i) (houter i)
  filter_upwards [err 0, err 1, err 2, hint] with k h₀ h₁ h₂ hi
  filter_upwards [h₀, h₁, h₂, hi] with N e₀ e₁ e₂ hI
  have h := signedEnergy_threeTime_band_bound_of_errors (ν k N) hδ₀ hδ hI.1 hI.2
    (show |d 0 - (ν k N Set.univ).toReal| ≤ ε from e₀)
    (show |d 1 - ∫ ω, Real.exp (-(s * ω)) ∂ν k N| ≤ ε from e₁)
    (show |d 2 - ∫ ω, Real.exp (-(2 * s * ω)) ∂ν k N| ≤ ε from e₂)
  let W := {ω : ℝ | Real.exp (-(s * ω)) ∈ Set.Ioo δ (1 - δ)}
  change 4*b ≤ (ν k N W).toReal
  change _ ≤ ((1 - 2 * δ)^2 / 4) * (ν k N W).toReal at h
  have hC₀ : 0 ≤ 1 - 2 * δ := by linarith
  have hC₁ : 1 - 2 * δ ≤ 1 := by linarith
  have hC : (1 - 2 * δ)^2 / 4 ≤ 1 / 4 :=
    div_le_div_of_nonneg_right (pow_le_one₀ hC₀ hC₁) (by norm_num)
  linarith only [h, hscore, mul_le_mul_of_nonneg_right hC (ENNReal.toReal_nonneg (a := ν k N W))]

section SignedEnergyFiniteObstruction

open scoped Matrix
open Filter

/-- Finite transfer with the constant, cluster imbalance, and first-pair
antisymmetric modes at eigenvalues one, `x`, and `y`. -/
def transitionObstructionTransfer (x y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1/3 + x/6 + y/2, 1/3 + x/6 - y/2, (1-x)/3;
     1/3 + x/6 - y/2, 1/3 + x/6 + y/2, (1-x)/3;
     (1-x)/3, (1-x)/3, 1/3 + 2*x/3]

theorem transitionObstructionTransfer_pos {x y : ℝ}
    (hy : 0 < y) (hyx : y ≤ x) (hx : x < 1) (i j : Fin 3) :
    0 < transitionObstructionTransfer x y i j := by
  fin_cases i <;> fin_cases j <;> simp [transitionObstructionTransfer] <;> linarith

theorem transitionObstructionTransfer_row_sum (x y : ℝ) (i : Fin 3) :
    ∑ j, transitionObstructionTransfer x y i j = 1 := by
  fin_cases i <;> simp [transitionObstructionTransfer, Fin.sum_univ_three] <;> ring

theorem transitionObstructionTransfer_modes (x y : ℝ) :
    (transitionObstructionTransfer x y).mulVec ![1, 1, 1] = ![1, 1, 1] ∧
    (transitionObstructionTransfer x y).mulVec ![1, 1, -2] = x • ![1, 1, -2] ∧
    (transitionObstructionTransfer x y).mulVec ![1, -1, 0] = y • ![1, -1, 0] := by
  constructor
  · ext i
    fin_cases i <;>
      simp [transitionObstructionTransfer, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · constructor <;> ext i <;> fin_cases i <;>
      simp [transitionObstructionTransfer, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Spectral-basis mark exchanging the two excited modes. -/
def transitionObstructionMark : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0

def transitionObstructionEnergy (R ω : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then 0 else if i = 1 then R⁻¹ else R⁻¹ + ω

theorem transitionObstructionTransfer_at_cutoff_pos
    {a R ω : ℝ} (ha : 0 < a) (hR : 0 < R) (hω : 0 < ω) (i j : Fin 3) :
    0 < transitionObstructionTransfer (Real.exp (-(a * R⁻¹)))
      (Real.exp (-(a * (R⁻¹ + ω)))) i j := by
  apply transitionObstructionTransfer_pos (Real.exp_pos _)
  · apply Real.exp_le_exp.mpr
    nlinarith only [mul_pos ha hω]
  · exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ha (inv_pos.mpr hR)))

/-- The contribution from the incoming vacuum is zero in every band. -/
theorem transitionObstruction_vacuum_band_eq_zero (R ω : ℝ) (I : Set ℝ)
    [DecidablePred (· ∈ I)] :
    (∑ j : Fin 3, if transitionObstructionEnergy R ω j ∈ I then
      (transitionObstructionMark j 0)^2 else 0) = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj : transitionObstructionMark j 0 = 0 := by
    fin_cases j <;> rfl
  simp [hj]

/-- Exact finite energy-basis trace with exterior, shift, and full-period
step counts `n`, `m`, and `p` respectively. -/
def transitionObstructionCutoffGram (a R ω : ℝ) (n m p : ℕ) : ℝ :=
  let transferValue (i : Fin 3) := Real.exp (-(a * transitionObstructionEnergy R ω i))
  (∑ i : Fin 3, ∑ j : Fin 3, transferValue i ^ n * transferValue j ^ m *
    (transitionObstructionMark j i)^2) / (∑ i : Fin 3, transferValue i ^ p)

def transitionObstructionGram (R d ω u : ℝ) : ℝ :=
  (Real.exp (-1) * (Real.exp (-(u*ω)) + Real.exp (-((R-u)*ω)))) /
    (1 + Real.exp (-((R+2*d)*R⁻¹)) + Real.exp (-((R+2*d)*(R⁻¹+ω))))

/-- Integral step counts give an exact mesh-independent trace at each period. -/
theorem transitionObstructionCutoffGram_eq
    {a R d ω u : ℝ} (hR : 0 < R) {n m p : ℕ}
    (hn : a*n = R-u) (hm : a*m = u) (hp : a*p = R+2*d) :
    transitionObstructionCutoffGram a R ω n m p = transitionObstructionGram R d ω u := by
  have hpow (k : ℕ) (t : ℝ) (hk : a*k = t) (i : Fin 3) :
      Real.exp (-(a * transitionObstructionEnergy R ω i)) ^ k =
        Real.exp (-(t * transitionObstructionEnergy R ω i)) := by
    rw [← Real.exp_nat_mul, ← hk]
    congr 1
    ring
  unfold transitionObstructionCutoffGram transitionObstructionGram
  simp_rw [hpow n _ hn, hpow m _ hm, hpow p _ hp]
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  norm_num [Fin.sum_univ_three, transitionObstructionEnergy, transitionObstructionMark,
    h02, h02.symm, h12, h12.symm]
  congr 1
  rw [← Real.exp_add, ← Real.exp_add]
  have hr : R * R⁻¹ = 1 := mul_inv_cancel₀ hR.ne'
  have heq₁ : -((R-u)*R⁻¹) + -(u*(R⁻¹+ω)) = -1 + -(u*ω) := by
    nlinarith only [hr]
  have heq₂ : -((R-u)*(R⁻¹+ω)) + -(u*R⁻¹) = -1 + -((R-u)*ω) := by
    nlinarith only [hr]
  rw [heq₁, heq₂, Real.exp_add, Real.exp_add, mul_add]

/-- The outer period limit of the same three-state reflected Gram. -/
theorem transitionObstructionGram_tendsto (d u : ℝ) {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun R : ℝ => transitionObstructionGram R d ω u) atTop
      (nhds (Real.exp (-(u*ω)) / (Real.exp 1 + 1))) := by
  have hRinv : Tendsto (fun R : ℝ => R⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have hz₁ : Tendsto (fun R : ℝ => -((R+2*d)*R⁻¹)) atTop (nhds (-1)) := by
    have h := (tendsto_const_nhds (x := (-1 : ℝ))).sub (hRinv.const_mul (2*d))
    have hg : ∀ᶠ R : ℝ in atTop, -1 - (2*d)*R⁻¹ = -((R+2*d)*R⁻¹) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      nlinarith only [show R * R⁻¹ = 1 from mul_inv_cancel₀ hR.ne']
    simpa using h.congr' hg
  have ha (q : ℝ) : Tendsto (fun R : ℝ => -((R+q)*ω)) atTop atBot := by
    have h := tendsto_atBot_add_const_right _ (-q*ω)
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hω))
    convert h using 1
    funext R
    simp only [id_eq]
    ring
  have hden : Tendsto (fun R : ℝ => 1 + Real.exp (-((R+2*d)*R⁻¹)) +
      Real.exp (-((R+2*d)*(R⁻¹+ω)))) atTop (nhds (1 + Real.exp (-1))) := by
    have hfirst := Real.continuous_exp.continuousAt.tendsto.comp hz₁
    have hsecond := Real.tendsto_exp_atBot.comp (ha (2*d))
    have hprod : Tendsto (fun R : ℝ =>
        Real.exp (-((R+2*d)*(R⁻¹+ω)))) atTop (nhds (Real.exp (-1) * 0)) := by
      apply (hfirst.mul hsecond).congr
      intro R
      change Real.exp (-((R+2*d)*R⁻¹)) * Real.exp (-((R+2*d)*ω)) = _
      rw [← Real.exp_add]
      congr 1
      ring
    simpa [Function.comp_def] using ((tendsto_const_nhds (x := (1 : ℝ))).add hfirst).add hprod
  have hnum : Tendsto (fun R : ℝ =>
      Real.exp (-1) * (Real.exp (-(u*ω)) + Real.exp (-((R-u)*ω)))) atTop
      (nhds (Real.exp (-1) * Real.exp (-(u*ω)))) := by
    have h : Tendsto (fun R : ℝ => Real.exp (-((R-u)*ω))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (ha (-u))
    simpa [Function.comp_def] using
      ((tendsto_const_nhds (x := Real.exp (-(u*ω)))).add h).const_mul (Real.exp (-1))
  have hs : Real.exp (-1) * Real.exp (-(u*ω)) / (1 + Real.exp (-1)) =
      Real.exp (-(u*ω)) / (Real.exp 1 + 1) := by
    have hmul : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    nlinarith only [congrArg (fun x => x * Real.exp (-(u*ω))) hmul]
  rw [← hs]
  exact hnum.div hden (by positivity)

/-- The countermodel at exterior duration `k+1` and reciprocal-integer mesh.
Every period is evaluated along the full mesh sequence. -/
def transitionObstructionNativeGram (d u k N : ℕ) (ω : ℝ) : ℝ :=
  transitionObstructionCutoffGram ((↑(N+1) : ℝ)⁻¹) (↑(k+1)) ω
    ((k+1-u)*(N+1)) (u*(N+1)) ((k+1+2*d)*(N+1))

/-- The obstruction preserves the mesh-first, period-second order of limits. -/
theorem transitionObstruction_native_order (d u : ℕ) {ω : ℝ} (hω : 0 < ω) :
    (∀ᶠ k : ℕ in atTop, Tendsto (fun N : ℕ => transitionObstructionNativeGram d u k N ω)
      atTop (nhds (transitionObstructionGram (↑(k+1)) d ω u))) ∧
    Tendsto (fun k : ℕ => transitionObstructionGram (↑(k+1)) d ω u)
      atTop (nhds (Real.exp (-(u*ω)) / (Real.exp 1 + 1))) := by
  constructor
  · filter_upwards [eventually_ge_atTop u] with k hk
    have hku : u ≤ k+1 := hk.trans (Nat.le_succ k)
    apply tendsto_const_nhds.congr
    intro N
    symm
    unfold transitionObstructionNativeGram
    have hs (j : ℕ) : ((↑(N+1) : ℝ)⁻¹) * (↑(j*(N+1)) : ℝ) = j := by
      push_cast
      field_simp
    apply transitionObstructionCutoffGram_eq (by positivity)
    · rw [hs, Nat.cast_sub hku]
    · exact hs _
    · push_cast
      convert hs (k+1+2*d) using 1 <;> push_cast <;> ring
  · exact (transitionObstructionGram_tendsto d u hω).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

end SignedEnergyFiniteObstruction

/-- The localizer applied to the actual canonical transfer measure. A measurable window may
contain the preimage of the open localizer interval on the unit spectral interval. -/
theorem canonical_localizing_window {S : SpatialSlice} {β : ℝ}
    (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (t : ℕ) {r u B : ℝ}
    (hru : r ≤ u) (p : Polynomial ℝ)
    (hp : ∀ y ∈ Set.Icc (0 : ℝ) 1, |p.eval y| ≤ B)
    (W : Set ℝ) (hW : MeasurableSet W)
    (hsubset : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ t ∈ Set.Ioo r u → x ∈ W) :
    timeMomentPairing (canonCorr E f) t (intervalLocalizer r u p) ≤
      ((u - r)^2 * B^2 / 4) * (canonSpec hβ E f W).toReal := by
  rw [canonTimeMomentPairing_eq_integral hβ E f]
  apply window_mass_bound _ _ ((intervalLocalizer r u p).continuous.comp (continuous_pow _))
    W hW (by positivity)
  intro x hx
  have hxt : x ^ t ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hx.1 _, pow_le_one₀ hx.1 hx.2⟩
  apply (intervalLocalizer_le_indicator hru p (hp _ hxt)).trans
  by_cases hy : x ^ t ∈ Set.Ioo r u
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hsubset x hx hy)]
  · rw [Set.indicator_of_notMem hy]
    exact Set.indicator_nonneg (fun _ _ => by positivity) x


/-- Sum of the absolute values of the coefficients, a computable unit-interval envelope. -/
def coefficientAbsSum (p : Polynomial ℝ) : ℝ :=
  ∑ k ∈ p.support, |p.coeff k|

theorem abs_eval_le_coefficientAbsSum (p : Polynomial ℝ) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : |p.eval y| ≤ coefficientAbsSum p := by
  rw [Polynomial.eval_eq_sum]
  change |∑ k ∈ p.support, p.coeff k * y ^ k| ≤ _
  calc
    _ ≤ ∑ k ∈ p.support, |p.coeff k * y ^ k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ coefficientAbsSum p := by
      unfold coefficientAbsSum
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul, abs_of_nonneg (pow_nonneg hy.1 _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hy.1 hy.2)

/-- Uniform absolute errors in the sampled moments cost the coefficient one-norm of the
localizer. A positive certified margin survives interval-rounded input. -/
theorem abs_timeMomentPairing_sub_le (G G' : ℕ → ℝ) (t : ℕ) (q : Polynomial ℝ)
    {ε : ℝ} (hε : ∀ k ∈ q.support, |G (t * k) - G' (t * k)| ≤ ε) :
    |timeMomentPairing G t q - timeMomentPairing G' t q| ≤ coefficientAbsSum q * ε := by
  unfold timeMomentPairing coefficientAbsSum
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hε k hk) (abs_nonneg _)

/-- A physical-time localizer with fixed interval endpoints in the sampled variable.
The upper transfer endpoint is below one when the lower energy endpoint is positive,
so any vacuum atom is excluded without a simplicity premise. -/
theorem canonical_localizing_physical_window {S : SpatialSlice} {β : ℝ}
    (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (p : Polynomial ℝ)
    {a a₀ T m R : ℝ} (ha : 0 < a) (haa₀ : a ≤ a₀) (hT : 0 < T)
    (hm : 0 < m) (hR : 0 ≤ R) (hsep : m * (T + a₀) < R * T) :
    let r := Real.exp (-(R * T))
    let u := Real.exp (-(m * (T + a₀)))
    timeMomentPairing (canonCorr E f) ⌈T / a⌉₊ (intervalLocalizer r u p) ≤
      ((u - r)^2 * (coefficientAbsSum p)^2 / 4) *
        (canonSpec hβ E f (Set.Ioo (Real.exp (-(a * R))) (Real.exp (-(a * m))))).toReal := by
  dsimp only
  let t := ⌈T / a⌉₊
  let r := Real.exp (-(R * T))
  let u := Real.exp (-(m * (T + a₀)))
  have htu : (t : ℝ) * a ≤ T + a₀ := by
    have hh : (t : ℝ) < T / a + 1 := Nat.ceil_lt_add_one (by positivity)
    have h := (lt_div_iff₀ ha).mp
      (show (t : ℝ) < (T + a) / a by rwa [add_div, div_self ha.ne'])
    linarith
  have hupper : u ≤ Real.exp (-(a * m)) ^ t := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_left htu hm.le]
  have hlower : Real.exp (-(a * R)) ^ t ≤ r := exp_pow_ceil_le ha hR
  have hru : r ≤ u := Real.exp_le_exp.mpr (by linarith)
  apply canonical_localizing_window hβ E f t hru p
    (fun y hy => abs_eval_le_coefficientAbsSum p hy) _ measurableSet_Ioo
  intro x hx hsample
  constructor
  · by_contra! h
    have hpow : x ^ t ≤ Real.exp (-(a * R)) ^ t := pow_le_pow_left₀ hx.1 h _
    exact (not_lt_of_ge (hpow.trans hlower)) hsample.1
  · by_contra! h
    have hpow : Real.exp (-(a * m)) ^ t ≤ x ^ t :=
      pow_le_pow_left₀ (Real.exp_pos _).le h _
    exact (not_lt_of_ge (hupper.trans hpow)) hsample.2

/-- Physical-energy certificate with all of its data taken from one actual stationary
Wilson slab of adequate length. The minimum only defines unused samples past the slab. -/
theorem stationary_slab_localizing_physical_window {L : ℕ} [NeZero L] {β : ℝ}
    (hβ : 0 ≤ β) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) (p : Polynomial ℝ)
    {a a₀ T m R : ℝ} (ha : 0 < a) (haa₀ : a ≤ a₀) (hT : 0 < T)
    (hm : 0 < m) (hR : 0 ≤ R) (hsep : m * (T + a₀) < R * T) (N : ℕ)
    (hN : ⌈T / a⌉₊ *
      (intervalLocalizer (Real.exp (-(R * T))) (Real.exp (-(m * (T + a₀)))) p).natDegree ≤ N) :
    let r := Real.exp (-(R * T))
    let u := Real.exp (-(m * (T + a₀)))
    let G (k : ℕ) :=
      ∫ path, f (path 0) * f (path ⟨min k N, Nat.lt_succ_of_le (min_le_right _ _)⟩)
        ∂slabPathMeasure E N
    timeMomentPairing G ⌈T / a⌉₊ (intervalLocalizer r u p) ≤
      ((u - r)^2 * (coefficientAbsSum p)^2 / 4) *
        (canonSpec hβ E (E.ψ0 * f)
          (Set.Ioo (Real.exp (-(a * R))) (Real.exp (-(a * m))))).toReal := by
  dsimp only
  convert canonical_localizing_physical_window hβ E (E.ψ0 * f) p ha haa₀ hT hm hR hsep using 1
  unfold timeMomentPairing
  refine Finset.sum_congr rfl fun j hj => congrArg (_ * ·) ?_
  have hjN := (Nat.mul_le_mul_left ⌈T / a⌉₊ (Polynomial.le_natDegree_of_mem_supp j hj)).trans hN
  simpa only [min_eq_left hjN] using
    (canonCorr_groundState_eq_slab E f N ⟨⌈T / a⌉₊ * j, Nat.lt_succ_of_le hjN⟩).symm

/-- A positive first difference, after a specified margin for the endpoint tails, is enough
for interior spectral weight. This specialization uses just the first three stride moments. -/
theorem canonical_firstDifference_window {S : SpatialSlice} {β : ℝ}
    (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (t : ℕ)
    {δ : ℝ} (hδ : δ ≤ 1 / 2) (W : Set ℝ) (hW : MeasurableSet W)
    (hsubset : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ t ∈ Set.Ioo δ (1 - δ) → x ∈ W) :
    canonCorr E f t - canonCorr E f (2 * t) -
        δ * (1 - δ) * canonCorr E f 0 ≤
      ((1 - 2 * δ)^2 / 4) * (canonSpec hβ E f W).toReal := by
  have hw := canonical_localizing_window hβ E f t (show δ ≤ 1 - δ by linarith)
    (B := 1) (1 : Polynomial ℝ) (fun _ _ => by simp) W hW hsubset
  rw [canonTimeMomentPairing_eq_integral hβ E f] at hw
  rw [canonCorr_eq_moment hβ E f t, canonCorr_eq_moment hβ E f (2 * t),
    canonCorr_eq_moment hβ E f 0]
  have hInt (j : ℕ) : IntegrableOn (fun x : ℝ => x ^ j) (Set.Icc 0 1)
      (canonSpec hβ E f) :=
    (continuous_pow _).continuousOn.integrableOn_compact isCompact_Icc
  have hsub : IntegrableOn (fun x : ℝ => x ^ t - x ^ (2 * t)) (Set.Icc 0 1)
      (canonSpec hβ E f) := (hInt t).sub (hInt (2 * t))
  have hconst : IntegrableOn (fun x : ℝ => δ * (1 - δ) * x ^ 0) (Set.Icc 0 1)
      (canonSpec hβ E f) := (hInt 0).const_mul _
  rw [← integral_const_mul, ← integral_sub (hInt t) (hInt (2 * t)),
    ← integral_sub hsub hconst]
  calc
    _ = ∫ x in Set.Icc (0 : ℝ) 1, (intervalLocalizer δ (1 - δ) 1).eval (x ^ t)
        ∂(canonSpec hβ E f) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [eval_intervalLocalizer, eval_one, pow_zero, two_mul, pow_add]
        ring
    _ ≤ _ := by
      convert hw using 1
      ring

/-- At zero Wilson coupling a centered observable has no spectral mass at any nonzero
transfer eigenvalue. This calibrates the finite-energy window against pure Haar refresh. -/
theorem zero_coupling_centered_no_finite_energy {S : SpatialSlice}
    (E : PrincipalEigenpair S 0) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : MathIR.YM.SU2PinnedSliceHGRRelay.l2Mean (groundStateMeasure E) f = 0) :
    canonSpec le_rfl E (E.ψ0 * f) (Set.Ioc 0 1) = 0 := by
  have hnorm := (MathIR.YM.SU2WindingPolyakovTerminalDiagnostic.doobMarkovOp_iter_l2Norm_le
    le_rfl E f hf 1).2
  simp only [kernelCMin, kernelCMax, neg_zero, zero_mul, Real.exp_zero, div_self one_ne_zero,
    one_pow, sub_self, pow_one, zero_mul] at hnorm
  have hnorm0 : l2Norm (groundStateMeasure E) ((doobMarkovOp E)^[1] f) = 0 :=
    le_antisymm hnorm (l2Norm_nonneg _ _)
  have habs := abs_l2Inner_le (groundStateMeasure E) f ((doobMarkovOp E)^[1] f)
  rw [hnorm0, mul_zero] at habs
  have hzero : canonCorr E (E.ψ0 * f) 1 = 0 := by
    rw [canonCorr_groundState_eq_doob, ← abs_eq_zero]
    exact le_antisymm habs (abs_nonneg _)
  rw [canonCorr_eq_moment le_rfl E (E.ψ0 * f) 1] at hzero
  simp only [pow_one] at hzero
  let ν := (canonSpec le_rfl E (E.ψ0 * f)).restrict (Set.Icc 0 1)
  have hae : ∀ᵐ x ∂ν, x = (0 : ℝ) := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ ?_).mp hzero
    · filter_upwards [ae_restrict_mem (μ := canonSpec le_rfl E (E.ψ0 * f))
        (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc] with x hx
      exact hx.1
    · exact continuous_id.continuousOn.integrableOn_compact isCompact_Icc
  have hset : ν (Set.Ioc 0 1) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hae)
    intro x hx hx0
    exact hx.1.ne' hx0
  have hsubset : Set.Ioc (0 : ℝ) 1 ⊆ Set.Icc 0 1 := fun _ h => ⟨h.1.le, h.2⟩
  simpa only [ν, Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr hsubset]
    using hset

private theorem rankOne_exponential_term_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (K : BoundedMeasurableKernel Ω)
    (hK : IsReflectionPositive μ K) (A F : BoundedMeasurableObs Ω)
    {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    (c ^ n / (n.factorial : ℝ)) *
      osKernelPairing μ K (F * A.pow n) (F * A.pow n) ≤
    osKernelPairing μ (fun x y => K x y * Real.exp (c * A x * A y)) F F := by
  rw [osKernelPairing_mul_exp_rankOne]
  let term : ℕ → ℝ := fun k =>
    (c ^ k / (k.factorial : ℝ)) * osKernelPairing μ K (F * A.pow k) (F * A.pow k)
  change term n ≤ ∑' k, term k
  have hterm : ∀ k, 0 ≤ term k := fun k =>
    mul_nonneg (div_nonneg (pow_nonneg hc _) (Nat.cast_nonneg _)) (hK (F * A.pow k))
  obtain ⟨M, hM, hF⟩ := F.nonneg_bound
  obtain ⟨D, hD, hA⟩ := A.nonneg_bound
  obtain ⟨C, hC, hKabs⟩ := K.nonneg_bound
  let N := (μ Set.univ).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hpair (k : ℕ) : |osKernelPairing μ K (F * A.pow k) (F * A.pow k)| ≤
      M^2 * C * (D^2)^k * N^2 := by
    have hG (x : Ω) : |(F * A.pow k) x| ≤ M * D^k := by
      change |F x * (A x)^k| ≤ _
      rw [abs_mul, abs_pow]
      exact mul_le_mul (hF x) (pow_le_pow_left₀ (abs_nonneg _) (hA x) _)
        (pow_nonneg (abs_nonneg _) _) hM
    have hterm (x y : Ω) : ‖(F * A.pow k) x * (F * A.pow k) y * K x y‖ ≤
        M^2 * C * (D^2)^k := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc
        _ ≤ (M * D^k) * (M * D^k) * C :=
          mul_le_mul (mul_le_mul (hG x) (hG y) (abs_nonneg _) (by positivity))
            (hKabs x y) (abs_nonneg _) (by positivity)
        _ = _ := by rw [← pow_mul, Nat.mul_comm 2 k, pow_mul]; ring
    unfold osKernelPairing
    rw [← Real.norm_eq_abs]
    have hb (x : Ω) := norm_integral_le_of_norm_le_const (μ := μ)
      (Filter.Eventually.of_forall (hterm x))
    have ho := norm_integral_le_of_norm_le_const (μ := μ)
      (Filter.Eventually.of_forall hb)
    dsimp only [N]
    exact ho.trans (by ring_nf; rfl)
  have hs : Summable term := by
    have hg := (Real.summable_pow_div_factorial (c * D^2)).mul_left (M^2*C*N^2)
    refine hg.of_norm_bounded fun k => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hterm k)]
    unfold term
    calc
      _ ≤ (c^k / (k.factorial : ℝ)) * (M^2*C*(D^2)^k*N^2) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hpair k))
          (div_nonneg (pow_nonneg hc _) (Nat.cast_nonneg _))
      _ = _ := by rw [mul_pow]; ring
  exact hs.le_tsum n (fun k _ => hterm k)

private theorem crossCoupling_feature_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∀ {m : ℕ} (c : Fin m → ℝ) (_hc : ∀ i, 0 ≤ c i)
      (A : Fin m → BoundedMeasurableObs Ω) (F : BoundedMeasurableObs Ω)
      (d : Fin m → ℕ),
      (∏ i, c i ^ d i / ((d i).factorial : ℝ)) *
          (∫ x, F x * (∏ i, A i x ^ d i) ∂μ) ^ 2 ≤
        osKernelPairing μ (crossCouplingKernel c A) F F
  | 0, c, _, A, F, d => by
    have hK : (crossCouplingKernel c A : Ω → Ω → ℝ) = fun x y => 1 * 1 := by
      funext x y
      simp [crossCouplingKernel]
    rw [hK, osKernelPairing_rankOne]
    simp
  | m + 1, c, hc, A, F, d => by
    let c' : Fin m → ℝ := fun i => c i.castSucc
    let A' : Fin m → BoundedMeasurableObs Ω := fun i => A i.castSucc
    let d' : Fin m → ℕ := fun i => d i.castSucc
    let C := crossCouplingKernel c' A'
    let k := Fin.last m
    have heq : (crossCouplingKernel c A : Ω → Ω → ℝ) =
        fun x y => C x y * Real.exp (c k * A k x * A k y) := by
      funext x y
      simp only [C, c', A', k, crossCouplingKernel]
      rw [Fin.sum_univ_castSucc, Real.exp_add]
    have hrec := crossCoupling_feature_le μ c' (fun i => hc i.castSucc)
      A' (F * (A k).pow (d k)) d'
    have hcoef : 0 ≤ c k ^ d k / ((d k).factorial : ℝ) :=
      div_nonneg (pow_nonneg (hc k) _) (Nat.cast_nonneg _)
    have hK : IsReflectionPositive μ C := isReflectionPositive_crossCoupling μ c'
      (fun i => hc i.castSucc) A'
    have hprod : (∏ x : Fin (m+1), c x ^ d x / ((d x).factorial : ℝ)) =
        (∏ x : Fin m, c' x ^ d' x / ((d' x).factorial : ℝ)) * (c k^d k / ((d k).factorial : ℝ)) := by
      rw [Fin.prod_univ_castSucc]
    have hint : (∫ x, F x * (∏ i, A i x ^ d i) ∂μ) =
        ∫ x, (F * (A k).pow (d k)) x * (∏ i, A' i x ^ d' i) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change F x * (∏ i, A i x ^ d i) =
          (F x * A k x ^ d k) * (∏ i : Fin m, A' i x ^ d' i)
        rw [Fin.prod_univ_castSucc]
        simp only [A', d', k]
        ring
    rw [heq, hprod, hint, mul_comm (∏ i : Fin m, _), mul_assoc]
    exact (mul_le_mul_of_nonneg_left hrec hcoef).trans
      (rankOne_exponential_term_le μ C hK (A k) F (hc k) (d k))

/-- Every spatial coordinate monomial gives a lower bound on the first normalized
Wilson time moment, from a single nonnegative summand of the temporal exponential. -/
theorem canonical_first_moment_ge_spatial_feature {S : SpatialSlice} {β : ℝ}
    (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (g : BoundedMeasurableObs (SpatialConfig S))
    (d : Fin (Fintype.card (S.Edge × Fin 4)) → ℕ) :
    let A := fun i => linkCoordObs S ((coordEquiv S).symm i)
    let F := g * (-(negHalfSpatialObs S β)).exp
    E.r0⁻¹ * ((∏ i, β ^ d i / ((d i).factorial : ℝ)) *
      (∫ x, F x * (∏ i, A i x ^ d i) ∂sliceHaar S)^2) ≤ canonCorr E g 1 := by
  let A := fun i => linkCoordObs S ((coordEquiv S).symm i)
  let V := -(negHalfSpatialObs S β)
  let F := g * V.exp
  let C := crossCouplingKernel (fun _ => β) A
  have hk : (wilsonTransferKernelBM S β : SpatialConfig S → SpatialConfig S → ℝ) =
      fun x y => V.exp x * V.exp y * C x y := by
    funext x y
    change wilsonTransferKernel S β x y = _
    rw [wilsonTransferKernel_eq_boltzmann]
    simp only [boltzmannKernel, C, crossCouplingKernel, V, BoundedMeasurableObs.coe_exp,
      BoundedMeasurableObs.coe_neg, ← Real.exp_add]
    rfl
  have hcorr : canonCorr E g 1 = E.r0⁻¹ * osKernelPairing (sliceHaar S) C F F := by
    rw [canonCorr, pow_one]
    change l2Inner (sliceHaar S) g (E.r0⁻¹ • (transferOp S β g)) = _
    rw [l2Inner_smul_right, transferOp, l2Inner_kernelOp_eq_osKernelPairing,
      hk, osKernelPairing_diagDress]
    rfl
  dsimp only
  rw [hcorr]
  exact mul_le_mul_of_nonneg_left
    (crossCoupling_feature_le (sliceHaar S) (fun _ => β) (fun _ => hβ) A F d)
    (inv_nonneg.mpr E.r0_pos.le)

/-- A centered observable has no canonical spectral mass above the finite-volume
Doeblin contraction rate. -/
theorem canonical_centered_null_above_doeblin {S : SpatialSlice} {β : ℝ}
    (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : MathIR.YM.SU2PinnedSliceHGRRelay.l2Mean (groundStateMeasure E) f = 0) :
    canonSpec hβ E (E.ψ0 * f) (Set.Ioc (1 - (kernelCMin S β / kernelCMax S β)^2) 1) = 0 := by
  let ρ := 1 - (kernelCMin S β / kernelCMax S β)^2
  let ν := canonSpec hβ E (E.ψ0 * f)
  let V := l2Norm (groundStateMeasure E) f
  have hρ : 0 ≤ ρ := by
    have hk : kernelCMin S β ≤ kernelCMax S β := by
      unfold kernelCMin kernelCMax
      apply Real.exp_le_exp.mpr
      have h : 0 ≤ β * ((Fintype.card S.Plaq : ℝ) + (Fintype.card S.Edge : ℝ)) := by positivity
      linarith
    have hrate : kernelCMin S β / kernelCMax S β ≤ 1 :=
      (div_le_one (kernelCMax_pos S β)).mpr hk
    have hrate0 : 0 ≤ kernelCMin S β / kernelCMax S β :=
      div_nonneg (kernelCMin_pos S β).le (kernelCMax_pos S β).le
    dsimp only [ρ]
    nlinarith
  have hmoment (n : ℕ) : (∫ x in Set.Icc (0 : ℝ) 1, x ^ n ∂ν) ≤ V^2 * ρ^n := by
    rw [← canonCorr_eq_moment hβ E (E.ψ0 * f), canonCorr_groundState_eq_doob]
    let P := doobMarkovOp E
    calc
      _ ≤ |l2Inner (groundStateMeasure E) f (P^[n] f)| := le_abs_self _
      _ ≤ V * l2Norm (groundStateMeasure E) (P^[n] f) := abs_l2Inner_le _ _ _
      _ ≤ V * (ρ^n * V) :=
        mul_le_mul_of_nonneg_left (doobMarkovOp_iter_l2Norm_le hβ E f hf n).2 (l2Norm_nonneg _ _)
      _ = _ := by ring
  exact spectralMeasure_null_above_of_moment_decay ν hρ (sq_nonneg _) hmoment

/-- Centering in the stationary Wilson law excludes the vacuum transfer atom. -/
theorem canonSpec_centered_one_eq_zero {S : SpatialSlice} {β : ℝ}
    (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : MathIR.YM.SU2PinnedSliceHGRRelay.l2Mean (groundStateMeasure E) f = 0) :
    canonSpec hβ E (E.ψ0 * f) {1} = 0 := by
  refine measure_mono_null ?_ (canonical_centered_null_above_doeblin hβ E f hf)
  intro x hx
  rw [Set.mem_singleton_iff.mp hx]
  exact ⟨sub_lt_self _ (doobMarkovOp_finite_volume_doeblin_gap hβ E).1, le_rfl⟩

/-- Centered Doeblin support bounds the later moment at every integer stride. -/
private theorem canonical_centered_timeDifference_ge_doeblin {S : SpatialSlice} {β : ℝ}
    (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : MathIR.YM.SU2PinnedSliceHGRRelay.l2Mean (groundStateMeasure E) f = 0) (t : ℕ) :
    let ρ := 1 - (kernelCMin S β / kernelCMax S β)^2
    (1 - ρ^t) * canonCorr E (E.ψ0 * f) t ≤
      canonCorr E (E.ψ0 * f) t - canonCorr E (E.ψ0 * f) (2*t) := by
  let ρ := 1 - (kernelCMin S β / kernelCMax S β)^2
  let ν := canonSpec hβ E (E.ψ0 * f)
  have hnull : ν (Set.Ioc ρ 1) = 0 := canonical_centered_null_above_doeblin hβ E f hf
  have hae : ∀ᵐ x ∂ν.restrict (Set.Icc (0 : ℝ) 1), x ≤ ρ := by
    rw [ae_iff]
    have hm : MeasurableSet {x : ℝ | ¬ x ≤ ρ} := by
      simp only [not_le]
      exact measurableSet_Ioi
    rw [Measure.restrict_apply hm]
    refine measure_mono_null ?_ hnull
    intro x hx
    exact ⟨lt_of_not_ge hx.1, hx.2.2⟩
  have hi (n : ℕ) : IntegrableOn (fun x : ℝ => x ^ n) (Set.Icc 0 1) ν :=
    (continuous_pow _).continuousOn.integrableOn_compact isCompact_Icc
  have h : (∫ x in Set.Icc (0 : ℝ) 1, x ^ (2*t) ∂ν) ≤
      ∫ x in Set.Icc (0 : ℝ) 1, ρ^t * x^t ∂ν := by
    apply integral_mono_ae (hi _) ((hi t).const_mul _)
    filter_upwards [hae, ae_restrict_mem (μ := ν) (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc]
      with x hx hI
    rw [two_mul, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hI.1 hx t) (pow_nonneg hI.1 _)
  rw [integral_const_mul, ← canonCorr_eq_moment hβ E (E.ψ0 * f),
    ← canonCorr_eq_moment hβ E (E.ψ0 * f)] at h
  change (1 - ρ^t) * canonCorr E (E.ψ0 * f) t ≤ _
  linarith only [h]

/-- Finite-volume Doeblin control on the very same centered slice vector provides a
quantitative lower bound on the first time difference, from a first-moment lower bound. -/
theorem canonical_centered_firstDifference_ge_doeblin {S : SpatialSlice} {β : ℝ}
    (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : MathIR.YM.SU2PinnedSliceHGRRelay.l2Mean (groundStateMeasure E) f = 0) :
    (kernelCMin S β / kernelCMax S β)^2 * canonCorr E (E.ψ0 * f) 1 ≤
      canonCorr E (E.ψ0 * f) 1 - canonCorr E (E.ψ0 * f) 2 := by
  simpa only [pow_one, Nat.mul_one, sub_sub_cancel] using
    canonical_centered_timeDifference_ge_doeblin hβ E f hf 1

/-- A single nonzero spatial feature moment supplies a strictly positive finite-volume
dissipation witness when the coupling is positive. -/
theorem canonical_centered_firstDifference_pos_of_feature {S : SpatialSlice} {β : ℝ}
    (hβ : 0 < β) (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : MathIR.YM.SU2PinnedSliceHGRRelay.l2Mean (groundStateMeasure E) f = 0)
    (d : Fin (Fintype.card (S.Edge × Fin 4)) → ℕ)
    (hfeature :
      (∫ x, (E.ψ0 * f * (-(negHalfSpatialObs S β)).exp) x *
        (∏ i, linkCoordObs S ((coordEquiv S).symm i) x ^ d i) ∂sliceHaar S) ≠ 0) :
    0 < canonCorr E (E.ψ0 * f) 1 - canonCorr E (E.ψ0 * f) 2 := by
  have hcoef : 0 < ∏ i, β ^ d i / ((d i).factorial : ℝ) := by
    exact Finset.prod_pos fun i _ => div_pos (pow_pos hβ _) (by positivity)
  have hε : 0 < (kernelCMin S β / kernelCMax S β)^2 :=
    (doobMarkovOp_finite_volume_doeblin_gap hβ.le E).1
  have h1 := canonical_first_moment_ge_spatial_feature hβ.le E (E.ψ0 * f) d
  dsimp only at h1
  have hC₁ : 0 < canonCorr E (E.ψ0 * f) 1 :=
    (mul_pos (inv_pos.mpr E.r0_pos) (mul_pos hcoef (sq_pos_of_ne_zero hfeature))).trans_le h1
  exact (mul_pos hε hC₁).trans_le (canonical_centered_firstDifference_ge_doeblin hβ.le E f hf)

section BarePlaquette

open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open ProbabilityTheory

/-- Unrescaled spatial plaquette defect in the canonical stationary Wilson slice. -/
def barePlaquetteDefect {S : SpatialSlice} (p : S.Plaq) :
    BoundedMeasurableObs (SpatialConfig S) where
  toFun U := 1 - halfReTr (plaqHolonomy S U p)
  measurable' := measurable_const.sub (continuous_halfReTr.comp (continuous_plaqHolonomy S p)).measurable
  bounded' := ⟨2, fun U => by
    have h := halfReTr_mem_Icc (plaqHolonomy S U p)
    exact abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩⟩

/-- The centered defect is the negative of the centered half-trace. -/
def centeredBarePlaquetteDefect {S : SpatialSlice} {β : ℝ}
    (E : PrincipalEigenpair S β) (p : S.Plaq) :
    BoundedMeasurableObs (SpatialConfig S) :=
  barePlaquetteDefect p -
    (∫ U, barePlaquetteDefect p U ∂groundStateMeasure E) •
      (1 : BoundedMeasurableObs (SpatialConfig S))

private theorem centeredBarePlaquetteDefect_smul_mean_zero
    {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β) (p : S.Plaq) (z : ℝ) :
    MathIR.YM.SU2PinnedSliceHGRRelay.l2Mean (groundStateMeasure E)
      (z • centeredBarePlaquetteDefect E p) = 0 := by
  let D := barePlaquetteDefect p
  let c := ∫ U, D U ∂groundStateMeasure E
  change (∫ U, z * (D U - c * 1) ∂groundStateMeasure E) = 0
  simp only [mul_one]
  rw [integral_const_mul, integral_sub (D.integrable _) (integrable_const c),
    integral_const, probReal_univ, one_smul]
  change z * (c - c) = 0
  rw [sub_self, mul_zero]

private theorem sq_le_two_mul_exp {x : ℝ} (hx : 0 ≤ x) : x^2 ≤ 2 * Real.exp x := by
  have h := (Real.summable_pow_div_factorial x).le_tsum 2
    (fun n _ => div_nonneg (pow_nonneg hx _) (Nat.cast_nonneg _))
  have hexp : Real.exp x = ∑' n : ℕ, x^n / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [← hexp] at h
  norm_num at h
  linarith

private theorem barePlaquetteDefect_sq_le {S : SpatialSlice} {β κ C : ℝ}
    (E : PrincipalEigenpair S β) (p : S.Plaq) (hβ : 0 < β) (hκ : 0 < κ)
    (hmark : ∫ U, Real.exp (κ * β * barePlaquetteDefect p U) ∂groundStateMeasure E ≤ C) :
    ∫ U, (barePlaquetteDefect p U)^2 ∂groundStateMeasure E ≤ 2 * C / (κ * β)^2 := by
  let D := barePlaquetteDefect p
  have hδ : 0 < (κ * β)^2 := by positivity
  have hint₁ := (D.pow 2).integrable (groundStateMeasure E)
  have hint₂ := (( (κ * β) • D).exp).integrable (groundStateMeasure E)
  have hp (U : SpatialConfig S) : (κ * β)^2 * (D U)^2 ≤ 2 * Real.exp (κ * β * D U) := by
    have hd : 0 ≤ D U := sub_nonneg.mpr (halfReTr_mem_Icc (plaqHolonomy S U p)).2
    rw [← mul_pow]
    exact sq_le_two_mul_exp (mul_nonneg (mul_pos hκ hβ).le hd)
  have hbound := integral_mono (hint₁.const_mul ((κ * β)^2)) (hint₂.const_mul 2) hp
  rw [integral_const_mul, integral_const_mul] at hbound
  apply (le_div_iff₀ hδ).mpr
  exact (mul_comm _ _).le.trans (hbound.trans (mul_le_mul_of_nonneg_left hmark (by norm_num)))

/-- The total canonical spectral mass equals the zeroth moment of the same slice vector. -/
theorem canonSpec_total_toReal {S : SpatialSlice} {β : ℝ}
    (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    (canonSpec hβ E f Set.univ).toReal = canonCorr E f 0 := by
  let ν := canonSpec hβ E f
  have hsupp : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 := discreteSpectralMeasure_compl_Icc_eq_zero _ _ _ _
  have hfull : ν Set.univ = ν (Set.Icc 0 1) := by
    have hle := measure_mono (μ := ν) (Set.subset_univ (Set.Icc (0 : ℝ) 1))
    have heq := measure_compl (μ := ν) measurableSet_Icc (measure_ne_top ν (Set.Icc (0 : ℝ) 1))
    rw [hsupp, eq_comm, tsub_eq_zero_iff_le] at heq
    exact le_antisymm heq hle
  rw [canonCorr_eq_moment hβ E f 0]
  change (ν Set.univ).toReal = _
  rw [hfull]
  simp only [pow_zero, setIntegral_const, smul_eq_mul, mul_one]
  rfl

/-- Every fixed polynomial time score is bounded by its coefficient one-norm times
the total spectral mass, independently of the time stride. -/
theorem canonical_timeMomentPairing_abs_le_mass {S : SpatialSlice} {β : ℝ}
    (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (t : ℕ) (q : Polynomial ℝ) :
    |timeMomentPairing (canonCorr E f) t q| ≤
      coefficientAbsSum q * (canonSpec hβ E f Set.univ).toReal := by
  let ν := canonSpec hβ E f
  rw [canonTimeMomentPairing_eq_integral hβ E f]
  have h := norm_integral_le_of_norm_le_const
    (μ := ν.restrict (Set.Icc (0 : ℝ) 1)) (f := fun x => q.eval (x ^ t))
    (C := coefficientAbsSum q) (by
      filter_upwards [ae_restrict_mem (μ := ν) (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc]
        with x hx
      rw [Real.norm_eq_abs]
      exact abs_eval_le_coefficientAbsSum q ⟨pow_nonneg hx.1 _, pow_le_one₀ hx.1 hx.2⟩)
  rw [Real.norm_eq_abs, Measure.real, Measure.restrict_apply_univ] at h
  exact h.trans <| mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Set.subset_univ _)))
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- The one-tag stationary Wilson exponential estimate bounds every physical
energy window and every polynomial time score for a centered bare mark. The
scale factor is explicit, so sublinear rescaling in the bare coupling still vanishes. -/
theorem stationary_barePlaquette_mass_and_score_le {S : SpatialSlice} {β κ C : ℝ}
    (E : PrincipalEigenpair S β) (p : S.Plaq)
    (hβ : 0 < β) (hκ : 0 < κ)
    (hmark : ∫ U, Real.exp (κ * β * barePlaquetteDefect p U) ∂groundStateMeasure E ≤ C)
    (z : ℝ) (W : Set ℝ) (t : ℕ) (q : Polynomial ℝ) :
    let f := E.ψ0 * (z • centeredBarePlaquetteDefect E p)
    let B := z^2 * (2 * C / (κ * β)^2)
    (canonSpec hβ.le E f W).toReal ≤ B ∧
      |timeMomentPairing (canonCorr E f) t q| ≤ coefficientAbsSum q * B := by
  let D := barePlaquetteDefect p
  let d := z • centeredBarePlaquetteDefect E p
  let ν := canonSpec hβ.le E (E.ψ0 * d)
  have h2 := barePlaquetteDefect_sq_le E p hβ hκ hmark
  have hvar : variance (↑D : SpatialConfig S → ℝ) (groundStateMeasure E) ≤ 2 * C / (κ * β)^2 :=
    (variance_le_expectation_sq D.measurable'.aestronglyMeasurable).trans h2
  have hm : (ν Set.univ).toReal ≤ z^2 * (2 * C / (κ * β)^2) := by
    rw [canonSpec_total_toReal hβ.le E (E.ψ0 * d), canonCorr_groundState_eq_doob,
      Function.iterate_zero_apply, l2Inner_self_eq_l2NormSq]
    change (∫ U, (d U)^2 ∂groundStateMeasure E) ≤ _
    have hpoint : (fun U => (d U)^2) = fun U =>
        z^2 * (D U - ∫ V, D V ∂groundStateMeasure E)^2 := by
      funext U
      change (z * (D U - (∫ V, D V ∂groundStateMeasure E) * 1))^2 = _
      rw [mul_one, mul_pow]
    have hvar_eq : variance (↑D : SpatialConfig S → ℝ) (groundStateMeasure E) =
        ∫ U, (D U - ∫ V, D V ∂groundStateMeasure E)^2 ∂groundStateMeasure E :=
      variance_eq_integral D.measurable'.aemeasurable
    rw [hpoint, integral_const_mul, ← hvar_eq]
    exact mul_le_mul_of_nonneg_left hvar (sq_nonneg _)
  refine ⟨?_, ?_⟩
  · exact (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Set.subset_univ _))).trans hm
  · exact (canonical_timeMomentPairing_abs_le_mass hβ.le E (E.ψ0 * d) t q).trans <|
      mul_le_mul_of_nonneg_left hm (Finset.sum_nonneg fun _ _ => abs_nonneg _)

open MathIR.YM.SU2ThreeSliceSingleLinkTilt
open MathIR.YM.SU2ThreeSlicePinnedDisintegration
open MathIR.YM.SU2ThreeSliceBadExteriorVariance (ThreeSliceConfig)
open MathIR.YM.SU2VolumeUniformLocalDoobEscape
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2ProductHaarWilsonAreaLaw
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.BridgeOneColorFactorization (plaqEdge)
open MathIR.YM.SU2WilsonLocalPlaqJumpMoment (updateEdge)

/-- The coordinates of the matrix and quaternion staple vectors differ by
swapping the two imaginary coordinates with indices one and three. -/
private theorem matrixTilt_centered_sq_ge (β : ℝ) (W : Fin 4 → ℝ)
    (A : SU2Mat) (c : ℝ) :
    1 / (4 * (|β| * tiltNorm W + 2)^2) ≤
      ∫ g, (halfReTr (g * A) - c)^2 ∂singleLinkTiltMeasure β W := by
  let w : Fin 4 → ℝ := ![W 0, W 3, W 2, W 1]
  have hnorm : vec4Norm w = tiltNorm W := by
    unfold vec4Norm tiltNorm sqNorm4
    congr 1
    simp [w, Fin.sum_univ_four]
    ring
  have hdot (g : SU2Mat) : SU2.inner4 (su2MatToSU2 g) w = quatDot W (su2ToS3 g).1 := by
    simp [SU2.inner4, su2MatToSU2, w, quatDot, su2ToS3]
    ring
  have hmeas : Measurable (fun u : SU2 => SU2.inner4 u w) :=
    (((SU2.measurable_a0.mul_const _).add (SU2.measurable_a1.mul_const _)).add
      (SU2.measurable_a2.mul_const _)).add (SU2.measurable_a3.mul_const _)
  have hexp : Measurable (fun u : SU2 => Real.exp (β * SU2.inner4 u w)) :=
    (hmeas.const_mul _).exp
  have hsquare : Measurable (fun u : SU2 =>
      (SU2.halfTr (SU2.mul u (su2MatToSU2 A)) - c)^2) :=
    ((SU2.measurable_halfTr.comp (measurable_mul_right _)).sub_const _).pow_const _
  have hproduct : Measurable (fun u : SU2 =>
      (SU2.halfTr (SU2.mul u (su2MatToSU2 A)) - c)^2 *
        Real.exp (β * SU2.inner4 u w)) := hsquare.mul hexp
  have hb := SU2WilsonAllCouplingPolynomialVariance.su2HaarOnSU2_staple_centered_sq_ge_inv_sq
    β w (su2MatToSU2 A) c
  rw [hnorm, su2HaarOnSU2,
    integral_map measurable_su2MatToSU2.aemeasurable hexp.aestronglyMeasurable,
    integral_map measurable_su2MatToSU2.aemeasurable hproduct.aestronglyMeasurable] at hb
  simp only [hdot, ← su2MatToSU2_mul, halfTr_su2MatToSU2] at hb
  rw [integral_singleLinkTiltMeasure, le_div_iff₀ (singleLinkTiltZ_pos β W)]
  simpa only [singleLinkTiltZ, mul_comm (Real.exp _) (_ ^ 2)] using hb

/-- The actual stationary Wilson plaquette has a polynomial variance floor.
The two neighbors of the updated link contribute two temporal staples to its
four spatial staples, and the principal eigenfunction cancels on this fiber. -/
theorem stationary_barePlaquette_centered_sq_ge {L : ℕ} [NeZero L] {β : ℝ}
    (hL : 2 ≤ L) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (p : (spatialTorus3D L).Plaq) (c : ℝ) :
    1 / (4 * (6 * |β| + 2)^2) ≤
      ∫ U, (barePlaquetteDefect p U - c)^2 ∂groundStateMeasure E := by
  let S := spatialTorus3D L
  let e := plaqEdge S p 0
  let D := barePlaquetteDefect p
  let F : BoundedMeasurableObs (SpatialConfig S) :=
    (D - c • (1 : BoundedMeasurableObs (SpatialConfig S))).pow 2
  let H : ThreeSliceConfig S → ℝ := fun X => F X.1.2
  let G : ThreeSliceConfig S → ℝ := fun X =>
    ∫ g : SU2Mat, H ((X.1.1, updateEdge X.1.2 e g), X.2)
      ∂singleLinkCondLaw β e X.1.1 X.2 X.1.2
  have hm : Measurable H := F.measurable'.comp (measurable_snd.comp measurable_fst)
  rcases F.nonneg_bound with ⟨M, hM, hF⟩
  have hG_int : Integrable G (threeSliceLaw E) := by
    have hGm : Measurable G := by
      have heq : G = fun X => ∫ Y, H Y ∂pinnedThreeSliceMeasure S β {e}
          (sliceExtProj S {e} X) := by
        funext X
        exact (integral_pinnedThreeSliceMeasure_singleton_eq hL β e X hm).symm
      rw [heq]
      exact (measurable_integral_pinnedThreeSliceMeasure S β {e} hm).comp
        (measurable_sliceExtProj S {e})
    refine Integrable.of_bound hGm.aestronglyMeasurable M (Filter.Eventually.of_forall fun X => ?_)
    have hb := norm_integral_le_of_norm_le_const
      (μ := singleLinkCondLaw β e X.1.1 X.2 X.1.2)
      (f := fun g : SU2Mat => H ((X.1.1, updateEdge X.1.2 e g), X.2))
      (Filter.Eventually.of_forall fun g => by
        simpa only [H, Real.norm_eq_abs] using hF (updateEdge X.1.2 e g))
    simpa only [G, probReal_univ, mul_one] using hb
  have hi : Integrable H (threeSliceLaw E) :=
    Integrable.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall fun X => by
      simpa only [Real.norm_eq_abs] using hF X.1.2)
  have hlocal (X : ThreeSliceConfig S) : 1 / (4 * (6 * |β| + 2)^2) ≤ G X := by
    let W := singleLinkTiltVec e X.1.1 X.2 X.1.2
    let A := (plaqStaple e p X.1.2)⁻¹
    have hep : p ∈ incidentPlaqs e := mem_incidentPlaqs_of_plaqEdge p 0
    have hchange (g : SU2Mat) :
        H ((X.1.1, updateEdge X.1.2 e g), X.2) = (halfReTr (g * A) - (1 - c))^2 := by
      change (1 - halfReTr (plaqHolonomy S (updateEdge X.1.2 e g) p) - c * 1)^2 = _
      rw [halfReTr_plaqHolonomy_updateEdge_eq_staple hL e hep, ← halfReTr_inv (plaqStaple e p X.1.2 * g⁻¹)]
      rw [mul_inv_rev, inv_inv]
      ring
    change _ ≤ ∫ g : SU2Mat, H ((X.1.1, updateEdge X.1.2 e g), X.2)
        ∂singleLinkTiltMeasure β W
    simp only [hchange]
    refine le_trans ?_ (matrixTilt_centered_sq_ge β W A (1 - c))
    have hW0 := tiltNorm_nonneg W
    have hden : 0 < 4 * (|β| * tiltNorm W + 2)^2 := by
      have hprod : 0 ≤ |β| * tiltNorm W := mul_nonneg (abs_nonneg β) hW0
      have hsum : 0 < |β| * tiltNorm W + 2 := by linarith
      positivity
    apply one_div_le_one_div_of_le hden
    have hw := singleLinkTiltNorm_le_six e X.1.1 X.2 X.1.2
    have hmono : |β| * tiltNorm W ≤ 6 * |β| := by
      rw [mul_comm (6 : ℝ)]
      exact mul_le_mul_of_nonneg_left hw (abs_nonneg β)
    gcongr
  have htest := integral_mono (integrable_const _) hG_int hlocal
  rw [integral_const, probReal_univ, one_smul] at htest
  have hdis : ∫ X, H X ∂threeSliceLaw E = ∫ X, G X ∂threeSliceLaw E :=
    threeSliceLaw_singleLink_disintegration hL E e hm hi
  rw [← hdis] at htest
  change _ ≤ ∫ X, F (Y0 X) ∂threeSliceLaw E at htest
  rw [(vacuumThreeSliceLaw_threeSliceLaw E).marg_0 F] at htest
  simpa only [F, D, BoundedMeasurableObs.coe_pow, BoundedMeasurableObs.coe_sub,
    BoundedMeasurableObs.coe_smul, BoundedMeasurableObs.coe_one, Pi.pow_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] using htest

/-- Rescaling the centered bare plaquette by the coupling gives a uniformly
nonzero zeroth spectral moment throughout the weak-coupling regime. -/
theorem stationary_betaNormalized_barePlaquette_mass_ge {L : ℕ} [NeZero L] {β : ℝ}
    (hL : 2 ≤ L) (hβ : 1 ≤ β) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (p : (spatialTorus3D L).Plaq) :
    let f := E.ψ0 * (β • centeredBarePlaquetteDefect E p)
    (1 / 256 : ℝ) ≤ (canonSpec (zero_le_one.trans hβ) E f Set.univ).toReal := by
  let D := barePlaquetteDefect p
  let c := ∫ U, D U ∂groundStateMeasure E
  let d := β • centeredBarePlaquetteDefect E p
  change _ ≤ (canonSpec _ E (E.ψ0 * d) Set.univ).toReal
  rw [canonSpec_total_toReal, canonCorr_groundState_eq_doob,
    Function.iterate_zero_apply, l2Inner_self_eq_l2NormSq]
  change _ ≤ ∫ U, (d U)^2 ∂groundStateMeasure E
  have hp : (fun U => (d U)^2) = fun U => β^2 * (D U - c)^2 := by
    funext U
    change (β * (D U - c * 1))^2 = _
    rw [mul_one, mul_pow]
  rw [hp, integral_const_mul]
  have hv := stationary_barePlaquette_centered_sq_ge hL E p c
  rw [abs_of_nonneg (zero_le_one.trans hβ)] at hv
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (sq_nonneg β))
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  have hden : 0 < 4 * (6 * β + 2)^2 := by positivity
  rw [mul_one_div, le_div_iff₀ hden]
  have hscale : (6 * β + 2)^2 ≤ (8 * β)^2 := by
    gcongr
    linarith
  nlinarith [hscale]

/-- The uniform mass floor belongs to the spectrum below the vacuum eigenvalue.
The interval includes zero, which corresponds to infinite transfer energy. -/
theorem stationary_betaNormalized_barePlaquette_subvacuum_mass_ge {L : ℕ} [NeZero L] {β : ℝ}
    (hL : 2 ≤ L) (hβ : 1 ≤ β) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (p : (spatialTorus3D L).Plaq) :
    let f := E.ψ0 * (β • centeredBarePlaquetteDefect E p)
    (1 / 256 : ℝ) ≤ (canonSpec (zero_le_one.trans hβ) E f (Set.Ico 0 1)).toReal := by
  let d := β • centeredBarePlaquetteDefect E p
  let ν := canonSpec (zero_le_one.trans hβ) E (E.ψ0 * d)
  have hvac : ν {1} = 0 := canonSpec_centered_one_eq_zero (zero_le_one.trans hβ) E d
    (centeredBarePlaquetteDefect_smul_mean_zero E p β)
  have hsupp : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 := discreteSpectralMeasure_compl_Icc_eq_zero _ _ _ _
  have hfull : ν (Set.Ico 0 1) = ν Set.univ := by
    apply measure_eq_measure_of_null_sdiff (Set.subset_univ _)
    refine measure_mono_null ?_ (measure_union_null hsupp hvac)
    intro x hx
    by_cases h : x ∈ Set.Icc (0 : ℝ) 1
    · exact Or.inr <| le_antisymm h.2 (le_of_not_gt fun hlt => hx.2 ⟨h.1, hlt⟩)
    · exact Or.inl h
  change _ ≤ (ν (Set.Ico 0 1)).toReal
  rw [hfull]
  exact stationary_betaNormalized_barePlaquette_mass_ge hL hβ E p

open scoped Matrix

private abbrev LinkCoordIndex (S : SpatialSlice) := Fin (Fintype.card (S.Edge × Fin 4))

private abbrev LinkCoordPolynomial (S : SpatialSlice) := MvPolynomial (LinkCoordIndex S) ℝ

private def quaternionCoordMul {R : Type*} [CommRing R] (x y : Fin 4 → R) : Fin 4 → R :=
  (!![x 0, -x 1, -x 2, -x 3;
      x 1, x 0, -x 3, x 2;
      x 2, x 3, x 0, -x 1;
      x 3, -x 2, x 1, x 0] : Matrix (Fin 4) (Fin 4) R).mulVec y

private theorem eval_quaternionCoordMul {S : SpatialSlice} (x y : Fin 4 → LinkCoordPolynomial S)
    (v : LinkCoordIndex S → ℝ) (i : Fin 4) :
    MvPolynomial.eval v (quaternionCoordMul x y i) =
      quaternionCoordMul (fun j => MvPolynomial.eval v (x j))
        (fun j => MvPolynomial.eval v (y j)) i := by
  fin_cases i <;> simp [quaternionCoordMul, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private theorem quaternionCoordMul_degree {S : SpatialSlice} (x y : Fin 4 → LinkCoordPolynomial S)
    {m n : ℕ} (hx : ∀ j, (x j).totalDegree ≤ m) (hy : ∀ j, (y j).totalDegree ≤ n) (i : Fin 4) :
    (quaternionCoordMul x y i).totalDegree ≤ m + n := by
  unfold quaternionCoordMul Matrix.mulVec dotProduct
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _
  refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add ?_ (hy j))
  fin_cases i <;> fin_cases j <;>
    simp [MvPolynomial.totalDegree_neg, hx]

private theorem quaternionCoordMul_su2 (A B : SU2Mat) :
    quaternionCoordMul (su2ToS3 A).1 (su2ToS3 B).1 = (su2ToS3 (A * B)).1 :=
  (su2ToS3_mul_left A B).symm

private def linkCoordinates (S : SpatialSlice) (e : S.Edge) (i : Fin 4) : LinkCoordPolynomial S :=
  MvPolynomial.X (coordEquiv S (e, i))

private def conjugateCoordinates {R : Type*} [CommRing R] (x : Fin 4 → R) : Fin 4 → R :=
  ![x 0, -x 1, -x 2, -x 3]

private theorem eval_linkCoordinates {S : SpatialSlice} (U : SpatialConfig S)
    (e : S.Edge) :
    (fun i => MvPolynomial.eval (fun k => linkCoordObs S ((coordEquiv S).symm k) U)
      (linkCoordinates S e i)) = (su2ToS3 (U e)).1 := by
  funext i
  simp only [linkCoordinates, MvPolynomial.eval_X, Equiv.symm_apply_apply]
  rfl

private theorem eval_linkCoordinates_inv {S : SpatialSlice} (U : SpatialConfig S)
    (e : S.Edge) :
    (fun i => MvPolynomial.eval (fun k => linkCoordObs S ((coordEquiv S).symm k) U)
      (conjugateCoordinates (linkCoordinates S e) i)) = (su2ToS3 ((U e)⁻¹)).1 := by
  have h := eval_linkCoordinates U e
  obtain ⟨h₀, h₁, h₂, h₃⟩ := SU2WilsonLocalPlaqJumpMoment.su2ToS3_inv_apply (U e)
  funext i
  fin_cases i <;>
    simp [conjugateCoordinates, h₀, h₁, h₂, h₃, congrFun h]

private def plaquetteTracePolynomial {S : SpatialSlice} (p : S.Plaq) : LinkCoordPolynomial S :=
  quaternionCoordMul
    (quaternionCoordMul
      (quaternionCoordMul (linkCoordinates S (S.p0 p)) (linkCoordinates S (S.p1 p)))
      (conjugateCoordinates (linkCoordinates S (S.p2 p))))
    (conjugateCoordinates (linkCoordinates S (S.p3 p))) 0

private theorem plaquetteTracePolynomial_degree {S : SpatialSlice} (p : S.Plaq) :
    (plaquetteTracePolynomial p).totalDegree ≤ 4 := by
  have he (e : S.Edge) (i : Fin 4) : (linkCoordinates S e i).totalDegree ≤ 1 := by
    simp [linkCoordinates, MvPolynomial.totalDegree_X]
  have hi (e : S.Edge) (i : Fin 4) :
      (conjugateCoordinates (linkCoordinates S e) i).totalDegree ≤ 1 := by
    fin_cases i <;> simp [conjugateCoordinates, MvPolynomial.totalDegree_neg, he]
  exact quaternionCoordMul_degree _ _
    (quaternionCoordMul_degree _ _
      (quaternionCoordMul_degree _ _ (he (S.p0 p)) (he (S.p1 p))) (hi (S.p2 p))) (hi (S.p3 p)) 0

private theorem eval_plaquetteTracePolynomial {S : SpatialSlice} (p : S.Plaq)
    (U : SpatialConfig S) :
    MvPolynomial.eval (fun k => linkCoordObs S ((coordEquiv S).symm k) U)
      (plaquetteTracePolynomial p) = halfReTr (plaqHolonomy S U p) := by
  rw [plaquetteTracePolynomial]
  simp only [eval_quaternionCoordMul, eval_linkCoordinates, eval_linkCoordinates_inv]
  simp only [quaternionCoordMul_su2]
  rw [halfReTr_eq_coord0]
  rfl

private def normalizedBarePlaquettePolynomial {S : SpatialSlice} {β : ℝ}
    (E : PrincipalEigenpair S β) (p : S.Plaq) : LinkCoordPolynomial S :=
  MvPolynomial.C β * (1 - plaquetteTracePolynomial p -
    MvPolynomial.C (∫ U, barePlaquetteDefect p U ∂groundStateMeasure E))

private theorem eval_normalizedBarePlaquettePolynomial {S : SpatialSlice} {β : ℝ}
    (E : PrincipalEigenpair S β) (p : S.Plaq) (U : SpatialConfig S) :
    MvPolynomial.eval (fun i => linkCoordObs S ((coordEquiv S).symm i) U)
      (normalizedBarePlaquettePolynomial E p) = (β • centeredBarePlaquetteDefect E p) U := by
  simp only [normalizedBarePlaquettePolynomial, map_mul, map_sub, map_one, MvPolynomial.eval_C,
    eval_plaquetteTracePolynomial]
  change _ = β * (1 - halfReTr (plaqHolonomy S U p) -
    (∫ W, barePlaquetteDefect p W ∂groundStateMeasure E) * 1)
  rw [mul_one]

private theorem normalizedBarePlaquettePolynomial_degree {S : SpatialSlice} {β : ℝ}
    (E : PrincipalEigenpair S β) (p : S.Plaq) :
    (normalizedBarePlaquettePolynomial E p).totalDegree ≤ 4 := by
  unfold normalizedBarePlaquettePolynomial
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_sub_C_le _ _).trans ?_
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (plaquetteTracePolynomial_degree p))

private theorem spatial_polynomial_pairing_eq_sum {S : SpatialSlice}
    (F : BoundedMeasurableObs (SpatialConfig S)) (P : LinkCoordPolynomial S) :
    (∫ U, F U * MvPolynomial.eval (fun i => linkCoordObs S ((coordEquiv S).symm i) U) P
      ∂sliceHaar S) =
      ∑ d ∈ P.support, P.coeff d *
        ∫ U, F U * (∏ i, linkCoordObs S ((coordEquiv S).symm i) U ^ d i) ∂sliceHaar S := by
  classical
  let A (i : LinkCoordIndex S) := linkCoordObs S ((coordEquiv S).symm i)
  let m (d : LinkCoordIndex S →₀ ℕ) (U : SpatialConfig S) : ℝ := ∏ i, A i U ^ d i
  have hp (U : SpatialConfig S) : F U * MvPolynomial.eval (fun i => A i U) P =
      ∑ d ∈ P.support, P.coeff d * (F U * m d U) := by
    rw [MvPolynomial.eval_eq', Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp only [m]; ring
  have hrewrite : (fun U => F U * MvPolynomial.eval (fun i => A i U) P) =
      fun U => ∑ d ∈ P.support, P.coeff d * (F U * m d U) := funext hp
  change (∫ U, F U * MvPolynomial.eval (fun i => A i U) P ∂sliceHaar S) =
    ∑ d ∈ P.support, P.coeff d * ∫ U, F U * m d U ∂sliceHaar S
  rw [hrewrite, integral_finsetSum]
  · exact Finset.sum_congr rfl fun d _ => integral_const_mul _ _
  · intro d _
    have hm : Measurable (m d) := Finset.measurable_prod _ fun i _ =>
      (A i).measurable'.pow_const (d i)
    refine ((F.integrable (sliceHaar S)).mul_bdd hm.aestronglyMeasurable
      (c := 1) (Filter.Eventually.of_forall fun U => ?_)).const_mul (P.coeff d)
    change ‖∏ i, A i U ^ d i‖ ≤ 1
    rw [Real.norm_eq_abs, Finset.abs_prod]
    calc
      _ ≤ ∏ _i : LinkCoordIndex S, (1 : ℝ) := by
        refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (abs_su2Coord_le_one _ _)
      _ = 1 := Finset.prod_const_one

/-- At positive coupling the actual normalized bare plaquette has a nonzero
coordinate-monomial feature for the canonical transfer kernel. -/
theorem stationary_betaNormalized_barePlaquette_feature_ne_zero
    {L : ℕ} [NeZero L] {β : ℝ} (hL : 2 ≤ L) (hβ : 0 < β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (p : (spatialTorus3D L).Plaq) :
    let S := spatialTorus3D L
    let f := β • centeredBarePlaquetteDefect E p
    ∃ d : Fin (Fintype.card (S.Edge × Fin 4)) → ℕ, (∑ i, d i) ≤ 4 ∧
      (∫ U, (E.ψ0 * f * (-(negHalfSpatialObs S β)).exp) U *
        (∏ i, linkCoordObs S ((coordEquiv S).symm i) U ^ d i) ∂sliceHaar S) ≠ 0 := by
  let S := spatialTorus3D L
  let D := barePlaquetteDefect p
  let c := ∫ U, D U ∂groundStateMeasure E
  let d := centeredBarePlaquetteDefect E p
  let f : BoundedMeasurableObs (SpatialConfig S) := β • d
  let V := (-(negHalfSpatialObs S β)).exp
  let F := E.ψ0 * f * V
  let P := normalizedBarePlaquettePolynomial E p
  have hP := eval_normalizedBarePlaquettePolynomial E p
  have hpos : 0 < ∫ U, F U * f U ∂sliceHaar S := by
    have hpoint (U : SpatialConfig S) : F U * f U = (E.ψ0 U * V U) * (f U)^2 := by
      change (E.ψ0 U * f U * V U) * f U = _
      ring
    have hV (U : SpatialConfig S) : 0 < V U := Real.exp_pos _
    have hnonneg (U : SpatialConfig S) : 0 ≤ F U * f U := by
      rw [hpoint]
      exact mul_nonneg (mul_nonneg (E.ψ0_pos U).le (hV U).le) (sq_nonneg _)
    refine lt_of_le_of_ne (integral_nonneg hnonneg) fun hz => ?_
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall hnonneg) ((F * f).integrable (sliceHaar S))).mp hz.symm
    have hed : ∀ᵐ U ∂sliceHaar S, (d U)^2 = 0 := by
      filter_upwards [hae] with U hU
      change F U * f U = 0 at hU
      rw [hpoint] at hU
      have hf : f U = 0 := sq_eq_zero_iff.mp
        ((mul_eq_zero.mp hU).resolve_left (mul_pos (E.ψ0_pos U) (hV U)).ne')
      change β * d U = 0 at hf
      rw [(mul_eq_zero.mp hf).resolve_left hβ.ne', zero_pow (by decide : 2 ≠ 0)]
    have hzground : ∫ U, (d U)^2 ∂groundStateMeasure E = 0 := by
      show ∫ U, (d.pow 2) U ∂groundStateMeasure E = 0
      rw [integral_groundStateMeasure E (d.pow 2)]
      calc
        _ = ∫ _ : SpatialConfig S, (0 : ℝ) ∂sliceHaar S := by
          apply integral_congr_ae
          filter_upwards [hed] with U hU
          change (E.ψ0 U)^2 * (d U)^2 = 0
          rw [hU, mul_zero]
        _ = 0 := integral_zero _ _
    have hv := stationary_barePlaquette_centered_sq_ge hL E p c
    have hd : (fun U => (D U - c)^2) = fun U => (d U)^2 := by
      funext U
      change (D U - c)^2 = (D U - c * 1)^2
      rw [mul_one]
    change _ ≤ ∫ U, (D U - c)^2 ∂groundStateMeasure E at hv
    rw [hd, hzground] at hv
    exact (not_le_of_gt (by positivity : 0 < 1 / (4 * (6 * |β| + 2)^2))) hv
  have hdeg : P.totalDegree ≤ 4 := normalizedBarePlaquettePolynomial_degree E p
  change ∃ d : LinkCoordIndex S → ℕ, (∑ i, d i) ≤ 4 ∧
    (∫ U, F U * (∏ i, linkCoordObs S ((coordEquiv S).symm i) U ^ d i) ∂sliceHaar S) ≠ 0
  by_contra! hall
  have heq := spatial_polynomial_pairing_eq_sum F P
  have hs : ∑ d ∈ P.support, P.coeff d *
      (∫ U, F U * (∏ i, linkCoordObs S ((coordEquiv S).symm i) U ^ d i) ∂sliceHaar S) = 0 := by
    refine Finset.sum_eq_zero fun d hd => ?_
    have hle := (MvPolynomial.le_totalDegree hd).trans hdeg
    rw [Finsupp.sum_fintype d _ (fun _ => rfl)] at hle
    rw [hall d hle, mul_zero]
  rw [hs] at heq
  apply hpos.ne'
  calc
    _ = ∫ U, F U * MvPolynomial.eval (fun i => linkCoordObs S ((coordEquiv S).symm i) U) P
      ∂sliceHaar S := integral_congr_ae <| Filter.Eventually.of_forall fun U =>
        congrArg (F U * ·) (hP U).symm
    _ = 0 := heq

/-- At every positive coupling and finite torus side at least two, the first
time difference of the normalized centered bare plaquette is strictly positive. -/
theorem stationary_betaNormalized_barePlaquette_firstDifference_pos
    {L : ℕ} [NeZero L] {β : ℝ} (hL : 2 ≤ L) (hβ : 0 < β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (p : (spatialTorus3D L).Plaq) :
    let f := E.ψ0 * (β • centeredBarePlaquetteDefect E p)
    0 < canonCorr E f 1 - canonCorr E f 2 := by
  obtain ⟨d, _, hd⟩ := stationary_betaNormalized_barePlaquette_feature_ne_zero hL hβ E p
  exact canonical_centered_firstDifference_pos_of_feature hβ E _
    (centeredBarePlaquetteDefect_smul_mean_zero E p β) d hd

/-- The same normalized bare mark has genuine positive finite transfer-energy
weight at fixed positive coupling and finite spatial volume. -/
theorem stationary_betaNormalized_barePlaquette_finiteEnergy_mass_pos
    {L : ℕ} [NeZero L] {β : ℝ} (hL : 2 ≤ L) (hβ : 0 < β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (p : (spatialTorus3D L).Plaq) :
    let f := E.ψ0 * (β • centeredBarePlaquetteDefect E p)
    0 < (canonSpec hβ.le E f (Set.Ioo 0 1)).toReal := by
  let f := E.ψ0 * (β • centeredBarePlaquetteDefect E p)
  have hd := stationary_betaNormalized_barePlaquette_firstDifference_pos hL hβ E p
  have hw := canonical_firstDifference_window hβ.le E f 1 (δ := 0) (by norm_num)
    (Set.Ioo 0 1) measurableSet_Ioo (fun x _ hx => by simpa only [pow_one, sub_zero] using hx)
  norm_num only [Nat.mul_one, sub_zero, zero_mul, mul_zero, one_pow] at hw
  have hpos := hd.trans_le hw
  change 0 < (canonSpec hβ.le E f (Set.Ioo 0 1)).toReal
  linarith

/-- At fixed positive coupling and finite spatial volume the normalized bare
plaquette puts positive mass in a transfer interval bounded away from both endpoints. -/
theorem stationary_betaNormalized_barePlaquette_interior_window_pos
    {L : ℕ} [NeZero L] {β : ℝ} (hL : 2 ≤ L) (hβ : 0 < β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (p : (spatialTorus3D L).Plaq) :
    let f := E.ψ0 * (β • centeredBarePlaquetteDefect E p)
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
      0 < (canonSpec hβ.le E f (Set.Ioo δ (1 - δ))).toReal := by
  let f := E.ψ0 * (β • centeredBarePlaquetteDefect E p)
  let D := canonCorr E f 1 - canonCorr E f 2
  let A := canonCorr E f 0
  have hD : 0 < D := stationary_betaNormalized_barePlaquette_firstDifference_pos hL hβ E p
  have hA : 0 ≤ A := by
    change 0 ≤ canonCorr E f 0
    rw [← canonSpec_total_toReal hβ.le E f]
    exact ENNReal.toReal_nonneg
  let δ := min (1 / 4 : ℝ) (D / (2 * (A + 1)))
  have hden : 0 < 2 * (A + 1) := by positivity
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hD hden)
  have hδ₄ : δ ≤ 1 / 4 := min_le_left _ _
  have hc₁ : δ * (2 * (A + 1)) ≤ D :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  have hc₂ : δ * (1 - δ) * A ≤ δ * (A + 1) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hδ.le hA]) hδ.le
  have hscore : 0 < D - δ * (1 - δ) * A := by
    linarith only [hc₂, hc₁, hD]
  let W := Set.Ioo δ (1 - δ)
  have hw := canonical_firstDifference_window hβ.le E f 1
    (δ := δ) (show δ ≤ 1 / 2 by linarith) W measurableSet_Ioo
    (fun x _ hx => by simpa only [pow_one] using hx)
  rw [Nat.mul_one] at hw
  change D - δ * (1 - δ) * A ≤
    ((1 - 2 * δ)^2 / 4) * (canonSpec hβ.le E f W).toReal at hw
  exact ⟨δ, hδ, hδ₄, pos_of_mul_pos_right (hscore.trans_le hw) (by positivity)⟩

/-- One plus the absolute sum of the coefficients of the explicit coordinate
polynomial for the normalized stationary bare plaquette. -/
def barePlaquetteFeatureBudget {S : SpatialSlice} {β : ℝ}
    (E : PrincipalEigenpair S β) (p : S.Plaq) : ℝ :=
  let P := normalizedBarePlaquettePolynomial E p
  1 + ∑ d ∈ P.support, |P.coeff d|

private theorem barePlaquetteFeatureBudget_pos {S : SpatialSlice} {β : ℝ}
    (E : PrincipalEigenpair S β) (p : S.Plaq) : 0 < barePlaquetteFeatureBudget E p :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)

private theorem principal_ψ0_le_kernelCMax_div {S : SpatialSlice} {β : ℝ}
    (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) (U : SpatialConfig S) :
    E.ψ0 U ≤ kernelCMax S β / E.r0 := by
  let I := ∫ V, E.ψ0 V ∂sliceHaar S
  have hI : I ≤ 1 := by
    have hcs := abs_l2Inner_le (sliceHaar S) 1 E.ψ0
    have h₁ : l2Norm (sliceHaar S) (1 : BoundedMeasurableObs (SpatialConfig S)) = 1 := by
      simp [l2Norm, l2NormSq, BoundedMeasurableObs.coe_one, probReal_univ]
    have h₂ : l2Norm (sliceHaar S) E.ψ0 = 1 := by
      rw [l2Norm, E.norm_sq_eq_one, Real.sqrt_one]
    rw [h₁, h₂, mul_one] at hcs
    have heq : l2Inner (sliceHaar S) 1 E.ψ0 = I := by
      simp [l2Inner, I, BoundedMeasurableObs.coe_one]
    rw [heq] at hcs
    exact (le_abs_self _).trans hcs
  have heig : E.r0 * E.ψ0 U = ∫ V, wilsonTransferKernel S β U V * E.ψ0 V ∂sliceHaar S :=
    (congrArg (fun f : BoundedMeasurableObs (SpatialConfig S) => f U) E.eigen).symm
  refine (le_div_iff₀ E.r0_pos).mpr ?_
  rw [mul_comm, heig, ← mul_one (kernelCMax S β)]
  calc
    _ ≤ ∫ V, kernelCMax S β * E.ψ0 V ∂sliceHaar S :=
      integral_mono
        (kernelOp_integrable_right (sliceHaar S) (wilsonTransferKernelBM S β) E.ψ0 U)
        ((E.ψ0.integrable (sliceHaar S)).const_mul _)
        fun V => mul_le_mul_of_nonneg_right (wilsonTransferKernel_bounds S hβ U V).2 (E.ψ0_pos V).le
    _ = kernelCMax S β * I := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hI (kernelCMax_pos S β).le

private theorem coordinateFeatureWeight_ge {ι : Type*} [Fintype ι] {β : ℝ}
    (hβ : 1 ≤ β) (d : ι → ℕ) (hd : (∑ i, d i) ≤ 4) :
    (1 / 24 : ℝ) ≤ ∏ i, β ^ d i / ((d i).factorial : ℝ) := by
  have hden : 0 < ∏ i, ((d i).factorial : ℝ) :=
    Finset.prod_pos fun _ _ => by positivity
  have hle : (∏ i, ((d i).factorial : ℝ)) ≤ 24 := by
    have hdvd := Nat.prod_factorial_dvd_factorial_sum (Finset.univ : Finset ι) d
    have hnat := (Nat.le_of_dvd (Nat.factorial_pos _) hdvd).trans (Nat.factorial_le hd)
    exact_mod_cast hnat
  rw [Finset.prod_div_distrib]
  refine ((div_le_div_iff_of_pos_left zero_lt_one (by norm_num) hden).mpr hle).trans ?_
  apply div_le_div_of_nonneg_right _ hden.le
  rw [← Finset.prod_const_one (s := (Finset.univ : Finset ι))]
  exact Finset.prod_le_prod (fun _ _ => zero_le_one) (fun i _ => one_le_pow₀ hβ)

/-- A same-sign pairing with the actual normalized bare plaquette certifies a
native one-step moment through its quartic transfer features. -/
theorem canonical_firstMoment_ge_of_sameSign_barePlaquette_pairing
    {S : SpatialSlice} {β A : ℝ} (hβ : 1 ≤ β)
    (E : PrincipalEigenpair S β) (p : S.Plaq)
    (u : BoundedMeasurableObs (SpatialConfig S)) (hA : 0 < A)
    (hsign : ∀ U, 0 ≤ u U * (β • centeredBarePlaquetteDefect E p) U)
    (hpair : A ≤ ∫ U, u U * (β • centeredBarePlaquetteDefect E p) U ∂groundStateMeasure E) :
    let w := Real.exp (-(β / 2 * (Fintype.card S.Plaq : ℝ))) * E.r0 / kernelCMax S β
    (E.r0⁻¹ / 24) * (w * A / barePlaquetteFeatureBudget E p)^2 ≤
      canonCorr E (E.ψ0 * u) 1 := by
  let f := β • centeredBarePlaquetteDefect E p
  let g := E.ψ0 * u
  let V := (-(negHalfSpatialObs S β)).exp
  let F := g * V
  let P := normalizedBarePlaquettePolynomial E p
  let B := barePlaquetteFeatureBudget E p
  let b := Real.exp (-(β / 2 * (Fintype.card S.Plaq : ℝ)))
  let w := b * E.r0 / kernelCMax S β
  let J := ∫ U, F U * f U ∂sliceHaar S
  have hβ₀ : 0 ≤ β := zero_le_one.trans hβ
  have hB : 0 < B := barePlaquetteFeatureBudget_pos E p
  have hw : 0 < w := div_pos (mul_pos (Real.exp_pos _) E.r0_pos) (kernelCMax_pos S β)
  have hwJ : w * A ≤ J := by
    have hπ := integral_groundStateMeasure E (u * f)
    change (∫ U, u U * f U ∂groundStateMeasure E) =
      ∫ U, (E.ψ0 U)^2 * (u U * f U) ∂sliceHaar S at hπ
    have hAu : w * A ≤ w * (∫ U, (E.ψ0 U)^2 * (u U * f U) ∂sliceHaar S) := by
      rw [← hπ]
      exact mul_le_mul_of_nonneg_left hpair hw.le
    refine hAu.trans ?_
    rw [← integral_const_mul]
    refine integral_mono (((E.ψ0.pow 2 * (u * f)).integrable (sliceHaar S)).const_mul _)
      ((F * f).integrable (sliceHaar S)) fun U => ?_
    have hV : b ≤ V U := by
      apply Real.exp_le_exp.mpr
      change -(β / 2 * (Fintype.card S.Plaq : ℝ)) ≤ -(-(β / 2 * spatialWilsonAction S U))
      rw [neg_neg]
      simpa only [mul_neg] using mul_le_mul_of_nonneg_left
        (abs_le.mp (abs_spatialWilsonAction_le S U)).1 (by positivity : 0 ≤ β / 2)
    have hwψ : w * E.ψ0 U ≤ b := by
      calc
        _ ≤ w * (kernelCMax S β / E.r0) :=
          mul_le_mul_of_nonneg_left (principal_ψ0_le_kernelCMax_div hβ₀ E U) hw.le
        _ = b := by
          dsimp only [w]
          field_simp [(kernelCMax_pos S β).ne', E.r0_pos.ne']
    change w * ((E.ψ0 U)^2 * (u U * f U)) ≤ (E.ψ0 U * u U * V U) * f U
    calc
      _ = (w * E.ψ0 U) * (E.ψ0 U * (u U * f U)) := by ring
      _ ≤ V U * (E.ψ0 U * (u U * f U)) :=
        mul_le_mul_of_nonneg_right (hwψ.trans hV) (mul_nonneg (E.ψ0_pos U).le (hsign U))
      _ = _ := by ring
  let I (d : LinkCoordIndex S → ℕ) : ℝ :=
    ∫ U, F U * (∏ i, linkCoordObs S ((coordEquiv S).symm i) U ^ d i) ∂sliceHaar S
  have hJ : J = ∑ d ∈ P.support, P.coeff d * I d := by
    have h := spatial_polynomial_pairing_eq_sum F P
    change (∫ U, F U * MvPolynomial.eval (fun i => linkCoordObs S ((coordEquiv S).symm i) U) P
      ∂sliceHaar S) = _ at h
    simp_rw [show ∀ U, MvPolynomial.eval
      (fun i => linkCoordObs S ((coordEquiv S).symm i) U) P = f U from
        eval_normalizedBarePlaquettePolynomial E p] at h
    exact h
  have hsome : ∃ d ∈ P.support, w * A / B ≤ |I d| := by
    by_contra! hlt
    have hsum : J ≤ (∑ d ∈ P.support, |P.coeff d|) * (w * A / B) := by
      rw [hJ, Finset.sum_mul]
      refine Finset.sum_le_sum fun d hd => ?_
      calc
        _ ≤ |P.coeff d * I d| := le_abs_self _
        _ ≤ _ := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hlt d hd).le (abs_nonneg _)
    have heq : B * (w * A / B) = w * A := by field_simp [hB.ne']
    have hb : B = 1 + ∑ d ∈ P.support, |P.coeff d| := rfl
    have hpos : 0 < w * A / B := div_pos (mul_pos hw hA) hB
    rw [hb, add_mul, one_mul] at heq
    rw [hb] at hpos hsum
    linarith only [hsum, heq, hwJ, hpos]
  obtain ⟨d, hd, hfeat⟩ := hsome
  have hdeg := (MvPolynomial.le_totalDegree hd).trans (normalizedBarePlaquettePolynomial_degree E p)
  rw [Finsupp.sum_fintype d _ (fun _ => rfl)] at hdeg
  have hweight := coordinateFeatureWeight_ge hβ d hdeg
  have hC := canonical_first_moment_ge_spatial_feature hβ₀ E g d
  change E.r0⁻¹ * ((∏ i, β ^ d i / ((d i).factorial : ℝ)) * (I d)^2) ≤ canonCorr E g 1 at hC
  change (E.r0⁻¹ / 24) * (w * A / B)^2 ≤ _
  calc
    _ = E.r0⁻¹ * ((1 / 24) * (w * A / B)^2) := by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr E.r0_pos.le)).trans hC
      have hsq := pow_le_pow_left₀ (div_nonneg (mul_nonneg hw.le hA.le) hB.le) hfeat 2
      rw [sq_abs] at hsq
      exact mul_le_mul hweight hsq (sq_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)

/-- The quartic feature controls the first moment by a quadratic function of
the zeroth moment, with explicit slice-volume and polynomial coefficients. -/
theorem stationary_betaNormalized_barePlaquette_firstMoment_ge
    {L : ℕ} [NeZero L] {β : ℝ} (hL : 2 ≤ L) (hβ : 1 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (p : (spatialTorus3D L).Plaq) :
    let S := spatialTorus3D L
    let g := E.ψ0 * (β • centeredBarePlaquetteDefect E p)
    let w := Real.exp (-(β / 2 * (Fintype.card S.Plaq : ℝ))) * E.r0 / kernelCMax S β
    (E.r0⁻¹ / 24) * (w * canonCorr E g 0 / barePlaquetteFeatureBudget E p)^2 ≤
      canonCorr E g 1 := by
  let f := β • centeredBarePlaquetteDefect E p
  let g := E.ψ0 * f
  have hβ₀ : 0 ≤ β := zero_le_one.trans hβ
  have hA : 0 < canonCorr E g 0 := by
    rw [← canonSpec_total_toReal hβ₀ E g]
    exact (by norm_num : (0 : ℝ) < 1 / 256).trans_le
      (stationary_betaNormalized_barePlaquette_mass_ge hL hβ E p)
  refine canonical_firstMoment_ge_of_sameSign_barePlaquette_pairing hβ E p f hA
    (fun U => mul_self_nonneg (f U)) ?_
  rw [canonCorr_groundState_eq_doob, Function.iterate_zero_apply]
  rfl

#print axioms canonical_firstMoment_ge_of_sameSign_barePlaquette_pairing

/-- Under the canonical spectral law, block-stride moments satisfy the normalized Jensen bound. -/
theorem canonical_timeMoments_stride_jensen {S : SpatialSlice} {β : ℝ}
    (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) (g : BoundedMeasurableObs (SpatialConfig S))
    (hA : 0 < canonCorr E g 0) (m t : ℕ) :
    (canonCorr E g m / canonCorr E g 0)^t ≤ canonCorr E g (m*t) / canonCorr E g 0 := by
  let ν := canonSpec hβ E g
  let K := Set.Icc (0 : ℝ) 1
  have hmass : ν.real K = canonCorr E g 0 := by
    rw [canonCorr_eq_moment hβ E g 0]
    change _ = ∫ x in K, x ^ 0 ∂ν
    simp [measureReal_def]
  have hν : ν K ≠ 0 := by
    intro heq
    rw [measureReal_def, heq, ENNReal.toReal_zero] at hmass
    exact hA.ne' hmass.symm
  have hs : ∀ᵐ x ∂ν.restrict K, x^m ∈ Set.Ici (0 : ℝ) :=
    (ae_restrict_mem (μ := ν) (s := K) measurableSet_Icc).mono fun _ hx => pow_nonneg hx.1 m
  have h₁ : IntegrableOn (fun x : ℝ => x^m) K ν :=
    (continuous_pow m).continuousOn.integrableOn_compact isCompact_Icc
  have ht : IntegrableOn (fun x : ℝ => (x^m)^t) K ν :=
    ((continuous_pow m).pow t).continuousOn.integrableOn_compact isCompact_Icc
  have hj := (convexOn_pow (𝕜 := ℝ) t).map_set_average_le
    (continuous_pow t).continuousOn isClosed_Ici hν (measure_ne_top ν K) hs h₁ ht
  simp only [setAverage_eq, hmass, smul_eq_mul] at hj
  rw [canonCorr_eq_moment hβ E g m, canonCorr_eq_moment hβ E g (m*t)]
  simpa only [pow_mul, div_eq_inv_mul] using hj


/-- In particular the normalized one-step Rayleigh quotient raised to a power
is a lower bound for the normalized native correlation at that lag. -/
theorem canonical_timeMoments_jensen {S : SpatialSlice} {β : ℝ}
    (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) (g : BoundedMeasurableObs (SpatialConfig S))
    (hA : 0 < canonCorr E g 0) (t : ℕ) :
    (canonCorr E g 1 / canonCorr E g 0)^t ≤ canonCorr E g t / canonCorr E g 0 := by
  simpa only [one_mul] using canonical_timeMoments_stride_jensen hβ E g hA 1 t

#print axioms canonical_timeMoments_stride_jensen

/-- A calibrated one-step normalized return propagates through the actual
ceiling used for physical time, with at most one extra mesh step. -/
theorem canonical_timeMoments_rounded_physical_lower {S : SpatialSlice} {β a s M : ℝ}
    (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) (g : BoundedMeasurableObs (SpatialConfig S))
    (hA : 0 < canonCorr E g 0) (ha : 0 < a) (hs : 0 ≤ s) (hM : 0 ≤ M)
    (hstep : Real.exp (-(a*M)) ≤ canonCorr E g 1 / canonCorr E g 0) :
    Real.exp (-(M*(s+a))) ≤ canonCorr E g ⌈s/a⌉₊ / canonCorr E g 0 := by
  have hceil : (⌈s/a⌉₊ : ℝ) * a ≤ s + a := by
    have h := (Nat.ceil_lt_add_one (div_nonneg hs ha.le)).le
    have hs' : s/a + 1 = (s+a)/a := by rw [add_div, div_self ha.ne']
    rw [hs'] at h
    exact (le_div_iff₀ ha).mp h
  calc
    _ ≤ Real.exp ((⌈s/a⌉₊ : ℝ) * (-(a*M))) := Real.exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right hceil hM])
    _ = (Real.exp (-(a*M)))^⌈s/a⌉₊ := Real.exp_nat_mul _ _
    _ ≤ (canonCorr E g 1 / canonCorr E g 0)^⌈s/a⌉₊ :=
      pow_le_pow_left₀ (Real.exp_pos _).le hstep _
    _ ≤ _ := canonical_timeMoments_jensen hβ E g hA _

#print axioms canonical_timeMoments_rounded_physical_lower

/-- A quantified finite-cutoff time-difference bound for the true normalized
bare mark, valid at every stride, including a rounded physical-time stride. -/
theorem stationary_betaNormalized_barePlaquette_timeDifference_ge
    {L : ℕ} [NeZero L] {β : ℝ} (hL : 2 ≤ L) (hβ : 1 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (p : (spatialTorus3D L).Plaq) (t : ℕ) :
    let S := spatialTorus3D L
    let g := E.ψ0 * (β • centeredBarePlaquetteDefect E p)
    let A := canonCorr E g 0
    let w := Real.exp (-(β / 2 * (Fintype.card S.Plaq : ℝ))) * E.r0 / kernelCMax S β
    let m := (E.r0⁻¹ / 24) * (w * A / barePlaquetteFeatureBudget E p)^2
    let ρ := 1 - (kernelCMin S β / kernelCMax S β)^2
    (1 - ρ^t) * (A * (m / A)^t) ≤ canonCorr E g t - canonCorr E g (2*t) := by
  let S := spatialTorus3D L
  let f := β • centeredBarePlaquetteDefect E p
  let g := E.ψ0 * f
  let A := canonCorr E g 0
  let w := Real.exp (-(β / 2 * (Fintype.card S.Plaq : ℝ))) * E.r0 / kernelCMax S β
  let m := (E.r0⁻¹ / 24) * (w * A / barePlaquetteFeatureBudget E p)^2
  let k := kernelCMin S β / kernelCMax S β
  let ρ := 1 - k^2
  have hβ₀ : 0 ≤ β := zero_le_one.trans hβ
  have hA : 0 < A := by
    change 0 < canonCorr E g 0
    rw [← canonSpec_total_toReal hβ₀ E g]
    exact (by norm_num : 0 < (1 / 256 : ℝ)).trans_le
      (stationary_betaNormalized_barePlaquette_mass_ge hL hβ E p)
  have hm : m ≤ canonCorr E g 1 := stationary_betaNormalized_barePlaquette_firstMoment_ge hL hβ E p
  have hj := canonical_timeMoments_jensen hβ₀ E g hA t
  have hm₀ : 0 ≤ m := by dsimp only [m]; positivity [E.r0_pos]
  have hlower : A * (m / A)^t ≤ canonCorr E g t := by
    rw [mul_comm]
    apply (le_div_iff₀ hA).mp
    exact (pow_le_pow_left₀ (div_nonneg hm₀ hA.le)
      (div_le_div_of_nonneg_right hm hA.le) t).trans hj
  have hρ₀ : 0 ≤ ρ := by
    have hk₀ : 0 ≤ k := div_nonneg (kernelCMin_pos S β).le (kernelCMax_pos S β).le
    have hk₁ : k ≤ 1 := (div_le_one (kernelCMax_pos S β)).mpr (kernelCMin_le_kernelCMax S hβ₀)
    exact sub_nonneg.mpr (pow_le_one₀ hk₀ hk₁)
  have hρ₁ : ρ ≤ 1 := sub_le_self _ (sq_nonneg k)
  exact (mul_le_mul_of_nonneg_left hlower (sub_nonneg.mpr (pow_le_one₀ hρ₀ hρ₁))).trans
    (canonical_centered_timeDifference_ge_doeblin hβ₀ E f
      (centeredBarePlaquetteDefect_smul_mean_zero E p β) t)

/-- When the physical cutoff is below the explicit finite-volume Doeblin
threshold, the centered normalized bare plaquette has no mass below that energy. -/
theorem stationary_betaNormalized_barePlaquette_lowEnergy_mass_eq_zero
    {S : SpatialSlice} {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) (p : S.Plaq)
    (a R : ℝ) (hcutoff : a * R ≤ (kernelCMin S β / kernelCMax S β)^2) :
    let f := β • centeredBarePlaquetteDefect E p
    canonSpec hβ E (E.ψ0 * f) (Set.Ioc (Real.exp (-(a * R))) 1) = 0 := by
  let f := β • centeredBarePlaquetteDefect E p
  let ρ := 1 - (kernelCMin S β / kernelCMax S β)^2
  have hρ : ρ ≤ Real.exp (-(a * R)) := by
    dsimp only [ρ]
    linarith [Real.add_one_le_exp (-(a * R))]
  have hs : canonSpec hβ E (E.ψ0 * f) (Set.Ioc ρ 1) = 0 :=
    canonical_centered_null_above_doeblin hβ E f
      (centeredBarePlaquetteDefect_smul_mean_zero E p β)
  refine measure_mono_null ?_ hs
  intro x hx
  exact ⟨hρ.trans_lt hx.1, hx.2⟩

end BarePlaquette

/-- A strict improvement in a two-atom arithmetic calibration. Both time tests on the
left fail to give positive mass evidence, while an affine-square localizer succeeds. -/
theorem two_atom_localizer_calibration :
    let x₁ : ℝ := 1 / 5
    let x₂ : ℝ := 4 / 5
    let r : ℝ := 7 / 10
    let u : ℝ := 9 / 10
    let p : Polynomial ℝ := X - C x₁
    (x₁^2 + x₂^2) / 2 - r * ((x₁ + x₂) / 2) = -1 / 100 ∧
    ((x₁ - r) + (x₂ - r)) / 2 = -1 / 5 ∧
    ((intervalLocalizer r u p).eval x₁ + (intervalLocalizer r u p).eval x₂) / 2 =
      9 / 5000 ∧
    (9 / 5000 : ℝ) / ((u - r)^2 * (6 / 5)^2 / 4) = 1 / 8 := by
  norm_num


end

end MathIR.YM.WilsonTimeMomentCertificate


#print axioms MathIR.YM.WilsonTimeMomentCertificate.canonTimeMomentPairing_eq_integral
#print axioms MathIR.YM.WilsonTimeMomentCertificate.canonical_localizing_window
#print axioms MathIR.YM.WilsonTimeMomentCertificate.canonical_localizing_physical_window
#print axioms MathIR.YM.WilsonTimeMomentCertificate.two_atom_localizer_calibration
#print axioms MathIR.YM.WilsonTimeMomentCertificate.canonCorr_groundState_eq_slab
#print axioms MathIR.YM.WilsonTimeMomentCertificate.stationary_slab_localizing_physical_window
#print axioms MathIR.YM.WilsonTimeMomentCertificate.abs_timeMomentPairing_sub_le
#print axioms MathIR.YM.WilsonTimeMomentCertificate.intervalLocalizer_vacuum_invariant
#print axioms MathIR.YM.WilsonTimeMomentCertificate.canonical_firstDifference_window
#print axioms MathIR.YM.WilsonTimeMomentCertificate.zero_coupling_centered_no_finite_energy
#print axioms MathIR.YM.WilsonTimeMomentCertificate.canonical_first_moment_ge_spatial_feature
#print axioms MathIR.YM.WilsonTimeMomentCertificate.canonical_centered_firstDifference_ge_doeblin
#print axioms MathIR.YM.WilsonTimeMomentCertificate.canonical_centered_firstDifference_pos_of_feature
#print axioms MathIR.YM.WilsonTimeMomentCertificate.stationary_barePlaquette_mass_and_score_le

#print axioms MathIR.YM.WilsonTimeMomentCertificate.stationary_barePlaquette_centered_sq_ge
#print axioms MathIR.YM.WilsonTimeMomentCertificate.stationary_betaNormalized_barePlaquette_mass_ge
#print axioms MathIR.YM.WilsonTimeMomentCertificate.canonSpec_centered_one_eq_zero
#print axioms MathIR.YM.WilsonTimeMomentCertificate.stationary_betaNormalized_barePlaquette_subvacuum_mass_ge
#print axioms MathIR.YM.WilsonTimeMomentCertificate.stationary_betaNormalized_barePlaquette_feature_ne_zero
#print axioms MathIR.YM.WilsonTimeMomentCertificate.stationary_betaNormalized_barePlaquette_firstDifference_pos
#print axioms MathIR.YM.WilsonTimeMomentCertificate.stationary_betaNormalized_barePlaquette_finiteEnergy_mass_pos
#print axioms MathIR.YM.WilsonTimeMomentCertificate.stationary_betaNormalized_barePlaquette_interior_window_pos

#print axioms MathIR.YM.WilsonTimeMomentCertificate.stationary_betaNormalized_barePlaquette_firstMoment_ge

#print axioms MathIR.YM.WilsonTimeMomentCertificate.stationary_betaNormalized_barePlaquette_timeDifference_ge

#print axioms MathIR.YM.WilsonTimeMomentCertificate.stationary_betaNormalized_barePlaquette_lowEnergy_mass_eq_zero

#print axioms MathIR.YM.WilsonTimeMomentCertificate.signedEnergy_threeTime_band_bound
#print axioms MathIR.YM.WilsonTimeMomentCertificate.signedEnergy_threeTime_band_bound_of_errors
#print axioms MathIR.YM.WilsonTimeMomentCertificate.signedEnergy_band_stepLoss

#print axioms MathIR.YM.WilsonTimeMomentCertificate.transitionObstructionTransfer_at_cutoff_pos
#print axioms MathIR.YM.WilsonTimeMomentCertificate.transitionObstructionTransfer_row_sum
#print axioms MathIR.YM.WilsonTimeMomentCertificate.transitionObstructionTransfer_modes
#print axioms MathIR.YM.WilsonTimeMomentCertificate.transitionObstruction_vacuum_band_eq_zero
#print axioms MathIR.YM.WilsonTimeMomentCertificate.transitionObstructionCutoffGram_eq
#print axioms MathIR.YM.WilsonTimeMomentCertificate.transitionObstructionGram_tendsto

#print axioms MathIR.YM.WilsonTimeMomentCertificate.signedEnergy_matched_threeTime_eventual_band

#print axioms MathIR.YM.WilsonTimeMomentCertificate.transitionObstruction_native_order

namespace MathIR.YM.WilsonTimeMomentCertificate.FiniteCoordinateWitness

open Matrix Polynomial

def A : Matrix (Fin 3) (Fin 3) ℚ := !![-1,0,0; 0,0,0; 0,0,1]

def B : Matrix (Fin 3) (Fin 3) ℚ := !![0,-1,0; -1,0,0; 0,0,0]

theorem sparse_A_charpoly : A.charpoly = X^3-X := by
  simp [A, Matrix.charpoly, Matrix.det_fin_three]
  ring

theorem sparse_B_charpoly : B.charpoly = X^3-X := by
  simp [B, Matrix.charpoly, Matrix.det_fin_three]
  ring

theorem sparse_signed_permutation_impossible (σ : Equiv.Perm (Fin 3))
    (s : Fin 3 → ℚ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    ¬ (∀ i j, B i j = s i * s j * A (σ i) (σ j)) := by
  intro h
  let i := σ.symm 0
  have hb (j : Fin 3) : B j j = 0 := by fin_cases j <;> rfl
  have he := h i i
  have hi : σ i = 0 := σ.apply_symm_apply 0
  rw [hb, hi] at he
  rcases hs i with hp | hn
  · norm_num [A, hp] at he
  · norm_num [A, hn] at he

theorem sparse_coordinate_moment_diff :
    A 0 0 = -1 ∧ B 0 0 = 0 ∧ (A^2) 0 0 = 1 ∧ (B^2) 0 0 = 1 := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [pow_two, Matrix.mul_apply, Fin.sum_univ_three]
    change (-1 : ℚ) * (-1) + 0 * 0 + 0 * 0 = 1
    norm_num
  · rw [pow_two, Matrix.mul_apply, Fin.sum_univ_three]
    change (0 : ℚ) * 0 + (-1) * (-1) + 0 * 0 = 1
    norm_num

#print axioms sparse_A_charpoly
#print axioms sparse_B_charpoly
#print axioms sparse_signed_permutation_impossible
#print axioms sparse_coordinate_moment_diff

end MathIR.YM.WilsonTimeMomentCertificate.FiniteCoordinateWitness

namespace MathIR.YM.WilsonTimeMomentCertificate.FiniteCoordinateWitness

open Polynomial MathIR.YM.WilsonTimeMomentCertificate

def scaledMoments (D : Matrix (Fin 3) (Fin 3) ℚ) (k : ℕ) : ℝ :=
  ((((1 / 2 : ℚ) • (D + 1)) ^ k) 0 0 : ℚ)

theorem sparse_same_spectrum_distinct_normalized_local_test :
    A.charpoly = B.charpoly ∧
      timeMomentPairing (scaledMoments A) 1 X = 0 ∧
      timeMomentPairing (scaledMoments B) 1 X = 1 / 2 := by
  refine ⟨sparse_A_charpoly.trans sparse_B_charpoly.symm, ?_, ?_⟩
  · norm_num [timeMomentPairing, scaledMoments, A, Matrix.one_apply]
  · norm_num [timeMomentPairing, scaledMoments, B, Matrix.one_apply]

#print axioms sparse_same_spectrum_distinct_normalized_local_test

end MathIR.YM.WilsonTimeMomentCertificate.FiniteCoordinateWitness
