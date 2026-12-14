/-
  MathIR/YM/PhysicalSixStapleMarginalBridge.lean
  ----------------------------------------------
  Exact Physical 6-Staple Wilson Marginal Effective Action `V_eff = V_elem + R_Λ`,
  Volume-Uniform Oscillation & Fluctuation-Response Hessian Bounds,
  Holley–Stroock Poincaré Transfer, and Intermediate-Coupling Margin Budget.

  Mathematical scope (exploratory_research — Yang–Mills Priority B constructive attack):
    Directly addresses Section 6 (Priority B) of `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md`
    by deriving the exact effective 6-staple marginal potential `V_eff = V_elem + R_Λ`
    from an actual finite-volume product Gibbs/Wilson Boltzmann measure on `Ω_int × Ω_ext`
    (integrating out exterior link variables `v ∈ Ω_ext`), and proving volume-uniform
    analytic estimates and Holley–Stroock Poincaré transfer theorems reusing
    `MathIR.YM.CoarseBlockHolleyStroockBridge` and
    `MathIR.YM.DobrushinUniformVolumePoincareBridge`:

    1. **Exact Marginal Effective Action Decomposition (`V_eff = V_elem + R_Λ`):**
       - `extCondZ`: exterior conditional partition function
         `Z_ext(u) = gibbsZ μ_ext (fun v => W_bdry u v + S_ext v) = ∫ v, exp (-W_bdry u v - S_ext v) ∂μ_ext`.
       - `remainderPotential`: exact renormalized remainder `R_Λ(u) = -log Z_ext(u)`.
       - `effectivePotential`: `V_eff(u) = V_elem(u) + R_Λ(u)`.
       - `exp_neg_effectivePotential_eq`, `exp_neg_effectivePotential_eq_integral`:
         exact factorization `exp (-V_eff u) = exp (-V_elem u) * Z_ext(u) = ∫ v, exp (-(V_elem u + W_bdry u v + S_ext v)) ∂μ_ext`.
       - `marginal_gibbsZ_eq_iterated_integral`, `marginal_gibbsExpect_eq_iterated_integral`:
         exact compatibility with the full finite-volume Gibbs measure on `Ω_int × Ω_ext`.

    2. **Volume-Uniform Oscillation Bound on `R_Λ` & 4D SU(2) Wilson Plaquette Instantiation:**
       - `remainderPotential_osc_le`: if `|W_bdry u v - W_bdry u' v| ≤ B_bdry` uniformly in `v`,
         then `|R_Λ u - R_Λ u'| ≤ B_bdry`, completely independent of `S_ext`, exterior lattice
         volume `|Λ|`, and exterior boundary conditions.
       - `remainderPotential_bounds_of_bdry_range`: if `w_min ≤ W_bdry ≤ w_max`, then
         `w_min - log Z_ext ≤ R_Λ u ≤ w_max - log Z_ext` (enclosure width `w_max - w_min`);
         the oscillation form `|R_Λ u - R_Λ u'| ≤ B_bdry` is `remainderPotential_osc_le`.
       - `wilson_remainderPotential_osc_le`: for 4D SU(2) Wilson boundary plaquettes
         `W_bdry u v = -(β / 2) * ∑ p ∈ P_bdry, plaq p u v` with `|plaq p u v| ≤ 2`,
         `∀ u u', |R_Λ u - R_Λ u'| ≤ 2 * |β| * P_bdry.card` (volume-uniform).

    3. **Exact Fluctuation-Response, Convexity of `log Z_ext`, Conditional Covariance & Uniform Hessian Bound:**
       - `logExtZ_midpoint_convex`, `remainderPotential_linear_midpoint_concave`:
         exact convexity of `t ↦ log Z_ext(t)` (and concavity of `R_Λ(t)`) via integral Cauchy–Schwarz.
       - `gibbsVariance_le_sq_bound`, `gibbsVariance_popoviciu`, `gibbsCov_sq_le`, `abs_gibbsCov_le`:
         volume-uniform conditional variance/covariance bounds `Var_{μ_ext}(A) ≤ M^2` and
         `|Cov_{μ_ext}(A, B)| ≤ M_A * M_B`.
       - `hasDerivAt_logExtZ_linear`, `hasDerivAt_gibbsExpect_linear`, `hessian_remainderPotential_bounds`:
         exact first and second derivatives `d/dt log Z_ext(t) = E_{μ_ext, t}[A]`,
         `d²/dt² log Z_ext(t) = Var_{μ_ext, t}(A)`, and `d²/dt² R_Λ(t) = -Var_{μ_ext, t}(A) ∈ [-M², 0]`
         (volume-uniform exterior Hessian renormalization bound).

    4. **Constructive Gibbs Probability Measure & Volume-Uniform Physical Holley–Stroock Poincaré Transfer:**
       - `gibbsMeasure`: constructive probability measure `μ.withDensity (exp(-V) / Z_V)`.
       - `physical_marginal_holley_stroock_poincare`: invokes `CoarseBlockHolleyStroock.holley_stroock_poincare`
         on `gibbsMeasure μ_int V_elem` with perturbation `R_Λ` to prove
         `Var_{μ_{V_eff}}(f) ≤ (C_elem * exp B_bdry) * E_{μ_{V_eff}}[Γ f]` uniformly in exterior volume.
       - `physical_marginal_wilson_poincare`: concrete 4D SU(2) Wilson specialization with
         `C_eff = C_elem * exp (2 * |β| * P_bdry.card)`.
       - `physical_marginal_dobrushin_uniform_gap`: combines `C_eff` with
         `DobrushinUniformVolumePoincare.dobrushin_l2_uniform_poincare_constant` to obtain a
         volume-uniform multi-block spectral gap `(1 - ρ)^2 / (C_elem * exp B_bdry) > 0`.

    5. **Quantitative Intermediate-Coupling Gap-Margin Budget Corollary:**
       - `holley_stroock_gap_margin_iff`, `holley_stroock_gap_margin_sufficient`,
         `holley_stroock_gap_margin_eroded`, `intermediate_coupling_budget_threshold`:
         exact threshold `B_max = log (1 + δ / Λ_target)` for `Λ_target = 139 / 54`, `δ = 7 / 250` (`0.028`),
         proving that `B ≤ 189 / 17564` (including strong coupling `|β| ≤ 1 / (200 * |P_bdry|)`)
         preserves the `139 / 54` gap uniformly in volume, while any `B ≥ 11 / 1000` (including naive
         oscillation bounds at intermediate coupling `β ≥ 1`) strictly erodes the margin, quantifying
         the exact regime where connected-cluster cancellation in `R_Λ` is mathematically necessary.

  what_it_does_not_establish:
    - Does not construct the concrete Haar measure on `SU(2)^|E|` or evaluate the elementary
      6-staple spectral gap `Λ_6 ≥ 139 / 54` (which is taken as the input `C_elem = 1 / Λ_6`
      from the elementary 6-staple analysis).
    - Does not prove connected-cluster cancellation bounds `osc(R_Λ) ≪ 2 * β * |P_bdry|` at
      intermediate coupling `β ~ 2` (in fact, Section 5 proves quantitatively that such cancellation
      is necessary once `2 * β * |P_bdry| ≥ 11 / 1000`).
    - Does not establish the continuum limit (`a → 0`), OS reflection positivity, or the 4D
      Yang–Mills mass gap.
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import MathIR.YM.CoarseBlockHolleyStroockBridge
import MathIR.YM.DobrushinUniformVolumePoincareBridge

open scoped BigOperators ENNReal
open MeasureTheory
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.DobrushinUniformVolumePoincare

namespace MathIR.YM.PhysicalSixStapleMarginal

-- ============================================================================
-- 1. Exact Marginal Effective Action Decomposition (V_eff = V_elem + R_Λ)
-- ============================================================================

section MarginalDecomposition

variable {Ω_int Ω_ext : Type*} [MeasurableSpace Ω_int] [MeasurableSpace Ω_ext]
variable (μ_int : Measure Ω_int) [IsProbabilityMeasure μ_int]
variable (μ_ext : Measure Ω_ext) [IsProbabilityMeasure μ_ext]

/-- Exterior conditional partition function obtained by integrating out the exterior
    link variables `v ∈ Ω_ext` at fixed interior configuration `u ∈ Ω_int`:
    `Z_ext(u) = ∫ v, exp (-(W_bdry u v + S_ext v)) ∂μ_ext`. -/
noncomputable def extCondZ (W_bdry : Ω_int → Ω_ext → ℝ) (S_ext : Ω_ext → ℝ) (u : Ω_int) : ℝ :=
  gibbsZ μ_ext (fun v => W_bdry u v + S_ext v)

/-- Exact renormalized remainder potential induced by integrating out exterior links:
    `R_Λ(u) = -log Z_ext(u)`. -/
noncomputable def remainderPotential
    (W_bdry : Ω_int → Ω_ext → ℝ) (S_ext : Ω_ext → ℝ) (u : Ω_int) : ℝ :=
  -Real.log (extCondZ μ_ext W_bdry S_ext u)

/-- Exact full effective potential on the interior 6-staple link space:
    `V_eff(u) = V_elem(u) + R_Λ(u)`. -/
noncomputable def effectivePotential
    (V_elem : Ω_int → ℝ) (W_bdry : Ω_int → Ω_ext → ℝ) (S_ext : Ω_ext → ℝ) (u : Ω_int) : ℝ :=
  V_elem u + remainderPotential μ_ext W_bdry S_ext u

omit [MeasurableSpace Ω_int] [IsProbabilityMeasure μ_ext] in
lemma extCondZ_eq_integral (W_bdry : Ω_int → Ω_ext → ℝ) (S_ext : Ω_ext → ℝ) (u : Ω_int) :
    extCondZ μ_ext W_bdry S_ext u = ∫ v, Real.exp (-W_bdry u v - S_ext v) ∂μ_ext := by
  unfold extCondZ gibbsZ
  congr 1
  funext v
  congr 1
  ring

omit [MeasurableSpace Ω_int] in
lemma extCondZ_bounds {W_bdry : Ω_int → Ω_ext → ℝ} {S_ext : Ω_ext → ℝ} {u : Ω_int} {m M : ℝ}
    (hmeas : AEStronglyMeasurable (fun v => W_bdry u v + S_ext v) μ_ext)
    (hlo : ∀ v, m ≤ W_bdry u v + S_ext v) (hhi : ∀ v, W_bdry u v + S_ext v ≤ M) :
    Real.exp (-M) ≤ extCondZ μ_ext W_bdry S_ext u ∧
      extCondZ μ_ext W_bdry S_ext u ≤ Real.exp (-m) :=
  gibbsZ_bounds μ_ext hmeas hlo hhi

omit [MeasurableSpace Ω_int] in
lemma extCondZ_pos {W_bdry : Ω_int → Ω_ext → ℝ} {S_ext : Ω_ext → ℝ} {u : Ω_int} {m M : ℝ}
    (hmeas : AEStronglyMeasurable (fun v => W_bdry u v + S_ext v) μ_ext)
    (hlo : ∀ v, m ≤ W_bdry u v + S_ext v) (hhi : ∀ v, W_bdry u v + S_ext v ≤ M) :
    0 < extCondZ μ_ext W_bdry S_ext u :=
  gibbsZ_pos μ_ext hmeas hlo hhi

omit [MeasurableSpace Ω_int] [IsProbabilityMeasure μ_ext] in
/-- **Exact Marginal Boltzmann Factorization:**
    `exp (-V_eff u) = exp (-V_elem u) * Z_ext(u)` holds identically whenever `Z_ext(u) > 0`. -/
theorem exp_neg_effectivePotential_eq
    {V_elem : Ω_int → ℝ} {W_bdry : Ω_int → Ω_ext → ℝ} {S_ext : Ω_ext → ℝ} {u : Ω_int}
    (hZ : 0 < extCondZ μ_ext W_bdry S_ext u) :
    Real.exp (-effectivePotential μ_ext V_elem W_bdry S_ext u) =
      Real.exp (-V_elem u) * extCondZ μ_ext W_bdry S_ext u := by
  unfold effectivePotential remainderPotential
  have hneg : -(V_elem u + -Real.log (extCondZ μ_ext W_bdry S_ext u)) =
      -V_elem u + Real.log (extCondZ μ_ext W_bdry S_ext u) := by ring
  rw [hneg, Real.exp_add, Real.exp_log hZ]

omit [MeasurableSpace Ω_int] [IsProbabilityMeasure μ_ext] in
/-- **Exact Marginal Gibbs Weight as Exterior Integral:**
    `exp (-V_eff u) = ∫ v, exp (-(V_elem u + W_bdry u v + S_ext v)) ∂μ_ext`. -/
theorem exp_neg_effectivePotential_eq_integral
    {V_elem : Ω_int → ℝ} {W_bdry : Ω_int → Ω_ext → ℝ} {S_ext : Ω_ext → ℝ} {u : Ω_int}
    (hZ : 0 < extCondZ μ_ext W_bdry S_ext u) :
    Real.exp (-effectivePotential μ_ext V_elem W_bdry S_ext u) =
      ∫ v, Real.exp (-(V_elem u + W_bdry u v + S_ext v)) ∂μ_ext := by
  rw [exp_neg_effectivePotential_eq μ_ext hZ, extCondZ, gibbsZ, ← integral_const_mul]
  congr 1
  funext v
  rw [← Real.exp_add]
  congr 1
  ring

omit [IsProbabilityMeasure μ_int] [IsProbabilityMeasure μ_ext] in
/-- **Exact Full-Volume Partition Function Compatibility:**
    The partition function of `V_eff` under `μ_int` equals the iterated full-volume
    partition function on `Ω_int × Ω_ext`. -/
theorem marginal_gibbsZ_eq_iterated_integral
    {V_elem : Ω_int → ℝ} {W_bdry : Ω_int → Ω_ext → ℝ} {S_ext : Ω_ext → ℝ}
    (hZ : ∀ u, 0 < extCondZ μ_ext W_bdry S_ext u) :
    gibbsZ μ_int (effectivePotential μ_ext V_elem W_bdry S_ext) =
      ∫ u, (∫ v, Real.exp (-(V_elem u + W_bdry u v + S_ext v)) ∂μ_ext) ∂μ_int := by
  unfold gibbsZ
  congr 1
  funext u
  exact exp_neg_effectivePotential_eq_integral μ_ext (hZ u)

omit [IsProbabilityMeasure μ_int] [IsProbabilityMeasure μ_ext] in
/-- **Exact Marginal Expectation Compatibility:**
    Expectation of any interior observable `f : Ω_int → ℝ` under `V_eff` equals its
    iterated-integral expectation under the full finite-volume Gibbs weight
    `exp (-(V_elem u + W_bdry u v + S_ext v))`. -/
theorem marginal_gibbsExpect_eq_iterated_integral
    {V_elem : Ω_int → ℝ} {W_bdry : Ω_int → Ω_ext → ℝ} {S_ext : Ω_ext → ℝ}
    (hZ : ∀ u, 0 < extCondZ μ_ext W_bdry S_ext u) (f : Ω_int → ℝ) :
    gibbsExpect μ_int (effectivePotential μ_ext V_elem W_bdry S_ext) f =
      (∫ u, f u * (∫ v, Real.exp (-(V_elem u + W_bdry u v + S_ext v)) ∂μ_ext) ∂μ_int) /
        (∫ u, (∫ v, Real.exp (-(V_elem u + W_bdry u v + S_ext v)) ∂μ_ext) ∂μ_int) := by
  unfold gibbsExpect
  rw [marginal_gibbsZ_eq_iterated_integral μ_int μ_ext hZ]
  congr 1
  congr 1
  funext u
  rw [exp_neg_effectivePotential_eq_integral μ_ext (hZ u)]

end MarginalDecomposition

-- ============================================================================
-- 2. Volume-Uniform Oscillation Bound on R_Λ & 4D SU(2) Wilson Instantiation
-- ============================================================================

section VolumeUniformOscillation

variable {Ω_int Ω_ext : Type*} [MeasurableSpace Ω_ext]
variable (μ_ext : Measure Ω_ext)

/-- **Volume-Uniform Oscillation Bound on `R_Λ`:**
    If `|W_bdry u v - W_bdry u' v| ≤ B_bdry` uniformly in `v ∈ Ω_ext`, then
    `|R_Λ u - R_Λ u'| ≤ B_bdry` for all `u, u' ∈ Ω_int` — strictly independent of
    `S_ext`, exterior lattice volume `|Λ|`, and exterior boundary conditions! -/
theorem remainderPotential_osc_le
    {W_bdry : Ω_int → Ω_ext → ℝ} {S_ext : Ω_ext → ℝ} {B_bdry : ℝ}
    (hint : ∀ u, Integrable (fun v => Real.exp (-(W_bdry u v + S_ext v))) μ_ext)
    (hZ : ∀ u, 0 < extCondZ μ_ext W_bdry S_ext u)
    (hB : ∀ u u' v, |W_bdry u v - W_bdry u' v| ≤ B_bdry)
    (u u' : Ω_int) :
    |remainderPotential μ_ext W_bdry S_ext u - remainderPotential μ_ext W_bdry S_ext u'| ≤
      B_bdry := by
  have hone_side : ∀ a b : Ω_int,
      remainderPotential μ_ext W_bdry S_ext a - remainderPotential μ_ext W_bdry S_ext b ≤
        B_bdry := by
    intro a b
    have hpt : ∀ v, Real.exp (-(W_bdry b v + S_ext v)) ≤
        Real.exp B_bdry * Real.exp (-(W_bdry a v + S_ext v)) := by
      intro v
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hab := (abs_le.mp (hB a b v)).2
      linarith
    have hint_rhs : Integrable
        (fun v => Real.exp B_bdry * Real.exp (-(W_bdry a v + S_ext v))) μ_ext :=
      (hint a).const_mul (Real.exp B_bdry)
    have hZ_le : extCondZ μ_ext W_bdry S_ext b ≤
        Real.exp B_bdry * extCondZ μ_ext W_bdry S_ext a := by
      unfold extCondZ gibbsZ
      have hm := integral_mono (hint b) hint_rhs hpt
      rwa [integral_const_mul] at hm
    have hlog := Real.log_le_log (hZ b) hZ_le
    rw [Real.log_mul (ne_of_gt (Real.exp_pos B_bdry)) (ne_of_gt (hZ a)), Real.log_exp] at hlog
    unfold remainderPotential
    linarith
  exact abs_le.mpr ⟨by linarith [hone_side u' u], hone_side u u'⟩

/-- **Constructive Pointwise Enclosure of `R_Λ` from Boundary-Interaction Range:**
    If `w_min ≤ W_bdry u v ≤ w_max` uniformly in `(u, v)`, then `R_Λ` is enclosed between
    `w_min - log Z_ext⁰` and `w_max - log Z_ext⁰`, whose width is `w_max - w_min` (sharp,
    with zero factor-of-2 loss and `S_ext` cancelled in the width). -/
theorem remainderPotential_bounds_of_bdry_range
    {W_bdry : Ω_int → Ω_ext → ℝ} {S_ext : Ω_ext → ℝ} {w_min w_max : ℝ}
    (hint : ∀ u, Integrable (fun v => Real.exp (-(W_bdry u v + S_ext v))) μ_ext)
    (hint0 : Integrable (fun v => Real.exp (-S_ext v)) μ_ext)
    (hZ : ∀ u, 0 < extCondZ μ_ext W_bdry S_ext u)
    (hZ0 : 0 < gibbsZ μ_ext S_ext)
    (hlo : ∀ u v, w_min ≤ W_bdry u v) (hhi : ∀ u v, W_bdry u v ≤ w_max) (u : Ω_int) :
    w_min - Real.log (gibbsZ μ_ext S_ext) ≤ remainderPotential μ_ext W_bdry S_ext u ∧
      remainderPotential μ_ext W_bdry S_ext u ≤ w_max - Real.log (gibbsZ μ_ext S_ext) := by
  have hZ_lo : Real.exp (-w_max) * gibbsZ μ_ext S_ext ≤ extCondZ μ_ext W_bdry S_ext u := by
    unfold extCondZ gibbsZ
    rw [← integral_const_mul]
    refine integral_mono (hint0.const_mul (Real.exp (-w_max))) (hint u) fun v => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hhi u v])
  have hZ_hi : extCondZ μ_ext W_bdry S_ext u ≤ Real.exp (-w_min) * gibbsZ μ_ext S_ext := by
    unfold extCondZ gibbsZ
    rw [← integral_const_mul]
    refine integral_mono (hint u) (hint0.const_mul (Real.exp (-w_min))) fun v => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hlo u v])
  have hlog_lo := Real.log_le_log (mul_pos (Real.exp_pos (-w_max)) hZ0) hZ_lo
  have hlog_hi := Real.log_le_log (hZ u) hZ_hi
  rw [Real.log_mul (ne_of_gt (Real.exp_pos (-w_max))) (ne_of_gt hZ0), Real.log_exp] at hlog_lo
  rw [Real.log_mul (ne_of_gt (Real.exp_pos (-w_min))) (ne_of_gt hZ0), Real.log_exp] at hlog_hi
  unfold remainderPotential
  exact ⟨by linarith, by linarith⟩

/-- **Sharp `sInf`/`sSup` Enclosure from Any Oscillation Bound:**
    If `Ω_int` is nonempty and `∀ u u', |R u - R u'| ≤ B`, then `R` lies in `[m, M]`
    with `M - m ≤ B` (exact width, no factor-of-2 loss). -/
lemma range_bounds_of_osc [Nonempty Ω_int] {R : Ω_int → ℝ} {B : ℝ}
    (hosc : ∀ u u', |R u - R u'| ≤ B) :
    ∃ m M : ℝ, (∀ u, m ≤ R u) ∧ (∀ u, R u ≤ M) ∧ M - m ≤ B := by
  obtain ⟨u₀⟩ := ‹Nonempty Ω_int›
  have hne : (Set.range R).Nonempty := ⟨R u₀, u₀, rfl⟩
  have hbdd_lo : BddBelow (Set.range R) :=
    ⟨R u₀ - B, by rintro _ ⟨u, rfl⟩; linarith [(abs_le.mp (hosc u₀ u)).2]⟩
  have hbdd_hi : BddAbove (Set.range R) :=
    ⟨R u₀ + B, by rintro _ ⟨u, rfl⟩; linarith [(abs_le.mp (hosc u u₀)).2]⟩
  refine ⟨sInf (Set.range R), sSup (Set.range R), ?_, ?_, ?_⟩
  · intro u; exact csInf_le hbdd_lo ⟨u, rfl⟩
  · intro u; exact le_csSup hbdd_hi ⟨u, rfl⟩
  · have hsub : ∀ u', sSup (Set.range R) - B ≤ R u' := by
      intro u'
      have hsup : sSup (Set.range R) ≤ R u' + B := by
        refine csSup_le hne ?_
        rintro _ ⟨u, rfl⟩
        linarith [(abs_le.mp (hosc u u')).2]
      linarith
    have hinf : sSup (Set.range R) - B ≤ sInf (Set.range R) := by
      refine le_csInf hne ?_
      rintro _ ⟨u', rfl⟩
      exact hsub u'
    linarith

/-- 4D SU(2) Wilson boundary-plaquette interaction:
    `W_bdry(u, v) = -(β / 2) * ∑ p ∈ P_bdry, ReTr(U_p(u, v))`. -/
noncomputable def wilsonBdryAction {ι : Type*} (P_bdry : Finset ι) (β : ℝ)
    (plaq : ι → Ω_int → Ω_ext → ℝ) (u : Ω_int) (v : Ω_ext) : ℝ :=
  -(β / 2) * ∑ p ∈ P_bdry, plaq p u v

omit [MeasurableSpace Ω_ext] in
lemma abs_wilsonBdryAction_le {ι : Type*} (P_bdry : Finset ι) (β : ℝ)
    {plaq : ι → Ω_int → Ω_ext → ℝ}
    (hplaq : ∀ p ∈ P_bdry, ∀ u v, |plaq p u v| ≤ 2) (u : Ω_int) (v : Ω_ext) :
    |wilsonBdryAction P_bdry β plaq u v| ≤ |β| * (P_bdry.card : ℝ) := by
  unfold wilsonBdryAction
  rw [abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsum : |∑ p ∈ P_bdry, plaq p u v| ≤ 2 * (P_bdry.card : ℝ) := by
    calc
      |∑ p ∈ P_bdry, plaq p u v|
          ≤ ∑ p ∈ P_bdry, |plaq p u v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ P_bdry, (2 : ℝ) := Finset.sum_le_sum fun p hp => hplaq p hp u v
      _ = 2 * (P_bdry.card : ℝ) := by simp [mul_comm]
  calc
    |β| / 2 * |∑ p ∈ P_bdry, plaq p u v|
        ≤ |β| / 2 * (2 * (P_bdry.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = |β| * (P_bdry.card : ℝ) := by ring

/-- **4D SU(2) Wilson Volume-Uniform Remainder Oscillation Bound:**
    For boundary plaquettes `P_bdry` with `|ReTr(U_p)| ≤ 2`, the exact exterior
    renormalization `R_Λ` satisfies `|R_Λ u - R_Λ u'| ≤ 2 * |β| * |P_bdry|` for ALL
    exterior lattice volumes `Λ` and ALL exterior boundary conditions. -/
theorem wilson_remainderPotential_osc_le {ι : Type*} (P_bdry : Finset ι) (β : ℝ)
    {plaq : ι → Ω_int → Ω_ext → ℝ} {S_ext : Ω_ext → ℝ}
    (hplaq : ∀ p ∈ P_bdry, ∀ u v, |plaq p u v| ≤ 2)
    (hint : ∀ u, Integrable (fun v =>
      Real.exp (-(wilsonBdryAction P_bdry β plaq u v + S_ext v))) μ_ext)
    (hZ : ∀ u, 0 < extCondZ μ_ext (wilsonBdryAction P_bdry β plaq) S_ext u)
    (u u' : Ω_int) :
    |remainderPotential μ_ext (wilsonBdryAction P_bdry β plaq) S_ext u -
      remainderPotential μ_ext (wilsonBdryAction P_bdry β plaq) S_ext u'| ≤
        2 * |β| * (P_bdry.card : ℝ) := by
  refine remainderPotential_osc_le μ_ext hint hZ ?_ u u'
  intro a b v
  have ha := abs_wilsonBdryAction_le P_bdry β hplaq a v
  have hb := abs_wilsonBdryAction_le P_bdry β hplaq b v
  calc
    |wilsonBdryAction P_bdry β plaq a v - wilsonBdryAction P_bdry β plaq b v|
        ≤ |wilsonBdryAction P_bdry β plaq a v| + |wilsonBdryAction P_bdry β plaq b v| :=
          abs_sub _ _
    _ ≤ |β| * (P_bdry.card : ℝ) + |β| * (P_bdry.card : ℝ) := add_le_add ha hb
    _ = 2 * |β| * (P_bdry.card : ℝ) := by ring

end VolumeUniformOscillation

-- ============================================================================
-- 3. Exact Fluctuation-Response, Convexity of log Z_ext & Uniform Hessian Bound
-- ============================================================================

section FluctuationResponse

variable {Ω_ext : Type*} [MeasurableSpace Ω_ext]
variable (μ_ext : Measure Ω_ext) [IsProbabilityMeasure μ_ext]

omit [IsProbabilityMeasure μ_ext] in
/-- Elementary integral Cauchy–Schwarz inequality for functions `f, g : Ω_ext → ℝ`
    with integrable `f^2`, `g^2`, and `f * g`. -/
lemma integral_mul_sq_le {f g : Ω_ext → ℝ}
    (hf2 : Integrable (fun v => (f v) ^ 2) μ_ext)
    (hg2 : Integrable (fun v => (g v) ^ 2) μ_ext)
    (hfg : Integrable (fun v => f v * g v) μ_ext) :
    (∫ v, f v * g v ∂μ_ext) ^ 2 ≤
      (∫ v, (f v) ^ 2 ∂μ_ext) * (∫ v, (g v) ^ 2 ∂μ_ext) := by
  set a : ℝ := ∫ v, (f v) ^ 2 ∂μ_ext
  set b : ℝ := ∫ v, f v * g v ∂μ_ext
  set d : ℝ := ∫ v, (g v) ^ 2 ∂μ_ext
  have hquad : ∀ s : ℝ, 0 ≤ a + 2 * s * b + s ^ 2 * d := by
    intro s
    have h0 : 0 ≤ ∫ v, (f v + s * g v) ^ 2 ∂μ_ext :=
      integral_nonneg fun v => sq_nonneg _
    have hexp : (fun v => (f v + s * g v) ^ 2) =
        fun v => ((f v) ^ 2 + (2 * s) * (f v * g v)) + s ^ 2 * (g v) ^ 2 := by
      funext v; ring
    rw [hexp] at h0
    have h1 : Integrable (fun v => (2 * s) * (f v * g v)) μ_ext := hfg.const_mul (2 * s)
    have h2 : Integrable (fun v => (f v) ^ 2 + (2 * s) * (f v * g v)) μ_ext := hf2.add h1
    have h3 : Integrable (fun v => s ^ 2 * (g v) ^ 2) μ_ext := hg2.const_mul (s ^ 2)
    rw [integral_add h2 h3, integral_add hf2 h1, integral_const_mul, integral_const_mul] at h0
    linarith
  have hd_nn : 0 ≤ d := integral_nonneg fun v => sq_nonneg _
  rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
  · have hb0 : b = 0 := by
      by_contra hne
      have hs := hquad (-(a + 1) / (2 * b))
      rw [← hd0, mul_zero, add_zero] at hs
      have hcancel : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by field_simp [hne]
      linarith
    rw [hb0, ← hd0]
    norm_num
  · have hs := hquad (-b / d)
    have hsimp : a + 2 * (-b / d) * b + (-b / d) ^ 2 * d = (a * d - b ^ 2) / d := by
      field_simp [ne_of_gt hd_pos]; ring
    rw [hsimp] at hs
    have hnum : 0 ≤ a * d - b ^ 2 := by
      have hmul := mul_nonneg hs (le_of_lt hd_pos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hd_pos)] at hmul
    linarith

/-- One-parameter linear-coupling exterior log-partition function:
    `logExtZ μ_ext A S_ext t = log (∫ v, exp (t * A v - S_ext v) ∂μ_ext)`. -/
noncomputable def logExtZ (A S_ext : Ω_ext → ℝ) (t : ℝ) : ℝ :=
  Real.log (gibbsZ μ_ext (fun v => -(t * A v) + S_ext v))

/-- **Exact Midpoint Convexity of `log Z_ext(t)` (Hölder / Cauchy–Schwarz):**
    For any measurable bounded coupling observable `A` and arbitrary bounded exterior
    action `S_ext`, `log Z_ext` is midpoint-convex in `t` (hence `R_Λ = -log Z_ext`
    is midpoint-concave in linear couplings). -/
theorem logExtZ_midpoint_convex {A S_ext : Ω_ext → ℝ} {M m_S M_S : ℝ}
    (hA_meas : AEStronglyMeasurable A μ_ext) (hS_meas : AEStronglyMeasurable S_ext μ_ext)
    (hA_bdd : ∀ v, |A v| ≤ M)
    (hS_lo : ∀ v, m_S ≤ S_ext v) (hS_hi : ∀ v, S_ext v ≤ M_S)
    (t₁ t₂ : ℝ) :
    logExtZ μ_ext A S_ext ((t₁ + t₂) / 2) ≤
      (logExtZ μ_ext A S_ext t₁ + logExtZ μ_ext A S_ext t₂) / 2 := by
  have hM : 0 ≤ M := by
    by_cases hne : Nonempty Ω_ext
    · obtain ⟨v₀⟩ := hne; exact le_trans (abs_nonneg _) (hA_bdd v₀)
    · exfalso
      haveI : IsEmpty Ω_ext := not_nonempty_iff.mp hne
      have hμ1 : μ_ext Set.univ = 1 := measure_univ
      rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty] at hμ1
      exact zero_ne_one hμ1
  have hV_props : ∀ t : ℝ,
      AEStronglyMeasurable (fun v => -(t * A v) + S_ext v) μ_ext ∧
      (∀ v, -(|t| * M) + m_S ≤ -(t * A v) + S_ext v) ∧
      (∀ v, -(t * A v) + S_ext v ≤ |t| * M + M_S) := by
    intro t
    refine ⟨(hA_meas.const_mul t).neg.add hS_meas, fun v => ?_, fun v => ?_⟩
    · have h1 : |t * A v| ≤ |t| * M := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA_bdd v) (abs_nonneg t)
      linarith [(abs_le.mp h1).2, hS_lo v]
    · have h1 : |t * A v| ≤ |t| * M := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA_bdd v) (abs_nonneg t)
      linarith [(abs_le.mp h1).1, hS_hi v]
  have hZ_pos : ∀ t : ℝ, 0 < gibbsZ μ_ext (fun v => -(t * A v) + S_ext v) := by
    intro t
    obtain ⟨hm, hlo, hhi⟩ := hV_props t
    exact gibbsZ_pos μ_ext hm hlo hhi
  have hint : ∀ t : ℝ, Integrable (fun v => Real.exp (-(-(t * A v) + S_ext v))) μ_ext := by
    intro t
    obtain ⟨hm, hlo, hhi⟩ := hV_props t
    exact integrable_gibbsWeight μ_ext hm hlo hhi
  set f₁ : Ω_ext → ℝ := fun v => Real.exp ((t₁ * A v - S_ext v) / 2)
  set f₂ : Ω_ext → ℝ := fun v => Real.exp ((t₂ * A v - S_ext v) / 2)
  have hf1_sq : (fun v => (f₁ v) ^ 2) = fun v => Real.exp (-(-(t₁ * A v) + S_ext v)) := by
    funext v; simp only [f₁, sq, ← Real.exp_add]; congr 1; ring
  have hf2_sq : (fun v => (f₂ v) ^ 2) = fun v => Real.exp (-(-(t₂ * A v) + S_ext v)) := by
    funext v; simp only [f₂, sq, ← Real.exp_add]; congr 1; ring
  have hf12 : (fun v => f₁ v * f₂ v) =
      fun v => Real.exp (-(-(((t₁ + t₂) / 2) * A v) + S_ext v)) := by
    funext v; simp only [f₁, f₂, ← Real.exp_add]; congr 1; ring
  have hcs := integral_mul_sq_le μ_ext
    (hf1_sq ▸ hint t₁) (hf2_sq ▸ hint t₂) (hf12 ▸ hint ((t₁ + t₂) / 2))
  rw [hf1_sq, hf2_sq, hf12] at hcs
  change (gibbsZ μ_ext (fun v => -(((t₁ + t₂) / 2) * A v) + S_ext v)) ^ 2 ≤
    gibbsZ μ_ext (fun v => -(t₁ * A v) + S_ext v) *
      gibbsZ μ_ext (fun v => -(t₂ * A v) + S_ext v) at hcs
  have hlog := Real.log_le_log (sq_pos_of_pos (hZ_pos ((t₁ + t₂) / 2))) hcs
  rw [Real.log_pow, Real.log_mul (ne_of_gt (hZ_pos t₁)) (ne_of_gt (hZ_pos t₂))] at hlog
  unfold logExtZ
  push_cast at hlog
  linarith

/-- **Midpoint Concavity of `R_Λ(t) = -log Z_ext(t)` in Linear Couplings.** -/
theorem remainderPotential_linear_midpoint_concave {A S_ext : Ω_ext → ℝ} {M m_S M_S : ℝ}
    (hA_meas : AEStronglyMeasurable A μ_ext) (hS_meas : AEStronglyMeasurable S_ext μ_ext)
    (hA_bdd : ∀ v, |A v| ≤ M)
    (hS_lo : ∀ v, m_S ≤ S_ext v) (hS_hi : ∀ v, S_ext v ≤ M_S)
    (t₁ t₂ : ℝ) :
    ((-logExtZ μ_ext A S_ext t₁) + (-logExtZ μ_ext A S_ext t₂)) / 2 ≤
      -logExtZ μ_ext A S_ext ((t₁ + t₂) / 2) := by
  have h := logExtZ_midpoint_convex μ_ext hA_meas hS_meas hA_bdd hS_lo hS_hi t₁ t₂
  linarith

/-- Conditional covariance under the Gibbs-perturbed exterior measure `μ_{V_ext}`:
    `Cov_{V_ext}(A, B) = E_{V_ext}[(A - E_{V_ext}[A]) * (B - E_{V_ext}[B])]`. -/
noncomputable def gibbsCov (V A B : Ω_ext → ℝ) : ℝ :=
  gibbsExpect μ_ext V (fun v => (A v - gibbsExpect μ_ext V A) * (B v - gibbsExpect μ_ext V B))

omit [IsProbabilityMeasure μ_ext] in
lemma gibbsCov_self (V A : Ω_ext → ℝ) :
    gibbsCov μ_ext V A A = gibbsVariance μ_ext V A := by
  unfold gibbsCov gibbsVariance
  congr 1; funext v; ring

/-- **Volume-Uniform Conditional Variance Bound (`Var_{μ_ext}(A) ≤ M^2`):**
    For ANY bounded measurable exterior potential `V_ext` (arbitrarily large exterior
    lattice `Λ` and boundary conditions), if `|A v| ≤ M` everywhere, then
    `Var_{μ_{V_ext}}(A) ≤ M ^ 2`. -/
theorem gibbsVariance_le_sq_bound {V A : Ω_ext → ℝ} {m M_V M_A : ℝ}
    (hV_meas : AEStronglyMeasurable V μ_ext)
    (hV_lo : ∀ v, m ≤ V v) (hV_hi : ∀ v, V v ≤ M_V)
    (hA_meas : AEStronglyMeasurable A μ_ext)
    (hA_bdd : ∀ v, |A v| ≤ M_A) :
    gibbsVariance μ_ext V A ≤ M_A ^ 2 := by
  have hA_int : Integrable A μ_ext :=
    (integrable_const M_A).mono' hA_meas (Filter.Eventually.of_forall fun v => by
      simpa [Real.norm_eq_abs] using hA_bdd v)
  have hA2_int : Integrable (fun v => (A v) ^ 2) μ_ext :=
    (integrable_const (M_A ^ 2)).mono' (hA_meas.pow 2) (Filter.Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := hA_bdd v
      have h2 := sq_le_sq.mpr (le_trans h1 (le_abs_self M_A))
      simpa using h2)
  have hvar := gibbsVariance_le_sq_sub μ_ext hV_meas hV_lo hV_hi A 0 hA_int hA2_int
  have hZ_pos := gibbsZ_pos μ_ext hV_meas hV_lo hV_hi
  have hle : gibbsExpect μ_ext V (fun v => (A v - 0) ^ 2) ≤ gibbsExpect μ_ext V (fun _ => M_A ^ 2) := by
    unfold gibbsExpect
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
    refine integral_mono
      (integrable_mul_gibbsWeight μ_ext hV_meas hV_lo hV_hi (by simpa using hA2_int))
      (integrable_mul_gibbsWeight μ_ext hV_meas hV_lo hV_hi (integrable_const (M_A ^ 2)))
      fun v => mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos (-V v)))
    simp only [sub_zero]
    have h1 := hA_bdd v
    have h2 := sq_le_sq.mpr (le_trans h1 (le_abs_self M_A))
    simpa using h2
  rw [gibbsExpect_const μ_ext hV_meas hV_lo hV_hi (M_A ^ 2)] at hle
  exact le_trans hvar hle

/-- **Popoviciu's Sharp Conditional Variance Bound:**
    If `a ≤ A v ≤ b` everywhere, then `Var_{μ_{V_ext}}(A) ≤ ((b - a) / 2) ^ 2`,
    uniformly in `V_ext` and exterior volume. -/
theorem gibbsVariance_popoviciu {V A : Ω_ext → ℝ} {m M_V a b : ℝ}
    (hV_meas : AEStronglyMeasurable V μ_ext)
    (hV_lo : ∀ v, m ≤ V v) (hV_hi : ∀ v, V v ≤ M_V)
    (hA_meas : AEStronglyMeasurable A μ_ext)
    (hA_lo : ∀ v, a ≤ A v) (hA_hi : ∀ v, A v ≤ b) :
    gibbsVariance μ_ext V A ≤ ((b - a) / 2) ^ 2 := by
  set c : ℝ := (a + b) / 2
  set r : ℝ := (b - a) / 2
  have hbound : ∀ v, |A v - c| ≤ r := fun v =>
    abs_le.mpr ⟨by dsimp only [c, r]; linarith [hA_lo v], by dsimp only [c, r]; linarith [hA_hi v]⟩
  have hA_int : Integrable A μ_ext := by
    have hM : ∀ v, ‖A v‖ ≤ max |a| |b| := fun v => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [hA_lo v, neg_abs_le a, le_max_left |a| |b|],
        by linarith [hA_hi v, le_abs_self b, le_max_right |a| |b|]⟩
    exact (integrable_const (max |a| |b|)).mono' hA_meas (Filter.Eventually.of_forall hM)
  have hAc2_int : Integrable (fun v => (A v - c) ^ 2) μ_ext :=
    (integrable_const (r ^ 2)).mono' ((hA_meas.sub aestronglyMeasurable_const).pow 2)
      (Filter.Eventually.of_forall fun v => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 := sq_le_sq.mpr (le_trans (hbound v) (le_abs_self r))
        simpa using h1)
  have hA2_int : Integrable (fun v => (A v) ^ 2) μ_ext := by
    have hexp : (fun v => (A v) ^ 2) = fun v => ((A v - c) ^ 2 + (2 * c) * A v) - c ^ 2 := by
      funext v; ring
    rw [hexp]
    exact (hAc2_int.add (hA_int.const_mul (2 * c))).sub (integrable_const (c ^ 2))
  have hvar := gibbsVariance_le_sq_sub μ_ext hV_meas hV_lo hV_hi A c hA_int hA2_int
  have hZ_pos := gibbsZ_pos μ_ext hV_meas hV_lo hV_hi
  have hle : gibbsExpect μ_ext V (fun v => (A v - c) ^ 2) ≤ gibbsExpect μ_ext V (fun _ => r ^ 2) := by
    unfold gibbsExpect
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
    refine integral_mono
      (integrable_mul_gibbsWeight μ_ext hV_meas hV_lo hV_hi hAc2_int)
      (integrable_mul_gibbsWeight μ_ext hV_meas hV_lo hV_hi (integrable_const (r ^ 2)))
      fun v => mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos (-V v)))
    have h1 := sq_le_sq.mpr (le_trans (hbound v) (le_abs_self r))
    simpa using h1
  rw [gibbsExpect_const μ_ext hV_meas hV_lo hV_hi (r ^ 2)] at hle
  exact le_trans hvar hle

/-- **Cauchy–Schwarz Inequality for Gibbs Conditional Covariance:**
    `(Cov_{V}(A, B))^2 ≤ Var_{V}(A) * Var_{V}(B)`. -/
theorem gibbsCov_sq_le {V A B : Ω_ext → ℝ} {m M_V M_A M_B : ℝ}
    (hV_meas : AEStronglyMeasurable V μ_ext)
    (hV_lo : ∀ v, m ≤ V v) (hV_hi : ∀ v, V v ≤ M_V)
    (hA_meas : AEStronglyMeasurable A μ_ext) (hA_bdd : ∀ v, |A v| ≤ M_A)
    (hB_meas : AEStronglyMeasurable B μ_ext) (hB_bdd : ∀ v, |B v| ≤ M_B) :
    (gibbsCov μ_ext V A B) ^ 2 ≤ gibbsVariance μ_ext V A * gibbsVariance μ_ext V B := by
  have hZ_pos := gibbsZ_pos μ_ext hV_meas hV_lo hV_hi
  have hZ_ne : gibbsZ μ_ext V ≠ 0 := ne_of_gt hZ_pos
  set μA := gibbsExpect μ_ext V A
  set μB := gibbsExpect μ_ext V B
  set f : Ω_ext → ℝ := fun v => (A v - μA) * Real.sqrt (Real.exp (-V v))
  set g : Ω_ext → ℝ := fun v => (B v - μB) * Real.sqrt (Real.exp (-V v))
  have hf2_eq : (fun v => (f v) ^ 2) = fun v => (A v - μA) ^ 2 * Real.exp (-V v) := by
    funext v; simp only [f, mul_pow, Real.sq_sqrt (le_of_lt (Real.exp_pos (-V v)))]
  have hg2_eq : (fun v => (g v) ^ 2) = fun v => (B v - μB) ^ 2 * Real.exp (-V v) := by
    funext v; simp only [g, mul_pow, Real.sq_sqrt (le_of_lt (Real.exp_pos (-V v)))]
  have hfg_eq : (fun v => f v * g v) =
      fun v => ((A v - μA) * (B v - μB)) * Real.exp (-V v) := by
    funext v
    have hsq : Real.sqrt (Real.exp (-V v)) * Real.sqrt (Real.exp (-V v)) = Real.exp (-V v) :=
      Real.mul_self_sqrt (le_of_lt (Real.exp_pos (-V v)))
    calc
      ((A v - μA) * Real.sqrt (Real.exp (-V v))) * ((B v - μB) * Real.sqrt (Real.exp (-V v)))
          = ((A v - μA) * (B v - μB)) *
              (Real.sqrt (Real.exp (-V v)) * Real.sqrt (Real.exp (-V v))) := by ring
      _ = ((A v - μA) * (B v - μB)) * Real.exp (-V v) := by rw [hsq]
  have hAc_bdd : ∀ v, |A v - μA| ≤ M_A + |μA| := fun v =>
    le_trans (abs_sub _ _) (by linarith [hA_bdd v])
  have hBc_bdd : ∀ v, |B v - μB| ≤ M_B + |μB| := fun v =>
    le_trans (abs_sub _ _) (by linarith [hB_bdd v])
  have hAc2_int : Integrable (fun v => (A v - μA) ^ 2) μ_ext :=
    (integrable_const ((M_A + |μA|) ^ 2)).mono'
      ((hA_meas.sub aestronglyMeasurable_const).pow 2)
      (Filter.Eventually.of_forall fun v => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 := sq_le_sq.mpr (le_trans (hAc_bdd v) (le_abs_self _))
        simpa using h1)
  have hBc2_int : Integrable (fun v => (B v - μB) ^ 2) μ_ext :=
    (integrable_const ((M_B + |μB|) ^ 2)).mono'
      ((hB_meas.sub aestronglyMeasurable_const).pow 2)
      (Filter.Eventually.of_forall fun v => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 := sq_le_sq.mpr (le_trans (hBc_bdd v) (le_abs_self _))
        simpa using h1)
  have hABc_int : Integrable (fun v => (A v - μA) * (B v - μB)) μ_ext :=
    (integrable_const ((M_A + |μA|) * (M_B + |μB|))).mono'
      ((hA_meas.sub aestronglyMeasurable_const).mul (hB_meas.sub aestronglyMeasurable_const))
      (Filter.Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hAc_bdd v) (hBc_bdd v) (abs_nonneg _)
          (le_trans (abs_nonneg _) (hAc_bdd v)))
  have hcs := integral_mul_sq_le μ_ext
    (hf2_eq ▸ integrable_mul_gibbsWeight μ_ext hV_meas hV_lo hV_hi hAc2_int)
    (hg2_eq ▸ integrable_mul_gibbsWeight μ_ext hV_meas hV_lo hV_hi hBc2_int)
    (hfg_eq ▸ integrable_mul_gibbsWeight μ_ext hV_meas hV_lo hV_hi hABc_int)
  rw [hf2_eq, hg2_eq, hfg_eq] at hcs
  unfold gibbsCov gibbsVariance gibbsExpect
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right hcs (le_of_lt (sq_pos_of_pos hZ_pos))

/-- **Volume-Uniform Conditional Covariance Bound:**
    If `|A v| ≤ M_A` and `|B v| ≤ M_B`, then `|Cov_{V_ext}(A, B)| ≤ M_A * M_B`
    uniformly in `V_ext` and exterior lattice volume. -/
theorem abs_gibbsCov_le {V A B : Ω_ext → ℝ} {m M_V M_A M_B : ℝ}
    (hV_meas : AEStronglyMeasurable V μ_ext)
    (hV_lo : ∀ v, m ≤ V v) (hV_hi : ∀ v, V v ≤ M_V)
    (hA_meas : AEStronglyMeasurable A μ_ext) (hA_bdd : ∀ v, |A v| ≤ M_A)
    (hB_meas : AEStronglyMeasurable B μ_ext) (hB_bdd : ∀ v, |B v| ≤ M_B)
    (hMA : 0 ≤ M_A) (hMB : 0 ≤ M_B) :
    |gibbsCov μ_ext V A B| ≤ M_A * M_B := by
  have hcs := gibbsCov_sq_le μ_ext hV_meas hV_lo hV_hi hA_meas hA_bdd hB_meas hB_bdd
  have hvarA := gibbsVariance_le_sq_bound μ_ext hV_meas hV_lo hV_hi hA_meas hA_bdd
  have hvarB := gibbsVariance_le_sq_bound μ_ext hV_meas hV_lo hV_hi hB_meas hB_bdd
  have hvarA_nn : 0 ≤ gibbsVariance μ_ext V A :=
    gibbsExpect_nonneg μ_ext hV_meas hV_lo hV_hi (fun _ => sq_nonneg _)
  have hvarB_nn : 0 ≤ gibbsVariance μ_ext V B :=
    gibbsExpect_nonneg μ_ext hV_meas hV_lo hV_hi (fun _ => sq_nonneg _)
  have hsq : (gibbsCov μ_ext V A B) ^ 2 ≤ (M_A * M_B) ^ 2 := by
    calc
      (gibbsCov μ_ext V A B) ^ 2
          ≤ gibbsVariance μ_ext V A * gibbsVariance μ_ext V B := hcs
      _ ≤ M_A ^ 2 * M_B ^ 2 := mul_le_mul hvarA hvarB hvarB_nn (sq_nonneg M_A)
      _ = (M_A * M_B) ^ 2 := by ring
  have hmul_nn : 0 ≤ M_A * M_B := mul_nonneg hMA hMB
  exact (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg hmul_nn)

/-- Helper: parametric differentiation of `t ↦ ∫ v, g v * exp (t * A v - S_ext v) ∂μ_ext`
    for bounded measurable `g, A, S_ext`. -/
lemma hasDerivAt_integral_mul_exp_linear {g A S_ext : Ω_ext → ℝ} {M_g M_A m_S : ℝ}
    (hg_meas : AEStronglyMeasurable g μ_ext) (hg_bdd : ∀ v, |g v| ≤ M_g)
    (hA_meas : AEStronglyMeasurable A μ_ext) (hA_bdd : ∀ v, |A v| ≤ M_A)
    (hS_meas : AEStronglyMeasurable S_ext μ_ext)
    (hS_lo : ∀ v, m_S ≤ S_ext v)
    (hMg : 0 ≤ M_g) (hMA : 0 ≤ M_A) (t₀ : ℝ) :
    HasDerivAt
      (fun t => ∫ v, g v * Real.exp (t * A v - S_ext v) ∂μ_ext)
      (∫ v, (g v * A v) * Real.exp (t₀ * A v - S_ext v) ∂μ_ext) t₀ := by
  let F : ℝ → Ω_ext → ℝ := fun t v => g v * Real.exp (t * A v - S_ext v)
  let F' : ℝ → Ω_ext → ℝ := fun t v => (g v * A v) * Real.exp (t * A v - S_ext v)
  let bound : Ω_ext → ℝ := fun _ => (M_g * M_A) * Real.exp ((|t₀| + 1) * M_A - m_S)
  have hF_meas : ∀ᶠ t in nhds t₀, AEStronglyMeasurable (F t) μ_ext :=
    Filter.Eventually.of_forall fun t =>
      hg_meas.mul (Real.continuous_exp.comp_aestronglyMeasurable ((hA_meas.const_mul t).sub hS_meas))
  have hF_int : Integrable (F t₀) μ_ext := by
    refine (integrable_const (M_g * Real.exp (|t₀| * M_A - m_S))).mono'
      (hg_meas.mul (Real.continuous_exp.comp_aestronglyMeasurable
        ((hA_meas.const_mul t₀).sub hS_meas)))
      (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (hg_bdd v) ?_ (le_of_lt (Real.exp_pos _)) hMg
    apply Real.exp_le_exp.mpr
    have h1 : t₀ * A v ≤ |t₀| * M_A :=
      le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA_bdd v) (abs_nonneg t₀))
    linarith [hS_lo v]
  have hF'_meas : AEStronglyMeasurable (F' t₀) μ_ext :=
    (hg_meas.mul hA_meas).mul
      (Real.continuous_exp.comp_aestronglyMeasurable ((hA_meas.const_mul t₀).sub hS_meas))
  have h_bound : ∀ᵐ v ∂μ_ext, ∀ t ∈ Metric.ball t₀ 1, ‖F' t v‖ ≤ bound v := by
    refine Filter.Eventually.of_forall fun v t ht => ?_
    have ht_abs : |t| ≤ |t₀| + 1 := by
      have hd : |t - t₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have htri : |t| ≤ |t - t₀| + |t₀| := by
        calc |t| = |(t - t₀) + t₀| := by ring_nf
          _ ≤ |t - t₀| + |t₀| := abs_add_le _ _
      linarith
    simp only [F', bound, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hga : |g v| * |A v| ≤ M_g * M_A :=
      mul_le_mul (hg_bdd v) (hA_bdd v) (abs_nonneg _) hMg
    have hexp : Real.exp (t * A v - S_ext v) ≤ Real.exp ((|t₀| + 1) * M_A - m_S) := by
      apply Real.exp_le_exp.mpr
      have h1 : t * A v ≤ |t| * M_A :=
        le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA_bdd v) (abs_nonneg t))
      have h2 : |t| * M_A ≤ (|t₀| + 1) * M_A := mul_le_mul_of_nonneg_right ht_abs hMA
      linarith [hS_lo v]
    exact mul_le_mul hga hexp (le_of_lt (Real.exp_pos _)) (mul_nonneg hMg hMA)
  have h_diff : ∀ᵐ v ∂μ_ext, ∀ t ∈ Metric.ball t₀ 1, HasDerivAt (fun s => F s v) (F' t v) t := by
    refine Filter.Eventually.of_forall fun v t _ => ?_
    have hlin : HasDerivAt (fun s => s * A v - S_ext v) (A v) t := by
      simpa using ((hasDerivAt_id t).mul_const (A v)).sub_const (S_ext v)
    have hexp : HasDerivAt (fun s => Real.exp (s * A v - S_ext v))
        (Real.exp (t * A v - S_ext v) * A v) t := hlin.exp
    have hmul := hexp.const_mul (g v)
    have heq : g v * (Real.exp (t * A v - S_ext v) * A v) = F' t v := by simp only [F']; ring
    rwa [heq] at hmul
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t₀ zero_lt_one) hF_meas hF_int hF'_meas h_bound
    (integrable_const _) h_diff).2

/-- **Exact First-Order Fluctuation-Response Identity (`d/dt log Z_ext(t) = E_{μ_ext, t}[A]`):**
    The derivative of the exterior log-partition function with respect to a linear
    coupling `t` equals the conditional expectation of `A` under the exterior Gibbs measure. -/
theorem hasDerivAt_logExtZ_linear {A S_ext : Ω_ext → ℝ} {M_A m_S M_S : ℝ}
    (hA_meas : AEStronglyMeasurable A μ_ext) (hA_bdd : ∀ v, |A v| ≤ M_A)
    (hS_meas : AEStronglyMeasurable S_ext μ_ext)
    (hS_lo : ∀ v, m_S ≤ S_ext v) (hS_hi : ∀ v, S_ext v ≤ M_S)
    (hMA : 0 ≤ M_A) (t₀ : ℝ) :
    HasDerivAt (logExtZ μ_ext A S_ext)
      (gibbsExpect μ_ext (fun v => -(t₀ * A v) + S_ext v) A) t₀ := by
  have hZ_eq : (fun t => gibbsZ μ_ext (fun v => -(t * A v) + S_ext v)) =
      fun t => ∫ v, (1 : ℝ) * Real.exp (t * A v - S_ext v) ∂μ_ext := by
    funext t; unfold gibbsZ; congr 1; funext v; simp only [one_mul]; congr 1; ring
  have hZ_deriv := hasDerivAt_integral_mul_exp_linear μ_ext
    (g := fun _ => (1 : ℝ)) (M_g := 1) aestronglyMeasurable_const (fun _ => by norm_num)
    hA_meas hA_bdd hS_meas hS_lo zero_le_one hMA t₀
  have hZ_pos : 0 < gibbsZ μ_ext (fun v => -(t₀ * A v) + S_ext v) := by
    refine gibbsZ_pos μ_ext ((hA_meas.const_mul t₀).neg.add hS_meas)
      (m := -(|t₀| * M_A) + m_S) (M := |t₀| * M_A + M_S) (fun v => ?_) (fun v => ?_)
    · have h1 : |t₀ * A v| ≤ |t₀| * M_A := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA_bdd v) (abs_nonneg t₀)
      linarith [(abs_le.mp h1).2, hS_lo v]
    · have h1 : |t₀ * A v| ≤ |t₀| * M_A := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA_bdd v) (abs_nonneg t₀)
      linarith [(abs_le.mp h1).1, hS_hi v]
  have hZ_ne : (∫ v, (1 : ℝ) * Real.exp (t₀ * A v - S_ext v) ∂μ_ext) ≠ 0 := by
    have h0 := congrFun hZ_eq t₀
    rw [← h0]
    exact ne_of_gt hZ_pos
  have hlog := hZ_deriv.log hZ_ne
  have hfun_eq : (fun t => Real.log (∫ v, (1 : ℝ) * Real.exp (t * A v - S_ext v) ∂μ_ext)) =
      logExtZ μ_ext A S_ext := by
    funext t; unfold logExtZ; rw [← congrFun hZ_eq t]
  rw [hfun_eq] at hlog
  have hderiv_eq :
      (∫ v, (1 : ℝ) * A v * Real.exp (t₀ * A v - S_ext v) ∂μ_ext) /
        (∫ v, (1 : ℝ) * Real.exp (t₀ * A v - S_ext v) ∂μ_ext) =
      gibbsExpect μ_ext (fun v => -(t₀ * A v) + S_ext v) A := by
    unfold gibbsExpect gibbsZ
    congr 1
    · congr 1; funext v; simp only [one_mul]; congr 1; ring
    · congr 1; funext v; simp only [one_mul]; congr 1; ring
  rwa [hderiv_eq] at hlog

/-- **Exact Second-Order Fluctuation-Response Identity (`d/dt E_{μ_ext, t}[A] = Var_{μ_ext, t}(A)`):**
    The derivative of the conditional expectation of `A` equals its conditional variance
    under the exterior Gibbs measure. -/
theorem hasDerivAt_gibbsExpect_linear {A S_ext : Ω_ext → ℝ} {M_A m_S M_S : ℝ}
    (hA_meas : AEStronglyMeasurable A μ_ext) (hA_bdd : ∀ v, |A v| ≤ M_A)
    (hS_meas : AEStronglyMeasurable S_ext μ_ext)
    (hS_lo : ∀ v, m_S ≤ S_ext v) (hS_hi : ∀ v, S_ext v ≤ M_S)
    (hMA : 0 ≤ M_A) (t₀ : ℝ) :
    HasDerivAt (fun t => gibbsExpect μ_ext (fun v => -(t * A v) + S_ext v) A)
      (gibbsVariance μ_ext (fun v => -(t₀ * A v) + S_ext v) A) t₀ := by
  let N : ℝ → ℝ := fun t => ∫ v, A v * Real.exp (t * A v - S_ext v) ∂μ_ext
  let D : ℝ → ℝ := fun t => ∫ v, (1 : ℝ) * Real.exp (t * A v - S_ext v) ∂μ_ext
  have hN_deriv : HasDerivAt N
      (∫ v, (A v * A v) * Real.exp (t₀ * A v - S_ext v) ∂μ_ext) t₀ :=
    hasDerivAt_integral_mul_exp_linear μ_ext hA_meas hA_bdd hA_meas hA_bdd
      hS_meas hS_lo hMA hMA t₀
  have hD_deriv : HasDerivAt D
      (∫ v, ((1 : ℝ) * A v) * Real.exp (t₀ * A v - S_ext v) ∂μ_ext) t₀ :=
    hasDerivAt_integral_mul_exp_linear μ_ext
      (g := fun _ => (1 : ℝ)) (M_g := 1) aestronglyMeasurable_const (fun _ => by norm_num)
      hA_meas hA_bdd hS_meas hS_lo zero_le_one hMA t₀
  have hV_lo : ∀ v, -(|t₀| * M_A) + m_S ≤ -(t₀ * A v) + S_ext v := fun v => by
    have h1 : |t₀ * A v| ≤ |t₀| * M_A := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA_bdd v) (abs_nonneg t₀)
    linarith [(abs_le.mp h1).2, hS_lo v]
  have hV_hi : ∀ v, -(t₀ * A v) + S_ext v ≤ |t₀| * M_A + M_S := fun v => by
    have h1 : |t₀ * A v| ≤ |t₀| * M_A := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA_bdd v) (abs_nonneg t₀)
    linarith [(abs_le.mp h1).1, hS_hi v]
  have hV_meas : AEStronglyMeasurable (fun v => -(t₀ * A v) + S_ext v) μ_ext :=
    (hA_meas.const_mul t₀).neg.add hS_meas
  have hZ_pos := gibbsZ_pos μ_ext hV_meas hV_lo hV_hi
  have hD_eq : D t₀ = gibbsZ μ_ext (fun v => -(t₀ * A v) + S_ext v) := by
    simp only [D, gibbsZ, one_mul]; congr 1; funext v; congr 1; ring
  have hD_ne : D t₀ ≠ 0 := by rw [hD_eq]; exact ne_of_gt hZ_pos
  have hdiv := hN_deriv.div hD_deriv hD_ne
  have hfun_eq : (N / D) =
      fun t => gibbsExpect μ_ext (fun v => -(t * A v) + S_ext v) A := by
    funext t; simp only [Pi.div_apply, gibbsExpect, gibbsZ, N, D, one_mul]
    congr 1
    · congr 1; funext v; congr 1; ring
    · congr 1; funext v; congr 1; ring
  rw [hfun_eq] at hdiv
  -- Show gibbsVariance = (N' * D - N * D') / D^2 = E[A^2] - (E[A])^2
  have hA_int : Integrable A μ_ext :=
    (integrable_const M_A).mono' hA_meas (Filter.Eventually.of_forall fun v => by
      simpa [Real.norm_eq_abs] using hA_bdd v)
  have hA2_int : Integrable (fun v => (A v) ^ 2) μ_ext :=
    (integrable_const (M_A ^ 2)).mono' (hA_meas.pow 2) (Filter.Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := sq_le_sq.mpr (le_trans (hA_bdd v) (le_abs_self M_A))
      simpa using h1)
  have hbv := gibbs_bias_variance μ_ext hV_meas hV_lo hV_hi A 0 hA_int hA2_int
  have hvar_eq : gibbsVariance μ_ext (fun v => -(t₀ * A v) + S_ext v) A =
      gibbsExpect μ_ext (fun v => -(t₀ * A v) + S_ext v) (fun v => (A v) ^ 2) -
        (gibbsExpect μ_ext (fun v => -(t₀ * A v) + S_ext v) A) ^ 2 := by
    simp only [sub_zero] at hbv
    linarith
  have hN_eq : N t₀ = ∫ v, A v * Real.exp (-(-(t₀ * A v) + S_ext v)) ∂μ_ext := by
    simp only [N]; congr 1; funext v; congr 1; ring
  have hN'_eq : (∫ v, (A v * A v) * Real.exp (t₀ * A v - S_ext v) ∂μ_ext) =
      ∫ v, (A v) ^ 2 * Real.exp (-(-(t₀ * A v) + S_ext v)) ∂μ_ext := by
    congr 1; funext v; rw [sq]; congr 1; ring
  have hD'_eq : (∫ v, ((1 : ℝ) * A v) * Real.exp (t₀ * A v - S_ext v) ∂μ_ext) =
      ∫ v, A v * Real.exp (-(-(t₀ * A v) + S_ext v)) ∂μ_ext := by
    congr 1; funext v; simp only [one_mul]; congr 1; ring
  have hderiv_eq :
      ((∫ v, (A v * A v) * Real.exp (t₀ * A v - S_ext v) ∂μ_ext) * D t₀ -
        N t₀ * (∫ v, ((1 : ℝ) * A v) * Real.exp (t₀ * A v - S_ext v) ∂μ_ext)) /
          (D t₀) ^ 2 =
      gibbsVariance μ_ext (fun v => -(t₀ * A v) + S_ext v) A := by
    rw [hvar_eq, hN'_eq, hD'_eq, hN_eq, hD_eq]
    unfold gibbsExpect
    have hZ_ne : gibbsZ μ_ext (fun v => -(t₀ * A v) + S_ext v) ≠ 0 := ne_of_gt hZ_pos
    set I2 := ∫ v, (A v) ^ 2 * Real.exp (-(-(t₀ * A v) + S_ext v)) ∂μ_ext
    set I1 := ∫ v, A v * Real.exp (-(-(t₀ * A v) + S_ext v)) ∂μ_ext
    set Z := gibbsZ μ_ext (fun v => -(t₀ * A v) + S_ext v)
    field_simp [hZ_ne]
  rwa [hderiv_eq] at hdiv

/-- **Volume-Uniform Exterior Hessian Renormalization Bound:**
    For `R_Λ(t) = -log Z_ext(t)`, its exact second derivative satisfies
    `R_Λ''(t) = -Var_{μ_ext, t}(A) ∈ [-M_A², 0]` — completely independent of
    `S_ext` and exterior lattice volume `|Λ|`! -/
theorem hessian_remainderPotential_bounds {A S_ext : Ω_ext → ℝ} {M_A m_S M_S : ℝ}
    (hA_meas : AEStronglyMeasurable A μ_ext) (hA_bdd : ∀ v, |A v| ≤ M_A)
    (hS_meas : AEStronglyMeasurable S_ext μ_ext)
    (hS_lo : ∀ v, m_S ≤ S_ext v) (hS_hi : ∀ v, S_ext v ≤ M_S)
    (hMA : 0 ≤ M_A) (t₀ : ℝ) :
    let R_deriv : ℝ → ℝ := fun t => -gibbsExpect μ_ext (fun v => -(t * A v) + S_ext v) A
    let R_hess : ℝ := -gibbsVariance μ_ext (fun v => -(t₀ * A v) + S_ext v) A
    HasDerivAt (fun t => -logExtZ μ_ext A S_ext t) (R_deriv t₀) t₀ ∧
      HasDerivAt R_deriv R_hess t₀ ∧
      -(M_A ^ 2) ≤ R_hess ∧ R_hess ≤ 0 := by
  intro R_deriv R_hess
  have hd1 := (hasDerivAt_logExtZ_linear μ_ext hA_meas hA_bdd hS_meas hS_lo hS_hi hMA t₀).neg
  have hd2 := (hasDerivAt_gibbsExpect_linear μ_ext hA_meas hA_bdd hS_meas hS_lo hS_hi hMA t₀).neg
  have hV_meas : AEStronglyMeasurable (fun v => -(t₀ * A v) + S_ext v) μ_ext :=
    (hA_meas.const_mul t₀).neg.add hS_meas
  have hV_lo : ∀ v, -(|t₀| * M_A) + m_S ≤ -(t₀ * A v) + S_ext v := fun v => by
    have h1 : |t₀ * A v| ≤ |t₀| * M_A := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA_bdd v) (abs_nonneg t₀)
    linarith [(abs_le.mp h1).2, hS_lo v]
  have hV_hi : ∀ v, -(t₀ * A v) + S_ext v ≤ |t₀| * M_A + M_S := fun v => by
    have h1 : |t₀ * A v| ≤ |t₀| * M_A := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA_bdd v) (abs_nonneg t₀)
    linarith [(abs_le.mp h1).1, hS_hi v]
  have hvar_nn : 0 ≤ gibbsVariance μ_ext (fun v => -(t₀ * A v) + S_ext v) A :=
    gibbsExpect_nonneg μ_ext hV_meas hV_lo hV_hi (fun _ => sq_nonneg _)
  have hvar_le : gibbsVariance μ_ext (fun v => -(t₀ * A v) + S_ext v) A ≤ M_A ^ 2 :=
    gibbsVariance_le_sq_bound μ_ext hV_meas hV_lo hV_hi hA_meas hA_bdd
  exact ⟨hd1, hd2, by linarith, by linarith⟩

end FluctuationResponse

-- ============================================================================
-- 4. Constructive Gibbs Measure & Volume-Uniform Physical Holley–Stroock Transfer
-- ============================================================================

section PhysicalHolleyStroockTransfer

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Constructive Gibbs probability measure `dμ_V = (exp (-V) / Z_V) dμ`. -/
noncomputable def gibbsMeasure (V : Ω → ℝ) : Measure Ω :=
  μ.withDensity (fun ω => ENNReal.ofReal (Real.exp (-V ω) / gibbsZ μ V))

omit [IsProbabilityMeasure μ] in
lemma aemeasurable_gibbsDensity {V : Ω → ℝ}
    (hV_meas : AEStronglyMeasurable V μ) :
    AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (-V ω) / gibbsZ μ V)) μ :=
  ((Real.continuous_exp.comp_aestronglyMeasurable hV_meas.neg).aemeasurable.div_const _).ennreal_ofReal

lemma isProbabilityMeasure_gibbsMeasure {V : Ω → ℝ} {m M : ℝ}
    (hV_meas : AEStronglyMeasurable V μ)
    (hV_lo : ∀ ω, m ≤ V ω) (hV_hi : ∀ ω, V ω ≤ M) :
    IsProbabilityMeasure (gibbsMeasure μ V) := by
  constructor
  unfold gibbsMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hZ_pos := gibbsZ_pos μ hV_meas hV_lo hV_hi
  have hint : Integrable (fun ω => Real.exp (-V ω) / gibbsZ μ V) μ :=
    (integrable_gibbsWeight μ hV_meas hV_lo hV_hi).div_const _
  have hnn : 0 ≤ᵐ[μ] (fun ω => Real.exp (-V ω) / gibbsZ μ V) :=
    Filter.Eventually.of_forall fun ω => div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ_pos)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_div]
  change ENNReal.ofReal (gibbsZ μ V / gibbsZ μ V) = 1
  rw [div_self (ne_of_gt hZ_pos), ENNReal.ofReal_one]

lemma integral_gibbsMeasure_eq_gibbsExpect {V f : Ω → ℝ} {m M : ℝ}
    (hV_meas : AEStronglyMeasurable V μ)
    (hV_lo : ∀ ω, m ≤ V ω) (hV_hi : ∀ ω, V ω ≤ M) :
    ∫ ω, f ω ∂(gibbsMeasure μ V) = gibbsExpect μ V f := by
  have hZ_pos := gibbsZ_pos μ hV_meas hV_lo hV_hi
  unfold gibbsMeasure gibbsExpect
  rw [integral_withDensity_eq_integral_toReal_smul₀ (aemeasurable_gibbsDensity μ hV_meas)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hrew : (fun ω => (ENNReal.ofReal (Real.exp (-V ω) / gibbsZ μ V)).toReal • f ω) =
      fun ω => (f ω * Real.exp (-V ω)) / gibbsZ μ V := by
    funext ω
    rw [ENNReal.toReal_ofReal (div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ_pos)),
      smul_eq_mul]
    ring
  rw [hrew, integral_div]

lemma integrable_gibbsMeasure_of_integrable {V f : Ω → ℝ} {m M : ℝ}
    (hV_meas : AEStronglyMeasurable V μ)
    (hV_lo : ∀ ω, m ≤ V ω) (hV_hi : ∀ ω, V ω ≤ M)
    (hf : Integrable f μ) :
    Integrable f (gibbsMeasure μ V) := by
  have hZ_pos := gibbsZ_pos μ hV_meas hV_lo hV_hi
  unfold gibbsMeasure
  rw [integrable_withDensity_iff_integrable_smul₀' (aemeasurable_gibbsDensity μ hV_meas)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hrew : (fun ω => (ENNReal.ofReal (Real.exp (-V ω) / gibbsZ μ V)).toReal • f ω) =
      fun ω => (f ω * Real.exp (-V ω)) / gibbsZ μ V := by
    funext ω
    rw [ENNReal.toReal_ofReal (div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ_pos)),
      smul_eq_mul]
    ring
  rw [hrew]
  exact (integrable_mul_gibbsWeight μ hV_meas hV_lo hV_hi hf).div_const _

lemma probVariance_gibbsMeasure_eq_gibbsVariance {V f : Ω → ℝ} {m M : ℝ}
    (hV_meas : AEStronglyMeasurable V μ)
    (hV_lo : ∀ ω, m ≤ V ω) (hV_hi : ∀ ω, V ω ≤ M) :
    probVariance (gibbsMeasure μ V) f = gibbsVariance μ V f := by
  unfold probVariance gibbsVariance
  rw [integral_gibbsMeasure_eq_gibbsExpect μ hV_meas hV_lo hV_hi,
    integral_gibbsMeasure_eq_gibbsExpect μ hV_meas hV_lo hV_hi]

lemma gibbsExpect_gibbsMeasure_add {V R f : Ω → ℝ} {m M : ℝ}
    (hV_meas : AEStronglyMeasurable V μ)
    (hV_lo : ∀ ω, m ≤ V ω) (hV_hi : ∀ ω, V ω ≤ M) :
    gibbsExpect (gibbsMeasure μ V) R f = gibbsExpect μ (fun ω => V ω + R ω) f := by
  have hZ_pos := gibbsZ_pos μ hV_meas hV_lo hV_hi
  have hZ_ne : gibbsZ μ V ≠ 0 := ne_of_gt hZ_pos
  unfold gibbsExpect gibbsZ
  rw [integral_gibbsMeasure_eq_gibbsExpect μ hV_meas hV_lo hV_hi,
    integral_gibbsMeasure_eq_gibbsExpect μ hV_meas hV_lo hV_hi]
  unfold gibbsExpect
  have hnum : (fun ω => (f ω * Real.exp (-R ω)) * Real.exp (-V ω)) =
      fun ω => f ω * Real.exp (-(V ω + R ω)) := by
    funext ω; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hden : (fun ω => Real.exp (-R ω) * Real.exp (-V ω)) =
      fun ω => Real.exp (-(V ω + R ω)) := by
    funext ω; rw [← Real.exp_add]; congr 1; ring
  rw [hnum, hden, div_div_div_cancel_right₀ hZ_ne]

lemma gibbsVariance_gibbsMeasure_add {V R f : Ω → ℝ} {m M : ℝ}
    (hV_meas : AEStronglyMeasurable V μ)
    (hV_lo : ∀ ω, m ≤ V ω) (hV_hi : ∀ ω, V ω ≤ M) :
    gibbsVariance (gibbsMeasure μ V) R f = gibbsVariance μ (fun ω => V ω + R ω) f := by
  unfold gibbsVariance
  rw [gibbsExpect_gibbsMeasure_add μ hV_meas hV_lo hV_hi,
    gibbsExpect_gibbsMeasure_add μ hV_meas hV_lo hV_hi]

omit [IsProbabilityMeasure μ] in
lemma aestronglyMeasurable_gibbsMeasure {V R : Ω → ℝ}
    (hR_meas : AEStronglyMeasurable R μ) :
    AEStronglyMeasurable R (gibbsMeasure μ V) :=
  hR_meas.mono_ac (withDensity_absolutelyContinuous _ _)

/-- **Volume-Uniform Physical Holley–Stroock Poincaré Transfer for `V_eff = V_elem + R_Λ`:**
    Directly invokes `CoarseBlockHolleyStroock.holley_stroock_poincare` on the constructive
    elementary Gibbs measure `gibbsMeasure μ_int V_elem` with perturbation `R_Λ`:
    If the elementary 6-staple marginal `μ_{V_elem}` satisfies a Poincaré inequality with
    constant `C_elem ≥ 0`, and `|W_bdry u v - W_bdry u' v| ≤ B_bdry` uniformly in `v ∈ Ω_ext`,
    then the **full exact physical marginal** `μ_{V_eff}` satisfies a **volume-uniform**
    Poincaré inequality with constant `C_eff = C_elem * Real.exp B_bdry` — for ALL exterior
    lattice volumes `Λ` and ALL exterior boundary conditions! -/
theorem physical_marginal_holley_stroock_poincare
    {Ω_int Ω_ext : Type*} [MeasurableSpace Ω_int] [MeasurableSpace Ω_ext] [Nonempty Ω_int]
    (μ_int : Measure Ω_int) [IsProbabilityMeasure μ_int]
    (μ_ext : Measure Ω_ext) [IsProbabilityMeasure μ_ext]
    {V_elem f Γf : Ω_int → ℝ} {W_bdry : Ω_int → Ω_ext → ℝ} {S_ext : Ω_ext → ℝ}
    {m_elem M_elem B_bdry C_elem : ℝ}
    (hV_meas : AEStronglyMeasurable V_elem μ_int)
    (hV_lo : ∀ u, m_elem ≤ V_elem u) (hV_hi : ∀ u, V_elem u ≤ M_elem)
    (hR_meas : AEStronglyMeasurable (remainderPotential μ_ext W_bdry S_ext) μ_int)
    (hint_ext : ∀ u, Integrable (fun v => Real.exp (-(W_bdry u v + S_ext v))) μ_ext)
    (hZ_ext : ∀ u, 0 < extCondZ μ_ext W_bdry S_ext u)
    (hB : ∀ u u' v, |W_bdry u v - W_bdry u' v| ≤ B_bdry)
    (hC : 0 ≤ C_elem)
    (hf : Integrable f μ_int) (hf2 : Integrable (fun u => (f u) ^ 2) μ_int)
    (hΓ : Integrable Γf μ_int) (hΓ_nonneg : ∀ u, 0 ≤ Γf u)
    (hPoincare_elem : gibbsVariance μ_int V_elem f ≤ C_elem * gibbsExpect μ_int V_elem Γf) :
    gibbsVariance μ_int (effectivePotential μ_ext V_elem W_bdry S_ext) f ≤
      (C_elem * Real.exp B_bdry) *
        gibbsExpect μ_int (effectivePotential μ_ext V_elem W_bdry S_ext) Γf := by
  have hosc := remainderPotential_osc_le μ_ext hint_ext hZ_ext hB
  obtain ⟨m_R, M_R, hm_R, hM_R, hwidth⟩ := range_bounds_of_osc hosc
  haveI : IsProbabilityMeasure (gibbsMeasure μ_int V_elem) :=
    isProbabilityMeasure_gibbsMeasure μ_int hV_meas hV_lo hV_hi
  have hPI_base : probVariance (gibbsMeasure μ_int V_elem) f ≤
      C_elem * ∫ u, Γf u ∂(gibbsMeasure μ_int V_elem) := by
    rw [probVariance_gibbsMeasure_eq_gibbsVariance μ_int hV_meas hV_lo hV_hi,
      integral_gibbsMeasure_eq_gibbsExpect μ_int hV_meas hV_lo hV_hi]
    exact hPoincare_elem
  have hHS := holley_stroock_poincare (gibbsMeasure μ_int V_elem)
    (V := remainderPotential μ_ext W_bdry S_ext)
    (aestronglyMeasurable_gibbsMeasure μ_int hR_meas)
    hm_R hM_R hC
    (integrable_gibbsMeasure_of_integrable μ_int hV_meas hV_lo hV_hi hf)
    (integrable_gibbsMeasure_of_integrable μ_int hV_meas hV_lo hV_hi hf2)
    (integrable_gibbsMeasure_of_integrable μ_int hV_meas hV_lo hV_hi hΓ)
    hΓ_nonneg hPI_base
  rw [gibbsVariance_gibbsMeasure_add μ_int hV_meas hV_lo hV_hi,
    gibbsExpect_gibbsMeasure_add μ_int hV_meas hV_lo hV_hi] at hHS
  have hVeff_meas : AEStronglyMeasurable (effectivePotential μ_ext V_elem W_bdry S_ext) μ_int :=
    hV_meas.add hR_meas
  have hE_nn : 0 ≤ gibbsExpect μ_int (effectivePotential μ_ext V_elem W_bdry S_ext) Γf :=
    gibbsExpect_nonneg μ_int hVeff_meas
      (m := m_elem + m_R) (M := M_elem + M_R)
      (fun u => add_le_add (hV_lo u) (hm_R u))
      (fun u => add_le_add (hV_hi u) (hM_R u))
      hΓ_nonneg
  have hexp_le : Real.exp (M_R - m_R) ≤ Real.exp B_bdry := Real.exp_le_exp.mpr hwidth
  exact le_trans hHS (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hC) hE_nn)

/-- **4D SU(2) Wilson Specialization of Physical Marginal Holley–Stroock Transfer:**
    Directly bounds the Poincaré constant of the full 6-staple Wilson marginal by
    `C_elem * exp (2 * |β| * |P_bdry|)`, uniformly in exterior lattice volume `|Λ|`. -/
theorem physical_marginal_wilson_poincare
    {Ω_int Ω_ext ι : Type*} [MeasurableSpace Ω_int] [MeasurableSpace Ω_ext] [Nonempty Ω_int]
    (μ_int : Measure Ω_int) [IsProbabilityMeasure μ_int]
    (μ_ext : Measure Ω_ext) [IsProbabilityMeasure μ_ext]
    (P_bdry : Finset ι) (β : ℝ)
    {V_elem f Γf : Ω_int → ℝ} {plaq : ι → Ω_int → Ω_ext → ℝ} {S_ext : Ω_ext → ℝ}
    {m_elem M_elem C_elem : ℝ}
    (hplaq : ∀ p ∈ P_bdry, ∀ u v, |plaq p u v| ≤ 2)
    (hV_meas : AEStronglyMeasurable V_elem μ_int)
    (hV_lo : ∀ u, m_elem ≤ V_elem u) (hV_hi : ∀ u, V_elem u ≤ M_elem)
    (hR_meas : AEStronglyMeasurable
      (remainderPotential μ_ext (wilsonBdryAction P_bdry β plaq) S_ext) μ_int)
    (hint_ext : ∀ u, Integrable (fun v =>
      Real.exp (-(wilsonBdryAction P_bdry β plaq u v + S_ext v))) μ_ext)
    (hZ_ext : ∀ u, 0 < extCondZ μ_ext (wilsonBdryAction P_bdry β plaq) S_ext u)
    (hC : 0 ≤ C_elem)
    (hf : Integrable f μ_int) (hf2 : Integrable (fun u => (f u) ^ 2) μ_int)
    (hΓ : Integrable Γf μ_int) (hΓ_nonneg : ∀ u, 0 ≤ Γf u)
    (hPoincare_elem : gibbsVariance μ_int V_elem f ≤ C_elem * gibbsExpect μ_int V_elem Γf) :
    gibbsVariance μ_int
      (effectivePotential μ_ext V_elem (wilsonBdryAction P_bdry β plaq) S_ext) f ≤
      (C_elem * Real.exp (2 * |β| * (P_bdry.card : ℝ))) *
        gibbsExpect μ_int
          (effectivePotential μ_ext V_elem (wilsonBdryAction P_bdry β plaq) S_ext) Γf := by
  refine physical_marginal_holley_stroock_poincare μ_int μ_ext hV_meas hV_lo hV_hi
    hR_meas hint_ext hZ_ext ?_ hC hf hf2 hΓ hΓ_nonneg hPoincare_elem
  intro a b v
  have ha := abs_wilsonBdryAction_le P_bdry β hplaq a v
  have hb := abs_wilsonBdryAction_le P_bdry β hplaq b v
  calc
    |wilsonBdryAction P_bdry β plaq a v - wilsonBdryAction P_bdry β plaq b v|
        ≤ |wilsonBdryAction P_bdry β plaq a v| + |wilsonBdryAction P_bdry β plaq b v| :=
          abs_sub _ _
    _ ≤ |β| * (P_bdry.card : ℝ) + |β| * (P_bdry.card : ℝ) := add_le_add ha hb
    _ = 2 * |β| * (P_bdry.card : ℝ) := by ring

/-- **Volume-Uniform Global Spectral Gap Combining Physical Marginal Holley–Stroock & Dobrushin:**
    Plugs the volume-uniform effective marginal Poincaré constant `C_eff = C_elem * exp B_bdry`
    directly into `DobrushinUniformVolumePoincare.dobrushin_l2_uniform_poincare_constant`
    to yield a strictly positive, volume-uniform global spectral gap
    `γ_unif = (1 - ρ)^2 / (C_elem * exp B_bdry) > 0`. -/
theorem physical_marginal_dobrushin_uniform_gap {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {C_elem B_bdry ρ Var : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hC : 0 < C_elem) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hrow : ∀ i, ∑ j : Fin N, A i j ≤ ρ)
    (hcol : ∀ j, ∑ i : Fin N, A i j ≤ ρ)
    {d g E_Γ : Fin N → ℝ}
    (hd_nn : ∀ i, 0 ≤ d i)
    (hrec : ∀ i, d i ≤ g i + (A.mulVec d) i)
    (hvar : Var ≤ (C_elem * Real.exp B_bdry) * ∑ i : Fin N, (d i) ^ 2)
    (henergy : ∑ i : Fin N, (g i) ^ 2 ≤ ∑ i : Fin N, E_Γ i) :
    let C_eff : ℝ := C_elem * Real.exp B_bdry
    Var ≤ uniformPoincareConst C_eff ρ * ∑ i : Fin N, E_Γ i ∧
      0 < uniformSpectralGap C_eff ρ ∧
      uniformSpectralGap C_eff ρ * Var ≤ ∑ i : Fin N, E_Γ i := by
  intro C_eff
  have hCeff_pos : 0 < C_eff := mul_pos hC (Real.exp_pos B_bdry)
  have hPI := dobrushin_l2_uniform_poincare_constant hA (le_of_lt hCeff_pos) hρ0 hρ1
    hrow hcol hd_nn hrec hvar henergy
  have hgap_pos := uniformSpectralGap_pos hCeff_pos hρ1
  refine ⟨hPI, hgap_pos, ?_⟩
  have hCunif_pos := uniformPoincareConst_pos hCeff_pos hρ1
  have hmul := mul_le_mul_of_nonneg_left hPI (le_of_lt hgap_pos)
  have hcancel : uniformSpectralGap C_eff ρ * (uniformPoincareConst C_eff ρ * ∑ i : Fin N, E_Γ i) =
      ∑ i : Fin N, E_Γ i := by
    rw [uniformSpectralGap_eq_inv, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hCunif_pos), one_mul]
  linarith

end PhysicalHolleyStroockTransfer

-- ============================================================================
-- 5. Quantitative Intermediate-Coupling Gap-Margin Budget Corollary
-- ============================================================================

section QuantitativeMarginBudget

/-- **Exact Holley–Stroock Gap-Margin Threshold:**
    A Holley–Stroock perturbation with oscillation bound `B` preserves the target gap
    `Λ_target > 0` from an elementary gap `Λ_elem > 0` if and only if
    `B ≤ log (Λ_elem / Λ_target)`. -/
theorem holley_stroock_gap_margin_iff {Λ_elem Λ_target B : ℝ}
    (hLe : 0 < Λ_elem) (hLt : 0 < Λ_target) :
    Λ_target ≤ Λ_elem * Real.exp (-B) ↔ B ≤ Real.log (Λ_elem / Λ_target) := by
  have h1 : Λ_target ≤ Λ_elem * Real.exp (-B) ↔ Real.exp B ≤ Λ_elem / Λ_target := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos B), le_div_iff₀ hLt]
    constructor <;> intro h <;> linarith
  rw [h1]
  constructor
  · intro h
    have hlog := Real.log_le_log (Real.exp_pos B) h
    rwa [Real.log_exp] at hlog
  · intro h
    have hexp := Real.exp_le_exp.mpr h
    rwa [Real.exp_log (div_pos hLe hLt)] at hexp

/-- Elementary sharp rational lower bound `x / (1 + x) ≤ log (1 + x)` for `x ≥ 0`. -/
lemma div_one_add_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    x / (1 + x) ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have hinv_pos : 0 < (1 + x)⁻¹ := inv_pos.mpr hpos
  have hlog := Real.log_le_sub_one_of_pos hinv_pos
  rw [Real.log_inv] at hlog
  have hrew : 1 - (1 + x)⁻¹ = x / (1 + x) := by
    field_simp [ne_of_gt hpos]; ring
  linarith

/-- **Sufficient Rational Condition for Margin Preservation:**
    If `B ≤ δ / (Λ_target + δ)`, then `(Λ_target + δ) * exp (-B) ≥ Λ_target`. -/
theorem holley_stroock_gap_margin_sufficient {Λ_target δ B : ℝ}
    (hLt : 0 < Λ_target) (hδ : 0 ≤ δ) (hB : B ≤ δ / (Λ_target + δ)) :
    Λ_target ≤ (Λ_target + δ) * Real.exp (-B) := by
  rw [holley_stroock_gap_margin_iff (by linarith) hLt]
  have hratio : (Λ_target + δ) / Λ_target = 1 + δ / Λ_target := by
    field_simp [ne_of_gt hLt]
  rw [hratio]
  have hlow := div_one_add_le_log_one_add (div_nonneg hδ (le_of_lt hLt))
  have hsimp : (δ / Λ_target) / (1 + δ / Λ_target) = δ / (Λ_target + δ) := by
    field_simp [ne_of_gt hLt, ne_of_gt (by linarith : 0 < Λ_target + δ)]
  linarith

/-- **Sharp Erosion Condition (Necessity of Connected-Cluster Cancellation):**
    If `δ / Λ_target < B`, then `(Λ_target + δ) * exp (-B) < Λ_target`:
    the Holley–Stroock oscillation bound strictly erodes the gap margin. -/
theorem holley_stroock_gap_margin_eroded {Λ_target δ B : ℝ}
    (hLt : 0 < Λ_target) (hδ : 0 ≤ δ) (hB : δ / Λ_target < B) :
    (Λ_target + δ) * Real.exp (-B) < Λ_target := by
  by_contra hnot
  have hge : Λ_target ≤ (Λ_target + δ) * Real.exp (-B) := not_lt.mp hnot
  have hle := (holley_stroock_gap_margin_iff (by linarith) hLt).mp hge
  have hratio : (Λ_target + δ) / Λ_target = 1 + δ / Λ_target := by
    field_simp [ne_of_gt hLt]
  rw [hratio] at hle
  have hlog_le : Real.log (1 + δ / Λ_target) ≤ δ / Λ_target := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + δ / Λ_target)
    linarith
  linarith

/-- **Quantitative Intermediate-Coupling Budget Theorem (`Λ_target = 139/54`, `δ = 0.028`):**
    1. **Strong-coupling sufficiency:** Any oscillation bound `B ≤ 189 / 17564` (in particular
       `B ≤ 1 / 100`, e.g., naive Wilson bound `2 * |β| * |P_bdry|` for `|β| ≤ 1 / (200 * |P_bdry|)`)
       preserves `Λ_eff ≥ 139 / 54` uniformly in exterior volume.
    2. **Intermediate-coupling obstruction:** Any oscillation bound `B ≥ 11 / 1000` (in particular
       the naive Wilson bound `2 * |β| * |P_bdry|` for any `|P_bdry| ≥ 1` and `|β| ≥ 1`) strictly
       erodes the `0.028` elementary margin below `139 / 54`, proving quantitatively that
       connected-cluster cancellation in `R_Λ` is required at intermediate coupling. -/
theorem intermediate_coupling_budget_threshold :
    let Λ_target : ℝ := 139 / 54
    let δ : ℝ := 7 / 250
    (∀ B : ℝ, B ≤ 189 / 17564 → Λ_target ≤ (Λ_target + δ) * Real.exp (-B)) ∧
      (∀ B : ℝ, 11 / 1000 ≤ B → (Λ_target + δ) * Real.exp (-B) < Λ_target) ∧
      (∀ (P_card : ℕ) (β : ℝ), 1 ≤ P_card → 1 ≤ |β| →
        (Λ_target + δ) * Real.exp (-(2 * |β| * (P_card : ℝ))) < Λ_target) := by
  intro Λ_target δ
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    refine holley_stroock_gap_margin_sufficient (by norm_num [Λ_target]) (by norm_num [δ]) ?_
    have hval : δ / (Λ_target + δ) = 189 / 17564 := by norm_num [Λ_target, δ]
    linarith
  · intro B hB
    refine holley_stroock_gap_margin_eroded (by norm_num [Λ_target]) (by norm_num [δ]) ?_
    have hval : δ / Λ_target = 189 / 17375 := by norm_num [Λ_target, δ]
    linarith
  · intro P_card β hP hβ
    refine holley_stroock_gap_margin_eroded (by norm_num [Λ_target]) (by norm_num [δ]) ?_
    have hval : δ / Λ_target = 189 / 17375 := by norm_num [Λ_target, δ]
    have hP_real : (1 : ℝ) ≤ (P_card : ℝ) := by exact_mod_cast hP
    have hprod : (2 : ℝ) ≤ 2 * |β| * (P_card : ℝ) := by nlinarith
    linarith

end QuantitativeMarginBudget

-- ============================================================================
-- Axiom Audit
-- ============================================================================

#print axioms exp_neg_effectivePotential_eq
#print axioms exp_neg_effectivePotential_eq_integral
#print axioms marginal_gibbsZ_eq_iterated_integral
#print axioms marginal_gibbsExpect_eq_iterated_integral
#print axioms remainderPotential_osc_le
#print axioms remainderPotential_bounds_of_bdry_range
#print axioms wilson_remainderPotential_osc_le
#print axioms logExtZ_midpoint_convex
#print axioms remainderPotential_linear_midpoint_concave
#print axioms gibbsVariance_le_sq_bound
#print axioms gibbsVariance_popoviciu
#print axioms gibbsCov_sq_le
#print axioms abs_gibbsCov_le
#print axioms hasDerivAt_logExtZ_linear
#print axioms hasDerivAt_gibbsExpect_linear
#print axioms hessian_remainderPotential_bounds
#print axioms physical_marginal_holley_stroock_poincare
#print axioms physical_marginal_wilson_poincare
#print axioms physical_marginal_dobrushin_uniform_gap
#print axioms holley_stroock_gap_margin_iff
#print axioms intermediate_coupling_budget_threshold

end MathIR.YM.PhysicalSixStapleMarginal
