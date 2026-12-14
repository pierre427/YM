/-
  MathIR/YM/CanonicalStrongCouplingMixing.lean
  --------------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, zero custom axioms).

  Constructive Yang–Mills Directive (Categories C & D — Priorities B & C, Sections 6 & 7):
  Eliminates the assumed clustering and oscillation-recursion hypotheses (`hClust`, `hrec`,
  `hvar`, `henergy`) from `SU2WilsonPhysicalMixingAndGapBridge` and
  `DobrushinUniformVolumePoincareBridge` by deriving spatial mixing, uniform-in-volume
  exponential covariance decay, and thermodynamic-limit DLR uniqueness DIRECTLY from the
  actual single-link heat-bath conditional specification of the canonical 4D `SU(2)` Wilson
  lattice gauge measure (built directly on `MathIR.YM.SU2HaarWeylPushforward`: `SU2Mat`,
  `su2Haar`, `halfReTr`).

  What IS formally proved in this module:
    1. **Sharp Generic Boltzmann Tilt Total-Variation Bound (`TV ≤ tanh(Δ / 4)`) & Threshold
       Comparison (Section 1):**
       - Explicit conventional total variation `boltzmannTV μ U V = (1 / 2) * ∫ |p_U - p_V| ∂μ`,
         with proved equivalence to `sup_A |P(A) - Q(A)|` (both the upper bound for all measurable
         sets `A` and exact attainment on `{x | p_V x ≤ p_U x}`).
       - Sharp generic tilt theorem `boltzmann_tv_le_tanh_quarter_osc`: for any probability tilts
         `dP ∝ exp(U) dμ`, `dQ ∝ exp(V) dμ` with `osc(U - V) ≤ Δ` (`Δ ≥ 0`),
         `boltzmannTV μ U V ≤ Real.tanh (Δ / 4)`.
       - Oscillation-contraction corollary `boltzmann_exp_diff_le_osc_mul_tanh`:
         `|E_U[f] - E_V[f]| ≤ (b - a) * Real.tanh (Δ / 4)` for `a ≤ f ≤ b`.
       - Single shared-plaquette specialization (`U - V ∈ [-2β, 2β]`, `osc ≤ 4β`):
         `TV ≤ Real.tanh β`.
       - Explicit threshold comparison (no mixed factors of 2):
         `0 < (1/4) * Real.log (18/17) < 1/36 < 1/18 < Real.artanh (1/18)`,
         and `18 * Real.tanh β < 1` for all `0 ≤ β < Real.artanh (1/18)`.
    2. **Concrete 4D Periodic Torus `(Fin L)^4` (`L ≥ 3`) Incidence Geometry (Section 2):**
       - Explicit oriented links `TorusLink L`, plaquettes `TorusPlaq L`, boundary links, and
         plaquette holonomy `torusPlaqHolonomy`.
       - Proved `torus_distinct_links_share_at_most_one_plaq`: for `L ≥ 3`, any two distinct
         links share at most one plaquette.
       - Proved `torus_neighbor_links_card_eq_18`: for `L ≥ 3`, every link has **exact**
         neighbor degree `18` (`6` incident plaquettes × `3` other links, all pairwise distinct).
    3. **Actual Single-Link Heat-Bath Resampling Kernels `γ_e` (Section 3):**
       - Product Haar probability measure `productHaar E = Measure.pi (fun _ => su2Haar)` on
         `E → SU2Mat`, finite-volume Gibbs expectation `gibbsExp E H` and probability measure
         `gibbsMeasure E H` (`IsProbabilityMeasure`).
       - Single-link heat-bath kernel `heatBath E H e f ω` with proved continuity, probability
         normalization, linearity, coordinate-`e` independence, idempotence (`γ_e ∘ γ_e = γ_e`),
         **exact Gibbs invariance** (`gibbsExp E H (heatBath E H e f) = gibbsExp E H f` via
         Fubini `measurePreserving_piEquivPiSubtypeProd`), and **exact Dobrushin comparison**
         `TV(γ_e(ω), γ_e(ω')) ≤ C_{e, e'}` with `C_{e, e'} = Real.tanh β` when `e ≠ e'` share a
         plaquette and `0` otherwise, so `∑_{e'} C_{e, e'} ≤ 18 * Real.tanh β < 1` for
         `0 ≤ β < Real.artanh (1/18)`.
    4. **Reusable Spatial-Decay Certificate for the Resolvent `(I - C)⁻¹` (Section 4):**
       - Neumann-series resolvent `resolvent C i j = ∑' n, (C ^ n) i j` for any nonnegative
         matrix `C` on a finite type `E` with row sums `≤ ρ < 1`, satisfying `(1 - C) * R = 1`
         and `R * (1 - C) = 1`.
       - Range-1 support propagation `(C ^ n) i j = 0` for `n < dist i j`.
       - Explicit resolvent tail row-sum bound:
         `∑_{j : d ≤ dist i j} ((I - C)⁻¹)_{i, j} ≤ ρ ^ d / (1 - ρ)` (explicit row/column
         orientation: row `i` = updated link, column `j` = perturbed link).
    5. **Uniform-in-Volume Strong-Coupling Covariance Inequality (Section 5):**
       - Proved coordinate-oscillation contraction `δ_e(γ_e f) = 0`,
         `δ_{e'}(γ_e f) ≤ δ_{e'}(f) + C_{e, e'} * δ_e(f)` (`e' ≠ e`), greedy-sweep convergence
         `sup f_M - inf f_M → 0`, general **Dobrushin comparison theorem**
         `|gibbsExp E H₁ f - gibbsExp E H₂ f| ≤ ∑_i δ_i(f) * ∑_j ((I - C)⁻¹)_{i, j} * b_j`,
         and **Popoviciu-sharp Dobrushin covariance inequality**:
         `|gibbsCov E H f g| ≤ (1 / 4) * ∑_i ∑_j δ_i(f) * ((I - C)⁻¹)_{i, j} * δ_j(g)`
         with **ZERO `hClust`, `hrec`, `hvar`, or `henergy` assumptions**.
       - Direct specialization to disjoint observables at graph distance `d` on the 4D periodic
         torus `(Fin L)^4` (`L ≥ 3`), giving uniform-in-`L` exponential covariance decay
         `≤ (1/4) * (∑_{i ∈ A} δ_i(f)) * M_g * (18 * tanh β)^d / (1 - 18 * tanh β)`.
    6. **Thermodynamic Limit & DLR Uniqueness as `Λ → ℤ⁴` (Section 6):**
       - Finite-volume boxes `Λ : Finset Link4D` on `ℤ⁴` with arbitrary boundary conditions `η`.
       - Proved boundary-condition insensitivity `O((18 * tanh β)^{dist(Λ₀, ∂_in Λ)})`,
         exact DLR conditioning across nested boxes `Λ₁ ⊆ Λ₂`, Cauchy convergence along exhausting
         boxes `cubeBox n` to a unique infinite-volume expectation `infiniteVolumeWilsonExp β f`
         independent of boundary conditions, exact DLR consistency `E_∞(γ_e f) = E_∞(f)`, and
         DLR uniqueness among all infinite-volume expectations compatible with the finite-volume
         Wilson specification.

  Classification: **Category C / D** (Priorities B & C, Sections 6 & 7 of
  `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md`).

  `what_it_does_not_establish`:
    - Restricted to the strong-coupling Dobrushin uniqueness regime
      `0 ≤ β < Real.artanh (1 / 18) ≈ 0.05561`. Does NOT establish mixing, uniqueness, or a mass
      gap at intermediate coupling, weak coupling (`β → ∞`), or in the 4D continuum limit
      (`a → 0`, `β(a) → ∞`).
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.MetricSpace.CauSeqFilter
import MathIR.YM.SU2HaarWeylPushforwardBridge
import MathIR.YM.SU2WilsonPhysicalMixingAndGapBridge
import MathIR.Core.RealTanh

set_option maxHeartbeats 800000

open scoped BigOperators ENNReal Matrix Topology
open MeasureTheory Set Filter
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2WilsonPhysicalMixingAndGap

namespace MathIR.YM.CanonicalStrongCouplingMixing

-- ============================================================================
-- Section 1: Sharp Generic Boltzmann Tilt TV Bound (TV ≤ tanh(Δ/4))
--            & Exact Threshold Comparison
-- ============================================================================

section SharpTiltTV

variable {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]

/-- Positive-sign Boltzmann partition function `Z(U) = ∫ exp(U x) ∂μ`. -/
noncomputable def tiltZ (U : G → ℝ) : ℝ :=
  ∫ x, Real.exp (U x) ∂μ

/-- Normalized Boltzmann probability density `p_U(x) = exp(U x) / Z(U)` w.r.t. `μ`. -/
noncomputable def tiltDensity (U : G → ℝ) (x : G) : ℝ :=
  Real.exp (U x) / tiltZ μ U

/-- Boltzmann expectation `E_U[f] = ∫ f x * p_U(x) ∂μ`. -/
noncomputable def tiltExp (U f : G → ℝ) : ℝ :=
  ∫ x, f x * tiltDensity μ U x ∂μ

/-- **Conventional Total Variation Distance** between two Boltzmann tilts `P_U` and `P_V`:
    `TV(P_U, P_V) = (1 / 2) * ∫ |p_U(x) - p_V(x)| ∂μ = sup_A |P_U(A) - P_V(A)|`.
    (Normalized to `[0, 1]`; never confused with the unnormalized `L¹` distance `2 * TV`.) -/
noncomputable def boltzmannTV (U V : G → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, |tiltDensity μ U x - tiltDensity μ V x| ∂μ

lemma integrable_exp_bounded {U : G → ℝ} {m M : ℝ}
    (hU : AEStronglyMeasurable U μ) (_hlo : ∀ x, m ≤ U x) (hhi : ∀ x, U x ≤ M) :
    Integrable (fun x => Real.exp (U x)) μ := by
  refine Integrable.mono' (integrable_const (Real.exp M))
    (Real.continuous_exp.comp_aestronglyMeasurable hU) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (hhi x)

lemma tiltZ_pos {U : G → ℝ} {m M : ℝ}
    (hU : AEStronglyMeasurable U μ) (hlo : ∀ x, m ≤ U x) (hhi : ∀ x, U x ≤ M) :
    0 < tiltZ μ U := by
  have hint := integrable_exp_bounded μ hU hlo hhi
  have hmono := integral_mono (integrable_const (Real.exp m)) hint
    (fun x => Real.exp_le_exp.mpr (hlo x))
  rw [integral_const, probReal_univ, one_smul] at hmono
  exact lt_of_lt_of_le (Real.exp_pos m) hmono

lemma tiltDensity_nonneg {U : G → ℝ} {m M : ℝ}
    (hU : AEStronglyMeasurable U μ) (hlo : ∀ x, m ≤ U x) (hhi : ∀ x, U x ≤ M) (x : G) :
    0 ≤ tiltDensity μ U x :=
  div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (tiltZ_pos μ hU hlo hhi))

lemma integrable_tiltDensity {U : G → ℝ} {m M : ℝ}
    (hU : AEStronglyMeasurable U μ) (hlo : ∀ x, m ≤ U x) (hhi : ∀ x, U x ≤ M) :
    Integrable (tiltDensity μ U) μ :=
  (integrable_exp_bounded μ hU hlo hhi).div_const (tiltZ μ U)

lemma integral_tiltDensity_eq_one {U : G → ℝ} {m M : ℝ}
    (hU : AEStronglyMeasurable U μ) (hlo : ∀ x, m ≤ U x) (hhi : ∀ x, U x ≤ M) :
    ∫ x, tiltDensity μ U x ∂μ = 1 := by
  have hZ := ne_of_gt (tiltZ_pos μ hU hlo hhi)
  unfold tiltDensity
  rw [integral_div, ← tiltZ, div_self hZ]

omit [IsProbabilityMeasure μ] in
/-- Adding a constant `c` to the potential leaves `tiltDensity` invariant. -/
lemma tiltDensity_add_const {U : G → ℝ} (c : ℝ) (x : G) :
    tiltDensity μ (fun y => U y + c) x = tiltDensity μ U x := by
  unfold tiltDensity tiltZ
  have hexp : (fun y => Real.exp (U y + c)) = fun y => Real.exp c * Real.exp (U y) := by
    funext y; rw [Real.exp_add, mul_comm]
  rw [hexp, integral_const_mul]
  have hc : Real.exp c ≠ 0 := ne_of_gt (Real.exp_pos c)
  dsimp only
  rw [Real.exp_add, mul_comm (Real.exp (U x)), mul_div_mul_left _ _ hc]

/-- **Conventional TV Normalization Proof (Part 1 — Upper Bound on Every Measurable Event):**
    For every measurable set `A`, `|∫_A p_U ∂μ - ∫_A p_V ∂μ| ≤ boltzmannTV μ U V`. -/
theorem abs_setIntegral_tiltDensity_sub_le_tv
    {U V : G → ℝ} {mU MU mV MV : ℝ}
    (hU : AEStronglyMeasurable U μ) (hUlo : ∀ x, mU ≤ U x) (hUhi : ∀ x, U x ≤ MU)
    (hV : AEStronglyMeasurable V μ) (hVlo : ∀ x, mV ≤ V x) (hVhi : ∀ x, V x ≤ MV)
    {A : Set G} (hA : MeasurableSet A) :
    |(∫ x in A, tiltDensity μ U x ∂μ) - (∫ x in A, tiltDensity μ V x ∂μ)| ≤
      boltzmannTV μ U V := by
  have hpU := integrable_tiltDensity μ hU hUlo hUhi
  have hpV := integrable_tiltDensity μ hV hVlo hVhi
  have hpU1 := integral_tiltDensity_eq_one μ hU hUlo hUhi
  have hpV1 := integral_tiltDensity_eq_one μ hV hVlo hVhi
  have hsub_int : Integrable (fun x => tiltDensity μ U x - tiltDensity μ V x) μ := hpU.sub hpV
  have htot0 : ∫ x, (tiltDensity μ U x - tiltDensity μ V x) ∂μ = 0 := by
    rw [integral_sub hpU hpV, hpU1, hpV1, sub_self]
  have hsplit : (∫ x in A, (tiltDensity μ U x - tiltDensity μ V x) ∂μ) +
      (∫ x in Aᶜ, (tiltDensity μ U x - tiltDensity μ V x) ∂μ) = 0 := by
    rw [integral_add_compl hA hsub_int, htot0]
  have hA_eq : (∫ x in A, tiltDensity μ U x ∂μ) - (∫ x in A, tiltDensity μ V x ∂μ) =
      ∫ x in A, (tiltDensity μ U x - tiltDensity μ V x) ∂μ :=
    (integral_sub hpU.integrableOn hpV.integrableOn).symm
  have h1 : |∫ x in A, (tiltDensity μ U x - tiltDensity μ V x) ∂μ| ≤
      ∫ x in A, |tiltDensity μ U x - tiltDensity μ V x| ∂μ :=
    abs_integral_le_integral_abs
  have h2 : |∫ x in Aᶜ, (tiltDensity μ U x - tiltDensity μ V x) ∂μ| ≤
      ∫ x in Aᶜ, |tiltDensity μ U x - tiltDensity μ V x| ∂μ :=
    abs_integral_le_integral_abs
  have hneg : ∫ x in Aᶜ, (tiltDensity μ U x - tiltDensity μ V x) ∂μ =
      -(∫ x in A, (tiltDensity μ U x - tiltDensity μ V x) ∂μ) := by linarith
  rw [hneg, abs_neg] at h2
  have hsum_abs : (∫ x in A, |tiltDensity μ U x - tiltDensity μ V x| ∂μ) +
      (∫ x in Aᶜ, |tiltDensity μ U x - tiltDensity μ V x| ∂μ) =
      ∫ x, |tiltDensity μ U x - tiltDensity μ V x| ∂μ :=
    integral_add_compl hA hsub_int.abs
  unfold boltzmannTV
  rw [hA_eq]
  linarith

/-- **Conventional TV Normalization Proof (Part 2 — Exact Attainment):**
    On `A := {x | tiltDensity μ V x ≤ tiltDensity μ U x}`,
    `∫_A p_U ∂μ - ∫_A p_V ∂μ = boltzmannTV μ U V`, confirming `TV = sup_A |P(A) - Q(A)|`. -/
theorem boltzmannTV_attained
    {U V : G → ℝ} {mU MU mV MV : ℝ}
    (hU : Measurable U) (hUlo : ∀ x, mU ≤ U x) (hUhi : ∀ x, U x ≤ MU)
    (hV : Measurable V) (hVlo : ∀ x, mV ≤ V x) (hVhi : ∀ x, V x ≤ MV) :
    let A : Set G := {x | tiltDensity μ V x ≤ tiltDensity μ U x}
    MeasurableSet A ∧
      (∫ x in A, tiltDensity μ U x ∂μ) - (∫ x in A, tiltDensity μ V x ∂μ) =
        boltzmannTV μ U V := by
  intro A
  have hpU_meas : Measurable (tiltDensity μ U) :=
    (Real.continuous_exp.measurable.comp hU).div_const _
  have hpV_meas : Measurable (tiltDensity μ V) :=
    (Real.continuous_exp.measurable.comp hV).div_const _
  have hA : MeasurableSet A := measurableSet_le hpV_meas hpU_meas
  refine ⟨hA, ?_⟩
  have hpU := integrable_tiltDensity μ hU.aestronglyMeasurable hUlo hUhi
  have hpV := integrable_tiltDensity μ hV.aestronglyMeasurable hVlo hVhi
  have hpU1 := integral_tiltDensity_eq_one μ hU.aestronglyMeasurable hUlo hUhi
  have hpV1 := integral_tiltDensity_eq_one μ hV.aestronglyMeasurable hVlo hVhi
  have hsub_int : Integrable (fun x => tiltDensity μ U x - tiltDensity μ V x) μ := hpU.sub hpV
  have hsplit_sub : (∫ x in A, (tiltDensity μ U x - tiltDensity μ V x) ∂μ) +
      (∫ x in Aᶜ, (tiltDensity μ U x - tiltDensity μ V x) ∂μ) = 0 := by
    rw [integral_add_compl hA hsub_int, integral_sub hpU hpV, hpU1, hpV1, sub_self]
  have hsplit_abs : (∫ x in A, |tiltDensity μ U x - tiltDensity μ V x| ∂μ) +
      (∫ x in Aᶜ, |tiltDensity μ U x - tiltDensity μ V x| ∂μ) =
      ∫ x, |tiltDensity μ U x - tiltDensity μ V x| ∂μ :=
    integral_add_compl hA hsub_int.abs
  have hOnA : ∫ x in A, |tiltDensity μ U x - tiltDensity μ V x| ∂μ =
      ∫ x in A, (tiltDensity μ U x - tiltDensity μ V x) ∂μ := by
    refine setIntegral_congr_fun hA fun x hx => ?_
    exact abs_of_nonneg (sub_nonneg.mpr hx)
  have hOnAc : ∫ x in Aᶜ, |tiltDensity μ U x - tiltDensity μ V x| ∂μ =
      -(∫ x in Aᶜ, (tiltDensity μ U x - tiltDensity μ V x) ∂μ) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun hA.compl fun x hx => ?_
    have hlt : tiltDensity μ U x < tiltDensity μ V x := not_le.mp hx
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
  have hA_eq : (∫ x in A, tiltDensity μ U x ∂μ) - (∫ x in A, tiltDensity μ V x ∂μ) =
      ∫ x in A, (tiltDensity μ U x - tiltDensity μ V x) ∂μ :=
    (integral_sub hpU.integrableOn hpV.integrableOn).symm
  unfold boltzmannTV
  rw [hA_eq, ← hsplit_abs, hOnA, hOnAc]
  linarith

/-- Pointwise convex-chord inequality for `|r - m|` on `[a, b]`:
    for all `a ≤ r ≤ b` and `a ≤ m ≤ b`,
    `(b - a) * |r - m| ≤ 2 * (b - m) * (m - a) + (b + a - 2 * m) * (r - m)`. -/
private lemma chord_abs_sub_le {a b m r : ℝ}
    (hra : a ≤ r) (hrb : r ≤ b) (hma : a ≤ m) (hmb : m ≤ b) :
    (b - a) * |r - m| ≤ 2 * (b - m) * (m - a) + (b + a - 2 * m) * (r - m) := by
  rcases le_total m r with hmr | hrm
  · rw [abs_of_nonneg (sub_nonneg.mpr hmr)]
    nlinarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hrm)]
    nlinarith

/-- **Sharp Generic Boltzmann Tilt Total-Variation Bound (`TV ≤ Real.tanh (Δ / 4)`):**
    For ANY probability space `(G, μ)` and bounded measurable potentials `U, V : G → ℝ`
    with oscillation bound `∀ x, c - Δ / 2 ≤ U x - V x ∧ U x - V x ≤ c + Δ / 2` (`Δ ≥ 0`),
    the conventional total variation distance satisfies
    `boltzmannTV μ U V ≤ Real.tanh (Δ / 4)`.

    Proof: shift `V' = V + c` (preserving `tiltDensity`), set `R(x) = exp(U(x) - V'(x)) ∈
    [e^{-Δ/2}, e^{Δ/2}]`, integrate the exact convex-chord inequality for `|R - E_q[R]|`
    against `q dμ`, and apply AM–GM `m + 1/m ≥ 2` to obtain
    `TV ≤ (e^{Δ/2} + e^{-Δ/2} - 2) / (e^{Δ/2} - e^{-Δ/2}) = tanh(Δ/4)`. -/
theorem boltzmann_tv_le_tanh_quarter_osc
    {U V : G → ℝ} {mU MU mV MV c Δ : ℝ}
    (hΔ : 0 ≤ Δ)
    (hU : AEStronglyMeasurable U μ) (hUlo : ∀ x, mU ≤ U x) (hUhi : ∀ x, U x ≤ MU)
    (hV : AEStronglyMeasurable V μ) (hVlo : ∀ x, mV ≤ V x) (hVhi : ∀ x, V x ≤ MV)
    (hosc : ∀ x, c - Δ / 2 ≤ U x - V x ∧ U x - V x ≤ c + Δ / 2) :
    boltzmannTV μ U V ≤ Real.tanh (Δ / 4) := by
  -- Shift V by c so that |U x - V' x| ≤ Δ / 2 without changing tiltDensity.
  set V' : G → ℝ := fun x => V x + c
  have hV'_meas : AEStronglyMeasurable V' μ := hV.add aestronglyMeasurable_const
  have hV'_lo : ∀ x, mV + c ≤ V' x := fun x => by dsimp [V']; linarith [hVlo x]
  have hV'_hi : ∀ x, V' x ≤ MV + c := fun x => by dsimp [V']; linarith [hVhi x]
  have hV'_dens : ∀ x, tiltDensity μ V' x = tiltDensity μ V x :=
    fun x => tiltDensity_add_const μ c x
  have htv_eq : boltzmannTV μ U V = boltzmannTV μ U V' := by
    unfold boltzmannTV; simp_rw [hV'_dens]
  rw [htv_eq]
  -- Handle Δ = 0 separately.
  rcases eq_or_lt_of_le hΔ with rfl | hΔ_pos
  · have hUV' : U = V' := by
      funext x
      have hx := hosc x
      dsimp [V']; linarith
    rw [hUV']
    unfold boltzmannTV
    simp [Real.tanh_eq_sinh_div_cosh]
  -- Case Δ > 0: let a = exp(-Δ/2) < b = exp(Δ/2), R(x) = exp(U x - V' x) ∈ [a, b].
  set a : ℝ := Real.exp (-(Δ / 2))
  set b : ℝ := Real.exp (Δ / 2)
  have ha_pos : 0 < a := Real.exp_pos _
  have hb_pos : 0 < b := Real.exp_pos _
  have hab_lt : a < b := Real.exp_lt_exp.mpr (by linarith)
  have hab_pos : 0 < b - a := sub_pos.mpr hab_lt
  have hab_prod : a * b = 1 := by
    dsimp [a, b]; rw [← Real.exp_add]; simp
  set R : G → ℝ := fun x => Real.exp (U x - V' x)
  have hR_lo : ∀ x, a ≤ R x := fun x =>
    Real.exp_le_exp.mpr (by dsimp [V']; linarith [(hosc x).1])
  have hR_hi : ∀ x, R x ≤ b := fun x =>
    Real.exp_le_exp.mpr (by dsimp [V']; linarith [(hosc x).2])
  have hZU_pos : 0 < tiltZ μ U := tiltZ_pos μ hU hUlo hUhi
  have hZV'_pos : 0 < tiltZ μ V' := tiltZ_pos μ hV'_meas hV'_lo hV'_hi
  set m : ℝ := tiltZ μ U / tiltZ μ V'
  have hm_pos : 0 < m := div_pos hZU_pos hZV'_pos
  have hq_nn : ∀ x, 0 ≤ tiltDensity μ V' x := tiltDensity_nonneg μ hV'_meas hV'_lo hV'_hi
  have hq_int : Integrable (tiltDensity μ V') μ := integrable_tiltDensity μ hV'_meas hV'_lo hV'_hi
  have hq_one : ∫ x, tiltDensity μ V' x ∂μ = 1 :=
    integral_tiltDensity_eq_one μ hV'_meas hV'_lo hV'_hi
  have hRq_eq : ∀ x, R x * tiltDensity μ V' x = Real.exp (U x) / tiltZ μ V' := by
    intro x
    dsimp [R, tiltDensity]
    rw [← mul_div_assoc, ← Real.exp_add]
    congr 2; ring
  have hRq_int : Integrable (fun x => R x * tiltDensity μ V' x) μ := by
    simp_rw [hRq_eq]
    exact (integrable_exp_bounded μ hU hUlo hUhi).div_const (tiltZ μ V')
  have hRq_mean : ∫ x, R x * tiltDensity μ V' x ∂μ = m := by
    simp_rw [hRq_eq]
    rw [integral_div]
    rfl
  have hm_lo : a ≤ m := by
    rw [← hRq_mean]
    have hmono := integral_mono (hq_int.const_mul a) hRq_int
      (fun x => mul_le_mul_of_nonneg_right (hR_lo x) (hq_nn x))
    rwa [integral_const_mul, hq_one, mul_one] at hmono
  have hm_hi : m ≤ b := by
    rw [← hRq_mean]
    have hmono := integral_mono hRq_int (hq_int.const_mul b)
      (fun x => mul_le_mul_of_nonneg_right (hR_hi x) (hq_nn x))
    rwa [integral_const_mul, hq_one, mul_one] at hmono
  -- Express |p_U - p_{V'}| = |R - m| * q / m.
  have hdiff_eq : ∀ x, |tiltDensity μ U x - tiltDensity μ V' x| =
      (|R x - m| * tiltDensity μ V' x) / m := by
    intro x
    have hpU_eq : tiltDensity μ U x = (R x / m) * tiltDensity μ V' x := by
      dsimp [tiltDensity, m, R]
      have hZU_ne : tiltZ μ U ≠ 0 := ne_of_gt hZU_pos
      have hZV'_ne : tiltZ μ V' ≠ 0 := ne_of_gt hZV'_pos
      have hexp : Real.exp (U x - V' x) * Real.exp (V' x) = Real.exp (U x) := by
        rw [← Real.exp_add]; ring_nf
      field_simp [hZU_ne, hZV'_ne]
      linarith
    rw [hpU_eq]
    have hfac : (R x / m) * tiltDensity μ V' x - tiltDensity μ V' x =
        ((R x - m) * tiltDensity μ V' x) / m := by
      field_simp [ne_of_gt hm_pos]
    rw [hfac, abs_div, abs_of_pos hm_pos, abs_mul, abs_of_nonneg (hq_nn x)]
  -- Integrate the convex-chord bound against q dμ.
  have hAbs_int : Integrable (fun x => |R x - m| * tiltDensity μ V' x) μ := by
    have hpU_int := integrable_tiltDensity μ hU hUlo hUhi
    have heq : (fun x => |R x - m| * tiltDensity μ V' x) =
        fun x => m * |tiltDensity μ U x - tiltDensity μ V' x| := by
      funext x; rw [hdiff_eq x]; field_simp [ne_of_gt hm_pos]
    rw [heq]
    exact (hpU_int.sub hq_int).abs.const_mul m
  have hRsub_int : Integrable (fun x => (R x - m) * tiltDensity μ V' x) μ := by
    have heq : (fun x => (R x - m) * tiltDensity μ V' x) =
        fun x => R x * tiltDensity μ V' x - m * tiltDensity μ V' x := by
      funext x; ring
    rw [heq]
    exact hRq_int.sub (hq_int.const_mul m)
  have hRsub_zero : ∫ x, (R x - m) * tiltDensity μ V' x ∂μ = 0 := by
    have heq : (fun x => (R x - m) * tiltDensity μ V' x) =
        fun x => R x * tiltDensity μ V' x - m * tiltDensity μ V' x := by
      funext x; ring
    rw [heq, integral_sub hRq_int (hq_int.const_mul m), integral_const_mul, hRq_mean, hq_one,
      mul_one, sub_self]
  have hpt_chord : ∀ x, (b - a) * (|R x - m| * tiltDensity μ V' x) ≤
      (2 * (b - m) * (m - a)) * tiltDensity μ V' x +
        (b + a - 2 * m) * ((R x - m) * tiltDensity μ V' x) := by
    intro x
    have hc := chord_abs_sub_le (hR_lo x) (hR_hi x) hm_lo hm_hi
    have hmul := mul_le_mul_of_nonneg_right hc (hq_nn x)
    linarith
  have hRHS_int : Integrable (fun x => (2 * (b - m) * (m - a)) * tiltDensity μ V' x +
      (b + a - 2 * m) * ((R x - m) * tiltDensity μ V' x)) μ :=
    (hq_int.const_mul (2 * (b - m) * (m - a))).add (hRsub_int.const_mul (b + a - 2 * m))
  have hint_chord := integral_mono (hAbs_int.const_mul (b - a)) hRHS_int hpt_chord
  rw [integral_const_mul, integral_add (hq_int.const_mul _) (hRsub_int.const_mul _),
    integral_const_mul, integral_const_mul, hq_one, hRsub_zero, mul_one, mul_zero, add_zero]
    at hint_chord
  -- Hence TV ≤ (b - m) * (m - a) / ((b - a) * m).
  have hTV_le_quad : boltzmannTV μ U V' ≤ ((b - m) * (m - a)) / ((b - a) * m) := by
    unfold boltzmannTV
    simp_rw [hdiff_eq]
    rw [integral_div]
    rw [le_div_iff₀ (mul_pos hab_pos hm_pos)]
    have h1 : (1 / 2 : ℝ) * ((∫ x, |R x - m| * tiltDensity μ V' x ∂μ) / m) * ((b - a) * m) =
        (1 / 2 : ℝ) * ((b - a) * ∫ x, |R x - m| * tiltDensity μ V' x ∂μ) := by
      field_simp [ne_of_gt hm_pos]
    rw [h1]
    linarith
  -- AM-GM: (b - m) * (m - a) / m = (b + a) - (m + 1/m) ≤ b + a - 2.
  have hAMGM : (b - m) * (m - a) ≤ (b + a - 2) * m := by
    have hsq : 0 ≤ (m - 1) ^ 2 := sq_nonneg (m - 1)
    nlinarith [hab_prod]
  have hTV_le_ab : boltzmannTV μ U V' ≤ (b + a - 2) / (b - a) := by
    refine le_trans hTV_le_quad ?_
    rw [div_le_div_iff₀ (mul_pos hab_pos hm_pos) hab_pos]
    have : (b - m) * (m - a) * (b - a) ≤ (b + a - 2) * m * (b - a) :=
      mul_le_mul_of_nonneg_right hAMGM (le_of_lt hab_pos)
    linarith
  -- Finally, (exp(Δ/2) + exp(-Δ/2) - 2) / (exp(Δ/2) - exp(-Δ/2)) = tanh(Δ/4).
  have htanh_eq : (b + a - 2) / (b - a) = Real.tanh (Δ / 4) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    set u : ℝ := Real.exp (Δ / 4)
    set v : ℝ := Real.exp (-(Δ / 4))
    have hu_pos : 0 < u := Real.exp_pos _
    have hv_pos : 0 < v := Real.exp_pos _
    have huv : u * v = 1 := by dsimp [u, v]; rw [← Real.exp_add]; simp
    have hb_eq : b = u ^ 2 := by
      dsimp [b, u]; rw [sq, ← Real.exp_add]; congr 1; ring
    have ha_eq : a = v ^ 2 := by
      dsimp [a, v]; rw [sq, ← Real.exp_add]; congr 1; ring
    have hvu : v < u := Real.exp_lt_exp.mpr (by linarith)
    have huv_sub : u - v ≠ 0 := ne_of_gt (sub_pos.mpr hvu)
    have huv_add : u + v ≠ 0 := ne_of_gt (add_pos hu_pos hv_pos)
    rw [hb_eq, ha_eq]
    have hden : u ^ 2 - v ^ 2 ≠ 0 := by
      have : u ^ 2 - v ^ 2 = (u - v) * (u + v) := by ring
      rw [this]; exact mul_ne_zero huv_sub huv_add
    field_simp [hden, huv_add]
    nlinarith [huv]
  linarith

/-- **Oscillation-Contraction Corollary of `boltzmann_tv_le_tanh_quarter_osc`:**
    For any integrable `f : G → ℝ` with `∀ x, a ≤ f x ∧ f x ≤ b`,
    `|tiltExp μ U f - tiltExp μ V f| ≤ (b - a) * boltzmannTV μ U V`
    and hence `≤ (b - a) * Real.tanh (Δ / 4)`. -/
theorem abs_tiltExp_sub_le_osc_mul_tv
    {U V f : G → ℝ} {mU MU mV MV a b : ℝ}
    (hU : AEStronglyMeasurable U μ) (hUlo : ∀ x, mU ≤ U x) (hUhi : ∀ x, U x ≤ MU)
    (hV : AEStronglyMeasurable V μ) (hVlo : ∀ x, mV ≤ V x) (hVhi : ∀ x, V x ≤ MV)
    (hf : AEStronglyMeasurable f μ) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) :
    |tiltExp μ U f - tiltExp μ V f| ≤ (b - a) * boltzmannTV μ U V := by
  have hpU := integrable_tiltDensity μ hU hUlo hUhi
  have hpV := integrable_tiltDensity μ hV hVlo hVhi
  have hpU1 := integral_tiltDensity_eq_one μ hU hUlo hUhi
  have hpV1 := integral_tiltDensity_eq_one μ hV hVlo hVhi
  set mid : ℝ := (a + b) / 2
  have hfc : ∀ x, |f x - mid| ≤ (b - a) / 2 := fun x =>
    abs_le.mpr ⟨by dsimp [mid]; linarith [hfa x, hfb x], by dsimp [mid]; linarith [hfa x, hfb x]⟩
  have hM : ∃ M : ℝ, ∀ x, |f x| ≤ M := ⟨max |a| |b|, fun x =>
    abs_le.mpr ⟨by linarith [hfa x, neg_abs_le a, le_max_left |a| |b|],
                by linarith [hfb x, le_abs_self b, le_max_right |a| |b|]⟩⟩
  rcases hM with ⟨M, hM⟩
  have hfpU : Integrable (fun x => f x * tiltDensity μ U x) μ := by
    refine Integrable.mono' (hpU.norm.const_mul M) (hf.mul hpU.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _)
  have hfpV : Integrable (fun x => f x * tiltDensity μ V x) μ := by
    refine Integrable.mono' (hpV.norm.const_mul M) (hf.mul hpV.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _)
  have hshift : tiltExp μ U f - tiltExp μ V f =
      ∫ x, (f x - mid) * (tiltDensity μ U x - tiltDensity μ V x) ∂μ := by
    unfold tiltExp
    rw [← integral_sub hfpU hfpV]
    have hsub1 : Integrable (fun x => f x * tiltDensity μ U x - f x * tiltDensity μ V x) μ :=
      hfpU.sub hfpV
    have hsub2 : Integrable (fun x => mid * (tiltDensity μ U x - tiltDensity μ V x)) μ :=
      (hpU.sub hpV).const_mul mid
    have heq : (fun x => (f x - mid) * (tiltDensity μ U x - tiltDensity μ V x)) =
        fun x => (f x * tiltDensity μ U x - f x * tiltDensity μ V x) -
          mid * (tiltDensity μ U x - tiltDensity μ V x) := by
      funext x; ring
    rw [heq, integral_sub hsub1 hsub2, integral_const_mul,
      integral_sub hpU hpV, hpU1, hpV1, sub_self, mul_zero, sub_zero]
  rw [hshift]
  have habs_int : Integrable (fun x => |tiltDensity μ U x - tiltDensity μ V x|) μ :=
    (hpU.sub hpV).abs
  have hprod_int : Integrable (fun x => |(f x - mid) * (tiltDensity μ U x - tiltDensity μ V x)|) μ := by
    refine Integrable.mono' (habs_int.const_mul ((b - a) / 2))
      (continuous_abs.comp_aestronglyMeasurable
        ((hf.sub aestronglyMeasurable_const).mul (hpU.sub hpV).aestronglyMeasurable)) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hfc x) (abs_nonneg _)
  calc
    |∫ x, (f x - mid) * (tiltDensity μ U x - tiltDensity μ V x) ∂μ|
        ≤ ∫ x, |(f x - mid) * (tiltDensity μ U x - tiltDensity μ V x)| ∂μ :=
          abs_integral_le_integral_abs
    _ ≤ ∫ x, ((b - a) / 2) * |tiltDensity μ U x - tiltDensity μ V x| ∂μ := by
          refine integral_mono hprod_int (habs_int.const_mul _) fun x => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hfc x) (abs_nonneg _)
    _ = (b - a) * boltzmannTV μ U V := by
          rw [integral_const_mul]; unfold boltzmannTV; ring

theorem boltzmann_exp_diff_le_osc_mul_tanh
    {U V f : G → ℝ} {mU MU mV MV c Δ a b : ℝ}
    (hΔ : 0 ≤ Δ)
    (hU : AEStronglyMeasurable U μ) (hUlo : ∀ x, mU ≤ U x) (hUhi : ∀ x, U x ≤ MU)
    (hV : AEStronglyMeasurable V μ) (hVlo : ∀ x, mV ≤ V x) (hVhi : ∀ x, V x ≤ MV)
    (hosc : ∀ x, c - Δ / 2 ≤ U x - V x ∧ U x - V x ≤ c + Δ / 2)
    (hf : AEStronglyMeasurable f μ) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) :
    |tiltExp μ U f - tiltExp μ V f| ≤ (b - a) * Real.tanh (Δ / 4) := by
  have hba : 0 ≤ b - a := by
    have hne : Nonempty G := Measure.nonempty_of_neZero μ
    obtain ⟨x₀⟩ := hne
    linarith [hfa x₀, hfb x₀]
  exact le_trans (abs_tiltExp_sub_le_osc_mul_tv μ hU hUlo hUhi hV hVlo hVhi hf hfa hfb)
    (mul_le_mul_of_nonneg_left
      (boltzmann_tv_le_tanh_quarter_osc μ hΔ hU hUlo hUhi hV hVlo hVhi hosc) hba)

-- ----------------------------------------------------------------------------
-- Explicit Comparison of All Three 4D Strong-Coupling Thresholds in the Codebase
-- ----------------------------------------------------------------------------

/-- Sharp 4D `SU(2)` Dobrushin uniqueness threshold `β_* = artanh(1/18) = (1/2) log(19/17)`
    (`≈ 0.05561`), arising from `18 * Real.tanh β < 1` (`TV ≤ tanh(4β/4) = tanh β`). -/
noncomputable def su2SharpDobrushinThreshold : ℝ :=
  Real.artanh (1 / 18 : ℝ)

/-- Previous threshold in `WilsonSixStapleEffectiveMarginalBridge`: `1 / 36 ≈ 0.02778`
    (arising from the factor-of-2 looser bound `18 * (2β) = 36β < 1`). -/
noncomputable def su2LinearDobrushinThreshold : ℝ :=
  (1 / 36 : ℝ)

/-- Previous threshold in `SU2WilsonPhysicalMixingAndGapBridge`: `(1 / 4) * log(18 / 17) ≈ 0.01429`
    (arising from `18 * (1 - exp(-4β)) < 1`). -/
noncomputable def su2ExpDobrushinThreshold : ℝ :=
  su2Wilson4DDobrushinThreshold

lemma su2SharpDobrushinThreshold_eq_half_log :
    su2SharpDobrushinThreshold = (1 / 2 : ℝ) * Real.log (19 / 17 : ℝ) := by
  unfold su2SharpDobrushinThreshold
  rw [Real.artanh_eq_half_log (by constructor <;> norm_num)]
  congr 2; norm_num

lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x :=
  MathIR.RealTanh.tanh_nonneg hx

lemma tanh_lt_self_of_pos {x : ℝ} (hx : 0 < x) : Real.tanh x < x :=
  MathIR.RealTanh.tanh_lt_self hx

lemma tanh_strictMono : StrictMono Real.tanh :=
  MathIR.RealTanh.tanh_strictMono

/-- **Strict Comparison of All Three 4D Strong-Coupling Thresholds:**
    `0 < (1/4) * log(18/17) < 1/36 < 1/18 < artanh(1/18) = (1/2) * log(19/17)`.
    No factor-of-2 confusion: every threshold is stated for the exact same Wilson action
    `(β / 2) * ∑_p ReTr(U_p) = β * ∑_p halfReTr(U_p)`. -/
theorem su2_dobrushin_thresholds_strict_comparison :
    0 < su2ExpDobrushinThreshold ∧
    su2ExpDobrushinThreshold < su2LinearDobrushinThreshold ∧
    su2LinearDobrushinThreshold < (1 / 18 : ℝ) ∧
    (1 / 18 : ℝ) < su2SharpDobrushinThreshold := by
  refine ⟨su2Wilson4DDobrushinThreshold_pos, ?_, by unfold su2LinearDobrushinThreshold; norm_num, ?_⟩
  · -- (1/4) * log(18/17) < 1/36, since log(1 + 1/17) ≤ 1/17 < 1/9.
    unfold su2ExpDobrushinThreshold su2Wilson4DDobrushinThreshold su2LinearDobrushinThreshold
    have hlog : Real.log (18 / 17 : ℝ) ≤ 18 / 17 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  · -- 1/18 < artanh(1/18), since tanh(1/18) < 1/18 = tanh(artanh(1/18)) and tanh is StrictMono.
    unfold su2SharpDobrushinThreshold
    have hlt : Real.tanh (1 / 18 : ℝ) < Real.tanh (Real.artanh (1 / 18 : ℝ)) := by
      rw [Real.tanh_artanh (by constructor <;> norm_num)]
      exact tanh_lt_self_of_pos (by norm_num)
    by_contra hle
    push Not at hle
    exact absurd hlt (not_lt.mpr (tanh_strictMono.monotone hle))

/-- **Sharp 4D `SU(2)` Dobrushin Contraction Theorem:**
    For all `0 ≤ β < Real.artanh (1 / 18)`, the sharp 4D Dobrushin row-sum bound
    `ρ(β) = 18 * Real.tanh β` satisfies `0 ≤ 18 * Real.tanh β < 1`. -/
theorem su2_sharp_dobrushin_contraction {β : ℝ}
    (hβ0 : 0 ≤ β) (hβlt : β < su2SharpDobrushinThreshold) :
    0 ≤ 18 * Real.tanh β ∧ 18 * Real.tanh β < 1 := by
  refine ⟨mul_nonneg (by norm_num) (tanh_nonneg_of_nonneg hβ0), ?_⟩
  have ht : Real.tanh β < Real.tanh su2SharpDobrushinThreshold := tanh_strictMono hβlt
  unfold su2SharpDobrushinThreshold at ht
  rw [Real.tanh_artanh (by constructor <;> norm_num)] at ht
  linarith

end SharpTiltTV

-- ============================================================================
-- Section 2: Concrete 4D Periodic Torus (Fin L)^4 (L ≥ 3)
--            Links, Plaquettes, Incidence & Exact Neighbor Degree 18
-- ============================================================================

section PeriodicTorus4D

/-- A site on the 4D periodic torus `(Fin L)^4`. -/
abbrev TorusSite (L : ℕ) := Fin 4 → Fin L

/-- Forward unit step `x + e_μ` on the 4D periodic torus `(Fin L)^4` (`L ≥ 1`). -/
def torusStep {L : ℕ} [NeZero L] (x : TorusSite L) (μ : Fin 4) : TorusSite L :=
  Function.update x μ (x μ + 1)

/-- Backward unit step `x - e_μ` on the 4D periodic torus `(Fin L)^4` (`L ≥ 1`). -/
def torusStepBack {L : ℕ} [NeZero L] (x : TorusSite L) (μ : Fin 4) : TorusSite L :=
  Function.update x μ (x μ - 1)

/-- An oriented link on `(Fin L)^4`, given by base site `x` and positive direction `μ : Fin 4`. -/
@[ext]
structure TorusLink (L : ℕ) where
  site : TorusSite L
  dir : Fin 4
  deriving DecidableEq

instance fintypeTorusLink (L : ℕ) : Fintype (TorusLink L) :=
  Fintype.ofEquiv (TorusSite L × Fin 4)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun e => (e.site, e.dir)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- An unoriented plaquette on `(Fin L)^4`, given by base site `x` and `dir1 < dir2`. -/
@[ext]
structure TorusPlaq (L : ℕ) where
  site : TorusSite L
  dir1 : Fin 4
  dir2 : Fin 4
  lt_dir : dir1 < dir2
  deriving DecidableEq

instance fintypeTorusPlaq (L : ℕ) : Fintype (TorusPlaq L) :=
  Fintype.ofEquiv (TorusSite L × { d : Fin 4 × Fin 4 // d.1 < d.2 })
    { toFun := fun p => ⟨p.1, p.2.1.1, p.2.1.2, p.2.2⟩
      invFun := fun p => (p.site, ⟨(p.dir1, p.dir2), p.lt_dir⟩)
      left_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

/-- The 4 oriented boundary links of a plaquette `p = (x, μ, ν)` (`μ < ν`). -/
def torusPlaqLinks {L : ℕ} [NeZero L] (p : TorusPlaq L) : Fin 4 → TorusLink L
  | ⟨0, _⟩ => ⟨p.site, p.dir1⟩
  | ⟨1, _⟩ => ⟨torusStep p.site p.dir1, p.dir2⟩
  | ⟨2, _⟩ => ⟨torusStep p.site p.dir2, p.dir1⟩
  | ⟨3, _⟩ => ⟨p.site, p.dir2⟩

/-- Plaquette holonomy `U_p = U(e_0) * U(e_1) * U(e_2)⁻¹ * U(e_3)⁻¹ ∈ SU(2)`. -/
def torusPlaqHolonomy {L : ℕ} [NeZero L] (ω : TorusLink L → SU2Mat) (p : TorusPlaq L) : SU2Mat :=
  ω (torusPlaqLinks p 0) * ω (torusPlaqLinks p 1) *
    (ω (torusPlaqLinks p 2))⁻¹ * (ω (torusPlaqLinks p 3))⁻¹

/-- Incidence predicate: link `e` lies in the boundary of plaquette `p`. -/
def TorusLinkInPlaq {L : ℕ} [NeZero L] (e : TorusLink L) (p : TorusPlaq L) : Prop :=
  ∃ k : Fin 4, torusPlaqLinks p k = e

instance decidableTorusLinkInPlaq {L : ℕ} [NeZero L] (e : TorusLink L) (p : TorusPlaq L) :
    Decidable (TorusLinkInPlaq e p) := by
  unfold TorusLinkInPlaq; infer_instance

/-- Two links `e, e'` on `(Fin L)^4` are neighbors iff `e ≠ e'` and they share a plaquette. -/
def TorusLinkNeighbor {L : ℕ} [NeZero L] (e e' : TorusLink L) : Prop :=
  e ≠ e' ∧ ∃ p : TorusPlaq L, TorusLinkInPlaq e p ∧ TorusLinkInPlaq e' p

instance decidableTorusLinkNeighbor {L : ℕ} [NeZero L] (e e' : TorusLink L) :
    Decidable (TorusLinkNeighbor e e') := by
  unfold TorusLinkNeighbor; infer_instance

/-- Finset of all neighboring links of `e` on `(Fin L)^4`. -/
def torusNeighborLinks {L : ℕ} [NeZero L] (e : TorusLink L) : Finset (TorusLink L) :=
  Finset.univ.filter (fun e' => TorusLinkNeighbor e e')

-- Arithmetic helpers on `Fin L` for `L ≥ 3`: `a + 1 ≠ a` and `a + 1 ≠ a - 1`.
private lemma fin_add_one_ne_self {L : ℕ} (hL : 3 ≤ L) [NeZero L] (a : Fin L) :
    a + 1 ≠ a := by
  intro h
  have h1 : (1 : Fin L) = 0 := by
    have := congrArg (fun z => z - a) h
    simpa using this
  have hval := congrArg Fin.val h1
  have h1val : ((1 : Fin L) : ℕ) = 1 % L := Fin.val_one' L
  rw [h1val, Nat.mod_eq_of_lt (by omega)] at hval
  simp at hval

private lemma fin_sub_one_ne_self {L : ℕ} (hL : 3 ≤ L) [NeZero L] (a : Fin L) :
    a - 1 ≠ a := by
  intro h
  have h1 : a = a + 1 := by
    have := congrArg (fun z => z + 1) h
    simpa [sub_add_cancel] using this
  exact fin_add_one_ne_self hL a h1.symm

private lemma fin_add_one_ne_sub_one {L : ℕ} (hL : 3 ≤ L) [NeZero L] (a : Fin L) :
    a + 1 ≠ a - 1 := by
  intro h
  have h2 : (1 : Fin L) + 1 = 0 := by
    have hstep := congrArg (fun z => z - a + 1) h
    have hL1 : (a + 1) - a + 1 = (1 : Fin L) + 1 := by
      rw [add_sub_cancel_left]
    have hR1 : (a - 1) - a + 1 = (0 : Fin L) := by
      rw [sub_sub_cancel_left, neg_add_cancel]
    rw [hL1, hR1] at hstep
    exact hstep
  have hval : (((1 : Fin L) + 1 : Fin L) : ℕ) = 0 := congrArg Fin.val h2
  have h1val : ((1 : Fin L) : ℕ) = 1 % L := Fin.val_one' L
  have h1m : 1 % L = 1 := Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1val, h1m, Nat.mod_eq_of_lt (by omega)] at hval
  omega

private lemma fin_no_two_cycle {L : ℕ} (hL : 3 ≤ L) [NeZero L] {x y : Fin L}
    (h1 : x = y + 1) (h2 : x + 1 = y) : False := by
  have h3 : x = y - 1 := eq_sub_of_add_eq h2
  exact fin_add_one_ne_sub_one hL y (h1.symm.trans h3)

private lemma torusStep_apply_eq {L : ℕ} [NeZero L] (x : TorusSite L) (μ : Fin 4) :
    torusStep x μ μ = x μ + 1 := by
  simp [torusStep]

private lemma torusStep_apply_ne {L : ℕ} [NeZero L] (x : TorusSite L) {μ ν : Fin 4} (h : ν ≠ μ) :
    torusStep x μ ν = x ν := by
  simp [torusStep, h]

private lemma torusStepBack_apply_eq {L : ℕ} [NeZero L] (x : TorusSite L) (μ : Fin 4) :
    torusStepBack x μ μ = x μ - 1 := by
  simp [torusStepBack]

private lemma torusStepBack_apply_ne {L : ℕ} [NeZero L] (x : TorusSite L) {μ ν : Fin 4} (h : ν ≠ μ) :
    torusStepBack x μ ν = x ν := by
  simp [torusStepBack, h]

private lemma torusStep_torusStepBack {L : ℕ} [NeZero L] (x : TorusSite L) (μ : Fin 4) :
    torusStep (torusStepBack x μ) μ = x := by
  funext ν
  by_cases h : ν = μ
  · subst h; simp [torusStep, torusStepBack]
  · simp [torusStep, torusStepBack, h]

private lemma torusStepBack_torusStep {L : ℕ} [NeZero L] (x : TorusSite L) (μ : Fin 4) :
    torusStepBack (torusStep x μ) μ = x := by
  funext ν
  by_cases h : ν = μ
  · subst h; simp [torusStep, torusStepBack]
  · simp [torusStep, torusStepBack, h]

/-- **4D Periodic Torus Incidence Uniqueness (`L ≥ 3`):**
    On `(Fin L)^4` with `L ≥ 3`, any two distinct links `e₁ ≠ e₂` share AT MOST ONE plaquette.
    (Fails at `L = 2`, where `x + e_ν = x - e_ν` causes opposite links to coincide.) -/
theorem torus_distinct_links_share_at_most_one_plaq
    {L : ℕ} (hL : 3 ≤ L) [NeZero L]
    {e₁ e₂ : TorusLink L} (hne : e₁ ≠ e₂) {p q : TorusPlaq L}
    (h1p : TorusLinkInPlaq e₁ p) (h2p : TorusLinkInPlaq e₂ p)
    (h1q : TorusLinkInPlaq e₁ q) (h2q : TorusLinkInPlaq e₂ q) :
    p = q := by
  have h1ne : ∀ a : Fin L, a + 1 ≠ a := fun a => fin_add_one_ne_self hL a
  have h2ne : ∀ a : Fin L, a + 1 ≠ a - 1 := fun a => fin_add_one_ne_sub_one hL a
  have hp_ne : p.dir1 ≠ p.dir2 := ne_of_lt p.lt_dir
  have hq_ne : q.dir1 ≠ q.dir2 := ne_of_lt q.lt_dir
  -- Determine the set of plaquette directions `{p.dir1, p.dir2}` from `e₁, e₂`.
  have hdirs_of : ∀ (r : TorusPlaq L), TorusLinkInPlaq e₁ r → TorusLinkInPlaq e₂ r →
      ∀ ν : Fin 4, (ν = r.dir1 ∨ ν = r.dir2) ↔
        (ν = e₁.dir ∨ ν = e₂.dir ∨ e₁.site ν ≠ e₂.site ν) := by
    intro r ⟨k1, hk1⟩ ⟨k2, hk2⟩ ν
    have hr_ne : r.dir1 ≠ r.dir2 := ne_of_lt r.lt_dir
    have h12 : torusPlaqLinks r k1 ≠ torusPlaqLinks r k2 := by rw [hk1, hk2]; exact hne
    rw [← hk1, ← hk2]
    fin_cases k1 <;> fin_cases k2 <;> simp only [torusPlaqLinks] at h12 ⊢
    all_goals try exact absurd rfl h12
    all_goals
      by_cases h1 : ν = r.dir1 <;> by_cases h2 : ν = r.dir2
      · exact absurd (h1.symm.trans h2) hr_ne
      · subst h1; simp [torusStep, hr_ne, h1ne]; try omega
      · subst h2; simp [torusStep, hr_ne.symm, h1ne]; try omega
      · simp [torusStep, h1, h2]
  have hdirs : ∀ ν : Fin 4, (ν = p.dir1 ∨ ν = p.dir2) ↔ (ν = q.dir1 ∨ ν = q.dir2) := fun ν =>
    (hdirs_of p h1p h2p ν).trans (hdirs_of q h1q h2q ν).symm
  have hd1 : p.dir1 = q.dir1 := by
    have hp1 := (hdirs p.dir1).mp (Or.inl rfl)
    have hq1 := (hdirs q.dir1).mpr (Or.inl rfl)
    have hplt : p.dir1.val < p.dir2.val := p.lt_dir
    have hqlt : q.dir1.val < q.dir2.val := q.lt_dir
    rcases hp1 with h | h <;> rcases hq1 with h' | h'
    · exact h
    · exact h
    · exact h'.symm
    · exfalso; have := congrArg Fin.val h; have := congrArg Fin.val h'; omega
  have hd2 : p.dir2 = q.dir2 := by
    have hp2 := (hdirs p.dir2).mp (Or.inr rfl)
    have hq2 := (hdirs q.dir2).mpr (Or.inr rfl)
    have hplt : p.dir1.val < p.dir2.val := p.lt_dir
    have hqlt : q.dir1.val < q.dir2.val := q.lt_dir
    rcases hp2 with h | h <;> rcases hq2 with h' | h'
    · exfalso; have := congrArg Fin.val h; have := congrArg Fin.val hd1; omega
    · exact h'.symm
    · exact h
    · exact h
  -- Now p and q have the same directions (d1, d2); show p.site = q.site.
  rcases h1p with ⟨k1p, hk1p⟩
  rcases h2p with ⟨k2p, hk2p⟩
  rcases h1q with ⟨k1q, hk1q⟩
  rcases h2q with ⟨k2q, hk2q⟩
  have hsite : p.site = q.site := by
    funext ν
    have he1 : torusPlaqLinks p k1p = torusPlaqLinks q k1q := hk1p.trans hk1q.symm
    have he2 : torusPlaqLinks p k2p = torusPlaqLinks q k2q := hk2p.trans hk2q.symm
    have he1_dir := congrArg TorusLink.dir he1
    have he2_dir := congrArg TorusLink.dir he2
    have he1_site := fun μ => congrFun (congrArg TorusLink.site he1) μ
    have he2_site := fun μ => congrFun (congrArg TorusLink.site he2) μ
    have h12 : torusPlaqLinks p k1p ≠ torusPlaqLinks p k2p := by rw [hk1p, hk2p]; exact hne
    fin_cases k1p <;> fin_cases k2p <;> fin_cases k1q <;> fin_cases k2q <;>
      simp only [torusPlaqLinks, hd1, hd2] at he1_dir he2_dir he1_site he2_site h12 ⊢
    all_goals try exact absurd rfl h12
    all_goals try exact absurd he1_dir hq_ne
    all_goals try exact absurd he1_dir hq_ne.symm
    all_goals try exact absurd he2_dir hq_ne
    all_goals try exact absurd he2_dir hq_ne.symm
    all_goals
      try (exact he1_site ν)
      try (exact he2_site ν)
      try (
        have hc := he1_site q.dir2
        have hc2 := he2_site q.dir2
        simp only [torusStep, Function.update_self, Function.update_of_ne hq_ne.symm] at hc hc2
        exfalso
        first
        | exact fin_no_two_cycle hL hc hc2
        | exact fin_no_two_cycle hL hc2 hc
        | exact fin_no_two_cycle hL hc.symm hc2.symm
        | exact fin_no_two_cycle hL hc2.symm hc.symm
        | exact h1ne (p.site q.dir2) (hc2.trans hc.symm)
        | exact h1ne (p.site q.dir2) (hc.trans hc2.symm)
        | exact h1ne (q.site q.dir2) (hc.symm.trans hc2)
        | exact h1ne (q.site q.dir2) (hc2.symm.trans hc))
      try (
        have hc := he1_site q.dir1
        have hc2 := he2_site q.dir1
        simp only [torusStep, Function.update_self, Function.update_of_ne hq_ne] at hc hc2
        exfalso
        first
        | exact fin_no_two_cycle hL hc hc2
        | exact fin_no_two_cycle hL hc2 hc
        | exact fin_no_two_cycle hL hc.symm hc2.symm
        | exact fin_no_two_cycle hL hc2.symm hc.symm
        | exact h1ne (p.site q.dir1) (hc2.trans hc.symm)
        | exact h1ne (p.site q.dir1) (hc.trans hc2.symm)
        | exact h1ne (q.site q.dir1) (hc.symm.trans hc2)
        | exact h1ne (q.site q.dir1) (hc2.symm.trans hc))
      try (
        by_cases hν : ν = q.dir2
        · subst hν
          have hc := he1_site q.dir2
          simp only [torusStep, Function.update_self] at hc
          exact add_right_cancel hc
        · have hc := he1_site ν
          simp only [torusStep, Function.update_of_ne hν] at hc
          exact hc)
      try (
        by_cases hν : ν = q.dir1
        · subst hν
          have hc := he1_site q.dir1
          simp only [torusStep, Function.update_self] at hc
          exact add_right_cancel hc
        · have hc := he1_site ν
          simp only [torusStep, Function.update_of_ne hν] at hc
          exact hc)
  cases p; cases q
  simp only [TorusPlaq.mk.injEq] at *
  exact ⟨hsite, hd1, hd2⟩

/-- Explicit enumeration of the 3 directions orthogonal to `μ : Fin 4`. -/
def orthoDir (μ : Fin 4) (idx : Fin 3) : Fin 4 :=
  if idx.val < μ.val then ⟨idx.val, by omega⟩ else ⟨idx.val + 1, by omega⟩

lemma orthoDir_ne (μ : Fin 4) (idx : Fin 3) : orthoDir μ idx ≠ μ := by
  fin_cases μ <;> fin_cases idx <;> decide

lemma orthoDir_injective (μ : Fin 4) : Function.Injective (orthoDir μ) := by
  intro i j hij
  fin_cases μ <;> fin_cases i <;> fin_cases j <;> simp_all [orthoDir]

lemma orthoDir_surjective (μ ν : Fin 4) (h : ν ≠ μ) :
    ∃ idx : Fin 3, orthoDir μ idx = ν := by
  fin_cases μ <;> fin_cases ν <;> first | exact absurd rfl h | decide

/-- The 18 explicit neighboring links of `e = (x, μ)` on `(Fin L)^4`, indexed by
    `(idx : Fin 3, isBack : Bool, slot : Fin 3)`:
    - `slot = 0`: opposite parallel link `(x ± e_ν, μ)`
    - `slot = 1`: orthogonal link at `x` (forward) or `x - e_ν` (backward)
    - `slot = 2`: orthogonal link at `x + e_μ` (forward) or `x + e_μ - e_ν` (backward). -/
def torusNeighborEnum {L : ℕ} [NeZero L] (e : TorusLink L)
    (p : Fin 3 × Bool × Fin 3) : TorusLink L :=
  let ν := orthoDir e.dir p.1
  match p.2.1, p.2.2 with
  | false, ⟨0, _⟩ => ⟨torusStep e.site ν, e.dir⟩
  | false, ⟨1, _⟩ => ⟨e.site, ν⟩
  | false, ⟨2, _⟩ => ⟨torusStep e.site e.dir, ν⟩
  | true,  ⟨0, _⟩ => ⟨torusStepBack e.site ν, e.dir⟩
  | true,  ⟨1, _⟩ => ⟨torusStepBack e.site ν, ν⟩
  | true,  ⟨2, _⟩ => ⟨torusStep (torusStepBack e.site ν) e.dir, ν⟩

/-- Helper: construct a `TorusPlaq L` from site `x` and two distinct directions `μ ≠ ν`. -/
def mkTorusPlaq {L : ℕ} (x : TorusSite L) (μ ν : Fin 4) (hne : μ ≠ ν) : TorusPlaq L :=
  if h : μ < ν then ⟨x, μ, ν, h⟩
  else ⟨x, ν, μ, lt_of_le_of_ne (not_lt.mp h) hne.symm⟩

private lemma mem_mkTorusPlaq_links {L : ℕ} [NeZero L] (x : TorusSite L) {μ ν : Fin 4}
    (hne : μ ≠ ν) :
    TorusLinkInPlaq ⟨x, μ⟩ (mkTorusPlaq x μ ν hne) ∧
    TorusLinkInPlaq ⟨torusStep x ν, μ⟩ (mkTorusPlaq x μ ν hne) ∧
    TorusLinkInPlaq ⟨x, ν⟩ (mkTorusPlaq x μ ν hne) ∧
    TorusLinkInPlaq ⟨torusStep x μ, ν⟩ (mkTorusPlaq x μ ν hne) := by
  unfold mkTorusPlaq
  split_ifs with h
  · exact ⟨⟨0, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨1, rfl⟩⟩
  · exact ⟨⟨3, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩⟩

/-- Every enumerated neighbor of `e` is indeed a `TorusLinkNeighbor` of `e` (for `L ≥ 3`). -/
lemma torusNeighborEnum_is_neighbor {L : ℕ} (hL : 3 ≤ L) [NeZero L]
    (e : TorusLink L) (p : Fin 3 × Bool × Fin 3) :
    TorusLinkNeighbor e (torusNeighborEnum e p) := by
  have h1ne : ∀ a : Fin L, a + 1 ≠ a := fun a => fin_add_one_ne_self hL a
  have hm1ne : ∀ a : Fin L, a - 1 ≠ a := fun a => fin_sub_one_ne_self hL a
  rcases p with ⟨idx, isBack, slot⟩
  set ν := orthoDir e.dir idx
  have hν : ν ≠ e.dir := orthoDir_ne e.dir idx
  have hstep_comm : torusStep (torusStepBack e.site ν) e.dir =
      torusStepBack (torusStep e.site e.dir) ν := by
    funext ρ
    by_cases h1 : ρ = e.dir <;> by_cases h2 : ρ = ν
    · exact absurd (h2.symm.trans h1) hν
    · subst h1; simp [torusStep, torusStepBack, hν.symm]
    · subst h2; simp [torusStep, torusStepBack, hν]
    · simp [torusStep, torusStepBack, h1, h2]
  cases isBack
  · -- Forward plaquette at `e.site` in plane `(e.dir, ν)`
    have hmem := mem_mkTorusPlaq_links e.site hν.symm
    fin_cases slot <;> simp only [torusNeighborEnum]
    · refine ⟨?_, mkTorusPlaq e.site e.dir ν hν.symm, hmem.1, hmem.2.1⟩
      intro heq
      have hs := congrFun (congrArg TorusLink.site heq) ν
      simp only [torusStep, ν, Function.update_self] at hs
      exact h1ne (e.site (orthoDir e.dir idx)) hs.symm
    · refine ⟨?_, mkTorusPlaq e.site e.dir ν hν.symm, hmem.1, hmem.2.2.1⟩
      intro heq
      exact hν (congrArg TorusLink.dir heq).symm
    · refine ⟨?_, mkTorusPlaq e.site e.dir ν hν.symm, hmem.1, hmem.2.2.2⟩
      intro heq
      exact hν (congrArg TorusLink.dir heq).symm
  · -- Backward plaquette at `torusStepBack e.site ν` in plane `(e.dir, ν)`
    have hmem := mem_mkTorusPlaq_links (torusStepBack e.site ν) hν.symm
    have hback : torusStep (torusStepBack e.site ν) ν = e.site :=
      torusStep_torusStepBack e.site ν
    have he_in : TorusLinkInPlaq e (mkTorusPlaq (torusStepBack e.site ν) e.dir ν hν.symm) := by
      have h := hmem.2.1
      rwa [hback] at h
    fin_cases slot <;> simp only [torusNeighborEnum]
    · refine ⟨?_, mkTorusPlaq (torusStepBack e.site ν) e.dir ν hν.symm, he_in, hmem.1⟩
      intro heq
      have hs := congrFun (congrArg TorusLink.site heq) ν
      simp only [torusStepBack, ν, Function.update_self] at hs
      exact hm1ne (e.site (orthoDir e.dir idx)) hs.symm
    · refine ⟨?_, mkTorusPlaq (torusStepBack e.site ν) e.dir ν hν.symm, he_in, hmem.2.2.1⟩
      intro heq
      exact hν (congrArg TorusLink.dir heq).symm
    · refine ⟨?_, mkTorusPlaq (torusStepBack e.site ν) e.dir ν hν.symm, he_in, hmem.2.2.2⟩
      intro heq
      exact hν (congrArg TorusLink.dir heq).symm

/-- Every `TorusLinkNeighbor` of `e` appears in `torusNeighborEnum e`. -/
lemma torusNeighborEnum_surj {L : ℕ} [NeZero L]
    (e e' : TorusLink L) (h : TorusLinkNeighbor e e') :
    ∃ p : Fin 3 × Bool × Fin 3, torusNeighborEnum e p = e' := by
  rcases h with ⟨hne, q, ⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
  have hq_ne : q.dir1 ≠ q.dir2 := ne_of_lt q.lt_dir
  have h12 : torusPlaqLinks q k1 ≠ torusPlaqLinks q k2 := by rw [hk1, hk2]; exact hne
  fin_cases k1 <;> fin_cases k2 <;> simp only [torusPlaqLinks] at hk1 hk2 h12
  all_goals try exact absurd rfl h12
  -- 12 cases: each gives an explicit (idx, isBack, slot)
  · -- k1 = 0 (q.site, d1), k2 = 1 (step q.site d1, d2) -> forward, ν = d2, slot = 2
    subst hk1; subst hk2
    obtain ⟨idx, hidx⟩ := orthoDir_surjective q.dir1 q.dir2 hq_ne.symm
    exact ⟨(idx, false, 2), by simp [torusNeighborEnum, hidx]⟩
  · -- k1 = 0 (q.site, d1), k2 = 2 (step q.site d2, d1) -> forward, ν = d2, slot = 0
    subst hk1; subst hk2
    obtain ⟨idx, hidx⟩ := orthoDir_surjective q.dir1 q.dir2 hq_ne.symm
    exact ⟨(idx, false, 0), by simp [torusNeighborEnum, hidx]⟩
  · -- k1 = 0 (q.site, d1), k2 = 3 (q.site, d2) -> forward, ν = d2, slot = 1
    subst hk1; subst hk2
    obtain ⟨idx, hidx⟩ := orthoDir_surjective q.dir1 q.dir2 hq_ne.symm
    exact ⟨(idx, false, 1), by simp [torusNeighborEnum, hidx]⟩
  · -- k1 = 1 (step q.site d1, d2), k2 = 0 (q.site, d1) -> backward, ν = d1, slot = 1
    subst hk1; subst hk2
    obtain ⟨idx, hidx⟩ := orthoDir_surjective q.dir2 q.dir1 hq_ne
    exact ⟨(idx, true, 1), by simp [torusNeighborEnum, hidx, torusStepBack_torusStep]⟩
  · -- k1 = 1 (step q.site d1, d2), k2 = 2 (step q.site d2, d1) -> backward, ν = d1, slot = 2
    subst hk1; subst hk2
    obtain ⟨idx, hidx⟩ := orthoDir_surjective q.dir2 q.dir1 hq_ne
    exact ⟨(idx, true, 2), by simp [torusNeighborEnum, hidx, torusStepBack_torusStep]⟩
  · -- k1 = 1 (step q.site d1, d2), k2 = 3 (q.site, d2) -> backward, ν = d1, slot = 0
    subst hk1; subst hk2
    obtain ⟨idx, hidx⟩ := orthoDir_surjective q.dir2 q.dir1 hq_ne
    exact ⟨(idx, true, 0), by simp [torusNeighborEnum, hidx, torusStepBack_torusStep]⟩
  · -- k1 = 2 (step q.site d2, d1), k2 = 0 (q.site, d1) -> backward, ν = d2, slot = 0
    subst hk1; subst hk2
    obtain ⟨idx, hidx⟩ := orthoDir_surjective q.dir1 q.dir2 hq_ne.symm
    exact ⟨(idx, true, 0), by simp [torusNeighborEnum, hidx, torusStepBack_torusStep]⟩
  · -- k1 = 2 (step q.site d2, d1), k2 = 1 (step q.site d1, d2) -> backward, ν = d2, slot = 2
    subst hk1; subst hk2
    obtain ⟨idx, hidx⟩ := orthoDir_surjective q.dir1 q.dir2 hq_ne.symm
    exact ⟨(idx, true, 2), by simp [torusNeighborEnum, hidx, torusStepBack_torusStep]⟩
  · -- k1 = 2 (step q.site d2, d1), k2 = 3 (q.site, d2) -> backward, ν = d2, slot = 1
    subst hk1; subst hk2
    obtain ⟨idx, hidx⟩ := orthoDir_surjective q.dir1 q.dir2 hq_ne.symm
    exact ⟨(idx, true, 1), by simp [torusNeighborEnum, hidx, torusStepBack_torusStep]⟩
  · -- k1 = 3 (q.site, d2), k2 = 0 (q.site, d1) -> forward, ν = d1, slot = 1
    subst hk1; subst hk2
    obtain ⟨idx, hidx⟩ := orthoDir_surjective q.dir2 q.dir1 hq_ne
    exact ⟨(idx, false, 1), by simp [torusNeighborEnum, hidx]⟩
  · -- k1 = 3 (q.site, d2), k2 = 1 (step q.site d1, d2) -> forward, ν = d1, slot = 0
    subst hk1; subst hk2
    obtain ⟨idx, hidx⟩ := orthoDir_surjective q.dir2 q.dir1 hq_ne
    exact ⟨(idx, false, 0), by simp [torusNeighborEnum, hidx]⟩
  · -- k1 = 3 (q.site, d2), k2 = 2 (step q.site d2, d1) -> forward, ν = d1, slot = 2
    subst hk1; subst hk2
    obtain ⟨idx, hidx⟩ := orthoDir_surjective q.dir2 q.dir1 hq_ne
    exact ⟨(idx, false, 2), by simp [torusNeighborEnum, hidx]⟩

/-- For `L ≥ 3`, the 18-element enumeration `torusNeighborEnum e` is injective! -/
lemma torusNeighborEnum_injective {L : ℕ} (hL : 3 ≤ L) [NeZero L] (e : TorusLink L) :
    Function.Injective (torusNeighborEnum e) := by
  have h1ne : ∀ a : Fin L, a + 1 ≠ a := fun a => fin_add_one_ne_self hL a
  have hm1ne : ∀ a : Fin L, a - 1 ≠ a := fun a => fin_sub_one_ne_self hL a
  have h2ne : ∀ a : Fin L, a + 1 ≠ a - 1 := fun a => fin_add_one_ne_sub_one hL a
  rintro ⟨i1, b1, s1⟩ ⟨i2, b2, s2⟩ heq
  set ν1 := orthoDir e.dir i1
  set ν2 := orthoDir e.dir i2
  have hν1 : ν1 ≠ e.dir := orthoDir_ne e.dir i1
  have hν2 : ν2 ≠ e.dir := orthoDir_ne e.dir i2
  have hdir := congrArg TorusLink.dir heq
  have hsite := fun ρ => congrFun (congrArg TorusLink.site heq) ρ
  fin_cases s1 <;> fin_cases s2 <;> cases b1 <;> cases b2 <;>
    simp only [torusNeighborEnum] at hdir hsite
  all_goals try exact absurd hdir hν1
  all_goals try exact absurd hdir hν2.symm
  -- First 4 remaining cases: s1 = 0, s2 = 0 (parallel links)
  · by_cases h : ν1 = ν2
    · exact Prod.ext (orthoDir_injective e.dir h) rfl
    · exfalso; have hs := hsite ν1
      change torusStep e.site ν1 ν1 = torusStep e.site ν2 ν1 at hs
      rw [torusStep_apply_eq, torusStep_apply_ne _ h] at hs
      exact h1ne (e.site ν1) hs
  · exfalso
    by_cases h : ν1 = ν2
    · have hs := hsite ν1
      change torusStep e.site ν1 ν1 = torusStepBack e.site ν2 ν1 at hs
      rw [← h, torusStep_apply_eq, torusStepBack_apply_eq] at hs
      exact h2ne (e.site ν1) hs
    · have hs := hsite ν1
      change torusStep e.site ν1 ν1 = torusStepBack e.site ν2 ν1 at hs
      rw [torusStep_apply_eq, torusStepBack_apply_ne _ h] at hs
      exact h1ne (e.site ν1) hs
  · exfalso
    by_cases h : ν1 = ν2
    · have hs := hsite ν1
      change torusStepBack e.site ν1 ν1 = torusStep e.site ν2 ν1 at hs
      rw [← h, torusStepBack_apply_eq, torusStep_apply_eq] at hs
      exact h2ne (e.site ν1) hs.symm
    · have hs := hsite ν1
      change torusStepBack e.site ν1 ν1 = torusStep e.site ν2 ν1 at hs
      rw [torusStepBack_apply_eq, torusStep_apply_ne _ h] at hs
      exact hm1ne (e.site ν1) hs
  · by_cases h : ν1 = ν2
    · exact Prod.ext (orthoDir_injective e.dir h) rfl
    · exfalso; have hs := hsite ν1
      change torusStepBack e.site ν1 ν1 = torusStepBack e.site ν2 ν1 at hs
      rw [torusStepBack_apply_eq, torusStepBack_apply_ne _ h] at hs
      exact hm1ne (e.site ν1) hs
  -- Remaining cases: s1, s2 ∈ {1, 2}, where hdir : orthoDir e.dir i1 = orthoDir e.dir i2
  all_goals
    have hi : i1 = i2 := orthoDir_injective e.dir hdir
    subst hi
    try rfl
  all_goals
    exfalso
    try (have hs := hsite e.dir
         simp only [torusStep, torusStepBack, Function.update_self] at hs
         try simp only [Function.update_of_ne hν1.symm] at hs
         first | exact h1ne (e.site e.dir) hs | exact h1ne (e.site e.dir) hs.symm
               | exact h1ne (e.site e.dir) (by simpa [Function.update_of_ne hν1.symm] using hs)
               | exact h1ne (e.site e.dir) (by simpa [Function.update_of_ne hν1.symm] using hs.symm))
    try (have hs := hsite ν1
         simp only [torusStep, torusStepBack, ν1, Function.update_self,
           Function.update_of_ne hν1] at hs
         first | exact hm1ne (e.site (orthoDir e.dir i1)) hs
               | exact hm1ne (e.site (orthoDir e.dir i1)) hs.symm)

/-- **Exact 4D Torus Neighbor Degree (`L ≥ 3`):**
    Every link `e` on the 4D periodic torus `(Fin L)^4` (`L ≥ 3`) has **exactly 18** distinct
    neighboring links sharing a plaquette (`6` incident plaquettes × `3` other links each). -/
theorem torus_neighbor_links_card_eq_18 {L : ℕ} (hL : 3 ≤ L) [NeZero L] (e : TorusLink L) :
    (torusNeighborLinks e).card = 18 := by
  have himg : torusNeighborLinks e =
      Finset.univ.image (torusNeighborEnum e) := by
    ext e'
    simp only [torusNeighborLinks, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · exact fun h => let ⟨p, hp⟩ := torusNeighborEnum_surj e e' h; ⟨p, hp⟩
    · rintro ⟨p, rfl⟩; exact torusNeighborEnum_is_neighbor hL e p
  rw [himg, Finset.card_image_of_injective _ (torusNeighborEnum_injective hL e),
    Finset.card_univ]
  decide

end PeriodicTorus4D

-- ============================================================================
-- Section 3: Canonical Finite-Volume SU(2) Gibbs Measure &
--            Single-Link Heat-Bath Resampling Kernels γ_e
-- ============================================================================

section HeatBathKernels

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Product Haar probability measure `∏_{e ∈ E} dH(U_e)` on `E → SU2Mat`. -/
noncomputable def productHaar (E : Type*) [Fintype E] : Measure (E → SU2Mat) :=
  Measure.pi (fun _ : E => su2Haar)

instance isProbabilityMeasure_productHaar (E : Type*) [Fintype E] :
    IsProbabilityMeasure (productHaar E) := by
  unfold productHaar; infer_instance

/-- Finite-volume partition function `Z(H) = ∫ exp(H ω) ∂(productHaar E)`. -/
noncomputable def fvGibbsZ (H : (E → SU2Mat) → ℝ) : ℝ :=
  tiltZ (productHaar E) H

/-- Finite-volume Gibbs expectation `E_H[f] = ∫ f(ω) * exp(H ω) / Z(H) ∂(productHaar E)`. -/
noncomputable def fvGibbsExp (H f : (E → SU2Mat) → ℝ) : ℝ :=
  tiltExp (productHaar E) H f

/-- Finite-volume Gibbs covariance `Cov_H(f, g) = E_H[f * g] - E_H[f] * E_H[g]`. -/
noncomputable def fvGibbsCov (H f g : (E → SU2Mat) → ℝ) : ℝ :=
  fvGibbsExp H (fun ω => f ω * g ω) - fvGibbsExp H f * fvGibbsExp H g

/-- Finite-volume Gibbs probability measure `dμ_H = (exp(H) / Z(H)) d(productHaar E)`. -/
noncomputable def fvGibbsMeasure (H : (E → SU2Mat) → ℝ) : Measure (E → SU2Mat) :=
  (productHaar E).withDensity (fun ω => ENNReal.ofReal (tiltDensity (productHaar E) H ω))

/-- **Single-Link Heat-Bath Resampling Kernel `γ_e`:**
    Resamples link `e : E` from the exact conditional Boltzmann distribution given all other links:
    `(γ_e f)(ω) = E_{u ~ su2Haar}[f(ω[e ↦ u]) * exp(H(ω[e ↦ u]))] / E_{u ~ su2Haar}[exp(H(ω[e ↦ u]))]`. -/
noncomputable def heatBath (H : (E → SU2Mat) → ℝ) (e : E) (f : (E → SU2Mat) → ℝ)
    (ω : E → SU2Mat) : ℝ :=
  tiltExp su2Haar (fun u => H (Function.update ω e u)) (fun u => f (Function.update ω e u))

/-- Single-link conditional TV distance between `γ_e(ω)` and `γ_e(ω')`. -/
noncomputable def heatBathTV (H : (E → SU2Mat) → ℝ) (e : E) (ω ω' : E → SU2Mat) : ℝ :=
  boltzmannTV su2Haar (fun u => H (Function.update ω e u)) (fun u => H (Function.update ω' e u))

/-- Any continuous real-valued function on a compact space is bounded in `[m, M]`. -/
lemma continuous_exists_bounds {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {f : X → ℝ} (hf : Continuous f) :
    ∃ m M : ℝ, ∀ x, m ≤ f x ∧ f x ≤ M := by
  obtain ⟨x_min, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  obtain ⟨x_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  exact ⟨f x_min, f x_max, fun x => ⟨hmin (Set.mem_univ x), hmax (Set.mem_univ x)⟩⟩

omit [Fintype E] in
/-- Continuity of `Function.update ω e u` in `(ω, u)`. -/
lemma continuous_update_pair (e : E) :
    Continuous (fun p : (E → SU2Mat) × SU2Mat => Function.update p.1 e p.2) := by
  refine continuous_pi fun e' => ?_
  by_cases h : e' = e
  · subst h
    simpa [Function.update_self] using continuous_snd
  · simp only [Function.update_of_ne h]
    exact (continuous_apply e').comp continuous_fst

omit [Fintype E] in
/-- Continuity of `u ↦ Function.update ω e u`. -/
lemma continuous_update_right (ω : E → SU2Mat) (e : E) :
    Continuous (fun u : SU2Mat => Function.update ω e u) :=
  (continuous_update_pair e).comp (continuous_const.prodMk continuous_id)

omit [DecidableEq E] in
/-- `fvGibbsMeasure H` is a probability measure for every continuous `H`. -/
theorem isProbabilityMeasure_fvGibbsMeasure {H : (E → SU2Mat) → ℝ} (hH : Continuous H) :
    IsProbabilityMeasure (fvGibbsMeasure H) := by
  obtain ⟨m, M, hHM⟩ := continuous_exists_bounds hH
  have hp_int := integrable_tiltDensity (productHaar E) hH.aestronglyMeasurable
    (fun ω => (hHM ω).1) (fun ω => (hHM ω).2)
  have hp_nn := tiltDensity_nonneg (productHaar E) hH.aestronglyMeasurable
    (fun ω => (hHM ω).1) (fun ω => (hHM ω).2)
  have hp_one := integral_tiltDensity_eq_one (productHaar E) hH.aestronglyMeasurable
    (fun ω => (hHM ω).1) (fun ω => (hHM ω).2)
  constructor
  unfold fvGibbsMeasure
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hp_int (Eventually.of_forall hp_nn), hp_one,
    ENNReal.ofReal_one]

/-- Continuity of `ω ↦ ∫ u, F (Function.update ω e u) ∂su2Haar` for continuous `F`. -/
lemma continuous_integral_update (e : E) {F : (E → SU2Mat) → ℝ} (hF : Continuous F) :
    Continuous (fun ω : E → SU2Mat => ∫ u : SU2Mat, F (Function.update ω e u) ∂su2Haar) := by
  obtain ⟨m, M, hFM⟩ := continuous_exists_bounds hF
  set B : ℝ := max |m| |M|
  refine continuous_of_dominated
    (bound := fun _ : SU2Mat => B) ?_ ?_ (integrable_const B) ?_
  · intro ω
    exact (hF.comp (continuous_update_right ω e)).aestronglyMeasurable
  · intro ω
    filter_upwards with u
    rw [Real.norm_eq_abs]
    have hx := hFM (Function.update ω e u)
    exact abs_le.mpr ⟨by linarith [neg_abs_le m, le_max_left |m| |M|],
                      by linarith [le_abs_self M, le_max_right |m| |M|]⟩
  · filter_upwards with u
    exact hF.comp ((continuous_update_pair e).comp (continuous_id.prodMk continuous_const))

/-- Continuity of `heatBath H e f` for continuous `H, f`. -/
theorem continuous_heatBath {H f : (E → SU2Mat) → ℝ} (hH : Continuous H) (hf : Continuous f)
    (e : E) :
    Continuous (heatBath H e f) := by
  obtain ⟨m, M, hHM⟩ := continuous_exists_bounds hH
  have hnum : Continuous (fun ω =>
      ∫ u : SU2Mat, f (Function.update ω e u) * Real.exp (H (Function.update ω e u)) ∂su2Haar) :=
    continuous_integral_update e (hf.mul (Real.continuous_exp.comp hH))
  have hden : Continuous (fun ω =>
      ∫ u : SU2Mat, Real.exp (H (Function.update ω e u)) ∂su2Haar) :=
    continuous_integral_update e (Real.continuous_exp.comp hH)
  have heq : heatBath H e f = fun ω =>
      (∫ u : SU2Mat, f (Function.update ω e u) * Real.exp (H (Function.update ω e u)) ∂su2Haar) /
      (∫ u : SU2Mat, Real.exp (H (Function.update ω e u)) ∂su2Haar) := by
    funext ω
    unfold heatBath tiltExp tiltDensity tiltZ
    simp_rw [← mul_div_assoc]
    rw [integral_div]
  rw [heq]
  refine hnum.div hden fun ω => ne_of_gt ?_
  exact tiltZ_pos su2Haar (hH.comp (continuous_update_right ω e)).aestronglyMeasurable
    (fun u => (hHM _).1) (fun u => (hHM _).2)

omit [Fintype E] in
/-- `heatBath H e f ω` does not depend on the coordinate `ω e`. -/
lemma heatBath_update_self (H f : (E → SU2Mat) → ℝ) (e : E) (ω : E → SU2Mat) (u : SU2Mat) :
    heatBath H e f (Function.update ω e u) = heatBath H e f ω := by
  unfold heatBath
  simp only [Function.update_idem]

omit [Fintype E] in
/-- Probability normalization: `γ_e(1) = 1`. -/
theorem heatBath_one {H : (E → SU2Mat) → ℝ} (hH : Continuous H) (e : E) (ω : E → SU2Mat) :
    heatBath H e (fun _ => 1) ω = 1 := by
  obtain ⟨m, M, hHM⟩ := continuous_exists_bounds hH
  unfold heatBath tiltExp
  simp only [one_mul]
  exact integral_tiltDensity_eq_one su2Haar
    (hH.comp (continuous_update_right ω e)).aestronglyMeasurable
    (fun u => (hHM _).1) (fun u => (hHM _).2)

omit [Fintype E] in
/-- Positivity: if `f ≥ 0`, then `γ_e(f) ≥ 0`. -/
theorem heatBath_nonneg {H f : (E → SU2Mat) → ℝ} (hH : Continuous H) (hf : ∀ ω, 0 ≤ f ω)
    (e : E) (ω : E → SU2Mat) :
    0 ≤ heatBath H e f ω := by
  obtain ⟨m, M, hHM⟩ := continuous_exists_bounds hH
  unfold heatBath tiltExp
  refine integral_nonneg fun u => mul_nonneg (hf _) ?_
  exact tiltDensity_nonneg su2Haar
    (hH.comp (continuous_update_right ω e)).aestronglyMeasurable
    (fun u => (hHM _).1) (fun u => (hHM _).2) u

omit [Fintype E] in
/-- Pulling out a factor independent of coordinate `e`. -/
theorem heatBath_mul_indep {H g f : (E → SU2Mat) → ℝ} (e : E)
    (hg : ∀ ω u, g (Function.update ω e u) = g ω) (ω : E → SU2Mat) :
    heatBath H e (fun ω' => g ω' * f ω') ω = g ω * heatBath H e f ω := by
  unfold heatBath tiltExp
  simp_rw [hg, mul_assoc]
  rw [integral_const_mul]

omit [Fintype E] in
/-- Consistency / idempotence: `γ_e (γ_e f) = γ_e f`. -/
theorem heatBath_idem {H : (E → SU2Mat) → ℝ} (hH : Continuous H) (e : E) (f : (E → SU2Mat) → ℝ) :
    heatBath H e (heatBath H e f) = heatBath H e f := by
  funext ω
  have h1 := heatBath_mul_indep (H := H) (g := heatBath H e f) (f := fun _ => 1) e
    (fun ω' u => heatBath_update_self H f e ω' u) ω
  simp only [mul_one] at h1
  rw [h1, heatBath_one hH e ω, mul_one]

/-- **Fubini Integration Formula on `productHaar E` Splitting Out a Single Link `e : E`:**
    For any continuous `F : (E → SU2Mat) → ℝ`,
    `∫ ω, F ω ∂(productHaar E) = ∫ ω, (∫ u, F (Function.update ω e u) ∂su2Haar) ∂(productHaar E)`. -/
theorem integral_productHaar_eq_iterated (e : E) {F : (E → SU2Mat) → ℝ} (hF : Continuous F) :
    ∫ ω, F ω ∂(productHaar E) =
      ∫ ω, (∫ u : SU2Mat, F (Function.update ω e u) ∂su2Haar) ∂(productHaar E) := by
  -- Split `E` into `{x // x = e}` and `{x // x ≠ e}` via `measurePreserving_piEquivPiSubtypeProd`.
  let p : E → Prop := fun x => x = e
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : E => SU2Mat) p
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : E => su2Haar) p
  -- Equivalence `{x // x = e} → SU2Mat` ≃ᵐ `SU2Mat`.
  let eUnit : ({x : E // p x} → SU2Mat) ≃ᵐ SU2Mat :=
    MeasurableEquiv.piUnique (fun _ : {x : E // p x} => SU2Mat)
  have hmpUnit : MeasurePreserving eUnit
      (@Measure.pi {x : E // p x} (fun _ => SU2Mat) (Subtype.fintype p) _ (fun _ => su2Haar))
      su2Haar := by
    convert measurePreserving_piUnique (fun _ : {x : E // p x} => su2Haar)
  let eFull := eSplit.trans (eUnit.prodCongr (MeasurableEquiv.refl _))
  have hmpFull : MeasurePreserving eFull (productHaar E)
      (su2Haar.prod (Measure.pi (fun _ : {x : E // ¬p x} => su2Haar))) :=
    (hmpUnit.prod (MeasurePreserving.id _)).comp hmp
  -- Reconstruct `eFull.symm (u, ω_rest)` and note `update (eFull.symm (v, ω_rest)) e u = eFull.symm (u, ω_rest)`.
  have hupd : ∀ (u v : SU2Mat) (r : {x : E // ¬p x} → SU2Mat),
      Function.update (eFull.symm (v, r)) e u = eFull.symm (u, r) := by
    intro u v r
    funext x
    by_cases hx : x = e
    · subst hx
      rw [Function.update_self]
      change u = eSplit.symm (eUnit.symm u, r) x
      simp [eSplit, eUnit, p]
    · rw [Function.update_of_ne hx]
      change eSplit.symm (eUnit.symm v, r) x = eSplit.symm (eUnit.symm u, r) x
      simp [eSplit, p, hx]
  -- Apply `hmpFull.integral_comp'` to both sides!
  have hLHS : ∫ ω, F ω ∂(productHaar E) =
      ∫ q : SU2Mat × ({x : E // ¬p x} → SU2Mat), F (eFull.symm q)
        ∂(su2Haar.prod (Measure.pi (fun _ : {x : E // ¬p x} => su2Haar))) := by
    rw [← hmpFull.symm.integral_comp' (g := F)]
  have hF_int : Integrable (fun q : SU2Mat × ({x : E // ¬p x} → SU2Mat) => F (eFull.symm q))
      (su2Haar.prod (Measure.pi (fun _ : {x : E // ¬p x} => su2Haar))) := by
    have hF_pi : Integrable F (productHaar E) := hF.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace F)
    exact (hmpFull.symm.integrable_comp_emb eFull.symm.measurableEmbedding).mpr hF_pi
  have hLHS2 : ∫ ω, F ω ∂(productHaar E) =
      ∫ r, (∫ u, F (eFull.symm (u, r)) ∂su2Haar)
        ∂(Measure.pi (fun _ : {x : E // ¬p x} => su2Haar)) := by
    rw [hLHS, integral_prod_symm _ hF_int]
  -- Same on the RHS:
  set G : (E → SU2Mat) → ℝ := fun ω => ∫ u : SU2Mat, F (Function.update ω e u) ∂su2Haar
  have hG_cont : Continuous G := continuous_integral_update e hF
  have hG_int : Integrable (fun q : SU2Mat × ({x : E // ¬p x} → SU2Mat) => G (eFull.symm q))
      (su2Haar.prod (Measure.pi (fun _ : {x : E // ¬p x} => su2Haar))) := by
    have hG_pi : Integrable G (productHaar E) := hG_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace G)
    exact (hmpFull.symm.integrable_comp_emb eFull.symm.measurableEmbedding).mpr hG_pi
  have hRHS : ∫ ω, G ω ∂(productHaar E) =
      ∫ r, (∫ v, G (eFull.symm (v, r)) ∂su2Haar)
        ∂(Measure.pi (fun _ : {x : E // ¬p x} => su2Haar)) := by
    rw [← hmpFull.symm.integral_comp' (g := G), integral_prod_symm _ hG_int]
  rw [hLHS2, hRHS]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  have hconst : ∀ v : SU2Mat, G (eFull.symm (v, r)) = ∫ u, F (eFull.symm (u, r)) ∂su2Haar := by
    intro v; dsimp [G]; simp_rw [hupd]
  simp_rw [hconst]
  rw [integral_const, probReal_univ, one_smul]

/-- **Exact Gibbs Invariance of the Single-Link Heat-Bath Kernel (`μ γ_e = μ`):**
    For any continuous Hamiltonian `H` and continuous observable `f` on `E → SU2Mat`,
    `fvGibbsExp H (heatBath H e f) = fvGibbsExp H f`. -/
theorem fvGibbsExp_heatBath {H f : (E → SU2Mat) → ℝ} (hH : Continuous H) (hf : Continuous f)
    (e : E) :
    fvGibbsExp H (heatBath H e f) = fvGibbsExp H f := by
  obtain ⟨m, M, hHM⟩ := continuous_exists_bounds hH
  unfold fvGibbsExp tiltExp tiltDensity
  simp_rw [← mul_div_assoc]
  rw [integral_div, integral_div]
  congr 1
  -- Show ∫ ω, (heatBath H e f ω) * exp(H ω) = ∫ ω, f ω * exp(H ω) by Fubini!
  have hF1 : Continuous (fun ω => heatBath H e f ω * Real.exp (H ω)) :=
    (continuous_heatBath hH hf e).mul (Real.continuous_exp.comp hH)
  have hF2 : Continuous (fun ω => f ω * Real.exp (H ω)) :=
    hf.mul (Real.continuous_exp.comp hH)
  rw [integral_productHaar_eq_iterated e hF1, integral_productHaar_eq_iterated e hF2]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp_rw [heatBath_update_self H f e ω]
  rw [integral_const_mul]
  unfold heatBath tiltExp tiltDensity tiltZ
  simp_rw [← mul_div_assoc]
  rw [integral_div]
  have hZpos : 0 < ∫ u : SU2Mat, Real.exp (H (Function.update ω e u)) ∂su2Haar :=
    tiltZ_pos su2Haar (hH.comp (continuous_update_right ω e)).aestronglyMeasurable
      (fun u => (hHM _).1) (fun u => (hHM _).2)
  exact div_mul_cancel₀ _ (ne_of_gt hZpos)

-- ----------------------------------------------------------------------------
-- Instantiation on the 4D Periodic Torus (Fin L)^4 (L ≥ 3)
-- ----------------------------------------------------------------------------

/-- Canonical 4D periodic-torus `SU(2)` Wilson action
    `S_β(ω) = β * ∑_{p ∈ TorusPlaq L} halfReTr (U_p(ω)) = (β / 2) * ∑_p ReTr(U_p(ω))`. -/
noncomputable def torusWilsonAction (β : ℝ) (L : ℕ) [NeZero L]
    (ω : TorusLink L → SU2Mat) : ℝ :=
  β * ∑ p : TorusPlaq L, halfReTr (torusPlaqHolonomy ω p)

lemma continuous_torusPlaqHolonomy {L : ℕ} [NeZero L] (p : TorusPlaq L) :
    Continuous (fun ω : TorusLink L → SU2Mat => torusPlaqHolonomy ω p) := by
  unfold torusPlaqHolonomy
  exact (((continuous_apply (torusPlaqLinks p 0)).mul (continuous_apply (torusPlaqLinks p 1))).mul
    (continuous_inv.comp (continuous_apply (torusPlaqLinks p 2)))).mul
    (continuous_inv.comp (continuous_apply (torusPlaqLinks p 3)))

lemma continuous_torusWilsonAction (β : ℝ) (L : ℕ) [NeZero L] :
    Continuous (torusWilsonAction β L) := by
  unfold torusWilsonAction
  exact continuous_const.mul (continuous_finsetSum _ fun p _ =>
    continuous_halfReTr.comp (continuous_torusPlaqHolonomy p))

/-- The canonical 4D torus Dobrushin interdependence matrix:
    `C_{e, e'} = Real.tanh β` if `e ≠ e'` share a plaquette, and `0` otherwise. -/
noncomputable def torusDobrushinMatrix (β : ℝ) (L : ℕ) [NeZero L] :
    Matrix (TorusLink L) (TorusLink L) ℝ :=
  fun e e' => if TorusLinkNeighbor e e' then Real.tanh β else 0

lemma torusDobrushinMatrix_nonneg {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (e e' : TorusLink L) :
    0 ≤ torusDobrushinMatrix β L e e' := by
  unfold torusDobrushinMatrix
  split_ifs
  · exact tanh_nonneg_of_nonneg hβ
  · exact le_rfl

/-- Exact row sum of `torusDobrushinMatrix β L` for `L ≥ 3`:
    `∑ e', C_{e, e'} = 18 * Real.tanh β`. -/
theorem torusDobrushinMatrix_row_sum {β : ℝ} (L : ℕ) (hL : 3 ≤ L) [NeZero L]
    (e : TorusLink L) :
    ∑ e' : TorusLink L, torusDobrushinMatrix β L e e' = 18 * Real.tanh β := by
  unfold torusDobrushinMatrix
  rw [← Finset.sum_filter]
  change ∑ _e' ∈ torusNeighborLinks e, Real.tanh β = 18 * Real.tanh β
  rw [Finset.sum_const, nsmul_eq_mul, torus_neighbor_links_card_eq_18 hL e]
  norm_num

/-- **4D Periodic Torus Single-Link Heat-Bath Dobrushin Comparison (`L ≥ 3`):**
    If `ω` and `ω'` agree everywhere except possibly at `e'`, then
    `heatBathTV (torusWilsonAction β L) e ω ω' ≤ torusDobrushinMatrix β L e e'`. -/
theorem torus_heatBath_dobrushin_comparison
    {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 3 ≤ L) [NeZero L]
    (e e' : TorusLink L) (ω ω' : TorusLink L → SU2Mat)
    (hagree : ∀ x : TorusLink L, x ≠ e' → ω x = ω' x) :
    heatBathTV (torusWilsonAction β L) e ω ω' ≤ torusDobrushinMatrix β L e e' := by
  have hH := continuous_torusWilsonAction β L
  obtain ⟨m, M, hHM⟩ := continuous_exists_bounds hH
  have hU_meas : AEStronglyMeasurable (fun u => torusWilsonAction β L (Function.update ω e u)) su2Haar :=
    (hH.comp (continuous_update_right ω e)).aestronglyMeasurable
  have hV_meas : AEStronglyMeasurable (fun u => torusWilsonAction β L (Function.update ω' e u)) su2Haar :=
    (hH.comp (continuous_update_right ω' e)).aestronglyMeasurable
  -- Helper: if a plaquette p does not contain e, its holonomy at update ω e u is independent of u.
  have hplaq_indep_e : ∀ (p : TorusPlaq L) (η : TorusLink L → SU2Mat),
      ¬ TorusLinkInPlaq e p → ∀ u : SU2Mat,
        torusPlaqHolonomy (Function.update η e u) p = torusPlaqHolonomy η p := by
    intro p η hnot u
    unfold torusPlaqHolonomy
    have hne : ∀ k : Fin 4, torusPlaqLinks p k ≠ e := fun k hk => hnot ⟨k, hk⟩
    simp only [Function.update_of_ne (hne 0), Function.update_of_ne (hne 1),
      Function.update_of_ne (hne 2), Function.update_of_ne (hne 3)]
  -- Helper: if a plaquette p does not contain e', its holonomy agrees on update ω e u and update ω' e u.
  have hplaq_agree_e' : ∀ (p : TorusPlaq L), ¬ TorusLinkInPlaq e' p → ∀ u : SU2Mat,
      torusPlaqHolonomy (Function.update ω e u) p = torusPlaqHolonomy (Function.update ω' e u) p := by
    intro p hnot u
    unfold torusPlaqHolonomy
    have hne : ∀ k : Fin 4, torusPlaqLinks p k ≠ e' := fun k hk => hnot ⟨k, hk⟩
    have hpt : ∀ k : Fin 4, Function.update ω e u (torusPlaqLinks p k) =
        Function.update ω' e u (torusPlaqLinks p k) := by
      intro k
      by_cases hke : torusPlaqLinks p k = e
      · rw [hke, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hke, Function.update_of_ne hke, hagree _ (hne k)]
    rw [hpt 0, hpt 1, hpt 2, hpt 3]
  -- Constant part `c`: sum over all plaquettes NOT containing `e`.
  set c : ℝ := β * ∑ p ∈ Finset.univ.filter (fun p : TorusPlaq L => ¬ TorusLinkInPlaq e p),
    (halfReTr (torusPlaqHolonomy ω p) - halfReTr (torusPlaqHolonomy ω' p))
  -- Case split on `TorusLinkNeighbor e e'`.
  by_cases hnbr : TorusLinkNeighbor e e'
  · -- Neighbor case: e ≠ e' and they share a unique plaquette p₀.
    rcases hnbr with ⟨hne_ee', p₀, hp₀e, hp₀e'⟩
    have hosc : ∀ u : SU2Mat,
        c - (4 * β) / 2 ≤ torusWilsonAction β L (Function.update ω e u) -
            torusWilsonAction β L (Function.update ω' e u) ∧
        torusWilsonAction β L (Function.update ω e u) -
            torusWilsonAction β L (Function.update ω' e u) ≤ c + (4 * β) / 2 := by
      intro u
      have hdiff_eq : torusWilsonAction β L (Function.update ω e u) -
          torusWilsonAction β L (Function.update ω' e u) =
          c + β * (halfReTr (torusPlaqHolonomy (Function.update ω e u) p₀) -
            halfReTr (torusPlaqHolonomy (Function.update ω' e u) p₀)) := by
        unfold torusWilsonAction
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun p : TorusPlaq L => ¬ TorusLinkInPlaq e p)]
        have h1 : ∑ p ∈ Finset.univ.filter (fun p : TorusPlaq L => ¬ TorusLinkInPlaq e p),
            (halfReTr (torusPlaqHolonomy (Function.update ω e u) p) -
              halfReTr (torusPlaqHolonomy (Function.update ω' e u) p)) =
            ∑ p ∈ Finset.univ.filter (fun p : TorusPlaq L => ¬ TorusLinkInPlaq e p),
            (halfReTr (torusPlaqHolonomy ω p) - halfReTr (torusPlaqHolonomy ω' p)) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hnot : ¬ TorusLinkInPlaq e p := (Finset.mem_filter.mp hp).2
          rw [hplaq_indep_e p ω hnot u, hplaq_indep_e p ω' hnot u]
        have h2 : ∑ p ∈ Finset.univ.filter (fun p : TorusPlaq L => ¬ ¬ TorusLinkInPlaq e p),
            (halfReTr (torusPlaqHolonomy (Function.update ω e u) p) -
              halfReTr (torusPlaqHolonomy (Function.update ω' e u) p)) =
            halfReTr (torusPlaqHolonomy (Function.update ω e u) p₀) -
              halfReTr (torusPlaqHolonomy (Function.update ω' e u) p₀) := by
          refine Finset.sum_eq_single p₀ ?_ ?_
          · intro p hp hne_p
            have hpe : TorusLinkInPlaq e p := not_not.mp (Finset.mem_filter.mp hp).2
            have hnot_e' : ¬ TorusLinkInPlaq e' p := fun hpe' =>
              hne_p (torus_distinct_links_share_at_most_one_plaq hL hne_ee' hpe hpe' hp₀e hp₀e')
            rw [hplaq_agree_e' p hnot_e' u, sub_self]
          · intro hnotmem
            exfalso; exact hnotmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_not.mpr hp₀e⟩)
        rw [h1, h2, mul_add]
      rw [hdiff_eq]
      have hb1 := halfReTr_mem_Icc (torusPlaqHolonomy (Function.update ω e u) p₀)
      have hb2 := halfReTr_mem_Icc (torusPlaqHolonomy (Function.update ω' e u) p₀)
      constructor <;> nlinarith [hb1.1, hb1.2, hb2.1, hb2.2]
    have htv := boltzmann_tv_le_tanh_quarter_osc su2Haar (Δ := 4 * β) (by linarith)
      hU_meas (fun u => (hHM _).1) (fun u => (hHM _).2)
      hV_meas (fun u => (hHM _).1) (fun u => (hHM _).2) hosc
    have h4 : 4 * β / 4 = β := by ring
    rw [h4] at htv
    unfold torusDobrushinMatrix
    rw [if_pos ⟨hne_ee', p₀, hp₀e, hp₀e'⟩]
    exact htv
  · -- Non-neighbor case: either e = e' or no plaquette contains both e and e'.
    have hosc : ∀ u : SU2Mat,
        c - 0 / 2 ≤ torusWilsonAction β L (Function.update ω e u) -
            torusWilsonAction β L (Function.update ω' e u) ∧
        torusWilsonAction β L (Function.update ω e u) -
            torusWilsonAction β L (Function.update ω' e u) ≤ c + 0 / 2 := by
      intro u
      have hdiff_eq : torusWilsonAction β L (Function.update ω e u) -
          torusWilsonAction β L (Function.update ω' e u) = c := by
        by_cases heq : e = e'
        · subst heq
          have hupd_eq : Function.update ω e u = Function.update ω' e u := by
            funext x
            by_cases hx : x = e
            · rw [hx, Function.update_self, Function.update_self]
            · rw [Function.update_of_ne hx, Function.update_of_ne hx, hagree x hx]
          rw [hupd_eq, sub_self]
          symm
          have h0 : ∑ p ∈ Finset.univ.filter (fun p : TorusPlaq L => ¬ TorusLinkInPlaq e p),
              (halfReTr (torusPlaqHolonomy ω p) - halfReTr (torusPlaqHolonomy ω' p)) = 0 := by
            refine Finset.sum_eq_zero fun p hp => ?_
            have hnot : ¬ TorusLinkInPlaq e p := (Finset.mem_filter.mp hp).2
            rw [← hplaq_indep_e p ω hnot u, ← hplaq_indep_e p ω' hnot u, hupd_eq, sub_self]
          dsimp [c]; rw [h0, mul_zero]
        · unfold torusWilsonAction
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun p : TorusPlaq L => ¬ TorusLinkInPlaq e p)]
          have h1 : ∑ p ∈ Finset.univ.filter (fun p : TorusPlaq L => ¬ TorusLinkInPlaq e p),
              (halfReTr (torusPlaqHolonomy (Function.update ω e u) p) -
                halfReTr (torusPlaqHolonomy (Function.update ω' e u) p)) =
              ∑ p ∈ Finset.univ.filter (fun p : TorusPlaq L => ¬ TorusLinkInPlaq e p),
              (halfReTr (torusPlaqHolonomy ω p) - halfReTr (torusPlaqHolonomy ω' p)) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hnot : ¬ TorusLinkInPlaq e p := (Finset.mem_filter.mp hp).2
            rw [hplaq_indep_e p ω hnot u, hplaq_indep_e p ω' hnot u]
          have h2 : ∑ p ∈ Finset.univ.filter (fun p : TorusPlaq L => ¬ ¬ TorusLinkInPlaq e p),
              (halfReTr (torusPlaqHolonomy (Function.update ω e u) p) -
                halfReTr (torusPlaqHolonomy (Function.update ω' e u) p)) = 0 := by
            refine Finset.sum_eq_zero fun p hp => ?_
            have hpe : TorusLinkInPlaq e p := not_not.mp (Finset.mem_filter.mp hp).2
            have hnot_e' : ¬ TorusLinkInPlaq e' p := fun hpe' =>
              hnbr ⟨heq, p, hpe, hpe'⟩
            rw [hplaq_agree_e' p hnot_e' u, sub_self]
          rw [h1, h2, add_zero]
      rw [hdiff_eq]; constructor <;> linarith
    have htv := boltzmann_tv_le_tanh_quarter_osc su2Haar (Δ := 0) le_rfl
      hU_meas (fun u => (hHM _).1) (fun u => (hHM _).2)
      hV_meas (fun u => (hHM _).1) (fun u => (hHM _).2) hosc
    simp only [zero_div, Real.tanh_eq_sinh_div_cosh, Real.sinh_zero, zero_div] at htv
    unfold torusDobrushinMatrix
    rw [if_neg hnbr]
    exact htv

end HeatBathKernels

-- ============================================================================
-- Section 4: Reusable Spatial-Decay Certificate for the Resolvent (I - C)⁻¹
-- ============================================================================

section ResolventSpatialDecay

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Entrywise nonnegativity of `C ^ n` for a nonnegative matrix `C`. -/
lemma matPow_nonneg {C : Matrix E E ℝ} (hC : ∀ i j, 0 ≤ C i j) :
    ∀ (n : ℕ) (i j : E), 0 ≤ (C ^ n) i j
  | 0, i, j => by by_cases h : i = j <;> simp [h]
  | n + 1, i, j => by
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (matPow_nonneg hC n i k) (hC k j)

/-- Row-sum contraction of `C ^ n`: `∑ j, (C ^ n) i j ≤ ρ ^ n`. -/
lemma matPow_row_sum_le {C : Matrix E E ℝ} {ρ : ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hρ : 0 ≤ ρ) (hrow : ∀ i, ∑ j, C i j ≤ ρ) :
    ∀ (n : ℕ) (i : E), ∑ j, (C ^ n) i j ≤ ρ ^ n
  | 0, i => by simp [Matrix.one_apply]
  | n + 1, i => by
      have hstep : ∑ j, (C ^ (n + 1)) i j = ∑ k, (C ^ n) i k * ∑ j, C k j := by
        simp_rw [pow_succ, Matrix.mul_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
      rw [hstep]
      calc
        ∑ k, (C ^ n) i k * ∑ j, C k j
            ≤ ∑ k, (C ^ n) i k * ρ :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hrow k) (matPow_nonneg hC n i k)
        _ = (∑ k, (C ^ n) i k) * ρ := (Finset.sum_mul ..).symm
        _ ≤ ρ ^ n * ρ := mul_le_mul_of_nonneg_right (matPow_row_sum_le hC hρ hrow n i) hρ
        _ = ρ ^ (n + 1) := by rw [pow_succ]

lemma matPow_entry_le {C : Matrix E E ℝ} {ρ : ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hρ : 0 ≤ ρ) (hrow : ∀ i, ∑ j, C i j ≤ ρ)
    (n : ℕ) (i j : E) :
    (C ^ n) i j ≤ ρ ^ n :=
  le_trans (Finset.single_le_sum (fun k _ => matPow_nonneg hC n i k) (Finset.mem_univ j))
    (matPow_row_sum_le hC hρ hrow n i)

/-- **Neumann-Series Resolvent `(I - C)⁻¹ = ∑_{n=0}^∞ C^n`:**
    Row/column orientation: `(resolvent C) i j` is the `(i, j)`-entry of `(I - C)⁻¹`,
    where `C i j` is the influence of column `j` (perturbed link) on row `i` (updated link). -/
noncomputable def resolvent (C : Matrix E E ℝ) : Matrix E E ℝ :=
  fun i j => ∑' n : ℕ, (C ^ n) i j

lemma summable_matPow_entry {C : Matrix E E ℝ} {ρ : ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hrow : ∀ i, ∑ j, C i j ≤ ρ)
    (i j : E) :
    Summable (fun n : ℕ => (C ^ n) i j) :=
  Summable.of_nonneg_of_le (fun n => matPow_nonneg hC n i j)
    (fun n => matPow_entry_le hC hρ0 hrow n i j) (summable_geometric_of_lt_one hρ0 hρ1)

lemma resolvent_nonneg {C : Matrix E E ℝ} (hC : ∀ i j, 0 ≤ C i j) (i j : E) :
    0 ≤ resolvent C i j :=
  tsum_nonneg fun n => matPow_nonneg hC n i j

lemma resolvent_ge_one_diag {C : Matrix E E ℝ} {ρ : ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hrow : ∀ i, ∑ j, C i j ≤ ρ)
    (i : E) :
    1 ≤ resolvent C i i := by
  unfold resolvent
  have h0 : (C ^ 0) i i = 1 := by simp
  rw [← h0]
  exact (summable_matPow_entry hC hρ0 hρ1 hrow i i).le_tsum 0
    (fun n _ => matPow_nonneg hC n i i)

/-- Left resolvent identity: `R = 1 + C * R`, i.e., `(1 - C) * R = 1`. -/
theorem resolvent_eq_one_add_mul {C : Matrix E E ℝ} {ρ : ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hrow : ∀ i, ∑ j, C i j ≤ ρ) :
    resolvent C = 1 + C * resolvent C := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, resolvent]
  have hs := summable_matPow_entry hC hρ0 hρ1 hrow i j
  rw [hs.tsum_eq_zero_add]
  congr 1
  have hstep : (fun n : ℕ => (C ^ (n + 1)) i j) =
      fun n => ∑ k : E, C i k * (C ^ n) k j := by
    funext n
    rw [pow_succ', Matrix.mul_apply]
  rw [hstep, Summable.tsum_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [tsum_mul_left]
  · intro k _
    exact (summable_matPow_entry hC hρ0 hρ1 hrow k j).mul_left (C i k)

/-- Right resolvent identity: `R = 1 + R * C`, i.e., `R * (1 - C) = 1`. -/
theorem resolvent_eq_one_add_mul_right {C : Matrix E E ℝ} {ρ : ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hrow : ∀ i, ∑ j, C i j ≤ ρ) :
    resolvent C = 1 + resolvent C * C := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, resolvent]
  have hs := summable_matPow_entry hC hρ0 hρ1 hrow i j
  rw [hs.tsum_eq_zero_add]
  congr 1
  have hstep : (fun n : ℕ => (C ^ (n + 1)) i j) =
      fun n => ∑ k : E, (C ^ n) i k * C k j := by
    funext n
    rw [pow_succ, Matrix.mul_apply]
  rw [hstep, Summable.tsum_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [tsum_mul_right]
  · intro k _
    exact (summable_matPow_entry hC hρ0 hρ1 hrow i k).mul_right (C k j)

/-- Vector resolvent identity: for `u = (resolvent C).mulVec b`, `u i - (C.mulVec u) i = b i`. -/
theorem resolvent_mulVec_sub {C : Matrix E E ℝ} {ρ : ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hrow : ∀ i, ∑ j, C i j ≤ ρ)
    (b : E → ℝ) (i : E) :
    (resolvent C).mulVec b i - (C.mulVec ((resolvent C).mulVec b)) i = b i := by
  have hR := resolvent_eq_one_add_mul hC hρ0 hρ1 hrow
  have hmv : (resolvent C).mulVec b = b + C.mulVec ((resolvent C).mulVec b) := by
    conv_lhs => rw [hR]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  have hi := congrFun hmv i
  simp only [Pi.add_apply] at hi
  linarith

/-- Total row sum of the resolvent is bounded by `1 / (1 - ρ)`. -/
theorem resolvent_row_sum_le {C : Matrix E E ℝ} {ρ : ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hrow : ∀ i, ∑ j, C i j ≤ ρ)
    (i : E) :
    ∑ j : E, resolvent C i j ≤ 1 / (1 - ρ) := by
  unfold resolvent
  rw [← Summable.tsum_finsetSum (fun j _ => summable_matPow_entry hC hρ0 hρ1 hrow i j)]
  calc
    ∑' n : ℕ, ∑ j : E, (C ^ n) i j
        ≤ ∑' n : ℕ, ρ ^ n := by
          refine Summable.tsum_le_tsum (fun n => matPow_row_sum_le hC hρ0 hrow n i)
            (Summable.of_nonneg_of_le
              (fun n => Finset.sum_nonneg fun j _ => matPow_nonneg hC n i j)
              (fun n => matPow_row_sum_le hC hρ0 hrow n i)
              (summable_geometric_of_lt_one hρ0 hρ1))
            (summable_geometric_of_lt_one hρ0 hρ1)
    _ = 1 / (1 - ρ) := by rw [tsum_geometric_of_lt_one hρ0 hρ1, one_div]

/-- **Range-1 Support Propagation:**
    If `dist : E → E → ℕ` satisfies `dist i i = 0`, `dist i k ≤ dist i j + dist j k`,
    and `C` has range-1 support (`1 < dist i j → C i j = 0`), then
    `(C ^ n) i j = 0` whenever `n < dist i j`. -/
theorem range_one_pow_eq_zero
    (dist : E → E → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    {C : Matrix E E ℝ} (hrange : ∀ i j, 1 < dist i j → C i j = 0) :
    ∀ (n : ℕ) (i j : E), n < dist i j → (C ^ n) i j = 0
  | 0, i, j, hlt => by
      have hne : i ≠ j := by intro heq; subst heq; simp [hdist_self] at hlt
      simp [hne]
  | n + 1, i, j, hlt => by
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      have htri := hdist_tri i k j
      by_cases h1 : n < dist i k
      · rw [range_one_pow_eq_zero dist hdist_self hdist_tri hrange n i k h1, zero_mul]
      · have h2 : 1 < dist k j := by omega
        rw [hrange k j h2, mul_zero]

/-- **Reusable Spatial-Decay Resolvent Tail Row-Sum Certificate:**
    For any nonnegative matrix `C : Matrix E E ℝ` with row sums `≤ ρ < 1` and range-1
    support (`1 < dist i j → C i j = 0`), the resolvent tail row sum satisfies
    `∑_{j : d ≤ dist i j} ((I - C)⁻¹)_{i, j} ≤ ρ ^ d / (1 - ρ)` (uniform in `|E|`). -/
theorem resolvent_tail_row_sum_le
    (dist : E → E → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    {C : Matrix E E ℝ} {ρ : ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hrow : ∀ i, ∑ j, C i j ≤ ρ)
    (hrange : ∀ i j, 1 < dist i j → C i j = 0)
    (i : E) (d : ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : E => d ≤ dist i j), resolvent C i j ≤
      ρ ^ d / (1 - ρ) := by
  set S : Finset E := Finset.univ.filter (fun j : E => d ≤ dist i j)
  unfold resolvent
  rw [← Summable.tsum_finsetSum (fun j _ => summable_matPow_entry hC hρ0 hρ1 hrow i j)]
  have hzero : ∀ n < d, ∑ j ∈ S, (C ^ n) i j = 0 := by
    intro n hn
    refine Finset.sum_eq_zero fun j hj => ?_
    have hd : d ≤ dist i j := (Finset.mem_filter.mp hj).2
    exact range_one_pow_eq_zero dist hdist_self hdist_tri hrange n i j (lt_of_lt_of_le hn hd)
  have hs_S : Summable (fun n : ℕ => ∑ j ∈ S, (C ^ n) i j) := by
    refine Summable.of_nonneg_of_le
      (fun n => Finset.sum_nonneg fun j _ => matPow_nonneg hC n i j)
      (fun n => le_trans (Finset.sum_le_univ_sum_of_nonneg (fun j => matPow_nonneg hC n i j))
        (matPow_row_sum_le hC hρ0 hrow n i))
      (summable_geometric_of_lt_one hρ0 hρ1)
  rw [← hs_S.sum_add_tsum_nat_add d]
  have hinit : ∑ n ∈ Finset.range d, ∑ j ∈ S, (C ^ n) i j = 0 :=
    Finset.sum_eq_zero fun n hn => hzero n (Finset.mem_range.mp hn)
  rw [hinit, zero_add]
  have hs_shift : Summable (fun n : ℕ => ρ ^ (n + d)) := by
    have : (fun n : ℕ => ρ ^ (n + d)) = fun n => ρ ^ d * ρ ^ n := by
      funext n; rw [pow_add, mul_comm]
    rw [this]
    exact (summable_geometric_of_lt_one hρ0 hρ1).mul_left (ρ ^ d)
  calc
    ∑' n : ℕ, ∑ j ∈ S, (C ^ (n + d)) i j
        ≤ ∑' n : ℕ, ρ ^ (n + d) := by
          refine Summable.tsum_le_tsum ?_ ((summable_nat_add_iff d).mpr hs_S) hs_shift
          intro n
          exact le_trans (Finset.sum_le_univ_sum_of_nonneg (fun j => matPow_nonneg hC (n + d) i j))
            (matPow_row_sum_le hC hρ0 hrow (n + d) i)
    _ = ρ ^ d / (1 - ρ) := by
          have : (fun n : ℕ => ρ ^ (n + d)) = fun n => ρ ^ d * ρ ^ n := by
            funext n; rw [pow_add, mul_comm]
          rw [this, tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]

end ResolventSpatialDecay

-- ============================================================================
-- Section 5: Uniform-in-Volume Strong-Coupling Dobrushin Comparison &
--            Covariance Inequality (ZERO hClust / hrec / hvar / henergy)
-- ============================================================================

section DobrushinCovariance

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Coordinate oscillation `δ_e(f) = sup_{ω, u} |f(ω) - f(ω[e ↦ u])|` of a continuous
    observable `f : (E → SU2Mat) → ℝ` at link `e : E`. -/
noncomputable def coordOsc (f : (E → SU2Mat) → ℝ) (e : E) : ℝ :=
  sSup (Set.range (fun p : (E → SU2Mat) × SU2Mat => |f p.1 - f (Function.update p.1 e p.2)|))

omit [Fintype E] in
lemma coordOsc_bddAbove {f : (E → SU2Mat) → ℝ} (hf : Continuous f) (e : E) :
    BddAbove (Set.range (fun p : (E → SU2Mat) × SU2Mat =>
      |f p.1 - f (Function.update p.1 e p.2)|)) := by
  obtain ⟨m, M, hM⟩ := continuous_exists_bounds hf
  refine ⟨M - m, ?_⟩
  rintro _ ⟨⟨ω, u⟩, rfl⟩
  have h1 := hM ω
  have h2 := hM (Function.update ω e u)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [Fintype E] in
lemma coordOsc_nonneg {f : (E → SU2Mat) → ℝ} (hf : Continuous f) (e : E) :
    0 ≤ coordOsc f e := by
  have hne : (Set.range (fun p : (E → SU2Mat) × SU2Mat =>
      |f p.1 - f (Function.update p.1 e p.2)|)).Nonempty :=
    ⟨|f (fun _ => 1) - f (Function.update (fun _ => 1) e 1)|, ⟨(fun _ => 1, 1), rfl⟩⟩
  exact le_trans (abs_nonneg _) (le_csSup (coordOsc_bddAbove hf e) ⟨(fun _ => 1, 1), rfl⟩)

omit [Fintype E] in
lemma abs_sub_update_le_coordOsc {f : (E → SU2Mat) → ℝ} (hf : Continuous f)
    (e : E) (ω : E → SU2Mat) (u : SU2Mat) :
    |f ω - f (Function.update ω e u)| ≤ coordOsc f e :=
  le_csSup (coordOsc_bddAbove hf e) ⟨(ω, u), rfl⟩

omit [Fintype E] in
lemma coordOsc_le {f : (E → SU2Mat) → ℝ} {e : E} {B : ℝ}
    (hB : ∀ ω u, |f ω - f (Function.update ω e u)| ≤ B) :
    coordOsc f e ≤ B := by
  refine csSup_le ⟨_, ⟨(fun _ => 1, 1), rfl⟩⟩ ?_
  rintro _ ⟨⟨ω, u⟩, rfl⟩
  exact hB ω u

omit [Fintype E] in
lemma coordOsc_eq_zero_of_indep {f : (E → SU2Mat) → ℝ} (hf : Continuous f) (e : E)
    (hind : ∀ ω u, f (Function.update ω e u) = f ω) :
    coordOsc f e = 0 :=
  le_antisymm (coordOsc_le fun ω u => by rw [hind ω u, sub_self, abs_zero])
    (coordOsc_nonneg hf e)

/-- Total oscillation bound: `|f ω - f ω'| ≤ ∑_{e ∈ E} coordOsc f e` for all `ω, ω'`. -/
lemma abs_sub_le_sum_coordOsc {f : (E → SU2Mat) → ℝ} (hf : Continuous f)
    (ω ω' : E → SU2Mat) :
    |f ω - f ω'| ≤ ∑ e : E, coordOsc f e := by
  -- Induct on the finset of coordinates changed from ω to ω'.
  suffices h : ∀ (S : Finset E) (η : E → SU2Mat),
      (∀ e ∉ S, η e = ω' e) → |f η - f ω'| ≤ ∑ e ∈ S, coordOsc f e by
    exact h Finset.univ ω (fun e he => absurd (Finset.mem_univ e) he)
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro η hη
      have : η = ω' := funext fun e => hη e (Finset.notMem_empty e)
      rw [this, sub_self, abs_zero, Finset.sum_empty]
  | @insert a S ha ih =>
      intro η hη
      set η' : E → SU2Mat := Function.update η a (ω' a)
      have hη' : ∀ e ∉ S, η' e = ω' e := by
        intro e he
        by_cases hea : e = a
        · rw [hea]; simp [η']
        · simp only [η', Function.update_of_ne hea]
          exact hη e (by simp [Finset.mem_insert, hea, he])
      have h1 : |f η - f η'| ≤ coordOsc f a := abs_sub_update_le_coordOsc hf a η (ω' a)
      have h2 : |f η' - f ω'| ≤ ∑ e ∈ S, coordOsc f e := ih η' hη'
      rw [Finset.sum_insert ha]
      calc
        |f η - f ω'| = |(f η - f η') + (f η' - f ω')| := by ring_nf
        _ ≤ |f η - f η'| + |f η' - f ω'| := abs_add_le _ _
        _ ≤ coordOsc f a + ∑ e ∈ S, coordOsc f e := add_le_add h1 h2

/-- **Single-Link Heat-Bath Oscillation Update Inequality:**
    Under `∀ ω ω', (∀ x ≠ e', ω x = ω' x) → heatBathTV H e ω ω' ≤ C e e'`:
    - `coordOsc (heatBath H e f) e = 0`, and
    - for `e' ≠ e`, `coordOsc (heatBath H e f) e' ≤ coordOsc f e' + C e e' * coordOsc f e`. -/
theorem coordOsc_heatBath_self {H f : (E → SU2Mat) → ℝ} (hH : Continuous H) (hf : Continuous f)
    (e : E) :
    coordOsc (heatBath H e f) e = 0 :=
  coordOsc_eq_zero_of_indep (continuous_heatBath hH hf e) e
    (fun ω u => heatBath_update_self H f e ω u)

omit [Fintype E] in
theorem coordOsc_heatBath_ne {H f : (E → SU2Mat) → ℝ} (hH : Continuous H) (hf : Continuous f)
    {C : Matrix E E ℝ}
    (hDob : ∀ e e' ω ω', (∀ x, x ≠ e' → ω x = ω' x) → heatBathTV H e ω ω' ≤ C e e')
    {e e' : E} (hne : e' ≠ e) :
    coordOsc (heatBath H e f) e' ≤ coordOsc f e' + C e e' * coordOsc f e := by
  obtain ⟨mH, MH, hHM⟩ := continuous_exists_bounds hH
  refine coordOsc_le fun ω u' => ?_
  set ω' : E → SU2Mat := Function.update ω e' u'
  have hagree : ∀ x, x ≠ e' → ω x = ω' x := fun x hx => (Function.update_of_ne hx u' ω).symm
  set f₁ : SU2Mat → ℝ := fun u => f (Function.update ω e u)
  set f₂ : SU2Mat → ℝ := fun u => f (Function.update ω' e u)
  have hf₁_cont : Continuous f₁ := hf.comp (continuous_update_right ω e)
  have hf₂_cont : Continuous f₂ := hf.comp (continuous_update_right ω' e)
  set U₁ : SU2Mat → ℝ := fun u => H (Function.update ω e u)
  set U₂ : SU2Mat → ℝ := fun u => H (Function.update ω' e u)
  have hU₁_meas : AEStronglyMeasurable U₁ su2Haar :=
    (hH.comp (continuous_update_right ω e)).aestronglyMeasurable
  have hU₂_meas : AEStronglyMeasurable U₂ su2Haar :=
    (hH.comp (continuous_update_right ω' e)).aestronglyMeasurable
  -- Split: |E_{U₁}[f₁] - E_{U₂}[f₂]| ≤ |E_{U₁}[f₁] - E_{U₁}[f₂]| + |E_{U₁}[f₂] - E_{U₂}[f₂]|.
  change |tiltExp su2Haar U₁ f₁ - tiltExp su2Haar U₂ f₂| ≤ _
  have htri : |tiltExp su2Haar U₁ f₁ - tiltExp su2Haar U₂ f₂| ≤
      |tiltExp su2Haar U₁ f₁ - tiltExp su2Haar U₁ f₂| +
      |tiltExp su2Haar U₁ f₂ - tiltExp su2Haar U₂ f₂| := by
    have : tiltExp su2Haar U₁ f₁ - tiltExp su2Haar U₂ f₂ =
        (tiltExp su2Haar U₁ f₁ - tiltExp su2Haar U₁ f₂) +
        (tiltExp su2Haar U₁ f₂ - tiltExp su2Haar U₂ f₂) := by ring
    rw [this]; exact abs_add_le _ _
  -- Term 1: |f₁ u - f₂ u| ≤ coordOsc f e' for every u.
  have hterm1 : |tiltExp su2Haar U₁ f₁ - tiltExp su2Haar U₁ f₂| ≤ coordOsc f e' := by
    have hp₁_int := integrable_tiltDensity su2Haar hU₁_meas (fun u => (hHM _).1) (fun u => (hHM _).2)
    have hp₁_nn := tiltDensity_nonneg su2Haar hU₁_meas (fun u => (hHM _).1) (fun u => (hHM _).2)
    have hp₁_one := integral_tiltDensity_eq_one su2Haar hU₁_meas (fun u => (hHM _).1) (fun u => (hHM _).2)
    have hfp₁ : Integrable (fun u => f₁ u * tiltDensity su2Haar U₁ u) su2Haar :=
      (hf₁_cont.mul ((Real.continuous_exp.comp (hH.comp (continuous_update_right ω e))).div_const _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hfp₂ : Integrable (fun u => f₂ u * tiltDensity su2Haar U₁ u) su2Haar :=
      (hf₂_cont.mul ((Real.continuous_exp.comp (hH.comp (continuous_update_right ω e))).div_const _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    unfold tiltExp
    rw [← integral_sub hfp₁ hfp₂]
    have hpt : ∀ u, |f₁ u * tiltDensity su2Haar U₁ u - f₂ u * tiltDensity su2Haar U₁ u| ≤
        coordOsc f e' * tiltDensity su2Haar U₁ u := by
      intro u
      rw [← sub_mul, abs_mul, abs_of_nonneg (hp₁_nn u)]
      have hupd_comm : Function.update ω' e u = Function.update (Function.update ω e u) e' u' := by
        dsimp [ω']; exact (Function.update_comm hne.symm u u' ω).symm
      exact mul_le_mul_of_nonneg_right
        (by dsimp [f₁, f₂]; rw [hupd_comm]; exact abs_sub_update_le_coordOsc hf e' _ u')
        (hp₁_nn u)
    calc
      |∫ u, (f₁ u * tiltDensity su2Haar U₁ u - f₂ u * tiltDensity su2Haar U₁ u) ∂su2Haar|
          ≤ ∫ u, |f₁ u * tiltDensity su2Haar U₁ u - f₂ u * tiltDensity su2Haar U₁ u| ∂su2Haar :=
            abs_integral_le_integral_abs
      _ ≤ ∫ u, coordOsc f e' * tiltDensity su2Haar U₁ u ∂su2Haar :=
            integral_mono (hfp₁.sub hfp₂).abs (hp₁_int.const_mul _) hpt
      _ = coordOsc f e' := by rw [integral_const_mul, hp₁_one, mul_one]
  -- Term 2: oscillation of f₂ on SU2Mat is ≤ coordOsc f e.
  have hterm2 : |tiltExp su2Haar U₁ f₂ - tiltExp su2Haar U₂ f₂| ≤ C e e' * coordOsc f e := by
    obtain ⟨u_min, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf₂_cont.continuousOn
    obtain ⟨u_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf₂_cont.continuousOn
    have hba : f₂ u_max - f₂ u_min ≤ coordOsc f e := by
      have h1 : f₂ u_max - f₂ u_min ≤ |f₂ u_max - f₂ u_min| := le_abs_self _
      have h2 : |f₂ u_max - f₂ u_min| ≤ coordOsc f e := by
        dsimp [f₂]
        have heq : Function.update ω' e u_min = Function.update (Function.update ω' e u_max) e u_min := by
          rw [Function.update_idem]
        rw [heq]
        exact abs_sub_update_le_coordOsc hf e (Function.update ω' e u_max) u_min
      exact le_trans h1 h2
    have htv_bound : boltzmannTV su2Haar U₁ U₂ ≤ C e e' := hDob e e' ω ω' hagree
    have hdiff := abs_tiltExp_sub_le_osc_mul_tv su2Haar
      hU₁_meas (fun u => (hHM _).1) (fun u => (hHM _).2)
      hU₂_meas (fun u => (hHM _).1) (fun u => (hHM _).2)
      hf₂_cont.aestronglyMeasurable
      (fun u => hmin (Set.mem_univ u)) (fun u => hmax (Set.mem_univ u))
    have htv_nn : 0 ≤ boltzmannTV su2Haar U₁ U₂ :=
      mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _)
    calc
      |tiltExp su2Haar U₁ f₂ - tiltExp su2Haar U₂ f₂|
          ≤ (f₂ u_max - f₂ u_min) * boltzmannTV su2Haar U₁ U₂ := hdiff
      _ ≤ coordOsc f e * C e e' :=
            mul_le_mul hba htv_bound htv_nn (coordOsc_nonneg hf e)
      _ = C e e' * coordOsc f e := mul_comm _ _
  linarith

/-- **Lyapunov Descent for Weighted Oscillation Functional `Φ_u(f) = ∑_i δ_i(f) * u_i`:**
    When `u = (resolvent C).mulVec b` (`b ≥ 0`), updating link `e` decreases `Φ_u` by at least
    `b e * coordOsc f e`:
    `∑_i coordOsc (γ_e f) i * u i ≤ ∑_i coordOsc f i * u i - b e * coordOsc f e`. -/
theorem weighted_osc_heatBath_descent
    {H f : (E → SU2Mat) → ℝ} (hH : Continuous H) (hf : Continuous f)
    {C : Matrix E E ℝ} {ρ : ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hCdiag : ∀ i, C i i = 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hrow : ∀ i, ∑ j, C i j ≤ ρ)
    (hDob : ∀ e e' ω ω', (∀ x, x ≠ e' → ω x = ω' x) → heatBathTV H e ω ω' ≤ C e e')
    {b : E → ℝ} (hb : ∀ i, 0 ≤ b i) (e : E) :
    let u := (resolvent C).mulVec b
    ∑ i : E, coordOsc (heatBath H e f) i * u i ≤
      (∑ i : E, coordOsc f i * u i) - b e * coordOsc f e := by
  intro u
  have hu_nn : ∀ i, 0 ≤ u i := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (resolvent_nonneg hC i j) (hb j)
  have hterm : ∀ i : E, coordOsc (heatBath H e f) i * u i ≤
      (if i = e then 0 else coordOsc f i * u i + C e i * coordOsc f e * u i) := by
    intro i
    by_cases h : i = e
    · subst h; rw [if_pos rfl, coordOsc_heatBath_self hH hf i, zero_mul]
    · rw [if_neg h]
      have hosc := coordOsc_heatBath_ne hH hf hDob h
      have hmul := mul_le_mul_of_nonneg_right hosc (hu_nn i)
      linarith
  have hsum_le : ∑ i : E, coordOsc (heatBath H e f) i * u i ≤
      ∑ i : E, (if i = e then 0 else coordOsc f i * u i + C e i * coordOsc f e * u i) :=
    Finset.sum_le_sum fun i _ => hterm i
  have hsum_eval :
      ∑ i : E, (if i = e then 0 else coordOsc f i * u i + C e i * coordOsc f e * u i) =
      (∑ i : E, coordOsc f i * u i) - coordOsc f e * u e +
        coordOsc f e * (C.mulVec u e) := by
    have h1 : ∀ i : E,
        (if i = e then (0 : ℝ) else coordOsc f i * u i + C e i * coordOsc f e * u i) =
        (coordOsc f i * u i - if i = e then coordOsc f e * u e else 0) +
          coordOsc f e * (C e i * u i) := by
      intro i
      by_cases h : i = e
      · subst h; simp [hCdiag i]
      · simp [h]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, ← Finset.mul_sum]
    rfl
  have hres := resolvent_mulVec_sub hC hρ0 hρ1 hrow b e
  have hsub : (∑ i : E, coordOsc f i * u i) - coordOsc f e * u e +
      coordOsc f e * (C.mulVec u e) =
      (∑ i : E, coordOsc f i * u i) - b e * coordOsc f e := by
    have : coordOsc f e * u e - coordOsc f e * (C.mulVec u e) = b e * coordOsc f e := by
      calc
        coordOsc f e * u e - coordOsc f e * (C.mulVec u e)
            = coordOsc f e * (u e - (C.mulVec u) e) := by ring
        _ = coordOsc f e * b e := by rw [hres]
        _ = b e * coordOsc f e := mul_comm _ _
    linarith
  linarith

/-- Greedy step selector: picks a link `e* ∈ E` maximizing `coordOsc f e` (when `Nonempty E`). -/
private noncomputable def greedyLink [Nonempty E] (f : (E → SU2Mat) → ℝ) : E :=
  Classical.choose (Finset.exists_max_image Finset.univ (coordOsc f) Finset.univ_nonempty)

private lemma greedyLink_max [Nonempty E] (f : (E → SU2Mat) → ℝ) (e : E) :
    coordOsc f e ≤ coordOsc f (greedyLink f) :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ (coordOsc f) Finset.univ_nonempty)).2 e (Finset.mem_univ e)

/-- Greedy heat-bath sequence `f_0 = f`, `f_{k+1} = γ_{e*(f_k)} f_k`. -/
private noncomputable def greedySeq [Nonempty E] (H f : (E → SU2Mat) → ℝ) :
    ℕ → (E → SU2Mat) → ℝ
  | 0 => f
  | k + 1 => heatBath H (greedyLink (greedySeq H f k)) (greedySeq H f k)

private lemma continuous_greedySeq [Nonempty E] {H f : (E → SU2Mat) → ℝ}
    (hH : Continuous H) (hf : Continuous f) :
    ∀ k, Continuous (greedySeq H f k)
  | 0 => hf
  | k + 1 => continuous_heatBath hH (continuous_greedySeq hH hf k) _

private lemma fvGibbsExp_greedySeq [Nonempty E] {H f : (E → SU2Mat) → ℝ}
    (hH : Continuous H) (hf : Continuous f) :
    ∀ k, fvGibbsExp H (greedySeq H f k) = fvGibbsExp H f
  | 0 => rfl
  | k + 1 => by
      dsimp [greedySeq]
      rw [fvGibbsExp_heatBath hH (continuous_greedySeq hH hf k) _, fvGibbsExp_greedySeq hH hf k]

/-- Along the greedy heat-bath sequence, the total oscillation `∑_i δ_i(f_k)` decays
    geometrically to `0` at rate `(1 - (1 - ρ) / |E|)^k`. -/
private lemma greedySeq_total_osc_decay [Nonempty E]
    {H f : (E → SU2Mat) → ℝ} (hH : Continuous H) (hf : Continuous f)
    {C : Matrix E E ℝ} {ρ : ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hCdiag : ∀ i, C i i = 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hrow : ∀ i, ∑ j, C i j ≤ ρ)
    (hDob : ∀ e e' ω ω', (∀ x, x ≠ e' → ω x = ω' x) → heatBathTV H e ω ω' ≤ C e e') :
    let w := (resolvent C).mulVec (fun _ => 1)
    let q : ℝ := 1 - (1 - ρ) / (Fintype.card E : ℝ)
    0 ≤ q ∧ q < 1 ∧
      ∀ k : ℕ, ∑ i : E, coordOsc (greedySeq H f k) i ≤
        q ^ k * (∑ i : E, coordOsc f i * w i) := by
  intro w q
  have hN_pos : (0 : ℝ) < (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos (α := E)
  have hN_ge1 : (1 : ℝ) ≤ (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos (α := E)
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1ρ_le1 : 1 - ρ ≤ 1 := by linarith
  have hq_nn : 0 ≤ q := by
    dsimp [q]
    have : (1 - ρ) / (Fintype.card E : ℝ) ≤ 1 := by
      rw [div_le_one hN_pos]; linarith
    linarith
  have hq_lt : q < 1 := by
    dsimp [q]
    have : 0 < (1 - ρ) / (Fintype.card E : ℝ) := div_pos h1ρ_pos hN_pos
    linarith
  have hw_ge1 : ∀ i : E, 1 ≤ w i := fun i => by
    have : w i = ∑ j : E, resolvent C i j := by
      simp [w, Matrix.mulVec, dotProduct]
    rw [this]
    exact le_trans (resolvent_ge_one_diag hC hρ0 hρ1 hrow i)
      (Finset.single_le_sum (fun j _ => resolvent_nonneg hC i j) (Finset.mem_univ i))
  have hw_le : ∀ i : E, w i ≤ 1 / (1 - ρ) := fun i => by
    have : w i = ∑ j : E, resolvent C i j := by
      simp [w, Matrix.mulVec, dotProduct]
    rw [this]
    exact resolvent_row_sum_le hC hρ0 hρ1 hrow i
  -- Inductive bound on Φ_w(f_k) := ∑ i, coordOsc (f_k) i * w i
  have hPhi_step : ∀ k : ℕ,
      ∑ i : E, coordOsc (greedySeq H f (k + 1)) i * w i ≤
        q * (∑ i : E, coordOsc (greedySeq H f k) i * w i) := by
    intro k
    set fk := greedySeq H f k
    have hfk : Continuous fk := continuous_greedySeq hH hf k
    set e := greedyLink fk
    have hdesc := weighted_osc_heatBath_descent hH hfk hC hCdiag hρ0 hρ1 hrow hDob
      (b := fun _ => 1) (fun _ => zero_le_one) e
    simp only [one_mul] at hdesc
    -- Relate δ_e(fk) to Φ_w(fk): Φ_w(fk) ≤ (1/(1-ρ)) * ∑ δ_i(fk) ≤ (N/(1-ρ)) * δ_e(fk).
    have hsum_le_N : ∑ i : E, coordOsc fk i ≤ (Fintype.card E : ℝ) * coordOsc fk e := by
      calc
        ∑ i : E, coordOsc fk i ≤ ∑ _i : E, coordOsc fk e :=
          Finset.sum_le_sum fun i _ => greedyLink_max fk i
        _ = (Fintype.card E : ℝ) * coordOsc fk e := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hPhi_le : ∑ i : E, coordOsc fk i * w i ≤ (1 / (1 - ρ)) * ∑ i : E, coordOsc fk i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm (1 / (1 - ρ))]
      exact mul_le_mul_of_nonneg_left (hw_le i) (coordOsc_nonneg hfk i)
    have hde_ge : ((1 - ρ) / (Fintype.card E : ℝ)) * (∑ i : E, coordOsc fk i * w i) ≤
        coordOsc fk e := by
      have h1 : (1 - ρ) * (∑ i : E, coordOsc fk i * w i) ≤ ∑ i : E, coordOsc fk i := by
        have := mul_le_mul_of_nonneg_left hPhi_le (le_of_lt h1ρ_pos)
        rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt h1ρ_pos), one_mul] at this
      have h2 : (1 - ρ) * (∑ i : E, coordOsc fk i * w i) ≤
          (Fintype.card E : ℝ) * coordOsc fk e := le_trans h1 hsum_le_N
      rw [div_mul_eq_mul_div, div_le_iff₀ hN_pos]
      linarith
    have hstep_eq : greedySeq H f (k + 1) = heatBath H e fk := rfl
    rw [hstep_eq]
    dsimp [q, w] at hdesc hde_ge ⊢
    linarith
  have hPhi_pow : ∀ k : ℕ,
      ∑ i : E, coordOsc (greedySeq H f k) i * w i ≤
        q ^ k * (∑ i : E, coordOsc f i * w i) := by
    intro k
    induction k with
    | zero => simp [greedySeq]
    | succ k ih =>
        calc
          ∑ i : E, coordOsc (greedySeq H f (k + 1)) i * w i
              ≤ q * (∑ i : E, coordOsc (greedySeq H f k) i * w i) := hPhi_step k
          _ ≤ q * (q ^ k * (∑ i : E, coordOsc f i * w i)) :=
                mul_le_mul_of_nonneg_left ih hq_nn
          _ = q ^ (k + 1) * (∑ i : E, coordOsc f i * w i) := by rw [pow_succ']; ring
  refine ⟨hq_nn, hq_lt, fun k => ?_⟩
  have hfk := continuous_greedySeq hH hf k
  have hle : ∑ i : E, coordOsc (greedySeq H f k) i ≤
      ∑ i : E, coordOsc (greedySeq H f k) i * w i :=
    Finset.sum_le_sum fun i _ => by
      have := mul_le_mul_of_nonneg_left (hw_ge1 i) (coordOsc_nonneg hfk i)
      linarith
  exact le_trans hle (hPhi_pow k)

/-- **General Dobrushin Comparison Theorem for Finite-Volume Gibbs Expectations:**
    Let `μ_1` (`H₁`) satisfy the Dobrushin condition with matrix `C` (row sums `≤ ρ < 1`),
    and let `E_2` be ANY linear expectation (e.g. another Gibbs expectation `fvGibbsExp H₂`,
    a Dirac evaluation, or a conditional average) satisfying:
    - `|E_2(h) - fvGibbsExp H₁ h| ≤ sup_ω,ω' |h ω - h ω'|` (any probability expectation!), and
    - `|E_2(γ_e^{H₁} h) - E_2(h)| ≤ b e * coordOsc h e` for all continuous `h` and `e : E`.
    Then for every continuous observable `f`:
    `|fvGibbsExp H₁ f - E_2 f| ≤ ∑ i, coordOsc f i * ∑ j, resolvent C i j * b j`. -/
theorem dobrushin_comparison_abstract [Nonempty E]
    {H₁ : (E → SU2Mat) → ℝ} (hH₁ : Continuous H₁)
    {C : Matrix E E ℝ} {ρ : ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hCdiag : ∀ i, C i i = 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hrow : ∀ i, ∑ j, C i j ≤ ρ)
    (hDob : ∀ e e' ω ω', (∀ x, x ≠ e' → ω x = ω' x) → heatBathTV H₁ e ω ω' ≤ C e e')
    (E₂ : ((E → SU2Mat) → ℝ) → ℝ)
    (hE₂_osc : ∀ h : (E → SU2Mat) → ℝ, Continuous h →
      |fvGibbsExp H₁ h - E₂ h| ≤ ∑ i : E, coordOsc h i)
    {b : E → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hE₂_step : ∀ (e : E) (h : (E → SU2Mat) → ℝ), Continuous h →
      |E₂ (heatBath H₁ e h) - E₂ h| ≤ b e * coordOsc h e)
    {f : (E → SU2Mat) → ℝ} (hf : Continuous f) :
    |fvGibbsExp H₁ f - E₂ f| ≤
      ∑ i : E, coordOsc f i * ∑ j : E, resolvent C i j * b j := by
  set u : E → ℝ := (resolvent C).mulVec b
  have hu_nn : ∀ i, 0 ≤ u i := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (resolvent_nonneg hC i j) (hb j)
  -- Telescoping bound at step M:
  have htele : ∀ M : ℕ, |fvGibbsExp H₁ f - E₂ f| ≤
      (∑ i : E, coordOsc (greedySeq H₁ f M) i) + ∑ i : E, coordOsc f i * u i := by
    intro M
    have hsplit : fvGibbsExp H₁ f - E₂ f =
        (fvGibbsExp H₁ (greedySeq H₁ f M) - E₂ (greedySeq H₁ f M)) +
          ∑ k ∈ Finset.range M, (E₂ (greedySeq H₁ f (k + 1)) - E₂ (greedySeq H₁ f k)) := by
      rw [fvGibbsExp_greedySeq hH₁ hf M, Finset.sum_range_sub (fun k => E₂ (greedySeq H₁ f k))]
      dsimp [greedySeq]; ring
    rw [hsplit]
    have h1 : |fvGibbsExp H₁ (greedySeq H₁ f M) - E₂ (greedySeq H₁ f M)| ≤
        ∑ i : E, coordOsc (greedySeq H₁ f M) i :=
      hE₂_osc _ (continuous_greedySeq hH₁ hf M)
    have h2 : |∑ k ∈ Finset.range M, (E₂ (greedySeq H₁ f (k + 1)) - E₂ (greedySeq H₁ f k))| ≤
        ∑ i : E, coordOsc f i * u i := by
      calc
        |∑ k ∈ Finset.range M, (E₂ (greedySeq H₁ f (k + 1)) - E₂ (greedySeq H₁ f k))|
            ≤ ∑ k ∈ Finset.range M, |E₂ (greedySeq H₁ f (k + 1)) - E₂ (greedySeq H₁ f k)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range M,
              b (greedyLink (greedySeq H₁ f k)) *
                coordOsc (greedySeq H₁ f k) (greedyLink (greedySeq H₁ f k)) :=
              Finset.sum_le_sum fun k _ =>
                hE₂_step _ _ (continuous_greedySeq hH₁ hf k)
        _ ≤ ∑ k ∈ Finset.range M,
              ((∑ i : E, coordOsc (greedySeq H₁ f k) i * u i) -
                (∑ i : E, coordOsc (greedySeq H₁ f (k + 1)) i * u i)) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hdesc := weighted_osc_heatBath_descent hH₁ (continuous_greedySeq hH₁ hf k)
                hC hCdiag hρ0 hρ1 hrow hDob hb (greedyLink (greedySeq H₁ f k))
              dsimp only [greedySeq] at hdesc ⊢
              linarith
        _ = (∑ i : E, coordOsc f i * u i) -
              (∑ i : E, coordOsc (greedySeq H₁ f M) i * u i) := by
              have hsub := Finset.sum_range_sub'
                (fun k => ∑ i : E, coordOsc (greedySeq H₁ f k) i * u i) M
              simpa [greedySeq] using hsub
        _ ≤ ∑ i : E, coordOsc f i * u i := by
              have hnn : 0 ≤ ∑ i : E, coordOsc (greedySeq H₁ f M) i * u i :=
                Finset.sum_nonneg fun i _ =>
                  mul_nonneg (coordOsc_nonneg (continuous_greedySeq hH₁ hf M) i) (hu_nn i)
              linarith
    exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
  -- Take M → ∞ using geometric decay of total oscillation.
  obtain ⟨hq_nn, hq_lt, hdecay⟩ :=
    greedySeq_total_osc_decay hH₁ hf hC hCdiag hρ0 hρ1 hrow hDob
  set w := (resolvent C).mulVec (fun _ => 1)
  set K : ℝ := ∑ i : E, coordOsc f i * w i
  set q : ℝ := 1 - (1 - ρ) / (Fintype.card E : ℝ)
  have htend : Tendsto (fun M : ℕ => q ^ M * K + ∑ i : E, coordOsc f i * u i)
      atTop (𝓝 (0 * K + ∑ i : E, coordOsc f i * u i)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const K).add tendsto_const_nhds
  rw [zero_mul, zero_add] at htend
  have hle : ∀ M : ℕ, |fvGibbsExp H₁ f - E₂ f| ≤ q ^ M * K + ∑ i : E, coordOsc f i * u i :=
    fun M => le_trans (htele M) (add_le_add (hdecay M) le_rfl)
  exact ge_of_tendsto htend (Eventually.of_forall hle)

/-- **Dobrushin Comparison Theorem for Two Finite-Volume Gibbs Measures (`H₁` vs `H₂`):**
    If `H₁` satisfies the Dobrushin condition with matrix `C` (row sums `≤ ρ < 1`) and
    `∀ e ω, boltzmannTV su2Haar (H₁(ω[e↦·])) (H₂(ω[e↦·])) ≤ b e`, then for every continuous `f`:
    `|fvGibbsExp H₁ f - fvGibbsExp H₂ f| ≤ ∑ i, coordOsc f i * ∑ j, resolvent C i j * b j`. -/
theorem dobrushin_comparison_gibbsExp [Nonempty E]
    {H₁ H₂ : (E → SU2Mat) → ℝ} (hH₁ : Continuous H₁) (hH₂ : Continuous H₂)
    {C : Matrix E E ℝ} {ρ : ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hCdiag : ∀ i, C i i = 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hrow : ∀ i, ∑ j, C i j ≤ ρ)
    (hDob : ∀ e e' ω ω', (∀ x, x ≠ e' → ω x = ω' x) → heatBathTV H₁ e ω ω' ≤ C e e')
    {b : E → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hb_tv : ∀ (e : E) (ω : E → SU2Mat),
      boltzmannTV su2Haar (fun u => H₁ (Function.update ω e u))
        (fun u => H₂ (Function.update ω e u)) ≤ b e)
    {f : (E → SU2Mat) → ℝ} (hf : Continuous f) :
    |fvGibbsExp H₁ f - fvGibbsExp H₂ f| ≤
      ∑ i : E, coordOsc f i * ∑ j : E, resolvent C i j * b j := by
  obtain ⟨m₁, M₁, hM₁⟩ := continuous_exists_bounds hH₁
  obtain ⟨m₂, M₂, hM₂⟩ := continuous_exists_bounds hH₂
  refine dobrushin_comparison_abstract hH₁ hC hCdiag hρ0 hρ1 hrow hDob
    (fvGibbsExp H₂) ?_ hb ?_ hf
  · -- |E₁[h] - E₂[h]| ≤ sup h - inf h ≤ ∑ coordOsc h i
    intro h hh
    obtain ⟨ω_min, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hh.continuousOn
    obtain ⟨ω_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hh.continuousOn
    have hbounds : ∀ (H : (E → SU2Mat) → ℝ), Continuous H →
        h ω_min ≤ fvGibbsExp H h ∧ fvGibbsExp H h ≤ h ω_max := by
      intro H hH
      obtain ⟨m, M, hHM⟩ := continuous_exists_bounds hH
      have hp_int := integrable_tiltDensity (productHaar E) hH.aestronglyMeasurable
        (fun ω => (hHM ω).1) (fun ω => (hHM ω).2)
      have hp_nn := tiltDensity_nonneg (productHaar E) hH.aestronglyMeasurable
        (fun ω => (hHM ω).1) (fun ω => (hHM ω).2)
      have hp_one := integral_tiltDensity_eq_one (productHaar E) hH.aestronglyMeasurable
        (fun ω => (hHM ω).1) (fun ω => (hHM ω).2)
      have hhp : Integrable (fun ω => h ω * tiltDensity (productHaar E) H ω) (productHaar E) :=
        (hh.mul ((Real.continuous_exp.comp hH).div_const _)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      unfold fvGibbsExp tiltExp
      constructor
      · have := integral_mono (hp_int.const_mul (h ω_min)) hhp
          (fun ω => mul_le_mul_of_nonneg_right (hmin (Set.mem_univ ω)) (hp_nn ω))
        rwa [integral_const_mul, hp_one, mul_one] at this
      · have := integral_mono hhp (hp_int.const_mul (h ω_max))
          (fun ω => mul_le_mul_of_nonneg_right (hmax (Set.mem_univ ω)) (hp_nn ω))
        rwa [integral_const_mul, hp_one, mul_one] at this
    have hb1 := hbounds H₁ hH₁
    have hb2 := hbounds H₂ hH₂
    have hosc_tot : h ω_max - h ω_min ≤ ∑ i : E, coordOsc h i :=
      le_trans (le_abs_self _) (abs_sub_le_sum_coordOsc hh ω_max ω_min)
    rw [abs_le]; constructor <;> linarith
  · -- |E₂[γ_e^{H₁} h] - E₂[h]| = |E₂[γ_e^{H₁} h - γ_e^{H₂} h]| ≤ b e * coordOsc h e
    intro e h hh
    rw [← fvGibbsExp_heatBath hH₂ hh e]
    have hp₂_int := integrable_tiltDensity (productHaar E) hH₂.aestronglyMeasurable
      (fun ω => (hM₂ ω).1) (fun ω => (hM₂ ω).2)
    have hp₂_nn := tiltDensity_nonneg (productHaar E) hH₂.aestronglyMeasurable
      (fun ω => (hM₂ ω).1) (fun ω => (hM₂ ω).2)
    have hp₂_one := integral_tiltDensity_eq_one (productHaar E) hH₂.aestronglyMeasurable
      (fun ω => (hM₂ ω).1) (fun ω => (hM₂ ω).2)
    have hg1 := continuous_heatBath hH₁ hh e
    have hg2 := continuous_heatBath hH₂ hh e
    have hint1 : Integrable (fun ω => heatBath H₁ e h ω * tiltDensity (productHaar E) H₂ ω)
        (productHaar E) :=
      (hg1.mul ((Real.continuous_exp.comp hH₂).div_const _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun ω => heatBath H₂ e h ω * tiltDensity (productHaar E) H₂ ω)
        (productHaar E) :=
      (hg2.mul ((Real.continuous_exp.comp hH₂).div_const _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    unfold fvGibbsExp tiltExp
    rw [← integral_sub hint1 hint2]
    have hpt : ∀ ω, |heatBath H₁ e h ω - heatBath H₂ e h ω| ≤ b e * coordOsc h e := by
      intro ω
      set hω : SU2Mat → ℝ := fun u => h (Function.update ω e u)
      have hhω : Continuous hω := hh.comp (continuous_update_right ω e)
      obtain ⟨u_min, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hhω.continuousOn
      obtain ⟨u_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hhω.continuousOn
      have hba : hω u_max - hω u_min ≤ coordOsc h e := by
        have h2 : |hω u_max - hω u_min| ≤ coordOsc h e := by
          dsimp [hω]
          have heq : Function.update ω e u_min = Function.update (Function.update ω e u_max) e u_min := by
            rw [Function.update_idem]
          rw [heq]
          exact abs_sub_update_le_coordOsc hh e (Function.update ω e u_max) u_min
        exact le_trans (le_abs_self _) h2
      have hdiff := abs_tiltExp_sub_le_osc_mul_tv su2Haar
        (hH₁.comp (continuous_update_right ω e)).aestronglyMeasurable
        (fun u => (hM₁ _).1) (fun u => (hM₁ _).2)
        (hH₂.comp (continuous_update_right ω e)).aestronglyMeasurable
        (fun u => (hM₂ _).1) (fun u => (hM₂ _).2)
        hhω.aestronglyMeasurable
        (fun u => hmin (Set.mem_univ u)) (fun u => hmax (Set.mem_univ u))
      have htv_nn : 0 ≤ boltzmannTV su2Haar (fun u => H₁ (Function.update ω e u))
          (fun u => H₂ (Function.update ω e u)) :=
        mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _)
      calc
        |heatBath H₁ e h ω - heatBath H₂ e h ω|
            ≤ (hω u_max - hω u_min) *
                boltzmannTV su2Haar (fun u => H₁ (Function.update ω e u))
                  (fun u => H₂ (Function.update ω e u)) := hdiff
        _ ≤ coordOsc h e * b e :=
              mul_le_mul hba (hb_tv e ω) htv_nn (coordOsc_nonneg hh e)
        _ = b e * coordOsc h e := mul_comm _ _
    calc
      |∫ ω, (heatBath H₁ e h ω * tiltDensity (productHaar E) H₂ ω -
            heatBath H₂ e h ω * tiltDensity (productHaar E) H₂ ω) ∂(productHaar E)|
          ≤ ∫ ω, |heatBath H₁ e h ω * tiltDensity (productHaar E) H₂ ω -
              heatBath H₂ e h ω * tiltDensity (productHaar E) H₂ ω| ∂(productHaar E) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ ω, (b e * coordOsc h e) * tiltDensity (productHaar E) H₂ ω ∂(productHaar E) := by
            refine integral_mono (hint1.sub hint2).abs (hp₂_int.const_mul _) fun ω => ?_
            rw [← sub_mul, abs_mul, abs_of_nonneg (hp₂_nn ω)]
            exact mul_le_mul_of_nonneg_right (hpt ω) (hp₂_nn ω)
      _ = b e * coordOsc h e := by rw [integral_const_mul, hp₂_one, mul_one]

/-- **Sharp Popoviciu Covariance Bound on Any Probability Space:**
    For any probability space `(X, ν)` and bounded measurable `F ∈ [aF, bF]`, `G ∈ [aG, bG]`,
    `|E[F * G] - E[F] * E[G]| ≤ (1 / 4) * (bF - aF) * (bG - aG)`. -/
theorem abs_cov_le_quarter_osc_mul_osc
    {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    {F G : X → ℝ} {aF bF aG bG : ℝ}
    (hF_int : Integrable F ν) (hG_int : Integrable G ν)
    (hFG_int : Integrable (fun x => F x * G x) ν)
    (hF2_int : Integrable (fun x => F x ^ 2) ν) (hG2_int : Integrable (fun x => G x ^ 2) ν)
    (hF_lo : ∀ x, aF ≤ F x) (hF_hi : ∀ x, F x ≤ bF)
    (hG_lo : ∀ x, aG ≤ G x) (hG_hi : ∀ x, G x ≤ bG) :
    |(∫ x, F x * G x ∂ν) - (∫ x, F x ∂ν) * (∫ x, G x ∂ν)| ≤
      (1 / 4 : ℝ) * (bF - aF) * (bG - aG) := by
  have hne : Nonempty X := Measure.nonempty_of_neZero ν
  obtain ⟨x₀⟩ := hne
  have hbF_ge : 0 ≤ bF - aF := by linarith [hF_lo x₀, hF_hi x₀]
  have hbG_ge : 0 ≤ bG - aG := by linarith [hG_lo x₀, hG_hi x₀]
  set mF : ℝ := ∫ x, F x ∂ν
  set mG : ℝ := ∫ x, G x ∂ν
  set cF : ℝ := (aF + bF) / 2
  set cG : ℝ := (aG + bG) / 2
  -- Centered variables X' = F - mF, Y' = G - mG.
  have h1_int : Integrable (fun _ : X => (1 : ℝ)) ν := integrable_const 1
  have hcov_eq : (∫ x, F x * G x ∂ν) - mF * mG = ∫ x, (F x - mF) * (G x - mG) ∂ν := by
    have h1 : Integrable (fun x => F x * G x - mG * F x) ν := hFG_int.sub (hF_int.const_mul mG)
    have h2 : Integrable (fun x => F x * G x - mG * F x - mF * G x) ν := h1.sub (hG_int.const_mul mF)
    have heq : (fun x => (F x - mF) * (G x - mG)) =
        fun x => (F x * G x - mG * F x - mF * G x) + mF * mG := by funext x; ring
    rw [heq, integral_add h2 (integrable_const _), integral_sub h1 (hG_int.const_mul mF),
      integral_sub hFG_int (hF_int.const_mul mG),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    ring
  -- Popoviciu variance bound: ∫ (F - mF)^2 ≤ ((bF - aF)/2)^2.
  have hvarF : ∫ x, (F x - mF) ^ 2 ∂ν ≤ ((bF - aF) / 2) ^ 2 := by
    have h1 : ∫ x, (F x - mF) ^ 2 ∂ν = (∫ x, (F x - cF) ^ 2 ∂ν) - (mF - cF) ^ 2 := by
      have hm1 : Integrable (fun x => F x ^ 2 - (2 * mF) * F x) ν := hF2_int.sub (hF_int.const_mul _)
      have hc1 : Integrable (fun x => F x ^ 2 - (2 * cF) * F x) ν := hF2_int.sub (hF_int.const_mul _)
      have heq1 : (fun x => (F x - mF) ^ 2) =
          fun x => (F x ^ 2 - (2 * mF) * F x) + mF ^ 2 := by funext x; ring
      have heq2 : (fun x => (F x - cF) ^ 2) =
          fun x => (F x ^ 2 - (2 * cF) * F x) + cF ^ 2 := by funext x; ring
      rw [heq1, heq2,
        integral_add hm1 (integrable_const _), integral_sub hF2_int (hF_int.const_mul _),
        integral_add hc1 (integrable_const _), integral_sub hF2_int (hF_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_const, integral_const,
        probReal_univ, one_smul, one_smul]
      ring
    have h2 : ∫ x, (F x - cF) ^ 2 ∂ν ≤ ((bF - aF) / 2) ^ 2 := by
      have hint : Integrable (fun x => (F x - cF) ^ 2) ν := by
        have heq : (fun x => (F x - cF) ^ 2) =
            fun x => F x ^ 2 - (2 * cF) * F x + cF ^ 2 := by funext x; ring
        rw [heq]; exact (hF2_int.sub (hF_int.const_mul _)).add (integrable_const _)
      have hmono := integral_mono hint (integrable_const (((bF - aF) / 2) ^ 2)) fun x => by
        have hlo : -((bF - aF) / 2) ≤ F x - cF := by dsimp [cF]; linarith [hF_lo x]
        have hhi : F x - cF ≤ (bF - aF) / 2 := by dsimp [cF]; linarith [hF_hi x]
        nlinarith
      rwa [integral_const, probReal_univ, one_smul] at hmono
    nlinarith [sq_nonneg (mF - cF)]
  have hvarG : ∫ x, (G x - mG) ^ 2 ∂ν ≤ ((bG - aG) / 2) ^ 2 := by
    have h1 : ∫ x, (G x - mG) ^ 2 ∂ν = (∫ x, (G x - cG) ^ 2 ∂ν) - (mG - cG) ^ 2 := by
      have hm1 : Integrable (fun x => G x ^ 2 - (2 * mG) * G x) ν := hG2_int.sub (hG_int.const_mul _)
      have hc1 : Integrable (fun x => G x ^ 2 - (2 * cG) * G x) ν := hG2_int.sub (hG_int.const_mul _)
      have heq1 : (fun x => (G x - mG) ^ 2) =
          fun x => (G x ^ 2 - (2 * mG) * G x) + mG ^ 2 := by funext x; ring
      have heq2 : (fun x => (G x - cG) ^ 2) =
          fun x => (G x ^ 2 - (2 * cG) * G x) + cG ^ 2 := by funext x; ring
      rw [heq1, heq2,
        integral_add hm1 (integrable_const _), integral_sub hG2_int (hG_int.const_mul _),
        integral_add hc1 (integrable_const _), integral_sub hG2_int (hG_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_const, integral_const,
        probReal_univ, one_smul, one_smul]
      ring
    have h2 : ∫ x, (G x - cG) ^ 2 ∂ν ≤ ((bG - aG) / 2) ^ 2 := by
      have hint : Integrable (fun x => (G x - cG) ^ 2) ν := by
        have heq : (fun x => (G x - cG) ^ 2) =
            fun x => G x ^ 2 - (2 * cG) * G x + cG ^ 2 := by funext x; ring
        rw [heq]; exact (hG2_int.sub (hG_int.const_mul _)).add (integrable_const _)
      have hmono := integral_mono hint (integrable_const (((bG - aG) / 2) ^ 2)) fun x => by
        have hlo : -((bG - aG) / 2) ≤ G x - cG := by dsimp [cG]; linarith [hG_lo x]
        have hhi : G x - cG ≤ (bG - aG) / 2 := by dsimp [cG]; linarith [hG_hi x]
        nlinarith
      rwa [integral_const, probReal_univ, one_smul] at hmono
    nlinarith [sq_nonneg (mG - cG)]
  -- Cauchy-Schwarz via discriminant: (∫ X' Y')^2 ≤ (∫ X'^2) * (∫ Y'^2).
  set A : ℝ := ∫ x, (F x - mF) ^ 2 ∂ν
  set B : ℝ := ∫ x, (F x - mF) * (G x - mG) ∂ν
  set D : ℝ := ∫ x, (G x - mG) ^ 2 ∂ν
  have hX2_int : Integrable (fun x => (F x - mF) ^ 2) ν := by
    have heq : (fun x => (F x - mF) ^ 2) =
        fun x => F x ^ 2 - (2 * mF) * F x + mF ^ 2 := by funext x; ring
    rw [heq]; exact (hF2_int.sub (hF_int.const_mul _)).add (integrable_const _)
  have hY2_int : Integrable (fun x => (G x - mG) ^ 2) ν := by
    have heq : (fun x => (G x - mG) ^ 2) =
        fun x => G x ^ 2 - (2 * mG) * G x + mG ^ 2 := by funext x; ring
    rw [heq]; exact (hG2_int.sub (hG_int.const_mul _)).add (integrable_const _)
  have hXY_int : Integrable (fun x => (F x - mF) * (G x - mG)) ν := by
    have heq : (fun x => (F x - mF) * (G x - mG)) =
        fun x => F x * G x - mG * F x - mF * G x + mF * mG := by funext x; ring
    rw [heq]; exact ((hFG_int.sub (hF_int.const_mul _)).sub (hG_int.const_mul _)).add (integrable_const _)
  have hquad : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * D := by
    intro t
    have hnn : 0 ≤ ∫ x, ((F x - mF) + t * (G x - mG)) ^ 2 ∂ν :=
      integral_nonneg fun x => sq_nonneg _
    have h12 : Integrable (fun x => (F x - mF) ^ 2 + (2 * t) * ((F x - mF) * (G x - mG))) ν :=
      hX2_int.add (hXY_int.const_mul (2 * t))
    have hexp : (fun x => ((F x - mF) + t * (G x - mG)) ^ 2) =
        fun x => ((F x - mF) ^ 2 + (2 * t) * ((F x - mF) * (G x - mG))) +
          (t ^ 2) * (G x - mG) ^ 2 := by funext x; ring
    rw [hexp, integral_add h12 (hY2_int.const_mul _),
      integral_add hX2_int (hXY_int.const_mul _), integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hCS : B ^ 2 ≤ A * D := by
    have hD_nn : 0 ≤ D := integral_nonneg fun _ => sq_nonneg _
    rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
    · have hB0 : B = 0 := by
        by_contra hneB
        have ht := hquad (-(A + 1) / (2 * B))
        rw [← hD0, mul_zero, add_zero] at ht
        have hc : 2 * (-(A + 1) / (2 * B)) * B = -(A + 1) := by field_simp [hneB]
        linarith
      rw [hB0, ← hD0]; norm_num
    · have ht := hquad (-B / D)
      have hsimp : A + 2 * (-B / D) * B + (-B / D) ^ 2 * D = (A * D - B ^ 2) / D := by
        field_simp [ne_of_gt hD_pos]; ring
      rw [hsimp] at ht
      have hmul := mul_nonneg ht (le_of_lt hD_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt hD_pos)] at hmul
      linarith
  have hA_nn : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hD_nn : 0 ≤ D := integral_nonneg fun _ => sq_nonneg _
  have hB2_le : B ^ 2 ≤ ((1 / 4 : ℝ) * (bF - aF) * (bG - aG)) ^ 2 := by
    calc
      B ^ 2 ≤ A * D := hCS
      _ ≤ ((bF - aF) / 2) ^ 2 * ((bG - aG) / 2) ^ 2 :=
            mul_le_mul hvarF hvarG hD_nn (sq_nonneg _)
      _ = ((1 / 4 : ℝ) * (bF - aF) * (bG - aG)) ^ 2 := by ring
  rw [hcov_eq]
  have hR_nn : 0 ≤ (1 / 4 : ℝ) * (bF - aF) * (bG - aG) := by positivity
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- **Uniform-in-Volume Strong-Coupling Dobrushin Covariance Inequality:**
    Under the Dobrushin condition `∑_j C_{i, j} ≤ ρ < 1` for the actual single-link heat-bath
    specification of `H` on `E → SU2Mat` (with **ZERO `hClust`, `hrec`, `hvar`, or `henergy`
    assumptions!**), every pair of continuous observables `f, g` satisfies:
    `|fvGibbsCov H f g| ≤ (1 / 4) * ∑ i, ∑ j, coordOsc f i * resolvent C i j * coordOsc g j`. -/
theorem dobrushin_covariance_ineq [Nonempty E]
    {H : (E → SU2Mat) → ℝ} (hH : Continuous H)
    {C : Matrix E E ℝ} {ρ : ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hCdiag : ∀ i, C i i = 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hrow : ∀ i, ∑ j, C i j ≤ ρ)
    (hDob : ∀ e e' ω ω', (∀ x, x ≠ e' → ω x = ω' x) → heatBathTV H e ω ω' ≤ C e e')
    {f g : (E → SU2Mat) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    |fvGibbsCov H f g| ≤
      (1 / 4 : ℝ) * ∑ i : E, ∑ j : E, coordOsc f i * resolvent C i j * coordOsc g j := by
  obtain ⟨mH, MH, hHM⟩ := continuous_exists_bounds hH
  set b : E → ℝ := fun j => (1 / 4 : ℝ) * coordOsc g j
  have hb_nn : ∀ j, 0 ≤ b j := fun j => mul_nonneg (by norm_num) (coordOsc_nonneg hg j)
  set u : E → ℝ := (resolvent C).mulVec b
  have hu_nn : ∀ i, 0 ≤ u i := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (resolvent_nonneg hC i j) (hb_nn j)
  -- Helper: single-step covariance change |Cov_H(h, g) - Cov_H(γ_e h, g)| ≤ (1/4) * δ_e(g) * δ_e(h).
  have hcov_step : ∀ (e : E) (h : (E → SU2Mat) → ℝ), Continuous h →
      |fvGibbsCov H h g - fvGibbsCov H (heatBath H e h) g| ≤ b e * coordOsc h e := by
    intro e h hh
    unfold fvGibbsCov
    rw [fvGibbsExp_heatBath hH hh e]
    have hdiff : (fvGibbsExp H (fun ω => h ω * g ω) - fvGibbsExp H h * fvGibbsExp H g) -
        (fvGibbsExp H (fun ω => heatBath H e h ω * g ω) - fvGibbsExp H h * fvGibbsExp H g) =
        fvGibbsExp H (fun ω => h ω * g ω) - fvGibbsExp H (fun ω => heatBath H e h ω * g ω) := by
      ring
    rw [hdiff]
    -- Apply Gibbs invariance to both terms: E_H[h * g] = E_H[γ_e(h * g)] and
    -- E_H[(γ_e h) * g] = E_H[γ_e((γ_e h) * g)] = E_H[(γ_e h) * (γ_e g)].
    have hinv1 := fvGibbsExp_heatBath hH (f := fun ω => h ω * g ω) (hh.mul hg) e
    have hinv2 := fvGibbsExp_heatBath hH (f := fun ω => heatBath H e h ω * g ω)
      ((continuous_heatBath hH hh e).mul hg) e
    rw [← hinv1, ← hinv2]
    have hmul_ind : heatBath H e (fun ω => heatBath H e h ω * g ω) =
        fun ω => heatBath H e h ω * heatBath H e g ω := by
      funext ω
      exact heatBath_mul_indep e (fun ω' u => heatBath_update_self H h e ω' u) ω
    rw [hmul_ind]
    have hp_int := integrable_tiltDensity (productHaar E) hH.aestronglyMeasurable
      (fun ω => (hHM ω).1) (fun ω => (hHM ω).2)
    have hp_nn := tiltDensity_nonneg (productHaar E) hH.aestronglyMeasurable
      (fun ω => (hHM ω).1) (fun ω => (hHM ω).2)
    have hp_one := integral_tiltDensity_eq_one (productHaar E) hH.aestronglyMeasurable
      (fun ω => (hHM ω).1) (fun ω => (hHM ω).2)
    have hint1 : Integrable (fun ω => heatBath H e (fun ω' => h ω' * g ω') ω *
        tiltDensity (productHaar E) H ω) (productHaar E) :=
      ((continuous_heatBath hH (hh.mul hg) e).mul
        ((Real.continuous_exp.comp hH).div_const _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun ω => (heatBath H e h ω * heatBath H e g ω) *
        tiltDensity (productHaar E) H ω) (productHaar E) :=
      (((continuous_heatBath hH hh e).mul (continuous_heatBath hH hg e)).mul
        ((Real.continuous_exp.comp hH).div_const _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    unfold fvGibbsExp tiltExp
    rw [← integral_sub hint1 hint2]
    -- Pointwise Popoviciu bound on the conditional measure γ_e(ω) on SU2Mat!
    have hpt : ∀ ω, |heatBath H e (fun ω' => h ω' * g ω') ω -
        heatBath H e h ω * heatBath H e g ω| ≤ b e * coordOsc h e := by
      intro ω
      set hω : SU2Mat → ℝ := fun u => h (Function.update ω e u)
      set gω : SU2Mat → ℝ := fun u => g (Function.update ω e u)
      set Hω : SU2Mat → ℝ := fun u => H (Function.update ω e u)
      have hhω : Continuous hω := hh.comp (continuous_update_right ω e)
      have hgω : Continuous gω := hg.comp (continuous_update_right ω e)
      have hHω : Continuous Hω := hH.comp (continuous_update_right ω e)
      set ν : Measure SU2Mat := su2Haar.withDensity
        (fun u => ENNReal.ofReal (tiltDensity su2Haar Hω u))
      have hν_prob : IsProbabilityMeasure ν := by
        have hp_int' := integrable_tiltDensity su2Haar hHω.aestronglyMeasurable
          (fun u => (hHM _).1) (fun u => (hHM _).2)
        have hp_nn' := tiltDensity_nonneg su2Haar hHω.aestronglyMeasurable
          (fun u => (hHM _).1) (fun u => (hHM _).2)
        have hp_one' := integral_tiltDensity_eq_one su2Haar hHω.aestronglyMeasurable
          (fun u => (hHM _).1) (fun u => (hHM _).2)
        constructor
        dsimp [ν]
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
          ← ofReal_integral_eq_lintegral_ofReal hp_int' (Eventually.of_forall hp_nn'),
          hp_one', ENNReal.ofReal_one]
      have hdens_meas : Measurable (fun u => ENNReal.ofReal (tiltDensity su2Haar Hω u)) :=
        ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp hHω).div_const _).measurable
      have hint_ν : ∀ φ : SU2Mat → ℝ, Continuous φ →
          ∫ u, φ u ∂ν = tiltExp su2Haar Hω φ := by
        intro φ hφ
        dsimp [ν, tiltExp]
        rw [integral_withDensity_eq_integral_toReal_smul hdens_meas
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (tiltDensity_nonneg su2Haar hHω.aestronglyMeasurable
          (fun u => (hHM _).1) (fun u => (hHM _).2) u), smul_eq_mul, mul_comm]
      obtain ⟨uh_min, _, hmin_h⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hhω.continuousOn
      obtain ⟨uh_max, _, hmax_h⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hhω.continuousOn
      obtain ⟨ug_min, _, hmin_g⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hgω.continuousOn
      obtain ⟨ug_max, _, hmax_g⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hgω.continuousOn
      have hosc_h : hω uh_max - hω uh_min ≤ coordOsc h e := by
        have h2 : |hω uh_max - hω uh_min| ≤ coordOsc h e := by
          dsimp [hω]
          have heq : Function.update ω e uh_min = Function.update (Function.update ω e uh_max) e uh_min := by
            rw [Function.update_idem]
          rw [heq]; exact abs_sub_update_le_coordOsc hh e _ uh_min
        exact le_trans (le_abs_self _) h2
      have hosc_g : gω ug_max - gω ug_min ≤ coordOsc g e := by
        have h2 : |gω ug_max - gω ug_min| ≤ coordOsc g e := by
          dsimp [gω]
          have heq : Function.update ω e ug_min = Function.update (Function.update ω e ug_max) e ug_min := by
            rw [Function.update_idem]
          rw [heq]; exact abs_sub_update_le_coordOsc hg e _ ug_min
        exact le_trans (le_abs_self _) h2
      have hpop := abs_cov_le_quarter_osc_mul_osc ν
        (hhω.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hgω.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hhω.mul hgω).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hhω.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hgω.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun u => hmin_h (Set.mem_univ u)) (fun u => hmax_h (Set.mem_univ u))
        (fun u => hmin_g (Set.mem_univ u)) (fun u => hmax_g (Set.mem_univ u))
      rw [hint_ν (fun u => hω u * gω u) (hhω.mul hgω), hint_ν hω hhω, hint_ν gω hgω] at hpop
      have hdh_nn : 0 ≤ hω uh_max - hω uh_min := sub_nonneg.mpr (hmin_h (Set.mem_univ uh_max))
      have hdg_nn : 0 ≤ gω ug_max - gω ug_min := sub_nonneg.mpr (hmin_g (Set.mem_univ ug_max))
      calc
        |heatBath H e (fun ω' => h ω' * g ω') ω - heatBath H e h ω * heatBath H e g ω|
            ≤ (1 / 4 : ℝ) * (hω uh_max - hω uh_min) * (gω ug_max - gω ug_min) := hpop
        _ ≤ (1 / 4 : ℝ) * coordOsc h e * coordOsc g e := by
              nlinarith [coordOsc_nonneg hh e, coordOsc_nonneg hg e]
        _ = b e * coordOsc h e := by dsimp [b]; ring
    calc
      |∫ ω, (heatBath H e (fun ω' => h ω' * g ω') ω * tiltDensity (productHaar E) H ω -
            heatBath H e h ω * heatBath H e g ω * tiltDensity (productHaar E) H ω) ∂(productHaar E)|
          ≤ ∫ ω, |heatBath H e (fun ω' => h ω' * g ω') ω * tiltDensity (productHaar E) H ω -
              heatBath H e h ω * heatBath H e g ω * tiltDensity (productHaar E) H ω| ∂(productHaar E) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ ω, (b e * coordOsc h e) * tiltDensity (productHaar E) H ω ∂(productHaar E) := by
            refine integral_mono (hint1.sub hint2).abs (hp_int.const_mul _) fun ω => ?_
            rw [← sub_mul, abs_mul, abs_of_nonneg (hp_nn ω)]
            exact mul_le_mul_of_nonneg_right (hpt ω) (hp_nn ω)
      _ = b e * coordOsc h e := by rw [integral_const_mul, hp_one, mul_one]
  -- Residual covariance bound |Cov_H(f_M, g)| ≤ (1/4) * (∑ δ_i(f_M)) * (∑ δ_j(g)).
  have hcov_rem : ∀ M : ℕ, |fvGibbsCov H (greedySeq H f M) g| ≤
      (1 / 4 : ℝ) * (∑ i : E, coordOsc (greedySeq H f M) i) * (∑ j : E, coordOsc g j) := by
    intro M
    set fM := greedySeq H f M
    have hfM := continuous_greedySeq hH hf M
    have hprob := isProbabilityMeasure_fvGibbsMeasure hH
    have hdens_meas : Measurable (fun ω => ENNReal.ofReal (tiltDensity (productHaar E) H ω)) :=
      ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp hH).div_const _).measurable
    have hint_μ : ∀ φ : (E → SU2Mat) → ℝ, Continuous φ →
        ∫ ω, φ ω ∂(fvGibbsMeasure H) = fvGibbsExp H φ := by
      intro φ hφ
      unfold fvGibbsMeasure fvGibbsExp tiltExp
      rw [integral_withDensity_eq_integral_toReal_smul hdens_meas
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (tiltDensity_nonneg (productHaar E) hH.aestronglyMeasurable
        (fun ω => (hHM ω).1) (fun ω => (hHM ω).2) ω), smul_eq_mul, mul_comm]
    obtain ⟨ωf_min, _, hmin_f⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hfM.continuousOn
    obtain ⟨ωf_max, _, hmax_f⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hfM.continuousOn
    obtain ⟨ωg_min, _, hmin_g⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg.continuousOn
    obtain ⟨ωg_max, _, hmax_g⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.continuousOn
    have hpop := abs_cov_le_quarter_osc_mul_osc (fvGibbsMeasure H)
      (hfM.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hfM.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hfM.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hg.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun ω => hmin_f (Set.mem_univ ω)) (fun ω => hmax_f (Set.mem_univ ω))
      (fun ω => hmin_g (Set.mem_univ ω)) (fun ω => hmax_g (Set.mem_univ ω))
    rw [hint_μ (fun ω => fM ω * g ω) (hfM.mul hg), hint_μ fM hfM, hint_μ g hg] at hpop
    have hof : fM ωf_max - fM ωf_min ≤ ∑ i : E, coordOsc fM i :=
      le_trans (le_abs_self _) (abs_sub_le_sum_coordOsc hfM ωf_max ωf_min)
    have hog : g ωg_max - g ωg_min ≤ ∑ j : E, coordOsc g j :=
      le_trans (le_abs_self _) (abs_sub_le_sum_coordOsc hg ωg_max ωg_min)
    have hof_nn : 0 ≤ fM ωf_max - fM ωf_min := sub_nonneg.mpr (hmin_f (Set.mem_univ ωf_max))
    have hog_nn : 0 ≤ g ωg_max - g ωg_min := sub_nonneg.mpr (hmin_g (Set.mem_univ ωg_max))
    have hsg_nn : 0 ≤ ∑ j : E, coordOsc g j := Finset.sum_nonneg fun j _ => coordOsc_nonneg hg j
    have hsf_nn : 0 ≤ ∑ i : E, coordOsc fM i := Finset.sum_nonneg fun i _ => coordOsc_nonneg hfM i
    unfold fvGibbsCov
    nlinarith
  -- Telescope Cov_H(f, g) along greedySeq H f M and take M → ∞.
  have htele : ∀ M : ℕ, |fvGibbsCov H f g| ≤
      (1 / 4 : ℝ) * (∑ i : E, coordOsc (greedySeq H f M) i) * (∑ j : E, coordOsc g j) +
        ∑ i : E, coordOsc f i * u i := by
    intro M
    have hsplit : fvGibbsCov H f g = fvGibbsCov H (greedySeq H f M) g +
        ∑ k ∈ Finset.range M,
          (fvGibbsCov H (greedySeq H f k) g - fvGibbsCov H (greedySeq H f (k + 1)) g) := by
      have hsub := Finset.sum_range_sub' (fun k => fvGibbsCov H (greedySeq H f k) g) M
      dsimp [greedySeq] at hsub ⊢
      linarith
    rw [hsplit]
    have h2 : |∑ k ∈ Finset.range M,
        (fvGibbsCov H (greedySeq H f k) g - fvGibbsCov H (greedySeq H f (k + 1)) g)| ≤
        ∑ i : E, coordOsc f i * u i := by
      calc
        |∑ k ∈ Finset.range M,
            (fvGibbsCov H (greedySeq H f k) g - fvGibbsCov H (greedySeq H f (k + 1)) g)|
            ≤ ∑ k ∈ Finset.range M,
                |fvGibbsCov H (greedySeq H f k) g - fvGibbsCov H (greedySeq H f (k + 1)) g| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range M,
              b (greedyLink (greedySeq H f k)) *
                coordOsc (greedySeq H f k) (greedyLink (greedySeq H f k)) :=
              Finset.sum_le_sum fun k _ => hcov_step _ _ (continuous_greedySeq hH hf k)
        _ ≤ ∑ k ∈ Finset.range M,
              ((∑ i : E, coordOsc (greedySeq H f k) i * u i) -
                (∑ i : E, coordOsc (greedySeq H f (k + 1)) i * u i)) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hdesc := weighted_osc_heatBath_descent hH (continuous_greedySeq hH hf k)
                hC hCdiag hρ0 hρ1 hrow hDob hb_nn (greedyLink (greedySeq H f k))
              dsimp only [greedySeq] at hdesc ⊢
              linarith
        _ = (∑ i : E, coordOsc f i * u i) -
              (∑ i : E, coordOsc (greedySeq H f M) i * u i) := by
              have hsub := Finset.sum_range_sub'
                (fun k => ∑ i : E, coordOsc (greedySeq H f k) i * u i) M
              simpa [greedySeq] using hsub
        _ ≤ ∑ i : E, coordOsc f i * u i := by
              have hnn : 0 ≤ ∑ i : E, coordOsc (greedySeq H f M) i * u i :=
                Finset.sum_nonneg fun i _ =>
                  mul_nonneg (coordOsc_nonneg (continuous_greedySeq hH hf M) i) (hu_nn i)
              linarith
    exact le_trans (abs_add_le _ _) (add_le_add (hcov_rem M) h2)
  obtain ⟨hq_nn, hq_lt, hdecay⟩ :=
    greedySeq_total_osc_decay hH hf hC hCdiag hρ0 hρ1 hrow hDob
  set w := (resolvent C).mulVec (fun _ => 1)
  set Kf : ℝ := ∑ i : E, coordOsc f i * w i
  set Kg : ℝ := (1 / 4 : ℝ) * ∑ j : E, coordOsc g j
  set q : ℝ := 1 - (1 - ρ) / (Fintype.card E : ℝ)
  have hKg_nn : 0 ≤ Kg := mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => coordOsc_nonneg hg j)
  have htend : Tendsto (fun M : ℕ => q ^ M * (Kf * Kg) + ∑ i : E, coordOsc f i * u i)
      atTop (𝓝 (0 * (Kf * Kg) + ∑ i : E, coordOsc f i * u i)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const (Kf * Kg)).add tendsto_const_nhds
  rw [zero_mul, zero_add] at htend
  have hle : ∀ M : ℕ, |fvGibbsCov H f g| ≤ q ^ M * (Kf * Kg) + ∑ i : E, coordOsc f i * u i := by
    intro M
    have h1 := htele M
    have h2 := hdecay M
    have h3 : (1 / 4 : ℝ) * (∑ i : E, coordOsc (greedySeq H f M) i) * (∑ j : E, coordOsc g j) =
        (∑ i : E, coordOsc (greedySeq H f M) i) * Kg := by dsimp [Kg]; ring
    rw [h3] at h1
    have h4 : (∑ i : E, coordOsc (greedySeq H f M) i) * Kg ≤ q ^ M * Kf * Kg :=
      mul_le_mul_of_nonneg_right h2 hKg_nn
    linarith
  have hfinal := ge_of_tendsto htend (Eventually.of_forall hle)
  have hrhs : ∑ i : E, coordOsc f i * u i =
      (1 / 4 : ℝ) * ∑ i : E, ∑ j : E, coordOsc f i * resolvent C i j * coordOsc g j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [u, Matrix.mulVec, dotProduct, b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- **Uniform-in-Volume 4D Periodic Torus Exponential Covariance Decay (`L ≥ 3`,
    `0 ≤ β < Real.artanh (1/18)`):**
    Specializes `dobrushin_covariance_ineq` + `resolvent_tail_row_sum_le` directly to the
    canonical 4D `SU(2)` Wilson measure on `(Fin L)^4`:
    for any continuous observables `f, g` supported on `A, B ⊆ TorusLink L` at graph distance
    `≥ d` (with respect to any metric `dist` where plaquette-sharing links have `dist ≤ 1`),
    and `∀ j ∈ B, coordOsc g j ≤ M_g`,
    `|fvGibbsCov (torusWilsonAction β L) f g| ≤ (1 / 4) * (∑ i ∈ A, coordOsc f i) * M_g * (18 * tanh β)^d / (1 - 18 * tanh β)`.
    Completely uniform in `L ≥ 3`, with ZERO assumed `hClust`, `hrec`, `hvar`, or `henergy`! -/
theorem torus_wilson_uniform_exp_decay_cov
    {β : ℝ} (hβ0 : 0 ≤ β) (hβlt : β < su2SharpDobrushinThreshold)
    {L : ℕ} (hL : 3 ≤ L) [NeZero L]
    (dist : TorusLink L → TorusLink L → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (hdist_nbr : ∀ i j, TorusLinkNeighbor i j → dist i j ≤ 1)
    {f g : (TorusLink L → SU2Mat) → ℝ} (hf : Continuous f) (hg : Continuous g)
    {A B : Finset (TorusLink L)} {d : ℕ} {M_g : ℝ} (hMg : 0 ≤ M_g)
    (hsupp_f : ∀ i, i ∉ A → coordOsc f i = 0)
    (hsupp_g : ∀ j, j ∉ B → coordOsc g j = 0)
    (hMg_le : ∀ j ∈ B, coordOsc g j ≤ M_g)
    (hsep : ∀ i ∈ A, ∀ j ∈ B, d ≤ dist i j) :
    |fvGibbsCov (torusWilsonAction β L) f g| ≤
      (1 / 4 : ℝ) * (∑ i ∈ A, coordOsc f i) * M_g *
        ((18 * Real.tanh β) ^ d / (1 - 18 * Real.tanh β)) := by
  haveI : Nonempty (TorusLink L) := ⟨⟨fun _ => 0, 0⟩⟩
  set C := torusDobrushinMatrix β L
  set ρ := 18 * Real.tanh β
  obtain ⟨hρ0, hρ1⟩ := su2_sharp_dobrushin_contraction hβ0 hβlt
  have hC_nn := torusDobrushinMatrix_nonneg hβ0 L
  have hC_diag : ∀ i, C i i = 0 := fun i => by
    dsimp [C, torusDobrushinMatrix]; rw [if_neg (fun h => h.1 rfl)]
  have hrow : ∀ i, ∑ j, C i j ≤ ρ := fun i => le_of_eq (torusDobrushinMatrix_row_sum L hL i)
  have hrange : ∀ i j, 1 < dist i j → C i j = 0 := fun i j hgt => by
    dsimp [C, torusDobrushinMatrix]
    rw [if_neg (fun hnbr => absurd (hdist_nbr i j hnbr) (not_le.mpr hgt))]
  have hcov := dobrushin_covariance_ineq (continuous_torusWilsonAction β L)
    hC_nn hC_diag hρ0 hρ1 hrow
    (fun e e' ω ω' hagree => torus_heatBath_dobrushin_comparison hβ0 hL e e' ω ω' hagree)
    hf hg
  -- Restrict outer sum to A and inner sum to B.
  have hsum_le : ∑ i : TorusLink L, ∑ j : TorusLink L,
      coordOsc f i * resolvent C i j * coordOsc g j ≤
      (∑ i ∈ A, coordOsc f i) * M_g * (ρ ^ d / (1 - ρ)) := by
    have hA : ∑ i : TorusLink L, ∑ j : TorusLink L,
        coordOsc f i * resolvent C i j * coordOsc g j =
        ∑ i ∈ A, coordOsc f i * ∑ j ∈ B, resolvent C i j * coordOsc g j := by
      have houter : ∀ i : TorusLink L,
          (∑ j : TorusLink L, coordOsc f i * resolvent C i j * coordOsc g j) =
          coordOsc f i * ∑ j ∈ B, resolvent C i j * coordOsc g j := by
        intro i
        rw [Finset.mul_sum]
        simp_rw [mul_assoc]
        symm
        refine Finset.sum_subset (Finset.subset_univ B) fun j _ hjB => ?_
        rw [hsupp_g j hjB, mul_zero, mul_zero]
      simp_rw [houter]
      symm
      refine Finset.sum_subset (Finset.subset_univ A) fun i _ hiA => ?_
      rw [hsupp_f i hiA, zero_mul]
    rw [hA, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hiA => ?_
    have hinner : ∑ j ∈ B, resolvent C i j * coordOsc g j ≤ M_g * (ρ ^ d / (1 - ρ)) := by
      calc
        ∑ j ∈ B, resolvent C i j * coordOsc g j
            ≤ ∑ j ∈ B, resolvent C i j * M_g :=
              Finset.sum_le_sum fun j hjB =>
                mul_le_mul_of_nonneg_left (hMg_le j hjB) (resolvent_nonneg hC_nn i j)
        _ = (∑ j ∈ B, resolvent C i j) * M_g := (Finset.sum_mul ..).symm
        _ ≤ (∑ j ∈ Finset.univ.filter (fun j : TorusLink L => d ≤ dist i j), resolvent C i j) * M_g := by
              refine mul_le_mul_of_nonneg_right ?_ hMg
              refine Finset.sum_le_sum_of_subset_of_nonneg
                (fun j hjB => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsep i hiA j hjB⟩)
                (fun j _ _ => resolvent_nonneg hC_nn i j)
        _ ≤ (ρ ^ d / (1 - ρ)) * M_g :=
              mul_le_mul_of_nonneg_right
                (resolvent_tail_row_sum_le dist hdist_self hdist_tri hC_nn hρ0 hρ1 hrow hrange i d)
                hMg
        _ = M_g * (ρ ^ d / (1 - ρ)) := mul_comm _ _
    have hmul : coordOsc f i * ∑ j ∈ B, resolvent C i j * coordOsc g j ≤
        coordOsc f i * (M_g * (ρ ^ d / (1 - ρ))) :=
      mul_le_mul_of_nonneg_left hinner (coordOsc_nonneg hf i)
    linarith
  linarith

end DobrushinCovariance

-- ============================================================================
-- Section 6: Thermodynamic Limit & DLR Uniqueness as Λ → ℤ⁴
-- ============================================================================

section ThermodynamicLimitDLR

/-- Plaquette holonomy on `ℤ⁴` (`Link4D` / `Plaquette4D` from `SU2WilsonPhysicalMixingAndGap`). -/
def plaqHolonomy4D (ω : Link4D → SU2Mat) (p : Plaquette4D) : SU2Mat :=
  ω (plaquetteLinks p 0) * ω (plaquetteLinks p 1) *
    (ω (plaquetteLinks p 2))⁻¹ * (ω (plaquetteLinks p 3))⁻¹

/-- Explicit 6-element finset of all plaquettes on `ℤ⁴` containing link `e : Link4D`. -/
def linkIncidentPlaqs4D (e : Link4D) : Finset Plaquette4D :=
  (Finset.univ : Finset (Fin 3 × Bool)).image fun ⟨idx, isBack⟩ =>
    let ν := orthoDir e.dir idx
    let hne : e.dir ≠ ν := (orthoDir_ne e.dir idx).symm
    let base := if isBack then step4D e.site ν (-1) else e.site
    if h : e.dir < ν then ⟨base, e.dir, ν, h⟩
    else ⟨base, ν, e.dir, lt_of_le_of_ne (not_lt.mp h) hne.symm⟩

lemma mem_linkIncidentPlaqs4D_iff (e : Link4D) (p : Plaquette4D) :
    p ∈ linkIncidentPlaqs4D e ↔ LinkInPlaquette e p := by
  constructor
  · intro hp
    rcases Finset.mem_image.mp hp with ⟨⟨idx, isBack⟩, _, rfl⟩
    dsimp only
    cases isBack
    · simp only [Bool.false_eq_true, ite_false]
      split_ifs with h
      · exact ⟨0, rfl⟩
      · exact ⟨3, rfl⟩
    · simp only [ite_true]
      have hstep : step4D (step4D e.site (orthoDir e.dir idx) (-1)) (orthoDir e.dir idx) 1 = e.site := by
        funext ρ; by_cases hρ : ρ = orthoDir e.dir idx
        · subst hρ; simp [step4D]
        · simp [step4D, hρ]
      split_ifs with h
      · exact ⟨2, by simp [plaquetteLinks, hstep]⟩
      · exact ⟨1, by simp [plaquetteLinks, hstep]⟩
  · rintro ⟨k, hk⟩
    have hne : p.dir1 ≠ p.dir2 := ne_of_lt p.lt_dir
    have hback : ∀ (x : Site4D) (μ : Fin 4), step4D (step4D x μ 1) μ (-1) = x := by
      intro x μ; funext ρ; by_cases hρ : ρ = μ
      · subst hρ; simp [step4D]
      · simp [step4D, hρ]
    fin_cases k <;> simp only [plaquetteLinks] at hk <;> subst hk
    · obtain ⟨idx, hidx⟩ := orthoDir_surjective p.dir1 p.dir2 hne.symm
      refine Finset.mem_image.mpr ⟨(idx, false), Finset.mem_univ _, ?_⟩
      simp [hidx, p.lt_dir]
    · obtain ⟨idx, hidx⟩ := orthoDir_surjective p.dir2 p.dir1 hne
      refine Finset.mem_image.mpr ⟨(idx, true), Finset.mem_univ _, ?_⟩
      simp [hidx, not_lt.mpr (le_of_lt p.lt_dir), hback]
    · obtain ⟨idx, hidx⟩ := orthoDir_surjective p.dir1 p.dir2 hne.symm
      refine Finset.mem_image.mpr ⟨(idx, true), Finset.mem_univ _, ?_⟩
      simp [hidx, p.lt_dir, hback]
    · obtain ⟨idx, hidx⟩ := orthoDir_surjective p.dir2 p.dir1 hne
      refine Finset.mem_image.mpr ⟨(idx, false), Finset.mem_univ _, ?_⟩
      simp [hidx, not_lt.mpr (le_of_lt p.lt_dir)]

/-- Two links on `ℤ⁴` are neighbors iff `e ≠ e'` and they share a plaquette. -/
def Link4DNeighbor (e e' : Link4D) : Prop :=
  e ≠ e' ∧ ∃ p ∈ linkIncidentPlaqs4D e, LinkInPlaquette e' p

instance decidableLinkInPlaquette (e : Link4D) (p : Plaquette4D) :
    Decidable (LinkInPlaquette e p) := by
  unfold LinkInPlaquette; infer_instance

instance decidableLink4DNeighbor (e e' : Link4D) : Decidable (Link4DNeighbor e e') := by
  unfold Link4DNeighbor; infer_instance

/-- Every link `e : Link4D` has at most 18 neighbors on `ℤ⁴`. -/
def linkNeighbors4D (e : Link4D) : Finset Link4D :=
  ((linkIncidentPlaqs4D e).biUnion fun p =>
    (Finset.univ : Finset (Fin 4)).image (plaquetteLinks p)).erase e

lemma mem_linkNeighbors4D_iff (e e' : Link4D) :
    e' ∈ linkNeighbors4D e ↔ Link4DNeighbor e e' := by
  simp only [linkNeighbors4D, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_univ, true_and, Link4DNeighbor, LinkInPlaquette, ne_comm]

lemma card_linkNeighbors4D_le_18 (e : Link4D) : (linkNeighbors4D e).card ≤ 18 := by
  have hsub : linkNeighbors4D e ⊆
      (linkIncidentPlaqs4D e).biUnion fun p =>
        ((Finset.univ : Finset (Fin 4)).image (plaquetteLinks p)).erase e := by
    intro x hx
    rw [linkNeighbors4D, Finset.mem_erase, Finset.mem_biUnion] at hx
    rcases hx with ⟨hne, p, hp, hx'⟩
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_erase.mpr ⟨hne, hx'⟩⟩
  calc
    (linkNeighbors4D e).card
        ≤ ((linkIncidentPlaqs4D e).biUnion fun p =>
            ((Finset.univ : Finset (Fin 4)).image (plaquetteLinks p)).erase e).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ p ∈ linkIncidentPlaqs4D e,
          (((Finset.univ : Finset (Fin 4)).image (plaquetteLinks p)).erase e).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ linkIncidentPlaqs4D e, 3 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have he_in : e ∈ (Finset.univ : Finset (Fin 4)).image (plaquetteLinks p) := by
            obtain ⟨k, hk⟩ := (mem_linkIncidentPlaqs4D_iff e p).mp hp
            exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
          rw [Finset.card_erase_of_mem he_in]
          have h4 : ((Finset.univ : Finset (Fin 4)).image (plaquetteLinks p)).card ≤ 4 :=
            le_trans Finset.card_image_le (by decide)
          omega
    _ = (linkIncidentPlaqs4D e).card * 3 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 6 * 3 := by
          have h6 : (linkIncidentPlaqs4D e).card ≤ 6 :=
            le_trans Finset.card_image_le (by decide)
          omega
    _ = 18 := by norm_num

/-- All plaquettes on `ℤ⁴` incident to at least one link in a finite box `Λ : Finset Link4D`. -/
def boxPlaqs (Λ : Finset Link4D) : Finset Plaquette4D :=
  Λ.biUnion linkIncidentPlaqs4D

/-- Extend a finite-volume configuration `ω : Λ → SU2Mat` by boundary condition `η : Link4D → SU2Mat`. -/
def extendBox (Λ : Finset Link4D) (η : Link4D → SU2Mat) (ω : Λ → SU2Mat) (e : Link4D) : SU2Mat :=
  if h : e ∈ Λ then ω ⟨e, h⟩ else η e

/-- Finite-volume 4D `SU(2)` Wilson action on `Λ : Finset Link4D` with boundary condition `η`. -/
noncomputable def boxWilsonAction (β : ℝ) (Λ : Finset Link4D) (η : Link4D → SU2Mat)
    (ω : Λ → SU2Mat) : ℝ :=
  β * ∑ p ∈ boxPlaqs Λ, halfReTr (plaqHolonomy4D (extendBox Λ η ω) p)

lemma continuous_extendBox_apply (Λ : Finset Link4D) (η : Link4D → SU2Mat) (e : Link4D) :
    Continuous (fun ω : Λ → SU2Mat => extendBox Λ η ω e) := by
  unfold extendBox
  split_ifs with h
  · exact continuous_apply (⟨e, h⟩ : Λ)
  · exact continuous_const

lemma continuous_boxWilsonAction (β : ℝ) (Λ : Finset Link4D) (η : Link4D → SU2Mat) :
    Continuous (boxWilsonAction β Λ η) := by
  unfold boxWilsonAction
  refine continuous_const.mul (continuous_finsetSum _ fun p _ => continuous_halfReTr.comp ?_)
  unfold plaqHolonomy4D
  exact (((continuous_extendBox_apply Λ η _).mul (continuous_extendBox_apply Λ η _)).mul
    (continuous_inv.comp (continuous_extendBox_apply Λ η _))).mul
    (continuous_inv.comp (continuous_extendBox_apply Λ η _))

/-- Finite-volume 4D `SU(2)` Wilson expectation on `Λ` with boundary condition `η`,
    evaluated on a global observable `f : (Link4D → SU2Mat) → ℝ`. -/
noncomputable def boxWilsonExp (β : ℝ) (Λ : Finset Link4D) (η : Link4D → SU2Mat)
    (f : (Link4D → SU2Mat) → ℝ) : ℝ :=
  fvGibbsExp (boxWilsonAction β Λ η) (fun ω : Λ → SU2Mat => f (extendBox Λ η ω))

/-- A global observable `f : (Link4D → SU2Mat) → ℝ` is local with support `Λ₀ : Finset Link4D`
    if it depends only on links in `Λ₀` and is continuous in those coordinates. -/
structure LocalObs4D where
  supp : Finset Link4D
  toFun : (Link4D → SU2Mat) → ℝ
  depends_only : ∀ ω ω' : Link4D → SU2Mat, (∀ e ∈ supp, ω e = ω' e) → toFun ω = toFun ω'
  continuous_restrict : ∀ η : Link4D → SU2Mat, Continuous (fun ω : supp → SU2Mat => toFun (extendBox supp η ω))

lemma LocalObs4D.continuous_on_box (f : LocalObs4D) {Λ : Finset Link4D} (hsub : f.supp ⊆ Λ)
    (η : Link4D → SU2Mat) :
    Continuous (fun ω : Λ → SU2Mat => f.toFun (extendBox Λ η ω)) := by
  have heq : (fun ω : Λ → SU2Mat => f.toFun (extendBox Λ η ω)) =
      fun ω : Λ → SU2Mat => f.toFun (extendBox f.supp η (fun e => ω ⟨e.1, hsub e.2⟩)) := by
    funext ω
    refine f.depends_only _ _ fun e he => ?_
    simp [extendBox, he, hsub he]
  rw [heq]
  exact (f.continuous_restrict η).comp (continuous_pi fun e => continuous_apply (⟨e.1, hsub e.2⟩ : Λ))

/-- Canonical `ℓ^∞` distance on `Link4D` (scaled so plaquette-sharing neighbors have `dist ≤ 1`). -/
def link4DDist (e e' : Link4D) : ℕ :=
  Finset.univ.sup fun μ : Fin 4 => (e.site μ - e'.site μ).natAbs

lemma link4DDist_self (e : Link4D) : link4DDist e e = 0 := by
  unfold link4DDist
  simp

lemma link4DDist_tri (e₁ e₂ e₃ : Link4D) : link4DDist e₁ e₃ ≤ link4DDist e₁ e₂ + link4DDist e₂ e₃ := by
  unfold link4DDist
  refine Finset.sup_le fun μ _ => ?_
  have h1 : (e₁.site μ - e₂.site μ).natAbs ≤
      Finset.univ.sup fun ν : Fin 4 => (e₁.site ν - e₂.site ν).natAbs :=
    Finset.le_sup (f := fun ν : Fin 4 => (e₁.site ν - e₂.site ν).natAbs) (Finset.mem_univ μ)
  have h2 : (e₂.site μ - e₃.site μ).natAbs ≤
      Finset.univ.sup fun ν : Fin 4 => (e₂.site ν - e₃.site ν).natAbs :=
    Finset.le_sup (f := fun ν : Fin 4 => (e₂.site ν - e₃.site ν).natAbs) (Finset.mem_univ μ)
  have hsub : e₁.site μ - e₃.site μ = (e₁.site μ - e₂.site μ) + (e₂.site μ - e₃.site μ) := by ring
  have htri : (e₁.site μ - e₃.site μ).natAbs ≤
      (e₁.site μ - e₂.site μ).natAbs + (e₂.site μ - e₃.site μ).natAbs := by
    rw [hsub]; exact Int.natAbs_add_le _ _
  omega

lemma link4DDist_le_one_of_neighbor {e e' : Link4D} (h : Link4DNeighbor e e') :
    link4DDist e e' ≤ 1 := by
  rcases h with ⟨_, p, hp, ⟨k2, hk2⟩⟩
  obtain ⟨k1, hk1⟩ := (mem_linkIncidentPlaqs4D_iff e p).mp hp
  rw [← hk1, ← hk2]
  unfold link4DDist
  refine Finset.sup_le fun μ _ => ?_
  have hne : p.dir1 ≠ p.dir2 := ne_of_lt p.lt_dir
  fin_cases k1 <;> fin_cases k2 <;> simp only [plaquetteLinks]
  all_goals
    by_cases h1 : μ = p.dir1 <;> by_cases h2 : μ = p.dir2
    · exact absurd (h1.symm.trans h2) hne
    · subst h1; simp [step4D, hne]
    · subst h2; simp [step4D, hne.symm]
    · simp [step4D, h1, h2]

/-- Dobrushin interdependence matrix on a finite box `Λ : Finset Link4D`. -/
noncomputable def boxDobrushinMatrix (β : ℝ) (Λ : Finset Link4D) : Matrix Λ Λ ℝ :=
  fun e e' => if Link4DNeighbor e.1 e'.1 then Real.tanh β else 0

lemma boxDobrushinMatrix_nonneg {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Link4D) (e e' : Λ) :
    0 ≤ boxDobrushinMatrix β Λ e e' := by
  unfold boxDobrushinMatrix
  split_ifs
  · exact tanh_nonneg_of_nonneg hβ
  · exact le_rfl

lemma boxDobrushinMatrix_row_sum_le {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Link4D) (e : Λ) :
    ∑ e' : Λ, boxDobrushinMatrix β Λ e e' ≤ 18 * Real.tanh β := by
  unfold boxDobrushinMatrix
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun e' : Λ => Link4DNeighbor e.1 e'.1)).card ≤ 18 := by
    have hinj : ((Finset.univ.filter (fun e' : Λ => Link4DNeighbor e.1 e'.1)).image Subtype.val).card =
        (Finset.univ.filter (fun e' : Λ => Link4DNeighbor e.1 e'.1)).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    rw [← hinj]
    refine le_trans (Finset.card_le_card ?_) (card_linkNeighbors4D_le_18 e.1)
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact (mem_linkNeighbors4D_iff e.1 y.1).mpr (Finset.mem_filter.mp hy).2
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (tanh_nonneg_of_nonneg hβ)

/-- Single-link Dobrushin comparison on any finite box `Λ : Finset Link4D` with boundary condition `η`. -/
theorem box_heatBath_dobrushin_comparison
    {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Link4D) (η : Link4D → SU2Mat)
    (e e' : Λ) (ω ω' : Λ → SU2Mat)
    (hagree : ∀ x : Λ, x ≠ e' → ω x = ω' x) :
    heatBathTV (boxWilsonAction β Λ η) e ω ω' ≤ boxDobrushinMatrix β Λ e e' := by
  have hH := continuous_boxWilsonAction β Λ η
  obtain ⟨m, M, hHM⟩ := continuous_exists_bounds hH
  have hU_meas : AEStronglyMeasurable (fun u => boxWilsonAction β Λ η (Function.update ω e u)) su2Haar :=
    (hH.comp (continuous_update_right ω e)).aestronglyMeasurable
  have hV_meas : AEStronglyMeasurable (fun u => boxWilsonAction β Λ η (Function.update ω' e u)) su2Haar :=
    (hH.comp (continuous_update_right ω' e)).aestronglyMeasurable
  have hplaq_indep_e : ∀ (p : Plaquette4D) (ξ : Λ → SU2Mat),
      ¬ LinkInPlaquette e.1 p → ∀ u : SU2Mat,
        plaqHolonomy4D (extendBox Λ η (Function.update ξ e u)) p =
        plaqHolonomy4D (extendBox Λ η ξ) p := by
    intro p ξ hnot u
    unfold plaqHolonomy4D
    have hpt : ∀ k : Fin 4,
        extendBox Λ η (Function.update ξ e u) (plaquetteLinks p k) =
        extendBox Λ η ξ (plaquetteLinks p k) := by
      intro k
      have hne : plaquetteLinks p k ≠ e.1 := fun hk => hnot ⟨k, hk⟩
      unfold extendBox
      split_ifs with hmem
      · exact Function.update_of_ne (fun (heq : (⟨plaquetteLinks p k, hmem⟩ : Λ) = e) =>
          hne (congrArg Subtype.val heq)) u ξ
      · rfl
    rw [hpt 0, hpt 1, hpt 2, hpt 3]
  have hplaq_agree_e' : ∀ (p : Plaquette4D), ¬ LinkInPlaquette e'.1 p → ∀ u : SU2Mat,
      plaqHolonomy4D (extendBox Λ η (Function.update ω e u)) p =
      plaqHolonomy4D (extendBox Λ η (Function.update ω' e u)) p := by
    intro p hnot u
    unfold plaqHolonomy4D
    have hpt : ∀ k : Fin 4,
        extendBox Λ η (Function.update ω e u) (plaquetteLinks p k) =
        extendBox Λ η (Function.update ω' e u) (plaquetteLinks p k) := by
      intro k
      have hne' : plaquetteLinks p k ≠ e'.1 := fun hk => hnot ⟨k, hk⟩
      unfold extendBox
      split_ifs with hmem
      · by_cases hke : (⟨plaquetteLinks p k, hmem⟩ : Λ) = e
        · rw [hke, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hke, Function.update_of_ne hke]
          exact hagree ⟨plaquetteLinks p k, hmem⟩ (fun heq => hne' (congrArg Subtype.val heq))
      · rfl
    rw [hpt 0, hpt 1, hpt 2, hpt 3]
  set c : ℝ := β * ∑ p ∈ (boxPlaqs Λ).filter (fun p => ¬ LinkInPlaquette e.1 p),
    (halfReTr (plaqHolonomy4D (extendBox Λ η ω) p) -
      halfReTr (plaqHolonomy4D (extendBox Λ η ω') p))
  by_cases hnbr : Link4DNeighbor e.1 e'.1
  · rcases hnbr with ⟨hne_ee', p₀, hp₀_in, hp₀e'⟩
    have hp₀e : LinkInPlaquette e.1 p₀ := (mem_linkIncidentPlaqs4D_iff e.1 p₀).mp hp₀_in
    have hp₀_box : p₀ ∈ boxPlaqs Λ := Finset.mem_biUnion.mpr ⟨e.1, e.2, hp₀_in⟩
    have hosc : ∀ u : SU2Mat,
        c - (4 * β) / 2 ≤ boxWilsonAction β Λ η (Function.update ω e u) -
            boxWilsonAction β Λ η (Function.update ω' e u) ∧
        boxWilsonAction β Λ η (Function.update ω e u) -
            boxWilsonAction β Λ η (Function.update ω' e u) ≤ c + (4 * β) / 2 := by
      intro u
      have hdiff_eq : boxWilsonAction β Λ η (Function.update ω e u) -
          boxWilsonAction β Λ η (Function.update ω' e u) =
          c + β * (halfReTr (plaqHolonomy4D (extendBox Λ η (Function.update ω e u)) p₀) -
            halfReTr (plaqHolonomy4D (extendBox Λ η (Function.update ω' e u)) p₀)) := by
        unfold boxWilsonAction
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        rw [← Finset.sum_filter_add_sum_filter_not (boxPlaqs Λ) (fun p => ¬ LinkInPlaquette e.1 p)]
        have h1 : ∑ p ∈ (boxPlaqs Λ).filter (fun p => ¬ LinkInPlaquette e.1 p),
            (halfReTr (plaqHolonomy4D (extendBox Λ η (Function.update ω e u)) p) -
              halfReTr (plaqHolonomy4D (extendBox Λ η (Function.update ω' e u)) p)) =
            ∑ p ∈ (boxPlaqs Λ).filter (fun p => ¬ LinkInPlaquette e.1 p),
            (halfReTr (plaqHolonomy4D (extendBox Λ η ω) p) -
              halfReTr (plaqHolonomy4D (extendBox Λ η ω') p)) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hnot := (Finset.mem_filter.mp hp).2
          rw [hplaq_indep_e p ω hnot u, hplaq_indep_e p ω' hnot u]
        have h2 : ∑ p ∈ (boxPlaqs Λ).filter (fun p => ¬ ¬ LinkInPlaquette e.1 p),
            (halfReTr (plaqHolonomy4D (extendBox Λ η (Function.update ω e u)) p) -
              halfReTr (plaqHolonomy4D (extendBox Λ η (Function.update ω' e u)) p)) =
            halfReTr (plaqHolonomy4D (extendBox Λ η (Function.update ω e u)) p₀) -
              halfReTr (plaqHolonomy4D (extendBox Λ η (Function.update ω' e u)) p₀) := by
          refine Finset.sum_eq_single p₀ ?_ ?_
          · intro p hp hne_p
            have hpe := not_not.mp (Finset.mem_filter.mp hp).2
            have hnot_e' : ¬ LinkInPlaquette e'.1 p := fun hpe' =>
              hne_p (link4D_distinct_links_share_at_most_one_plaquette hne_ee' hpe hpe' hp₀e hp₀e')
            rw [hplaq_agree_e' p hnot_e' u, sub_self]
          · intro hnotmem
            exfalso; exact hnotmem (Finset.mem_filter.mpr ⟨hp₀_box, not_not.mpr hp₀e⟩)
        rw [h1, h2, mul_add]
      rw [hdiff_eq]
      have hb1 := halfReTr_mem_Icc (plaqHolonomy4D (extendBox Λ η (Function.update ω e u)) p₀)
      have hb2 := halfReTr_mem_Icc (plaqHolonomy4D (extendBox Λ η (Function.update ω' e u)) p₀)
      constructor <;> nlinarith [hb1.1, hb1.2, hb2.1, hb2.2]
    have htv := boltzmann_tv_le_tanh_quarter_osc su2Haar (Δ := 4 * β) (by linarith)
      hU_meas (fun u => (hHM _).1) (fun u => (hHM _).2)
      hV_meas (fun u => (hHM _).1) (fun u => (hHM _).2) hosc
    have h4 : 4 * β / 4 = β := by ring
    rw [h4] at htv
    unfold boxDobrushinMatrix
    rw [if_pos ⟨hne_ee', p₀, hp₀_in, hp₀e'⟩]
    exact htv
  · have hosc : ∀ u : SU2Mat,
        c - 0 / 2 ≤ boxWilsonAction β Λ η (Function.update ω e u) -
            boxWilsonAction β Λ η (Function.update ω' e u) ∧
        boxWilsonAction β Λ η (Function.update ω e u) -
            boxWilsonAction β Λ η (Function.update ω' e u) ≤ c + 0 / 2 := by
      intro u
      have hdiff_eq : boxWilsonAction β Λ η (Function.update ω e u) -
          boxWilsonAction β Λ η (Function.update ω' e u) = c := by
        by_cases heq : e = e'
        · subst heq
          have hupd_eq : Function.update ω e u = Function.update ω' e u := by
            funext x
            by_cases hx : x = e
            · rw [hx, Function.update_self, Function.update_self]
            · rw [Function.update_of_ne hx, Function.update_of_ne hx, hagree x hx]
          rw [hupd_eq, sub_self]
          symm
          have h0 : ∑ p ∈ (boxPlaqs Λ).filter (fun p => ¬ LinkInPlaquette e.1 p),
              (halfReTr (plaqHolonomy4D (extendBox Λ η ω) p) -
                halfReTr (plaqHolonomy4D (extendBox Λ η ω') p)) = 0 := by
            refine Finset.sum_eq_zero fun p hp => ?_
            have hnot := (Finset.mem_filter.mp hp).2
            rw [← hplaq_indep_e p ω hnot u, ← hplaq_indep_e p ω' hnot u, hupd_eq, sub_self]
          dsimp [c]; rw [h0, mul_zero]
        · unfold boxWilsonAction
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          rw [← Finset.sum_filter_add_sum_filter_not (boxPlaqs Λ) (fun p => ¬ LinkInPlaquette e.1 p)]
          have h1 : ∑ p ∈ (boxPlaqs Λ).filter (fun p => ¬ LinkInPlaquette e.1 p),
              (halfReTr (plaqHolonomy4D (extendBox Λ η (Function.update ω e u)) p) -
                halfReTr (plaqHolonomy4D (extendBox Λ η (Function.update ω' e u)) p)) =
              ∑ p ∈ (boxPlaqs Λ).filter (fun p => ¬ LinkInPlaquette e.1 p),
              (halfReTr (plaqHolonomy4D (extendBox Λ η ω) p) -
                halfReTr (plaqHolonomy4D (extendBox Λ η ω') p)) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hnot := (Finset.mem_filter.mp hp).2
            rw [hplaq_indep_e p ω hnot u, hplaq_indep_e p ω' hnot u]
          have h2 : ∑ p ∈ (boxPlaqs Λ).filter (fun p => ¬ ¬ LinkInPlaquette e.1 p),
              (halfReTr (plaqHolonomy4D (extendBox Λ η (Function.update ω e u)) p) -
                halfReTr (plaqHolonomy4D (extendBox Λ η (Function.update ω' e u)) p)) = 0 := by
            refine Finset.sum_eq_zero fun p hp => ?_
            have hpe := not_not.mp (Finset.mem_filter.mp hp).2
            have hnot_e' : ¬ LinkInPlaquette e'.1 p := fun hpe' =>
              hnbr ⟨fun heq' => heq (Subtype.ext heq'), p,
                (mem_linkIncidentPlaqs4D_iff e.1 p).mpr hpe, hpe'⟩
            rw [hplaq_agree_e' p hnot_e' u, sub_self]
          rw [h1, h2, add_zero]
      rw [hdiff_eq]; constructor <;> linarith
    have htv := boltzmann_tv_le_tanh_quarter_osc su2Haar (Δ := 0) le_rfl
      hU_meas (fun u => (hHM _).1) (fun u => (hHM _).2)
      hV_meas (fun u => (hHM _).1) (fun u => (hHM _).2) hosc
    simp only [zero_div, Real.tanh_eq_sinh_div_cosh, Real.sinh_zero, zero_div] at htv
    unfold boxDobrushinMatrix
    rw [if_neg hnbr]
    exact htv

/-- Inner boundary of a finite box `Λ : Finset Link4D`: links in `Λ` having at least one
    plaquette-sharing neighbor outside `Λ`. -/
def innerBoundary (Λ : Finset Link4D) : Finset Link4D :=
  Λ.filter (fun e => ∃ e' ∈ linkNeighbors4D e, e' ∉ Λ)

/-- Total oscillation seminorm `‖f‖_osc := ∑_{e ∈ f.supp} δ_e(f)` of a local observable `f`. -/
noncomputable def localOscNorm (f : LocalObs4D) : ℝ :=
  ∑ e : f.supp, coordOsc (fun ω : f.supp → SU2Mat => f.toFun (extendBox f.supp (fun _ => 1) ω)) e

lemma localOscNorm_nonneg (f : LocalObs4D) : 0 ≤ localOscNorm f :=
  Finset.sum_nonneg fun e _ => coordOsc_nonneg (f.continuous_restrict (fun _ => 1)) e

lemma coordOsc_on_box_eq_local (f : LocalObs4D) {Λ : Finset Link4D} (hsub : f.supp ⊆ Λ)
    (η : Link4D → SU2Mat) (e : Λ) :
    coordOsc (fun ω : Λ → SU2Mat => f.toFun (extendBox Λ η ω)) e =
      if h : e.1 ∈ f.supp then
        coordOsc (fun ω : f.supp → SU2Mat => f.toFun (extendBox f.supp (fun _ => 1) ω)) ⟨e.1, h⟩
      else 0 := by
  split_ifs with h
  · unfold coordOsc
    congr 1
    ext r
    simp only [Set.mem_range, Prod.exists]
    constructor
    · rintro ⟨ω, u, rfl⟩
      refine ⟨fun x => ω ⟨x.1, hsub x.2⟩, u, ?_⟩
      congr 1; congr 1
      · refine f.depends_only _ _ fun x hx => ?_
        simp [extendBox, hx, hsub hx]
      · refine f.depends_only _ _ fun x hx => ?_
        by_cases hxe : x = e.1
        · subst hxe; simp [extendBox, hx, hsub hx]
        · have h1 : (⟨x, hsub hx⟩ : Λ) ≠ e := fun heq => hxe (congrArg Subtype.val heq)
          have h2 : (⟨x, hx⟩ : f.supp) ≠ ⟨e.1, h⟩ := fun heq => hxe (congrArg Subtype.val heq)
          simp [extendBox, hx, hsub hx, Function.update_of_ne h1, Function.update_of_ne h2]
    · rintro ⟨ω₀, u, rfl⟩
      refine ⟨fun x => if hx : x.1 ∈ f.supp then ω₀ ⟨x.1, hx⟩ else 1, u, ?_⟩
      congr 1; congr 1
      · refine f.depends_only _ _ fun x hx => ?_
        simp [extendBox, hx, hsub hx]
      · refine f.depends_only _ _ fun x hx => ?_
        by_cases hxe : x = e.1
        · subst hxe; simp [extendBox, hx, hsub hx]
        · have h1 : (⟨x, hsub hx⟩ : Λ) ≠ e := fun heq => hxe (congrArg Subtype.val heq)
          have h2 : (⟨x, hx⟩ : f.supp) ≠ ⟨e.1, h⟩ := fun heq => hxe (congrArg Subtype.val heq)
          simp [extendBox, hx, hsub hx, Function.update_of_ne h1, Function.update_of_ne h2]
  · refine coordOsc_eq_zero_of_indep (f.continuous_on_box hsub η) e fun ω u => ?_
    refine f.depends_only _ _ fun x hx => ?_
    have hne : (⟨x, hsub hx⟩ : Λ) ≠ e := fun heq => h (heq ▸ hx)
    simp [extendBox, hsub hx, Function.update_of_ne hne]

/-- **Boundary-Condition Insensitivity on a Finite Box `Λ ⊇ f.supp`:**
    For `0 ≤ β < Real.artanh (1/18)`, if every link `i ∈ f.supp` has `link4DDist i j ≥ d` to
    every link `j ∈ innerBoundary Λ`, then ANY two boundary conditions `η₁, η₂` satisfy:
    `|boxWilsonExp β Λ η₁ f.toFun - boxWilsonExp β Λ η₂ f.toFun| ≤
      localOscNorm f * ((18 * Real.tanh β) ^ d / (1 - 18 * Real.tanh β))`. -/
theorem box_wilson_bc_insensitivity
    {β : ℝ} (hβ0 : 0 ≤ β) (hβlt : β < su2SharpDobrushinThreshold)
    (f : LocalObs4D) {Λ : Finset Link4D} (hsub : f.supp ⊆ Λ) {d : ℕ}
    (hdist_bdy : ∀ i ∈ f.supp, ∀ j ∈ innerBoundary Λ, d ≤ link4DDist i j)
    (η₁ η₂ : Link4D → SU2Mat) :
    |boxWilsonExp β Λ η₁ f.toFun - boxWilsonExp β Λ η₂ f.toFun| ≤
      localOscNorm f * ((18 * Real.tanh β) ^ d / (1 - 18 * Real.tanh β)) := by
  -- First note that f.toFun (extendBox Λ η₁ ω) = f.toFun (extendBox Λ η₂ ω) since f.supp ⊆ Λ.
  have hf_eq : (fun ω : Λ → SU2Mat => f.toFun (extendBox Λ η₂ ω)) =
      fun ω : Λ → SU2Mat => f.toFun (extendBox Λ η₁ ω) := by
    funext ω
    refine f.depends_only _ _ fun x hx => ?_
    simp [extendBox, hsub hx]
  unfold boxWilsonExp
  rw [hf_eq]
  by_cases hΛ : Λ.Nonempty
  · haveI : Nonempty Λ := hΛ.to_subtype
    set C := boxDobrushinMatrix β Λ
    set ρ := 18 * Real.tanh β
    obtain ⟨hρ0, hρ1⟩ := su2_sharp_dobrushin_contraction hβ0 hβlt
    have hC_nn := boxDobrushinMatrix_nonneg hβ0 Λ
    have hC_diag : ∀ i : Λ, C i i = 0 := fun i => by
      dsimp [C, boxDobrushinMatrix]; rw [if_neg (fun h => h.1 rfl)]
    have hrow : ∀ i : Λ, ∑ j : Λ, C i j ≤ ρ := boxDobrushinMatrix_row_sum_le hβ0 Λ
    set b : Λ → ℝ := fun e => if e.1 ∈ innerBoundary Λ then 1 else 0
    have hb_nn : ∀ e : Λ, 0 ≤ b e := fun e => by dsimp [b]; split_ifs <;> norm_num
    -- For interior links (e ∉ innerBoundary Λ), TV(γ_e^{η₁}, γ_e^{η₂}) = 0;
    -- for boundary links, TV ≤ 1.
    have hb_tv : ∀ (e : Λ) (ω : Λ → SU2Mat),
        boltzmannTV su2Haar (fun u => boxWilsonAction β Λ η₁ (Function.update ω e u))
          (fun u => boxWilsonAction β Λ η₂ (Function.update ω e u)) ≤ b e := by
      intro e ω
      have hH₁ := continuous_boxWilsonAction β Λ η₁
      have hH₂ := continuous_boxWilsonAction β Λ η₂
      obtain ⟨m₁, M₁, hM₁⟩ := continuous_exists_bounds hH₁
      obtain ⟨m₂, M₂, hM₂⟩ := continuous_exists_bounds hH₂
      have hU₁_m : AEStronglyMeasurable (fun u => boxWilsonAction β Λ η₁ (Function.update ω e u)) su2Haar :=
        (hH₁.comp (continuous_update_right ω e)).aestronglyMeasurable
      have hU₂_m : AEStronglyMeasurable (fun u => boxWilsonAction β Λ η₂ (Function.update ω e u)) su2Haar :=
        (hH₂.comp (continuous_update_right ω e)).aestronglyMeasurable
      by_cases hbdy : e.1 ∈ innerBoundary Λ
      · dsimp [b]; rw [if_pos hbdy]
        -- Trivially TV ≤ (1/2) * (∫ p₁ + ∫ p₂) = 1.
        have hp₁ := integrable_tiltDensity su2Haar hU₁_m (fun u => (hM₁ _).1) (fun u => (hM₁ _).2)
        have hp₂ := integrable_tiltDensity su2Haar hU₂_m (fun u => (hM₂ _).1) (fun u => (hM₂ _).2)
        have hp₁_nn := tiltDensity_nonneg su2Haar hU₁_m (fun u => (hM₁ _).1) (fun u => (hM₁ _).2)
        have hp₂_nn := tiltDensity_nonneg su2Haar hU₂_m (fun u => (hM₂ _).1) (fun u => (hM₂ _).2)
        have hp₁_1 := integral_tiltDensity_eq_one su2Haar hU₁_m (fun u => (hM₁ _).1) (fun u => (hM₁ _).2)
        have hp₂_1 := integral_tiltDensity_eq_one su2Haar hU₂_m (fun u => (hM₂ _).1) (fun u => (hM₂ _).2)
        unfold boltzmannTV
        have hmono : ∫ u, |tiltDensity su2Haar (fun u => boxWilsonAction β Λ η₁ (Function.update ω e u)) u -
            tiltDensity su2Haar (fun u => boxWilsonAction β Λ η₂ (Function.update ω e u)) u| ∂su2Haar ≤
            ∫ u, (tiltDensity su2Haar (fun u => boxWilsonAction β Λ η₁ (Function.update ω e u)) u +
            tiltDensity su2Haar (fun u => boxWilsonAction β Λ η₂ (Function.update ω e u)) u) ∂su2Haar := by
          refine integral_mono (hp₁.sub hp₂).abs (hp₁.add hp₂) fun u => ?_
          rw [abs_le]; constructor <;> linarith [hp₁_nn u, hp₂_nn u]
        rw [integral_add hp₁ hp₂, hp₁_1, hp₂_1] at hmono
        linarith
      · dsimp [b]; rw [if_neg hbdy]
        -- Every plaquette containing e has all 4 links inside Λ, so H₁ - H₂ is constant in u!
        have hall_in : ∀ p ∈ linkIncidentPlaqs4D e.1, ∀ k : Fin 4, plaquetteLinks p k ∈ Λ := by
          intro p hp k
          by_cases hke : plaquetteLinks p k = e.1
          · rw [hke]; exact e.2
          · by_contra hnot
            apply hbdy
            refine Finset.mem_filter.mpr ⟨e.2, plaquetteLinks p k, ?_, hnot⟩
            exact (mem_linkNeighbors4D_iff e.1 _).mpr ⟨Ne.symm hke, p, hp, ⟨k, rfl⟩⟩
        set c : ℝ := β * ∑ p ∈ (boxPlaqs Λ).filter (fun p => ¬ LinkInPlaquette e.1 p),
          (halfReTr (plaqHolonomy4D (extendBox Λ η₁ ω) p) -
            halfReTr (plaqHolonomy4D (extendBox Λ η₂ ω) p))
        have hosc : ∀ u : SU2Mat,
            c - 0 / 2 ≤ boxWilsonAction β Λ η₁ (Function.update ω e u) -
                boxWilsonAction β Λ η₂ (Function.update ω e u) ∧
            boxWilsonAction β Λ η₁ (Function.update ω e u) -
                boxWilsonAction β Λ η₂ (Function.update ω e u) ≤ c + 0 / 2 := by
          intro u
          have hdiff_eq : boxWilsonAction β Λ η₁ (Function.update ω e u) -
              boxWilsonAction β Λ η₂ (Function.update ω e u) = c := by
            unfold boxWilsonAction
            rw [← mul_sub, ← Finset.sum_sub_distrib]
            rw [← Finset.sum_filter_add_sum_filter_not (boxPlaqs Λ) (fun p => ¬ LinkInPlaquette e.1 p)]
            have h1 : ∑ p ∈ (boxPlaqs Λ).filter (fun p => ¬ LinkInPlaquette e.1 p),
                (halfReTr (plaqHolonomy4D (extendBox Λ η₁ (Function.update ω e u)) p) -
                  halfReTr (plaqHolonomy4D (extendBox Λ η₂ (Function.update ω e u)) p)) =
                ∑ p ∈ (boxPlaqs Λ).filter (fun p => ¬ LinkInPlaquette e.1 p),
                (halfReTr (plaqHolonomy4D (extendBox Λ η₁ ω) p) -
                  halfReTr (plaqHolonomy4D (extendBox Λ η₂ ω) p)) := by
              refine Finset.sum_congr rfl fun p hp => ?_
              have hnot := (Finset.mem_filter.mp hp).2
              have hpt : ∀ (η : Link4D → SU2Mat) (k : Fin 4),
                  extendBox Λ η (Function.update ω e u) (plaquetteLinks p k) =
                  extendBox Λ η ω (plaquetteLinks p k) := by
                intro η k
                have hne : plaquetteLinks p k ≠ e.1 := fun hk => hnot ⟨k, hk⟩
                unfold extendBox; split_ifs with hmem
                · exact Function.update_of_ne (fun (heq : (⟨plaquetteLinks p k, hmem⟩ : Λ) = e) =>
                    hne (congrArg Subtype.val heq)) u ω
                · rfl
              simp only [plaqHolonomy4D, hpt]
            have h2 : ∑ p ∈ (boxPlaqs Λ).filter (fun p => ¬ ¬ LinkInPlaquette e.1 p),
                (halfReTr (plaqHolonomy4D (extendBox Λ η₁ (Function.update ω e u)) p) -
                  halfReTr (plaqHolonomy4D (extendBox Λ η₂ (Function.update ω e u)) p)) = 0 := by
              refine Finset.sum_eq_zero fun p hp => ?_
              have hpe := not_not.mp (Finset.mem_filter.mp hp).2
              have hp_inc := (mem_linkIncidentPlaqs4D_iff e.1 p).mpr hpe
              have hpt : ∀ k : Fin 4,
                  extendBox Λ η₁ (Function.update ω e u) (plaquetteLinks p k) =
                  extendBox Λ η₂ (Function.update ω e u) (plaquetteLinks p k) := by
                intro k
                simp [extendBox, hall_in p hp_inc k]
              simp only [plaqHolonomy4D, hpt, sub_self]
            rw [h1, h2, add_zero]
          rw [hdiff_eq]; constructor <;> linarith
        have htv := boltzmann_tv_le_tanh_quarter_osc su2Haar (Δ := 0) le_rfl
          hU₁_m (fun u => (hM₁ _).1) (fun u => (hM₁ _).2)
          hU₂_m (fun u => (hM₂ _).1) (fun u => (hM₂ _).2) hosc
        simpa [Real.tanh_eq_sinh_div_cosh] using htv
    -- Apply Dobrushin comparison!
    have hcomp := dobrushin_comparison_gibbsExp
      (continuous_boxWilsonAction β Λ η₁) (continuous_boxWilsonAction β Λ η₂)
      hC_nn hC_diag hρ0 hρ1 hrow
      (fun e e' ω ω' hagree => box_heatBath_dobrushin_comparison hβ0 Λ η₁ e e' ω ω' hagree)
      hb_nn hb_tv (f.continuous_on_box hsub η₁)
    -- Bound ∑_i δ_i(f) * ∑_j R_{ij} b_j ≤ localOscNorm f * ρ^d / (1 - ρ).
    have hrange : ∀ i j : Λ, 1 < link4DDist i.1 j.1 → C i j = 0 := fun i j hgt => by
      dsimp [C, boxDobrushinMatrix]
      rw [if_neg (fun hnbr => absurd (link4DDist_le_one_of_neighbor hnbr) (not_le.mpr hgt))]
    have hbound : ∑ i : Λ, coordOsc (fun ω : Λ → SU2Mat => f.toFun (extendBox Λ η₁ ω)) i *
        ∑ j : Λ, resolvent C i j * b j ≤ localOscNorm f * (ρ ^ d / (1 - ρ)) := by
      have hterm : ∀ i : Λ,
          coordOsc (fun ω : Λ → SU2Mat => f.toFun (extendBox Λ η₁ ω)) i *
            ∑ j : Λ, resolvent C i j * b j ≤
          coordOsc (fun ω : Λ → SU2Mat => f.toFun (extendBox Λ η₁ ω)) i *
            (ρ ^ d / (1 - ρ)) := by
        intro i
        by_cases hi : i.1 ∈ f.supp
        · refine mul_le_mul_of_nonneg_left ?_ (coordOsc_nonneg (f.continuous_on_box hsub η₁) i)
          have hsub_b : ∑ j : Λ, resolvent C i j * b j ≤
              ∑ j ∈ Finset.univ.filter (fun j : Λ => d ≤ link4DDist i.1 j.1), resolvent C i j := by
            have h1 : ∑ j : Λ, resolvent C i j * b j =
                ∑ j ∈ Finset.univ.filter (fun j : Λ => j.1 ∈ innerBoundary Λ), resolvent C i j := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun j _ => ?_
              dsimp [b]; split_ifs <;> ring
            rw [h1]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => resolvent_nonneg hC_nn i j)
            intro j hj
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hdist_bdy i.1 hi j.1 (Finset.mem_filter.mp hj).2⟩
          exact le_trans hsub_b
            (resolvent_tail_row_sum_le (fun a b : Λ => link4DDist a.1 b.1)
              (fun a => link4DDist_self a.1) (fun a b c => link4DDist_tri a.1 b.1 c.1)
              hC_nn hρ0 hρ1 hrow hrange i d)
        · have h0 : coordOsc (fun ω : Λ → SU2Mat => f.toFun (extendBox Λ η₁ ω)) i = 0 := by
            rw [coordOsc_on_box_eq_local f hsub η₁ i, dif_neg hi]
          rw [h0, zero_mul, zero_mul]
      calc
        ∑ i : Λ, coordOsc (fun ω : Λ → SU2Mat => f.toFun (extendBox Λ η₁ ω)) i *
            ∑ j : Λ, resolvent C i j * b j
            ≤ ∑ i : Λ, coordOsc (fun ω : Λ → SU2Mat => f.toFun (extendBox Λ η₁ ω)) i *
                (ρ ^ d / (1 - ρ)) := Finset.sum_le_sum fun i _ => hterm i
        _ = (∑ i : Λ, coordOsc (fun ω : Λ → SU2Mat => f.toFun (extendBox Λ η₁ ω)) i) *
              (ρ ^ d / (1 - ρ)) := (Finset.sum_mul ..).symm
        _ = localOscNorm f * (ρ ^ d / (1 - ρ)) := by
              congr 1
              unfold localOscNorm
              simp_rw [coordOsc_on_box_eq_local f hsub η₁]
              rw [← Finset.sum_subset (Finset.filter_subset (fun x : Λ => x.1 ∈ f.supp) Finset.univ)]
              · refine Finset.sum_bij (fun (e : Λ) (he : e ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ f.supp)) =>
                    (⟨e.1, (Finset.mem_filter.mp he).2⟩ : f.supp))
                  (fun _ _ => Finset.mem_univ _)
                  (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : f.supp → Link4D) h))
                  (fun x _ => ⟨⟨x.1, hsub x.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
                  (fun e he => by simp [(Finset.mem_filter.mp he).2])
              · intro x _ hx
                have hnot : x.1 ∉ f.supp := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                simp [hnot]
    exact le_trans hcomp hbound
  · -- Empty box Λ = ∅: f.supp = ∅, so f is constant and difference is 0.
    rw [Finset.not_nonempty_iff_eq_empty] at hΛ
    subst hΛ
    have hsupp : f.supp = ∅ := Finset.subset_empty.mp hsub
    have hconst : ∀ ω : (∅ : Finset Link4D) → SU2Mat,
        f.toFun (extendBox ∅ η₁ ω) = f.toFun (fun _ => 1) := fun ω =>
      f.depends_only _ _ fun e he => by rw [hsupp] at he; exact absurd he (Finset.notMem_empty e)
    simp_rw [hconst]
    have h1 : ∀ η : Link4D → SU2Mat,
        fvGibbsExp (boxWilsonAction β ∅ η) (fun _ => f.toFun (fun _ => 1)) = f.toFun (fun _ => 1) := by
      intro η
      have hH := continuous_boxWilsonAction β ∅ η
      obtain ⟨m, M, hHM⟩ := continuous_exists_bounds hH
      unfold fvGibbsExp tiltExp
      rw [integral_const_mul, integral_tiltDensity_eq_one (productHaar _) hH.aestronglyMeasurable
        (fun ω => (hHM ω).1) (fun ω => (hHM ω).2), mul_one]
    rw [h1 η₁, h1 η₂, sub_self, abs_zero]
    obtain ⟨hρ0, hρ1⟩ := su2_sharp_dobrushin_contraction hβ0 hβlt
    exact mul_nonneg (localOscNorm_nonneg f) (div_nonneg (pow_nonneg hρ0 d) (le_of_lt (sub_pos.mpr hρ1)))

/-- **Nested-Box DLR Conditioning & Comparison (`Λ₁ ⊆ Λ₂`):**
    If `f.supp ⊆ Λ₁ ⊆ Λ₂` and `∀ i ∈ f.supp, ∀ j ∈ innerBoundary Λ₁, d ≤ link4DDist i j`, then
    `|boxWilsonExp β Λ₂ η₂ f.toFun - boxWilsonExp β Λ₁ η₁ f.toFun| ≤
      localOscNorm f * ((18 * Real.tanh β) ^ d / (1 - 18 * Real.tanh β))`.
    Proof: Fubini (`measurePreserving_piEquivPiSubtypeProd`) expresses `boxWilsonExp β Λ₂ η₂ f`
    as a normalized average over `ω_{Λ₂ \ Λ₁}` of `boxWilsonExp β Λ₁ (extendBox Λ₂ η₂ ω) f`,
    each of which lies within `localOscNorm f * ρ^d / (1 - ρ)` of `boxWilsonExp β Λ₁ η₁ f`. -/
theorem box_wilson_nested_comparison
    {β : ℝ} (hβ0 : 0 ≤ β) (hβlt : β < su2SharpDobrushinThreshold)
    (f : LocalObs4D) {Λ₁ Λ₂ : Finset Link4D} (hsub0 : f.supp ⊆ Λ₁) (hsub12 : Λ₁ ⊆ Λ₂) {d : ℕ}
    (hdist_bdy : ∀ i ∈ f.supp, ∀ j ∈ innerBoundary Λ₁, d ≤ link4DDist i j)
    (η₁ η₂ : Link4D → SU2Mat) :
    |boxWilsonExp β Λ₂ η₂ f.toFun - boxWilsonExp β Λ₁ η₁ f.toFun| ≤
      localOscNorm f * ((18 * Real.tanh β) ^ d / (1 - 18 * Real.tanh β)) := by
  set B : ℝ := localOscNorm f * ((18 * Real.tanh β) ^ d / (1 - 18 * Real.tanh β))
  set target : ℝ := boxWilsonExp β Λ₁ η₁ f.toFun
  -- Split Λ₂ into p(x) := x.1 ∈ Λ₁ and ¬p(x).
  let p : Λ₂ → Prop := fun x => x.1 ∈ Λ₁
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Λ₂ => SU2Mat) p
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Λ₂ => su2Haar) p
  -- Equivalence `{x : Λ₂ // x.1 ∈ Λ₁} ≃ Λ₁`.
  let eIn : {x : Λ₂ // p x} ≃ Λ₁ :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, hsub12 y.2⟩, y.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let eInPi := MeasurableEquiv.piCongrLeft (fun _ : Λ₁ => SU2Mat) eIn
  have hmpIn : MeasurePreserving eInPi
      (Measure.pi (fun _ : {x : Λ₂ // p x} => su2Haar)) (productHaar Λ₁) :=
    measurePreserving_piCongrLeft (fun _ : Λ₁ => su2Haar) eIn
  let eFull := eSplit.trans (eInPi.prodCongr (MeasurableEquiv.refl _))
  have hmpFull : MeasurePreserving eFull (productHaar Λ₂)
      ((productHaar Λ₁).prod (Measure.pi (fun _ : {x : Λ₂ // ¬p x} => su2Haar))) :=
    (hmpIn.prod (MeasurePreserving.id _)).comp hmp
  -- Given outer config `r : {x : Λ₂ // ¬p x} → SU2Mat`, define boundary condition `η_r` for Λ₁.
  let η_r : ({x : Λ₂ // ¬p x} → SU2Mat) → (Link4D → SU2Mat) := fun r e =>
    if h2 : e ∈ Λ₂ then
      if h1 : e ∈ Λ₁ then η₂ e else r ⟨⟨e, h2⟩, h1⟩
    else η₂ e
  -- Key identity: extendBox Λ₂ η₂ (eFull.symm (ω₁, r)) = extendBox Λ₁ (η_r r) ω₁.
  have hext_eq : ∀ (ω₁ : Λ₁ → SU2Mat) (r : {x : Λ₂ // ¬p x} → SU2Mat),
      extendBox Λ₂ η₂ (eFull.symm (ω₁, r)) = extendBox Λ₁ (η_r r) ω₁ := by
    intro ω₁ r
    funext e
    by_cases h1 : e ∈ Λ₁
    · have h2 : e ∈ Λ₂ := hsub12 h1
      simp only [extendBox, h1, h2, ↓reduceDIte]
      change eSplit.symm (eInPi.symm ω₁, r) ⟨e, h2⟩ = ω₁ ⟨e, h1⟩
      simp [eSplit, eInPi, eIn, p, h1]
      rfl
    · by_cases h2 : e ∈ Λ₂
      · simp only [extendBox, h1, h2, ↓reduceDIte, η_r]
        change eSplit.symm (eInPi.symm ω₁, r) ⟨e, h2⟩ = r ⟨⟨e, h2⟩, h1⟩
        simp [eSplit, p, h1]
      · simp [extendBox, h1, h2, η_r]
  -- Split boxWilsonAction β Λ₂ η₂ into boxWilsonAction β Λ₁ (η_r r) ω₁ + H_rest(r).
  let H_rest : ({x : Λ₂ // ¬p x} → SU2Mat) → ℝ := fun r =>
    β * ∑ pl ∈ (boxPlaqs Λ₂).filter (fun pl => pl ∉ boxPlaqs Λ₁),
      halfReTr (plaqHolonomy4D (η_r r) pl)
  have hact_split : ∀ (ω₁ : Λ₁ → SU2Mat) (r : {x : Λ₂ // ¬p x} → SU2Mat),
      boxWilsonAction β Λ₂ η₂ (eFull.symm (ω₁, r)) =
        boxWilsonAction β Λ₁ (η_r r) ω₁ + H_rest r := by
    intro ω₁ r
    unfold boxWilsonAction H_rest
    rw [← mul_add]
    refine congrArg (β * ·) ?_
    have hsub_p : boxPlaqs Λ₁ ⊆ boxPlaqs Λ₂ := Finset.biUnion_subset_biUnion_of_subset_left _ hsub12
    rw [← Finset.sum_filter_add_sum_filter_not (boxPlaqs Λ₂) (fun pl => pl ∈ boxPlaqs Λ₁)]
    have h1 : (boxPlaqs Λ₂).filter (fun pl => pl ∈ boxPlaqs Λ₁) = boxPlaqs Λ₁ := by
      ext pl; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hsub_p h
    rw [h1]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun pl _ => by rw [hext_eq]
    · refine Finset.sum_congr rfl fun pl hpl => ?_
      have hnot : pl ∉ boxPlaqs Λ₁ := (Finset.mem_filter.mp hpl).2
      rw [hext_eq]
      refine congrArg halfReTr ?_
      unfold plaqHolonomy4D
      have hpt : ∀ k : Fin 4, extendBox Λ₁ (η_r r) ω₁ (plaquetteLinks pl k) =
          η_r r (plaquetteLinks pl k) := by
        intro k
        have hnot1 : plaquetteLinks pl k ∉ Λ₁ := by
          intro hmem
          apply hnot
          exact Finset.mem_biUnion.mpr
            ⟨plaquetteLinks pl k, hmem, (mem_linkIncidentPlaqs4D_iff _ pl).mpr ⟨k, rfl⟩⟩
        simp [extendBox, hnot1]
      rw [hpt 0, hpt 1, hpt 2, hpt 3]
  -- Write |boxWilsonExp β Λ₂ η₂ f - target| as |∫ (f - target) exp(H₂)| / Z₂ ≤ B.
  have hH₂ := continuous_boxWilsonAction β Λ₂ η₂
  have hf₂ := f.continuous_on_box (hsub0.trans hsub12) η₂
  obtain ⟨m₂, M₂, hM₂⟩ := continuous_exists_bounds hH₂
  have hZ₂_pos : 0 < fvGibbsZ (boxWilsonAction β Λ₂ η₂) :=
    tiltZ_pos (productHaar Λ₂) hH₂.aestronglyMeasurable (fun ω => (hM₂ ω).1) (fun ω => (hM₂ ω).2)
  have hdiff_num : boxWilsonExp β Λ₂ η₂ f.toFun - target =
      (∫ ω : Λ₂ → SU2Mat, (f.toFun (extendBox Λ₂ η₂ ω) - target) *
        Real.exp (boxWilsonAction β Λ₂ η₂ ω) ∂(productHaar Λ₂)) /
        fvGibbsZ (boxWilsonAction β Λ₂ η₂) := by
    unfold boxWilsonExp fvGibbsExp tiltExp tiltDensity fvGibbsZ
    simp_rw [← mul_div_assoc]
    rw [integral_div]
    have hf_exp : Integrable (fun ω => f.toFun (extendBox Λ₂ η₂ ω) *
        Real.exp (boxWilsonAction β Λ₂ η₂ ω)) (productHaar Λ₂) :=
      (hf₂.mul (Real.continuous_exp.comp hH₂)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hexp : Integrable (fun ω => Real.exp (boxWilsonAction β Λ₂ η₂ ω)) (productHaar Λ₂) :=
      (Real.continuous_exp.comp hH₂).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsub_eq : (fun ω => (f.toFun (extendBox Λ₂ η₂ ω) - target) *
        Real.exp (boxWilsonAction β Λ₂ η₂ ω)) =
        fun ω => f.toFun (extendBox Λ₂ η₂ ω) * Real.exp (boxWilsonAction β Λ₂ η₂ ω) -
          target * Real.exp (boxWilsonAction β Λ₂ η₂ ω) := by funext ω; ring
    rw [hsub_eq, integral_sub hf_exp (hexp.const_mul target), integral_const_mul]
    have hZ₂_ne : (∫ ω : Λ₂ → SU2Mat, Real.exp (boxWilsonAction β Λ₂ η₂ ω) ∂(productHaar Λ₂)) ≠ 0 :=
      ne_of_gt hZ₂_pos
    unfold tiltZ
    field_simp [hZ₂_ne]
  rw [hdiff_num, abs_div, abs_of_pos hZ₂_pos, div_le_iff₀ hZ₂_pos]
  -- Now use Fubini (`hmpFull`) on the numerator and denominator!
  set μOut := Measure.pi (fun _ : {x : Λ₂ // ¬p x} => su2Haar)
  set F_num : (Λ₂ → SU2Mat) → ℝ := fun ω =>
    (f.toFun (extendBox Λ₂ η₂ ω) - target) * Real.exp (boxWilsonAction β Λ₂ η₂ ω)
  set F_den : (Λ₂ → SU2Mat) → ℝ := fun ω => Real.exp (boxWilsonAction β Λ₂ η₂ ω)
  have hF_num_cont : Continuous F_num :=
    (hf₂.sub continuous_const).mul (Real.continuous_exp.comp hH₂)
  have hF_den_cont : Continuous F_den := Real.continuous_exp.comp hH₂
  have hnum_int : Integrable (fun q : (Λ₁ → SU2Mat) × ({x : Λ₂ // ¬p x} → SU2Mat) =>
      F_num (eFull.symm q)) ((productHaar Λ₁).prod μOut) :=
    (hmpFull.symm.integrable_comp_emb eFull.symm.measurableEmbedding).mpr
      (hF_num_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hden_int : Integrable (fun q : (Λ₁ → SU2Mat) × ({x : Λ₂ // ¬p x} → SU2Mat) =>
      F_den (eFull.symm q)) ((productHaar Λ₁).prod μOut) :=
    (hmpFull.symm.integrable_comp_emb eFull.symm.measurableEmbedding).mpr
      (hF_den_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hLHS_fub : ∫ ω, F_num ω ∂(productHaar Λ₂) =
      ∫ r, (∫ ω₁, F_num (eFull.symm (ω₁, r)) ∂(productHaar Λ₁)) ∂μOut := by
    rw [← hmpFull.symm.integral_comp' (g := F_num), integral_prod_symm _ hnum_int]
  have hRHS_fub : fvGibbsZ (boxWilsonAction β Λ₂ η₂) =
      ∫ r, (∫ ω₁, F_den (eFull.symm (ω₁, r)) ∂(productHaar Λ₁)) ∂μOut := by
    unfold fvGibbsZ tiltZ
    rw [← hmpFull.symm.integral_comp' (g := F_den), integral_prod_symm _ hden_int]
  -- Pointwise in `r`: |∫ ω₁, F_num(ω₁, r)| ≤ B * ∫ ω₁, F_den(ω₁, r)!
  have hinner_bound : ∀ r : {x : Λ₂ // ¬p x} → SU2Mat,
      |∫ ω₁, F_num (eFull.symm (ω₁, r)) ∂(productHaar Λ₁)| ≤
        B * ∫ ω₁, F_den (eFull.symm (ω₁, r)) ∂(productHaar Λ₁) := by
    intro r
    have hHr := continuous_boxWilsonAction β Λ₁ (η_r r)
    have hfr := f.continuous_on_box hsub0 (η_r r)
    obtain ⟨mr, Mr, hMr⟩ := continuous_exists_bounds hHr
    have hZr_pos : 0 < fvGibbsZ (boxWilsonAction β Λ₁ (η_r r)) :=
      tiltZ_pos (productHaar Λ₁) hHr.aestronglyMeasurable (fun ω => (hMr ω).1) (fun ω => (hMr ω).2)
    have hF_num_r : (fun ω₁ => F_num (eFull.symm (ω₁, r))) =
        fun ω₁ => Real.exp (H_rest r) * ((f.toFun (extendBox Λ₁ (η_r r) ω₁) - target) *
          Real.exp (boxWilsonAction β Λ₁ (η_r r) ω₁)) := by
      funext ω₁; dsimp [F_num]; rw [hext_eq, hact_split, Real.exp_add]; ring
    have hF_den_r : (fun ω₁ => F_den (eFull.symm (ω₁, r))) =
        fun ω₁ => Real.exp (H_rest r) * Real.exp (boxWilsonAction β Λ₁ (η_r r) ω₁) := by
      funext ω₁; dsimp [F_den]; rw [hact_split, Real.exp_add]; ring
    rw [hF_num_r, hF_den_r, integral_const_mul, integral_const_mul, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have hbc := box_wilson_bc_insensitivity hβ0 hβlt f hsub0 hdist_bdy (η_r r) η₁
    have hnum_eq : ∫ ω₁, (f.toFun (extendBox Λ₁ (η_r r) ω₁) - target) *
        Real.exp (boxWilsonAction β Λ₁ (η_r r) ω₁) ∂(productHaar Λ₁) =
        (boxWilsonExp β Λ₁ (η_r r) f.toFun - target) *
          fvGibbsZ (boxWilsonAction β Λ₁ (η_r r)) := by
      have hf_exp : Integrable (fun ω₁ => f.toFun (extendBox Λ₁ (η_r r) ω₁) *
          Real.exp (boxWilsonAction β Λ₁ (η_r r) ω₁)) (productHaar Λ₁) :=
        (hfr.mul (Real.continuous_exp.comp hHr)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hexp : Integrable (fun ω₁ => Real.exp (boxWilsonAction β Λ₁ (η_r r) ω₁))
          (productHaar Λ₁) :=
        (Real.continuous_exp.comp hHr).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hsub_eq : (fun ω₁ => (f.toFun (extendBox Λ₁ (η_r r) ω₁) - target) *
          Real.exp (boxWilsonAction β Λ₁ (η_r r) ω₁)) =
          fun ω₁ => f.toFun (extendBox Λ₁ (η_r r) ω₁) * Real.exp (boxWilsonAction β Λ₁ (η_r r) ω₁) -
            target * Real.exp (boxWilsonAction β Λ₁ (η_r r) ω₁) := by funext ω₁; ring
      rw [hsub_eq, integral_sub hf_exp (hexp.const_mul target), integral_const_mul]
      unfold boxWilsonExp fvGibbsExp tiltExp tiltDensity fvGibbsZ tiltZ
      simp_rw [← mul_div_assoc]
      rw [integral_div]
      have hZr_ne : (∫ ω₁ : Λ₁ → SU2Mat, Real.exp (boxWilsonAction β Λ₁ (η_r r) ω₁) ∂(productHaar Λ₁)) ≠ 0 :=
        ne_of_gt hZr_pos
      field_simp [hZr_ne]
    rw [hnum_eq, abs_mul, abs_of_pos hZr_pos]
    have hmul := mul_le_mul_of_nonneg_right hbc (le_of_lt hZr_pos)
    have hmul2 := mul_le_mul_of_nonneg_left hmul (le_of_lt (Real.exp_pos (H_rest r)))
    change Real.exp (H_rest r) * (|boxWilsonExp β Λ₁ (η_r r) f.toFun - target| *
      fvGibbsZ (boxWilsonAction β Λ₁ (η_r r))) ≤
      B * (Real.exp (H_rest r) * fvGibbsZ (boxWilsonAction β Λ₁ (η_r r)))
    linarith
  rw [hLHS_fub, hRHS_fub, ← integral_const_mul]
  have hint_L : Integrable (fun r => ∫ ω₁, F_num (eFull.symm (ω₁, r)) ∂(productHaar Λ₁)) μOut :=
    hnum_int.integral_prod_right
  have hint_R : Integrable (fun r => ∫ ω₁, F_den (eFull.symm (ω₁, r)) ∂(productHaar Λ₁)) μOut :=
    hden_int.integral_prod_right
  calc
    |∫ r, (∫ ω₁, F_num (eFull.symm (ω₁, r)) ∂(productHaar Λ₁)) ∂μOut|
        ≤ ∫ r, |∫ ω₁, F_num (eFull.symm (ω₁, r)) ∂(productHaar Λ₁)| ∂μOut :=
          abs_integral_le_integral_abs
    _ ≤ ∫ r, B * (∫ ω₁, F_den (eFull.symm (ω₁, r)) ∂(productHaar Λ₁)) ∂μOut :=
          integral_mono hint_L.abs (hint_R.const_mul B) hinner_bound

/-- Concrete exhausting hypercubic boxes `cubeBox n := { e ∈ Link4D | ∀ μ, |e.site μ| ≤ n }`. -/
noncomputable def cubeSites (n : ℕ) : Finset Site4D :=
  Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(n : ℤ)) (n : ℤ)

noncomputable def cubeBox (n : ℕ) : Finset Link4D :=
  (cubeSites n ×ˢ (Finset.univ : Finset (Fin 4))).image fun p => ⟨p.1, p.2⟩

lemma mem_cubeBox_iff (n : ℕ) (e : Link4D) :
    e ∈ cubeBox n ↔ ∀ μ : Fin 4, -(n : ℤ) ≤ e.site μ ∧ e.site μ ≤ (n : ℤ) := by
  simp only [cubeBox, cubeSites, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    and_true, Fintype.mem_piFinset, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨x, d, hx, rfl⟩; exact hx
  · intro h; exact ⟨e.site, e.dir, h, rfl⟩

lemma cubeBox_mono {m n : ℕ} (h : m ≤ n) : cubeBox m ⊆ cubeBox n := by
  intro e he
  rw [mem_cubeBox_iff] at he ⊢
  intro μ
  have hμ := he μ
  omega

/-- Every link `j ∈ innerBoundary (cubeBox n)` has at least one coordinate with `|j.site μ| ≥ n - 1`. -/
lemma innerBoundary_cubeBox_coord {n : ℕ} {j : Link4D} (hj : j ∈ innerBoundary (cubeBox n)) :
    ∃ μ : Fin 4, (n : ℤ) ≤ (j.site μ).natAbs + 1 := by
  rcases Finset.mem_filter.mp hj with ⟨hj_in, e', he'_nbr, he'_out⟩
  have hdist : link4DDist j e' ≤ 1 := link4DDist_le_one_of_neighbor ((mem_linkNeighbors4D_iff j e').mp he'_nbr)
  have hnot_all : ¬ ∀ μ : Fin 4, -(n : ℤ) ≤ e'.site μ ∧ e'.site μ ≤ (n : ℤ) := by
    rwa [← mem_cubeBox_iff]
  push Not at hnot_all
  rcases hnot_all with ⟨μ, hμ⟩
  refine ⟨μ, ?_⟩
  have hstep : (j.site μ - e'.site μ).natAbs ≤ 1 :=
    le_trans (Finset.le_sup (f := fun ν : Fin 4 => (j.site ν - e'.site ν).natAbs) (Finset.mem_univ μ)) hdist
  by_cases hle : -(n : ℤ) ≤ e'.site μ
  · have hgt := hμ hle
    omega
  · omega

/-- Every finite subset `Λ₀ : Finset Link4D` fits inside `cubeBox R` for some radius `R`, and
    for `n ≥ R + 1 + d`, `dist(Λ₀, innerBoundary (cubeBox n)) ≥ d`. -/
lemma exists_radius_of_finset (Λ₀ : Finset Link4D) :
    ∃ R : ℕ, Λ₀ ⊆ cubeBox R := by
  refine ⟨Λ₀.sup fun e => Finset.univ.sup fun μ : Fin 4 => (e.site μ).natAbs, ?_⟩
  intro e he
  rw [mem_cubeBox_iff]
  intro μ
  have h1 : (e.site μ).natAbs ≤ Finset.univ.sup fun ν : Fin 4 => (e.site ν).natAbs :=
    Finset.le_sup (f := fun ν : Fin 4 => (e.site ν).natAbs) (Finset.mem_univ μ)
  have h2 : (Finset.univ.sup fun ν : Fin 4 => (e.site ν).natAbs) ≤
      Λ₀.sup fun e' => Finset.univ.sup fun ν : Fin 4 => (e'.site ν).natAbs :=
    Finset.le_sup (f := fun e' => Finset.univ.sup fun ν : Fin 4 => (e'.site ν).natAbs) he
  omega

lemma dist_to_innerBoundary_cubeBox {R n : ℕ} {i j : Link4D}
    (hi : i ∈ cubeBox R) (hj : j ∈ innerBoundary (cubeBox n)) :
    n - R - 1 ≤ link4DDist i j := by
  obtain ⟨μ, hμ⟩ := innerBoundary_cubeBox_coord hj
  have hi_b := (mem_cubeBox_iff R i).mp hi μ
  have hle : (i.site μ - j.site μ).natAbs ≤ link4DDist i j :=
    Finset.le_sup (f := fun ν : Fin 4 => (i.site ν - j.site ν).natAbs) (Finset.mem_univ μ)
  omega

/-- **Cauchy Sequence & Existence of Unique Infinite-Volume Limit (`Λ → ℤ⁴`):**
    For `0 ≤ β < Real.artanh (1/18)`, any local observable `f : LocalObs4D`, and ANY sequence
    of boundary conditions `η : ℕ → (Link4D → SU2Mat)`, the finite-volume expectations
    `n ↦ boxWilsonExp β (cubeBox n) (η n) f.toFun` form a Cauchy sequence in `ℝ` and converge
    to a unique limit `L` that is **completely independent** of the boundary-condition sequence `η`. -/
theorem box_wilson_cauchy_and_unique_limit
    {β : ℝ} (hβ0 : 0 ≤ β) (hβlt : β < su2SharpDobrushinThreshold)
    (f : LocalObs4D) (η : ℕ → (Link4D → SU2Mat)) :
    CauchySeq (fun n => boxWilsonExp β (cubeBox n) (η n) f.toFun) ∧
    ∃ L : ℝ, Tendsto (fun n => boxWilsonExp β (cubeBox n) (η n) f.toFun) atTop (𝓝 L) ∧
      ∀ η' : ℕ → (Link4D → SU2Mat),
        Tendsto (fun n => boxWilsonExp β (cubeBox n) (η' n) f.toFun) atTop (𝓝 L) := by
  obtain ⟨R, hR⟩ := exists_radius_of_finset f.supp
  set ρ := 18 * Real.tanh β
  obtain ⟨hρ0, hρ1⟩ := su2_sharp_dobrushin_contraction hβ0 hβlt
  -- Key decay bound for m, n ≥ N ≥ R + 1:
  have hpair : ∀ {m n : ℕ}, R + 1 ≤ m → m ≤ n →
      ∀ (η₁ η₂ : Link4D → SU2Mat),
        |boxWilsonExp β (cubeBox n) η₂ f.toFun - boxWilsonExp β (cubeBox m) η₁ f.toFun| ≤
          localOscNorm f * (ρ ^ (m - R - 1) / (1 - ρ)) := by
    intro m n hm hmn η₁ η₂
    exact box_wilson_nested_comparison hβ0 hβlt f
      (hR.trans (cubeBox_mono (by omega))) (cubeBox_mono hmn)
      (fun i hi j hj => dist_to_innerBoundary_cubeBox (hR hi) hj) η₁ η₂
  have hcauchy : CauchySeq (fun n => boxWilsonExp β (cubeBox n) (η n) f.toFun) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend0 : Tendsto (fun d : ℕ => localOscNorm f * (ρ ^ d / (1 - ρ))) atTop (𝓝 0) := by
      have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
      have h2 := (h1.div_const (1 - ρ)).const_mul (localOscNorm f)
      simpa using h2
    obtain ⟨D, hD⟩ := (Metric.tendsto_atTop.mp htend0) ε hε
    refine ⟨R + 1 + D, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    rcases le_total m n with hmn | hnm
    · have hb := hpair (by omega) hmn (η m) (η n)
      have hD_m := hD (m - R - 1) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (mul_nonneg (localOscNorm_nonneg f) (div_nonneg (pow_nonneg hρ0 _) (le_of_lt (sub_pos.mpr hρ1))))]
        at hD_m
      rw [abs_sub_comm]
      exact lt_of_le_of_lt hb hD_m
    · have hb := hpair (by omega) hnm (η n) (η m)
      have hD_n := hD (n - R - 1) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (mul_nonneg (localOscNorm_nonneg f) (div_nonneg (pow_nonneg hρ0 _) (le_of_lt (sub_pos.mpr hρ1))))]
        at hD_n
      exact lt_of_le_of_lt hb hD_n
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨hcauchy, L, hL, fun η' => ?_⟩
  rw [Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hL (ε / 2) (by linarith)
  have htend0 : Tendsto (fun d : ℕ => localOscNorm f * (ρ ^ d / (1 - ρ))) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
    simpa using (h1.div_const (1 - ρ)).const_mul (localOscNorm f)
  obtain ⟨D, hD⟩ := (Metric.tendsto_atTop.mp htend0) (ε / 2) (by linarith)
  refine ⟨max N₁ (R + 1 + D), fun n hn => ?_⟩
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 := hpair (m := n) (n := n) (by omega) le_rfl (η n) (η' n)
  have hD_n := hD (n - R - 1) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (localOscNorm_nonneg f) (div_nonneg (pow_nonneg hρ0 _) (le_of_lt (sub_pos.mpr hρ1))))]
    at hD_n
  rw [Real.dist_eq] at h1 ⊢
  have htri : |boxWilsonExp β (cubeBox n) (η' n) f.toFun - L| ≤
      |boxWilsonExp β (cubeBox n) (η' n) f.toFun - boxWilsonExp β (cubeBox n) (η n) f.toFun| +
      |boxWilsonExp β (cubeBox n) (η n) f.toFun - L| := by
    have : boxWilsonExp β (cubeBox n) (η' n) f.toFun - L =
        (boxWilsonExp β (cubeBox n) (η' n) f.toFun - boxWilsonExp β (cubeBox n) (η n) f.toFun) +
        (boxWilsonExp β (cubeBox n) (η n) f.toFun - L) := by ring
    rw [this]; exact abs_add_le _ _
  linarith

/-- **Canonical Infinite-Volume 4D `SU(2)` Wilson Expectation (`0 ≤ β < Real.artanh (1/18)`):**
    Defined as the limit of `boxWilsonExp β (cubeBox n) (fun _ => 1) f.toFun` (and proved above
    to be completely independent of the boundary condition). -/
noncomputable def infiniteVolumeWilsonExp (β : ℝ) (f : LocalObs4D) : ℝ :=
  limUnder atTop (fun n => boxWilsonExp β (cubeBox n) (fun _ => 1) f.toFun)

theorem tendsto_infiniteVolumeWilsonExp
    {β : ℝ} (hβ0 : 0 ≤ β) (hβlt : β < su2SharpDobrushinThreshold)
    (f : LocalObs4D) (η : ℕ → (Link4D → SU2Mat)) :
    Tendsto (fun n => boxWilsonExp β (cubeBox n) (η n) f.toFun) atTop
      (𝓝 (infiniteVolumeWilsonExp β f)) := by
  obtain ⟨_, L, hL, hall⟩ := box_wilson_cauchy_and_unique_limit hβ0 hβlt f (fun _ _ => 1)
  have hlim : infiniteVolumeWilsonExp β f = L := hL.limUnder_eq
  rw [hlim]
  exact hall η

/-- Single-link infinite-volume heat-bath kernel `γ_e^{∞}` acting on a global observable `f`:
    depends only on `e` and its 18 neighbors `linkNeighbors4D e`. -/
noncomputable def infiniteHeatBath (β : ℝ) (e : Link4D) (f : (Link4D → SU2Mat) → ℝ)
    (ω : Link4D → SU2Mat) : ℝ :=
  tiltExp su2Haar
    (fun u => β * ∑ p ∈ linkIncidentPlaqs4D e, halfReTr (plaqHolonomy4D (Function.update ω e u) p))
    (fun u => f (Function.update ω e u))

/-- Applying `infiniteHeatBath β e` to a `LocalObs4D` yields a `LocalObs4D` supported on
    `f.supp ∪ linkNeighbors4D e`. -/
noncomputable def localHeatBath (β : ℝ) (e : Link4D) (f : LocalObs4D) : LocalObs4D where
  supp := (f.supp.erase e) ∪ linkNeighbors4D e
  toFun := infiniteHeatBath β e f.toFun
  depends_only := by
    intro ω ω' hagree
    unfold infiniteHeatBath
    refine congrArg₂ (tiltExp su2Haar) ?_ ?_
    · funext u
      refine congrArg (β * ·) ?_
      refine Finset.sum_congr rfl fun p hp => ?_
      refine congrArg halfReTr ?_
      unfold plaqHolonomy4D
      have hpt : ∀ k : Fin 4, Function.update ω e u (plaquetteLinks p k) =
          Function.update ω' e u (plaquetteLinks p k) := by
        intro k
        by_cases hke : plaquetteLinks p k = e
        · rw [hke, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hke, Function.update_of_ne hke]
          refine hagree _ (Finset.mem_union_right _ ?_)
          exact (mem_linkNeighbors4D_iff e _).mpr ⟨Ne.symm hke, p, hp, ⟨k, rfl⟩⟩
      rw [hpt 0, hpt 1, hpt 2, hpt 3]
    · funext u
      refine f.depends_only _ _ fun x hx => ?_
      by_cases hxe : x = e
      · rw [hxe, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hxe, Function.update_of_ne hxe]
        exact hagree x (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxe, hx⟩))
  continuous_restrict := by
    intro η
    set S := (f.supp.erase e) ∪ linkNeighbors4D e
    set Λ := insert e S
    have he_in : e ∈ Λ := Finset.mem_insert_self e S
    have hsub_f : f.supp ⊆ Λ := by
      intro x hx
      by_cases hxe : x = e
      · rw [hxe]; exact he_in
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxe, hx⟩))
    -- Express infiniteHeatBath as heatBath on Λ restricted via S → Λ.
    have heq : (fun ω : S → SU2Mat => infiniteHeatBath β e f.toFun (extendBox S η ω)) =
        fun ω : S → SU2Mat =>
          heatBath (boxWilsonAction β Λ η) ⟨e, he_in⟩
            (fun ω' : Λ → SU2Mat => f.toFun (extendBox Λ η ω'))
            (fun x : Λ => if hx : x.1 ∈ S then ω ⟨x.1, hx⟩ else 1) := by
      funext ω
      set ωL : Λ → SU2Mat := fun x => if hx : x.1 ∈ S then ω ⟨x.1, hx⟩ else 1
      -- Show boxWilsonAction β Λ η (update ωL e u) differs from local 6-plaquette action by a constant in u!
      set U_loc : SU2Mat → ℝ := fun u =>
        β * ∑ p ∈ linkIncidentPlaqs4D e,
          halfReTr (plaqHolonomy4D (Function.update (extendBox S η ω) e u) p)
      set c : ℝ := β * ∑ p ∈ (boxPlaqs Λ).filter (fun p => ¬ LinkInPlaquette e p),
        halfReTr (plaqHolonomy4D (extendBox Λ η ωL) p)
      have hact_eq : (fun u => boxWilsonAction β Λ η (Function.update ωL ⟨e, he_in⟩ u)) =
          fun u => U_loc u + c := by
        funext u
        unfold boxWilsonAction U_loc
        rw [← Finset.sum_filter_add_sum_filter_not (boxPlaqs Λ) (fun p => LinkInPlaquette e p)]
        have hfilt : (boxPlaqs Λ).filter (fun p => LinkInPlaquette e p) = linkIncidentPlaqs4D e := by
          ext p
          simp only [Finset.mem_filter, mem_linkIncidentPlaqs4D_iff, and_iff_right_iff_imp]
          intro hpe
          exact Finset.mem_biUnion.mpr
            ⟨e, he_in, (mem_linkIncidentPlaqs4D_iff e p).mpr hpe⟩
        rw [hfilt, mul_add]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine congrArg (β * ·) ?_
          refine Finset.sum_congr rfl fun p hp => ?_
          refine congrArg halfReTr ?_
          unfold plaqHolonomy4D
          have hpt : ∀ k : Fin 4,
              extendBox Λ η (Function.update ωL ⟨e, he_in⟩ u) (plaquetteLinks p k) =
              Function.update (extendBox S η ω) e u (plaquetteLinks p k) := by
            intro k
            by_cases hke : plaquetteLinks p k = e
            · rw [hke, extendBox, dif_pos he_in, Function.update_self, Function.update_self]
            · have hmemS : plaquetteLinks p k ∈ S :=
                Finset.mem_union_right _ ((mem_linkNeighbors4D_iff e _).mpr ⟨Ne.symm hke, p, hp, ⟨k, rfl⟩⟩)
              have hmemL : plaquetteLinks p k ∈ Λ := Finset.mem_insert_of_mem hmemS
              have hneL : (⟨plaquetteLinks p k, hmemL⟩ : Λ) ≠ ⟨e, he_in⟩ :=
                fun heq => hke (congrArg Subtype.val heq)
              rw [extendBox, dif_pos hmemL, Function.update_of_ne hneL]
              dsimp only [ωL]
              rw [dif_pos hmemS, Function.update_of_ne hke, extendBox, dif_pos hmemS]
          rw [hpt 0, hpt 1, hpt 2, hpt 3]
        · refine congrArg (β * ·) ?_
          refine Finset.sum_congr rfl fun p hp => ?_
          have hnot := (Finset.mem_filter.mp hp).2
          refine congrArg halfReTr ?_
          unfold plaqHolonomy4D
          have hpt : ∀ k : Fin 4,
              extendBox Λ η (Function.update ωL ⟨e, he_in⟩ u) (plaquetteLinks p k) =
              extendBox Λ η ωL (plaquetteLinks p k) := by
            intro k
            have hne : plaquetteLinks p k ≠ e := fun hk => hnot ⟨k, hk⟩
            unfold extendBox; split_ifs with hmem
            · exact Function.update_of_ne (fun (heq : (⟨plaquetteLinks p k, hmem⟩ : Λ) = ⟨e, he_in⟩) =>
                hne (congrArg Subtype.val heq)) u ωL
            · rfl
          rw [hpt 0, hpt 1, hpt 2, hpt 3]
      have hf_upd : (fun u => f.toFun (extendBox Λ η (Function.update ωL ⟨e, he_in⟩ u))) =
          fun u => f.toFun (Function.update (extendBox S η ω) e u) := by
        funext u
        refine f.depends_only _ _ fun x hx => ?_
        by_cases hxe : x = e
        · rw [hxe, extendBox, dif_pos he_in, Function.update_self, Function.update_self]
        · have hmemS : x ∈ S := Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxe, hx⟩)
          have hmemL : x ∈ Λ := Finset.mem_insert_of_mem hmemS
          have hneL : (⟨x, hmemL⟩ : Λ) ≠ ⟨e, he_in⟩ :=
            fun heq => hxe (congrArg Subtype.val heq)
          rw [extendBox, dif_pos hmemL, Function.update_of_ne hneL]
          dsimp only [ωL]
          rw [dif_pos hmemS, Function.update_of_ne hxe, extendBox, dif_pos hmemS]
      unfold heatBath infiniteHeatBath tiltExp
      rw [hact_eq, hf_upd]
      simp_rw [tiltDensity_add_const su2Haar c]
      rfl
    rw [heq]
    refine (continuous_heatBath (continuous_boxWilsonAction β Λ η) (f.continuous_on_box hsub_f η)
      ⟨e, he_in⟩).comp (continuous_pi fun x => ?_)
    split_ifs with hx
    · exact continuous_apply (⟨x.1, hx⟩ : S)
    · exact continuous_const

/-- **DLR Consistency of `infiniteVolumeWilsonExp`:**
    For `0 ≤ β < Real.artanh (1/18)`, every link `e : Link4D`, and every local observable `f`:
    `infiniteVolumeWilsonExp β (localHeatBath β e f) = infiniteVolumeWilsonExp β f`. -/
theorem infiniteVolumeWilsonExp_dlr_consistent
    {β : ℝ} (hβ0 : 0 ≤ β) (hβlt : β < su2SharpDobrushinThreshold)
    (e : Link4D) (f : LocalObs4D) :
    infiniteVolumeWilsonExp β (localHeatBath β e f) = infiniteVolumeWilsonExp β f := by
  have ht1 := tendsto_infiniteVolumeWilsonExp hβ0 hβlt (localHeatBath β e f) (fun _ _ => 1)
  have ht2 := tendsto_infiniteVolumeWilsonExp hβ0 hβlt f (fun _ _ => 1)
  obtain ⟨R, hR⟩ := exists_radius_of_finset (insert e ((localHeatBath β e f).supp ∪ f.supp))
  -- For all n ≥ R, cubeBox n contains e, f.supp, and all 18 neighbors of e, so
  -- boxWilsonExp β (cubeBox n) 1 (localHeatBath β e f) = boxWilsonExp β (cubeBox n) 1 f!
  have hev : ∀ᶠ n in atTop,
      boxWilsonExp β (cubeBox n) (fun _ => 1) (localHeatBath β e f).toFun =
      boxWilsonExp β (cubeBox n) (fun _ => 1) f.toFun := by
    refine Filter.eventually_atTop.mpr ⟨R, fun n hn => ?_⟩
    set Λ := cubeBox n
    have he_in : e ∈ Λ := cubeBox_mono hn (hR (Finset.mem_insert_self _ _))
    have hsub_f : f.supp ⊆ Λ := fun x hx =>
      cubeBox_mono hn (hR (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)))
    have hsub_nbr : linkNeighbors4D e ⊆ Λ := fun x hx =>
      cubeBox_mono hn (hR (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_union_right _ hx))))
    unfold boxWilsonExp
    have hhb : (fun ω : Λ → SU2Mat => (localHeatBath β e f).toFun (extendBox Λ (fun _ => 1) ω)) =
        heatBath (boxWilsonAction β Λ (fun _ => 1)) ⟨e, he_in⟩
          (fun ω : Λ → SU2Mat => f.toFun (extendBox Λ (fun _ => 1) ω)) := by
      funext ω
      change infiniteHeatBath β e f.toFun (extendBox Λ (fun _ => 1) ω) = _
      set U_loc : SU2Mat → ℝ := fun u =>
        β * ∑ p ∈ linkIncidentPlaqs4D e,
          halfReTr (plaqHolonomy4D (Function.update (extendBox Λ (fun _ => 1) ω) e u) p)
      set c : ℝ := β * ∑ p ∈ (boxPlaqs Λ).filter (fun p => ¬ LinkInPlaquette e p),
        halfReTr (plaqHolonomy4D (extendBox Λ (fun _ => 1) ω) p)
      have hact_eq : (fun u => boxWilsonAction β Λ (fun _ => 1) (Function.update ω ⟨e, he_in⟩ u)) =
          fun u => U_loc u + c := by
        funext u
        unfold boxWilsonAction U_loc
        rw [← Finset.sum_filter_add_sum_filter_not (boxPlaqs Λ) (fun p => LinkInPlaquette e p)]
        have hfilt : (boxPlaqs Λ).filter (fun p => LinkInPlaquette e p) = linkIncidentPlaqs4D e := by
          ext p
          simp only [Finset.mem_filter, mem_linkIncidentPlaqs4D_iff, and_iff_right_iff_imp]
          intro hpe
          exact Finset.mem_biUnion.mpr ⟨e, he_in, (mem_linkIncidentPlaqs4D_iff e p).mpr hpe⟩
        rw [hfilt, mul_add]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine congrArg (β * ·) ?_
          refine Finset.sum_congr rfl fun p hp => ?_
          refine congrArg halfReTr ?_; unfold plaqHolonomy4D
          have hpt : ∀ k : Fin 4,
              extendBox Λ (fun _ => 1) (Function.update ω ⟨e, he_in⟩ u) (plaquetteLinks p k) =
              Function.update (extendBox Λ (fun _ => 1) ω) e u (plaquetteLinks p k) := by
            intro k
            by_cases hke : plaquetteLinks p k = e
            · simp [hke, extendBox, he_in]
            · have hmem : plaquetteLinks p k ∈ Λ :=
                hsub_nbr ((mem_linkNeighbors4D_iff e _).mpr ⟨Ne.symm hke, p, hp, ⟨k, rfl⟩⟩)
              simp [extendBox, hmem, hke]
          rw [hpt 0, hpt 1, hpt 2, hpt 3]
        · refine congrArg (β * ·) ?_
          refine Finset.sum_congr rfl fun p hp => ?_
          have hnot := (Finset.mem_filter.mp hp).2
          refine congrArg halfReTr ?_; unfold plaqHolonomy4D
          have hpt : ∀ k : Fin 4,
              extendBox Λ (fun _ => 1) (Function.update ω ⟨e, he_in⟩ u) (plaquetteLinks p k) =
              extendBox Λ (fun _ => 1) ω (plaquetteLinks p k) := by
            intro k
            have hne : plaquetteLinks p k ≠ e := fun hk => hnot ⟨k, hk⟩
            unfold extendBox; split_ifs with hmem
            · exact Function.update_of_ne (fun (heq : (⟨plaquetteLinks p k, hmem⟩ : Λ) = ⟨e, he_in⟩) =>
                hne (congrArg Subtype.val heq)) u ω
            · rfl
          rw [hpt 0, hpt 1, hpt 2, hpt 3]
      have hf_upd : (fun u => f.toFun (extendBox Λ (fun _ => 1) (Function.update ω ⟨e, he_in⟩ u))) =
          fun u => f.toFun (Function.update (extendBox Λ (fun _ => 1) ω) e u) := by
        funext u
        refine f.depends_only _ _ fun x hx => ?_
        by_cases hxe : x = e
        · simp [hxe, extendBox, he_in]
        · have hmem : x ∈ Λ := hsub_f hx
          simp [extendBox, hmem, hxe]
      unfold heatBath infiniteHeatBath tiltExp
      rw [hact_eq, hf_upd]
      simp_rw [tiltDensity_add_const su2Haar c]
      rfl
    rw [hhb]
    exact fvGibbsExp_heatBath (continuous_boxWilsonAction β Λ (fun _ => 1))
      (f.continuous_on_box hsub_f (fun _ => 1)) ⟨e, he_in⟩
  exact tendsto_nhds_unique (ht1.congr' hev) ht2

/-- **DLR Uniqueness Theorem (`0 ≤ β < Real.artanh (1/18)`):**
    ANY infinite-volume expectation `E_alt : LocalObs4D → ℝ` that is compatible with the
    finite-volume Wilson specification (i.e., for every box `Λ ⊇ f.supp`, `E_alt f` lies in the
    closed convex hull of `{ boxWilsonExp β Λ η f.toFun | η }`, as holds for every DLR Gibbs
    measure via `μ(f) = ∫ γ_Λ(f | η) dμ(η)`) MUST equal `infiniteVolumeWilsonExp β f`! -/
theorem infiniteVolumeWilsonExp_dlr_unique
    {β : ℝ} (hβ0 : 0 ≤ β) (hβlt : β < su2SharpDobrushinThreshold)
    (E_alt : LocalObs4D → ℝ)
    (hDLR : ∀ (f : LocalObs4D) (Λ : Finset Link4D), f.supp ⊆ Λ →
      (∃ η_lo : Link4D → SU2Mat, boxWilsonExp β Λ η_lo f.toFun ≤ E_alt f) ∧
      (∃ η_hi : Link4D → SU2Mat, E_alt f ≤ boxWilsonExp β Λ η_hi f.toFun))
    (f : LocalObs4D) :
    E_alt f = infiniteVolumeWilsonExp β f := by
  obtain ⟨R, hR⟩ := exists_radius_of_finset f.supp
  set ρ := 18 * Real.tanh β
  obtain ⟨hρ0, hρ1⟩ := su2_sharp_dobrushin_contraction hβ0 hβlt
  have ht := tendsto_infiniteVolumeWilsonExp hβ0 hβlt f (fun _ _ => 1)
  have hle_n : ∀ n : ℕ, R + 1 ≤ n →
      |E_alt f - boxWilsonExp β (cubeBox n) (fun _ => 1) f.toFun| ≤
        localOscNorm f * (ρ ^ (n - R - 1) / (1 - ρ)) := by
    intro n hn
    have hsub : f.supp ⊆ cubeBox n := hR.trans (cubeBox_mono (by omega))
    obtain ⟨⟨η_lo, hlo⟩, ⟨η_hi, hhi⟩⟩ := hDLR f (cubeBox n) hsub
    have h1 := box_wilson_bc_insensitivity hβ0 hβlt f hsub
      (fun i hi j hj => dist_to_innerBoundary_cubeBox (hR hi) hj) η_lo (fun _ => 1)
    have h2 := box_wilson_bc_insensitivity hβ0 hβlt f hsub
      (fun i hi j hj => dist_to_innerBoundary_cubeBox (hR hi) hj) η_hi (fun _ => 1)
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  have htend0 : Tendsto (fun n : ℕ => localOscNorm f * (ρ ^ (n - R - 1) / (1 - ρ))) atTop (𝓝 0) := by
    have hshift : Tendsto (fun n : ℕ => n - R - 1) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b; exact ⟨b + R + 1, fun a ha => by omega⟩
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp hshift
    simpa [Function.comp_def] using (h1.div_const (1 - ρ)).const_mul (localOscNorm f)
  have hdiff_tend : Tendsto (fun n => |E_alt f - boxWilsonExp β (cubeBox n) (fun _ => 1) f.toFun|)
      atTop (𝓝 |E_alt f - infiniteVolumeWilsonExp β f|) :=
    (tendsto_const_nhds.sub ht).abs
  have hle0 : |E_alt f - infiniteVolumeWilsonExp β f| ≤ 0 :=
    le_of_tendsto_of_tendsto hdiff_tend htend0 (Filter.eventually_atTop.mpr ⟨R + 1, hle_n⟩)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

end ThermodynamicLimitDLR

-- ============================================================================
-- Kernel Axiom Audits (standard axioms only: propext, Classical.choice, Quot.sound)
-- ============================================================================

#print axioms abs_setIntegral_tiltDensity_sub_le_tv
#print axioms boltzmannTV_attained
#print axioms boltzmann_tv_le_tanh_quarter_osc
#print axioms boltzmann_exp_diff_le_osc_mul_tanh
#print axioms su2_dobrushin_thresholds_strict_comparison
#print axioms su2_sharp_dobrushin_contraction
#print axioms torus_distinct_links_share_at_most_one_plaq
#print axioms torus_neighbor_links_card_eq_18
#print axioms isProbabilityMeasure_fvGibbsMeasure
#print axioms fvGibbsExp_heatBath
#print axioms torus_heatBath_dobrushin_comparison
#print axioms resolvent_eq_one_add_mul
#print axioms resolvent_tail_row_sum_le
#print axioms dobrushin_comparison_gibbsExp
#print axioms dobrushin_covariance_ineq
#print axioms torus_wilson_uniform_exp_decay_cov
#print axioms box_wilson_bc_insensitivity
#print axioms box_wilson_nested_comparison
#print axioms box_wilson_cauchy_and_unique_limit
#print axioms infiniteVolumeWilsonExp_dlr_consistent
#print axioms infiniteVolumeWilsonExp_dlr_unique

end MathIR.YM.CanonicalStrongCouplingMixing
