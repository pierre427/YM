/-
  MathIR/YM/WilsonTransferOperatorBridge.lean
  -------------------------------------------
  Physical Finite-Volume Euclidean Wilson Transfer Operator on `L²(Ω₀, μ₀)` &
  Uniform-in-Volume Temporal Correlation Decay Bridge (Priority C).

  `scope: "exploratory_research"` — Lean 4.32.0 + Mathlib, zero `sorryAx`,
  zero custom axioms, standard axioms `[propext, Classical.choice, Quot.sound]` only.

  What IS formally constructed and proved in this module:
    1. **Physical Temporal-Gauge Wilson Transfer Operator (`wilsonTransferOp`):**
       On any finite-measure time-slice configuration space `(Ω₀, μ₀)` (modeling
       e.g. `SU(2)^|E_slice|` with normalized product Haar measure) and any
       bounded measurable kernel `K : BoundedMeasurableKernel Ω₀`, constructs
       the actual integral transfer operator on `BoundedMeasurableObs Ω₀`:
         `(wilsonTransferOp μ₀ K f) x := ∫ y, K x y * f y ∂μ₀`,
       proving measurability, uniform boundedness, linearity, and:
       - `wilsonTransferOp_selfAdjoint`: self-adjointness in `L²(Ω₀, μ₀)` via
         Fubini (`MeasureTheory.integral_integral_swap` through `osKernelPairing_symm`).
       - `wilsonTransferOp_pos`: operator positivity `0 ≤ ∫ x, f x * (T f) x ∂μ₀`
         for any reflection-positive kernel, directly instantiated on the physical
         Wilson Boltzmann kernel
         `wilsonBoltzmannKernel S_sp c B x y = exp(S_sp(x)/2 + S_sp(y)/2 + ∑_j c_j B_j(x) B_j(y))`
         via `OsterwalderSeiler.osterwalder_seiler_boltzmann_reflection_positive`.
       - `wilsonTransferOp_l2_bound`: Hilbert–Schmidt `L²` boundedness
         `∫ x, ((T f) x)^2 ∂μ₀ ≤ (∫ x, ∫ y, (K x y)^2 ∂μ₀ ∂μ₀) * ∫ y, (f y)^2 ∂μ₀`
         via Bochner Cauchy–Schwarz.
    2. **Completed Hilbert-Space Transfer Operator (`wilsonTransferOpHilbert`):**
       Packages `L²(Ω₀, μ₀)` as `SliceL2 μ₀ := OSHilbert (l2OSForm μ₀)` and
       constructs `wilsonTransferOpHilbert μ₀ K : SliceL2 μ₀ →L[ℝ] SliceL2 μ₀`
       with verified self-adjointness, Hilbert–Schmidt operator-norm bound, and
       positivity on all of `SliceL2 μ₀`.
    3. **Physical Temporal Correlation Decay & Rayleigh Gap Equivalence:**
       On any real inner product space `H` with symmetric positive semidefinite
       transfer operator `T : H →L[ℝ] H`, normalized ground state `ω` (`‖ω‖ = 1`,
       `T ω = λ₀ • ω`, `0 < λ₀`), and vacuum-orthogonal spectral gap `m > 0`:
       - `connCorr_eq_normalized_diff`: exact connected two-point identity
         `connCorr T λ₀ ω t f g = ⟪f, (T^[t]) g⟫ / λ₀^t - ⟪ω, f⟫ * ⟪ω, g⟫`.
       - `transfer_correlator_exp_decay` & `transfer_correlator_exp_decay_uniform`:
         `|connCorr T λ₀ ω t f g| ≤ exp(-m * t) * ‖f - ⟪ω, f⟫ • ω‖ * ‖g - ⟪ω, g⟫ • ω‖`,
         strictly uniform in spatial volume `L` whenever `m` is uniform in `L`.
       - `transfer_ratio_le_exp_neg_gap` & `transfer_contraction_iff_rayleigh_psd`:
         exact equivalence between vacuum-orthogonal norm contraction
         `‖T g‖ ≤ exp(-m) * λ₀ * ‖g‖` and the Rayleigh bound
         `⟪g, T g⟫ ≤ exp(-m) * λ₀ * ‖g‖^2` for symmetric PSD transfer operators
         (reusing `DobrushinUniformVolumePoincare.spectral_contraction_of_poincare_pos`),
         together with explicit converse gap-failure theorems
         (`no_uniform_gap_of_contraction_failure`, `no_uniform_gap_of_rayleigh_gt`).
       - `wilsonBoltzmannTransferOpHilbert_correlator_exp_decay`: end-to-end
         instantiation on the constructed physical Wilson Boltzmann transfer
         operator `wilsonTransferOpHilbert μ₀ (wilsonBoltzmannKernel S_sp c B)`.

  Alignment note (2026-12-03): "physical" Wilson kernel means the generic
  Osterwalder–Seiler form `exp(S_sp(x)/2 + S_sp(y)/2 + Σ_j c_j B_j(x) B_j(y))` with `c_j ≥ 0`
  on an abstract finite-measure slice `(Ω₀, μ₀)`; `S_sp`, `c`, `B` are free. It is never
  instantiated here with `SU(2)` slice data. (In temporal gauge the 4D `SU(2)` temporal
  plaquette term `β · halfTr(U_x U_y⁻¹) = β Σ_{a<4} U_x^a U_y^a` does have this form with
  `c_j = β` and `B_j` the quaternion components, but that is not formalised.) The decay
  theorems take the ground state `ω`, `lam₀` and the gap `m` (`hGap` / `hRay`) as
  hypotheses.

  `what_it_does_not_establish`:
    - Does NOT prove existence/uniqueness of the Perron–Frobenius ground state `ω`
      or derive a strictly positive, volume-uniform spectral gap `m > 0` for the
      4D `SU(2)` Wilson transfer operator at arbitrary coupling `β > 0`.
    - Does NOT construct the thermodynamic limit (`L → ∞`), continuum scaling
      limit (`a ↓ 0`), or Euclidean invariance (OS-2).
    - Does NOT establish equivalence between a Monte Carlo Glauber spectral gap
      and the physical Euclidean transfer-operator spectral gap.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/`
      runtime code.
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import MathIR.YM.OsterwalderSeilerReflectionPositivityBridge
import MathIR.YM.DobrushinUniformVolumePoincareBridge

open scoped BigOperators RealInnerProductSpace
open MeasureTheory Filter
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.DobrushinUniformVolumePoincare

namespace MathIR.YM.WilsonTransferOperator

-- ============================================================================
-- 1. Physical Temporal-Gauge Wilson Transfer Operator on `BoundedMeasurableObs`
-- ============================================================================

section IntegralTransferOperator

variable {Ω₀ : Type*} [MeasurableSpace Ω₀]

/-- The actual finite-volume Euclidean integral transfer operator on a time-slice
    configuration space `(Ω₀, μ₀)` induced by a bounded measurable kernel `K`:
    `(wilsonTransferOp μ₀ K f) x := ∫ y, K x y * f y ∂μ₀`. -/
noncomputable def wilsonTransferOp (μ₀ : Measure Ω₀) [IsFiniteMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) (f : BoundedMeasurableObs Ω₀) :
    BoundedMeasurableObs Ω₀ where
  toFun := fun x => ∫ y, K x y * f y ∂μ₀
  measurable' := by
    have hprod : Measurable (fun p : Ω₀ × Ω₀ => K p.1 p.2 * f p.2) :=
      K.measurable'.mul (f.measurable'.comp measurable_snd)
    exact hprod.stronglyMeasurable.integral_prod_right'.measurable
  bounded' := by
    rcases K.nonneg_bound with ⟨MK, hMK0, hMK⟩
    rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
    refine ⟨MK * Mf * (μ₀ Set.univ).toReal, fun x => ?_⟩
    calc
      |∫ y, K x y * f y ∂μ₀|
          = ‖∫ y, K x y * f y ∂μ₀‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, ‖K x y * f y‖ ∂μ₀ := norm_integral_le_integral_norm _
      _ ≤ ∫ _y, (MK * Mf) ∂μ₀ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const _) (Eventually.of_forall fun y => ?_)
            change |K x y * f y| ≤ MK * Mf
            rw [abs_mul]
            exact mul_le_mul (hMK x y) (hMf y) (abs_nonneg _) hMK0
      _ = MK * Mf * (μ₀ Set.univ).toReal := by
            rw [integral_const, smul_eq_mul, mul_comm]
            rfl

@[simp]
lemma wilsonTransferOp_apply (μ₀ : Measure Ω₀) [IsFiniteMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) (f : BoundedMeasurableObs Ω₀) (x : Ω₀) :
    (wilsonTransferOp μ₀ K f) x = ∫ y, K x y * f y ∂μ₀ :=
  rfl

/-- Integrability of the kernel-observable slice `y ↦ K x y * f y`. -/
lemma kernel_mul_obs_integrable (μ₀ : Measure Ω₀) [IsFiniteMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) (f : BoundedMeasurableObs Ω₀) (x : Ω₀) :
    Integrable (fun y => K x y * f y) μ₀ := by
  have heq : (fun y => K x y * f y) = fun y => (1 : BoundedMeasurableObs Ω₀) x * f y * K x y := by
    ext y
    simp only [BoundedMeasurableObs.coe_one, one_mul]
    ring
  rw [heq]
  exact K.integrable_right μ₀ 1 f x

/-- Linearity of `wilsonTransferOp` as an `ℝ`-linear endomorphism of `BoundedMeasurableObs Ω₀`. -/
noncomputable def wilsonTransferOpLinear (μ₀ : Measure Ω₀) [IsFiniteMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) :
    BoundedMeasurableObs Ω₀ →ₗ[ℝ] BoundedMeasurableObs Ω₀ where
  toFun := wilsonTransferOp μ₀ K
  map_add' := fun f g => by
    ext x
    simp only [wilsonTransferOp_apply, BoundedMeasurableObs.coe_add]
    have hfun : (fun y => K x y * (f y + g y)) = fun y => K x y * f y + K x y * g y := by
      ext y; ring
    rw [hfun, integral_add (kernel_mul_obs_integrable μ₀ K f x)
      (kernel_mul_obs_integrable μ₀ K g x)]
  map_smul' := fun c f => by
    ext x
    simp only [wilsonTransferOp_apply, BoundedMeasurableObs.coe_smul, RingHom.id_apply]
    have hfun : (fun y => K x y * (c * f y)) = fun y => c * (K x y * f y) := by
      ext y; ring
    rw [hfun, integral_const_mul]

/-- Exact identification between the `L²(Ω₀, μ₀)` pairing `⟨f, T g⟩` and the
    Osterwalder–Seiler reflection pairing `osKernelPairing μ₀ K f g`. -/
theorem wilsonTransferOp_pairing_eq (μ₀ : Measure Ω₀) [IsFiniteMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) (f g : BoundedMeasurableObs Ω₀) :
    (∫ x, f x * (wilsonTransferOp μ₀ K g) x ∂μ₀) = osKernelPairing μ₀ K f g := by
  unfold osKernelPairing
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [wilsonTransferOp_apply, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  ring

/-- **Self-Adjointness of the Wilson Transfer Operator (`wilsonTransferOp_selfAdjoint`):**
    For any symmetric bounded measurable kernel `K(x, y) = K(y, x)`,
    `∫ x, f x * (T g) x ∂μ₀ = ∫ x, (T f) x * g x ∂μ₀` via Fubini's theorem
    (`MeasureTheory.integral_integral_swap` through `osKernelPairing_symm`). -/
theorem wilsonTransferOp_selfAdjoint (μ₀ : Measure Ω₀) [IsFiniteMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) (hSymm : ∀ x y : Ω₀, K x y = K y x)
    (f g : BoundedMeasurableObs Ω₀) :
    (∫ x, f x * (wilsonTransferOp μ₀ K g) x ∂μ₀) =
      ∫ x, (wilsonTransferOp μ₀ K f) x * g x ∂μ₀ := by
  have hrhs : (∫ x, (wilsonTransferOp μ₀ K f) x * g x ∂μ₀) =
      ∫ x, g x * (wilsonTransferOp μ₀ K f) x ∂μ₀ :=
    integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  rw [hrhs, wilsonTransferOp_pairing_eq, wilsonTransferOp_pairing_eq]
  exact osKernelPairing_symm μ₀ K hSymm f g

/-- **Positivity of the Transfer Operator (`wilsonTransferOp_pos`):**
    Any reflection-positive kernel `K` induces a positive semidefinite transfer
    operator `0 ≤ ∫ x, f x * (T f) x ∂μ₀`. -/
theorem wilsonTransferOp_pos (μ₀ : Measure Ω₀) [IsFiniteMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) (hRP : IsReflectionPositive μ₀ K)
    (f : BoundedMeasurableObs Ω₀) :
    0 ≤ ∫ x, f x * (wilsonTransferOp μ₀ K f) x ∂μ₀ := by
  rw [wilsonTransferOp_pairing_eq]
  exact hRP f

/-- Elementary Bochner Cauchy–Schwarz inequality for square-integrable real functions:
    `(∫ y, a y * b y ∂μ₀)^2 ≤ (∫ y, (a y)^2 ∂μ₀) * (∫ y, (b y)^2 ∂μ₀)`. -/
lemma integral_mul_sq_le (μ₀ : Measure Ω₀) {a b : Ω₀ → ℝ}
    (ha2 : Integrable (fun y => (a y) ^ 2) μ₀)
    (hb2 : Integrable (fun y => (b y) ^ 2) μ₀)
    (hab : Integrable (fun y => a y * b y) μ₀) :
    (∫ y, a y * b y ∂μ₀) ^ 2 ≤ (∫ y, (a y) ^ 2 ∂μ₀) * (∫ y, (b y) ^ 2 ∂μ₀) := by
  set A : ℝ := ∫ y, (a y) ^ 2 ∂μ₀
  set B : ℝ := ∫ y, a y * b y ∂μ₀
  set C : ℝ := ∫ y, (b y) ^ 2 ∂μ₀
  have hquad : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C := by
    intro t
    have h0 : 0 ≤ ∫ y, (a y + t * b y) ^ 2 ∂μ₀ :=
      integral_nonneg fun y => sq_nonneg _
    have hexp : (fun y => (a y + t * b y) ^ 2) =
        fun y => (a y) ^ 2 + (2 * t) * (a y * b y) + t ^ 2 * (b y) ^ 2 := by
      ext y; ring
    have h1 : Integrable (fun y => (a y) ^ 2 + (2 * t) * (a y * b y)) μ₀ :=
      ha2.add (hab.const_mul (2 * t))
    have h2 : Integrable (fun y => t ^ 2 * (b y) ^ 2) μ₀ :=
      hb2.const_mul (t ^ 2)
    rw [hexp, integral_add h1 h2, integral_add ha2 (hab.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at h0
    exact h0
  have hC_nn : 0 ≤ C := integral_nonneg fun y => sq_nonneg _
  rcases eq_or_lt_of_le hC_nn with hC0 | hCpos
  · have hB0 : B = 0 := by
      by_contra hne
      have ht := hquad (-(A + 1) / (2 * B))
      rw [← hC0, mul_zero, add_zero] at ht
      have hcancel : 2 * (-(A + 1) / (2 * B)) * B = -(A + 1) := by
        field_simp [hne]
      linarith
    rw [hB0, ← hC0]
    norm_num
  · have ht := hquad (-B / C)
    have hsimp : A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = (A * C - B ^ 2) / C := by
      field_simp [ne_of_gt hCpos]
      ring
    rw [hsimp] at ht
    have hmul := mul_nonneg ht (le_of_lt hCpos)
    rw [div_mul_cancel₀ _ (ne_of_gt hCpos)] at hmul
    linarith

/-- **Hilbert–Schmidt `L²` Boundedness (`wilsonTransferOp_l2_bound`):**
    `∫ x, ((T f) x)^2 ∂μ₀ ≤ (∫ x, ∫ y, (K x y)^2 ∂μ₀ ∂μ₀) * ∫ y, (f y)^2 ∂μ₀`. -/
theorem wilsonTransferOp_l2_bound (μ₀ : Measure Ω₀) [IsFiniteMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) (f : BoundedMeasurableObs Ω₀) :
    (∫ x, ((wilsonTransferOp μ₀ K f) x) ^ 2 ∂μ₀) ≤
      (∫ x, ∫ y, (K x y) ^ 2 ∂μ₀ ∂μ₀) * ∫ y, (f y) ^ 2 ∂μ₀ := by
  have hf2_int : Integrable (fun y => (f y) ^ 2) μ₀ := (f.pow 2).integrable μ₀
  have hK2_int_prod : Integrable (Function.uncurry fun x y => (K x y) ^ 2) (μ₀.prod μ₀) := by
    rcases K.nonneg_bound with ⟨MK, _, hMK⟩
    have hmeas : Measurable (Function.uncurry fun x y => (K x y) ^ 2) :=
      K.measurable'.pow_const 2
    refine Integrable.of_bound hmeas.aestronglyMeasurable (MK ^ 2) (Eventually.of_forall fun p => ?_)
    change |(K p.1 p.2) ^ 2| ≤ MK ^ 2
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hMK p.1 p.2) 2
  have hK2_outer : Integrable (fun x => ∫ y, (K x y) ^ 2 ∂μ₀) μ₀ :=
    hK2_int_prod.integral_prod_left
  have hTf2_int : Integrable (fun x => ((wilsonTransferOp μ₀ K f) x) ^ 2) μ₀ :=
    ((wilsonTransferOp μ₀ K f).pow 2).integrable μ₀
  have hpt : ∀ x : Ω₀,
      ((wilsonTransferOp μ₀ K f) x) ^ 2 ≤
        (∫ y, (K x y) ^ 2 ∂μ₀) * (∫ y, (f y) ^ 2 ∂μ₀) := by
    intro x
    have hK2x : Integrable (fun y => (K x y) ^ 2) μ₀ := by
      rcases K.nonneg_bound with ⟨MK, _, hMK⟩
      have hmeas : Measurable (fun y => (K x y) ^ 2) :=
        (K.measurable'.comp (measurable_const.prodMk measurable_id)).pow_const 2
      refine Integrable.of_bound hmeas.aestronglyMeasurable (MK ^ 2)
        (Eventually.of_forall fun y => ?_)
      change |(K x y) ^ 2| ≤ MK ^ 2
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hMK x y) 2
    exact integral_mul_sq_le μ₀ hK2x hf2_int (kernel_mul_obs_integrable μ₀ K f x)
  calc
    ∫ x, ((wilsonTransferOp μ₀ K f) x) ^ 2 ∂μ₀
        ≤ ∫ x, (∫ y, (K x y) ^ 2 ∂μ₀) * (∫ y, (f y) ^ 2 ∂μ₀) ∂μ₀ :=
          integral_mono hTf2_int (hK2_outer.mul_const _) hpt
    _ = (∫ x, ∫ y, (K x y) ^ 2 ∂μ₀ ∂μ₀) * ∫ y, (f y) ^ 2 ∂μ₀ :=
          integral_mul_const _ _

-- ============================================================================
-- 1b. Direct Instantiation on the Physical Wilson Boltzmann Kernel
-- ============================================================================

/-- Half-slice spatial action weight `S_plus = -(1/2) S_sp`, matching
    `exp(-S_plus(x) - S_plus(y)) = exp(S_sp(x)/2 + S_sp(y)/2)`. -/
noncomputable def wilsonSpatialHalfAction (S_sp : BoundedMeasurableObs Ω₀) :
    BoundedMeasurableObs Ω₀ :=
  (-(1 / 2 : ℝ)) • S_sp

/-- The physical temporal-gauge Wilson Boltzmann transfer kernel:
    `K_W(x, y) = exp(S_sp(x)/2 + S_sp(y)/2 + ∑_j c_j B_j(x) B_j(y))`,
    instantiated directly from `OsterwalderSeiler.boltzmannKernelBM` with zero
    duplication. -/
noncomputable def wilsonBoltzmannKernel {m : ℕ} (S_sp : BoundedMeasurableObs Ω₀)
    (c : Fin m → ℝ) (B : Fin m → BoundedMeasurableObs Ω₀) :
    BoundedMeasurableKernel Ω₀ :=
  boltzmannKernelBM (wilsonSpatialHalfAction S_sp) c B

theorem wilsonBoltzmannKernel_apply {m : ℕ} (S_sp : BoundedMeasurableObs Ω₀)
    (c : Fin m → ℝ) (B : Fin m → BoundedMeasurableObs Ω₀) (x y : Ω₀) :
    wilsonBoltzmannKernel S_sp c B x y =
      Real.exp (S_sp x / 2 + S_sp y / 2 + ∑ i : Fin m, c i * B i x * B i y) := by
  change boltzmannKernel (wilsonSpatialHalfAction S_sp) c (fun i => B i) x y = _
  unfold boltzmannKernel wilsonSpatialHalfAction
  congr 1
  simp only [BoundedMeasurableObs.coe_smul]
  ring

theorem wilsonBoltzmannKernel_symm {m : ℕ} (S_sp : BoundedMeasurableObs Ω₀)
    (c : Fin m → ℝ) (B : Fin m → BoundedMeasurableObs Ω₀) (x y : Ω₀) :
    wilsonBoltzmannKernel S_sp c B x y = wilsonBoltzmannKernel S_sp c B y x :=
  boltzmannKernel_symm (wilsonSpatialHalfAction S_sp) c (fun i => B i) x y

/-- Self-adjointness of the physical Wilson Boltzmann transfer operator. -/
theorem wilsonBoltzmannTransferOp_selfAdjoint (μ₀ : Measure Ω₀) [IsFiniteMeasure μ₀]
    (S_sp : BoundedMeasurableObs Ω₀) {m : ℕ} (c : Fin m → ℝ)
    (B : Fin m → BoundedMeasurableObs Ω₀) (f g : BoundedMeasurableObs Ω₀) :
    (∫ x, f x * (wilsonTransferOp μ₀ (wilsonBoltzmannKernel S_sp c B) g) x ∂μ₀) =
      ∫ x, (wilsonTransferOp μ₀ (wilsonBoltzmannKernel S_sp c B) f) x * g x ∂μ₀ :=
  wilsonTransferOp_selfAdjoint μ₀ (wilsonBoltzmannKernel S_sp c B)
    (wilsonBoltzmannKernel_symm S_sp c B) f g

/-- **Physical Boltzmann Reflection Positivity → Transfer Operator Positivity:**
    Directly discharges positivity of the temporal-gauge Wilson transfer operator
    from `OsterwalderSeiler.osterwalder_seiler_boltzmann_reflection_positive`. -/
theorem wilsonBoltzmannTransferOp_pos (μ₀ : Measure Ω₀) [IsFiniteMeasure μ₀]
    (S_sp : BoundedMeasurableObs Ω₀) {m : ℕ} (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
    (B : Fin m → BoundedMeasurableObs Ω₀) (f : BoundedMeasurableObs Ω₀) :
    0 ≤ ∫ x, f x * (wilsonTransferOp μ₀ (wilsonBoltzmannKernel S_sp c B) f) x ∂μ₀ :=
  wilsonTransferOp_pos μ₀ (wilsonBoltzmannKernel S_sp c B)
    (osterwalder_seiler_boltzmann_reflection_positive μ₀ (wilsonSpatialHalfAction S_sp) c hc B) f

end IntegralTransferOperator

-- ============================================================================
-- 2. Completed Hilbert-Space Wilson Transfer Operator on `L²(Ω₀, μ₀)`
-- ============================================================================

section HilbertSpaceTransferOperator

variable {Ω₀ : Type*} [MeasurableSpace Ω₀]

/-- `L²(Ω₀, μ₀)` inner product on `BoundedMeasurableObs Ω₀` packaged as an `OSForm`,
    so `OSHilbert (l2OSForm μ₀)` is the completed real Hilbert space `L²(Ω₀, μ₀)`. -/
noncomputable def l2OSForm (μ₀ : Measure Ω₀) [IsFiniteMeasure μ₀] :
    OSForm (BoundedMeasurableObs Ω₀) where
  B :=
    { toFun := fun f =>
        { toFun := fun g => ∫ x, f x * g x ∂μ₀
          map_add' := fun g₁ g₂ => by
            have hfun : (fun x => f x * (g₁ + g₂) x) = fun x => (f * g₁) x + (f * g₂) x := by
              ext x; change f x * (g₁ x + g₂ x) = f x * g₁ x + f x * g₂ x; ring
            rw [hfun]
            exact integral_add ((f * g₁).integrable μ₀) ((f * g₂).integrable μ₀)
          map_smul' := fun r g => by
            simp only [RingHom.id_apply, smul_eq_mul]
            have hfun : (fun x => f x * (r • g) x) = fun x => r * (f x * g x) := by
              ext x; change f x * (r * g x) = _; ring
            rw [hfun, integral_const_mul] }
      map_add' := fun f₁ f₂ => by
        apply LinearMap.ext; intro g
        change (∫ x, (f₁ + f₂) x * g x ∂μ₀) = (∫ x, (f₁ * g) x ∂μ₀) + ∫ x, (f₂ * g) x ∂μ₀
        have hfun : (fun x => (f₁ + f₂) x * g x) = fun x => (f₁ * g) x + (f₂ * g) x := by
          ext x; change (f₁ x + f₂ x) * g x = f₁ x * g x + f₂ x * g x; ring
        rw [hfun]
        exact integral_add ((f₁ * g).integrable μ₀) ((f₂ * g).integrable μ₀)
      map_smul' := fun r f => by
        apply LinearMap.ext; intro g
        change (∫ x, (r • f) x * g x ∂μ₀) = r * ∫ x, f x * g x ∂μ₀
        have hfun : (fun x => (r • f) x * g x) = fun x => r * (f x * g x) := by
          ext x; change (r * f x) * g x = _; ring
        rw [hfun, integral_const_mul] }
  symm := fun f g => integral_congr_ae (Eventually.of_forall fun x => mul_comm (f x) (g x))
  nonneg := fun f => integral_nonneg fun x => mul_self_nonneg (f x)

/-- The completed real time-slice Hilbert space `L²(Ω₀, μ₀)`. -/
abbrev SliceL2 (μ₀ : Measure Ω₀) [IsFiniteMeasure μ₀] :=
  OSHilbert (l2OSForm μ₀)

/-- Hilbert–Schmidt norm `‖K‖_HS = √(∫ x, ∫ y, (K x y)^2 ∂μ₀ ∂μ₀)`. -/
noncomputable def hsNorm (μ₀ : Measure Ω₀) (K : BoundedMeasurableKernel Ω₀) : ℝ :=
  Real.sqrt (∫ x, ∫ y, (K x y) ^ 2 ∂μ₀ ∂μ₀)

lemma hsNorm_sq (μ₀ : Measure Ω₀) (K : BoundedMeasurableKernel Ω₀) :
    (hsNorm μ₀ K) ^ 2 = ∫ x, ∫ y, (K x y) ^ 2 ∂μ₀ ∂μ₀ :=
  Real.sq_sqrt (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)

/-- Contraction bound in `l2OSForm μ₀` with exact Hilbert–Schmidt constant `hsNorm μ₀ K`. -/
lemma wilsonTransferOp_l2Form_contr (μ₀ : Measure Ω₀) [IsFiniteMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) (f : BoundedMeasurableObs Ω₀) :
    (l2OSForm μ₀).B (wilsonTransferOpLinear μ₀ K f) (wilsonTransferOpLinear μ₀ K f) ≤
      (hsNorm μ₀ K) ^ 2 * (l2OSForm μ₀).B f f := by
  rw [hsNorm_sq]
  have hlhs : (l2OSForm μ₀).B (wilsonTransferOpLinear μ₀ K f) (wilsonTransferOpLinear μ₀ K f) =
      ∫ x, ((wilsonTransferOp μ₀ K f) x) ^ 2 ∂μ₀ :=
    integral_congr_ae (Eventually.of_forall fun x => (sq _).symm)
  have hrhs : (l2OSForm μ₀).B f f = ∫ y, (f y) ^ 2 ∂μ₀ :=
    integral_congr_ae (Eventually.of_forall fun y => (sq _).symm)
  rw [hlhs, hrhs]
  exact wilsonTransferOp_l2_bound μ₀ K f

/-- **Completed Bounded Transfer Operator on `L²(Ω₀, μ₀)` (`wilsonTransferOpHilbert`):**
    Unique continuous linear extension of `wilsonTransferOp μ₀ K` to `SliceL2 μ₀`. -/
noncomputable def wilsonTransferOpHilbert (μ₀ : Measure Ω₀) [IsFiniteMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) :
    SliceL2 μ₀ →L[ℝ] SliceL2 μ₀ :=
  osOpHilbert (l2OSForm μ₀) (wilsonTransferOpLinear μ₀ K)
    (Real.sqrt_nonneg _) (wilsonTransferOp_l2Form_contr μ₀ K)

/-- Operator-norm bound `‖T‖ ≤ ‖K‖_HS` on `SliceL2 μ₀`. -/
theorem wilsonTransferOpHilbert_opNorm_le (μ₀ : Measure Ω₀) [IsFiniteMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) :
    ‖wilsonTransferOpHilbert μ₀ K‖ ≤ hsNorm μ₀ K :=
  osOpHilbert_opNorm_le (l2OSForm μ₀) (wilsonTransferOpLinear μ₀ K)
    (Real.sqrt_nonneg _) (wilsonTransferOp_l2Form_contr μ₀ K)

/-- Self-adjointness of `wilsonTransferOpHilbert μ₀ K` on all of `SliceL2 μ₀`. -/
theorem wilsonTransferOpHilbert_selfAdjoint (μ₀ : Measure Ω₀) [IsFiniteMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) (hSymm : ∀ x y : Ω₀, K x y = K y x)
    (ψ φ : SliceL2 μ₀) :
    ⟪wilsonTransferOpHilbert μ₀ K ψ, φ⟫ = ⟪ψ, wilsonTransferOpHilbert μ₀ K φ⟫ :=
  osOpHilbert_selfAdjoint (l2OSForm μ₀) (wilsonTransferOpLinear μ₀ K)
    (Real.sqrt_nonneg _)
    (fun f g => (wilsonTransferOp_selfAdjoint μ₀ K hSymm f g).symm)
    (wilsonTransferOp_l2Form_contr μ₀ K) ψ φ

/-- Positivity of `wilsonTransferOpHilbert μ₀ K` on all of `SliceL2 μ₀` when `K`
    is reflection positive (extended from `BoundedMeasurableObs Ω₀` by density). -/
theorem wilsonTransferOpHilbert_pos (μ₀ : Measure Ω₀) [IsFiniteMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) (hRP : IsReflectionPositive μ₀ K)
    (ψ : SliceL2 μ₀) :
    0 ≤ ⟪ψ, wilsonTransferOpHilbert μ₀ K ψ⟫ := by
  let T := wilsonTransferOpHilbert μ₀ K
  have hclosed : IsClosed {ψ' : SliceL2 μ₀ | (0 : ℝ) ≤ ⟪ψ', T ψ'⟫} :=
    isClosed_le continuous_const (continuous_id.inner T.continuous)
  refine (osToHilbert_denseRange (l2OSForm μ₀)).induction_on ψ hclosed fun u => ?_
  obtain ⟨f, rfl⟩ := osMk_surjective (l2OSForm μ₀) u
  change 0 ≤ ⟪osToHilbert (l2OSForm μ₀) (osMk (l2OSForm μ₀) f),
    wilsonTransferOpHilbert μ₀ K (osToHilbert (l2OSForm μ₀) (osMk (l2OSForm μ₀) f))⟫
  unfold wilsonTransferOpHilbert
  rw [osOpHilbert_apply_toHilbert, osOpQuot_mk, osToHilbert_inner_mk]
  exact wilsonTransferOp_pos μ₀ K hRP f

end HilbertSpaceTransferOperator

-- ============================================================================
-- 3. Physical Temporal Correlation Decay & Rayleigh Gap Characterization
-- ============================================================================

section TemporalCorrelationDecay

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Normalized `t`-step Euclidean connected two-point correlation function for a
    transfer operator `T : H →L[ℝ] H` with ground-state eigenvalue `lam₀` and
    normalized ground state `ω`:
    `connCorr T lam₀ ω t f g := ⟪f - ⟪ω, f⟫ • ω, (T^[t]) (g - ⟪ω, g⟫ • ω)⟫ / lam₀^t`. -/
noncomputable def connCorr (T : H →L[ℝ] H) (lam₀ : ℝ) (ω : H) (t : ℕ) (f g : H) : ℝ :=
  ⟪f - ⟪ω, f⟫ • ω, (T^[t]) (g - ⟪ω, g⟫ • ω)⟫ / lam₀ ^ t

/-- Eigenvalue-normalized transfer operator `T_norm := lam₀⁻¹ • T`. -/
noncomputable def normedTransferOp (T : H →L[ℝ] H) (lam₀ : ℝ) : H →L[ℝ] H :=
  lam₀⁻¹ • T

@[simp]
lemma normedTransferOp_apply (T : H →L[ℝ] H) (lam₀ : ℝ) (x : H) :
    normedTransferOp T lam₀ x = lam₀⁻¹ • T x :=
  rfl

lemma normedTransferOp_pow_apply (T : H →L[ℝ] H) (lam₀ : ℝ) (t : ℕ) (x : H) :
    ((normedTransferOp T lam₀) ^ t) x = (lam₀ ^ t)⁻¹ • (T^[t]) x := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change normedTransferOp T lam₀ (((normedTransferOp T lam₀) ^ k) x) = _
    rw [ih, normedTransferOp_apply, map_smul, smul_smul,
      Function.iterate_succ_apply', pow_succ', mul_inv]

lemma normedTransferOp_symm {T : H →L[ℝ] H} {lam₀ : ℝ}
    (hSymm : ∀ x y : H, ⟪T x, y⟫ = ⟪x, T y⟫) (x y : H) :
    ⟪normedTransferOp T lam₀ x, y⟫ = ⟪x, normedTransferOp T lam₀ y⟫ := by
  rw [normedTransferOp_apply, normedTransferOp_apply,
    real_inner_smul_left, real_inner_smul_right, hSymm]

lemma normedTransferOp_fix_vac {T : H →L[ℝ] H} {lam₀ : ℝ} {ω : H}
    (hEig : T ω = lam₀ • ω) (hlam₀ : 0 < lam₀) :
    normedTransferOp T lam₀ ω = ω := by
  rw [normedTransferOp_apply, hEig, smul_smul, inv_mul_cancel₀ (ne_of_gt hlam₀), one_smul]

lemma normedTransferOp_pos {T : H →L[ℝ] H} {lam₀ : ℝ}
    (hPos : ∀ x : H, 0 ≤ ⟪x, T x⟫) (hlam₀ : 0 < lam₀) (x : H) :
    0 ≤ ⟪x, normedTransferOp T lam₀ x⟫ := by
  rw [normedTransferOp_apply, real_inner_smul_right]
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt hlam₀)) (hPos x)

lemma connCorr_eq_normed (T : H →L[ℝ] H) (lam₀ : ℝ) (ω : H) (t : ℕ) (f g : H) :
    connCorr T lam₀ ω t f g =
      ⟪vacSubtract ω f, ((normedTransferOp T lam₀) ^ t) (vacSubtract ω g)⟫ := by
  unfold connCorr vacSubtract
  rw [normedTransferOp_pow_apply, real_inner_smul_right, div_eq_inv_mul]

/-- Exact connected two-point identity:
    `connCorr T lam₀ ω t f g = ⟪f, (T^[t]) g⟫ / lam₀^t - ⟪ω, f⟫ * ⟪ω, g⟫`. -/
theorem connCorr_eq_normalized_diff {T : H →L[ℝ] H} {lam₀ : ℝ} {ω : H}
    (hω : ‖ω‖ = 1) (hSymm : ∀ x y : H, ⟪T x, y⟫ = ⟪x, T y⟫)
    (hEig : T ω = lam₀ • ω) (hlam₀ : 0 < lam₀) (t : ℕ) (f g : H) :
    connCorr T lam₀ ω t f g = ⟪f, (T^[t]) g⟫ / lam₀ ^ t - ⟪ω, f⟫ * ⟪ω, g⟫ := by
  rw [connCorr_eq_normed,
    connected_correlator_eq hω (normedTransferOp_symm hSymm)
      (normedTransferOp_fix_vac hEig hlam₀) t f g,
    normedTransferOp_pow_apply, real_inner_smul_right, div_eq_inv_mul]

/-- **Exact `t`-Step Connected Correlator Exponential Decay (`transfer_correlator_exp_decay`):**
    If `T` is symmetric, `ω` is a normalized ground state (`‖ω‖ = 1`, `T ω = lam₀ • ω`,
    `0 < lam₀`), and `T` has vacuum-orthogonal spectral gap `m > 0`
    (`∀ g, ⟪ω, g⟫ = 0 → ‖T g‖ ≤ Real.exp (-m) * lam₀ * ‖g‖`), then for ALL `t : ℕ`
    and ALL observables `f, g : H`,
    `|connCorr T lam₀ ω t f g| ≤ Real.exp (-m * t) * ‖f - ⟪ω, f⟫ • ω‖ * ‖g - ⟪ω, g⟫ • ω‖`. -/
theorem transfer_correlator_exp_decay {T : H →L[ℝ] H} {lam₀ m : ℝ} {ω : H}
    (hω : ‖ω‖ = 1) (hSymm : ∀ x y : H, ⟪T x, y⟫ = ⟪x, T y⟫)
    (hEig : T ω = lam₀ • ω) (hlam₀ : 0 < lam₀) (hm : 0 < m)
    (hGap : ∀ g : H, ⟪ω, g⟫ = 0 → ‖T g‖ ≤ Real.exp (-m) * lam₀ * ‖g‖)
    (t : ℕ) (f g : H) :
    |connCorr T lam₀ ω t f g| ≤
      Real.exp (-m * (t : ℝ)) * ‖f - ⟪ω, f⟫ • ω‖ * ‖g - ⟪ω, g⟫ • ω‖ := by
  rw [connCorr_eq_normed]
  have hNormGap : ∀ ψ ∈ vacOrtho ω, ‖normedTransferOp T lam₀ ψ‖ ≤ Real.exp (-m) * ‖ψ‖ := by
    intro ψ hψ
    have hψ0 : ⟪ω, ψ⟫ = 0 := (mem_vacOrtho_iff ω ψ).mp hψ
    rw [normedTransferOp_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hlam₀)]
    have h1 := mul_le_mul_of_nonneg_left (hGap ψ hψ0) (le_of_lt (inv_pos.mpr hlam₀))
    have hcancel : lam₀⁻¹ * (Real.exp (-m) * lam₀ * ‖ψ‖) = Real.exp (-m) * ‖ψ‖ := by
      field_simp [ne_of_gt hlam₀]
    rwa [hcancel] at h1
  exact connected_correlator_exp_decay hm hω (normedTransferOp_symm hSymm)
    (normedTransferOp_fix_vac hEig hlam₀) hNormGap t f g

/-- **Uniform-in-Volume Temporal Correlation Decay:**
    When a family of finite-volume transfer operators `(H L, T L, ω L, lam₀ L)`
    indexed by spatial volume `L : ι` admits a single volume-independent spectral
    gap `m > 0`, connected Euclidean temporal correlators decay at the exact
    volume-independent rate `Real.exp (-m * t)` for every volume `L`. -/
theorem transfer_correlator_exp_decay_uniform {ι : Type*}
    (H : ι → Type*) [∀ L, NormedAddCommGroup (H L)] [∀ L, InnerProductSpace ℝ (H L)]
    (T : ∀ L, H L →L[ℝ] H L) (lam₀ : ι → ℝ) (ω : ∀ L, H L) {m : ℝ} (hm : 0 < m)
    (hω : ∀ L, ‖ω L‖ = 1)
    (hSymm : ∀ L (x y : H L), ⟪T L x, y⟫ = ⟪x, T L y⟫)
    (hEig : ∀ L, T L (ω L) = lam₀ L • ω L)
    (hlam₀ : ∀ L, 0 < lam₀ L)
    (hGap : ∀ L (g : H L), ⟪ω L, g⟫ = 0 → ‖T L g‖ ≤ Real.exp (-m) * lam₀ L * ‖g‖)
    (L : ι) (t : ℕ) (f g : H L) :
    |connCorr (T L) (lam₀ L) (ω L) t f g| ≤
      Real.exp (-m * (t : ℝ)) * ‖f - ⟪ω L, f⟫ • ω L‖ * ‖g - ⟪ω L, g⟫ • ω L‖ :=
  transfer_correlator_exp_decay (hω L) (hSymm L) (hEig L) (hlam₀ L) hm (hGap L) t f g

/-- **Rayleigh Upper Bound from Spectral Gap (`transfer_ratio_le_exp_neg_gap`):**
    Under vacuum-orthogonal contraction `‖T g‖ ≤ exp(-m) * lam₀ * ‖g‖`, every
    vacuum-orthogonal state `g` (`⟪ω, g⟫ = 0`) satisfies
    `⟪g, T g⟫ ≤ Real.exp (-m) * lam₀ * ‖g‖ ^ 2`. -/
theorem transfer_ratio_le_exp_neg_gap {T : H →L[ℝ] H} {lam₀ m : ℝ} {ω : H}
    (hGap : ∀ g : H, ⟪ω, g⟫ = 0 → ‖T g‖ ≤ Real.exp (-m) * lam₀ * ‖g‖)
    {g : H} (hg : ⟪ω, g⟫ = 0) :
    ⟪g, T g⟫ ≤ Real.exp (-m) * lam₀ * ‖g‖ ^ 2 := by
  calc
    ⟪g, T g⟫ ≤ ‖g‖ * ‖T g‖ := real_inner_le_norm g (T g)
    _ ≤ ‖g‖ * (Real.exp (-m) * lam₀ * ‖g‖) := mul_le_mul_of_nonneg_left (hGap g hg) (norm_nonneg g)
    _ = Real.exp (-m) * lam₀ * ‖g‖ ^ 2 := by ring

/-- Explicit Rayleigh-ratio form for nonzero vacuum-orthogonal states `g ≠ 0`:
    `⟪g, T g⟫ / (lam₀ * ‖g‖^2) ≤ Real.exp (-m)`. -/
theorem transfer_rayleigh_div_le_exp_neg_gap {T : H →L[ℝ] H} {lam₀ m : ℝ} {ω : H}
    (hlam₀ : 0 < lam₀)
    (hGap : ∀ g : H, ⟪ω, g⟫ = 0 → ‖T g‖ ≤ Real.exp (-m) * lam₀ * ‖g‖)
    {g : H} (hg : ⟪ω, g⟫ = 0) (hg_ne : g ≠ 0) :
    ⟪g, T g⟫ / (lam₀ * ‖g‖ ^ 2) ≤ Real.exp (-m) := by
  have hden : 0 < lam₀ * ‖g‖ ^ 2 := mul_pos hlam₀ (sq_pos_of_pos (norm_pos_iff.mpr hg_ne))
  rw [div_le_iff₀ hden]
  have h := transfer_ratio_le_exp_neg_gap hGap hg
  linarith

/-- **Exact Equivalence between Transfer-Operator Norm Contraction and Rayleigh Bound
    for Symmetric Positive Semidefinite Transfer Operators:**
    Reuses `DobrushinUniformVolumePoincare.spectral_contraction_of_poincare_pos`
    with `P := lam₀⁻¹ • T` and `γ := 1 - Real.exp (-m) ≤ 1`. -/
theorem transfer_contraction_iff_rayleigh_psd {T : H →L[ℝ] H} {lam₀ m : ℝ} {ω : H}
    (hω : ‖ω‖ = 1) (hSymm : ∀ x y : H, ⟪T x, y⟫ = ⟪x, T y⟫)
    (hPos : ∀ x : H, 0 ≤ ⟪x, T x⟫) (hEig : T ω = lam₀ • ω) (hlam₀ : 0 < lam₀) :
    (∀ g : H, ⟪ω, g⟫ = 0 → ‖T g‖ ≤ Real.exp (-m) * lam₀ * ‖g‖) ↔
      (∀ g : H, ⟪ω, g⟫ = 0 → ⟪g, T g⟫ ≤ Real.exp (-m) * lam₀ * ‖g‖ ^ 2) := by
  constructor
  · intro hGap g hg
    exact transfer_ratio_le_exp_neg_gap hGap hg
  · intro hRay g hg
    let P := normedTransferOp T lam₀
    let γ : ℝ := 1 - Real.exp (-m)
    have hPu : P ω = ω := normedTransferOp_fix_vac hEig hlam₀
    have hPsym : ∀ x y : H, ⟪P x, y⟫ = ⟪x, P y⟫ := normedTransferOp_symm hSymm
    have hPpsd : ∀ x : H, 0 ≤ ⟪x, P x⟫ := normedTransferOp_pos hPos hlam₀
    have hγ1 : γ ≤ 1 := by
      dsimp [γ]
      linarith [Real.exp_pos (-m)]
    have hPoincare : ∀ f : H, γ * varH ω f ≤ dirForm P f := by
      intro f
      rw [dirForm_centerH hPu hPsym f]
      set x : H := centerH ω f
      have hx : ⟪ω, x⟫ = 0 := inner_centerH_eq_zero hω f
      have hRx : ⟪x, P x⟫ ≤ Real.exp (-m) * ‖x‖ ^ 2 := by
        dsimp [P]
        rw [real_inner_smul_right]
        have h1 := mul_le_mul_of_nonneg_left (hRay x hx) (le_of_lt (inv_pos.mpr hlam₀))
        have hcancel : lam₀⁻¹ * (Real.exp (-m) * lam₀ * ‖x‖ ^ 2) = Real.exp (-m) * ‖x‖ ^ 2 := by
          field_simp [ne_of_gt hlam₀]
        rwa [hcancel] at h1
      unfold dirForm varH
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      dsimp [γ]
      linarith
    have hPnorm : ‖P g‖ ≤ (1 - γ) * ‖g‖ :=
      spectral_contraction_of_poincare_pos hPu hPsym hPpsd hγ1 hPoincare hg
    have h1γ : 1 - γ = Real.exp (-m) := by dsimp [γ]; ring
    rw [h1γ] at hPnorm
    dsimp [P] at hPnorm
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam₀)] at hPnorm
    have hmul := mul_le_mul_of_nonneg_left hPnorm (le_of_lt hlam₀)
    have hlhs : lam₀ * (lam₀⁻¹ * ‖T g‖) = ‖T g‖ := by
      field_simp [ne_of_gt hlam₀]
    rw [hlhs] at hmul
    linarith

/-- **Converse Rayleigh Obstruction (Contraction Failure ⇒ No Gap & Rayleigh Violation):**
    If `‖T g‖ ≤ exp(-m) * lam₀ * ‖g‖` fails for some `g ⊥ ω`, then no uniform
    transfer-operator spectral gap `m` holds, AND for any symmetric PSD transfer
    operator there exists a vacuum-orthogonal witness `h ⊥ ω` whose Rayleigh
    quotient strictly exceeds `exp(-m) * lam₀ * ‖h‖^2`. -/
theorem no_uniform_gap_of_contraction_failure {T : H →L[ℝ] H} {lam₀ m : ℝ} {ω : H}
    (hω : ‖ω‖ = 1) (hSymm : ∀ x y : H, ⟪T x, y⟫ = ⟪x, T y⟫)
    (hPos : ∀ x : H, 0 ≤ ⟪x, T x⟫) (hEig : T ω = lam₀ • ω) (hlam₀ : 0 < lam₀)
    (hfail : ∃ g : H, ⟪ω, g⟫ = 0 ∧ Real.exp (-m) * lam₀ * ‖g‖ < ‖T g‖) :
    (¬ ∀ h : H, ⟪ω, h⟫ = 0 → ‖T h‖ ≤ Real.exp (-m) * lam₀ * ‖h‖) ∧
      (∃ h : H, ⟪ω, h⟫ = 0 ∧ Real.exp (-m) * lam₀ * ‖h‖ ^ 2 < ⟪h, T h⟫) := by
  have hno_contr : ¬ ∀ h : H, ⟪ω, h⟫ = 0 → ‖T h‖ ≤ Real.exp (-m) * lam₀ * ‖h‖ := by
    intro hAll
    rcases hfail with ⟨g, hg, hlt⟩
    linarith [hAll g hg]
  refine ⟨hno_contr, ?_⟩
  by_contra hno_ray
  have hRay : ∀ h : H, ⟪ω, h⟫ = 0 → ⟪h, T h⟫ ≤ Real.exp (-m) * lam₀ * ‖h‖ ^ 2 := by
    intro h hh
    by_contra hlt
    exact hno_ray ⟨h, hh, lt_of_not_ge hlt⟩
  exact hno_contr ((transfer_contraction_iff_rayleigh_psd hω hSymm hPos hEig hlam₀).mpr hRay)

/-- **Converse Rayleigh Bound:** If any vacuum-orthogonal observable `g ⊥ ω` has
    `⟪g, T g⟫ > exp(-m) * lam₀ * ‖g‖^2`, then no spectral gap `m` holds. -/
theorem no_uniform_gap_of_rayleigh_gt {T : H →L[ℝ] H} {lam₀ m : ℝ} {ω : H}
    (hwit : ∃ g : H, ⟪ω, g⟫ = 0 ∧ Real.exp (-m) * lam₀ * ‖g‖ ^ 2 < ⟪g, T g⟫) :
    ¬ ∀ h : H, ⟪ω, h⟫ = 0 → ‖T h‖ ≤ Real.exp (-m) * lam₀ * ‖h‖ := by
  intro hGap
  rcases hwit with ⟨g, hg, hlt⟩
  linarith [transfer_ratio_le_exp_neg_gap hGap hg]

/-- **End-to-End Instantiation on the Constructed Physical Wilson Boltzmann Transfer Operator:**
    Connects `wilsonTransferOpHilbert μ₀ (wilsonBoltzmannKernel S_sp c B)` on
    `SliceL2 μ₀ = L²(Ω₀, μ₀)` (whose self-adjointness, positivity from
    Osterwalder–Seiler Boltzmann reflection positivity, and Hilbert–Schmidt
    boundedness are proved above) directly to `t`-step connected temporal
    correlator exponential decay via the Rayleigh spectral-gap condition. -/
theorem wilsonBoltzmannTransferOpHilbert_correlator_exp_decay
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ₀ : Measure Ω₀) [IsFiniteMeasure μ₀]
    (S_sp : BoundedMeasurableObs Ω₀) {k : ℕ} (c : Fin k → ℝ) (hc : ∀ i, 0 ≤ c i)
    (B : Fin k → BoundedMeasurableObs Ω₀)
    {lam₀ m : ℝ} {ω : SliceL2 μ₀}
    (hω : ‖ω‖ = 1)
    (hEig : wilsonTransferOpHilbert μ₀ (wilsonBoltzmannKernel S_sp c B) ω = lam₀ • ω)
    (hlam₀ : 0 < lam₀) (hm : 0 < m)
    (hRay : ∀ g : SliceL2 μ₀, ⟪ω, g⟫ = 0 →
      ⟪g, wilsonTransferOpHilbert μ₀ (wilsonBoltzmannKernel S_sp c B) g⟫ ≤
        Real.exp (-m) * lam₀ * ‖g‖ ^ 2)
    (t : ℕ) (f g : SliceL2 μ₀) :
    |connCorr (wilsonTransferOpHilbert μ₀ (wilsonBoltzmannKernel S_sp c B)) lam₀ ω t f g| ≤
      Real.exp (-m * (t : ℝ)) * ‖f - ⟪ω, f⟫ • ω‖ * ‖g - ⟪ω, g⟫ • ω‖ := by
  have hSymm := wilsonTransferOpHilbert_selfAdjoint μ₀ (wilsonBoltzmannKernel S_sp c B)
    (wilsonBoltzmannKernel_symm S_sp c B)
  have hPos := wilsonTransferOpHilbert_pos μ₀ (wilsonBoltzmannKernel S_sp c B)
    (osterwalder_seiler_boltzmann_reflection_positive μ₀ (wilsonSpatialHalfAction S_sp) c hc B)
  have hGap := (transfer_contraction_iff_rayleigh_psd hω hSymm hPos hEig hlam₀).mpr hRay
  exact transfer_correlator_exp_decay hω hSymm hEig hlam₀ hm hGap t f g

end TemporalCorrelationDecay

-- ============================================================================
-- 4. Axiom Audit (Standard Lean Axioms Only)
-- ============================================================================

#print axioms wilsonTransferOp_selfAdjoint
#print axioms wilsonTransferOp_pos
#print axioms wilsonTransferOp_l2_bound
#print axioms wilsonBoltzmannTransferOp_pos
#print axioms wilsonTransferOpHilbert_selfAdjoint
#print axioms wilsonTransferOpHilbert_pos
#print axioms wilsonTransferOpHilbert_opNorm_le
#print axioms transfer_correlator_exp_decay
#print axioms transfer_ratio_le_exp_neg_gap
#print axioms transfer_contraction_iff_rayleigh_psd
#print axioms no_uniform_gap_of_contraction_failure
#print axioms wilsonBoltzmannTransferOpHilbert_correlator_exp_decay

end MathIR.YM.WilsonTransferOperator
