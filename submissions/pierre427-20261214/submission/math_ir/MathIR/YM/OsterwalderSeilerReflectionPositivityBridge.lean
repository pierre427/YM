/-
  MathIR/YM/OsterwalderSeilerReflectionPositivityBridge.lean
  ----------------------------------------------------------
  Continuous Osterwalder–Seiler (1978) Reflection Positivity Theorem for
  Interacting Boltzmann Measures & Direct Instantiation of `OSHilbertCompletion.OSForm`.

  What IS formally proved in this module (Lean 4.32.0 + Mathlib, zero `sorryAx`,
  zero custom axioms, standard axioms `propext`, `Classical.choice`, `Quot.sound` only):
    1. Vector space `BoundedMeasurableObs Ω` of bounded measurable real-valued
       observables on a measurable space `Ω`, with `AddCommGroup`, `Module ℝ`,
       pointwise multiplication, powers, exponentials, and Bochner integrability
       on any finite measure space `[IsFiniteMeasure μ]`.
    2. Bounded jointly measurable kernels `BoundedMeasurableKernel Ω` and the
       continuous Osterwalder–Schrader reflection pairing
       `osKernelPairing μ K F G := ∫ x, (∫ y, F x * G y * K x y ∂μ) ∂μ`,
       with bilinearity and Fubini symmetry (`osKernelPairing_symm` via
       `MeasureTheory.integral_integral_swap`).
    3. Product-measure reflection positivity & closure properties:
       - Rank-1 positive kernels: `osKernelPairing μ (fun x y => A x * A y) F F = (∫ x, F x * A x ∂μ) ^ 2 ≥ 0`.
       - Diagonal / self-energy dressing:
         `osKernelPairing μ (fun x y => w x * w y * K x y) F G = osKernelPairing μ K (fun x => F x * w x) (fun x => G x * w x)`,
         showing `exp(-S_+(x) - S_+(y))` preserves reflection positivity.
       - Nonnegative scalar multiples, finite sums, Schur products with rank-1 kernels,
         and dominated pointwise limits (`isReflectionPositive_of_tendsto`) preserve
         reflection positivity.
    4. Exponential closure & Osterwalder–Seiler interacting Boltzmann theorem:
       - Exact Taylor/Fubini-Tonelli expansion (`osKernelPairing_mul_exp_rankOne`) via
         `MeasureTheory.integral_tsum` and `NormedSpace.exp_eq_tsum_div`:
         `osKernelPairing μ (fun x y => K x y * exp (c * B x * B y)) F F = ∑' n, (c^n / n!) * osKernelPairing μ K (F * B^n) (F * B^n)`.
       - Single-channel exponential identity (`osKernelPairing_exp_rankOne`):
         `osKernelPairing μ (fun x y => exp (A x * A y)) F F = ∑' n, (∫ x, F x * (A x)^n ∂μ)^2 / n! ≥ 0`.
       - Multi-channel exponential reflection positivity (`isReflectionPositive_crossCoupling`)
         by induction on the number of time-crossing channels `m`.
       - **Main Theorem (`osterwalder_seiler_boltzmann_reflection_positive`):**
         For any finite measure space `(Ω, μ)`, bounded measurable half-space action
         `S_plus`, and finite family of bounded measurable time-crossing observables
         `A : Fin m → BoundedMeasurableObs Ω` with `c i ≥ 0`, the interacting Boltzmann
         kernel `boltzmannKernel S_plus c A x y := exp (-S_plus x - S_plus y + ∑ i, c i * A i x * A i y)`
         is reflection positive on all of `BoundedMeasurableObs Ω`.
    5. Direct instantiation of `OSHilbertCompletion.OSForm` and `OSHilbert`:
       - `osterwalderSeilerOSForm μ S_plus c hc A : OSForm (BoundedMeasurableObs Ω)`.
       - Verified `CompleteSpace` and `InnerProductSpace ℝ` instances on
         `OSHilbert (osterwalderSeilerOSForm μ S_plus c hc A)` whose inner product
         reproduces the exact interacting Boltzmann reflection pairing
         (`osterwalderSeilerHilbert_inner_mk`).

  `what_it_does_not_establish`:
    - Does NOT construct the Haar product measure on `SU(N)^E` for a concrete 4D
      Wilson lattice gauge theory or verify gauge invariance / character expansion
      for specific lattice plaquette actions.
    - Does NOT establish the thermodynamic limit (`Λ ↑ ℝ^4`), continuum limit (`a ↓ 0`),
      Euclidean invariance (OS-2), or cluster property (OS-4).
    - Does NOT prove existence of a positive mass gap `m > 0` or construct the
      time-translation semigroup `T` on `OSHilbert` for a specific gauge theory.
    - Requires bounded measurable half-space action `S_plus` and observables `A i`
      on a finite measure space `[IsFiniteMeasure μ]`; unbounded actions or
      non-compact field spaces (e.g., `ϕ^4` without UV/IR cutoff) are not covered.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathIR.YM.OSHilbertCompletionBridge

open scoped BigOperators RealInnerProductSpace ENNReal
open MeasureTheory Filter Topology
open MathIR.YM.OSHilbertCompletion

namespace MathIR.YM.OsterwalderSeiler

-- ============================================================================
-- 1. Bounded Measurable Observables (`BoundedMeasurableObs Ω`)
-- ============================================================================

/-- Bounded measurable real-valued observables on the positive-time configuration
    space `(Ω, MeasurableSpace Ω)`. -/
structure BoundedMeasurableObs (Ω : Type*) [MeasurableSpace Ω] where
  toFun : Ω → ℝ
  measurable' : Measurable toFun
  bounded' : ∃ M : ℝ, ∀ x : Ω, |toFun x| ≤ M

namespace BoundedMeasurableObs

variable {Ω : Type*} [MeasurableSpace Ω]

instance : FunLike (BoundedMeasurableObs Ω) Ω ℝ where
  coe := BoundedMeasurableObs.toFun
  coe_injective := by
    intro f g h
    cases f; cases g
    congr

@[ext]
theorem ext {f g : BoundedMeasurableObs Ω} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

lemma measurable (f : BoundedMeasurableObs Ω) : Measurable f :=
  f.measurable'

lemma aestronglyMeasurable (f : BoundedMeasurableObs Ω) (μ : Measure Ω) :
    AEStronglyMeasurable f μ :=
  f.measurable'.aestronglyMeasurable

/-- Every bounded measurable observable admits a nonnegative uniform bound `0 ≤ M`. -/
lemma nonneg_bound (f : BoundedMeasurableObs Ω) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Ω, |f x| ≤ M := by
  rcases f.bounded' with ⟨M, hM⟩
  refine ⟨max M 0, le_max_right M 0, fun x => (hM x).trans (le_max_left M 0)⟩

/-- Every bounded measurable observable is Bochner integrable with respect to any
    finite measure `μ`. -/
lemma integrable (f : BoundedMeasurableObs Ω) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable f μ := by
  rcases f.nonneg_bound with ⟨M, _, hM⟩
  exact Integrable.of_bound (f.aestronglyMeasurable μ) M (Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using hM x)

instance : Zero (BoundedMeasurableObs Ω) where
  zero :=
    { toFun := fun _ => 0
      measurable' := measurable_const
      bounded' := ⟨0, fun _ => by simp⟩ }

instance : One (BoundedMeasurableObs Ω) where
  one :=
    { toFun := fun _ => 1
      measurable' := measurable_const
      bounded' := ⟨1, fun _ => by simp⟩ }

instance : Add (BoundedMeasurableObs Ω) where
  add f g :=
    { toFun := fun x => f x + g x
      measurable' := f.measurable'.add g.measurable'
      bounded' := by
        rcases f.bounded' with ⟨Mf, hMf⟩
        rcases g.bounded' with ⟨Mg, hMg⟩
        refine ⟨Mf + Mg, fun x => ?_⟩
        exact (abs_add_le (f x) (g x)).trans (add_le_add (hMf x) (hMg x)) }

instance : Neg (BoundedMeasurableObs Ω) where
  neg f :=
    { toFun := fun x => -f x
      measurable' := f.measurable'.neg
      bounded' := by
        rcases f.bounded' with ⟨M, hM⟩
        exact ⟨M, fun x => by rw [abs_neg]; exact hM x⟩ }

instance : Sub (BoundedMeasurableObs Ω) where
  sub f g :=
    { toFun := fun x => f x - g x
      measurable' := f.measurable'.sub g.measurable'
      bounded' := by
        rcases f.bounded' with ⟨Mf, hMf⟩
        rcases g.bounded' with ⟨Mg, hMg⟩
        refine ⟨Mf + Mg, fun x => ?_⟩
        calc
          |f x - g x| = |f x + (-g x)| := by ring_nf
          _ ≤ |f x| + |-g x| := abs_add_le _ _
          _ = |f x| + |g x| := by rw [abs_neg]
          _ ≤ Mf + Mg := add_le_add (hMf x) (hMg x) }

instance : SMul ℝ (BoundedMeasurableObs Ω) where
  smul c f :=
    { toFun := fun x => c * f x
      measurable' := measurable_const.mul f.measurable'
      bounded' := by
        rcases f.nonneg_bound with ⟨M, _, hM⟩
        refine ⟨|c| * M, fun x => ?_⟩
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg c) }

instance : Mul (BoundedMeasurableObs Ω) where
  mul f g :=
    { toFun := fun x => f x * g x
      measurable' := f.measurable'.mul g.measurable'
      bounded' := by
        rcases f.nonneg_bound with ⟨Mf, hMf0, hMf⟩
        rcases g.nonneg_bound with ⟨Mg, _, hMg⟩
        refine ⟨Mf * Mg, fun x => ?_⟩
        rw [abs_mul]
        exact mul_le_mul (hMf x) (hMg x) (abs_nonneg _) hMf0 }

/-- Natural-number power of a bounded measurable observable. -/
def pow (f : BoundedMeasurableObs Ω) (n : ℕ) : BoundedMeasurableObs Ω where
  toFun := fun x => (f x) ^ n
  measurable' := f.measurable'.pow_const n
  bounded' := by
    rcases f.nonneg_bound with ⟨M, _, hM⟩
    refine ⟨M ^ n, fun x => ?_⟩
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM x) n

/-- Pointwise exponential `exp ∘ f` of a bounded measurable observable. -/
noncomputable def exp (f : BoundedMeasurableObs Ω) : BoundedMeasurableObs Ω where
  toFun := fun x => Real.exp (f x)
  measurable' := Real.continuous_exp.measurable.comp f.measurable'
  bounded' := by
    rcases f.nonneg_bound with ⟨M, _, hM⟩
    refine ⟨Real.exp M, fun x => ?_⟩
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self (f x)).trans (hM x))

@[simp] lemma coe_zero (x : Ω) : ((0 : BoundedMeasurableObs Ω) : Ω → ℝ) x = 0 := rfl
@[simp] lemma coe_one (x : Ω) : ((1 : BoundedMeasurableObs Ω) : Ω → ℝ) x = 1 := rfl
@[simp] lemma coe_add (f g : BoundedMeasurableObs Ω) (x : Ω) : (f + g) x = f x + g x := rfl
@[simp] lemma coe_neg (f : BoundedMeasurableObs Ω) (x : Ω) : (-f) x = -f x := rfl
@[simp] lemma coe_sub (f g : BoundedMeasurableObs Ω) (x : Ω) : (f - g) x = f x - g x := rfl
@[simp] lemma coe_smul (c : ℝ) (f : BoundedMeasurableObs Ω) (x : Ω) : (c • f) x = c * f x := rfl
@[simp] lemma coe_mul (f g : BoundedMeasurableObs Ω) (x : Ω) : (f * g) x = f x * g x := rfl
@[simp] lemma coe_pow (f : BoundedMeasurableObs Ω) (n : ℕ) (x : Ω) : (f.pow n) x = (f x) ^ n := rfl
@[simp] lemma coe_exp (f : BoundedMeasurableObs Ω) (x : Ω) : (f.exp) x = Real.exp (f x) := rfl

instance : AddCommGroup (BoundedMeasurableObs Ω) where
  add_assoc a b c := by ext x; exact add_assoc (a x) (b x) (c x)
  zero_add a := by ext x; exact zero_add (a x)
  add_zero a := by ext x; exact add_zero (a x)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext x; exact neg_add_cancel (a x)
  add_comm a b := by ext x; exact add_comm (a x) (b x)
  sub_eq_add_neg a b := by ext x; exact sub_eq_add_neg (a x) (b x)

instance : Module ℝ (BoundedMeasurableObs Ω) where
  one_smul a := by ext x; exact one_mul (a x)
  mul_smul r s a := by ext x; exact mul_assoc r s (a x)
  smul_zero r := by ext x; exact mul_zero r
  smul_add r a b := by ext x; exact mul_add r (a x) (b x)
  add_smul r s a := by ext x; exact add_mul r s (a x)
  zero_smul a := by ext x; exact zero_mul (a x)

end BoundedMeasurableObs

-- ============================================================================
-- 2. Bounded Jointly Measurable Kernels & OS Pairing
-- ============================================================================

/-- The continuous Osterwalder–Schrader reflection pairing for a kernel `K : Ω → Ω → ℝ`
    on the product measure space `(Ω × Ω, μ × μ)`. -/
noncomputable def osKernelPairing {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (K : Ω → Ω → ℝ) (F G : Ω → ℝ) : ℝ :=
  ∫ x, (∫ y, F x * G y * K x y ∂μ) ∂μ

/-- A bounded jointly measurable real kernel `K : Ω → Ω → ℝ` on `Ω × Ω`. -/
structure BoundedMeasurableKernel (Ω : Type*) [MeasurableSpace Ω] where
  toFun : Ω → Ω → ℝ
  measurable' : Measurable (Function.uncurry toFun)
  bounded' : ∃ M : ℝ, ∀ x y : Ω, |toFun x y| ≤ M

namespace BoundedMeasurableKernel

variable {Ω : Type*} [MeasurableSpace Ω]

instance : CoeFun (BoundedMeasurableKernel Ω) (fun _ => Ω → Ω → ℝ) :=
  ⟨BoundedMeasurableKernel.toFun⟩

lemma nonneg_bound (K : BoundedMeasurableKernel Ω) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : Ω, |K x y| ≤ M := by
  rcases K.bounded' with ⟨M, hM⟩
  refine ⟨max M 0, le_max_right M 0, fun x y => (hM x y).trans (le_max_left M 0)⟩

/-- Constant unit kernel `K(x, y) = 1`. -/
def one : BoundedMeasurableKernel Ω where
  toFun := fun _ _ => 1
  measurable' := measurable_const
  bounded' := ⟨1, fun _ _ => by simp⟩

/-- Pointwise sum of two bounded measurable kernels. -/
def add (K₁ K₂ : BoundedMeasurableKernel Ω) : BoundedMeasurableKernel Ω where
  toFun := fun x y => K₁ x y + K₂ x y
  measurable' := K₁.measurable'.add K₂.measurable'
  bounded' := by
    rcases K₁.bounded' with ⟨M₁, hM₁⟩
    rcases K₂.bounded' with ⟨M₂, hM₂⟩
    refine ⟨M₁ + M₂, fun x y => (abs_add_le _ _).trans (add_le_add (hM₁ x y) (hM₂ x y))⟩

/-- Scalar multiple of a bounded measurable kernel. -/
def smul (c : ℝ) (K : BoundedMeasurableKernel Ω) : BoundedMeasurableKernel Ω where
  toFun := fun x y => c * K x y
  measurable' := measurable_const.mul K.measurable'
  bounded' := by
    rcases K.nonneg_bound with ⟨M, _, hM⟩
    refine ⟨|c| * M, fun x y => ?_⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM x y) (abs_nonneg c)

/-- Pointwise (Schur / Hadamard) product of two bounded measurable kernels. -/
def mul (K₁ K₂ : BoundedMeasurableKernel Ω) : BoundedMeasurableKernel Ω where
  toFun := fun x y => K₁ x y * K₂ x y
  measurable' := K₁.measurable'.mul K₂.measurable'
  bounded' := by
    rcases K₁.nonneg_bound with ⟨M₁, hM₁0, hM₁⟩
    rcases K₂.nonneg_bound with ⟨M₂, _, hM₂⟩
    refine ⟨M₁ * M₂, fun x y => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hM₁ x y) (hM₂ x y) (abs_nonneg _) hM₁0

/-- Exponential of a bounded measurable kernel: `(x, y) ↦ exp (K x y)`. -/
noncomputable def exp (K : BoundedMeasurableKernel Ω) : BoundedMeasurableKernel Ω where
  toFun := fun x y => Real.exp (K x y)
  measurable' := Real.continuous_exp.measurable.comp K.measurable'
  bounded' := by
    rcases K.nonneg_bound with ⟨M, _, hM⟩
    refine ⟨Real.exp M, fun x y => ?_⟩
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self (K x y)).trans (hM x y))

/-- Rank-1 kernel `(x, y) ↦ c * A x * A y` for a bounded measurable observable `A`. -/
def rankOne (c : ℝ) (A : BoundedMeasurableObs Ω) : BoundedMeasurableKernel Ω where
  toFun := fun x y => c * A x * A y
  measurable' :=
    (measurable_const.mul (A.measurable'.comp measurable_fst)).mul
      (A.measurable'.comp measurable_snd)
  bounded' := by
    rcases A.nonneg_bound with ⟨M, hM0, hM⟩
    refine ⟨|c| * M * M, fun x y => ?_⟩
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hM x) (abs_nonneg c)) (hM y)
      (abs_nonneg _) (mul_nonneg (abs_nonneg c) hM0)

/-- Joint integrability of `(x, y) ↦ F x * G y * K x y` on `μ.prod μ`. -/
lemma integrable_prod (μ : Measure Ω) [IsFiniteMeasure μ]
    (K : BoundedMeasurableKernel Ω) (F G : BoundedMeasurableObs Ω) :
    Integrable (Function.uncurry fun x y => F x * G y * K x y) (μ.prod μ) := by
  have hmeas : Measurable (Function.uncurry fun x y => F x * G y * K x y) :=
    ((F.measurable'.comp measurable_fst).mul (G.measurable'.comp measurable_snd)).mul K.measurable'
  rcases F.nonneg_bound with ⟨MF, hMF0, hMF⟩
  rcases G.nonneg_bound with ⟨MG, hMG0, hMG⟩
  rcases K.nonneg_bound with ⟨MK, _, hMK⟩
  refine Integrable.of_bound hmeas.aestronglyMeasurable (MF * MG * MK) (Eventually.of_forall ?_)
  intro p
  change |F p.1 * G p.2 * K p.1 p.2| ≤ MF * MG * MK
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul (hMF p.1) (hMG p.2) (abs_nonneg _) hMF0)
    (hMK p.1 p.2) (abs_nonneg _) (mul_nonneg hMF0 hMG0)

/-- Inner integrand `y ↦ F x * G y * K x y` is integrable for every fixed `x`. -/
lemma integrable_right (μ : Measure Ω) [IsFiniteMeasure μ]
    (K : BoundedMeasurableKernel Ω) (F G : BoundedMeasurableObs Ω) (x : Ω) :
    Integrable (fun y => F x * G y * K x y) μ := by
  have hmeas : Measurable (fun y => F x * G y * K x y) :=
    (measurable_const.mul G.measurable').mul
      (K.measurable'.comp (measurable_const.prodMk measurable_id))
  rcases F.nonneg_bound with ⟨MF, hMF0, hMF⟩
  rcases G.nonneg_bound with ⟨MG, hMG0, hMG⟩
  rcases K.nonneg_bound with ⟨MK, _, hMK⟩
  refine Integrable.of_bound hmeas.aestronglyMeasurable (MF * MG * MK) (Eventually.of_forall ?_)
  intro y
  change |F x * G y * K x y| ≤ MF * MG * MK
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul (hMF x) (hMG y) (abs_nonneg _) hMF0)
    (hMK x y) (abs_nonneg _) (mul_nonneg hMF0 hMG0)

/-- Outer parametric integral `x ↦ ∫ y, F x * G y * K x y ∂μ` is integrable. -/
lemma integrable_outer (μ : Measure Ω) [IsFiniteMeasure μ]
    (K : BoundedMeasurableKernel Ω) (F G : BoundedMeasurableObs Ω) :
    Integrable (fun x => ∫ y, F x * G y * K x y ∂μ) μ :=
  (K.integrable_prod μ F G).integral_prod_left

end BoundedMeasurableKernel

section PairingProperties

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

/-- Symmetry of `osKernelPairing` for any symmetric bounded measurable kernel,
    proved via Fubini's theorem (`MeasureTheory.integral_integral_swap`). -/
theorem osKernelPairing_symm (K : BoundedMeasurableKernel Ω)
    (hSymm : ∀ x y : Ω, K x y = K y x)
    (F G : BoundedMeasurableObs Ω) :
    osKernelPairing μ K F G = osKernelPairing μ K G F := by
  unfold osKernelPairing
  rw [integral_integral_swap (K.integrable_prod μ F G)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [hSymm x y]
  ring

/-- Additivity of `osKernelPairing` in the first argument. -/
theorem osKernelPairing_add_left (K : BoundedMeasurableKernel Ω)
    (F₁ F₂ G : BoundedMeasurableObs Ω) :
    osKernelPairing μ K (F₁ + F₂) G =
      osKernelPairing μ K F₁ G + osKernelPairing μ K F₂ G := by
  unfold osKernelPairing
  have hinner : ∀ x,
      (∫ y, (F₁ + F₂) x * G y * K x y ∂μ) =
        (∫ y, F₁ x * G y * K x y ∂μ) + (∫ y, F₂ x * G y * K x y ∂μ) := by
    intro x
    have heq : (fun y => (F₁ + F₂) x * G y * K x y) =
        (fun y => F₁ x * G y * K x y + F₂ x * G y * K x y) := by
      ext y; change (F₁ x + F₂ x) * G y * K x y = _; ring
    rw [heq, integral_add (K.integrable_right μ F₁ G x) (K.integrable_right μ F₂ G x)]
  trans ∫ x, ((∫ y, F₁ x * G y * K x y ∂μ) + (∫ y, F₂ x * G y * K x y ∂μ)) ∂μ
  · exact integral_congr_ae (Eventually.of_forall hinner)
  · exact integral_add (K.integrable_outer μ F₁ G) (K.integrable_outer μ F₂ G)

/-- Additivity of `osKernelPairing` in the second argument. -/
theorem osKernelPairing_add_right (K : BoundedMeasurableKernel Ω)
    (F G₁ G₂ : BoundedMeasurableObs Ω) :
    osKernelPairing μ K F (G₁ + G₂) =
      osKernelPairing μ K F G₁ + osKernelPairing μ K F G₂ := by
  unfold osKernelPairing
  have hinner : ∀ x,
      (∫ y, F x * (G₁ + G₂) y * K x y ∂μ) =
        (∫ y, F x * G₁ y * K x y ∂μ) + (∫ y, F x * G₂ y * K x y ∂μ) := by
    intro x
    have heq : (fun y => F x * (G₁ + G₂) y * K x y) =
        (fun y => F x * G₁ y * K x y + F x * G₂ y * K x y) := by
      ext y; change F x * (G₁ y + G₂ y) * K x y = _; ring
    rw [heq, integral_add (K.integrable_right μ F G₁ x) (K.integrable_right μ F G₂ x)]
  trans ∫ x, ((∫ y, F x * G₁ y * K x y ∂μ) + (∫ y, F x * G₂ y * K x y ∂μ)) ∂μ
  · exact integral_congr_ae (Eventually.of_forall hinner)
  · exact integral_add (K.integrable_outer μ F G₁) (K.integrable_outer μ F G₂)

omit [IsFiniteMeasure μ] in
/-- Scalar homogeneity of `osKernelPairing` in the first argument. -/
theorem osKernelPairing_smul_left (K : BoundedMeasurableKernel Ω)
    (r : ℝ) (F G : BoundedMeasurableObs Ω) :
    osKernelPairing μ K (r • F) G = r * osKernelPairing μ K F G := by
  unfold osKernelPairing
  have hinner : ∀ x,
      (∫ y, (r • F) x * G y * K x y ∂μ) = r * (∫ y, F x * G y * K x y ∂μ) := by
    intro x
    have heq : (fun y => (r • F) x * G y * K x y) = fun y => r * (F x * G y * K x y) := by
      ext y; change (r * F x) * G y * K x y = _; ring
    rw [heq, integral_const_mul]
  trans ∫ x, r * (∫ y, F x * G y * K x y ∂μ) ∂μ
  · exact integral_congr_ae (Eventually.of_forall hinner)
  · exact integral_const_mul r _

omit [IsFiniteMeasure μ] in
/-- Scalar homogeneity of `osKernelPairing` in the second argument. -/
theorem osKernelPairing_smul_right (K : BoundedMeasurableKernel Ω)
    (r : ℝ) (F G : BoundedMeasurableObs Ω) :
    osKernelPairing μ K F (r • G) = r * osKernelPairing μ K F G := by
  unfold osKernelPairing
  have hinner : ∀ x,
      (∫ y, F x * (r • G) y * K x y ∂μ) = r * (∫ y, F x * G y * K x y ∂μ) := by
    intro x
    have heq : (fun y => F x * (r • G) y * K x y) = fun y => r * (F x * G y * K x y) := by
      ext y; change F x * (r * G y) * K x y = _; ring
    rw [heq, integral_const_mul]
  trans ∫ x, r * (∫ y, F x * G y * K x y ∂μ) ∂μ
  · exact integral_congr_ae (Eventually.of_forall hinner)
  · exact integral_const_mul r _

/-- Bilinear map `BoundedMeasurableObs Ω →ₗ[ℝ] BoundedMeasurableObs Ω →ₗ[ℝ] ℝ`
    associated to any bounded measurable kernel `K`. -/
noncomputable def osKernelBilin (K : BoundedMeasurableKernel Ω) :
    BoundedMeasurableObs Ω →ₗ[ℝ] BoundedMeasurableObs Ω →ₗ[ℝ] ℝ where
  toFun F :=
    { toFun := fun G => osKernelPairing μ K F G
      map_add' := fun G₁ G₂ => osKernelPairing_add_right μ K F G₁ G₂
      map_smul' := fun r G => by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact osKernelPairing_smul_right μ K r F G }
  map_add' := fun F₁ F₂ => by
    apply LinearMap.ext
    intro G
    exact osKernelPairing_add_left μ K F₁ F₂ G
  map_smul' := fun r F => by
    apply LinearMap.ext
    intro G
    change osKernelPairing μ K (r • F) G = r * osKernelPairing μ K F G
    exact osKernelPairing_smul_left μ K r F G

end PairingProperties

-- ============================================================================
-- 3. Reflection Positivity & Closure Properties
-- ============================================================================

section ReflectionPositivity

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A kernel `K : Ω → Ω → ℝ` is **reflection positive** with respect to `μ` if
    `osKernelPairing μ K F F ≥ 0` for every bounded measurable observable `F`. -/
def IsReflectionPositive (μ : Measure Ω) (K : Ω → Ω → ℝ) : Prop :=
  ∀ F : BoundedMeasurableObs Ω, 0 ≤ osKernelPairing μ K F F

/-- **Rank-1 Factorization Identity:**
    For any kernel `K(x, y) = A(x) * A(y)`, the OS pairing factors as a square:
    `osKernelPairing μ (fun x y => A x * A y) F F = (∫ x, F x * A x ∂μ) ^ 2`. -/
theorem osKernelPairing_rankOne (μ : Measure Ω) (A F : Ω → ℝ) :
    osKernelPairing μ (fun x y => A x * A y) F F = (∫ x, F x * A x ∂μ) ^ 2 := by
  unfold osKernelPairing
  have hinner : ∀ x,
      (∫ y, F x * F y * (A x * A y) ∂μ) = (F x * A x) * (∫ y, F y * A y ∂μ) := by
    intro x
    have heq : (fun y => F x * F y * (A x * A y)) = fun y => (F x * A x) * (F y * A y) := by
      ext y; ring
    rw [heq, integral_const_mul]
  simp_rw [hinner]
  rw [integral_mul_const, sq]

/-- Every rank-1 positive kernel `K(x, y) = A(x) * A(y)` is reflection positive. -/
theorem isReflectionPositive_rankOne (μ : Measure Ω) (A : Ω → ℝ) :
    IsReflectionPositive μ (fun x y => A x * A y) := by
  intro F
  rw [osKernelPairing_rankOne]
  exact sq_nonneg _

/-- The uncoupled (free product-measure) kernel `K(x, y) = 1` is reflection positive. -/
theorem isReflectionPositive_const_one (μ : Measure Ω) :
    IsReflectionPositive μ (fun _ _ => (1 : ℝ)) := by
  have h : (fun _ _ : Ω => (1 : ℝ)) = fun x y => (1 : ℝ) * 1 := by ext x y; ring
  rw [h]
  exact isReflectionPositive_rankOne μ (fun _ => 1)

/-- **Diagonal / Self-Energy Dressing Identity:**
    Multiplying `K(x, y)` by `w(x) * w(y)` absorbs `w` into the observables `F, G`. -/
theorem osKernelPairing_diagDress (μ : Measure Ω) (K : Ω → Ω → ℝ) (w F G : Ω → ℝ) :
    osKernelPairing μ (fun x y => w x * w y * K x y) F G =
      osKernelPairing μ K (fun x => F x * w x) (fun x => G x * w x) := by
  unfold osKernelPairing
  congr 1
  ext x
  congr 1
  ext y
  ring

/-- Diagonal dressing (and Schur product with a rank-1 kernel `w(x) * w(y)`) preserves
    reflection positivity for any bounded measurable `w`. -/
theorem isReflectionPositive_diagDress (μ : Measure Ω) (K : Ω → Ω → ℝ)
    (w : BoundedMeasurableObs Ω) (hK : IsReflectionPositive μ K) :
    IsReflectionPositive μ (fun x y => w x * w y * K x y) := by
  intro F
  rw [osKernelPairing_diagDress]
  exact hK (F * w)

/-- **Self-Energy Boltzmann Dressing:**
    Dressing any reflection-positive kernel `K` by `exp(-S_+(x) - S_+(y))` preserves
    reflection positivity. -/
theorem isReflectionPositive_exp_selfEnergy (μ : Measure Ω) (K : Ω → Ω → ℝ)
    (S_plus : BoundedMeasurableObs Ω) (hK : IsReflectionPositive μ K) :
    IsReflectionPositive μ (fun x y => Real.exp (-S_plus x - S_plus y) * K x y) := by
  have heq : (fun x y => Real.exp (-S_plus x - S_plus y) * K x y) =
      fun x y => ((-S_plus).exp x) * ((-S_plus).exp y) * K x y := by
    ext x y
    simp only [BoundedMeasurableObs.coe_exp, BoundedMeasurableObs.coe_neg]
    rw [sub_eq_add_neg, Real.exp_add]
  rw [heq]
  exact isReflectionPositive_diagDress μ K (-S_plus).exp hK

/-- Nonnegative scalar multiples preserve reflection positivity. -/
theorem isReflectionPositive_smul (μ : Measure Ω) (K : Ω → Ω → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hK : IsReflectionPositive μ K) :
    IsReflectionPositive μ (fun x y => c * K x y) := by
  intro F
  have heq : osKernelPairing μ (fun x y => c * K x y) F F = c * osKernelPairing μ K F F := by
    unfold osKernelPairing
    have hinner : ∀ x, (∫ y, F x * F y * (c * K x y) ∂μ) = c * ∫ y, F x * F y * K x y ∂μ := by
      intro x
      have h1 : (fun y => F x * F y * (c * K x y)) = fun y => c * (F x * F y * K x y) := by
        ext y; ring
      rw [h1, integral_const_mul]
    simp_rw [hinner]
    exact integral_const_mul c _
  rw [heq]
  exact mul_nonneg hc (hK F)

/-- Addition of two bounded measurable reflection-positive kernels is reflection positive. -/
theorem isReflectionPositive_add (μ : Measure Ω) [IsFiniteMeasure μ]
    (K₁ K₂ : BoundedMeasurableKernel Ω)
    (h₁ : IsReflectionPositive μ K₁) (h₂ : IsReflectionPositive μ K₂) :
    IsReflectionPositive μ (K₁.add K₂) := by
  intro F
  unfold osKernelPairing BoundedMeasurableKernel.add
  dsimp only
  have hinner : ∀ x,
      (∫ y, F x * F y * (K₁ x y + K₂ x y) ∂μ) =
        (∫ y, F x * F y * K₁ x y ∂μ) + (∫ y, F x * F y * K₂ x y ∂μ) := by
    intro x
    have h1 : (fun y => F x * F y * (K₁ x y + K₂ x y)) =
        fun y => F x * F y * K₁ x y + F x * F y * K₂ x y := by
      ext y; ring
    rw [h1, integral_add (K₁.integrable_right μ F F x) (K₂.integrable_right μ F F x)]
  simp_rw [hinner]
  rw [integral_add (K₁.integrable_outer μ F F) (K₂.integrable_outer μ F F)]
  exact add_nonneg (h₁ F) (h₂ F)

/-- Finite sums of bounded measurable reflection-positive kernels are reflection positive. -/
theorem isReflectionPositive_finset_sum (μ : Measure Ω) [IsFiniteMeasure μ]
    {ι : Type*} (s : Finset ι) (K : ι → BoundedMeasurableKernel Ω)
    (hK : ∀ i ∈ s, IsReflectionPositive μ (K i)) :
    IsReflectionPositive μ (fun x y => ∑ i ∈ s, K i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro F
    unfold osKernelPairing
    simp
  | insert a s ha ih =>
    let hsum_kern : BoundedMeasurableKernel Ω :=
      { toFun := fun x y => ∑ i ∈ s, K i x y
        measurable' := by
          have : (Function.uncurry fun x y => ∑ i ∈ s, K i x y) =
              fun p => ∑ i ∈ s, Function.uncurry (K i) p := rfl
          rw [this]
          exact Finset.measurable_sum s fun i _ => (K i).measurable'
        bounded' := by
          have hex : ∀ i : ι, ∃ M : ℝ, 0 ≤ M ∧ ∀ x y, |K i x y| ≤ M :=
            fun i => (K i).nonneg_bound
          choose M hM0 hM using hex
          refine ⟨∑ i ∈ s, M i, fun x y => ?_⟩
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => hM i x y) }
    have hadd := isReflectionPositive_add μ (K a) hsum_kern
      (hK a (Finset.mem_insert_self a s))
      (ih fun i hi => hK i (Finset.mem_insert_of_mem hi))
    intro F
    have heq : (fun x y => ∑ i ∈ insert a s, K i x y) = (K a).add hsum_kern := by
      ext x y
      exact Finset.sum_insert ha
    rw [heq]
    exact hadd F

/-- **Dominated Pointwise Limit Closure:**
    If `K_n` is a sequence of bounded measurable reflection-positive kernels uniformly
    bounded by `M` and converging pointwise to `K`, then `K` is reflection positive. -/
theorem isReflectionPositive_of_tendsto (μ : Measure Ω) [IsFiniteMeasure μ]
    (K_seq : ℕ → BoundedMeasurableKernel Ω) (K : Ω → Ω → ℝ)
    {M : ℝ} (hbound : ∀ n x y, |K_seq n x y| ≤ M)
    (htendsto : ∀ x y, Tendsto (fun n => K_seq n x y) atTop (nhds (K x y)))
    (hRP : ∀ n, IsReflectionPositive μ (K_seq n)) :
    IsReflectionPositive μ K := by
  intro F
  rcases F.nonneg_bound with ⟨MF, hMF0, hMF⟩
  have hinner_tendsto : ∀ x,
      Tendsto (fun n => ∫ y, F x * F y * K_seq n x y ∂μ) atTop
        (nhds (∫ y, F x * F y * K x y ∂μ)) := by
    intro x
    refine tendsto_integral_of_dominated_convergence (fun _ => MF * MF * M)
      (fun n => ((measurable_const.mul F.measurable').mul
        ((K_seq n).measurable'.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
      (integrable_const _)
      (fun n => Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => ?_)
    · change |F x * F y * K_seq n x y| ≤ MF * MF * M
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hMF x) (hMF y) (abs_nonneg _) hMF0)
        (hbound n x y) (abs_nonneg _) (mul_nonneg hMF0 hMF0)
    · exact tendsto_const_nhds.mul (htendsto x y)
  have houter_tendsto :
      Tendsto (fun n => osKernelPairing μ (K_seq n) F F) atTop
        (nhds (osKernelPairing μ K F F)) := by
    unfold osKernelPairing
    refine tendsto_integral_of_dominated_convergence
      (fun _ => MF * MF * M * (μ Set.univ).toReal)
      (fun n => ((K_seq n).integrable_outer μ F F).aestronglyMeasurable)
      (integrable_const _)
      (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall hinner_tendsto)
    · calc
        ‖∫ y, F x * F y * K_seq n x y ∂μ‖
            ≤ ∫ y, ‖F x * F y * K_seq n x y‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _y, (MF * MF * M) ∂μ := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                (integrable_const _) (Eventually.of_forall fun y => ?_)
              change |F x * F y * K_seq n x y| ≤ MF * MF * M
              rw [abs_mul, abs_mul]
              exact mul_le_mul (mul_le_mul (hMF x) (hMF y) (abs_nonneg _) hMF0)
                (hbound n x y) (abs_nonneg _) (mul_nonneg hMF0 hMF0)
        _ = MF * MF * M * (μ Set.univ).toReal := by
              rw [integral_const, smul_eq_mul, mul_comm]
              rfl
  exact ge_of_tendsto' houter_tendsto fun n => hRP n F

end ReflectionPositivity

-- ============================================================================
-- 4. Exponential Closure & Osterwalder–Seiler Interacting Boltzmann Theorem
-- ============================================================================

section ExponentialAndBoltzmann

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Exponential-bound Tonelli summability helper: if `‖f n a‖ ≤ C * r^n / n!`
    uniformly on a finite measure space `(Ω, μ)`, then `∑' n, ∫⁻ a, ‖f n a‖ₑ ∂μ ≠ ⊤`. -/
lemma tsum_lintegral_enorm_ne_top_of_exp_bound
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : ℕ → Ω → ℝ) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hbound : ∀ n a, |f n a| ≤ C * (r ^ n / (n.factorial : ℝ))) :
    (∑' n : ℕ, ∫⁻ a : Ω, ‖f n a‖ₑ ∂μ) ≠ ⊤ := by
  have hterm : ∀ n, ∫⁻ a : Ω, ‖f n a‖ₑ ∂μ ≤
      ENNReal.ofReal (C * (r ^ n / (n.factorial : ℝ))) * μ Set.univ := by
    intro n
    calc
      ∫⁻ a : Ω, ‖f n a‖ₑ ∂μ
          ≤ ∫⁻ _a : Ω, ENNReal.ofReal (C * (r ^ n / (n.factorial : ℝ))) ∂μ := by
            refine lintegral_mono fun a => ?_
            rw [Real.enorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (hbound n a)
      _ = ENNReal.ofReal (C * (r ^ n / (n.factorial : ℝ))) * μ Set.univ :=
            lintegral_const _
  have hsum_le : (∑' n : ℕ, ∫⁻ a : Ω, ‖f n a‖ₑ ∂μ) ≤
      (∑' n : ℕ, ENNReal.ofReal (C * (r ^ n / (n.factorial : ℝ)))) * μ Set.univ := by
    rw [← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum hterm
  have hsummable : Summable (fun n : ℕ => C * (r ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial r).mul_left C
  have hnonneg : ∀ n : ℕ, 0 ≤ C * (r ^ n / (n.factorial : ℝ)) := fun n =>
    mul_nonneg hC (div_nonneg (pow_nonneg hr n) (Nat.cast_nonneg _))
  have hfin : (∑' n : ℕ, ENNReal.ofReal (C * (r ^ n / (n.factorial : ℝ)))) * μ Set.univ < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsummable]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)
  exact ne_top_of_le_ne_top (ne_of_lt hfin) hsum_le

private theorem osKernelPairing_hasSum_mul_exp_rankOne (μ : Measure Ω) [IsFiniteMeasure μ]
    (K : BoundedMeasurableKernel Ω) (c : ℝ) (B F : BoundedMeasurableObs Ω) :
    HasSum (fun n : ℕ => (c ^ n / (n.factorial : ℝ)) *
      osKernelPairing μ K (fun x => F x * (B x) ^ n) (fun x => F x * (B x) ^ n))
      (osKernelPairing μ (fun x y => K x y * Real.exp (c * B x * B y)) F F) := by
  rcases F.nonneg_bound with ⟨MF, hMF0, hMF⟩
  rcases B.nonneg_bound with ⟨MB, hMB0, hMB⟩
  rcases K.nonneg_bound with ⟨MK, hMK0, hMK⟩
  let term : ℕ → Ω → Ω → ℝ := fun n x y =>
    F x * F y * (K x y * ((c * B x * B y) ^ n / (n.factorial : ℝ)))
  have hexp_eq : ∀ x y,
      F x * F y * (K x y * Real.exp (c * B x * B y)) = ∑' n : ℕ, term n x y := by
    intro x y
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [← tsum_mul_left, ← tsum_mul_left]
  have hterm_bound : ∀ n x y,
      |term n x y| ≤ (MF * MF * MK) * ((|c| * MB * MB) ^ n / (n.factorial : ℝ)) := by
    intro n x y
    dsimp [term]
    rw [abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_mul, abs_mul,
      show |(n.factorial : ℝ)| = (n.factorial : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
    have h1 : |F x| * |F y| * |K x y| ≤ MF * MF * MK :=
      mul_le_mul (mul_le_mul (hMF x) (hMF y) (abs_nonneg _) hMF0) (hMK x y)
        (abs_nonneg _) (mul_nonneg hMF0 hMF0)
    have h2 : (|c| * |B x| * |B y|) ^ n / (n.factorial : ℝ) ≤
        (|c| * MB * MB) ^ n / (n.factorial : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      refine pow_le_pow_left₀ (mul_nonneg (mul_nonneg (abs_nonneg c) (abs_nonneg _)) (abs_nonneg _)) ?_ n
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hMB x) (abs_nonneg c)) (hMB y)
        (abs_nonneg _) (mul_nonneg (abs_nonneg c) hMB0)
    calc
      |F x| * |F y| * (|K x y| * ((|c| * |B x| * |B y|) ^ n / (n.factorial : ℝ)))
          = (|F x| * |F y| * |K x y|) * ((|c| * |B x| * |B y|) ^ n / (n.factorial : ℝ)) := by ring
      _ ≤ (MF * MF * MK) * ((|c| * MB * MB) ^ n / (n.factorial : ℝ)) :=
            mul_le_mul h1 h2
              (div_nonneg (pow_nonneg (mul_nonneg (mul_nonneg (abs_nonneg c) (abs_nonneg _))
                (abs_nonneg _)) n) (Nat.cast_nonneg _))
              (mul_nonneg (mul_nonneg hMF0 hMF0) hMK0)
  have hinner : ∀ x,
      (∫ y, F x * F y * (K x y * Real.exp (c * B x * B y)) ∂μ) =
        ∑' n : ℕ, ∫ y, term n x y ∂μ := by
    intro x
    simp_rw [hexp_eq x]
    refine integral_tsum ?_ ?_
    · intro n
      have hmeas : Measurable (fun y => term n x y) := by
        dsimp [term]
        refine (measurable_const.mul F.measurable').mul ?_
        refine (K.measurable'.comp (measurable_const.prodMk measurable_id)).mul ?_
        exact (((measurable_const.mul B.measurable').pow_const n).div_const _)
      exact hmeas.aestronglyMeasurable
    · exact tsum_lintegral_enorm_ne_top_of_exp_bound μ (fun n y => term n x y)
        (mul_nonneg (mul_nonneg hMF0 hMF0) hMK0)
        (mul_nonneg (mul_nonneg (abs_nonneg c) hMB0) hMB0)
        (fun n y => hterm_bound n x y)
  have hfact : ∀ n, (∫ x, (∫ y, term n x y ∂μ) ∂μ) =
      (c ^ n / (n.factorial : ℝ)) *
        osKernelPairing μ K (fun x => F x * (B x) ^ n) (fun x => F x * (B x) ^ n) := by
    intro n
    unfold osKernelPairing
    have hfac : ∀ x, (∫ y, term n x y ∂μ) =
        (c ^ n / (n.factorial : ℝ)) *
          ∫ y, (F x * (B x) ^ n) * (F y * (B y) ^ n) * K x y ∂μ := by
      intro x
      have heq : (fun y => term n x y) = fun y =>
          (c ^ n / (n.factorial : ℝ)) * ((F x * (B x) ^ n) * (F y * (B y) ^ n) * K x y) := by
        ext y
        dsimp [term]
        rw [mul_pow, mul_pow]
        ring
      rw [heq, integral_const_mul]
    simp_rw [hfac]
    rw [integral_const_mul]
  simp_rw [← hfact]
  have hinner_bound (n : ℕ) (x : Ω) :
      ‖∫ y, term n x y ∂μ‖ ≤
        ((MF * MF * MK) * ((|c| * MB * MB) ^ n / (n.factorial : ℝ))) * μ.real Set.univ :=
    norm_integral_le_of_norm_le_const
      (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hterm_bound n x y)
  have hout_bound (n : ℕ) :
      ‖∫ x, (∫ y, term n x y ∂μ) ∂μ‖ ≤
        (((MF * MF * MK) * ((|c| * MB * MB) ^ n / (n.factorial : ℝ))) * μ.real Set.univ) *
          μ.real Set.univ :=
    norm_integral_le_of_norm_le_const (Eventually.of_forall (hinner_bound n))
  have hs := ((((Real.summable_pow_div_factorial (|c| * MB * MB)).mul_left
    (MF * MF * MK)).mul_right (μ.real Set.univ)).mul_right (μ.real Set.univ)).of_norm_bounded
      hout_bound
  suffices heval :
      osKernelPairing μ (fun x y => K x y * Real.exp (c * B x * B y)) F F =
        ∑' n : ℕ, ∫ x, (∫ y, term n x y ∂μ) ∂μ by
    rw [heval]
    exact hs.hasSum
  unfold osKernelPairing
  simp_rw [hinner]
  apply integral_tsum
  · intro n
    have hmeas_prod : Measurable (fun p : Ω × Ω => term n p.1 p.2) := by
      dsimp [term]
      refine ((F.measurable'.comp measurable_fst).mul (F.measurable'.comp measurable_snd)).mul ?_
      refine K.measurable'.mul ?_
      exact ((((measurable_const.mul (B.measurable'.comp measurable_fst)).mul
        (B.measurable'.comp measurable_snd)).pow_const n).div_const _)
    exact hmeas_prod.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  · refine tsum_lintegral_enorm_ne_top_of_exp_bound μ (fun n x => ∫ y, term n x y ∂μ)
      (C := MF * MF * MK * (μ Set.univ).toReal)
      (mul_nonneg (mul_nonneg (mul_nonneg hMF0 hMF0) hMK0) ENNReal.toReal_nonneg)
      (mul_nonneg (mul_nonneg (abs_nonneg c) hMB0) hMB0)
      (fun n x => ?_)
    simpa only [Real.norm_eq_abs, measureReal_def, mul_assoc, mul_left_comm, mul_comm]
      using hinner_bound n x

/-- Multiplication by a single exponential crossing channel expands the pairing into
an absolutely convergent series of pairings against its powers. -/
theorem osKernelPairing_mul_exp_rankOne (μ : Measure Ω) [IsFiniteMeasure μ]
    (K : BoundedMeasurableKernel Ω) (c : ℝ) (B F : BoundedMeasurableObs Ω) :
    osKernelPairing μ (fun x y => K x y * Real.exp (c * B x * B y)) F F =
      ∑' n : ℕ, (c ^ n / (n.factorial : ℝ)) *
        osKernelPairing μ K (fun x => F x * (B x) ^ n) (fun x => F x * (B x) ^ n) :=
  (osKernelPairing_hasSum_mul_exp_rankOne μ K c B F).tsum_eq.symm

/-- **Single-Channel Exponential Reflection-Positivity Identity:**
    `osKernelPairing μ (fun x y => exp (A x * A y)) F F = ∑' n, (∫ x, F x * (A x)^n ∂μ)^2 / n!`. -/
theorem osKernelPairing_exp_rankOne (μ : Measure Ω) [IsFiniteMeasure μ]
    (A F : BoundedMeasurableObs Ω) :
    osKernelPairing μ (fun x y => Real.exp (A x * A y)) F F =
      ∑' n : ℕ, (∫ x, F x * (A x) ^ n ∂μ) ^ 2 / (n.factorial : ℝ) := by
  have h := osKernelPairing_mul_exp_rankOne μ BoundedMeasurableKernel.one 1 A F
  have h1 : (fun x y => BoundedMeasurableKernel.one x y * Real.exp (1 * A x * A y)) =
      fun x y => Real.exp (A x * A y) := by
    ext x y
    simp [BoundedMeasurableKernel.one]
  rw [h1] at h
  rw [h]
  refine tsum_congr fun n => ?_
  have hsq : osKernelPairing μ BoundedMeasurableKernel.one
      (fun x => F x * (A x) ^ n) (fun x => F x * (A x) ^ n) =
      (∫ x, F x * (A x) ^ n ∂μ) ^ 2 := by
    have hrank := osKernelPairing_rankOne μ (fun _ => (1 : ℝ)) (fun x => F x * (A x) ^ n)
    simpa [BoundedMeasurableKernel.one] using hrank
  rw [hsq, one_pow, one_div, inv_mul_eq_div]

/-- Single-channel exponential kernel `exp (A x * A y)` is reflection positive. -/
theorem isReflectionPositive_exp_rankOne (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : BoundedMeasurableObs Ω) :
    IsReflectionPositive μ (fun x y => Real.exp (A x * A y)) := by
  intro F
  rw [osKernelPairing_exp_rankOne]
  exact tsum_nonneg fun n => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- **Exponential-Multiplication Closure:**
    Multiplying any bounded measurable reflection-positive kernel `K` by
    `exp (c * B x * B y)` with `c ≥ 0` preserves reflection positivity. -/
theorem isReflectionPositive_mul_exp_rankOne (μ : Measure Ω) [IsFiniteMeasure μ]
    (K : BoundedMeasurableKernel Ω) {c : ℝ} (hc : 0 ≤ c)
    (B : BoundedMeasurableObs Ω) (hK : IsReflectionPositive μ K) :
    IsReflectionPositive μ (fun x y => K x y * Real.exp (c * B x * B y)) := by
  intro F
  rw [osKernelPairing_mul_exp_rankOne]
  refine tsum_nonneg fun n => mul_nonneg (div_nonneg (pow_nonneg hc n) (Nat.cast_nonneg _)) ?_
  exact hK (F * B.pow n)

/-- Multi-channel time-crossing exponential kernel
    `exp (∑ i : Fin m, c i * A i x * A i y)`. -/
noncomputable def crossCouplingKernel {m : ℕ} (c : Fin m → ℝ)
    (A : Fin m → BoundedMeasurableObs Ω) : BoundedMeasurableKernel Ω where
  toFun := fun x y => Real.exp (∑ i : Fin m, c i * A i x * A i y)
  measurable' := by
    have hmeas : Measurable (fun p : Ω × Ω => ∑ i : Fin m, c i * A i p.1 * A i p.2) :=
      Finset.measurable_sum Finset.univ fun i _ =>
        (measurable_const.mul ((A i).measurable'.comp measurable_fst)).mul
          ((A i).measurable'.comp measurable_snd)
    exact Real.continuous_exp.measurable.comp hmeas
  bounded' := by
    have hex : ∀ i : Fin m, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |A i x| ≤ M := fun i => (A i).nonneg_bound
    choose M hM0 hM using hex
    refine ⟨Real.exp (∑ i : Fin m, |c i| * M i * M i), fun x y => ?_⟩
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      c i * A i x * A i y ≤ |c i * A i x * A i y| := le_abs_self _
      _ = |c i| * |A i x| * |A i y| := by rw [abs_mul, abs_mul]
      _ ≤ |c i| * M i * M i :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hM i x) (abs_nonneg (c i))) (hM i y)
              (abs_nonneg _) (mul_nonneg (abs_nonneg (c i)) (hM0 i))

/-- **Multi-Channel Exponential Reflection Positivity:**
    For any `m : ℕ`, nonnegative couplings `c : Fin m → ℝ` (`∀ i, 0 ≤ c i`), and
    bounded measurable observables `A : Fin m → BoundedMeasurableObs Ω`, the
    multi-channel cross-coupling kernel `exp (∑ i, c i * A i x * A i y)` is
    reflection positive. -/
theorem isReflectionPositive_crossCoupling (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∀ {m : ℕ} (c : Fin m → ℝ) (_hc : ∀ i, 0 ≤ c i) (A : Fin m → BoundedMeasurableObs Ω),
      IsReflectionPositive μ (crossCouplingKernel c A)
  | 0, c, _, A => by
    have h0 : (crossCouplingKernel c A : Ω → Ω → ℝ) = fun _ _ => 1 := by
      ext x y
      simp [crossCouplingKernel]
    rw [h0]
    exact isReflectionPositive_const_one μ
  | m + 1, c, hc, A => by
    let c' : Fin m → ℝ := fun i => c i.castSucc
    let A' : Fin m → BoundedMeasurableObs Ω := fun i => A i.castSucc
    have ih : IsReflectionPositive μ (crossCouplingKernel c' A') :=
      isReflectionPositive_crossCoupling μ c' (fun i => hc i.castSucc) A'
    have hstep := isReflectionPositive_mul_exp_rankOne μ (crossCouplingKernel c' A')
      (hc (Fin.last m)) (A (Fin.last m)) ih
    have heq : (crossCouplingKernel c A : Ω → Ω → ℝ) =
        fun x y => crossCouplingKernel c' A' x y *
          Real.exp (c (Fin.last m) * A (Fin.last m) x * A (Fin.last m) y) := by
      ext x y
      simp only [crossCouplingKernel, c', A']
      rw [Fin.sum_univ_castSucc, Real.exp_add]
    rw [heq]
    exact hstep

/-- The nonnegative Taylor series for adding one crossing channel dominates each
individual term when the original kernel is reflection positive. -/
theorem rankOne_term_le_pairing (μ : Measure Ω) [IsFiniteMeasure μ]
    (K : BoundedMeasurableKernel Ω) {c : ℝ} (hc : 0 ≤ c)
    (B F : BoundedMeasurableObs Ω) (hK : IsReflectionPositive μ K) (n : ℕ) :
    (c ^ n / (n.factorial : ℝ)) *
        osKernelPairing μ K (F * B.pow n) (F * B.pow n) ≤
      osKernelPairing μ (fun x y => K x y * Real.exp (c * B x * B y)) F F := by
  let g (j : ℕ) := (c ^ j / (j.factorial : ℝ)) *
    osKernelPairing μ K (F * B.pow j) (F * B.pow j)
  have hs : HasSum g _ := osKernelPairing_hasSum_mul_exp_rankOne μ K c B F
  rw [← hs.tsum_eq]
  exact hs.summable.le_tsum n fun j _ =>
    mul_nonneg (div_nonneg (pow_nonneg hc _) (Nat.cast_nonneg _)) (hK (F * B.pow j))

/-- The mixed crossing-coordinate moment with multi-index `n` has its exact positive
Taylor coefficient in the lower bound for the finite crossing-kernel quadratic form. -/
theorem crossCoupling_mixedMoment_le_pairing (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∀ {m : ℕ} (c : Fin m → ℝ) (_hc : ∀ i, 0 ≤ c i)
      (A : Fin m → BoundedMeasurableObs Ω) (n : Fin m → ℕ) (F : BoundedMeasurableObs Ω),
      (∏ i, c i ^ n i / ((n i).factorial : ℝ)) *
        (∫ x, F x * ∏ i, (A i x) ^ n i ∂μ) ^ 2 ≤
        osKernelPairing μ (crossCouplingKernel c A) F F
  | 0, c, _, A, _, F => by
    have h0 : (crossCouplingKernel c A : Ω → Ω → ℝ) = fun _ _ => 1 := by
      ext x y
      simp [crossCouplingKernel]
    rw [h0]
    have hr := osKernelPairing_rankOne μ (fun _ => (1 : ℝ)) F
    simpa using hr.ge
  | m + 1, c, hc, A, n, F => by
    let c' : Fin m → ℝ := fun i => c i.castSucc
    let A' : Fin m → BoundedMeasurableObs Ω := fun i => A i.castSucc
    let n' : Fin m → ℕ := fun i => n i.castSucc
    let j := Fin.last m
    let G := F * (A j).pow (n j)
    have hm := crossCoupling_mixedMoment_le_pairing μ c' (fun i => hc i.castSucc) A' n' G
    have hR := isReflectionPositive_crossCoupling μ c' (fun i => hc i.castSucc) A'
    have hn : 0 ≤ c j ^ n j / ((n j).factorial : ℝ) :=
      div_nonneg (pow_nonneg (hc j) _) (Nat.cast_nonneg _)
    have heq : (crossCouplingKernel c A : Ω → Ω → ℝ) = fun x y =>
        crossCouplingKernel c' A' x y * Real.exp (c j * A j x * A j y) := by
      ext x y
      simp only [crossCouplingKernel, c', A', j]
      rw [Fin.sum_univ_castSucc, Real.exp_add]
    rw [heq]
    refine le_trans ?_ (rankOne_term_le_pairing μ (crossCouplingKernel c' A') (hc j)
      (A j) F hR (n j))
    have hmoment : (∫ x, F x * ∏ i, (A i x) ^ n i ∂μ) =
        ∫ x, G x * ∏ i, (A' i x) ^ n' i ∂μ := by
      congr 1
      ext x
      rw [Fin.prod_univ_castSucc]
      change F x * ((∏ i : Fin m, (A' i x) ^ n' i) * (A j x) ^ n j) =
        (F x * (A j x) ^ n j) * (∏ i : Fin m, (A' i x) ^ n' i)
      ring
    rw [hmoment, Fin.prod_univ_castSucc]
    convert mul_le_mul_of_nonneg_left hm hn using 1
    · change ((∏ i : Fin m, c' i ^ n' i / ((n' i).factorial : ℝ)) *
        (c j ^ n j / ((n j).factorial : ℝ))) * _ = _
      ring
    · rfl

/-- The interacting Osterwalder–Seiler Boltzmann kernel:
    `K(x, y) = exp (-S_+(x) - S_+(y) + ∑ i, c_i * A_i(x) * A_i(y))`. -/
noncomputable def boltzmannKernel {m : ℕ} (S_plus : Ω → ℝ) (c : Fin m → ℝ)
    (A : Fin m → Ω → ℝ) (x y : Ω) : ℝ :=
  Real.exp (-S_plus x - S_plus y + ∑ i : Fin m, c i * A i x * A i y)

/-- The interacting Boltzmann kernel packaged as a `BoundedMeasurableKernel Ω`. -/
noncomputable def boltzmannKernelBM {m : ℕ} (S_plus : BoundedMeasurableObs Ω)
    (c : Fin m → ℝ) (A : Fin m → BoundedMeasurableObs Ω) : BoundedMeasurableKernel Ω where
  toFun := boltzmannKernel S_plus c (fun i => A i)
  measurable' := by
    have hS : Measurable (fun p : Ω × Ω => -S_plus p.1 - S_plus p.2) :=
      (S_plus.measurable'.comp measurable_fst).neg.sub (S_plus.measurable'.comp measurable_snd)
    have hA : Measurable (fun p : Ω × Ω => ∑ i : Fin m, c i * A i p.1 * A i p.2) :=
      Finset.measurable_sum Finset.univ fun i _ =>
        (measurable_const.mul ((A i).measurable'.comp measurable_fst)).mul
          ((A i).measurable'.comp measurable_snd)
    exact Real.continuous_exp.measurable.comp (hS.add hA)
  bounded' := by
    rcases S_plus.nonneg_bound with ⟨MS, _, hMS⟩
    have hex : ∀ i : Fin m, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |A i x| ≤ M := fun i => (A i).nonneg_bound
    choose M hM0 hM using hex
    refine ⟨Real.exp (MS + MS + ∑ i : Fin m, |c i| * M i * M i), fun x y => ?_⟩
    dsimp [boltzmannKernel]
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have h1 : -S_plus x - S_plus y ≤ MS + MS := by
      have hx : -S_plus x ≤ MS := (neg_le_abs (S_plus x)).trans (hMS x)
      have hy : -S_plus y ≤ MS := (neg_le_abs (S_plus y)).trans (hMS y)
      linarith
    have h2 : ∑ i : Fin m, c i * A i x * A i y ≤ ∑ i : Fin m, |c i| * M i * M i := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        c i * A i x * A i y ≤ |c i * A i x * A i y| := le_abs_self _
        _ = |c i| * |A i x| * |A i y| := by rw [abs_mul, abs_mul]
        _ ≤ |c i| * M i * M i :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hM i x) (abs_nonneg (c i))) (hM i y)
                (abs_nonneg _) (mul_nonneg (abs_nonneg (c i)) (hM0 i))
    linarith

omit [MeasurableSpace Ω] in
/-- Symmetry of the interacting Boltzmann kernel: `K(x, y) = K(y, x)`. -/
theorem boltzmannKernel_symm {m : ℕ} (S_plus : Ω → ℝ) (c : Fin m → ℝ)
    (A : Fin m → Ω → ℝ) (x y : Ω) :
    boltzmannKernel S_plus c A x y = boltzmannKernel S_plus c A y x := by
  unfold boltzmannKernel
  congr 1
  have hsum : (∑ i : Fin m, c i * A i x * A i y) = ∑ i : Fin m, c i * A i y * A i x :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  ring

/-- **Osterwalder–Seiler (1978) Interacting Boltzmann Reflection Positivity Theorem:**
    For any finite measure space `(Ω, μ)`, any bounded measurable half-space action
    `S_plus : BoundedMeasurableObs Ω`, and any finite family of bounded measurable
    time-crossing observables `A : Fin m → BoundedMeasurableObs Ω` with nonnegative
    couplings `c : Fin m → ℝ` (`∀ i, 0 ≤ c i`), the interacting Boltzmann kernel
    `exp (-S_+(x) - S_+(y) + ∑ i, c_i * A_i(x) * A_i(y))` is reflection positive:
    `∀ F : BoundedMeasurableObs Ω, 0 ≤ osKernelPairing μ (boltzmannKernel S_plus c A) F F`. -/
theorem osterwalder_seiler_boltzmann_reflection_positive
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (S_plus : BoundedMeasurableObs Ω)
    {m : ℕ} (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
    (A : Fin m → BoundedMeasurableObs Ω) :
    IsReflectionPositive μ (boltzmannKernel S_plus c (fun i => A i)) := by
  have hcross := isReflectionPositive_crossCoupling μ c hc A
  have hdressed := isReflectionPositive_exp_selfEnergy μ (crossCouplingKernel c A) S_plus hcross
  have heq : boltzmannKernel S_plus c (fun i => A i) =
      fun x y => Real.exp (-S_plus x - S_plus y) * crossCouplingKernel c A x y := by
    ext x y
    unfold boltzmannKernel crossCouplingKernel
    dsimp only
    rw [Real.exp_add]
  rw [heq]
  exact hdressed

/-- The interacting pairing dominates every squared mixed moment after the exact
self-energy dressing. In particular a positive crossing coupling supplies a strictly
positive coefficient to every multi-index. -/
theorem boltzmann_mixedMoment_le_pairing (μ : Measure Ω) [IsFiniteMeasure μ]
    (S_plus : BoundedMeasurableObs Ω) {m : ℕ} (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
    (A : Fin m → BoundedMeasurableObs Ω) (n : Fin m → ℕ) (F : BoundedMeasurableObs Ω) :
    (∏ i, c i ^ n i / ((n i).factorial : ℝ)) *
      (∫ x, (F x * Real.exp (-S_plus x)) * ∏ i, (A i x) ^ n i ∂μ) ^ 2 ≤
      osKernelPairing μ (boltzmannKernel S_plus c (fun i => A i)) F F := by
  have heq : boltzmannKernel S_plus c (fun i => A i) = fun x y =>
      Real.exp (-S_plus x) * Real.exp (-S_plus y) * crossCouplingKernel c A x y := by
    ext x y
    change Real.exp (-S_plus x - S_plus y + _) = _
    rw [Real.exp_add, sub_eq_add_neg, Real.exp_add]
    rfl
  rw [heq, osKernelPairing_diagDress]
  exact crossCoupling_mixedMoment_le_pairing μ c hc A n (F * (-S_plus).exp)

end ExponentialAndBoltzmann

-- ============================================================================
-- 5. Direct Instantiation of `OSHilbertCompletion.OSForm` & `OSHilbert`
-- ============================================================================

section OSHilbertInstantiation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Osterwalder–Seiler OS Bilinear Form:**
    Direct instantiation of `OSHilbertCompletion.OSForm (BoundedMeasurableObs Ω)`
    for the interacting Boltzmann kernel
    `exp (-S_+(x) - S_+(y) + ∑ i, c_i * A_i(x) * A_i(y))`. -/
noncomputable def osterwalderSeilerOSForm
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (S_plus : BoundedMeasurableObs Ω)
    {m : ℕ} (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
    (A : Fin m → BoundedMeasurableObs Ω) :
    OSForm (BoundedMeasurableObs Ω) where
  B := osKernelBilin μ (boltzmannKernelBM S_plus c A)
  symm := fun F G =>
    osKernelPairing_symm μ (boltzmannKernelBM S_plus c A)
      (boltzmannKernel_symm S_plus c (fun i => A i)) F G
  nonneg := fun F =>
    osterwalder_seiler_boltzmann_reflection_positive μ S_plus c hc A F

/-- The completed OS Hilbert space `OSHilbert (osterwalderSeilerOSForm ...)` is a
    genuine Mathlib `CompleteSpace`. -/
noncomputable example
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (S_plus : BoundedMeasurableObs Ω)
    {m : ℕ} (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
    (A : Fin m → BoundedMeasurableObs Ω) :
    CompleteSpace (OSHilbert (osterwalderSeilerOSForm μ S_plus c hc A)) :=
  inferInstance

/-- The completed OS Hilbert space `OSHilbert (osterwalderSeilerOSForm ...)` is a
    genuine Mathlib real `InnerProductSpace`. -/
noncomputable example
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (S_plus : BoundedMeasurableObs Ω)
    {m : ℕ} (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
    (A : Fin m → BoundedMeasurableObs Ω) :
    InnerProductSpace ℝ (OSHilbert (osterwalderSeilerOSForm μ S_plus c hc A)) :=
  inferInstance

/-- **Hilbert Inner-Product Reproduction:**
    On bounded measurable observables `F, G`, the inner product on the completed
    Hilbert space `OSHilbert (osterwalderSeilerOSForm μ S_plus c hc A)` reproduces
    the exact interacting Boltzmann reflection pairing. -/
theorem osterwalderSeilerHilbert_inner_mk
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (S_plus : BoundedMeasurableObs Ω)
    {m : ℕ} (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
    (A : Fin m → BoundedMeasurableObs Ω)
    (F G : BoundedMeasurableObs Ω) :
    let form := osterwalderSeilerOSForm μ S_plus c hc A
    ⟪osToHilbert form (osMk form F), osToHilbert form (osMk form G)⟫ =
      osKernelPairing μ (boltzmannKernel S_plus c (fun i => A i)) F G :=
  osToHilbert_inner_mk (osterwalderSeilerOSForm μ S_plus c hc A) F G

end OSHilbertInstantiation

end MathIR.YM.OsterwalderSeiler
