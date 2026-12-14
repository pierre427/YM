/-
  MathIR/Techniques/FiniteFunctionalInequalities.lean
  ---------------------------------------------------
  Finite-state functional-inequality tools: Holley–Stroock perturbation of a Poincaré
  inequality with a measure-dependent (heat-bath / Gibbs-sampler) Dirichlet form, and
  Poincaré ⇒ log-Sobolev with constant `4/m` on a finite state space.
  (`leanprover/lean4:v4.32.0`, Mathlib `81a5d257`.)

  Ported and GENERALIZED from the Apache-2.0 OpenAI corpus
  (`OAI.MathematicalPhysics.CriticalSK.{GapMixing, EntropyBounds, RelaxationBounds}`), where
  the same arguments are stated for the SK spin system `Spin n` with single-site heat-bath
  kernels.  Here the state space is an arbitrary `Fintype ι`, the measure an arbitrary positive
  weight `μ : ι → ℝ`, and the Dirichlet form is the heat-bath form of an arbitrary finite family
  of partitions `π : κ → ι → Y` (block `i` resamples inside the fibres of `π i`).  See
  `FiniteFunctionalInequalities.PROVENANCE.md`.

  Definitions:
  * `mean μ f = ∑ₓ μ x f x`, `variance`, `entropy μ g = E[g log g] − E[g] log E[g]`.
  * `condExp μ p f x`: the `μ`-average of `f` over the fibre `{y | p y = p x}`
    (finite conditional expectation).
  * `dirichlet μ π f = ∑ᵢ E_μ[(f − condExp μ (π i) f)²]`: the heat-bath Dirichlet form.
    It depends on `μ` both through the outer expectation and through `condExp`.

  What is proved (KERNEL-CHECKED):
  * `condExp_least_squares`: `condExp μ p f` minimizes `E_μ[(f − g)²]` over fibre-constant `g`.
  * `poincare_density_comparison` (Holley–Stroock, heat-bath form): if `ν > 0`, `∑ μ = 1`,
    `m ν ≤ μ ≤ M ν` pointwise (`0 < m`, `0 ≤ M`), and `Var_ν f ≤ C D_ν(f)` for all `f`, then
    `Var_μ f ≤ (M/m) C D_μ(f)` for all `f`.
  * `entropy_square_le_variance`: if `μ` is a probability vector with `m ≤ μ x` (`0 < m`),
    then `Ent_μ(f²) ≤ (4/m) Var_μ(f)`.
  * `logSobolev_of_poincare`: `Var_μ ≤ C D` (any functional `D`) ⇒ `Ent_μ(f²) ≤ (4/m) C D(f)`.
  * `dirichlet_trivial`: with one trivial block the heat-bath form is the variance (so the
    hypotheses above are satisfiable).
  * `poincare_density_comparison_nonvacuous`, `logSobolev_of_poincare_nonvacuous`: concrete
    two-point instances satisfying every hypothesis.

  Inputs: none beyond Mathlib.

  classification: known_formalization.  Literature: Holley–Stroock (J. Stat. Phys. 46 (1987));
  the finite-space bound `Ent(f²) ≤ (4/π_min)·Var(f)` is a crude form of Diaconis–Saloff-Coste
  (Ann. Appl. Probab. 6 (1996)), Cor. A.4-type estimates.  First formalization in this package;
  the arguments are those of the OAI corpus.  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Any volume-uniform constant: the LSI constant `4/m` uses `m = min μ`, which is exponentially
    small in the volume for lattice Gibbs measures; this is a finite-volume existence tool, not
    a uniform LSI.
  - Holley–Stroock for continuous state spaces (SU(2) link variables): only finite `ι`.
  - Any Poincaré constant for a Yang–Mills / Wilson measure: `C` is an input.
  - Doeblin / TV contraction off invariants for group representations
    (`OAI ... FiniteUnitary.Averaging.doeblin_off_invariants`): not ported (see PROVENANCE).
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace MathIR.Techniques.FiniteFunctionalInequalities

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-! ## Finite expectations -/

/-- Expectation under the weight `μ`. -/
def mean (μ : ι → ℝ) (f : ι → ℝ) : ℝ := ∑ x, μ x * f x

/-- Variance under `μ`. -/
def variance (μ : ι → ℝ) (f : ι → ℝ) : ℝ := mean μ (fun x => (f x - mean μ f) ^ 2)

/-- Entropy `E[g log g] − E[g] log E[g]`. -/
def entropy (μ : ι → ℝ) (g : ι → ℝ) : ℝ :=
  mean μ (fun x => g x * Real.log (g x)) - mean μ g * Real.log (mean μ g)

lemma mean_add (μ f g : ι → ℝ) : mean μ (fun x => f x + g x) = mean μ f + mean μ g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

lemma mean_sub (μ f g : ι → ℝ) : mean μ (fun x => f x - g x) = mean μ f - mean μ g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

lemma mean_const_mul (μ f : ι → ℝ) (c : ℝ) :
    mean μ (fun x => c * f x) = c * mean μ f := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma mean_mul_const (μ f : ι → ℝ) (c : ℝ) :
    mean μ (fun x => f x * c) = mean μ f * c := by
  simp only [mean, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma mean_const (μ : ι → ℝ) (hμ : ∑ x, μ x = 1) (c : ℝ) : mean μ (fun _ => c) = c := by
  simp only [mean, ← Finset.sum_mul, hμ, one_mul]

lemma mean_mono (μ : ι → ℝ) (hμ : ∀ x, 0 ≤ μ x) {f g : ι → ℝ} (h : ∀ x, f x ≤ g x) :
    mean μ f ≤ mean μ g :=
  Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (hμ x))

lemma mean_nonneg (μ : ι → ℝ) (hμ : ∀ x, 0 ≤ μ x) {f : ι → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ mean μ f :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (hμ x) (h x))

lemma mean_square_center_identity (μ : ι → ℝ) (hμ : ∑ x, μ x = 1) (f : ι → ℝ) (c : ℝ) :
    mean μ (fun x => (f x - c) ^ 2) = variance μ f + (mean μ f - c) ^ 2 := by
  have hs : mean μ (fun x => (f x - c) ^ 2) =
      mean μ (fun x => f x ^ 2) - 2 * c * mean μ f + c ^ 2 := by
    have he : (fun x => (f x - c) ^ 2) = (fun x => (f x ^ 2 - (2 * c) * f x) + c ^ 2) := by
      funext x; ring
    rw [he, mean_add, mean_sub, mean_const_mul, mean_const μ hμ]
  have hv : variance μ f = mean μ (fun x => f x ^ 2) - (mean μ f) ^ 2 := by
    unfold variance
    have he : (fun x => (f x - mean μ f) ^ 2) =
        (fun x => (f x ^ 2 - (2 * mean μ f) * f x) + (mean μ f) ^ 2) := by
      funext x; ring
    rw [he, mean_add, mean_sub, mean_const_mul, mean_const μ hμ]
    ring
  rw [hs, hv]
  ring

lemma variance_eq_second_moment (μ : ι → ℝ) (hμ : ∑ x, μ x = 1) (f : ι → ℝ) :
    variance μ f = mean μ (fun x => f x ^ 2) - (mean μ f) ^ 2 := by
  have hh := mean_square_center_identity μ hμ f 0
  simp only [sub_zero] at hh
  linarith

lemma mean_least_squares (μ : ι → ℝ) (hμ : ∑ x, μ x = 1) (f : ι → ℝ) (c : ℝ) :
    variance μ f ≤ mean μ (fun x => (f x - c) ^ 2) := by
  rw [mean_square_center_identity μ hμ]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-! ## Finite conditional expectation and the heat-bath Dirichlet form -/

section CondExp

variable {Y : Type*} [DecidableEq Y]

/-- `μ`-mass of the fibre of `p` through `x`. -/
def fiberMass (μ : ι → ℝ) (p : ι → Y) (x : ι) : ℝ :=
  ∑ y, if p y = p x then μ y else 0

/-- Finite conditional expectation of `f` given the partition `p`. -/
def condExp (μ : ι → ℝ) (p : ι → Y) (f : ι → ℝ) (x : ι) : ℝ :=
  (∑ y, if p y = p x then μ y * f y else 0) / fiberMass μ p x

/-- Heat-bath Dirichlet form of the block family `π`. -/
def dirichlet {κ : Type*} [Fintype κ] (μ : ι → ℝ) (π : κ → ι → Y) (f : ι → ℝ) : ℝ :=
  ∑ i, mean μ (fun x => (f x - condExp μ (π i) f x) ^ 2)

lemma fiberMass_pos (μ : ι → ℝ) (hμ : ∀ x, 0 < μ x) (p : ι → Y) (x : ι) :
    0 < fiberMass μ p x := by
  classical
  unfold fiberMass
  refine lt_of_lt_of_le (by simpa using hμ x) (Finset.single_le_sum
    (f := fun y => if p y = p x then μ y else 0)
    (fun y _ => by split_ifs <;> [exact (hμ y).le; exact le_rfl]) (Finset.mem_univ x))

lemma fiberMass_congr (μ : ι → ℝ) (p : ι → Y) {x x' : ι} (h : p x = p x') :
    fiberMass μ p x = fiberMass μ p x' := by
  unfold fiberMass; rw [h]

lemma condExp_congr (μ : ι → ℝ) (p : ι → Y) (f : ι → ℝ) {x x' : ι} (h : p x = p x') :
    condExp μ p f x = condExp μ p f x' := by
  unfold condExp fiberMass; rw [h]

/-- The residual `f − E[f | p]` is `μ`-orthogonal to every fibre-constant `h`. -/
lemma condExp_orthogonal (μ : ι → ℝ) (hμ : ∀ x, 0 < μ x) (p : ι → Y) (f h : ι → ℝ)
    (hh : ∀ x x', p x = p x' → h x = h x') :
    ∑ x, μ x * h x * (f x - condExp μ p f x) = 0 := by
  have hsplit : ∑ x, μ x * h x * (f x - condExp μ p f x) =
      ∑ x, μ x * h x * f x - ∑ x, μ x * h x * condExp μ p f x := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hsplit, sub_eq_zero]
  have hexp : ∀ x, μ x * h x * condExp μ p f x =
      ∑ y, if p y = p x then μ x * h x * (μ y * f y) / fiberMass μ p x else 0 := by
    intro x
    unfold condExp
    rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun y _ => by split_ifs <;> ring)
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hstep : ∀ x, (if p y = p x then μ x * h x * (μ y * f y) / fiberMass μ p x else 0) =
      (if p x = p y then μ x else 0) * (h y * (μ y * f y) / fiberMass μ p y) := by
    intro x
    by_cases hxy : p y = p x
    · rw [if_pos hxy, if_pos hxy.symm, hh x y hxy.symm, fiberMass_congr μ p hxy.symm]
      ring
    · rw [if_neg hxy, if_neg (fun e => hxy e.symm)]
      ring
  simp_rw [hstep]
  rw [← Finset.sum_mul]
  show μ y * h y * f y = fiberMass μ p y * (h y * (μ y * f y) / fiberMass μ p y)
  field_simp [(fiberMass_pos μ hμ p y).ne']

/-- Least squares: `E[f | p]` minimizes `E_μ[(f − g)²]` over fibre-constant `g`. -/
lemma condExp_least_squares (μ : ι → ℝ) (hμ : ∀ x, 0 < μ x) (p : ι → Y) (f g : ι → ℝ)
    (hg : ∀ x x', p x = p x' → g x = g x') :
    mean μ (fun x => (f x - condExp μ p f x) ^ 2) ≤ mean μ (fun x => (f x - g x) ^ 2) := by
  have horth := condExp_orthogonal μ hμ p f (fun x => condExp μ p f x - g x)
    (fun x x' h => by rw [condExp_congr μ p f h, hg x x' h])
  have hid : mean μ (fun x => (f x - g x) ^ 2) =
      mean μ (fun x => (f x - condExp μ p f x) ^ 2) +
      2 * (∑ x, μ x * (condExp μ p f x - g x) * (f x - condExp μ p f x)) +
      mean μ (fun x => (condExp μ p f x - g x) ^ 2) := by
    unfold mean
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hid, horth]
  have hnn : 0 ≤ mean μ (fun x => (condExp μ p f x - g x) ^ 2) :=
    mean_nonneg μ (fun x => (hμ x).le) (fun _ => sq_nonneg _)
  linarith

/-- With a single trivial block the heat-bath Dirichlet form is the variance. -/
lemma dirichlet_trivial (μ : ι → ℝ) (hμ1 : ∑ x, μ x = 1) (f : ι → ℝ) :
    dirichlet μ (fun (_ : Unit) (_ : ι) => ()) f = variance μ f := by
  have hc : ∀ x, condExp μ (fun _ : ι => ()) f x = mean μ f := by
    intro x
    simp [condExp, fiberMass, hμ1, mean]
  simp [dirichlet, hc, variance]

end CondExp

/-! ## Holley–Stroock with the measure-dependent heat-bath Dirichlet form -/

section HolleyStroock

variable {Y : Type*} [DecidableEq Y] {κ : Type*} [Fintype κ]

lemma mean_density_upper {μ ν : ι → ℝ} {M : ℝ} (hM : ∀ x, μ x ≤ M * ν x)
    (f : ι → ℝ) (hf : ∀ x, 0 ≤ f x) : mean μ f ≤ M * mean ν f := by
  unfold mean
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  nlinarith [mul_le_mul_of_nonneg_right (hM x) (hf x)]

lemma variance_density_upper {μ ν : ι → ℝ} (hμ1 : ∑ x, μ x = 1) {M : ℝ}
    (hM : ∀ x, μ x ≤ M * ν x) (f : ι → ℝ) : variance μ f ≤ M * variance ν f :=
  (mean_least_squares μ hμ1 f (mean ν f)).trans
    (mean_density_upper hM _ (fun _ => sq_nonneg _))

lemma dirichlet_density_lower {μ ν : ι → ℝ} (hν : ∀ x, 0 < ν x)
    (π : κ → ι → Y) {m : ℝ} (hm : 0 ≤ m) (hden : ∀ x, m * ν x ≤ μ x) (f : ι → ℝ) :
    m * dirichlet ν π f ≤ dirichlet μ π f := by
  unfold dirichlet
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hh := condExp_least_squares ν hν (π i) f (condExp μ (π i) f)
    (fun x x' h => condExp_congr μ (π i) f h)
  refine (mul_le_mul_of_nonneg_left hh hm).trans ?_
  unfold mean
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  nlinarith [mul_le_mul_of_nonneg_right (hden x) (sq_nonneg (f x - condExp μ (π i) f x))]

/-- **Holley–Stroock perturbation** (finite state, heat-bath Dirichlet form of any block
family): a Poincaré inequality for `ν` transfers to `μ` with constant `(M/m)·C` when
`m ν ≤ μ ≤ M ν`. -/
theorem poincare_density_comparison {μ ν : ι → ℝ} (hν : ∀ x, 0 < ν x)
    (hμ1 : ∑ x, μ x = 1) (π : κ → ι → Y) {m M C : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hlower : ∀ x, m * ν x ≤ μ x) (hupper : ∀ x, μ x ≤ M * ν x)
    (hgap : ∀ f : ι → ℝ, variance ν f ≤ C * dirichlet ν π f) (f : ι → ℝ) :
    variance μ f ≤ (M / m * C) * dirichlet μ π f := by
  have hu := (variance_density_upper hμ1 hupper f).trans
    (mul_le_mul_of_nonneg_left (hgap f) hM)
  have hl := dirichlet_density_lower hν π hm.le hlower f
  have hh := mul_le_mul_of_nonneg_left hl (mul_nonneg hM hC)
  have he : (M / m * C) * dirichlet μ π f = (M * C * dirichlet μ π f) / m := by ring
  rw [he]
  apply (le_div_iff₀ hm).mpr
  have ht := mul_le_mul_of_nonneg_right hu hm.le
  nlinarith only [hh, ht]

end HolleyStroock

/-! ## Poincaré ⇒ log-Sobolev with constant `4/m` (finite state) -/

section LSI

lemma scalar_entropy_upper {z b : ℝ} (hz : 0 ≤ z) (hb : 0 < b) :
    b * (z * (Real.log z - Real.log b)) ≤ z ^ 2 - b * z := by
  by_cases hz0 : z = 0
  · simp [hz0]
  have hzp : 0 < z := lt_of_le_of_ne hz (Ne.symm hz0)
  have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hzp hb))
    (mul_nonneg hb.le hz)
  rw [Real.log_div hz0 hb.ne'] at hh
  have he : (b * z) * (z / b - 1) = z ^ 2 - b * z := by
    field_simp
  rw [he] at hh
  simpa only [mul_assoc] using hh

lemma entropy_eq_centered_log (μ g : ι → ℝ) :
    entropy μ g = mean μ (fun x => g x * (Real.log (g x) - Real.log (mean μ g))) := by
  simp only [entropy, mul_sub, mean_sub, mean_mul_const]

lemma entropy_times_mean_le_variance (μ : ι → ℝ) (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (g : ι → ℝ) (hg : ∀ x, 0 ≤ g x) (hp : 0 < mean μ g) :
    mean μ g * entropy μ g ≤ variance μ g := by
  have hh := mean_mono μ hμ0 (fun x => scalar_entropy_upper (hg x) hp)
  rw [mean_const_mul, ← entropy_eq_centered_log, mean_sub, mean_const_mul] at hh
  rw [variance_eq_second_moment μ hμ1]
  nlinarith only [hh]

lemma mean_square_pos (μ : ι → ℝ) (hμ : ∀ x, 0 < μ x) {f : ι → ℝ} (hf : f ≠ 0) :
    0 < mean μ (fun x => f x ^ 2) := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! hh
    exact hf (funext hh)
  exact lt_of_lt_of_le (mul_pos (hμ x) (pow_pos (abs_pos.mpr hx) 2 |>.trans_eq (sq_abs _)))
    (Finset.single_le_sum (fun y _ => mul_nonneg (hμ y).le (sq_nonneg (f y)))
      (Finset.mem_univ x))

/-- `∑ₓ∑ᵧ μₓ μᵧ (f x − f y)² = 2 Var_μ f`. -/
lemma variance_pair_identity (μ : ι → ℝ) (hμ1 : ∑ x, μ x = 1) (f : ι → ℝ) :
    mean μ (fun x => ∑ y, μ y * (f x - f y) ^ 2) = 2 * variance μ f := by
  have hinner : ∀ x, ∑ y, μ y * (f x - f y) ^ 2 =
      f x ^ 2 - 2 * f x * mean μ f + mean μ (fun y => f y ^ 2) := by
    intro x
    have he : ∀ y, μ y * (f x - f y) ^ 2 =
        f x ^ 2 * μ y - 2 * f x * (μ y * f y) + μ y * f y ^ 2 := fun y => by ring
    simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hμ1, mean]
    ring
  simp_rw [hinner]
  rw [mean_add, mean_sub, mean_mul_const, mean_const μ hμ1,
    variance_eq_second_moment μ hμ1]
  have h2 : mean μ (fun x => 2 * f x) = 2 * mean μ f := mean_const_mul μ f 2
  rw [h2]
  ring

lemma square_variance_bound (μ : ι → ℝ) (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    {m : ℝ} (hm : 0 < m) (hmin : ∀ x, m ≤ μ x) (f : ι → ℝ) :
    m * variance μ (fun x => f x ^ 2) ≤ 4 * mean μ (fun x => f x ^ 2) * variance μ f := by
  set E := mean μ (fun x => f x ^ 2) with hEdef
  have hcoord (x : ι) : m * f x ^ 2 ≤ E := by
    calc
      _ ≤ μ x * f x ^ 2 := mul_le_mul_of_nonneg_right (hmin x) (sq_nonneg _)
      _ ≤ _ := Finset.single_le_sum (fun y _ => mul_nonneg (hμ0 y) (sq_nonneg (f y)))
        (Finset.mem_univ x)
  have hdiff (x y : ι) : m * (f x ^ 2 - f y ^ 2) ^ 2 ≤ 4 * E * (f x - f y) ^ 2 := by
    have hsum : m * (f x + f y) ^ 2 ≤ 4 * E := by
      nlinarith [hcoord x, hcoord y, mul_nonneg hm.le (sq_nonneg (f x - f y))]
    have hh := mul_le_mul_of_nonneg_right hsum (sq_nonneg (f x - f y))
    nlinarith only [hh]
  have hh : m * mean μ (fun x => ∑ y, μ y * (f x ^ 2 - f y ^ 2) ^ 2) ≤
      (4 * E) * mean μ (fun x => ∑ y, μ y * (f x - f y) ^ 2) := by
    rw [← mean_const_mul, ← mean_const_mul]
    apply mean_mono μ hμ0
    intro x
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    nlinarith only [mul_le_mul_of_nonneg_left (hdiff x y) (hμ0 y)]
  rw [variance_pair_identity μ hμ1, variance_pair_identity μ hμ1] at hh
  linarith

/-- **Finite-state LSI from the minimum mass**: `Ent_μ(f²) ≤ (4/m) Var_μ(f)` when
`m ≤ μ x` for all `x`. -/
theorem entropy_square_le_variance (μ : ι → ℝ) (hμ : ∀ x, 0 < μ x) (hμ1 : ∑ x, μ x = 1)
    {m : ℝ} (hm : 0 < m) (hmin : ∀ x, m ≤ μ x) (f : ι → ℝ) :
    entropy μ (fun x => f x ^ 2) ≤ (4 / m) * variance μ f := by
  have hμ0 : ∀ x, 0 ≤ μ x := fun x => (hμ x).le
  by_cases hf0 : f = 0
  · subst hf0
    simp [entropy, variance, mean]
  have hp := mean_square_pos μ hμ hf0
  have he := entropy_times_mean_le_variance μ hμ0 hμ1 (fun x => f x ^ 2)
    (fun x => sq_nonneg _) hp
  have hv := square_variance_bound μ hμ0 hμ1 hm hmin f
  have hh := (mul_le_mul_of_nonneg_left he hm.le).trans hv
  have hc : m * entropy μ (fun x => f x ^ 2) ≤ 4 * variance μ f := by
    apply (mul_le_mul_iff_left₀ hp).mp
    nlinarith only [hh]
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  linarith

/-- **Poincaré ⇒ log-Sobolev** (finite state): a Poincaré inequality `Var_μ ≤ C·D` for any functional `D` gives `Ent_μ(f²) ≤ (4/m)·C·D(f)`. -/
theorem logSobolev_of_poincare (μ : ι → ℝ) (hμ : ∀ x, 0 < μ x) (hμ1 : ∑ x, μ x = 1)
    {m C : ℝ} (hm : 0 < m) (hmin : ∀ x, m ≤ μ x) (D : (ι → ℝ) → ℝ)
    (hgap : ∀ f : ι → ℝ, variance μ f ≤ C * D f) (f : ι → ℝ) :
    entropy μ (fun x => f x ^ 2) ≤ (4 / m * C) * D f := by
  have hb : 0 ≤ 4 / m := div_nonneg (by norm_num) hm.le
  calc
    _ ≤ (4 / m) * variance μ f := entropy_square_le_variance μ hμ hμ1 hm hmin f
    _ ≤ (4 / m) * (C * D f) := mul_le_mul_of_nonneg_left (hgap f) hb
    _ = _ := by ring

end LSI

/-! ## Non-vacuity witnesses on two points -/

/-- Uniform weight on `Fin 2`. -/
def unif2 : Fin 2 → ℝ := fun _ => 1 / 2

/-- The tilted weight `(1/3, 2/3)` on `Fin 2`. -/
def tilt2 : Fin 2 → ℝ := ![1 / 3, 2 / 3]

lemma unif2_pos : ∀ x, 0 < unif2 x := fun _ => by norm_num [unif2]
lemma unif2_sum : ∑ x, unif2 x = 1 := by norm_num [unif2]
lemma tilt2_pos : ∀ x, 0 < tilt2 x := by
  intro x; fin_cases x <;> norm_num [tilt2]
lemma tilt2_sum : ∑ x, tilt2 x = 1 := by
  simp [tilt2, Fin.sum_univ_two]; norm_num

/-- All hypotheses of `poincare_density_comparison` hold for `μ = (1/3, 2/3)`, `ν` uniform,
one trivial block, `m = 2/3`, `M = 4/3`, `C = 1`. -/
theorem poincare_density_comparison_nonvacuous (f : Fin 2 → ℝ) :
    variance tilt2 f ≤ ((4 / 3) / (2 / 3) * 1) *
      dirichlet tilt2 (fun (_ : Unit) (_ : Fin 2) => ()) f := by
  refine poincare_density_comparison unif2_pos tilt2_sum _
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ f
  · intro x; fin_cases x <;> norm_num [tilt2, unif2]
  · intro x; fin_cases x <;> norm_num [tilt2, unif2]
  · intro g; rw [dirichlet_trivial unif2 unif2_sum]; linarith

/-- All hypotheses of `logSobolev_of_poincare` hold for the uniform weight on `Fin 2`
(`m = 1/2`, `D = Var`, `C = 1`). -/
theorem logSobolev_of_poincare_nonvacuous (f : Fin 2 → ℝ) :
    entropy unif2 (fun x => f x ^ 2) ≤ (4 / (1 / 2) * 1) * variance unif2 f :=
  logSobolev_of_poincare (m := 1 / 2) (C := 1) unif2 unif2_pos unif2_sum (by norm_num)
    (fun _ => le_of_eq rfl) (variance unif2) (fun g => by linarith) f

end

end MathIR.Techniques.FiniteFunctionalInequalities

#print axioms MathIR.Techniques.FiniteFunctionalInequalities.condExp_least_squares
#print axioms MathIR.Techniques.FiniteFunctionalInequalities.poincare_density_comparison
#print axioms MathIR.Techniques.FiniteFunctionalInequalities.entropy_square_le_variance
#print axioms MathIR.Techniques.FiniteFunctionalInequalities.logSobolev_of_poincare
#print axioms MathIR.Techniques.FiniteFunctionalInequalities.poincare_density_comparison_nonvacuous
#print axioms MathIR.Techniques.FiniteFunctionalInequalities.logSobolev_of_poincare_nonvacuous
