/-
  MathIR/Bridge/PolynomialSOSBridge.lean
  --------------------------------------
  Phase 4 Pilot B:
  Connects MLX2 dense coefficient-array polynomials (`MathIR.Core.IntPoly`) and
  cleared-denominator interval SOS certificates (`IntervalSOSCert`) to Mathlib
  `Polynomial ℝ` and continuous real interval integrals:
    1. Exact interpretation homomorphisms (`eval_interpPolyR_add`, `eval_interpPolyR_scale`,
       `eval_interpPolyR_mul`, `eval_interpPolyR_trim` handling trailing zeros).
    2. Exact cleared-denominator interval SOS soundness (`checkIntervalSOS_sound_real`):
       for ANY `P : IntPoly` and accepted `cert : IntervalSOSCert`,
       `∀ x : ℝ, -cert.radius ≤ x ∧ x ≤ cert.radius → 0 ≤ Polynomial.eval x (interpPolyR P)`.
    3. Integer-vs-Real positivity counterexample (`adjacent_root_negative_between_roots`):
       `(x - 2)(x - 3) ≥ 0` for all `x : Int`, yet at `x = 5/2 : ℝ`, `(x - 2)(x - 3) = -1/4 < 0`.
    4. Continuous interval measure integral bound (`interval_sos_integral_nonneg`):
       an accepted SOS certificate certifies `0 ≤ ∫ x in (-R : ℝ)..R, Polynomial.eval x (interpPolyR P)`
       under Mathlib Lebesgue interval integration!
-/

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathIR.Core.Schema

open MathIR.Core

namespace MathIR.Bridge.PolynomialSOS

/-- Interpret dense LSB-first integer coefficient list into Mathlib `Polynomial ℝ`. -/
noncomputable def interpPolyR : IntPoly → Polynomial ℝ
  | [] => 0
  | c :: cs => Polynomial.C (c : ℝ) + Polynomial.X * interpPolyR cs

lemma eval_interpPolyR_nil (x : ℝ) : Polynomial.eval x (interpPolyR []) = 0 := by
  simp [interpPolyR]

lemma eval_interpPolyR_cons (c : Int) (cs : IntPoly) (x : ℝ) :
    Polynomial.eval x (interpPolyR (c :: cs)) = (c : ℝ) + x * Polynomial.eval x (interpPolyR cs) := by
  simp [interpPolyR]

/-- Exact addition homomorphism for `interpPolyR`. -/
theorem eval_interpPolyR_add (p q : IntPoly) (x : ℝ) :
    Polynomial.eval x (interpPolyR (addIntPoly p q)) =
      Polynomial.eval x (interpPolyR p) + Polynomial.eval x (interpPolyR q) := by
  induction p generalizing q with
  | nil => simp [addIntPoly, interpPolyR]
  | cons a as ih =>
    cases q with
    | nil => simp [addIntPoly, interpPolyR]
    | cons b bs =>
      simp only [addIntPoly, eval_interpPolyR_cons, ih bs]
      push_cast
      ring

/-- Exact scalar-multiplication homomorphism for `interpPolyR`. -/
theorem eval_interpPolyR_scale (c : Int) (p : IntPoly) (x : ℝ) :
    Polynomial.eval x (interpPolyR (scaleIntPoly c p)) =
      (c : ℝ) * Polynomial.eval x (interpPolyR p) := by
  induction p with
  | nil => simp [scaleIntPoly, interpPolyR]
  | cons a as ih =>
    simp only [scaleIntPoly, eval_interpPolyR_cons, ih]
    push_cast
    ring

/-- Exact polynomial-multiplication homomorphism for `interpPolyR`. -/
theorem eval_interpPolyR_mul (p q : IntPoly) (x : ℝ) :
    Polynomial.eval x (interpPolyR (mulIntPoly p q)) =
      Polynomial.eval x (interpPolyR p) * Polynomial.eval x (interpPolyR q) := by
  induction p with
  | nil => simp [mulIntPoly, interpPolyR]
  | cons a as ih =>
    simp only [mulIntPoly, eval_interpPolyR_add, eval_interpPolyR_scale, eval_interpPolyR_cons, ih]
    push_cast
    ring

/-- Trailing-zero normalization preserves real polynomial evaluation identically. -/
theorem eval_interpPolyR_trim (p : IntPoly) (x : ℝ) :
    Polynomial.eval x (interpPolyR (trimPolyAux p)) = Polynomial.eval x (interpPolyR p) := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [trimPolyAux]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
      rcases h with ⟨ha, hempty⟩
      rw [ha, eval_interpPolyR_nil, eval_interpPolyR_cons, ← ih, hempty, eval_interpPolyR_nil]
      simp
    · rw [eval_interpPolyR_cons, eval_interpPolyR_cons, ih]

lemma eval_sumWeightedSq_nonneg (terms : List (Int × IntPoly))
    (hw : terms.all (fun t => decide (0 ≤ t.1)) = true) (x : ℝ) :
    0 ≤ Polynomial.eval x (interpPolyR (sumWeightedSq terms)) := by
  induction terms with
  | nil => simp [sumWeightedSq, interpPolyR]
  | cons hd tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hw
    rcases hw with ⟨h1, htl⟩
    simp only [sumWeightedSq, eval_interpPolyR_add, eval_interpPolyR_scale, eval_interpPolyR_mul]
    have hwR : (0 : ℝ) ≤ (hd.1 : ℝ) := by exact_mod_cast h1
    have hsq : 0 ≤ Polynomial.eval x (interpPolyR hd.2) * Polynomial.eval x (interpPolyR hd.2) :=
      mul_self_nonneg _
    exact add_nonneg (mul_nonneg hwR hsq) (ih htl)

/-- **Pilot B Headline Soundness Theorem (`checkIntervalSOS_sound_real`):**
    If `checkIntervalSOS P cert = true` accepts a cleared-denominator SOS decomposition
    `c * P = ∑ w_i Q_i^2 + (R^2 - x^2) ∑ v_j S_j^2` with `c > 0`, `w_i ≥ 0`, `v_j ≥ 0`,
    then `Polynomial.eval x (interpPolyR P) ≥ 0` for EVERY real `x ∈ [-R, R]`! -/
theorem checkIntervalSOS_sound_real (P : IntPoly) (cert : IntervalSOSCert)
    (hok : checkIntervalSOS P cert = true) (x : ℝ)
    (hx : -(cert.radius : ℝ) ≤ x ∧ x ≤ (cert.radius : ℝ)) :
    0 ≤ Polynomial.eval x (interpPolyR P) := by
  unfold checkIntervalSOS at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨hwOk, hvOk⟩, hpolyEq⟩
  unfold polyEq at hpolyEq
  simp only [decide_eq_true_eq] at hpolyEq
  have hevalEq :
      Polynomial.eval x (interpPolyR (scaleIntPoly (cert.c : Int) P)) =
        Polynomial.eval x
          (interpPolyR
            (addIntPoly (sumWeightedSq cert.sqTerms)
              (mulIntPoly (intervalWeightPoly cert.radius) (sumWeightedSq cert.bndTerms)))) := by
    rw [← eval_interpPolyR_trim, hpolyEq, eval_interpPolyR_trim]
  rw [eval_interpPolyR_scale, eval_interpPolyR_add, eval_interpPolyR_mul] at hevalEq
  have h1 : 0 ≤ Polynomial.eval x (interpPolyR (sumWeightedSq cert.sqTerms)) :=
    eval_sumWeightedSq_nonneg cert.sqTerms hwOk x
  have h2 : 0 ≤ Polynomial.eval x (interpPolyR (sumWeightedSq cert.bndTerms)) :=
    eval_sumWeightedSq_nonneg cert.bndTerms hvOk x
  have hwt : 0 ≤ Polynomial.eval x (interpPolyR (intervalWeightPoly cert.radius)) := by
    simp only [intervalWeightPoly, eval_interpPolyR_cons, eval_interpPolyR_nil]
    push_cast
    nlinarith [hx.1, hx.2]
  have hrhs : 0 ≤ (cert.c : ℝ) * Polynomial.eval x (interpPolyR P) := by
    push_cast at hevalEq
    rw [hevalEq]
    exact add_nonneg h1 (mul_nonneg hwt h2)
  have hc_pos : (0 : ℝ) < (cert.c : ℝ) := by exact_mod_cast cert.c_pos
  nlinarith

/-- Unit-interval specialization (`cert.radius = 1`) of `checkIntervalSOS_sound_real`. -/
theorem checkIntervalSOS_unit_sound_real (P : IntPoly) (cert : IntervalSOSCert)
    (hok : checkIntervalSOS P cert = true) (hR : cert.radius = 1) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ Polynomial.eval x (interpPolyR P) := by
  intro x hx
  exact checkIntervalSOS_sound_real P cert hok x (by simpa [hR] using hx)

/-- Affine-shifted defect-region lower bound from a unit-interval SOS certificate:
    if `Q_def(a * x + b) = scale * (P(x) - D)` with `scale > 0`, `a * x + b ∈ [-1, 1]`
    for all `x ∈ [lo, hi]`, and `Q_def` passes `checkIntervalSOS` with `radius = 1`,
    then `D ≤ P(x)` for every real `x ∈ [lo, hi]`. -/
theorem checkIntervalSOS_shifted_lower_bound
    (P Q_def : IntPoly) (cert : IntervalSOSCert) (lo hi a b D scale : ℝ)
    (hok : checkIntervalSOS Q_def cert = true) (hR : cert.radius = 1)
    (hscale : 0 < scale)
    (hmap : ∀ x ∈ Set.Icc lo hi, a * x + b ∈ Set.Icc (-1 : ℝ) 1)
    (hshift : ∀ x : ℝ, Polynomial.eval (a * x + b) (interpPolyR Q_def) =
      scale * (Polynomial.eval x (interpPolyR P) - D)) :
    ∀ x ∈ Set.Icc lo hi, D ≤ Polynomial.eval x (interpPolyR P) := by
  intro x hx
  have hge := checkIntervalSOS_unit_sound_real Q_def cert hok hR (a * x + b) (hmap x hx)
  rw [hshift x] at hge
  nlinarith

/-- **Weighted Continuous Measure Integral Bound (`interval_sos_weighted_integral_nonneg`):**
    Any accepted SOS certificate on `[-R, R]` (`R ≥ 0`) certifies nonnegativity of
    the weighted continuous Lebesgue interval integral
    `∫ x in (-R : ℝ)..R, Polynomial.eval x (interpPolyR P) * w x` for any weight `w ≥ 0` on `[-R, R]`. -/
theorem interval_sos_weighted_integral_nonneg (P : IntPoly) (cert : IntervalSOSCert)
    (hok : checkIntervalSOS P cert = true) (hR : 0 ≤ cert.radius)
    (w : ℝ → ℝ) (hw : ∀ x ∈ Set.Icc (-(cert.radius : ℝ)) (cert.radius : ℝ), 0 ≤ w x) :
    0 ≤ ∫ x in (-(cert.radius : ℝ))..(cert.radius : ℝ),
      Polynomial.eval x (interpPolyR P) * w x := by
  have hle : -(cert.radius : ℝ) ≤ (cert.radius : ℝ) := by
    have hR' : (0 : ℝ) ≤ (cert.radius : ℝ) := by exact_mod_cast hR
    linarith
  apply intervalIntegral.integral_nonneg hle
  intro x hx
  exact mul_nonneg (checkIntervalSOS_sound_real P cert hok x hx) (hw x hx)

/-- **Continuous Measure Integral Bound (`interval_sos_integral_nonneg`):**
    Any accepted SOS certificate on `[-R, R]` (`R ≥ 0`) certifies nonnegativity of
    the continuous Lebesgue interval integral `∫ x in (-R : ℝ)..R, Polynomial.eval x (interpPolyR P)`. -/
theorem interval_sos_integral_nonneg (P : IntPoly) (cert : IntervalSOSCert)
    (hok : checkIntervalSOS P cert = true) (hR : 0 ≤ cert.radius) :
    0 ≤ ∫ x in (-(cert.radius : ℝ))..(cert.radius : ℝ), Polynomial.eval x (interpPolyR P) := by
  simpa using interval_sos_weighted_integral_nonneg P cert hok hR (fun _ => 1) (fun _ _ => zero_le_one)

/-- Unit-interval (`[-1, 1]`) specialization of `interval_sos_integral_nonneg`. -/
theorem interval_sos_unit_integral_nonneg (P : IntPoly) (cert : IntervalSOSCert)
    (hok : checkIntervalSOS P cert = true) (hR : cert.radius = 1) :
    0 ≤ ∫ x in (-1 : ℝ)..(1 : ℝ), Polynomial.eval x (interpPolyR P) := by
  have hR0 : 0 ≤ cert.radius := by omega
  simpa [hR] using interval_sos_integral_nonneg P cert hok hR0

/-- **Adversarial Control (Integer Positivity ≠ Real Interval Positivity):**
    The adjacent-root polynomial `(x - 2)(x - 3)` is nonnegative at EVERY integer `m : Int`,
    yet strictly negative (`-1/4 < 0`) at `x = 5/2 : ℝ` between its integer roots! -/
theorem adjacent_root_negative_between_roots :
    (∀ m : Int, 0 ≤ (m - 2) * (m - 3)) ∧
    ((5 / 2 : ℝ) - 2) * ((5 / 2 : ℝ) - 3) = -(1 / 4 : ℝ) ∧
    ((5 / 2 : ℝ) - 2) * ((5 / 2 : ℝ) - 3) < 0 := by
  refine ⟨fun m => ?_, by norm_num, by norm_num⟩
  by_cases h : m ≤ 2
  · have h1 : m - 2 ≤ 0 := by omega
    have h2 : m - 3 ≤ 0 := by omega
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  · have h1 : 0 ≤ m - 2 := by omega
    have h2 : 0 ≤ m - 3 := by omega
    exact mul_nonneg h1 h2

end MathIR.Bridge.PolynomialSOS
