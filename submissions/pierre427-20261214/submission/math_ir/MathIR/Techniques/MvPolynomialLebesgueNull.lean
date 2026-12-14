/-
  MathIR/Techniques/MvPolynomialLebesgueNull.lean
  -----------------------------------------------
  Reusable Product-Lebesgue Null-Set Infrastructure for Nonzero Real Multivariate Polynomials
  (`MvPolynomial (Fin k) ℝ` and arbitrary `[Fintype ι]`, `seq 3757`, 2026-12-02;
  `leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`, zero `admit`, zero
  `axiom`, zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]` only).

  What IS formally proved (all KERNEL-CHECKED):

  1. **Core `Fin k` Product-Lebesgue Null-Set Theorem (`Section 1`):**
     - `mvPolynomial_eval_continuous`, `mvPolynomial_eval_measurable`,
       `measurableSet_mvPolynomial_zeroLocus`: continuity of polynomial evaluation on `ι → ℝ`
       for any `ι`, measurability and measurable zero locus for any `[Countable ι]`.
     - `mvPolynomial_fin_ae_ne_zero` & `mvPolynomial_fin_volume_zeroLocus_eq_zero`:
       for every `k : ℕ` and `p : MvPolynomial (Fin k) ℝ` with `p ≠ 0`,
       `∀ᵐ x ∂(volume : Measure (Fin k → ℝ)), MvPolynomial.eval x p ≠ 0`, equivalently
       `volume {x : Fin k → ℝ | MvPolynomial.eval x p = 0} = 0`.
       Proved by induction on `k` via `MvPolynomial.finSuccEquiv`, `MvPolynomial.eval_eq_eval_mv_eval'`,
       `Polynomial.finite_setOf_isRoot`, `MeasureTheory.volume_preserving_piFinSuccAbove`, and
       `MeasureTheory.ae_prod_iff_ae_ae`.

  2. **Reusable Corollaries for Arbitrary `Fintype` Coordinates, Witnesses, and Cleared Denominators (`Section 2`):**
     - `mvPolynomial_fintype_ae_ne_zero` & `mvPolynomial_fintype_volume_zeroLocus_eq_zero`:
       transports the `Fin k` theorem to any `[Fintype ι]` via `Fintype.equivFin ι`,
       `MvPolynomial.renameEquiv`, and `MeasureTheory.volume_preserving_piCongrLeft`.
     - `mvPolynomial_volume_zeroLocus_eq_zero_of_exists_ne_zero`:
       witness form (`(∃ x₀, MvPolynomial.eval x₀ p ≠ 0) → volume {x | MvPolynomial.eval x p = 0} = 0`).
     - `volume_subset_zeroLocus_eq_zero_of_exists_ne_zero`:
       monotonicity form for any subset `S ⊆ {x | MvPolynomial.eval x p = 0}`.
     - `volume_zeroLocus_eq_zero_of_denom_mul_eq_mvPolynomial`:
       cleared-denominator rational form (`∀ x, denom x ≠ 0`, `∀ x, denom x * f x = eval x p`,
       `∃ x₀, f x₀ ≠ 0` implies `volume {x | f x = 0} = 0`; the subset form follows by
       `measure_mono_null` but is not stated as a separate theorem).
     - `volume_commonZeroLocus_eq_zero_of_exists_ne_zero`:
       vector-valued / family form (`(∃ a x₀, eval x₀ (p a) ≠ 0) → volume {x | ∀ a, eval x (p a) = 0} = 0`).

  classification: derived_lemma (reusable product-Lebesgue null-set theorem for nonzero real
    multivariate polynomials and cleared-denominator rational functions, P0 joint-reference
    infrastructure).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does not formalize the coordinate-specific Cayley/stereographic chart or the Wilson toron
    null-set theorem (which is the next unit built on top of this lemma).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.Polynomial

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace MathIR.Techniques.MvPolynomialLebesgueNull

-- ============================================================================
-- Section 1: Continuity, Measurability, and Core `Fin k` Null-Set Theorem
-- ============================================================================

section CoreFin

/-- Evaluation `x ↦ MvPolynomial.eval x p` is continuous on `ι → ℝ` for any `p : MvPolynomial ι ℝ`. -/
lemma mvPolynomial_eval_continuous {ι : Type*} (p : MvPolynomial ι ℝ) :
    Continuous (fun x : ι → ℝ => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq =>
    simp_rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp_rw [map_mul, MvPolynomial.eval_X]
    exact hp.mul (continuous_apply i)

/-- Evaluation `x ↦ MvPolynomial.eval x p` is measurable on `ι → ℝ` for any `[Countable ι]`. -/
lemma mvPolynomial_eval_measurable {ι : Type*} [Countable ι] (p : MvPolynomial ι ℝ) :
    Measurable (fun x : ι → ℝ => MvPolynomial.eval x p) :=
  (mvPolynomial_eval_continuous p).measurable

/-- The zero locus `{x : ι → ℝ | MvPolynomial.eval x p = 0}` is closed and hence measurable. -/
lemma measurableSet_mvPolynomial_zeroLocus {ι : Type*} [Countable ι] (p : MvPolynomial ι ℝ) :
    MeasurableSet {x : ι → ℝ | MvPolynomial.eval x p = 0} :=
  (isClosed_eq (mvPolynomial_eval_continuous p) continuous_const).measurableSet

/-- **Core Product-Lebesgue Null-Set Theorem (`Fin k`):**
If `p : MvPolynomial (Fin k) ℝ` is nonzero, then `MvPolynomial.eval x p ≠ 0` for
product-Lebesgue almost every `x : Fin k → ℝ`. -/
theorem mvPolynomial_fin_ae_ne_zero :
    ∀ {k : ℕ} (p : MvPolynomial (Fin k) ℝ), p ≠ 0 →
      ∀ᵐ x ∂(volume : Measure (Fin k → ℝ)), MvPolynomial.eval x p ≠ 0
  | 0, p, hp => by
    have hcoeff : MvPolynomial.coeff 0 p ≠ 0 := by
      intro h0
      apply hp
      ext d
      have hd : d = 0 := Subsingleton.elim d 0
      rw [hd, h0, MvPolynomial.coeff_zero]
    refine Eventually.of_forall fun x => ?_
    have heval : MvPolynomial.eval x p = MvPolynomial.coeff 0 p := by
      rw [MvPolynomial.eval_eq']
      have hsub : ∀ d : Fin 0 →₀ ℕ, d = 0 := fun d => Subsingleton.elim d 0
      have hsupp : p.support ⊆ {0} := fun d _ => by simp [hsub d]
      rw [Finset.sum_subset hsupp (fun d _ hd => by
        have hcd : MvPolynomial.coeff d p = 0 := by
          simpa [MvPolynomial.mem_support_iff] using hd
        rw [hcd, zero_mul])]
      simp
    rw [heval]
    exact hcoeff
  | k + 1, p, hp => by
    let q : Polynomial (MvPolynomial (Fin k) ℝ) := MvPolynomial.finSuccEquiv ℝ k p
    have hq_ne : q ≠ 0 := by
      intro hq0
      apply hp
      exact (MvPolynomial.finSuccEquiv ℝ k).injective (by simpa [q] using hq0)
    have hex_coeff : ∃ d : ℕ, q.coeff d ≠ 0 := by
      by_contra hall
      apply hq_ne
      exact Polynomial.ext fun d => by
        by_contra h
        exact hall ⟨d, h⟩
    obtain ⟨d, hd⟩ := hex_coeff
    have hae_y : ∀ᵐ y ∂(volume : Measure (Fin k → ℝ)), MvPolynomial.eval y (q.coeff d) ≠ 0 :=
      mvPolynomial_fin_ae_ne_zero (q.coeff d) hd
    -- Product-measure `ae` statement on `ℝ × (Fin k → ℝ)` via Fubini (`ae_prod_iff_ae_ae`)
    have hcons_cont : Continuous (fun z : ℝ × (Fin k → ℝ) => Fin.cons (α := fun _ => ℝ) z.1 z.2) := by
      refine continuous_pi fun i => ?_
      refine Fin.cases ?_ ?_ i
      · exact continuous_fst
      · intro j; exact (continuous_apply j).comp continuous_snd
    have hcons_swap : Continuous (fun z : (Fin k → ℝ) × ℝ => Fin.cons (α := fun _ => ℝ) z.2 z.1) :=
      hcons_cont.comp continuous_swap
    have hae_prod_swap : ∀ᵐ z : (Fin k → ℝ) × ℝ ∂((volume : Measure (Fin k → ℝ)).prod (volume : Measure ℝ)),
        MvPolynomial.eval (Fin.cons (α := fun _ => ℝ) z.2 z.1) p ≠ 0 := by
      have hm_swap : MeasurableSet
          {z : (Fin k → ℝ) × ℝ | MvPolynomial.eval (Fin.cons (α := fun _ => ℝ) z.2 z.1) p ≠ 0} :=
        ((isClosed_eq ((mvPolynomial_eval_continuous p).comp hcons_swap) continuous_const).measurableSet).compl
      rw [Measure.ae_prod_iff_ae_ae hm_swap]
      filter_upwards [hae_y] with y hy
      let ry : Polynomial ℝ := q.map (MvPolynomial.eval y)
      have hry_ne : ry ≠ 0 := by
        intro h0
        have hcd : ry.coeff d = 0 := by rw [h0, Polynomial.coeff_zero]
        rw [Polynomial.coeff_map] at hcd
        exact hy hcd
      have hfin : {t : ℝ | ry.IsRoot t}.Finite := Polynomial.finite_setOf_isRoot hry_ne
      have hnull : (volume : Measure ℝ) {t : ℝ | ry.IsRoot t} = 0 := hfin.measure_zero volume
      have hae_t : ∀ᵐ t ∂(volume : Measure ℝ), ¬ ry.IsRoot t := by
        simpa [ae_iff] using hnull
      filter_upwards [hae_t] with t ht
      have heval : MvPolynomial.eval (Fin.cons (α := fun _ => ℝ) t y) p = Polynomial.eval t ry := by
        have h1 := MvPolynomial.eval_eq_eval_mv_eval' (R := ℝ) (n := k) y t p
        simpa [ry, q] using h1
      rw [heval]
      exact ht
    have hae_prod : ∀ᵐ z : ℝ × (Fin k → ℝ) ∂((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))),
        MvPolynomial.eval (Fin.cons (α := fun _ => ℝ) z.1 z.2) p ≠ 0 :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae_prod_swap
    -- Pull back along `volume_preserving_piFinSuccAbove` at index `0`
    have hfwd := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hae_x := hfwd.quasiMeasurePreserving.ae hae_prod
    filter_upwards [hae_x] with x hx
    have hrec : Fin.cons (α := fun _ => ℝ) (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
    have hpi : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0 x) = (x 0, Fin.tail x) := by
      ext
      · rfl
      · rfl
    rw [hpi, hrec] at hx
    exact hx

/-- Equivalent measure-zero formulation on `Fin k → ℝ`:
for any nonzero `p : MvPolynomial (Fin k) ℝ`, `volume {x | MvPolynomial.eval x p = 0} = 0`. -/
theorem mvPolynomial_fin_volume_zeroLocus_eq_zero {k : ℕ} (p : MvPolynomial (Fin k) ℝ)
    (hp : p ≠ 0) :
    (volume : Measure (Fin k → ℝ)) {x : Fin k → ℝ | MvPolynomial.eval x p = 0} = 0 := by
  simpa [ae_iff] using mvPolynomial_fin_ae_ne_zero p hp

end CoreFin

-- ============================================================================
-- Section 2: Reusable Corollaries (`Fintype`, Witnesses, Cleared Denominators)
-- ============================================================================

section Corollaries

/-- **Arbitrary `Fintype` Product-Lebesgue Null-Set Theorem (`ae` form):**
For any `[Fintype ι]` and nonzero `p : MvPolynomial ι ℝ`, `MvPolynomial.eval x p ≠ 0`
for product-Lebesgue almost every `x : ι → ℝ`. -/
theorem mvPolynomial_fintype_ae_ne_zero {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ)
    (hp : p ≠ 0) :
    ∀ᵐ x ∂(volume : Measure (ι → ℝ)), MvPolynomial.eval x p ≠ 0 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let p' : MvPolynomial (Fin (Fintype.card ι)) ℝ := MvPolynomial.rename e p
  have hp' : p' ≠ 0 := by
    intro h0
    apply hp
    exact (MvPolynomial.renameEquiv ℝ e).injective (by simpa [p'] using h0)
  have hae' : ∀ᵐ y ∂(volume : Measure (Fin (Fintype.card ι) → ℝ)), MvPolynomial.eval y p' ≠ 0 :=
    mvPolynomial_fin_ae_ne_zero p' hp'
  have hmp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => ℝ) e)
      (volume : Measure (ι → ℝ))
      (volume : Measure (Fin (Fintype.card ι) → ℝ)) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card ι) => (volume : Measure ℝ)) e
  have hae := hmp.quasiMeasurePreserving.ae hae'
  filter_upwards [hae] with x hx
  have heval : MvPolynomial.eval (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x) p' =
      MvPolynomial.eval x p := by
    dsimp only [p']
    rw [MvPolynomial.eval_rename]
    refine congrArg (fun f => MvPolynomial.eval f p) (funext fun i => ?_)
    exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e x i
  rwa [heval] at hx

/-- **Arbitrary `Fintype` Product-Lebesgue Null-Set Theorem (measure-zero form):**
For any `[Fintype ι]` and nonzero `p : MvPolynomial ι ℝ`,
`volume {x : ι → ℝ | MvPolynomial.eval x p = 0} = 0`. -/
theorem mvPolynomial_fintype_volume_zeroLocus_eq_zero {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℝ) (hp : p ≠ 0) :
    (volume : Measure (ι → ℝ)) {x : ι → ℝ | MvPolynomial.eval x p = 0} = 0 := by
  simpa [ae_iff] using mvPolynomial_fintype_ae_ne_zero p hp

/-- **Point-Witness Form:** If `∃ x₀ : ι → ℝ, MvPolynomial.eval x₀ p ≠ 0`, then `p ≠ 0` and
`volume {x : ι → ℝ | MvPolynomial.eval x p = 0} = 0`. -/
theorem mvPolynomial_volume_zeroLocus_eq_zero_of_exists_ne_zero {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℝ) (hwit : ∃ x₀ : ι → ℝ, MvPolynomial.eval x₀ p ≠ 0) :
    (volume : Measure (ι → ℝ)) {x : ι → ℝ | MvPolynomial.eval x p = 0} = 0 := by
  obtain ⟨x₀, hx₀⟩ := hwit
  have hp : p ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hx₀
    exact hx₀ rfl
  exact mvPolynomial_fintype_volume_zeroLocus_eq_zero p hp

/-- **Subset Monotonicity Form:** Any subset `S` contained in the zero locus of a polynomial with
a nonvanishing witness has product-Lebesgue measure zero (even without proving `MeasurableSet S`). -/
theorem volume_subset_zeroLocus_eq_zero_of_exists_ne_zero {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℝ) (hwit : ∃ x₀ : ι → ℝ, MvPolynomial.eval x₀ p ≠ 0)
    {S : Set (ι → ℝ)} (hS : S ⊆ {x : ι → ℝ | MvPolynomial.eval x p = 0}) :
    (volume : Measure (ι → ℝ)) S = 0 :=
  measure_mono_null hS (mvPolynomial_volume_zeroLocus_eq_zero_of_exists_ne_zero p hwit)

/-- **Cleared-Denominator Rational Form (for Cayley / Stereographic Pullbacks):**
If `denom x ≠ 0` everywhere, `denom x * f x = MvPolynomial.eval x p` everywhere, and `f` has a
nonvanishing witness `∃ x₀, f x₀ ≠ 0`, then `volume {x | f x = 0} = 0` (every subset
`S ⊆ {x | f x = 0}` then has `volume S = 0` by `measure_mono_null`; not stated here). -/
theorem volume_zeroLocus_eq_zero_of_denom_mul_eq_mvPolynomial {ι : Type*} [Fintype ι]
    (f denom : (ι → ℝ) → ℝ) (p : MvPolynomial ι ℝ)
    (hdenom : ∀ x, denom x ≠ 0)
    (heq : ∀ x, denom x * f x = MvPolynomial.eval x p)
    (hwit : ∃ x₀ : ι → ℝ, f x₀ ≠ 0) :
    (volume : Measure (ι → ℝ)) {x : ι → ℝ | f x = 0} = 0 := by
  obtain ⟨x₀, hx₀⟩ := hwit
  have hp_wit : ∃ x₀ : ι → ℝ, MvPolynomial.eval x₀ p ≠ 0 :=
    ⟨x₀, by rw [← heq x₀]; exact mul_ne_zero (hdenom x₀) hx₀⟩
  refine volume_subset_zeroLocus_eq_zero_of_exists_ne_zero p hp_wit fun x hx => ?_
  change MvPolynomial.eval x p = 0
  rw [← heq x, hx, mul_zero]

/-- **Vector-Valued / Family Common-Zero-Locus Form:**
If a family of polynomials `p : α → MvPolynomial ι ℝ` has at least one component `a` and point `x₀`
with `MvPolynomial.eval x₀ (p a) ≠ 0`, then their common zero locus has product-Lebesgue measure `0`. -/
theorem volume_commonZeroLocus_eq_zero_of_exists_ne_zero {ι α : Type*} [Fintype ι]
    (p : α → MvPolynomial ι ℝ)
    (hwit : ∃ (a : α) (x₀ : ι → ℝ), MvPolynomial.eval x₀ (p a) ≠ 0) :
    (volume : Measure (ι → ℝ)) {x : ι → ℝ | ∀ a : α, MvPolynomial.eval x (p a) = 0} = 0 := by
  obtain ⟨a, x₀, hx₀⟩ := hwit
  exact volume_subset_zeroLocus_eq_zero_of_exists_ne_zero (p a) ⟨x₀, hx₀⟩ fun _ hx => hx a

end Corollaries

-- ============================================================================
-- Strict Standard-Axiom Audit (`[propext, Classical.choice, Quot.sound]` only)
-- ============================================================================

#print axioms mvPolynomial_eval_continuous
#print axioms measurableSet_mvPolynomial_zeroLocus
#print axioms mvPolynomial_fin_ae_ne_zero
#print axioms mvPolynomial_fin_volume_zeroLocus_eq_zero
#print axioms mvPolynomial_fintype_ae_ne_zero
#print axioms mvPolynomial_fintype_volume_zeroLocus_eq_zero
#print axioms mvPolynomial_volume_zeroLocus_eq_zero_of_exists_ne_zero
#print axioms volume_subset_zeroLocus_eq_zero_of_exists_ne_zero
#print axioms volume_zeroLocus_eq_zero_of_denom_mul_eq_mvPolynomial
#print axioms volume_commonZeroLocus_eq_zero_of_exists_ne_zero

end MathIR.Techniques.MvPolynomialLebesgueNull
