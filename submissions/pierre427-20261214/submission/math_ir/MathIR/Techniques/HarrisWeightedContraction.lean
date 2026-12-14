/-
  MathIR/Techniques/HarrisWeightedContraction.lean
  ------------------------------------------------
  Harris' ergodic theorem in the Hairer–Mattingly weighted-norm form, and an averaged
  (partial) minorization contraction for mixture kernels.

  Literature (known theorems; this is a first formalization in this tree, not new mathematics):
  * M. Hairer, J. C. Mattingly, "Yet another look at Harris' ergodic theorem for Markov chains",
    Seminar on Stochastic Analysis, Random Fields and Applications VI (2011), arXiv:0810.2777,
    Theorem 1.3 (with the explicit constants β = α₀/K, ᾱ = (1 − (α − α₀)) ∨ (2 + Rβγ₀)/(2 + Rβ),
    for α₀ ∈ (0, α), γ₀ ∈ (γ + 2K/R, 1), R > 2K/(1 − γ); HM assume α ∈ (0,1), γ ∈ (0,1), K ≥ 0).
    The admissibility form used below (`harris_pair_bound`) adds the side condition `γ₀ ≤ ᾱ`,
    which holds automatically for HM's ᾱ since (2 + Rβγ₀)/(2 + Rβ) ≥ γ₀ when γ₀ ≤ 1.
  * Doeblin / Dobrushin TV contraction (classical); the averaged good-event form is the
    finite-state skeleton of the "reset minorization" pattern (Thorp shuffle, OAI corpus
    `OAI/Dynamics/ConditionalShuffle/ResetMinorization.lean`; pattern only, no code mined).

  What is proved (Lean 4.32.0 + Mathlib 81a5d257, no sorry/axiom):
  Stage 1 (finite state space `S`, `P` row-stochastic, `‖μ‖_β = ∑ (1 + β V)|μ|`):
  * `harris_weighted_contraction`: drift `PV ≤ γV + K` (γ < 1, K > 0), minorization
    `P(x,·) ≥ α ν` on `{V ≤ R}` with `R > 2K/(1−γ)`, any `α₀ ∈ (0,α)`, `γ₀ ∈ (γ + 2K/R, 1)`
    ⇒ `hmAlphaBar … < 1` and `‖μP‖_β ≤ ᾱ ‖μ‖_β` for every mass-zero signed `μ`,
    with `β = hmBeta α₀ K = α₀/K` and `ᾱ = hmAlphaBar α α₀ γ₀ R β` (explicit, not ∃).
  * `harris_weighted_contraction_canonical`: the same with `α₀ = α/2`, `γ₀ = (1+γ+2K/R)/2`.
  * `harris_ergodic`: existence of an invariant probability vector `π`, uniqueness among
    mass-one invariant vectors, and `‖μPⁿ − π‖_β ≤ ᾱⁿ ‖μ − π‖_β` for every mass-one `μ`.
  * Generic tools: `pair_to_global`, `iterate_contraction`, `geometric_convergence`,
    `invariant_unique`, `invariant_exists`.
  * Non-vacuity: `three_state_example`, `three_state_harris` (3 states, proper small set,
    `ᾱ = 293/300`).
  Stage 2 (measurable state space, dual form):
  * `harris_pair_bound_kernel`: for a Markov kernel `κ : Kernel X X`, drift
    `∫ V dκ(x) ≤ γ V x + K`, minorization `κ(x,A) ≥ α ν(A)` on `{V ≤ R}`, admissible
    `(β, γ₀, ᾱ)`, and every measurable `φ` with `|φ| ≤ 1 + βV`:
    `|κφ(x) − κφ(y)| ≤ ᾱ (2 + βV x + βV y)`.
  Stage 3 (averaged minorization, finite state):
  * `averaged_minorization_contraction`: `P = ∑_ξ ρ(ξ) Q_ξ`, `Q_ξ(x,·) ≥ a(ξ) ν_ξ`
    ⇒ `∑|μP| ≤ (1 − E_ρ[a]) ∑|μ|` for mass-zero `μ`.
  * `good_event_minorization_contraction`, `good_event_dobrushin`: `ρ(G) ≥ p` and minorization
    constant `α` on `G` only ⇒ TV contraction / Dobrushin coefficient `≤ 1 − pα`.
  * Non-vacuity: `mixture_example` (coefficient `1/2`) and `exQ_false_no_minorization`
    (the bad environment has no positive minorization, so the worst-environment bound is trivial).

  classification: known_formalization
  scope: "exploratory_research"
  verification_level: 2 (audited: false, bridge_status: "unassessed")

  what_it_does_not_establish:
  * Stage 2 is only the two-point dual estimate. It does not prove the measure-side contraction
    `‖μκ − μ'κ‖_β ≤ ᾱ‖μ − μ'‖_β` for finite signed measures, Hairer–Mattingly Lemma 2.1
    (`|||φ|||_β = inf_c ‖φ + c‖_β`; the direction used for iteration is
    `HarrisIteration.hm_lemma21`, not here),
    existence/uniqueness of an invariant measure, or convergence on a general state space.
  * No weak Harris / asymptotic coupling, no subgeometric Harris, no Wasserstein version.
  * Stage 3 is a finite-state, single-step statement: the revealed variable is a finite mixture
    index and minorization on `G` is assumed uniformly in the current state. It does not
    construct any minorization for a Yang–Mills / Wilson kernel, does not average over an
    interacting exterior law, and does not supply the (open) estimate that the good-exterior
    event has probability bounded below uniformly in volume.
  * Nothing here is a statement about SU(2) lattice gauge theory, mass gaps or the continuum.
-/
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Probability.Kernel.Defs

set_option autoImplicit false

open Matrix Finset

namespace MathIR.Techniques.HarrisWeightedContraction

variable {S : Type*} [Fintype S]

/-- Weighted total-variation norm `∑ W |μ|` of a finite signed measure `μ`. -/
noncomputable def wnorm (W μ : S → ℝ) : ℝ := ∑ x, W x * |μ x|

/-- **Pair-to-global reduction.** If every two-point difference `P(x,·) − P(y,·)` has weighted norm
at most `c (W x + W y)`, then `‖μP‖_W ≤ c ‖μ‖_W` for every signed `μ` of total mass zero.
(Proof: the product coupling `μ = m⁻¹ ∑_{x,y} μ⁺(x) μ⁻(y) (δ_x − δ_y)`.) -/
theorem pair_to_global (P : Matrix S S ℝ) (W : S → ℝ) (hW : ∀ x, 0 ≤ W x) (c : ℝ)
    (hpair : ∀ x y, ∑ w, W w * |P x w - P y w| ≤ c * (W x + W y))
    (μ : S → ℝ) (hμ : ∑ x, μ x = 0) :
    wnorm W (μ ᵥ* P) ≤ c * wnorm W μ := by
  classical
  set pos : S → ℝ := fun x => max (μ x) 0 with hpos
  set neg : S → ℝ := fun x => max (-μ x) 0 with hneg
  have hpn : ∀ x, μ x = pos x - neg x := by
    intro x; simp only [hpos, hneg]; rcases le_total 0 (μ x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have habs : ∀ x, |μ x| = pos x + neg x := by
    intro x; simp only [hpos, hneg]; rcases le_total 0 (μ x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
  have hpos0 : ∀ x, 0 ≤ pos x := fun x => le_max_right _ _
  have hneg0 : ∀ x, 0 ≤ neg x := fun x => le_max_right _ _
  set m := ∑ x, pos x with hm
  have hmneg : ∑ x, neg x = m := by
    have : ∑ x, μ x = ∑ x, pos x - ∑ x, neg x := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun x _ => hpn x)
    linarith
  have hm0 : 0 ≤ m := Finset.sum_nonneg (fun x _ => hpos0 x)
  -- key identity
  have hkey : ∀ w, m * (μ ᵥ* P) w = ∑ x, ∑ y, pos x * neg y * (P x w - P y w) := by
    intro w
    have h1 : ∑ x, ∑ y, pos x * neg y * (P x w - P y w)
        = (∑ x, pos x * P x w) * (∑ y, neg y) - (∑ x, pos x) * (∑ y, neg y * P y w) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      ring
    have h2 : ∑ x, μ x * P x w = ∑ x, pos x * P x w - ∑ x, neg x * P x w := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun x _ => by rw [hpn x]; ring)
    rw [h1, hmneg]
    simp only [vecMul, dotProduct]
    rw [h2]; ring
  have hmain : m * wnorm W (μ ᵥ* P) ≤ m * (c * wnorm W μ) := by
    calc m * wnorm W (μ ᵥ* P) = ∑ w, W w * |m * (μ ᵥ* P) w| := by
          unfold wnorm; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun w _ => ?_)
          rw [abs_mul, abs_of_nonneg hm0]; ring
      _ ≤ ∑ w, W w * ∑ x, ∑ y, pos x * neg y * |P x w - P y w| := by
          refine Finset.sum_le_sum (fun w _ => ?_)
          refine mul_le_mul_of_nonneg_left ?_ (hW w)
          rw [hkey w]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl (fun y _ => ?_)))
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hpos0 x) (hneg0 y))]
      _ = ∑ x, ∑ y, pos x * neg y * ∑ w, W w * |P x w - P y w| := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun w _ => ?_))
          ring
      _ ≤ ∑ x, ∑ y, pos x * neg y * (c * (W x + W y)) := by
          refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => ?_))
          exact mul_le_mul_of_nonneg_left (hpair x y) (mul_nonneg (hpos0 x) (hneg0 y))
      _ = c * ((∑ x, pos x * W x) * (∑ y, neg y) + (∑ x, pos x) * (∑ y, neg y * W y)) := by
          rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          ring
      _ = m * (c * wnorm W μ) := by
          have h3 : wnorm W μ = ∑ x, pos x * W x + ∑ y, neg y * W y := by
            unfold wnorm
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun x _ => by rw [habs x]; ring)
          rw [hmneg, h3]; ring
  rcases hm0.lt_or_eq with hmpos | hmz
  · exact le_of_mul_le_mul_left hmain hmpos
  · -- m = 0 forces μ = 0
    have hp0 : ∀ x, pos x = 0 := by
      intro x
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hpos0 x)).1 hmz.symm x (Finset.mem_univ _)
    have hn0 : ∀ x, neg x = 0 := by
      intro x
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hneg0 x)).1 (hmneg.trans hmz.symm) x
        (Finset.mem_univ _)
    have hμ0 : μ = 0 := funext fun x => by rw [hpn x, hp0 x, hn0 x]; simp
    subst hμ0
    simp [wnorm]

/-- Row sums of a weighted row: `∑_w (1 + β V w) P x w = 1 + β (PV)(x)`. -/
theorem weighted_row_sum (P : Matrix S S ℝ) (hP1 : ∀ i, ∑ j, P i j = 1) (V : S → ℝ) (β : ℝ) (x : S) :
    ∑ w, (1 + β * V w) * P x w = 1 + β * ∑ w, P x w * V w := by
  have : ∑ w, (1 + β * V w) * P x w = ∑ w, P x w + β * ∑ w, P x w * V w := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun w _ => by ring)
  rw [this, hP1 x]

/-- **Two-point Hairer–Mattingly estimate** (the core of the proof of Theorem 1.3 in
Hairer–Mattingly, arXiv:0810.2777): for every pair of starting points,
`‖P(x,·) − P(y,·)‖_β ≤ ᾱ (2 + β V x + β V y)`, under drift, level-set minorization and the
explicit admissibility conditions on `(β, γ₀, ᾱ)`. -/
theorem harris_pair_bound (P : Matrix S S ℝ) (hP0 : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i, ∑ j, P i j = 1)
    (V : S → ℝ) (hV0 : ∀ x, 0 ≤ V x) (γ K : ℝ) (hK : 0 ≤ K)
    (hdrift : ∀ x, ∑ y, P x y * V y ≤ γ * V x + K)
    (R : ℝ) (hR : 0 < R) (α : ℝ) (ν : S → ℝ)
    (hmin : ∀ x, V x ≤ R → ∀ y, α * ν y ≤ P x y) (hν1 : ∑ y, ν y = 1)
    (β γ₀ ᾱ : ℝ) (hβ : 0 ≤ β) (hγ₀R : γ * R + 2 * K ≤ γ₀ * R)
    (hᾱ₁ : 1 - α + β * K ≤ ᾱ) (hᾱ₂ : 2 + β * γ₀ * R ≤ ᾱ * (2 + β * R)) (hγ₀ᾱ : γ₀ ≤ ᾱ)
    (x y : S) :
    ∑ w, (1 + β * V w) * |P x w - P y w| ≤ ᾱ * ((1 + β * V x) + (1 + β * V y)) := by
  have hγγ₀ : γ ≤ γ₀ := by
    by_contra h; push Not at h; nlinarith
  have hW : ∀ w, 0 ≤ 1 + β * V w := fun w => by nlinarith [hV0 w]
  have hdx := hdrift x
  have hdy := hdrift y
  have hsum : ∑ w, (1 + β * V w) * (P x w + P y w)
      = 2 + β * (∑ w, P x w * V w + ∑ w, P y w * V w) := by
    have : ∑ w, (1 + β * V w) * (P x w + P y w)
        = ∑ w, (1 + β * V w) * P x w + ∑ w, (1 + β * V w) * P y w := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun w _ => by ring)
    rw [this, weighted_row_sum P hP1, weighted_row_sum P hP1]; ring
  by_cases hlev : V x ≤ R ∧ V y ≤ R
  · -- both points in the small set: use the minorization
    have hb : ∀ w, |P x w - P y w| ≤ (P x w - α * ν w) + (P y w - α * ν w) := by
      intro w
      have h1 := hmin x hlev.1 w
      have h2 := hmin y hlev.2 w
      rw [abs_le]; constructor <;> linarith
    have hb' : ∀ w, |P x w - P y w| ≤ P x w + P y w := fun w =>
      (abs_sub _ _).trans (by rw [abs_of_nonneg (hP0 x w), abs_of_nonneg (hP0 y w)])
    have hTV : ∑ w, |P x w - P y w| ≤ 2 - 2 * α := by
      calc ∑ w, |P x w - P y w| ≤ ∑ w, ((P x w - α * ν w) + (P y w - α * ν w)) :=
            Finset.sum_le_sum (fun w _ => hb w)
        _ = 2 - 2 * α := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hP1, hP1,
              ← Finset.mul_sum, hν1]; ring
    have hV : ∑ w, V w * |P x w - P y w| ≤ ∑ w, P x w * V w + ∑ w, P y w * V w := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun w _ => by nlinarith [hb' w, hV0 w])
    have hsplit : ∑ w, (1 + β * V w) * |P x w - P y w|
        = ∑ w, |P x w - P y w| + β * ∑ w, V w * |P x w - P y w| := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun w _ => by ring)
    rw [hsplit]
    have hs0 : 0 ≤ V x + V y := add_nonneg (hV0 x) (hV0 y)
    have hγᾱ : γ ≤ ᾱ := hγγ₀.trans hγ₀ᾱ
    have : β * γ * (V x + V y) ≤ β * ᾱ * (V x + V y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγᾱ hβ) hs0
    nlinarith [mul_le_mul_of_nonneg_left hV hβ]
  · -- outside the small set: use the drift
    have hs : R ≤ V x + V y := by
      rcases not_and_or.1 hlev with h | h
      · push Not at h; linarith [hV0 y]
      · push Not at h; linarith [hV0 x]
    have hb' : ∀ w, (1 + β * V w) * |P x w - P y w| ≤ (1 + β * V w) * (P x w + P y w) := fun w =>
      mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (by rw [abs_of_nonneg (hP0 x w), abs_of_nonneg (hP0 y w)])) (hW w)
    refine (Finset.sum_le_sum (fun w _ => hb' w)).trans ?_
    rw [hsum]
    have h1 : γ * (V x + V y) + 2 * K ≤ γ₀ * (V x + V y) := by nlinarith
    have h2 : β * (γ₀ - ᾱ) * (V x + V y - R) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hβ (by linarith)) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 hβ]

/-- Weighted contraction under admissible constants (Hairer–Mattingly, proof of Thm 1.3). -/
theorem harris_contraction_of_admissible (P : Matrix S S ℝ) (hP0 : ∀ i j, 0 ≤ P i j)
    (hP1 : ∀ i, ∑ j, P i j = 1)
    (V : S → ℝ) (hV0 : ∀ x, 0 ≤ V x) (γ K : ℝ) (hK : 0 ≤ K)
    (hdrift : ∀ x, ∑ y, P x y * V y ≤ γ * V x + K)
    (R : ℝ) (hR : 0 < R) (α : ℝ) (ν : S → ℝ)
    (hmin : ∀ x, V x ≤ R → ∀ y, α * ν y ≤ P x y) (hν1 : ∑ y, ν y = 1)
    (β γ₀ ᾱ : ℝ) (hβ : 0 ≤ β) (hγ₀R : γ * R + 2 * K ≤ γ₀ * R)
    (hᾱ₁ : 1 - α + β * K ≤ ᾱ) (hᾱ₂ : 2 + β * γ₀ * R ≤ ᾱ * (2 + β * R)) (hγ₀ᾱ : γ₀ ≤ ᾱ)
    (μ : S → ℝ) (hμ : ∑ x, μ x = 0) :
    wnorm (fun x => 1 + β * V x) (μ ᵥ* P) ≤ ᾱ * wnorm (fun x => 1 + β * V x) μ :=
  pair_to_global P _ (fun w => by nlinarith [hV0 w]) ᾱ
    (harris_pair_bound P hP0 hP1 V hV0 γ K hK hdrift R hR α ν hmin hν1 β γ₀ ᾱ hβ hγ₀R hᾱ₁ hᾱ₂ hγ₀ᾱ)
    μ hμ

/-- Hairer–Mattingly weight `β = α₀ / K`. -/
noncomputable def hmBeta (α₀ K : ℝ) : ℝ := α₀ / K

/-- Hairer–Mattingly contraction rate `ᾱ = (1 − (α − α₀)) ∨ (2 + Rβγ₀)/(2 + Rβ)`. -/
noncomputable def hmAlphaBar (α α₀ γ₀ R β : ℝ) : ℝ :=
  max (1 - (α - α₀)) ((2 + R * β * γ₀) / (2 + R * β))

/-- **Harris' theorem, Hairer–Mattingly form (Theorem 1.3 of arXiv:0810.2777), finite state space.**
Drift `PV ≤ γ V + K` with `γ < 1`, minorization `P(x,·) ≥ α ν` on `{V ≤ R}` with
`R > 2K/(1−γ)` (`ν` of mass one; its nonnegativity is not needed for the bound); then for every `α₀ ∈ (0, α)` and `γ₀ ∈ (γ + 2K/R, 1)`, with
`β = α₀/K` and `ᾱ = (1 − (α − α₀)) ∨ (2 + Rβγ₀)/(2 + Rβ)`, one has `ᾱ < 1` and
`‖μP‖_β ≤ ᾱ ‖μ‖_β` for every finite signed measure `μ` of total mass zero, where
`‖μ‖_β = ∑ (1 + β V) |μ|`. -/
theorem harris_weighted_contraction (P : Matrix S S ℝ) [DecidableEq S]
    (hP : P ∈ Matrix.rowStochastic ℝ S)
    (V : S → ℝ) (hV0 : ∀ x, 0 ≤ V x) (γ K : ℝ) (hγ : γ < 1) (hK : 0 < K)
    (hdrift : ∀ x, ∑ y, P x y * V y ≤ γ * V x + K)
    (R : ℝ) (hR : 2 * K / (1 - γ) < R) (α : ℝ) (ν : S → ℝ)
    (hν1 : ∑ y, ν y = 1)
    (hmin : ∀ x, V x ≤ R → ∀ y, α * ν y ≤ P x y)
    (α₀ : ℝ) (hα₀ : 0 < α₀) (hα₀α : α₀ < α) (γ₀ : ℝ) (hγ₀ : γ + 2 * K / R < γ₀) (hγ₀1 : γ₀ < 1) :
    hmAlphaBar α α₀ γ₀ R (hmBeta α₀ K) < 1 ∧
    ∀ μ : S → ℝ, ∑ x, μ x = 0 →
      ∑ y, (1 + hmBeta α₀ K * V y) * |∑ x, μ x * P x y|
        ≤ hmAlphaBar α α₀ γ₀ R (hmBeta α₀ K) * ∑ x, (1 + hmBeta α₀ K * V x) * |μ x| := by
  obtain ⟨hP0, hP1⟩ := (Matrix.mem_rowStochastic_iff_sum).1 hP
  have h1γ : 0 < 1 - γ := by linarith
  have hRpos : 0 < R := lt_of_le_of_lt (div_nonneg (by linarith) h1γ.le) hR
  set β := hmBeta α₀ K with hβdef
  have hβ : 0 < β := div_pos hα₀ hK
  have hβK : β * K = α₀ := by rw [hβdef, hmBeta]; field_simp
  have hRβ : 0 < R * β := mul_pos hRpos hβ
  have hden : 0 < 2 + R * β := by linarith
  set ᾱ := hmAlphaBar α α₀ γ₀ R β with hᾱdef
  have hfrac : (2 + R * β * γ₀) / (2 + R * β) * (2 + R * β) = 2 + R * β * γ₀ := by
    field_simp
  have hγ₀frac : γ₀ ≤ (2 + R * β * γ₀) / (2 + R * β) := by
    rw [le_div_iff₀ hden]; nlinarith
  have hγ₀R : γ * R + 2 * K ≤ γ₀ * R := by
    have : 2 * K / R * R = 2 * K := by field_simp
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [hᾱdef, hmAlphaBar]
    refine max_lt (by linarith) ?_
    rw [div_lt_one hden]; nlinarith
  · intro μ hμ
    have hmax2 : (2 + R * β * γ₀) / (2 + R * β) ≤ ᾱ := le_max_right _ _
    have := harris_contraction_of_admissible P hP0 hP1 V hV0 γ K hK.le hdrift R hRpos α ν hmin hν1
      β γ₀ ᾱ hβ.le hγ₀R (by rw [hβK]; exact (le_of_eq (by ring)).trans (le_max_left _ _))
      (by nlinarith [mul_le_mul_of_nonneg_right hmax2 hden.le]) (hγ₀frac.trans hmax2) μ hμ
    simpa [wnorm, vecMul, dotProduct] using this

/-- Canonical choice `α₀ = α/2`, `γ₀ = (1 + γ + 2K/R)/2` in `harris_weighted_contraction`. -/
theorem harris_weighted_contraction_canonical (P : Matrix S S ℝ) [DecidableEq S]
    (hP : P ∈ Matrix.rowStochastic ℝ S)
    (V : S → ℝ) (hV0 : ∀ x, 0 ≤ V x) (γ K : ℝ) (hγ : γ < 1) (hK : 0 < K)
    (hdrift : ∀ x, ∑ y, P x y * V y ≤ γ * V x + K)
    (R : ℝ) (hR : 2 * K / (1 - γ) < R) (α : ℝ) (hα : 0 < α) (ν : S → ℝ)
    (hν1 : ∑ y, ν y = 1)
    (hmin : ∀ x, V x ≤ R → ∀ y, α * ν y ≤ P x y) :
    hmAlphaBar α (α / 2) ((1 + γ + 2 * K / R) / 2) R (hmBeta (α / 2) K) < 1 ∧
    ∀ μ : S → ℝ, ∑ x, μ x = 0 →
      ∑ y, (1 + hmBeta (α / 2) K * V y) * |∑ x, μ x * P x y|
        ≤ hmAlphaBar α (α / 2) ((1 + γ + 2 * K / R) / 2) R (hmBeta (α / 2) K) *
          ∑ x, (1 + hmBeta (α / 2) K * V x) * |μ x| := by
  have h1γ : 0 < 1 - γ := by linarith
  have hRpos : 0 < R := lt_of_le_of_lt (div_nonneg (by linarith) h1γ.le) hR
  have hlt : γ + 2 * K / R < 1 := by
    have h2 : 2 * K < R * (1 - γ) := (div_lt_iff₀ h1γ).1 hR
    have : 2 * K / R < 1 - γ := by rw [div_lt_iff₀ hRpos]; linarith
    linarith
  exact harris_weighted_contraction P hP V hV0 γ K hγ hK hdrift R hR α ν hν1 hmin (α / 2)
    (by linarith) (by linarith) _ (by linarith) (by linarith)

/-! ### Corollaries: geometric convergence, uniqueness and existence of the invariant law -/

theorem sum_vecMul (P : Matrix S S ℝ) (hP1 : ∀ i, ∑ j, P i j = 1) (μ : S → ℝ) :
    ∑ y, (μ ᵥ* P) y = ∑ x, μ x := by
  simp only [vecMul, dotProduct]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun x _ => by rw [← Finset.mul_sum, hP1 x, mul_one])

theorem wnorm_nonneg (W μ : S → ℝ) (hW : ∀ x, 0 ≤ W x) : 0 ≤ wnorm W μ :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (hW x) (abs_nonneg _))

/-- `n`-step contraction from one-step contraction on mass-zero signed measures. -/
theorem iterate_contraction [DecidableEq S] (P : Matrix S S ℝ) (hP1 : ∀ i, ∑ j, P i j = 1)
    (W : S → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ μ : S → ℝ, ∑ x, μ x = 0 → wnorm W (μ ᵥ* P) ≤ c * wnorm W μ)
    (μ : S → ℝ) (hμ : ∑ x, μ x = 0) (n : ℕ) :
    wnorm W (μ ᵥ* P ^ n) ≤ c ^ n * wnorm W μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsum : ∑ x, (μ ᵥ* P ^ n) x = 0 := by
      clear ih
      induction n with
      | zero => simpa using hμ
      | succ k ihk => rw [pow_succ, ← vecMul_vecMul, sum_vecMul P hP1]; exact ihk
    rw [pow_succ, ← vecMul_vecMul, pow_succ]
    calc wnorm W ((μ ᵥ* P ^ n) ᵥ* P) ≤ c * wnorm W (μ ᵥ* P ^ n) := h _ hsum
      _ ≤ c * (c ^ n * wnorm W μ) := mul_le_mul_of_nonneg_left ih hc
      _ = c ^ n * c * wnorm W μ := by ring

theorem invariant_pow [DecidableEq S] (P : Matrix S S ℝ) (π : S → ℝ) (hπ : π ᵥ* P = π) (n : ℕ) :
    π ᵥ* P ^ n = π := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← vecMul_vecMul, ih, hπ]

/-- **Geometric convergence**: `‖μPⁿ − π‖_W ≤ cⁿ ‖μ − π‖_W` for every `μ` of the same mass as
an invariant `π`. -/
theorem geometric_convergence [DecidableEq S] (P : Matrix S S ℝ) (hP1 : ∀ i, ∑ j, P i j = 1)
    (W : S → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ μ : S → ℝ, ∑ x, μ x = 0 → wnorm W (μ ᵥ* P) ≤ c * wnorm W μ)
    (π : S → ℝ) (hπ : π ᵥ* P = π) (μ : S → ℝ) (hμ : ∑ x, μ x = ∑ x, π x) (n : ℕ) :
    wnorm W (μ ᵥ* P ^ n - π) ≤ c ^ n * wnorm W (μ - π) := by
  have h0 : ∑ x, (μ - π) x = 0 := by simp [Finset.sum_sub_distrib, hμ]
  have := iterate_contraction P hP1 W c hc h (μ - π) h0 n
  rwa [sub_vecMul, invariant_pow P π hπ] at this

/-- **Uniqueness of the invariant law** under a strict contraction with a positive weight. -/
theorem invariant_unique (P : Matrix S S ℝ)
    (W : S → ℝ) (hW : ∀ x, 0 < W x) (c : ℝ) (hc : c < 1)
    (h : ∀ μ : S → ℝ, ∑ x, μ x = 0 → wnorm W (μ ᵥ* P) ≤ c * wnorm W μ)
    (π π' : S → ℝ) (hπ : π ᵥ* P = π) (hπ' : π' ᵥ* P = π') (hm : ∑ x, π x = ∑ x, π' x) :
    π = π' := by
  have h0 : ∑ x, (π - π') x = 0 := by simp [Finset.sum_sub_distrib, hm]
  have h1 := h _ h0
  rw [sub_vecMul, hπ, hπ'] at h1
  have hnn := wnorm_nonneg W (π - π') (fun x => (hW x).le)
  have hz : wnorm W (π - π') = 0 := by nlinarith
  funext x
  have hx := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x _ => mul_nonneg (hW x).le (abs_nonneg ((π - π') x)))).1 hz x (Finset.mem_univ _)
  have : |(π - π') x| = 0 := by
    rcases mul_eq_zero.1 hx with h | h
    · exact absurd h (hW x).ne'
    · exact h
  have := abs_eq_zero.1 this
  simp only [Pi.sub_apply] at this
  linarith

/-- **Existence of an invariant probability vector** for a row-stochastic matrix that is a strict
weighted contraction (weight `W ≥ 1`), obtained as the limit of `δ_{x₀} Pⁿ`. -/
theorem invariant_exists [DecidableEq S] [Nonempty S] (P : Matrix S S ℝ) (hP0 : ∀ i j, 0 ≤ P i j)
    (hP1 : ∀ i, ∑ j, P i j = 1)
    (W : S → ℝ) (hW : ∀ x, 1 ≤ W x) (c : ℝ) (hc0 : 0 ≤ c) (hc : c < 1)
    (h : ∀ μ : S → ℝ, ∑ x, μ x = 0 → wnorm W (μ ᵥ* P) ≤ c * wnorm W μ) :
    ∃ π : S → ℝ, (∀ x, 0 ≤ π x) ∧ ∑ x, π x = 1 ∧ π ᵥ* P = π := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
  set μ₀ : S → ℝ := fun x => if x = x₀ then 1 else 0 with hμ₀
  set u : ℕ → S → ℝ := fun n => μ₀ ᵥ* P ^ n with hu
  have hsum : ∀ n, ∑ x, u n x = 1 := by
    intro n; induction n with
    | zero => simp [hu, hμ₀]
    | succ k ihk =>
      simp only [hu] at ihk ⊢
      rw [pow_succ, ← vecMul_vecMul, sum_vecMul P hP1]; exact ihk
  have hnn : ∀ n x, 0 ≤ u n x := by
    intro n; induction n with
    | zero =>
      intro x; simp only [hu, pow_zero, vecMul_one, hμ₀]
      split_ifs <;> norm_num
    | succ k ihk =>
      intro x; simp only [hu] at ihk ⊢
      rw [pow_succ, ← vecMul_vecMul]
      exact Finset.sum_nonneg (fun y _ => mul_nonneg (ihk y) (hP0 y x))
  have hstep : ∀ n, u (n + 1) = u n ᵥ* P := by
    intro n; simp only [hu]; rw [pow_succ, ← vecMul_vecMul]
  set C := wnorm W (μ₀ ᵥ* P - μ₀) with hC
  have hdist : ∀ n, dist (u n) (u (n + 1)) ≤ C * c ^ n := by
    intro n
    have h0 : ∑ x, (μ₀ ᵥ* P - μ₀) x = 0 := by
      simp [Finset.sum_sub_distrib, sum_vecMul P hP1]
    have hw := iterate_contraction P hP1 W c hc0 h _ h0 n
    have heq : (μ₀ ᵥ* P - μ₀) ᵥ* P ^ n = u (n + 1) - u n := by
      simp only [hu]; rw [sub_vecMul, vecMul_vecMul, ← pow_succ', pow_succ]
    rw [heq] at hw
    have hCn : 0 ≤ C * c ^ n := by
      rw [mul_comm]; exact (wnorm_nonneg W _ (fun x => le_trans zero_le_one (hW x))).trans hw
    refine (dist_pi_le_iff hCn).2 (fun x => ?_)
    rw [Real.dist_eq, abs_sub_comm]
    calc |u (n + 1) x - u n x| ≤ W x * |(u (n + 1) - u n) x| := by
          simp only [Pi.sub_apply]
          exact le_mul_of_one_le_left (abs_nonneg _) (hW x)
      _ ≤ wnorm W (u (n + 1) - u n) :=
          Finset.single_le_sum (f := fun x => W x * |(u (n + 1) - u n) x|)
            (fun y _ => mul_nonneg (le_trans zero_le_one (hW y)) (abs_nonneg _)) (Finset.mem_univ x)
      _ ≤ c ^ n * C := hw
      _ = C * c ^ n := mul_comm _ _
  obtain ⟨π, hlim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric c C hc hdist)
  refine ⟨π, ?_, ?_, ?_⟩
  · intro x
    exact ge_of_tendsto' ((continuous_apply x).continuousAt.tendsto.comp hlim) (fun n => hnn n x)
  · have ht : Filter.Tendsto (fun n => ∑ x, u n x) Filter.atTop (nhds (∑ x, π x)) :=
      tendsto_finsetSum _ (fun x _ => (continuous_apply x).continuousAt.tendsto.comp hlim)
    simp only [hsum] at ht
    exact (tendsto_nhds_unique tendsto_const_nhds ht).symm
  · have hcont : Continuous (fun v : S → ℝ => v ᵥ* P) :=
      (Matrix.vecMulLinear P).continuous_of_finiteDimensional
    have h1 : Filter.Tendsto (fun n => u (n + 1)) Filter.atTop (nhds (π ᵥ* P)) := by
      simp only [hstep]; exact (hcont.tendsto π).comp hlim
    have h2 : Filter.Tendsto (fun n => u (n + 1)) Filter.atTop (nhds π) :=
      hlim.comp (Filter.tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h1 h2

/-- **Harris ergodic theorem, finite state space, Hairer–Mattingly constants.** Under the
hypotheses of `harris_weighted_contraction`: there is an invariant probability vector `π`, it is
the unique invariant vector of mass one, and every vector `μ` of mass one (in particular every
probability vector; signed entries are allowed) converges to it geometrically: `‖μPⁿ − π‖_β ≤ ᾱⁿ ‖μ − π‖_β` with `β = α₀/K`,
`ᾱ = hmAlphaBar α α₀ γ₀ R β < 1`. -/
theorem harris_ergodic (P : Matrix S S ℝ) [DecidableEq S] [Nonempty S]
    (hP : P ∈ Matrix.rowStochastic ℝ S)
    (V : S → ℝ) (hV0 : ∀ x, 0 ≤ V x) (γ K : ℝ) (hγ : γ < 1) (hK : 0 < K)
    (hdrift : ∀ x, ∑ y, P x y * V y ≤ γ * V x + K)
    (R : ℝ) (hR : 2 * K / (1 - γ) < R) (α : ℝ) (ν : S → ℝ)
    (hν1 : ∑ y, ν y = 1)
    (hmin : ∀ x, V x ≤ R → ∀ y, α * ν y ≤ P x y)
    (α₀ : ℝ) (hα₀ : 0 < α₀) (hα₀α : α₀ < α) (γ₀ : ℝ) (hγ₀ : γ + 2 * K / R < γ₀) (hγ₀1 : γ₀ < 1) :
    ∃ π : S → ℝ, (∀ x, 0 ≤ π x) ∧ ∑ x, π x = 1 ∧ π ᵥ* P = π ∧
      (∀ π' : S → ℝ, π' ᵥ* P = π' → ∑ x, π' x = 1 → π' = π) ∧
      (∀ μ : S → ℝ, ∑ x, μ x = 1 → ∀ n : ℕ,
        wnorm (fun x => 1 + hmBeta α₀ K * V x) (μ ᵥ* P ^ n - π)
          ≤ hmAlphaBar α α₀ γ₀ R (hmBeta α₀ K) ^ n *
            wnorm (fun x => 1 + hmBeta α₀ K * V x) (μ - π)) := by
  obtain ⟨hlt, hcon⟩ := harris_weighted_contraction P hP V hV0 γ K hγ hK hdrift R hR α ν hν1
    hmin α₀ hα₀ hα₀α γ₀ hγ₀ hγ₀1
  obtain ⟨hP0, hP1⟩ := (Matrix.mem_rowStochastic_iff_sum).1 hP
  set β := hmBeta α₀ K
  set ᾱ := hmAlphaBar α α₀ γ₀ R β
  have hβ : 0 ≤ β := (div_pos hα₀ hK).le
  have hW1 : ∀ x, 1 ≤ 1 + β * V x := fun x => by nlinarith [hV0 x]
  have hc : ∀ μ : S → ℝ, ∑ x, μ x = 0 →
      wnorm (fun x => 1 + β * V x) (μ ᵥ* P) ≤ ᾱ * wnorm (fun x => 1 + β * V x) μ := by
    intro μ hμ; simpa [wnorm, vecMul, dotProduct] using hcon μ hμ
  -- the small set is nonempty (it contains a minimiser of `V`), hence `α ≤ 1` and `ᾱ > 0`
  obtain ⟨x₀, hx₀⟩ := Finite.exists_min V
  have hPV : V x₀ ≤ ∑ y, P x₀ y * V y := by
    calc V x₀ = ∑ y, P x₀ y * V x₀ := by rw [← Finset.sum_mul, hP1, one_mul]
      _ ≤ ∑ y, P x₀ y * V y :=
          Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hx₀ y) (hP0 x₀ y))
  have hx₀R : V x₀ ≤ R := by
    have h1γ : 0 < 1 - γ := by linarith
    have hd := hdrift x₀
    have hKV : V x₀ * (1 - γ) ≤ K := by nlinarith
    have : V x₀ ≤ K / (1 - γ) := by rw [le_div_iff₀ h1γ]; exact hKV
    have : K / (1 - γ) ≤ 2 * K / (1 - γ) :=
      div_le_div_of_nonneg_right (by linarith) h1γ.le
    linarith
  have hα1 : α ≤ 1 := by
    calc α = ∑ y, α * ν y := by rw [← Finset.mul_sum, hν1, mul_one]
      _ ≤ ∑ y, P x₀ y := Finset.sum_le_sum (fun y _ => hmin x₀ hx₀R y)
      _ = 1 := hP1 x₀
  have hᾱ0 : 0 ≤ ᾱ := (le_max_left _ _).trans' (by linarith)
  obtain ⟨π, hπ0, hπ1, hπ⟩ := invariant_exists P hP0 hP1 _ hW1 ᾱ hᾱ0 hlt hc
  refine ⟨π, hπ0, hπ1, hπ, ?_, ?_⟩
  · intro π' hπ' h1
    exact invariant_unique P _ (fun x => lt_of_lt_of_le zero_lt_one (hW1 x)) ᾱ hlt hc π' π hπ' hπ
      (by rw [h1, hπ1])
  · intro μ hμ n
    exact geometric_convergence P hP1 _ ᾱ hᾱ0 hc π hπ μ (by rw [hμ, hπ1]) n

/-! ### Non-vacuity: a three-state chain with a proper small set -/

/-- Three-state example: `V = (0, 1, 10)`, small set `{V ≤ 5} = {0, 1}`. -/
noncomputable def exP : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3/4, 1/5, 1/20; 1/2, 2/5, 1/10; 1/2, 1/2, 0]

noncomputable def exV : Fin 3 → ℝ := ![0, 1, 10]

noncomputable def exν : Fin 3 → ℝ := ![5/7, 2/7, 0]

theorem exP_rowStochastic : exP ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [exP]
  · fin_cases i <;> norm_num [exP, Fin.sum_univ_three, Matrix.cons_val_two]

/-- All hypotheses of `harris_ergodic` hold for the three-state example with `γ = 1/2`, `K = 1`,
`R = 5`, `α = 7/10`, `α₀ = 7/20`, `γ₀ = 19/20`; the resulting rate is `ᾱ = 293/300`, and the
small set `{V ≤ 5}` is a proper subset (state `2` lies outside it). -/
theorem three_state_example :
    (∀ x, 0 ≤ exV x) ∧ (∀ x, ∑ y, exP x y * exV y ≤ 1/2 * exV x + 1) ∧
    2 * (1 : ℝ) / (1 - 1/2) < 5 ∧ (∀ y, 0 ≤ exν y) ∧ ∑ y, exν y = 1 ∧
    (∀ x, exV x ≤ 5 → ∀ y, 7/10 * exν y ≤ exP x y) ∧ ¬ (exV 2 ≤ 5) ∧
    (1/2 : ℝ) + 2 * 1 / 5 < 19/20 ∧
    hmAlphaBar (7/10) (7/20) (19/20) 5 (hmBeta (7/20) 1) = 293/300 := by
  refine ⟨fun x => ?_, fun x => ?_, by norm_num, fun y => ?_, ?_, fun x hx y => ?_, ?_, by norm_num, ?_⟩
  · fin_cases x <;> norm_num [exV]
  · fin_cases x <;> norm_num [exP, exV, Fin.sum_univ_three, Matrix.cons_val_two]
  · fin_cases y <;> norm_num [exν, Matrix.cons_val_two]
  · norm_num [exν, Fin.sum_univ_three, Matrix.cons_val_two]
  · fin_cases x <;> fin_cases y <;>
      first
        | (norm_num [exV, Matrix.cons_val_two] at hx; done)
        | norm_num [exP, exν, Matrix.cons_val_two]
  · norm_num [exV, Matrix.cons_val_two]
  · rw [hmAlphaBar, hmBeta]; norm_num

/-- The Harris conclusion instantiated on the three-state example. -/
theorem three_state_harris :
    ∃ π : Fin 3 → ℝ, (∀ x, 0 ≤ π x) ∧ ∑ x, π x = 1 ∧ π ᵥ* exP = π ∧
      (∀ π' : Fin 3 → ℝ, π' ᵥ* exP = π' → ∑ x, π' x = 1 → π' = π) ∧
      (∀ μ : Fin 3 → ℝ, ∑ x, μ x = 1 → ∀ n : ℕ,
        wnorm (fun x => 1 + 7/20 * exV x) (μ ᵥ* exP ^ n - π)
          ≤ (293/300 : ℝ) ^ n * wnorm (fun x => 1 + 7/20 * exV x) (μ - π)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9⟩ := three_state_example
  have := harris_ergodic exP exP_rowStochastic exV h1 (1/2) 1 (by norm_num) one_pos h2 5 h3
    (7/10) exν h5 h6 (7/20) (by norm_num) (by norm_num) (19/20) h8 (by norm_num)
  rw [h9] at this
  have hb : hmBeta (7/20) 1 = 7/20 := by norm_num [hmBeta]
  simpa only [hb] using this

/-! ### Stage 3: averaged (partial) minorization for a mixture over a revealed variable -/

/-- Total-variation (`ℓ¹`) norm `∑ |μ|`, i.e. `wnorm 1`. -/
theorem wnorm_one (μ : S → ℝ) : wnorm (fun _ => (1 : ℝ)) μ = ∑ x, |μ x| := by simp [wnorm]

/-- **Doeblin two-point bound.** If every row dominates a common sub-probability `λ`, then
`∑_w |P(x,w) − P(y,w)| ≤ 2 (1 − ∑ λ)`. -/
theorem doeblin_pair_bound (P : Matrix S S ℝ) (hP1 : ∀ i, ∑ j, P i j = 1) (lam : S → ℝ)
    (hlam : ∀ x y, lam y ≤ P x y) (x y : S) :
    ∑ w, |P x w - P y w| ≤ (1 - ∑ w, lam w) * (1 + 1) := by
  calc ∑ w, |P x w - P y w| ≤ ∑ w, ((P x w - lam w) + (P y w - lam w)) := by
        refine Finset.sum_le_sum (fun w _ => ?_)
        have h1 := hlam x w; have h2 := hlam y w
        rw [abs_le]; constructor <;> linarith
    _ = (1 - ∑ w, lam w) * (1 + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hP1, hP1]; ring

/-- **Doeblin TV contraction.** Common minorant `λ` of all rows ⇒
`∑ |μP| ≤ (1 − ∑ λ) ∑ |μ|` for every signed `μ` of total mass zero. -/
theorem doeblin_tv_contraction (P : Matrix S S ℝ) (hP1 : ∀ i, ∑ j, P i j = 1) (lam : S → ℝ)
    (hlam : ∀ x y, lam y ≤ P x y) (μ : S → ℝ) (hμ : ∑ x, μ x = 0) :
    ∑ y, |(μ ᵥ* P) y| ≤ (1 - ∑ w, lam w) * ∑ x, |μ x| := by
  have := pair_to_global P (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (1 - ∑ w, lam w)
    (fun x y => by simpa using doeblin_pair_bound P hP1 lam hlam x y) μ hμ
  simpa [wnorm_one] using this

/-- The mixture kernel `P = ∑_ξ ρ(ξ) Q_ξ` over a revealed variable `ξ ~ ρ`. -/
def mixture {Ξ : Type*} [Fintype Ξ] (ρ : Ξ → ℝ) (Q : Ξ → Matrix S S ℝ) : Matrix S S ℝ :=
  fun x y => ∑ ξ, ρ ξ * Q ξ x y

theorem mixture_rowStochastic {Ξ : Type*} [Fintype Ξ] [DecidableEq S] (ρ : Ξ → ℝ)
    (hρ0 : ∀ ξ, 0 ≤ ρ ξ) (hρ1 : ∑ ξ, ρ ξ = 1) (Q : Ξ → Matrix S S ℝ)
    (hQ : ∀ ξ, Q ξ ∈ Matrix.rowStochastic ℝ S) :
    mixture ρ Q ∈ Matrix.rowStochastic ℝ S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j => Finset.sum_nonneg (fun ξ _ =>
    mul_nonneg (hρ0 ξ) (Matrix.nonneg_of_mem_rowStochastic (hQ ξ))), fun i => ?_⟩
  simp only [mixture]
  rw [Finset.sum_comm]
  calc ∑ ξ, ∑ j, ρ ξ * Q ξ i j = ∑ ξ, ρ ξ := Finset.sum_congr rfl (fun ξ _ => by
        rw [← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic (hQ ξ), mul_one])
    _ = 1 := hρ1

/-- **Averaged minorization ⇒ TV contraction.** Let the one-step kernel be a mixture
`P = ∑_ξ ρ(ξ) Q_ξ` over a revealed variable `ξ ~ ρ`, and suppose each conditional kernel
satisfies a minorization `Q_ξ(x,·) ≥ a(ξ) ν_ξ` (uniform in `x`, with `ν_ξ` a probability vector
that may depend on `ξ`, and `a(ξ) ≥ 0` possibly zero on bad environments). Then for every
signed `μ` of mass zero, `∑ |μP| ≤ (1 − E_ρ[a]) ∑ |μ|`. Only the **average** `E_ρ[a]` of the
environment-wise constants enters; no worst-environment constant is used. -/
theorem averaged_minorization_contraction {Ξ : Type*} [Fintype Ξ] [DecidableEq S] (ρ : Ξ → ℝ)
    (hρ0 : ∀ ξ, 0 ≤ ρ ξ) (hρ1 : ∑ ξ, ρ ξ = 1) (Q : Ξ → Matrix S S ℝ)
    (hQ : ∀ ξ, Q ξ ∈ Matrix.rowStochastic ℝ S)
    (a : Ξ → ℝ) (ν : Ξ → S → ℝ) (hν1 : ∀ ξ, ∑ y, ν ξ y = 1)
    (hmin : ∀ ξ x y, a ξ * ν ξ y ≤ Q ξ x y)
    (μ : S → ℝ) (hμ : ∑ x, μ x = 0) :
    ∑ y, |(μ ᵥ* mixture ρ Q) y| ≤ (1 - ∑ ξ, ρ ξ * a ξ) * ∑ x, |μ x| := by
  have hP1 := Matrix.sum_row_of_mem_rowStochastic (mixture_rowStochastic ρ hρ0 hρ1 Q hQ)
  set lam : S → ℝ := fun y => ∑ ξ, ρ ξ * (a ξ * ν ξ y) with hlam
  have hlamP : ∀ x y, lam y ≤ mixture ρ Q x y := fun x y =>
    Finset.sum_le_sum (fun ξ _ => mul_le_mul_of_nonneg_left (hmin ξ x y) (hρ0 ξ))
  have hmass : ∑ w, lam w = ∑ ξ, ρ ξ * a ξ := by
    simp only [hlam]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun ξ _ => by
      rw [← Finset.mul_sum, ← Finset.mul_sum, hν1, mul_one])
  rw [← hmass]
  exact doeblin_tv_contraction _ hP1 lam hlamP μ hμ

/-- **Good-event form (template of the Thorp reset minorization).** If the revealed variable lies
in a good set `G` with probability at least `p`, and on `G` every conditional kernel satisfies a
minorization with the same constant `α ≥ 0` (which may be independent of system size), then the
one-step TV contraction coefficient of the mixture is at most `1 − p α`. No minorization at all is
assumed off `G`. -/
theorem good_event_minorization_contraction {Ξ : Type*} [Fintype Ξ] [DecidableEq S]
    (ρ : Ξ → ℝ) (hρ0 : ∀ ξ, 0 ≤ ρ ξ) (hρ1 : ∑ ξ, ρ ξ = 1) (Q : Ξ → Matrix S S ℝ)
    (hQ : ∀ ξ, Q ξ ∈ Matrix.rowStochastic ℝ S)
    (G : Finset Ξ) (p α : ℝ) (hα : 0 ≤ α) (hp : p ≤ ∑ ξ ∈ G, ρ ξ)
    (ν : Ξ → S → ℝ) (hν1 : ∀ ξ, ∑ y, ν ξ y = 1)
    (hmin : ∀ ξ ∈ G, ∀ x y, α * ν ξ y ≤ Q ξ x y)
    (μ : S → ℝ) (hμ : ∑ x, μ x = 0) :
    ∑ y, |(μ ᵥ* mixture ρ Q) y| ≤ (1 - p * α) * ∑ x, |μ x| := by
  classical
  set a : Ξ → ℝ := fun ξ => if ξ ∈ G then α else 0 with ha
  have hmin' : ∀ ξ x y, a ξ * ν ξ y ≤ Q ξ x y := by
    intro ξ x y
    by_cases hξ : ξ ∈ G
    · simpa [ha, hξ] using hmin ξ hξ x y
    · simpa [ha, hξ] using Matrix.nonneg_of_mem_rowStochastic (hQ ξ) (i := x) (j := y)
  have h := averaged_minorization_contraction ρ hρ0 hρ1 Q hQ a ν hν1 hmin' μ hμ
  have hEa : p * α ≤ ∑ ξ, ρ ξ * a ξ := by
    have : ∑ ξ, ρ ξ * a ξ = (∑ ξ ∈ G, ρ ξ) * α := by
      simp only [ha, mul_ite, mul_zero]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_mul]
    rw [this]; exact mul_le_mul_of_nonneg_right hp hα
  have hnn : 0 ≤ ∑ x, |μ x| := Finset.sum_nonneg (fun x _ => abs_nonneg _)
  nlinarith

/-- Dobrushin-coefficient form of the good-event bound:
`½ ∑_w |P(x,w) − P(x',w)| ≤ 1 − p α` for all starting points. -/
theorem good_event_dobrushin {Ξ : Type*} [Fintype Ξ] [DecidableEq S]
    (ρ : Ξ → ℝ) (hρ0 : ∀ ξ, 0 ≤ ρ ξ) (hρ1 : ∑ ξ, ρ ξ = 1) (Q : Ξ → Matrix S S ℝ)
    (hQ : ∀ ξ, Q ξ ∈ Matrix.rowStochastic ℝ S)
    (G : Finset Ξ) (p α : ℝ) (hα : 0 ≤ α) (hp : p ≤ ∑ ξ ∈ G, ρ ξ)
    (ν : Ξ → S → ℝ) (hν1 : ∀ ξ, ∑ y, ν ξ y = 1)
    (hmin : ∀ ξ ∈ G, ∀ x y, α * ν ξ y ≤ Q ξ x y) (x x' : S) :
    (1 / 2) * ∑ w, |mixture ρ Q x w - mixture ρ Q x' w| ≤ 1 - p * α := by
  classical
  set μ : S → ℝ := fun z => (if z = x then 1 else 0) - (if z = x' then 1 else 0) with hμdef
  have hμ : ∑ z, μ z = 0 := by simp [hμdef, Finset.sum_sub_distrib]
  have h := good_event_minorization_contraction ρ hρ0 hρ1 Q hQ G p α hα hp ν hν1 hmin μ hμ
  have hrow : ∀ w, (μ ᵥ* mixture ρ Q) w = mixture ρ Q x w - mixture ρ Q x' w := by
    intro w; simp [hμdef, vecMul, dotProduct, sub_mul, Finset.sum_sub_distrib]
  simp only [hrow] at h
  have hμabs : ∑ z, |μ z| ≤ 2 := by
    calc ∑ z, |μ z| ≤ ∑ z, ((if z = x then 1 else 0) + (if z = x' then 1 else 0) : ℝ) :=
          Finset.sum_le_sum (fun z _ => by
            simp only [hμdef]
            exact (abs_sub _ _).trans (by split_ifs <;> norm_num))
      _ = 2 := by simp [Finset.sum_add_distrib]; norm_num
  -- `p α ≤ 1` is derived (not assumed): `∑_G ρ ≤ 1` and `α ≤ 1` when `G` carries mass
  have hpα : p * α ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have hGpos : 0 < ∑ ξ ∈ G, ρ ξ := by
      by_contra h0; push Not at h0
      have : p * α ≤ 0 := by nlinarith
      linarith
    obtain ⟨ξ, hξG, hξ⟩ : ∃ ξ ∈ G, 0 < ρ ξ := by
      by_contra hn; push Not at hn
      exact absurd (Finset.sum_nonpos hn) (not_le.2 hGpos)
    have hα1 : α ≤ 1 := by
      obtain ⟨y0⟩ : Nonempty S := ⟨x⟩
      calc α = ∑ y, α * ν ξ y := by rw [← Finset.mul_sum, hν1, mul_one]
        _ ≤ ∑ y, Q ξ y0 y := Finset.sum_le_sum (fun y _ => hmin ξ hξG y0 y)
        _ = 1 := Matrix.sum_row_of_mem_rowStochastic (hQ ξ) y0
    have hG1 : ∑ ξ ∈ G, ρ ξ ≤ 1 := hρ1 ▸ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ G) (fun ξ _ _ => hρ0 ξ)
    nlinarith
  nlinarith

/-! ### Non-vacuity for Stage 3: a two-environment mixture on two states -/

/-- Good environment: the fully mixing kernel `½ 𝟙𝟙ᵀ`; bad environment: the identity. -/
noncomputable def exQ : Bool → Matrix (Fin 2) (Fin 2) ℝ
  | true => !![1/2, 1/2; 1/2, 1/2]
  | false => 1

noncomputable def exρ : Bool → ℝ := fun _ => 1/2

noncomputable def exνu : Bool → Fin 2 → ℝ := fun _ _ => 1/2

theorem exQ_rowStochastic (ξ : Bool) : exQ ξ ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  cases ξ
  · exact Submonoid.one_mem _
  · rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [exQ]
    · fin_cases i <;> norm_num [exQ, Fin.sum_univ_two]

/-- The bad environment admits **no** minorization with a positive constant
(any `a ν ≤ I` with `∑ ν = 1` forces `a ≤ 0`), so a worst-environment Doeblin bound gives only
the trivial coefficient `1`; the averaged bound gives `1 − ½·1 = ½`. -/
theorem exQ_false_no_minorization (a : ℝ) (ν : Fin 2 → ℝ) (hν1 : ∑ y, ν y = 1)
    (hmin : ∀ x y, a * ν y ≤ exQ false x y) : a ≤ 0 := by
  have h0 := hmin 1 0
  have h1 := hmin 0 1
  simp [exQ] at h0 h1
  rw [Fin.sum_univ_two] at hν1
  nlinarith

theorem mixture_example (μ : Fin 2 → ℝ) (hμ : ∑ x, μ x = 0) :
    ∑ y, |(μ ᵥ* mixture exρ exQ) y| ≤ (1/2) * ∑ x, |μ x| := by
  have h := good_event_minorization_contraction exρ (fun _ => by norm_num [exρ])
    (by simp [exρ]) exQ exQ_rowStochastic {true} (1/2) 1 zero_le_one
    (by simp [exρ]) exνu (fun _ => by simp [exνu])
    (by
      intro ξ hξ x y
      simp only [Finset.mem_singleton] at hξ
      subst hξ
      fin_cases x <;> fin_cases y <;> norm_num [exQ, exνu]) μ hμ
  norm_num at h ⊢
  linarith

/-! ### Stage 2: general measurable state space, dual form on weighted test functions -/

section Kernel

open MeasureTheory ProbabilityTheory

variable {X : Type*} [MeasurableSpace X]

theorem abs_integral_le_of_abs_le (m : Measure X) (φ W : X → ℝ) (hW : Integrable W m)
    (hφm : Measurable φ) (hφ : ∀ z, |φ z| ≤ W z) : |∫ z, φ z ∂m| ≤ ∫ z, W z ∂m := by
  have hφi : Integrable φ m :=
    hW.mono' hφm.aestronglyMeasurable (ae_of_all _ (fun z => by simpa [Real.norm_eq_abs] using hφ z))
  exact (abs_integral_le_integral_abs).trans (integral_mono hφi.abs hW (fun z => hφ z))

/-- **Hairer–Mattingly two-point estimate for a Markov kernel on a measurable space** (dual form,
arXiv:0810.2777 Thm 1.3 / Thm 3.1 core). Drift `∫ V dκ(x) ≤ γ V(x) + K`, minorization
`κ(x, A) ≥ α ν(A)` for `V x ≤ R` and measurable `A`, admissible `(β, γ₀, ᾱ)`. Then for every
measurable test function with `|φ| ≤ 1 + β V`,
`|(κφ)(x) − (κφ)(y)| ≤ ᾱ (2 + β V x + β V y)`, i.e. `κ` maps the unit ball of the weighted
test-function norm into `ᾱ` times the unit ball of the `d_β`-Lipschitz seminorm. -/
theorem harris_pair_bound_kernel (κ : Kernel X X) [IsMarkovKernel κ]
    (V : X → ℝ) (hV0 : ∀ x, 0 ≤ V x) (hVint : ∀ x, Integrable V (κ x))
    (γ K : ℝ) (hK : 0 ≤ K) (hdrift : ∀ x, ∫ z, V z ∂(κ x) ≤ γ * V x + K)
    (R : ℝ) (hR : 0 < R) (α : ℝ) (hα : 0 ≤ α) (ν : Measure X) [IsProbabilityMeasure ν]
    (hmin : ∀ x, V x ≤ R → ∀ s, MeasurableSet s → ENNReal.ofReal α * ν s ≤ κ x s)
    (β γ₀ ᾱ : ℝ) (hβ : 0 ≤ β) (hγ₀R : γ * R + 2 * K ≤ γ₀ * R)
    (hᾱ₁ : 1 - α + β * K ≤ ᾱ) (hᾱ₂ : 2 + β * γ₀ * R ≤ ᾱ * (2 + β * R)) (hγ₀ᾱ : γ₀ ≤ ᾱ)
    (φ : X → ℝ) (hφm : Measurable φ) (hφ : ∀ z, |φ z| ≤ 1 + β * V z) (x y : X) :
    |∫ z, φ z ∂(κ x) - ∫ z, φ z ∂(κ y)| ≤ ᾱ * ((1 + β * V x) + (1 + β * V y)) := by
  have hγγ₀ : γ ≤ γ₀ := by
    by_contra h; push Not at h; nlinarith
  set W : X → ℝ := fun z => 1 + β * V z with hWdef
  have hWint : ∀ x, Integrable W (κ x) := fun x => (integrable_const 1).add ((hVint x).const_mul β)
  have hWmass : ∀ x, ∫ z, W z ∂(κ x) = 1 + β * ∫ z, V z ∂(κ x) := by
    intro x
    simp only [hWdef]
    rw [integral_add (integrable_const 1) ((hVint x).const_mul β), integral_const_mul]
    simp
  have hdx := hdrift x
  have hdy := hdrift y
  by_cases hlev : V x ≤ R ∧ V y ≤ R
  · set a : Measure X := ENNReal.ofReal α • ν with hadef
    have hafin : IsFiniteMeasure a := ⟨by simp [hadef]⟩
    have ha : ∀ x', V x' ≤ R → a ≤ κ x' := fun x' hx' =>
      Measure.le_iff.2 (fun s hs => by simpa [hadef] using hmin x' hx' s hs)
    have hsplit : ∀ x', V x' ≤ R → ∀ f : X → ℝ, Integrable f (κ x') →
        ∫ z, f z ∂(κ x') = ∫ z, f z ∂(κ x' - a) + ∫ z, f z ∂a := by
      intro x' hx' f hf
      have h := integral_add_measure (hf.mono_measure (Measure.sub_le (ν := a))) (hf.mono_measure (ha x' hx'))
      rwa [Measure.sub_add_cancel_of_le (ha x' hx')] at h
    have hφi : ∀ x', Integrable φ (κ x') := fun x' =>
      (hWint x').mono' hφm.aestronglyMeasurable
        (ae_of_all _ (fun z => by simpa [Real.norm_eq_abs] using hφ z))
    have hWa : α ≤ ∫ z, W z ∂a := by
      have hWia : Integrable W a := (hWint x).mono_measure (ha x hlev.1)
      calc α = ∫ _z, (1 : ℝ) ∂a := by simp [hadef, Measure.real, hα]
        _ ≤ ∫ z, W z ∂a := integral_mono (integrable_const 1) hWia
            (fun z => by simp only [hWdef]; nlinarith [hV0 z])
    have hres : ∀ x', V x' ≤ R →
        |∫ z, φ z ∂(κ x' - a)| ≤ ∫ z, W z ∂(κ x') - α := by
      intro x' hx'
      have h1 := abs_integral_le_of_abs_le (κ x' - a) φ W
        ((hWint x').mono_measure (Measure.sub_le (ν := a))) hφm hφ
      have h2 := hsplit x' hx' W (hWint x')
      linarith
    rw [hsplit x hlev.1 φ (hφi x), hsplit y hlev.2 φ (hφi y)]
    have hx := hres x hlev.1
    have hy := hres y hlev.2
    have habs : |∫ z, φ z ∂(κ x - a) + ∫ z, φ z ∂a - (∫ z, φ z ∂(κ y - a) + ∫ z, φ z ∂a)|
        ≤ |∫ z, φ z ∂(κ x - a)| + |∫ z, φ z ∂(κ y - a)| := by
      have : ∫ z, φ z ∂(κ x - a) + ∫ z, φ z ∂a - (∫ z, φ z ∂(κ y - a) + ∫ z, φ z ∂a)
          = ∫ z, φ z ∂(κ x - a) - ∫ z, φ z ∂(κ y - a) := by ring
      rw [this]; exact abs_sub _ _
    rw [hWmass] at hx hy
    have hs0 : 0 ≤ V x + V y := add_nonneg (hV0 x) (hV0 y)
    have hγᾱ : γ ≤ ᾱ := hγγ₀.trans hγ₀ᾱ
    have : β * γ * (V x + V y) ≤ β * ᾱ * (V x + V y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγᾱ hβ) hs0
    nlinarith [mul_le_mul_of_nonneg_left hdx hβ, mul_le_mul_of_nonneg_left hdy hβ]
  · have hs : R ≤ V x + V y := by
      rcases not_and_or.1 hlev with h | h
      · push Not at h; linarith [hV0 y]
      · push Not at h; linarith [hV0 x]
    have h1 := abs_integral_le_of_abs_le (κ x) φ W (hWint x) hφm hφ
    have h2 := abs_integral_le_of_abs_le (κ y) φ W (hWint y) hφm hφ
    rw [hWmass] at h1 h2
    have h3 := abs_sub (∫ z, φ z ∂(κ x)) (∫ z, φ z ∂(κ y))
    have h4 : γ * (V x + V y) + 2 * K ≤ γ₀ * (V x + V y) := by nlinarith
    have h5 : β * (γ₀ - ᾱ) * (V x + V y - R) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hβ (by linarith)) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h4 hβ, mul_le_mul_of_nonneg_left hdx hβ,
      mul_le_mul_of_nonneg_left hdy hβ]

end Kernel

end MathIR.Techniques.HarrisWeightedContraction

#print axioms MathIR.Techniques.HarrisWeightedContraction.harris_weighted_contraction
#print axioms MathIR.Techniques.HarrisWeightedContraction.harris_weighted_contraction_canonical
#print axioms MathIR.Techniques.HarrisWeightedContraction.harris_ergodic
#print axioms MathIR.Techniques.HarrisWeightedContraction.three_state_harris
#print axioms MathIR.Techniques.HarrisWeightedContraction.harris_pair_bound_kernel
#print axioms MathIR.Techniques.HarrisWeightedContraction.averaged_minorization_contraction
#print axioms MathIR.Techniques.HarrisWeightedContraction.good_event_minorization_contraction
#print axioms MathIR.Techniques.HarrisWeightedContraction.good_event_dobrushin
#print axioms MathIR.Techniques.HarrisWeightedContraction.mixture_example
#print axioms MathIR.Techniques.HarrisWeightedContraction.exQ_false_no_minorization
