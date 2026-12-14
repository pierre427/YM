/-
  MathIR/YM/WilsonStrongCouplingAndOSSpectralBridge.lean
  ------------------------------------------------------
  Constructive Discharge of Three Yang–Mills Analytical Obligations:
    1. `[A3]` Unconditional Convergence & Exactness of the SU(2) Wilson Character Expansion:
       - `su2WeylAvg_cos_pow_mul_su2Char_eq_zero`: exact orthogonality of `(cos θ)^k`
         against `su2Char n θ` for all `k < n`.
       - `abs_wilsonCharCoeff_le_factorial`: explicit super-exponential factorial decay
         `|wilsonCharCoeff β n| ≤ (n + 1) * (|β|^n / n!) * exp |β|` for all `β : ℝ`, `n : ℕ`.
       - `abs_wilsonCharRatio_le_factorial`: `|wilsonCharRatio β n| ≤ (|β|^n / n!) * exp |β|`.
       - `wilson_character_expansion_uniform_summable`: uniform Weierstrass M-test summability
         of `∑' n, wilsonCharCoeff β n * su2Char n θ` and `∑' n, (n + 1) * wilsonCharCoeff β n`.
       - `wilson_character_expansion_hasSum`: exact pointwise equality for ALL `β, θ : ℝ`:
           `HasSum (fun n => wilsonCharCoeff β n * su2Char n θ) (Real.exp (β * Real.cos θ))`
         and the normalized character-ratio form
           `HasSum (fun n => wilsonCharCoeff β 0 * ((n + 1 : ℝ) * wilsonCharRatio β n * su2Char n θ))
             (Real.exp (β * Real.cos θ))`.
    2. `[C3]` Unconditional 4D Rooted Link-Connected Plaquette-Cluster & Closed-Surface
       Entropy Bound (Lifting `P0.3-canonical-global-encoder`):
       - `IsLinkConnected`: link-sharing connectivity in the 4D hypercubic plaquette graph
         (`plaquetteNeighbors` of uniform degree `20`).
       - `euler_tour_surjection_of_isLinkConnected`: every link-connected finite plaquette
         cluster `S` of area `A ≥ 1` containing `p₀` is the exact visited set of a closed
         Euler-tour walk of length `2 * (A - 1)` in the degree-20 neighbor graph.
       - `rootedClusters4D_card_le`: unconditional animal-counting entropy bound
           `(rootedClusters4D p₀ A).card ≤ 400 ^ (A - 1)`
         for all `p₀ : Plaquette4D` and `1 ≤ A`.
       - `incompatClosedSurfaces4D_card_le`: every area-`A` (`1 ≤ A`) link-connected
         `ℤ₂`-closed surface in `ℤ^4` incompatible with `p₀` is counted unconditionally by
           `(incompatClosedSurfaces4D p₀ A).card ≤ 21 * 400 ^ (A - 1) = 21 * (1 / 400) * 400 ^ A`,
         with empty fibers for `1 ≤ A < 6` (`closed_surface_4d_card_ge_six`).
       - `su2_4d_unconditional_strong_coupling_kp_and_exp_decay`: direct instantiation of
         `SU2StrongCouplingKP.su2_strong_coupling_kp_criterion` and
         `SU2StrongCouplingKP.su2_strong_coupling_two_point_exp_decay` with ZERO external
         entropy hypothesis (`μ = 400`, `c_inc = 21`), yielding an explicit unconditional
         strong-coupling window `0 < β ≤ su2BetaKP 400 21 a` with uniform-in-volume
         exponential decay. (Alignment note: "unconditional" refers to the surface-count
         entropy input only; the "decay" clause is an inequality on the real series
         `∑ 21 * (1/400) * (400 * (exp β - 1))^(d+n)`, with activity `exp β - 1` rather than
         the character ratio `u₁(β)`. It is not proved to bound a correlation of the
         Wilson measure, since the KP cluster expansion itself is not formalised here.)
    3. `[F1]` Discrete Correlator Exponential Decay → Prefactor-Free OS Contraction,
       Hamiltonian Generator Spectral Gap, and Resolvent Mass-Gap Bound:
       - `os_corr_pow_le_of_log_convex`: iterated OS Cauchy–Schwarz log-convexity
           `‖S.T t ψ‖ ^ (2 ^ (k + 1)) ≤ (‖ψ‖ ^ 2) ^ (2 ^ k - 1) * S.corr ψ (2 ^ (k + 1) * t)`.
       - `os_discrete_correlator_decay_to_norm_contraction`: upgrades ANY discrete-time
         exponential correlator bound `∀ n : ℕ, |⟪ψ, S.T n ψ⟫| ≤ C * exp(-m * n)`
         (with arbitrary prefactor `C > 0` and `m ≥ 0`) to the exact prefactor-free
         continuous-time contraction `∀ t ≥ 0, ‖S.T t ψ‖ ≤ exp(-m * t) * ‖ψ‖`.
       - `os_discrete_correlator_decay_to_generator_gap_and_resolvent`: simultaneously
         discharges the OS Hamiltonian generator spectral gap `m * ‖ψ‖ ^ 2 ≤ ⟪ψ, v⟫`
         and the resolvent bound `‖osResolvent S lam ψ‖ ≤ (1 / (lam + m)) * ‖ψ‖`
         for all `lam > -m` (including `lam = 0` when `m > 0`), and specializes to `vacOrtho Ω`.

  `what_it_does_not_establish`:
    - Does NOT construct the full multi-plaquette 4D `SU(2)` Haar-integral lattice partition
      function or prove the Kotecký–Preiss Ursell-series cluster theorem itself; it discharges
      the single-plaquette character series `[A3]`, the 4D closed-surface entropy bound `[C3]`,
      and the OS discrete-correlator-to-generator spectral-gap bridge `[F1]`.
    - Does NOT establish the continuum limit (`β → ∞`), asymptotic freedom, or a positive
      continuum 4D Yang–Mills mass gap; strong-coupling decay holds on `0 < β ≤ su2BetaKP 400 21 a`.
    - `[F1]` is conditional: the OS semigroup `S` is abstract and the discrete correlator
      decay `hDecay` is a hypothesis, so the generator gap `m` is the assumed decay rate.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MathIR.YM.SU2WeylCharacterBridge
import MathIR.YM.SU2StrongCouplingKPBridge
import MathIR.YM.KoteckyPreissPolymerConvergenceBridge
import MathIR.YM.OSSpectralMeasureAndGeneratorBridge

open scoped BigOperators RealInnerProductSpace
open MeasureTheory Set Filter Topology
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2StrongCouplingKP
open MathIR.YM.KoteckyPreissPolymerConvergence
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.OSContinuousSemigroupAndTightness
open MathIR.YM.OSSpectralMeasureAndGenerator

namespace MathIR.YM.WilsonStrongCouplingAndOSSpectral

-- ============================================================================
-- Section 1: [A3] Unconditional Convergence & Exactness of the SU(2) Wilson
--            Character Expansion
-- ============================================================================

section SU2CharacterExpansion

/-- Elementary binomial-type factorial inequality: `n! * k! ≤ (n + k)!`. -/
lemma factorial_mul_factorial_le (n k : ℕ) :
    (n.factorial : ℝ) * (k.factorial : ℝ) ≤ ((n + k).factorial : ℝ) := by
  have hnat : n.factorial * k.factorial ≤ (n + k).factorial := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Nat.factorial_succ, ← Nat.add_assoc, Nat.factorial_succ]
      have h1 : m + 1 ≤ n + m + 1 := by omega
      calc
        n.factorial * ((m + 1) * m.factorial)
            = (m + 1) * (n.factorial * m.factorial) := by ring
        _ ≤ (n + m + 1) * (n + m).factorial := Nat.mul_le_mul h1 ih
  exact_mod_cast hnat

/-- Standard power-series `HasSum` for `Real.exp x`. -/
lemma real_exp_hasSum (x : ℝ) :
    HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa [div_eq_inv_mul, smul_eq_mul] using NormedSpace.expSeries_div_hasSum_exp x

/-- Elementary Taylor remainder bound for `Real.exp`:
    `|exp x - ∑ k ∈ Finset.range n, x^k / k!| ≤ (|x|^n / n!) * exp |x|`. -/
theorem abs_exp_sub_taylor_le (x : ℝ) (n : ℕ) :
    |Real.exp x - ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ)| ≤
      (|x| ^ n / (n.factorial : ℝ)) * Real.exp |x| := by
  have hsum : HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (Real.exp x) := real_exp_hasSum x
  have hsum_abs : HasSum (fun k : ℕ => |x| ^ k / (k.factorial : ℝ)) (Real.exp |x|) :=
    real_exp_hasSum |x|
  have htail : HasSum (fun k : ℕ => x ^ (n + k) / ((n + k).factorial : ℝ))
      (Real.exp x - ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ)) := by
    have hshift := (hasSum_nat_add_iff' n).mpr hsum
    refine hshift.congr_fun fun k => ?_
    rw [add_comm]
  have hmaj_sum : HasSum (fun k : ℕ => (|x| ^ n / (n.factorial : ℝ)) * (|x| ^ k / (k.factorial : ℝ)))
      ((|x| ^ n / (n.factorial : ℝ)) * Real.exp |x|) :=
    hsum_abs.mul_left (|x| ^ n / (n.factorial : ℝ))
  have hterm_le : ∀ k : ℕ,
      |x ^ (n + k) / ((n + k).factorial : ℝ)| ≤
        (|x| ^ n / (n.factorial : ℝ)) * (|x| ^ k / (k.factorial : ℝ)) := by
    intro k
    have hfac_pos : (0 : ℝ) < ((n + k).factorial : ℝ) := by positivity
    have hprod_pos : (0 : ℝ) < (n.factorial : ℝ) * (k.factorial : ℝ) := by positivity
    rw [abs_div, abs_pow, abs_of_pos hfac_pos, pow_add]
    calc
      |x| ^ n * |x| ^ k / ((n + k).factorial : ℝ)
          ≤ |x| ^ n * |x| ^ k / ((n.factorial : ℝ) * (k.factorial : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) hprod_pos (factorial_mul_factorial_le n k)
      _ = (|x| ^ n / (n.factorial : ℝ)) * (|x| ^ k / (k.factorial : ℝ)) := by ring
  have hnorm_sum : Summable (fun k : ℕ => |x ^ (n + k) / ((n + k).factorial : ℝ)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le hmaj_sum.summable
  have htsum_eq :
      Real.exp x - ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ) =
        ∑' k : ℕ, x ^ (n + k) / ((n + k).factorial : ℝ) :=
    htail.tsum_eq.symm
  rw [htsum_eq]
  have hnorm_sum' : Summable (fun k : ℕ => ‖x ^ (n + k) / ((n + k).factorial : ℝ)‖) := by
    simpa only [Real.norm_eq_abs] using hnorm_sum
  calc
    |∑' k : ℕ, x ^ (n + k) / ((n + k).factorial : ℝ)|
        ≤ ∑' k : ℕ, |x ^ (n + k) / ((n + k).factorial : ℝ)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum'
    _ ≤ ∑' k : ℕ, (|x| ^ n / (n.factorial : ℝ)) * (|x| ^ k / (k.factorial : ℝ)) :=
          hnorm_sum.tsum_le_tsum hterm_le hmaj_sum.summable
    _ = (|x| ^ n / (n.factorial : ℝ)) * Real.exp |x| := hmaj_sum.tsum_eq

/-- Exact orthogonality: for all `k < n`, `(cos θ)^k` is orthogonal to `su2Char n θ`
    under the SU(2) Weyl Haar average `su2WeylAvg`. -/
theorem su2WeylAvg_cos_pow_mul_su2Char_eq_zero :
    ∀ (k n : ℕ), k < n →
      su2WeylAvg (fun θ => (Real.cos θ) ^ k * su2Char n θ) = 0
  | 0, n, hlt => by
    simpa using su2WeylAvg_su2Char_eq_zero (Nat.succ_le_of_lt hlt)
  | k + 1, n, hlt => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    have hsplit :
        (fun θ => (Real.cos θ) ^ (k + 1) * su2Char (m + 1) θ) =
          fun θ =>
            (1 / 2 : ℝ) * ((Real.cos θ) ^ k * su2Char (m + 2) θ +
              (Real.cos θ) ^ k * su2Char m θ) := by
      funext θ
      have hcg := su2Char_one_mul m θ
      change (2 * Real.cos θ) * su2Char (m + 1) θ = su2Char (m + 2) θ + su2Char m θ at hcg
      rw [pow_succ]
      linear_combination (1 / 2 : ℝ) * (Real.cos θ) ^ k * hcg
    rw [hsplit, su2WeylAvg_const_mul]
    have hc1 : Continuous (fun θ => ((Real.cos θ) ^ k * su2Char (m + 2) θ) * (Real.sin θ) ^ 2) :=
      (((Real.continuous_cos.pow k).mul (continuous_su2Char (m + 2)))).mul (Real.continuous_sin.pow 2)
    have hc2 : Continuous (fun θ => ((Real.cos θ) ^ k * su2Char m θ) * (Real.sin θ) ^ 2) :=
      (((Real.continuous_cos.pow k).mul (continuous_su2Char m))).mul (Real.continuous_sin.pow 2)
    rw [su2WeylAvg_add (hc1.intervalIntegrable 0 Real.pi) (hc2.intervalIntegrable 0 Real.pi),
      su2WeylAvg_cos_pow_mul_su2Char_eq_zero k (m + 2) (by omega),
      su2WeylAvg_cos_pow_mul_su2Char_eq_zero k m (by omega)]
    ring

/-- Any finite sum of `su2WeylAvg` over continuous functions commutes with `su2WeylAvg`. -/
lemma su2WeylAvg_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hcont : ∀ i ∈ s, Continuous (f i)) :
    su2WeylAvg (fun θ => ∑ i ∈ s, f i θ) = ∑ i ∈ s, su2WeylAvg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [su2WeylAvg]
  | @insert a t ha ih =>
    have hfa : Continuous (f a) := hcont a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, Continuous (f i) := fun i hi => hcont i (Finset.mem_insert_of_mem hi)
    have hsum_cont : Continuous (fun θ => ∑ i ∈ t, f i θ) :=
      continuous_finsetSum t (fun i hi => hft i hi)
    have hfun : (fun θ => ∑ i ∈ insert a t, f i θ) =
        fun θ => f a θ + ∑ i ∈ t, f i θ := by
      funext θ
      exact Finset.sum_insert ha
    rw [hfun, su2WeylAvg_add ((hfa.mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi)
      ((hsum_cont.mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi),
      Finset.sum_insert ha, ih hft]

/-- **`[A3]` Explicit Super-Exponential Factorial Decay of SU(2) Wilson Character Coefficients:**
    For ALL `β : ℝ` and ALL `n : ℕ`,
      `|wilsonCharCoeff β n| ≤ (n + 1) * (|β| ^ n / n!) * exp |β|`. -/
theorem abs_wilsonCharCoeff_le_factorial (β : ℝ) (n : ℕ) :
    |wilsonCharCoeff β n| ≤ ((n + 1 : ℝ) * (|β| ^ n / (n.factorial : ℝ))) * Real.exp |β| := by
  let P : ℝ → ℝ := fun θ => ∑ k ∈ Finset.range n, (β * Real.cos θ) ^ k / (k.factorial : ℝ)
  have hP_orth : su2WeylAvg (fun θ => P θ * su2Char n θ) = 0 := by
    have hfun : (fun θ => P θ * su2Char n θ) =
        fun θ => ∑ k ∈ Finset.range n, (β ^ k / (k.factorial : ℝ)) * ((Real.cos θ) ^ k * su2Char n θ) := by
      funext θ
      dsimp only [P]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow]
      ring
    rw [hfun, su2WeylAvg_finset_sum]
    · apply Finset.sum_eq_zero
      intro k hk
      rw [su2WeylAvg_const_mul, su2WeylAvg_cos_pow_mul_su2Char_eq_zero k n (Finset.mem_range.mp hk),
        mul_zero]
    · intro k _
      exact continuous_const.mul ((Real.continuous_cos.pow k).mul (continuous_su2Char n))
  have hP_cont : Continuous P :=
    continuous_finsetSum _ fun k _ =>
      ((continuous_const.mul Real.continuous_cos).pow k).div_const _
  have hshift : wilsonCharCoeff β n =
      su2WeylAvg (fun θ => (Real.exp (β * Real.cos θ) - P θ) * su2Char n θ) := by
    have hfun : (fun θ => (Real.exp (β * Real.cos θ) - P θ) * su2Char n θ) =
        fun θ => Real.exp (β * Real.cos θ) * su2Char n θ - P θ * su2Char n θ := by
      funext θ; ring
    have hc1 : Continuous (fun θ => (Real.exp (β * Real.cos θ) * su2Char n θ) * (Real.sin θ) ^ 2) :=
      ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
        (continuous_su2Char n)).mul (Real.continuous_sin.pow 2)
    have hc2 : Continuous (fun θ => (P θ * su2Char n θ) * (Real.sin θ) ^ 2) :=
      (hP_cont.mul (continuous_su2Char n)).mul (Real.continuous_sin.pow 2)
    rw [hfun, su2WeylAvg_sub (hc1.intervalIntegrable 0 Real.pi) (hc2.intervalIntegrable 0 Real.pi),
      hP_orth, sub_zero]
    rfl
  rw [hshift]
  have hrem_cont : Continuous (fun θ => (Real.exp (β * Real.cos θ) - P θ) * su2Char n θ) :=
    ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).sub hP_cont).mul
      (continuous_su2Char n)
  calc
    |su2WeylAvg (fun θ => (Real.exp (β * Real.cos θ) - P θ) * su2Char n θ)|
        ≤ su2WeylAvg (fun θ => |(Real.exp (β * Real.cos θ) - P θ) * su2Char n θ|) :=
          abs_su2WeylAvg_le hrem_cont
    _ ≤ su2WeylAvg (fun _ => ((n + 1 : ℝ) * (|β| ^ n / (n.factorial : ℝ))) * Real.exp |β|) := by
          apply su2WeylAvg_mono
          · exact (hrem_cont.abs.mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
          · exact (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
          · intro θ _
            rw [abs_mul]
            have hrem := abs_exp_sub_taylor_le (β * Real.cos θ) n
            have hcos_le : |β * Real.cos θ| ≤ |β| := by
              rw [abs_mul]
              calc
                |β| * |Real.cos θ| ≤ |β| * 1 :=
                  mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg β)
                _ = |β| := mul_one _
            have hrem2 : |Real.exp (β * Real.cos θ) - P θ| ≤
                (|β| ^ n / (n.factorial : ℝ)) * Real.exp |β| := by
              calc
                |Real.exp (β * Real.cos θ) - P θ|
                    ≤ (|β * Real.cos θ| ^ n / (n.factorial : ℝ)) * Real.exp |β * Real.cos θ| := hrem
                _ ≤ (|β| ^ n / (n.factorial : ℝ)) * Real.exp |β| :=
                      mul_le_mul
                        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hcos_le n) (by positivity))
                        (Real.exp_le_exp.mpr hcos_le)
                        (Real.exp_pos _).le (by positivity)
            have hmul := mul_le_mul hrem2 (abs_su2Char_le n θ) (abs_nonneg _) (by positivity)
            linarith
    _ = ((n + 1 : ℝ) * (|β| ^ n / (n.factorial : ℝ))) * Real.exp |β| := su2WeylAvg_const _

/-- **`[A3]` Super-Exponential Factorial Decay of Normalized Character Ratios `u_n(β)`:**
    For ALL `β : ℝ` and ALL `n : ℕ`, `|wilsonCharRatio β n| ≤ (|β| ^ n / n!) * exp |β|`. -/
theorem abs_wilsonCharRatio_le_factorial (β : ℝ) (n : ℕ) :
    |wilsonCharRatio β n| ≤ (|β| ^ n / (n.factorial : ℝ)) * Real.exp |β| := by
  have hc0 : 1 ≤ wilsonCharCoeff β 0 := one_le_wilsonCharCoeff_zero β
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hden_pos : 0 < (n + 1 : ℝ) * wilsonCharCoeff β 0 :=
    mul_pos hn_pos (lt_of_lt_of_le zero_lt_one hc0)
  unfold wilsonCharRatio
  rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  calc
    |wilsonCharCoeff β n|
        ≤ ((n + 1 : ℝ) * (|β| ^ n / (n.factorial : ℝ))) * Real.exp |β| :=
          abs_wilsonCharCoeff_le_factorial β n
    _ = ((|β| ^ n / (n.factorial : ℝ)) * Real.exp |β|) * ((n + 1 : ℝ) * 1) := by ring
    _ ≤ ((|β| ^ n / (n.factorial : ℝ)) * Real.exp |β|) * ((n + 1 : ℝ) * wilsonCharCoeff β 0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc0 hn_pos.le) (by positivity)

/-- Summability of `n ↦ (n + 1)^2 * (r^n / n!)` for any `r ≥ 0`. -/
lemma summable_succ_sq_mul_pow_div_factorial {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun n : ℕ => ((n + 1 : ℝ) ^ 2) * (r ^ n / (n.factorial : ℝ))) := by
  have hexp : Summable (fun n : ℕ => (4 * r) ^ n / (n.factorial : ℝ)) :=
    (real_exp_hasSum (4 * r)).summable
  have hbound : ∀ n : ℕ,
      ((n + 1 : ℝ) ^ 2) * (r ^ n / (n.factorial : ℝ)) ≤
        (4 * r) ^ n / (n.factorial : ℝ) := by
    intro n
    have h2n : (n + 1 : ℝ) ≤ 2 ^ n := by
      induction n with
      | zero => norm_num
      | succ k ih =>
        push_cast at ih ⊢
        rw [pow_succ]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        linarith
    have hsq : ((n + 1 : ℝ) ^ 2) ≤ 4 ^ n := by
      calc
        ((n + 1 : ℝ) ^ 2) ≤ ((2 : ℝ) ^ n) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2n 2
        _ = (2 ^ 2 : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
        _ = 4 ^ n := by norm_num
    have hmul : ((n + 1 : ℝ) ^ 2) * r ^ n ≤ (4 * r) ^ n := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hsq (pow_nonneg hr n)
    calc
      ((n + 1 : ℝ) ^ 2) * (r ^ n / (n.factorial : ℝ))
          = (((n + 1 : ℝ) ^ 2) * r ^ n) / (n.factorial : ℝ) := by ring
      _ ≤ (4 * r) ^ n / (n.factorial : ℝ) :=
            div_le_div_of_nonneg_right hmul (by positivity)
  exact Summable.of_nonneg_of_le (fun _ => by positivity) hbound hexp

/-- **`[A3]` Uniform Weierstrass M-Test Majorant for the SU(2) Character Series:**
    Define `M_n(β) := (n + 1)^2 * (|β|^n / n!) * exp |β|`.
    Then `M_n(β)` is summable and uniformly majorizes `|wilsonCharCoeff β n * su2Char n θ|`
    for ALL `θ : ℝ` (as well as `|(n + 1) * wilsonCharCoeff β n|`). -/
theorem wilson_character_expansion_uniform_summable (β : ℝ) :
    Summable (fun n : ℕ => ((n + 1 : ℝ) ^ 2) * (|β| ^ n / (n.factorial : ℝ)) * Real.exp |β|) ∧
    (∀ (n : ℕ) (θ : ℝ),
      |wilsonCharCoeff β n * su2Char n θ| ≤
        ((n + 1 : ℝ) ^ 2) * (|β| ^ n / (n.factorial : ℝ)) * Real.exp |β|) ∧
    (∀ θ : ℝ, Summable (fun n : ℕ => wilsonCharCoeff β n * su2Char n θ)) := by
  have hM : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ 2) * (|β| ^ n / (n.factorial : ℝ)) * Real.exp |β|) :=
    (summable_succ_sq_mul_pow_div_factorial (abs_nonneg β)).mul_right (Real.exp |β|)
  have hle : ∀ (n : ℕ) (θ : ℝ),
      |wilsonCharCoeff β n * su2Char n θ| ≤
        ((n + 1 : ℝ) ^ 2) * (|β| ^ n / (n.factorial : ℝ)) * Real.exp |β| := by
    intro n θ
    rw [abs_mul]
    have h1 := abs_wilsonCharCoeff_le_factorial β n
    have h2 := abs_su2Char_le n θ
    have hmul := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    linarith
  refine ⟨hM, hle, fun θ => ?_⟩
  exact Summable.of_norm_bounded hM (fun n => by simpa [Real.norm_eq_abs] using hle n θ)

/-- Every power `(cos θ)^k` is an exact finite linear combination of `su2Char m θ` (`m ≤ k`). -/
lemma cos_pow_in_su2Char_span :
    ∀ k : ℕ, ∃ c : ℕ → ℝ,
      ∀ θ : ℝ, (Real.cos θ) ^ k = ∑ m ∈ Finset.range (k + 1), c m * su2Char m θ
  | 0 => by
    refine ⟨fun _ => 1, fun θ => ?_⟩
    simp [su2Char]
  | k + 1 => by
    obtain ⟨c, hc⟩ := cos_pow_in_su2Char_span k
    -- `cos θ * χ_m(θ)`:
    --   m = 0: `(1/2) χ_1`
    --   m ≥ 1: `(1/2) χ_{m+1} + (1/2) χ_{m-1}`
    let d : ℕ → ℝ := fun j =>
      (if j = 0 then 0 else if j - 1 < k + 1 then (1 / 2 : ℝ) * c (j - 1) else 0) +
      (if j + 1 < k + 1 then (1 / 2 : ℝ) * c (j + 1) else 0)
    refine ⟨d, fun θ => ?_⟩
    rw [pow_succ, hc θ, Finset.sum_mul]
    have hterm : ∀ m ∈ Finset.range (k + 1),
        c m * su2Char m θ * Real.cos θ =
          ∑ j ∈ Finset.range (k + 2),
            ((if j = m + 1 then (1 / 2 : ℝ) * c m else 0) +
             (if m = j + 1 then (1 / 2 : ℝ) * c m else 0)) * su2Char j θ := by
      intro m hm
      have hm_lt : m < k + 1 := Finset.mem_range.mp hm
      rw [Finset.sum_congr rfl (fun j _ => add_mul _ _ _), Finset.sum_add_distrib]
      have h1 : (∑ j ∈ Finset.range (k + 2), (if j = m + 1 then (1 / 2 : ℝ) * c m else 0) * su2Char j θ) =
          (1 / 2 : ℝ) * c m * su2Char (m + 1) θ := by
        rw [Finset.sum_eq_single (m + 1)]
        · simp
        · intro j _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      rw [h1]
      cases m with
      | zero =>
        have h2 : (∑ j ∈ Finset.range (k + 2), (if (0 : ℕ) = j + 1 then (1 / 2 : ℝ) * c 0 else 0) * su2Char j θ) = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          simp
        rw [h2, add_zero]
        simp [su2Char]
        ring
      | succ m' =>
        have h2 : (∑ j ∈ Finset.range (k + 2), (if m' + 1 = j + 1 then (1 / 2 : ℝ) * c (m' + 1) else 0) * su2Char j θ) =
            (1 / 2 : ℝ) * c (m' + 1) * su2Char m' θ := by
          rw [Finset.sum_eq_single m']
          · simp
          · intro j _ hne
            simp [hne.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        rw [h2]
        have hcg := su2Char_one_mul m' θ
        change (2 * Real.cos θ) * su2Char (m' + 1) θ = su2Char (m' + 2) θ + su2Char m' θ at hcg
        linear_combination (1 / 2 : ℝ) * c (m' + 1) * hcg
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.sum_add_distrib]
    dsimp only [d]
    congr 1
    · cases j with
      | zero =>
        simp
      | succ j' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        by_cases hj' : j' < k + 1
        · rw [if_pos hj', Finset.sum_eq_single j']
          · simp
          · intro m _ hne
            simp [hne.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr hj') hnot
        · rw [if_neg hj']
          apply Finset.sum_eq_zero
          intro m hm
          have hm_lt : m < k + 1 := Finset.mem_range.mp hm
          have hne : j' ≠ m := by omega
          simp [hne]
    · by_cases hj1 : j + 1 < k + 1
      · rw [if_pos hj1, Finset.sum_eq_single (j + 1)]
        · simp
        · intro m _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr hj1) hnot
      · rw [if_neg hj1]
        apply Finset.sum_eq_zero
        intro m hm
        have hm_lt : m < k + 1 := Finset.mem_range.mp hm
        have : m ≠ j + 1 := by omega
        simp [this]

/-- Uniform convergence of `su2WeylAvg`: if `f_N → f` uniformly on `ℝ` (with `f_N, f` continuous),
    then `su2WeylAvg (f_N) → su2WeylAvg f`. -/
lemma su2WeylAvg_tendsto_of_uniform {f_seq : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hcont_seq : ∀ N, Continuous (f_seq N))
    (hcont_f : Continuous f)
    (hunif : ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ θ : ℝ, |f_seq N θ - f θ| ≤ ε) :
    Tendsto (fun N => su2WeylAvg (f_seq N)) atTop (nhds (su2WeylAvg f)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hunif (ε / 2) (by linarith)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq]
  have hsub : su2WeylAvg (f_seq N) - su2WeylAvg f = su2WeylAvg (fun θ => f_seq N θ - f θ) :=
    (su2WeylAvg_sub ((hcont_seq N).mul (Real.continuous_sin.pow 2) |>.intervalIntegrable 0 Real.pi)
      ((hcont_f.mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi)).symm
  rw [hsub]
  have hle : |su2WeylAvg (fun θ => f_seq N θ - f θ)| ≤ ε / 2 := by
    calc
      |su2WeylAvg (fun θ => f_seq N θ - f θ)|
          ≤ su2WeylAvg (fun θ => |f_seq N θ - f θ|) :=
            abs_su2WeylAvg_le ((hcont_seq N).sub hcont_f)
      _ ≤ su2WeylAvg (fun _ => ε / 2) := by
            apply su2WeylAvg_mono
            · exact (((hcont_seq N).sub hcont_f).abs.mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
            · exact (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
            · intro θ _; exact hN₀ N hN θ
      _ = ε / 2 := su2WeylAvg_const _
  linarith

/-- **`[A3]` Exact Pointwise Convergence of the SU(2) Wilson Character Expansion:**
    For EVERY `β : ℝ` and EVERY `θ : ℝ`,
      `HasSum (fun n => wilsonCharCoeff β n * su2Char n θ) (Real.exp (β * Real.cos θ))`. -/
theorem wilson_character_expansion_hasSum (β θ : ℝ) :
    HasSum (fun n : ℕ => wilsonCharCoeff β n * su2Char n θ) (Real.exp (β * Real.cos θ)) := by
  let M : ℕ → ℝ := fun n => ((n + 1 : ℝ) ^ 2) * (|β| ^ n / (n.factorial : ℝ)) * Real.exp |β|
  have hM_all := wilson_character_expansion_uniform_summable β
  have hM_sum : Summable M := hM_all.1
  have hM_le : ∀ (n : ℕ) (x : ℝ), |wilsonCharCoeff β n * su2Char n x| ≤ M n := hM_all.2.1
  have hsum_all : ∀ x : ℝ, Summable (fun n : ℕ => wilsonCharCoeff β n * su2Char n x) := hM_all.2.2
  let S : ℕ → ℝ → ℝ := fun N x => ∑ n ∈ Finset.range N, wilsonCharCoeff β n * su2Char n x
  let g : ℝ → ℝ := fun x => ∑' n : ℕ, wilsonCharCoeff β n * su2Char n x
  -- Step 1: Uniform convergence of `S N → g` on `ℝ` (hence `g` is continuous).
  have hS_unif : ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ x : ℝ, |S N x - g x| ≤ ε := by
    intro ε hε
    have htail_lim : Tendsto (fun N => ∑' k : ℕ, M (N + k)) atTop (nhds 0) := by
      have h1 : Tendsto (fun N => ∑ n ∈ Finset.range N, M n) atTop (nhds (∑' n, M n)) :=
        hM_sum.hasSum.tendsto_sum_nat
      have h2 : Tendsto (fun N => (∑' n, M n) - ∑ n ∈ Finset.range N, M n) atTop (nhds 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := ∑' n, M n)).sub h1
      refine h2.congr fun N => ?_
      have hshift : HasSum (fun k => M (k + N)) ((∑' n, M n) - ∑ n ∈ Finset.range N, M n) :=
        (hasSum_nat_add_iff' N).mpr hM_sum.hasSum
      rw [← hshift.tsum_eq]
      refine tsum_congr fun k => ?_
      rw [add_comm]
    rw [Metric.tendsto_atTop] at htail_lim
    obtain ⟨N₀, hN₀⟩ := htail_lim ε hε
    refine ⟨N₀, fun N hN x => ?_⟩
    have hshift_x : HasSum (fun k => wilsonCharCoeff β (k + N) * su2Char (k + N) x) (g x - S N x) :=
      (hasSum_nat_add_iff' N).mpr (hsum_all x).hasSum
    have hdiff : S N x - g x = -(∑' k : ℕ, wilsonCharCoeff β (N + k) * su2Char (N + k) x) := by
      have heq : g x - S N x = ∑' k : ℕ, wilsonCharCoeff β (N + k) * su2Char (N + k) x := by
        rw [← hshift_x.tsum_eq]
        refine tsum_congr fun k => ?_
        rw [add_comm]
      linarith
    rw [hdiff, abs_neg]
    have hM_shift : Summable (fun k : ℕ => M (N + k)) := by
      have h := (summable_nat_add_iff N).mpr hM_sum
      exact h.congr fun k => by rw [add_comm]
    have hx_norm : Summable (fun k : ℕ => |wilsonCharCoeff β (N + k) * su2Char (N + k) x|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => hM_le (N + k) x) hM_shift
    have hx_norm' : Summable (fun k : ℕ => ‖wilsonCharCoeff β (N + k) * su2Char (N + k) x‖) := by
      simpa only [Real.norm_eq_abs] using hx_norm
    have hdist := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k => by dsimp only [M]; positivity)] at hdist
    calc
      |∑' k : ℕ, wilsonCharCoeff β (N + k) * su2Char (N + k) x|
          ≤ ∑' k : ℕ, |wilsonCharCoeff β (N + k) * su2Char (N + k) x| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hx_norm'
      _ ≤ ∑' k : ℕ, M (N + k) := hx_norm.tsum_le_tsum (fun k => hM_le (N + k) x) hM_shift
      _ ≤ ε := hdist.le
  have hS_cont : ∀ N, Continuous (S N) := fun N =>
    continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_su2Char n)
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro x ε hε
    obtain ⟨N₀, hN₀⟩ := hS_unif (ε / 3) (by linarith)
    have hcontN := Metric.continuous_iff.mp (hS_cont N₀) x (ε / 3) (by linarith)
    rcases hcontN with ⟨δ, hδ, hδ_le⟩
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have h1 := hN₀ N₀ le_rfl y
    have h2 := hN₀ N₀ le_rfl x
    have h3 := hδ_le y hy
    rw [Real.dist_eq] at h3 ⊢
    have htri : |g y - g x| ≤ |g y - S N₀ y| + |S N₀ y - S N₀ x| + |S N₀ x - g x| := by
      have : g y - g x = (g y - S N₀ y) + (S N₀ y - S N₀ x) + (S N₀ x - g x) := by ring
      rw [this]
      calc
        |(g y - S N₀ y) + (S N₀ y - S N₀ x) + (S N₀ x - g x)|
            ≤ |(g y - S N₀ y) + (S N₀ y - S N₀ x)| + |S N₀ x - g x| := abs_add_le _ _
        _ ≤ |g y - S N₀ y| + |S N₀ y - S N₀ x| + |S N₀ x - g x| := by
              linarith [abs_add_le (g y - S N₀ y) (S N₀ y - S N₀ x)]
    rw [abs_sub_comm (g y) (S N₀ y)] at htri
    linarith
  -- Step 2: `h(x) = exp(β * cos x) - g(x)` is orthogonal to every `su2Char m`.
  let h : ℝ → ℝ := fun x => Real.exp (β * Real.cos x) - g x
  have hh_cont : Continuous h :=
    (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).sub hg_cont
  have hh_orth : ∀ m : ℕ, su2WeylAvg (fun x => h x * su2Char m x) = 0 := by
    intro m
    have hg_coeff : su2WeylAvg (fun x => g x * su2Char m x) = wilsonCharCoeff β m := by
      have hlim : Tendsto (fun N => su2WeylAvg (fun x => S N x * su2Char m x)) atTop
          (nhds (su2WeylAvg (fun x => g x * su2Char m x))) := by
        apply su2WeylAvg_tendsto_of_uniform
        · intro N; exact (hS_cont N).mul (continuous_su2Char m)
        · exact hg_cont.mul (continuous_su2Char m)
        · intro ε hε
          obtain ⟨N₀, hN₀⟩ := hS_unif (ε / (m + 1 : ℝ)) (by positivity)
          refine ⟨N₀, fun N hN x => ?_⟩
          have hfac : S N x * su2Char m x - g x * su2Char m x = (S N x - g x) * su2Char m x := by
            ring
          rw [hfac, abs_mul]
          calc
            |S N x - g x| * |su2Char m x|
                ≤ (ε / (m + 1 : ℝ)) * (m + 1 : ℝ) :=
                  mul_le_mul (hN₀ N hN x) (abs_su2Char_le m x) (abs_nonneg _) (by positivity)
            _ = ε := div_mul_cancel₀ ε (by positivity)
      have hev : (fun N => su2WeylAvg (fun x => S N x * su2Char m x)) =ᶠ[atTop]
          fun _ => wilsonCharCoeff β m := by
        filter_upwards [eventually_ge_atTop (m + 1)] with N hN
        have hfun : (fun x => S N x * su2Char m x) =
            fun x => ∑ n ∈ Finset.range N, wilsonCharCoeff β n * (su2Char n x * su2Char m x) := by
          funext x; dsimp only [S]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ => by ring
        rw [hfun, su2WeylAvg_finset_sum]
        · rw [Finset.sum_eq_single m]
          · rw [su2WeylAvg_const_mul, su2Char_orthogonality m m, if_pos rfl, mul_one]
          · intro n _ hne
            rw [su2WeylAvg_const_mul, su2Char_orthogonality n m, if_neg hne, mul_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · intro n _; exact continuous_const.mul ((continuous_su2Char n).mul (continuous_su2Char m))
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
    have hfun : (fun x => h x * su2Char m x) =
        fun x => Real.exp (β * Real.cos x) * su2Char m x - g x * su2Char m x := by
      funext x; dsimp only [h]; ring
    have hc1 : Continuous (fun x => (Real.exp (β * Real.cos x) * su2Char m x) * (Real.sin x) ^ 2) :=
      ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
        (continuous_su2Char m)).mul (Real.continuous_sin.pow 2)
    have hc2 : Continuous (fun x => (g x * su2Char m x) * (Real.sin x) ^ 2) :=
      (hg_cont.mul (continuous_su2Char m)).mul (Real.continuous_sin.pow 2)
    rw [hfun, su2WeylAvg_sub (hc1.intervalIntegrable 0 Real.pi) (hc2.intervalIntegrable 0 Real.pi),
      hg_coeff]
    exact sub_self _
  -- Step 3: `h` is orthogonal to `P_N - S_N`, which converges uniformly to `h`, so `⟨h, h⟩ = 0`!
  let P : ℕ → ℝ → ℝ := fun N x => ∑ k ∈ Finset.range N, (β * Real.cos x) ^ k / (k.factorial : ℝ)
  have hP_cont : ∀ N, Continuous (P N) := fun N =>
    continuous_finsetSum _ fun k _ => ((continuous_const.mul Real.continuous_cos).pow k).div_const _
  have hh_orth_P : ∀ N, su2WeylAvg (fun x => h x * P N x) = 0 := by
    intro N
    have hfun : (fun x => h x * P N x) =
        fun x => ∑ k ∈ Finset.range N, (β ^ k / (k.factorial : ℝ)) * (h x * (Real.cos x) ^ k) := by
      funext x; dsimp only [P]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [mul_pow]; ring
    rw [hfun, su2WeylAvg_finset_sum]
    · apply Finset.sum_eq_zero
      intro k _
      rw [su2WeylAvg_const_mul]
      obtain ⟨c, hc⟩ := cos_pow_in_su2Char_span k
      have hspan : (fun x => h x * (Real.cos x) ^ k) =
          fun x => ∑ m ∈ Finset.range (k + 1), c m * (h x * su2Char m x) := by
        funext x; rw [hc x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hspan, su2WeylAvg_finset_sum]
      · simp [su2WeylAvg_const_mul, hh_orth]
      · intro m _; exact continuous_const.mul (hh_cont.mul (continuous_su2Char m))
    · intro k _; exact continuous_const.mul (hh_cont.mul (Real.continuous_cos.pow k))
  have hh_orth_S : ∀ N, su2WeylAvg (fun x => h x * S N x) = 0 := by
    intro N
    have hfun : (fun x => h x * S N x) =
        fun x => ∑ n ∈ Finset.range N, wilsonCharCoeff β n * (h x * su2Char n x) := by
      funext x; dsimp only [S]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hfun, su2WeylAvg_finset_sum]
    · simp [su2WeylAvg_const_mul, hh_orth]
    · intro n _; exact continuous_const.mul (hh_cont.mul (continuous_su2Char n))
  have hP_unif : ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ x : ℝ, |P N x - Real.exp (β * Real.cos x)| ≤ ε := by
    intro ε hε
    have hexp_sum : Summable (fun k : ℕ => |β| ^ k / (k.factorial : ℝ)) :=
      (real_exp_hasSum |β|).summable
    have hzero : Tendsto (fun N => (|β| ^ N / (N.factorial : ℝ)) * Real.exp |β|) atTop (nhds 0) := by
      simpa using hexp_sum.tendsto_atTop_zero.mul_const (Real.exp |β|)
    rw [Metric.tendsto_atTop] at hzero
    obtain ⟨N₀, hN₀⟩ := hzero ε hε
    refine ⟨N₀, fun N hN x => ?_⟩
    rw [abs_sub_comm]
    have h1 := abs_exp_sub_taylor_le (β * Real.cos x) N
    have hcos : |β * Real.cos x| ≤ |β| := by
      rw [abs_mul]
      calc |β| * |Real.cos x| ≤ |β| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) (abs_nonneg β)
      _ = |β| := mul_one _
    have h2 : (|β * Real.cos x| ^ N / (N.factorial : ℝ)) * Real.exp |β * Real.cos x| ≤
        (|β| ^ N / (N.factorial : ℝ)) * Real.exp |β| :=
      mul_le_mul
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hcos N) (by positivity))
        (Real.exp_le_exp.mpr hcos) (Real.exp_pos _).le (by positivity)
    have h3 := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h3
    exact le_trans (le_trans h1 h2) h3.le
  -- Uniform bound on `|h x|` over all `x : ℝ`
  have hM_total_nn : 0 ≤ ∑' n : ℕ, M n := tsum_nonneg fun _ => by positivity
  have hh_bdd : ∀ x : ℝ, |h x| ≤ Real.exp |β| + ∑' n : ℕ, M n := by
    intro x
    have hgx : |g x| ≤ ∑' n : ℕ, M n := by
      have hx_norm : Summable (fun n : ℕ => |wilsonCharCoeff β n * su2Char n x|) :=
        Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => hM_le n x) hM_sum
      have hx_norm' : Summable (fun n : ℕ => ‖wilsonCharCoeff β n * su2Char n x‖) := by
        simpa only [Real.norm_eq_abs] using hx_norm
      calc
        |g x| ≤ ∑' n : ℕ, |wilsonCharCoeff β n * su2Char n x| := by
              simpa only [g, Real.norm_eq_abs] using norm_tsum_le_tsum_norm hx_norm'
        _ ≤ ∑' n : ℕ, M n := hx_norm.tsum_le_tsum (fun n => hM_le n x) hM_sum
    have hexp_le : |Real.exp (β * Real.cos x)| ≤ Real.exp |β| := by
      rw [abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      calc β * Real.cos x ≤ |β * Real.cos x| := le_abs_self _
      _ = |β| * |Real.cos x| := abs_mul _ _
      _ ≤ |β| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) (abs_nonneg β)
      _ = |β| := mul_one _
    calc
      |h x| = |Real.exp (β * Real.cos x) - g x| := rfl
      _ ≤ |Real.exp (β * Real.cos x)| + |g x| := abs_sub _ _
      _ ≤ Real.exp |β| + ∑' n : ℕ, M n := add_le_add hexp_le hgx
  have hsq_zero : su2WeylAvg (fun x => (h x) ^ 2) = 0 := by
    let B : ℝ := Real.exp |β| + (∑' n : ℕ, M n) + 1
    have hB_pos : 0 < B := by positivity
    have hlim : Tendsto (fun N => su2WeylAvg (fun x => h x * (P N x - S N x))) atTop
        (nhds (su2WeylAvg (fun x => (h x) ^ 2))) := by
      apply su2WeylAvg_tendsto_of_uniform
      · intro N; exact hh_cont.mul ((hP_cont N).sub (hS_cont N))
      · exact hh_cont.pow 2
      · intro ε hε
        obtain ⟨N₁, hN₁⟩ := hP_unif (ε / (2 * B)) (by positivity)
        obtain ⟨N₂, hN₂⟩ := hS_unif (ε / (2 * B)) (by positivity)
        refine ⟨max N₁ N₂, fun N hN x => ?_⟩
        have hfac : h x * (P N x - S N x) - (h x) ^ 2 =
            h x * ((P N x - Real.exp (β * Real.cos x)) - (S N x - g x)) := by
          dsimp only [h]; ring
        rw [hfac, abs_mul]
        have hdiff : |(P N x - Real.exp (β * Real.cos x)) - (S N x - g x)| ≤ ε / B := by
          calc
            |(P N x - Real.exp (β * Real.cos x)) - (S N x - g x)|
                ≤ |P N x - Real.exp (β * Real.cos x)| + |S N x - g x| := abs_sub _ _
            _ ≤ ε / (2 * B) + ε / (2 * B) :=
                  add_le_add (hN₁ N (le_trans (le_max_left _ _) hN) x)
                    (hN₂ N (le_trans (le_max_right _ _) hN) x)
            _ = ε / B := by ring
        have hhx : |h x| ≤ B := by linarith [hh_bdd x]
        calc
          |h x| * |(P N x - Real.exp (β * Real.cos x)) - (S N x - g x)|
              ≤ B * (ε / B) := mul_le_mul hhx hdiff (abs_nonneg _) hB_pos.le
          _ = ε := mul_div_cancel₀ ε hB_pos.ne'
    have hzero_seq : ∀ N, su2WeylAvg (fun x => h x * (P N x - S N x)) = 0 := by
      intro N
      have hfun : (fun x => h x * (P N x - S N x)) = fun x => h x * P N x - h x * S N x := by
        funext x; ring
      have hcP : IntervalIntegrable (fun x => (h x * P N x) * (Real.sin x) ^ 2) volume 0 Real.pi :=
        ((hh_cont.mul (hP_cont N)).mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
      have hcS : IntervalIntegrable (fun x => (h x * S N x) * (Real.sin x) ^ 2) volume 0 Real.pi :=
        ((hh_cont.mul (hS_cont N)).mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
      rw [hfun, su2WeylAvg_sub hcP hcS, hh_orth_P N, hh_orth_S N, sub_self]
    simp only [hzero_seq] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  -- Step 4: `h(x) = 0` on `(0, π)`, hence on `[0, π]` by continuity, hence on all of `ℝ` by evenness & `2π`-periodicity!
  have hh_zero_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi, h x = 0 := by
    intro x hx
    by_contra hne
    have hpos : 0 < su2WeylAvg (fun y => (h y) ^ 2) :=
      su2WeylAvg_pos_of_continuous (hh_cont.pow 2) (fun _ _ => sq_nonneg _)
        ⟨x, hx, sq_pos_of_ne_zero hne⟩
    linarith
  have hh_zero_Icc : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, h x = 0 := by
    intro x hx
    by_cases h0 : x = 0
    · subst h0
      have hlim : Tendsto h (nhdsWithin 0 (Set.Ioo 0 Real.pi)) (nhds (h 0)) :=
        hh_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hne_bot : (nhdsWithin (0 : ℝ) (Set.Ioo 0 Real.pi)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo Real.pi_pos.ne]; exact ⟨le_rfl, Real.pi_pos.le⟩)
      have hev : h =ᶠ[nhdsWithin 0 (Set.Ioo 0 Real.pi)] fun _ => (0 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact hh_zero_Ioo y hy
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
    · by_cases hpi : x = Real.pi
      · subst hpi
        have hlim : Tendsto h (nhdsWithin Real.pi (Set.Ioo 0 Real.pi)) (nhds (h Real.pi)) :=
          hh_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hne_bot : (nhdsWithin Real.pi (Set.Ioo 0 Real.pi)).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo Real.pi_pos.ne]; exact ⟨Real.pi_pos.le, le_rfl⟩)
        have hev : h =ᶠ[nhdsWithin Real.pi (Set.Ioo 0 Real.pi)] fun _ => (0 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact hh_zero_Ioo y hy
        exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
      · exact hh_zero_Ioo x ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), lt_of_le_of_ne hx.2 hpi⟩
  -- Extend from `[0, π]` to all of `ℝ` using that `su2Char n` (hence `g` and `h`) is a function of `cos x`!
  have hchar_cos_eq : ∀ (n : ℕ) (x y : ℝ), Real.cos x = Real.cos y → su2Char n x = su2Char n y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x y hxy
      match n with
      | 0 => rfl
      | 1 => simp [su2Char, hxy]
      | m + 2 =>
        simp only [su2Char, hxy, ih (m + 1) (by omega) x y hxy, ih m (by omega) x y hxy]
  have hh_eq_of_cos : ∀ x y : ℝ, Real.cos x = Real.cos y → h x = h y := by
    intro x y hxy
    dsimp only [h, g]
    rw [hxy]
    congr 1
    refine tsum_congr fun n => ?_
    rw [hchar_cos_eq n x y hxy]
  have hh_θ : h θ = 0 := by
    let θ₀ : ℝ := Real.arccos (Real.cos θ)
    have hθ₀_mem : θ₀ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hcos_eq : Real.cos θ = Real.cos θ₀ := (Real.cos_arccos (Real.neg_one_le_cos θ) (Real.cos_le_one θ)).symm
    rw [hh_eq_of_cos θ θ₀ hcos_eq, hh_zero_Icc θ₀ hθ₀_mem]
  have hge : g θ = Real.exp (β * Real.cos θ) := by
    dsimp only [h] at hh_θ
    linarith
  rw [← hge]
  exact (hsum_all θ).hasSum

/-- Normalized character-ratio form of the exact SU(2) Wilson character expansion:
    `exp(β cos θ) = c_0(β) * ∑_{n=0}^∞ (n + 1) u_n(β) χ_n(θ)` for all `β, θ : ℝ`. -/
theorem wilson_character_ratio_expansion_hasSum (β θ : ℝ) :
    HasSum (fun n : ℕ => wilsonCharCoeff β 0 * ((n + 1 : ℝ) * wilsonCharRatio β n * su2Char n θ))
      (Real.exp (β * Real.cos θ)) := by
  have h := wilson_character_expansion_hasSum β θ
  refine h.congr_fun fun n => ?_
  unfold wilsonCharRatio
  have hc0 : wilsonCharCoeff β 0 ≠ 0 := (wilsonCharCoeff_zero_pos β).ne'
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp

end SU2CharacterExpansion

-- ============================================================================
-- Section 2: [C3] Unconditional 4D Rooted Link-Connected Plaquette-Cluster &
--            Closed-Surface Entropy Bound + Direct KP Discharge
-- ============================================================================

section Lattice4DEntropyAndUnconditionalKP

/-- Link-sharing adjacency in the 4D hypercubic plaquette graph (`degree = 20`). -/
def plaqAdj (p q : Plaquette4D) : Prop :=
  q ∈ plaquetteNeighbors p

lemma plaqAdj_symm {p q : Plaquette4D} (h : plaqAdj p q) : plaqAdj q p := by
  unfold plaqAdj at h ⊢
  rw [mem_plaquetteNeighbors_iff] at h ⊢
  rcases h with ⟨hne, ℓ, hℓp, hℓq⟩
  exact ⟨hne.symm, ℓ, hℓq, hℓp⟩

lemma plaqAdj_irrefl (p : Plaquette4D) : ¬ plaqAdj p p := by
  unfold plaqAdj
  rw [mem_plaquetteNeighbors_iff]
  intro h
  exact h.1 rfl

/-- A finite list `L` is a valid path inside `S` from `p` to `q` (where `L` lists the
    successive vertices AFTER `p`, ending at `q`). -/
def IsPathIn (S : Finset Plaquette4D) : Plaquette4D → Plaquette4D → List Plaquette4D → Prop
  | p, q, [] => p ∈ S ∧ p = q
  | p, q, r :: rest => p ∈ S ∧ r ∈ S ∧ plaqAdj p r ∧ IsPathIn S r q rest

lemma IsPathIn.mem_start {S : Finset Plaquette4D} {p q : Plaquette4D} {L : List Plaquette4D}
    (h : IsPathIn S p q L) : p ∈ S := by
  cases L with
  | nil => exact h.1
  | cons r rest => exact h.1

lemma IsPathIn.mem_end {S : Finset Plaquette4D} {p q : Plaquette4D} {L : List Plaquette4D}
    (h : IsPathIn S p q L) : q ∈ S := by
  induction L generalizing p with
  | nil => exact h.2 ▸ h.1
  | cons r rest ih => exact ih h.2.2.2

lemma IsPathIn.append {S : Finset Plaquette4D} {p q r : Plaquette4D} {L₁ L₂ : List Plaquette4D}
    (h₁ : IsPathIn S p q L₁) (h₂ : IsPathIn S q r L₂) :
    IsPathIn S p r (L₁ ++ L₂) := by
  induction L₁ generalizing p with
  | nil =>
    rcases h₁ with ⟨_, rfl⟩
    exact h₂
  | cons a rest ih =>
    rcases h₁ with ⟨hp, ha, hadj, hrest⟩
    exact ⟨hp, ha, hadj, ih hrest⟩

lemma IsPathIn.reverse_aux {S : Finset Plaquette4D} {p q : Plaquette4D} {L : List Plaquette4D}
    (h : IsPathIn S p q L) : ∃ L', IsPathIn S q p L' := by
  induction L generalizing p with
  | nil =>
    rcases h with ⟨hp, rfl⟩
    exact ⟨[], hp, rfl⟩
  | cons r rest ih =>
    rcases h with ⟨hp, hr, hadj, hrest⟩
    obtain ⟨L', hL'⟩ := ih hrest
    exact ⟨L' ++ [p], hL'.append ⟨hr, hp, plaqAdj_symm hadj, hp, rfl⟩⟩

lemma IsPathIn.mono {S T : Finset Plaquette4D} (hST : S ⊆ T)
    {p q : Plaquette4D} {L : List Plaquette4D} (h : IsPathIn S p q L) :
    IsPathIn T p q L := by
  induction L generalizing p with
  | nil => exact ⟨hST h.1, h.2⟩
  | cons r rest ih => exact ⟨hST h.1, hST h.2.1, h.2.2.1, ih h.2.2.2⟩

/-- A finite set of 4D plaquettes is link-connected if every pair of plaquettes in `S`
    is joined by a link-sharing path inside `S`. -/
def IsLinkConnected (S : Finset Plaquette4D) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∃ L : List Plaquette4D, IsPathIn S p q L

/-- If a path `L` in `S` from `p` to `q` does not contain `v` (and `p ≠ v`),
    then `L` is a valid path inside `S.erase v`. -/
lemma IsPathIn.to_erase {S : Finset Plaquette4D} {v p q : Plaquette4D} {L : List Plaquette4D}
    (h : IsPathIn S p q L) (hp : p ≠ v) (hL : v ∉ L) :
    IsPathIn (S.erase v) p q L := by
  induction L generalizing p with
  | nil =>
    exact ⟨Finset.mem_erase.mpr ⟨hp, h.1⟩, h.2⟩
  | cons r rest ih =>
    rcases h with ⟨hpS, hrS, hadj, hrest⟩
    have hrv : r ≠ v := fun heq => hL (heq ▸ List.mem_cons_self)
    have hrest_not : v ∉ rest := fun hmem => hL (List.mem_cons_of_mem r hmem)
    exact ⟨Finset.mem_erase.mpr ⟨hp, hpS⟩, Finset.mem_erase.mpr ⟨hrv, hrS⟩, hadj,
      ih hrest hrv hrest_not⟩

/-- If `v` appears in a path `L` from `p` to `q`, there is a prefix path to `v` of length
    strictly less than `L.length` (unless `v = q` at the very end). -/
lemma IsPathIn.prefix_of_mem {S : Finset Plaquette4D} {p q v : Plaquette4D} {L : List Plaquette4D}
    (h : IsPathIn S p q L) (hv : v ∈ L) (hvq : v ≠ q) :
    ∃ L', IsPathIn S p v L' ∧ L'.length < L.length := by
  induction L generalizing p with
  | nil => exact absurd hv List.not_mem_nil
  | cons r rest ih =>
    rcases h with ⟨hpS, hrS, hadj, hrest⟩
    rcases List.mem_cons.mp hv with rfl | hv_rest
    · cases rest with
      | nil =>
        exact absurd hrest.2 hvq
      | cons r2 rest2 =>
        refine ⟨[v], ⟨hpS, hrS, hadj, hrS, rfl⟩, ?_⟩
        simp
    · obtain ⟨L', hL', hlen⟩ := ih hrest hv_rest
      exact ⟨r :: L', ⟨hpS, hrS, hadj, hL'⟩, by simp; omega⟩

/-- **Non-Cut-Vertex Lemma:** Every link-connected `S : Finset Plaquette4D` of cardinality
    `≥ 2` containing `p₀` has a vertex `q ∈ S` (`q ≠ p₀`) with a neighbor `r ∈ S.erase q`
    such that `S.erase q` remains link-connected! -/
theorem exists_removable_leaf_of_isLinkConnected {S : Finset Plaquette4D} {p₀ : Plaquette4D}
    (hp₀ : p₀ ∈ S) (hconn : IsLinkConnected S) (hcard : 2 ≤ S.card) :
    ∃ q ∈ S, q ≠ p₀ ∧ (∃ r ∈ S.erase q, plaqAdj r q) ∧ IsLinkConnected (S.erase q) := by
  classical
  have hex : ∀ x ∈ S, ∃ n : ℕ, ∃ L : List Plaquette4D, L.length = n ∧ IsPathIn S p₀ x L := by
    intro x hx
    obtain ⟨L, hL⟩ := hconn p₀ hp₀ x hx
    exact ⟨L.length, L, rfl, hL⟩
  let distS : Plaquette4D → ℕ := fun x =>
    if hx : x ∈ S then Nat.find (hex x hx) else 0
  have hdist_spec : ∀ x (hx : x ∈ S),
      ∃ L : List Plaquette4D, L.length = distS x ∧ IsPathIn S p₀ x L := by
    intro x hx
    simpa [distS, hx] using Nat.find_spec (hex x hx)
  have hdist_min : ∀ x (hx : x ∈ S) (L : List Plaquette4D),
      IsPathIn S p₀ x L → distS x ≤ L.length := by
    intro x hx L hL
    have h := Nat.find_min' (hex x hx) ⟨L, rfl, hL⟩
    simpa [distS, hx] using h
  obtain ⟨q, hqS, hq_max⟩ := Finset.exists_max_image S distS ⟨p₀, hp₀⟩
  -- `q ≠ p₀` since `S.card ≥ 2` gives some `y ∈ S, y ≠ p₀` with `distS y ≥ 1`
  have hq_ne : q ≠ p₀ := by
    have h1lt : 1 < S.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
    have hy : ∃ y ∈ S, y ≠ p₀ := by
      by_cases hap : a = p₀
      · exact ⟨b, hb, fun h => hab (hap.trans h.symm)⟩
      · exact ⟨a, ha, hap⟩
    obtain ⟨y, hyS, hyp⟩ := hy
    obtain ⟨Ly, hLy_len, hLy⟩ := hdist_spec y hyS
    have hdy_pos : 1 ≤ distS y := by
      cases Ly with
      | nil => exact absurd hLy.2.symm hyp
      | cons _ _ => simp at hLy_len; omega
    have hdq_pos : 1 ≤ distS q := le_trans hdy_pos (hq_max y hyS)
    intro hqp
    have hd0 : distS p₀ ≤ 0 := hdist_min p₀ hp₀ [] ⟨hp₀, rfl⟩
    rw [hqp] at hdq_pos
    omega
  -- Extract a neighbor `r ∈ S.erase q` from a shortest path `Lq` to `q`
  obtain ⟨Lq, hLq_len, hLq⟩ := hdist_spec q hqS
  have hneighbor : ∃ r ∈ S.erase q, plaqAdj r q := by
    have hlast : ∀ (u : Plaquette4D) (L : List Plaquette4D),
        IsPathIn S u q L → u ≠ q → ∃ r ∈ S, r ≠ q ∧ plaqAdj r q := by
      intro u L hL
      induction L generalizing u with
      | nil => intro hne; exact absurd hL.2 hne
      | cons a rest ih =>
        intro _
        rcases hL with ⟨huS, haS, hadj, hrest⟩
        cases rest with
        | nil =>
          rcases hrest with ⟨_, rfl⟩
          exact ⟨u, huS, fun h => plaqAdj_irrefl u (h ▸ hadj), hadj⟩
        | cons b rest2 =>
          by_cases haq : a = q
          · subst haq
            exact ⟨u, huS, fun h => plaqAdj_irrefl u (h ▸ hadj), hadj⟩
          · exact ih a hrest haq
    obtain ⟨r, hrS, hrq, hadj⟩ := hlast p₀ Lq hLq hq_ne.symm
    exact ⟨r, Finset.mem_erase.mpr ⟨hrq, hrS⟩, hadj⟩
  -- Every `x ∈ S.erase q` has its shortest path from `p₀` avoiding `q`
  have hconn_er : IsLinkConnected (S.erase q) := by
    have hto_p0 : ∀ x ∈ S.erase q, ∃ L, IsPathIn (S.erase q) p₀ x L := by
      intro x hx
      have hx_ne : x ≠ q := (Finset.mem_erase.mp hx).1
      have hxS : x ∈ S := (Finset.mem_erase.mp hx).2
      obtain ⟨Lx, hLx_len, hLx⟩ := hdist_spec x hxS
      have hq_not_in : q ∉ Lx := by
        intro hmem
        obtain ⟨L', hL', hlen'⟩ := hLx.prefix_of_mem hmem hx_ne.symm
        have hmin := hdist_min q hqS L' hL'
        have hle := hq_max x hxS
        omega
      exact ⟨Lx, hLx.to_erase hq_ne.symm hq_not_in⟩
    intro x hx y hy
    obtain ⟨Lx, hLx⟩ := hto_p0 x hx
    obtain ⟨Ly, hLy⟩ := hto_p0 y hy
    obtain ⟨Lx_rev, hLx_rev⟩ := hLx.reverse_aux
    exact ⟨Lx_rev ++ Ly, hLx_rev.append hLy⟩
  exact ⟨q, hqS, hq_ne, hneighbor, hconn_er⟩

/-- Canonical enumeration of the `20` link-neighbors of any 4D plaquette `p`. -/
noncomputable def neighborEquiv (p : Plaquette4D) :
    Fin 20 ≃ { q : Plaquette4D // q ∈ plaquetteNeighbors p } :=
  ((plaquetteNeighbors p).equivFinOfCardEq (plaquette_neighbor_count_eq_twenty p)).symm

/-- Take one step from `p` along neighbor index `i : Fin 20`. -/
noncomputable def stepNeighbor (p : Plaquette4D) (i : Fin 20) : Plaquette4D :=
  (neighborEquiv p i).1

lemma stepNeighbor_adj (p : Plaquette4D) (i : Fin 20) :
    plaqAdj p (stepNeighbor p i) :=
  (neighborEquiv p i).2

lemma exists_stepNeighbor_of_adj {p q : Plaquette4D} (h : plaqAdj p q) :
    ∃ i : Fin 20, stepNeighbor p i = q := by
  refine ⟨(neighborEquiv p).symm ⟨q, h⟩, ?_⟩
  unfold stepNeighbor
  simp

/-- Endpoint of a walk `w : List (Fin 20)` starting at `p`. -/
noncomputable def walkEnd : Plaquette4D → List (Fin 20) → Plaquette4D
  | p, [] => p
  | p, i :: rest => walkEnd (stepNeighbor p i) rest

/-- Set of all plaquettes visited by a walk `w : List (Fin 20)` starting at `p`. -/
noncomputable def walkVisited : Plaquette4D → List (Fin 20) → Finset Plaquette4D
  | p, [] => {p}
  | p, i :: rest => insert p (walkVisited (stepNeighbor p i) rest)

lemma mem_walkVisited_start (p : Plaquette4D) (w : List (Fin 20)) :
    p ∈ walkVisited p w := by
  cases w <;> simp [walkVisited]

lemma walkEnd_append (p : Plaquette4D) (w₁ w₂ : List (Fin 20)) :
    walkEnd p (w₁ ++ w₂) = walkEnd (walkEnd p w₁) w₂ := by
  induction w₁ generalizing p with
  | nil => rfl
  | cons i rest ih => exact ih (stepNeighbor p i)

lemma walkVisited_append (p : Plaquette4D) (w₁ w₂ : List (Fin 20)) :
    walkVisited p (w₁ ++ w₂) = walkVisited p w₁ ∪ walkVisited (walkEnd p w₁) w₂ := by
  induction w₁ generalizing p with
  | nil =>
    simp only [List.nil_append, walkVisited, walkEnd, Finset.singleton_union]
    exact (Finset.insert_eq_of_mem (mem_walkVisited_start p w₂)).symm
  | cons i rest ih =>
    simp only [List.cons_append, walkVisited, walkEnd, ih, Finset.insert_union]

lemma walkVisited_isLinkConnected (p : Plaquette4D) (w : List (Fin 20)) :
    IsLinkConnected (walkVisited p w) := by
  induction w generalizing p with
  | nil =>
    intro x hx y hy
    simp only [walkVisited, Finset.mem_singleton] at hx hy
    subst hx; subst hy
    exact ⟨[], Finset.mem_singleton_self _, rfl⟩
  | cons i rest ih =>
    change IsLinkConnected (insert p (walkVisited (stepNeighbor p i) rest))
    let q := stepNeighbor p i
    let T := walkVisited q rest
    have hqT : q ∈ T := mem_walkVisited_start q rest
    have hTconn : IsLinkConnected T := ih q
    have hsub : T ⊆ insert p T := Finset.subset_insert p T
    have hp_mem : p ∈ insert p T := Finset.mem_insert_self p T
    have hto_q : ∀ x ∈ insert p T, ∃ L, IsPathIn (insert p T) x q L := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hxp | hxT
      · subst hxp
        exact ⟨[q], hp_mem, hsub hqT, stepNeighbor_adj x i, hsub hqT, rfl⟩
      · obtain ⟨L, hL⟩ := hTconn x hxT q hqT
        exact ⟨L, hL.mono hsub⟩
    intro x hx y hy
    obtain ⟨Lx, hLx⟩ := hto_q x hx
    obtain ⟨Ly, hLy⟩ := hto_q y hy
    obtain ⟨Ly_rev, hLy_rev⟩ := hLy.reverse_aux
    exact ⟨Lx ++ Ly_rev, hLx.append hLy_rev⟩

/-- If `r ∈ walkVisited p w`, then `w` splits as `w₁ ++ w₂` with `walkEnd p w₁ = r`. -/
lemma exists_split_of_mem_walkVisited {p r : Plaquette4D} {w : List (Fin 20)}
    (hr : r ∈ walkVisited p w) :
    ∃ w₁ w₂ : List (Fin 20), w = w₁ ++ w₂ ∧ walkEnd p w₁ = r := by
  induction w generalizing p with
  | nil =>
    simp only [walkVisited, Finset.mem_singleton] at hr
    exact ⟨[], [], rfl, hr.symm⟩
  | cons i rest ih =>
    simp only [walkVisited, Finset.mem_insert] at hr
    rcases hr with rfl | hrest
    · exact ⟨[], i :: rest, rfl, rfl⟩
    · obtain ⟨w₁, w₂, heq, hend⟩ := ih hrest
      exact ⟨i :: w₁, w₂, by simp [heq], hend⟩

/-- **Euler-Tour Spanning-Tree Surjection (`euler_tour_surjection_of_isLinkConnected`):**
    Every link-connected finite 4D plaquette cluster `S` of cardinality `A ≥ 1` containing `p₀`
    is the exact visited set of a closed walk `w : List (Fin 20)` of length `2 * (A - 1)`
    starting and ending at `p₀`. -/
theorem euler_tour_surjection_of_isLinkConnected {p₀ : Plaquette4D} :
    ∀ (A : ℕ), 1 ≤ A → ∀ (S : Finset Plaquette4D),
      IsLinkConnected S → p₀ ∈ S → S.card = A →
        ∃ w : List (Fin 20),
          w.length = 2 * (A - 1) ∧ walkEnd p₀ w = p₀ ∧ walkVisited p₀ w = S := by
  intro A
  induction A with
  | zero => intro h; omega
  | succ k ih =>
    intro _ S hconn hp₀ hcard
    cases k with
    | zero =>
      -- `S.card = 1` and `p₀ ∈ S`, so `S = {p₀}`
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
      have hxp : x = p₀ := (Finset.mem_singleton.mp hp₀).symm
      subst hxp
      refine ⟨[], by simp, rfl, ?_⟩
      simp [walkVisited]
    | succ m =>
      -- `S.card = m + 2 ≥ 2`: remove a non-cut-vertex leaf `q ≠ p₀` with neighbor `r ∈ S.erase q`
      obtain ⟨q, hqS, hq_ne, ⟨r, hr_er, hrq⟩, hconn_er⟩ :=
        exists_removable_leaf_of_isLinkConnected hp₀ hconn (by omega)
      have hp₀_er : p₀ ∈ S.erase q := Finset.mem_erase.mpr ⟨hq_ne.symm, hp₀⟩
      have hcard_er : (S.erase q).card = m + 1 := by
        rw [Finset.card_erase_of_mem hqS, hcard]
        omega
      obtain ⟨w', hw'_len, hw'_end, hw'_vis⟩ := ih (by omega) (S.erase q) hconn_er hp₀_er hcard_er
      have hr_vis : r ∈ walkVisited p₀ w' := hw'_vis.symm ▸ hr_er
      obtain ⟨w₁, w₂, hw'_split, hw₁_end⟩ := exists_split_of_mem_walkVisited hr_vis
      obtain ⟨i_rq, hi_rq⟩ := exists_stepNeighbor_of_adj hrq
      obtain ⟨i_qr, hi_qr⟩ := exists_stepNeighbor_of_adj (plaqAdj_symm hrq)
      let w : List (Fin 20) := (w₁ ++ [i_rq, i_qr]) ++ w₂
      have hdetour_end : walkEnd r [i_rq, i_qr] = r := by
        simp [walkEnd, hi_rq, hi_qr]
      have hdetour_vis : walkVisited r [i_rq, i_qr] = {r, q} := by
        ext x
        simp only [walkVisited, hi_rq, hi_qr, Finset.mem_insert, Finset.mem_singleton]
        tauto
      refine ⟨w, ?_, ?_, ?_⟩
      · have hlen_split : w₁.length + w₂.length = 2 * m := by
          have := congrArg List.length hw'_split
          simp only [List.length_append] at this
          omega
        simp only [w, List.length_append, List.length_cons, List.length_nil]
        omega
      · dsimp only [w]
        rw [walkEnd_append, walkEnd_append, hw₁_end, hdetour_end, ← hw₁_end, ← walkEnd_append,
          ← hw'_split, hw'_end]
      · dsimp only [w]
        rw [walkVisited_append, walkVisited_append, walkEnd_append, hw₁_end, hdetour_end,
          hdetour_vis]
        have hbase_vis : walkVisited p₀ w₁ ∪ walkVisited r w₂ = S.erase q := by
          rw [← hw₁_end, ← walkVisited_append, ← hw'_split, hw'_vis]
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((hx | (rfl | rfl)) | hx)
          · have : x ∈ S.erase q := hbase_vis ▸ Finset.mem_union_left _ hx
            exact (Finset.mem_erase.mp this).2
          · exact (Finset.mem_erase.mp hr_er).2
          · exact hqS
          · have : x ∈ S.erase q := hbase_vis ▸ Finset.mem_union_right _ hx
            exact (Finset.mem_erase.mp this).2
        · intro hxS
          by_cases hxq : x = q
          · left; right; right; exact hxq
          · have hx_er : x ∈ S.erase q := Finset.mem_erase.mpr ⟨hxq, hxS⟩
            rw [← hbase_vis, Finset.mem_union] at hx_er
            rcases hx_er with h1 | h2
            · exact Or.inl (Or.inl h1)
            · exact Or.inr h2

/-- Convert a fixed-length vector `Fin L → Fin 20` to a `List (Fin 20)` of length `L`. -/
def vecToWalk {L : ℕ} (v : Fin L → Fin 20) : List (Fin 20) :=
  List.ofFn v

/-- The exact finite set of ALL link-connected 4D plaquette clusters of area `A`
    containing root plaquette `p₀`. -/
noncomputable def rootedClusters4D (p₀ : Plaquette4D) (A : ℕ) : Finset (Finset Plaquette4D) :=
  if A = 0 then ∅
  else
    ((Finset.univ : Finset (Fin (2 * (A - 1)) → Fin 20)).image
      (fun v => walkVisited p₀ (vecToWalk v))).filter (fun S => S.card = A)

/-- **Exact Characterization of `rootedClusters4D p₀ A` (`1 ≤ A`):**
    `S ∈ rootedClusters4D p₀ A ↔ IsLinkConnected S ∧ p₀ ∈ S ∧ S.card = A`. -/
theorem mem_rootedClusters4D_iff {p₀ : Plaquette4D} {A : ℕ} (hA : 1 ≤ A) (S : Finset Plaquette4D) :
    S ∈ rootedClusters4D p₀ A ↔ IsLinkConnected S ∧ p₀ ∈ S ∧ S.card = A := by
  have hAne : A ≠ 0 := by omega
  unfold rootedClusters4D
  rw [if_neg hAne]
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨v, rfl⟩, hcard⟩
    exact ⟨walkVisited_isLinkConnected p₀ (vecToWalk v), mem_walkVisited_start p₀ (vecToWalk v), hcard⟩
  · rintro ⟨hconn, hp₀, hcard⟩
    obtain ⟨w, hlen, _, hvis⟩ := euler_tour_surjection_of_isLinkConnected A hA S hconn hp₀ hcard
    refine ⟨⟨fun i => w.get (i.cast hlen.symm), ?_⟩, hcard⟩
    have hvec : vecToWalk (fun i : Fin (2 * (A - 1)) => w.get (i.cast hlen.symm)) = w := by
      unfold vecToWalk
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2
        simp
    rw [hvec, hvis]

/-- **`[C3]` Unconditional 4D Rooted Plaquette-Cluster Entropy Bound:**
    For every root plaquette `p₀ : Plaquette4D` and every area `A ≥ 1`,
      `(rootedClusters4D p₀ A).card ≤ 400 ^ (A - 1)`. -/
theorem rootedClusters4D_card_le (p₀ : Plaquette4D) {A : ℕ} (hA : 1 ≤ A) :
    (rootedClusters4D p₀ A).card ≤ 400 ^ (A - 1) := by
  have hAne : A ≠ 0 := by omega
  unfold rootedClusters4D
  rw [if_neg hAne]
  calc
    (((Finset.univ : Finset (Fin (2 * (A - 1)) → Fin 20)).image
        (fun v => walkVisited p₀ (vecToWalk v))).filter (fun S => S.card = A)).card
        ≤ ((Finset.univ : Finset (Fin (2 * (A - 1)) → Fin 20)).image
            (fun v => walkVisited p₀ (vecToWalk v))).card := Finset.card_filter_le _ _
    _ ≤ (Finset.univ : Finset (Fin (2 * (A - 1)) → Fin 20)).card := Finset.card_image_le
    _ = 20 ^ (2 * (A - 1)) := by simp [Fintype.card_pi]
    _ = (20 ^ 2) ^ (A - 1) := by rw [pow_mul]
    _ = 400 ^ (A - 1) := by norm_num

noncomputable local instance : DecidablePred IsClosedSurface4D :=
  Classical.decPred _

/-- The exact finite set of ALL link-connected `ℤ₂`-closed surfaces of area `A` in `ℤ^4`
    containing root plaquette `p₀`. -/
noncomputable def rootedClosedSurfaces4D (p₀ : Plaquette4D) (A : ℕ) : Finset (Finset Plaquette4D) :=
  (rootedClusters4D p₀ A).filter IsClosedSurface4D

/-- Exact characterization of `rootedClosedSurfaces4D p₀ A` (`1 ≤ A`). -/
theorem mem_rootedClosedSurfaces4D_iff {p₀ : Plaquette4D} {A : ℕ} (hA : 1 ≤ A)
    (S : Finset Plaquette4D) :
    S ∈ rootedClosedSurfaces4D p₀ A ↔
      IsLinkConnected S ∧ p₀ ∈ S ∧ S.card = A ∧ IsClosedSurface4D S := by
  unfold rootedClosedSurfaces4D
  rw [Finset.mem_filter, mem_rootedClusters4D_iff hA]
  tauto

/-- Every area `1 ≤ A < 6` has NO nonempty `ℤ₂`-closed surfaces in `ℤ^4`. -/
theorem rootedClosedSurfaces4D_eq_empty_of_lt_six (p₀ : Plaquette4D) {A : ℕ}
    (hA1 : 1 ≤ A) (hA6 : A < 6) :
    rootedClosedSurfaces4D p₀ A = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro S hS
  rw [mem_rootedClosedSurfaces4D_iff hA1] at hS
  have hge := closed_surface_4d_card_ge_six ⟨p₀, hS.2.1⟩ hS.2.2.2
  omega

/-- The exact finite set of ALL link-connected `ℤ₂`-closed surfaces of area `A` in `ℤ^4`
    that are incompatible with `p₀` (i.e., contain some `q` with `plaquetteIncompat p₀ q`). -/
noncomputable def incompatClosedSurfaces4D (p₀ : Plaquette4D) (A : ℕ) : Finset (Finset Plaquette4D) :=
  (insert p₀ (plaquetteNeighbors p₀)).biUnion (fun q => rootedClosedSurfaces4D q A)

/-- Exact characterization of `incompatClosedSurfaces4D p₀ A` (`1 ≤ A`). -/
theorem mem_incompatClosedSurfaces4D_iff {p₀ : Plaquette4D} {A : ℕ} (hA : 1 ≤ A)
    (S : Finset Plaquette4D) :
    S ∈ incompatClosedSurfaces4D p₀ A ↔
      IsLinkConnected S ∧ IsClosedSurface4D S ∧ S.card = A ∧
        ∃ q ∈ S, plaquetteIncompat p₀ q := by
  unfold incompatClosedSurfaces4D
  simp only [Finset.mem_biUnion, Finset.mem_insert, mem_rootedClosedSurfaces4D_iff hA, plaquetteIncompat]
  constructor
  · rintro ⟨q, hq, hconn, hqS, hcard, hcl⟩
    exact ⟨hconn, hcl, hcard, q, hqS, hq.imp Eq.symm id⟩
  · rintro ⟨hconn, hcl, hcard, q, hqS, hinc⟩
    exact ⟨q, hinc.imp Eq.symm id, hconn, hqS, hcard, hcl⟩

/-- **`[C3]` Unconditional 4D Incompatible Closed-Surface Entropy Bound:**
    For EVERY `p₀ : Plaquette4D` and EVERY `A ≥ 1`,
      `((incompatClosedSurfaces4D p₀ A).card : ℝ) ≤ 21 * (1 / 400) * 400 ^ A`. -/
theorem incompatClosedSurfaces4D_card_le (p₀ : Plaquette4D) {A : ℕ} (hA : 1 ≤ A) :
    ((incompatClosedSurfaces4D p₀ A).card : ℝ) ≤ (21 : ℝ) * (1 / 400 : ℝ) * (400 : ℝ) ^ A := by
  have hp₀_not : p₀ ∉ plaquetteNeighbors p₀ := plaqAdj_irrefl p₀
  have hnbhd_card : (insert p₀ (plaquetteNeighbors p₀)).card = 21 := by
    rw [Finset.card_insert_of_notMem hp₀_not, plaquette_neighbor_count_eq_twenty]
  have hnat : (incompatClosedSurfaces4D p₀ A).card ≤ 21 * 400 ^ (A - 1) := by
    calc
      (incompatClosedSurfaces4D p₀ A).card
          ≤ ∑ q ∈ insert p₀ (plaquetteNeighbors p₀), (rootedClosedSurfaces4D q A).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ insert p₀ (plaquetteNeighbors p₀), 400 ^ (A - 1) :=
            Finset.sum_le_sum fun q _ => by
              unfold rootedClosedSurfaces4D
              exact le_trans (Finset.card_filter_le _ _) (rootedClusters4D_card_le q hA)
      _ = 21 * 400 ^ (A - 1) := by
            rw [Finset.sum_const, hnbhd_card, smul_eq_mul]
  have hcast : ((incompatClosedSurfaces4D p₀ A).card : ℝ) ≤ (21 : ℝ) * (400 : ℝ) ^ (A - 1) := by
    exact_mod_cast hnat
  have hpow : (400 : ℝ) ^ A = (400 : ℝ) * (400 : ℝ) ^ (A - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, A = m + 1 := ⟨A - 1, (Nat.sub_add_cancel hA).symm⟩
    simp [pow_succ']
  rw [hpow]
  linarith

/-- **`[C3]` Direct Unconditional Discharge of 4D `SU(2)` Strong-Coupling KP Convergence
    and Uniform-in-Volume Exponential 2-Point Decay (Zero External Entropy Hypothesis!):**
    For ANY decay rate `a > 0`, ANY reference plaquette `p₀ : Plaquette4D`, and ANY
    coupling `0 < β ≤ su2BetaKP 400 21 a` (where `su2BetaKP 400 21 a > 0`):
      1. The exact 4D closed-surface KP series
           `∑' n, (incompatClosedSurfaces4D p₀ (6 + n)).card * (exp β - 1)^(6 + n) * exp(a * (6 + n))`
         converges and is bounded by `a * A_min` for every `1 ≤ A_min` (with ZERO external
         entropy assumption `hN_bound`!),
      2. The string tension `su2StringTension β 400` is strictly positive, and
      3. For every `d ≥ 6`, the real surface-tail series
         `∑' n, 21 * ((1 / 400) * (400 * su2PlaqActivity β) ^ (d + n))` is at most
         `a * exp(-a * d)` (a bound on a numerical series; its identification with a
         connected 2-point function of the Wilson measure is not proved here). -/
theorem su2_4d_unconditional_strong_coupling_kp_and_exp_decay
    (p₀ : Plaquette4D) {a β : ℝ} (ha : 0 < a)
    (hβ0 : 0 < β) (hβle : β ≤ su2BetaKP 400 21 a) :
    (∀ A_min : ℕ, 1 ≤ A_min →
      Summable (fun n : ℕ =>
        ((incompatClosedSurfaces4D p₀ (6 + n)).card : ℝ) *
          (su2PlaqActivity β) ^ (6 + n) * Real.exp (a * ((6 + n : ℕ) : ℝ))) ∧
      (∑' (n : ℕ),
        ((incompatClosedSurfaces4D p₀ (6 + n)).card : ℝ) *
          (su2PlaqActivity β) ^ (6 + n) * Real.exp (a * ((6 + n : ℕ) : ℝ))) ≤
        a * (A_min : ℝ)) ∧
    0 < su2StringTension β 400 ∧
    (∀ d : ℕ, 6 ≤ d →
      (∑' (n : ℕ), (21 : ℝ) * ((1 / 400 : ℝ) * (400 * su2PlaqActivity β) ^ (d + n))) ≤
        a * Real.exp (-a * (d : ℝ))) := by
  have hμ : (1 : ℝ) < 400 := by norm_num
  have hc : (0 : ℝ) < 21 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro A_min hAmin
    let N_inc : ℕ → ℝ := fun k => ((incompatClosedSurfaces4D p₀ k).card : ℝ)
    exact su2_strong_coupling_kp_criterion (N_inc := N_inc) hμ hc ha hAmin hβ0 hβle
      (fun n => Nat.cast_nonneg _)
      (fun n => incompatClosedSurfaces4D_card_le p₀ (by omega))
  · exact (su2_strong_coupling_string_tension_pos hμ hβ0
      (lt_of_le_of_lt hβle (su2BetaKP_lt_stringTension_threshold hμ hc ha))).1
  · intro d hd
    exact su2_strong_coupling_two_point_exp_decay hμ hc ha hβ0 hβle hd

/-- Non-vacuity witness: the unconditional 4D strong-coupling KP threshold `su2BetaKP 400 21 a`
    is strictly positive for every `a > 0`. -/
theorem su2BetaKP_4d_unconditional_pos {a : ℝ} (ha : 0 < a) :
    0 < su2BetaKP 400 21 a :=
  su2BetaKP_pos (by norm_num) (by norm_num) ha

end Lattice4DEntropyAndUnconditionalKP

-- ============================================================================
-- Section 3: [F1] Discrete Correlator Exponential Decay → Prefactor-Free OS
--            Contraction, Generator Spectral Gap, and Resolvent Mass-Gap Bound
-- ============================================================================

section OSSpectralGapFromCorrelatorDecay

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Iterated OS Log-Convexity (`os_corr_pow_le_of_log_convex`):**
    For any `S : OSSemigroup H`, `ψ : H`, `t ≥ 0`, and `k : ℕ`:
      `‖S.T t ψ‖ ^ (2 ^ (k + 1)) ≤ (‖ψ‖ ^ 2) ^ (2 ^ k - 1) * S.corr ψ ((2 ^ (k + 1) : ℝ) * t)`. -/
theorem os_corr_pow_le_of_log_convex (S : OSSemigroup H) (ψ : H) {t : ℝ} (ht : 0 ≤ t) :
    ∀ k : ℕ,
      ‖S.T t ψ‖ ^ (2 ^ (k + 1)) ≤
        (‖ψ‖ ^ 2) ^ (2 ^ k - 1) * S.corr ψ ((2 ^ (k + 1) : ℝ) * t)
  | 0 => by
    have h2t : 0 ≤ 2 * t := by linarith
    have hcorr := S.corr_eq_norm_sq_half ψ h2t
    have hhalf : 2 * t / 2 = t := by ring
    rw [hhalf] at hcorr
    simp [hcorr]
  | k + 1 => by
    have ih := os_corr_pow_le_of_log_convex S ψ ht k
    have hsq : (‖S.T t ψ‖ ^ (2 ^ (k + 1))) ^ 2 ≤
        ((‖ψ‖ ^ 2) ^ (2 ^ k - 1) * S.corr ψ ((2 ^ (k + 1) : ℝ) * t)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) ih 2
    have hlog := S.corr_log_convex ψ (s := 0) (t := (2 ^ (k + 1) : ℝ) * t)
      le_rfl (mul_nonneg (by positivity) ht)
    have hcorr0 : S.corr ψ 0 = ‖ψ‖ ^ 2 := by
      unfold OSSemigroup.corr
      rw [S.T_zero_apply, real_inner_self_eq_norm_sq]
    simp only [zero_add, mul_zero, hcorr0] at hlog
    have h2pow : 2 * ((2 ^ (k + 1) : ℝ) * t) = (2 ^ (k + 2) : ℝ) * t := by
      rw [pow_succ']
      ring
    rw [h2pow] at hlog
    have hexp_lhs : (‖S.T t ψ‖ ^ (2 ^ (k + 1))) ^ 2 = ‖S.T t ψ‖ ^ (2 ^ (k + 2)) := by
      rw [← pow_mul, ← pow_succ]
    rw [hexp_lhs, mul_pow, ← pow_mul] at hsq
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hexp_rhs : (2 ^ k - 1) * 2 + 1 = 2 ^ (k + 1) - 1 := by
      rw [pow_succ]
      omega
    calc
      ‖S.T t ψ‖ ^ (2 ^ (k + 2))
          ≤ (‖ψ‖ ^ 2) ^ ((2 ^ k - 1) * 2) * (S.corr ψ ((2 ^ (k + 1) : ℝ) * t)) ^ 2 := hsq
      _ ≤ (‖ψ‖ ^ 2) ^ ((2 ^ k - 1) * 2) * (‖ψ‖ ^ 2 * S.corr ψ ((2 ^ (k + 2) : ℝ) * t)) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (‖ψ‖ ^ 2) ^ ((2 ^ k - 1) * 2 + 1) * S.corr ψ ((2 ^ (k + 2) : ℝ) * t) := by
            rw [pow_succ]; ring
      _ = (‖ψ‖ ^ 2) ^ (2 ^ (k + 1) - 1) * S.corr ψ ((2 ^ (k + 2) : ℝ) * t) := by
            rw [hexp_rhs]

/-- **Prefactor-Elimination Theorem (`os_discrete_correlator_decay_to_norm_contraction`):**
    If a vector `ψ : H` satisfies ANY discrete-time exponential correlator bound
      `∀ n : ℕ, |⟪ψ, S.T (n : ℝ) ψ⟫| ≤ C * Real.exp (-m * (n : ℝ))`
    with `m ≥ 0` and arbitrary prefactor `C > 0`, then `ψ` satisfies the EXACT
    prefactor-free continuous-time norm contraction
      `∀ t ≥ 0, ‖S.T t ψ‖ ≤ Real.exp (-m * t) * ‖ψ‖`. -/
theorem os_discrete_correlator_decay_to_norm_contraction (S : OSSemigroup H)
    {ψ : H} {C m : ℝ} (hC : 0 < C) (hm : 0 ≤ m)
    (hDecay : ∀ n : ℕ, |⟪ψ, S.T (n : ℝ) ψ⟫| ≤ C * Real.exp (-m * (n : ℝ))) :
    ∀ t : ℝ, 0 ≤ t → ‖S.T t ψ‖ ≤ Real.exp (-m * t) * ‖ψ‖ := by
  -- Step 1: Upgrade discrete-time bound to all real `u ≥ 0` via `S.corr_antitone` with `C' = C * exp m`
  have hcont_bound : ∀ u : ℝ, 0 ≤ u → S.corr ψ u ≤ (C * Real.exp m) * Real.exp (-m * u) := by
    intro u hu
    let n : ℕ := Nat.floor u
    have hn_le : (n : ℝ) ≤ u := Nat.floor_le hu
    have hu_lt : u < (n : ℝ) + 1 := Nat.lt_floor_add_one u
    have hanti : S.corr ψ u ≤ S.corr ψ (n : ℝ) := S.corr_antitone ψ (Nat.cast_nonneg n) hn_le
    have hn_bound : S.corr ψ (n : ℝ) ≤ C * Real.exp (-m * (n : ℝ)) := by
      unfold OSSemigroup.corr
      exact le_trans (le_abs_self _) (hDecay n)
    have hexp_le : Real.exp (-m * (n : ℝ)) ≤ Real.exp m * Real.exp (-m * u) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    calc
      S.corr ψ u ≤ S.corr ψ (n : ℝ) := hanti
      _ ≤ C * Real.exp (-m * (n : ℝ)) := hn_bound
      _ ≤ C * (Real.exp m * Real.exp (-m * u)) := mul_le_mul_of_nonneg_left hexp_le hC.le
      _ = (C * Real.exp m) * Real.exp (-m * u) := by ring
  -- Step 2: Eliminate the prefactor `C' = C * exp m` by iterated OS log-convexity!
  intro t ht
  by_cases hψ0 : ‖ψ‖ = 0
  · have hzero : ψ = 0 := norm_eq_zero.mp hψ0
    subst hzero
    simp
  have hψ_pos : 0 < ‖ψ‖ := lt_of_le_of_ne (norm_nonneg ψ) (Ne.symm hψ0)
  have hden_pos : 0 < Real.exp (-m * t) * ‖ψ‖ := mul_pos (Real.exp_pos _) hψ_pos
  let r : ℝ := ‖S.T t ψ‖ / (Real.exp (-m * t) * ‖ψ‖)
  suffices hr : r ≤ 1 by
    exact (div_le_one hden_pos).mp hr
  by_contra hr_gt
  push Not at hr_gt
  have hpow_bdd : ∀ k : ℕ, r ^ (2 ^ (k + 1)) ≤ (C * Real.exp m) / (‖ψ‖ ^ 2) := by
    intro k
    have hlog := os_corr_pow_le_of_log_convex S ψ ht k
    have hu := hcont_bound ((2 ^ (k + 1) : ℝ) * t) (mul_nonneg (by positivity) ht)
    have hexp_pow : Real.exp (-m * ((2 ^ (k + 1) : ℝ) * t)) = (Real.exp (-m * t)) ^ (2 ^ (k + 1)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hexp_pow] at hu
    have hcomb : ‖S.T t ψ‖ ^ (2 ^ (k + 1)) ≤
        (‖ψ‖ ^ 2) ^ (2 ^ k - 1) * ((C * Real.exp m) * (Real.exp (-m * t)) ^ (2 ^ (k + 1))) :=
      le_trans hlog (mul_le_mul_of_nonneg_left hu (by positivity))
    have hden_pow_pos : 0 < (Real.exp (-m * t) * ‖ψ‖) ^ (2 ^ (k + 1)) := pow_pos hden_pos _
    have hnorm_split : (‖ψ‖ ^ 2) ^ (2 ^ k - 1) * ‖ψ‖ ^ 2 = ‖ψ‖ ^ (2 ^ (k + 1)) := by
      have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [← pow_succ, Nat.sub_add_cancel h2k_pos, ← pow_mul, mul_comm, pow_succ]
    dsimp only [r]
    rw [div_pow, div_le_iff₀ hden_pow_pos, mul_pow]
    have hmul_eq :
        ((C * Real.exp m) / ‖ψ‖ ^ 2) * ((Real.exp (-m * t)) ^ (2 ^ (k + 1)) * ‖ψ‖ ^ (2 ^ (k + 1))) =
          (‖ψ‖ ^ 2) ^ (2 ^ k - 1) * ((C * Real.exp m) * (Real.exp (-m * t)) ^ (2 ^ (k + 1))) := by
      rw [← hnorm_split]
      have hψ2_ne : ‖ψ‖ ^ 2 ≠ 0 := (pow_pos hψ_pos 2).ne'
      field_simp
    linarith
  -- Contradiction: `r > 1` implies `r ^ (2 ^ (k + 1)) → ∞`!
  have hgrow : Tendsto (fun k : ℕ => r ^ (2 ^ (k + 1))) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr_gt).comp
      (tendsto_atTop_mono (fun k => Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self k) Nat.lt_two_pow_self)) tendsto_id)
  obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp hgrow ((C * Real.exp m) / (‖ψ‖ ^ 2) + 1)).exists
  linarith [hpow_bdd k]

/-- **`[F1]` Direct Bridge from Discrete Correlator Exponential Decay to OS Hamiltonian
    Generator Spectral Gap and Resolvent Mass-Gap Bound:**
    If `ψ : H` satisfies ANY discrete-time correlator decay bound
      `∀ n : ℕ, |⟪ψ, S.T n ψ⟫| ≤ C * exp(-m * n)` (`C > 0`, `m ≥ 0`),
    then simultaneously:
      1. `∀ t ≥ 0, ‖S.T t ψ‖ ≤ exp(-m * t) * ‖ψ‖` (exact prefactor-free contraction),
      2. For any `v : H` with `HasOSGenerator S ψ v`, `m * ‖ψ‖ ^ 2 ≤ ⟪ψ, v⟫`
         (exact Hamiltonian spectral gap), and
      3. For any strongly continuous `S` on complete `H` and every `lam > -m` (including
         `lam = 0` when `m > 0`), `‖osResolvent S lam ψ‖ ≤ (1 / (lam + m)) * ‖ψ‖`. -/
theorem os_discrete_correlator_decay_to_generator_gap_and_resolvent [CompleteSpace H]
    (S : OSSemigroup H)
    (hCont : ∀ φ : H, ContinuousOn (fun t => S.T t φ) (Set.Ici 0))
    {ψ : H} {C m : ℝ} (hC : 0 < C) (hm : 0 ≤ m)
    (hDecay : ∀ n : ℕ, |⟪ψ, S.T (n : ℝ) ψ⟫| ≤ C * Real.exp (-m * (n : ℝ))) :
    (∀ t : ℝ, 0 ≤ t → ‖S.T t ψ‖ ≤ Real.exp (-m * t) * ‖ψ‖) ∧
    (∀ v : H, HasOSGenerator S ψ v → m * ‖ψ‖ ^ 2 ≤ ⟪ψ, v⟫) ∧
    (∀ lam : ℝ, -m < lam → ‖osResolvent S lam ψ‖ ≤ (1 / (lam + m)) * ‖ψ‖) := by
  have hnorm := os_discrete_correlator_decay_to_norm_contraction S hC hm hDecay
  refine ⟨hnorm, ?_, ?_⟩
  · intro v hv
    exact osGenerator_spectral_gap_lower_bound hv hnorm
  · intro lam hlam
    exact osResolvent_norm_le_of_mass_gap S hCont hlam hnorm

/-- Specialization to the vacuum-orthogonal sector `vacOrtho Ω`:
    a uniform discrete-time correlator decay rate `m ≥ 0` on `Ω⊥` (even with vector-dependent
    prefactors `C ψ > 0`) implies the uniform Hamiltonian generator spectral gap `m` and
    resolvent bound `(lam + m)⁻¹` on all of `Ω⊥`. -/
theorem os_vacOrtho_discrete_decay_to_spectral_gap [CompleteSpace H]
    (S : OSSemigroup H)
    (hCont : ∀ φ : H, ContinuousOn (fun t => S.T t φ) (Set.Ici 0))
    {Ω : H} {m : ℝ} (hm : 0 ≤ m)
    (hVacDecay : ∀ ψ ∈ vacOrtho Ω, ∃ C > 0, ∀ n : ℕ, |⟪ψ, S.T (n : ℝ) ψ⟫| ≤ C * Real.exp (-m * (n : ℝ))) :
    ∀ ψ ∈ vacOrtho Ω,
      (∀ v : H, HasOSGenerator S ψ v → m * ‖ψ‖ ^ 2 ≤ ⟪ψ, v⟫) ∧
      (∀ lam : ℝ, -m < lam → ‖osResolvent S lam ψ‖ ≤ (1 / (lam + m)) * ‖ψ‖) := by
  intro ψ hψ
  obtain ⟨C, hC, hDec⟩ := hVacDecay ψ hψ
  have ⟨_, hgen, hres⟩ :=
    os_discrete_correlator_decay_to_generator_gap_and_resolvent S hCont hC hm hDec
  exact ⟨hgen, hres⟩

end OSSpectralGapFromCorrelatorDecay

end MathIR.YM.WilsonStrongCouplingAndOSSpectral

-- Axiom audit for all headline theorems (standard Lean axioms only):
#print axioms MathIR.YM.WilsonStrongCouplingAndOSSpectral.abs_wilsonCharCoeff_le_factorial
#print axioms MathIR.YM.WilsonStrongCouplingAndOSSpectral.abs_wilsonCharRatio_le_factorial
#print axioms MathIR.YM.WilsonStrongCouplingAndOSSpectral.wilson_character_expansion_uniform_summable
#print axioms MathIR.YM.WilsonStrongCouplingAndOSSpectral.wilson_character_expansion_hasSum
#print axioms MathIR.YM.WilsonStrongCouplingAndOSSpectral.wilson_character_ratio_expansion_hasSum
#print axioms MathIR.YM.WilsonStrongCouplingAndOSSpectral.euler_tour_surjection_of_isLinkConnected
#print axioms MathIR.YM.WilsonStrongCouplingAndOSSpectral.rootedClusters4D_card_le
#print axioms MathIR.YM.WilsonStrongCouplingAndOSSpectral.incompatClosedSurfaces4D_card_le
#print axioms MathIR.YM.WilsonStrongCouplingAndOSSpectral.su2_4d_unconditional_strong_coupling_kp_and_exp_decay
#print axioms MathIR.YM.WilsonStrongCouplingAndOSSpectral.os_discrete_correlator_decay_to_norm_contraction
#print axioms MathIR.YM.WilsonStrongCouplingAndOSSpectral.os_discrete_correlator_decay_to_generator_gap_and_resolvent
#print axioms MathIR.YM.WilsonStrongCouplingAndOSSpectral.os_vacOrtho_discrete_decay_to_spectral_gap
