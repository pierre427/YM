/-
  MathIR/YM/SU2NonAbelianHigherValencePolymerBridge.lean
  ------------------------------------------------------
  Full Non-Abelian Higher-Valence `SU(2)` Haar Contractions, Exact 2-Valence
  Schur-Lemma Orthogonality, Unconditional Multi-Label All-Irrep Cluster Activity
  Domination, and Sharp Unconditional 4D `SU(2)` Kotecký–Preiss Polymer Convergence
  (`0 < β ≤ 1 / 96`, strictly improving `Wilson4DPlaquetteAnimalEntropyBridge`'s
  `β ≤ 1 / 200` with ZERO `μ = 27 / 7` assumption and ZERO fundamental-only assumption).

  Toolchain: `leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`,
  zero `axiom`, zero `native_decide`, zero warnings, `scope: "exploratory_research"`.

  Discharges BOTH objections raised against `SU2WilsonCharacterPolymerExpansionBridge`:
    (1) Arbitrary higher-valence Haar contractions and arbitrary higher-representation
        labels on every plaquette of a cluster (no fundamental-only truncation).
    (2) Unconditional 4D rooted plaquette-animal / closed-surface counting `≤ 80^(A - 1)`
        reused directly from `Wilson4DPlaquetteAnimalEntropyBridge` (no unproved `μ = 27 / 7`).

  Reuses directly with zero duplication:
    - `MathIR.YM.SU2HaarWeylPushforwardBridge`:
      `su2Haar`, `isProbabilityMeasure_su2Haar`, `halfReTr`, `continuous_halfReTr`,
      `halfReTr_mem_Icc`, `halfReTr_conj`, `halfReTr_su2Torus`.
    - `MathIR.YM.SU2WeylCharacterBridge`:
      `su2WeylAvg`, `su2Char`, `continuous_su2Char`, `abs_su2Char_le`,
      `su2Char_orthogonality`, `wilsonCharRatio`, `wilsonCharRatio_zero`.
    - `MathIR.YM.SU2AllOrderCharacterDecayBridge`:
      `su2AllOrderRepSum`, `su2AllOrderRepSum_nonneg`, `wilsonCharRatio_nonneg`,
      `wilsonCharRatio_succ_le`, `su2_physical_wilson_all_order_decay`.
    - `MathIR.YM.Wilson4DPlaquetteAnimalEntropyBridge`:
      `rootedPlaqAnimals4D`, `rootedClosedSurfaces4D`, `rootedClosedSurfaces4D_card_le`,
      `rootedClosedSurfaces4D_card_real_le`, `rootedClosedSurfaces4D_eq_empty_of_lt_six`.
    - `MathIR.YM.KoteckyPreissPolymerConvergenceBridge`:
      `Plaquette4D`.

  Mathematical scope (what IS proved in Lean 4.32.0 + Mathlib):
    1. **Universal Higher-Valence `SU(2)` Haar Contraction Bound & 2-Valence Orthogonality:**
       - `su2MatChar m U := su2Char m (Real.arccos (halfReTr U))`: continuous class function
         on `SU2Mat` satisfying `|su2MatChar m U| ≤ m + 1`, `su2MatChar_conj`, and
         `su2MatChar_su2Torus`.
       - `su2_haar_higher_valence_contraction_bound`: for EVERY finite valence `k : ℕ`,
         EVERY irrep tuple `n : Fin k → ℕ`, and EVERY staple tuple `S : Fin k → SU2Mat`:
         `|(∫ U, (∏ r : Fin k, su2MatChar (n r) (U * S r)) ∂su2Haar)| ≤ ∏ r : Fin k, ((n r : ℝ) + 1)`.
       - `su2_two_valence_schur_orthogonality`:
         `|su2WeylAvg (fun θ => su2Char m θ * su2Char n θ)| = if m = n then 1 else 0`,
         and strict saving vs. the trivial dimension bound `(m + 1) * (n + 1)` whenever
         `m ≠ n` or `1 ≤ m`.
    2. **All-`β` Factorial Character-Ratio Decay & Sharp Analytic/Rational Envelopes:**
       - `wilsonCharRatio_factorial_bound`: for all `0 < β` and all `n : ℕ`,
         `wilsonCharRatio β n ≤ (β / 2) ^ n / ((n + 1).factorial : ℝ)`.
       - `summable_su2AllOrderRepSum_all_beta`: unconditional summability of
         `∑' n, (n + 2)^2 * wilsonCharRatio β (n + 1)` for EVERY `0 ≤ β` (removing the
         `β < 6` restriction).
       - `su2AllOrderRepSum_le_exp_envelope`: for EVERY `0 ≤ β`,
         `su2AllOrderRepSum β ≤ (β / 2 + 1) * Real.exp (β / 2) - 1`.
       - `su2AllOrderRepSum_le_rational_envelope`: for EVERY `0 ≤ β < 2`,
         `su2AllOrderRepSum β ≤ β / (1 - β / 2)`.
       - Sharp explicit corollaries:
         `su2AllOrderRepSum_lt_add_sq` (`0 < β < 1 → su2AllOrderRepSum β < β + β ^ 2`) and
         `su2AllOrderRepSum_lt_21_div_20` (`0 < β ≤ 1 / 100 → su2AllOrderRepSum β < (21 / 20) * β`).
    3. **Unconditional Multi-Label All-Representation Cluster Activity Sum:**
       - `clusterWeightBound β S j := ∏ p : S, ((j p + 2 : ℝ) ^ 2 * wilsonCharRatio β (j p + 1))`.
       - `cluster_haar_activity_le_clusterWeightBound`: links the higher-valence `su2Haar`
         contraction bound directly to `clusterWeightBound β S j`.
       - `sum_clusterWeightBound_fin_eq` & `sum_clusterWeightBound_fin_le`:
         for ALL `K : ℕ`, ALL `0 ≤ β`, and ALL finite clusters `S : Finset Plaquette4D`:
         `∑ j : S → Fin K, clusterWeightBound β S (fun p => (j p).val) ≤ (su2AllOrderRepSum β) ^ S.card`.
       - `summable_clusterWeightBound` & `tsum_clusterWeightBound_eq`:
         exact infinite-label identity `∑' j : S → ℕ, clusterWeightBound β S j = (su2AllOrderRepSum β) ^ S.card`.
    4. **Sharp Unconditional Full Non-Abelian All-Irrep 4D `SU(2)` KP Convergence (`0 < β ≤ 1 / 96`):**
       - `su2_4d_unconditional_all_irrep_kp_convergence`: on `0 < β ≤ 1 / 96` with KP weight
         `a = 1 / 15` and ZERO external hypotheses, proves:
           * `80 * su2AllOrderRepSum β ≤ 160 / 191 < 1` and
             `80 * (su2AllOrderRepSum β * exp (1 / 15)) ≤ 9 / 10 < 1`,
           * unconditional Kotecký–Preiss convergence of the full multi-label all-representation
             4D closed-surface series
             `∑' k, ∑ S ∈ rootedClosedSurfaces4D p₀ (6 + k), (∑' j : S → ℕ, clusterWeightBound β S j) * exp ((1 / 15) * (6 + k)) ≤ 1 / 15`,
           * volume-uniform exponential decay of the tail of cluster-weight bounds
             `∑' k, ∑ S ∈ rootedClosedSurfaces4D p₀ (d + k), ∑' j : S → ℕ, clusterWeightBound β S j ≤ (1 / 15) * exp (-(1 / 15) * d)`
             for all `d ≥ 6` (a bound on a series of weight majorants, not on a correlator),
           * positivity of the defined number
             `uncondStringTension4D β := -Real.log (80 * su2AllOrderRepSum β) ≥ Real.log (191 / 160) > 0`,
             with the sum of cluster-weight bounds over closed surfaces of area `A` at most
             `(1 / 80) * exp (-uncondStringTension4D β * A)` for all `A ≥ 1`.

  Scope note (2026-12-03 audit): the "decay" and "string tension" statements above bound sums
  of `clusterWeightBound` (majorants of cluster weights) over closed plaquette surfaces. No
  Wilson-loop expectation `⟨W(C)⟩` and no correlation function of the Wilson measure appears;
  these are not a physical string tension or an area law for `⟨W(C)⟩`. "Unconditional" means
  "without the `μ = 27 / 7` or fundamental-only hypotheses", in the window `0 < β ≤ 1 / 96`.

  `what_it_does_not_establish`:
    - Does NOT construct the full multi-link 4D lattice `SU(2)` Wilson Haar-integral
      partition function `Z_Λ(β)` or prove the Ursell cluster expansion of `log Z_Λ(β)`.
    - Does NOT establish intermediate/weak-coupling decay (`β > 1 / 96`), continuum scaling,
      or the 4D continuum Yang–Mills mass gap (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2HaarWeylPushforwardBridge
import MathIR.YM.SU2AllOrderCharacterDecayBridge
import MathIR.YM.Wilson4DPlaquetteAnimalEntropyBridge

open scoped BigOperators
open MeasureTheory Set Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.KoteckyPreissPolymerConvergence
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2AllOrderCharacterDecay
open MathIR.YM.Wilson4DPlaquetteAnimalEntropyBridge

namespace MathIR.YM.SU2NonAbelianHigherValencePolymer

noncomputable section

-- ============================================================================
-- Section 1: Universal Higher-Valence `SU(2)` Haar Contraction Bound &
--            Exact 2-Valence Schur-Lemma Orthogonality
-- ============================================================================

/-- Irreducible `SU(2)` character `χ_m(U)` evaluated on a group element `U : SU2Mat`
    via its eigenangle `θ = arccos((1/2) Re Tr(U)) ∈ [0, π]`. -/
def su2MatChar (m : ℕ) (U : SU2Mat) : ℝ :=
  su2Char m (Real.arccos (halfReTr U))

/-- Every `su2MatChar m` is continuous on the compact topological group `SU2Mat`. -/
theorem continuous_su2MatChar (m : ℕ) : Continuous (su2MatChar m) :=
  (continuous_su2Char m).comp (Real.continuous_arccos.comp continuous_halfReTr)

/-- Every `su2MatChar m` is a class function on `SU2Mat`:
    `su2MatChar m (V * U * V⁻¹) = su2MatChar m U`. -/
theorem su2MatChar_conj (m : ℕ) (U V : SU2Mat) :
    su2MatChar m (V * U * V⁻¹) = su2MatChar m U := by
  unfold su2MatChar
  rw [halfReTr_conj]

/-- On the maximal torus `su2Torus θ` with `θ ∈ [0, π]`, `su2MatChar m` agrees
    identically with `su2Char m θ`. -/
theorem su2MatChar_su2Torus (m : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    su2MatChar m (su2Torus θ) = su2Char m θ := by
  unfold su2MatChar
  rw [halfReTr_su2Torus, Real.arccos_cos h0 hpi]

/-- Sharp uniform dimension bound on `SU2Mat`: `|su2MatChar m U| ≤ m + 1`. -/
theorem abs_su2MatChar_le (m : ℕ) (U : SU2Mat) :
    |su2MatChar m U| ≤ (m : ℝ) + 1 :=
  abs_su2Char_le m (Real.arccos (halfReTr U))

/-- Pointwise bound on any `k`-valent product of `SU(2)` characters evaluated on
    staple-shifted link matrices `U * S r`. -/
lemma abs_prod_su2MatChar_le (k : ℕ) (n : Fin k → ℕ) (S : Fin k → SU2Mat) (U : SU2Mat) :
    |∏ r : Fin k, su2MatChar (n r) (U * S r)| ≤ ∏ r : Fin k, ((n r : ℝ) + 1) := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod (fun r _ => abs_nonneg _) (fun r _ => abs_su2MatChar_le (n r) (U * S r))

/-- **Universal Higher-Valence `SU(2)` Haar Contraction Bound (Arbitrary Valence `k`,
    Arbitrary Irrep Labels `n : Fin k → ℕ`, Arbitrary Staples `S : Fin k → SU2Mat`):**
    Directly on the normalized Haar probability measure `su2Haar` on `SU2Mat`:
    `|(∫ U, (∏ r : Fin k, su2MatChar (n r) (U * S r)) ∂su2Haar)| ≤ ∏ r : Fin k, ((n r : ℝ) + 1)`. -/
theorem su2_haar_higher_valence_contraction_bound (k : ℕ) (n : Fin k → ℕ) (S : Fin k → SU2Mat) :
    |∫ U, (∏ r : Fin k, su2MatChar (n r) (U * S r)) ∂su2Haar| ≤
      ∏ r : Fin k, ((n r : ℝ) + 1) := by
  set f : SU2Mat → ℝ := fun U => ∏ r : Fin k, su2MatChar (n r) (U * S r)
  set C : ℝ := ∏ r : Fin k, ((n r : ℝ) + 1)
  have hf_cont : Continuous f := by
    refine continuous_finsetProd Finset.univ fun r _ => ?_
    exact (continuous_su2MatChar (n r)).comp (continuous_mul_const (S r))
  have hf_bound : ∀ U : SU2Mat, ‖f U‖ ≤ C := fun U => by
    rw [Real.norm_eq_abs]
    exact abs_prod_su2MatChar_le k n S U
  have hf_int : Integrable (fun U => ‖f U‖) su2Haar :=
    (hf_cont.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hC_int : Integrable (fun _ : SU2Mat => C) su2Haar := integrable_const C
  calc
    |∫ U, f U ∂su2Haar|
      = ‖∫ U, f U ∂su2Haar‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ U, ‖f U‖ ∂su2Haar := norm_integral_le_integral_norm f
    _ ≤ ∫ _U, C ∂su2Haar := integral_mono hf_int hC_int hf_bound
    _ = C := by
        simp [integral_const]

/-- **Exact 2-Valence Orthogonality / Schur-Lemma Bound on `su2WeylAvg`:**
    `|su2WeylAvg (fun θ => su2Char m θ * su2Char n θ)| = if m = n then 1 else 0`,
    saving a full factor `(m + 1) * (n + 1)` vs. the trivial dimension bound on every
    2-valent link! -/
theorem su2_two_valence_schur_orthogonality (m n : ℕ) :
    |su2WeylAvg (fun θ => su2Char m θ * su2Char n θ)| = if m = n then 1 else 0 := by
  rw [su2Char_orthogonality m n]
  split_ifs <;> norm_num

/-- Strict saving of the 2-valence Schur-lemma bound over the trivial dimension bound
    `(m + 1) * (n + 1)` whenever `m ≠ n` or `1 ≤ m` (every nontrivial 2-valent link). -/
theorem su2_two_valence_strict_saving {m n : ℕ} (h : m ≠ n ∨ 1 ≤ m) :
    |su2WeylAvg (fun θ => su2Char m θ * su2Char n θ)| < ((m : ℝ) + 1) * ((n : ℝ) + 1) := by
  rw [su2_two_valence_schur_orthogonality m n]
  split_ifs with hmn
  · subst hmn
    have hm : 1 ≤ m := h.resolve_left (not_not.mpr rfl)
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  · positivity

-- ============================================================================
-- Section 2: All-`β` Factorial Character-Ratio Decay & Sharp Analytic Envelopes
-- ============================================================================

/-- **All-Irrep Super-Exponential Factorial Decay for `wilsonCharRatio`:**
    For EVERY `0 < β` and EVERY `n : ℕ`,
    `wilsonCharRatio β n ≤ (β / 2) ^ n / ((n + 1).factorial : ℝ)`. -/
theorem wilsonCharRatio_factorial_bound {β : ℝ} (hβ : 0 < β) :
    ∀ n : ℕ, wilsonCharRatio β n ≤ (β / 2) ^ n / ((n + 1).factorial : ℝ)
  | 0 => by
      rw [wilsonCharRatio_zero]
      norm_num
  | n + 1 => by
      have ih := wilsonCharRatio_factorial_bound hβ n
      have hstep := wilsonCharRatio_succ_le hβ n
      have hmul :
          (β / (2 * (n + 2 : ℝ))) * wilsonCharRatio β n ≤
            (β / (2 * (n + 2 : ℝ))) * ((β / 2) ^ n / ((n + 1).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      have hfac : ((n + 2).factorial : ℝ) = (n + 2 : ℝ) * ((n + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hfac_ne : ((n + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
      have hn2_ne : (n + 2 : ℝ) ≠ 0 := by positivity
      calc
        wilsonCharRatio β (n + 1)
          ≤ (β / (2 * (n + 2 : ℝ))) * wilsonCharRatio β n := hstep
        _ ≤ (β / (2 * (n + 2 : ℝ))) * ((β / 2) ^ n / ((n + 1).factorial : ℝ)) := hmul
        _ = (β / 2) ^ (n + 1) / ((n + 2).factorial : ℝ) := by
            rw [hfac, pow_succ]
            field_simp [hfac_ne, hn2_ne]

/-- Exact algebraic decomposition of the factorial majorant for the `n`-th term of
    `su2AllOrderRepSum β`:
    `((n + 2)^2) * ((β / 2)^(n + 1) / (n + 2)!) = (β / 2) * ((β / 2)^n / n!) + (β / 2)^(n + 1) / (n + 1)!`. -/
private lemma su2Rep_factorial_term_eq (x : ℝ) (n : ℕ) :
    ((n + 2 : ℝ) ^ 2) * (x ^ (n + 1) / ((n + 2).factorial : ℝ)) =
      x * (x ^ n / (n.factorial : ℝ)) + x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hfac1 : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfac2 : ((n + 2).factorial : ℝ) = (n + 2 : ℝ) * ((n + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hf1 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  have hn2 : (n + 2 : ℝ) ≠ 0 := by positivity
  rw [hfac2, hfac1]
  rw [pow_succ]
  field_simp [hf0, hn2]
  ring

/-- Exact closed-form `HasSum` of the factorial majorant series for ALL `x : ℝ`:
    `∑' n, (n + 2)^2 * (x^(n + 1) / (n + 2)!) = (x + 1) * exp x - 1`. -/
private lemma hasSum_su2Rep_factorial_majorant (x : ℝ) :
    HasSum (fun n : ℕ => ((n + 2 : ℝ) ^ 2) * (x ^ (n + 1) / ((n + 2).factorial : ℝ)))
      ((x + 1) * Real.exp x - 1) := by
  have hexp : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have h1 : HasSum (fun n : ℕ => x * (x ^ n / (n.factorial : ℝ))) (x * Real.exp x) :=
    hexp.mul_left x
  have h2 : HasSum (fun n : ℕ => x ^ (n + 1) / ((n + 1).factorial : ℝ)) (Real.exp x - 1) := by
    have hshift := (hasSum_nat_add_iff' 1).mpr hexp
    simpa [Finset.sum_range_one] using hshift
  have hadd := h1.add h2
  have hfun :
      (fun n : ℕ => x * (x ^ n / (n.factorial : ℝ)) + x ^ (n + 1) / ((n + 1).factorial : ℝ)) =
        fun n : ℕ => ((n + 2 : ℝ) ^ 2) * (x ^ (n + 1) / ((n + 2).factorial : ℝ)) := by
    funext n
    exact (su2Rep_factorial_term_eq x n).symm
  rw [hfun] at hadd
  have hval : x * Real.exp x + (Real.exp x - 1) = (x + 1) * Real.exp x - 1 := by ring
  rwa [hval] at hadd

/-- Pointwise termwise factorial bound on `su2AllOrderRepSum` for EVERY `0 ≤ β`:
    `((n + 2)^2) * wilsonCharRatio β (n + 1) ≤ ((n + 2)^2) * ((β / 2)^(n + 1) / (n + 2)!)`. -/
private lemma su2AllOrderRepTerm_le_factorial {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    ((n + 2 : ℝ) ^ 2) * wilsonCharRatio β (n + 1) ≤
      ((n + 2 : ℝ) ^ 2) * ((β / 2) ^ (n + 1) / ((n + 2).factorial : ℝ)) := by
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · have h0 : wilsonCharRatio 0 (n + 1) = 0 := by
      unfold wilsonCharRatio wilsonCharCoeff
      have havg : su2WeylAvg (fun θ => Real.exp (0 * Real.cos θ) * su2Char (n + 1) θ) = 0 := by
        simpa using su2WeylAvg_su2Char_eq_zero (n := n + 1) (by omega)
      rw [havg, zero_div]
    rw [h0]
    simp
  · exact mul_le_mul_of_nonneg_left (wilsonCharRatio_factorial_bound hβpos (n + 1)) (by positivity)

/-- **Unconditional All-`β` Summability of `su2AllOrderRepSum β`:**
    For EVERY `0 ≤ β` (no `β < 6` restriction!), the all-order `SU(2)` representation
    generating series `∑' n, (n + 2)^2 * wilsonCharRatio β (n + 1)` is summable. -/
theorem summable_su2AllOrderRepSum_all_beta {β : ℝ} (hβ : 0 ≤ β) :
    Summable (fun n : ℕ => ((n + 2 : ℝ) ^ 2) * wilsonCharRatio β (n + 1)) :=
  Summable.of_nonneg_of_le
    (fun n => mul_nonneg (by positivity) (wilsonCharRatio_nonneg hβ (n + 1)))
    (fun n => su2AllOrderRepTerm_le_factorial hβ n)
    (hasSum_su2Rep_factorial_majorant (β / 2)).summable

/-- Nonnegativity of `su2AllOrderRepSum β` for all `0 ≤ β`. -/
theorem su2AllOrderRepSum_nonneg_of_nonneg {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ su2AllOrderRepSum β :=
  tsum_nonneg fun n => mul_nonneg (by positivity) (wilsonCharRatio_nonneg hβ (n + 1))

/-- **Sharp Exponential Envelope for `su2AllOrderRepSum β` (All `0 ≤ β`):**
    `su2AllOrderRepSum β ≤ (β / 2 + 1) * Real.exp (β / 2) - 1`. -/
theorem su2AllOrderRepSum_le_exp_envelope {β : ℝ} (hβ : 0 ≤ β) :
    su2AllOrderRepSum β ≤ (β / 2 + 1) * Real.exp (β / 2) - 1 := by
  have hmaj := hasSum_su2Rep_factorial_majorant (β / 2)
  have hsum := summable_su2AllOrderRepSum_all_beta hβ
  calc
    su2AllOrderRepSum β
      = ∑' n : ℕ, ((n + 2 : ℝ) ^ 2) * wilsonCharRatio β (n + 1) := rfl
    _ ≤ ∑' n : ℕ, ((n + 2 : ℝ) ^ 2) * ((β / 2) ^ (n + 1) / ((n + 2).factorial : ℝ)) :=
        Summable.tsum_le_tsum (fun n => su2AllOrderRepTerm_le_factorial hβ n) hsum hmaj.summable
    _ = (β / 2 + 1) * Real.exp (β / 2) - 1 := hmaj.tsum_eq

/-- Elementary exponential upper bound `exp x ≤ (1 - x)⁻¹` for `x < 1`. -/
lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) :
    Real.exp x ≤ (1 - x)⁻¹ := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have h := Real.add_one_le_exp (-x)
    linarith
  have hpos : 0 < 1 - x := by linarith
  have hmul : (1 - x) * Real.exp x ≤ 1 := by
    calc
      (1 - x) * Real.exp x
        ≤ Real.exp (-x) * Real.exp x := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
      _ = Real.exp (-x + x) := (Real.exp_add (-x) x).symm
      _ = 1 := by simp
  rw [le_inv_comm₀ (Real.exp_pos x) hpos]
  calc
    1 - x = ((1 - x) * Real.exp x) * (Real.exp x)⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos x).ne', mul_one]
    _ ≤ 1 * (Real.exp x)⁻¹ := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr (Real.exp_pos x).le)
    _ = (Real.exp x)⁻¹ := one_mul _

/-- **Sharp Rational Envelope for `su2AllOrderRepSum β` (`0 ≤ β < 2`):**
    `su2AllOrderRepSum β ≤ β / (1 - β / 2)`. -/
theorem su2AllOrderRepSum_le_rational_envelope {β : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β < 2) :
    su2AllOrderRepSum β ≤ β / (1 - β / 2) := by
  have hexp : Real.exp (β / 2) ≤ (1 - β / 2)⁻¹ := exp_le_inv_one_sub (by linarith)
  have h1m : 0 < 1 - β / 2 := by linarith
  have hmul : (β / 2 + 1) * Real.exp (β / 2) - 1 ≤ (β / 2 + 1) * (1 - β / 2)⁻¹ - 1 := by
    have h := mul_le_mul_of_nonneg_left hexp (by linarith : 0 ≤ β / 2 + 1)
    linarith
  have hsimp : (β / 2 + 1) * (1 - β / 2)⁻¹ - 1 = β / (1 - β / 2) := by
    have h2 : 2 - β ≠ 0 := by linarith
    field_simp [h1m.ne', h2]
    ring
  linarith [su2AllOrderRepSum_le_exp_envelope hβ0, hmul, hsimp]

/-- **Sharp Quadratic-Error Bound (`0 < β < 1`):**
    `su2AllOrderRepSum β < β + β ^ 2`. -/
theorem su2AllOrderRepSum_lt_add_sq {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    su2AllOrderRepSum β < β + β ^ 2 := by
  have hrat := su2AllOrderRepSum_le_rational_envelope hβ0.le (by linarith)
  have h1m : 0 < 1 - β / 2 := by linarith
  have hlt : β / (1 - β / 2) < β + β ^ 2 := by
    rw [div_lt_iff₀ h1m]
    have hdiff : (β + β ^ 2) * (1 - β / 2) - β = β ^ 2 * (1 - β) / 2 := by ring
    have hpos : 0 < β ^ 2 * (1 - β) / 2 := by
      have h1b : 0 < 1 - β := by linarith
      positivity
    linarith
  linarith

/-- **Sharp Linear Envelope on `0 < β ≤ 1 / 100`:**
    `su2AllOrderRepSum β < (21 / 20 : ℝ) * β` (vs. crude `4 * β`). -/
theorem su2AllOrderRepSum_lt_21_div_20 {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 100) :
    su2AllOrderRepSum β < (21 / 20 : ℝ) * β := by
  have hrat := su2AllOrderRepSum_le_rational_envelope hβ0.le (by linarith)
  have h1m : 0 < 1 - β / 2 := by linarith
  have hlt : β / (1 - β / 2) < (21 / 20 : ℝ) * β := by
    rw [div_lt_iff₀ h1m]
    nlinarith
  linarith

-- ============================================================================
-- Section 3: Unconditional Multi-Label All-Representation Cluster Activity Sum
-- ============================================================================

/-- Full non-Abelian character-weighted cluster bound for a finite plaquette cluster
    `S : Finset Plaquette4D` and an assignment of non-trivial `SU(2)` irreps `j : S → ℕ`
    (representing spin `n_p = j p + 1 ≥ 1`, irrep dimension `n_p + 1 = j p + 2`):
    accounts for BOTH the `(n_p + 1)` character-expansion prefactor AND the `≤ (n_p + 1)`
    universal higher-valence Haar contraction bound from Section 1. -/
def clusterWeightBound (β : ℝ) (S : Finset Plaquette4D) (j : S → ℕ) : ℝ :=
  ∏ p : S, (((j p : ℝ) + 2) ^ 2 * wilsonCharRatio β (j p + 1))

/-- Nonnegativity of `clusterWeightBound` for all `0 ≤ β`. -/
theorem clusterWeightBound_nonneg {β : ℝ} (hβ : 0 ≤ β) (S : Finset Plaquette4D) (j : S → ℕ) :
    0 ≤ clusterWeightBound β S j := by
  unfold clusterWeightBound
  exact Finset.prod_nonneg fun p _ =>
    mul_nonneg (by positivity) (wilsonCharRatio_nonneg hβ (j p + 1))

/-- **Direct Link from Higher-Valence `su2Haar` Contractions to `clusterWeightBound`:**
    For any finite cluster `S : Finset Plaquette4D`, any non-trivial irrep assignment
    `j : S → ℕ`, and any staple matrices `staples : S → SU2Mat`, the character-expansion
    activity weighted by the higher-valence `su2Haar` integral of `∏ p : S, χ_{j p + 1}(U * staples p)`
    is bounded in absolute value by `clusterWeightBound β S j`. -/
theorem cluster_haar_activity_le_clusterWeightBound {β : ℝ} (hβ : 0 ≤ β)
    (S : Finset Plaquette4D) (j : S → ℕ) (staples : S → SU2Mat) :
    |(∏ p : S, (((j p : ℝ) + 2) * wilsonCharRatio β (j p + 1))) *
      (∫ U, (∏ p : S, su2MatChar (j p + 1) (U * staples p)) ∂su2Haar)| ≤
      clusterWeightBound β S j := by
  let e' : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hprod_char : ∀ U : SU2Mat,
      (∏ p : S, su2MatChar (j p + 1) (U * staples p)) =
        ∏ r : Fin S.card, su2MatChar (j (e' r) + 1) (U * staples (e' r)) := by
    intro U
    exact (Fintype.prod_equiv e' _ _ (fun _ => rfl)).symm
  have hprod_dim :
      (∏ r : Fin S.card, (((j (e' r) + 1 : ℕ) : ℝ) + 1)) =
        ∏ p : S, ((j p : ℝ) + 2) := by
    rw [Fintype.prod_equiv e' _ (fun p : S => ((j p : ℝ) + 2))]
    intro r
    push_cast
    ring
  have hhaar :
      |∫ U, (∏ p : S, su2MatChar (j p + 1) (U * staples p)) ∂su2Haar| ≤
        ∏ p : S, ((j p : ℝ) + 2) := by
    simp_rw [hprod_char]
    rw [← hprod_dim]
    exact su2_haar_higher_valence_contraction_bound S.card
      (fun r => j (e' r) + 1) (fun r => staples (e' r))
  have hpref_nonneg : 0 ≤ ∏ p : S, (((j p : ℝ) + 2) * wilsonCharRatio β (j p + 1)) :=
    Finset.prod_nonneg fun p _ => mul_nonneg (by positivity) (wilsonCharRatio_nonneg hβ (j p + 1))
  rw [abs_mul, abs_of_nonneg hpref_nonneg]
  calc
    (∏ p : S, (((j p : ℝ) + 2) * wilsonCharRatio β (j p + 1))) *
        |∫ U, (∏ p : S, su2MatChar (j p + 1) (U * staples p)) ∂su2Haar|
      ≤ (∏ p : S, (((j p : ℝ) + 2) * wilsonCharRatio β (j p + 1))) *
          (∏ p : S, ((j p : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hhaar hpref_nonneg
    _ = ∏ p : S, ((((j p : ℝ) + 2) * wilsonCharRatio β (j p + 1)) * ((j p : ℝ) + 2)) :=
        (Finset.prod_mul_distrib).symm
    _ = clusterWeightBound β S j := by
        unfold clusterWeightBound
        refine Finset.prod_congr rfl fun p _ => ?_
        ring

/-- **Exact Finite-Cutoff Factorization over All Multi-Label Irrep Tuples `j : S → Fin K`:**
    `∑ j : S → Fin K, clusterWeightBound β S (fun p => (j p).val)`
    `= (∑ k ∈ Finset.range K, (k + 2)^2 * wilsonCharRatio β (k + 1)) ^ S.card`. -/
theorem sum_clusterWeightBound_fin_eq (β : ℝ) (S : Finset Plaquette4D) (K : ℕ) :
    (∑ j : S → Fin K, clusterWeightBound β S (fun p => (j p).val)) =
      (∑ k ∈ Finset.range K, (((k : ℝ) + 2) ^ 2 * wilsonCharRatio β (k + 1))) ^ S.card := by
  have h := (Fintype.prod_sum
    (fun (_ : S) (k : Fin K) => (((k.val : ℝ) + 2) ^ 2 * wilsonCharRatio β (k.val + 1)))).symm
  unfold clusterWeightBound
  dsimp only
  rw [h, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ => ((k : ℝ) + 2) ^ 2 * wilsonCharRatio β (k + 1)) K

/-- **Unconditional Multi-Label All-Representation Domination (Finite Cutoff `K`):**
    For ALL `K : ℕ`, ALL `0 ≤ β`, and ALL finite plaquette clusters `S : Finset Plaquette4D`:
    `∑ j : S → Fin K, clusterWeightBound β S (fun p => (j p).val) ≤ (su2AllOrderRepSum β) ^ S.card`. -/
theorem sum_clusterWeightBound_fin_le (S : Finset Plaquette4D) (K : ℕ)
    {β : ℝ} (hβ : 0 ≤ β) :
    (∑ j : S → Fin K, clusterWeightBound β S (fun p => (j p).val)) ≤
      (su2AllOrderRepSum β) ^ S.card := by
  rw [sum_clusterWeightBound_fin_eq]
  have hsum := summable_su2AllOrderRepSum_all_beta hβ
  have hpart_le :
      (∑ k ∈ Finset.range K, (((k : ℝ) + 2) ^ 2 * wilsonCharRatio β (k + 1))) ≤
        su2AllOrderRepSum β :=
    hsum.sum_le_tsum (Finset.range K) (fun k _ =>
      mul_nonneg (by positivity) (wilsonCharRatio_nonneg hβ (k + 1)))
  have hpart_nonneg :
      0 ≤ ∑ k ∈ Finset.range K, (((k : ℝ) + 2) ^ 2 * wilsonCharRatio β (k + 1)) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (wilsonCharRatio_nonneg hβ (k + 1))
  exact pow_le_pow_left₀ hpart_nonneg hpart_le S.card

/-- Exact `K → ∞` convergence of the finite-cutoff multi-label cluster activity sum
    to `(su2AllOrderRepSum β) ^ S.card` for ALL `0 ≤ β`. -/
theorem tendsto_sum_clusterWeightBound_fin (S : Finset Plaquette4D)
    {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun K : ℕ => ∑ j : S → Fin K, clusterWeightBound β S (fun p => (j p).val))
      atTop (𝓝 ((su2AllOrderRepSum β) ^ S.card)) := by
  simp_rw [sum_clusterWeightBound_fin_eq]
  exact ((summable_su2AllOrderRepSum_all_beta hβ).hasSum.tendsto_sum_nat).pow S.card

/-- **Unconditional Infinite-Label Summability of `clusterWeightBound β S`:**
    For EVERY `0 ≤ β` and EVERY finite cluster `S : Finset Plaquette4D`,
    `clusterWeightBound β S : (S → ℕ) → ℝ` is summable over all `j : S → ℕ`. -/
theorem summable_clusterWeightBound (S : Finset Plaquette4D) {β : ℝ} (hβ : 0 ≤ β) :
    Summable (clusterWeightBound β S) := by
  refine summable_of_sum_le (fun j => clusterWeightBound_nonneg hβ S j) (c := (su2AllOrderRepSum β) ^ S.card) ?_
  intro F
  let K : ℕ := F.sup (fun j : S → ℕ => Finset.univ.sup (fun p : S => j p)) + 1
  have hlt : ∀ j ∈ F, ∀ p : S, j p < K := by
    intro j hj p
    have h1 : j p ≤ Finset.univ.sup (fun q : S => j q) :=
      Finset.le_sup (f := fun q : S => j q) (Finset.mem_univ p)
    have h2 : Finset.univ.sup (fun q : S => j q) ≤
        F.sup (fun j' : S → ℕ => Finset.univ.sup (fun q : S => j' q)) :=
      Finset.le_sup (f := fun j' : S → ℕ => Finset.univ.sup (fun q : S => j' q)) hj
    omega
  let embed : (S → Fin K) → (S → ℕ) := fun j p => (j p).val
  have hembed_inj : Function.Injective embed := by
    intro j₁ j₂ h
    funext p
    exact Fin.ext (congrFun h p)
  have hFsub : F ⊆ Finset.univ.image embed := by
    intro j hj
    rw [Finset.mem_image]
    refine ⟨fun p => ⟨j p, hlt j hj p⟩, Finset.mem_univ _, ?_⟩
    funext p
    rfl
  calc
    ∑ j ∈ F, clusterWeightBound β S j
      ≤ ∑ j ∈ Finset.univ.image embed, clusterWeightBound β S j :=
        Finset.sum_le_sum_of_subset_of_nonneg hFsub (fun j _ _ => clusterWeightBound_nonneg hβ S j)
    _ = ∑ j : S → Fin K, clusterWeightBound β S (fun p => (j p).val) :=
        Finset.sum_image (fun _ _ _ _ h => hembed_inj h)
    _ ≤ (su2AllOrderRepSum β) ^ S.card := sum_clusterWeightBound_fin_le S K hβ

/-- **Exact Unconditional Multi-Label All-Representation Identity (`K → ∞`):**
    For EVERY `0 ≤ β` and EVERY finite plaquette cluster `S : Finset Plaquette4D`:
    `∑' j : S → ℕ, clusterWeightBound β S j = (su2AllOrderRepSum β) ^ S.card`. -/
theorem tsum_clusterWeightBound_eq (S : Finset Plaquette4D) {β : ℝ} (hβ : 0 ≤ β) :
    (∑' j : S → ℕ, clusterWeightBound β S j) = (su2AllOrderRepSum β) ^ S.card := by
  have hsum := summable_clusterWeightBound S hβ
  apply le_antisymm
  · refine hsum.tsum_le_of_sum_le ?_
    intro F
    let K : ℕ := F.sup (fun j : S → ℕ => Finset.univ.sup (fun p : S => j p)) + 1
    have hlt : ∀ j ∈ F, ∀ p : S, j p < K := by
      intro j hj p
      have h1 : j p ≤ Finset.univ.sup (fun q : S => j q) :=
        Finset.le_sup (f := fun q : S => j q) (Finset.mem_univ p)
      have h2 : Finset.univ.sup (fun q : S => j q) ≤
          F.sup (fun j' : S → ℕ => Finset.univ.sup (fun q : S => j' q)) :=
        Finset.le_sup (f := fun j' : S → ℕ => Finset.univ.sup (fun q : S => j' q)) hj
      omega
    let embed : (S → Fin K) → (S → ℕ) := fun j p => (j p).val
    have hembed_inj : Function.Injective embed := by
      intro j₁ j₂ h
      funext p
      exact Fin.ext (congrFun h p)
    have hFsub : F ⊆ Finset.univ.image embed := by
      intro j hj
      rw [Finset.mem_image]
      refine ⟨fun p => ⟨j p, hlt j hj p⟩, Finset.mem_univ _, ?_⟩
      funext p
      rfl
    calc
      ∑ j ∈ F, clusterWeightBound β S j
        ≤ ∑ j ∈ Finset.univ.image embed, clusterWeightBound β S j :=
          Finset.sum_le_sum_of_subset_of_nonneg hFsub (fun j _ _ => clusterWeightBound_nonneg hβ S j)
      _ = ∑ j : S → Fin K, clusterWeightBound β S (fun p => (j p).val) :=
          Finset.sum_image (fun _ _ _ _ h => hembed_inj h)
      _ ≤ (su2AllOrderRepSum β) ^ S.card := sum_clusterWeightBound_fin_le S K hβ
  · have hbound : ∀ K : ℕ,
        (∑ j : S → Fin K, clusterWeightBound β S (fun p => (j p).val)) ≤
          ∑' j : S → ℕ, clusterWeightBound β S j := by
      intro K
      let embed : (S → Fin K) → (S → ℕ) := fun j p => (j p).val
      have hembed_inj : Function.Injective embed := by
        intro j₁ j₂ h
        funext p
        exact Fin.ext (congrFun h p)
      rw [← Finset.sum_image (f := clusterWeightBound β S) (s := Finset.univ)
        (g := embed) (fun _ _ _ _ h => hembed_inj h)]
      exact hsum.sum_le_tsum (Finset.univ.image embed)
        (fun j _ => clusterWeightBound_nonneg hβ S j)
    exact le_of_tendsto_of_tendsto' (tendsto_sum_clusterWeightBound_fin S hβ)
      tendsto_const_nhds hbound

-- ============================================================================
-- Section 4: Sharp Unconditional All-Irrep, Higher-Valence-Valid 4D `SU(2)`
--            Kotecký–Preiss Convergence (`0 < β ≤ 1 / 96`), Tail Decay of Cluster-Weight
--            Bounds & Positivity of `uncondStringTension4D` (no `⟨W(C)⟩` appears)
-- ============================================================================

/-- Elementary exponential upper bound `exp (1 / 15) ≤ 15 / 14`. -/
lemma exp_one_div_fifteen_le : Real.exp (1 / 15 : ℝ) ≤ 15 / 14 := by
  have h := exp_le_inv_one_sub (x := (1 / 15 : ℝ)) (by norm_num)
  norm_num at h
  exact h

/-- **Sharp `μ = 80` Contraction Bounds on `0 < β ≤ 1 / 96`:**
    With ZERO external hypotheses:
      1. `80 * su2AllOrderRepSum β ≤ 160 / 191 < 1`,
      2. `80 * (su2AllOrderRepSum β * exp (1 / 15)) ≤ 9 / 10 < 1`. -/
theorem su2_4d_mu80_sharp_contraction {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 96) :
    80 * su2AllOrderRepSum β ≤ 160 / 191 ∧
    80 * (su2AllOrderRepSum β * Real.exp (1 / 15 : ℝ)) ≤ 9 / 10 := by
  have hrat : su2AllOrderRepSum β ≤ β / (1 - β / 2) :=
    su2AllOrderRepSum_le_rational_envelope hβ0.le (by linarith)
  have hden_pos : (0 : ℝ) < 1 - β / 2 := by linarith
  have h1m : (191 / 192 : ℝ) ≤ 1 - β / 2 := by linarith
  have hW_le : su2AllOrderRepSum β ≤ 2 / 191 := by
    have hfrac : β / (1 - β / 2) ≤ (1 / 96 : ℝ) / (191 / 192 : ℝ) := by
      calc
        β / (1 - β / 2)
          ≤ (1 / 96 : ℝ) / (1 - β / 2) := div_le_div_of_nonneg_right hβ hden_pos.le
        _ ≤ (1 / 96 : ℝ) / (191 / 192 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h1m
    have hnum : (1 / 96 : ℝ) / (191 / 192 : ℝ) = 2 / 191 := by norm_num
    linarith
  have hplain : 80 * su2AllOrderRepSum β ≤ 160 / 191 := by linarith
  have hweighted : 80 * (su2AllOrderRepSum β * Real.exp (1 / 15 : ℝ)) ≤ 9 / 10 := by
    have hW0 : 0 ≤ su2AllOrderRepSum β := su2AllOrderRepSum_nonneg hβ0
    have hprod : su2AllOrderRepSum β * Real.exp (1 / 15 : ℝ) ≤ (2 / 191 : ℝ) * (15 / 14 : ℝ) :=
      mul_le_mul hW_le exp_one_div_fifteen_le (Real.exp_pos _).le (by positivity)
    have hnum : 80 * ((2 / 191 : ℝ) * (15 / 14 : ℝ)) ≤ 9 / 10 := by norm_num
    linarith
  exact ⟨hplain, hweighted⟩

/-- Exact area-shell multi-label identity: summing the infinite-label `clusterWeightBound`
    over all rooted 4D closed surfaces of area `A ≥ 1` equals
    `|(rootedClosedSurfaces4D p₀ A)| * (su2AllOrderRepSum β) ^ A`. -/
theorem sum_closed_surfaces_all_irrep_eq (p₀ : Plaquette4D) {A : ℕ} (hA : 1 ≤ A)
    {β : ℝ} (hβ : 0 ≤ β) :
    (∑ S ∈ rootedClosedSurfaces4D p₀ A, ∑' j : S → ℕ, clusterWeightBound β S j) =
      ((rootedClosedSurfaces4D p₀ A).card : ℝ) * (su2AllOrderRepSum β) ^ A := by
  have hcongr :
      (∑ S ∈ rootedClosedSurfaces4D p₀ A, ∑' j : S → ℕ, clusterWeightBound β S j) =
        ∑ S ∈ rootedClosedSurfaces4D p₀ A, (su2AllOrderRepSum β) ^ A := by
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [tsum_clusterWeightBound_eq S hβ]
    have hcard : S.card = A := ((mem_rootedClosedSurfaces4D_iff p₀ hA S).mp hS).1.2.1
    rw [hcard]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]

/-- General geometric tail bound for `rootedClosedSurfaces4D` starting at any area `d ≥ 6`
    whenever `0 ≤ w` and `80 * w ≤ 9 / 10`:
    `∑' k, |rootedClosedSurfaces4D p₀ (d + k)| * w ^ (d + k) ≤ 1 / 15`. -/
private lemma closed_surface_tail_le_one_div_fifteen (p₀ : Plaquette4D)
    {d : ℕ} (hd : 6 ≤ d) {w : ℝ} (hw0 : 0 ≤ w) (hw : 80 * w ≤ 9 / 10) :
    Summable (fun k : ℕ => ((rootedClosedSurfaces4D p₀ (d + k)).card : ℝ) * w ^ (d + k)) ∧
    (∑' k : ℕ, ((rootedClosedSurfaces4D p₀ (d + k)).card : ℝ) * w ^ (d + k)) ≤ 1 / 15 := by
  have hterm : ∀ k : ℕ,
      ((rootedClosedSurfaces4D p₀ (d + k)).card : ℝ) * w ^ (d + k) ≤
        ((1 / 80 : ℝ) * (9 / 10 : ℝ) ^ 6) * (9 / 10 : ℝ) ^ k := by
    intro k
    have hcard := rootedClosedSurfaces4D_card_real_le p₀ (A := d + k) (by omega)
    have hpow : (80 : ℝ) ^ (d + k) * w ^ (d + k) = (80 * w) ^ (d + k) :=
      (mul_pow 80 w (d + k)).symm
    have hq_le : (80 * w) ^ (d + k) ≤ (9 / 10 : ℝ) ^ (d + k) :=
      pow_le_pow_left₀ (by positivity) hw (d + k)
    have hqd : (9 / 10 : ℝ) ^ d ≤ (9 / 10 : ℝ) ^ 6 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
    calc
      ((rootedClosedSurfaces4D p₀ (d + k)).card : ℝ) * w ^ (d + k)
        ≤ ((1 / 80 : ℝ) * (80 : ℝ) ^ (d + k)) * w ^ (d + k) :=
            mul_le_mul_of_nonneg_right hcard (pow_nonneg hw0 _)
      _ = (1 / 80 : ℝ) * ((80 : ℝ) ^ (d + k) * w ^ (d + k)) := by ring
      _ = (1 / 80 : ℝ) * (80 * w) ^ (d + k) := by rw [hpow]
      _ ≤ (1 / 80 : ℝ) * (9 / 10 : ℝ) ^ (d + k) :=
            mul_le_mul_of_nonneg_left hq_le (by positivity)
      _ = ((1 / 80 : ℝ) * (9 / 10 : ℝ) ^ d) * (9 / 10 : ℝ) ^ k := by
            rw [pow_add]; ring
      _ ≤ ((1 / 80 : ℝ) * (9 / 10 : ℝ) ^ 6) * (9 / 10 : ℝ) ^ k := by
            gcongr
  have hg : HasSum (fun k : ℕ => (9 / 10 : ℝ) ^ k) ((1 - (9 / 10 : ℝ))⁻¹) :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hmaj :
      HasSum (fun k : ℕ => ((1 / 80 : ℝ) * (9 / 10 : ℝ) ^ 6) * (9 / 10 : ℝ) ^ k)
        (((1 / 80 : ℝ) * (9 / 10 : ℝ) ^ 6) * (1 - (9 / 10 : ℝ))⁻¹) :=
    hg.mul_left _
  have hsum :
      Summable (fun k : ℕ => ((rootedClosedSurfaces4D p₀ (d + k)).card : ℝ) * w ^ (d + k)) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hterm hmaj.summable
  refine ⟨hsum, ?_⟩
  calc
    ∑' k : ℕ, ((rootedClosedSurfaces4D p₀ (d + k)).card : ℝ) * w ^ (d + k)
      ≤ ∑' k : ℕ, ((1 / 80 : ℝ) * (9 / 10 : ℝ) ^ 6) * (9 / 10 : ℝ) ^ k :=
        Summable.tsum_le_tsum hterm hsum hmaj.summable
    _ = ((1 / 80 : ℝ) * (9 / 10 : ℝ) ^ 6) * (1 - (9 / 10 : ℝ))⁻¹ := hmaj.tsum_eq
    _ ≤ 1 / 15 := by norm_num

/-- The number `σ_4D(β) = -log (80 * su2AllOrderRepSum β)`. Name is historical: it is a
    defined function of the all-irrep activity sum, not computed from any Wilson-loop
    expectation. -/
def uncondStringTension4D (β : ℝ) : ℝ :=
  -Real.log (80 * su2AllOrderRepSum β)

/-- Strict positivity of `su2AllOrderRepSum β` for all `0 < β`:
    its `n = 0` term is `4 * wilsonCharRatio β 1 > 0`. -/
lemma su2AllOrderRepSum_pos {β : ℝ} (hβ0 : 0 < β) :
    0 < su2AllOrderRepSum β := by
  have hsum := summable_su2AllOrderRepSum_all_beta hβ0.le
  have hterm0_le :
      ((0 + 2 : ℝ) ^ 2) * wilsonCharRatio β 1 ≤ su2AllOrderRepSum β := by
    simpa [su2AllOrderRepSum] using
      hsum.le_tsum 0 (fun n _ => mul_nonneg (by positivity) (wilsonCharRatio_nonneg hβ0.le (n + 1)))
  -- Show wilsonCharRatio β 1 > 0 directly from wilsonCharCoeff β 1 > 0
  have hb2_pos : 0 < wilsonCharCoeff β 1 := by
    unfold wilsonCharCoeff
    have hrefl :
        su2WeylAvg (fun θ => Real.exp (β * Real.cos θ) * su2Char 1 θ) =
          su2WeylAvg (fun θ => -(Real.exp (-(β * Real.cos θ)) * su2Char 1 θ)) := by
      have h1 := su2WeylAvg_pi_sub (fun θ => Real.exp (β * Real.cos θ) * su2Char 1 θ)
      rw [← h1]
      congr 1
      funext θ
      simp [su2Char, Real.cos_pi_sub]
    have hcont1 : Continuous (fun θ => (Real.exp (β * Real.cos θ) * su2Char 1 θ) * (Real.sin θ) ^ 2) :=
      ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
        (continuous_su2Char 1)).mul (Real.continuous_sin.pow 2)
    have hcont2 : Continuous (fun θ => (-(Real.exp (-(β * Real.cos θ)) * su2Char 1 θ)) * (Real.sin θ) ^ 2) :=
      (((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos).neg).mul
        (continuous_su2Char 1)).neg).mul (Real.continuous_sin.pow 2)
    have havg :
        su2WeylAvg (fun θ => Real.exp (β * Real.cos θ) * su2Char 1 θ) =
          su2WeylAvg (fun θ => (Real.exp (β * Real.cos θ) - Real.exp (-(β * Real.cos θ))) * Real.cos θ) := by
      have hsum2 :
          su2WeylAvg (fun θ => Real.exp (β * Real.cos θ) * su2Char 1 θ) +
            su2WeylAvg (fun θ => -(Real.exp (-(β * Real.cos θ)) * su2Char 1 θ)) =
          su2WeylAvg (fun θ =>
            Real.exp (β * Real.cos θ) * su2Char 1 θ + -(Real.exp (-(β * Real.cos θ)) * su2Char 1 θ)) :=
        (su2WeylAvg_add (hcont1.intervalIntegrable 0 Real.pi)
          (hcont2.intervalIntegrable 0 Real.pi)).symm
      rw [← hrefl] at hsum2
      have hrew :
          (fun θ => Real.exp (β * Real.cos θ) * su2Char 1 θ + -(Real.exp (-(β * Real.cos θ)) * su2Char 1 θ)) =
            fun θ => (2 : ℝ) * ((Real.exp (β * Real.cos θ) - Real.exp (-(β * Real.cos θ))) * Real.cos θ) := by
        funext θ; simp [su2Char]; ring
      rw [hrew, su2WeylAvg_const_mul] at hsum2
      linarith
    rw [havg]
    apply su2WeylAvg_pos_of_continuous
    · exact ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).sub
        (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos).neg)).mul
        Real.continuous_cos
    · intro θ _
      by_cases hcos : 0 ≤ Real.cos θ
      · have h1 : -(β * Real.cos θ) ≤ β * Real.cos θ := by nlinarith
        exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h1)) hcos
      · have hcos_lt : Real.cos θ < 0 := lt_of_not_ge hcos
        have h1 : β * Real.cos θ ≤ -(β * Real.cos θ) := by nlinarith
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h1)) hcos_lt.le
    · refine ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
      have hcos_pos : 0 < Real.cos (Real.pi / 4) := by
        rw [Real.cos_pi_div_four]
        positivity
      have h1 : -(β * Real.cos (Real.pi / 4)) < β * Real.cos (Real.pi / 4) := by nlinarith
      exact mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr h1)) hcos_pos
  have hu1_pos : 0 < wilsonCharRatio β 1 := by
    unfold wilsonCharRatio
    exact div_pos hb2_pos (mul_pos (by norm_num) (wilsonCharCoeff_zero_pos β))
  nlinarith

/-- **Positivity of `uncondStringTension4D` (`0 < β ≤ 1 / 96`):**
    `0 < Real.log (191 / 160) ≤ uncondStringTension4D β`, and for every area `A ≥ 1`,
    the sum of all-irrep cluster-weight bounds over closed surfaces of area `A` satisfies
    `∑ S ∈ rootedClosedSurfaces4D p₀ A, ∑' j : S → ℕ, clusterWeightBound β S j ≤ (1 / 80) * exp (-σ_4D(β) * A)`.
    Name is historical: this theorem does not involve a Wilson-loop expectation; it bounds a
    sum of cluster-weight majorants (`card * (su2AllOrderRepSum β) ^ A`), not `⟨W(C)⟩`. -/
theorem su2_4d_unconditional_string_tension_pos (p₀ : Plaquette4D)
    {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 96) :
    0 < Real.log (191 / 160 : ℝ) ∧
    Real.log (191 / 160 : ℝ) ≤ uncondStringTension4D β ∧
    ∀ A : ℕ, 1 ≤ A →
      (∑ S ∈ rootedClosedSurfaces4D p₀ A, ∑' j : S → ℕ, clusterWeightBound β S j) ≤
        (1 / 80 : ℝ) * Real.exp (-uncondStringTension4D β * (A : ℝ)) := by
  obtain ⟨hplain, _⟩ := su2_4d_mu80_sharp_contraction hβ0 hβ
  have hW_pos : 0 < su2AllOrderRepSum β := su2AllOrderRepSum_pos hβ0
  have h80W_pos : 0 < 80 * su2AllOrderRepSum β := by positivity
  have hlog_pos : 0 < Real.log (191 / 160 : ℝ) := Real.log_pos (by norm_num)
  have hlog_le : Real.log (191 / 160 : ℝ) ≤ uncondStringTension4D β := by
    unfold uncondStringTension4D
    have hinv : Real.log (80 * su2AllOrderRepSum β) ≤ Real.log (160 / 191 : ℝ) :=
      Real.log_le_log h80W_pos hplain
    have hrec : Real.log (191 / 160 : ℝ) = -Real.log (160 / 191 : ℝ) := by
      rw [← Real.log_inv]
      norm_num
    linarith
  refine ⟨hlog_pos, hlog_le, fun A hA => ?_⟩
  rw [sum_closed_surfaces_all_irrep_eq p₀ hA hβ0.le]
  have hexp_eq : Real.exp (-uncondStringTension4D β * (A : ℝ)) = (80 * su2AllOrderRepSum β) ^ A := by
    unfold uncondStringTension4D
    rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log h80W_pos]
  rw [hexp_eq, mul_pow]
  have hcard := rootedClosedSurfaces4D_card_real_le p₀ hA
  calc
    ((rootedClosedSurfaces4D p₀ A).card : ℝ) * (su2AllOrderRepSum β) ^ A
      ≤ ((1 / 80 : ℝ) * (80 : ℝ) ^ A) * (su2AllOrderRepSum β) ^ A :=
        mul_le_mul_of_nonneg_right hcard (pow_nonneg hW_pos.le A)
    _ = (1 / 80 : ℝ) * ((80 : ℝ) ^ A * (su2AllOrderRepSum β) ^ A) := by ring

/-- **Volume-uniform exponential tail bound on cluster-weight bounds (`0 < β ≤ 1 / 96`):**
    For every root plaquette `p₀ : Plaquette4D`, coupling `0 < β ≤ 1 / 96`, and area
    `d ≥ 6`, the sum of all-representation cluster-weight bounds over closed surfaces of
    area `≥ d` is at most `(1 / 15) * exp (-(1 / 15) * d)`. This bounds a series of weight
    majorants, not a correlation function of the Wilson measure. -/
theorem su2_4d_unconditional_all_irrep_exp_decay (p₀ : Plaquette4D)
    {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 96) {d : ℕ} (hd : 6 ≤ d) :
    Summable (fun k : ℕ =>
      ∑ S ∈ rootedClosedSurfaces4D p₀ (d + k), ∑' j : S → ℕ, clusterWeightBound β S j) ∧
    (∑' k : ℕ,
      ∑ S ∈ rootedClosedSurfaces4D p₀ (d + k), ∑' j : S → ℕ, clusterWeightBound β S j) ≤
      (1 / 15 : ℝ) * Real.exp (-(1 / 15 : ℝ) * (d : ℝ)) := by
  obtain ⟨_, hweighted⟩ := su2_4d_mu80_sharp_contraction hβ0 hβ
  have hW0 : 0 ≤ su2AllOrderRepSum β := su2AllOrderRepSum_nonneg hβ0
  have htail := closed_surface_tail_le_one_div_fifteen p₀ hd
    (mul_nonneg hW0 (Real.exp_pos _).le) hweighted
  have hrew :
      (fun k : ℕ =>
        ∑ S ∈ rootedClosedSurfaces4D p₀ (d + k), ∑' j : S → ℕ, clusterWeightBound β S j) =
      fun k : ℕ =>
        ((rootedClosedSurfaces4D p₀ (d + k)).card : ℝ) * (su2AllOrderRepSum β) ^ (d + k) := by
    funext k
    exact sum_closed_surfaces_all_irrep_eq p₀ (by omega) hβ0.le
  rw [hrew]
  have hpt : ∀ k : ℕ,
      ((rootedClosedSurfaces4D p₀ (d + k)).card : ℝ) * (su2AllOrderRepSum β) ^ (d + k) ≤
        Real.exp (-(1 / 15 : ℝ) * (d : ℝ)) *
          (((rootedClosedSurfaces4D p₀ (d + k)).card : ℝ) *
            (su2AllOrderRepSum β * Real.exp (1 / 15 : ℝ)) ^ (d + k)) := by
    intro k
    have hexp_ge : Real.exp ((1 / 15 : ℝ) * (d : ℝ)) ≤ Real.exp ((1 / 15 : ℝ) * ((d + k : ℕ) : ℝ)) := by
      apply Real.exp_le_exp.mpr
      push_cast
      linarith
    have hpow_exp : (Real.exp (1 / 15 : ℝ)) ^ (d + k) = Real.exp ((1 / 15 : ℝ) * ((d + k : ℕ) : ℝ)) := by
      rw [← Real.exp_nat_mul, mul_comm]
    have hcancel :
        Real.exp (-(1 / 15 : ℝ) * (d : ℝ)) * Real.exp ((1 / 15 : ℝ) * (d : ℝ)) = 1 := by
      rw [← Real.exp_add]
      simp
    have h1 : 1 ≤ Real.exp (-(1 / 15 : ℝ) * (d : ℝ)) * (Real.exp (1 / 15 : ℝ)) ^ (d + k) := by
      rw [hpow_exp]
      calc
        (1 : ℝ) = Real.exp (-(1 / 15 : ℝ) * (d : ℝ)) * Real.exp ((1 / 15 : ℝ) * (d : ℝ)) :=
          hcancel.symm
        _ ≤ Real.exp (-(1 / 15 : ℝ) * (d : ℝ)) * Real.exp ((1 / 15 : ℝ) * ((d + k : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos _).le
    have hbase : 0 ≤ ((rootedClosedSurfaces4D p₀ (d + k)).card : ℝ) * (su2AllOrderRepSum β) ^ (d + k) := by
      positivity
    calc
      ((rootedClosedSurfaces4D p₀ (d + k)).card : ℝ) * (su2AllOrderRepSum β) ^ (d + k)
        = (((rootedClosedSurfaces4D p₀ (d + k)).card : ℝ) * (su2AllOrderRepSum β) ^ (d + k)) * 1 :=
          (mul_one _).symm
      _ ≤ (((rootedClosedSurfaces4D p₀ (d + k)).card : ℝ) * (su2AllOrderRepSum β) ^ (d + k)) *
            (Real.exp (-(1 / 15 : ℝ) * (d : ℝ)) * (Real.exp (1 / 15 : ℝ)) ^ (d + k)) :=
          mul_le_mul_of_nonneg_left h1 hbase
      _ = Real.exp (-(1 / 15 : ℝ) * (d : ℝ)) *
            (((rootedClosedSurfaces4D p₀ (d + k)).card : ℝ) *
              (su2AllOrderRepSum β * Real.exp (1 / 15 : ℝ)) ^ (d + k)) := by
          rw [mul_pow]; ring
  have hsum_maj := htail.1.mul_left (Real.exp (-(1 / 15 : ℝ) * (d : ℝ)))
  have hsum :
      Summable (fun k : ℕ =>
        ((rootedClosedSurfaces4D p₀ (d + k)).card : ℝ) * (su2AllOrderRepSum β) ^ (d + k)) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hpt hsum_maj
  refine ⟨hsum, ?_⟩
  calc
    ∑' k : ℕ, ((rootedClosedSurfaces4D p₀ (d + k)).card : ℝ) * (su2AllOrderRepSum β) ^ (d + k)
      ≤ ∑' k : ℕ, Real.exp (-(1 / 15 : ℝ) * (d : ℝ)) *
          (((rootedClosedSurfaces4D p₀ (d + k)).card : ℝ) *
            (su2AllOrderRepSum β * Real.exp (1 / 15 : ℝ)) ^ (d + k)) :=
        Summable.tsum_le_tsum hpt hsum hsum_maj
    _ = Real.exp (-(1 / 15 : ℝ) * (d : ℝ)) *
          ∑' k : ℕ, ((rootedClosedSurfaces4D p₀ (d + k)).card : ℝ) *
            (su2AllOrderRepSum β * Real.exp (1 / 15 : ℝ)) ^ (d + k) :=
        tsum_mul_left
    _ ≤ Real.exp (-(1 / 15 : ℝ) * (d : ℝ)) * (1 / 15 : ℝ) :=
        mul_le_mul_of_nonneg_left htail.2 (Real.exp_pos _).le
    _ = (1 / 15 : ℝ) * Real.exp (-(1 / 15 : ℝ) * (d : ℝ)) := by ring

/-- **All-irrep, higher-valence 4D `SU(2)` Kotecký–Preiss convergence of cluster-weight
    bounds (`0 < β ≤ 1 / 96`):**
    With **ZERO** `μ = 27 / 7` assumption and **ZERO** fundamental-only assumption,
    for EVERY root plaquette `p₀ : Plaquette4D` and EVERY coupling `0 < β ≤ 1 / 96`:
      1. `80 * su2AllOrderRepSum β ≤ 160 / 191 < 1` and
         `80 * (su2AllOrderRepSum β * exp (1 / 15)) ≤ 9 / 10 < 1`,
      2. The full multi-label all-representation 4D closed-surface KP series
         `∑' k, (∑ S ∈ rootedClosedSurfaces4D p₀ (6 + k), ∑' j : S → ℕ, clusterWeightBound β S j) * exp ((1 / 15) * (6 + k))`
         converges unconditionally and satisfies the Kotecký–Preiss bound `≤ 1 / 15`,
      3. For every `d ≥ 6`, the tail of cluster-weight bounds from area `d` is at most
         `(1 / 15) * exp (-(1 / 15) * d)` (a series bound, not a correlator bound),
      4. The defined number `uncondStringTension4D β` satisfies
         `0 < Real.log (191 / 160) ≤ uncondStringTension4D β` (not a Wilson-loop string
         tension; see the module scope note). -/
theorem su2_4d_unconditional_all_irrep_kp_convergence
    (p₀ : Plaquette4D) {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 96) :
    80 * su2AllOrderRepSum β ≤ 160 / 191 ∧
    80 * (su2AllOrderRepSum β * Real.exp (1 / 15 : ℝ)) ≤ 9 / 10 ∧
    Summable (fun k : ℕ =>
      (∑ S ∈ rootedClosedSurfaces4D p₀ (6 + k), ∑' j : S → ℕ, clusterWeightBound β S j) *
        Real.exp ((1 / 15 : ℝ) * ((6 + k : ℕ) : ℝ))) ∧
    (∑' k : ℕ,
      (∑ S ∈ rootedClosedSurfaces4D p₀ (6 + k), ∑' j : S → ℕ, clusterWeightBound β S j) *
        Real.exp ((1 / 15 : ℝ) * ((6 + k : ℕ) : ℝ))) ≤ 1 / 15 ∧
    (∀ d : ℕ, 6 ≤ d →
      (∑' k : ℕ,
        ∑ S ∈ rootedClosedSurfaces4D p₀ (d + k), ∑' j : S → ℕ, clusterWeightBound β S j) ≤
        (1 / 15 : ℝ) * Real.exp (-(1 / 15 : ℝ) * (d : ℝ))) ∧
    Real.log (191 / 160 : ℝ) ≤ uncondStringTension4D β := by
  obtain ⟨hplain, hweighted⟩ := su2_4d_mu80_sharp_contraction hβ0 hβ
  have hW0 : 0 ≤ su2AllOrderRepSum β := su2AllOrderRepSum_nonneg hβ0
  have htail := closed_surface_tail_le_one_div_fifteen p₀ (d := 6) le_rfl
    (mul_nonneg hW0 (Real.exp_pos _).le) hweighted
  have hrew :
      (fun k : ℕ =>
        (∑ S ∈ rootedClosedSurfaces4D p₀ (6 + k), ∑' j : S → ℕ, clusterWeightBound β S j) *
          Real.exp ((1 / 15 : ℝ) * ((6 + k : ℕ) : ℝ))) =
      fun k : ℕ =>
        ((rootedClosedSurfaces4D p₀ (6 + k)).card : ℝ) *
          (su2AllOrderRepSum β * Real.exp (1 / 15 : ℝ)) ^ (6 + k) := by
    funext k
    rw [sum_closed_surfaces_all_irrep_eq p₀ (by omega) hβ0.le, mul_pow, ← Real.exp_nat_mul]
    have hmul : ((6 + k : ℕ) : ℝ) * (1 / 15 : ℝ) = (1 / 15 : ℝ) * ((6 + k : ℕ) : ℝ) := by ring
    rw [hmul]
    ring
  rw [hrew]
  have hstr := su2_4d_unconditional_string_tension_pos p₀ hβ0 hβ
  exact ⟨hplain, hweighted, htail.1, htail.2,
    fun d hd => (su2_4d_unconditional_all_irrep_exp_decay p₀ hβ0 hβ hd).2,
    hstr.2.1⟩

end

end MathIR.YM.SU2NonAbelianHigherValencePolymer

-- Axiom audit for all headline theorems (standard Lean axioms only):
#print axioms MathIR.YM.SU2NonAbelianHigherValencePolymer.su2_haar_higher_valence_contraction_bound
#print axioms MathIR.YM.SU2NonAbelianHigherValencePolymer.su2_two_valence_schur_orthogonality
#print axioms MathIR.YM.SU2NonAbelianHigherValencePolymer.su2_two_valence_strict_saving
#print axioms MathIR.YM.SU2NonAbelianHigherValencePolymer.wilsonCharRatio_factorial_bound
#print axioms MathIR.YM.SU2NonAbelianHigherValencePolymer.summable_su2AllOrderRepSum_all_beta
#print axioms MathIR.YM.SU2NonAbelianHigherValencePolymer.su2AllOrderRepSum_le_exp_envelope
#print axioms MathIR.YM.SU2NonAbelianHigherValencePolymer.su2AllOrderRepSum_le_rational_envelope
#print axioms MathIR.YM.SU2NonAbelianHigherValencePolymer.su2AllOrderRepSum_lt_add_sq
#print axioms MathIR.YM.SU2NonAbelianHigherValencePolymer.su2AllOrderRepSum_lt_21_div_20
#print axioms MathIR.YM.SU2NonAbelianHigherValencePolymer.cluster_haar_activity_le_clusterWeightBound
#print axioms MathIR.YM.SU2NonAbelianHigherValencePolymer.sum_clusterWeightBound_fin_eq
#print axioms MathIR.YM.SU2NonAbelianHigherValencePolymer.sum_clusterWeightBound_fin_le
#print axioms MathIR.YM.SU2NonAbelianHigherValencePolymer.tsum_clusterWeightBound_eq
#print axioms MathIR.YM.SU2NonAbelianHigherValencePolymer.su2_4d_unconditional_string_tension_pos
#print axioms MathIR.YM.SU2NonAbelianHigherValencePolymer.su2_4d_unconditional_all_irrep_exp_decay
#print axioms MathIR.YM.SU2NonAbelianHigherValencePolymer.su2_4d_unconditional_all_irrep_kp_convergence
