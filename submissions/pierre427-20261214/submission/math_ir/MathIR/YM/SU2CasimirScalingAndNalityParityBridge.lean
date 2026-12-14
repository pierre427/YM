/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MathIR.YM.SU2CreutzRatioAreaVsPerimeterConfinementBridge
import MathIR.YM.SU2VsU1StringTensionSeparationBridge

/-!
# Wave 21 Bridge (Wall 2): Exact `SU(2)` Quadratic Casimir Scaling (`8/3`), `ℤ₂` Center N-ality Parity & Creutz-Ratio Scaling

100% unconditional, zero-`sorry`, zero-abstract-hypothesis formalization of `SU(2)` representation
Casimir scaling, `ℤ₂` center N-ality parity selection rules, and Creutz-ratio scaling:

### Main Results
1. **Section 1 — Exact `SU(2)` Quadratic Casimir `C₂(j) = j(j+1)` & `8/3` Adjoint-to-Fundamental Ratio:**
   - `su2Casimir (twoJ : ℕ) := (twoJ : ℝ) * ((twoJ : ℝ) + 2) / 4` (spin `j = twoJ / 2`).
   - Exact values: `su2Casimir 0 = 0`, `su2Casimir 1 = 3 / 4` (fundamental `j = 1/2`),
     `su2Casimir 2 = 2` (adjoint `j = 1`), `StrictMono su2Casimir`, `0 < su2Casimir twoJ` (`twoJ ≥ 1`).
   - `su2CasimirRatio twoJ := su2Casimir twoJ / su2Casimir 1` with exact closed form
     `su2CasimirRatio twoJ = (twoJ : ℝ) * ((twoJ : ℝ) + 2) / 3`, **`su2CasimirRatio 2 = 8 / 3`**,
     `su2CasimirRatio 1 = 1`, and `StrictMono su2CasimirRatio`.
2. **Section 2 — Exact `ℤ₂` Center N-ality Parity `(-1)^{2j}` & Gluon Screening Selection Rule:**
   - `su2CenterSign (twoJ : ℕ) := (-1 : ℝ) ^ twoJ`.
   - `su2CenterSign_eq_one_iff`: `su2CenterSign twoJ = 1 ↔ Even twoJ` (integer spins `j ∈ ℕ`:
     center-trivial, screenable by adjoint `j = 1` gluons).
   - `su2CenterSign_eq_neg_one_iff`: `su2CenterSign twoJ = -1 ↔ Odd twoJ` (half-integer spins
     `j ∈ ℕ + 1/2`: center-charged, unscreenable by gluons).
   - `su2CenterSign_add`: exact Clebsch–Gordan N-ality multiplicativity
     `su2CenterSign (a + b) = su2CenterSign a * su2CenterSign b`, and adjoint-gluon invariance
     `su2CenterSign (a + 2) = su2CenterSign a`.
3. **Section 3 — Casimir-Scaled String Tension & Creutz Ratio (`χ_adj = (8/3) χ_fund`):**
   - `casimirScaledTension σ_fund twoJ := su2CasimirRatio twoJ * σ_fund`.
   - Snaps into `SU2CreutzRatioAreaVsPerimeterConfinementBridge.creutzRatio_wilsonAnsatz`:
     for any `c > 0`, `σ_fund > 0`, `μ : ℝ`, and `I, J ≥ 1`:
     **`creutzRatio (wilsonAnsatz c (casimirScaledTension σ_fund 2) μ) I J = (8 / 3) * creutzRatio (wilsonAnsatz c σ_fund μ) I J`**
     and **`creutzRatio (wilsonAnsatz c σ_fund μ) I J < creutzRatio (wilsonAnsatz c (casimirScaledTension σ_fund 2) μ) I J`**!
   - Also instantiates at `σ_fund = su2StringTension β` (`β > 0`) from
     `SU2VsU1StringTensionSeparationBridge`.

### `what_it_does_not_establish` (Honest Scope Boundary)
- Proves exact `SU(2)` representation-theory Casimir ratios, `ℤ₂` center N-ality selection rules,
  and exact Creutz-ratio scaling under the Casimir-scaling ansatz.
- Does **not** derive intermediate-distance Casimir scaling or asymptotic adjoint string breaking
  from the 4D `SU(2)` `wilsonMeasure` across the intermediate-coupling canyon `β ∈ [0.237, 904]`.
-/

set_option autoImplicit false

namespace MathIR.YM.SU2CasimirScalingAndNalityParityBridge

open MathIR.YM.SU2CreutzRatioAreaVsPerimeterConfinementBridge
open MathIR.YM.SU2VsU1StringTensionSeparationBridge

-- ============================================================================
-- Section 1: Exact `SU(2)` Quadratic Casimir `C₂(j) = j(j+1)` & `8/3` Ratio
-- ============================================================================

/-- Exact `SU(2)` quadratic Casimir eigenvalue `C₂(j) = j(j+1)` indexed by `twoJ = 2j : ℕ`. -/
noncomputable def su2Casimir (twoJ : ℕ) : ℝ :=
  (twoJ : ℝ) * ((twoJ : ℝ) + 2) / 4

theorem su2Casimir_zero : su2Casimir 0 = 0 := by
  unfold su2Casimir; norm_num

theorem su2Casimir_one : su2Casimir 1 = 3 / 4 := by
  unfold su2Casimir; norm_num

theorem su2Casimir_two : su2Casimir 2 = 2 := by
  unfold su2Casimir; norm_num

theorem su2Casimir_nonneg (twoJ : ℕ) : 0 ≤ su2Casimir twoJ := by
  unfold su2Casimir
  positivity

theorem su2Casimir_pos {twoJ : ℕ} (h : 1 ≤ twoJ) : 0 < su2Casimir twoJ := by
  unfold su2Casimir
  have h1 : (1 : ℝ) ≤ (twoJ : ℝ) := by exact_mod_cast h
  nlinarith

theorem strictMono_su2Casimir : StrictMono su2Casimir := by
  intro a b hab
  unfold su2Casimir
  have hlt : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  nlinarith

/-- Exact `SU(2)` Casimir ratio `C₂(j) / C₂(1/2)` relative to the fundamental representation. -/
noncomputable def su2CasimirRatio (twoJ : ℕ) : ℝ :=
  su2Casimir twoJ / su2Casimir 1

theorem su2CasimirRatio_eq (twoJ : ℕ) :
    su2CasimirRatio twoJ = (twoJ : ℝ) * ((twoJ : ℝ) + 2) / 3 := by
  unfold su2CasimirRatio su2Casimir
  norm_num
  ring

theorem su2CasimirRatio_zero : su2CasimirRatio 0 = 0 := by
  rw [su2CasimirRatio_eq]; norm_num

theorem su2CasimirRatio_one : su2CasimirRatio 1 = 1 := by
  rw [su2CasimirRatio_eq]; norm_num

/-- Exact adjoint-to-fundamental `SU(2)` Casimir scaling ratio: **`C₂(1) / C₂(1/2) = 8 / 3`**. -/
theorem su2CasimirRatio_two : su2CasimirRatio 2 = 8 / 3 := by
  rw [su2CasimirRatio_eq]; norm_num

theorem strictMono_su2CasimirRatio : StrictMono su2CasimirRatio := by
  intro a b hab
  unfold su2CasimirRatio
  rw [su2Casimir_one]
  exact div_lt_div_of_pos_right (strictMono_su2Casimir hab) (by norm_num)

theorem su2CasimirRatio_pos {twoJ : ℕ} (h : 1 ≤ twoJ) : 0 < su2CasimirRatio twoJ := by
  unfold su2CasimirRatio
  rw [su2Casimir_one]
  exact div_pos (su2Casimir_pos h) (by norm_num)

-- ============================================================================
-- Section 2: Exact `ℤ₂` Center N-ality Parity `(-1)^{2j}` & Gluon Screening
-- ============================================================================

/-- Exact `ℤ₂` center character sign `χ_j(-I) / dim(j) = (-1)^{2j}` indexed by `twoJ = 2j : ℕ`. -/
def su2CenterSign (twoJ : ℕ) : ℝ :=
  (-1 : ℝ) ^ twoJ

theorem su2CenterSign_zero : su2CenterSign 0 = 1 := by
  simp [su2CenterSign]

theorem su2CenterSign_one : su2CenterSign 1 = -1 := by
  simp [su2CenterSign]

theorem su2CenterSign_two : su2CenterSign 2 = 1 := by
  simp [su2CenterSign]

/-- Center-trivial (`N`-ality `0`, gluon-screenable) characterization:
    `(-1)^{2j} = 1 ↔ Even (2j)` (integer spins `j ∈ ℕ`). -/
theorem su2CenterSign_eq_one_iff (twoJ : ℕ) :
    su2CenterSign twoJ = 1 ↔ Even twoJ := by
  unfold su2CenterSign
  constructor
  · intro h
    rcases Nat.even_or_odd twoJ with he | ho
    · exact he
    · rw [ho.neg_one_pow] at h
      linarith
  · intro he
    exact he.neg_one_pow

/-- Center-charged (`N`-ality `1`, unscreenable by gluons) characterization:
    `(-1)^{2j} = -1 ↔ Odd (2j)` (half-integer spins `j ∈ ℕ + 1/2`). -/
theorem su2CenterSign_eq_neg_one_iff (twoJ : ℕ) :
    su2CenterSign twoJ = -1 ↔ Odd twoJ := by
  unfold su2CenterSign
  constructor
  · intro h
    rcases Nat.even_or_odd twoJ with he | ho
    · rw [he.neg_one_pow] at h
      linarith
    · exact ho
  · intro ho
    exact ho.neg_one_pow

/-- Exact Clebsch–Gordan `ℤ₂` N-ality multiplicativity under tensor product of spins. -/
theorem su2CenterSign_add (a b : ℕ) :
    su2CenterSign (a + b) = su2CenterSign a * su2CenterSign b := by
  unfold su2CenterSign
  exact pow_add (-1 : ℝ) a b

/-- **Gluon Screening Selection Rule:**
    Tensoring any spin-`j` static source with an adjoint `j = 1` (`twoJ = 2`) gluon strictly
    preserves its `ℤ₂` center N-ality parity! -/
theorem su2CenterSign_add_adjoint (a : ℕ) :
    su2CenterSign (a + 2) = su2CenterSign a := by
  rw [su2CenterSign_add, su2CenterSign_two, mul_one]

-- ============================================================================
-- Section 3: Casimir-Scaled String Tension & Creutz Ratio (`χ_adj = (8/3) χ_fund`)
-- ============================================================================

/-- Casimir-scaled string tension `σ_j := (C₂(j) / C₂(1/2)) * σ_fund`. -/
noncomputable def casimirScaledTension (σ_fund : ℝ) (twoJ : ℕ) : ℝ :=
  su2CasimirRatio twoJ * σ_fund

theorem casimirScaledTension_one (σ_fund : ℝ) :
    casimirScaledTension σ_fund 1 = σ_fund := by
  unfold casimirScaledTension
  rw [su2CasimirRatio_one, one_mul]

theorem casimirScaledTension_two (σ_fund : ℝ) :
    casimirScaledTension σ_fund 2 = (8 / 3 : ℝ) * σ_fund := by
  unfold casimirScaledTension
  rw [su2CasimirRatio_two]

/-- **Exact Casimir-Scaled Creutz Ratio (`χ_j(I, J) = (C₂(j)/C₂(1/2)) · χ_fund(I, J)`):**
    Snaps directly into `creutzRatio_wilsonAnsatz` for ALL `c > 0`, `σ_fund, μ : ℝ`, `I, J ≥ 1`. -/
theorem creutzRatio_casimirScaled_eq {c : ℝ} (hc : 0 < c) (σ_fund μ : ℝ) (twoJ : ℕ)
    {I J : ℕ} (hI : 1 ≤ I) (hJ : 1 ≤ J) :
    creutzRatio (wilsonAnsatz c (casimirScaledTension σ_fund twoJ) μ) I J =
      su2CasimirRatio twoJ * creutzRatio (wilsonAnsatz c σ_fund μ) I J := by
  rw [creutzRatio_wilsonAnsatz hc (casimirScaledTension σ_fund twoJ) μ hI hJ,
      creutzRatio_wilsonAnsatz hc σ_fund μ hI hJ]
  rfl

/-- **Exact Adjoint vs. Fundamental Creutz-Ratio `8/3` Scaling & Strict Dominance:**
    For any `c > 0`, `σ_fund > 0`, `μ : ℝ`, and `I, J ≥ 1`:
    1. `χ_adj(I, J) = (8 / 3) * χ_fund(I, J)`,
    2. `χ_fund(I, J) < χ_adj(I, J)`! -/
theorem creutzRatio_adjoint_eq_eight_thirds_fundamental {c σ_fund : ℝ}
    (hc : 0 < c) (hσ : 0 < σ_fund) (μ : ℝ)
    {I J : ℕ} (hI : 1 ≤ I) (hJ : 1 ≤ J) :
    creutzRatio (wilsonAnsatz c (casimirScaledTension σ_fund 2) μ) I J =
      (8 / 3 : ℝ) * creutzRatio (wilsonAnsatz c σ_fund μ) I J ∧
    creutzRatio (wilsonAnsatz c σ_fund μ) I J <
      creutzRatio (wilsonAnsatz c (casimirScaledTension σ_fund 2) μ) I J := by
  have heq :
      creutzRatio (wilsonAnsatz c (casimirScaledTension σ_fund 2) μ) I J =
        (8 / 3 : ℝ) * creutzRatio (wilsonAnsatz c σ_fund μ) I J := by
    rw [creutzRatio_casimirScaled_eq hc σ_fund μ 2 hI hJ, su2CasimirRatio_two]
  refine ⟨heq, ?_⟩
  rw [heq, creutzRatio_wilsonAnsatz hc σ_fund μ hI hJ]
  linarith

/-- **Instantiation at Exact 2D `SU(2)` String Tension `su2StringTension β` (`β > 0`):**
    Combines Wave 12's `su2StringTension_pos` (`β > 0`) with the `8/3` adjoint Creutz ratio. -/
theorem creutzRatio_adjoint_su2StringTension {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) (μ : ℝ)
    {I J : ℕ} (hI : 1 ≤ I) (hJ : 1 ≤ J) :
    creutzRatio (wilsonAnsatz c (casimirScaledTension (su2StringTension β) 2) μ) I J =
      (8 / 3 : ℝ) * su2StringTension β ∧
    su2StringTension β <
      creutzRatio (wilsonAnsatz c (casimirScaledTension (su2StringTension β) 2) μ) I J := by
  have h := creutzRatio_adjoint_eq_eight_thirds_fundamental hc (su2StringTension_pos hβ) μ hI hJ
  rw [creutzRatio_wilsonAnsatz hc (su2StringTension β) μ hI hJ] at h
  exact h

#print axioms su2Casimir_one
#print axioms su2Casimir_two
#print axioms strictMono_su2Casimir
#print axioms su2CasimirRatio_eq
#print axioms su2CasimirRatio_two
#print axioms strictMono_su2CasimirRatio
#print axioms su2CenterSign_eq_one_iff
#print axioms su2CenterSign_eq_neg_one_iff
#print axioms su2CenterSign_add
#print axioms su2CenterSign_add_adjoint
#print axioms creutzRatio_casimirScaled_eq
#print axioms creutzRatio_adjoint_eq_eight_thirds_fundamental
#print axioms creutzRatio_adjoint_su2StringTension

end MathIR.YM.SU2CasimirScalingAndNalityParityBridge
