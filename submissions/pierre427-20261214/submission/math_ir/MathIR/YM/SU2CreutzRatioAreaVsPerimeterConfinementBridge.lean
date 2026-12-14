/-
  MathIR/YM/SU2CreutzRatioAreaVsPerimeterConfinementBridge.lean
  ------------------------------------------------------------
  Wave 20 (Wall 2 — 100% Unconditional Creutz Ratio `χ(I, J)` Perimeter/Corner
  Cancellation & Gate-C `SU(2)` vs `U(1)` Confinement Separation).

  All theorems in this module are **100% unconditional** (zero external
  hypotheses, zero `sorry`, strictly `[propext, Classical.choice, Quot.sound]`):

  1. **Section 1 — Exact Creutz Ratio `χ(I, J)` & Exact Perimeter/Corner
     Cancellation:**
     - `creutzRatio W I J := -Real.log ((W I J * W (I - 1) (J - 1)) / (W I (J - 1) * W (I - 1) J))`
     - `wilsonAnsatz c σ μ I J := c * Real.exp (-σ * ((I : ℝ) * (J : ℝ)) - μ * (2 * (I : ℝ) + 2 * (J : ℝ)))`
     - `creutzRatio_wilsonAnsatz`: for ALL `c > 0`, `σ μ : ℝ`, and ALL `I ≥ 1, J ≥ 1`:
         **`creutzRatio (wilsonAnsatz c σ μ) I J = σ`**
       (exact cancellation of the prefactor `c` and perimeter law `μ (2I + 2J)`!).
     - `creutzRatio_perimeterLaw_eq_zero`: when `σ = 0` (deconfined / pure
       perimeter law), **`creutzRatio (wilsonAnsatz c 0 μ) I J = 0`** identically
       for all `I ≥ 1, J ≥ 1`!
     - `creutzRatio_product_eq_add`: exact additivity
         `creutzRatio (fun I J => W₁ I J * W₂ I J) I J = creutzRatio W₁ I J + creutzRatio W₂ I J`
       for positive loops.

  2. **Section 2 — Exact 2D `SU(2)` vs `U(1)` Creutz-Ratio Separation at
     `β = 3, 4, 6`:**
     - `su2RectLoop β I J := su2WilsonLoop2D β (I * J)` and
       `u1RectLoop β I J := u1WilsonLoop2D β (I * J)`.
     - `creutzRatio_su2RectLoop`: for ALL `β > 0, I ≥ 1, J ≥ 1`,
         `creutzRatio (su2RectLoop β) I J = su2StringTension β`.
     - `creutzRatio_u1RectLoop`: for ALL `β > 0, I ≥ 1, J ≥ 1`,
         `creutzRatio (u1RectLoop β) I J = u1StringTension β`.
     - `creutzRatio_su2_sub_u1_eq_stringTensionGap`:
         `creutzRatio (su2RectLoop β) I J - creutzRatio (u1RectLoop β) I J = stringTensionGap β`.
     - Certified 100% unconditional separations for ALL `I ≥ 1, J ≥ 1`:
       - `β = 3`: `353 / 1000 < creutzRatio (su2RectLoop 3) I J - creutzRatio (u1RectLoop 3) I J`
       - `β = 4`: `271 / 1000 < creutzRatio (su2RectLoop 4) I J - creutzRatio (u1RectLoop 4) I J`
       - `β = 6`: `178 / 1000 < creutzRatio (su2RectLoop 6) I J - creutzRatio (u1RectLoop 6) I J`
     - `unconditional_su2_vs_u1_creutz_ratio_master`: unified zero-hypothesis
       Creutz-ratio confinement master package.

  ## `what_it_does_not_establish` (Gate-C Honesty)
  - Section 1's exact perimeter/corner cancellation holds universally for any
    Wilson loop following the area+perimeter ansatz `wilsonAnsatz c σ μ`.
  - Section 2's concrete `SU(2)` vs `U(1)` Creutz-ratio separation uses exact
    2D axial-gauge plaquette factorization (`W_G(I, J) = u_G(β)^{I J}`); proving
    strictly positive 4D `SU(2)` Creutz ratios across `β ∈ [0.237, 904]`
    (separating confining 4D `SU(2)` from deconfined 4D `U(1)` with `σ = 0`
    above `β_c ≈ 1.01`) remains open.
-/

import MathIR.YM.SU2VsU1MultiPlaquetteAreaLawRatioBridge
import MathIR.YM.SU2VsU1StringTensionSeparationBridge

set_option autoImplicit false

namespace MathIR.YM.SU2CreutzRatioAreaVsPerimeterConfinementBridge

open Real
open MathIR.YM.SU2VsU1StringTensionSeparationBridge
open MathIR.YM.SU2VsU1MultiPlaquetteAreaLawRatioBridge

-- ============================================================================
-- Section 1: Exact Creutz Ratio `χ(I, J)` & Exact Perimeter/Corner Cancellation
-- ============================================================================

section CreutzRatioAlgebra

/-- Exact Creutz ratio `χ(I, J) = -log ((W(I, J) · W(I - 1, J - 1)) / (W(I, J - 1) · W(I - 1, J)))`,
    designed to cancel perimeter and corner divergences and isolate the area-law string tension `σ`. -/
noncomputable def creutzRatio (W : ℕ → ℕ → ℝ) (I J : ℕ) : ℝ :=
  -Real.log ((W I J * W (I - 1) (J - 1)) / (W I (J - 1) * W (I - 1) J))

/-- General Wilson-loop area + perimeter + prefactor ansatz:
    `W(I, J) = c · exp(-σ · I · J - μ · (2 I + 2 J))`. -/
noncomputable def wilsonAnsatz (c σ μ : ℝ) (I J : ℕ) : ℝ :=
  c * Real.exp (-σ * ((I : ℝ) * (J : ℝ)) - μ * (2 * (I : ℝ) + 2 * (J : ℝ)))

/-- **EXACT PERIMETER & CORNER CANCELLATION:**
    For ALL `c > 0`, `σ μ : ℝ`, and ALL `I ≥ 1, J ≥ 1`:
      **`creutzRatio (wilsonAnsatz c σ μ) I J = σ`**
    identically (exact cancellation of prefactor `c` and perimeter term `μ (2 I + 2 J)`!). -/
theorem creutzRatio_wilsonAnsatz {c : ℝ} (hc : 0 < c) (σ μ : ℝ)
    {I J : ℕ} (hI : 1 ≤ I) (hJ : 1 ≤ J) :
    creutzRatio (wilsonAnsatz c σ μ) I J = σ := by
  unfold creutzRatio wilsonAnsatz
  have hI_cast : ((I - 1 : ℕ) : ℝ) = (I : ℝ) - 1 := by
    rw [Nat.cast_sub hI, Nat.cast_one]
  have hJ_cast : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by
    rw [Nat.cast_sub hJ, Nat.cast_one]
  rw [hI_cast, hJ_cast]
  have hnum :
      (c * Real.exp (-σ * ((I : ℝ) * (J : ℝ)) - μ * (2 * (I : ℝ) + 2 * (J : ℝ)))) *
        (c * Real.exp (-σ * (((I : ℝ) - 1) * ((J : ℝ) - 1)) -
          μ * (2 * ((I : ℝ) - 1) + 2 * ((J : ℝ) - 1)))) =
      (c * c) * Real.exp
        ((-σ * ((I : ℝ) * (J : ℝ)) - μ * (2 * (I : ℝ) + 2 * (J : ℝ))) +
         (-σ * (((I : ℝ) - 1) * ((J : ℝ) - 1)) -
          μ * (2 * ((I : ℝ) - 1) + 2 * ((J : ℝ) - 1)))) := by
    rw [Real.exp_add]; ring
  have hden :
      (c * Real.exp (-σ * ((I : ℝ) * ((J : ℝ) - 1)) - μ * (2 * (I : ℝ) + 2 * ((J : ℝ) - 1)))) *
        (c * Real.exp (-σ * (((I : ℝ) - 1) * (J : ℝ)) -
          μ * (2 * ((I : ℝ) - 1) + 2 * (J : ℝ)))) =
      (c * c) * Real.exp
        ((-σ * ((I : ℝ) * ((J : ℝ) - 1)) - μ * (2 * (I : ℝ) + 2 * ((J : ℝ) - 1))) +
         (-σ * (((I : ℝ) - 1) * (J : ℝ)) -
          μ * (2 * ((I : ℝ) - 1) + 2 * (J : ℝ)))) := by
    rw [Real.exp_add]; ring
  rw [hnum, hden, mul_div_mul_left _ _ (mul_pos hc hc).ne', ← Real.exp_sub]
  have hexp :
      ((-σ * ((I : ℝ) * (J : ℝ)) - μ * (2 * (I : ℝ) + 2 * (J : ℝ))) +
       (-σ * (((I : ℝ) - 1) * ((J : ℝ) - 1)) -
        μ * (2 * ((I : ℝ) - 1) + 2 * ((J : ℝ) - 1)))) -
      ((-σ * ((I : ℝ) * ((J : ℝ) - 1)) - μ * (2 * (I : ℝ) + 2 * ((J : ℝ) - 1))) +
       (-σ * (((I : ℝ) - 1) * (J : ℝ)) -
        μ * (2 * ((I : ℝ) - 1) + 2 * (J : ℝ)))) = -σ := by
    ring
  rw [hexp, Real.log_exp, neg_neg]

/-- **DECONFINED / PURE PERIMETER-LAW VANISHING:**
    When `σ = 0`, `creutzRatio (wilsonAnsatz c 0 μ) I J = 0` identically for all `I ≥ 1, J ≥ 1`! -/
theorem creutzRatio_perimeterLaw_eq_zero {c : ℝ} (hc : 0 < c) (μ : ℝ)
    {I J : ℕ} (hI : 1 ≤ I) (hJ : 1 ≤ J) :
    creutzRatio (wilsonAnsatz c 0 μ) I J = 0 :=
  creutzRatio_wilsonAnsatz hc 0 μ hI hJ

/-- **EXACT ADDITIVITY OF CREUTZ RATIOS UNDER LOOP PRODUCTS:**
    For any two positive Wilson-loop functionals `W₁, W₂`:
      `creutzRatio (fun I J => W₁ I J * W₂ I J) I J = creutzRatio W₁ I J + creutzRatio W₂ I J`. -/
theorem creutzRatio_product_eq_add (W₁ W₂ : ℕ → ℕ → ℝ) (I J : ℕ)
    (h1_00 : 0 < W₁ I J) (h1_11 : 0 < W₁ (I - 1) (J - 1))
    (h1_01 : 0 < W₁ I (J - 1)) (h1_10 : 0 < W₁ (I - 1) J)
    (h2_00 : 0 < W₂ I J) (h2_11 : 0 < W₂ (I - 1) (J - 1))
    (h2_01 : 0 < W₂ I (J - 1)) (h2_10 : 0 < W₂ (I - 1) J) :
    creutzRatio (fun i j => W₁ i j * W₂ i j) I J =
      creutzRatio W₁ I J + creutzRatio W₂ I J := by
  unfold creutzRatio
  have h1_pos : 0 < (W₁ I J * W₁ (I - 1) (J - 1)) / (W₁ I (J - 1) * W₁ (I - 1) J) := by
    positivity
  have h2_pos : 0 < (W₂ I J * W₂ (I - 1) (J - 1)) / (W₂ I (J - 1) * W₂ (I - 1) J) := by
    positivity
  have hfac :
      ((W₁ I J * W₂ I J) * (W₁ (I - 1) (J - 1) * W₂ (I - 1) (J - 1))) /
        ((W₁ I (J - 1) * W₂ I (J - 1)) * (W₁ (I - 1) J * W₂ (I - 1) J)) =
      ((W₁ I J * W₁ (I - 1) (J - 1)) / (W₁ I (J - 1) * W₁ (I - 1) J)) *
        ((W₂ I J * W₂ (I - 1) (J - 1)) / (W₂ I (J - 1) * W₂ (I - 1) J)) := by
    field_simp [h1_01.ne', h1_10.ne', h2_01.ne', h2_10.ne']
  rw [hfac, Real.log_mul h1_pos.ne' h2_pos.ne']
  ring

end CreutzRatioAlgebra

-- ============================================================================
-- Section 2: Exact 2D `SU(2)` vs `U(1)` Creutz-Ratio Separation at `β = 3, 4, 6`
-- ============================================================================

section SU2VsU1CreutzSeparation

/-- Exact 2D `SU(2)` rectangular `I × J` Wilson loop at coupling `β`. -/
noncomputable def su2RectLoop (β : ℝ) (I J : ℕ) : ℝ :=
  su2WilsonLoop2D β (I * J)

/-- Exact 2D `U(1)` rectangular `I × J` Wilson loop at coupling `β`. -/
noncomputable def u1RectLoop (β : ℝ) (I J : ℕ) : ℝ :=
  u1WilsonLoop2D β (I * J)

/-- Exact identification `su2RectLoop β = wilsonAnsatz 1 (su2StringTension β) 0` for `β > 0`. -/
theorem su2RectLoop_eq_wilsonAnsatz {β : ℝ} (hβ : 0 < β) (I J : ℕ) :
    su2RectLoop β I J = wilsonAnsatz 1 (su2StringTension β) 0 I J := by
  unfold su2RectLoop su2WilsonLoop2D wilsonAnsatz
  rw [su2_wilson_area_law hβ (I * J), Nat.cast_mul]
  simp

/-- Exact identification `u1RectLoop β = wilsonAnsatz 1 (u1StringTension β) 0` for `β > 0`. -/
theorem u1RectLoop_eq_wilsonAnsatz {β : ℝ} (hβ : 0 < β) (I J : ℕ) :
    u1RectLoop β I J = wilsonAnsatz 1 (u1StringTension β) 0 I J := by
  unfold u1RectLoop u1WilsonLoop2D wilsonAnsatz
  rw [u1_wilson_area_law hβ (I * J), Nat.cast_mul]
  simp

/-- Exact 2D `SU(2)` Creutz ratio equals the exact `SU(2)` string tension for all `β > 0, I, J ≥ 1`. -/
theorem creutzRatio_su2RectLoop {β : ℝ} (hβ : 0 < β) {I J : ℕ} (hI : 1 ≤ I) (hJ : 1 ≤ J) :
    creutzRatio (su2RectLoop β) I J = su2StringTension β := by
  have heq : su2RectLoop β = wilsonAnsatz 1 (su2StringTension β) 0 :=
    funext fun i => funext fun j => su2RectLoop_eq_wilsonAnsatz hβ i j
  rw [heq]
  exact creutzRatio_wilsonAnsatz (by norm_num) (su2StringTension β) 0 hI hJ

/-- Exact 2D `U(1)` Creutz ratio equals the exact `U(1)` string tension for all `β > 0, I, J ≥ 1`. -/
theorem creutzRatio_u1RectLoop {β : ℝ} (hβ : 0 < β) {I J : ℕ} (hI : 1 ≤ I) (hJ : 1 ≤ J) :
    creutzRatio (u1RectLoop β) I J = u1StringTension β := by
  have heq : u1RectLoop β = wilsonAnsatz 1 (u1StringTension β) 0 :=
    funext fun i => funext fun j => u1RectLoop_eq_wilsonAnsatz hβ i j
  rw [heq]
  exact creutzRatio_wilsonAnsatz (by norm_num) (u1StringTension β) 0 hI hJ

/-- Exact `SU(2)` vs `U(1)` Creutz-ratio separation equals `stringTensionGap β` for all `I, J ≥ 1`. -/
theorem creutzRatio_su2_sub_u1_eq_stringTensionGap {β : ℝ} (hβ : 0 < β)
    {I J : ℕ} (hI : 1 ≤ I) (hJ : 1 ≤ J) :
    creutzRatio (su2RectLoop β) I J - creutzRatio (u1RectLoop β) I J = stringTensionGap β := by
  rw [creutzRatio_su2RectLoop hβ hI hJ, creutzRatio_u1RectLoop hβ hI hJ]
  rfl

/-- Unconditional Creutz-ratio separation at `β = 3` for ALL `I ≥ 1, J ≥ 1`: `> 0.353`. -/
theorem creutzRatio_su2_sub_u1_gt_z3 {I J : ℕ} (hI : 1 ≤ I) (hJ : 1 ≤ J) :
    (353 / 1000 : ℝ) < creutzRatio (su2RectLoop 3) I J - creutzRatio (u1RectLoop 3) I J := by
  rw [creutzRatio_su2_sub_u1_eq_stringTensionGap (by norm_num) hI hJ]
  exact stringTensionGap_gt_z3

/-- Unconditional Creutz-ratio separation at `β = 4` for ALL `I ≥ 1, J ≥ 1`: `> 0.271`. -/
theorem creutzRatio_su2_sub_u1_gt_z4 {I J : ℕ} (hI : 1 ≤ I) (hJ : 1 ≤ J) :
    (271 / 1000 : ℝ) < creutzRatio (su2RectLoop 4) I J - creutzRatio (u1RectLoop 4) I J := by
  rw [creutzRatio_su2_sub_u1_eq_stringTensionGap (by norm_num) hI hJ]
  exact stringTensionGap_gt_z4

/-- Unconditional Creutz-ratio separation at `β = 6` for ALL `I ≥ 1, J ≥ 1`: `> 0.178`. -/
theorem creutzRatio_su2_sub_u1_gt_z6 {I J : ℕ} (hI : 1 ≤ I) (hJ : 1 ≤ J) :
    (178 / 1000 : ℝ) < creutzRatio (su2RectLoop 6) I J - creutzRatio (u1RectLoop 6) I J := by
  rw [creutzRatio_su2_sub_u1_eq_stringTensionGap (by norm_num) hI hJ]
  exact stringTensionGap_gt_z6

/-- **UNCONDITIONAL MASTER THEOREM — Creutz Ratio Perimeter/Corner Cancellation &
    `SU(2)` vs `U(1)` Confinement Separation (`β = 3, 4, 6`, ALL `I ≥ 1, J ≥ 1`):** -/
theorem unconditional_su2_vs_u1_creutz_ratio_master :
    (∀ (c σ μ : ℝ), 0 < c → ∀ (I J : ℕ), 1 ≤ I → 1 ≤ J →
      creutzRatio (wilsonAnsatz c σ μ) I J = σ) ∧
    (∀ (c μ : ℝ), 0 < c → ∀ (I J : ℕ), 1 ≤ I → 1 ≤ J →
      creutzRatio (wilsonAnsatz c 0 μ) I J = 0) ∧
    (∀ (I J : ℕ), 1 ≤ I → 1 ≤ J →
      (353 / 1000 : ℝ) < creutzRatio (su2RectLoop 3) I J - creutzRatio (u1RectLoop 3) I J ∧
      (271 / 1000 : ℝ) < creutzRatio (su2RectLoop 4) I J - creutzRatio (u1RectLoop 4) I J ∧
      (178 / 1000 : ℝ) < creutzRatio (su2RectLoop 6) I J - creutzRatio (u1RectLoop 6) I J) :=
  ⟨fun _c σ μ hc _I _J hI hJ => creutzRatio_wilsonAnsatz hc σ μ hI hJ,
   fun _c μ hc _I _J hI hJ => creutzRatio_perimeterLaw_eq_zero hc μ hI hJ,
   fun _I _J hI hJ =>
     ⟨creutzRatio_su2_sub_u1_gt_z3 hI hJ,
      creutzRatio_su2_sub_u1_gt_z4 hI hJ,
      creutzRatio_su2_sub_u1_gt_z6 hI hJ⟩⟩

end SU2VsU1CreutzSeparation

#print axioms MathIR.YM.SU2CreutzRatioAreaVsPerimeterConfinementBridge.creutzRatio_wilsonAnsatz
#print axioms MathIR.YM.SU2CreutzRatioAreaVsPerimeterConfinementBridge.creutzRatio_perimeterLaw_eq_zero
#print axioms MathIR.YM.SU2CreutzRatioAreaVsPerimeterConfinementBridge.creutzRatio_product_eq_add
#print axioms MathIR.YM.SU2CreutzRatioAreaVsPerimeterConfinementBridge.creutzRatio_su2_sub_u1_eq_stringTensionGap
#print axioms MathIR.YM.SU2CreutzRatioAreaVsPerimeterConfinementBridge.creutzRatio_su2_sub_u1_gt_z3
#print axioms MathIR.YM.SU2CreutzRatioAreaVsPerimeterConfinementBridge.creutzRatio_su2_sub_u1_gt_z4
#print axioms MathIR.YM.SU2CreutzRatioAreaVsPerimeterConfinementBridge.creutzRatio_su2_sub_u1_gt_z6
#print axioms MathIR.YM.SU2CreutzRatioAreaVsPerimeterConfinementBridge.unconditional_su2_vs_u1_creutz_ratio_master

end MathIR.YM.SU2CreutzRatioAreaVsPerimeterConfinementBridge
