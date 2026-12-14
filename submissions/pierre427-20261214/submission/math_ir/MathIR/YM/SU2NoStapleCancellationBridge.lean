/-
  MathIR/YM/SU2NoStapleCancellationBridge.lean
  --------------------------------------------
  Exact Algebraic Anti-Cancellation of 6 Physical `SU(2)` Staples on the Small-Field
  Event, Unconditional Weak-Coupling Suppression of Staple Cancellation on Any Finite
  4D `SU(2)` Wilson Lattice, Continuous `S³` Exponential Tail Bound, and Unconditional
  Weak-Coupling Single-Link Defect Bound (`leanprover/lean4:v4.32.0`, Mathlib-backed,
  zero `sorryAx`, zero warnings, standard axioms only).

  Addresses the staple-cancellation obstruction at weak coupling (Categories C & D of
  `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md`): eliminating the assumed lower bound on
  the effective 6-staple field magnitude `‖∑_{i=1}^6 S_i‖` in
  `SU2PhysicalWeakStapleBoundBridge` by proving that staple cancellation is
  mathematically impossible whenever all 6 incident plaquettes are small-field, and
  combining this with the union bound + Fubini disintegration on the interacting
  finite-volume 4D `SU(2)` Wilson measure.

  What this module establishes (proved in Lean 4.32.0 + Mathlib):
  1. **Exact Algebraic Staple-Plaquette Overlap Identity & Small-Field Anti-Cancellation:**
     - `halfTr_staple_overlap_eq_plaq_overlap`: for any central link `u : SU2` and
       staples `S₁, S₂ : SU2`,
       `halfTr (S₁ * S₂⁻¹) = halfTr ((u * S₁) * (u * S₂)⁻¹)`.
     - `staple_overlap_defect_le_two_mul_add` & `staple_overlap_defect_le_four_mul`:
       exact chord-triangle inequality on `S³` giving
       `1 - halfTr (S₁ * S₂⁻¹) ≤ 2 * (1 - halfTr (u * S₁)) + 2 * (1 - halfTr (u * S₂))`,
       hence `1 - halfTr (S₁ * S₂⁻¹) ≤ 4 * ε` whenever both plaquette defects are `≤ ε`.
     - `sixStapleSum_normSq_ge_of_sum_defect` & `sixStapleSum_normSq_ge_of_small_field`:
       directly via `SU2SixStapleMarginal.sixStapleSum_normSq_eq_overlap`,
       `36 - 20 * ∑ i : Fin 6, (1 - halfTr (u * S i)) ≤ (sixStapleSum S).normSq`,
       and when `∀ i, 1 - halfTr (u * S i) ≤ ε`,
       `36 - 120 * ε ≤ (sixStapleSum S).normSq`.
     - `five_le_sixStapleFieldNorm_of_small_field` &
       `five_mul_beta_le_eff_field_of_small_field`:
       for `ε ≤ 1 / 12`, `5 ≤ sixStapleFieldNorm S` (since `36 - 120/12 = 26 ≥ 25`),
       and for `0 ≤ β`, `5 * β ≤ β * sixStapleFieldNorm S`. Staple cancellation is
       impossible on the small-field event.
  2. **Unconditional Weak-Coupling Suppression of Staple Cancellation on Any Finite Lattice:**
     - `stapleCancellation_subset_union_plaqDefect` & `prob_staple_cancellation_le`:
       on any finite `SU(2)` lattice `L : FiniteLattice` under `wilsonMeasure β L μ_prod`,
       `(wilsonMeasure β L μ_prod {U | sixStapleFieldNorm (staples U) < 5}).toReal ≤ ∑ i : Fin 6, (wilsonMeasure β L μ_prod {U | 1 / 12 < 1 - halfTr (plaqHolonomy L U (incPlaq i))}).toReal`.
     - `prob_staple_cancellation_exp_decay_of_chessboard` &
       `tendsto_staple_cancellation_exp_bound_zero`:
       combining with any volume-uniform single-plaquette chessboard bound
       `P(1 - halfTr(U_p) > 1 / 12) ≤ exp(-(β * c_p / 12 - κ))` gives
       `P(sixStapleFieldNorm (staples U) < 5) ≤ 6 * exp(-(β * c_p / 12 - κ))`,
       which decays exponentially to `0` as `β → ∞`, uniformly in lattice volume.
  3. **Direct Continuous Exponential Tail Bound on the Tilted `S³` Measure:**
     - `integral_sqrt_one_sub_sq_eq_pi_div_two`: `∫ x in (-1)..1, √(1 - x²) = π / 2`.
     - `s3_defect_prob_exp_tail`: for ALL `z ≥ 0` and ALL `δ ∈ (0, 1]`,
       `s3DefectMass z (1 - δ) / s3Moment z 0 ≤ (4 * Real.pi / (δ * Real.sqrt δ)) * Real.exp (-z * δ / 2)`.
     - `su2_cond_defect_prob_exp_tail`: corresponding conditional defect bound on `SU2`
       for any `β ≥ 0` and `S : Fin 6 → SU2` with `sixStapleSum S ≠ 0`.
  4. **Unconditional Weak-Coupling Single-Link Defect Bound on the Full Interacting
     4D `SU(2)` Wilson Measure:**
     - Constructs the normalized full-lattice split Wilson probability measure
       `jointWilsonMeasure sp β μH` on `SU2 × GaugeConfig sp.E_bdy × GaugeConfig sp.E_ext`
       and the manifestly measurable, gauge-invariant single-link defect event
       `linkDefectEvent sp τ = { q | ∑ i : Fin 6, halfTr (q.1 * sp.staples q.2.1 i) ≤ τ * sixStapleFieldNorm (sp.staples q.2.1) }`.
     - `jointWilsonMeasure_linkDefect_le_cancel_add_cond`: exact Fubini disintegration
       splitting `linkDefectEvent sp τ` into the staple-cancellation event
       `sixStapleFieldNorm < 5` and its complement `5 ≤ sixStapleFieldNorm`.
     - `unconditional_weak_coupling_link_defect_bound`: for ALL `β ≥ 6 / 5` (with NO
       assumed lower bound on `‖∑ S_i‖`),
       `(jointWilsonMeasure sp β μH (linkDefectEvent sp 0)).toReal ≤ (∑ i : Fin 6, (jointWilsonMeasure sp β μH (centralPlaqDefectEvent sp i (1 / 12))).toReal) + 26 / 1000`.
     - `unconditional_weak_coupling_link_defect_exp_tail` &
       `unconditional_weak_coupling_link_defect_chessboard_exp_tail`:
       for ALL `0 ≤ β` and `0 < δ ≤ 1` (with NO assumed lower bound on `‖∑ S_i‖`),
       combines the union bound on staple cancellation with the `exp(-5 * β * δ / 2)`
       continuous `S³` tail; under a volume-uniform single-plaquette chessboard bound,
       the unconditional single-link defect probability decays exponentially to `0`
       as `β → ∞`, uniformly in lattice volume `(sp.E_bdy, sp.E_ext, sp.P_ext)`.

  `what_it_does_not_establish`:
  - Does NOT yet derive the volume-uniform single-plaquette chessboard bound
    `P(1 - halfTr(U_p) > 1 / 12) ≤ exp(-(β * c_p / 12 - κ))` from Osterwalder–Seiler
    reflection positivity on a 4D periodic torus; it takes that single-plaquette bound as
    an explicit hypothesis in the volume-uniform corollaries (while the union-bound
    reductions `prob_staple_cancellation_le`, `unconditional_weak_coupling_link_defect_bound`,
    and `unconditional_weak_coupling_link_defect_exp_tail` are completely unconditional).
  - Inherits the `HasWeylSemicircleLaw μH` + `μH.IsMulRightInvariant` hypotheses from
    `SU2PhysicalWilsonMeasure` (equating `s3HypersphericalMeasure` with Mathlib's
    bi-invariant `canonicalHaarSU2` remains open).
  - Does NOT establish the infinite-volume (thermodynamic) limit, continuum scaling,
    or mass gap of 4D `SU(2)` Yang–Mills theory (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.SU2PhysicalWilsonMeasure
import MathIR.YM.SU2SixStapleWilsonMarginal
import MathIR.YM.SU2SmallFieldHaarVolumeBridge
import MathIR.YM.SU2PhysicalWeakStapleBoundBridge

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal
open MeasureTheory Set Filter
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2SixStapleMarginal
open MathIR.YM.SU2SmallFieldHaarVolume
open MathIR.YM.SU2PhysicalWeakStapleBound

namespace MathIR.YM.SU2NoStapleCancellation

noncomputable section

-- ============================================================================
-- Section 1: Exact Algebraic Staple-Plaquette Overlap & Anti-Cancellation
-- ============================================================================

/-- **Exact Algebraic Staple-Plaquette Overlap Identity:**
    whenever two plaquettes `U_{p_1} = u * S₁` and `U_{p_2} = u * S₂` share a central
    link `u : SU2`, their relative overlap equals the staple overlap identically:
    `halfTr (S₁ * S₂⁻¹) = halfTr ((u * S₁) * (u * S₂)⁻¹)`. -/
theorem halfTr_staple_overlap_eq_plaq_overlap (u S₁ S₂ : SU2) :
    halfTr (S₁ * S₂⁻¹) = halfTr ((u * S₁) * (u * S₂)⁻¹) := by
  have hconj : (u * S₁) * (u * S₂)⁻¹ = u * (S₁ * S₂⁻¹) * u⁻¹ := by
    group
  rw [hconj, halfTr_conj]

/-- **Exact Pointwise Chord-Triangle Defect Bound for Pairwise Staple Overlap:**
    for any central link `u : SU2` and any two staples `S₁, S₂ : SU2`,
    `1 - halfTr (S₁ * S₂⁻¹) ≤ 2 * (1 - halfTr (u * S₁)) + 2 * (1 - halfTr (u * S₂))`. -/
theorem staple_overlap_defect_le_two_mul_add (u S₁ S₂ : SU2) :
    1 - halfTr (S₁ * S₂⁻¹) ≤
      2 * (1 - halfTr (u * S₁)) + 2 * (1 - halfTr (u * S₂)) := by
  rw [halfTr_staple_overlap_eq_plaq_overlap u S₁ S₂]
  set p₁ : SU2 := u * S₁
  set p₂ : SU2 := u * S₂
  have htri : ‖(p₁ * p₂⁻¹).val - 1‖ ≤ ‖p₁.val - 1‖ + ‖p₂.val - 1‖ := by
    calc
      ‖(p₁ * p₂⁻¹).val - 1‖ ≤ ‖p₁.val - 1‖ + ‖(p₂⁻¹).val - 1‖ :=
        su2_norm_mul_sub_one_le p₁ p₂⁻¹
      _ = ‖p₁.val - 1‖ + ‖p₂.val - 1‖ := by rw [su2_norm_inv_sub_one p₂]
  have hsq : ‖(p₁ * p₂⁻¹).val - 1‖ ^ 2 ≤ (‖p₁.val - 1‖ + ‖p₂.val - 1‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hquad : (‖p₁.val - 1‖ + ‖p₂.val - 1‖) ^ 2 ≤
      2 * (‖p₁.val - 1‖ ^ 2 + ‖p₂.val - 1‖ ^ 2) := by
    nlinarith [sq_nonneg (‖p₁.val - 1‖ - ‖p₂.val - 1‖)]
  have hcomb : ‖(p₁ * p₂⁻¹).val - 1‖ ^ 2 ≤ 2 * (‖p₁.val - 1‖ ^ 2 + ‖p₂.val - 1‖ ^ 2) :=
    le_trans hsq hquad
  rw [su2_norm_sub_one_sq (p₁ * p₂⁻¹), su2_norm_sub_one_sq p₁, su2_norm_sub_one_sq p₂] at hcomb
  linarith

/-- **Pairwise Small-Field Staple Overlap Bound:**
    if `1 - halfTr (u * S₁) ≤ ε` and `1 - halfTr (u * S₂) ≤ ε`, then
    `1 - halfTr (S₁ * S₂⁻¹) ≤ 4 * ε`. -/
theorem staple_overlap_defect_le_four_mul {u S₁ S₂ : SU2} {ε : ℝ}
    (h₁ : 1 - halfTr (u * S₁) ≤ ε) (h₂ : 1 - halfTr (u * S₂) ≤ ε) :
    1 - halfTr (S₁ * S₂⁻¹) ≤ 4 * ε := by
  have h := staple_overlap_defect_le_two_mul_add u S₁ S₂
  linarith

/-- **Exact 6-Staple Norm-Squared Lower Bound from Total 6-Plaquette Defect:**
    directly via `SU2SixStapleMarginal.sixStapleSum_normSq_eq_overlap`,
    `36 - 20 * ∑ i : Fin 6, (1 - halfTr (u * S i)) ≤ (sixStapleSum S).normSq`. -/
theorem sixStapleSum_normSq_ge_of_sum_defect (u : SU2) (S : Fin 6 → SU2) :
    36 - 20 * ∑ i : Fin 6, (1 - halfTr (u * S i)) ≤ (sixStapleSum S).normSq := by
  rw [sixStapleSum_normSq_eq_overlap]
  let d : Fin 6 → ℝ := fun i => 1 - halfTr (u * S i)
  have hoff :
      ∑ i : Fin 6, ∑ j : Fin 6, (if i = j then (0 : ℝ) else 1 - halfTr (S i * (S j)⁻¹)) ≤
        ∑ i : Fin 6, ∑ j : Fin 6, (if i = j then (0 : ℝ) else 2 * d i + 2 * d j) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs with hij
    · exact le_rfl
    · exact staple_overlap_defect_le_two_mul_add u (S i) (S j)
  have hlhs :
      ∑ i : Fin 6, ∑ j : Fin 6, (if i = j then (0 : ℝ) else 1 - halfTr (S i * (S j)⁻¹)) =
        30 - ∑ i : Fin 6, ∑ j : Fin 6, (if i = j then (0 : ℝ) else halfTr (S i * (S j)⁻¹)) := by
    have hpt : ∀ i j : Fin 6,
        (if i = j then (0 : ℝ) else 1 - halfTr (S i * (S j)⁻¹)) =
          (if i = j then (0 : ℝ) else 1) - (if i = j then (0 : ℝ) else halfTr (S i * (S j)⁻¹)) := by
      intro i j
      split_ifs <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib]
    have h30 : (∑ i : Fin 6, ∑ j : Fin 6, if i = j then (0 : ℝ) else 1) = 30 := by
      have hrow : ∀ i : Fin 6, (∑ j : Fin 6, if i = j then (0 : ℝ) else 1) = 5 := by
        intro i
        have hrew : (fun j : Fin 6 => if i = j then (0 : ℝ) else 1) =
            fun j : Fin 6 => (1 : ℝ) - (if i = j then 1 else 0) := by
          funext j
          split_ifs <;> ring
        rw [hrew, Finset.sum_sub_distrib]
        simp
        norm_num
      simp_rw [hrow]
      norm_num
    rw [h30]
  have hrhs :
      ∑ i : Fin 6, ∑ j : Fin 6, (if i = j then (0 : ℝ) else 2 * d i + 2 * d j) =
        20 * ∑ i : Fin 6, d i := by
    have hpt : ∀ i j : Fin 6,
        (if i = j then (0 : ℝ) else 2 * d i + 2 * d j) =
          (2 * d i + 2 * d j) - (if i = j then 4 * d i else 0) := by
      intro i j
      split_ifs with hij
      · subst hij; ring
      · ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin 6, ∑ _j : Fin 6, 2 * d i) = 12 * ∑ i : Fin 6, d i := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring
    have h2 : (∑ _i : Fin 6, ∑ j : Fin 6, 2 * d j) = 12 * ∑ j : Fin 6, d j := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring
    have h3 : (∑ i : Fin 6, ∑ j : Fin 6, if i = j then 4 * d i else 0) = 4 * ∑ i : Fin 6, d i := by
      simp [Finset.mul_sum]
    rw [h1, h2, h3]
    ring
  rw [hlhs, hrhs] at hoff
  linarith

/-- **Headline Theorem 1 (`sixStapleSum_normSq_ge_of_small_field`):**
    If all 6 plaquettes incident to central link `u` satisfy `1 - halfTr (u * S i) ≤ ε`,
    then `36 - 120 * ε ≤ (sixStapleSum S).normSq`. -/
theorem sixStapleSum_normSq_ge_of_small_field (u : SU2) (S : Fin 6 → SU2) {ε : ℝ}
    (hε : ∀ i : Fin 6, 1 - halfTr (u * S i) ≤ ε) :
    36 - 120 * ε ≤ (sixStapleSum S).normSq := by
  have hsum : ∑ i : Fin 6, (1 - halfTr (u * S i)) ≤ 6 * ε := by
    calc
      ∑ i : Fin 6, (1 - halfTr (u * S i)) ≤ ∑ _i : Fin 6, ε :=
        Finset.sum_le_sum fun i _ => hε i
      _ = 6 * ε := by simp
  have hmain := sixStapleSum_normSq_ge_of_sum_defect u S
  linarith

/-- **Headline Theorem 2 (`five_le_sixStapleFieldNorm_of_small_field`):**
    **Staple cancellation is mathematically impossible on the small-field event:**
    if all 6 incident plaquettes satisfy `1 - halfTr (u * S i) ≤ ε` with `ε ≤ 1 / 12`,
    then `5 ≤ sixStapleFieldNorm S` (indeed `26 ≤ (sixStapleSum S).normSq`). -/
theorem five_le_sixStapleFieldNorm_of_small_field (u : SU2) (S : Fin 6 → SU2) {ε : ℝ}
    (hε_le : ε ≤ 1 / 12) (hε : ∀ i : Fin 6, 1 - halfTr (u * S i) ≤ ε) :
    5 ≤ sixStapleFieldNorm S := by
  have hnsq : (25 : ℝ) ≤ (sixStapleSum S).normSq := by
    have h := sixStapleSum_normSq_ge_of_small_field u S hε
    linarith
  unfold sixStapleFieldNorm
  calc
    (5 : ℝ) = Real.sqrt (5 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ ≤ Real.sqrt (sixStapleSum S).normSq := Real.sqrt_le_sqrt (by linarith)

/-- Effective field lower bound `5 * β ≤ β * sixStapleFieldNorm S` on the small-field
    event `∀ i, 1 - halfTr (u * S i) ≤ 1 / 12` for all `0 ≤ β`. -/
theorem five_mul_beta_le_eff_field_of_small_field {β : ℝ} (hβ : 0 ≤ β)
    (u : SU2) (S : Fin 6 → SU2) {ε : ℝ}
    (hε_le : ε ≤ 1 / 12) (hε : ∀ i : Fin 6, 1 - halfTr (u * S i) ≤ ε) :
    5 * β ≤ β * sixStapleFieldNorm S := by
  have h5 := five_le_sixStapleFieldNorm_of_small_field u S hε_le hε
  nlinarith

/-- For `6 / 5 ≤ β`, the small-field event `∀ i, 1 - halfTr (u * S i) ≤ 1 / 12` implies
    `6 ≤ β * sixStapleFieldNorm S`, directly entering the semi-infinite ray bound of
    `SU2PhysicalWeakStapleBoundBridge`. -/
theorem six_le_eff_field_of_small_field {β : ℝ} (hβ : 6 / 5 ≤ β)
    (u : SU2) (S : Fin 6 → SU2) {ε : ℝ}
    (hε_le : ε ≤ 1 / 12) (hε : ∀ i : Fin 6, 1 - halfTr (u * S i) ≤ ε) :
    6 ≤ β * sixStapleFieldNorm S := by
  have h5β := five_mul_beta_le_eff_field_of_small_field (by linarith : (0 : ℝ) ≤ β) u S hε_le hε
  linarith

-- ============================================================================
-- Section 2: Unconditional Weak-Coupling Suppression of Staple Cancellation
-- ============================================================================

/-- **Set Inclusion (Contrapositive of Anti-Cancellation):**
    on any finite `SU(2)` lattice `L`, if `sixStapleFieldNorm (staples U) < 5`,
    then at least one of the 6 incident plaquettes must have defect `> 1 / 12`. -/
theorem stapleCancellation_subset_union_plaqDefect
    (L : FiniteLattice) (e : Fin L.E) (incPlaq : Fin 6 → Fin L.P)
    (staples : GaugeConfig L.E → Fin 6 → SU2)
    (hinc : ∀ U : GaugeConfig L.E, ∀ i : Fin 6,
      halfTr (plaqHolonomy L U (incPlaq i)) = halfTr (U e * staples U i)) :
    { U : GaugeConfig L.E | sixStapleFieldNorm (staples U) < 5 } ⊆
      ⋃ i : Fin 6, { U : GaugeConfig L.E | (1 / 12 : ℝ) < 1 - halfTr (plaqHolonomy L U (incPlaq i)) } := by
  intro U hU
  by_contra hnot
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at hnot
  have hsmall : ∀ i : Fin 6, 1 - halfTr (U e * staples U i) ≤ 1 / 12 := by
    intro i
    rw [← hinc U i]
    exact hnot i
  have h5 := five_le_sixStapleFieldNorm_of_small_field (U e) (staples U) le_rfl hsmall
  exact not_le.mpr hU h5

/-- **Headline Theorem 3 (`prob_staple_cancellation_le`):**
    **Unconditional Union Bound on Staple Cancellation under the Physical 4D `SU(2)`
    Wilson Measure:**
    for ANY finite `SU(2)` lattice `L`, ANY coupling `β : ℝ`, and ANY probability
    reference measure `μ_prod` on `GaugeConfig L.E`,
    `P_{wilsonMeasure β L μ_prod}(‖∑ S_i‖ < 5) ≤ ∑ i : Fin 6, P(1 - halfTr(U_{p_i}) > 1 / 12)`. -/
theorem prob_staple_cancellation_le
    (β : ℝ) (L : FiniteLattice) (μ_prod : Measure (GaugeConfig L.E))
    [IsProbabilityMeasure μ_prod]
    (e : Fin L.E) (incPlaq : Fin 6 → Fin L.P)
    (staples : GaugeConfig L.E → Fin 6 → SU2)
    (hinc : ∀ U : GaugeConfig L.E, ∀ i : Fin 6,
      halfTr (plaqHolonomy L U (incPlaq i)) = halfTr (U e * staples U i)) :
    (wilsonMeasure β L μ_prod
        { U : GaugeConfig L.E | sixStapleFieldNorm (staples U) < 5 }).toReal ≤
      ∑ i : Fin 6,
        (wilsonMeasure β L μ_prod
          { U : GaugeConfig L.E | (1 / 12 : ℝ) < 1 - halfTr (plaqHolonomy L U (incPlaq i)) }).toReal := by
  set μ := wilsonMeasure β L μ_prod
  have hsub := stapleCancellation_subset_union_plaqDefect L e incPlaq staples hinc
  have hmono :
      μ { U : GaugeConfig L.E | sixStapleFieldNorm (staples U) < 5 } ≤
        ∑ i : Fin 6, μ { U : GaugeConfig L.E |
          (1 / 12 : ℝ) < 1 - halfTr (plaqHolonomy L U (incPlaq i)) } := by
    calc
      μ { U : GaugeConfig L.E | sixStapleFieldNorm (staples U) < 5 }
          ≤ μ (⋃ i : Fin 6, { U : GaugeConfig L.E |
                (1 / 12 : ℝ) < 1 - halfTr (plaqHolonomy L U (incPlaq i)) }) :=
            measure_mono hsub
      _ ≤ ∑ i : Fin 6, μ { U : GaugeConfig L.E |
            (1 / 12 : ℝ) < 1 - halfTr (plaqHolonomy L U (incPlaq i)) } := by
            simpa using measure_biUnion_finset_le (μ := μ) (Finset.univ : Finset (Fin 6))
              (fun i : Fin 6 => { U : GaugeConfig L.E |
                (1 / 12 : ℝ) < 1 - halfTr (plaqHolonomy L U (incPlaq i)) })
  have hfin : ∀ i ∈ (Finset.univ : Finset (Fin 6)),
      μ { U : GaugeConfig L.E | (1 / 12 : ℝ) < 1 - halfTr (plaqHolonomy L U (incPlaq i)) } ≠ ⊤ :=
    fun _ _ => measure_ne_top μ _
  have hsum_ne_top :
      (∑ i : Fin 6, μ { U : GaugeConfig L.E |
        (1 / 12 : ℝ) < 1 - halfTr (plaqHolonomy L U (incPlaq i)) }) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr hfin
  have htoReal := ENNReal.toReal_mono hsum_ne_top hmono
  rwa [ENNReal.toReal_sum hfin] at htoReal

/-- **Volume-Uniform Exponential Decay of Staple Cancellation under a Single-Plaquette
    Chessboard Bound:**
    whenever every incident plaquette satisfies the volume-uniform weak-coupling bound
    `P(1 - halfTr(U_p) > 1 / 12) ≤ exp(-(β * c_p / 12 - κ))`, the unconditional
    probability of staple cancellation `sixStapleFieldNorm (staples U) < 5` is bounded by
    `6 * exp(-(β * c_p / 12 - κ))`, uniformly in lattice volume `L`. -/
theorem prob_staple_cancellation_exp_decay_of_chessboard
    (β c_p κ : ℝ) (L : FiniteLattice) (μ_prod : Measure (GaugeConfig L.E))
    [IsProbabilityMeasure μ_prod]
    (e : Fin L.E) (incPlaq : Fin 6 → Fin L.P)
    (staples : GaugeConfig L.E → Fin 6 → SU2)
    (hinc : ∀ U : GaugeConfig L.E, ∀ i : Fin 6,
      halfTr (plaqHolonomy L U (incPlaq i)) = halfTr (U e * staples U i))
    (hchess : ∀ i : Fin 6,
      (wilsonMeasure β L μ_prod
        { U : GaugeConfig L.E | (1 / 12 : ℝ) < 1 - halfTr (plaqHolonomy L U (incPlaq i)) }).toReal ≤
        Real.exp (-(β * c_p / 12 - κ))) :
    (wilsonMeasure β L μ_prod
        { U : GaugeConfig L.E | sixStapleFieldNorm (staples U) < 5 }).toReal ≤
      6 * Real.exp (-(β * c_p / 12 - κ)) := by
  calc
    (wilsonMeasure β L μ_prod
        { U : GaugeConfig L.E | sixStapleFieldNorm (staples U) < 5 }).toReal
        ≤ ∑ i : Fin 6,
            (wilsonMeasure β L μ_prod
              { U : GaugeConfig L.E |
                (1 / 12 : ℝ) < 1 - halfTr (plaqHolonomy L U (incPlaq i)) }).toReal :=
          prob_staple_cancellation_le β L μ_prod e incPlaq staples hinc
    _ ≤ ∑ _i : Fin 6, Real.exp (-(β * c_p / 12 - κ)) :=
          Finset.sum_le_sum fun i _ => hchess i
    _ = 6 * Real.exp (-(β * c_p / 12 - κ)) := by simp

/-- The volume-uniform staple-cancellation bound `6 * exp(-(β * c_p / 12 - κ))` decays
    exponentially to `0` as `β → ∞` for any `c_p > 0` and `κ : ℝ`. -/
theorem tendsto_staple_cancellation_exp_bound_zero {c_p : ℝ} (hc : 0 < c_p) (κ : ℝ) :
    Tendsto (fun β : ℝ => 6 * Real.exp (-(β * c_p / 12 - κ))) atTop (nhds 0) := by
  have harg : Tendsto (fun β : ℝ => -(β * c_p / 12 - κ)) atTop atBot := by
    have hlin : Tendsto (fun β : ℝ => β * (c_p / 12)) atTop atTop :=
      Tendsto.atTop_mul_const (by positivity) tendsto_id
    have hsub : Tendsto (fun β : ℝ => β * (c_p / 12) - κ) atTop atTop :=
      hlin.atTop_add tendsto_const_nhds
    have hneg : Tendsto (fun β : ℝ => -(β * (c_p / 12) - κ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hsub
    simpa [mul_div_assoc] using hneg
  have hexp : Tendsto (fun β : ℝ => Real.exp (-(β * c_p / 12 - κ))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp harg
  simpa using hexp.const_mul (6 : ℝ)

-- ============================================================================
-- Section 3: Direct Continuous Exponential Tail on the Tilted `S³` Measure
-- ============================================================================

/-- Exact semicircle normalization `∫_{-1}^1 √(1 - x²) dx = π / 2`, extracted directly
    from `hasWeylSemicircleLaw_s3HypersphericalMeasure`. -/
lemma integral_sqrt_one_sub_sq_eq_pi_div_two :
    ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) = Real.pi / 2 := by
  have h := hasWeylSemicircleLaw_s3HypersphericalMeasure (fun _ : ℝ => (1 : ℝ)) continuous_const
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul] at h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmul : (Real.pi / 2) * 1 = (Real.pi / 2) * ((2 / Real.pi) * ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2)) :=
    congrArg (fun t => (Real.pi / 2) * t) h
  have hsimp : (Real.pi / 2) * (2 / Real.pi) = 1 := by field_simp [hpi]
  rw [mul_one, ← mul_assoc, hsimp, one_mul] at hmul
  exact hmul.symm

/-- **Headline Theorem 4 (`s3_defect_prob_exp_tail`):**
    **Direct Continuous Exponential Tail Bound on the Tilted `S³` Measure:**
    for ALL `z ≥ 0` and ALL `δ ∈ (0, 1]`,
    `s3DefectMass z (1 - δ) / s3Moment z 0 ≤ (4 * Real.pi / (δ * Real.sqrt δ)) * Real.exp (-z * δ / 2)`. -/
theorem s3_defect_prob_exp_tail {z δ : ℝ} (hz : 0 ≤ z) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    s3DefectMass z (1 - δ) / s3Moment z 0 ≤
      (4 * Real.pi / (δ * Real.sqrt δ)) * Real.exp (-z * δ / 2) := by
  have hcont_sq : Continuous (fun x : ℝ => Real.sqrt (1 - x ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  -- Upper bound on numerator: `s3DefectMass z (1 - δ) ≤ exp(z * (1 - δ)) * (π / 2)`
  have hnum : s3DefectMass z (1 - δ) ≤ Real.exp (z * (1 - δ)) * (Real.pi / 2) := by
    unfold s3DefectMass
    have h1 :
        ∫ x in (-1 : ℝ)..(1 - δ), s3Weight z x ≤
          ∫ x in (-1 : ℝ)..(1 - δ), Real.exp (z * (1 - δ)) * Real.sqrt (1 - x ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((s3Weight_continuous z).intervalIntegrable (-1) (1 - δ))
        ((continuous_const.mul hcont_sq).intervalIntegrable (-1) (1 - δ)) fun x hx => ?_
      unfold s3Weight
      have hexp : Real.exp (z * x) ≤ Real.exp (z * (1 - δ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hz)
      exact mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _)
    have h2 :
        ∫ x in (-1 : ℝ)..(1 - δ), Real.sqrt (1 - x ^ 2) ≤
          ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) := by
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hcont_sq.intervalIntegrable (μ := volume) (-1) (1 - δ))
        (hcont_sq.intervalIntegrable (μ := volume) (1 - δ) 1)
      have htail_nn : 0 ≤ ∫ x in (1 - δ : ℝ)..1, Real.sqrt (1 - x ^ 2) :=
        intervalIntegral.integral_nonneg (by linarith) fun x _ => Real.sqrt_nonneg _
      linarith
    rw [intervalIntegral.integral_const_mul] at h1
    rw [integral_sqrt_one_sub_sq_eq_pi_div_two] at h2
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
  -- Lower bound on denominator: `exp(z * (1 - δ / 2)) * (δ * √δ / 8) ≤ s3Moment z 0`
  have hden : Real.exp (z * (1 - δ / 2)) * ((δ * Real.sqrt δ) / 8) ≤ s3Moment z 0 := by
    have hrew : s3Moment z 0 = ∫ x in (-1 : ℝ)..1, s3Weight z x := by
      simp [s3Moment]
    rw [hrew]
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals
      ((s3Weight_continuous z).intervalIntegrable (μ := volume) (-1) (1 - δ / 2))
      ((s3Weight_continuous z).intervalIntegrable (μ := volume) (1 - δ / 2) 1)
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals
      ((s3Weight_continuous z).intervalIntegrable (μ := volume) (1 - δ / 2) (1 - δ / 4))
      ((s3Weight_continuous z).intervalIntegrable (μ := volume) (1 - δ / 4) 1)
    have hleft_nn : 0 ≤ ∫ x in (-1 : ℝ)..(1 - δ / 2), s3Weight z x :=
      intervalIntegral.integral_nonneg (by linarith) fun x _ => s3Weight_nonneg z x
    have hright_nn : 0 ≤ ∫ x in (1 - δ / 4 : ℝ)..1, s3Weight z x :=
      intervalIntegral.integral_nonneg (by linarith) fun x _ => s3Weight_nonneg z x
    have hmid :
        Real.exp (z * (1 - δ / 2)) * ((δ * Real.sqrt δ) / 8) ≤
          ∫ x in (1 - δ / 2 : ℝ)..(1 - δ / 4), s3Weight z x := by
      have hconst :
          ∫ _x in (1 - δ / 2 : ℝ)..(1 - δ / 4), (Real.exp (z * (1 - δ / 2)) * (Real.sqrt δ / 2)) =
            Real.exp (z * (1 - δ / 2)) * ((δ * Real.sqrt δ) / 8) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith)
        intervalIntegrable_const ((s3Weight_continuous z).intervalIntegrable _ _) fun x hx => ?_
      unfold s3Weight
      have hexp : Real.exp (z * (1 - δ / 2)) ≤ Real.exp (z * x) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.1 hz)
      have h1mx : δ / 4 ≤ 1 - x := by linarith [hx.2]
      have h1px : 1 ≤ 1 + x := by linarith [hx.1]
      have hprod : δ / 4 ≤ 1 - x ^ 2 := by
        have hfac : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
        rw [hfac]
        nlinarith
      have hsq_eq : Real.sqrt δ / 2 = Real.sqrt (δ / 4) := by
        rw [Real.sqrt_div hδ0.le]
        have h4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        rw [h4]
      have hsq : Real.sqrt δ / 2 ≤ Real.sqrt (1 - x ^ 2) := by
        rw [hsq_eq]
        exact Real.sqrt_le_sqrt hprod
      exact mul_le_mul hexp hsq (by positivity) (Real.exp_pos _).le
    linarith
  -- Combine numerator and denominator bounds
  have hden_pos : 0 < Real.exp (z * (1 - δ / 2)) * ((δ * Real.sqrt δ) / 8) := by
    positivity
  have hratio :
      s3DefectMass z (1 - δ) / s3Moment z 0 ≤
        (Real.exp (z * (1 - δ)) * (Real.pi / 2)) /
          (Real.exp (z * (1 - δ / 2)) * ((δ * Real.sqrt δ) / 8)) := by
    calc
      s3DefectMass z (1 - δ) / s3Moment z 0
          ≤ (Real.exp (z * (1 - δ)) * (Real.pi / 2)) / s3Moment z 0 :=
            div_le_div_of_nonneg_right hnum (s3Moment_zero_pos z).le
      _ ≤ (Real.exp (z * (1 - δ)) * (Real.pi / 2)) /
            (Real.exp (z * (1 - δ / 2)) * ((δ * Real.sqrt δ) / 8)) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden
  have hEq :
      (Real.exp (z * (1 - δ)) * (Real.pi / 2)) /
          (Real.exp (z * (1 - δ / 2)) * ((δ * Real.sqrt δ) / 8)) =
        (4 * Real.pi / (δ * Real.sqrt δ)) * Real.exp (-z * δ / 2) := by
    have hexp_ratio :
        Real.exp (z * (1 - δ)) / Real.exp (z * (1 - δ / 2)) = Real.exp (-z * δ / 2) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    have hδsq_ne : δ * Real.sqrt δ ≠ 0 := by positivity
    have hexp_ne : Real.exp (z * (1 - δ / 2)) ≠ 0 := (Real.exp_pos _).ne'
    calc
      (Real.exp (z * (1 - δ)) * (Real.pi / 2)) /
          (Real.exp (z * (1 - δ / 2)) * ((δ * Real.sqrt δ) / 8))
          = ((Real.pi / 2) / ((δ * Real.sqrt δ) / 8)) *
              (Real.exp (z * (1 - δ)) / Real.exp (z * (1 - δ / 2))) := by
            field_simp [hδsq_ne, hexp_ne]
      _ = (4 * Real.pi / (δ * Real.sqrt δ)) * Real.exp (-z * δ / 2) := by
            rw [hexp_ratio]
            congr 1
            field_simp [hδsq_ne]
            ring
  rwa [hEq] at hratio

/-- Direct conditional `SU(2)` 6-staple exponential tail bound for ALL `β ≥ 0`,
    `sixStapleSum S ≠ 0`, and `δ ∈ (0, 1]`. -/
theorem su2_cond_defect_prob_exp_tail
    (μH : Measure SU2) [IsFiniteMeasure μH] [μH.IsMulRightInvariant]
    (hLaw : HasWeylSemicircleLaw μH)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (S : Fin 6 → SU2) (hW : sixStapleSum S ≠ 0) :
    su2CondDefectProb β S hW μH (1 - δ) ≤
      (4 * Real.pi / (δ * Real.sqrt δ)) * Real.exp (-(β * sixStapleFieldNorm S) * δ / 2) := by
  rw [su2CondDefectProb_eq_s3_ratio μH hLaw β S hW (1 - δ) ⟨by linarith, by linarith⟩]
  exact s3_defect_prob_exp_tail (mul_nonneg hβ (sixStapleFieldNorm_bounds S).1) hδ0 hδ1

-- ============================================================================
-- Section 4: Unconditional Weak-Coupling Single-Link Defect Bound on the
--            Full Interacting 4D `SU(2)` Wilson Measure
-- ============================================================================

/-- Product Haar probability measure on the split configuration space
    `SU2 × GaugeConfig sp.E_bdy × GaugeConfig sp.E_ext`. -/
noncomputable def splitProdHaar (sp : SixStapleExternalSplit) (μH : Measure SU2) :
    Measure (SU2 × GaugeConfig sp.E_bdy × GaugeConfig sp.E_ext) :=
  μH.prod ((prodHaarMeasure sp.E_bdy μH).prod (prodHaarMeasure sp.E_ext μH))

instance isProbabilityMeasure_splitProdHaar (sp : SixStapleExternalSplit)
    (μH : Measure SU2) [IsProbabilityMeasure μH] :
    IsProbabilityMeasure (splitProdHaar sp μH) := by
  unfold splitProdHaar
  infer_instance

lemma continuous_jointWilsonAction_uncurry (sp : SixStapleExternalSplit) (β : ℝ) :
    Continuous (fun q : SU2 × GaugeConfig sp.E_bdy × GaugeConfig sp.E_ext =>
      jointWilsonAction sp β q.1 q.2.1 q.2.2) := by
  unfold jointWilsonAction
  refine Continuous.add ?_ ?_
  · refine continuous_const.mul ?_
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact continuous_halfTr.comp
      (continuous_fst.mul ((sp.continuous_staples i).comp (continuous_fst.comp continuous_snd)))
  · exact (continuous_extAction_uncurry sp β).comp continuous_snd

lemma jointWilsonAction_abs_le (sp : SixStapleExternalSplit) (β : ℝ)
    (u : SU2) (U_bdy : GaugeConfig sp.E_bdy) (U_ext : GaugeConfig sp.E_ext) :
    |jointWilsonAction sp β u U_bdy U_ext| ≤ |β| * (6 + (sp.P_ext : ℝ)) := by
  unfold jointWilsonAction
  have h1 : |β * ∑ i : Fin 6, halfTr (u * sp.staples U_bdy i)| ≤ |β| * 6 := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
    calc
      |∑ i : Fin 6, halfTr (u * sp.staples U_bdy i)|
          ≤ ∑ i : Fin 6, |halfTr (u * sp.staples U_bdy i)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 6, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => abs_le.mpr (halfTr_mem_Icc _)
      _ = 6 := by simp
  have h2 := extAction_abs_le sp β U_bdy U_ext
  have htri := abs_add_le (β * ∑ i : Fin 6, halfTr (u * sp.staples U_bdy i))
    (extAction sp β U_bdy U_ext)
  linarith

lemma exp_jointWilsonAction_bounds (sp : SixStapleExternalSplit) (β : ℝ)
    (u : SU2) (U_bdy : GaugeConfig sp.E_bdy) (U_ext : GaugeConfig sp.E_ext) :
    Real.exp (-|β| * (6 + (sp.P_ext : ℝ))) ≤ Real.exp (jointWilsonAction sp β u U_bdy U_ext) ∧
      Real.exp (jointWilsonAction sp β u U_bdy U_ext) ≤ Real.exp (|β| * (6 + (sp.P_ext : ℝ))) := by
  have h := abs_le.mp (jointWilsonAction_abs_le sp β u U_bdy U_ext)
  constructor
  · exact Real.exp_le_exp.mpr (by linarith [h.1])
  · exact Real.exp_le_exp.mpr h.2

/-- Partition function of the full split finite-volume 4D `SU(2)` Wilson measure. -/
noncomputable def jointWilsonZ (sp : SixStapleExternalSplit) (β : ℝ)
    (μH : Measure SU2) : ℝ :=
  ∫ q, Real.exp (jointWilsonAction sp β q.1 q.2.1 q.2.2) ∂(splitProdHaar sp μH)

lemma integrable_exp_jointWilsonAction (sp : SixStapleExternalSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] :
    Integrable (fun q : SU2 × GaugeConfig sp.E_bdy × GaugeConfig sp.E_ext =>
      Real.exp (jointWilsonAction sp β q.1 q.2.1 q.2.2)) (splitProdHaar sp μH) := by
  refine Integrable.of_bound
    (Real.continuous_exp.comp (continuous_jointWilsonAction_uncurry sp β)).measurable.aestronglyMeasurable
    (Real.exp (|β| * (6 + (sp.P_ext : ℝ)))) (Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (exp_jointWilsonAction_bounds sp β q.1 q.2.1 q.2.2).2

theorem jointWilsonZ_pos (sp : SixStapleExternalSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] :
    0 < jointWilsonZ sp β μH := by
  have hle : Real.exp (-|β| * (6 + (sp.P_ext : ℝ))) ≤ jointWilsonZ sp β μH := by
    have h := integral_mono (integrable_const _) (integrable_exp_jointWilsonAction sp β μH)
      (fun q => (exp_jointWilsonAction_bounds sp β q.1 q.2.1 q.2.2).1)
    simpa [jointWilsonZ, integral_const, probReal_univ] using h
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- Normalized full-lattice finite-volume physical 4D `SU(2)` Wilson probability measure
    on `SU2 × GaugeConfig sp.E_bdy × GaugeConfig sp.E_ext`. -/
noncomputable def jointWilsonMeasure (sp : SixStapleExternalSplit) (β : ℝ)
    (μH : Measure SU2) :
    Measure (SU2 × GaugeConfig sp.E_bdy × GaugeConfig sp.E_ext) :=
  (ENNReal.ofReal (jointWilsonZ sp β μH))⁻¹ •
    (splitProdHaar sp μH).withDensity
      (fun q => ENNReal.ofReal (Real.exp (jointWilsonAction sp β q.1 q.2.1 q.2.2)))

instance isProbabilityMeasure_jointWilsonMeasure (sp : SixStapleExternalSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] :
    IsProbabilityMeasure (jointWilsonMeasure sp β μH) := by
  constructor
  unfold jointWilsonMeasure
  simp only [Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_jointWilsonAction sp β μH)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  change (ENNReal.ofReal (jointWilsonZ sp β μH))⁻¹ * ENNReal.ofReal (jointWilsonZ sp β μH) = 1
  have hZpos := jointWilsonZ_pos sp β μH
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZpos).ne' ENNReal.ofReal_ne_top

/-- Manifestly measurable, gauge-invariant single-link alignment defect event at
    threshold `τ`:
    `∑ i : Fin 6, halfTr (u * S_i) ≤ τ * ‖∑ S_i‖`.
    Whenever `sixStapleSum S ≠ 0`, this is identically equivalent to
    `halfTr (u * polarUnit (sixStapleSum S) hW) ≤ τ`. -/
def linkDefectEvent (sp : SixStapleExternalSplit) (τ : ℝ) :
    Set (SU2 × GaugeConfig sp.E_bdy × GaugeConfig sp.E_ext) :=
  { q | ∑ i : Fin 6, halfTr (q.1 * sp.staples q.2.1 i) ≤
      τ * sixStapleFieldNorm (sp.staples q.2.1) }

/-- Staple-cancellation event `sixStapleFieldNorm (sp.staples U_bdy) < 5`. -/
def stapleCancelEvent (sp : SixStapleExternalSplit) :
    Set (SU2 × GaugeConfig sp.E_bdy × GaugeConfig sp.E_ext) :=
  { q | sixStapleFieldNorm (sp.staples q.2.1) < 5 }

/-- Central plaquette defect event `ε < 1 - halfTr (u * sp.staples U_bdy i)`. -/
def centralPlaqDefectEvent (sp : SixStapleExternalSplit) (i : Fin 6) (ε : ℝ) :
    Set (SU2 × GaugeConfig sp.E_bdy × GaugeConfig sp.E_ext) :=
  { q | ε < 1 - halfTr (q.1 * sp.staples q.2.1 i) }

lemma measurableSet_linkDefectEvent (sp : SixStapleExternalSplit) (τ : ℝ) :
    MeasurableSet (linkDefectEvent sp τ) := by
  have h1 : Continuous (fun q : SU2 × GaugeConfig sp.E_bdy × GaugeConfig sp.E_ext =>
      ∑ i : Fin 6, halfTr (q.1 * sp.staples q.2.1 i)) :=
    continuous_finsetSum Finset.univ fun i _ =>
      continuous_halfTr.comp
        (continuous_fst.mul ((sp.continuous_staples i).comp (continuous_fst.comp continuous_snd)))
  have h2 : Continuous (fun q : SU2 × GaugeConfig sp.E_bdy × GaugeConfig sp.E_ext =>
      τ * sixStapleFieldNorm (sp.staples q.2.1)) :=
    continuous_const.mul
      (continuous_sixStapleFieldNorm.comp
        ((continuous_pi sp.continuous_staples).comp (continuous_fst.comp continuous_snd)))
  exact isClosed_le h1 h2 |>.measurableSet

lemma measurableSet_stapleCancelEvent (sp : SixStapleExternalSplit) :
    MeasurableSet (stapleCancelEvent sp) := by
  have h : Continuous (fun q : SU2 × GaugeConfig sp.E_bdy × GaugeConfig sp.E_ext =>
      sixStapleFieldNorm (sp.staples q.2.1)) :=
    continuous_sixStapleFieldNorm.comp
      ((continuous_pi sp.continuous_staples).comp (continuous_fst.comp continuous_snd))
  exact (isOpen_Iio.preimage h).measurableSet

/-- Exact equivalence between `linkDefectEvent sp τ` and the polar-unit alignment
    inequality `halfTr (u * polarUnit W hW) ≤ τ` whenever `sixStapleSum S ≠ 0`. -/
lemma mem_linkDefectEvent_iff_polar (sp : SixStapleExternalSplit) (τ : ℝ)
    (u : SU2) (U_bdy : GaugeConfig sp.E_bdy) (U_ext : GaugeConfig sp.E_ext)
    (hW : sixStapleSum (sp.staples U_bdy) ≠ 0) :
    (u, U_bdy, U_ext) ∈ linkDefectEvent sp τ ↔
      halfTr (u * polarUnit (sixStapleSum (sp.staples U_bdy)) hW) ≤ τ := by
  have hfn_pos : 0 < sixStapleFieldNorm (sp.staples U_bdy) := by
    unfold sixStapleFieldNorm
    refine Real.sqrt_pos.mpr ?_
    exact lt_of_le_of_ne Quaternion.normSq_nonneg
      (Ne.symm fun h0 => hW (Quaternion.normSq_eq_zero.mp h0))
  change ∑ i : Fin 6, halfTr (u * sp.staples U_bdy i) ≤
      τ * sixStapleFieldNorm (sp.staples U_bdy) ↔ _
  rw [sixStaple_action_eq_polar u (sp.staples U_bdy) hW, mul_comm τ]
  exact mul_le_mul_iff_right₀ hfn_pos

/-- Evaluation of `(jointWilsonMeasure sp β μH E).toReal` as a normalized Bochner
    integral for any measurable event `E`. -/
lemma jointWilsonMeasure_toReal_eq (sp : SixStapleExternalSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    {E : Set (SU2 × GaugeConfig sp.E_bdy × GaugeConfig sp.E_ext)}
    (hE : MeasurableSet E) :
    (jointWilsonMeasure sp β μH E).toReal =
      (jointWilsonZ sp β μH)⁻¹ *
        ∫ q, E.indicator (fun _ => (1 : ℝ)) q *
          Real.exp (jointWilsonAction sp β q.1 q.2.1 q.2.2) ∂(splitProdHaar sp μH) := by
  have hZpos := jointWilsonZ_pos sp β μH
  unfold jointWilsonMeasure
  simp only [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hE]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZpos.le]
  congr 1
  have hint_E : Integrable (fun q => E.indicator (fun _ => (1 : ℝ)) q *
      Real.exp (jointWilsonAction sp β q.1 q.2.1 q.2.2)) (splitProdHaar sp μH) := by
    have hrew : (fun q => E.indicator (fun _ => (1 : ℝ)) q *
        Real.exp (jointWilsonAction sp β q.1 q.2.1 q.2.2)) =
        E.indicator (fun q => Real.exp (jointWilsonAction sp β q.1 q.2.1 q.2.2)) := by
      funext q
      by_cases hq : q ∈ E <;> simp [hq]
    rw [hrew]
    exact (integrable_exp_jointWilsonAction sp β μH).indicator hE
  have hrew_int :
      ∫ q, E.indicator (fun _ => (1 : ℝ)) q *
          Real.exp (jointWilsonAction sp β q.1 q.2.1 q.2.2) ∂(splitProdHaar sp μH) =
        ∫ q in E, Real.exp (jointWilsonAction sp β q.1 q.2.1 q.2.2) ∂(splitProdHaar sp μH) := by
    have hrew : (fun q => E.indicator (fun _ => (1 : ℝ)) q *
        Real.exp (jointWilsonAction sp β q.1 q.2.1 q.2.2)) =
        E.indicator (fun q => Real.exp (jointWilsonAction sp β q.1 q.2.1 q.2.2)) := by
      funext q
      by_cases hq : q ∈ E <;> simp [hq]
    rw [hrew, integral_indicator hE]
  rw [hrew_int, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_jointWilsonAction sp β μH).integrableOn
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  exact ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le)

/-- Union bound on `stapleCancelEvent sp` under `jointWilsonMeasure sp β μH`. -/
theorem jointWilsonMeasure_stapleCancel_le (sp : SixStapleExternalSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] :
    (jointWilsonMeasure sp β μH (stapleCancelEvent sp)).toReal ≤
      ∑ i : Fin 6, (jointWilsonMeasure sp β μH (centralPlaqDefectEvent sp i (1 / 12))).toReal := by
  set μ := jointWilsonMeasure sp β μH
  have hsub : stapleCancelEvent sp ⊆ ⋃ i : Fin 6, centralPlaqDefectEvent sp i (1 / 12) := by
    intro q hq
    by_contra hnot
    simp only [Set.mem_iUnion, centralPlaqDefectEvent, Set.mem_setOf_eq, not_exists, not_lt] at hnot
    have h5 := five_le_sixStapleFieldNorm_of_small_field q.1 (sp.staples q.2.1) le_rfl hnot
    exact not_le.mpr hq h5
  have hmono : μ (stapleCancelEvent sp) ≤
      ∑ i : Fin 6, μ (centralPlaqDefectEvent sp i (1 / 12)) := by
    calc
      μ (stapleCancelEvent sp) ≤ μ (⋃ i : Fin 6, centralPlaqDefectEvent sp i (1 / 12)) :=
        measure_mono hsub
      _ ≤ ∑ i : Fin 6, μ (centralPlaqDefectEvent sp i (1 / 12)) := by
        simpa using measure_biUnion_finset_le (μ := μ) (Finset.univ : Finset (Fin 6))
          (fun i : Fin 6 => centralPlaqDefectEvent sp i (1 / 12))
  have hfin : ∀ i ∈ (Finset.univ : Finset (Fin 6)),
      μ (centralPlaqDefectEvent sp i (1 / 12)) ≠ ⊤ :=
    fun _ _ => measure_ne_top μ _
  have htoReal := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) hmono
  rwa [ENNReal.toReal_sum hfin] at htoReal

lemma integral_exp_jointWilsonAction_u_pos (sp : SixStapleExternalSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (U_bdy : GaugeConfig sp.E_bdy) (U_ext : GaugeConfig sp.E_ext) :
    0 < ∫ u, Real.exp (jointWilsonAction sp β u U_bdy U_ext) ∂μH := by
  have hcont_u : Continuous (fun u : SU2 => Real.exp (jointWilsonAction sp β u U_bdy U_ext)) := by
    unfold jointWilsonAction
    refine Real.continuous_exp.comp ((continuous_const.mul ?_).add continuous_const)
    exact continuous_finsetSum Finset.univ fun i _ =>
      continuous_halfTr.comp (continuous_id.mul continuous_const)
  have hint_u : Integrable (fun u : SU2 => Real.exp (jointWilsonAction sp β u U_bdy U_ext)) μH := by
    refine Integrable.of_bound hcont_u.measurable.aestronglyMeasurable
      (Real.exp (|β| * (6 + (sp.P_ext : ℝ)))) (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (exp_jointWilsonAction_bounds sp β u U_bdy U_ext).2
  have hlo := integral_mono (integrable_const (Real.exp (-|β| * (6 + (sp.P_ext : ℝ)))))
    hint_u (fun u => (exp_jointWilsonAction_bounds sp β u U_bdy U_ext).1)
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hlo
  exact lt_of_lt_of_le (Real.exp_pos _) hlo

/-- **Exact Fubini Disintegration of the Full-Lattice Unconditional Single-Link Defect:**
    splits `linkDefectEvent sp τ` into the staple-cancellation event `sixStapleFieldNorm < 5`
    and its complement `5 ≤ sixStapleFieldNorm`, integrating out the central link `u` first
    on the complement via `su2_lattice_conditional_defect_prob_eq_six_staple`. -/
theorem jointWilsonMeasure_linkDefect_le_cancel_add_cond
    (sp : SixStapleExternalSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] [μH.IsMulRightInvariant]
    (hLaw : HasWeylSemicircleLaw μH)
    {τ p_good : ℝ} (hτ : τ ∈ Icc (-1 : ℝ) 1) (hp_nn : 0 ≤ p_good)
    (hp_good : ∀ U_bdy : GaugeConfig sp.E_bdy,
      5 ≤ sixStapleFieldNorm (sp.staples U_bdy) →
        s3DefectMass (β * sixStapleFieldNorm (sp.staples U_bdy)) τ /
          s3Moment (β * sixStapleFieldNorm (sp.staples U_bdy)) 0 ≤ p_good) :
    (jointWilsonMeasure sp β μH (linkDefectEvent sp τ)).toReal ≤
      (jointWilsonMeasure sp β μH (stapleCancelEvent sp)).toReal + p_good := by
  set μ := jointWilsonMeasure sp β μH
  set E := linkDefectEvent sp τ
  set B := stapleCancelEvent sp
  set G := Bᶜ
  have hE_meas : MeasurableSet E := measurableSet_linkDefectEvent sp τ
  have hB_meas : MeasurableSet B := measurableSet_stapleCancelEvent sp
  have hEG_meas : MeasurableSet (E ∩ G) := hE_meas.inter hB_meas.compl
  -- Step 1: `μ(E) ≤ μ(B) + μ(E ∩ G)`
  have hsplit : (μ E).toReal ≤ (μ B).toReal + (μ (E ∩ G)).toReal := by
    have hsub : E ⊆ B ∪ (E ∩ G) := by
      intro q hq
      by_cases hB : q ∈ B
      · exact Or.inl hB
      · exact Or.inr ⟨hq, hB⟩
    have hle : μ E ≤ μ B + μ (E ∩ G) :=
      le_trans (measure_mono hsub) (measure_union_le B (E ∩ G))
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ B, measure_ne_top μ _⟩) hle
    rwa [ENNReal.toReal_add (measure_ne_top μ B) (measure_ne_top μ _)] at hto
  -- Step 2: Bound `(μ (E ∩ G)).toReal ≤ p_good` via Fubini (`integral_prod_symm`)
  have hgood : (μ (E ∩ G)).toReal ≤ p_good := by
    rw [jointWilsonMeasure_toReal_eq sp β μH hEG_meas]
    set ν := (prodHaarMeasure sp.E_bdy μH).prod (prodHaarMeasure sp.E_ext μH)
    have hint_EG : Integrable (fun q : SU2 × GaugeConfig sp.E_bdy × GaugeConfig sp.E_ext =>
        (E ∩ G).indicator (fun _ => (1 : ℝ)) q *
          Real.exp (jointWilsonAction sp β q.1 q.2.1 q.2.2)) (μH.prod ν) := by
      have hrew : (fun q => (E ∩ G).indicator (fun _ => (1 : ℝ)) q *
          Real.exp (jointWilsonAction sp β q.1 q.2.1 q.2.2)) =
          (E ∩ G).indicator (fun q => Real.exp (jointWilsonAction sp β q.1 q.2.1 q.2.2)) := by
        funext q
        by_cases hq : q ∈ E ∩ G <;> simp [hq]
      rw [hrew]
      exact (integrable_exp_jointWilsonAction sp β μH).indicator hEG_meas
    have hint_W : Integrable (fun q : SU2 × GaugeConfig sp.E_bdy × GaugeConfig sp.E_ext =>
        Real.exp (jointWilsonAction sp β q.1 q.2.1 q.2.2)) (μH.prod ν) :=
      integrable_exp_jointWilsonAction sp β μH
    have hfub_EG := MeasureTheory.integral_prod_symm
      (μ := μH) (ν := ν) _ hint_EG
    have hfub_W := MeasureTheory.integral_prod_symm
      (μ := μH) (ν := ν) _ hint_W
    have hinner : ∀ y : GaugeConfig sp.E_bdy × GaugeConfig sp.E_ext,
        (∫ u, (E ∩ G).indicator (fun _ => (1 : ℝ)) (u, y) *
            Real.exp (jointWilsonAction sp β u y.1 y.2) ∂μH) ≤
          p_good * ∫ u, Real.exp (jointWilsonAction sp β u y.1 y.2) ∂μH := by
      intro y
      by_cases h5 : 5 ≤ sixStapleFieldNorm (sp.staples y.1)
      · have hW : sixStapleSum (sp.staples y.1) ≠ 0 := by
          intro h0
          have hfn : sixStapleFieldNorm (sp.staples y.1) = 0 := by
            unfold sixStapleFieldNorm
            rw [h0]
            simp
          linarith
        have hden_pos : 0 < ∫ u, Real.exp (jointWilsonAction sp β u y.1 y.2) ∂μH :=
          integral_exp_jointWilsonAction_u_pos sp β μH y.1 y.2
        have hfun :
            (fun u : SU2 => (E ∩ G).indicator (fun _ => (1 : ℝ)) (u, y) *
                Real.exp (jointWilsonAction sp β u y.1 y.2)) =
              fun u : SU2 =>
                (if halfTr (u * polarUnit (sixStapleSum (sp.staples y.1)) hW) ≤ τ then (1 : ℝ) else 0) *
                  Real.exp (jointWilsonAction sp β u y.1 y.2) := by
          funext u
          have hnotB : (u, y) ∈ G := by
            change ¬ sixStapleFieldNorm (sp.staples y.1) < 5
            exact not_lt.mpr h5
          have hiff := mem_linkDefectEvent_iff_polar sp τ u y.1 y.2 hW
          by_cases hpol : halfTr (u * polarUnit (sixStapleSum (sp.staples y.1)) hW) ≤ τ
          · have hmem : (u, y) ∈ E ∩ G := ⟨hiff.mpr hpol, hnotB⟩
            simp [hmem, hpol]
          · have hnotmem : (u, y) ∉ E ∩ G := fun h => hpol (hiff.mp h.1)
            simp [hnotmem, hpol]
        rw [hfun]
        have hratio :
            (∫ u, (if halfTr (u * polarUnit (sixStapleSum (sp.staples y.1)) hW) ≤ τ then (1 : ℝ) else 0) *
                Real.exp (jointWilsonAction sp β u y.1 y.2) ∂μH) /
              (∫ u, Real.exp (jointWilsonAction sp β u y.1 y.2) ∂μH) ≤ p_good := by
          change su2LatticeCondDefectProb sp β y.1 y.2 hW μH τ ≤ p_good
          rw [su2_lattice_conditional_defect_prob_eq_six_staple,
            su2CondDefectProb_eq_s3_ratio μH hLaw β (sp.staples y.1) hW τ hτ]
          exact hp_good y.1 h5
        exact (div_le_iff₀ hden_pos).mp hratio
      · have hzero :
            (fun u : SU2 => (E ∩ G).indicator (fun _ => (1 : ℝ)) (u, y) *
                Real.exp (jointWilsonAction sp β u y.1 y.2)) = fun _ => 0 := by
          funext u
          have hB : (u, y) ∈ B := not_le.mp h5
          have hnot : (u, y) ∉ E ∩ G := fun h => h.2 hB
          simp [hnot]
        rw [hzero, integral_zero]
        exact mul_nonneg hp_nn (integral_nonneg fun _ => (Real.exp_pos _).le)
    have hint_int_EG : Integrable (fun y : GaugeConfig sp.E_bdy × GaugeConfig sp.E_ext =>
        ∫ u, (E ∩ G).indicator (fun _ => (1 : ℝ)) (u, y) *
          Real.exp (jointWilsonAction sp β u y.1 y.2) ∂μH) ν :=
      hint_EG.integral_prod_right
    have hint_int_W : Integrable (fun y : GaugeConfig sp.E_bdy × GaugeConfig sp.E_ext =>
        p_good * ∫ u, Real.exp (jointWilsonAction sp β u y.1 y.2) ∂μH) ν :=
      (hint_W.integral_prod_right).const_mul p_good
    have hnum_le :
        ∫ q, (E ∩ G).indicator (fun _ => (1 : ℝ)) q *
            Real.exp (jointWilsonAction sp β q.1 q.2.1 q.2.2) ∂(splitProdHaar sp μH) ≤
          p_good * jointWilsonZ sp β μH := by
      change ∫ q, (E ∩ G).indicator (fun _ => (1 : ℝ)) q *
          Real.exp (jointWilsonAction sp β q.1 q.2.1 q.2.2) ∂(μH.prod ν) ≤ _
      rw [hfub_EG]
      calc
        ∫ y, (∫ u, (E ∩ G).indicator (fun _ => (1 : ℝ)) (u, y) *
              Real.exp (jointWilsonAction sp β u y.1 y.2) ∂μH) ∂ν
            ≤ ∫ y, p_good * (∫ u, Real.exp (jointWilsonAction sp β u y.1 y.2) ∂μH) ∂ν :=
              integral_mono hint_int_EG hint_int_W hinner
        _ = p_good * ∫ y, (∫ u, Real.exp (jointWilsonAction sp β u y.1 y.2) ∂μH) ∂ν :=
              integral_const_mul _ _
        _ = p_good * jointWilsonZ sp β μH := by
              rw [← hfub_W]
              rfl
    have hZpos := jointWilsonZ_pos sp β μH
    calc
      (jointWilsonZ sp β μH)⁻¹ *
          ∫ q, (E ∩ G).indicator (fun _ => (1 : ℝ)) q *
            Real.exp (jointWilsonAction sp β q.1 q.2.1 q.2.2) ∂(splitProdHaar sp μH)
          ≤ (jointWilsonZ sp β μH)⁻¹ * (p_good * jointWilsonZ sp β μH) :=
            mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr hZpos.le)
      _ = p_good := by
            field_simp [hZpos.ne']
  linarith

/-- **Headline Theorem 5 (`unconditional_weak_coupling_link_defect_bound`):**
    **Unconditional Single-Link Defect Bound on the Interacting 4D `SU(2)` Wilson
    Measure at Weak Coupling (`β ≥ 6 / 5`, `τ = 0`, NO assumed lower bound on `‖∑ S_i‖`!):**
    for ANY finite 4D `SU(2)` lattice split `sp : SixStapleExternalSplit` and ANY `β ≥ 6 / 5`,
    `P(∑_{i=1}^6 halfTr (u * S_i) ≤ 0) ≤ (∑ i : Fin 6, P(1 - halfTr (u * S_i) > 1 / 12)) + 26 / 1000`. -/
theorem unconditional_weak_coupling_link_defect_bound
    (sp : SixStapleExternalSplit) {β : ℝ} (hβ : 6 / 5 ≤ β)
    (μH : Measure SU2) [IsProbabilityMeasure μH] [μH.IsMulRightInvariant]
    (hLaw : HasWeylSemicircleLaw μH) :
    (jointWilsonMeasure sp β μH (linkDefectEvent sp 0)).toReal ≤
      (∑ i : Fin 6, (jointWilsonMeasure sp β μH (centralPlaqDefectEvent sp i (1 / 12))).toReal) +
        (26 / 1000 : ℝ) := by
  have h1 := jointWilsonMeasure_linkDefect_le_cancel_add_cond sp β μH hLaw
    (τ := 0) (p_good := 26 / 1000) ⟨by norm_num, by norm_num⟩ (by norm_num)
    (fun U_bdy h5 => (s3_defect_prob_zero_lt_26_1000_of_ge_six (by nlinarith)).le)
  have h2 := jointWilsonMeasure_stapleCancel_le sp β μH
  linarith

/-- **Headline Theorem 6 (`unconditional_weak_coupling_link_defect_exp_tail`):**
    **Unconditional Continuous Exponential-Tail Single-Link Defect Bound on the
    Interacting 4D `SU(2)` Wilson Measure (`0 ≤ β`, `0 < δ ≤ 1`, NO assumed lower bound
    on `‖∑ S_i‖`!):**
    `P(∑ i, halfTr (u * S_i) ≤ (1 - δ) * ‖W(S)‖) ≤ (∑ i : Fin 6, P(1 - halfTr (u * S_i) > 1 / 12)) + (4 * π / (δ * √δ)) * exp(-5 * β * δ / 2)`. -/
theorem unconditional_weak_coupling_link_defect_exp_tail
    (sp : SixStapleExternalSplit) {β δ : ℝ} (hβ : 0 ≤ β) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (μH : Measure SU2) [IsProbabilityMeasure μH] [μH.IsMulRightInvariant]
    (hLaw : HasWeylSemicircleLaw μH) :
    (jointWilsonMeasure sp β μH (linkDefectEvent sp (1 - δ))).toReal ≤
      (∑ i : Fin 6, (jointWilsonMeasure sp β μH (centralPlaqDefectEvent sp i (1 / 12))).toReal) +
        (4 * Real.pi / (δ * Real.sqrt δ)) * Real.exp (-5 * β * δ / 2) := by
  have h1 := jointWilsonMeasure_linkDefect_le_cancel_add_cond sp β μH hLaw
    (τ := 1 - δ) (p_good := (4 * Real.pi / (δ * Real.sqrt δ)) * Real.exp (-5 * β * δ / 2))
    ⟨by linarith, by linarith⟩ (by positivity)
    (fun U_bdy h5 => by
      have hz_ge : 5 * β ≤ β * sixStapleFieldNorm (sp.staples U_bdy) := by nlinarith
      calc
        s3DefectMass (β * sixStapleFieldNorm (sp.staples U_bdy)) (1 - δ) /
            s3Moment (β * sixStapleFieldNorm (sp.staples U_bdy)) 0
            ≤ s3DefectMass (5 * β) (1 - δ) / s3Moment (5 * β) 0 :=
              s3_defect_prob_antitone_in_z hz_ge ⟨by linarith, by linarith⟩
        _ ≤ (4 * Real.pi / (δ * Real.sqrt δ)) * Real.exp (-(5 * β) * δ / 2) :=
              s3_defect_prob_exp_tail (by linarith) hδ0 hδ1
        _ = (4 * Real.pi / (δ * Real.sqrt δ)) * Real.exp (-5 * β * δ / 2) := by ring_nf)
  have h2 := jointWilsonMeasure_stapleCancel_le sp β μH
  linarith

/-- **Volume-Uniform Weak-Coupling Unconditional Link-Defect Exponential Decay:**
    combining `unconditional_weak_coupling_link_defect_exp_tail` with any volume-uniform
    single-plaquette chessboard bound `P(1 - halfTr (u * S_i) > 1 / 12) ≤ exp(-(β * c_p / 12 - κ))`
    gives an explicit, volume-independent exponential upper bound
    `6 * exp(-(β * c_p / 12 - κ)) + (4 * π / (δ * √δ)) * exp(-5 * β * δ / 2)`
    with NO assumed lower bound on `‖∑ S_i‖`. -/
theorem unconditional_weak_coupling_link_defect_chessboard_exp_tail
    (sp : SixStapleExternalSplit) {β c_p κ δ : ℝ}
    (hβ : 0 ≤ β) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (μH : Measure SU2) [IsProbabilityMeasure μH] [μH.IsMulRightInvariant]
    (hLaw : HasWeylSemicircleLaw μH)
    (hchess : ∀ i : Fin 6,
      (jointWilsonMeasure sp β μH (centralPlaqDefectEvent sp i (1 / 12))).toReal ≤
        Real.exp (-(β * c_p / 12 - κ))) :
    (jointWilsonMeasure sp β μH (linkDefectEvent sp (1 - δ))).toReal ≤
      6 * Real.exp (-(β * c_p / 12 - κ)) +
        (4 * Real.pi / (δ * Real.sqrt δ)) * Real.exp (-5 * β * δ / 2) := by
  have hmain := unconditional_weak_coupling_link_defect_exp_tail sp hβ hδ0 hδ1 μH hLaw
  have hsum :
      ∑ i : Fin 6, (jointWilsonMeasure sp β μH (centralPlaqDefectEvent sp i (1 / 12))).toReal ≤
        6 * Real.exp (-(β * c_p / 12 - κ)) := by
    calc
      ∑ i : Fin 6, (jointWilsonMeasure sp β μH (centralPlaqDefectEvent sp i (1 / 12))).toReal
          ≤ ∑ _i : Fin 6, Real.exp (-(β * c_p / 12 - κ)) :=
            Finset.sum_le_sum fun i _ => hchess i
      _ = 6 * Real.exp (-(β * c_p / 12 - κ)) := by simp
  linarith

end

end MathIR.YM.SU2NoStapleCancellation

#print axioms MathIR.YM.SU2NoStapleCancellation.halfTr_staple_overlap_eq_plaq_overlap
#print axioms MathIR.YM.SU2NoStapleCancellation.staple_overlap_defect_le_two_mul_add
#print axioms MathIR.YM.SU2NoStapleCancellation.staple_overlap_defect_le_four_mul
#print axioms MathIR.YM.SU2NoStapleCancellation.sixStapleSum_normSq_ge_of_sum_defect
#print axioms MathIR.YM.SU2NoStapleCancellation.sixStapleSum_normSq_ge_of_small_field
#print axioms MathIR.YM.SU2NoStapleCancellation.five_le_sixStapleFieldNorm_of_small_field
#print axioms MathIR.YM.SU2NoStapleCancellation.five_mul_beta_le_eff_field_of_small_field
#print axioms MathIR.YM.SU2NoStapleCancellation.prob_staple_cancellation_le
#print axioms MathIR.YM.SU2NoStapleCancellation.prob_staple_cancellation_exp_decay_of_chessboard
#print axioms MathIR.YM.SU2NoStapleCancellation.tendsto_staple_cancellation_exp_bound_zero
#print axioms MathIR.YM.SU2NoStapleCancellation.s3_defect_prob_exp_tail
#print axioms MathIR.YM.SU2NoStapleCancellation.su2_cond_defect_prob_exp_tail
#print axioms MathIR.YM.SU2NoStapleCancellation.jointWilsonMeasure_linkDefect_le_cancel_add_cond
#print axioms MathIR.YM.SU2NoStapleCancellation.unconditional_weak_coupling_link_defect_bound
#print axioms MathIR.YM.SU2NoStapleCancellation.unconditional_weak_coupling_link_defect_exp_tail
#print axioms MathIR.YM.SU2NoStapleCancellation.unconditional_weak_coupling_link_defect_chessboard_exp_tail
