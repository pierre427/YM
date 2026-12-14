/-
  MathIR/YM/WilsonWeakCouplingChessboardDischargeBridge.lean
  ----------------------------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, zero custom axioms).

  Constructive Yang–Mills Progress (Categories C & D — Priorities A/C/D):
  **DISCHARGES** the exact residual weak-coupling free-energy density hypothesis
  `(ν Set.univ).toReal / Z_norm(β) ≤ exp (κ * V)` (`κ(β) = O(log β)`) in
  `WilsonChessboardLargeFieldBridge.lean` directly from the **physical finite-volume
  4D `SU(2)` Wilson product Haar measure** `Measure.pi (fun _ : L.E => su2Haar)`,
  yielding **unconditional volume-uniform weak-coupling 4D chessboard large-field
  plaquette suppression** with an explicit strictly positive decay rate growing
  linearly in `β` as `β → ∞`.

  What IS formally proved in this module (standard axioms `propext`, `Classical.choice`,
  `Quot.sound` only):
    1. **Exact `S³` Chordal Metric & 4-Link Plaquette Small-Field Stability:**
       - `su2DistSqId U := 2 * (1 - halfReTr U)` proved equal to the exact `ℝ⁴` chordal
         squared distance `∑ α : Fin 4, ((su2ToS3 U).1 α - (su2ToS3 1).1 α) ^ 2`
         (`su2DistSqId_eq_sum_sq`).
       - Exact inverse invariance `su2DistSqId (A⁻¹) = su2DistSqId A` (`su2DistSqId_inv`)
         and exact `SU(2)` chordal triangle inequality
         `Real.sqrt (su2DistSqId (A * B)) ≤ Real.sqrt (su2DistSqId A) + Real.sqrt (su2DistSqId B)`
         (`su2_chordal_mul_le`) via the `SO(4)` isometry `quatLeftMat A`.
       - Exact 4-link plaquette small-field stability (`su2_plaq_small_field_bound`,
         `plaqHolonomy_small_field_bound`): if every link `U e` satisfies
         `1 - halfReTr (U e) ≤ δ` (`0 ≤ δ`), then every 4-link plaquette `p` satisfies
         `1 - halfReTr (plaqHolonomy U p) ≤ 16 * δ`.
       - At `δ = 1 / (16 * β)` (`β > 0`), every configuration in the product small-field cap
         satisfies `Real.exp (-(Fintype.card L.P : ℝ)) ≤ wilsonNormWeight L β U`
         (`wilsonNormWeight_ge_on_smallFieldCap`).
    2. **Exact Lower Bound on the `SU(2)` Small-Field Cap Haar Measure:**
       - Using `SU2HaarWeylPushforward.map_halfReTr_su2Haar`, proves for every `0 < δ ≤ 1`
         that the `SU(2)` Haar measure of the small-field cap
         `su2SmallFieldCap δ = { U : SU2Mat | 1 - halfReTr U ≤ δ }` satisfies
         `(1 / (4 * Real.pi)) * δ * Real.sqrt δ ≤ (su2Haar (su2SmallFieldCap δ)).toReal`
         (`su2Haar_small_field_cap_ge`).
    3. **Direct Discharge of the Weak-Coupling Free-Energy Density Bound `κ(β) = O(log β)`
       on the Physical Product Haar Measure `su2ProductHaar L`:**
       - `su2_wilson_weak_coupling_partition_lower_bound`: for every finite-volume lattice `L`
         and every `β ≥ 1`,
         `Real.exp (-(Fintype.card L.P : ℝ)) * ((1 / (4 * Real.pi)) * (1 / (16 * β)) * Real.sqrt (1 / (16 * β))) ^ Fintype.card L.E ≤ wilsonNormPartitionFn L (su2ProductHaar L) β`.
       - `su2_wilson_weak_coupling_free_energy_bound`: deduces the explicit `O(log β)`
         free-energy density bound
         `(su2ProductHaar L Set.univ).toReal / wilsonNormPartitionFn L (su2ProductHaar L) β ≤ Real.exp ((Fintype.card L.P : ℝ) + (Fintype.card L.E : ℝ) * ((3 / 2 : ℝ) * Real.log (16 * β) + Real.log (4 * Real.pi)))`.
       - Also discharges `0 < wilsonPartitionFn L (su2ProductHaar L) β` and integrability
         `Integrable (fun U => allLargeField L ε U * wilsonWeight L β U) (su2ProductHaar L)`
         directly on `su2ProductHaar L`.
    4. **Unconditional Weak-Coupling 4D Chessboard Large-Field Suppression:**
       - `su2_wilson_4d_weak_coupling_chessboard_suppression`: plugs the discharged free-energy
         density bound directly into
         `WilsonChessboardLargeField.wilson_chessboard_volume_uniform_suppression_4d`,
         yielding
         `|T.E (subsetAssign oneObs I S)| ≤ Real.exp (-(β * ε * c_p - weakCouplingFreeEnergyDensity c_p c_e β) * (S.card : ℝ))`
         with NO unproved free-energy density, partition-positivity, or integrability hypotheses.
       - `exists_beta0_weak_coupling_positive_rate`: constructs an explicit `β₀(ε, c_p, c_e) ≥ 1`
         such that for ALL `β ≥ β₀`, the net chessboard decay rate satisfies
         `(1 / 2 : ℝ) * (ε * c_p) * β ≤ β * ε * c_p - weakCouplingFreeEnergyDensity c_p c_e β`
         (strictly positive and growing linearly in `β` as `β → ∞`).

  Alignment note (2026-12-03): "unconditional" means the free-energy density,
  partition-positivity and integrability hypotheses of `WilsonChessboardLargeFieldBridge`
  are discharged (Sections 1-3 are genuine statements on product Haar). The chessboard
  suppression theorems still assume `hmatch` (an abstract reflection-positive torus `T`
  whose large-field expectation is dominated by the Wilson one) and the volume
  relations `hplaq`, `hlink`; reflection positivity of the Wilson measure itself is not
  proved here.

  `what_it_does_not_establish`:
    - Classification: **Category C/D** (completely discharges the weak-coupling free-energy
      density hypothesis of `WilsonChessboardLargeFieldBridge` directly from the physical
      `SU(2)` product Haar measure `Measure.pi (fun _ : L.E => su2Haar)`, proving unconditional
      volume-uniform weak-coupling 4D chessboard large-field suppression).
    - Does NOT yet perform small-field Balaban Gaussian integration, gauge-covariant RG
      blocking contraction, or continuum scaling (`a ↓ 0`) to construct the 4D continuum
      Yang–Mills theory or prove a strictly positive continuum mass gap.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import MathIR.YM.SU2HaarWeylPushforwardBridge
import MathIR.YM.WilsonChessboardLargeFieldBridge

open scoped BigOperators ENNReal
open MeasureTheory Set
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2WilsonLatticeMeasureAndTransfer
open MathIR.YM.WilsonChessboardLargeField

namespace MathIR.YM.WilsonWeakCouplingChessboardDischarge

-- ============================================================================
-- Section 1: Exact `S³` Chordal Metric & 4-Link Plaquette Small-Field Stability
-- ============================================================================

section ChordalMetricAndPlaquetteStability

/-- Chordal squared distance from `U ∈ SU(2)` to the identity `1 ∈ SU(2)` in `S³ ⊂ ℝ⁴`:
    `su2DistSqId U := 2 * (1 - halfReTr U)`. -/
noncomputable def su2DistSqId (U : SU2Mat) : ℝ :=
  2 * (1 - halfReTr U)

lemma halfReTr_eq_half_su2ReTr (U : SU2Mat) :
    halfReTr U = (1 / 2 : ℝ) * su2ReTr U := by
  unfold halfReTr su2ReTr
  ring

lemma halfReTr_inv (U : SU2Mat) : halfReTr (U⁻¹) = halfReTr U := by
  rw [halfReTr_eq_half_su2ReTr, halfReTr_eq_half_su2ReTr, su2ReTr_inv]

lemma su2DistSqId_nonneg (U : SU2Mat) : 0 ≤ su2DistSqId U := by
  unfold su2DistSqId
  have hmem := halfReTr_mem_Icc U
  linarith [hmem.2]

/-- Exact inverse invariance of the `S³` chordal squared distance to identity. -/
theorem su2DistSqId_inv (A : SU2Mat) : su2DistSqId (A⁻¹) = su2DistSqId A := by
  unfold su2DistSqId
  rw [halfReTr_inv]

lemma su2ToS3_one : (su2ToS3 (1 : SU2Mat)).1 = ![1, 0, 0, 0] := by
  have h1 : (1 : SU2Mat).val = 1 := rfl
  funext i
  fin_cases i <;> simp [su2ToS3, h1]

/-- `su2DistSqId U` equals `sqNorm4 ((su2ToS3 U).1 - (su2ToS3 1).1)`. -/
lemma su2DistSqId_eq_sqNorm4_sub_one (U : SU2Mat) :
    su2DistSqId U = sqNorm4 ((su2ToS3 U).1 - (su2ToS3 1).1) := by
  have hnorm : (su2ToS3 U).1 0 ^ 2 + (su2ToS3 U).1 1 ^ 2 +
      (su2ToS3 U).1 2 ^ 2 + (su2ToS3 U).1 3 ^ 2 = 1 := (su2ToS3 U).2
  have h0 : halfReTr U = (su2ToS3 U).1 0 := halfReTr_eq_coord0 U
  unfold su2DistSqId sqNorm4
  rw [h0, su2ToS3_one]
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith

/-- Exact identification of `su2DistSqId U` with the `ℝ⁴` chordal squared distance
    `∑ α : Fin 4, ((su2ToS3 U).1 α - (su2ToS3 1).1 α) ^ 2`. -/
theorem su2DistSqId_eq_sum_sq (U : SU2Mat) :
    su2DistSqId U = ∑ α : Fin 4, ((su2ToS3 U).1 α - (su2ToS3 1).1 α) ^ 2 := by
  rw [su2DistSqId_eq_sqNorm4_sub_one]
  unfold sqNorm4
  rw [Fin.sum_univ_four]
  rfl

/-- Elementary Cauchy–Schwarz inequality on `ℝ⁴` (`Fin 4 → ℝ`). -/
private lemma dot4_sq_le_sqNorm4_mul (u v : Fin 4 → ℝ) :
    (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2 ≤ sqNorm4 u * sqNorm4 v := by
  unfold sqNorm4
  nlinarith [
    sq_nonneg (u 0 * v 1 - u 1 * v 0),
    sq_nonneg (u 0 * v 2 - u 2 * v 0),
    sq_nonneg (u 0 * v 3 - u 3 * v 0),
    sq_nonneg (u 1 * v 2 - u 2 * v 1),
    sq_nonneg (u 1 * v 3 - u 3 * v 1),
    sq_nonneg (u 2 * v 3 - u 3 * v 2)
  ]

/-- Euclidean triangle inequality on `ℝ⁴` for `Real.sqrt (sqNorm4 ·)`. -/
private lemma sqrt_sqNorm4_add_le (u v : Fin 4 → ℝ) :
    Real.sqrt (sqNorm4 (u + v)) ≤ Real.sqrt (sqNorm4 u) + Real.sqrt (sqNorm4 v) := by
  have hu : 0 ≤ sqNorm4 u := sqNorm4_nonneg u
  have hv : 0 ≤ sqNorm4 v := sqNorm4_nonneg v
  have hcs : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 ≤
      Real.sqrt (sqNorm4 u) * Real.sqrt (sqNorm4 v) := by
    rw [← Real.sqrt_mul hu]
    exact Real.le_sqrt_of_sq_le (dot4_sq_le_sqNorm4_mul u v)
  have hexp : sqNorm4 (u + v) =
      sqNorm4 u + sqNorm4 v + 2 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3) := by
    unfold sqNorm4
    simp only [Pi.add_apply]
    ring
  have hsq : sqNorm4 (u + v) ≤ (Real.sqrt (sqNorm4 u) + Real.sqrt (sqNorm4 v)) ^ 2 := by
    have h1 : (Real.sqrt (sqNorm4 u) + Real.sqrt (sqNorm4 v)) ^ 2 =
        sqNorm4 u + sqNorm4 v + 2 * (Real.sqrt (sqNorm4 u) * Real.sqrt (sqNorm4 v)) := by
      ring_nf
      rw [Real.sq_sqrt hu, Real.sq_sqrt hv]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private lemma sqNorm4_sub_comm (u v : Fin 4 → ℝ) : sqNorm4 (u - v) = sqNorm4 (v - u) := by
  unfold sqNorm4
  simp only [Pi.sub_apply]
  ring

/-- **Exact `SU(2)` Chordal Triangle Inequality:**
    `Real.sqrt (su2DistSqId (A * B)) ≤ Real.sqrt (su2DistSqId A) + Real.sqrt (su2DistSqId B)`. -/
theorem su2_chordal_mul_le (A B : SU2Mat) :
    Real.sqrt (su2DistSqId (A * B)) ≤
      Real.sqrt (su2DistSqId A) + Real.sqrt (su2DistSqId B) := by
  have hdist : su2DistSqId (A * B) = sqNorm4 ((su2ToS3 B).1 - (su2ToS3 (A⁻¹)).1) := by
    rw [su2DistSqId_eq_sqNorm4_sub_one, ← quatLeftMat_sqNorm4 A ((su2ToS3 B).1 - (su2ToS3 (A⁻¹)).1)]
    congr 1
    rw [Matrix.mulVec_sub, ← su2ToS3_mul_left A B, ← su2ToS3_mul_left A (A⁻¹), mul_inv_cancel]
  have hdecomp :
      (su2ToS3 B).1 - (su2ToS3 (A⁻¹)).1 =
        ((su2ToS3 B).1 - (su2ToS3 1).1) + ((su2ToS3 1).1 - (su2ToS3 (A⁻¹)).1) := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [hdist, hdecomp]
  have htri := sqrt_sqNorm4_add_le
    ((su2ToS3 B).1 - (su2ToS3 1).1)
    ((su2ToS3 1).1 - (su2ToS3 (A⁻¹)).1)
  rw [sqNorm4_sub_comm (su2ToS3 1).1 (su2ToS3 (A⁻¹)).1,
    ← su2DistSqId_eq_sqNorm4_sub_one B,
    ← su2DistSqId_eq_sqNorm4_sub_one (A⁻¹),
    su2DistSqId_inv A] at htri
  linarith

/-- **4-Link Product Small-Field Stability on `SU(2)`:**
    If `1 - halfReTr Aᵢ ≤ δ` (`0 ≤ δ`) for `i = 1, 2, 3, 4`, then
    `1 - halfReTr (A₁ * A₂ * A₃ * A₄) ≤ 16 * δ`. -/
theorem su2_plaq_small_field_bound {A₁ A₂ A₃ A₄ : SU2Mat} {δ : ℝ} (hδ : 0 ≤ δ)
    (h₁ : 1 - halfReTr A₁ ≤ δ) (h₂ : 1 - halfReTr A₂ ≤ δ)
    (h₃ : 1 - halfReTr A₃ ≤ δ) (h₄ : 1 - halfReTr A₄ ≤ δ) :
    1 - halfReTr (A₁ * A₂ * A₃ * A₄) ≤ 16 * δ := by
  have hle : ∀ U : SU2Mat, 1 - halfReTr U ≤ δ →
      Real.sqrt (su2DistSqId U) ≤ Real.sqrt (2 * δ) := fun U hU =>
    Real.sqrt_le_sqrt (by unfold su2DistSqId; linarith)
  have htri1 := su2_chordal_mul_le (A₁ * A₂ * A₃) A₄
  have htri2 := su2_chordal_mul_le (A₁ * A₂) A₃
  have htri3 := su2_chordal_mul_le A₁ A₂
  have hsqrt : Real.sqrt (su2DistSqId (A₁ * A₂ * A₃ * A₄)) ≤ 4 * Real.sqrt (2 * δ) := by
    linarith [hle A₁ h₁, hle A₂ h₂, hle A₃ h₃, hle A₄ h₄]
  have hsq : su2DistSqId (A₁ * A₂ * A₃ * A₄) ≤ (4 * Real.sqrt (2 * δ)) ^ 2 := by
    rw [← Real.sq_sqrt (su2DistSqId_nonneg (A₁ * A₂ * A₃ * A₄))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  have hrhs : (4 * Real.sqrt (2 * δ)) ^ 2 = 32 * δ := by
    calc
      (4 * Real.sqrt (2 * δ)) ^ 2 = 16 * (Real.sqrt (2 * δ)) ^ 2 := by ring
      _ = 16 * (2 * δ) := by rw [Real.sq_sqrt (by linarith)]
      _ = 32 * δ := by ring
  rw [hrhs] at hsq
  unfold su2DistSqId at hsq
  linarith

lemma orientedLinkVal_small_field {L : WilsonLattice} {U : LinkConfig L} {δ : ℝ}
    (hU : ∀ e : L.E, 1 - halfReTr (U e) ≤ δ) (ℓ : OrientedLink L.E) :
    1 - halfReTr (orientedLinkVal U ℓ) ≤ δ := by
  unfold orientedLinkVal
  split_ifs
  · exact hU ℓ.edge
  · rw [halfReTr_inv]
    exact hU ℓ.edge

/-- **4-Link Plaquette Holonomy Small-Field Stability (`plaqHolonomy_small_field_bound`):**
    If every link `U e` on a finite-volume lattice `L` satisfies `1 - halfReTr (U e) ≤ δ`
    (`0 ≤ δ`), then every 4-link plaquette holonomy `plaqHolonomy U p` satisfies
    `1 - halfReTr (plaqHolonomy U p) ≤ 16 * δ`. -/
theorem plaqHolonomy_small_field_bound {L : WilsonLattice} {U : LinkConfig L} {δ : ℝ}
    (hδ : 0 ≤ δ) (hU : ∀ e : L.E, 1 - halfReTr (U e) ≤ δ) (p : L.P) :
    1 - halfReTr (plaqHolonomy U p) ≤ 16 * δ :=
  su2_plaq_small_field_bound hδ
    (orientedLinkVal_small_field hU (L.plaq p).e₁)
    (orientedLinkVal_small_field hU (L.plaq p).e₂)
    (orientedLinkVal_small_field hU (L.plaq p).e₃)
    (orientedLinkVal_small_field hU (L.plaq p).e₄)

/-- **Normalized Wilson Weight Lower Bound on the Weak-Coupling Small-Field Cap:**
    For `β > 0`, on any configuration `U` where every link satisfies
    `1 - halfReTr (U e) ≤ 1 / (16 * β)`, every plaquette satisfies
    `β * (halfReTr (plaqHolonomy U p) - 1) ≥ -1`, and hence
    `Real.exp (-(Fintype.card L.P : ℝ)) ≤ wilsonNormWeight L β U`. -/
theorem wilsonNormWeight_ge_on_smallFieldCap {L : WilsonLattice} {β : ℝ} (hβ : 0 < β)
    {U : LinkConfig L} (hU : ∀ e : L.E, 1 - halfReTr (U e) ≤ 1 / (16 * β)) :
    Real.exp (-(Fintype.card L.P : ℝ)) ≤ wilsonNormWeight L β U := by
  have hδ : 0 ≤ 1 / (16 * β) := by positivity
  have hplaq : ∀ p : L.P, -1 ≤ (β / 2) * su2ReTr (plaqHolonomy U p) - β := by
    intro p
    have hp := plaqHolonomy_small_field_bound hδ hU p
    have h16 : 16 * (1 / (16 * β)) = 1 / β := by field_simp [hβ.ne']
    rw [h16, halfReTr_eq_half_su2ReTr] at hp
    have hmul : β * (1 - (1 / 2 : ℝ) * su2ReTr (plaqHolonomy U p)) ≤ β * (1 / β) :=
      mul_le_mul_of_nonneg_left hp hβ.le
    rw [mul_one_div_cancel hβ.ne'] at hmul
    linarith
  unfold wilsonNormWeight wilsonAction
  refine Real.exp_le_exp.mpr ?_
  have hsum : -(Fintype.card L.P : ℝ) ≤
      ∑ p : L.P, ((β / 2) * su2ReTr (plaqHolonomy U p) - β) := by
    calc
      -(Fintype.card L.P : ℝ)
          = ∑ _p : L.P, (-1 : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              ring
      _ ≤ ∑ p : L.P, ((β / 2) * su2ReTr (plaqHolonomy U p) - β) :=
            Finset.sum_le_sum fun p _ => hplaq p
  have hrew : (∑ p : L.P, ((β / 2) * su2ReTr (plaqHolonomy U p) - β)) =
      (β / 2) * (∑ p : L.P, su2ReTr (plaqHolonomy U p)) - β * (Fintype.card L.P : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_comm (Fintype.card L.P : ℝ) β]
  linarith

end ChordalMetricAndPlaquetteStability

-- ============================================================================
-- Section 2: Exact Lower Bound on the `SU(2)` Small-Field Cap Haar Measure
-- ============================================================================

section SmallFieldCapHaarMeasure

/-- Single-link `SU(2)` small-field cap `{ U ∈ SU(2) : 1 - halfReTr U ≤ δ }`. -/
def su2SmallFieldCap (δ : ℝ) : Set SU2Mat :=
  { U : SU2Mat | 1 - halfReTr U ≤ δ }

lemma su2SmallFieldCap_eq_preimage (δ : ℝ) :
    su2SmallFieldCap δ = halfReTr ⁻¹' Ici (1 - δ) := by
  ext U
  simp only [su2SmallFieldCap, mem_setOf_eq, mem_preimage, mem_Ici]
  constructor <;> intro h <;> linarith

lemma measurableSet_su2SmallFieldCap (δ : ℝ) :
    MeasurableSet (su2SmallFieldCap δ) := by
  rw [su2SmallFieldCap_eq_preimage]
  exact measurable_halfReTr measurableSet_Ici

/-- **Exact `ENNReal` Lower Bound on the `SU(2)` Small-Field Cap Haar Measure:**
    For every `0 < δ ≤ 1`,
    `ENNReal.ofReal ((1 / (4 * Real.pi)) * δ * Real.sqrt δ) ≤ su2Haar (su2SmallFieldCap δ)`. -/
theorem su2Haar_small_field_cap_ge_ennreal {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ENNReal.ofReal ((1 / (4 * Real.pi)) * δ * Real.sqrt δ) ≤
      su2Haar (su2SmallFieldCap δ) := by
  rw [su2SmallFieldCap_eq_preimage, ← Measure.map_apply measurable_halfReTr measurableSet_Ici,
    map_halfReTr_su2Haar, weylSemicircleMeasure, withDensity_apply _ measurableSet_Ici]
  have hsub : Icc (1 - δ) (1 - δ / 2) ⊆ Ici (1 - δ) := fun x hx => hx.1
  have hpt : ∀ x ∈ Icc (1 - δ) (1 - δ / 2),
      ENNReal.ofReal (Real.sqrt δ / Real.pi) ≤
        ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x ^ 2)) := by
    intro x hx
    refine ENNReal.ofReal_le_ofReal ?_
    have h1mx : δ / 2 ≤ 1 - x := by linarith [hx.2]
    have h1px : 1 ≤ 1 + x := by linarith [hx.1]
    have h1mx2 : δ / 4 ≤ 1 - x ^ 2 := by
      have hprod : (δ / 2) * 1 ≤ (1 - x) * (1 + x) :=
        mul_le_mul h1mx h1px (by norm_num) (by linarith)
      linarith [show (1 - x) * (1 + x) = 1 - x ^ 2 by ring]
    have hsqrt_ge : Real.sqrt δ / 2 ≤ Real.sqrt (1 - x ^ 2) := by
      have h4 : Real.sqrt (δ / 4) = Real.sqrt δ / 2 := by
        rw [Real.sqrt_div hδ0.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← h4]
      exact Real.sqrt_le_sqrt h1mx2
    calc
      Real.sqrt δ / Real.pi = (2 / Real.pi) * (Real.sqrt δ / 2) := by ring
      _ ≤ (2 / Real.pi) * Real.sqrt (1 - x ^ 2) :=
            mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)
  have hmono :
      ENNReal.ofReal (Real.sqrt δ / Real.pi) * volume (Icc (1 - δ) (1 - δ / 2)) ≤
        ∫⁻ x in Ici (1 - δ), ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x ^ 2)) := by
    calc
      ENNReal.ofReal (Real.sqrt δ / Real.pi) * volume (Icc (1 - δ) (1 - δ / 2))
          = ∫⁻ _x in Icc (1 - δ) (1 - δ / 2), ENNReal.ofReal (Real.sqrt δ / Real.pi) := by
              rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Icc (1 - δ) (1 - δ / 2),
            ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x ^ 2)) :=
            setLIntegral_mono_ae
              (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x ^ 2)))).aemeasurable
              (ae_of_all _ hpt)
      _ ≤ ∫⁻ x in Ici (1 - δ), ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x ^ 2)) :=
            lintegral_mono_set hsub
  have hvol : volume (Icc (1 - δ) (1 - δ / 2)) = ENNReal.ofReal (δ / 2) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  rw [hvol, ← ENNReal.ofReal_mul (by positivity)] at hmono
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hmono
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg δ
  have hrew : Real.sqrt δ / Real.pi * (δ / 2) = (1 / (2 * Real.pi)) * δ * Real.sqrt δ := by ring
  rw [hrew]
  have hcoef : (1 / (4 * Real.pi)) ≤ 1 / (2 * Real.pi) := by
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hmul : (1 / (4 * Real.pi)) * (δ * Real.sqrt δ) ≤ (1 / (2 * Real.pi)) * (δ * Real.sqrt δ) :=
    mul_le_mul_of_nonneg_right hcoef (mul_nonneg hδ0.le hsq)
  linarith

/-- **Exact Real Lower Bound on the `SU(2)` Small-Field Cap Haar Measure:**
    For every `0 < δ ≤ 1`,
    `(1 / (4 * Real.pi)) * δ * Real.sqrt δ ≤ (su2Haar (su2SmallFieldCap δ)).toReal`. -/
theorem su2Haar_small_field_cap_ge {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (1 / (4 * Real.pi)) * δ * Real.sqrt δ ≤ (su2Haar (su2SmallFieldCap δ)).toReal := by
  have h := su2Haar_small_field_cap_ge_ennreal hδ0 hδ1
  have htop : su2Haar (su2SmallFieldCap δ) ≠ ⊤ := measure_ne_top su2Haar _
  have hto := ENNReal.toReal_mono htop h
  rwa [ENNReal.toReal_ofReal (by positivity)] at hto

end SmallFieldCapHaarMeasure

-- ============================================================================
-- Section 3: Weak-Coupling Free-Energy Density Bound `κ(β) = O(log β)` on the
--            Physical Product Haar Measure `Measure.pi (fun _ : L.E => su2Haar)`
-- ============================================================================

section WeakCouplingFreeEnergyDischarge

/-- The physical finite-volume product Haar probability measure on `LinkConfig L = L.E → SU2Mat`. -/
noncomputable def su2ProductHaar (L : WilsonLattice) : Measure (LinkConfig L) :=
  Measure.pi (fun _ : L.E => su2Haar)

instance isProbabilityMeasure_su2ProductHaar (L : WilsonLattice) :
    IsProbabilityMeasure (su2ProductHaar L) := by
  unfold su2ProductHaar
  infer_instance

/-- Product small-field cap `{ U : LinkConfig L | ∀ e : L.E, 1 - halfReTr (U e) ≤ δ }`. -/
def productSmallFieldCap (L : WilsonLattice) (δ : ℝ) : Set (LinkConfig L) :=
  Set.univ.pi (fun _ : L.E => su2SmallFieldCap δ)

lemma measurableSet_productSmallFieldCap (L : WilsonLattice) (δ : ℝ) :
    MeasurableSet (productSmallFieldCap L δ) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_su2SmallFieldCap δ)

lemma su2ProductHaar_productSmallFieldCap (L : WilsonLattice) (δ : ℝ) :
    (su2ProductHaar L (productSmallFieldCap L δ)).toReal =
      ((su2Haar (su2SmallFieldCap δ)).toReal) ^ Fintype.card L.E := by
  unfold su2ProductHaar productSmallFieldCap
  rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow]

lemma continuous_orientedLinkVal {L : WilsonLattice} (ℓ : OrientedLink L.E) :
    Continuous (fun U : LinkConfig L => orientedLinkVal U ℓ) := by
  unfold orientedLinkVal
  split_ifs
  · exact continuous_apply ℓ.edge
  · exact continuous_inv.comp (continuous_apply ℓ.edge)

lemma continuous_plaqHolonomy {L : WilsonLattice} (p : L.P) :
    Continuous (fun U : LinkConfig L => plaqHolonomy U p) := by
  unfold plaqHolonomy
  exact (((continuous_orientedLinkVal (L.plaq p).e₁).mul
    (continuous_orientedLinkVal (L.plaq p).e₂)).mul
    (continuous_orientedLinkVal (L.plaq p).e₃)).mul
    (continuous_orientedLinkVal (L.plaq p).e₄)

lemma continuous_su2ReTr : Continuous su2ReTr := by
  have h : su2ReTr = fun U => 2 * halfReTr U := by
    funext U
    rw [halfReTr_eq_half_su2ReTr]
    ring
  rw [h]
  exact continuous_const.mul continuous_halfReTr

lemma continuous_wilsonAction (L : WilsonLattice) (β : ℝ) :
    Continuous (wilsonAction L β) := by
  unfold wilsonAction
  exact continuous_const.mul (continuous_finsetSum _ fun p _ =>
    continuous_su2ReTr.comp (continuous_plaqHolonomy p))

lemma continuous_wilsonWeight (L : WilsonLattice) (β : ℝ) :
    Continuous (wilsonWeight L β) :=
  Real.continuous_exp.comp (continuous_wilsonAction L β)

lemma continuous_wilsonNormWeight (L : WilsonLattice) (β : ℝ) :
    Continuous (wilsonNormWeight L β) :=
  Real.continuous_exp.comp ((continuous_wilsonAction L β).sub continuous_const)

lemma integrable_wilsonNormWeight (L : WilsonLattice) (β : ℝ) :
    Integrable (wilsonNormWeight L β) (su2ProductHaar L) :=
  (continuous_wilsonNormWeight L β).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma measurable_largeFieldIndicator (ε : ℝ) :
    Measurable (largeFieldIndicator ε) := by
  unfold largeFieldIndicator
  have hset : MeasurableSet { U : SU2Mat | ε ≤ 1 - (1 / 2 : ℝ) * su2ReTr U } :=
    isClosed_le continuous_const (continuous_const.sub (continuous_const.mul continuous_su2ReTr))
      |>.measurableSet
  exact measurable_const.ite hset measurable_const

lemma measurable_allLargeField (L : WilsonLattice) (ε : ℝ) :
    Measurable (allLargeField L ε) := by
  unfold allLargeField
  exact Finset.measurable_prod _ fun p _ =>
    (measurable_largeFieldIndicator ε).comp (continuous_plaqHolonomy p).measurable

/-- Discharges the integrability hypothesis for `allLargeField * wilsonWeight` on the physical
    product Haar measure `su2ProductHaar L`. -/
theorem integrable_allLargeField_mul_wilsonWeight_su2ProductHaar
    (L : WilsonLattice) (β ε : ℝ) :
    Integrable (fun U => allLargeField L ε U * wilsonWeight L β U) (su2ProductHaar L) := by
  have hmeas : AEStronglyMeasurable (fun U => allLargeField L ε U * wilsonWeight L β U)
      (su2ProductHaar L) :=
    ((measurable_allLargeField L ε).mul (continuous_wilsonWeight L β).measurable).aestronglyMeasurable
  have hbound : ∀ U : LinkConfig L,
      ‖allLargeField L ε U * wilsonWeight L β U‖ ≤
        Real.exp (|β| * (Fintype.card L.P : ℝ)) := by
    intro U
    have hI_nn : 0 ≤ allLargeField L ε U := allLargeField_nonneg L ε U
    have hI_le : allLargeField L ε U ≤ 1 := by
      unfold allLargeField
      calc
        ∏ p : L.P, largeFieldIndicator ε (plaqHolonomy U p)
            ≤ ∏ _p : L.P, (1 : ℝ) :=
              Finset.prod_le_prod (fun p _ => largeFieldIndicator_nonneg ε _)
                (fun p _ => largeFieldIndicator_le_one ε _)
        _ = 1 := Finset.prod_const_one
    have hW_pos : 0 < wilsonWeight L β U := Real.exp_pos _
    have hW_le : wilsonWeight L β U ≤ Real.exp (|β| * (Fintype.card L.P : ℝ)) := by
      unfold wilsonWeight
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_wilsonAction_le L β U))
    rw [Real.norm_of_nonneg (mul_nonneg hI_nn hW_pos.le)]
    calc
      allLargeField L ε U * wilsonWeight L β U
          ≤ 1 * wilsonWeight L β U := mul_le_mul_of_nonneg_right hI_le hW_pos.le
      _ = wilsonWeight L β U := one_mul _
      _ ≤ Real.exp (|β| * (Fintype.card L.P : ℝ)) := hW_le
  exact Integrable.of_bound hmeas (Real.exp (|β| * (Fintype.card L.P : ℝ))) (ae_of_all _ hbound)

/-- **DISCHARGE (Weak-Coupling Partition Function Lower Bound on Physical `SU(2)` Product Haar):**
    For EVERY finite-volume lattice `L` and EVERY `β ≥ 1`,
      `exp (-|L.P|) * ((1 / (4π)) * (1 / (16β)) * √(1 / (16β))) ^ |L.E| ≤ Z_norm(L, β)`. -/
theorem su2_wilson_weak_coupling_partition_lower_bound
    (L : WilsonLattice) {β : ℝ} (hβ : 1 ≤ β) :
    Real.exp (-(Fintype.card L.P : ℝ)) *
        ((1 / (4 * Real.pi)) * (1 / (16 * β)) * Real.sqrt (1 / (16 * β))) ^ Fintype.card L.E ≤
      wilsonNormPartitionFn L (su2ProductHaar L) β := by
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  let δ : ℝ := 1 / (16 * β)
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    rw [div_le_one (by positivity)]
    linarith
  let A : Set (LinkConfig L) := productSmallFieldCap L δ
  have hA : MeasurableSet A := measurableSet_productSmallFieldCap L δ
  have hpt : ∀ U : LinkConfig L,
      A.indicator (fun _ => Real.exp (-(Fintype.card L.P : ℝ))) U ≤
        wilsonNormWeight L β U := by
    intro U
    by_cases hU : U ∈ A
    · rw [Set.indicator_of_mem hU]
      exact wilsonNormWeight_ge_on_smallFieldCap hβpos (fun e => hU e (Set.mem_univ e))
    · rw [Set.indicator_of_notMem hU]
      exact (Real.exp_pos _).le
  have hint_ind : Integrable (A.indicator (fun _ => Real.exp (-(Fintype.card L.P : ℝ))))
      (su2ProductHaar L) :=
    (integrable_const _).indicator hA
  have hmono :
      Real.exp (-(Fintype.card L.P : ℝ)) * (su2ProductHaar L A).toReal ≤
        wilsonNormPartitionFn L (su2ProductHaar L) β := by
    unfold wilsonNormPartitionFn
    calc
      Real.exp (-(Fintype.card L.P : ℝ)) * (su2ProductHaar L A).toReal
          = ∫ U, A.indicator (fun _ => Real.exp (-(Fintype.card L.P : ℝ))) U ∂(su2ProductHaar L) := by
              rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_comm]
              rfl
      _ ≤ ∫ U, wilsonNormWeight L β U ∂(su2ProductHaar L) :=
            integral_mono hint_ind (integrable_wilsonNormWeight L β) hpt
  have hcap :
      ((1 / (4 * Real.pi)) * δ * Real.sqrt δ) ^ Fintype.card L.E ≤ (su2ProductHaar L A).toReal := by
    dsimp only [A]
    rw [su2ProductHaar_productSmallFieldCap L δ]
    exact pow_le_pow_left₀ (by positivity) (su2Haar_small_field_cap_ge hδ0 hδ1) (Fintype.card L.E)
  exact (mul_le_mul_of_nonneg_left hcap (Real.exp_pos _).le).trans hmono

/-- Strict positivity of the normalized and unnormalized physical `SU(2)` Wilson partition
    functions on `su2ProductHaar L` for all `β ≥ 1`. -/
theorem wilsonNormPartitionFn_su2ProductHaar_pos (L : WilsonLattice) {β : ℝ} (hβ : 1 ≤ β) :
    0 < wilsonNormPartitionFn L (su2ProductHaar L) β := by
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlb_pos : 0 < Real.exp (-(Fintype.card L.P : ℝ)) *
      ((1 / (4 * Real.pi)) * (1 / (16 * β)) * Real.sqrt (1 / (16 * β))) ^ Fintype.card L.E := by
    positivity
  exact lt_of_lt_of_le hlb_pos (su2_wilson_weak_coupling_partition_lower_bound L hβ)

theorem wilsonPartitionFn_su2ProductHaar_pos (L : WilsonLattice) {β : ℝ} (hβ : 1 ≤ β) :
    0 < wilsonPartitionFn L (su2ProductHaar L) β := by
  have hnorm := wilsonNormPartitionFn_su2ProductHaar_pos L hβ
  rw [wilsonNormPartitionFn_eq] at hnorm
  exact pos_of_mul_pos_right hnorm (Real.exp_pos _).le

/-- **DISCHARGE (Explicit `O(log β)` Weak-Coupling Free-Energy Density Bound):**
    For EVERY finite-volume lattice `L` and EVERY `β ≥ 1`, on the physical product Haar
    probability measure `su2ProductHaar L`:
      `(su2ProductHaar L Set.univ).toReal / wilsonNormPartitionFn L (su2ProductHaar L) β ≤
         exp (|L.P| + |L.E| * ((3 / 2) * log (16 * β) + log (4 * π)))`. -/
theorem su2_wilson_weak_coupling_free_energy_bound
    (L : WilsonLattice) {β : ℝ} (hβ : 1 ≤ β) :
    (su2ProductHaar L Set.univ).toReal / wilsonNormPartitionFn L (su2ProductHaar L) β ≤
      Real.exp ((Fintype.card L.P : ℝ) +
        (Fintype.card L.E : ℝ) * ((3 / 2 : ℝ) * Real.log (16 * β) + Real.log (4 * Real.pi))) := by
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hpi : 0 < Real.pi := Real.pi_pos
  have h16β : 0 < 16 * β := by positivity
  have h4π : 0 < 4 * Real.pi := by positivity
  let c : ℝ := (1 / (4 * Real.pi)) * (1 / (16 * β)) * Real.sqrt (1 / (16 * β))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hlb := su2_wilson_weak_coupling_partition_lower_bound L hβ
  have hlb_pos : 0 < Real.exp (-(Fintype.card L.P : ℝ)) * c ^ Fintype.card L.E := by positivity
  have huniv : (su2ProductHaar L Set.univ).toReal = 1 := by
    rw [measure_univ, ENNReal.toReal_one]
  rw [huniv]
  have hdiv :
      1 / wilsonNormPartitionFn L (su2ProductHaar L) β ≤
        1 / (Real.exp (-(Fintype.card L.P : ℝ)) * c ^ Fintype.card L.E) :=
    one_div_le_one_div_of_le hlb_pos hlb
  have hc_inv :
      c⁻¹ = Real.exp ((3 / 2 : ℝ) * Real.log (16 * β) + Real.log (4 * Real.pi)) := by
    have hlog : Real.log (c⁻¹) = (3 / 2 : ℝ) * Real.log (16 * β) + Real.log (4 * Real.pi) := by
      have hc_inv_eq : c⁻¹ = (4 * Real.pi) * ((16 * β) * Real.sqrt (16 * β)) := by
        dsimp [c]
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
        field_simp [h4π.ne', h16β.ne', (Real.sqrt_pos.mpr h16β).ne']
      rw [hc_inv_eq,
        Real.log_mul h4π.ne' (mul_pos h16β (Real.sqrt_pos.mpr h16β)).ne',
        Real.log_mul h16β.ne' (Real.sqrt_pos.mpr h16β).ne',
        Real.log_sqrt h16β.le]
      ring
    rw [← hlog, Real.exp_log (inv_pos.mpr hc_pos)]
  have hrhs :
      1 / (Real.exp (-(Fintype.card L.P : ℝ)) * c ^ Fintype.card L.E) =
        Real.exp ((Fintype.card L.P : ℝ) +
          (Fintype.card L.E : ℝ) * ((3 / 2 : ℝ) * Real.log (16 * β) + Real.log (4 * Real.pi))) := by
    rw [one_div, mul_inv, ← Real.exp_neg, neg_neg, ← inv_pow, hc_inv, ← Real.exp_nat_mul,
      ← Real.exp_add]
  exact hdiv.trans_eq hrhs

end WeakCouplingFreeEnergyDischarge

-- ============================================================================
-- Section 4: Unconditional Weak-Coupling 4D Chessboard Large-Field Suppression
-- ============================================================================

section UnconditionalWeakCouplingChessboard

/-- Explicit weak-coupling free-energy density `κ(β) = c_p + c_e * ((3/2) log(16β) + log(4π))`
    derived directly from the physical `SU(2)` product Haar measure for a 4D lattice with
    `c_p` plaquettes per cell (`6` in 4D) and `c_e` links per cell (`4` in 4D). -/
noncomputable def weakCouplingFreeEnergyDensity (c_p c_e β : ℝ) : ℝ :=
  c_p + c_e * ((3 / 2 : ℝ) * Real.log (16 * β) + Real.log (4 * Real.pi))

/-- **UNCONDITIONAL WEAK-COUPLING 4D CHESSBOARD LARGE-FIELD SUPPRESSION:**
    Plugs the discharged free-energy density bound `su2_wilson_weak_coupling_free_energy_bound`,
    partition-function positivity `wilsonPartitionFn_su2ProductHaar_pos`, and integrability
    `integrable_allLargeField_mul_wilsonWeight_su2ProductHaar` directly into
    `WilsonChessboardLargeField.wilson_chessboard_volume_uniform_suppression_4d`.
    For EVERY `β ≥ 1`, EVERY 4D reflection-positive torus `T` matching the physical
    `SU(2)` Wilson disseminated large-field event on `su2ProductHaar L` with
    `|L.P| = c_p * V` and `|L.E| = c_e * V`, and EVERY subset `S` of torus cells:
      `|T.E (subsetAssign oneObs I S)| ≤ exp (-(β * ε * c_p - weakCouplingFreeEnergyDensity c_p c_e β) * |S|)`.
    ("Unconditional" refers to the discharged free-energy/positivity/integrability inputs;
    `hmatch`, `hplaq`, `hlink` remain hypotheses.) -/
theorem su2_wilson_4d_weak_coupling_chessboard_suppression
    {k₀ k₁ k₂ k₃ : ℕ} {A : Type*}
    (T : ReflectionPositiveTorus4D k₀ k₁ k₂ k₃ A) (oneObs I : A)
    (hnorm : T.E (fun _ => oneObs) = 1)
    (L : WilsonLattice)
    {β ε c_p c_e : ℝ} (hβ : 1 ≤ β)
    (hmatch : T.E (fun _ => I) ≤ wilsonExpect L (su2ProductHaar L) β (allLargeField L ε))
    (hplaq : (Fintype.card L.P : ℝ) = c_p * (torus4DVol k₀ k₁ k₂ k₃ : ℝ))
    (hlink : (Fintype.card L.E : ℝ) = c_e * (torus4DVol k₀ k₁ k₂ k₃ : ℝ))
    (S : Finset (Torus4D k₀ k₁ k₂ k₃)) :
    |T.E (subsetAssign oneObs I S)| ≤
      Real.exp (-(β * ε * c_p - weakCouplingFreeEnergyDensity c_p c_e β) * (S.card : ℝ)) := by
  have hβ0 : 0 ≤ β := le_trans zero_le_one hβ
  have hZ : 0 < wilsonPartitionFn L (su2ProductHaar L) β :=
    wilsonPartitionFn_su2ProductHaar_pos L hβ
  have hint : Integrable (fun U => allLargeField L ε U * wilsonWeight L β U) (su2ProductHaar L) :=
    integrable_allLargeField_mul_wilsonWeight_su2ProductHaar L β ε
  have hfe :
      (su2ProductHaar L Set.univ).toReal / wilsonNormPartitionFn L (su2ProductHaar L) β ≤
        Real.exp (weakCouplingFreeEnergyDensity c_p c_e β * (torus4DVol k₀ k₁ k₂ k₃ : ℝ)) := by
    refine (su2_wilson_weak_coupling_free_energy_bound L hβ).trans_eq ?_
    congr 1
    rw [hplaq, hlink]
    unfold weakCouplingFreeEnergyDensity
    ring
  exact wilson_chessboard_volume_uniform_suppression_4d T oneObs I hnorm L (su2ProductHaar L)
    hβ0 hZ hint hmatch hplaq hfe S

/-- **4D Hypercubic Specialization (`c_p = 6` plaquettes per site, `c_e = 4` links per site):** -/
theorem su2_wilson_4d_hypercubic_weak_coupling_chessboard_suppression
    {k₀ k₁ k₂ k₃ : ℕ} {A : Type*}
    (T : ReflectionPositiveTorus4D k₀ k₁ k₂ k₃ A) (oneObs I : A)
    (hnorm : T.E (fun _ => oneObs) = 1)
    (L : WilsonLattice)
    {β ε : ℝ} (hβ : 1 ≤ β)
    (hmatch : T.E (fun _ => I) ≤ wilsonExpect L (su2ProductHaar L) β (allLargeField L ε))
    (hplaq : (Fintype.card L.P : ℝ) = 6 * (torus4DVol k₀ k₁ k₂ k₃ : ℝ))
    (hlink : (Fintype.card L.E : ℝ) = 4 * (torus4DVol k₀ k₁ k₂ k₃ : ℝ))
    (S : Finset (Torus4D k₀ k₁ k₂ k₃)) :
    |T.E (subsetAssign oneObs I S)| ≤
      Real.exp (-(β * ε * 6 - weakCouplingFreeEnergyDensity 6 4 β) * (S.card : ℝ)) :=
  su2_wilson_4d_weak_coupling_chessboard_suppression T oneObs I hnorm L hβ hmatch hplaq hlink S

/-- **Explicit Weak-Coupling Threshold `β₀(ε, c_p, c_e) ≥ 1` for Strictly Positive,
    Linearly Growing Chessboard Decay Rate:**
    For ANY fixed large-field threshold `ε > 0`, `c_p > 0`, and `c_e ≥ 0`, there exists
    an explicit `β₀ ≥ 1` such that for ALL `β ≥ β₀`:
      `(1 / 2) * (ε * c_p) * β ≤ β * ε * c_p - weakCouplingFreeEnergyDensity c_p c_e β`
    and in particular `0 < β * ε * c_p - weakCouplingFreeEnergyDensity c_p c_e β`. -/
theorem exists_beta0_weak_coupling_positive_rate
    {ε c_p c_e : ℝ} (hε : 0 < ε) (hcp : 0 < c_p) (hce : 0 ≤ c_e) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      (1 / 2 : ℝ) * (ε * c_p) * β ≤
        β * ε * c_p - weakCouplingFreeEnergyDensity c_p c_e β ∧
      0 < β * ε * c_p - weakCouplingFreeEnergyDensity c_p c_e β := by
  let A : ℝ := (ε * c_p) / 4
  have hA : 0 < A := by dsimp [A]; positivity
  let α : ℝ := A / (24 * (c_e + 1))
  have hα : 0 < α := by dsimp [α]; positivity
  let C : ℝ := c_p + c_e * Real.log (4 * Real.pi) + c_e * (3 / 2 : ℝ) * (-1 - Real.log α)
  let β₀ : ℝ := max 1 (C / A)
  refine ⟨β₀, le_max_left _ _, ?_⟩
  intro β hβ
  have hβ1 : 1 ≤ β := le_trans (le_max_left _ _) hβ
  have hβC : C / A ≤ β := le_trans (le_max_right _ _) hβ
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have h16β : 0 < 16 * β := by positivity
  -- Elementary bound `log (16 * β) ≤ α * (16 * β) - 1 - log α`
  have hlog : Real.log (16 * β) ≤ α * (16 * β) - 1 - Real.log α := by
    have hmul := Real.log_le_sub_one_of_pos (mul_pos hα h16β)
    rw [Real.log_mul hα.ne' h16β.ne'] at hmul
    linarith
  have hce_le : c_e * ((3 / 2 : ℝ) * Real.log (16 * β)) ≤
      (24 * c_e * α) * β + c_e * (3 / 2 : ℝ) * (-1 - Real.log α) := by
    have h1 := mul_le_mul_of_nonneg_left hlog (mul_nonneg hce (by norm_num : (0 : ℝ) ≤ 3 / 2))
    linarith
  have h24 : 24 * c_e * α ≤ A := by
    dsimp [α]
    have hden : 0 < 24 * (c_e + 1) := by linarith
    have hfrac : (24 * c_e) / (24 * (c_e + 1)) ≤ 1 := by
      rw [div_le_one hden]
      linarith
    calc
      24 * c_e * (A / (24 * (c_e + 1))) = A * ((24 * c_e) / (24 * (c_e + 1))) := by ring
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left hfrac hA.le
      _ = A := mul_one A
  have hAβ : C ≤ A * β := by
    have h := mul_le_mul_of_nonneg_left hβC hA.le
    rwa [mul_div_cancel₀ C hA.ne'] at h
  have hfe_le : weakCouplingFreeEnergyDensity c_p c_e β ≤ (1 / 2 : ℝ) * (ε * c_p) * β := by
    unfold weakCouplingFreeEnergyDensity
    have hlin : (24 * c_e * α) * β ≤ A * β := mul_le_mul_of_nonneg_right h24 hβpos.le
    have h2A : 2 * (A * β) = (1 / 2 : ℝ) * (ε * c_p) * β := by dsimp [A]; ring
    dsimp [C] at hAβ
    linarith
  have hrate : (1 / 2 : ℝ) * (ε * c_p) * β ≤
      β * ε * c_p - weakCouplingFreeEnergyDensity c_p c_e β := by
    linarith
  have hpos : 0 < (1 / 2 : ℝ) * (ε * c_p) * β := by positivity
  exact ⟨hrate, lt_of_lt_of_le hpos hrate⟩

end UnconditionalWeakCouplingChessboard

/-! ## Axiom Audits -/

#print axioms su2DistSqId_eq_sum_sq
#print axioms su2DistSqId_inv
#print axioms su2_chordal_mul_le
#print axioms su2_plaq_small_field_bound
#print axioms plaqHolonomy_small_field_bound
#print axioms wilsonNormWeight_ge_on_smallFieldCap
#print axioms su2Haar_small_field_cap_ge_ennreal
#print axioms su2Haar_small_field_cap_ge
#print axioms integrable_allLargeField_mul_wilsonWeight_su2ProductHaar
#print axioms su2_wilson_weak_coupling_partition_lower_bound
#print axioms wilsonNormPartitionFn_su2ProductHaar_pos
#print axioms wilsonPartitionFn_su2ProductHaar_pos
#print axioms su2_wilson_weak_coupling_free_energy_bound
#print axioms su2_wilson_4d_weak_coupling_chessboard_suppression
#print axioms su2_wilson_4d_hypercubic_weak_coupling_chessboard_suppression
#print axioms exists_beta0_weak_coupling_positive_rate

end MathIR.YM.WilsonWeakCouplingChessboardDischarge
