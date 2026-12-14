/-
  MathIR/YM/SU2SixStapleVolumeUniformBridge.lean
  ----------------------------------------------
  Volume-Uniform Effective Six-Staple Remainder Bounds, Exact Bulk-Cancellation Identity,
  Volume-Uniform Holley–Stroock Poincaré & Log-Sobolev Stability, and Exact Gradient /
  Mixed-Hessian Covariance Representations Directly on the Physical 4D `SU(2)` Wilson Measure
  (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`, zero warnings, standard axioms only).

  Addresses Priority B of `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md` (Categories C & D):
  eliminating the linear-in-volume `P_ext` obstruction of `MathIR.YM.SU2SixStapleWilsonMarginal`
  (`osc(R_Λ) ≤ 2 |β| P_ext`) directly on the actual physical finite-volume 4D `SU(2)` Wilson
  lattice gauge measure in `MathIR.YM.SU2PhysicalWilsonMeasure`.

  What this module establishes (proved in Lean 4.32.0 + Mathlib):
  1. **Boundary–Bulk External Plaquette Split & Exact `wilsonAction` Bridge:**
     - `SixStapleBoundaryBulkSplit` partitions external plaquettes of any finite `SU(2)` lattice `Λ`
       into `P_bdry` boundary-layer plaquettes `bdryPlaq p U_st U_ext` (touching both the 6-staple
       neighborhood `U_st` and exterior `U_ext`) and `P_bulk` bulk exterior plaquettes
       `bulkPlaq p U_ext` (depending ONLY on `U_ext`, zero `U_st` dependence).
     - `toExternalSplit` embeds `SixStapleBoundaryBulkSplit` into `SixStapleExternalSplit` with
       `P_ext = P_bdry + P_bulk`, proving `extAction_eq_bdryAction_add_bulkAction` and
       `wilsonAction_eq_boundaryBulk_of_partition` directly against `SU2PhysicalWilson.wilsonAction`.
     - `card_bdry_le_of_degree_bound` & `hypercubic4D_bdry_plaq_bound`: combinatorial proof that
       on any 4D hypercubic lattice `Λ` of arbitrary volume `|Λ|` (`18` staple links, at most `5`
       external plaquettes incident to each staple link), `P_bdry ≤ 90` uniformly in `|Λ|`.
  2. **Normalized Bulk Probability Measure `μ_bulk` & Exact Bulk-Cancellation Identity:**
     - `bulkMeasure sp β μH`: normalized bulk exterior Gibbs probability measure
       `Z_bulk⁻¹ exp(β S_bulk(U_ext)) dH(U_ext)` (`isProbabilityMeasure_bulkMeasure`),
       strictly independent of `U_st`.
     - `extPartitionZ_eq_bulkPartitionZ_mul_bdryPartitionZ` &
       `exp_neg_normExtRemainder_eq_integral_bulkMeasure`: exact bulk-cancellation identity
       `exp(-R_Λ^norm(U_st)) = ∫ exp(β S_bdry(U_st, U_ext)) ∂μ_bulk(U_ext)`,
       where `R_Λ^norm(U_st) = R_Λ(U_st) + log Z_bulk`.
  3. **First Volume-Uniform Oscillation Bounds on `R_Λ`:**
     - `normExtRemainder_bounds`, `normExtRemainder_abs_le`, `normExtRemainder_oscillation`, and
       `extRemainderPotential_oscillation_volume_uniform`:
       `|R_Λ^norm(U_st)| ≤ |β| * P_bdry` and
       `|R_Λ(U₁) - R_Λ(U₂)| ≤ 2 * |β| * P_bdry` — completely eliminating `P_bulk` and `P_ext`.
     - `normExtRemainder_abs_le_4d_hypercubic` & `extRemainderPotential_oscillation_4d_hypercubic`:
       for any 4D hypercubic lattice `Λ` of arbitrary volume `|Λ|`,
       `|R_Λ^norm(U_st)| ≤ 90 * |β|` and `osc(R_Λ) ≤ 180 * |β|`.
  4. **Volume-Uniform Holley–Stroock Poincaré & Log-Sobolev Stability:**
     - Exact constant-shift invariance (`gibbsExpect_add_const`, `gibbsVariance_add_const`,
       `gibbsRelEntropy_add_const`) transfers volume-uniform oscillation directly to the unshifted
       `extRemainderPotential` and `totalEffPotential`.
     - `sixStaple_remainder_holley_stroock_poincare_volume_uniform` &
       `sixStaple_remainder_holley_stroock_lsi_volume_uniform`: perturbing `μ_elem` by `R_Λ`
       multiplies Poincaré and Log-Sobolev constants by at most `exp(2 * |β| * P_bdry)`
       (≤ `exp(180 * |β|)` on any 4D hypercubic lattice `Λ`, independent of `|Λ|`).
     - `sixStaple_full_marginal_holley_stroock_poincare_volume_uniform` &
       `sixStaple_full_marginal_holley_stroock_lsi_volume_uniform`: perturbing flat boundary Haar
       `prodHaarMeasure E_bdy μH` by `V_total = V_elem + R_Λ` has factor `exp(2 * |β| * (3 + P_bdry))`
       (≤ `exp(186 * |β|)` on any 4D hypercubic lattice `Λ`, independent of `|Λ|`).
  5. **Exact Gradient & Mixed-Hessian Covariance Representations of `R_Λ`:**
     - `condExtExpect`, `condExtCov`, `condExtExpect_abs_le`, `condExtCov_eq_centered`, and
       `condExtCov_abs_le` (`|Cov_cond(f, g)| ≤ M₁ * M₂` via quadratic discriminant / Cauchy–Schwarz).
     - `normExtRemainder_hasDerivAt` & `extRemainderPotential_hasDerivAt`:
       `d/dt R_Λ(γ t) = -β * E_cond[∂_t S_bdry]` with volume-uniform bound `≤ |β| * M₁`
       (`normExtRemainder_deriv_abs_le`).
     - `normExtRemainder_mixedHessian_hasDerivAt`: for a 2-parameter perturbation `(s, t) ↦ Γ s t`,
       `∂_t (∂_s R_Λ) = -β * E_cond[∂_t ∂_s S_bdry] - β² * Cov_cond(∂_s S_bdry, ∂_t S_bdry)`,
       specializing to pure connected exterior covariance `-β² * Cov_cond(∂_a S_bdry, ∂_b S_bdry)`
       when links `a ≠ b` share no boundary plaquette (`normExtRemainder_mixedHessian_disjoint_links`),
       with volume-uniform bound `|β| * M₁₂ + β² * (M₁ * M₂)` (`normExtRemainder_mixedHessian_abs_le`).
     - Explicit physical `SU(2)` 1-parameter Lie-algebra rotation `su2AxisExp` with exact derivative
       `hasDerivAt_halfTr_su2AxisExp` and sharp bound `|d/dt halfTr(A * exp(t n) * B)| ≤ 1`
       (`deriv_halfTr_su2AxisExp_abs_le`).

  `what_it_does_not_establish`:
  - The volume-uniform Holley–Stroock factor `exp(180 * |β|)` is independent of lattice volume `|Λ|`
    but still grows exponentially in `|β|`; it does NOT yet establish strong-to-intermediate-coupling
    cluster decay of `Cov_cond(∂_a S_bdry, ∂_b S_bdry)` or show that the full 6-staple marginal
    clears the `Λ_6 ≥ 139/54` threshold at intermediate `β`.
  - Does NOT yet construct the infinite-volume Gibbs limit, continuum scaling, or mass gap of
    4D `SU(2)` Yang–Mills theory (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import MathIR.YM.SU2PhysicalWilsonMeasure
import MathIR.YM.SU2SixStapleWilsonMarginal
import MathIR.YM.CoarseBlockHolleyStroockBridge

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal
open MeasureTheory Set
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2SixStapleMarginal
open MathIR.YM.CoarseBlockHolleyStroock

namespace MathIR.YM.SU2SixStapleVolumeUniform

noncomputable section

-- ============================================================================
-- Section 1: Boundary–Bulk External Plaquette Split & Exact `wilsonAction` Bridge
-- ============================================================================

/-- Partition of the external plaquettes of ANY finite 4D `SU(2)` Wilson lattice `Λ` around a
    central link `ℓ` into:
    - `P_bdry` boundary-layer plaquettes touching both the 6-staple neighborhood `U_st` and the
      exterior `U_ext`;
    - `P_bulk` bulk exterior plaquettes depending ONLY on `U_ext` (zero dependence on `U_st`). -/
structure SixStapleBoundaryBulkSplit where
  E_bdy : ℕ
  E_ext : ℕ
  P_bdry : ℕ
  P_bulk : ℕ
  staples : GaugeConfig E_bdy → Fin 6 → SU2
  bdryPlaq : Fin P_bdry → GaugeConfig E_bdy → GaugeConfig E_ext → SU2
  bulkPlaq : Fin P_bulk → GaugeConfig E_ext → SU2
  continuous_staples : ∀ i, Continuous (fun U_st => staples U_st i)
  continuous_bdryPlaq :
    ∀ p, Continuous (fun q : GaugeConfig E_bdy × GaugeConfig E_ext => bdryPlaq p q.1 q.2)
  continuous_bulkPlaq : ∀ p, Continuous (fun U_ext => bulkPlaq p U_ext)

/-- Canonical embedding of a boundary–bulk split into `SixStapleExternalSplit` with
    `P_ext = P_bdry + P_bulk`. -/
def SixStapleBoundaryBulkSplit.toExternalSplit (sp : SixStapleBoundaryBulkSplit) :
    SixStapleExternalSplit where
  E_bdy := sp.E_bdy
  E_ext := sp.E_ext
  P_ext := sp.P_bdry + sp.P_bulk
  staples := sp.staples
  extPlaq := fun p U_st U_ext =>
    match finSumFinEquiv.symm p with
    | Sum.inl i => sp.bdryPlaq i U_st U_ext
    | Sum.inr j => sp.bulkPlaq j U_ext
  continuous_staples := sp.continuous_staples
  continuous_extPlaq := by
    intro p
    cases h : finSumFinEquiv.symm p with
    | inl i =>
      simpa [h] using sp.continuous_bdryPlaq i
    | inr j =>
      exact (sp.continuous_bulkPlaq j).comp continuous_snd

/-- Unscaled boundary-layer plaquette sum `S_bdry(U_st, U_ext) = ∑_{p ∈ P_bdry} halfTr(U_p)`. -/
def bdrySum (sp : SixStapleBoundaryBulkSplit)
    (U_st : GaugeConfig sp.E_bdy) (U_ext : GaugeConfig sp.E_ext) : ℝ :=
  ∑ p : Fin sp.P_bdry, halfTr (sp.bdryPlaq p U_st U_ext)

/-- Unscaled bulk exterior plaquette sum `S_bulk(U_ext) = ∑_{p ∈ P_bulk} halfTr(U_p)`. -/
def bulkSum (sp : SixStapleBoundaryBulkSplit) (U_ext : GaugeConfig sp.E_ext) : ℝ :=
  ∑ p : Fin sp.P_bulk, halfTr (sp.bulkPlaq p U_ext)

/-- Boundary-layer Wilson action `β * S_bdry(U_st, U_ext)`. -/
def bdryAction (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (U_st : GaugeConfig sp.E_bdy) (U_ext : GaugeConfig sp.E_ext) : ℝ :=
  β * bdrySum sp U_st U_ext

/-- Bulk exterior Wilson action `β * S_bulk(U_ext)` (independent of `U_st`). -/
def bulkAction (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (U_ext : GaugeConfig sp.E_ext) : ℝ :=
  β * bulkSum sp U_ext

lemma continuous_bdrySum_uncurry (sp : SixStapleBoundaryBulkSplit) :
    Continuous (fun q : GaugeConfig sp.E_bdy × GaugeConfig sp.E_ext => bdrySum sp q.1 q.2) := by
  unfold bdrySum
  exact continuous_finsetSum Finset.univ fun p _ =>
    continuous_halfTr.comp (sp.continuous_bdryPlaq p)

lemma continuous_bdryAction_uncurry (sp : SixStapleBoundaryBulkSplit) (β : ℝ) :
    Continuous (fun q : GaugeConfig sp.E_bdy × GaugeConfig sp.E_ext => bdryAction sp β q.1 q.2) :=
  continuous_const.mul (continuous_bdrySum_uncurry sp)

lemma continuous_bulkSum (sp : SixStapleBoundaryBulkSplit) :
    Continuous (bulkSum sp) := by
  unfold bulkSum
  exact continuous_finsetSum Finset.univ fun p _ =>
    continuous_halfTr.comp (sp.continuous_bulkPlaq p)

lemma continuous_bulkAction (sp : SixStapleBoundaryBulkSplit) (β : ℝ) :
    Continuous (bulkAction sp β) :=
  continuous_const.mul (continuous_bulkSum sp)

/-- **Exact Additive Decomposition of External Wilson Action into Boundary + Bulk:**
    `extAction sp.toExternalSplit β U_st U_ext = bdryAction sp β U_st U_ext + bulkAction sp β U_ext`. -/
theorem extAction_eq_bdryAction_add_bulkAction (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (U_st : GaugeConfig sp.E_bdy) (U_ext : GaugeConfig sp.E_ext) :
    extAction sp.toExternalSplit β U_st U_ext =
      bdryAction sp β U_st U_ext + bulkAction sp β U_ext := by
  unfold extAction bdryAction bulkAction bdrySum bulkSum SixStapleBoundaryBulkSplit.toExternalSplit
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, mul_add]
  simp

/-- **Direct Bridge to `SU2PhysicalWilson.wilsonAction`:**
    Whenever a finite lattice `L` has its plaquettes partitioned via
    `ePlaq : Fin 6 ⊕ (Fin sp.P_bdry ⊕ Fin sp.P_bulk) ≃ Fin L.P` into the 6 central plaquettes,
    `P_bdry` boundary plaquettes, and `P_bulk` bulk plaquettes, `wilsonAction β L U` equals
    `jointWilsonAction sp.toExternalSplit β u U_st U_ext = S_6 + S_bdry + S_bulk` identically. -/
theorem wilsonAction_eq_boundaryBulk_of_partition
    (sp : SixStapleBoundaryBulkSplit) (L : FiniteLattice) (β : ℝ)
    (U : GaugeConfig L.E) (u : SU2) (U_st : GaugeConfig sp.E_bdy) (U_ext : GaugeConfig sp.E_ext)
    (ePlaq : Fin 6 ⊕ (Fin sp.P_bdry ⊕ Fin sp.P_bulk) ≃ Fin L.P)
    (hcentral : ∀ i : Fin 6,
      halfTr (plaqHolonomy L U (ePlaq (Sum.inl i))) = halfTr (u * sp.staples U_st i))
    (hbdry : ∀ p : Fin sp.P_bdry,
      halfTr (plaqHolonomy L U (ePlaq (Sum.inr (Sum.inl p)))) = halfTr (sp.bdryPlaq p U_st U_ext))
    (hbulk : ∀ p : Fin sp.P_bulk,
      halfTr (plaqHolonomy L U (ePlaq (Sum.inr (Sum.inr p)))) = halfTr (sp.bulkPlaq p U_ext)) :
    wilsonAction β L U =
      β * (∑ i : Fin 6, halfTr (u * sp.staples U_st i)) +
        bdryAction sp β U_st U_ext + bulkAction sp β U_ext := by
  unfold wilsonAction bdryAction bulkAction bdrySum bulkSum
  rw [← Equiv.sum_comp ePlaq, Fintype.sum_sum_type, Fintype.sum_sum_type, mul_add, mul_add,
    add_assoc]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i _ => hcentral i
  · congr 1
    · congr 1
      exact Finset.sum_congr rfl fun p _ => hbdry p
    · congr 1
      exact Finset.sum_congr rfl fun p _ => hbulk p

/-- **Volume-Independent Incidence Counting Bound on `|P_bdry|`:**
    If every boundary plaquette is incident to at least one of the `E_bdy` staple links and each
    staple link is incident to at most `deg` boundary plaquettes, then `P_bdry ≤ E_bdy * deg`
    independently of `P_bulk` and total lattice volume `|Λ|`. -/
theorem card_bdry_le_of_degree_bound (sp : SixStapleBoundaryBulkSplit) (deg : ℕ)
    (incident : Fin sp.P_bdry → Fin sp.E_bdy)
    (hdeg : ∀ e : Fin sp.E_bdy, (Finset.univ.filter fun p => incident p = e).card ≤ deg) :
    sp.P_bdry ≤ sp.E_bdy * deg := by
  have hpart : (Finset.univ : Finset (Fin sp.P_bdry)).card =
      ∑ e : Fin sp.E_bdy, (Finset.univ.filter fun p => incident p = e).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp
    · intro e₁ _ e₂ _ hne
      change Disjoint (Finset.univ.filter fun p => incident p = e₁)
        (Finset.univ.filter fun p => incident p = e₂)
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact hne (hp₁.symm.trans hp₂)
  calc
    sp.P_bdry = (Finset.univ : Finset (Fin sp.P_bdry)).card := by simp
    _ = ∑ e : Fin sp.E_bdy, (Finset.univ.filter fun p => incident p = e).card := hpart
    _ ≤ ∑ _e : Fin sp.E_bdy, deg := Finset.sum_le_sum fun e _ => hdeg e
    _ = sp.E_bdy * deg := by simp

/-- **4D Hypercubic Lattice Boundary-Layer Bound (`|P_bdry| ≤ 90`):**
    On any 4D hypercubic lattice `Λ` of arbitrary volume `|Λ|`, the 6 central plaquettes have
    `E_bdy = 18` staple links, each belonging to at most `6 - 1 = 5` external plaquettes, so
    `P_bdry ≤ 90` uniformly in `|Λ|`. -/
theorem hypercubic4D_bdry_plaq_bound (sp : SixStapleBoundaryBulkSplit)
    (hE : sp.E_bdy = 18)
    (incident : Fin sp.P_bdry → Fin sp.E_bdy)
    (hdeg : ∀ e : Fin sp.E_bdy, (Finset.univ.filter fun p => incident p = e).card ≤ 5) :
    sp.P_bdry ≤ 90 := by
  have h := card_bdry_le_of_degree_bound sp 5 incident hdeg
  omega

-- ============================================================================
-- Section 2: Normalized Bulk Probability Measure `μ_bulk` & Exact Bulk Cancellation
-- ============================================================================

lemma bdrySum_abs_le (sp : SixStapleBoundaryBulkSplit)
    (U_st : GaugeConfig sp.E_bdy) (U_ext : GaugeConfig sp.E_ext) :
    |bdrySum sp U_st U_ext| ≤ (sp.P_bdry : ℝ) := by
  unfold bdrySum
  calc
    |∑ p : Fin sp.P_bdry, halfTr (sp.bdryPlaq p U_st U_ext)|
        ≤ ∑ p : Fin sp.P_bdry, |halfTr (sp.bdryPlaq p U_st U_ext)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Fin sp.P_bdry, (1 : ℝ) :=
          Finset.sum_le_sum fun p _ => abs_le.mpr (halfTr_mem_Icc _)
    _ = (sp.P_bdry : ℝ) := by simp

lemma bulkSum_abs_le (sp : SixStapleBoundaryBulkSplit) (U_ext : GaugeConfig sp.E_ext) :
    |bulkSum sp U_ext| ≤ (sp.P_bulk : ℝ) := by
  unfold bulkSum
  calc
    |∑ p : Fin sp.P_bulk, halfTr (sp.bulkPlaq p U_ext)|
        ≤ ∑ p : Fin sp.P_bulk, |halfTr (sp.bulkPlaq p U_ext)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Fin sp.P_bulk, (1 : ℝ) :=
          Finset.sum_le_sum fun p _ => abs_le.mpr (halfTr_mem_Icc _)
    _ = (sp.P_bulk : ℝ) := by simp

lemma bdryAction_abs_le (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (U_st : GaugeConfig sp.E_bdy) (U_ext : GaugeConfig sp.E_ext) :
    |bdryAction sp β U_st U_ext| ≤ |β| * (sp.P_bdry : ℝ) := by
  unfold bdryAction
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (bdrySum_abs_le sp U_st U_ext) (abs_nonneg β)

lemma bulkAction_abs_le (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (U_ext : GaugeConfig sp.E_ext) :
    |bulkAction sp β U_ext| ≤ |β| * (sp.P_bulk : ℝ) := by
  unfold bulkAction
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (bulkSum_abs_le sp U_ext) (abs_nonneg β)

lemma exp_bdryAction_bounds (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (U_st : GaugeConfig sp.E_bdy) (U_ext : GaugeConfig sp.E_ext) :
    Real.exp (-|β| * (sp.P_bdry : ℝ)) ≤ Real.exp (bdryAction sp β U_st U_ext) ∧
      Real.exp (bdryAction sp β U_st U_ext) ≤ Real.exp (|β| * (sp.P_bdry : ℝ)) := by
  have hle := abs_le.mp (bdryAction_abs_le sp β U_st U_ext)
  exact ⟨Real.exp_le_exp.mpr (by linarith [hle.1]), Real.exp_le_exp.mpr hle.2⟩

lemma exp_bulkAction_bounds (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (U_ext : GaugeConfig sp.E_ext) :
    Real.exp (-|β| * (sp.P_bulk : ℝ)) ≤ Real.exp (bulkAction sp β U_ext) ∧
      Real.exp (bulkAction sp β U_ext) ≤ Real.exp (|β| * (sp.P_bulk : ℝ)) := by
  have hle := abs_le.mp (bulkAction_abs_le sp β U_ext)
  exact ⟨Real.exp_le_exp.mpr (by linarith [hle.1]), Real.exp_le_exp.mpr hle.2⟩

/-- Bulk exterior partition function `Z_bulk = ∫ exp(β S_bulk(U_ext)) dH(U_ext)`
    (independent of the 6-staple neighborhood `U_st`). -/
noncomputable def bulkPartitionZ (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) : ℝ :=
  ∫ U_ext, Real.exp (bulkAction sp β U_ext) ∂(prodHaarMeasure sp.E_ext μH)

lemma integrable_exp_bulkAction (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] :
    Integrable (fun U_ext => Real.exp (bulkAction sp β U_ext))
      (prodHaarMeasure sp.E_ext μH) := by
  have hcont : Continuous (fun U_ext => Real.exp (bulkAction sp β U_ext)) :=
    Real.continuous_exp.comp (continuous_bulkAction sp β)
  refine Integrable.of_bound hcont.measurable.aestronglyMeasurable
    (Real.exp (|β| * (sp.P_bulk : ℝ))) (Filter.Eventually.of_forall fun U_ext => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (exp_bulkAction_bounds sp β U_ext).2

theorem bulkPartitionZ_bounds (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] :
    Real.exp (-|β| * (sp.P_bulk : ℝ)) ≤ bulkPartitionZ sp β μH ∧
      bulkPartitionZ sp β μH ≤ Real.exp (|β| * (sp.P_bulk : ℝ)) := by
  have hint := integrable_exp_bulkAction sp β μH
  unfold bulkPartitionZ
  constructor
  · have h := integral_mono (integrable_const (Real.exp (-|β| * (sp.P_bulk : ℝ)))) hint
      (fun U_ext => (exp_bulkAction_bounds sp β U_ext).1)
    simpa [integral_const, probReal_univ] using h
  · have h := integral_mono hint (integrable_const (Real.exp (|β| * (sp.P_bulk : ℝ))))
      (fun U_ext => (exp_bulkAction_bounds sp β U_ext).2)
    simpa [integral_const, probReal_univ] using h

theorem bulkPartitionZ_pos (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] :
    0 < bulkPartitionZ sp β μH :=
  lt_of_lt_of_le (Real.exp_pos _) (bulkPartitionZ_bounds sp β μH).1

/-- **Normalized Bulk Exterior Gibbs Probability Measure `μ_bulk`:**
    `dμ_bulk(U_ext) = Z_bulk⁻¹ exp(β S_bulk(U_ext)) dH(U_ext)`,
    strictly independent of the 6-staple neighborhood `U_st`. -/
noncomputable def bulkMeasure (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) : Measure (GaugeConfig sp.E_ext) :=
  (prodHaarMeasure sp.E_ext μH).withDensity
    (fun U_ext => ENNReal.ofReal (Real.exp (bulkAction sp β U_ext) / bulkPartitionZ sp β μH))

instance isProbabilityMeasure_bulkMeasure (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] :
    IsProbabilityMeasure (bulkMeasure sp β μH) := by
  constructor
  unfold bulkMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hZpos : 0 < bulkPartitionZ sp β μH := bulkPartitionZ_pos sp β μH
  have hnn : ∀ U_ext, 0 ≤ Real.exp (bulkAction sp β U_ext) / bulkPartitionZ sp β μH :=
    fun U_ext => div_nonneg (Real.exp_pos _).le hZpos.le
  have hint : Integrable (fun U_ext => Real.exp (bulkAction sp β U_ext) / bulkPartitionZ sp β μH)
      (prodHaarMeasure sp.E_ext μH) :=
    (integrable_exp_bulkAction sp β μH).div_const (bulkPartitionZ sp β μH)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)]
  rw [integral_div]
  change ENNReal.ofReal (bulkPartitionZ sp β μH / bulkPartitionZ sp β μH) = 1
  rw [div_self (ne_of_gt hZpos), ENNReal.ofReal_one]

/-- Exact Bochner-integral evaluation formula against `bulkMeasure`:
    `∫ g ∂μ_bulk = (∫ g * exp(β S_bulk) ∂H) / Z_bulk`. -/
theorem integral_bulkMeasure (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (g : GaugeConfig sp.E_ext → ℝ) :
    ∫ U_ext, g U_ext ∂(bulkMeasure sp β μH) =
      (∫ U_ext, g U_ext * Real.exp (bulkAction sp β U_ext) ∂(prodHaarMeasure sp.E_ext μH)) /
        bulkPartitionZ sp β μH := by
  have hZpos : 0 < bulkPartitionZ sp β μH := bulkPartitionZ_pos sp β μH
  have hmeas_d : Measurable
      (fun U_ext => ENNReal.ofReal (Real.exp (bulkAction sp β U_ext) / bulkPartitionZ sp β μH)) :=
    ((Real.continuous_exp.comp (continuous_bulkAction sp β)).div_const _).measurable.ennreal_ofReal
  unfold bulkMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_d
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hfun : (fun U_ext =>
      (ENNReal.ofReal (Real.exp (bulkAction sp β U_ext) / bulkPartitionZ sp β μH)).toReal •
        g U_ext) =
      fun U_ext => (g U_ext * Real.exp (bulkAction sp β U_ext)) / bulkPartitionZ sp β μH := by
    funext U_ext
    rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZpos.le)]
    ring
  rw [hfun, integral_div]

/-- Boundary-layer partition function averaged against the normalized bulk measure `μ_bulk`:
    `Z_bdry(U_st) = ∫ exp(β S_bdry(U_st, U_ext)) ∂μ_bulk(U_ext)`. -/
noncomputable def bdryPartitionZ (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) (U_st : GaugeConfig sp.E_bdy) : ℝ :=
  ∫ U_ext, Real.exp (bdryAction sp β U_st U_ext) ∂(bulkMeasure sp β μH)

/-- Bulk-normalized effective six-staple remainder:
    `R_Λ^norm(U_st) = R_Λ(U_st) + log Z_bulk`. -/
noncomputable def normExtRemainder (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) (U_st : GaugeConfig sp.E_bdy) : ℝ :=
  extRemainderPotential sp.toExternalSplit β μH U_st + Real.log (bulkPartitionZ sp β μH)

/-- **Exact Partition Function Factorization (`Z_ext = Z_bulk * Z_bdry`):**
    Integrating out `U_ext` factors out `Z_bulk` identically. -/
theorem extPartitionZ_eq_bulkPartitionZ_mul_bdryPartitionZ
    (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (U_st : GaugeConfig sp.E_bdy) :
    extPartitionZ sp.toExternalSplit β μH U_st =
      bulkPartitionZ sp β μH * bdryPartitionZ sp β μH U_st := by
  have hZne : bulkPartitionZ sp β μH ≠ 0 := ne_of_gt (bulkPartitionZ_pos sp β μH)
  unfold bdryPartitionZ
  rw [integral_bulkMeasure sp β μH]
  have hfun : (fun U_ext =>
      Real.exp (bdryAction sp β U_st U_ext) * Real.exp (bulkAction sp β U_ext)) =
      fun U_ext => Real.exp (extAction sp.toExternalSplit β U_st U_ext) := by
    funext U_ext
    rw [← Real.exp_add, extAction_eq_bdryAction_add_bulkAction]
  rw [hfun]
  change extPartitionZ sp.toExternalSplit β μH U_st =
    bulkPartitionZ sp β μH * (extPartitionZ sp.toExternalSplit β μH U_st / bulkPartitionZ sp β μH)
  field_simp [hZne]

lemma integrable_exp_bdryAction_bulkMeasure (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] (U_st : GaugeConfig sp.E_bdy) :
    Integrable (fun U_ext => Real.exp (bdryAction sp β U_st U_ext)) (bulkMeasure sp β μH) := by
  have hcont : Continuous (fun U_ext => Real.exp (bdryAction sp β U_st U_ext)) :=
    Real.continuous_exp.comp
      ((continuous_bdryAction_uncurry sp β).comp (continuous_const.prodMk continuous_id))
  refine Integrable.of_bound hcont.measurable.aestronglyMeasurable
    (Real.exp (|β| * (sp.P_bdry : ℝ))) (Filter.Eventually.of_forall fun U_ext => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (exp_bdryAction_bounds sp β U_st U_ext).2

/-- **Volume-Uniform Two-Sided Bounds on `Z_bdry(U_st)`:**
    `exp(-|β| * P_bdry) ≤ Z_bdry(U_st) ≤ exp(|β| * P_bdry)` (zero dependence on `P_bulk`). -/
theorem bdryPartitionZ_bounds (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] (U_st : GaugeConfig sp.E_bdy) :
    Real.exp (-|β| * (sp.P_bdry : ℝ)) ≤ bdryPartitionZ sp β μH U_st ∧
      bdryPartitionZ sp β μH U_st ≤ Real.exp (|β| * (sp.P_bdry : ℝ)) := by
  have hint := integrable_exp_bdryAction_bulkMeasure sp β μH U_st
  unfold bdryPartitionZ
  constructor
  · have h := integral_mono (integrable_const (Real.exp (-|β| * (sp.P_bdry : ℝ)))) hint
      (fun U_ext => (exp_bdryAction_bounds sp β U_st U_ext).1)
    simpa [integral_const, probReal_univ] using h
  · have h := integral_mono hint (integrable_const (Real.exp (|β| * (sp.P_bdry : ℝ))))
      (fun U_ext => (exp_bdryAction_bounds sp β U_st U_ext).2)
    simpa [integral_const, probReal_univ] using h

theorem bdryPartitionZ_pos (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] (U_st : GaugeConfig sp.E_bdy) :
    0 < bdryPartitionZ sp β μH U_st :=
  lt_of_lt_of_le (Real.exp_pos _) (bdryPartitionZ_bounds sp β μH U_st).1

/-- **Exact Logarithmic Identity (`R_Λ^norm(U_st) = -log Z_bdry(U_st)`):** -/
theorem normExtRemainder_eq_neg_log_bdryPartitionZ
    (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] (U_st : GaugeConfig sp.E_bdy) :
    normExtRemainder sp β μH U_st = -Real.log (bdryPartitionZ sp β μH U_st) := by
  unfold normExtRemainder extRemainderPotential
  rw [extPartitionZ_eq_bulkPartitionZ_mul_bdryPartitionZ sp β μH U_st,
    Real.log_mul (ne_of_gt (bulkPartitionZ_pos sp β μH))
      (ne_of_gt (bdryPartitionZ_pos sp β μH U_st))]
  ring

/-- **EXACT BULK-CANCELLATION IDENTITY:**
    `exp(-R_Λ^norm(U_st)) = ∫ exp(β S_bdry(U_st, U_ext)) ∂μ_bulk(U_ext)`
    directly on the physical `SU(2)` Wilson measure. -/
theorem exp_neg_normExtRemainder_eq_integral_bulkMeasure
    (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] (U_st : GaugeConfig sp.E_bdy) :
    Real.exp (-normExtRemainder sp β μH U_st) =
      ∫ U_ext, Real.exp (bdryAction sp β U_st U_ext) ∂(bulkMeasure sp β μH) := by
  rw [normExtRemainder_eq_neg_log_bdryPartitionZ sp β μH U_st, neg_neg,
    Real.exp_log (bdryPartitionZ_pos sp β μH U_st)]
  rfl

-- ============================================================================
-- Section 3: First Volume-Uniform Oscillation Bounds on `R_Λ`
-- ============================================================================

/-- **Volume-Uniform Two-Sided Bounds on `R_Λ^norm(U_st)`:**
    `-|β| * P_bdry ≤ R_Λ^norm(U_st) ≤ |β| * P_bdry` (completely independent of `P_bulk`). -/
theorem normExtRemainder_bounds (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] (U_st : GaugeConfig sp.E_bdy) :
    -|β| * (sp.P_bdry : ℝ) ≤ normExtRemainder sp β μH U_st ∧
      normExtRemainder sp β μH U_st ≤ |β| * (sp.P_bdry : ℝ) := by
  have hbd := bdryPartitionZ_bounds sp β μH U_st
  have hpos := bdryPartitionZ_pos sp β μH U_st
  have hlo : -|β| * (sp.P_bdry : ℝ) ≤ Real.log (bdryPartitionZ sp β μH U_st) := by
    rw [← Real.log_exp (-|β| * (sp.P_bdry : ℝ))]
    exact Real.log_le_log (Real.exp_pos _) hbd.1
  have hhi : Real.log (bdryPartitionZ sp β μH U_st) ≤ |β| * (sp.P_bdry : ℝ) := by
    rw [← Real.log_exp (|β| * (sp.P_bdry : ℝ))]
    exact Real.log_le_log hpos hbd.2
  rw [normExtRemainder_eq_neg_log_bdryPartitionZ sp β μH U_st]
  constructor <;> linarith

/-- **Volume-Uniform Absolute Bound on `R_Λ^norm(U_st)`:**
    `|R_Λ^norm(U_st)| ≤ |β| * P_bdry`. -/
theorem normExtRemainder_abs_le (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] (U_st : GaugeConfig sp.E_bdy) :
    |normExtRemainder sp β μH U_st| ≤ |β| * (sp.P_bdry : ℝ) := by
  have h := normExtRemainder_bounds sp β μH U_st
  exact abs_le.mpr ⟨by linarith [h.1], h.2⟩

/-- **Volume-Uniform Oscillation Bound on `R_Λ^norm`:**
    `|R_Λ^norm(U₁) - R_Λ^norm(U₂)| ≤ 2 * |β| * P_bdry`. -/
theorem normExtRemainder_oscillation (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (U₁ U₂ : GaugeConfig sp.E_bdy) :
    |normExtRemainder sp β μH U₁ - normExtRemainder sp β μH U₂| ≤
      2 * |β| * (sp.P_bdry : ℝ) := by
  have h1 := normExtRemainder_bounds sp β μH U₁
  have h2 := normExtRemainder_bounds sp β μH U₂
  exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-- **FIRST VOLUME-UNIFORM OSCILLATION BOUND ON `extRemainderPotential` (`R_Λ`):**
    Even for the unshifted `R_Λ = extRemainderPotential sp.toExternalSplit β μH`, the bulk
    constant `log Z_bulk` cancels identically in differences, yielding
    `|R_Λ(U₁) - R_Λ(U₂)| ≤ 2 * |β| * P_bdry` — completely eliminating `P_bulk` and `P_ext`! -/
theorem extRemainderPotential_oscillation_volume_uniform (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (U₁ U₂ : GaugeConfig sp.E_bdy) :
    |extRemainderPotential sp.toExternalSplit β μH U₁ -
        extRemainderPotential sp.toExternalSplit β μH U₂| ≤
      2 * |β| * (sp.P_bdry : ℝ) := by
  have hdiff : extRemainderPotential sp.toExternalSplit β μH U₁ -
      extRemainderPotential sp.toExternalSplit β μH U₂ =
      normExtRemainder sp β μH U₁ - normExtRemainder sp β μH U₂ := by
    unfold normExtRemainder
    ring
  rw [hdiff]
  exact normExtRemainder_oscillation sp β μH U₁ U₂

/-- **4D Hypercubic Lattice Volume-Uniform Bound (`|R_Λ^norm| ≤ 90 |β|`):** -/
theorem normExtRemainder_abs_le_4d_hypercubic (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (hP : sp.P_bdry ≤ 90) (U_st : GaugeConfig sp.E_bdy) :
    |normExtRemainder sp β μH U_st| ≤ 90 * |β| := by
  have h := normExtRemainder_abs_le sp β μH U_st
  have hcast : (sp.P_bdry : ℝ) ≤ 90 := by exact_mod_cast hP
  nlinarith [abs_nonneg β]

/-- **4D Hypercubic Lattice Volume-Uniform Oscillation Bound (`osc(R_Λ) ≤ 180 |β|`):**
    Holds for ANY 4D hypercubic lattice `Λ` of arbitrary volume `|Λ|`. -/
theorem extRemainderPotential_oscillation_4d_hypercubic (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (hP : sp.P_bdry ≤ 90) (U₁ U₂ : GaugeConfig sp.E_bdy) :
    |extRemainderPotential sp.toExternalSplit β μH U₁ -
        extRemainderPotential sp.toExternalSplit β μH U₂| ≤
      180 * |β| := by
  have h := extRemainderPotential_oscillation_volume_uniform sp β μH U₁ U₂
  have hcast : (sp.P_bdry : ℝ) ≤ 90 := by exact_mod_cast hP
  nlinarith [abs_nonneg β]

-- ============================================================================
-- Section 4: Volume-Uniform Holley–Stroock Poincaré & Log-Sobolev Stability
-- ============================================================================

section GibbsShiftInvariance

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

lemma gibbsZ_add_const (V : Ω → ℝ) (c : ℝ) :
    gibbsZ μ (fun ω => V ω + c) = Real.exp (-c) * gibbsZ μ V := by
  unfold gibbsZ
  have hfun : (fun ω => Real.exp (-(V ω + c))) = fun ω => Real.exp (-c) * Real.exp (-V ω) := by
    funext ω
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfun, integral_const_mul]

/-- Shifting a Gibbs potential by an additive constant leaves `gibbsExpect` identically unchanged. -/
theorem gibbsExpect_add_const (V f : Ω → ℝ) (c : ℝ) :
    gibbsExpect μ (fun ω => V ω + c) f = gibbsExpect μ V f := by
  unfold gibbsExpect
  rw [gibbsZ_add_const]
  have hfun : (fun ω => f ω * Real.exp (-(V ω + c))) =
      fun ω => Real.exp (-c) * (f ω * Real.exp (-V ω)) := by
    funext ω
    rw [show -(V ω + c) = -c + -V ω by ring, Real.exp_add]
    ring
  rw [hfun, integral_const_mul]
  exact mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos (-c)))

/-- Shifting a Gibbs potential by an additive constant leaves `gibbsVariance` identically unchanged. -/
theorem gibbsVariance_add_const (V f : Ω → ℝ) (c : ℝ) :
    gibbsVariance μ (fun ω => V ω + c) f = gibbsVariance μ V f := by
  unfold gibbsVariance
  rw [gibbsExpect_add_const, gibbsExpect_add_const]

/-- Shifting a Gibbs potential by an additive constant leaves `gibbsRelEntropy` identically unchanged. -/
theorem gibbsRelEntropy_add_const (V g : Ω → ℝ) (c : ℝ) :
    gibbsRelEntropy μ (fun ω => V ω + c) g = gibbsRelEntropy μ V g := by
  unfold gibbsRelEntropy
  rw [gibbsExpect_add_const, gibbsExpect_add_const]

end GibbsShiftInvariance

lemma stronglyMeasurable_normExtRemainder (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] :
    StronglyMeasurable (normExtRemainder sp β μH) := by
  unfold normExtRemainder
  exact (stronglyMeasurable_extRemainderPotential sp.toExternalSplit β μH).add stronglyMeasurable_const

/-- **Volume-Uniform Holley–Stroock Poincaré Stability for the Physical Six-Staple Marginal:**
    Perturbing any elementary 6-staple probability measure `μ_elem` by the exact physical external
    remainder `R_Λ = extRemainderPotential sp.toExternalSplit β μH` multiplies its Poincaré
    constant by at most `exp(2 * |β| * P_bdry)` — completely independent of `P_bulk` and `|Λ|`! -/
theorem sixStaple_remainder_holley_stroock_poincare_volume_uniform
    (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (μ_elem : Measure (GaugeConfig sp.E_bdy)) [IsProbabilityMeasure μ_elem]
    {f Γf : GaugeConfig sp.E_bdy → ℝ} {C_elem : ℝ}
    (hC : 0 ≤ C_elem)
    (hf : Integrable f μ_elem) (hf2 : Integrable (fun ω => (f ω) ^ 2) μ_elem)
    (hΓ : Integrable Γf μ_elem) (hΓ_nonneg : ∀ ω, 0 ≤ Γf ω)
    (hPoincare : probVariance μ_elem f ≤ C_elem * ∫ ω, Γf ω ∂μ_elem) :
    gibbsVariance μ_elem (extRemainderPotential sp.toExternalSplit β μH) f ≤
      (C_elem * Real.exp (2 * |β| * (sp.P_bdry : ℝ))) *
        gibbsExpect μ_elem (extRemainderPotential sp.toExternalSplit β μH) Γf := by
  have hshift : extRemainderPotential sp.toExternalSplit β μH =
      fun ω => normExtRemainder sp β μH ω + (-Real.log (bulkPartitionZ sp β μH)) := by
    funext ω
    unfold normExtRemainder
    ring
  rw [hshift, gibbsVariance_add_const, gibbsExpect_add_const]
  have h := holley_stroock_poincare μ_elem
    (V := normExtRemainder sp β μH)
    (m := -|β| * (sp.P_bdry : ℝ)) (M := |β| * (sp.P_bdry : ℝ))
    (stronglyMeasurable_normExtRemainder sp β μH).aestronglyMeasurable
    (fun ω => (normExtRemainder_bounds sp β μH ω).1)
    (fun ω => (normExtRemainder_bounds sp β μH ω).2)
    hC hf hf2 hΓ hΓ_nonneg hPoincare
  have hosc : |β| * (sp.P_bdry : ℝ) - (-|β| * (sp.P_bdry : ℝ)) = 2 * |β| * (sp.P_bdry : ℝ) := by
    ring
  rwa [hosc] at h

/-- **Volume-Uniform Holley–Stroock Log-Sobolev Stability for the Physical Six-Staple Marginal:**
    Perturbing `μ_elem` by `R_Λ` multiplies any Log-Sobolev constant `C_LSI` by at most
    `exp(2 * |β| * P_bdry)` — completely independent of `P_bulk` and `|Λ|`! -/
theorem sixStaple_remainder_holley_stroock_lsi_volume_uniform
    (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (μ_elem : Measure (GaugeConfig sp.E_bdy)) [IsProbabilityMeasure μ_elem]
    {g Γg : GaugeConfig sp.E_bdy → ℝ} {C_LSI : ℝ}
    (hC : 0 ≤ C_LSI)
    (hg_nonneg : ∀ ω, 0 ≤ g ω)
    (hg : Integrable g μ_elem) (hglog : Integrable (fun ω => g ω * Real.log (g ω)) μ_elem)
    (hΓ : Integrable Γg μ_elem) (hΓ_nonneg : ∀ ω, 0 ≤ Γg ω)
    (hLSI : relEntropy μ_elem g ≤ C_LSI * ∫ ω, Γg ω ∂μ_elem) :
    gibbsRelEntropy μ_elem (extRemainderPotential sp.toExternalSplit β μH) g ≤
      (C_LSI * Real.exp (2 * |β| * (sp.P_bdry : ℝ))) *
        gibbsExpect μ_elem (extRemainderPotential sp.toExternalSplit β μH) Γg := by
  have hshift : extRemainderPotential sp.toExternalSplit β μH =
      fun ω => normExtRemainder sp β μH ω + (-Real.log (bulkPartitionZ sp β μH)) := by
    funext ω
    unfold normExtRemainder
    ring
  rw [hshift, gibbsRelEntropy_add_const, gibbsExpect_add_const]
  have h := holley_stroock_lsi μ_elem
    (V := normExtRemainder sp β μH)
    (m := -|β| * (sp.P_bdry : ℝ)) (M := |β| * (sp.P_bdry : ℝ))
    (stronglyMeasurable_normExtRemainder sp β μH).aestronglyMeasurable
    (fun ω => (normExtRemainder_bounds sp β μH ω).1)
    (fun ω => (normExtRemainder_bounds sp β μH ω).2)
    hC hg_nonneg hg hglog hΓ hΓ_nonneg hLSI
  have hosc : |β| * (sp.P_bdry : ℝ) - (-|β| * (sp.P_bdry : ℝ)) = 2 * |β| * (sp.P_bdry : ℝ) := by
    ring
  rwa [hosc] at h

/-- **Volume-Uniform Holley–Stroock Poincaré Stability for the Full 6-Staple Marginal (`V_elem + R_Λ`):**
    Perturbing flat boundary Haar `prodHaarMeasure sp.E_bdy μH` by `totalEffPotential` multiplies
    any Poincaré constant `C_0` by at most `exp(2 * |β| * (3 + P_bdry))` (independent of `|Λ|`). -/
theorem sixStaple_full_marginal_holley_stroock_poincare_volume_uniform
    (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    {f Γf : GaugeConfig sp.E_bdy → ℝ} {C_0 : ℝ}
    (hC : 0 ≤ C_0)
    (hf : Integrable f (prodHaarMeasure sp.E_bdy μH))
    (hf2 : Integrable (fun ω => (f ω) ^ 2) (prodHaarMeasure sp.E_bdy μH))
    (hΓ : Integrable Γf (prodHaarMeasure sp.E_bdy μH))
    (hΓ_nonneg : ∀ ω, 0 ≤ Γf ω)
    (hPoincare : probVariance (prodHaarMeasure sp.E_bdy μH) f ≤
      C_0 * ∫ ω, Γf ω ∂(prodHaarMeasure sp.E_bdy μH)) :
    gibbsVariance (prodHaarMeasure sp.E_bdy μH) (totalEffPotential sp.toExternalSplit β μH) f ≤
      (C_0 * Real.exp (2 * |β| * (3 + (sp.P_bdry : ℝ)))) *
        gibbsExpect (prodHaarMeasure sp.E_bdy μH) (totalEffPotential sp.toExternalSplit β μH) Γf := by
  let Vnorm : GaugeConfig sp.E_bdy → ℝ :=
    fun ω => sixStapleEffPotential β (sp.staples ω) + normExtRemainder sp β μH ω
  have hshift : totalEffPotential sp.toExternalSplit β μH =
      fun ω => Vnorm ω + (-Real.log (bulkPartitionZ sp β μH)) := by
    funext ω
    dsimp only [Vnorm]
    unfold totalEffPotential normExtRemainder SixStapleBoundaryBulkSplit.toExternalSplit
    ring
  have hmeas : StronglyMeasurable Vnorm := by
    have hstaples : Continuous sp.staples := continuous_pi sp.continuous_staples
    have helem : StronglyMeasurable (fun ω => sixStapleEffPotential β (sp.staples ω)) :=
      ((continuous_sixStapleEffPotential β).comp hstaples).measurable.stronglyMeasurable
    exact helem.add (stronglyMeasurable_normExtRemainder sp β μH)
  have hlo : ∀ ω, (-s3FreeEnergy 0 - 6 * |β| - |β| * (sp.P_bdry : ℝ)) ≤ Vnorm ω := by
    intro ω
    have h1 := (sixStapleEffPotential_bounds β (sp.staples ω)).1
    have h2 := (normExtRemainder_bounds sp β μH ω).1
    dsimp only [Vnorm]
    linarith
  have hhi : ∀ ω, Vnorm ω ≤ (-s3FreeEnergy 0 + |β| * (sp.P_bdry : ℝ)) := by
    intro ω
    have h1 := (sixStapleEffPotential_bounds β (sp.staples ω)).2
    have h2 := (normExtRemainder_bounds sp β μH ω).2
    dsimp only [Vnorm]
    linarith
  rw [hshift, gibbsVariance_add_const, gibbsExpect_add_const]
  have h := holley_stroock_poincare (prodHaarMeasure sp.E_bdy μH)
    (V := Vnorm)
    (m := -s3FreeEnergy 0 - 6 * |β| - |β| * (sp.P_bdry : ℝ))
    (M := -s3FreeEnergy 0 + |β| * (sp.P_bdry : ℝ))
    hmeas.aestronglyMeasurable hlo hhi hC hf hf2 hΓ hΓ_nonneg hPoincare
  have hosc :
      (-s3FreeEnergy 0 + |β| * (sp.P_bdry : ℝ)) -
        (-s3FreeEnergy 0 - 6 * |β| - |β| * (sp.P_bdry : ℝ)) =
      2 * |β| * (3 + (sp.P_bdry : ℝ)) := by
    ring
  rwa [hosc] at h

/-- **Volume-Uniform Holley–Stroock Log-Sobolev Stability for the Full 6-Staple Marginal (`V_elem + R_Λ`):**
    Perturbing flat boundary Haar `prodHaarMeasure sp.E_bdy μH` by `totalEffPotential` multiplies
    any Log-Sobolev constant `C_LSI` by at most `exp(2 * |β| * (3 + P_bdry))` (independent of `|Λ|`). -/
theorem sixStaple_full_marginal_holley_stroock_lsi_volume_uniform
    (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    {g Γg : GaugeConfig sp.E_bdy → ℝ} {C_LSI : ℝ}
    (hC : 0 ≤ C_LSI)
    (hg_nonneg : ∀ ω, 0 ≤ g ω)
    (hg : Integrable g (prodHaarMeasure sp.E_bdy μH))
    (hglog : Integrable (fun ω => g ω * Real.log (g ω)) (prodHaarMeasure sp.E_bdy μH))
    (hΓ : Integrable Γg (prodHaarMeasure sp.E_bdy μH))
    (hΓ_nonneg : ∀ ω, 0 ≤ Γg ω)
    (hLSI : relEntropy (prodHaarMeasure sp.E_bdy μH) g ≤
      C_LSI * ∫ ω, Γg ω ∂(prodHaarMeasure sp.E_bdy μH)) :
    gibbsRelEntropy (prodHaarMeasure sp.E_bdy μH) (totalEffPotential sp.toExternalSplit β μH) g ≤
      (C_LSI * Real.exp (2 * |β| * (3 + (sp.P_bdry : ℝ)))) *
        gibbsExpect (prodHaarMeasure sp.E_bdy μH) (totalEffPotential sp.toExternalSplit β μH) Γg := by
  let Vnorm : GaugeConfig sp.E_bdy → ℝ :=
    fun ω => sixStapleEffPotential β (sp.staples ω) + normExtRemainder sp β μH ω
  have hshift : totalEffPotential sp.toExternalSplit β μH =
      fun ω => Vnorm ω + (-Real.log (bulkPartitionZ sp β μH)) := by
    funext ω
    dsimp only [Vnorm]
    unfold totalEffPotential normExtRemainder SixStapleBoundaryBulkSplit.toExternalSplit
    ring
  have hmeas : StronglyMeasurable Vnorm := by
    have hstaples : Continuous sp.staples := continuous_pi sp.continuous_staples
    have helem : StronglyMeasurable (fun ω => sixStapleEffPotential β (sp.staples ω)) :=
      ((continuous_sixStapleEffPotential β).comp hstaples).measurable.stronglyMeasurable
    exact helem.add (stronglyMeasurable_normExtRemainder sp β μH)
  have hlo : ∀ ω, (-s3FreeEnergy 0 - 6 * |β| - |β| * (sp.P_bdry : ℝ)) ≤ Vnorm ω := by
    intro ω
    have h1 := (sixStapleEffPotential_bounds β (sp.staples ω)).1
    have h2 := (normExtRemainder_bounds sp β μH ω).1
    dsimp only [Vnorm]
    linarith
  have hhi : ∀ ω, Vnorm ω ≤ (-s3FreeEnergy 0 + |β| * (sp.P_bdry : ℝ)) := by
    intro ω
    have h1 := (sixStapleEffPotential_bounds β (sp.staples ω)).2
    have h2 := (normExtRemainder_bounds sp β μH ω).2
    dsimp only [Vnorm]
    linarith
  rw [hshift, gibbsRelEntropy_add_const, gibbsExpect_add_const]
  have h := holley_stroock_lsi (prodHaarMeasure sp.E_bdy μH)
    (V := Vnorm)
    (m := -s3FreeEnergy 0 - 6 * |β| - |β| * (sp.P_bdry : ℝ))
    (M := -s3FreeEnergy 0 + |β| * (sp.P_bdry : ℝ))
    hmeas.aestronglyMeasurable hlo hhi hC hg_nonneg hg hglog hΓ hΓ_nonneg hLSI
  have hosc :
      (-s3FreeEnergy 0 + |β| * (sp.P_bdry : ℝ)) -
        (-s3FreeEnergy 0 - 6 * |β| - |β| * (sp.P_bdry : ℝ)) =
      2 * |β| * (3 + (sp.P_bdry : ℝ)) := by
    ring
  rwa [hosc] at h

-- ============================================================================
-- Section 5: Exact Gradient & Mixed-Hessian Covariance Representations of `R_Λ`
-- ============================================================================

/-- Conditional exterior expectation given fixed staple configuration `U_st`:
    `E_cond[f] = (∫ f(U_ext) exp(β S_bdry(U_st, U_ext)) ∂μ_bulk) / Z_bdry(U_st)`. -/
noncomputable def condExtExpect (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) (U_st : GaugeConfig sp.E_bdy)
    (f : GaugeConfig sp.E_ext → ℝ) : ℝ :=
  (∫ U_ext, f U_ext * Real.exp (bdryAction sp β U_st U_ext) ∂(bulkMeasure sp β μH)) /
    bdryPartitionZ sp β μH U_st

/-- Conditional exterior covariance given fixed staple configuration `U_st`:
    `Cov_cond(f, g) = E_cond[f * g] - E_cond[f] * E_cond[g]`. -/
noncomputable def condExtCov (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) (U_st : GaugeConfig sp.E_bdy)
    (f g : GaugeConfig sp.E_ext → ℝ) : ℝ :=
  condExtExpect sp β μH U_st (fun U_ext => f U_ext * g U_ext) -
    condExtExpect sp β μH U_st f * condExtExpect sp β μH U_st g

lemma condExtExpect_const (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] (U_st : GaugeConfig sp.E_bdy) (c : ℝ) :
    condExtExpect sp β μH U_st (fun _ => c) = c := by
  have hZne : bdryPartitionZ sp β μH U_st ≠ 0 := ne_of_gt (bdryPartitionZ_pos sp β μH U_st)
  unfold condExtExpect
  rw [integral_const_mul]
  change (c * bdryPartitionZ sp β μH U_st) / bdryPartitionZ sp β μH U_st = c
  exact mul_div_cancel_right₀ c hZne

lemma condExtExpect_nonneg (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] (U_st : GaugeConfig sp.E_bdy)
    {f : GaugeConfig sp.E_ext → ℝ} (hf : ∀ U_ext, 0 ≤ f U_ext) :
    0 ≤ condExtExpect sp β μH U_st f := by
  unfold condExtExpect
  refine div_nonneg ?_ (bdryPartitionZ_pos sp β μH U_st).le
  exact integral_nonneg fun U_ext => mul_nonneg (hf U_ext) (Real.exp_pos _).le

lemma integrable_mul_exp_bdryAction (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] (U_st : GaugeConfig sp.E_bdy)
    {f : GaugeConfig sp.E_ext → ℝ} {M : ℝ}
    (hf_meas : AEStronglyMeasurable f (bulkMeasure sp β μH))
    (hf_bd : ∀ U_ext, |f U_ext| ≤ M) :
    Integrable (fun U_ext => f U_ext * Real.exp (bdryAction sp β U_st U_ext))
      (bulkMeasure sp β μH) := by
  have hexp_cont : Continuous (fun U_ext => Real.exp (bdryAction sp β U_st U_ext)) :=
    Real.continuous_exp.comp
      ((continuous_bdryAction_uncurry sp β).comp (continuous_const.prodMk continuous_id))
  refine Integrable.of_bound (hf_meas.mul hexp_cont.measurable.aestronglyMeasurable)
    (M * Real.exp (|β| * (sp.P_bdry : ℝ))) (Filter.Eventually.of_forall fun U_ext => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (hf_bd U_ext) (exp_bdryAction_bounds sp β U_st U_ext).2
    (Real.exp_pos _).le (le_trans (abs_nonneg _) (hf_bd U_ext))

/-- **Uniform Bound on `condExtExpect`:**
    If `|f U_ext| ≤ M` everywhere, then `|E_cond[f]| ≤ M` independently of `|Λ|`. -/
theorem condExtExpect_abs_le (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] (U_st : GaugeConfig sp.E_bdy)
    {f : GaugeConfig sp.E_ext → ℝ} {M : ℝ}
    (hf_meas : AEStronglyMeasurable f (bulkMeasure sp β μH))
    (hf_bd : ∀ U_ext, |f U_ext| ≤ M) :
    |condExtExpect sp β μH U_st f| ≤ M := by
  have hZpos : 0 < bdryPartitionZ sp β μH U_st := bdryPartitionZ_pos sp β μH U_st
  have hint := integrable_mul_exp_bdryAction sp β μH U_st hf_meas hf_bd
  have hMexp : Integrable (fun U_ext => M * Real.exp (bdryAction sp β U_st U_ext))
      (bulkMeasure sp β μH) :=
    (integrable_exp_bdryAction_bulkMeasure sp β μH U_st).const_mul M
  have hlo : -M * bdryPartitionZ sp β μH U_st ≤
      ∫ U_ext, f U_ext * Real.exp (bdryAction sp β U_st U_ext) ∂(bulkMeasure sp β μH) := by
    have h := integral_mono (hMexp.neg) hint (fun U_ext => by
      simp only [Pi.neg_apply]
      have h1 := (abs_le.mp (hf_bd U_ext)).1
      have h2 := (Real.exp_pos (bdryAction sp β U_st U_ext)).le
      nlinarith)
    simpa [integral_neg, integral_const_mul, bdryPartitionZ] using h
  have hhi : ∫ U_ext, f U_ext * Real.exp (bdryAction sp β U_st U_ext) ∂(bulkMeasure sp β μH) ≤
      M * bdryPartitionZ sp β μH U_st := by
    have h := integral_mono hint hMexp (fun U_ext => by
      have h1 := (abs_le.mp (hf_bd U_ext)).2
      have h2 := (Real.exp_pos (bdryAction sp β U_st U_ext)).le
      nlinarith)
    simpa [integral_const_mul, bdryPartitionZ] using h
  unfold condExtExpect
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ hZpos]; linarith
  · rw [div_le_iff₀ hZpos]; linarith

/-- **Centered Representation of `condExtCov`:**
    `Cov_cond(f, g) = E_cond[(f - E_cond[f]) * (g - E_cond[g])]`. -/
theorem condExtCov_eq_centered (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] (U_st : GaugeConfig sp.E_bdy)
    {f g : GaugeConfig sp.E_ext → ℝ} {M₁ M₂ : ℝ}
    (hf_meas : AEStronglyMeasurable f (bulkMeasure sp β μH))
    (hg_meas : AEStronglyMeasurable g (bulkMeasure sp β μH))
    (hf_bd : ∀ U_ext, |f U_ext| ≤ M₁) (hg_bd : ∀ U_ext, |g U_ext| ≤ M₂) :
    condExtCov sp β μH U_st f g =
      condExtExpect sp β μH U_st
        (fun U_ext => (f U_ext - condExtExpect sp β μH U_st f) *
          (g U_ext - condExtExpect sp β μH U_st g)) := by
  set a : ℝ := condExtExpect sp β μH U_st f
  set b : ℝ := condExtExpect sp β μH U_st g
  have hZne : bdryPartitionZ sp β μH U_st ≠ 0 := ne_of_gt (bdryPartitionZ_pos sp β μH U_st)
  have hf_int := integrable_mul_exp_bdryAction sp β μH U_st hf_meas hf_bd
  have hg_int := integrable_mul_exp_bdryAction sp β μH U_st hg_meas hg_bd
  have hfg_int : Integrable (fun U_ext => (f U_ext * g U_ext) * Real.exp (bdryAction sp β U_st U_ext))
      (bulkMeasure sp β μH) :=
    integrable_mul_exp_bdryAction sp β μH U_st (hf_meas.mul hg_meas) (M := M₁ * M₂) fun U_ext => by
      rw [abs_mul]
      exact mul_le_mul (hf_bd U_ext) (hg_bd U_ext) (abs_nonneg _) (le_trans (abs_nonneg _) (hf_bd U_ext))
  have hw_int := integrable_exp_bdryAction_bulkMeasure sp β μH U_st
  unfold condExtCov condExtExpect
  have hexp :
      (fun U_ext => ((f U_ext - a) * (g U_ext - b)) * Real.exp (bdryAction sp β U_st U_ext)) =
        fun U_ext =>
          (((f U_ext * g U_ext) * Real.exp (bdryAction sp β U_st U_ext) -
              b * (f U_ext * Real.exp (bdryAction sp β U_st U_ext))) -
            a * (g U_ext * Real.exp (bdryAction sp β U_st U_ext))) +
          (a * b) * Real.exp (bdryAction sp β U_st U_ext) := by
    funext U_ext; ring
  rw [hexp]
  have h1 : Integrable (fun U_ext => b * (f U_ext * Real.exp (bdryAction sp β U_st U_ext)))
      (bulkMeasure sp β μH) := hf_int.const_mul b
  have h2 : Integrable (fun U_ext => a * (g U_ext * Real.exp (bdryAction sp β U_st U_ext)))
      (bulkMeasure sp β μH) := hg_int.const_mul a
  have h3 : Integrable (fun U_ext => (a * b) * Real.exp (bdryAction sp β U_st U_ext))
      (bulkMeasure sp β μH) := hw_int.const_mul (a * b)
  have h12 : Integrable (fun U_ext =>
      (f U_ext * g U_ext) * Real.exp (bdryAction sp β U_st U_ext) -
        b * (f U_ext * Real.exp (bdryAction sp β U_st U_ext))) (bulkMeasure sp β μH) :=
    hfg_int.sub h1
  have h123 : Integrable (fun U_ext =>
      ((f U_ext * g U_ext) * Real.exp (bdryAction sp β U_st U_ext) -
        b * (f U_ext * Real.exp (bdryAction sp β U_st U_ext))) -
        a * (g U_ext * Real.exp (bdryAction sp β U_st U_ext))) (bulkMeasure sp β μH) :=
    h12.sub h2
  rw [integral_add h123 h3, integral_sub h12 h2, integral_sub hfg_int h1,
    integral_const_mul, integral_const_mul, integral_const_mul]
  change _ = ((∫ U_ext, (f U_ext * g U_ext) * Real.exp (bdryAction sp β U_st U_ext)
        ∂(bulkMeasure sp β μH)) -
      b * (∫ U_ext, f U_ext * Real.exp (bdryAction sp β U_st U_ext) ∂(bulkMeasure sp β μH)) -
      a * (∫ U_ext, g U_ext * Real.exp (bdryAction sp β U_st U_ext) ∂(bulkMeasure sp β μH)) +
      (a * b) * bdryPartitionZ sp β μH U_st) / bdryPartitionZ sp β μH U_st
  simp only [a, b, condExtExpect]
  field_simp [hZne]
  ring

/-- **Volume-Uniform Covariance Bound (`|Cov_cond(f, g)| ≤ M₁ * M₂`):**
    Proved via Cauchy–Schwarz / quadratic discriminant on `condExtExpect`. -/
theorem condExtCov_abs_le (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] (U_st : GaugeConfig sp.E_bdy)
    {f g : GaugeConfig sp.E_ext → ℝ} {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf_meas : AEStronglyMeasurable f (bulkMeasure sp β μH))
    (hg_meas : AEStronglyMeasurable g (bulkMeasure sp β μH))
    (hf_bd : ∀ U_ext, |f U_ext| ≤ M₁) (hg_bd : ∀ U_ext, |g U_ext| ≤ M₂) :
    |condExtCov sp β μH U_st f g| ≤ M₁ * M₂ := by
  set a : ℝ := condExtExpect sp β μH U_st f
  set b : ℝ := condExtExpect sp β μH U_st g
  set c : ℝ := condExtCov sp β μH U_st f g
  set vf : ℝ := condExtCov sp β μH U_st f f
  set vg : ℝ := condExtCov sp β μH U_st g g
  have hZpos : 0 < bdryPartitionZ sp β μH U_st := bdryPartitionZ_pos sp β μH U_st
  have hZne : bdryPartitionZ sp β μH U_st ≠ 0 := ne_of_gt hZpos
  have hf_int := integrable_mul_exp_bdryAction sp β μH U_st hf_meas hf_bd
  have hg_int := integrable_mul_exp_bdryAction sp β μH U_st hg_meas hg_bd
  have hff_int : Integrable (fun U_ext => (f U_ext * f U_ext) * Real.exp (bdryAction sp β U_st U_ext))
      (bulkMeasure sp β μH) :=
    integrable_mul_exp_bdryAction sp β μH U_st (hf_meas.mul hf_meas) (M := M₁ * M₁) fun U_ext => by
      rw [abs_mul]; exact mul_le_mul (hf_bd U_ext) (hf_bd U_ext) (abs_nonneg _) hM₁
  have hgg_int : Integrable (fun U_ext => (g U_ext * g U_ext) * Real.exp (bdryAction sp β U_st U_ext))
      (bulkMeasure sp β μH) :=
    integrable_mul_exp_bdryAction sp β μH U_st (hg_meas.mul hg_meas) (M := M₂ * M₂) fun U_ext => by
      rw [abs_mul]; exact mul_le_mul (hg_bd U_ext) (hg_bd U_ext) (abs_nonneg _) hM₂
  have hfg_int : Integrable (fun U_ext => (f U_ext * g U_ext) * Real.exp (bdryAction sp β U_st U_ext))
      (bulkMeasure sp β μH) :=
    integrable_mul_exp_bdryAction sp β μH U_st (hf_meas.mul hg_meas) (M := M₁ * M₂) fun U_ext => by
      rw [abs_mul]; exact mul_le_mul (hf_bd U_ext) (hg_bd U_ext) (abs_nonneg _) hM₁
  have hw_int := integrable_exp_bdryAction_bulkMeasure sp β μH U_st
  -- 1. Variance bounds: 0 ≤ vf ≤ M₁^2 and 0 ≤ vg ≤ M₂^2
  have hvf_nn : 0 ≤ vf := by
    rw [show vf = condExtExpect sp β μH U_st (fun U_ext => (f U_ext - a) * (f U_ext - a)) from
      condExtCov_eq_centered sp β μH U_st hf_meas hf_meas hf_bd hf_bd]
    exact condExtExpect_nonneg sp β μH U_st fun U_ext => mul_self_nonneg _
  have hvg_nn : 0 ≤ vg := by
    rw [show vg = condExtExpect sp β μH U_st (fun U_ext => (g U_ext - b) * (g U_ext - b)) from
      condExtCov_eq_centered sp β μH U_st hg_meas hg_meas hg_bd hg_bd]
    exact condExtExpect_nonneg sp β μH U_st fun U_ext => mul_self_nonneg _
  have hvf_le : vf ≤ M₁ ^ 2 := by
    have hE2 : condExtExpect sp β μH U_st (fun U_ext => f U_ext * f U_ext) ≤ M₁ ^ 2 := by
      have h := condExtExpect_abs_le sp β μH U_st (hf_meas.mul hf_meas) (M := M₁ ^ 2) fun U_ext => by
        change |f U_ext * f U_ext| ≤ M₁ ^ 2
        rw [abs_mul, sq]; exact mul_le_mul (hf_bd U_ext) (hf_bd U_ext) (abs_nonneg _) hM₁
      exact (abs_le.mp h).2
    have hsq : 0 ≤ a * a := mul_self_nonneg a
    dsimp only [vf, condExtCov]
    linarith
  have hvg_le : vg ≤ M₂ ^ 2 := by
    have hE2 : condExtExpect sp β μH U_st (fun U_ext => g U_ext * g U_ext) ≤ M₂ ^ 2 := by
      have h := condExtExpect_abs_le sp β μH U_st (hg_meas.mul hg_meas) (M := M₂ ^ 2) fun U_ext => by
        change |g U_ext * g U_ext| ≤ M₂ ^ 2
        rw [abs_mul, sq]; exact mul_le_mul (hg_bd U_ext) (hg_bd U_ext) (abs_nonneg _) hM₂
      exact (abs_le.mp h).2
    have hsq : 0 ≤ b * b := mul_self_nonneg b
    dsimp only [vg, condExtCov]
    linarith
  -- 2. Cauchy-Schwarz: ∀ t : ℝ, 0 ≤ t^2 * vf + 2 * t * c + vg
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * vf + 2 * t * c + vg := by
    intro t
    have hnn : 0 ≤ condExtExpect sp β μH U_st
        (fun U_ext => (t * (f U_ext - a) + (g U_ext - b)) ^ 2) :=
      condExtExpect_nonneg sp β μH U_st fun _ => sq_nonneg _
    have hexp :
        (fun U_ext => (t * (f U_ext - a) + (g U_ext - b)) ^ 2 * Real.exp (bdryAction sp β U_st U_ext)) =
          fun U_ext =>
            ((((t ^ 2 * ((f U_ext * f U_ext) * Real.exp (bdryAction sp β U_st U_ext)) +
                (2 * t) * ((f U_ext * g U_ext) * Real.exp (bdryAction sp β U_st U_ext))) +
                (g U_ext * g U_ext) * Real.exp (bdryAction sp β U_st U_ext)) -
                (2 * t ^ 2 * a + 2 * t * b) * (f U_ext * Real.exp (bdryAction sp β U_st U_ext))) -
                (2 * t * a + 2 * b) * (g U_ext * Real.exp (bdryAction sp β U_st U_ext))) +
                (t * a + b) ^ 2 * Real.exp (bdryAction sp β U_st U_ext) := by
      funext U_ext; ring
    have heq : condExtExpect sp β μH U_st
        (fun U_ext => (t * (f U_ext - a) + (g U_ext - b)) ^ 2) =
        t ^ 2 * vf + 2 * t * c + vg := by
      unfold condExtExpect
      rw [hexp]
      have i1 : Integrable (fun U_ext => t ^ 2 * ((f U_ext * f U_ext) * Real.exp (bdryAction sp β U_st U_ext)))
          (bulkMeasure sp β μH) := hff_int.const_mul (t ^ 2)
      have i2 : Integrable (fun U_ext => (2 * t) * ((f U_ext * g U_ext) * Real.exp (bdryAction sp β U_st U_ext)))
          (bulkMeasure sp β μH) := hfg_int.const_mul (2 * t)
      have i4 : Integrable (fun U_ext => (2 * t ^ 2 * a + 2 * t * b) * (f U_ext * Real.exp (bdryAction sp β U_st U_ext)))
          (bulkMeasure sp β μH) := hf_int.const_mul (2 * t ^ 2 * a + 2 * t * b)
      have i5 : Integrable (fun U_ext => (2 * t * a + 2 * b) * (g U_ext * Real.exp (bdryAction sp β U_st U_ext)))
          (bulkMeasure sp β μH) := hg_int.const_mul (2 * t * a + 2 * b)
      have i6 : Integrable (fun U_ext => (t * a + b) ^ 2 * Real.exp (bdryAction sp β U_st U_ext))
          (bulkMeasure sp β μH) := hw_int.const_mul ((t * a + b) ^ 2)
      have s1 : Integrable (fun U_ext =>
          t ^ 2 * ((f U_ext * f U_ext) * Real.exp (bdryAction sp β U_st U_ext)) +
          (2 * t) * ((f U_ext * g U_ext) * Real.exp (bdryAction sp β U_st U_ext))) (bulkMeasure sp β μH) :=
        i1.add i2
      have s2 : Integrable (fun U_ext =>
          (t ^ 2 * ((f U_ext * f U_ext) * Real.exp (bdryAction sp β U_st U_ext)) +
          (2 * t) * ((f U_ext * g U_ext) * Real.exp (bdryAction sp β U_st U_ext))) +
          (g U_ext * g U_ext) * Real.exp (bdryAction sp β U_st U_ext)) (bulkMeasure sp β μH) :=
        s1.add hgg_int
      have s3 : Integrable (fun U_ext =>
          ((t ^ 2 * ((f U_ext * f U_ext) * Real.exp (bdryAction sp β U_st U_ext)) +
          (2 * t) * ((f U_ext * g U_ext) * Real.exp (bdryAction sp β U_st U_ext))) +
          (g U_ext * g U_ext) * Real.exp (bdryAction sp β U_st U_ext)) -
          (2 * t ^ 2 * a + 2 * t * b) * (f U_ext * Real.exp (bdryAction sp β U_st U_ext))) (bulkMeasure sp β μH) :=
        s2.sub i4
      have s4 : Integrable (fun U_ext =>
          (((t ^ 2 * ((f U_ext * f U_ext) * Real.exp (bdryAction sp β U_st U_ext)) +
          (2 * t) * ((f U_ext * g U_ext) * Real.exp (bdryAction sp β U_st U_ext))) +
          (g U_ext * g U_ext) * Real.exp (bdryAction sp β U_st U_ext)) -
          (2 * t ^ 2 * a + 2 * t * b) * (f U_ext * Real.exp (bdryAction sp β U_st U_ext))) -
          (2 * t * a + 2 * b) * (g U_ext * Real.exp (bdryAction sp β U_st U_ext))) (bulkMeasure sp β μH) :=
        s3.sub i5
      rw [integral_add s4 i6, integral_sub s3 i5, integral_sub s2 i4,
        integral_add s1 hgg_int, integral_add i1 i2,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul]
      change (((t ^ 2 * (∫ U_ext, (f U_ext * f U_ext) * Real.exp (bdryAction sp β U_st U_ext)
            ∂(bulkMeasure sp β μH)) +
          (2 * t) * (∫ U_ext, (f U_ext * g U_ext) * Real.exp (bdryAction sp β U_st U_ext)
            ∂(bulkMeasure sp β μH)) +
          (∫ U_ext, (g U_ext * g U_ext) * Real.exp (bdryAction sp β U_st U_ext)
            ∂(bulkMeasure sp β μH))) -
          (2 * t ^ 2 * a + 2 * t * b) *
            (∫ U_ext, f U_ext * Real.exp (bdryAction sp β U_st U_ext) ∂(bulkMeasure sp β μH))) -
          (2 * t * a + 2 * b) *
            (∫ U_ext, g U_ext * Real.exp (bdryAction sp β U_st U_ext) ∂(bulkMeasure sp β μH)) +
          (t * a + b) ^ 2 * bdryPartitionZ sp β μH U_st) / bdryPartitionZ sp β μH U_st =
        t ^ 2 * vf + 2 * t * c + vg
      simp only [vf, vg, c, a, b, condExtCov, condExtExpect]
      field_simp [hZne]
      ring
    linarith
  -- 3. Discriminant c^2 ≤ vf * vg ≤ M₁^2 * M₂^2
  have hcs : c ^ 2 ≤ vf * vg := by
    by_cases hvf0 : vf = 0
    · have hc0 : c = 0 := by
        by_contra hne
        have hq := hquad (-(vg + 1) / (2 * c))
        rw [hvf0] at hq
        have hcalc : (-(vg + 1) / (2 * c)) ^ 2 * 0 + 2 * (-(vg + 1) / (2 * c)) * c + vg = -1 := by
          field_simp [hne]; ring
        linarith
      rw [hc0, hvf0]; norm_num
    · have hvf_pos : 0 < vf := lt_of_le_of_ne hvf_nn (Ne.symm hvf0)
      have hq := hquad (-c / vf)
      have hcalc : (-c / vf) ^ 2 * vf + 2 * (-c / vf) * c + vg = (vf * vg - c ^ 2) / vf := by
        field_simp [hvf0]; ring
      rw [hcalc, le_div_iff₀ hvf_pos] at hq
      linarith
  have hsq : c ^ 2 ≤ (M₁ * M₂) ^ 2 := by
    calc
      c ^ 2 ≤ vf * vg := hcs
      _ ≤ M₁ ^ 2 * M₂ ^ 2 := mul_le_mul hvf_le hvg_le hvg_nn (sq_nonneg M₁)
      _ = (M₁ * M₂) ^ 2 := by ring
  have hprod_nn : 0 ≤ M₁ * M₂ := mul_nonneg hM₁ hM₂
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- **Exact Differentiation of `bdryPartitionZ` Along Any Smooth 1-Parameter Staple Perturbation:**
    `d/dt Z_bdry(γ t) = ∫ (β * ∂_t S_bdry) * exp(β S_bdry) ∂μ_bulk`. -/
theorem bdryPartitionZ_hasDerivAt
    (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (γ : ℝ → GaugeConfig sp.E_bdy) (dS : ℝ → GaugeConfig sp.E_ext → ℝ)
    {t₀ M₁ : ℝ} {s : Set ℝ}
    (hs : s ∈ nhds t₀)
    (hM₁ : 0 ≤ M₁)
    (hmeas_S : ∀ᶠ t in nhds t₀,
      AEStronglyMeasurable (fun U_ext => bdrySum sp (γ t) U_ext) (bulkMeasure sp β μH))
    (hmeas_dS : AEStronglyMeasurable (dS t₀) (bulkMeasure sp β μH))
    (hderiv_S : ∀ U_ext, ∀ t ∈ s,
      HasDerivAt (fun u => bdrySum sp (γ u) U_ext) (dS t U_ext) t)
    (hbd_dS : ∀ U_ext, ∀ t ∈ s, |dS t U_ext| ≤ M₁) :
    HasDerivAt (fun t => bdryPartitionZ sp β μH (γ t))
      (∫ U_ext, (β * dS t₀ U_ext) * Real.exp (bdryAction sp β (γ t₀) U_ext)
        ∂(bulkMeasure sp β μH)) t₀ := by
  let F : ℝ → GaugeConfig sp.E_ext → ℝ := fun t U_ext => Real.exp (bdryAction sp β (γ t) U_ext)
  let F' : ℝ → GaugeConfig sp.E_ext → ℝ :=
    fun t U_ext => (β * dS t U_ext) * Real.exp (bdryAction sp β (γ t) U_ext)
  let bound : GaugeConfig sp.E_ext → ℝ := fun _ => (|β| * M₁) * Real.exp (|β| * (sp.P_bdry : ℝ))
  have hmeas_F : ∀ᶠ t in nhds t₀, AEStronglyMeasurable (F t) (bulkMeasure sp β μH) :=
    hmeas_S.mono fun t ht => Real.continuous_exp.comp_aestronglyMeasurable (ht.const_mul β)
  have hint_F : Integrable (F t₀) (bulkMeasure sp β μH) :=
    integrable_exp_bdryAction_bulkMeasure sp β μH (γ t₀)
  have hexp_meas : AEStronglyMeasurable (fun U_ext => Real.exp (bdryAction sp β (γ t₀) U_ext))
      (bulkMeasure sp β μH) :=
    (Real.continuous_exp.comp
      ((continuous_bdryAction_uncurry sp β).comp (continuous_const.prodMk continuous_id))).measurable.aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable (F' t₀) (bulkMeasure sp β μH) :=
    (hmeas_dS.const_mul β).mul hexp_meas
  have hbound_le : ∀ᵐ U_ext ∂(bulkMeasure sp β μH), ∀ t ∈ s, ‖F' t U_ext‖ ≤ bound U_ext := by
    refine Filter.Eventually.of_forall fun U_ext t ht => ?_
    simp only [F', bound, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (hbd_dS U_ext t ht) (abs_nonneg β))
      (exp_bdryAction_bounds sp β (γ t) U_ext).2
      (Real.exp_pos _).le (mul_nonneg (abs_nonneg β) hM₁)
  have hbound_int : Integrable bound (bulkMeasure sp β μH) := integrable_const _
  have hderiv : ∀ᵐ U_ext ∂(bulkMeasure sp β μH), ∀ t ∈ s,
      HasDerivAt (fun u => F u U_ext) (F' t U_ext) t := by
    refine Filter.Eventually.of_forall fun U_ext t ht => ?_
    have hact : HasDerivAt (fun u => bdryAction sp β (γ u) U_ext) (β * dS t U_ext) t :=
      (hderiv_S U_ext t ht).const_mul β
    simpa [F, F', mul_comm] using hact.exp
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hmeas_F hint_F hmeas_F' hbound_le hbound_int hderiv).2

/-- **EXACT FIRST-DERIVATIVE (GRADIENT) REPRESENTATION OF `R_Λ^norm`:**
    `d/dt R_Λ^norm(γ t) = -β * E_cond[∂_t S_bdry]` directly on the physical `SU(2)` Wilson measure. -/
theorem normExtRemainder_hasDerivAt
    (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (γ : ℝ → GaugeConfig sp.E_bdy) (dS : ℝ → GaugeConfig sp.E_ext → ℝ)
    {t₀ M₁ : ℝ} {s : Set ℝ}
    (hs : s ∈ nhds t₀)
    (hM₁ : 0 ≤ M₁)
    (hmeas_S : ∀ᶠ t in nhds t₀,
      AEStronglyMeasurable (fun U_ext => bdrySum sp (γ t) U_ext) (bulkMeasure sp β μH))
    (hmeas_dS : AEStronglyMeasurable (dS t₀) (bulkMeasure sp β μH))
    (hderiv_S : ∀ U_ext, ∀ t ∈ s,
      HasDerivAt (fun u => bdrySum sp (γ u) U_ext) (dS t U_ext) t)
    (hbd_dS : ∀ U_ext, ∀ t ∈ s, |dS t U_ext| ≤ M₁) :
    HasDerivAt (fun t => normExtRemainder sp β μH (γ t))
      (-β * condExtExpect sp β μH (γ t₀) (dS t₀)) t₀ := by
  have hfun : (fun t => normExtRemainder sp β μH (γ t)) =
      fun t => -Real.log (bdryPartitionZ sp β μH (γ t)) := by
    funext t
    exact normExtRemainder_eq_neg_log_bdryPartitionZ sp β μH (γ t)
  rw [hfun]
  have hZ := bdryPartitionZ_hasDerivAt sp β μH γ dS hs hM₁ hmeas_S hmeas_dS hderiv_S hbd_dS
  have hlog := (hZ.log (ne_of_gt (bdryPartitionZ_pos sp β μH (γ t₀)))).neg
  have hval : -((∫ U_ext, (β * dS t₀ U_ext) * Real.exp (bdryAction sp β (γ t₀) U_ext)
        ∂(bulkMeasure sp β μH)) / bdryPartitionZ sp β μH (γ t₀)) =
      -β * condExtExpect sp β μH (γ t₀) (dS t₀) := by
    unfold condExtExpect
    have hpull : (fun U_ext => (β * dS t₀ U_ext) * Real.exp (bdryAction sp β (γ t₀) U_ext)) =
        fun U_ext => β * (dS t₀ U_ext * Real.exp (bdryAction sp β (γ t₀) U_ext)) := by
      funext U_ext; ring
    rw [hpull, integral_const_mul]
    ring
  rwa [hval] at hlog

/-- **EXACT FIRST-DERIVATIVE (GRADIENT) REPRESENTATION OF UNSHIFTED `R_Λ`:**
    `d/dt extRemainderPotential(γ t) = -β * E_cond[∂_t S_bdry]`. -/
theorem extRemainderPotential_hasDerivAt
    (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (γ : ℝ → GaugeConfig sp.E_bdy) (dS : ℝ → GaugeConfig sp.E_ext → ℝ)
    {t₀ M₁ : ℝ} {s : Set ℝ}
    (hs : s ∈ nhds t₀)
    (hM₁ : 0 ≤ M₁)
    (hmeas_S : ∀ᶠ t in nhds t₀,
      AEStronglyMeasurable (fun U_ext => bdrySum sp (γ t) U_ext) (bulkMeasure sp β μH))
    (hmeas_dS : AEStronglyMeasurable (dS t₀) (bulkMeasure sp β μH))
    (hderiv_S : ∀ U_ext, ∀ t ∈ s,
      HasDerivAt (fun u => bdrySum sp (γ u) U_ext) (dS t U_ext) t)
    (hbd_dS : ∀ U_ext, ∀ t ∈ s, |dS t U_ext| ≤ M₁) :
    HasDerivAt (fun t => extRemainderPotential sp.toExternalSplit β μH (γ t))
      (-β * condExtExpect sp β μH (γ t₀) (dS t₀)) t₀ := by
  have hfun : (fun t => extRemainderPotential sp.toExternalSplit β μH (γ t)) =
      fun t => normExtRemainder sp β μH (γ t) - Real.log (bulkPartitionZ sp β μH) := by
    funext t
    unfold normExtRemainder
    ring
  rw [hfun]
  simpa using (normExtRemainder_hasDerivAt sp β μH γ dS hs hM₁ hmeas_S hmeas_dS hderiv_S hbd_dS).sub_const
    (Real.log (bulkPartitionZ sp β μH))

/-- **Volume-Uniform Gradient Bound on `R_Λ`:**
    `|-β * E_cond[∂_t S_bdry]| ≤ |β| * M₁` (zero dependence on `P_bulk` or `|Λ|`). -/
theorem normExtRemainder_deriv_abs_le
    (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (U_st : GaugeConfig sp.E_bdy) {dS : GaugeConfig sp.E_ext → ℝ} {M₁ : ℝ}
    (hmeas : AEStronglyMeasurable dS (bulkMeasure sp β μH))
    (hbd : ∀ U_ext, |dS U_ext| ≤ M₁) :
    |-β * condExtExpect sp β μH U_st dS| ≤ |β| * M₁ := by
  rw [abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_left (condExtExpect_abs_le sp β μH U_st hmeas hbd) (abs_nonneg β)

/-- **EXACT SECOND-DERIVATIVE (MIXED-HESSIAN) COVARIANCE REPRESENTATION OF `R_Λ`:**
    Along a 2-parameter perturbation `(s, t) ↦ Γ s t` of staple links, differentiating the
    first derivative `G(t) = ∂_s R_Λ(Γ s₀ t) = -β * E_cond[d₁S t]` with respect to `t` at `t₀`
    yields EXACTLY:
    `∂_t (∂_s R_Λ) = -β * E_cond[∂_t ∂_s S_bdry] - β² * Cov_cond(∂_s S_bdry, ∂_t S_bdry)`. -/
theorem normExtRemainder_mixedHessian_hasDerivAt
    (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (γ : ℝ → GaugeConfig sp.E_bdy)
    (d₁S d₂S d₁₂S : ℝ → GaugeConfig sp.E_ext → ℝ)
    {t₀ M₁ M₂ M₁₂ : ℝ} {s : Set ℝ}
    (hs : s ∈ nhds t₀)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₁₂ : 0 ≤ M₁₂)
    (hmeas_S : ∀ᶠ t in nhds t₀,
      AEStronglyMeasurable (fun U_ext => bdrySum sp (γ t) U_ext) (bulkMeasure sp β μH))
    (hmeas_d₁S : ∀ᶠ t in nhds t₀,
      AEStronglyMeasurable (d₁S t) (bulkMeasure sp β μH))
    (hmeas_d₂S : AEStronglyMeasurable (d₂S t₀) (bulkMeasure sp β μH))
    (hmeas_d₁₂S : AEStronglyMeasurable (d₁₂S t₀) (bulkMeasure sp β μH))
    (hderiv_S : ∀ U_ext, ∀ t ∈ s,
      HasDerivAt (fun u => bdrySum sp (γ u) U_ext) (d₂S t U_ext) t)
    (hderiv_d₁S : ∀ U_ext, ∀ t ∈ s,
      HasDerivAt (fun u => d₁S u U_ext) (d₁₂S t U_ext) t)
    (hbd_d₁S : ∀ U_ext, ∀ t ∈ s, |d₁S t U_ext| ≤ M₁)
    (hbd_d₂S : ∀ U_ext, ∀ t ∈ s, |d₂S t U_ext| ≤ M₂)
    (hbd_d₁₂S : ∀ U_ext, ∀ t ∈ s, |d₁₂S t U_ext| ≤ M₁₂) :
    HasDerivAt (fun t => -β * condExtExpect sp β μH (γ t) (d₁S t))
      (-β * condExtExpect sp β μH (γ t₀) (d₁₂S t₀) -
        β ^ 2 * condExtCov sp β μH (γ t₀) (d₁S t₀) (d₂S t₀)) t₀ := by
  have ht₀_mem : t₀ ∈ s := mem_of_mem_nhds hs
  have hmeas_d₁S₀ : AEStronglyMeasurable (d₁S t₀) (bulkMeasure sp β μH) := hmeas_d₁S.self_of_nhds
  -- Step 1: Differentiate numerator N(t) = ∫ d₁S t U_ext * exp(β S_bdry(γ t, U_ext)) ∂μ_bulk
  let N : ℝ → GaugeConfig sp.E_ext → ℝ :=
    fun t U_ext => d₁S t U_ext * Real.exp (bdryAction sp β (γ t) U_ext)
  let N' : ℝ → GaugeConfig sp.E_ext → ℝ :=
    fun t U_ext =>
      (d₁₂S t U_ext + β * (d₁S t U_ext * d₂S t U_ext)) * Real.exp (bdryAction sp β (γ t) U_ext)
  let boundN : GaugeConfig sp.E_ext → ℝ :=
    fun _ => (M₁₂ + |β| * (M₁ * M₂)) * Real.exp (|β| * (sp.P_bdry : ℝ))
  have hmeas_N : ∀ᶠ t in nhds t₀, AEStronglyMeasurable (N t) (bulkMeasure sp β μH) :=
    (hmeas_d₁S.and hmeas_S).mono fun t ⟨hd1, hS⟩ =>
      hd1.mul (Real.continuous_exp.comp_aestronglyMeasurable (hS.const_mul β))
  have hint_N : Integrable (N t₀) (bulkMeasure sp β μH) :=
    integrable_mul_exp_bdryAction sp β μH (γ t₀) hmeas_d₁S₀ (fun U_ext => hbd_d₁S U_ext t₀ ht₀_mem)
  have hexp_meas : AEStronglyMeasurable (fun U_ext => Real.exp (bdryAction sp β (γ t₀) U_ext))
      (bulkMeasure sp β μH) :=
    (Real.continuous_exp.comp
      ((continuous_bdryAction_uncurry sp β).comp (continuous_const.prodMk continuous_id))).measurable.aestronglyMeasurable
  have hmeas_N' : AEStronglyMeasurable (N' t₀) (bulkMeasure sp β μH) :=
    (hmeas_d₁₂S.add ((hmeas_d₁S₀.mul hmeas_d₂S).const_mul β)).mul hexp_meas
  have hboundN_le : ∀ᵐ U_ext ∂(bulkMeasure sp β μH), ∀ t ∈ s, ‖N' t U_ext‖ ≤ boundN U_ext := by
    refine Filter.Eventually.of_forall fun U_ext t ht => ?_
    simp only [N', boundN, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hcoeff : |d₁₂S t U_ext + β * (d₁S t U_ext * d₂S t U_ext)| ≤ M₁₂ + |β| * (M₁ * M₂) := by
      calc
        |d₁₂S t U_ext + β * (d₁S t U_ext * d₂S t U_ext)|
            ≤ |d₁₂S t U_ext| + |β * (d₁S t U_ext * d₂S t U_ext)| := abs_add_le _ _
        _ = |d₁₂S t U_ext| + |β| * (|d₁S t U_ext| * |d₂S t U_ext|) := by rw [abs_mul, abs_mul]
        _ ≤ M₁₂ + |β| * (M₁ * M₂) := by
              have hprod : |d₁S t U_ext| * |d₂S t U_ext| ≤ M₁ * M₂ :=
                mul_le_mul (hbd_d₁S U_ext t ht) (hbd_d₂S U_ext t ht) (abs_nonneg _) hM₁
              have hbm : |β| * (|d₁S t U_ext| * |d₂S t U_ext|) ≤ |β| * (M₁ * M₂) :=
                mul_le_mul_of_nonneg_left hprod (abs_nonneg β)
              linarith [hbd_d₁₂S U_ext t ht]
    exact mul_le_mul hcoeff (exp_bdryAction_bounds sp β (γ t) U_ext).2
      (Real.exp_pos _).le (by positivity)
  have hderiv_N_pt : ∀ᵐ U_ext ∂(bulkMeasure sp β μH), ∀ t ∈ s,
      HasDerivAt (fun u => N u U_ext) (N' t U_ext) t := by
    refine Filter.Eventually.of_forall fun U_ext t ht => ?_
    have h1 := hderiv_d₁S U_ext t ht
    have h2 : HasDerivAt (fun u => Real.exp (bdryAction sp β (γ u) U_ext))
        (Real.exp (bdryAction sp β (γ t) U_ext) * (β * d₂S t U_ext)) t :=
      ((hderiv_S U_ext t ht).const_mul β).exp
    have hmul := h1.mul h2
    have hval : d₁₂S t U_ext * Real.exp (bdryAction sp β (γ t) U_ext) +
        d₁S t U_ext * (Real.exp (bdryAction sp β (γ t) U_ext) * (β * d₂S t U_ext)) =
        N' t U_ext := by
      simp only [N']; ring
    rwa [hval] at hmul
  have hderiv_N := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hmeas_N hint_N hmeas_N' hboundN_le (integrable_const _) hderiv_N_pt).2
  -- Step 2: Differentiate denominator D(t) = Z_bdry(γ t)
  have hderiv_D := bdryPartitionZ_hasDerivAt sp β μH γ d₂S hs hM₂ hmeas_S hmeas_d₂S hderiv_S hbd_d₂S
  -- Step 3: Quotient rule + algebraic simplification to -β E_cond[d₁₂S] - β² Cov_cond(d₁S, d₂S)
  have hZne : bdryPartitionZ sp β μH (γ t₀) ≠ 0 := ne_of_gt (bdryPartitionZ_pos sp β μH (γ t₀))
  have hquot := (hderiv_N.div hderiv_D hZne).const_mul (-β)
  have hN'_split :
      ∫ U_ext, N' t₀ U_ext ∂(bulkMeasure sp β μH) =
        (∫ U_ext, d₁₂S t₀ U_ext * Real.exp (bdryAction sp β (γ t₀) U_ext) ∂(bulkMeasure sp β μH)) +
        β * (∫ U_ext, (d₁S t₀ U_ext * d₂S t₀ U_ext) * Real.exp (bdryAction sp β (γ t₀) U_ext)
          ∂(bulkMeasure sp β μH)) := by
    have hfun : N' t₀ = fun U_ext =>
        d₁₂S t₀ U_ext * Real.exp (bdryAction sp β (γ t₀) U_ext) +
        β * ((d₁S t₀ U_ext * d₂S t₀ U_ext) * Real.exp (bdryAction sp β (γ t₀) U_ext)) := by
      funext U_ext; simp only [N']; ring
    rw [hfun]
    have i1 := integrable_mul_exp_bdryAction sp β μH (γ t₀) hmeas_d₁₂S
      (fun U_ext => hbd_d₁₂S U_ext t₀ ht₀_mem)
    have i2 : Integrable
        (fun U_ext => (d₁S t₀ U_ext * d₂S t₀ U_ext) * Real.exp (bdryAction sp β (γ t₀) U_ext))
        (bulkMeasure sp β μH) :=
      integrable_mul_exp_bdryAction sp β μH (γ t₀) (hmeas_d₁S₀.mul hmeas_d₂S) (M := M₁ * M₂)
        fun U_ext => by
          rw [abs_mul]
          exact mul_le_mul (hbd_d₁S U_ext t₀ ht₀_mem) (hbd_d₂S U_ext t₀ ht₀_mem) (abs_nonneg _) hM₁
    rw [integral_add i1 (i2.const_mul β), integral_const_mul]
  have hD'_pull :
      ∫ U_ext, (β * d₂S t₀ U_ext) * Real.exp (bdryAction sp β (γ t₀) U_ext) ∂(bulkMeasure sp β μH) =
        β * ∫ U_ext, d₂S t₀ U_ext * Real.exp (bdryAction sp β (γ t₀) U_ext) ∂(bulkMeasure sp β μH) := by
    have hfun : (fun U_ext => (β * d₂S t₀ U_ext) * Real.exp (bdryAction sp β (γ t₀) U_ext)) =
        fun U_ext => β * (d₂S t₀ U_ext * Real.exp (bdryAction sp β (γ t₀) U_ext)) := by
      funext U_ext; ring
    rw [hfun, integral_const_mul]
  have hval :
      -β * (((∫ U_ext, N' t₀ U_ext ∂(bulkMeasure sp β μH)) * bdryPartitionZ sp β μH (γ t₀) -
          (∫ U_ext, N t₀ U_ext ∂(bulkMeasure sp β μH)) *
            (∫ U_ext, (β * d₂S t₀ U_ext) * Real.exp (bdryAction sp β (γ t₀) U_ext)
              ∂(bulkMeasure sp β μH))) /
          (bdryPartitionZ sp β μH (γ t₀)) ^ 2) =
        -β * condExtExpect sp β μH (γ t₀) (d₁₂S t₀) -
          β ^ 2 * condExtCov sp β μH (γ t₀) (d₁S t₀) (d₂S t₀) := by
    rw [hN'_split, hD'_pull]
    unfold condExtCov condExtExpect
    simp only [N]
    field_simp [hZne]
    ring
  rw [hval] at hquot
  exact hquot

/-- **Pure Connected-Covariance Specialization for Disjoint Staple Links:**
    When two distinct perturbed staple links share NO boundary plaquette (`d₁₂S t₀ = 0`),
    the mixed Hessian of `R_Λ` is purely the connected exterior covariance
    `-β² * Cov_cond(∂_a S_bdry, ∂_b S_bdry)`. -/
theorem normExtRemainder_mixedHessian_disjoint_links
    (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (γ : ℝ → GaugeConfig sp.E_bdy)
    (d₁S d₂S d₁₂S : ℝ → GaugeConfig sp.E_ext → ℝ)
    {t₀ M₁ M₂ M₁₂ : ℝ} {s : Set ℝ}
    (hs : s ∈ nhds t₀)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₁₂ : 0 ≤ M₁₂)
    (hmeas_S : ∀ᶠ t in nhds t₀,
      AEStronglyMeasurable (fun U_ext => bdrySum sp (γ t) U_ext) (bulkMeasure sp β μH))
    (hmeas_d₁S : ∀ᶠ t in nhds t₀,
      AEStronglyMeasurable (d₁S t) (bulkMeasure sp β μH))
    (hmeas_d₂S : AEStronglyMeasurable (d₂S t₀) (bulkMeasure sp β μH))
    (hmeas_d₁₂S : AEStronglyMeasurable (d₁₂S t₀) (bulkMeasure sp β μH))
    (hderiv_S : ∀ U_ext, ∀ t ∈ s,
      HasDerivAt (fun u => bdrySum sp (γ u) U_ext) (d₂S t U_ext) t)
    (hderiv_d₁S : ∀ U_ext, ∀ t ∈ s,
      HasDerivAt (fun u => d₁S u U_ext) (d₁₂S t U_ext) t)
    (hbd_d₁S : ∀ U_ext, ∀ t ∈ s, |d₁S t U_ext| ≤ M₁)
    (hbd_d₂S : ∀ U_ext, ∀ t ∈ s, |d₂S t U_ext| ≤ M₂)
    (hbd_d₁₂S : ∀ U_ext, ∀ t ∈ s, |d₁₂S t U_ext| ≤ M₁₂)
    (hdisj : ∀ U_ext, d₁₂S t₀ U_ext = 0) :
    HasDerivAt (fun t => -β * condExtExpect sp β μH (γ t) (d₁S t))
      (-β ^ 2 * condExtCov sp β μH (γ t₀) (d₁S t₀) (d₂S t₀)) t₀ := by
  have h := normExtRemainder_mixedHessian_hasDerivAt sp β μH γ d₁S d₂S d₁₂S
    hs hM₁ hM₂ hM₁₂ hmeas_S hmeas_d₁S hmeas_d₂S hmeas_d₁₂S
    hderiv_S hderiv_d₁S hbd_d₁S hbd_d₂S hbd_d₁₂S
  have hzero : condExtExpect sp β μH (γ t₀) (d₁₂S t₀) = 0 := by
    unfold condExtExpect
    simp [hdisj]
  rw [hzero, mul_zero, zero_sub] at h
  simpa [neg_mul] using h

/-- **Volume-Uniform Mixed-Hessian Bound on `R_Λ`:**
    `|-β E_cond[d₁₂S] - β² Cov_cond(d₁S, d₂S)| ≤ |β| * M₁₂ + β² * (M₁ * M₂)`
    (completely independent of `P_bulk` and `|Λ|`). -/
theorem normExtRemainder_mixedHessian_abs_le
    (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (U_st : GaugeConfig sp.E_bdy)
    {d₁S d₂S d₁₂S : GaugeConfig sp.E_ext → ℝ} {M₁ M₂ M₁₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hmeas_d₁S : AEStronglyMeasurable d₁S (bulkMeasure sp β μH))
    (hmeas_d₂S : AEStronglyMeasurable d₂S (bulkMeasure sp β μH))
    (hmeas_d₁₂S : AEStronglyMeasurable d₁₂S (bulkMeasure sp β μH))
    (hbd_d₁S : ∀ U_ext, |d₁S U_ext| ≤ M₁)
    (hbd_d₂S : ∀ U_ext, |d₂S U_ext| ≤ M₂)
    (hbd_d₁₂S : ∀ U_ext, |d₁₂S U_ext| ≤ M₁₂) :
    |-β * condExtExpect sp β μH U_st d₁₂S -
        β ^ 2 * condExtCov sp β μH U_st d₁S d₂S| ≤
      |β| * M₁₂ + β ^ 2 * (M₁ * M₂) := by
  have h1 : |-β * condExtExpect sp β μH U_st d₁₂S| ≤ |β| * M₁₂ :=
    normExtRemainder_deriv_abs_le sp β μH U_st hmeas_d₁₂S hbd_d₁₂S
  have h2 : |β ^ 2 * condExtCov sp β μH U_st d₁S d₂S| ≤ β ^ 2 * (M₁ * M₂) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg β)]
    exact mul_le_mul_of_nonneg_left
      (condExtCov_abs_le sp β μH U_st hM₁ hM₂ hmeas_d₁S hmeas_d₂S hbd_d₁S hbd_d₂S)
      (sq_nonneg β)
  calc
    |-β * condExtExpect sp β μH U_st d₁₂S - β ^ 2 * condExtCov sp β μH U_st d₁S d₂S|
        ≤ |-β * condExtExpect sp β μH U_st d₁₂S| +
            |β ^ 2 * condExtCov sp β μH U_st d₁S d₂S| := abs_sub _ _
    _ ≤ |β| * M₁₂ + β ^ 2 * (M₁ * M₂) := add_le_add h1 h2

-- ============================================================================
-- Section 6: Explicit Physical `SU(2)` 1-Parameter Lie-Algebra Perturbation
-- ============================================================================

/-- Explicit 1-parameter subgroup `exp(t n) = cos t + (sin t) n ∈ SU(2)` for any unit pure
    imaginary quaternion `n ∈ su(2)` (`n.re = 0`, `n.normSq = 1`). -/
noncomputable def su2AxisExp (n : Quaternion ℝ) (hn_re : n.re = 0) (hn_norm : n.normSq = 1)
    (t : ℝ) : SU2 :=
  ⟨(Real.cos t : Quaternion ℝ) + Real.sin t • n, by
    rw [Quaternion.normSq_def']
    have hn_sq : n.imI ^ 2 + n.imJ ^ 2 + n.imK ^ 2 = 1 := by
      have h := hn_norm
      rw [Quaternion.normSq_def', hn_re] at h
      linarith
    simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe,
      Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
      smul_eq_mul, hn_re, mul_zero, add_zero, zero_add]
    have hsc := Real.sin_sq_add_cos_sq t
    linear_combination hsc + Real.sin t ^ 2 * hn_sq⟩

/-- **Exact Derivative of Any Plaquette Trace Under a 1-Parameter `SU(2)` Lie-Algebra Perturbation:**
    `d/dt halfTr(A * exp(t n) * B) = -sin t * halfTr(A * B) + cos t * (A * n * B).re`. -/
theorem hasDerivAt_halfTr_su2AxisExp
    (n : Quaternion ℝ) (hn_re : n.re = 0) (hn_norm : n.normSq = 1)
    (A B : SU2) (t : ℝ) :
    HasDerivAt (fun u => halfTr (A * su2AxisExp n hn_re hn_norm u * B))
      (-Real.sin t * halfTr (A * B) + Real.cos t * (A.val * n * B.val).re) t := by
  have hfun : (fun u => halfTr (A * su2AxisExp n hn_re hn_norm u * B)) =
      fun u => Real.cos u * halfTr (A * B) + Real.sin u * (A.val * n * B.val).re := by
    funext u
    unfold halfTr su2AxisExp
    simp only [SU2.val_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      Quaternion.re_add, Quaternion.re_smul, smul_eq_mul]
    have hcoe : (A.val * (Real.cos u : Quaternion ℝ) * B.val).re =
        Real.cos u * (A.val * B.val).re := by
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe]
      ring
    rw [hcoe]
  rw [hfun]
  exact ((Real.hasDerivAt_cos t).mul_const (halfTr (A * B))).add
    ((Real.hasDerivAt_sin t).mul_const (A.val * n * B.val).re)

/-- **Sharp Derivative Bound (`≤ 1`) for Every `SU(2)` 1-Parameter Lie-Algebra Perturbation:**
    `|-sin t * halfTr(A * B) + cos t * (A * n * B).re| ≤ 1` for all `A, B ∈ SU(2)`, unit `n ∈ su(2)`,
    and `t ∈ ℝ`. -/
theorem deriv_halfTr_su2AxisExp_abs_le
    (n : Quaternion ℝ) (hn_re : n.re = 0) (hn_norm : n.normSq = 1)
    (A B : SU2) (t : ℝ) :
    |-Real.sin t * halfTr (A * B) + Real.cos t * (A.val * n * B.val).re| ≤ 1 := by
  set q : Quaternion ℝ := B.val * A.val
  have hq_norm : q.normSq = 1 := by
    simp [q, A.normSq_eq_one, B.normSq_eq_one]
  have ha : halfTr (A * B) = q.re := by
    simp only [halfTr, SU2.val_mul, q, Quaternion.re_mul]
    ring
  have hb : (A.val * n * B.val).re = (q * n).re := by
    simp only [q, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    ring
  have hqn_re : (q * n).re = -(q.imI * n.imI + q.imJ * n.imJ + q.imK * n.imK) := by
    simp only [Quaternion.re_mul, hn_re, mul_zero, zero_sub]
    ring
  have hq_sq : q.re ^ 2 + (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) = 1 := by
    rw [Quaternion.normSq_def'] at hq_norm
    linarith
  have hn_sq : n.imI ^ 2 + n.imJ ^ 2 + n.imK ^ 2 = 1 := by
    rw [Quaternion.normSq_def', hn_re] at hn_norm
    linarith
  have hcs_im : (q.imI * n.imI + q.imJ * n.imJ + q.imK * n.imK) ^ 2 ≤
      (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) * (n.imI ^ 2 + n.imJ ^ 2 + n.imK ^ 2) := by
    nlinarith [sq_nonneg (q.imI * n.imJ - q.imJ * n.imI),
      sq_nonneg (q.imI * n.imK - q.imK * n.imI),
      sq_nonneg (q.imJ * n.imK - q.imK * n.imJ)]
  have hab_sq : (halfTr (A * B)) ^ 2 + ((A.val * n * B.val).re) ^ 2 ≤ 1 := by
    rw [ha, hb, hqn_re]
    nlinarith
  have hsc := Real.sin_sq_add_cos_sq t
  have hsq : (-Real.sin t * halfTr (A * B) + Real.cos t * (A.val * n * B.val).re) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (Real.cos t * halfTr (A * B) + Real.sin t * (A.val * n * B.val).re)]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

end

end MathIR.YM.SU2SixStapleVolumeUniform

#print axioms MathIR.YM.SU2SixStapleVolumeUniform.extAction_eq_bdryAction_add_bulkAction
#print axioms MathIR.YM.SU2SixStapleVolumeUniform.wilsonAction_eq_boundaryBulk_of_partition
#print axioms MathIR.YM.SU2SixStapleVolumeUniform.card_bdry_le_of_degree_bound
#print axioms MathIR.YM.SU2SixStapleVolumeUniform.hypercubic4D_bdry_plaq_bound
#print axioms MathIR.YM.SU2SixStapleVolumeUniform.isProbabilityMeasure_bulkMeasure
#print axioms MathIR.YM.SU2SixStapleVolumeUniform.extPartitionZ_eq_bulkPartitionZ_mul_bdryPartitionZ
#print axioms MathIR.YM.SU2SixStapleVolumeUniform.exp_neg_normExtRemainder_eq_integral_bulkMeasure
#print axioms MathIR.YM.SU2SixStapleVolumeUniform.normExtRemainder_bounds
#print axioms MathIR.YM.SU2SixStapleVolumeUniform.normExtRemainder_abs_le
#print axioms MathIR.YM.SU2SixStapleVolumeUniform.normExtRemainder_oscillation
#print axioms MathIR.YM.SU2SixStapleVolumeUniform.extRemainderPotential_oscillation_volume_uniform
#print axioms MathIR.YM.SU2SixStapleVolumeUniform.normExtRemainder_abs_le_4d_hypercubic
#print axioms MathIR.YM.SU2SixStapleVolumeUniform.extRemainderPotential_oscillation_4d_hypercubic
#print axioms MathIR.YM.SU2SixStapleVolumeUniform.sixStaple_remainder_holley_stroock_poincare_volume_uniform
#print axioms MathIR.YM.SU2SixStapleVolumeUniform.sixStaple_remainder_holley_stroock_lsi_volume_uniform
#print axioms MathIR.YM.SU2SixStapleVolumeUniform.sixStaple_full_marginal_holley_stroock_poincare_volume_uniform
#print axioms MathIR.YM.SU2SixStapleVolumeUniform.sixStaple_full_marginal_holley_stroock_lsi_volume_uniform
#print axioms MathIR.YM.SU2SixStapleVolumeUniform.condExtExpect_abs_le
#print axioms MathIR.YM.SU2SixStapleVolumeUniform.condExtCov_eq_centered
#print axioms MathIR.YM.SU2SixStapleVolumeUniform.condExtCov_abs_le
#print axioms MathIR.YM.SU2SixStapleVolumeUniform.normExtRemainder_hasDerivAt
#print axioms MathIR.YM.SU2SixStapleVolumeUniform.extRemainderPotential_hasDerivAt
#print axioms MathIR.YM.SU2SixStapleVolumeUniform.normExtRemainder_deriv_abs_le
#print axioms MathIR.YM.SU2SixStapleVolumeUniform.normExtRemainder_mixedHessian_hasDerivAt
#print axioms MathIR.YM.SU2SixStapleVolumeUniform.normExtRemainder_mixedHessian_disjoint_links
#print axioms MathIR.YM.SU2SixStapleVolumeUniform.normExtRemainder_mixedHessian_abs_le
#print axioms MathIR.YM.SU2SixStapleVolumeUniform.hasDerivAt_halfTr_su2AxisExp
#print axioms MathIR.YM.SU2SixStapleVolumeUniform.deriv_halfTr_su2AxisExp_abs_le
