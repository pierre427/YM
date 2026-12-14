/-
  MathIR/YM/BalabanMultiscaleSmallLargeFieldPartition.lean
  --------------------------------------------------------
  Exact Nonperturbative Balaban Small-Field / Large-Field Unity Partition,
  Large-Field Peierls Exponential Suppression Directly on the Physical
  Finite-Volume `SU(2)` Wilson Measure `wilsonMeasure (prodHaar L) β P`,
  Binomial / Geometric Large-Field Tail Bounds, and Derived Stretched-Exponential (`exp(-√β_k)`)
  Multiscale Large-Field Error Summability Across Arbitrarily Many RG Scales
  Under Asymptotic Freedom (`leanprover/lean4:v4.32.0`, Mathlib-backed,
  zero `sorry`, zero warnings, standard axioms only).

  Constructive Yang–Mills Wave (Categories C & D, Priority D — Multiscale RG):
  Builds directly on the actual compact-group product Haar Wilson measure
  constructed in `MathIR.YM.SU2WilsonMeasureAndGaugeBridge` and
  `MathIR.YM.SU2ProductHaarWilsonMeasure` — with zero synthetic-model
  substitutions (`Q8`, independent staples, or rational moment functionals):

  1. **Exact Gauge-Invariant Small-Field / Large-Field Unity Partition on `L → SU2`:**
     - For any plaquette `p` and threshold `ε : ℝ`, defines the gauge-invariant
       small-field indicator `smallFieldInd ε p U` (`1` if `1 - halfTr(U_p) ≤ ε²`,
       else `0`), large-field indicator `largeFieldInd ε p U := 1 - smallFieldInd ε p U`,
       and large-field region indicator
       `regionInd ε P Λ_L U := (∏ p ∈ Λ_L, largeFieldInd ε p U) * (∏ p ∈ P \ Λ_L, smallFieldInd ε p U)`.
     - Proves exact local gauge invariance (`smallFieldInd_gaugeTransform`,
       `largeFieldInd_gaugeTransform`, `regionInd_gaugeTransform`), measurability,
       `[0, 1]`-valuedness, and pairwise orthogonality (`regionInd_mul_eq_zero_of_ne`).
     - Proves the exact Balaban unity partition identity (`balaban_unity_partition`):
       `∀ U, ∑ Λ_L ∈ P.powerset, regionInd ε P Λ_L U = 1`, and lifts it to the exact
       physical Wilson expectation decomposition (`wilsonExpect_balaban_partition`):
       `wilsonExpect (prodHaar L) β P F = ∑ Λ_L ∈ P.powerset, wilsonExpect (prodHaar L) β P (fun U => regionInd ε P Λ_L U * F U)`.
  2. **Exact Nonperturbative Large-Field Peierls Exponential Suppression Directly
     on `wilsonMeasure (prodHaar L) β P`:**
     - Proves the exact pointwise action deficit (`wilsonAction_le_of_regionInd_ne_zero`):
       whenever `Λ_L ⊆ P` and `regionInd ε P Λ_L U ≠ 0`,
       `wilsonAction P U ≤ (P.card : ℝ) - ε ^ 2 * (Λ_L.card : ℝ)`.
     - Proves the exact nonperturbative Boltzmann large-field Peierls bound
       (`wilsonExpect_regionInd_peierls_bound`): for `β ≥ 0` and `Λ_L ⊆ P`,
       `wilsonExpect (prodHaar L) β P (regionInd ε P Λ_L) ≤ (Real.exp (β * P.card) / wilsonZ (prodHaar L) β P) * Real.exp (-β * ε ^ 2 * Λ_L.card)`.
     - Proves the exact small-field ball lower bound on the physical partition function
       (`wilsonZ_ge_of_smallFieldBall`): for any measurable `S_ball` with
       `∀ U ∈ S_ball, (P.card : ℝ) - δ ^ 2 * P.card ≤ wilsonAction P U`,
       `(prodHaar L S_ball).toReal * Real.exp (β * (1 - δ ^ 2) * P.card) ≤ wilsonZ (prodHaar L) β P`,
       yielding the sharp nonperturbative Peierls suppression
       (`wilsonExpect_regionInd_peierls_sharp`):
       `wilsonExpect (prodHaar L) β P (regionInd ε P Λ_L) ≤ ((prodHaar L S_ball).toReal)⁻¹ * Real.exp (β * δ ^ 2 * P.card - β * ε ^ 2 * Λ_L.card)`.
     - Proves the single-plaquette specialization (`wilsonExpect_single_large_plaq_peierls_sharp`),
       the `wilsonZ`-free ratio comparing `Λ_L` against a defect-free reference event
       (`wilsonExpect_regionInd_div_ref_le`), and the exact sum over all large-field sets
       of cardinality `≥ m` bounded by both the geometric tail
       (`wilsonExpect_largeField_tail_geometric_bound`, for `exp(-β ε²) < 1 / 2`) and
       the exponential-tilting Chernoff bound (`wilsonExpect_largeField_tail_chernoff_bound`).
  3. **Derived Stretched-Exponential (`exp(-√β_k)`) Multiscale Large-Field Summability Across Arbitrarily
     Many RG Scales `K`:**
     - Defines Balaban's scale-dependent threshold `balabanThreshold β := (Real.sqrt (Real.sqrt β))⁻¹`
       (corresponding to `β ^ (-1/4)`), proving `β * (balabanThreshold β) ^ 2 = Real.sqrt β`
       for all `β > 0`.
     - Proves (without assuming summability; this is real analysis on a hypothesised
       coupling sequence, not tied to any blocked measure) that along any asymptotically
       free coupling sequence `β_k ≥ β_0 + c * k` (`β_0 ≥ 1`, `c > 0`),
       `Summable (fun k => Real.exp (-Real.sqrt (β_0 + c * k)))` and
       `Summable (fun k => Real.exp (-(β k * (balabanThreshold (β k)) ^ 2)))`,
       together with the explicit scale-uniform closed-form partial-sum and `tsum` ceiling
       `48 / (min β_0 c) ^ 2` independent of the number of RG scales `K`, as well as the
       UV-to-IR reversed finite-scale version (`β_k ≥ β_min + c * (K - 1 - k)`).

  `what_it_does_not_establish`:
  - Does not construct the block-spin RG blocking map `B_k`, the gauge-fixed axial/Landau
    background field minimizer on the small-field region, or the polymer/cluster expansion
    controlling the effective action remainder `R_k` across scales.
  - Does not compute an explicit quantitative lower bound on the Haar volume
    `(prodHaar L S_ball).toReal` as a function of `δ` and `|L|` (needed to beat the
    `exp(β δ² |P|)` prefactor by Gaussian saddle-point / Balaban covariance determinants
    rather than a crude ball volume).
  - Does not establish reflection positivity, uniform-in-volume exponential clustering,
    a positive lattice mass gap, or the continuum limit of 4D `SU(2)` Yang–Mills
    (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import MathIR.YM.SU2WilsonMeasureAndGaugeBridge
import MathIR.YM.SU2ProductHaarWilsonMeasure

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal
open MeasureTheory
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar

namespace MathIR.YM.BalabanMultiscaleSmallLargeFieldPartition

-- ============================================================================
-- Section 1: Exact Gauge-Invariant Small-Field / Large-Field Unity Partition
-- ============================================================================

section UnityPartition

variable {V L : Type*} {src dst : L → V}

/-- Gauge-invariant small-field indicator on plaquette `p` with threshold `ε`:
    equals `1` if `1 - (1/2) Re Tr(U_p) ≤ ε²`, and `0` otherwise. -/
noncomputable def smallFieldInd (ε : ℝ) (p : Plaq src dst) (U : L → SU2) : ℝ :=
  if 1 - SU2.halfTr (plaqHolonomy U p) ≤ ε ^ 2 then 1 else 0

/-- Gauge-invariant large-field indicator on plaquette `p`:
    `largeFieldInd ε p U = 1 - smallFieldInd ε p U`. -/
noncomputable def largeFieldInd (ε : ℝ) (p : Plaq src dst) (U : L → SU2) : ℝ :=
  1 - smallFieldInd ε p U

/-- Gauge-invariant region indicator selecting configurations whose exact set of
    large-field plaquettes inside `P` is `Λ_L`:
    `regionInd ε P Λ_L U = (∏ p ∈ Λ_L, largeFieldInd ε p U) * (∏ p ∈ P \ Λ_L, smallFieldInd ε p U)`. -/
noncomputable def regionInd [DecidableEq (Plaq src dst)]
    (ε : ℝ) (P Λ_L : Finset (Plaq src dst)) (U : L → SU2) : ℝ :=
  (∏ p ∈ Λ_L, largeFieldInd ε p U) * (∏ p ∈ P \ Λ_L, smallFieldInd ε p U)

lemma smallFieldInd_add_largeFieldInd (ε : ℝ) (p : Plaq src dst) (U : L → SU2) :
    smallFieldInd ε p U + largeFieldInd ε p U = 1 := by
  unfold largeFieldInd
  ring

lemma largeFieldInd_add_smallFieldInd (ε : ℝ) (p : Plaq src dst) (U : L → SU2) :
    largeFieldInd ε p U + smallFieldInd ε p U = 1 := by
  unfold largeFieldInd
  ring

lemma smallFieldInd_nonneg (ε : ℝ) (p : Plaq src dst) (U : L → SU2) :
    0 ≤ smallFieldInd ε p U := by
  unfold smallFieldInd
  split_ifs <;> norm_num

lemma smallFieldInd_le_one (ε : ℝ) (p : Plaq src dst) (U : L → SU2) :
    smallFieldInd ε p U ≤ 1 := by
  unfold smallFieldInd
  split_ifs <;> norm_num

lemma largeFieldInd_nonneg (ε : ℝ) (p : Plaq src dst) (U : L → SU2) :
    0 ≤ largeFieldInd ε p U := by
  unfold largeFieldInd
  linarith [smallFieldInd_le_one ε p U]

lemma largeFieldInd_le_one (ε : ℝ) (p : Plaq src dst) (U : L → SU2) :
    largeFieldInd ε p U ≤ 1 := by
  unfold largeFieldInd
  linarith [smallFieldInd_nonneg ε p U]

lemma largeFieldInd_mul_smallFieldInd (ε : ℝ) (p : Plaq src dst) (U : L → SU2) :
    largeFieldInd ε p U * smallFieldInd ε p U = 0 := by
  unfold largeFieldInd smallFieldInd
  split_ifs <;> norm_num

lemma regionInd_nonneg [DecidableEq (Plaq src dst)]
    (ε : ℝ) (P Λ_L : Finset (Plaq src dst)) (U : L → SU2) :
    0 ≤ regionInd ε P Λ_L U := by
  unfold regionInd
  exact mul_nonneg
    (Finset.prod_nonneg fun p _ => largeFieldInd_nonneg ε p U)
    (Finset.prod_nonneg fun p _ => smallFieldInd_nonneg ε p U)

lemma regionInd_le_one [DecidableEq (Plaq src dst)]
    (ε : ℝ) (P Λ_L : Finset (Plaq src dst)) (U : L → SU2) :
    regionInd ε P Λ_L U ≤ 1 := by
  unfold regionInd
  have h1 : ∏ p ∈ Λ_L, largeFieldInd ε p U ≤ 1 :=
    Finset.prod_le_one (fun p _ => largeFieldInd_nonneg ε p U) (fun p _ => largeFieldInd_le_one ε p U)
  have h2 : ∏ p ∈ P \ Λ_L, smallFieldInd ε p U ≤ 1 :=
    Finset.prod_le_one (fun p _ => smallFieldInd_nonneg ε p U) (fun p _ => smallFieldInd_le_one ε p U)
  have h2_nonneg : 0 ≤ ∏ p ∈ P \ Λ_L, smallFieldInd ε p U :=
    Finset.prod_nonneg fun p _ => smallFieldInd_nonneg ε p U
  calc
    (∏ p ∈ Λ_L, largeFieldInd ε p U) * (∏ p ∈ P \ Λ_L, smallFieldInd ε p U)
      ≤ 1 * (∏ p ∈ P \ Λ_L, smallFieldInd ε p U) := mul_le_mul_of_nonneg_right h1 h2_nonneg
    _ = ∏ p ∈ P \ Λ_L, smallFieldInd ε p U := one_mul _
    _ ≤ 1 := h2

/-- **Exact Local Gauge Invariance of `smallFieldInd`:**
    `smallFieldInd ε p (gaugeTransform src dst g U) = smallFieldInd ε p U`. -/
theorem smallFieldInd_gaugeTransform (g : V → SU2) (ε : ℝ) (p : Plaq src dst) (U : L → SU2) :
    smallFieldInd ε p (gaugeTransform src dst g U) = smallFieldInd ε p U := by
  unfold smallFieldInd
  rw [halfTr_plaqHolonomy_gaugeTransform]

/-- **Exact Local Gauge Invariance of `largeFieldInd`:**
    `largeFieldInd ε p (gaugeTransform src dst g U) = largeFieldInd ε p U`. -/
theorem largeFieldInd_gaugeTransform (g : V → SU2) (ε : ℝ) (p : Plaq src dst) (U : L → SU2) :
    largeFieldInd ε p (gaugeTransform src dst g U) = largeFieldInd ε p U := by
  unfold largeFieldInd
  rw [smallFieldInd_gaugeTransform]

/-- **Exact Local Gauge Invariance of `regionInd`:**
    `regionInd ε P Λ_L (gaugeTransform src dst g U) = regionInd ε P Λ_L U`. -/
theorem regionInd_gaugeTransform [DecidableEq (Plaq src dst)]
    (g : V → SU2) (ε : ℝ) (P Λ_L : Finset (Plaq src dst)) (U : L → SU2) :
    regionInd ε P Λ_L (gaugeTransform src dst g U) = regionInd ε P Λ_L U := by
  unfold regionInd
  congr 1
  · exact Finset.prod_congr rfl fun p _ => largeFieldInd_gaugeTransform g ε p U
  · exact Finset.prod_congr rfl fun p _ => smallFieldInd_gaugeTransform g ε p U

/-- Measurability of `smallFieldInd ε p`. -/
lemma measurable_smallFieldInd (ε : ℝ) (p : Plaq src dst) :
    Measurable (smallFieldInd ε p : (L → SU2) → ℝ) := by
  unfold smallFieldInd
  have hmeas_fun : Measurable (fun U : L → SU2 => 1 - SU2.halfTr (plaqHolonomy U p)) :=
    measurable_const.sub (SU2.measurable_halfTr.comp (measurable_plaqHolonomy p))
  have hmeas_set : MeasurableSet {U : L → SU2 | 1 - SU2.halfTr (plaqHolonomy U p) ≤ ε ^ 2} :=
    measurableSet_le hmeas_fun measurable_const
  exact Measurable.ite hmeas_set measurable_const measurable_const

/-- Measurability of `largeFieldInd ε p`. -/
lemma measurable_largeFieldInd (ε : ℝ) (p : Plaq src dst) :
    Measurable (largeFieldInd ε p : (L → SU2) → ℝ) :=
  measurable_const.sub (measurable_smallFieldInd ε p)

/-- Measurability of `regionInd ε P Λ_L`. -/
lemma measurable_regionInd [DecidableEq (Plaq src dst)]
    (ε : ℝ) (P Λ_L : Finset (Plaq src dst)) :
    Measurable (regionInd ε P Λ_L : (L → SU2) → ℝ) := by
  unfold regionInd
  exact (Finset.measurable_prod Λ_L fun p _ => measurable_largeFieldInd ε p).mul
    (Finset.measurable_prod (P \ Λ_L) fun p _ => measurable_smallFieldInd ε p)

/-- **Exact Balaban Unity Partition Identity:**
    `∑ Λ_L ∈ P.powerset, regionInd ε P Λ_L U = 1` for every gauge field `U : L → SU2`. -/
theorem balaban_unity_partition [DecidableEq (Plaq src dst)]
    (ε : ℝ) (P : Finset (Plaq src dst)) (U : L → SU2) :
    ∑ Λ_L ∈ P.powerset, regionInd ε P Λ_L U = 1 := by
  have hprod :
      ∏ p ∈ P, (largeFieldInd ε p U + smallFieldInd ε p U) =
        ∑ Λ_L ∈ P.powerset,
          (∏ p ∈ Λ_L, largeFieldInd ε p U) * (∏ p ∈ P \ Λ_L, smallFieldInd ε p U) :=
    Finset.prod_add (fun p => largeFieldInd ε p U) (fun p => smallFieldInd ε p U) P
  have hone : ∏ p ∈ P, (largeFieldInd ε p U + smallFieldInd ε p U) = 1 := by
    refine Finset.prod_eq_one fun p _ => largeFieldInd_add_smallFieldInd ε p U
  simpa [regionInd, hone] using hprod.symm

/-- Pairwise orthogonality of Balaban regions on `P.powerset`:
    distinct subsets `Λ₁ ≠ Λ₂` in `P.powerset` have disjoint supports. -/
theorem regionInd_mul_eq_zero_of_ne [DecidableEq (Plaq src dst)]
    (ε : ℝ) (P Λ₁ Λ₂ : Finset (Plaq src dst))
    (h1 : Λ₁ ∈ P.powerset) (h2 : Λ₂ ∈ P.powerset) (hne : Λ₁ ≠ Λ₂) (U : L → SU2) :
    regionInd ε P Λ₁ U * regionInd ε P Λ₂ U = 0 := by
  have hsub1 : Λ₁ ⊆ P := Finset.mem_powerset.mp h1
  have hsub2 : Λ₂ ⊆ P := Finset.mem_powerset.mp h2
  have hex : (∃ p ∈ Λ₁, p ∉ Λ₂) ∨ (∃ p ∈ Λ₂, p ∉ Λ₁) := by
    by_contra hall
    push Not at hall
    exact hne (Finset.Subset.antisymm hall.1 hall.2)
  rcases hex with ⟨p, hp1, hp2⟩ | ⟨p, hp2, hp1⟩
  · have hp_sdiff : p ∈ P \ Λ₂ := Finset.mem_sdiff.mpr ⟨hsub1 hp1, hp2⟩
    by_cases hcond : 1 - SU2.halfTr (plaqHolonomy U p) ≤ ε ^ 2
    · have hl : largeFieldInd ε p U = 0 := by unfold largeFieldInd smallFieldInd; simp [hcond]
      have hzero : ∏ q ∈ Λ₁, largeFieldInd ε q U = 0 := Finset.prod_eq_zero hp1 hl
      simp [regionInd, hzero]
    · have hs : smallFieldInd ε p U = 0 := by unfold smallFieldInd; simp [hcond]
      have hzero : ∏ q ∈ P \ Λ₂, smallFieldInd ε q U = 0 := Finset.prod_eq_zero hp_sdiff hs
      simp [regionInd, hzero]
  · have hp_sdiff : p ∈ P \ Λ₁ := Finset.mem_sdiff.mpr ⟨hsub2 hp2, hp1⟩
    by_cases hcond : 1 - SU2.halfTr (plaqHolonomy U p) ≤ ε ^ 2
    · have hl : largeFieldInd ε p U = 0 := by unfold largeFieldInd smallFieldInd; simp [hcond]
      have hzero : ∏ q ∈ Λ₂, largeFieldInd ε q U = 0 := Finset.prod_eq_zero hp2 hl
      simp [regionInd, hzero]
    · have hs : smallFieldInd ε p U = 0 := by unfold smallFieldInd; simp [hcond]
      have hzero : ∏ q ∈ P \ Λ₁, smallFieldInd ε q U = 0 := Finset.prod_eq_zero hp_sdiff hs
      simp [regionInd, hzero]

/-- Integrability of `regionInd ε P Λ_L * (F * wilsonWeight)` given integrability of `F * wilsonWeight`. -/
lemma integrable_regionInd_mul_wilsonWeight [Fintype L] [DecidableEq (Plaq src dst)]
    (β ε : ℝ) (P Λ_L : Finset (Plaq src dst)) (F : (L → SU2) → ℝ)
    (hF : Integrable (fun U => F U * wilsonWeight β P U) (prodHaar L)) :
    Integrable (fun U => (regionInd ε P Λ_L U * F U) * wilsonWeight β P U) (prodHaar L) := by
  have hmeas : AEStronglyMeasurable
      (fun U => (regionInd ε P Λ_L U * F U) * wilsonWeight β P U) (prodHaar L) := by
    have hrew : (fun U => (regionInd ε P Λ_L U * F U) * wilsonWeight β P U) =
        (fun U => regionInd ε P Λ_L U * (F U * wilsonWeight β P U)) := by
      funext U; ring
    rw [hrew]
    exact (measurable_regionInd ε P Λ_L).aestronglyMeasurable.mul hF.aestronglyMeasurable
  refine hF.mono hmeas (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul,
    abs_of_nonneg (regionInd_nonneg ε P Λ_L U)]
  calc
    regionInd ε P Λ_L U * |F U * wilsonWeight β P U|
      ≤ 1 * |F U * wilsonWeight β P U| :=
        mul_le_mul_of_nonneg_right (regionInd_le_one ε P Λ_L U) (abs_nonneg _)
    _ = |F U * wilsonWeight β P U| := one_mul _

/-- **Exact Physical Wilson Expectation Decomposition (Balaban Unity Partition):**
    for any observable `F` with `F * wilsonWeight β P` integrable under `prodHaar L`,
    `wilsonExpect (prodHaar L) β P F = ∑ Λ_L ∈ P.powerset, wilsonExpect (prodHaar L) β P (fun U => regionInd ε P Λ_L U * F U)`. -/
theorem wilsonExpect_balaban_partition [Fintype L] [DecidableEq (Plaq src dst)]
    (β ε : ℝ) (P : Finset (Plaq src dst)) (F : (L → SU2) → ℝ)
    (hF : Integrable (fun U => F U * wilsonWeight β P U) (prodHaar L)) :
    wilsonExpect (prodHaar L) β P F =
      ∑ Λ_L ∈ P.powerset, wilsonExpect (prodHaar L) β P (fun U => regionInd ε P Λ_L U * F U) := by
  unfold wilsonExpect
  rw [← Finset.mul_sum]
  congr 1
  have hint : ∀ Λ_L ∈ P.powerset,
      Integrable (fun U => (regionInd ε P Λ_L U * F U) * wilsonWeight β P U) (prodHaar L) :=
    fun Λ_L _ => integrable_regionInd_mul_wilsonWeight β ε P Λ_L F hF
  rw [← integral_finsetSum P.powerset hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  have hsum :
      ∑ Λ_L ∈ P.powerset, (regionInd ε P Λ_L U * F U) * wilsonWeight β P U =
        (∑ Λ_L ∈ P.powerset, regionInd ε P Λ_L U) * (F U * wilsonWeight β P U) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun Λ_L _ => by ring
  rw [hsum, balaban_unity_partition ε P U, one_mul]

/-- Exact local gauge invariance of each Balaban region's Wilson expectation. -/
theorem wilsonExpect_regionInd_gaugeTransform [Fintype L] [DecidableEq (Plaq src dst)]
    (g : V → SU2) (β ε : ℝ) (P Λ_L : Finset (Plaq src dst)) (F : (L → SU2) → ℝ) :
    wilsonExpect (prodHaar L) β P
        (fun U => regionInd ε P Λ_L U * F (gaugeTransform src dst g U)) =
      wilsonExpect (prodHaar L) β P (fun U => regionInd ε P Λ_L U * F U) := by
  have hrew :
      (fun U => regionInd ε P Λ_L U * F (gaugeTransform src dst g U)) =
      (fun U => (fun W => regionInd ε P Λ_L W * F W) (gaugeTransform src dst g U)) := by
    funext U
    dsimp only
    rw [regionInd_gaugeTransform]
  rw [hrew]
  exact wilsonExpect_gaugeTransform g β P (fun W => regionInd ε P Λ_L W * F W)

end UnityPartition

-- ============================================================================
-- Section 2: Exact Nonperturbative Large-Field Peierls Exponential Suppression
-- ============================================================================

section PeierlsSuppression

variable {V L : Type*} {src dst : L → V}

/-- **Exact Pointwise Action Deficit on Any Large-Field Configuration:**
    if `Λ_L ⊆ P` and `regionInd ε P Λ_L U ≠ 0`, then every `p ∈ Λ_L` violates the
    small-field bound (`1 - halfTr(U_p) > ε²`), so
    `wilsonAction P U ≤ (P.card : ℝ) - ε ^ 2 * (Λ_L.card : ℝ)`. -/
theorem wilsonAction_le_of_regionInd_ne_zero [DecidableEq (Plaq src dst)]
    (ε : ℝ) {P Λ_L : Finset (Plaq src dst)} (hsub : Λ_L ⊆ P)
    {U : L → SU2} (hne : regionInd ε P Λ_L U ≠ 0) :
    wilsonAction P U ≤ (P.card : ℝ) - ε ^ 2 * (Λ_L.card : ℝ) := by
  have hprod_ne : ∏ p ∈ Λ_L, largeFieldInd ε p U ≠ 0 := by
    intro h0
    apply hne
    simp [regionInd, h0]
  have hlarge : ∀ p ∈ Λ_L, SU2.halfTr (plaqHolonomy U p) ≤ 1 - ε ^ 2 := by
    intro p hp
    have hlp : largeFieldInd ε p U ≠ 0 := by
      intro h0
      exact hprod_ne (Finset.prod_eq_zero hp h0)
    unfold largeFieldInd smallFieldInd at hlp
    by_cases hcond : 1 - SU2.halfTr (plaqHolonomy U p) ≤ ε ^ 2
    · exfalso; simp [hcond] at hlp
    · push Not at hcond
      linarith
  unfold wilsonAction
  have hsplit :
      ∑ p ∈ P, SU2.halfTr (plaqHolonomy U p) =
        (∑ p ∈ Λ_L, SU2.halfTr (plaqHolonomy U p)) +
          (∑ p ∈ P \ Λ_L, SU2.halfTr (plaqHolonomy U p)) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
  rw [hsplit]
  have hsum1 : ∑ p ∈ Λ_L, SU2.halfTr (plaqHolonomy U p) ≤ (Λ_L.card : ℝ) * (1 - ε ^ 2) := by
    calc
      ∑ p ∈ Λ_L, SU2.halfTr (plaqHolonomy U p)
        ≤ ∑ _p ∈ Λ_L, (1 - ε ^ 2) := Finset.sum_le_sum hlarge
      _ = (Λ_L.card : ℝ) * (1 - ε ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum2 : ∑ p ∈ P \ Λ_L, SU2.halfTr (plaqHolonomy U p) ≤ ((P \ Λ_L).card : ℝ) := by
    calc
      ∑ p ∈ P \ Λ_L, SU2.halfTr (plaqHolonomy U p)
        ≤ ∑ _p ∈ P \ Λ_L, (1 : ℝ) := Finset.sum_le_sum fun p _ => (abs_le.mp (SU2.abs_halfTr_le_one _)).2
      _ = ((P \ Λ_L).card : ℝ) := by simp
  have hcard : (Λ_L.card : ℝ) + ((P \ Λ_L).card : ℝ) = (P.card : ℝ) := by
    have hnat : Λ_L.card + (P \ Λ_L).card = P.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
    exact_mod_cast hnat
  linarith

/-- Pointwise Boltzmann weight suppression on any large-field region `Λ_L ⊆ P` for `β ≥ 0`. -/
theorem regionInd_mul_wilsonWeight_le [DecidableEq (Plaq src dst)]
    {β : ℝ} (hβ : 0 ≤ β) (ε : ℝ) {P Λ_L : Finset (Plaq src dst)} (hsub : Λ_L ⊆ P) (U : L → SU2) :
    regionInd ε P Λ_L U * wilsonWeight β P U ≤
      Real.exp (β * (P.card : ℝ)) * Real.exp (-β * ε ^ 2 * (Λ_L.card : ℝ)) := by
  by_cases h0 : regionInd ε P Λ_L U = 0
  · rw [h0, zero_mul]
    positivity
  · have hact : wilsonAction P U ≤ (P.card : ℝ) - ε ^ 2 * (Λ_L.card : ℝ) :=
      wilsonAction_le_of_regionInd_ne_zero ε hsub h0
    have hw : wilsonWeight β P U ≤
        Real.exp (β * (P.card : ℝ)) * Real.exp (-β * ε ^ 2 * (Λ_L.card : ℝ)) := by
      unfold wilsonWeight
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc
      regionInd ε P Λ_L U * wilsonWeight β P U
        ≤ 1 * wilsonWeight β P U :=
          mul_le_mul_of_nonneg_right (regionInd_le_one ε P Λ_L U) (wilsonWeight_pos β P U).le
      _ = wilsonWeight β P U := one_mul _
      _ ≤ Real.exp (β * (P.card : ℝ)) * Real.exp (-β * ε ^ 2 * (Λ_L.card : ℝ)) := hw

/-- **Exact Nonperturbative Boltzmann Large-Field Peierls Bound on `wilsonMeasure (prodHaar L) β P`:**
    for `β ≥ 0` and any `Λ_L ⊆ P`,
    `wilsonExpect (prodHaar L) β P (regionInd ε P Λ_L) ≤ (Real.exp (β * P.card) / wilsonZ (prodHaar L) β P) * Real.exp (-β * ε ^ 2 * Λ_L.card)`. -/
theorem wilsonExpect_regionInd_peierls_bound [Fintype L] [DecidableEq (Plaq src dst)]
    {β : ℝ} (hβ : 0 ≤ β) (ε : ℝ) {P Λ_L : Finset (Plaq src dst)} (hsub : Λ_L ⊆ P) :
    wilsonExpect (prodHaar L) β P (regionInd ε P Λ_L) ≤
      (Real.exp (β * (P.card : ℝ)) / wilsonZ (prodHaar L) β P) *
        Real.exp (-β * ε ^ 2 * (Λ_L.card : ℝ)) := by
  have hZpos : 0 < wilsonZ (prodHaar L) β P := wilsonZ_pos (prodHaar L) β P
  have hint : Integrable (fun U => regionInd ε P Λ_L U * wilsonWeight β P U) (prodHaar L) := by
    have h1 : Integrable (fun U => (1 : ℝ) * wilsonWeight β P U) (prodHaar L) := by
      simpa [one_mul] using integrable_wilsonWeight (prodHaar L) β P
    simpa [mul_one] using integrable_regionInd_mul_wilsonWeight β ε P Λ_L (fun _ => 1) h1
  have hint_le :
      ∫ U, regionInd ε P Λ_L U * wilsonWeight β P U ∂(prodHaar L) ≤
        Real.exp (β * (P.card : ℝ)) * Real.exp (-β * ε ^ 2 * (Λ_L.card : ℝ)) := by
    have hconst :
        ∫ _U, Real.exp (β * (P.card : ℝ)) * Real.exp (-β * ε ^ 2 * (Λ_L.card : ℝ)) ∂(prodHaar L) =
          Real.exp (β * (P.card : ℝ)) * Real.exp (-β * ε ^ 2 * (Λ_L.card : ℝ)) := by
      simp
    rw [← hconst]
    exact integral_mono hint (integrable_const _) (regionInd_mul_wilsonWeight_le hβ ε hsub)
  unfold wilsonExpect
  calc
    (wilsonZ (prodHaar L) β P)⁻¹ * ∫ U, regionInd ε P Λ_L U * wilsonWeight β P U ∂(prodHaar L)
      ≤ (wilsonZ (prodHaar L) β P)⁻¹ *
          (Real.exp (β * (P.card : ℝ)) * Real.exp (-β * ε ^ 2 * (Λ_L.card : ℝ))) :=
        mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hZpos).le
    _ = (Real.exp (β * (P.card : ℝ)) / wilsonZ (prodHaar L) β P) *
          Real.exp (-β * ε ^ 2 * (Λ_L.card : ℝ)) := by
        rw [div_eq_mul_inv]; ring

/-- **Exact Small-Field Ball Lower Bound on the Physical Partition Function `wilsonZ (prodHaar L) β P`:**
    if a measurable event `S_ball` satisfies `∀ U ∈ S_ball, (P.card : ℝ) - δ ^ 2 * P.card ≤ wilsonAction P U`,
    then `(prodHaar L S_ball).toReal * Real.exp (β * (1 - δ ^ 2) * P.card) ≤ wilsonZ (prodHaar L) β P`. -/
theorem wilsonZ_ge_of_smallFieldBall [Fintype L]
    {β : ℝ} (hβ : 0 ≤ β) (δ : ℝ) (P : Finset (Plaq src dst))
    (S_ball : Set (L → SU2)) (hS_meas : MeasurableSet S_ball)
    (hS_act : ∀ U ∈ S_ball, (P.card : ℝ) - δ ^ 2 * (P.card : ℝ) ≤ wilsonAction P U) :
    (prodHaar L S_ball).toReal * Real.exp (β * (1 - δ ^ 2) * (P.card : ℝ)) ≤
      wilsonZ (prodHaar L) β P := by
  unfold wilsonZ
  have hint_w : Integrable (wilsonWeight β P) (prodHaar L) :=
    integrable_wilsonWeight (prodHaar L) β P
  have h1 :
      (prodHaar L S_ball).toReal * Real.exp (β * (1 - δ ^ 2) * (P.card : ℝ)) =
        ∫ _U in S_ball, Real.exp (β * (1 - δ ^ 2) * (P.card : ℝ)) ∂(prodHaar L) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def]
  have h2 :
      ∫ _U in S_ball, Real.exp (β * (1 - δ ^ 2) * (P.card : ℝ)) ∂(prodHaar L) ≤
        ∫ U in S_ball, wilsonWeight β P U ∂(prodHaar L) := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top (prodHaar L) S_ball))
      hint_w.integrableOn hS_meas fun U hU => ?_
    unfold wilsonWeight
    exact Real.exp_le_exp.mpr (by nlinarith [hS_act U hU])
  have h3 :
      ∫ U in S_ball, wilsonWeight β P U ∂(prodHaar L) ≤
        ∫ U, wilsonWeight β P U ∂(prodHaar L) :=
    setIntegral_le_integral hint_w (Filter.Eventually.of_forall fun U => (wilsonWeight_pos β P U).le)
  linarith

/-- **Sharp Nonperturbative Peierls Exponential Suppression:**
    combining the exact large-field Boltzmann deficit with the small-field ball lower bound
    on `wilsonZ (prodHaar L) β P`,
    `wilsonExpect (prodHaar L) β P (regionInd ε P Λ_L) ≤ v_ball⁻¹ * Real.exp (β * δ ^ 2 * P.card - β * ε ^ 2 * Λ_L.card)`. -/
theorem wilsonExpect_regionInd_peierls_sharp [Fintype L] [DecidableEq (Plaq src dst)]
    {β : ℝ} (hβ : 0 ≤ β) (ε δ : ℝ) {P Λ_L : Finset (Plaq src dst)} (hsub : Λ_L ⊆ P)
    (S_ball : Set (L → SU2)) (hS_meas : MeasurableSet S_ball)
    (hS_act : ∀ U ∈ S_ball, (P.card : ℝ) - δ ^ 2 * (P.card : ℝ) ≤ wilsonAction P U)
    (hv_pos : 0 < (prodHaar L S_ball).toReal) :
    wilsonExpect (prodHaar L) β P (regionInd ε P Λ_L) ≤
      ((prodHaar L S_ball).toReal)⁻¹ *
        Real.exp (β * δ ^ 2 * (P.card : ℝ) - β * ε ^ 2 * (Λ_L.card : ℝ)) := by
  have hbase := wilsonExpect_regionInd_peierls_bound hβ ε hsub
  have hZlo := wilsonZ_ge_of_smallFieldBall hβ δ P S_ball hS_meas hS_act
  have hden_pos : 0 < (prodHaar L S_ball).toReal * Real.exp (β * (1 - δ ^ 2) * (P.card : ℝ)) :=
    mul_pos hv_pos (Real.exp_pos _)
  have hfrac :
      Real.exp (β * (P.card : ℝ)) / wilsonZ (prodHaar L) β P ≤
        Real.exp (β * (P.card : ℝ)) /
          ((prodHaar L S_ball).toReal * Real.exp (β * (1 - δ ^ 2) * (P.card : ℝ))) :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hZlo
  have hsimp :
      Real.exp (β * (P.card : ℝ)) /
          ((prodHaar L S_ball).toReal * Real.exp (β * (1 - δ ^ 2) * (P.card : ℝ))) *
        Real.exp (-β * ε ^ 2 * (Λ_L.card : ℝ)) =
      ((prodHaar L S_ball).toReal)⁻¹ *
        Real.exp (β * δ ^ 2 * (P.card : ℝ) - β * ε ^ 2 * (Λ_L.card : ℝ)) := by
    have hexp_eq :
        Real.exp (β * (P.card : ℝ)) / Real.exp (β * (1 - δ ^ 2) * (P.card : ℝ)) *
          Real.exp (-β * ε ^ 2 * (Λ_L.card : ℝ)) =
        Real.exp (β * δ ^ 2 * (P.card : ℝ) - β * ε ^ 2 * (Λ_L.card : ℝ)) := by
      rw [← Real.exp_sub, ← Real.exp_add]
      congr 1; ring
    calc
      Real.exp (β * (P.card : ℝ)) /
          ((prodHaar L S_ball).toReal * Real.exp (β * (1 - δ ^ 2) * (P.card : ℝ))) *
        Real.exp (-β * ε ^ 2 * (Λ_L.card : ℝ))
        = ((prodHaar L S_ball).toReal)⁻¹ *
            (Real.exp (β * (P.card : ℝ)) / Real.exp (β * (1 - δ ^ 2) * (P.card : ℝ)) *
              Real.exp (-β * ε ^ 2 * (Λ_L.card : ℝ))) := by
          rw [div_mul_eq_div_div]; ring
      _ = ((prodHaar L S_ball).toReal)⁻¹ *
            Real.exp (β * δ ^ 2 * (P.card : ℝ) - β * ε ^ 2 * (Λ_L.card : ℝ)) := by
          rw [hexp_eq]
  calc
    wilsonExpect (prodHaar L) β P (regionInd ε P Λ_L)
      ≤ (Real.exp (β * (P.card : ℝ)) / wilsonZ (prodHaar L) β P) *
          Real.exp (-β * ε ^ 2 * (Λ_L.card : ℝ)) := hbase
    _ ≤ (Real.exp (β * (P.card : ℝ)) /
          ((prodHaar L S_ball).toReal * Real.exp (β * (1 - δ ^ 2) * (P.card : ℝ)))) *
          Real.exp (-β * ε ^ 2 * (Λ_L.card : ℝ)) :=
        mul_le_mul_of_nonneg_right hfrac (Real.exp_pos _).le
    _ = ((prodHaar L S_ball).toReal)⁻¹ *
          Real.exp (β * δ ^ 2 * (P.card : ℝ) - β * ε ^ 2 * (Λ_L.card : ℝ)) := hsimp

/-- **Single-Plaquette Peierls Suppression:**
    specialization of `wilsonExpect_regionInd_peierls_sharp` to a single large-field plaquette `{p} ⊆ P`. -/
theorem wilsonExpect_single_large_plaq_peierls_sharp [Fintype L] [DecidableEq (Plaq src dst)]
    {β : ℝ} (hβ : 0 ≤ β) (ε δ : ℝ) {P : Finset (Plaq src dst)} {p : Plaq src dst} (hp : p ∈ P)
    (S_ball : Set (L → SU2)) (hS_meas : MeasurableSet S_ball)
    (hS_act : ∀ U ∈ S_ball, (P.card : ℝ) - δ ^ 2 * (P.card : ℝ) ≤ wilsonAction P U)
    (hv_pos : 0 < (prodHaar L S_ball).toReal) :
    wilsonExpect (prodHaar L) β P (regionInd ε P {p}) ≤
      ((prodHaar L S_ball).toReal)⁻¹ *
        Real.exp (β * δ ^ 2 * (P.card : ℝ) - β * ε ^ 2) := by
  have h := wilsonExpect_regionInd_peierls_sharp hβ ε δ
    (Finset.singleton_subset_iff.mpr hp) S_ball hS_meas hS_act hv_pos
  simpa using h

/-- **Partition-Function-Free Comparison Against a Local Defect-Free Reference Event `S_ref`:**
    when comparing the large-field region `Λ_L ⊆ P` directly against a measurable defect-free
    reference event `S_ref` where `wilsonAction P U ≥ (1 - δ²) |P|`, the partition function
    `wilsonZ` cancels identically, giving:
    `wilsonExpect (regionInd ε P Λ_L) / wilsonExpect (S_ref.indicator 1) ≤ (prodHaar L S_ref).toReal⁻¹ * exp(β δ² |P| - β ε² |Λ_L|)`. -/
theorem wilsonExpect_regionInd_div_ref_le [Fintype L] [DecidableEq (Plaq src dst)]
    {β : ℝ} (hβ : 0 ≤ β) (ε δ : ℝ) {P Λ_L : Finset (Plaq src dst)} (hsub : Λ_L ⊆ P)
    (S_ref : Set (L → SU2)) (hS_meas : MeasurableSet S_ref)
    (hS_act : ∀ U ∈ S_ref, (P.card : ℝ) - δ ^ 2 * (P.card : ℝ) ≤ wilsonAction P U)
    (hv_pos : 0 < (prodHaar L S_ref).toReal) :
    wilsonExpect (prodHaar L) β P (regionInd ε P Λ_L) /
        wilsonExpect (prodHaar L) β P (S_ref.indicator (fun _ => (1 : ℝ))) ≤
      ((prodHaar L S_ref).toReal)⁻¹ *
        Real.exp (β * δ ^ 2 * (P.card : ℝ) - β * ε ^ 2 * (Λ_L.card : ℝ)) := by
  have hZpos : 0 < wilsonZ (prodHaar L) β P := wilsonZ_pos (prodHaar L) β P
  have hint_w : Integrable (wilsonWeight β P) (prodHaar L) :=
    integrable_wilsonWeight (prodHaar L) β P
  have hint_num : Integrable (fun U => regionInd ε P Λ_L U * wilsonWeight β P U) (prodHaar L) := by
    have h1 : Integrable (fun U => (1 : ℝ) * wilsonWeight β P U) (prodHaar L) := by
      simpa [one_mul] using hint_w
    simpa [mul_one] using integrable_regionInd_mul_wilsonWeight β ε P Λ_L (fun _ => 1) h1
  have hnum_le :
      ∫ U, regionInd ε P Λ_L U * wilsonWeight β P U ∂(prodHaar L) ≤
        Real.exp (β * (P.card : ℝ)) * Real.exp (-β * ε ^ 2 * (Λ_L.card : ℝ)) := by
    have hconst :
        ∫ _U, Real.exp (β * (P.card : ℝ)) * Real.exp (-β * ε ^ 2 * (Λ_L.card : ℝ)) ∂(prodHaar L) =
          Real.exp (β * (P.card : ℝ)) * Real.exp (-β * ε ^ 2 * (Λ_L.card : ℝ)) := by simp
    rw [← hconst]
    exact integral_mono hint_num (integrable_const _) (regionInd_mul_wilsonWeight_le hβ ε hsub)
  have href_eq :
      ∫ U, S_ref.indicator (fun _ => (1 : ℝ)) U * wilsonWeight β P U ∂(prodHaar L) =
        ∫ U in S_ref, wilsonWeight β P U ∂(prodHaar L) := by
    rw [← integral_indicator hS_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    by_cases hU : U ∈ S_ref <;> simp [Set.indicator, hU]
  have href_ge :
      (prodHaar L S_ref).toReal * Real.exp (β * (1 - δ ^ 2) * (P.card : ℝ)) ≤
        ∫ U in S_ref, wilsonWeight β P U ∂(prodHaar L) := by
    have h1 :
        (prodHaar L S_ref).toReal * Real.exp (β * (1 - δ ^ 2) * (P.card : ℝ)) =
          ∫ _U in S_ref, Real.exp (β * (1 - δ ^ 2) * (P.card : ℝ)) ∂(prodHaar L) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    rw [h1]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top (prodHaar L) S_ref))
      hint_w.integrableOn hS_meas fun U hU => ?_
    unfold wilsonWeight
    exact Real.exp_le_exp.mpr (by nlinarith [hS_act U hU])
  have hden_lo_pos : 0 < (prodHaar L S_ref).toReal * Real.exp (β * (1 - δ ^ 2) * (P.card : ℝ)) :=
    mul_pos hv_pos (Real.exp_pos _)
  have href_pos : 0 < ∫ U in S_ref, wilsonWeight β P U ∂(prodHaar L) :=
    lt_of_lt_of_le hden_lo_pos href_ge
  have hnum_nonneg : 0 ≤ ∫ U, regionInd ε P Λ_L U * wilsonWeight β P U ∂(prodHaar L) :=
    integral_nonneg fun U => mul_nonneg (regionInd_nonneg ε P Λ_L U) (wilsonWeight_pos β P U).le
  unfold wilsonExpect
  rw [href_eq, mul_div_mul_left _ _ (inv_pos.mpr hZpos).ne']
  calc
    (∫ U, regionInd ε P Λ_L U * wilsonWeight β P U ∂(prodHaar L)) /
        (∫ U in S_ref, wilsonWeight β P U ∂(prodHaar L))
      ≤ (Real.exp (β * (P.card : ℝ)) * Real.exp (-β * ε ^ 2 * (Λ_L.card : ℝ))) /
          (∫ U in S_ref, wilsonWeight β P U ∂(prodHaar L)) :=
        div_le_div_of_nonneg_right hnum_le href_pos.le
    _ ≤ (Real.exp (β * (P.card : ℝ)) * Real.exp (-β * ε ^ 2 * (Λ_L.card : ℝ))) /
          ((prodHaar L S_ref).toReal * Real.exp (β * (1 - δ ^ 2) * (P.card : ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) hden_lo_pos href_ge
    _ = ((prodHaar L S_ref).toReal)⁻¹ *
          Real.exp (β * δ ^ 2 * (P.card : ℝ) - β * ε ^ 2 * (Λ_L.card : ℝ)) := by
        have hexp_eq :
            Real.exp (β * (P.card : ℝ)) * Real.exp (-β * ε ^ 2 * (Λ_L.card : ℝ)) /
              Real.exp (β * (1 - δ ^ 2) * (P.card : ℝ)) =
            Real.exp (β * δ ^ 2 * (P.card : ℝ) - β * ε ^ 2 * (Λ_L.card : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_sub]
          congr 1; ring
        rw [← hexp_eq, div_mul_eq_div_div]; ring

-- ============================================================================
-- Section 3: Exact Binomial & Geometric Tail Bounds for Large-Field Cardinality ≥ m
-- ============================================================================

/-- Exact combinatorial identity: `∑ Λ ∈ P.powerset, r ^ Λ.card = (1 + r) ^ P.card`. -/
lemma sum_powerset_pow_card [DecidableEq (Plaq src dst)]
    (P : Finset (Plaq src dst)) (r : ℝ) :
    ∑ Λ ∈ P.powerset, r ^ Λ.card = (1 + r) ^ P.card := by
  have h := Finset.prod_add (fun _ : Plaq src dst => r) (fun _ : Plaq src dst => (1 : ℝ)) P
  simp only [Finset.prod_const, one_pow, mul_one] at h
  rw [add_comm]
  exact h.symm

/-- Exact grouping of the powerset tail `{Λ ⊆ P | m ≤ Λ.card}` by cardinality `k`:
    `∑ Λ ∈ P.powerset.filter (m ≤ ·.card), r ^ Λ.card = ∑ k ∈ (Finset.range (P.card + 1)).filter (m ≤ ·), (P.card.choose k : ℝ) * r ^ k`. -/
lemma sum_powerset_filter_card_ge_eq_binomial [DecidableEq (Plaq src dst)]
    (P : Finset (Plaq src dst)) (m : ℕ) (r : ℝ) :
    ∑ Λ ∈ P.powerset.filter (fun Λ => m ≤ Λ.card), r ^ Λ.card =
      ∑ k ∈ (Finset.range (P.card + 1)).filter (fun k => m ≤ k),
        (P.card.choose k : ℝ) * r ^ k := by
  have hmaps : ∀ Λ ∈ P.powerset.filter (fun Λ => m ≤ Λ.card),
      Λ.card ∈ (Finset.range (P.card + 1)).filter (fun k => m ≤ k) := by
    intro Λ hΛ
    rcases Finset.mem_filter.mp hΛ with ⟨hpow, hm⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hpow))), hm⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hfilt :
      (P.powerset.filter (fun Λ => m ≤ Λ.card)).filter (fun Λ => Λ.card = k) =
        P.powersetCard k := by
    ext Λ
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, _⟩, hcard⟩
      exact ⟨hsub, hcard⟩
    · rintro ⟨hsub, hcard⟩
      exact ⟨⟨hsub, hcard ▸ (Finset.mem_filter.mp hk).2⟩, hcard⟩
  rw [hfilt]
  calc
    ∑ Λ ∈ P.powersetCard k, r ^ Λ.card
      = ∑ _Λ ∈ P.powersetCard k, r ^ k :=
        Finset.sum_congr rfl fun Λ hΛ => by rw [(Finset.mem_powersetCard.mp hΛ).2]
    _ = ((P.powersetCard k).card : ℝ) * r ^ k := by simp
    _ = (P.card.choose k : ℝ) * r ^ k := by rw [Finset.card_powersetCard]

/-- Elementary geometric tail bound: for `0 ≤ r < 1` and any `m N : ℕ`,
    `∑ k ∈ (Finset.range (N + 1)).filter (m ≤ ·), r ^ k ≤ r ^ m / (1 - r)`. -/
lemma sum_filter_ge_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m N : ℕ) :
    ∑ k ∈ (Finset.range (N + 1)).filter (fun k => m ≤ k), r ^ k ≤ r ^ m / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hle :
      ∑ k ∈ (Finset.range (N + 1)).filter (fun k => m ≤ k), r ^ k ≤
        ∑ j ∈ Finset.range (N + 1), r ^ (m + j) := by
    have hsub :
        (Finset.range (N + 1)).filter (fun k => m ≤ k) ⊆
          (Finset.range (N + 1)).image (fun j => m + j) := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkN, hmk⟩
      refine Finset.mem_image.mpr ⟨k - m, ?_, Nat.add_sub_of_le hmk⟩
      exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le k m) (Finset.mem_range.mp hkN))
    calc
      ∑ k ∈ (Finset.range (N + 1)).filter (fun k => m ≤ k), r ^ k
        ≤ ∑ k ∈ (Finset.range (N + 1)).image (fun j => m + j), r ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hr0 _
      _ = ∑ j ∈ Finset.range (N + 1), r ^ (m + j) :=
          Finset.sum_image fun a _ b _ h => Nat.add_left_cancel h
  have hgeom :
      ∑ j ∈ Finset.range (N + 1), r ^ (m + j) = r ^ m * ((1 - r ^ (N + 1)) / (1 - r)) := by
    have hpow : ∀ j, r ^ (m + j) = r ^ m * r ^ j := fun j => pow_add r m j
    simp_rw [hpow, ← Finset.mul_sum]
    congr 1
    rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq]
    ring
  calc
    ∑ k ∈ (Finset.range (N + 1)).filter (fun k => m ≤ k), r ^ k
      ≤ r ^ m * ((1 - r ^ (N + 1)) / (1 - r)) := hgeom ▸ hle
    _ ≤ r ^ m * (1 / (1 - r)) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 m)
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 (N + 1)]) h1r.le
    _ = r ^ m / (1 - r) := by ring

/-- **Exact Geometric-Tail Bound on the Sum Over All Large-Field Sets of Size `≥ m`:**
    when `r = exp(-β ε²) < 1 / 2` and `β ≥ 0`,
    `∑ Λ_L ∈ P.powerset.filter (m ≤ ·.card), wilsonExpect (prodHaar L) β P (regionInd ε P Λ_L) ≤ (Real.exp (β * P.card) / wilsonZ (prodHaar L) β P) * ((2 : ℝ) ^ (P.card + 1) * Real.exp (-β * ε ^ 2) ^ m)`. -/
theorem wilsonExpect_largeField_tail_geometric_bound [Fintype L] [DecidableEq (Plaq src dst)]
    {β : ℝ} (hβ : 0 ≤ β) (ε : ℝ) (P : Finset (Plaq src dst)) (m : ℕ)
    (hr_half : Real.exp (-β * ε ^ 2) < 1 / 2) :
    ∑ Λ_L ∈ P.powerset.filter (fun Λ => m ≤ Λ.card),
        wilsonExpect (prodHaar L) β P (regionInd ε P Λ_L) ≤
      (Real.exp (β * (P.card : ℝ)) / wilsonZ (prodHaar L) β P) *
        ((2 : ℝ) ^ (P.card + 1) * Real.exp (-β * ε ^ 2) ^ m) := by
  set r : ℝ := Real.exp (-β * ε ^ 2)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by linarith
  have hZpos : 0 < wilsonZ (prodHaar L) β P := wilsonZ_pos (prodHaar L) β P
  have hpref_nonneg : 0 ≤ Real.exp (β * (P.card : ℝ)) / wilsonZ (prodHaar L) β P :=
    div_nonneg (Real.exp_pos _).le hZpos.le
  have hstep1 :
      ∑ Λ_L ∈ P.powerset.filter (fun Λ => m ≤ Λ.card),
          wilsonExpect (prodHaar L) β P (regionInd ε P Λ_L) ≤
        (Real.exp (β * (P.card : ℝ)) / wilsonZ (prodHaar L) β P) *
          ∑ Λ_L ∈ P.powerset.filter (fun Λ => m ≤ Λ.card), r ^ Λ_L.card := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun Λ_L hΛ => ?_
    have hsub : Λ_L ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hΛ).1
    have hpeierls := wilsonExpect_regionInd_peierls_bound hβ ε hsub
    have hrpow : Real.exp (-β * ε ^ 2 * (Λ_L.card : ℝ)) = r ^ Λ_L.card := by
      rw [← Real.exp_nat_mul]
      congr 1; ring
    rw [hrpow] at hpeierls
    exact hpeierls
  have hstep2 :
      ∑ Λ_L ∈ P.powerset.filter (fun Λ => m ≤ Λ.card), r ^ Λ_L.card ≤
        (2 : ℝ) ^ P.card * (r ^ m / (1 - r)) := by
    rw [sum_powerset_filter_card_ge_eq_binomial]
    calc
      ∑ k ∈ (Finset.range (P.card + 1)).filter (fun k => m ≤ k), (P.card.choose k : ℝ) * r ^ k
        ≤ ∑ k ∈ (Finset.range (P.card + 1)).filter (fun k => m ≤ k), (2 : ℝ) ^ P.card * r ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 k)
          have hchoose : P.card.choose k ≤ 2 ^ P.card := by
            by_cases hk : k ≤ P.card
            · calc
                P.card.choose k ≤ ∑ j ∈ Finset.range (P.card + 1), P.card.choose j :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
                _ = 2 ^ P.card := Nat.sum_range_choose P.card
            · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
              exact Nat.zero_le _
          exact_mod_cast hchoose
      _ = (2 : ℝ) ^ P.card * ∑ k ∈ (Finset.range (P.card + 1)).filter (fun k => m ≤ k), r ^ k := by
          rw [← Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ P.card * (r ^ m / (1 - r)) :=
          mul_le_mul_of_nonneg_left (sum_filter_ge_geom_le hr0 hr1 m P.card) (by positivity)
  have hstep3 : (2 : ℝ) ^ P.card * (r ^ m / (1 - r)) ≤ (2 : ℝ) ^ (P.card + 1) * r ^ m := by
    have hhalf : (1 / 2 : ℝ) < 1 - r := by linarith
    have hdiv : r ^ m / (1 - r) ≤ 2 * r ^ m := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - r)]
      nlinarith [pow_nonneg hr0 m]
    calc
      (2 : ℝ) ^ P.card * (r ^ m / (1 - r))
        ≤ (2 : ℝ) ^ P.card * (2 * r ^ m) := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (2 : ℝ) ^ (P.card + 1) * r ^ m := by rw [pow_succ]; ring
  calc
    ∑ Λ_L ∈ P.powerset.filter (fun Λ => m ≤ Λ.card),
        wilsonExpect (prodHaar L) β P (regionInd ε P Λ_L)
      ≤ (Real.exp (β * (P.card : ℝ)) / wilsonZ (prodHaar L) β P) *
          ∑ Λ_L ∈ P.powerset.filter (fun Λ => m ≤ Λ.card), r ^ Λ_L.card := hstep1
    _ ≤ (Real.exp (β * (P.card : ℝ)) / wilsonZ (prodHaar L) β P) *
          ((2 : ℝ) ^ (P.card + 1) * r ^ m) :=
        mul_le_mul_of_nonneg_left (le_trans hstep2 hstep3) hpref_nonneg

/-- **Exponential-Tilting (Chernoff) Large-Field Tail Bound:**
    when `r = exp(-β ε²) < 1 / 2` and `β ≥ 0`, tilting by `c = (2 r)⁻¹ > 1` yields the
    sharper entropy factor `(3 / 2) ^ P.card`:
    `∑ Λ_L ∈ P.powerset.filter (m ≤ ·.card), wilsonExpect (prodHaar L) β P (regionInd ε P Λ_L) ≤ (Real.exp (β * P.card) / wilsonZ (prodHaar L) β P) * ((3 / 2 : ℝ) ^ P.card * (2 * Real.exp (-β * ε ^ 2)) ^ m)`. -/
theorem wilsonExpect_largeField_tail_chernoff_bound [Fintype L] [DecidableEq (Plaq src dst)]
    {β : ℝ} (hβ : 0 ≤ β) (ε : ℝ) (P : Finset (Plaq src dst)) (m : ℕ)
    (hr_half : Real.exp (-β * ε ^ 2) < 1 / 2) :
    ∑ Λ_L ∈ P.powerset.filter (fun Λ => m ≤ Λ.card),
        wilsonExpect (prodHaar L) β P (regionInd ε P Λ_L) ≤
      (Real.exp (β * (P.card : ℝ)) / wilsonZ (prodHaar L) β P) *
        ((3 / 2 : ℝ) ^ P.card * (2 * Real.exp (-β * ε ^ 2)) ^ m) := by
  set r : ℝ := Real.exp (-β * ε ^ 2)
  have hr_pos : 0 < r := Real.exp_pos _
  have h2r_lt : 2 * r < 1 := by linarith
  have hZpos : 0 < wilsonZ (prodHaar L) β P := wilsonZ_pos (prodHaar L) β P
  have hpref_nonneg : 0 ≤ Real.exp (β * (P.card : ℝ)) / wilsonZ (prodHaar L) β P :=
    div_nonneg (Real.exp_pos _).le hZpos.le
  have hstep1 :
      ∑ Λ_L ∈ P.powerset.filter (fun Λ => m ≤ Λ.card),
          wilsonExpect (prodHaar L) β P (regionInd ε P Λ_L) ≤
        (Real.exp (β * (P.card : ℝ)) / wilsonZ (prodHaar L) β P) *
          ∑ Λ_L ∈ P.powerset.filter (fun Λ => m ≤ Λ.card), r ^ Λ_L.card := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun Λ_L hΛ => ?_
    have hsub : Λ_L ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hΛ).1
    have hpeierls := wilsonExpect_regionInd_peierls_bound hβ ε hsub
    have hrpow : Real.exp (-β * ε ^ 2 * (Λ_L.card : ℝ)) = r ^ Λ_L.card := by
      rw [← Real.exp_nat_mul]
      congr 1; ring
    rw [hrpow] at hpeierls
    exact hpeierls
  have htilt :
      ∑ Λ_L ∈ P.powerset.filter (fun Λ => m ≤ Λ.card), r ^ Λ_L.card ≤
        (3 / 2 : ℝ) ^ P.card * (2 * r) ^ m := by
    have hterm : ∀ Λ_L ∈ P.powerset.filter (fun Λ => m ≤ Λ.card),
        r ^ Λ_L.card ≤ (2 * r) ^ m * (1 / 2 : ℝ) ^ Λ_L.card := by
      intro Λ_L hΛ
      have hmk : m ≤ Λ_L.card := (Finset.mem_filter.mp hΛ).2
      have hpow_le : (2 * r) ^ Λ_L.card ≤ (2 * r) ^ m :=
        pow_le_pow_of_le_one (by positivity) h2r_lt.le hmk
      calc
        r ^ Λ_L.card = (2 * r) ^ Λ_L.card * (1 / 2 : ℝ) ^ Λ_L.card := by
          rw [← mul_pow]; congr 1; ring
        _ ≤ (2 * r) ^ m * (1 / 2 : ℝ) ^ Λ_L.card :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
    calc
      ∑ Λ_L ∈ P.powerset.filter (fun Λ => m ≤ Λ.card), r ^ Λ_L.card
        ≤ ∑ Λ_L ∈ P.powerset.filter (fun Λ => m ≤ Λ.card), (2 * r) ^ m * (1 / 2 : ℝ) ^ Λ_L.card :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ Λ_L ∈ P.powerset, (2 * r) ^ m * (1 / 2 : ℝ) ^ Λ_L.card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (2 * r) ^ m * ∑ Λ_L ∈ P.powerset, (1 / 2 : ℝ) ^ Λ_L.card := by rw [← Finset.mul_sum]
      _ = (2 * r) ^ m * (1 + 1 / 2 : ℝ) ^ P.card := by rw [sum_powerset_pow_card]
      _ = (3 / 2 : ℝ) ^ P.card * (2 * r) ^ m := by norm_num; ring
  exact le_trans hstep1 (mul_le_mul_of_nonneg_left htilt hpref_nonneg)

end PeierlsSuppression

-- ============================================================================
-- Section 4: Derived Stretched-Exponential Multiscale Large-Field Summability
--            Across Arbitrarily Many RG Scales `K` Under Asymptotic Freedom
-- ============================================================================

section MultiscaleSummability

/-- Balaban's scale-dependent small-field threshold `ε_k = β_k ^ (-1/4)`,
    realized elementarily as `(Real.sqrt (Real.sqrt β))⁻¹`. -/
noncomputable def balabanThreshold (β : ℝ) : ℝ :=
  (Real.sqrt (Real.sqrt β))⁻¹

/-- Exact Balaban exponent identity: for every `β > 0`,
    `β * (balabanThreshold β) ^ 2 = Real.sqrt β`. -/
theorem mul_balabanThreshold_sq {β : ℝ} (hβ : 0 < β) :
    β * (balabanThreshold β) ^ 2 = Real.sqrt β := by
  unfold balabanThreshold
  have hsq_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  rw [inv_pow, Real.sq_sqrt hsq_pos.le]
  calc
    β * (Real.sqrt β)⁻¹
      = (Real.sqrt β * Real.sqrt β) * (Real.sqrt β)⁻¹ := by rw [Real.mul_self_sqrt hβ.le]
    _ = Real.sqrt β := by field_simp [hsq_pos.ne']

/-- Elementary super-polynomial exponential decay bound:
    for every `t > 0`, `Real.exp (-t) ≤ 24 / t ^ 4`. -/
lemma exp_neg_le_24_div_pow_four {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) ≤ 24 / t ^ 4 := by
  have htaylor : ∑ i ∈ Finset.range 5, t ^ i / (i.factorial : ℝ) ≤ Real.exp t :=
    Real.sum_le_exp_of_nonneg ht.le 5
  have hterm : t ^ 4 / 24 ≤ Real.exp t := by
    have h4 : t ^ 4 / ((4 : ℕ).factorial : ℝ) ≤
        ∑ i ∈ Finset.range 5, t ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg ht.le i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (by omega))
    have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
    rw [hfac] at h4
    exact le_trans h4 htaylor
  rw [Real.exp_neg, le_div_iff₀ (pow_pos ht 4)]
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hmul : (Real.exp t)⁻¹ * t ^ 4 ≤ (Real.exp t)⁻¹ * (24 * Real.exp t) := by
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hexp_pos).le
    linarith
  calc
    (Real.exp t)⁻¹ * t ^ 4 ≤ (Real.exp t)⁻¹ * (24 * Real.exp t) := hmul
    _ = 24 := by field_simp [hexp_pos.ne']

/-- Exact telescoping bound on `∑ k < K, 1 / (k + 1)² ≤ 2` for every `K : ℕ`. -/
lemma sum_range_inv_succ_sq_le_two (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 := by
  have hterm : ∀ k : ℕ,
      (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤
        2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
    intro k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hdiff :
        2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
          2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      field_simp [hk1.ne', hk2.ne']
      ring
    rw [hdiff, div_le_div_iff₀ (pow_pos hk1 2) (mul_pos hk1 hk2)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have htele :
      ∑ k ∈ Finset.range K, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
        1 - 1 / ((K : ℝ) + 1) := by
    induction K with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  calc
    ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) ^ 2
      ≤ ∑ k ∈ Finset.range K, 2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = 2 * ∑ k ∈ Finset.range K, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
        rw [← Finset.mul_sum]
    _ = 2 * (1 - 1 / ((K : ℝ) + 1)) := by rw [htele]
    _ ≤ 2 := by
        have hpos : (0 : ℝ) ≤ 1 / ((K : ℝ) + 1) := by positivity
        linarith

/-- Pointwise comparison `Real.exp (-Real.sqrt (β₀ + c * k)) ≤ (24 / (min β₀ c) ^ 2) * (1 / (k + 1) ^ 2)`
    for any `β₀ > 0` and `c > 0`. -/
lemma exp_neg_sqrt_linear_le {β₀ c : ℝ} (hβ₀ : 0 < β₀) (hc : 0 < c) (k : ℕ) :
    Real.exp (-Real.sqrt (β₀ + c * (k : ℝ))) ≤
      (24 / (min β₀ c) ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
  have hm_pos : 0 < min β₀ c := lt_min hβ₀ hc
  have hlin_pos : 0 < β₀ + c * (k : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (β₀ + c * (k : ℝ)) := Real.sqrt_pos.mpr hlin_pos
  have hexp : Real.exp (-Real.sqrt (β₀ + c * (k : ℝ))) ≤
      24 / (Real.sqrt (β₀ + c * (k : ℝ))) ^ 4 :=
    exp_neg_le_24_div_pow_four hsqrt_pos
  have hpow4 : (Real.sqrt (β₀ + c * (k : ℝ))) ^ 4 = (β₀ + c * (k : ℝ)) ^ 2 := by
    have hsq : (Real.sqrt (β₀ + c * (k : ℝ))) ^ 2 = β₀ + c * (k : ℝ) :=
      Real.sq_sqrt hlin_pos.le
    calc
      (Real.sqrt (β₀ + c * (k : ℝ))) ^ 4
        = ((Real.sqrt (β₀ + c * (k : ℝ))) ^ 2) ^ 2 := by ring
      _ = (β₀ + c * (k : ℝ)) ^ 2 := by rw [hsq]
  have hlin_ge : min β₀ c * ((k : ℝ) + 1) ≤ β₀ + c * (k : ℝ) := by
    have h1 : min β₀ c ≤ β₀ := min_le_left β₀ c
    have h2 : min β₀ c ≤ c := min_le_right β₀ c
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hsq_ge : (min β₀ c * ((k : ℝ) + 1)) ^ 2 ≤ (β₀ + c * (k : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlin_ge 2
  calc
    Real.exp (-Real.sqrt (β₀ + c * (k : ℝ)))
      ≤ 24 / (β₀ + c * (k : ℝ)) ^ 2 := hpow4 ▸ hexp
    _ ≤ 24 / (min β₀ c * ((k : ℝ) + 1)) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq_ge
    _ = (24 / (min β₀ c) ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
        rw [mul_pow, div_mul_eq_div_div]; ring

/-- **Scale-Uniform Closed-Form Partial-Sum Ceiling Independent of the Number of RG Scales `K`:**
    for every `β₀ ≥ 1`, `c > 0`, and every `K : ℕ`,
    `∑ k ∈ Finset.range K, Real.exp (-Real.sqrt (β₀ + c * k)) ≤ 48 / (min β₀ c) ^ 2`. -/
theorem sum_range_exp_neg_sqrt_le {β₀ c : ℝ} (hβ₀ : 1 ≤ β₀) (hc : 0 < c) (K : ℕ) :
    ∑ k ∈ Finset.range K, Real.exp (-Real.sqrt (β₀ + c * (k : ℝ))) ≤
      48 / (min β₀ c) ^ 2 := by
  have hβ₀_pos : 0 < β₀ := by linarith
  have hm_pos : 0 < min β₀ c := lt_min hβ₀_pos hc
  calc
    ∑ k ∈ Finset.range K, Real.exp (-Real.sqrt (β₀ + c * (k : ℝ)))
      ≤ ∑ k ∈ Finset.range K, (24 / (min β₀ c) ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) :=
        Finset.sum_le_sum fun k _ => exp_neg_sqrt_linear_le hβ₀_pos hc k
    _ = (24 / (min β₀ c) ^ 2) * ∑ k ∈ Finset.range K, (1 / ((k : ℝ) + 1) ^ 2) := by
        rw [← Finset.mul_sum]
    _ ≤ (24 / (min β₀ c) ^ 2) * 2 :=
        mul_le_mul_of_nonneg_left (sum_range_inv_succ_sq_le_two K) (by positivity)
    _ = 48 / (min β₀ c) ^ 2 := by ring

/-- **Derived Unconditional Summability of Stretched-Exponential Multiscale Large-Field Weights:**
    proved directly from `sum_range_exp_neg_sqrt_le` without assuming summability. -/
theorem summable_exp_neg_sqrt_linear {β₀ c : ℝ} (hβ₀ : 1 ≤ β₀) (hc : 0 < c) :
    Summable (fun k : ℕ => Real.exp (-Real.sqrt (β₀ + c * (k : ℝ)))) :=
  summable_of_sum_range_le (fun _ => (Real.exp_pos _).le) (sum_range_exp_neg_sqrt_le hβ₀ hc)

/-- **Derived Infinite-Scale Multiscale Large-Field Ceiling (`tsum`):**
    `∑' k, Real.exp (-Real.sqrt (β₀ + c * k)) ≤ 48 / (min β₀ c) ^ 2`. -/
theorem tsum_exp_neg_sqrt_linear_le {β₀ c : ℝ} (hβ₀ : 1 ≤ β₀) (hc : 0 < c) :
    ∑' k : ℕ, Real.exp (-Real.sqrt (β₀ + c * (k : ℝ))) ≤ 48 / (min β₀ c) ^ 2 :=
  (summable_exp_neg_sqrt_linear hβ₀ hc).tsum_le_of_sum_range_le (sum_range_exp_neg_sqrt_le hβ₀ hc)

/-- **Derived Multiscale Large-Field Summability Along Any Asymptotically Free Coupling Sequence `β_k`:**
    if `β : ℕ → ℝ` satisfies `β₀ + c * k ≤ β k` (`β₀ ≥ 1`, `c > 0`) and `ε_k = balabanThreshold (β k)`,
    then the Peierls suppression weights `exp(-β_k ε_k²)` are unconditionally summable and satisfy
    the scale-uniform closed-form ceiling `48 / (min β₀ c) ^ 2` for every finite RG depth `K` and
    in the infinite-scale limit `K → ∞`. -/
theorem multiscale_balaban_largeField_summable
    (β : ℕ → ℝ) {β₀ c : ℝ} (hβ₀ : 1 ≤ β₀) (hc : 0 < c)
    (haf : ∀ k : ℕ, β₀ + c * (k : ℝ) ≤ β k) :
    Summable (fun k : ℕ => Real.exp (-(β k * (balabanThreshold (β k)) ^ 2))) ∧
    (∀ K : ℕ, ∑ k ∈ Finset.range K, Real.exp (-(β k * (balabanThreshold (β k)) ^ 2)) ≤
      48 / (min β₀ c) ^ 2) ∧
    (∑' k : ℕ, Real.exp (-(β k * (balabanThreshold (β k)) ^ 2)) ≤
      48 / (min β₀ c) ^ 2) := by
  have hle_pt : ∀ k : ℕ,
      Real.exp (-(β k * (balabanThreshold (β k)) ^ 2)) ≤
        Real.exp (-Real.sqrt (β₀ + c * (k : ℝ))) := by
    intro k
    have hlin_pos : 0 < β₀ + c * (k : ℝ) := by positivity
    have hβk_pos : 0 < β k := lt_of_lt_of_le hlin_pos (haf k)
    rw [mul_balabanThreshold_sq hβk_pos]
    exact Real.exp_le_exp.mpr (neg_le_neg (Real.sqrt_le_sqrt (haf k)))
  have hpart : ∀ K : ℕ,
      ∑ k ∈ Finset.range K, Real.exp (-(β k * (balabanThreshold (β k)) ^ 2)) ≤
        48 / (min β₀ c) ^ 2 := fun K =>
    le_trans (Finset.sum_le_sum fun k _ => hle_pt k) (sum_range_exp_neg_sqrt_le hβ₀ hc K)
  have hsum : Summable (fun k : ℕ => Real.exp (-(β k * (balabanThreshold (β k)) ^ 2))) :=
    summable_of_sum_range_le (fun _ => (Real.exp_pos _).le) hpart
  exact ⟨hsum, hpart, hsum.tsum_le_of_sum_range_le hpart⟩

/-- **UV-to-IR Reversed Finite-Scale Multiscale Large-Field Ceiling:**
    when indexing `K` RG scales from UV (`k = 0`) down to IR (`k = K - 1`) with
    `β_k ≥ β_min + c * (K - 1 - k)` (`β_min ≥ 1`, `c > 0`), the total large-field
    error sum across all `K` scales obeys the exact same `K`-independent ceiling
    `48 / (min β_min c) ^ 2`. -/
theorem multiscale_balaban_largeField_uv_to_ir_le
    (K : ℕ) (β : ℕ → ℝ) {β_min c : ℝ} (hβ_min : 1 ≤ β_min) (hc : 0 < c)
    (haf : ∀ k < K, β_min + c * ((K - 1 - k : ℕ) : ℝ) ≤ β k) :
    ∑ k ∈ Finset.range K, Real.exp (-(β k * (balabanThreshold (β k)) ^ 2)) ≤
      48 / (min β_min c) ^ 2 := by
  have hle_pt : ∀ k ∈ Finset.range K,
      Real.exp (-(β k * (balabanThreshold (β k)) ^ 2)) ≤
        Real.exp (-Real.sqrt (β_min + c * ((K - 1 - k : ℕ) : ℝ))) := by
    intro k hk
    have hklt : k < K := Finset.mem_range.mp hk
    have hlin_pos : 0 < β_min + c * ((K - 1 - k : ℕ) : ℝ) := by positivity
    have hβk_pos : 0 < β k := lt_of_lt_of_le hlin_pos (haf k hklt)
    rw [mul_balabanThreshold_sq hβk_pos]
    exact Real.exp_le_exp.mpr (neg_le_neg (Real.sqrt_le_sqrt (haf k hklt)))
  have hrev :
      ∑ k ∈ Finset.range K, Real.exp (-Real.sqrt (β_min + c * ((K - 1 - k : ℕ) : ℝ))) =
        ∑ j ∈ Finset.range K, Real.exp (-Real.sqrt (β_min + c * (j : ℝ))) := by
    refine Finset.sum_nbij' (fun k => K - 1 - k) (fun j => K - 1 - j) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have := Finset.mem_range.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro j hj
      have := Finset.mem_range.mp hj
      exact Finset.mem_range.mpr (by omega)
    · intro k hk
      have := Finset.mem_range.mp hk; omega
    · intro j hj
      have := Finset.mem_range.mp hj; omega
    · intro k _
      rfl
  calc
    ∑ k ∈ Finset.range K, Real.exp (-(β k * (balabanThreshold (β k)) ^ 2))
      ≤ ∑ k ∈ Finset.range K, Real.exp (-Real.sqrt (β_min + c * ((K - 1 - k : ℕ) : ℝ))) :=
        Finset.sum_le_sum hle_pt
    _ = ∑ j ∈ Finset.range K, Real.exp (-Real.sqrt (β_min + c * (j : ℝ))) := hrev
    _ ≤ 48 / (min β_min c) ^ 2 := sum_range_exp_neg_sqrt_le hβ_min hc K

end MultiscaleSummability

end MathIR.YM.BalabanMultiscaleSmallLargeFieldPartition

#print axioms MathIR.YM.BalabanMultiscaleSmallLargeFieldPartition.smallFieldInd_gaugeTransform
#print axioms MathIR.YM.BalabanMultiscaleSmallLargeFieldPartition.regionInd_gaugeTransform
#print axioms MathIR.YM.BalabanMultiscaleSmallLargeFieldPartition.balaban_unity_partition
#print axioms MathIR.YM.BalabanMultiscaleSmallLargeFieldPartition.wilsonExpect_balaban_partition
#print axioms MathIR.YM.BalabanMultiscaleSmallLargeFieldPartition.wilsonAction_le_of_regionInd_ne_zero
#print axioms MathIR.YM.BalabanMultiscaleSmallLargeFieldPartition.wilsonExpect_regionInd_peierls_bound
#print axioms MathIR.YM.BalabanMultiscaleSmallLargeFieldPartition.wilsonZ_ge_of_smallFieldBall
#print axioms MathIR.YM.BalabanMultiscaleSmallLargeFieldPartition.wilsonExpect_regionInd_peierls_sharp
#print axioms MathIR.YM.BalabanMultiscaleSmallLargeFieldPartition.wilsonExpect_single_large_plaq_peierls_sharp
#print axioms MathIR.YM.BalabanMultiscaleSmallLargeFieldPartition.wilsonExpect_regionInd_div_ref_le
#print axioms MathIR.YM.BalabanMultiscaleSmallLargeFieldPartition.wilsonExpect_largeField_tail_geometric_bound
#print axioms MathIR.YM.BalabanMultiscaleSmallLargeFieldPartition.wilsonExpect_largeField_tail_chernoff_bound
#print axioms MathIR.YM.BalabanMultiscaleSmallLargeFieldPartition.summable_exp_neg_sqrt_linear
#print axioms MathIR.YM.BalabanMultiscaleSmallLargeFieldPartition.multiscale_balaban_largeField_summable
#print axioms MathIR.YM.BalabanMultiscaleSmallLargeFieldPartition.multiscale_balaban_largeField_uv_to_ir_le
