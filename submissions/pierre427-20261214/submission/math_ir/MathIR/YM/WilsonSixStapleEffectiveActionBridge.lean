/-
  MathIR/YM/WilsonSixStapleEffectiveActionBridge.lean
  ---------------------------------------------------
  Actual Finite-Volume 4D `SU(2)` Wilson Lattice Gauge Action, Exact Integrated-Out
  Six-Staple / Cluster Effective Potential `V_eff = V_elem + R_Λ`, Exact Bulk
  Cancellation, and Volume-Uniform Holley–Stroock Poincaré & Log-Sobolev
  Inequalities for the Physical Cluster Marginal (Lean 4.32.0).

  Mathematical scope (exploratory_research — Constructive Yang–Mills Priority B):
    Works directly on the actual finite-volume 4D `SU(2)` Wilson lattice gauge
    Boltzmann weight `exp ((β / 2) * ∑_{p ∈ P} ReTr (U_p))` with `SU(2) ≅ S³`
    unit quaternions (no `Q8`, no independent-staple substitution, no rational
    moment proxy):

    1. **Exact `SU(2) ≅ S³` Unit Quaternion Group:**
       - `SU2Elem`: unit sphere `q₀² + q₁² + q₂² + q₃² = 1` in `Fin 4 → ℝ`.
       - `su2One`, `su2Mul`, `su2Inv` with exact group axioms (`su2Mul_assoc`,
         `su2One_mul`, `su2Mul_one`, `su2Inv_mul_cancel`, `su2Mul_inv_cancel`),
         half-trace `halfTr q = q 0`, `reTr q = 2 * halfTr q`, sharp trace
         bounds `|halfTr q| ≤ 1`, and cyclic/conjugation invariance
         (`halfTr_mul_comm`, `halfTr_conj`).

    2. **Actual Finite-Volume 4D `SU(2)` Wilson Action & Cluster Partition:**
       - `OrientedLink`, `Plaquette`, `plaqHol`: exact 4-link oriented plaquette
         holonomy `U_{e0} U_{e1} U_{e2} U_{e3}` in `SU(2)`.
       - `wilsonAction β plaq P U = (β / 2) * ∑ p ∈ P, reTr (plaqHol U (plaq p))`
         with `wilsonAction_eq_halfTr` and `abs_wilsonAction_le`.
       - Exact canonical partition of any finite plaquette set `P` on
         `L_int ⊕ L_ext` into interior plaquettes `P_int`, boundary plaquettes
         `P_bdy`, and bulk plaquettes `P_bulk`, proving pairwise disjointness,
         `wilsonAction_cluster_decomp`, exact independence of `P_int` from
         `U_ext`, and exact independence of `P_bulk` from `U_int`.

    3. **Exact Integrated-Out Effective Potential & Volume-Uniform Oscillation:**
       - `extPartitionFn`, `bulkPartitionFn`, `elemPotential`,
         `residualPotential`, `normalizedResidualPotential`, `effectivePotential`:
         integrating out `U_ext` against any probability measure `μ_ext` yields
         `V_eff(U_int) = V_elem(U_int) + R_Λ(U_int)` with exact marginal weight
         identity `exp (-V_eff U_int) = ∫ exp (S_W (U_int, U_ext)) ∂μ_ext`.
       - **Exact Bulk Cancellation (`extPartitionFn_bounds`):**
         `exp (-|β| * |P_bdy|) * Z_bulk ≤ Z_ext(U_int) ≤ exp (|β| * |P_bdy|) * Z_bulk`.
       - **Exact Volume-Uniform Boundary Oscillation Bound
         (`residualPotential_osc_le`):**
         `∀ U₁ U₂, |R_Λ U₁ - R_Λ U₂| ≤ 2 * |β| * (P_bdy.card : ℝ)`,
         completely independent of `P_bulk.card` (uniform in lattice volume `|Λ|`).
       - **Volume-Uniform Cluster Marginal Poincaré & Log-Sobolev Inequalities
         (`wilson_cluster_marginal_poincare`, `wilson_cluster_marginal_lsi`):**
         plugging directly into `CoarseBlockHolleyStroock.holley_stroock_poincare`
         and `holley_stroock_lsi` yields explicit constants
         `C_base * exp (2 * |β| * (P_int.card + P_bdy.card))` and
         `C_LSI * exp (2 * |β| * (P_int.card + P_bdy.card))`, completely
         independent of `P_bulk.card`, plus the concrete 4D single-link 6-staple
         specialization `C_base * exp (12 * |β|)`.

  what_it_does_not_establish:
    - Does not construct the single-link Bakry–Émery / Ricci-curvature Poincaré
      or Log-Sobolev constant `C_base` / `C_LSI` on the Riemannian manifold
      `S³ ≅ SU(2)` (taken as an explicit input `hPoincare` / `hLSI` for `μ_int`).
    - Does not derive sharper gradient / mixed-Hessian / connected-cluster
      bounds on `R_Λ` that shrink with the intermediate-coupling error budget
      `≈ 0.028` (the universal Holley–Stroock oscillation bound
      `2 * |β| * |P_bdy|` holds for all `β ∈ ℝ` and all volumes `|Λ|` without
      small-coupling assumptions, but grows linearly in `|β| * |P_bdy|`).
    - Does not prove the continuum limit (`a → 0`), infinite-volume Dobrushin
      contraction at arbitrary coupling, Osterwalder–Schrader reflection
      positivity, or the 4D Yang–Mills mass gap.
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import MathIR.YM.CoarseBlockHolleyStroockBridge

open scoped BigOperators
open MeasureTheory
open MathIR.YM.CoarseBlockHolleyStroock

namespace MathIR.YM.WilsonSixStapleEffectiveAction

-- ============================================================================
-- 1. Exact SU(2) ≅ S³ Unit Quaternion Group Construction
-- ============================================================================

section SU2Group

/-- An element of `SU(2) ≅ S³`, represented as a unit quaternion
    `q = (q₀, q₁, q₂, q₃) ∈ ℝ⁴` with `q₀² + q₁² + q₂² + q₃² = 1`. -/
abbrev SU2Elem : Type :=
  { q : Fin 4 → ℝ // q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 }

/-- Identity element `1 ∈ SU(2)`. -/
def su2One : SU2Elem :=
  ⟨![1, 0, 0, 0], by
    change (1 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 = 1
    norm_num⟩

/-- Exact Hamilton quaternion multiplication on `SU(2) ≅ S³`. -/
def su2Mul (a b : SU2Elem) : SU2Elem :=
  ⟨fun i =>
    match i with
    | ⟨0, _⟩ => a.1 0 * b.1 0 - a.1 1 * b.1 1 - a.1 2 * b.1 2 - a.1 3 * b.1 3
    | ⟨1, _⟩ => a.1 0 * b.1 1 + a.1 1 * b.1 0 + a.1 2 * b.1 3 - a.1 3 * b.1 2
    | ⟨2, _⟩ => a.1 0 * b.1 2 - a.1 1 * b.1 3 + a.1 2 * b.1 0 + a.1 3 * b.1 1
    | ⟨3, _⟩ => a.1 0 * b.1 3 + a.1 1 * b.1 2 - a.1 2 * b.1 1 + a.1 3 * b.1 0,
   by
    have ha := a.2
    have hb := b.2
    have hid :
        (a.1 0 * b.1 0 - a.1 1 * b.1 1 - a.1 2 * b.1 2 - a.1 3 * b.1 3) ^ 2 +
        (a.1 0 * b.1 1 + a.1 1 * b.1 0 + a.1 2 * b.1 3 - a.1 3 * b.1 2) ^ 2 +
        (a.1 0 * b.1 2 - a.1 1 * b.1 3 + a.1 2 * b.1 0 + a.1 3 * b.1 1) ^ 2 +
        (a.1 0 * b.1 3 + a.1 1 * b.1 2 - a.1 2 * b.1 1 + a.1 3 * b.1 0) ^ 2 =
        (a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 + a.1 3 ^ 2) *
        (b.1 0 ^ 2 + b.1 1 ^ 2 + b.1 2 ^ 2 + b.1 3 ^ 2) := by ring
    dsimp only
    rw [hid, ha, hb, mul_one]⟩

/-- Exact quaternion inverse (conjugate) on `SU(2) ≅ S³`. -/
def su2Inv (a : SU2Elem) : SU2Elem :=
  ⟨fun i =>
    match i with
    | ⟨0, _⟩ => a.1 0
    | ⟨1, _⟩ => -a.1 1
    | ⟨2, _⟩ => -a.1 2
    | ⟨3, _⟩ => -a.1 3,
   by
    have ha := a.2
    dsimp only
    linarith [ha]⟩

lemma su2Mul_assoc (a b c : SU2Elem) :
    su2Mul (su2Mul a b) c = su2Mul a (su2Mul b c) := by
  apply Subtype.ext
  funext i
  fin_cases i <;> dsimp only [su2Mul] <;> ring

lemma su2One_mul (a : SU2Elem) : su2Mul su2One a = a := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [su2Mul, su2One]

lemma su2Mul_one (a : SU2Elem) : su2Mul a su2One = a := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [su2Mul, su2One]

lemma su2Inv_mul_cancel (a : SU2Elem) : su2Mul (su2Inv a) a = su2One := by
  apply Subtype.ext
  funext i
  fin_cases i
  · simp [su2Mul, su2Inv, su2One]
    nlinarith [a.2]
  · simp [su2Mul, su2Inv, su2One]; ring
  · simp [su2Mul, su2Inv, su2One]; ring
  · simp [su2Mul, su2Inv, su2One]; ring

lemma su2Mul_inv_cancel (a : SU2Elem) : su2Mul a (su2Inv a) = su2One := by
  apply Subtype.ext
  funext i
  fin_cases i
  · simp [su2Mul, su2Inv, su2One]
    nlinarith [a.2]
  · simp [su2Mul, su2Inv, su2One]; ring
  · simp [su2Mul, su2Inv, su2One]; ring
  · simp [su2Mul, su2Inv, su2One]; ring

/-- Normalized half-trace `(1 / 2) * ReTr(q) = q₀` on `SU(2) ≅ S³`. -/
def halfTr (q : SU2Elem) : ℝ := q.1 0

/-- Real trace `ReTr(q) = 2 * q₀` of the fundamental 2×2 `SU(2)` matrix representation. -/
def reTr (q : SU2Elem) : ℝ := 2 * halfTr q

lemma reTr_eq_two_mul_halfTr (q : SU2Elem) : reTr q = 2 * halfTr q := rfl

lemma halfTr_sq_le_one (q : SU2Elem) : (halfTr q) ^ 2 ≤ 1 := by
  unfold halfTr
  have hq := q.2
  nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2), sq_nonneg (q.1 3)]

/-- Sharp trace bound `|halfTr q| ≤ 1` for all `q ∈ SU(2)`. -/
theorem abs_halfTr_le_one (q : SU2Elem) : |halfTr q| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith [halfTr_sq_le_one q]

lemma neg_one_le_halfTr (q : SU2Elem) : -1 ≤ halfTr q :=
  (abs_le.mp (abs_halfTr_le_one q)).1

lemma halfTr_le_one (q : SU2Elem) : halfTr q ≤ 1 :=
  (abs_le.mp (abs_halfTr_le_one q)).2

lemma halfTr_inv (q : SU2Elem) : halfTr (su2Inv q) = halfTr q := rfl

/-- Cyclic invariance of the `SU(2)` half-trace: `halfTr (a b) = halfTr (b a)`. -/
theorem halfTr_mul_comm (a b : SU2Elem) :
    halfTr (su2Mul a b) = halfTr (su2Mul b a) := by
  unfold halfTr su2Mul
  dsimp only
  ring

/-- Gauge invariance of the `SU(2)` half-trace under conjugation:
    `halfTr (g q g⁻¹) = halfTr q`. -/
theorem halfTr_conj (g q : SU2Elem) :
    halfTr (su2Mul (su2Mul g q) (su2Inv g)) = halfTr q := by
  rw [halfTr_mul_comm, ← su2Mul_assoc, su2Inv_mul_cancel, su2One_mul]

end SU2Group

-- ============================================================================
-- 2. Finite-Volume 4D Wilson Action & Cluster / Boundary / Bulk Partition
-- ============================================================================

section WilsonAction

/-- An oriented link incidence `(link, forward)` on a link set `L`. -/
structure OrientedLink (L : Type*) where
  link : L
  forward : Bool

/-- Evaluate an oriented link incidence under a gauge configuration `U : L → SU2Elem`. -/
def evalOriented {L : Type*} (U : L → SU2Elem) (e : OrientedLink L) : SU2Elem :=
  if e.forward then U e.link else su2Inv (U e.link)

/-- An elementary 4-link plaquette on a lattice with link set `L`. -/
structure Plaquette (L : Type*) where
  e0 : OrientedLink L
  e1 : OrientedLink L
  e2 : OrientedLink L
  e3 : OrientedLink L

/-- Exact `SU(2)` plaquette holonomy `U_p = U_{e0} U_{e1} U_{e2} U_{e3}`. -/
def plaqHol {L : Type*} (U : L → SU2Elem) (p : Plaquette L) : SU2Elem :=
  su2Mul (su2Mul (su2Mul (evalOriented U p.e0) (evalOriented U p.e1))
    (evalOriented U p.e2)) (evalOriented U p.e3)

/-- Finite-volume 4D `SU(2)` Wilson action on a finite plaquette set `P`:
    `S_W(β, P, U) = (β / 2) * ∑_{p ∈ P} ReTr (U_p)`. -/
noncomputable def wilsonAction {L ι : Type*} (β : ℝ) (plaq : ι → Plaquette L)
    (P : Finset ι) (U : L → SU2Elem) : ℝ :=
  (β / 2) * ∑ p ∈ P, reTr (plaqHol U (plaq p))

/-- Exact equivalence `S_W(β, P, U) = β * ∑_{p ∈ P} halfTr (U_p)`. -/
theorem wilsonAction_eq_halfTr {L ι : Type*} (β : ℝ) (plaq : ι → Plaquette L)
    (P : Finset ι) (U : L → SU2Elem) :
    wilsonAction β plaq P U = β * ∑ p ∈ P, halfTr (plaqHol U (plaq p)) := by
  unfold wilsonAction reTr
  rw [← Finset.mul_sum]
  ring

/-- Uniform pointwise bound `|S_W(β, P, U)| ≤ |β| * |P|`. -/
theorem abs_wilsonAction_le {L ι : Type*} (β : ℝ) (plaq : ι → Plaquette L)
    (P : Finset ι) (U : L → SU2Elem) :
    |wilsonAction β plaq P U| ≤ |β| * (P.card : ℝ) := by
  rw [wilsonAction_eq_halfTr, abs_mul]
  have hsum : |∑ p ∈ P, halfTr (plaqHol U (plaq p))| ≤ (P.card : ℝ) := by
    calc
      |∑ p ∈ P, halfTr (plaqHol U (plaq p))|
          ≤ ∑ p ∈ P, |halfTr (plaqHol U (plaq p))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ P, (1 : ℝ) := Finset.sum_le_sum fun p _ => abs_halfTr_le_one _
      _ = (P.card : ℝ) := by simp
  exact mul_le_mul_of_nonneg_left hsum (abs_nonneg β)

lemma wilsonAction_bounds {L ι : Type*} (β : ℝ) (plaq : ι → Plaquette L)
    (P : Finset ι) (U : L → SU2Elem) :
    -(|β| * (P.card : ℝ)) ≤ wilsonAction β plaq P U ∧
      wilsonAction β plaq P U ≤ |β| * (P.card : ℝ) :=
  abs_le.mp (abs_wilsonAction_le β plaq P U)

lemma wilsonAction_union_disjoint {L ι : Type*} [DecidableEq ι]
    (β : ℝ) (plaq : ι → Plaquette L) {P₁ P₂ : Finset ι}
    (hdisj : Disjoint P₁ P₂) (U : L → SU2Elem) :
    wilsonAction β plaq (P₁ ∪ P₂) U =
      wilsonAction β plaq P₁ U + wilsonAction β plaq P₂ U := by
  rw [wilsonAction_eq_halfTr, wilsonAction_eq_halfTr, wilsonAction_eq_halfTr,
    Finset.sum_union hdisj, mul_add]

-- ----------------------------------------------------------------------------
-- Canonical Cluster / Boundary / Bulk Partition on `L_int ⊕ L_ext`
-- ----------------------------------------------------------------------------

/-- A plaquette on `L_int ⊕ L_ext` is strictly interior if all 4 of its links lie in `L_int`. -/
def isIntPlaq {L_int L_ext : Type*} (p : Plaquette (L_int ⊕ L_ext)) : Bool :=
  p.e0.link.isLeft && p.e1.link.isLeft && p.e2.link.isLeft && p.e3.link.isLeft

/-- A plaquette on `L_int ⊕ L_ext` is strictly bulk if all 4 of its links lie in `L_ext`. -/
def isBulkPlaq {L_int L_ext : Type*} (p : Plaquette (L_int ⊕ L_ext)) : Bool :=
  p.e0.link.isRight && p.e1.link.isRight && p.e2.link.isRight && p.e3.link.isRight

/-- A plaquette on `L_int ⊕ L_ext` is a boundary plaquette if it touches both `L_int` and `L_ext`
    (i.e. neither strictly interior nor strictly bulk). -/
def isBdyPlaq {L_int L_ext : Type*} (p : Plaquette (L_int ⊕ L_ext)) : Bool :=
  !(isIntPlaq p) && !(isBulkPlaq p)

/-- Interior plaquette subset `P_int ⊆ P`. -/
def intPlaqs {L_int L_ext ι : Type*} (plaq : ι → Plaquette (L_int ⊕ L_ext))
    (P : Finset ι) : Finset ι :=
  P.filter (fun p => isIntPlaq (plaq p))

/-- Boundary plaquette subset `P_bdy ⊆ P`. -/
def bdyPlaqs {L_int L_ext ι : Type*} (plaq : ι → Plaquette (L_int ⊕ L_ext))
    (P : Finset ι) : Finset ι :=
  P.filter (fun p => isBdyPlaq (plaq p))

/-- Bulk plaquette subset `P_bulk ⊆ P`. -/
def bulkPlaqs {L_int L_ext ι : Type*} (plaq : ι → Plaquette (L_int ⊕ L_ext))
    (P : Finset ι) : Finset ι :=
  P.filter (fun p => isBulkPlaq (plaq p))

lemma isIntPlaq_and_isBulkPlaq_false {L_int L_ext : Type*}
    (p : Plaquette (L_int ⊕ L_ext)) :
    ¬(isIntPlaq p = true ∧ isBulkPlaq p = true) := by
  rintro ⟨hi, hb⟩
  unfold isIntPlaq at hi
  unfold isBulkPlaq at hb
  simp only [Bool.and_eq_true] at hi hb
  cases h0 : p.e0.link <;> simp [h0] at hi hb

lemma evalOriented_elim_left {L_int L_ext : Type*}
    (U_int : L_int → SU2Elem) (U_ext U_ext' : L_ext → SU2Elem)
    (e : OrientedLink (L_int ⊕ L_ext)) (hl : e.link.isLeft = true) :
    evalOriented (Sum.elim U_int U_ext) e = evalOriented (Sum.elim U_int U_ext') e := by
  unfold evalOriented
  cases h : e.link with
  | inl i => simp
  | inr j => simp [h] at hl

lemma evalOriented_elim_right {L_int L_ext : Type*}
    (U_int U_int' : L_int → SU2Elem) (U_ext : L_ext → SU2Elem)
    (e : OrientedLink (L_int ⊕ L_ext)) (hr : e.link.isRight = true) :
    evalOriented (Sum.elim U_int U_ext) e = evalOriented (Sum.elim U_int' U_ext) e := by
  unfold evalOriented
  cases h : e.link with
  | inl i => simp [h] at hr
  | inr j => simp

/-- Exact independence of an interior plaquette's holonomy from exterior links `U_ext`. -/
lemma plaqHol_int_indep_ext {L_int L_ext : Type*}
    (U_int : L_int → SU2Elem) (U_ext U_ext' : L_ext → SU2Elem)
    (p : Plaquette (L_int ⊕ L_ext)) (hp : isIntPlaq p = true) :
    plaqHol (Sum.elim U_int U_ext) p = plaqHol (Sum.elim U_int U_ext') p := by
  unfold isIntPlaq at hp
  simp only [Bool.and_eq_true] at hp
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hp
  unfold plaqHol
  rw [evalOriented_elim_left U_int U_ext U_ext' p.e0 h0,
      evalOriented_elim_left U_int U_ext U_ext' p.e1 h1,
      evalOriented_elim_left U_int U_ext U_ext' p.e2 h2,
      evalOriented_elim_left U_int U_ext U_ext' p.e3 h3]

/-- Exact independence of a bulk plaquette's holonomy from interior links `U_int`. -/
lemma plaqHol_bulk_indep_int {L_int L_ext : Type*}
    (U_int U_int' : L_int → SU2Elem) (U_ext : L_ext → SU2Elem)
    (p : Plaquette (L_int ⊕ L_ext)) (hp : isBulkPlaq p = true) :
    plaqHol (Sum.elim U_int U_ext) p = plaqHol (Sum.elim U_int' U_ext) p := by
  unfold isBulkPlaq at hp
  simp only [Bool.and_eq_true] at hp
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hp
  unfold plaqHol
  rw [evalOriented_elim_right U_int U_int' U_ext p.e0 h0,
      evalOriented_elim_right U_int U_int' U_ext p.e1 h1,
      evalOriented_elim_right U_int U_int' U_ext p.e2 h2,
      evalOriented_elim_right U_int U_int' U_ext p.e3 h3]

/-- Exact independence of the interior Wilson action from exterior links `U_ext`. -/
theorem wilsonAction_int_indep_ext {L_int L_ext ι : Type*}
    (β : ℝ) (plaq : ι → Plaquette (L_int ⊕ L_ext)) (P : Finset ι)
    (U_int : L_int → SU2Elem) (U_ext U_ext' : L_ext → SU2Elem) :
    wilsonAction β plaq (intPlaqs plaq P) (Sum.elim U_int U_ext) =
      wilsonAction β plaq (intPlaqs plaq P) (Sum.elim U_int U_ext') := by
  rw [wilsonAction_eq_halfTr, wilsonAction_eq_halfTr]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hint : isIntPlaq (plaq p) = true := (Finset.mem_filter.mp hp).2
  rw [plaqHol_int_indep_ext U_int U_ext U_ext' (plaq p) hint]

/-- Exact independence of the bulk Wilson action from interior links `U_int`. -/
theorem wilsonAction_bulk_indep_int {L_int L_ext ι : Type*}
    (β : ℝ) (plaq : ι → Plaquette (L_int ⊕ L_ext)) (P : Finset ι)
    (U_int U_int' : L_int → SU2Elem) (U_ext : L_ext → SU2Elem) :
    wilsonAction β plaq (bulkPlaqs plaq P) (Sum.elim U_int U_ext) =
      wilsonAction β plaq (bulkPlaqs plaq P) (Sum.elim U_int' U_ext) := by
  rw [wilsonAction_eq_halfTr, wilsonAction_eq_halfTr]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hbulk : isBulkPlaq (plaq p) = true := (Finset.mem_filter.mp hp).2
  rw [plaqHol_bulk_indep_int U_int U_int' U_ext (plaq p) hbulk]

/-- Exact additive decomposition of the full 4D `SU(2)` Wilson action into
    interior, boundary, and bulk contributions:
    `S_W(P) = S_W(P_int) + S_W(P_bdy) + S_W(P_bulk)`. -/
theorem wilsonAction_cluster_decomp {L_int L_ext ι : Type*} [DecidableEq ι]
    (β : ℝ) (plaq : ι → Plaquette (L_int ⊕ L_ext)) (P : Finset ι)
    (U : L_int ⊕ L_ext → SU2Elem) :
    wilsonAction β plaq P U =
      wilsonAction β plaq (intPlaqs plaq P) U +
      wilsonAction β plaq (bdyPlaqs plaq P) U +
      wilsonAction β plaq (bulkPlaqs plaq P) U := by
  have hdisj_ib : Disjoint (intPlaqs plaq P) (bdyPlaqs plaq P) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    unfold isBdyPlaq at h2
    simp [h1] at h2
  have hdisj_ib_k : Disjoint (intPlaqs plaq P ∪ bdyPlaqs plaq P) (bulkPlaqs plaq P) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hbulk := (Finset.mem_filter.mp hp2).2
    rcases Finset.mem_union.mp hp1 with hp_int | hp_bdy
    · exact isIntPlaq_and_isBulkPlaq_false (plaq p) ⟨(Finset.mem_filter.mp hp_int).2, hbulk⟩
    · have hbdy := (Finset.mem_filter.mp hp_bdy).2
      unfold isBdyPlaq at hbdy
      simp [hbulk] at hbdy
  have hunion : (intPlaqs plaq P ∪ bdyPlaqs plaq P) ∪ bulkPlaqs plaq P = P := by
    ext p
    simp only [Finset.mem_union, intPlaqs, bdyPlaqs, bulkPlaqs, Finset.mem_filter, isBdyPlaq]
    constructor
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    · intro hp
      cases hi : isIntPlaq (plaq p) <;> cases hb : isBulkPlaq (plaq p) <;> simp [hp]
  calc
    wilsonAction β plaq P U
        = wilsonAction β plaq ((intPlaqs plaq P ∪ bdyPlaqs plaq P) ∪ bulkPlaqs plaq P) U := by
          rw [hunion]
    _ = wilsonAction β plaq (intPlaqs plaq P ∪ bdyPlaqs plaq P) U +
          wilsonAction β plaq (bulkPlaqs plaq P) U :=
          wilsonAction_union_disjoint β plaq hdisj_ib_k U
    _ = wilsonAction β plaq (intPlaqs plaq P) U +
          wilsonAction β plaq (bdyPlaqs plaq P) U +
          wilsonAction β plaq (bulkPlaqs plaq P) U := by
          rw [wilsonAction_union_disjoint β plaq hdisj_ib U]

end WilsonAction

-- ============================================================================
-- 3. Integrated-Out Effective Potential, Bulk Cancellation & Uniform Bounds
-- ============================================================================

section EffectiveAction

variable {L_int L_ext ι : Type*}
variable [MeasurableSpace (L_ext → SU2Elem)]

/-- Elementary (interior-only) potential `V_elem(U_int) = -S_W(β, P_int, (U_int, 1))`. -/
noncomputable def elemPotential (β : ℝ) (plaq : ι → Plaquette (L_int ⊕ L_ext)) (P : Finset ι)
    (U_int : L_int → SU2Elem) : ℝ :=
  -wilsonAction β plaq (intPlaqs plaq P) (Sum.elim U_int (fun _ => su2One))

/-- Pure bulk Wilson action `S_bulk(U_ext) = S_W(β, P_bulk, (1, U_ext))`,
    manifestly independent of `U_int`. -/
noncomputable def bulkAction (β : ℝ) (plaq : ι → Plaquette (L_int ⊕ L_ext)) (P : Finset ι)
    (U_ext : L_ext → SU2Elem) : ℝ :=
  wilsonAction β plaq (bulkPlaqs plaq P) (Sum.elim (fun _ => su2One) U_ext)

/-- Pure bulk partition function `Z_bulk = ∫ exp (S_bulk U_ext) ∂μ_ext`,
    completely independent of `U_int`. -/
noncomputable def bulkPartitionFn (μ_ext : Measure (L_ext → SU2Elem))
    (β : ℝ) (plaq : ι → Plaquette (L_int ⊕ L_ext)) (P : Finset ι) : ℝ :=
  ∫ U_ext, Real.exp (bulkAction β plaq P U_ext) ∂μ_ext

/-- External partition function obtained by integrating out `U_ext` against `μ_ext`:
    `Z_ext(U_int) = ∫ exp (S_bdy(U_int, U_ext) + S_bulk(U_ext)) ∂μ_ext`. -/
noncomputable def extPartitionFn (μ_ext : Measure (L_ext → SU2Elem))
    (β : ℝ) (plaq : ι → Plaquette (L_int ⊕ L_ext)) (P : Finset ι)
    (U_int : L_int → SU2Elem) : ℝ :=
  ∫ U_ext, Real.exp
    (wilsonAction β plaq (bdyPlaqs plaq P) (Sum.elim U_int U_ext) +
     bulkAction β plaq P U_ext) ∂μ_ext

/-- Residual effective potential from integrating out the exterior lattice:
    `R_Λ(U_int) = -log Z_ext(U_int)`. -/
noncomputable def residualPotential (μ_ext : Measure (L_ext → SU2Elem))
    (β : ℝ) (plaq : ι → Plaquette (L_int ⊕ L_ext)) (P : Finset ι)
    (U_int : L_int → SU2Elem) : ℝ :=
  -Real.log (extPartitionFn μ_ext β plaq P U_int)

/-- Bulk-normalized residual effective potential
    `R̃_Λ(U_int) = -log (Z_ext(U_int) / Z_bulk)`. -/
noncomputable def normalizedResidualPotential (μ_ext : Measure (L_ext → SU2Elem))
    (β : ℝ) (plaq : ι → Plaquette (L_int ⊕ L_ext)) (P : Finset ι)
    (U_int : L_int → SU2Elem) : ℝ :=
  -Real.log (extPartitionFn μ_ext β plaq P U_int / bulkPartitionFn μ_ext β plaq P)

/-- Full integrated-out cluster effective potential:
    `V_eff(U_int) = V_elem(U_int) + R_Λ(U_int)`. -/
noncomputable def effectivePotential (μ_ext : Measure (L_ext → SU2Elem))
    (β : ℝ) (plaq : ι → Plaquette (L_int ⊕ L_ext)) (P : Finset ι)
    (U_int : L_int → SU2Elem) : ℝ :=
  elemPotential β plaq P U_int + residualPotential μ_ext β plaq P U_int

lemma integrable_exp_bulkAction (μ_ext : Measure (L_ext → SU2Elem)) [IsProbabilityMeasure μ_ext]
    (β : ℝ) (plaq : ι → Plaquette (L_int ⊕ L_ext)) (P : Finset ι)
    (hbulk_meas : AEStronglyMeasurable (bulkAction β plaq P) μ_ext) :
    Integrable (fun U_ext => Real.exp (bulkAction β plaq P U_ext)) μ_ext := by
  have hmeas : AEStronglyMeasurable (fun U_ext => Real.exp (bulkAction β plaq P U_ext)) μ_ext :=
    Real.continuous_exp.comp_aestronglyMeasurable hbulk_meas
  refine (integrable_const (Real.exp (|β| * ((bulkPlaqs plaq P).card : ℝ)))).mono' hmeas
    (Filter.Eventually.of_forall fun U_ext => ?_)
  rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
  exact Real.exp_le_exp.mpr (wilsonAction_bounds β plaq (bulkPlaqs plaq P) _).2

lemma integrable_exp_bdy_add_bulk (μ_ext : Measure (L_ext → SU2Elem)) [IsProbabilityMeasure μ_ext]
    (β : ℝ) (plaq : ι → Plaquette (L_int ⊕ L_ext)) (P : Finset ι)
    (U_int : L_int → SU2Elem)
    (hbdy_meas : AEStronglyMeasurable
      (fun U_ext => wilsonAction β plaq (bdyPlaqs plaq P) (Sum.elim U_int U_ext)) μ_ext)
    (hbulk_meas : AEStronglyMeasurable (bulkAction β plaq P) μ_ext) :
    Integrable (fun U_ext => Real.exp
      (wilsonAction β plaq (bdyPlaqs plaq P) (Sum.elim U_int U_ext) +
       bulkAction β plaq P U_ext)) μ_ext := by
  have hmeas : AEStronglyMeasurable (fun U_ext => Real.exp
      (wilsonAction β plaq (bdyPlaqs plaq P) (Sum.elim U_int U_ext) +
       bulkAction β plaq P U_ext)) μ_ext :=
    Real.continuous_exp.comp_aestronglyMeasurable (hbdy_meas.add hbulk_meas)
  refine (integrable_const (Real.exp (|β| * ((bdyPlaqs plaq P).card : ℝ) +
      |β| * ((bulkPlaqs plaq P).card : ℝ)))).mono' hmeas
    (Filter.Eventually.of_forall fun U_ext => ?_)
  rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
  exact Real.exp_le_exp.mpr
    (add_le_add (wilsonAction_bounds β plaq (bdyPlaqs plaq P) _).2
      (wilsonAction_bounds β plaq (bulkPlaqs plaq P) _).2)

/-- Positivity of the pure bulk partition function `0 < Z_bulk`. -/
theorem bulkPartitionFn_pos (μ_ext : Measure (L_ext → SU2Elem)) [IsProbabilityMeasure μ_ext]
    (β : ℝ) (plaq : ι → Plaquette (L_int ⊕ L_ext)) (P : Finset ι)
    (hbulk_meas : AEStronglyMeasurable (bulkAction β plaq P) μ_ext) :
    0 < bulkPartitionFn μ_ext β plaq P := by
  unfold bulkPartitionFn
  have hint := integrable_exp_bulkAction μ_ext β plaq P hbulk_meas
  have hlo : Real.exp (-(|β| * ((bulkPlaqs plaq P).card : ℝ))) ≤
      ∫ U_ext, Real.exp (bulkAction β plaq P U_ext) ∂μ_ext := by
    have h := integral_mono (integrable_const (Real.exp (-(|β| * ((bulkPlaqs plaq P).card : ℝ)))))
      hint (fun U_ext => Real.exp_le_exp.mpr (wilsonAction_bounds β plaq (bulkPlaqs plaq P) _).1)
    simpa [integral_const, probReal_univ] using h
  exact lt_of_lt_of_le (Real.exp_pos _) hlo

/-- **Exact Bulk Cancellation Theorem:**
    For every interior configuration `U_int`, the integrated-out external partition
    function `Z_ext(U_int)` is sandwiched between `exp (-|β| * |P_bdy|) * Z_bulk`
    and `exp (|β| * |P_bdy|) * Z_bulk`. -/
theorem extPartitionFn_bounds (μ_ext : Measure (L_ext → SU2Elem)) [IsProbabilityMeasure μ_ext]
    (β : ℝ) (plaq : ι → Plaquette (L_int ⊕ L_ext)) (P : Finset ι)
    (U_int : L_int → SU2Elem)
    (hbdy_meas : AEStronglyMeasurable
      (fun U_ext => wilsonAction β plaq (bdyPlaqs plaq P) (Sum.elim U_int U_ext)) μ_ext)
    (hbulk_meas : AEStronglyMeasurable (bulkAction β plaq P) μ_ext) :
    Real.exp (-(|β| * ((bdyPlaqs plaq P).card : ℝ))) * bulkPartitionFn μ_ext β plaq P ≤
      extPartitionFn μ_ext β plaq P U_int ∧
    extPartitionFn μ_ext β plaq P U_int ≤
      Real.exp (|β| * ((bdyPlaqs plaq P).card : ℝ)) * bulkPartitionFn μ_ext β plaq P := by
  have hint_bulk := integrable_exp_bulkAction μ_ext β plaq P hbulk_meas
  have hint_ext := integrable_exp_bdy_add_bulk μ_ext β plaq P U_int hbdy_meas hbulk_meas
  unfold extPartitionFn bulkPartitionFn
  constructor
  · have h := integral_mono
      (hint_bulk.const_mul (Real.exp (-(|β| * ((bdyPlaqs plaq P).card : ℝ)))))
      hint_ext fun U_ext => by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr
          (by linarith [(wilsonAction_bounds β plaq (bdyPlaqs plaq P) (Sum.elim U_int U_ext)).1])
    simpa [integral_const_mul] using h
  · have h := integral_mono hint_ext
      (hint_bulk.const_mul (Real.exp (|β| * ((bdyPlaqs plaq P).card : ℝ))))
      fun U_ext => by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr
          (by linarith [(wilsonAction_bounds β plaq (bdyPlaqs plaq P) (Sum.elim U_int U_ext)).2])
    simpa [integral_const_mul] using h

theorem extPartitionFn_pos (μ_ext : Measure (L_ext → SU2Elem)) [IsProbabilityMeasure μ_ext]
    (β : ℝ) (plaq : ι → Plaquette (L_int ⊕ L_ext)) (P : Finset ι)
    (U_int : L_int → SU2Elem)
    (hbdy_meas : AEStronglyMeasurable
      (fun U_ext => wilsonAction β plaq (bdyPlaqs plaq P) (Sum.elim U_int U_ext)) μ_ext)
    (hbulk_meas : AEStronglyMeasurable (bulkAction β plaq P) μ_ext) :
    0 < extPartitionFn μ_ext β plaq P U_int := by
  have hbulk_pos := bulkPartitionFn_pos μ_ext β plaq P hbulk_meas
  have hlo := (extPartitionFn_bounds μ_ext β plaq P U_int hbdy_meas hbulk_meas).1
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hbulk_pos) hlo

/-- **Exact Marginal Boltzmann Weight Identity:**
    `exp (-V_eff U_int)` equals the exact exterior integral of the full finite-volume
    4D `SU(2)` Wilson Boltzmann weight `exp (S_W (β, P, (U_int, U_ext)))`. -/
theorem exp_neg_effectivePotential_eq_wilson_marginal [DecidableEq ι]
    (μ_ext : Measure (L_ext → SU2Elem)) [IsProbabilityMeasure μ_ext]
    (β : ℝ) (plaq : ι → Plaquette (L_int ⊕ L_ext)) (P : Finset ι)
    (U_int : L_int → SU2Elem)
    (hbdy_meas : AEStronglyMeasurable
      (fun U_ext => wilsonAction β plaq (bdyPlaqs plaq P) (Sum.elim U_int U_ext)) μ_ext)
    (hbulk_meas : AEStronglyMeasurable (bulkAction β plaq P) μ_ext) :
    Real.exp (-effectivePotential μ_ext β plaq P U_int) =
      ∫ U_ext, Real.exp (wilsonAction β plaq P (Sum.elim U_int U_ext)) ∂μ_ext := by
  have hZ_pos := extPartitionFn_pos μ_ext β plaq P U_int hbdy_meas hbulk_meas
  unfold effectivePotential elemPotential residualPotential
  rw [neg_add, neg_neg, neg_neg, Real.exp_add, Real.exp_log hZ_pos]
  unfold extPartitionFn
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U_ext => ?_)
  dsimp only
  rw [← Real.exp_add]
  congr 1
  rw [wilsonAction_cluster_decomp β plaq P (Sum.elim U_int U_ext)]
  rw [wilsonAction_int_indep_ext β plaq P U_int (fun _ => su2One) U_ext]
  unfold bulkAction
  rw [wilsonAction_bulk_indep_int β plaq P (fun _ => su2One) U_int U_ext]
  ring

/-- **Pointwise Sandwich on the Residual Effective Potential `R_Λ`:**
    `-log Z_bulk - |β| * |P_bdy| ≤ R_Λ(U_int) ≤ -log Z_bulk + |β| * |P_bdy|`. -/
theorem residualPotential_bounds (μ_ext : Measure (L_ext → SU2Elem)) [IsProbabilityMeasure μ_ext]
    (β : ℝ) (plaq : ι → Plaquette (L_int ⊕ L_ext)) (P : Finset ι)
    (U_int : L_int → SU2Elem)
    (hbdy_meas : AEStronglyMeasurable
      (fun U_ext => wilsonAction β plaq (bdyPlaqs plaq P) (Sum.elim U_int U_ext)) μ_ext)
    (hbulk_meas : AEStronglyMeasurable (bulkAction β plaq P) μ_ext) :
    -Real.log (bulkPartitionFn μ_ext β plaq P) - |β| * ((bdyPlaqs plaq P).card : ℝ) ≤
      residualPotential μ_ext β plaq P U_int ∧
    residualPotential μ_ext β plaq P U_int ≤
      -Real.log (bulkPartitionFn μ_ext β plaq P) + |β| * ((bdyPlaqs plaq P).card : ℝ) := by
  have hbulk_pos := bulkPartitionFn_pos μ_ext β plaq P hbulk_meas
  have hZ_pos := extPartitionFn_pos μ_ext β plaq P U_int hbdy_meas hbulk_meas
  have ⟨hlo, hhi⟩ := extPartitionFn_bounds μ_ext β plaq P U_int hbdy_meas hbulk_meas
  unfold residualPotential
  constructor
  · have hlog := Real.log_le_log hZ_pos hhi
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hbulk_pos), Real.log_exp] at hlog
    linarith
  · have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hbulk_pos) hlo
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hbulk_pos), Real.log_exp] at hlog
    linarith

/-- **Exact Bulk-Normalized Residual Bound:**
    `|R̃_Λ(U_int)| ≤ |β| * |P_bdy|`, completely independent of `|P_bulk|`. -/
theorem abs_normalizedResidualPotential_le
    (μ_ext : Measure (L_ext → SU2Elem)) [IsProbabilityMeasure μ_ext]
    (β : ℝ) (plaq : ι → Plaquette (L_int ⊕ L_ext)) (P : Finset ι)
    (U_int : L_int → SU2Elem)
    (hbdy_meas : AEStronglyMeasurable
      (fun U_ext => wilsonAction β plaq (bdyPlaqs plaq P) (Sum.elim U_int U_ext)) μ_ext)
    (hbulk_meas : AEStronglyMeasurable (bulkAction β plaq P) μ_ext) :
    |normalizedResidualPotential μ_ext β plaq P U_int| ≤
      |β| * ((bdyPlaqs plaq P).card : ℝ) := by
  have hbulk_pos := bulkPartitionFn_pos μ_ext β plaq P hbulk_meas
  have hZ_pos := extPartitionFn_pos μ_ext β plaq P U_int hbdy_meas hbulk_meas
  have ⟨hlo, hhi⟩ := residualPotential_bounds μ_ext β plaq P U_int hbdy_meas hbulk_meas
  have heq : normalizedResidualPotential μ_ext β plaq P U_int =
      residualPotential μ_ext β plaq P U_int + Real.log (bulkPartitionFn μ_ext β plaq P) := by
    unfold normalizedResidualPotential residualPotential
    rw [Real.log_div (ne_of_gt hZ_pos) (ne_of_gt hbulk_pos)]
    ring
  rw [heq, abs_le]
  constructor <;> linarith

/-- **Exact Volume-Uniform Boundary Oscillation Bound on `R_Λ`:**
    For ALL interior configurations `U₁, U₂`,
    `|R_Λ(U₁) - R_Λ(U₂)| ≤ 2 * |β| * (P_bdy.card : ℝ)`,
    completely independent of `P_bulk.card` (uniform in lattice volume `|Λ|`). -/
theorem residualPotential_osc_le
    (μ_ext : Measure (L_ext → SU2Elem)) [IsProbabilityMeasure μ_ext]
    (β : ℝ) (plaq : ι → Plaquette (L_int ⊕ L_ext)) (P : Finset ι)
    (hbulk_meas : AEStronglyMeasurable (bulkAction β plaq P) μ_ext)
    (hbdy_meas : ∀ U_int, AEStronglyMeasurable
      (fun U_ext => wilsonAction β plaq (bdyPlaqs plaq P) (Sum.elim U_int U_ext)) μ_ext)
    (U₁ U₂ : L_int → SU2Elem) :
    |residualPotential μ_ext β plaq P U₁ - residualPotential μ_ext β plaq P U₂| ≤
      2 * |β| * ((bdyPlaqs plaq P).card : ℝ) := by
  have ⟨h1_lo, h1_hi⟩ := residualPotential_bounds μ_ext β plaq P U₁ (hbdy_meas U₁) hbulk_meas
  have ⟨h2_lo, h2_hi⟩ := residualPotential_bounds μ_ext β plaq P U₂ (hbdy_meas U₂) hbulk_meas
  rw [abs_le]
  constructor <;> linarith

/-- Explicit pointwise bounds on the full effective potential `V_eff = V_elem + R_Λ`,
    whose oscillation `M - m = 2 * |β| * (|P_int| + |P_bdy|)` is completely
    independent of `|P_bulk|`. -/
theorem effectivePotential_bounds
    (μ_ext : Measure (L_ext → SU2Elem)) [IsProbabilityMeasure μ_ext]
    (β : ℝ) (plaq : ι → Plaquette (L_int ⊕ L_ext)) (P : Finset ι)
    (hbulk_meas : AEStronglyMeasurable (bulkAction β plaq P) μ_ext)
    (hbdy_meas : ∀ U_int, AEStronglyMeasurable
      (fun U_ext => wilsonAction β plaq (bdyPlaqs plaq P) (Sum.elim U_int U_ext)) μ_ext)
    (U_int : L_int → SU2Elem) :
    (-Real.log (bulkPartitionFn μ_ext β plaq P) -
        |β| * (((intPlaqs plaq P).card : ℝ) + ((bdyPlaqs plaq P).card : ℝ))) ≤
      effectivePotential μ_ext β plaq P U_int ∧
    effectivePotential μ_ext β plaq P U_int ≤
      (-Real.log (bulkPartitionFn μ_ext β plaq P) +
        |β| * (((intPlaqs plaq P).card : ℝ) + ((bdyPlaqs plaq P).card : ℝ))) := by
  have ⟨he_lo, he_hi⟩ :=
    wilsonAction_bounds β plaq (intPlaqs plaq P) (Sum.elim U_int (fun _ => su2One))
  have ⟨hr_lo, hr_hi⟩ :=
    residualPotential_bounds μ_ext β plaq P U_int (hbdy_meas U_int) hbulk_meas
  unfold effectivePotential elemPotential
  constructor <;> linarith

-- ============================================================================
-- 4. Volume-Uniform Holley–Stroock Poincaré & Log-Sobolev for Wilson Marginals
-- ============================================================================

/-- **Volume-Uniform Poincaré Inequality for the Actual 4D `SU(2)` Wilson Cluster Marginal:**
    Given any base interior probability measure `μ_int` satisfying PI(`C_base`), the
    exact integrated-out Wilson marginal `μ_{V_eff}` satisfies Poincaré with explicit
    constant `C_base * exp (2 * |β| * (P_int.card + P_bdy.card))`, completely
    independent of `P_bulk.card` (the volume of the exterior lattice `Λ \ C`). -/
theorem wilson_cluster_marginal_poincare [MeasurableSpace (L_int → SU2Elem)]
    (μ_int : Measure (L_int → SU2Elem)) [IsProbabilityMeasure μ_int]
    (μ_ext : Measure (L_ext → SU2Elem)) [IsProbabilityMeasure μ_ext]
    (β : ℝ) (plaq : ι → Plaquette (L_int ⊕ L_ext)) (P : Finset ι)
    {f Γf : (L_int → SU2Elem) → ℝ} {C_base : ℝ}
    (hV_meas : AEStronglyMeasurable (effectivePotential μ_ext β plaq P) μ_int)
    (hbulk_meas : AEStronglyMeasurable (bulkAction β plaq P) μ_ext)
    (hbdy_meas : ∀ U_int, AEStronglyMeasurable
      (fun U_ext => wilsonAction β plaq (bdyPlaqs plaq P) (Sum.elim U_int U_ext)) μ_ext)
    (hC : 0 ≤ C_base)
    (hf : Integrable f μ_int) (hf2 : Integrable (fun U => (f U) ^ 2) μ_int)
    (hΓ : Integrable Γf μ_int) (hΓ_nonneg : ∀ U, 0 ≤ Γf U)
    (hPoincare : probVariance μ_int f ≤ C_base * ∫ U, Γf U ∂μ_int) :
    gibbsVariance μ_int (effectivePotential μ_ext β plaq P) f ≤
      (C_base * Real.exp
        (2 * |β| * (((intPlaqs plaq P).card : ℝ) + ((bdyPlaqs plaq P).card : ℝ)))) *
      gibbsExpect μ_int (effectivePotential μ_ext β plaq P) Γf := by
  set m : ℝ := -Real.log (bulkPartitionFn μ_ext β plaq P) -
      |β| * (((intPlaqs plaq P).card : ℝ) + ((bdyPlaqs plaq P).card : ℝ))
  set M : ℝ := -Real.log (bulkPartitionFn μ_ext β plaq P) +
      |β| * (((intPlaqs plaq P).card : ℝ) + ((bdyPlaqs plaq P).card : ℝ))
  have hMm : M - m = 2 * |β| * (((intPlaqs plaq P).card : ℝ) + ((bdyPlaqs plaq P).card : ℝ)) := by
    dsimp only [m, M]; ring
  rw [← hMm]
  exact holley_stroock_poincare μ_int hV_meas
    (fun U => (effectivePotential_bounds μ_ext β plaq P hbulk_meas hbdy_meas U).1)
    (fun U => (effectivePotential_bounds μ_ext β plaq P hbulk_meas hbdy_meas U).2)
    hC hf hf2 hΓ hΓ_nonneg hPoincare

/-- **Volume-Uniform Log-Sobolev Inequality for the Actual 4D `SU(2)` Wilson Cluster Marginal:**
    Given any base interior probability measure `μ_int` satisfying LSI(`C_LSI`), the
    exact integrated-out Wilson marginal `μ_{V_eff}` satisfies LSI with explicit
    constant `C_LSI * exp (2 * |β| * (P_int.card + P_bdy.card))`, completely
    independent of `P_bulk.card` (the volume of the exterior lattice `Λ \ C`). -/
theorem wilson_cluster_marginal_lsi [MeasurableSpace (L_int → SU2Elem)]
    (μ_int : Measure (L_int → SU2Elem)) [IsProbabilityMeasure μ_int]
    (μ_ext : Measure (L_ext → SU2Elem)) [IsProbabilityMeasure μ_ext]
    (β : ℝ) (plaq : ι → Plaquette (L_int ⊕ L_ext)) (P : Finset ι)
    {g Γg : (L_int → SU2Elem) → ℝ} {C_LSI : ℝ}
    (hV_meas : AEStronglyMeasurable (effectivePotential μ_ext β plaq P) μ_int)
    (hbulk_meas : AEStronglyMeasurable (bulkAction β plaq P) μ_ext)
    (hbdy_meas : ∀ U_int, AEStronglyMeasurable
      (fun U_ext => wilsonAction β plaq (bdyPlaqs plaq P) (Sum.elim U_int U_ext)) μ_ext)
    (hC : 0 ≤ C_LSI)
    (hg_nonneg : ∀ U, 0 ≤ g U)
    (hg : Integrable g μ_int) (hglog : Integrable (fun U => g U * Real.log (g U)) μ_int)
    (hΓ : Integrable Γg μ_int) (hΓ_nonneg : ∀ U, 0 ≤ Γg U)
    (hLSI : relEntropy μ_int g ≤ C_LSI * ∫ U, Γg U ∂μ_int) :
    gibbsRelEntropy μ_int (effectivePotential μ_ext β plaq P) g ≤
      (C_LSI * Real.exp
        (2 * |β| * (((intPlaqs plaq P).card : ℝ) + ((bdyPlaqs plaq P).card : ℝ)))) *
      gibbsExpect μ_int (effectivePotential μ_ext β plaq P) Γg := by
  set m : ℝ := -Real.log (bulkPartitionFn μ_ext β plaq P) -
      |β| * (((intPlaqs plaq P).card : ℝ) + ((bdyPlaqs plaq P).card : ℝ))
  set M : ℝ := -Real.log (bulkPartitionFn μ_ext β plaq P) +
      |β| * (((intPlaqs plaq P).card : ℝ) + ((bdyPlaqs plaq P).card : ℝ))
  have hMm : M - m = 2 * |β| * (((intPlaqs plaq P).card : ℝ) + ((bdyPlaqs plaq P).card : ℝ)) := by
    dsimp only [m, M]; ring
  rw [← hMm]
  exact holley_stroock_lsi μ_int hV_meas
    (fun U => (effectivePotential_bounds μ_ext β plaq P hbulk_meas hbdy_meas U).1)
    (fun U => (effectivePotential_bounds μ_ext β plaq P hbulk_meas hbdy_meas U).2)
    hC hg_nonneg hg hglog hΓ hΓ_nonneg hLSI

/-- **Concrete 4D Single-Link Six-Staple Specialization:**
    On a 4D hypercubic lattice, a single interior link participates in `0` strictly
    interior plaquettes and `6` boundary plaquettes (the 6 staples forming the
    octahedral `K_{2,2,2}` interaction). Integrating out the entire exterior lattice
    yields a single-link marginal Poincaré constant `C_base * exp (12 * |β|)`,
    completely independent of the bulk lattice volume `|P_bulk|`. -/
theorem wilson_single_link_six_staple_poincare [MeasurableSpace (L_int → SU2Elem)]
    (μ_int : Measure (L_int → SU2Elem)) [IsProbabilityMeasure μ_int]
    (μ_ext : Measure (L_ext → SU2Elem)) [IsProbabilityMeasure μ_ext]
    (β : ℝ) (plaq : ι → Plaquette (L_int ⊕ L_ext)) (P : Finset ι)
    (hInt0 : (intPlaqs plaq P).card = 0)
    (hBdy6 : (bdyPlaqs plaq P).card = 6)
    {f Γf : (L_int → SU2Elem) → ℝ} {C_base : ℝ}
    (hV_meas : AEStronglyMeasurable (effectivePotential μ_ext β plaq P) μ_int)
    (hbulk_meas : AEStronglyMeasurable (bulkAction β plaq P) μ_ext)
    (hbdy_meas : ∀ U_int, AEStronglyMeasurable
      (fun U_ext => wilsonAction β plaq (bdyPlaqs plaq P) (Sum.elim U_int U_ext)) μ_ext)
    (hC : 0 ≤ C_base)
    (hf : Integrable f μ_int) (hf2 : Integrable (fun U => (f U) ^ 2) μ_int)
    (hΓ : Integrable Γf μ_int) (hΓ_nonneg : ∀ U, 0 ≤ Γf U)
    (hPoincare : probVariance μ_int f ≤ C_base * ∫ U, Γf U ∂μ_int) :
    gibbsVariance μ_int (effectivePotential μ_ext β plaq P) f ≤
      (C_base * Real.exp (12 * |β|)) *
      gibbsExpect μ_int (effectivePotential μ_ext β plaq P) Γf := by
  have h := wilson_cluster_marginal_poincare μ_int μ_ext β plaq P
    hV_meas hbulk_meas hbdy_meas hC hf hf2 hΓ hΓ_nonneg hPoincare
  rw [hInt0, hBdy6] at h
  have h12 : 2 * |β| * (((0 : ℕ) : ℝ) + ((6 : ℕ) : ℝ)) = 12 * |β| := by
    norm_num; ring
  rwa [h12] at h

end EffectiveAction

end MathIR.YM.WilsonSixStapleEffectiveAction

#print axioms MathIR.YM.WilsonSixStapleEffectiveAction.abs_halfTr_le_one
#print axioms MathIR.YM.WilsonSixStapleEffectiveAction.halfTr_conj
#print axioms MathIR.YM.WilsonSixStapleEffectiveAction.wilsonAction_cluster_decomp
#print axioms MathIR.YM.WilsonSixStapleEffectiveAction.exp_neg_effectivePotential_eq_wilson_marginal
#print axioms MathIR.YM.WilsonSixStapleEffectiveAction.residualPotential_osc_le
#print axioms MathIR.YM.WilsonSixStapleEffectiveAction.wilson_cluster_marginal_poincare
#print axioms MathIR.YM.WilsonSixStapleEffectiveAction.wilson_cluster_marginal_lsi
#print axioms MathIR.YM.WilsonSixStapleEffectiveAction.wilson_single_link_six_staple_poincare
